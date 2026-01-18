#include <Arduino.h>
#include <TinyGPSPlus.h>
#include <SPI.h>
#include <SdFat.h>
#include <Wire.h>
#include <Adafruit_BMP5XX.h>
#include <NimBLEDevice.h>
#include <math.h>
#include <string>

/*
  Hardware: Seeed XIAO ESP32C3 + Seeed L76K GNSS module for XIAO + Adafruit microSD BFF + Adafruit BMP580

  GNSS:
    Serial1 @ 9600
    RX = D7 (GPS TX -> MCU RX)
    TX = D6 (GPS RX -> MCU TX)

  microSD BFF:
    SPI: SCK=D8, MISO=D9, MOSI=D10
    IMPORTANT: microSD BFF defaults CS to TX. Because D6 is used for GNSS TX,
    move the BFF CS jumper to A0 (recommended) so CS = D0 here.

  BMP580:
    I2C: SDA=D4, SCL=D5
    Address: 0x47 (default) or 0x46 if SDO is pulled low

  Timestamping:
    FAT defaults to 01/01/1980 unless you provide date/time.
    SdFat supports a callback; we feed it from GPS UTC once valid.

  Relative altitude:
    We log barometric RELATIVE altitude gain/loss from the start point using pressure ratio,
    independent of sea-level pressure (QNH). Start = 0 m once the first BMP reading is taken.

  BLE beacon (pet recovery):
    If the device has ever had a valid fix, and it appears stationary for > 60 seconds,
    it will start BLE advertising ("PET-TRACKER"). This continues even if GPS fix later drops.
*/

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define GPS_RX_PIN D7
#define GPS_TX_PIN D6

#define SD_CS_PIN  D0             // BFF CS set to A0
#define LOG_BATCH  60             // buffer 60 points before writing
#define GPX_NAME_PREFIX "/track_" // file will be /track_YYYYMMDD_HHMMSS.gpx

#define BMP_I2C_ADDR 0x47  // Default address, or 0x46 if SDO is pulled low

// ---------- Beacon (BLE) ----------
#define BEACON_NAME              "PET-TRACKER"
#define STATIONARY_TIMEOUT_MS    60000UL   // 60 seconds
#define STATIONARY_SPEED_MPS     0.30f     // below this treated as stationary (tune)
#define STATIONARY_MOVE_M        3.0f      // moved less than this between 1 Hz samples (tune)
#define BEACON_INTERVAL_MS       1000      // advertising interval (ms)

// Optional: reduce TX power to save battery (range reduces).
// If your core does not define these, comment out setPower below.
#ifndef ESP_PWR_LVL_N12
// leave undefined; setPower call is guarded.
#endif

TinyGPSPlus gps;
Adafruit_BMP5xx bmp;

// SdFat
SdFat SD;

// Raw NMEA buffering (only when no fix)
static char nmeaBuf[128];
static uint8_t nmeaIdx = 0;
static bool inSentence = false;

// SD / GPX file state
static bool sdOK = false;
static bool bmpOK = false;
static bool gpxFileCreated = false;
static char gpxFileName[48];      // allow room for optional suffix
static bool gpxFinalized = false;

// 1 Hz pacing
static unsigned long lastTickMs = 0;

// Optional: absolute baro altitude reference (does not affect relative altitude)
static float seaLevelPressure_hPa = 1013.25f;

// Relative altitude (gain/loss) state
static bool relAltZeroed = false;
static float p0_hPa = NAN;     // start pressure reference
static float relAlt_m = NAN;   // relative altitude vs start (m)

// ---------- Stationary / Beacon state ----------
static bool hadFixEver = false;
static unsigned long lastMovingMs = 0;
static bool haveLastPos = false;
static double lastLat = 0.0;
static double lastLon = 0.0;

static bool beaconActive = false;
static NimBLEAdvertising* pAdv = nullptr;

// GPX track point record
struct GpxPoint {
  int year, month, day;
  int hour, minute, second;   // seconds resolution

  double lat, lon;
  float ele_m;          // GPS altitude (m)
  float speed_mps;

  uint8_t sats;         // satellites

  // BMP580
  float rel_alt_m;      // Relative altitude vs start (m) from pressure ratio
  float baro_alt_m;     // Optional absolute baro altitude (m)
  float temp_c;         // Temperature (C)
  float pressure_hPa;   // Pressure (hPa)

  bool hasTime;
  bool hasBaro;
};

static GpxPoint buf[LOG_BATCH];
static uint8_t bufCount = 0;

// ---------- FAT timestamp support ----------
static volatile uint16_t fatDate = 0;
static volatile uint16_t fatTime = 0;

static void fatDateTime(uint16_t* date, uint16_t* time) {
  *date = fatDate;
  *time = fatTime;
}

static void updateFatTimeFromGps() {
  if (!(gps.date.isValid() && gps.time.isValid())) return;

  int year   = gps.date.year();
  int month  = gps.date.month();
  int day    = gps.date.day();
  int hour   = gps.time.hour();
  int minute = gps.time.minute();
  int second = gps.time.second();

  if (year < 1980) year = 1980;

  fatDate = (uint16_t)(((year - 1980) << 9) | (month << 5) | (day));
  fatTime = (uint16_t)((hour << 11) | (minute << 5) | (second / 2));
}

// -------- Helpers --------

static void formatIsoTime(const GpxPoint &p, char *out, size_t outSize) {
  snprintf(out, outSize, "%04d-%02d-%02dT%02d:%02d:%02dZ",
           p.year, p.month, p.day, p.hour, p.minute, p.second);
}

static void makeGpxFilenameFromGps() {
  snprintf(gpxFileName, sizeof(gpxFileName),
           "%s%04d%02d%02d_%02d%02d%02d.gpx",
           GPX_NAME_PREFIX,
           gps.date.year(), gps.date.month(), gps.date.day(),
           gps.time.hour(), gps.time.minute(), gps.time.second());
}

// Relative altitude from pressure ratio (start = 0 m)
static float relAltFromPressure(float p_hPa, float p0_hPa_) {
  if (!isfinite(p_hPa) || !isfinite(p0_hPa_) || p_hPa <= 0.0f || p0_hPa_ <= 0.0f) return NAN;
  return 44330.0f * (1.0f - powf(p_hPa / p0_hPa_, 0.1903f));
}

// Haversine distance (meters)
static double haversine_m(double lat1, double lon1, double lat2, double lon2) {
  const double R = 6371000.0;
  const double dLat = (lat2 - lat1) * M_PI / 180.0;
  const double dLon = (lon2 - lon1) * M_PI / 180.0;
  const double a =
    sin(dLat / 2) * sin(dLat / 2) +
    cos(lat1 * M_PI / 180.0) * cos(lat2 * M_PI / 180.0) *
    sin(dLon / 2) * sin(dLon / 2);
  const double c = 2 * atan2(sqrt(a), sqrt(1.0 - a));
  return R * c;
}

// ---------- BLE Beacon ----------
static void beaconEnsureInit() {
  if (pAdv != nullptr) return;

  NimBLEDevice::init(BEACON_NAME);

#if defined(ESP_PWR_LVL_N12)
  // Lower TX power saves energy; increase if you need more range.
  NimBLEDevice::setPower(ESP_PWR_LVL_N12);
#endif

  pAdv = NimBLEDevice::getAdvertising();
  //pAdv->setScanResponse(false);

  // Convert ms to 0.625ms units; 1000ms => 1600
  const uint16_t units = (uint16_t)((BEACON_INTERVAL_MS * 1000UL) / 625UL);
  pAdv->setMinInterval(units);
  pAdv->setMaxInterval(units);
}

static void beaconStart(uint8_t sats, float tempC, float relAltM) {
  if (beaconActive) return;

  beaconEnsureInit();

  NimBLEAdvertisementData advData;
  advData.setName(BEACON_NAME);

  // Optional filter UUID so it’s easy to spot in scanner apps
  NimBLEUUID svc("12345678-1234-1234-1234-1234567890ab");
  advData.addServiceUUID(svc);

  // Manufacturer data payload (4 bytes):
  // [0] sats, [1] tempC+40 (clamped), [2..3] relAlt(m)+500 encoded int16
  uint8_t md[4];
  md[0] = sats;

  int tEnc = (int)lroundf(isfinite(tempC) ? (tempC + 40.0f) : 0.0f);
  if (tEnc < 0) tEnc = 0;
  if (tEnc > 255) tEnc = 255;
  md[1] = (uint8_t)tEnc;

  int16_t aEnc = 0;
  if (isfinite(relAltM)) {
    int a = (int)lroundf(relAltM) + 500;
    if (a < -32768) a = -32768;
    if (a >  32767) a =  32767;
    aEnc = (int16_t)a;
  }
  md[2] = (uint8_t)(aEnc & 0xFF);
  md[3] = (uint8_t)((aEnc >> 8) & 0xFF);

  // 0xFFFF is a test manufacturer ID; acceptable for personal projects.
  advData.setManufacturerData(std::string((char*)md, sizeof(md)));

  pAdv->setAdvertisementData(advData);
  pAdv->start();
  beaconActive = true;

  Serial.println("BLE beacon: START (stationary > 60s)");
}

static void beaconStop() {
  if (!beaconActive) return;
  if (pAdv) pAdv->stop();
  beaconActive = false;
  Serial.println("BLE beacon: STOP (moving)");
}

// ---------- GPX writing ----------
static void writeGpxHeader(FsFile &f) {
  f.println("<?xml version=\"1.0\" encoding=\"UTF-8\"?>");
  f.println("<!--");
  f.println("NOTE:");
  f.println("This GPX file is written incrementally while logging.");
  f.println("Track points are appended; closing tags are not written until finalized.");
  f.println("This file includes satellites (<sat>) and BMP580 data in extensions.");
  f.println("");
  f.println("To finalize the file, append:");
  f.println("</trkseg></trk></gpx>");
  f.println("-->");

  f.println("<gpx version=\"1.1\" creator=\"XIAO-ESP32C3\" "
            "xmlns=\"http://www.topografix.com/GPX/1/1\" "
            "xmlns:xsi=\"http://www.w3.org/2001/XMLSchema-instance\" "
            "xmlns:gpxtpx=\"http://www.garmin.com/xmlschemas/TrackPointExtension/v1\" "
            "xmlns:baro=\"http://www.example.com/xmlschemas/BarometricExtension/v1\" "
            "xsi:schemaLocation=\"http://www.topografix.com/GPX/1/1 "
            "http://www.topografix.com/GPX/1/1/gpx.xsd\">");
  f.println("  <trk>");
  f.println("    <name>GNSS Track</name>");
  f.println("    <trkseg>");
}

static void appendBufferedPointsToGpx() {
  if (!sdOK || !gpxFileCreated || gpxFinalized || bufCount == 0) return;

  updateFatTimeFromGps();

  FsFile f = SD.open(gpxFileName, O_WRITE | O_CREAT | O_APPEND);
  if (!f) {
    Serial.println("ERROR: Could not open GPX file for append.");
    return;
  }

  for (uint8_t i = 0; i < bufCount; i++) {
    const GpxPoint &p = buf[i];

    f.printf("      <trkpt lat=\"%.8f\" lon=\"%.8f\">\n", p.lat, p.lon);
    f.printf("        <ele>%.2f</ele>\n", p.ele_m);

    // satellites
    f.printf("        <sat>%u</sat>\n", (unsigned)p.sats);

    if (p.hasTime) {
      char tbuf[32];
      formatIsoTime(p, tbuf, sizeof(tbuf));
      f.printf("        <time>%s</time>\n", tbuf);
    }

    f.println("        <extensions>");

    // Speed extension (m/s)
    f.println("          <gpxtpx:TrackPointExtension>");
    f.printf("            <gpxtpx:speed>%.3f</gpxtpx:speed>\n", p.speed_mps);
    f.println("          </gpxtpx:TrackPointExtension>");

    // Barometric extension
    if (p.hasBaro) {
      f.printf("          <baro:pressure_hpa>%.2f</baro:pressure_hpa>\n", p.pressure_hPa);
      f.printf("          <baro:temperature_c>%.2f</baro:temperature_c>\n", p.temp_c);

      if (isfinite(p.rel_alt_m)) {
        f.printf("          <baro:rel_altitude_m>%.2f</baro:rel_altitude_m>\n", p.rel_alt_m);
      }

      if (isfinite(p.baro_alt_m)) {
        f.printf("          <baro:altitude_m>%.2f</baro:altitude_m>\n", p.baro_alt_m);
      }
    }

    f.println("        </extensions>");
    f.println("      </trkpt>");
  }

  f.flush();
  f.close();
  bufCount = 0;
}

static void finalizeGpx() {
  if (!sdOK || !gpxFileCreated || gpxFinalized) return;

  appendBufferedPointsToGpx();
  updateFatTimeFromGps();

  FsFile f = SD.open(gpxFileName, O_WRITE | O_CREAT | O_APPEND);
  if (!f) {
    Serial.println("ERROR: Could not open GPX file to finalize.");
    return;
  }

  f.println("    </trkseg>");
  f.println("  </trk>");
  f.println("</gpx>");
  f.flush();
  f.close();

  gpxFinalized = true;
  Serial.print("GPX finalized: ");
  Serial.println(gpxFileName);
}

static void ensureGpxFileCreated() {
  if (gpxFileCreated || !sdOK) return;

  if (gps.location.isValid() && gps.date.isValid() && gps.time.isValid()) {
    updateFatTimeFromGps();
    makeGpxFilenameFromGps();

    if (SD.exists(gpxFileName)) {
      for (int s = 1; s <= 9; s++) {
        char altName[64];
        snprintf(altName, sizeof(altName),
                 "%s%04d%02d%02d_%02d%02d%02d_%d.gpx",
                 GPX_NAME_PREFIX,
                 gps.date.year(), gps.date.month(), gps.date.day(),
                 gps.time.hour(), gps.time.minute(), gps.time.second(),
                 s);
        if (!SD.exists(altName)) {
          strncpy(gpxFileName, altName, sizeof(gpxFileName));
          gpxFileName[sizeof(gpxFileName) - 1] = '\0';
          break;
        }
      }
    }

    FsFile f = SD.open(gpxFileName, O_WRITE | O_CREAT | O_TRUNC);
    if (!f) {
      Serial.println("ERROR: Failed to create GPX file.");
      return;
    }

    writeGpxHeader(f);
    f.flush();
    f.close();

    gpxFileCreated = true;
    gpxFinalized = false;

    Serial.print("GPX file created: ");
    Serial.println(gpxFileName);
  }
}

// -------- Arduino --------

void setup() {
  Serial.begin(115200);
  delay(2000);
  Serial.println("\n=== XIAO ESP32C3: L76K + microSD + BMP580 GPX Logger (Rel Alt) + BLE Beacon ===\n");
  Serial.println("Commands: type 'F' in Serial Monitor to finalize/close the GPX file.\n");

  lastMovingMs = millis(); // until we see movement with a fix

  // I2C for BMP580
  Wire.begin(D4, D5);

  if (!bmp.begin(BMP_I2C_ADDR, &Wire)) {
    Serial.println("WARNING: BMP580 not found. Continuing without barometric data.");
    bmpOK = false;
  } else {
    bmp.setTemperatureOversampling(BMP5XX_OVERSAMPLING_2X);
    bmp.setPressureOversampling(BMP5XX_OVERSAMPLING_16X);
    bmp.setIIRFilterCoeff(BMP5XX_IIR_FILTER_COEFF_7);
    bmp.setPowerMode(BMP5XX_POWERMODE_NORMAL);
    bmpOK = true;
    Serial.println("BMP580 init OK.");
  }

  // GNSS UART
  Serial1.begin(9600, SERIAL_8N1, GPS_RX_PIN, GPS_TX_PIN);

  // SD init
  SPI.begin(D8, D9, D10); // SCK, MISO, MOSI
  sdOK = SD.begin(SD_CS_PIN);

  if (!sdOK) {
    Serial.println("ERROR: SD init failed. Check CS jumper (set to A0) and card.");
  } else {
    SdFile::dateTimeCallback(fatDateTime);
    Serial.println("SD init OK. Waiting for valid GPS fix + date/time to create log file...");
  }
}

void loop() {
  // Manual finalize
  while (Serial.available()) {
    char c = (char)Serial.read();
    if (c == 'F' || c == 'f') finalizeGpx();
  }

  // Drain GNSS serial continuously
  while (Serial1.available()) {
    char c = (char)Serial1.read();
    gps.encode(c);

    // Raw NMEA only when NO fix (full sentences)
    if (!gps.location.isValid()) {
      if (c == '$') { nmeaIdx = 0; inSentence = true; }

      if (inSentence) {
        if (nmeaIdx < sizeof(nmeaBuf) - 1) nmeaBuf[nmeaIdx++] = c;
        else { inSentence = false; nmeaIdx = 0; }

        if (c == '\n') {
          nmeaBuf[nmeaIdx] = '\0';
          Serial.print(nmeaBuf);
          inSentence = false;
          nmeaIdx = 0;
        }
      }
    } else {
      inSentence = false;
      nmeaIdx = 0;
    }
  }

  // 1 Hz work loop
  if (millis() - lastTickMs >= 1000) {
    lastTickMs = millis();

    const bool fix = gps.location.isValid();

    // If we have ever had a fix, we can use beacon logic even if fix drops later.
    if (fix) hadFixEver = true;

    // We only log/print track data when fix exists (your existing behaviour).
    if (!fix) {
      // Beacon logic when fix is lost:
      // If we have EVER had a fix, and we've seen no movement for 60s (based on lastMovingMs),
      // start beacon anyway (helps recovery if it ends up under cover).
      if (hadFixEver && (millis() - lastMovingMs >= STATIONARY_TIMEOUT_MS)) {
        // We may not have fresh sats/temp/relAlt when fix is lost; use best-known values.
        uint8_t satsUse = gps.satellites.isValid() ? (uint8_t)min((uint32_t)255, gps.satellites.value()) : 0;
        float tempUse = (bmpOK && isfinite(bmp.temperature)) ? bmp.temperature : NAN;
        float relAltUse = isfinite(relAlt_m) ? relAlt_m : NAN;
        beaconStart(satsUse, tempUse, relAltUse);
      }
      return;
    }

    // --- Fix exists from here ---
    const uint32_t sats = gps.satellites.isValid() ? gps.satellites.value() : 0;

    // Create GPX file as soon as we have valid fix + date/time
    ensureGpxFileCreated();

    const double lat = gps.location.lat();
    const double lon = gps.location.lng();
    const float ele  = gps.altitude.isValid() ? (float)gps.altitude.meters() : 0.0f;
    const float spdK = gps.speed.isValid() ? (float)gps.speed.kmph() : 0.0f;
    const float spdMps = spdK / 3.6f;

    // BMP580 read (once per second)
    float baroAlt = NAN, temp = NAN, pressure = NAN;
    bool baroValid = false;

    if (bmpOK && bmp.performReading()) {
      temp = bmp.temperature;

      // Most Adafruit_BMP5XX builds provide bmp.pressure in hPa.
      // If you observe ~100000 here, change to: pressure = bmp.pressure / 100.0f;
      pressure = bmp.pressure;

      if (!relAltZeroed) {
        p0_hPa = pressure;
        relAltZeroed = true;
      }
      relAlt_m = relAltFromPressure(pressure, p0_hPa);

      // Optional absolute baro altitude (not needed for gain/loss)
      baroAlt = bmp.readAltitude(seaLevelPressure_hPa);

      baroValid = true;
    }

    // --- Stationary detection using speed + small movement threshold ---
    double movedM = 0.0;
    if (haveLastPos) {
      movedM = haversine_m(lastLat, lastLon, lat, lon);
    }
    lastLat = lat;
    lastLon = lon;
    haveLastPos = true;

    const bool stationaryNow = (spdMps <= STATIONARY_SPEED_MPS) && (movedM <= STATIONARY_MOVE_M);

    if (!stationaryNow) {
      lastMovingMs = millis();
      if (beaconActive) beaconStop();
    } else {
      if (hadFixEver && (millis() - lastMovingMs >= STATIONARY_TIMEOUT_MS)) {
        float tUse = (baroValid && isfinite(temp)) ? temp : NAN;
        float aUse = (baroValid && isfinite(relAlt_m)) ? relAlt_m : (isfinite(relAlt_m) ? relAlt_m : NAN);
        beaconStart((uint8_t)min((uint32_t)255, sats), tUse, aUse);
      } else {
        // Not yet timed out; ensure beacon is off
        if (beaconActive) beaconStop();
      }
    }

    // Serial line (only prints when fix exists)
    Serial.printf("Sats: %2lu | %.6f, %.6f | GPS Alt: %.1fm",
                  (unsigned long)sats, lat, lon, ele);

    if (baroValid) {
      Serial.printf(" | dAlt: %.1fm | Temp: %.1fC",
                    isfinite(relAlt_m) ? relAlt_m : 0.0f,
                    temp);
    } else {
      Serial.print(" | Temp: NA");
    }

    Serial.printf(" | Speed: %.1f km/h", spdK);

    // Buffer point only if file exists (time-based filenames)
    if (gpxFileCreated && !gpxFinalized) {
      if (bufCount < LOG_BATCH) {
        GpxPoint p{};
        p.lat = lat;
        p.lon = lon;
        p.ele_m = ele;
        p.speed_mps = spdMps;
        p.sats = (uint8_t)min((uint32_t)255, sats);

        p.hasBaro = baroValid;
        if (baroValid) {
          p.pressure_hPa = pressure;
          p.temp_c = temp;
          p.rel_alt_m = isfinite(relAlt_m) ? relAlt_m : NAN;
          p.baro_alt_m = isfinite(baroAlt) ? baroAlt : NAN; // optional
        } else {
          p.pressure_hPa = NAN;
          p.temp_c = NAN;
          p.rel_alt_m = NAN;
          p.baro_alt_m = NAN;
        }

        p.hasTime = (gps.date.isValid() && gps.time.isValid());
        if (p.hasTime) {
          p.year   = gps.date.year();
          p.month  = gps.date.month();
          p.day    = gps.date.day();
          p.hour   = gps.time.hour();
          p.minute = gps.time.minute();
          p.second = gps.time.second();
        }

        buf[bufCount++] = p;
      }

      if (bufCount >= LOG_BATCH) {
        appendBufferedPointsToGpx();
      }
    }

    Serial.printf(" | Chars: %lu", gps.charsProcessed());

    if (gpxFileCreated) {
      Serial.print(" | File: ");
      Serial.print(gpxFileName);
      Serial.printf(" | Buf: %u/%u", bufCount, (unsigned)LOG_BATCH);
    }

    if (beaconActive) {
      Serial.print(" | Beacon: ON");
    }

    Serial.println();
  }
}
