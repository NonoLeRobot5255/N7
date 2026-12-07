#include <ESP8266WiFi.h>

const char* ssid = "Ste";
IPAddress monAdresseIp;


void setup() {
  // put your setup code here, to run once:
  Serial.begin(115200);
  Serial.println();

  Serial.printf("Connection a %s", ssid);
  WiFi.begin(ssid);
  while (WiFi.status() != WL_CONNECTED)
  {
    delay(500);
    Serial.print(".");
  }
  Serial.println(" connecte");

  monAdresseIp = WiFi.localIP();
  Serial.printf("Mon adresse IP est ");
  Serial.println(monAdresseIp);

}

void loop() {
  // put your main code here, to run repeatedly:
  
}
