// On met les biblio
// en premier esp8266 pour la carte
#include <ESP8266WiFi.h>
// en deuxieme UDP
#include <WiFiUdp.h>
// Coap maintenant 
#include <coap-simple.h>

// Parametres pour le WiFi
const char* ssid = "pinetwork";
const char* mdp = "12345678";
IPAddress monAdresseIp;

// On set tout pour UDP
WiFiUDP Udp;
Coap coap(Udp);
int localUdpPort = 4832;




void setup() {
  // On connecte sur le port 115200
  Serial.begin(115200);
  Serial.println();

  // Etape de co au WiFi
  Serial.printf("Connection a %s", ssid);
  WiFi.begin(ssid, mdp);
  while (WiFi.status() != WL_CONNECTED)
  {
    delay(500);
    Serial.print(".");
  }
  Serial.println(" connecte");

  // On print l'IP WiFi
  monAdresseIp = WiFi.localIP();
  Serial.printf("Mon adresse IP est ");
  Serial.println(monAdresseIp);

  // On met Udp par dessus le WiFi
  Udp.begin(localUdpPort);

  // On set Coap


  coap.start();
  

}

void loop() {
  coap.loop();

  int alea = random(0, 100);          // entre 0 et 99
  char valeur[8];
  snprintf(valeur, sizeof(valeur), "%d", alea);

  coap.put(IPAddress(10, 42, 0, 1), 4832, "test/foo", valeur);
  Serial.printf("Envoye : %s\n", valeur);

  delay(2000);                        // un envoi toutes les 5 s
}
