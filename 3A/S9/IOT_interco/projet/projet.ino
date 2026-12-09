// On met les biblio
// en premier esp8266 pour la carte
#include <ESP8266WiFi.h>
// en deuxieme UDP
#include <WiFiUdp.h>
// Coap maintenant 
#include <coap-simple.h>

// Parametres pour le WiFi
const char* ssid = "Ste";
const char* mdp = "martinos";
IPAddress monAdresseIp;

// On set tout pour UDP
WiFiUDP Udp;
Coap coap(Udp);
int localUdpPort = 4832;

bool ledAllumee = false;

void callbackLed(CoapPacket &packet, IPAddress ip, int port) {
  // Copier le payload reçu en chaîne C
  char message[128];
  int len = min((int)packet.payloadlen, 127);  
  memcpy(message, packet.payload, len);
  message[len] = '\0';

  Serial.printf("Requete recue (%d octets) : %s\n", (int)packet.payloadlen, message);

  if (len > 0) {                       // payload "1" ou "0"
    ledAllumee = (message[0] == '1');
    digitalWrite(LED_BUILTIN, ledAllumee ? LOW : HIGH);  // LED inversée
  }

  // Répondre avec l'état courant
  Serial.printf("Reponse envoyee a %s:%d\n", ip.toString().c_str(), port);
  coap.sendResponse(ip, 4832, packet.messageid, "Je vous aime les gars <3");
} 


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
  pinMode(LED_BUILTIN, OUTPUT); 
  coap.server(callbackLed, "led");
  coap.start(localUdpPort);
  

}

void loop() {
  coap.loop();
}
