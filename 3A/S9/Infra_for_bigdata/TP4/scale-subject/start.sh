#!/usr/bin/env bash

# --- Chemins identiques sur le PC (bind mount) et sur les machines de l'école ---
export HADOOP_PREFIX=/home/nmn8258/tools/hadoop-2.7.1
export HADOOP_HOME=$HADOOP_PREFIX
export HADOOP_CONF_DIR=$HADOOP_PREFIX/etc/hadoop
export SPARK_HOME=/home/nmn8258/tools/spark-2.4.3-bin-hadoop2.7
export PATH=$HADOOP_PREFIX/bin:$HADOOP_PREFIX/sbin:$SPARK_HOME/bin:$SPARK_HOME/sbin:$PATH

WORKERS="nmn8258@gorgone nmn8258@gobelin"

# --- Ouvre les connexions SSH (avec ControlMaster : un seul mot de passe par machine) ---
for h in $WORKERS; do
  ssh "$h" true
done

# --- Nettoyage (quotes : le glob est développé côté distant) ---
rm -rf /tmp/hadoop*
for h in $WORKERS; do
  ssh "$h" 'rm -rf /tmp/hadoop*'
done

# --- HDFS : format + maître sur ce PC ---
hdfs namenode -format -force
hadoop-daemon.sh start namenode
hadoop-daemon.sh start secondarynamenode

# --- HDFS : DataNodes sur les workers, détachés de la session SSH ---
for h in $WORKERS; do
  ssh "$h" 'setsid nohup ~/tools/hadoop-2.7.1/bin/hdfs datanode > ~/dn-$(hostname).log 2>&1 < /dev/null &'
done

# --- Spark : master sur ce PC, workers sur l'école ---
start-master.sh
if [ -x "$SPARK_HOME"/sbin/start-workers.sh ]; then
  start-workers.sh
else
  start-slaves.sh
fi

# --- Vérification ---
sleep 10
hdfs dfsadmin -report | grep -E "Live datanodes|^Name:"
echo "Interface Spark : http://172.22.220.148:8080"