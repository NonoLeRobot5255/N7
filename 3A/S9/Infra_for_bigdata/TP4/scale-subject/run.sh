
hdfs dfs -rm /output/*
hdfs dfs -rmdir /output
spark-submit --class WordCount --master spark://172.22.220.148:7077 wc.jar hdfs://172.22.220.148:9000/input hdfs://172.22.220.148:9000/output
