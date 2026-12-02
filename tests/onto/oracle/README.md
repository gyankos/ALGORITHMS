# The Java original, as an oracle

`tests/onto/data/*.expected` were produced by the Java original
(datagram-db/simple-ontology-alignment, commit at the time of the port) on
OpenJDK 21, with the deterministic embedding `1 - LowConfidenceRank.sim`
(bigram Dice) in place of ConceptNet/BERT, by `Oracle.java` / `Batch.java`.
`numberbatch.expected` was produced by the original
`ConceptNet5SingleConceptSimilarity` on `data/numberbatch-mini.txt.gz` (a
synthetic vocabulary of 25 words), by `NB.java`.

To regenerate (Debian/Ubuntu packages give the same library versions as the
original's pom.xml, except ANTLR 4.9.2 for 4.13.1, used to regenerate the
barbara parser from its grammar):

```sh
apt install openjdk-21-jdk libjgrapht-java libantlr4-runtime-java antlr4 \
            libguava-java libcommons-lang3-java libejml-java libcommons-math3-java
git clone https://github.com/datagram-db/simple-ontology-alignment orig
mkdir -p src gen out && cp -r orig/src/main/java/* src/
# not needed by the alignment: the BERT factory (easy-bert), Main, the generated parser
rm -rf src/org src/it/giacomobergami/simpleschema/barbara \
       src/it/giacomobergami/similarity/EmbeddingFactory.java \
       src/it/giacomobergami/similarity/ConceptNet5SingleConceptSimilarity.java src/net
java -cp "$(ls /usr/share/java/{antlr4-4.9.2,antlr4-runtime-4.9.2,antlr3-runtime,stringtemplate4,treelayout,icu4j,javax.json}*.jar | tr '\n' :)" \
     org.antlr.v4.Tool -package it.giacomobergami.simpleschema.barbara \
     -o gen/it/giacomobergami/simpleschema/barbara -Xexact-output-dir orig/src/main/antlr4/barbara.g4
mkdir -p src/oracle && cp Oracle.java Batch.java src/oracle/
CP="src:gen:$(ls /usr/share/java/{jgrapht-core-1.5.2,jgrapht-io-1.5.2,antlr4-runtime-4.9.2,guava-32.0.1-jre,commons-lang3-3.14.0,ejml-all-0.41,ejml-core-0.41,ejml-dsparse-0.41,ejml-ddense-0.41,commons-text,failureaccess,jheaps}*.jar | tr '\n' :)"
javac -nowarn -d out -cp "$CP" $(find src gen -name '*.java')
java -cp "out:$CP" oracle.Oracle ../data/Facebook.txt ../data/Twitter.txt   # one pair
python3 ../gen_random.py 60 && java -cp "out:$CP" oracle.Batch . 60         # rand_*.expected
```

For `NB.java`, compile `ConceptNet5SingleConceptSimilarity`, `net/intertextueel`
and `EmbeddingFactory` without its BERT case (keep `kernel` and `kernel_n`),
with `commons-math3`, and run it where `numberbatch-en-19.08.txt.gz` is the
synthetic file.
