package oracle;

import it.giacomobergami.similarity.IEmbedding;
import it.giacomobergami.similarity.LowConfidenceRank;
import it.giacomobergami.simpleschema.Ontology;
import it.giacomobergami.simpleschema.OntologyAlignment;
import java.io.File;
import java.util.*;

/** Runs the original alignment with a deterministic embedding (1 - bigram Dice similarity). */
public class Oracle {
    public static void main(String[] args) throws Exception {
        Ontology src = Ontology.ontologyFromFile(new File(args[0]).toPath());
        Ontology dst = Ontology.ontologyFromFile(new File(args[1]).toPath());
        IEmbedding emb = new IEmbedding() {
            public double normalised_distance(String l, String r) { return 1.0 - LowConfidenceRank.getInstance().sim(l, r); }
            public void close() {}
        };
        for (boolean refine : new boolean[]{false, true})
            for (boolean before : new boolean[]{false, true}) {
                var aligner = new OntologyAlignment(src, dst, emb);
                var A = aligner.run(refine, before);
                List<String> lines = new ArrayList<>();
                for (var c : A.getConceptCorrespondences()) {
                    lines.add(String.format(Locale.ROOT, "CONCEPT %s -> %s %.9f", c.getSrc(), c.getDst(), c.getScore()));
                    for (var f : A.getFieldCorrespondences(c))
                        lines.add(String.format(Locale.ROOT, "FIELD %s -> %s %.9f", f.getSrc(), f.getDst(), f.getScore()));
                }
                Collections.sort(lines);
                System.out.println("RUN refine=" + refine + " before=" + before);
                lines.forEach(System.out::println);
            }
    }
}
