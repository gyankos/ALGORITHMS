import it.giacomobergami.similarity.ConceptNet5SingleConceptSimilarity;
public class NB { public static void main(String[] a) throws Exception {
  var x = new ConceptNet5SingleConceptSimilarity(null, 0.8);
  String[] w = {"Twitter Account","Account","Surname","Name","Full Name","Customer","Client","Unit Price","Price","Mail","Email","Followee","Follower","zzz"};
  for (String p : w) for (String q : w) System.out.println(p + "|" + q + "|" + String.format(java.util.Locale.ROOT, "%.12f", x.normalised_distance(p, q)));
}}
