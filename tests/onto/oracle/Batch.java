package oracle;
/** Runs Oracle on many pairs in one JVM: args = directory, count. */
public class Batch {
    public static void main(String[] args) throws Exception {
        int n = Integer.parseInt(args[1]);
        java.io.PrintStream out = System.out;
        for (int i = 0; i < n; i++) {
            var buf = new java.io.ByteArrayOutputStream();
            System.setOut(new java.io.PrintStream(buf, true, "UTF-8"));
            try { Oracle.main(new String[]{args[0] + "/L" + i + ".txt", args[0] + "/R" + i + ".txt"}); }
            catch (Throwable t) { System.out.println("EXCEPTION " + t.getClass().getSimpleName()); }
            System.setOut(out);
            java.nio.file.Files.writeString(java.nio.file.Path.of(args[0] + "/java" + i + ".out"), buf.toString("UTF-8"));
        }
    }
}
