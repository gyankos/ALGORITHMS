import random, sys
words = ["Name","Full Name","Surname","Account","Twitter Account","User","Client","Customer","Price","Unit Price",
         "Date","Birth Date","Year","Amount","Total","Count","Quantity","Item","Article","Product","Order","Purchase",
         "Follower","Friend","Followee","Mail","Email","Address","City","Town","Label","Title","Id","Code","Paid","Flag",
         "Radius","Center","Centre","Point","X","Y","Lat","Lon","Week","Month","Day"]
types = ["STRING","DOUBLE","INTEGER","BOOLEAN","DATE","YEAR","MONTH","DAY","WEEK"]
def onto(name, seed):
    r = random.Random(seed)
    n = r.randint(1, 4)
    cnames = r.sample(words, n)
    out = ['"%s" {' % name]
    for i, c in enumerate(cnames):
        out.append('  concept "%s" {' % c)
        fields = r.sample(words, r.randint(1, 5))
        for f in fields:
            lst = "LIST " if r.random() < 0.25 else ""
            if r.random() < 0.3:
                j = r.randint(0, i)   # acyclic: earlier concept or itself
                out.append('    "%s": %sCONCEPT "%s"' % (f, lst, cnames[j]))
            else:
                out.append('    "%s": %s%s' % (f, lst, r.choice(types)))
        out.append('  }')
    out.append('}')
    return "\n".join(out)
k = int(sys.argv[1])
for i in range(k):
    open("L%d.txt" % i, "w").write(onto("Left", 1000 + i))
    open("R%d.txt" % i, "w").write(onto("Right", 5000 + i))
