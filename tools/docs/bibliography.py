"""The bibliography of the documentation, in the ACM reference format.

Each entry: a key (cited as [@key] in a page), a sort key (the authors' surnames, then the
year, then the title: the order of the References at the bottom of a page), and the entry
as Markdown. Every entry here was checked against the publisher's page, the paper itself, or
the repository; entries known only as preprints are not cited.
"""

ENTRIES = {
    "akra1998": (
        "akra bazzi 1998",
        "Mohamad Akra and Louay Bazzi. 1998. On the solution of linear recurrence equations. "
        "*Computational Optimization and Applications* 10, 2 (1998), 195–210. "
        "https://doi.org/10.1023/A:1018373005182"),
    "amadio2014": (
        "amadio ayache bobot 2014",
        "Roberto M. Amadio, Nicolas Ayache, François Bobot, Jaap P. Boender, Brian Campbell, "
        "Ilias Garnier, Antoine Madet, James McKinna, Dominic P. Mulligan, Mauro Piccolo, "
        "Randy Pollack, Yann Régis-Gianas, Claudio Sacerdoti Coen, Ian Stark, and Paolo "
        "Tranquilli. 2014. Certified Complexity (CerCo). In *Foundational and Practical Aspects "
        "of Resource Analysis (FOPARA 2013)* (Lecture Notes in Computer Science, Vol. 8552). "
        "Springer, Cham, 1–18. https://doi.org/10.1007/978-3-319-12466-7_1"),
    "asperti2009": (
        "asperti ricciotti sacerdoti coen tassi 2009",
        "Andrea Asperti, Wilmer Ricciotti, Claudio Sacerdoti Coen, and Enrico Tassi. 2009. "
        "A compact kernel for the calculus of inductive constructions. *Sadhana* 34, 1 (2009), "
        "71–144. https://doi.org/10.1007/s12046-009-0003-3"),
    "asperti2014": (
        "asperti ricciotti sacerdoti coen 2014",
        "Andrea Asperti, Wilmer Ricciotti, and Claudio Sacerdoti Coen. 2014. Matita Tutorial. "
        "*Journal of Formalized Reasoning* 7, 2 (2014), 91–199. "
        "https://doi.org/10.6092/issn.1972-5787/4651"),
    "bergami2023": (
        "bergami 2023",
        "Giacomo Bergami. 2023. Fast Synthetic Data-Aware Log Generation for Temporal "
        "Declarative Models. In *Proceedings of the 6th Joint Workshop on Graph Data Management "
        "Experiences & Systems (GRADES) and Network Data Analytics (NDA)* (GRADES-NDA '23). "
        "ACM, New York, NY, USA. https://doi.org/10.1145/3594778.3594881"),
    "bergami2024declared": (
        "bergami 2024 c",
        "Giacomo Bergami. 2024. DECLAREd: A Polytime LTLf Fragment. *Logics* 2, 2 (2024), 79–111. "
        "https://doi.org/10.3390/logics2020004"),
    "bergami2024": (
        "bergami 2024 a",
        "Giacomo Bergami. 2024. Towards automating microservices orchestration through "
        "data-driven evolutionary architectures. *Service Oriented Computing and Applications* "
        "18 (2024), 1–12. https://doi.org/10.1007/s11761-024-00387-x"),
    "bergami2024soa": (
        "bergami 2024 b",
        "Giacomo Bergami. 2024. *simple-ontology-alignment*. Software, GitHub. "
        "https://github.com/datagram-db/simple-ontology-alignment"),
    "bergami2026": (
        "bergami packer scott del din 2026",
        "Giacomo Bergami, Emma Packer, Kirsty Scott, and Silvia Del Din. 2026. Towards "
        "Explainable Sequential Learning. *Computer Science and Information Systems* 23, 1 "
        "(2026)."),
    "biere2024": (
        "biere faller fazekas 2024",
        "Armin Biere, Tobias Faller, Katalin Fazekas, Mathias Fleury, Nils Froleyks, and "
        "Florian Pollitt. 2024. CaDiCaL 2.0. In *Computer Aided Verification (CAV 2024)* "
        "(Lecture Notes in Computer Science, Vol. 14681). Springer, Cham, 133–152. "
        "https://doi.org/10.1007/978-3-031-65627-9_7"),
    "biere1999": (
        "biere cimatti clarke zhu 1999",
        "Armin Biere, Alessandro Cimatti, Edmund M. Clarke, and Yunshan Zhu. 1999. Symbolic Model "
        "Checking without BDDs. In *Tools and Algorithms for the Construction and Analysis of Systems "
        "(TACAS '99)* (Lecture Notes in Computer Science, Vol. 1579). Springer, Berlin, Heidelberg, "
        "193–207. https://doi.org/10.1007/3-540-49059-0_14"),
    "blom2003": (
        "blom orzan 2003",
        "Stefan Blom and Simona Orzan. 2003. Distributed Branching Bisimulation Reduction of "
        "State Spaces. *Electronic Notes in Theoretical Computer Science* 89, 1 (2003). "
        "https://doi.org/10.1016/S1571-0661(05)80099-4"),
    "boulgakov2016": (
        "boulgakov gibson-robinson roscoe 2016",
        "Alexandre Boulgakov, Thomas Gibson-Robinson, and A. W. Roscoe. 2016. Computing maximal "
        "weak and other bisimulations. *Formal Aspects of Computing* 28, 3 (2016), 381–407."),
    "bradley2011": (
        "bradley 2011",
        "Aaron R. Bradley. 2011. SAT-Based Model Checking without Unrolling. In *Verification, Model "
        "Checking, and Abstract Interpretation (VMCAI 2011)* (Lecture Notes in Computer Science, "
        "Vol. 6538). Springer, Berlin, Heidelberg, 70–87. https://doi.org/10.1007/978-3-642-18275-4_7"),
    "brain2015": (
        "brain tinelli ruemmer wahl 2015",
        "Martin Brain, Cesare Tinelli, Philipp Rümmer, and Thomas Wahl. 2015. An Automatable Formal "
        "Semantics for IEEE-754 Floating-Point Arithmetic. In *2015 IEEE 22nd Symposium on Computer "
        "Arithmetic (ARITH)*. IEEE, 160–167. https://doi.org/10.1109/ARITH.2015.26"),
    "brain2019": (
        "brain schanda sun 2019",
        "Martin Brain, Florian Schanda, and Youcheng Sun. 2019. Building Better Bit-Blasting for "
        "Floating-Point Problems. In *Tools and Algorithms for the Construction and Analysis of Systems "
        "(TACAS 2019)* (Lecture Notes in Computer Science, Vol. 11427). Springer, Cham, 79–98. "
        "https://doi.org/10.1007/978-3-030-17462-0_5"),
    "cardelli1998": (
        "cardelli gordon 1998",
        "Luca Cardelli and Andrew D. Gordon. 1998. Mobile Ambients. In *Foundations of Software "
        "Science and Computation Structures (FoSSaCS '98)* (Lecture Notes in Computer Science, "
        "Vol. 1378). Springer, Berlin, Heidelberg, 140–155."),
    "chandler2023": (
        "chandler miller porr lafratta 2023",
        "Christopher Chandler, Alice Miller, Bernd Porr, and Giulia Lafratta. 2023. Model "
        "Checking for Closed-Loop Robot Reactive Planning. In *Proceedings of the Fifth "
        "International Workshop on Formal Methods for Autonomous Systems (FMAS 2023)* "
        "(Electronic Proceedings in Theoretical Computer Science, Vol. 395). 77–94. "
        "https://doi.org/10.4204/EPTCS.395.6"),
    "chaki2016": (
        "chaki karimi 2016",
        "Sagar Chaki and Derrick Karimi. 2016. Model Checking with Multi-threaded IC3 Portfolios. In "
        "*Verification, Model Checking, and Abstract Interpretation (VMCAI 2016)* (Lecture Notes in "
        "Computer Science, Vol. 9583). Springer, Berlin, Heidelberg, 517–535. "
        "https://doi.org/10.1007/978-3-662-49122-5_25"),
    "charatonik2002": (
        "charatonik gordon talbot 2002",
        "Witold Charatonik, Andrew D. Gordon, and Jean-Marc Talbot. 2002. Finite-Control Mobile "
        "Ambients. In *Programming Languages and Systems (ESOP 2002)* (Lecture Notes in Computer "
        "Science, Vol. 2305). Springer, Berlin, Heidelberg, 295–313. "
        "https://doi.org/10.1007/3-540-45927-8_21"),
    "charousset2016": (
        "charousset hiesgen schmidt 2016",
        "Dominik Charousset, Raphael Hiesgen, and Thomas C. Schmidt. 2016. Revisiting actor "
        "programming in C++. *Computer Languages, Systems & Structures* 45 (2016), 105–131."),
    "chondamrongkul2019": (
        "chondamrongkul sun warren 2019",
        "Nacha Chondamrongkul, Jing Sun, and Ian Warren. 2019. PAT approach to Architecture "
        "Behavioural Verification. In *Proceedings of the 31st International Conference on "
        "Software Engineering and Knowledge Engineering* (SEKE 2019). "
        "https://doi.org/10.18293/SEKE2019-041"),
    "chondamrongkul2023": (
        "chondamrongkul sun 2023",
        "Nacha Chondamrongkul and Jing Sun. 2023. Software evolutionary architecture: Automated "
        "planning for functional changes. *Science of Computer Programming* 230 (2023), 102978. "
        "https://doi.org/10.1016/j.scico.2023.102978"),
    "christine": (
        "groupoid infinity christine",
        "Groupoid Infinity. 2015–2026. *Christine*. Software, GitHub. "
        "https://github.com/groupoid/christine"),
    "daosabah2024": (
        "daosabah guermah nassar 2024",
        "Abdelmajid Daosabah, Hatim Guermah, and Mahmoud Nassar. 2024. User's intention and context "
        "as pertinent factors for optimal web service composition. *Service Oriented Computing "
        "and Applications* 18, 1 (2024), 33–66. https://doi.org/10.1007/s11761-023-00380-w"),
    "deraedt2008": (
        "de raedt 2008",
        "Luc De Raedt. 2008. Kernels and Distances for Structured Data. In *Logical and "
        "Relational Learning*. Springer, Berlin, Heidelberg. "
        "https://doi.org/10.1007/978-3-540-68856-3_9"),
    "doshi2026": (
        "doshi hong xu 2026",
        "Aarya Doshi, Yining Hong, Congying Xu, Eunsuk Kang, Alexandros Kapravelos, and "
        "Christian Kästner. 2026. Towards Verifiably Safe Tool Use for LLM Agents. In "
        "*2026 IEEE/ACM 48th International Conference on Software Engineering: New Ideas and "
        "Emerging Results* (ICSE-NIER '26). ACM, New York, NY, USA. "
        "https://doi.org/10.1145/3786582.3786839"),
    "ford2017": (
        "ford parsons kua 2017",
        "Neal Ford, Rebecca Parsons, and Patrick Kua. 2017. *Building Evolutionary "
        "Architectures: Support Constant Change*. O'Reilly Media, Sebastopol, CA. "
        "https://www.oreilly.com/library/view/building-evolutionary-architectures/9781491986356/"),
    "geatti2022": (
        "geatti gianola gigante 2022",
        "Luca Geatti, Alessandro Gianola, and Nicola Gigante. 2022. Linear Temporal Logic Modulo "
        "Theories over Finite Traces. In *Proceedings of the Thirty-First International Joint "
        "Conference on Artificial Intelligence* (IJCAI-22). 2641–2647. "
        "https://doi.org/10.24963/ijcai.2022/366"),
    "geatti2024": (
        "geatti gigante montanari venturato 2024",
        "Luca Geatti, Nicola Gigante, Angelo Montanari, and Gabriele Venturato. 2024. SAT Meets Tableaux "
        "for Linear Temporal Logic Satisfiability. *Journal of Automated Reasoning* 68, 2 (2024). "
        "https://doi.org/10.1007/s10817-023-09691-1"),
    "gorrieri2015": (
        "gorrieri versari 2015",
        "Roberto Gorrieri and Cristian Versari. 2015. *Introduction to Concurrency Theory: "
        "Transition Systems and CCS*. Springer, Cham. "
        "https://doi.org/10.1007/978-3-319-21491-7"),
    "hamadi2009": (
        "hamadi jabbour sais 2009",
        "Youssef Hamadi, Saïd Jabbour, and Lakhdar Sais. 2009. ManySAT: a Parallel SAT Solver. "
        "*Journal on Satisfiability, Boolean Modeling and Computation* 6, 4 (2009), 245–262. "
        "https://doi.org/10.3233/SAT190070"),
    "heule2011": (
        "heule kullmann wieringa biere 2011",
        "Marijn J. H. Heule, Oliver Kullmann, Siert Wieringa, and Armin Biere. 2011. Cube and Conquer: "
        "Guiding CDCL SAT Solvers by Lookaheads. In *Hardware and Software: Verification and Testing "
        "(HVC 2011)* (Lecture Notes in Computer Science, Vol. 7261). Springer, Berlin, Heidelberg, "
        "50–65. https://doi.org/10.1007/978-3-642-34188-5_8"),
    "kekatos2026": (
        "kekatos basagiannis chintri 2026",
        "Nikolaos Kekatos, Stylianos Basagiannis, Marinelio Chintri, Alexios Lekidis, Tom "
        "Nianios, Ioannis Seitoglou, Anastasios Temperekidis, and Panagiotis Katsaros. 2026. "
        "Formal Runtime Verification for Tool-Using LLM Agents: An Offline Same-Benchmark Study "
        "on AgentDojo and STAC. In *8th Workshop on CPS&IoT Security and Privacy* "
        "(CPSIoTSec '26). ACM, New York, NY, USA. https://doi.org/10.1145/3847353.3847499"),
    "montesi2007": (
        "montesi guidi lucchi zavattaro 2007",
        "Fabrizio Montesi, Claudio Guidi, Roberto Lucchi, and Gianluigi Zavattaro. 2007. JOLIE: "
        "a Java Orchestration Language Interpreter Engine. *Electronic Notes in Theoretical "
        "Computer Science* 181 (2007), 19–33. https://doi.org/10.1016/j.entcs.2007.01.051"),
    "moschese": (
        "moschese",
        "Giovanni Moschese. [n. d.]. *Tesi di laurea* (Multi-CCS). Alma Mater Studiorum – "
        "Università di Bologna, AMS Laurea. "
        "https://amslaurea.unibo.it/id/eprint/3132/1/moschese_giovanni_tesi.pdf"),
    "nielson2007": (
        "nielson nielson 2007",
        "Hanne Riis Nielson and Flemming Nielson. 2007. *Semantics with Applications: An "
        "Appetizer*. Springer, London."),
    "nielson2019": (
        "nielson nielson 2019",
        "Flemming Nielson and Hanne Riis Nielson. 2019. *Formal Methods: An Appetizer*. "
        "Springer, Cham. https://doi.org/10.1007/978-3-030-05156-3"),
    "nielson1999": (
        "nielson nielson hankin 1999",
        "Flemming Nielson, Hanne Riis Nielson, and Chris Hankin. 1999. *Principles of Program "
        "Analysis*. Springer, Berlin, Heidelberg."),
    "priestley2002": (
        "priestley 2002",
        "Hilary A. Priestley. 2002. Ordered Sets and Complete Lattices: A Primer for Computer "
        "Science. In *Algebraic and Coalgebraic Methods in the Mathematics of Program "
        "Construction* (Lecture Notes in Computer Science, Vol. 2297). Springer, Berlin, "
        "Heidelberg."),
    "redmond2025": (
        "redmond castello calderon trilla kuper 2025",
        "Patrick Redmond, Jonathan Castello, José Manuel Calderón Trilla, and Lindsey Kuper. "
        "2025. Exploring the Theory and Practice of Concurrency in the Entity-Component-System "
        "Pattern. *Proceedings of the ACM on Programming Languages* 9, OOPSLA2, Article 272 "
        "(October 2025), 37 pages. https://doi.org/10.1145/3763050"),
    "schreiber2021": (
        "schreiber sanders 2021",
        "Dominik Schreiber and Peter Sanders. 2021. Scalable SAT Solving in the Cloud. In *Theory and "
        "Applications of Satisfiability Testing (SAT 2021)*. Springer, Cham, 518–534. "
        "https://doi.org/10.1007/978-3-030-80223-3_35"),
    "sewell2010": (
        "sewell zappa nardelli owens 2010",
        "Peter Sewell, Francesco Zappa Nardelli, Scott Owens, Gilles Peskine, Thomas Ridge, "
        "Susmit Sarkar, and Rok Strniša. 2010. Ott: Effective tool support for the working "
        "semanticist. *Journal of Functional Programming* 20, 1 (2010), 70–122. "
        "https://doi.org/10.1017/S0956796809990293"),
    "cruzfilipe2017": (
        "cruz-filipe heule hunt kaufmann schneider-kamp 2017",
        "Luís Cruz-Filipe, Marijn J. H. Heule, Warren A. Hunt Jr., Matt Kaufmann, and Peter "
        "Schneider-Kamp. 2017. Efficient Certified RAT Verification. In *Automated Deduction – CADE 26* "
        "(Lecture Notes in Computer Science, Vol. 10395). Springer, Cham, 220–236. "
        "https://doi.org/10.1007/978-3-319-63046-5_14"),
    "sheeran2000": (
        "sheeran singh stalmarck 2000",
        "Mary Sheeran, Satnam Singh, and Gunnar Stålmarck. 2000. Checking Safety Properties Using "
        "Induction and a SAT-Solver. In *Formal Methods in Computer-Aided Design (FMCAD 2000)* "
        "(Lecture Notes in Computer Science, Vol. 1954). Springer, Berlin, Heidelberg, 108–125. "
        "https://doi.org/10.1007/3-540-40922-X_8"),
    "speer2017": (
        "speer chin havasi 2017",
        "Robyn Speer, Joshua Chin, and Catherine Havasi. 2017. ConceptNet 5.5: An Open "
        "Multilingual Graph of General Knowledge. In *Proceedings of the Thirty-First AAAI "
        "Conference on Artificial Intelligence* (AAAI '17). AAAI Press, 4444–4451."),
    "tasnim2026": (
        "tasnim zhao 2026",
        "Anisha Tasnim and Tian Zhao. 2026. The Essence of Entity Component System. In "
        "*Proceedings of the 41st ACM/SIGAPP Symposium on Applied Computing* (SAC '26). ACM, "
        "New York, NY, USA. https://doi.org/10.1145/3748522.3779910"),
    "tzevelekos2011": (
        "tzevelekos 2011",
        "Nikos Tzevelekos. 2011. Fresh-Register Automata. In *Proceedings of the 38th Annual "
        "ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages* (POPL '11). ACM, "
        "New York, NY, USA, 295–306. https://doi.org/10.1145/1925844.1926420"),
    "wells2012": (
        "wells reed 2012",
        "Simon Wells and Chris A. Reed. 2012. A domain specific language for describing diverse "
        "systems of dialogue. *Journal of Applied Logic* 10, 4 (2012), 309–329. "
        "https://doi.org/10.1016/j.jal.2012.09.001"),
}
