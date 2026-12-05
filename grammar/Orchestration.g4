// formallogic -- the orchestration language: one file describing a
// microservice architecture (ontologies, locations, services and their
// functions with contracts), the users' intents, the desired pathways, the
// properties to verify, and the tariff of the certified cost.
// GNU GPL v3 or later (see COPYING).
//
// This grammar is the reference.  It is checked with the ANTLR 4 tool and its
// Java runtime on the example specifications (tests/spec/check_grammar.sh);
// formallogic parses the language with a hand-written recursive-descent parser
// following these rules one by one (include/spec/spec.hpp), as the ANTLR C++
// runtime available here (4.10) does not match the ANTLR tool (4.9.2).
//
// @inject "path" (optionally followed by ';') is a directive of the preprocessor, not a rule of
// this grammar: before parsing, it is replaced by the content of the file (the path relative to
// the injecting file), recursively; a file injecting itself, directly or not, is an error
// (src/spec/parser.cpp, spec::expand).  `orchestrate SPEC --expand` prints the text parsed.
grammar Orchestration;

specification : 'architecture' ID ';' declaration* EOF ;

declaration
    : embedding | tariff | threshold | synchronisation | arithmetic
    | ontology | location | service
    | intent | pathways | property
    | equations | generate | tbox | concurrency | christine
    | typeDecl
    ;
// An optional extension: a module of the Christine theorem prover (its own syntax, Coq 6.3), or
// its file.  Its functions and proven theorems are called from the bodies of the services'
// functions (M.f(…) in an expression), compiled into the services, private (spec/christine.hpp).
christine : CHRISTINE_MODULE | 'christine' STRING ';' ;
// Poly-DECLARE: with `polyadic`, two steps of different threads that commute (both orders reach the
// same configuration) also happen together, as one step labelled by both constituents
concurrency : 'concurrency' ( 'polyadic' | 'interleaving' ) ';' ;

// ---------------------------------------------------------------- data types (tagged unions and tuples)

// A tagged union (its constructors: Type.Ctor, flattened tags) or a tuple type.  Usable in the
// variables of locations, the locals, parameters and results of the services' functions, and the
// fields of ontologies (an opaque STRING to the ontology's alignment, a structured value in records).
// The general inductive types of a Christine module (list, tree, …) are data types too.
typeDecl : 'type' ID '=' ( '|'? ctor ( '|' ctor )* | tupleType ) ';' ;
ctor     : ID ( '(' typeRef ( ',' typeRef )* ')' )? ;
typeRef  : nativeType | ID | tupleType ;
tupleType: '(' typeRef ( '*' typeRef )+ ')' ;

// ---------------------------------------------------------------- settings

embedding       : 'embedding' ( 'bigram' | 'numberbatch' STRING 'average'? ) ';' ;
tariff          : 'tariff' number 'per' 'step' ';' ;          // the fee of a certified step
threshold       : 'threshold' number ';' ;                    // the highest alignment cost a probe accepts
synchronisation : 'synchronisation' ( 'automatic' | 'none' ) ';' ;
// the numbers of INTEGER and DOUBLE: the machine's (64-bit integers, binary64), as the generated
// C++ holds them -- the default -- or the exact tower (unbounded integers, rationals)
arithmetic      : 'arithmetic' ( 'machine' | 'exact' ) ';' ;

// ---------------------------------------------------------------- ontologies (the barbara syntax)

ontology  : 'ontology' STRING '{' concept* '}' ;
concept   : 'concept' STRING '{' fieldDecl* '}' ;
fieldDecl : STRING ':' 'LIST'? ( nativeType | 'CONCEPT' STRING | ID ) ;   // ID: a data type
nativeType
    : 'STRING' | 'DOUBLE' | 'INTEGER' | 'BOOLEAN' | 'DATE' | 'YEAR' | 'MONTH' | 'DAY' | 'WEEK' ;

// ---------------------------------------------------------------- locations (ambients) and their variables

location : 'location' ID ( '{' variable* '}' | ';' ) ;
variable : 'var' ID ':' typeRef ( '=' ( number | dataValue ) )? ( 'in' interval )? 'exact'? ';' ;
// the initial value of a variable of a data type: a constructor applied to values, or a tuple
dataValue : ID '.' ID ( '(' dataArg ( ',' dataArg )* ')' )? | '(' dataArg ( ',' dataArg )+ ')' | '(' ')' ;
dataArg   : number | dataValue ;

interval : ( '[' | '(' ) bound ',' bound ( ']' | ')' ) ;
bound    : number | '-'? 'inf' ;
number   : '-'? NUMBER ;

// ---------------------------------------------------------------- services (microservices) and functions

service : 'service' ID 'at' ID ( 'ontology' STRING )? '{' member* '}' ;
member  : local | record | function ;
local   : 'local' ID ':' typeRef ';' ;
record  : 'record' ID ':' STRING ';' ;

function     : 'function' ID '(' parameters? ')' ( '->' typeRef )? contractItem* ( block | ';' ) ;   // ';': the API only, the body generated
parameters   : parameter ( ',' parameter )* ;
parameter    : ID ':' ( typeRef | 'concept' STRING ) ;
contractItem
    : 'requires' ID 'in' interval 'exact'? ';'
    | 'ensures' 'result' 'in' interval ';'
    | 'bounds' ID 'in' interval ';'
    ;

block : '{' statement* '}' ;
statement
    : 'skip' ';'
    | target ':=' ( expression | invocation ) ';'
    // a partial function's value and whether it was defined (the parser requires the application of
    // a partial function at the top, and ok tested by a condition of the function)
    | target ',' target ':=' expression ';'
    | invocation ';'
    | 'if' '(' condition ')' block ( 'else' block )?
    | 'while' '(' condition ')' block
    | 'atomic' block
    | 'return' expression ';'
    | 'match' expression '{' matchArm+ '}'   // over the tags of a data type (an if-chain of `is` tests)
    | 'unreachable' ';'                      // a trap: a case that cannot happen
    ;
matchArm   : ( ID '.' ID ( '(' ID ( ',' ID )* ')' )? | '_' ) '=>' block ;   // binds the fields to locals
target     : ID ( '.' ( ID | STRING | 'result' ) )* ;   // more than two parts, and user.result: in data conditions only
invocation
    : 'call' ID '.' ID '(' arguments? ')'          // a direct call
    | 'probe' STRING '(' namedArguments? ')'       // a call-like probe: discovered by alignment
    ;
arguments      : expression ( ',' expression )* ;
namedArguments : namedArgument ( ',' namedArgument )* ;
namedArgument  : ID '=' expression ;

condition   : conjunction ( '||' conjunction )* ;
conjunction : negation ( '&&' negation )* ;
negation    : '!' negation | comparison ;
comparison
    : 'true' | 'false'
    | expression ( '<' | '<=' | '==' | '!=' | '>=' | '>' ) expression
    | expression 'in' interval     // e in γ(I): the condition of the interval contracts (their Galois connection)
    | expression 'is' ID '.' ID    // the tag test of a data value
    | '(' condition ')'
    ;

expression : term ( ( '+' | '-' ) term )* ;
term       : factor ( ( '*' | '/' ) factor )* ;
factor     : '-' factor | NUMBER | ID ( '.' ID )* '(' arguments? ')' | target | '(' expression ')'
           | '(' expression ( ',' expression )+ ')' | '(' ')'      // a tuple, the unit
           | factor '.' NUMBER ;                                   // a projection (from 0)
// T.C(…) and T.C: the construction of a data value (ID '.' ID with or without arguments, resolved
// against the declared types)   // a function of the language, or of a Christine module

// ---------------------------------------------------------------- users' intents

// a user (a client: an ambient of its own) asking service.function on its data, waiting for the output
intent : 'intent' ID ':' ID ( '.' ID )? '(' ( number ( ',' number )* )? ')' ';' ;   // S.f, or an activity to place

// ---------------------------------------------------------------- desired pathways (after Chondamrongkul & Sun, SCP 2023)

// Each pathway is a formula of the logic below (the paper's LTLf requirements,
// in HML with the path modalities):
//   require A -> B      eventually <link A -> B> tt
//   forbid A -> B       always [link A -> B] ff        (and the connection is pruned before deployment)
//   disable C           always [call C] ff             (and every connection to C is pruned)
//   leadsto S -> T      always [call S] eventually <call T> tt
pathways : 'pathways' '{' pathway* '}' ;
pathway
    : 'require' endpoint '->' endpoint ';'
    | 'forbid' endpoint '->' endpoint ';'
    | 'disable' ID ';'
    | 'leadsto' endpoint '->' endpoint ';'
    ;
endpoint : ID ( '.' ID )? ;     // a service, a function S.f, or (as a caller) a user

// ---------------------------------------------------------------- properties (Hennessy-Milner logic on the runs of the intents)

// HML modulo the data, with the modalities of the paths (HML with recursion).
// { c }: the condition c holds in the configuration of the state, c on any
// variable of the orchestration -- Location.x, Service.x, Service.f.p,
// Service.record.Field, user.result, user.parameter (an undefined variable:
// the condition does not hold);
//   always φ = νX. φ ∧ [-]X,  possibly φ = μX. φ ∨ <->X,  eventually φ = μX. φ ∨ (<->tt ∧ [-]X)
property : 'property' ID ':' ( 'deadlockfree' | hml ) ';' ;
hml      : hmlAnd ( 'or' hmlAnd )* ;
hmlAnd   : hmlAtom ( 'and' hmlAtom )* ;
hmlAtom
    : 'tt' | 'ff'
    | '<' actions '>' hmlAtom
    | '<->' hmlAtom               // <-> as one token: the lexer reads "<->" so, not as '<' '->'
    | '[' actions ']' hmlAtom
    | ( 'always' | 'possibly' | 'eventually' ) hmlAtom
    | '{' condition '}'           // HML modulo the data: a condition on the variables of the whole orchestration
    | 'never' ( act | '{' condition '}' )   // always [a] { not c } (or [a] ff); never { c }: always { not c }
    | 'within_steps' '(' NUMBER ',' hml ')' // on every path, the formula within N steps
    | template=ID '(' act ( ',' act )* ( ',' NUMBER )? ')'   // a Declare clause (the template's name is checked;
                                    // also must_follow = Response, must_precede = Precedence,
                                    // mutually_exclusive = NotCoExistence, must_happen = Existence)
    | ID                          // a variable of an equations block
    | '(' hml ')'
    ;

// a Declare argument: an activity, and a condition on the configuration its step leads to (its payload)
act : actionSpec ( 'where' '{' condition '}' )? ;
// Declare templates (Bergami, GRADES-NDA 2023, Table 1): Init End Existence Absence Exactly Precedence
// ChainPrecedence Response ChainResponse RespExistence CoExistence Succession ChainSuccession AltResponse
// AltPrecedence Choice ExclChoice NotCoExistence NotSuccession.  Each is LTLf, translated into HML by
// p ↦ ∨_{a∋p}<a>tt, X φ ↦ <->T(φ), X̃ φ ↦ [-]T(φ), φ U ψ ↦ μZ.(T(ψ) ∨ (T(φ) ∧ <->Z)), φ R ψ ↦ νZ.(T(ψ) ∧ (T(φ) ∨ [-]Z)).

// ---------------------------------------------------------------- TBox (optional): the structure of the data

// Description-logic axioms over the concepts and fields of the flat ontologies (the fields are the roles;
// no classes are added to the ontologies), for what Declare and HML cannot say.  Reasoned about by finite
// model finding, in interpretations of at most `bound` individuals.
tbox   : 'tbox' ( 'bound' NUMBER )? '{' axiom* '}' ;
axiom
    : 'type' schemaName ( 'extends' schemaName )? ( '{' schemaField* '}' | ';' )   // schema style
    | 'disjoint' 'type' schemaName ( ',' schemaName )+ ';'
    | dlConcept 'sub' dlConcept ';'
    | dlConcept 'equiv' dlConcept ';'
    | 'disjoint' dlConcept ( ',' dlConcept )+ ';'
    | 'functional' dlRole ';'
    | 'irreflexive' dlRole ';'
    | 'disjointroles' dlRole ',' dlRole ';'
    | dlRole ( 'then' dlRole )* 'subrole' dlRole ';'        // role inclusion, role chain
    | 'key' STRING '(' dlRole ( ',' dlRole )* ')' ';'
    | 'entails' dlConcept 'sub' dlConcept ';'               // a question: checked
    | 'witness' dlConcept ';'                               // a question: a smallest model with an instance
    ;
// a field: typed (T sub only f . type), with [n..m] values (atleast n, atmost m), @unique (functional
// inverse f) and @key (key T (f, …))
schemaField : schemaName ':' ( nativeType | schemaName ) ( '[' NUMBER '.' '.' ( NUMBER | '*' ) ']' )? ( '@' ( 'key' | ID ) )* ';' ;
schemaName  : ID | STRING ;
dlRole    : 'inverse'? ( STRING | ID ) ;
dlConcept : dlAnd ( 'or' dlAnd )* ;
dlAnd     : dlAtom ( 'and' dlAtom )* ;
dlAtom
    : 'top' | 'bottom' | STRING | nativeType | ID
    | 'not' dlAtom
    | ( 'some' | 'only' ) dlRole '.' dlAtom
    | ( 'atleast' | 'atmost' | 'exactly' ) NUMBER dlRole ( '.' dlAtom )?
    | '{' dlLiteral ( ',' dlLiteral )* '}'                  // a data range of literals
    | '(' dlConcept ')'
    ;
dlLiteral : STRING | number ;

// ---------------------------------------------------------------- systems of HML equations

// The equations of all the blocks form one system, mutually recursive; the order is the priority of
// the fixpoints (the first equation is the outermost).  A property may mention their variables.
equations : 'equations' ID '{' equation+ '}' ;
equation  : ( 'mu' | 'nu' ) ID '=' hml ';' ;

// The graph of a formula (a property or a variable): its states are the formulas still to satisfy,
// its accepting states those where a trace may end; and traces of it (GRADES-NDA 2023: BoundedBFS,
// FastDepthGT), of length in the interval, with data satisfying the conditions of their steps.
generate  : 'generate' ID 'traces' NUMBER 'length' '[' NUMBER ',' NUMBER ']' ';' ;
actions : '-' | actionSpec ( ',' actionSpec )* ;
actionSpec
    : 'event' STRING                    // an event, e.g. "purchaser.done", "abort:…"
    | 'call' endpoint                   // the call of a function (S.f), or of any function of S
    | 'return' endpoint                 // its answer
    | 'link' endpoint '->' endpoint     // a call from a caller (service, function or user) to a callee
    | 'together' '(' actionSpec ( ',' actionSpec )+ ')'   // a polyadic step, a constituent for each
    | 'action' STRING                   // any action whose label contains the text
    ;

// ---------------------------------------------------------------- lexicon

// christine { … }: the module's text, up to the matching brace (Christine's comments and strings skipped)
CHRISTINE_MODULE : 'christine' [ \t\r\n]* CHRISTINE_BRACES ;
fragment CHRISTINE_BRACES : '{' ( CHRISTINE_BRACES | '(*' .*? '*)' | '"' ~["]* '"' | ~[{}] )* '}' ;
ID      : [a-zA-Z_] [a-zA-Z_0-9]* ;
NUMBER  : [0-9]+ ( '.' [0-9]+ )? ;
STRING  : '"' ( ~["\\] | '\\' ["\\] )* '"' ;
COMMENT : ( '//' ~[\r\n]* | '/*' .*? '*/' ) -> skip ;
WS      : [ \t\r\n]+ -> skip ;
