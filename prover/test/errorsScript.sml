(* The elaborator's errors. An error in a statement is reported at its clause's line; one in a proof, at its step.

   The elaborator's errors: each of these files is wrong, and must be refused at the right line, with a message that says why.
   Fails the build if any is accepted, or refused for another reason. *)
Theory errors
Ancestors
  machine
Libs
  fpElab

val cases = [
  ("< on words is refused, not guessed",
   "import machine;\ntheorem t(word64 a, word64 b)\n    ensures a < b or not (a < b)\n{ }\n",
   3, "could be signed or unsigned"),
  ("an unknown name",
   "import machine;\ntheorem t(num a)\n    ensures frobnicate(a) == a\n{ }\n",
   3, "unknown name frobnicate"),
  ("an argument of the wrong type",
   "import machine;\ntheorem t(prog p, num a)\n    ensures fetch(a, 0) == None\n{ }\n",
   3, "argument 1 of fetch is a num, but fetch needs a prog"),
  ("a number whose word size nothing fixes",
   "import machine;\ntheorem t(num a)\n    ensures to_num(to_word(a)) == a\n{ }\n",
   3, "cannot tell the type"),
  ("an error in a requires names that requires's line",
   "import machine;\ntheorem t(num a)\n    requires a == a\n    requires frobnicate(a)\n    ensures a == a\n{ }\n",
   4, "unknown name frobnicate"),
  ("a have exists cannot take a name already used",
   "import machine;\ntheorem t(num a)\n    ensures a == a\n{\n    have exists num a where a == 0    by simplify();\n}\n",
   5, "a is already a name here"),
  ("a parameter the statement does not use",
   "import machine;\ntheorem t(num a, num b)\n    ensures a == a\n{ }\n",
   2, "the parameter b is not used"),
  ("a step that does not prove what it says shows what is left",
   "import machine;\ntheorem t(num a, num b)\n    requires a < b\n    ensures a + 1 < b\n{\n    by simplify();\n}\n",
   6, "to show"),
  ("a have whose fact is wrong names its line",
   "import machine;\ntheorem t(num a)\n    ensures a <= a + 1\n{\n    have a == a + 1    by simplify();\n}\n",
   5, "have a == a + 1"),
  ("a fact that does not exist",
   "import machine;\ntheorem t(num a)\n    ensures a == a\n{\n    by simplify(no_such_fact);\n}\n",
   5, "no theorem or definition named no_such_fact"),
  ("a false example",
   "import machine;\nexample {\n    assert 1 + 1 == 3;\n}\n",
   3, "does not hold"),
  ("recursion that does not decrease",
   "import machine;\ntheorem t(num n)\n    decreases n\n    ensures n + 0 == n\n{\n    match (n) {\n        0 => { }\n        k + 1 => { t(k + 1); }\n    }\n}\n",
   8, "must pass k for n, one less"),
  ("a syntax error",
   "import machine;\ntheorem t(num a)\n    ensures a ==\n{ }\n",
   4, "expected an expression"),
  ("an arm for several cases names the case that failed",
   "import machine;\ntheorem t(option<num> x)\n    ensures x == None\n{\n    match (x) {\n        None | Some => { by simplify(); }\n    }\n}\n",
   6, "in the case Some(x')"),
  ("an arm cannot name a case of another type",
   "import machine;\ntheorem t(option<num> x)\n    ensures x == x\n{\n    match (x) {\n        None | Halt => { by simplify(); }\n        Some => { by simplify(); }\n    }\n}\n",
   5, "Halt is not a case of x"),
  ("a fact a by does not need",
   "import machine;\ntheorem t(num a)\n    ensures a + 0 == a\n{\n    by simplify(add_one);\n}\n",
   5, "add_one is not needed here"),
  ("a string where a number is needed",
   "import machine;\ntheorem t(num a)\n    ensures a == \"host\"\n{ }\n",
   3, "the string \"host\" cannot be a num"),
  ("a string that is not closed",
   "import machine;\ntheorem t(num a)\n    ensures a == \"host\n{ }\n",
   3, "a string ends on the line it starts"),
  ("a struct of no fields",
   "import machine;\nstruct empty { }\n",
   2, "the struct empty has no fields"),
  ("a theory's name for a constant it does not define",
   "import machine, list;\ntheorem t(num a)\n    ensures list.frobnicate(a) == a\n{ }\n",
   3, "the theory list defines no frobnicate"),
  ("a type given the wrong number of arguments",
   "import machine;\ntheorem t(prog<num> p)\n    ensures p == p\n{ }\n",
   2, "the type prog does not take 1 arguments"),
  ("unary - on what is neither an int nor a word",
   "import machine;\ntheorem t(bool b)\n    ensures -b == b\n{ }\n",
   3, "unary - is on int and on words"),
  ("at with no fact that holds for all values",
   "import machine;\ntheorem t(num a)\n    ensures a == a\n{\n    by at(0), simplify();\n}\n",
   5, "at: no fact here holds for all values"),
  ("a step that cannot close says what it needs",
   "import machine;\ntheorem t(num a, num b)\n    requires a < b\n    ensures a + 1 < b\n{\n    by simplify();\n}\n",
   6, "which is not among the facts here"),
  ("a have that is false says so",
   "import machine;\ntheorem t(num a)\n    ensures a <= a + 1\n{\n    have a == a + 1    by simplify();\n}\n",
   5, "this is false"),
  ("a block's end that does not follow says what it needs",
   "import machine;\ntheorem t(num a, num b)\n    requires a < b\n    ensures b < a\n{ }\n",
   2, "with the facts here, b < a simplifies to false"),
  ("apply of a fact that does not fit says what it concludes",
   "import machine;\ntheorem t(num a)\n    ensures a <= a + 1\n{\n    by apply(some_not_none);\n}\n",
   5, "apply some_not_none: what it concludes, Some(x) != None, does not match"),
  ("use that finds no proof says so",
   "import machine;\ntheorem t(num a, num b)\n    ensures a * b == b + a\n{\n    by use;\n}\n",
   5, "use found no proof from the facts here"),
  ("a program is parsed but not elaborated yet",
   "import machine;\nnum f(num a)\n    ensures result == a\n{\n    return a;\n}\n",
   2, "proofs about programs are not elaborated yet")
]

fun contains s sub = String.isSubstring sub s

fun run (what, src, line, sub) =
  (fpElab.load_source "case" src; raise Fail ("accepted, but should not be: " ^ what))
  handle fpElab.Failed (_, l, msg) =>
    if l = line andalso contains msg sub then print ("  refused  " ^ what ^ ", at line " ^ Int.toString l ^ "\n")
    else raise Fail (what ^ ": refused at line " ^ Int.toString l ^ " with\n" ^ msg ^ "\nbut expected line " ^
                     Int.toString line ^ " and a message containing: " ^ sub)

val _ = List.app run cases
val _ = print ("all " ^ Int.toString (length cases) ^ " wrong files refused, at the right line, for the right reason\n")
