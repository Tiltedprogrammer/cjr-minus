import Cjr
open Cjr Cjr.Cangjie
open Cjr.Examples (int)

private def check (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError ("Printer regression failed: " ++ name))
private def eq (name got expected : String) : IO Unit := do
  unless got == expected do
    throw (IO.userError s!"{name}\nEXPECTED:\n{expected}\nGOT:\n{got}")
private def rejects (name : String) (p : Prog) : IO Unit :=
  check name (match emit p with | .error _ => true | .ok _ => false)
private def withoutBanner (s : String) : String := String.intercalate "\n" ((s.splitOn "\n").drop 1)

/-! Terms whose meaning the printer's rewrites would change. The model's result is
checked here. The comment gives what cjc 1.1.3 returned before they were refused. -/
namespace Rewrites
private def v := Expr.var
private def bind (x : String) (a b : Expr) : Expr := .letE (some x) a b
private def closure (x : String) (body : Expr) : Expr := .val (.recE none (some x) body)
private def thunk (body : Expr) : Expr := .val (.recE none none body)
private def force (f : Expr) : Expr := .app f (.val (.lit .unit))
private def pack (es : List Expr) : Expr := .struct [] es
private def plus (a b : Expr) : Expr := .binOp .plus a b
private def fn (name arg : String) (body : Expr) (tys : List String := ["Int64"]) : Fn :=
  {name, arg := some arg, body, tys, ret := "Int64"}
private def const (name : String) (body : Expr) : Fn := {name, body, ret := "Int64"}
private def arg (i : Nat) : Expr := .structLoad (v "args") i
private def two := ["Int64", "Int64"]
private def firstBody := bind "a" (arg 0) (bind "b" (arg 1) (v "a"))
private def first := closure "args" firstBody
private def firstFn := fn "first" "args" firstBody two
private def forceBody := bind "g" (arg 0) (bind "b" (arg 1) (force (v "g")))
private def incBody := plus (v "x") (int 1)
private def yes : Expr := .binOp .eq (int 1) (int 1)
private def secondBody := bind "second" (arg 1) (bind "first" (arg 0) (v "second"))

/-- Both checked entry points give the reason. -/
private def refuses (name reason : String) (p : Prog) : IO Unit := do
  let library : Library := {package := "a.b", exports := p.fns.take 1 |>.map (fun k => k.owner.getD k.name), prog := {p with main := .val (.lit .unit)}}
  for result in [emit p, emitLibrary library] do
    match result with
    | .ok s => throw (IO.userError s!"Printer accepted: {name}\n{s}")
    | .error es => check (name ++ s!" reports its reason, got {es}") (es.any (fun e => (e.splitOn reason).length > 1))
private def accepts (name : String) (p : Prog) : IO Unit :=
  match emit p with
  | .ok _ => pure ()
  | .error es => throw (IO.userError s!"Printer rejected: {name}: {es}")
private def returns (name : String) (e : Expr) (expected : Int) : IO Unit :=
  check (name ++ " in the model") (match run 200 e stateInit with
    | .done (.lit (.int i)) _ => i == expected
    | _ => false)
/-- `go` has the given body, next to the functions it uses. -/
private def wrong (name reason : String) (fns : List Fn) (body : Expr) (model : Int) : IO Unit := do
  returns name body model
  refuses name reason {fns := fns ++ [const "go" body]}

def test : IO Unit := do
  returns "parameters out of order" (.app (closure "args" secondBody) (.val (.struct [.lit (.int 10), .lit (.int 20)]))) 20
  refuses "parameters out of order" "in order" {fns := [fn "f" "args" secondBody two]} -- 10
  for (name, reason, body) in [
    ("skipped field", "in order", bind "a" (arg 0) (bind "c" (arg 2) (v "c"))),
    ("field read twice", "in order", bind "a" (arg 0) (bind "b" (arg 0) (v "b"))),
    ("projection of a projection", "after its fields", bind "args" (arg 0) (bind "b" (arg 1) (v "b"))),
    ("late projection", "after its fields", bind "a" (arg 0) (bind "b" (v "a") (bind "c" (arg 1) (v "c"))))] do
    refuses name reason {fns := [fn "f" "args" body two]}
  accepts "pack name reused for the last field" {fns := [fn "f" "args" (bind "a" (arg 0) (bind "args" (arg 1) (v "args"))) two]}
  refuses "receiver out of order" "in order" {classes := [⟨"Box", [("value", "Int64")]⟩], fns := [
    {fn "f" "args" (bind "n" (arg 1) (bind "self" (arg 0) (v "n"))) with owner := some "Box"}]}

  let assign := Expr.assign "cell" (int 5)
  wrong "unused pack with an effect" "effects or change" [] -- 1
    (.varBind "cell" (int 1) (bind "p" (pack [assign, int 2]) (v "cell"))) 5
  wrong "element assigned before use" "effects or change" [firstFn] -- 5
    (.varBind "cell" (int 1) (bind "p" (pack [v "cell", int 2]) (.seq assign (.app first (v "p"))))) 1
  let bump := Expr.seq (.assign "cell" (plus (v "cell") (int 1))) (v "cell")
  wrong "repeated effect" "effects or change" [firstFn] -- 3
    (.varBind "cell" (int 1) (bind "p" (pack [bump, int 2]) (bind "y" (.app first (v "p")) (.app first (v "p"))))) 2
  wrong "hidden element" "name is hidden: x" [firstFn] -- 9
    (bind "x" (int 1) (bind "p" (pack [v "x", int 2]) (.ifE yes (bind "x" (int 9) (.app first (v "p"))) (v "x")))) 1
  wrong "hidden capture" "name is hidden: x" [fn "call" "args" forceBody ["() -> Int64", "Int64"]] -- 9
    (bind "x" (int 1) (bind "p" (pack [thunk (v "x"), int 2]) (.ifE yes (bind "x" (int 9) (.app (closure "args" forceBody) (v "p"))) (v "x")))) 1
  wrong "names printed alike" "printed alike: self" [firstFn] -- 9
    (bind "this" (int 1) (bind "p" (pack [v "this", int 2]) (.ifE yes (bind "self" (int 9) (.app first (v "p"))) (v "this")))) 1
  wrong "name left in scope" "next statement: x" [] -- 9
    (bind "x" (int 1) (.ifE yes (.seq (bind "x" (int 9) (v "x")) (v "x")) (int 0))) 1
  refuses "pack used as a value" "only be passed to calls" {fns := [firstFn, const "go" (bind "p" (pack [int 1, int 2]) (.structLoad (v "p") 0))]}
  accepts "pack used by the next call" {fns := [firstFn, const "go" (.varBind "i" (int 1)
    (bind "p" (pack [plus (v "i") (int 1), v "i"]) (bind "y" (.app first (v "p")) (.seq (.assign "i" (v "y")) (v "i")))))]}
  accepts "constant pack used twice" {fns := [firstFn, fn "f" "x"
    (bind "p" (pack [v "x", int 2]) (bind "y" (.app first (v "p")) (.app first (v "p"))))]}
  accepts "harmless hiding" {fns := [const "go" (bind "x" (int 1) (.ifE yes (bind "x" (int 2) (v "x")) (v "x")))]}

  wrong "another parameter name" "another parameter name" [fn "inc" "x" incBody] -- 101
    (bind "x" (int 7) (.app (closure "y" incBody) (int 100))) 8
  refuses "another recursive name" "another recursive name" {fns := [fn "loop" "x" (.app (v "other") (v "x")),
    fn "f" "x" (.app (.val (.recE (some "other") (some "x") (.app (v "other") (v "x")))) (v "x"))]}
  -- 7: the local name is called instead of the function.
  let hides := bind "inc" (v "input") (.app (closure "x" incBody) (int 7))
  returns "local name of a function" (.app (closure "input" hides) (closure "z" (v "z"))) 8
  refuses "local name of a function" "used outside the function: inc" {fns := [fn "inc" "x" incBody, fn "go" "input" hides ["(Int64) -> Int64"]]}
  -- 100: `probe` calls `helper`, which calls the outer `source`.
  returns "parameter name of a function" (.app (closure "source" (force (v "source"))) (thunk (int 7))) 7
  refuses "parameter name of a function" "used outside the function: source" {fns := [const "source" (int 100),
    const "helper" (force (v "source")), fn "probe" "source" (force (v "source")) ["() -> Int64"]]}
  accepts "alias with the name of its function" {fns := [fn "inc" "x" incBody,
    const "go" (bind "inc" (.recE none (some "x") incBody) (.app (v "inc") (int 1)))]}

  wrong "equal constants" "same body: one, uno" [const "one" (int 1), const "uno" (int 1)] (int 1) 1 -- StackOverflowError
  accepts "different constants" {fns := [const "one" (int 1), const "two" (int 2)]}
  let pair : Decl := ⟨"Box", [("a", "Int64"), ("b", "Int64")]⟩
  let pickBody (i : Nat) := Expr.fieldLoad (v "x") i
  let picked := bind "alias" (.recE none (some "x") (pickBody 1)) (.app (v "alias") (.new [] [int 1, int 2]))
  returns "function and method share a name" picked 2
  refuses "function and method share a name" "share a name: pick" {classes := [pair], fns := [ -- 1
    {fn "pick" "x" (pickBody 0) [] with owner := some "Box"}, fn "pick" "x" (pickBody 1) ["Box"], const "go" picked]}
  refuses "outside name is a member" "outside the class: a" {classes := [pair], fns := [
    {fn "pick" "x" (.app (v "a") (v "x")) [] with owner := some "Box"}]}
  -- 7: the method calls its field `inc` instead of the function.
  let called := Expr.app (closure "x" incBody) (int 7)
  returns "rewritten call in a method" (bind "box" (.new [] [closure "z" (v "z")]) (.app (closure "self" called) (v "box"))) 8
  refuses "rewritten call in a method" "outside the class: inc" {classes := [⟨"Box", [("inc", "(Int64) -> Int64")]⟩], fns := [
    {fn "go" "self" called [] with owner := some "Box"}, fn "inc" "x" incBody]}
  -- 9: the recursive name binds before the parameter, so the argument is not returned.
  let both : Expr := .val (.recE (some "x") (some "x") (v "x"))
  let data := fun x => Expr.fieldLoad (v x) 0
  let cell : Prog := {classes := [⟨"Cell", [("data", "Int64")]⟩]}
  let unused := bind "cell" (.new [] [int 1]) (.seq (.app (.app both
    (thunk (.seq (.fieldStore (v "cell") 0 (int 9)) (int 0)))) (.val (.lit .unit))) (data "cell"))
  returns "recursive name equal to the parameter" unused 1
  refuses "recursive name equal to the parameter" "another recursive name" {cell with fns := [
    {fn "pick" "x" (v "x") ["() -> Int64"] with ret := "() -> Int64"}, const "go" unused]}
  -- 99: `read` is the field of `Other`, not the method of `Cell`.
  let read := bind "cb" (closure "obj" (data "obj")) (.app (v "cb") (.new [] [int 8]))
  returns "method as a value" read 8
  refuses "method as a value" "outside the class: read" {classes := [⟨"Cell", [("data", "Int64")]⟩, ⟨"Other", [("n", "Int64"), ("read", "(Cell) -> Int64")]⟩], fns := [
    {fn "read" "obj" (data "obj") [] with owner := some "Cell"}, {fn "invoke" "self" read [] with owner := some "Other"}]}
  -- 91: the value is stored in `other`.
  let store := fun (first value : Expr) => bind "old" (.new [] [int 1]) (bind "other" (.new [] [int 2])
    (.varBind "cur" (v "old") (.seq first (.seq (.fieldStore (v "cur") 0 value)
      (plus (data "old") (.binOp .mul (int 10) (data "other")))))))
  let move := Expr.seq (.assign "cur" (v "other")) (int 9)
  returns "object reassigned by its value" (store (int 0) move) 29
  refuses "object reassigned by its value" "reassigned while" {cell with fns := [const "go" (store (int 0) move)]}
  refuses "object reassigned by a call" "reassigned while" {cell with fns := [const "go"
    (store (int 0) (.app (.recE none none move) (.val (.lit .unit))))]}
  accepts "object reassigned before" {cell with fns := [const "go" (store (.assign "cur" (v "other")) (int 9))]}
  -- 2: `sample.f0` is the second field.
  refuses "misleading field name" "another position: Sample.f0" {classes := [⟨"Sample", [("tag", "Int64"), ("f0", "Int64")]⟩], fns := [
    {const "mkSample" (.new [] [int 1, int 2]) with ret := "Sample"}]}
end Rewrites

def main (args : List String) : IO Unit := do
  Rewrites.test
  let outDir := args.headD ".lake/printer-output"
  IO.FS.createDirAll outDir
  for (name, p) in Cjr.Cangjie.Examples.upstream do
    let golden ← IO.FS.readFile ("tests/golden/" ++ name ++ ".cj")
    eq ("upstream golden: " ++ name) (withoutBanner (printProg p)) (withoutBanner golden)
  for (name, p) in Cjr.Cangjie.Examples.programs do
    let source ← match emit p with
      | .ok s => pure s
      | .error es => throw (IO.userError s!"{name}: {es}")
    IO.FS.writeFile (outDir ++ "/" ++ name ++ ".cj") source
  let env : Env := {}
  eq "Int64 minimum" (lit (.int (-9223372036854775808))) "-9223372036854775808"
  eq "Int64 maximum" (lit (.int 9223372036854775807)) "9223372036854775807"
  eq "float" (lit (.float (-4))) "-4.0"
  eq "null" (lit .null) "CPointer<Int64>()"
  eq "keyword" (ex env "" (.var "this")) "self"
  eq "keyword let" (ex env "" (.var "let")) "let_"
  eq "receiver" (ex {env with this := some "self"} "" (.var "self")) "this"
  eq "anonymous closure" (ex env "" (.recE none (some "x") (.binOp .plus (.var "x") (int 1)))) "{ x => x + 1 }"
  eq "closure value" (exv env "" (.recE none none (int 2))) "{ _ => 2 }"
  eq "binop parentheses" (ex env "" (.binOp .mul (.binOp .plus (int 1) (int 2)) (int 3))) "(1 + 2) * 3"
  eq "compact conditional" (ex env "" (.ifE (.val (.lit (.bool true))) (int 1) (int 2))) "if (true) { 1 } else { 2 }"
  eq "offset load" (ex env "" (.load (.offset (.var "p") (.binOp .plus (int 1) (int 2))))) "unsafe { (p + (1 + 2)).read() }"
  eq "offset store" (ex env "" (.store (.offset (.var "p") (int 2)) (int 7))) "unsafe { (p + 2).write(7) }"
  eq "tuple fallback" (exv env "" (.struct [.lit (.int 1), .lit (.int 2)])) "(1, 2)"
  eq "indexed struct" (ex env "" (.structLoad (.var "p") 2)) "p[2]"
  eq "fallback object field" (ex env "" (.fieldLoad (.var "o") 2)) "o.f2"
  eq "anonymous let" (ex env "" (.letE none (int 1) (int 2))) "1\n2"
  let statements := .letE (some "x") (int 1) (.var "x")
  eq "block argument" (ex env "" (.app (.var "f") statements)) "f({ =>\n    let x = 1\n    x\n}())"
  for (name, term) in [
    ("raw literal", Expr.val (.lit (.ptr 5))),
    ("object literal", .val (.lit (.obj 5))),
    ("slot literal", .val (.lit (.stack 5))),
    ("pop", .pop ⟨0⟩ (int 1)), ("stack load", .stackLoad (.var "x")),
    ("stack assign", .stackAssign (.var "x") (int 1)),
    ("stack field", .stackFieldStore (.var "x") 0 (int 1)),
    ("unknown layout", .new [] []),
    ("recursive closure", .recE (some "f") (some "x") (.var "x")),
    ("recursive closure value", .val (.recE (some "f") (some "x") (.var "x")))] do
    rejects name {main := term}
  rejects "signature arity" {fns := [{name := "f", arg := some "x", body := .var "x"}]}
  rejects "duplicate layout" {classes := [Cjr.Cangjie.Examples.boxC, Cjr.Cangjie.Examples.boxC]}
  rejects "unknown owner" {fns := [{name := "f", owner := some "Missing", arg := some "x", body := int 1}]}
  rejects "invalid function name" {fns := [{name := "main", body := int 1}]}
  rejects "invalid field" {classes := [⟨"Box", [("let", "Int64")]⟩]}
  -- Structural equality drives named-function recognition, not just constructor tags.
  check "structural inequality" (!(Cjr.Cangjie.Examples.binaryBody .mul == Cjr.Cangjie.Examples.binaryBody .div))
  let renamed := renamePtr 4 "p" (.store (.val (.lit (.ptr 4))) (int 2))
  eq "placeholder rename" (ex env "" renamed) "unsafe { p.write(2) }"
  check "rename leaves aggregate values intact"
    (renamePtr 4 "p" (.val (.struct [.lit (.ptr 4)])) == .val (.struct [.lit (.ptr 4)]))
  let copyLoop : Expr := .whileE (.var "cond") (.var "body")
  let copyBody : Expr := .varBind "i" (int 0) copyLoop
  let rules : CopyRules := {methods := [copyBody], loop := some copyLoop}
  let copyProg : Prog := {fns := [{name := "copy", body := copyBody}]}
  check "copy disabled by default" (!((printProg copyProg).splitOn "memmove").length > 1)
  check "copy exact opt-in" (((printProgWith rules copyProg).splitOn "memmove").length == 3)
  check "copy body match required" (!((printProgWith {rules with methods := []} copyProg).splitOn "memmove").length > 1)
  IO.println "Printer checks passed: 8 upstream goldens, 14 emitted programs, literals, layouts, calls, unsupported forms, unsafe rewrites, metadata, and opt-in copy policy."
