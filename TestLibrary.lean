import Cjr
open Cjr Cjr.Cangjie Cjr.LinkedList Cjr.Evaluates

/-! Library emission: examples with app-owned types and host functions, and the
declarations which must be rejected. The native check is `tests/native_library.py`. -/

private def v := Expr.var
private def n (i : Int) : Expr := .val (.lit (.int i))
private def call (f : String) (args : List Expr) : Expr := .app (.var f) (.struct [] args)

/-- Keep the held report unless the reply answers the current request. The
reports belong to the application and are never inspected. -/
def latestBody : Expr :=
  .letE (some "current") (.structLoad (v "args") 0)
  (.letE (some "reply") (.structLoad (v "args") 1)
  (.letE (some "held") (.structLoad (v "args") 2)
  (.letE (some "fresh") (.structLoad (v "args") 3)
    (.ifE (.binOp .eq (v "current") (v "reply")) (v "fresh") (v "held")))))
def latestFn : Val := .recE none (some "args") latestBody
def latestCall (current reply : Int) (held fresh : Lit) : Expr :=
  .app (.val latestFn) (.val (.struct [.lit (.int current), .lit (.int reply), .lit held, .lit fresh]))

/-- Correct for every pair of opaque handles. -/
theorem latest_correct (current reply : Int) (held fresh : Lit) (s : State) :
    Evaluates (latestCall current reply held fresh) s (.lit (if current = reply then fresh else held)) s := by
  apply Steps.cons (show Step (latestCall current reply held fresh) s
    (substBinder (some "args") (.struct [.lit (.int current), .lit (.int reply), .lit held, .lit fresh]) latestBody) s from rfl)
  apply Evaluates.letE (struct_field _ (i := 0) (by rfl) s)
  apply Evaluates.letE (struct_field _ (i := 1) (by rfl) s)
  apply Evaluates.letE (struct_field _ (i := 2) (by rfl) s)
  apply Evaluates.letE (struct_field _ (i := 3) (by rfl) s)
  have test : Evaluates (.binOp .eq (.val (.lit (.int current))) (.val (.lit (.int reply)))) s
      (.lit (.bool (decide (current = reply)))) s :=
    binop (value _ _) (value _ _) (by change some (Val.lit (.bool (current == reply))) = _; congr 3)
  by_cases h : current = reply
  · rw [if_pos h]; exact Evaluates.if_true (by simpa [h] using test) (value _ _)
  · rw [if_neg h]; exact Evaluates.if_false (by simpa [h] using test) (value _ _)

/-- Application types, imported types and a host call. -/
def reports : Library := {
  package := "demo.reports"
  imports := ["std.collection.ArrayList"]
  exports := ["latestReport", "announce"]
  hosts := ["hostShow"]
  opaqueTypes := ["Report", "ArrayList"]
  prog := { fns := [
    { name := "latestReport", arg := some "args", body := latestBody,
      tys := ["Int64", "Int64", "Option<Report>", "Option<Report>"], ret := "Option<Report>" },
    { name := "announce", arg := some "args", tys := ["ArrayList<Report>", "Int64"], ret := "Int64",
      body := .letE (some "list") (.structLoad (v "args") 0)
        (.letE (some "count") (.structLoad (v "args") 1)
          (.seq (call "hostShow" [v "list", v "count"]) (.binOp .plus (v "count") (n 1)))) }] } }

/-- The verified linked list, exported with its class. -/
def lists : Library := {
  package := "demo.reports"
  exports := ["ListNode"] ++ Cjr.LinkedList.program.fns.map (·.name)
  prog := { Cjr.LinkedList.program with main := .val (.lit .unit) } }

/-- Raw memory stays inside the library. -/
def cells : Library := {
  package := "demo.cells"
  exports := ["roundTrip"]
  prog := { fns := [{
    name := "roundTrip"
    arg := some "x"
    tys := ["Int64"]
    ret := "Int64"
    body := .letE (some "p") (.alloc (n 1)) (.seq (.store (v "p") (v "x"))
      (.letE (some "r") (.load (v "p")) (.seq (.free (v "p")) (v "r")))) }] } }

/-- Native constructors are host functions too, and text constants become literals. -/
def labels : Library := {
  package := "demo.labels"
  exports := ["label"]
  hosts := ["Some", "None"]
  opaqueTypes := ["String"]
  strings := [("calm", "calm"), ("odd", "a \"quoted\" \\ ${price}")]
  prog := { fns := [{
    name := "label"
    arg := some "code"
    tys := ["Int64"]
    ret := "Option<String>"
    body := .ifE (.binOp .eq (v "code") (n 0)) (call "Some" [v "calm"])
      (.ifE (.binOp .eq (v "code") (n 1)) (call "Some" [v "odd"]) (v "None")) }] } }

def main (args : List String) : IO Unit := do
  let out := args.headD ".lake/library-output"
  IO.FS.createDirAll out
  let contains := fun (s t : String) => (s.splitOn t).length > 1
  let check := fun (name : String) (ok : Bool) =>
    unless ok do throw (IO.userError ("Library regression failed: " ++ name))
  let source := fun (name : String) (l : Library) => do
    match emitLibrary l with
    | .ok s => IO.FS.writeFile (out ++ "/" ++ name ++ ".cj") s; pure s
    | .error es => throw (IO.userError s!"{name}: {es}")
  let r ← source "reports" reports
  let l ← source "lists" lists
  let c ← source "cells" cells
  let t ← source "labels" labels
  check "literals" (contains t "Some(\"calm\")" && contains t "Some(\"a \\\"quoted\\\" \\\\ \\${price}\")")
  let golden ← IO.FS.readFile "tests/library/reports.cj"
  check "reports golden" (r == golden)
  for (name, s) in [("reports", r), ("lists", l), ("cells", c)] do
    check (name ++ " has no entry point") (!contains s "main(")
  check "unused allocator omitted" (!contains r "foreign" && !contains l "foreign")
  check "used allocator declared" (contains c "foreign func calloc")
  check "exported class" (contains l "public class ListNode")
  let rejects := fun (name message : String) (l : Library) =>
    match emitLibrary l with
    | .ok _ => throw (IO.userError ("Library accepted: " ++ name))
    | .error es => check (name ++ s!" reports its reason, got {es}") (es.any (contains · message))
  rejects "undeclared host" "undeclared name in announce: hostShow" {reports with hosts := []}
  rejects "undeclared type" "undeclared type: Report" {reports with opaqueTypes := ["ArrayList"]}
  rejects "narrow integer" "undeclared type: Int32" {reports with prog := {fns := [
    {name := "latestReport", arg := some "x", tys := ["Int32"], ret := "Int32", body := v "x"},
    {name := "announce", body := n 1, ret := "Int64"}]}}
  rejects "unknown export" "unknown export: missing" {reports with exports := ["missing"]}
  rejects "no exports" "exports at least one" {reports with exports := []}
  rejects "duplicate export" "duplicate name" {cells with exports := ["roundTrip", "roundTrip"]}
  rejects "shadowed host" "also defined here" {reports with hosts := ["hostShow", "announce"]}
  rejects "internal type in public signature" "exposes unexported type: ListNode" {lists with exports := ["length"]}
  rejects "undeclared string" "undeclared name in label: odd" {labels with strings := [("calm", "calm")]}
  rejects "control character" "control character" {labels with strings := [("calm", "a\nb"), ("odd", "")]}
  rejects "string clash" "already used" {labels with strings := [("calm", ""), ("odd", ""), ("Some", "")]}
  rejects "entry point" "no main expression" {cells with prog := {cells.prog with main := n 1}}
  for p in ["", "a..b", "a b", "class.x"] do rejects ("package " ++ p) "invalid package name" {cells with package := p}
  for i in ["a", "a.b; main()", "a.{B, }", "a.b.*\nimport c.d"] do
    rejects ("import " ++ i) "invalid import" {cells with imports := [i]}
  rejects "native option" "native options are unavailable" {lists with prog := {lists.prog with
    structs := [⟨"MaybeNode", [("some", "Bool"), ("value", "ListNode")]⟩], nativeOptions := [("MaybeNode", "ListNode")]}}
  rejects "unsupported term" "unsupported" {cells with prog := {fns := [
    {name := "roundTrip", arg := some "x", tys := ["Int64"], ret := "Int64", body := .stackLoad (v "x")}]}}
  rejects "inherited program checks" "arity" {cells with prog := {fns := [
    {name := "roundTrip", arg := some "x", ret := "Int64", body := v "x"}]}}
  -- Binding forms do not leak names, and unbound occurrences are found beneath them.
  check "free names" (freeNames [] (.letE (some "a") (v "b") (.seq (.recE (some "f") (some "x")
    (.app (v "f") (.binOp .plus (v "x") (v "a")))) (.tryE (v "c") [.handler [] (some "e") (v "e")] (some (v "e"))))) == ["b", "c", "e"])
  IO.println "Library checks passed: four emitted files, one golden and every rejection."
