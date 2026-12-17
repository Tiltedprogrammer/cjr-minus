import Cjr.Cangjie.Emit

/-! Emission of a program as one file of an existing Cangjie package.

A standalone program supplies its own entry point. A library is called by
hand-written Cangjie, and may call back into it through *host functions*: free
names which CJR− gives no meaning, resolved by the native compiler. Both the
host functions and the native types a library treats as opaque are declared
here, so that nothing outside the model enters the generated file unnoticed. -/
namespace Cjr.Cangjie

structure Library where
  /-- Dotted package name, such as `app.weather_models`. -/
  package : String
  /-- Import paths without the keyword, such as `app.foundation.PlaceInfo`. -/
  imports : List String := []
  /-- Functions and layouts visible outside the package. -/
  exports : List String
  /-- Functions supplied by hand-written Cangjie. -/
  hosts : List String := []
  /-- Native types which the program passes around but does not interpret. -/
  opaqueTypes : List String := []
  /-- Named text constants. A program mentions the name; the emitted source has the literal. -/
  strings : List (String × String) := []
  prog : Prog
  deriving Repr

/-- Give the declared outside names a meaning. Theorems about a library quantify
over `outside` and assume what they need of each host function, so a host
contract is an explicit hypothesis. -/
def link (outside : String → Val) (names : List String) (e : Expr) : Expr :=
  names.foldl (fun e x => substitute x (.immutable (outside x)) e) e
def Library.outsideNames (l : Library) : List String := l.hosts ++ l.strings.map Prod.fst

/-- A Cangjie literal, when the text has no control characters. -/
def stringLiteral (s : String) : Option String :=
  if s.toList.any (fun c => c.toNat < 32 || c.toNat == 127) then none
  else some ("\"" ++ String.join (s.toList.map fun c =>
    if c == '"' || c == '\\' || c == '$' then "\\" ++ c.toString else c.toString) ++ "\"")

mutual
/-- Names a term refers to but does not bind, in order of appearance. -/
def freeNames (bound : List String) (e : Expr) : List String :=
  match e with
  | .val v => freeNamesVal bound v
  | .var x => if bound.contains x then [] else [x]
  | .recE f x body => freeNames (f.toList ++ x.toList ++ bound) body
  | .letE x a b => freeNames bound a ++ freeNames (x.toList ++ bound) b
  | .varBind x a b => freeNames bound a ++ freeNames (x :: bound) b
  | .assign x a | .structStore x _ a =>
    (if bound.contains x then [] else [x]) ++ freeNames bound a
  | .pop _ a | .stackLoad a | .alloc a | .free a | .load a | .structLoad a _ | .fieldLoad a _ |
      .throwE a | .spawn a | .unlockE a | .get a | .lockE a none => freeNames bound a
  | .app a b | .stackAssign a b | .stackFieldStore a _ b | .whileE a b | .seq a b | .binOp _ a b |
      .store a b | .offset a b | .fieldStore a _ b | .lockE a (some b) =>
      freeNames bound a ++ freeNames bound b
  | .ifE a b c => freeNames bound a ++ freeNames bound b ++ freeNames bound c
  | .struct vs es | .new vs es => freeNamesVals bound vs ++ freeNamesExprs bound es
  | .exceptionNew _ | .mutexNew => []
  | .tryE body hs none => freeNames bound body ++ freeNamesCatches bound hs
  | .tryE body hs (some cleanup) =>
      freeNames bound body ++ freeNamesCatches bound hs ++ freeNames bound cleanup
termination_by sizeOf e
def freeNamesVal (bound : List String) (v : Val) : List String :=
  match v with
  | .lit _ => []
  | .recE f x body => freeNames (f.toList ++ x.toList ++ bound) body
  | .struct vs => freeNamesVals bound vs
termination_by sizeOf v
def freeNamesVals (bound : List String) (vs : List Val) : List String :=
  match vs with
  | [] => []
  | v :: vs => freeNamesVal bound v ++ freeNamesVals bound vs
termination_by sizeOf vs
def freeNamesExprs (bound : List String) (es : List Expr) : List String :=
  match es with
  | [] => []
  | e :: es => freeNames bound e ++ freeNamesExprs bound es
termination_by sizeOf es
def freeNamesCatches (bound : List String) (hs : List Catch) : List String :=
  match hs with
  | [] => []
  | .handler _ x body :: hs => freeNames (x.toList ++ bound) body ++ freeNamesCatches bound hs
termination_by sizeOf hs
end

/-- Types whose native meaning agrees with the model, up to integer range. -/
def modelledTypes : List String :=
  ["Int64", "Bool", "Unit", "CPointer", "Option", "Future", "Mutex", "Exception",
   Exceptions.illegalSynchronization]

private def typeNames (t : String) : List String := (sourceNames t).filter (!·.isEmpty)

private def packagePath (s : String) : Bool := (s.splitOn ".").all identifier

/-- `a.b.C`, `a.b.*` or `a.b.{C, D}`. -/
private def importPath (s : String) : Bool :=
  match (s.splitOn ".").reverse with
  | last :: path@(_ :: _) => path.all identifier &&
    (last == "*" || identifier last ||
      (last.startsWith "{" && last.endsWith "}" &&
        (((last.drop 1).dropRight 1).splitOn ",").all (fun n => identifier n.trim)))
  | _ => false

def checkLibrary (l : Library) : List String := Id.run do
  let p := l.prog
  let functions := (p.fns.filter (·.owner.isNone)).map (·.name)
  let layouts := (p.classes ++ p.structs).filter (fun d => (assoc d.name p.nativeOptions).isNone)
  let types := layouts.map Decl.name ++ p.exceptionTypes.map (·.name)
  let mut errors := checkProg p
  if !packagePath l.package then errors := errors ++ ["invalid package name: " ++ l.package]
  for i in l.imports do
    if !importPath i then errors := errors ++ ["invalid import: " ++ i]
  if p.main != .val (.lit .unit) then errors := errors ++ ["a library has no main expression"]
  if l.exports.isEmpty then errors := errors ++ ["a library exports at least one name"]
  errors := errors ++ duplicates l.exports ++ duplicates l.hosts
  for n in l.exports do
    if !(functions ++ types).contains n then errors := errors ++ ["unknown export: " ++ n]
  for n in l.hosts do
    if !identifier (sanitize n) || sanitize n != n then errors := errors ++ ["invalid host function name: " ++ n]
    if (functions ++ types).contains n then errors := errors ++ ["host function is also defined here: " ++ n]
  errors := errors ++ duplicates (l.strings.map Prod.fst)
  for (n,text) in l.strings do
    if !identifier (sanitize n) || sanitize n != n then errors := errors ++ ["invalid string name: " ++ n]
    if (functions ++ types ++ l.hosts).contains n then errors := errors ++ ["string name is already used: " ++ n]
    if (stringLiteral text).isNone then errors := errors ++ ["control character in string: " ++ n]
  -- Every name outside the model is declared.
  for k in p.fns do
    for x in (freeNames k.arg.toList k.body).eraseDups do
      if !(functions ++ l.outsideNames).contains x then
        errors := errors ++ ["undeclared name in " ++ k.name ++ ": " ++ x]
  let signature := fun (k : Fn) => (k.ret :: k.tys).flatMap typeNames
  let fields := fun (d : Decl) => d.fields.flatMap (fun f => typeNames f.2)
  let optionNames := p.nativeOptions.map Prod.fst
  for t in (p.fns.flatMap signature ++ (p.classes ++ p.structs).flatMap fields).eraseDups do
    if !(modelledTypes ++ optionNames ++ types ++ l.opaqueTypes).contains t then
      errors := errors ++ ["undeclared type: " ++ t]
  -- Cangjie rejects a public declaration which mentions an internal type.
  let payloads := fun t => (assoc t p.nativeOptions).getD t
  let visible := fun (owner : String) (mentioned : List String) =>
    ((mentioned.map payloads).eraseDups.filter (fun t => types.contains t && !l.exports.contains t)).map
      (fun t => "export " ++ owner ++ " exposes unexported type: " ++ t)
  for k in p.fns do
    if l.exports.contains (k.owner.getD k.name) then errors := errors ++ visible k.name (signature k)
  for d in layouts do
    if l.exports.contains d.name then errors := errors ++ visible d.name (fields d)
  for d in p.exceptionTypes do
    if l.exports.contains d.name then errors := errors ++ visible d.name [d.parent]
  return errors

/-- Checked emission of a library file. It has no entry point, and declares the C
allocator only when the program uses it. Cangjie allows one such declaration per
package, so at most one generated file of a package can use raw memory. -/
def emitLibrary (l : Library) (rules : CopyRules := {}) : Except (List String) String :=
  let p := l.prog
  let copies := if p.fns.any (fun k => bulkCopyMethod rules k.body) then ["bulk copies are unavailable in a library"] else []
  let literals := l.strings.filterMap (fun (n,text) => (stringLiteral text).map (n, ·))
  let env := {progEnv true rules p with aliases := literals}
  let body := printDefinitions env p (fun n => if l.exports.contains n then "public " else "")
  let imports := (if needsSync body then ["std.sync.*"] else []) ++ l.imports
  let source := banner ++ "package " ++ l.package ++ nl ++
    (if imports.isEmpty then "" else nl ++ catAll (imports.eraseDups.map (fun i => "import " ++ i ++ nl))) ++
    (if (sourceNames body).contains "calloc" || (body.splitOn "unsafe { free(").length > 1 then nl ++ allocatorDecls else "") ++
    body
  match checkLibrary l ++ copies ++ unsupportedMarkers source with
  | [] => .ok source
  | errors => .error errors

theorem emitLibrary_checked (h : emitLibrary l rules = .ok source) : checkLibrary l = [] := by
  unfold emitLibrary at h
  dsimp only at h
  split at h
  next he => exact (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1
  next => contradiction
end Cjr.Cangjie
