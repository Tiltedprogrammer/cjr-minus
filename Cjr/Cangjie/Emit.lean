import Cjr.Cangjie.Rewrites
import Cjr.Cangjie.Transform
import Cjr.Exceptions.Types
import Cjr.Concurrent.Captures

namespace Cjr.Cangjie

def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha && c.toNat < 128 || c == '_') &&
      cs.all (fun c => c.toNat < 128 && (c.isAlphanum || c == '_')) &&
      !(keywords ++ ["public", "private", "foreign", "static"]).contains s

def duplicates (names : List String) : List String :=
  match names with
  | [] => []
  | n :: ns => (if ns.contains n then ["duplicate name: " ++ n] else []) ++ duplicates ns

mutual
/-- Exception-fragment validation, including closures and aggregate values.
Ordinary caller-supplied types retain the existing emitter's limitations. -/
def checkExceptions (ds : List ExceptionDecl) (e : Expr) : List String :=
  match e with
  | .exceptionNew name => if Exceptions.knownType ds name then [] else ["unknown exception type: " ++ name]
  | .mutexNew => []
  | .lockE (.val (.lit _)) _ | .unlockE (.val (.lit _)) => ["expected a mutex expression"]
  | .lockE e body => checkExceptions ds e ++ checkExceptionCleanup ds body
  | .unlockE e => checkExceptions ds e
  | .throwE (.val (.lit _)) => ["throw needs an exception expression, not a runtime literal"]
  | .get (.val (.lit _)) => ["get needs a future expression, not a runtime literal"]
  | .throwE e | .spawn e | .get e => checkExceptions ds e
  | .tryE e hs cleanup =>
    (if hs.isEmpty && cleanup.isNone then ["try requires catch or finally"] else []) ++
    checkExceptions ds e ++ checkExceptionCatches ds hs ++ checkExceptionCleanup ds cleanup
  | .val v => checkExceptionVal ds v
  | .var _ => []
  | .recE _ _ e | .pop _ e | .assign _ e | .stackLoad e | .alloc e | .free e | .load e |
      .structLoad e _ | .structStore _ _ e | .fieldLoad e _ => checkExceptions ds e
  | .app a b | .letE _ a b | .varBind _ a b | .stackAssign a b | .stackFieldStore a _ b |
      .whileE a b | .seq a b | .binOp _ a b | .store a b | .offset a b | .fieldStore a _ b =>
      checkExceptions ds a ++ checkExceptions ds b
  | .ifE a b c => checkExceptions ds a ++ checkExceptions ds b ++ checkExceptions ds c
  | .struct vs es | .new vs es => checkExceptionVals ds vs ++ checkExceptionExprs ds es
termination_by sizeOf e
def checkExceptionVal (ds : List ExceptionDecl) (v : Val) : List String :=
  match v with
  | .lit (.mutex _) | .lit (.future _) | .lit (.exception _) => ["runtime handle in source term"]
  | .lit _ => []
  | .recE _ _ e => checkExceptions ds e
  | .struct vs => checkExceptionVals ds vs
termination_by sizeOf v
def checkExceptionVals (ds : List ExceptionDecl) (vs : List Val) : List String :=
  match vs with
  | [] => []
  | v :: vs => checkExceptionVal ds v ++ checkExceptionVals ds vs
termination_by sizeOf vs
def checkExceptionExprs (ds : List ExceptionDecl) (es : List Expr) : List String :=
  match es with
  | [] => []
  | e :: es => checkExceptions ds e ++ checkExceptionExprs ds es
termination_by sizeOf es
def checkExceptionCatches (ds : List ExceptionDecl) (hs : List Catch) : List String :=
  match hs with
  | [] => []
  | .handler ts binder body :: hs =>
    (ts.filter (fun t => !Exceptions.knownType ds t)).map ("unknown catch type: " ++ ·) ++
    (match binder with
     | some x => if x == "_" || !identifier (sanitize x) then ["invalid catch binder: " ++ x] else []
     | none => []) ++ checkExceptions ds body ++ checkExceptionCatches ds hs
termination_by sizeOf hs
def checkExceptionCleanup (ds : List ExceptionDecl) (cleanup : Option Expr) : List String :=
  match cleanup with
  | none => []
  | some e => checkExceptions ds e
termination_by sizeOf cleanup
end

private def reservedConcurrencyName (name : String) : Bool :=
  ["Mutex", "Future", Exceptions.illegalSynchronization].contains name

/-- Inspect a Future's argument list up to its matching closing bracket. Commas
in nested generic and tuple types belong to the payload. -/
private def singlePayload : List String → Nat → Bool → Bool
  | [], _, _ => false
  | ">" :: _, 0, seen => seen
  | "," :: _, 0, _ => false
  | token :: rest, depth, _ =>
    if ["<", "(", "["].contains token then singlePayload rest (depth + 1) true
    else if [">", ")", "]"].contains token then depth > 0 && singlePayload rest (depth - 1) true
    else singlePayload rest depth true

private def validFutureArguments : List String → Bool
  | [] => true
  | "Future" :: tail => match tail with
    | "<" :: more => singlePayload more 0 false && validFutureArguments more
    | _ => false
  | _ :: tail => validFutureArguments tail

private def checkSourceType (name : String) : List String :=
  let spaced := ["<", ">", ",", "(", ")", "[", "]", "?", ":"].foldl
    (fun (s : String) token => s.replace token (" " ++ token ++ " ")) (name.replace "->" " → ")
  let tokens := (spaced.split Char.isWhitespace).filter (!·.isEmpty)
  if tokens.contains "Error" then ["runtime Error is outside the exception fragment"]
  else if !validFutureArguments tokens then ["Future requires one payload type: " ++ name]
  else []

def checkProg (p : Prog) : List String := Id.run do
  let mut errors := duplicates (((p.classes ++ p.structs).map Decl.name) ++ p.exceptionTypes.map (·.name))
  if !Exceptions.validDeclarations p.exceptionTypes then
    errors := errors ++ ["invalid exception hierarchy: names must be distinct and rooted at Exception"]
  for d in p.exceptionTypes do
    if reservedConcurrencyName d.name || d.name == "_" || !identifier d.name || !identifier d.parent then
      errors := errors ++ ["invalid exception declaration: " ++ d.name]
  errors := errors ++ checkExceptions p.exceptionTypes p.main
  errors := errors ++ Concurrent.Captures.check p.main
  errors := errors ++ duplicates (p.fns.map (fun k => (k.owner.getD "") ++ "." ++ k.name))
  for d in p.classes ++ p.structs do
    if d.name == "Exception" || d.name == "Error" || reservedConcurrencyName d.name then
      errors := errors ++ ["layout shadows a built-in type: " ++ d.name]
    if !identifier d.name then errors := errors ++ ["invalid layout name: " ++ d.name]
    errors := errors ++ duplicates (d.fields.map Prod.fst)
    for (f,t) in d.fields do
      if !identifier f then errors := errors ++ ["invalid field name: " ++ f]
      errors := errors ++ checkSourceType t
      if t.isEmpty then errors := errors ++ ["empty field type: " ++ d.name ++ "." ++ f]
  errors := errors ++ duplicates (p.nativeOptions.map Prod.fst)
  for (name,payload) in p.nativeOptions do
    match declByName p.structs name with
    | none => errors := errors ++ ["native option needs a declared structure: " ++ name]
    | some d =>
      match d.fields with
      | [(_,"Bool"),(_,t)] =>
        if t != payload then errors := errors ++ ["native option payload mismatch: " ++ name]
      | _ => errors := errors ++ ["native option needs Bool tag and payload fields: " ++ name]
    if (declByName (p.classes ++ p.structs) payload).isNone then
      errors := errors ++ ["native option payload needs a declared type: " ++ payload]
  for k in p.fns do
    errors := errors ++ checkExceptions p.exceptionTypes k.body
    errors := errors ++ Concurrent.Captures.check k.body
    errors := errors ++ (k.ret :: k.tys).flatMap checkSourceType
    if k.owner.isNone && reservedConcurrencyName k.name then
      errors := errors ++ ["function shadows a built-in type: " ++ k.name]
    if !identifier k.name then errors := errors ++ ["invalid function name: " ++ k.name]
    if k.ret.isEmpty || k.tys.any String.isEmpty then errors := errors ++ ["empty signature type: " ++ k.name]
    let (recv,ps,_) := fnParts k
    if ps.length != k.tys.length then errors := errors ++ ["parameter/type arity mismatch: " ++ k.name]
    errors := errors ++ duplicates (ps.map sanitize)
    if (recv.toList ++ ps).any (fun n => !(identifier (sanitize n))) then
      errors := errors ++ ["invalid parameter name: " ++ k.name]
    match k.owner with
    | some c =>
      if (declByName (p.classes ++ p.structs) c).isNone then errors := errors ++ ["unknown method owner: " ++ c]
      if recv.isNone then errors := errors ++ ["method has no receiver: " ++ k.name]
    | none => pure ()
  return errors ++ rewriteErrors p

/-- Reasons recorded in source by the permissive printer for unsupported terms. -/
def unsupportedMarkers (source : String) : List String :=
  (source.splitOn "/* unsupported: ").drop 1
    |>.map (fun s => "unsupported: " ++ ((s.splitOn " */").head!))

/-- Checked source emission: validates basic metadata and refuses upstream's
unsupported markers. This is not a Cangjie type checker. Strict conjunction is
rendered through a two-argument lambda so both operands execute, as in CJR. -/
def emit (p : Prog) (rules : CopyRules := {}) : Except (List String) String :=
  let errors := checkProg p
  let source := printProgUsing true rules p
  match errors ++ unsupportedMarkers source with
  | [] => .ok source
  | errors => .error errors

theorem emit_metadata_checked (h : emit p rules = .ok source) : checkProg p = [] := by
  unfold emit at h
  dsimp only at h
  split at h
  next he =>
    cases hc : checkProg p with
    | nil => rfl
    | cons a as => simp [hc] at he
  next => contradiction
end Cjr.Cangjie
