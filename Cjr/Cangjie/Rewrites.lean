import Cjr.Cangjie.Printer

/-! Restrictions on checked emission which keep the printer's rewrites harmless.

The printer replaces an argument pack by its elements, a closure by the function
with the same body, and leading projections by parameters. It moves text to other
places, so a name can come to mean something else there. Hence a printed local name
never equals a name from outside the function, and never hides a name which printed
text still needs. The other checks cover what can go wrong without a name clash.

The restrictions are conservative and refuse some harmless terms. Most are satisfied
by renaming a variable or binding a value first. They are tested, not proved sufficient, and say nothing about
types, which are left to the Cangjie compiler. -/
namespace Cjr.Cangjie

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

mutual
/-- The parts of a term which are printed, each with the local names in scope.
What is printed as the name of a function is not entered; its body is checked
with that function. A closure inside a value appears as `recE`. -/
def printed (env : Env) (scope : List String) (e : Expr) : List (List String × Expr) :=
  (scope,e) :: if (findClosed env e).isSome then [] else match e with
  | .val v => printedVal env scope v
  | .var _ | .exceptionNew _ | .mutexNew => []
  | .recE _ x body => if (findBody env body).isSome then [] else printed env (x.toList ++ scope) body
  | .letE x a b => printed env scope a ++ printed env (x.toList ++ scope) b
  | .varBind x a b => printed env scope a ++ printed env (x :: scope) b
  | .assign _ a | .structStore _ _ a | .pop _ a | .stackLoad a | .alloc a | .free a |
      .load a | .structLoad a _ | .fieldLoad a _ | .throwE a | .spawn a | .unlockE a | .get a |
      .lockE a none => printed env scope a
  | .app a b | .stackAssign a b | .stackFieldStore a _ b | .whileE a b |
      .seq a b | .binOp _ a b | .store a b | .offset a b | .fieldStore a _ b | .lockE a (some b) =>
      printed env scope a ++ printed env scope b
  | .ifE a b c => printed env scope a ++ printed env scope b ++ printed env scope c
  | .struct vs es | .new vs es => printedVals env scope vs ++ printedExprs env scope es
  | .tryE body hs none => printed env scope body ++ printedCatches env scope hs
  | .tryE body hs (some cleanup) =>
      printed env scope body ++ printedCatches env scope hs ++ printed env scope cleanup
termination_by sizeOf e
def printedVal (env : Env) (scope : List String) (v : Val) : List (List String × Expr) :=
  match v with
  | .lit _ => []
  | .recE f x body => (scope,.recE f x body) ::
      if (findBody env body).isSome then [] else printed env (x.toList ++ scope) body
  | .struct vs => printedVals env scope vs
termination_by sizeOf v
def printedVals (env : Env) (scope : List String) (vs : List Val) : List (List String × Expr) :=
  match vs with
  | [] => []
  | v :: vs => printedVal env scope v ++ printedVals env scope vs
termination_by sizeOf vs
def printedExprs (env : Env) (scope : List String) (es : List Expr) : List (List String × Expr) :=
  match es with
  | [] => []
  | e :: es => printed env scope e ++ printedExprs env scope es
termination_by sizeOf es
def printedCatches (env : Env) (scope : List String) (hs : List Catch) : List (List String × Expr) :=
  match hs with
  | [] => []
  | .handler _ x body :: hs => printed env (x.toList ++ scope) body ++ printedCatches env scope hs
termination_by sizeOf hs
end

/-- Names the printer itself writes. -/
def printerNames : List String :=
  ["calloc", "free", "memmove", "refEq", "CPointer", "UIntNative", "Int64", "Bool", "Unit", "Some", "None",
   "Mutex", "Future", "Exception", Exceptions.illegalSynchronization]

/-- Names with a meaning outside any one function, as they are printed. -/
def outerNames (p : Prog) : List String :=
  (printerNames ++ p.fns.map (·.name) ++ (p.classes ++ p.structs).map Decl.name ++ p.exceptionTypes.map (·.name) ++
    freeNames [] p.main ++ p.fns.flatMap (fun k => freeNames k.arg.toList k.body)).map sanitize

/-- Inside a method, a name means the member of its class first. A rewrite can write
any function's or method's name there, so no member may have a name from outside the class. -/
def memberErrors (p : Prog) : List String :=
  let outside := printerNames ++ (p.classes ++ p.structs).map Decl.name ++ p.exceptionTypes.map (·.name) ++
    freeNames [] p.main ++ p.fns.flatMap (fun k => (freeNames k.arg.toList k.body).filter (· != k.name))
  (p.classes ++ p.structs).flatMap fun d =>
    let (own,others) := p.fns.partition (fun (k : Fn) => k.owner == some d.name)
    if own.isEmpty then [] else
    let outside := outside.map sanitize ++ others.map Fn.name
    ((own.map Fn.name ++ d.fields.map Prod.fst).filter outside.contains).map
      (fun x => "member of " ++ d.name ++ " has a name from outside the class: " ++ x)

/-- The printer writes `f0`, `f1`, ... for the fields of a layout it cannot determine. -/
def fieldNameErrors (d : Decl) : List String :=
  (d.fields.zipIdx.filter (fun ((f,_),i) => (List.range d.fields.length).any
    (fun j => j != i && f == "f" ++ toString j))).map
    (fun ((f,_),_) => "field name stands for another position: " ++ d.name ++ "." ++ f)

/-- Local names a term introduces in print. An alias of a function is not printed,
so it may have the function's name. -/
def localNames (env : Env) : Expr → List String
  | .letE (some x) (.recE none _ body) _ => if (findBody env body).any (fun (k : Fn) => k.name == x) then [] else [x]
  | .letE x _ _ => x.toList
  | .varBind x _ _ => [x]
  | .recE _ x body => if (findBody env body).isSome then [] else x.toList
  | .tryE _ hs _ => hs.flatMap fun | .handler _ x _ => x.toList
  | _ => []

/-- Names which stay in scope after a statement, because it is printed without braces. -/
def leaked : Expr → List String
  | .letE x _ e => x.toList ++ leaked e
  | .varBind x _ e => x :: leaked e
  | .seq a b => leaked a ++ leaked b
  | _ => []

def nameErrors (env : Env) (outer : List String) (part : List String × Expr) : List String :=
  let (scope,e) := part
  (localNames env e).flatMap (fun x =>
    (if scope.any (fun y => y != x && sanitize y == sanitize x) then ["two local names are printed alike: " ++ sanitize x] else []) ++
    (if outer.contains (sanitize x) then ["local name is used outside the function: " ++ x] else [])) ++
  match e with
  | .seq a b | .letE none a b =>
    let needed := (freeNames [] b).map sanitize
    ((leaked a).filter (fun x => needed.contains (sanitize x))).map ("local name hides another in the next statement: " ++ ·)
  | _ => []

/-- Is the pack `x` the argument of the very next call, and never needed again? -/
def immediateUse (changing : List String) (x : String) (e : Expr) : Bool :=
  let call := fun
    | Expr.app (.var f) (.var y) => y == x && f != x && !changing.contains f
    | .app (.recE f b body) (.var y) | .app (.val (.recE f b body)) (.var y) =>
      y == x && !(freeNames (f.toList ++ b.toList) body).contains x
    | _ => false
  match e with
  | .letE b a rest => call a && !(freeNames b.toList rest).contains x
  | .varBind b a rest => call a && !(freeNames [b] rest).contains x
  | .seq a rest => call a && !(freeNames [] rest).contains x
  | _ => call e

/-- The printer drops the binding of an argument pack and writes its elements at
each call. That is safe when the call comes next, or when the elements are values
and variables which never change. -/
def packErrors (env : Env) (changing : List String) : Expr → List String
  | .letE (some x) (.struct vs es) rest =>
    if !immediatePack env x rest && (declByArity env.sty (vs.length + es.length)).isSome then [] -- printed as a binding
    else if immediateUse changing x rest then []
    else
      let inside := printed env [] rest
      let rebound := (inside.flatMap (fun part => localNames env part.2)).map sanitize
      let needed := x :: freeNames [] (.struct vs es)
      let stable := es.all fun | .val _ => true | .var y => !changing.contains y | _ => false
      let uses := ((freeNames [] rest).filter (· == x)).length
      let calls := (inside.filter fun | (_,.app _ (.var y)) => y == x | _ => false).length
      (if stable then [] else ["argument pack " ++ x ++ " must be used only by the next call: its elements can have effects or change"]) ++
      (if uses == calls then [] else ["argument pack " ++ x ++ " can only be passed to calls"]) ++
      (needed.filter (fun y => rebound.contains (sanitize y))).map (fun y => "argument pack " ++ x ++ " is used where a name is hidden: " ++ y)
  | _ => []

/-- A closure is printed as the function with the same body, so the names it binds
must agree as well. The recursive name binds first when it equals the parameter. -/
def closureErrors (env : Env) : Expr → List String
  | .recE f x body => match findBody env body with
    | none => []
    | some k =>
      let free := freeNames [] body
      (if x == k.arg || (x.toList ++ k.arg.toList).all (!free.contains ·) then []
        else ["closure has the body of " ++ k.name ++ " but another parameter name"]) ++
      (if f.all (fun f => f == k.name || !free.contains f) then []
        else ["closure has the body of " ++ k.name ++ " but another recursive name"])
  | _ => []

/-- Cangjie finds the object of `x.field = value` after computing the value, the model
before. Every other operand order agrees. -/
def storeErrors (parts : List (List String × Expr)) : Expr → List String
  | .fieldStore (.var x) _ value =>
    let assigns := fun e => (printed {} [] e).any fun | (_,.assign y _) => y == x | _ => false
    let calls := (printed {} [] value).any fun | (_,.app _ _) => true | _ => false
    if assigns value || calls && parts.any (fun | (_,.recE _ _ body) => assigns body | _ => false) then
      ["object variable is reassigned while computing the value of its field: " ++ x] else []
  | _ => []

/-- The fields read by the leading projections which `peel` turns into parameters. -/
def peelIndices (b : String) : Expr → List Nat
  | .letE (some _) (.structLoad (.var y) i) e => if y == b then i :: peelIndices b e else []
  | _ => []

/-- Callers pass fields in order, so parameters must be read from the pack in order. -/
def parameterErrors (k : Fn) : List String :=
  match k.arg with
  | none => []
  | some b =>
    let (names,rest) := peel b k.body
    if names.isEmpty then [] else
    (if peelIndices b k.body == List.range names.length then []
      else ["parameters must read fields 0, 1, 2, ... of " ++ b ++ " in order"]) ++
    (if names.dropLast.contains b || names.getLast? != some b && (freeNames [] rest).contains b
      then ["parameter pack is used after its fields are read: " ++ b] else [])

/-- Functions are found by name, and methods by name and the type of their receiver,
so equal names could select another body. Equal functions without parameters would
be printed as calls to each other. -/
def functionErrors : List Fn → List String
  | [] => []
  | k :: ks =>
    (ks.filter (·.name == k.name)).map (fun _ => "functions or methods share a name: " ++ k.name) ++
    (ks.filter (fun j => k.arg.isNone && j.arg.isNone && j.body == k.body)).map
      (fun j => "functions without parameters have the same body: " ++ k.name ++ ", " ++ j.name) ++
    functionErrors ks

def rewriteErrors (p : Prog) : List String :=
  let env : Env := {cls := p.classes, sty := p.structs, fns := p.fns}
  let outer := outerNames p
  let term := fun (env : Env) (scope : List String) (e : Expr) =>
    let parts := printed env scope e
    let changing := parts.filterMap fun | (_,.varBind x _ _) => some x | _ => none
    parts.flatMap fun part => nameErrors env outer part ++ packErrors env changing part.2 ++ closureErrors env part.2 ++ storeErrors parts part.2
  let function := fun (k : Fn) =>
    let (recv,ps,body) := fnParts k
    let names := recv.toList ++ ps
    (names.filter (fun x => outer.contains (sanitize x))).map ("parameter name is used outside the function: " ++ ·) ++
    parameterErrors k ++ term (without env k.name) names body
  functionErrors p.fns ++ memberErrors p ++ (p.classes ++ p.structs).flatMap fieldNameErrors ++ term env [] p.main ++ p.fns.flatMap (fun k => (function k).map (k.name ++ ": " ++ ·))

end Cjr.Cangjie
