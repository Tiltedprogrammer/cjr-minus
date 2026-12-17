import Cjr.Cangjie.Library

/-! How linking acts on terms, for proofs about libraries with host functions. -/
namespace Cjr.Cangjie

/-- Substitution leaves a closed value alone. Host functions are assumed closed. -/
def Closed (v : Val) : Prop := ∀ x r, substituteVal x r v = v

@[simp] theorem closed_lit (l : Lit) : Closed (.lit l) := fun _ _ => by simp [substituteVal]

theorem link_val (h : Closed v) : link outside names (.val v) = .val v := by
  induction names with
  | nil => rfl
  | cons n names ih => simpa [link, substitute, h n] using ih

/-- A declared name becomes its value. -/
theorem link_var (h : x ∈ names) (hc : Closed (outside x)) :
    link outside names (.var x) = .val (outside x) := by
  induction names with
  | nil => cases h
  | cons n names ih =>
    by_cases hn : n = x
    · subst hn
      simpa [link, substitute, replacementExpr] using link_val (names := names) (outside := outside) hc
    · have : x ∈ names := by simpa [Ne.symm hn] using h
      simpa [link, substitute, hn] using ih this

/-- Other names are untouched. -/
theorem link_other (h : x ∉ names) : link outside names (.var x) = .var x := by
  induction names with
  | nil => rfl
  | cons n names ih =>
    have hn : n ≠ x := fun e => h (e ▸ .head _)
    simpa [link, substitute, hn] using ih (fun m => h (.tail _ m))

theorem link_if : link outside names (.ifE c a b) =
    .ifE (link outside names c) (link outside names a) (link outside names b) := by
  induction names generalizing c a b with
  | nil => rfl
  | cons n names ih => simpa [link, substitute] using ih
theorem link_binOp : link outside names (.binOp op a b) =
    .binOp op (link outside names a) (link outside names b) := by
  induction names generalizing a b with
  | nil => rfl
  | cons n names ih => simpa [link, substitute] using ih
theorem link_app : link outside names (.app a b) = .app (link outside names a) (link outside names b) := by
  induction names generalizing a b with
  | nil => rfl
  | cons n names ih => simpa [link, substitute] using ih
theorem link_args {es : List Expr} : link outside names (.struct [] es) =
    .struct [] (es.map (link outside names)) := by
  have list : ∀ (n : String) (r : Replacement) (es : List Expr),
      substituteExprs n r es = es.map (substitute n r) := by
    intro n r es; induction es with
    | nil => rfl
    | cons e es ih => simp [substituteExprs, ih]
  induction names generalizing es with
  | nil => simp [show link outside [] = id from rfl]
  | cons n names ih =>
    simpa [link, substitute, substituteVals, list, Function.comp_def] using ih (es := es.map (substitute n (.immutable (outside n))))

/-- Linking a function links its body, unless its parameter shadows a name. -/
theorem link_fn (h : x ∉ names) : link outside names (.val (.recE none (some x) body)) =
    .val (.recE none (some x) (link outside names body)) := by
  induction names generalizing body with
  | nil => rfl
  | cons n names ih =>
    have hn : ¬ x = n := fun e => h (e ▸ .head _)
    simpa [link, substitute, substituteVal, binds, hn] using
      ih (body := substitute n (.immutable (outside n)) body) (fun m => h (.tail _ m))
end Cjr.Cangjie
