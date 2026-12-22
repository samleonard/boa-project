import Boa.Expr
import Boa.Type

namespace Boa

-- [core] ported from Unit 3, now for `Val`
def update (σ : Store) (x : Ident) (v : Val) : Store :=
  fun y => if y = x then v else σ y

-- [core]
@[simp] theorem update_same (σ : Store) (x : Ident) (v : Val) :
    update σ x v x = v := by
  simp [update]

-- [core]
@[simp] theorem update_other (σ : Store) (x y : Ident) (v : Val) (h : y ≠ x) :
    update σ x v y = σ y := by
  simp_all [update]

-- [core]
inductive Stmt where
  | skip
  | assign (x : Ident) (e : Expr)
  | seq (s₁ s₂ : Stmt)
  | ite (c : Expr) (s₁ s₂ : Stmt)
  | assert (e : Expr)
  deriving Repr

-- [core]
inductive Outcome where
  | normal (σ : Store)
  | error (err : Error)

-- [core] LANGUAGE.md §6 as rules
inductive BigStep : Stmt → Store → Outcome → Prop where
  | skip (σ : Store) : BigStep .skip σ (.normal σ)
  | assign_ok (x : Ident) (e : Expr) (σ : Store) (v : Val) :
      eval σ e = .ok v → BigStep (.assign x e) σ (.normal (update σ x v))
  | assign_err (x : Ident) (e : Expr) (σ : Store) (err : Error) :
      eval σ e = .error err → BigStep (.assign x e) σ (.error err)
  | seq_normal (s₁ s₂ : Stmt) (σ σ' : Store) (o : Outcome) :
      BigStep s₁ σ (.normal σ') → BigStep s₂ σ' o → BigStep (.seq s₁ s₂) σ o
  | seq_err (s₁ s₂ : Stmt) (σ : Store) (err : Error) :
      BigStep s₁ σ (.error err) → BigStep (.seq s₁ s₂) σ (.error err)
  | ite_true (c : Expr) (s₁ s₂ : Stmt) (σ : Store) (o : Outcome) :
      eval σ c = .ok (.bool true) → BigStep s₁ σ o → BigStep (.ite c s₁ s₂) σ o
  | ite_false (c : Expr) (s₁ s₂ : Stmt) (σ : Store) (o : Outcome) :
      eval σ c = .ok (.bool false) → BigStep s₂ σ o → BigStep (.ite c s₁ s₂) σ o
  | ite_err (c : Expr) (s₁ s₂ : Stmt) (σ : Store) (err : Error) :
      eval σ c = .error err → BigStep (.ite c s₁ s₂) σ (.error err)
  | ite_int (c : Expr) (s₁ s₂ : Stmt) (σ : Store) (n : Int) :
      eval σ c = .ok (.int n) → BigStep (.ite c s₁ s₂) σ (.error .typeError)
  | assert_true (e : Expr) (σ : Store) :
      eval σ e = .ok (.bool true) → BigStep (.assert e) σ (.normal σ)
  | assert_false (e : Expr) (σ : Store) :
      eval σ e = .ok (.bool false) → BigStep (.assert e) σ (.error .assertFail)
  | assert_err (e : Expr) (σ : Store) (err : Error) :
      eval σ e = .error err → BigStep (.assert e) σ (.error err)
  | assert_int (e : Expr) (σ : Store) (n : Int) :
      eval σ e = .ok (.int n) → BigStep (.assert e) σ (.error .typeError)

-- [study] replaced by a fuel-based interpreter in Unit 7
def exec : Stmt → Store → Outcome
  | .skip, σ => .normal σ
  | .assign x e, σ =>
    match eval σ e with
    | .ok v => .normal (update σ x v)
    | .error e => .error e
  | .seq s₁ s₂, σ =>
    match exec s₁ σ with
    | .normal σ' => exec s₂ σ'
    | .error e => .error e
  | .ite e s₁ s₂, σ =>
    match eval σ e with
    | .ok (.bool true) => exec s₁ σ
    | .ok (.bool false) => exec s₂ σ
    | .ok (.int _) => .error .typeError
    | .error e => .error e
  | .assert e, σ =>
    match eval σ e with
    | .ok (.bool true) => .normal σ
    | .ok (.bool false) => .error .assertFail
    | .ok (.int _) => .error .typeError
    | .error e => .error e

-- [study]
theorem exec_sound (s : Stmt) (σ : Store) : BigStep s σ (exec s σ) := by
  induction s generalizing σ with
  | skip =>
    rw [exec]
    exact .skip σ
  | assign x e =>
    rw [exec]
    split
    next h => exact .assign_ok _ _ _ _ h
    next h => exact .assign_err _ _ _ _ h
  | seq s₁ s₂ ih₁ ih₂ =>
    rw [exec]
    split <;> have h₁ := ih₁ σ
    next σ' h =>
      have h₂ : BigStep s₂ σ' (exec s₂ σ') := ih₂ σ'
      rw [h] at h₁
      exact .seq_normal _ _ _ _ _ h₁ h₂
    next h =>
      rw [h] at h₁
      exact .seq_err _ _ _ _ h₁
  | ite e s₁ s₂ ih₁ ih₂ =>
    rw [exec]
    split
    <;> have h₁ := ih₁ σ
    <;> have h₂ := ih₂ σ
    next h => exact .ite_true _ _ _ _ _ h h₁
    next h => exact .ite_false _ _ _ _ _ h h₂
    next h => exact .ite_int _ _ _ _ _ h
    next h => exact .ite_err _ _ _ _ _ h
  | assert e =>
    rw [exec]
    split
    next h => exact .assert_true _ _ h
    next h => exact .assert_false _ _ h
    next h => exact .assert_int _ _ _ h
    next h => exact .assert_err _ _ _ h

-- [study]
theorem exec_complete (s : Stmt) (σ : Store) (o : Outcome) (h : BigStep s σ o) :
    exec s σ = o := by
  induction h <;> simp_all [exec]

-- [study]
theorem bigStep_det {s : Stmt} {σ : Store} {o₁ o₂ : Outcome}
    (h₁ : BigStep s σ o₁) (h₂ : BigStep s σ o₂) : o₁ = o₂ := by
  have h₁ : exec s σ = o₁ := exec_complete _ _ _ h₁
  have h₂ : exec s σ = o₂ := exec_complete _ _ _ h₂
  simp_all

-- [core] LANGUAGE.md §5 as rules
inductive StmtOk (Γ : Ctx) : Stmt → Prop where
  | skip : StmtOk Γ .skip
  | assign (x : Ident) (e : Expr) (τ : Ty) :
      Γ x = some τ → HasType Γ e τ → StmtOk Γ (.assign x e)
  | seq (s₁ s₂ : Stmt) : StmtOk Γ s₁ → StmtOk Γ s₂ → StmtOk Γ (.seq s₁ s₂)
  | ite (c : Expr) (s₁ s₂ : Stmt) :
      HasType Γ c .bool → StmtOk Γ s₁ → StmtOk Γ s₂ → StmtOk Γ (.ite c s₁ s₂)
  | assert (e : Expr) : HasType Γ e .bool → StmtOk Γ (.assert e)

-- [core] the statement checker
def checkStmt (Γ : Ctx) : Stmt → Bool
  | .skip => true
  | .assign x e => Γ x ≠ .none && Γ x = typeOf Γ e
  | .seq s₁ s₂ => checkStmt Γ s₁ && checkStmt Γ s₂
  | .ite c s₁ s₂ => typeOf Γ c = .some .bool && checkStmt Γ s₁ && checkStmt Γ s₂
  | .assert e => typeOf Γ e = .some .bool

-- [core]
theorem checkStmt_sound (Γ : Ctx) (s : Stmt) (h : checkStmt Γ s = true) :
    StmtOk Γ s := by
  induction s with
  | skip => exact .skip
  | assign x e =>
    simp [checkStmt] at h
    obtain ⟨hne, he⟩ := h
    cases hx: Γ x with
    | none => simp_all
    | some τ =>
      symm at he
      simp only [hx] at he
      exact .assign _ _ _ hx (typeOf_sound _ _ _ he)
  | seq _ _ h₁ h₂ =>
    simp [checkStmt] at h
    obtain ⟨hok₁, hok₂⟩ := h
    exact .seq _ _ (h₁ hok₁) (h₂ hok₂)
  | ite e s₁ s₂ h₁ h₂ =>
    simp [checkStmt] at h
    obtain ⟨⟨ht, hok₁⟩, hok₂⟩ := h
    exact .ite _ _ _ (typeOf_sound _ _ _ ht) (h₁ hok₁) (h₂ hok₂)
  | assert e =>
    simp [checkStmt] at h
    exact .assert _ (typeOf_sound _ _ _ h)

theorem StoreOk_update (Γ : Ctx) (σ : Store) (x: Ident) (v: Val)
    (h : StoreOk Γ σ) (hv : Γ x = some v.ty) : StoreOk Γ (update σ x v) := by
  intro y τ hy
  by_cases hyx : y = x
  · simp_all
  · simp_all only [ne_eq, not_false_eq_true, update_other]
    exact h y τ hy

-- [core] statement type soundness
theorem bigStep_typed (Γ : Ctx) (s : Stmt) (σ : Store) (o : Outcome)
    (hs : StmtOk Γ s) (hσ : StoreOk Γ σ) (h : BigStep s σ o) :
    o ≠ .error .typeError ∧ ∀ σ', o = .normal σ' → StoreOk Γ σ' := by
  induction h with
  | skip => simp_all
  | assign_ok x e σ' v ih =>
    cases hs with
    | assign _ _ _ hc hht =>
      simp_all
      have hvt := (eval_typed _ _ _ _ hht hσ).2 v ih
      subst hvt
      exact StoreOk_update _ _ _ _ hσ hc
  | assign_err x e σ' err ih =>
    cases hs with
    | assign _ _ _ hc hht =>
      have hvt := (eval_typed _ _ _ _ hht hσ).1
      simp_all
  | ite_int =>
    cases hs with
    | ite _ _ _ hht hok₁ hok₂ =>
      have ha := eval_typed _ _ _ _ hht hσ
      simp_all [Val.ty]
  | ite_err =>
    cases hs with
    | ite _ _ _ hht hok₁ hok₂ =>
      have ha := eval_typed _ _ _ _ hht hσ
      simp_all [Val.ty]
  | assert_int =>
    cases hs with
    | assert _ hht =>
      have ha := eval_typed _ _ _ _ hht hσ
      simp_all [Val.ty]
  | assert_err =>
    cases hs with
    | assert _ hht =>
      have ha := eval_typed _ _ _ _ hht hσ
      simp_all [Val.ty]
  | _ =>
    cases hs
    simp_all

end Boa
