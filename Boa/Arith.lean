namespace Boa

set_option pp.fieldNotation false
/-
| num n => sorry
| var x => sorry
| neg e => sorry
| add e₁ e₂ => sorry
| sub e₁ e₂ => sorry
| mul e₁ e₂ => sorry

| .num n => sorry
| .var x => sorry
| .neg e => sorry
| .add e₁ e₂ => sorry
| .sub e₁ e₂ => sorry
| .mul e₁ e₂ => sorry
-/

inductive Expr where
  | num (n : Int)
  | var (x : String)
  | neg (e : Expr)
  | add (e₁ e₂ : Expr)
  | sub (e₁ e₂ : Expr)
  | mul (e₁ e₂ : Expr)
  deriving Repr, DecidableEq

abbrev Env := String → Int

def eval (env : Env) : Expr → Int
  | .num n => n
  | .var x => env x
  | .neg e => - eval env e
  | .add e₁ e₂ => (eval env e₁) + (eval env e₂)
  | .sub e₁ e₂ => (eval env e₁) - (eval env e₂)
  | .mul e₁ e₂ => (eval env e₁) * (eval env e₂)

def fold : Expr → Expr
  | .num n => .num n
  | .var x => .var x
  | .neg e =>
    match fold e with
    | .num n => .num (-n)
    | e' => .neg e'
  | .add e₁ e₂ =>
    match fold e₁, fold e₂ with
    | .num m, .num n => .num (m+n)
    | e₁', e₂' => .add e₁' e₂'
  | .sub e₁ e₂ =>
    match fold e₁, fold e₂ with
    | .num m, .num n => .num (m-n)
    | e₁', e₂' => .sub e₁' e₂'
  | .mul e₁ e₂ =>
    match fold e₁, fold e₂ with
    | .num m, .num n => .num (m*n)
    | e₁', e₂' => .mul e₁' e₂'

theorem eval_fold (env : Env) (e : Expr) : eval env (fold e) = eval env e := by
  induction e with
  | num n => rfl
  | var => rw [fold]
  | neg e h =>
    rw [fold]
    split
    next hf =>
      rw [eval, eval, ← h, hf, eval]
    next =>
      rw [eval, eval, h]
  | _ e₁ e₂ h₁ h₂ =>
    rw [fold]
    split
    next hf₁ hf₂ =>
      rw [eval, eval, ← h₁, ← h₂, hf₁, hf₂, eval, eval]
    next =>
      rw [eval, eval, h₁, h₂]

def closed : Expr → Bool
  | .num _ => true
  | .var _ => false
  | .neg e => closed e
  | .add e₁ e₂ => closed e₁ && closed e₂
  | .sub e₁ e₂ => closed e₁ && closed e₂
  | .mul e₁ e₂ => closed e₁ && closed e₂

theorem fold_closed (env : Env) (e : Expr) (h : closed e = true) :
    fold e = .num (eval env e) := by
  induction e with
  | num n => rw [eval, fold]
  | var x =>
    rw [closed] at h
    contradiction
  | neg e ih =>
    rw [closed] at h
    specialize ih h
    rw [fold, eval]
    split
    next hf =>
      rw [hf] at ih
      injection ih with ih'
      rw [ih']
    next hf =>
      exact (hf _ ih).elim
  | _ e₁ e₂ ih₁ ih₂ =>
    rw [closed, Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := h
    specialize ih₁ h₁
    specialize ih₂ h₂
    rw [fold, eval]
    split
    next hf₁ hf₂ =>
      rw [hf₁] at ih₁
      injection ih₁ with ih₁'
      rw [hf₂] at ih₂
      injection ih₂ with ih₂'
      rw [ih₁', ih₂']
    next hf =>
      exact (hf _ _ ih₁ ih₂).elim

def simplify : Expr → Expr
  | .num n => .num n
  | .var x => .var x
  | .neg e =>
    match simplify e with
    | .neg f => f
    | .num n => .num (-n)
    | e' => .neg e'
  | .add e₁ e₂ =>
    match simplify e₁, simplify e₂ with
    | .num 0, e => e
    | e, .num 0 => e
    | .num n₁, .num n₂ => .num (n₁ + n₂)
    | e₁', e₂' => .add e₁' e₂'
  | .sub e₁ e₂ =>
    match simplify e₁, simplify e₂ with
    | e, .num 0 => e
    | .num n₁, .num n₂ => .num (n₁ - n₂)
    | e₁', e₂' => .sub e₁' e₂'
  | .mul e₁ e₂ =>
    match simplify e₁, simplify e₂ with
    | .num 0, _ => .num 0
    | _, .num 0 => .num 0
    | .num 1, e => e
    | e, .num 1 => e
    | .num n₁, .num n₂ => .num (n₁ * n₂)
    | e₁', e₂' => .mul e₁' e₂'

theorem eval_simplify (env : Env) (e : Expr) : eval env (simplify e) = eval env e := by
  induction e with
  | num n => rw [simplify]
  | var x => rw [simplify]
  | neg e h =>
    rw [simplify, eval]
    split
    next hf  =>
      rw [hf, eval] at h
      omega
    next n hf =>
      rw [hf, eval] at h
      rw [eval, h]
    next =>
      rw [eval]
      omega
  | add e₁ e₂ h₁ h₂ =>
    rw [simplify, eval]
    split
    next hf =>
      rw [hf, eval] at h₁
      omega
    next hf _ =>
      rw [hf, eval] at h₂
      omega
    next n₁ n₂ _ _ hf₁ hf₂ =>
      rw [hf₁, eval] at h₁
      rw [hf₂, eval] at h₂
      rw [eval, h₁, h₂]
    next =>
      rw [eval, h₁, h₂]
  | sub e₁ e₂ h₁ h₂ =>
    rw [simplify, eval]
    split
    next hf =>
      rw [hf, eval] at h₂
      omega
    next n₁ n₂ _ hf₁ hf₂ =>
      rw [hf₁, eval] at h₁
      rw [hf₂, eval] at h₂
      rw [eval, h₁, h₂]
    next =>
      rw [eval, h₁, h₂]
  | mul e₁ e₂ h₁ h₂ =>
    rw [simplify, eval]
    split
    next hf =>
      rw [hf, eval] at h₁
      rw [eval, ← h₁]
      omega
    next hf _ =>
      rw [hf, eval] at h₂
      rw [eval, ← h₂]
      omega
    next hf _ =>
      rw [hf, eval] at h₁
      rw [← h₁]
      omega
    next hf _ _ =>
      rw [hf, eval] at h₂
      rw [← h₂]
      omega
    next n₁ n₂ _ _ _ _ hf₁ hf₂ =>
      rw [hf₁, eval] at h₁
      rw [hf₂, eval] at h₂
      rw [eval, h₁, h₂]
    next =>
      rw [eval, h₁, h₂]

end Boa
