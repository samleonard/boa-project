import Boa.Intro.Arith
namespace Boa.Arith

def update (env : Env) (x : String) (v : Int) : Env :=
    fun y => if y = x then v else env y

theorem update_same (env : Env) (x : String) (v : Int) : update env x v x = v := by
  simp [update]

theorem update_other (env : Env) (x y : String) (v : Int) (h : y ≠ x) :
    update env x v y = env y := by
  simp [h, update]

theorem update_shadow (env : Env) (x : String) (v w : Int) :
    update (update env x v) x w = update env x w := by
  funext y
  by_cases h : y = x <;> simp [h, update]

theorem update_comm (env : Env) (x y : String) (v w : Int) (h : x ≠ y) :
    update (update env x v) y w = update (update env y w) x v := by
  funext z
  by_cases hzx : z = x <;> simp [hzx, h, update]

theorem update_self (env : Env) (x : String) : update env x (env x) = env := by
  funext y
  by_cases h : y = x <;> simp [h, update]

def fv : Expr → List String
  | .num _ => []
  | .var x => [x]
  | .neg e => fv e
  | .add e₁ e₂ => (fv e₁) ++ (fv e₂)
  | .sub e₁ e₂ => (fv e₁) ++ (fv e₂)
  | .mul e₁ e₂ => (fv e₁) ++ (fv e₂)

theorem closed_iff_fv (e : Expr) : closed e = true ↔ fv e = [] := by
  induction e <;> simp_all [closed, fv]

theorem eval_agree (env₁ env₂ : Env) (e : Expr) (h : ∀ x ∈ fv e, env₁ x = env₂ x) :
    eval env₁ e = eval env₂ e := by
  induction e <;> simp_all [eval, fv]

theorem eval_update_not_fv (env : Env) (x : String) (v : Int) (e : Expr) (h : x ∉ fv e) :
    eval (update env x v) e = eval env e := by
  apply eval_agree
  intro y hy
  have hyx : y ≠ x := by
    intro hyx
    simp_all
  simp_all [update]

def subst (x : String) (e' : Expr) : Expr → Expr
  | .num n => .num n
  | .var y => if y=x then e' else .var y
  | .neg e => .neg (subst x e' e)
  | .add e₁ e₂ => .add (subst x e' e₁) (subst x e' e₂)
  | .sub e₁ e₂ => .sub (subst x e' e₁) (subst x e' e₂)
  | .mul e₁ e₂ => .mul (subst x e' e₁) (subst x e' e₂)

theorem eval_subst (env : Env) (x : String) (e' e : Expr) :
    eval env (subst x e' e) = eval (update env x (eval env e')) e := by
  induction e with
  | num => simp [eval, subst]
  | var y =>
    simp [eval, subst, update]
    by_cases hyx : y=x <;> simp [eval, hyx]
  | neg _ ih => simp [eval, subst, ih]
  | _ _ _ ih₁ ih₂ => simp [eval, subst, ih₁, ih₂]

end Boa.Arith
