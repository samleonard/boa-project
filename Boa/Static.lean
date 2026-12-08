import Boa.Error

namespace Boa

-- [core]
inductive Ty where
  | int | bool
  deriving Repr, DecidableEq

-- [core]
abbrev Ctx := Ident → Option Ty

-- [core]
def Val.ty : Val → Ty
  | .int _ => .int
  | .bool _ => .bool

-- [core] the result type, or `none` if the operand type is wrong
def UnOp.ty : UnOp → Ty → Option Ty
  | .neg, .int => .some .int
  | .not, .bool => .some .bool
  | _, _ => none

-- [core]
def BinOp.ty : BinOp → Ty → Ty → Option Ty
  | .eq, .int, .int
  | .eq, .bool, .bool
  | .ne, .int, .int
  | .ne, .bool, .bool
  | .lt, .int, .int
  | .le, .int, .int
  | .gt, .int, .int
  | .ge, .int, .int => .some .bool
  | _, .int, .int => .some .int
  | _, _, _ => .none

-- [core] LANGUAGE.md §5 as rules
inductive HasType (Γ : Ctx) : Expr → Ty → Prop where
  | lit (v : Val) : HasType Γ (.lit v) v.ty
  | var (x : Ident) (τ : Ty) : Γ x = some τ → HasType Γ (.var x) τ
  | unop (op : UnOp) (e : Expr) (τ τ' : Ty) :
      HasType Γ e τ → op.ty τ = some τ' → HasType Γ (.unop op e) τ'
  | binop (op : BinOp) (e₁ e₂ : Expr) (τ₁ τ₂ τ : Ty) :
      HasType Γ e₁ τ₁ → HasType Γ e₂ τ₂ → op.ty τ₁ τ₂ = some τ →
      HasType Γ (.binop op e₁ e₂) τ
  | and (e₁ e₂ : Expr) :
      HasType Γ e₁ .bool → HasType Γ e₂ .bool → HasType Γ (.and e₁ e₂) .bool
  | or (e₁ e₂ : Expr) :
      HasType Γ e₁ .bool → HasType Γ e₂ .bool → HasType Γ (.or e₁ e₂) .bool

-- [core] the checker
def typeOf (Γ : Ctx) : Expr → Option Ty
  | .lit v => Val.ty v
  | .var x => Γ x
  | .unop op e => do
    let τ ← typeOf Γ e
    UnOp.ty op τ
  | .binop op e₁ e₂ => do
    let τ₁ ← typeOf Γ e₁
    let τ₂ ← typeOf Γ e₂
    BinOp.ty op τ₁ τ₂
  | .and e₁ e₂
  | .or e₁ e₂ =>
    match (typeOf Γ e₁), (typeOf Γ e₂) with
    | .some .bool, .some .bool => return .bool
    | _, _ => .none

-- [core]
theorem typeOf_sound (Γ : Ctx) (e : Expr) (τ : Ty)
    (h : typeOf Γ e = some τ) : HasType Γ e τ := by
  induction e generalizing τ with
  | lit v =>
    simp [typeOf] at h
    subst h
    exact .lit _
  | var x => exact .var x τ h
  | unop op e ih =>
    simp [typeOf] at h
    cases hc : typeOf Γ e with
    | some τ' =>
      simp [hc] at h
      exact .unop _ _ _ _ (ih τ' hc) h
    | none => simp [hc] at h
  | binop op e₁ e₂ ih₁ ih₂ =>
    simp [typeOf] at h
    cases he₁ : typeOf Γ e₁ with
    | some τ₁ =>
      cases he₂ : typeOf Γ e₂ with
      | some τ₂ =>
        simp [he₁, he₂] at h
        exact .binop _ _ _ _ _ _ (ih₁ _ he₁) (ih₂ _ he₂) h
      | none => simp [he₂] at h
    | none => simp [he₁] at h
  | and e₁ e₂ ih₁ ih₂ =>
    simp only [typeOf] at h
    split at h
    · next he₁ he₂ =>
      cases h
      exact .and _ _ (ih₁ _ he₁) (ih₂ _ he₂)
    · cases h
  | or e₁ e₂ ih₁ ih₂ =>
    simp only [typeOf] at h
    split at h
    · next he₁ he₂ =>
      cases h
      exact .or _ _ (ih₁ _ he₁) (ih₂ _ he₂)
    · cases h

-- [study]
theorem typeOf_complete (Γ : Ctx) (e : Expr) (τ : Ty)
    (h : HasType Γ e τ) :
    typeOf Γ e = some τ := by
  induction h <;> simp_all [typeOf]

-- [study]
theorem HasType.unique {Γ : Ctx} {e : Expr} {τ₁ τ₂ : Ty}
    (h₁ : HasType Γ e τ₁) (h₂ : HasType Γ e τ₂) : τ₁ = τ₂ := by
  have hc₁ := typeOf_complete Γ e τ₁ h₁
  have hc₂ := typeOf_complete Γ e τ₂ h₂
  simp_all

-- [study]
instance (Γ : Ctx) (e : Expr) (τ : Ty) : Decidable (HasType Γ e τ) :=
  if h : typeOf Γ e = some τ then .isTrue (typeOf_sound Γ e τ h)
  else .isFalse (fun ht =>  h (typeOf_complete Γ e τ ht))

theorem evalUnOp_typed {op : UnOp} {v v' : Val} {τ : Ty}
    (ha : op.ty v.ty = some τ) (hb : evalUnOp op v = Except.ok v') : v'.ty = τ := by
    simp [evalUnOp] at hb
    split at hb <;> simp_all [UnOp.ty, Val.ty]
    · split
      · rfl
      · contradiction
    · split
      · contradiction
      · rfl

theorem fold_unop_typed {Γ : Ctx} {op : UnOp} {v v' : Val} {τ : Ty}
    (h : HasType Γ (.unop op (.lit v)) τ) (hv : evalUnOp op v = .ok v') :
    HasType Γ (.lit v') τ := by
  cases h with
  | unop _ _ _ _ he hop =>
    cases he
    rw [← evalUnOp_typed hop hv]
    exact .lit v'

theorem mkUnOp_typed {Γ : Ctx} {op : UnOp} {e : Expr} {τ : Ty} (
    h : HasType Γ (.unop op e) τ) :
    HasType Γ (mkUnOp op e) τ := by
  unfold mkUnOp
  split
  · split
    · next v' hv =>
      simp [fold_unop_typed h hv]
    · exact h
  · exact h

theorem evalBinOp_typed {op : BinOp} {v₁ v₂ v' : Val} {τ : Ty}
    (ha : op.ty v₁.ty v₂.ty = some τ) (hb : evalBinOp op v₁ v₂ = Except.ok v') :
    v'.ty = τ := by
    unfold evalBinOp at hb
    split at hb <;> cases hb <;> simp_all [BinOp.ty, Val.ty]

theorem fold_binop_typed {Γ : Ctx} {op : BinOp} {v₁ v₂ v' : Val} {τ : Ty}
    (h : HasType Γ (.binop op (.lit v₁) (.lit v₂)) τ) (hv : evalBinOp op v₁ v₂ = .ok v') :
    HasType Γ (.lit v') τ := by
  cases h with
  | binop _ _ _ _ _ _ he₁ he₂ hop =>
    cases he₁
    cases he₂
    rw [← evalBinOp_typed hop hv]
    exact .lit v'

theorem mkBinOp_typed {Γ : Ctx} {op : BinOp} {e₁ e₂ : Expr} {τ : Ty}
    (h : HasType Γ (.binop op e₁ e₂) τ) :
    HasType Γ (mkBinOp op e₁ e₂) τ := by
  unfold mkBinOp
  split
  · split
    · next v' hv =>
      simp [fold_binop_typed h hv]
    · exact h
  · exact h

theorem mkAnd_typed {Γ : Ctx} {e₁ e₂ : Expr} {τ : Ty}
    (h : HasType Γ (.and e₁ e₂) τ) :
    HasType Γ (mkAnd e₁ e₂) τ := by
  unfold mkAnd
  split
  · cases h with
    | and _ _ ih => exact ih
  · exact h

theorem mkOr_typed {Γ : Ctx} {e₁ e₂ : Expr} {τ : Ty}
    (h : HasType Γ (.or e₁ e₂) τ) :
    HasType Γ (mkOr e₁ e₂) τ := by
  unfold mkOr
  split
  · cases h with
    | or _ _ ih => exact ih
  · exact h

-- [core]
theorem simplify_typed (Γ : Ctx) (e : Expr) (τ : Ty) (h : HasType Γ e τ) :
    HasType Γ (simplify e) τ := by
  induction h with
  | lit => exact .lit _
  | var _ _ ih => exact .var _ _ ih
  | unop _ _ _ _ _ hop ht =>
    unfold simplify
    exact mkUnOp_typed (.unop _ _ _ _ ht hop)
  | binop _ _ _ _ _ _ _ _ hop ht₁ ht₂ =>
    unfold simplify
    exact mkBinOp_typed (.binop _ _ _ _ _ _ ht₁ ht₂ hop)
  | and _ _ _ _ ih₁ ih₂ =>
    unfold simplify
    exact mkAnd_typed (.and _ _ ih₁ ih₂)
  | or _ _ _ _ ih₁ ih₂ =>
    unfold simplify
    exact mkOr_typed (.or _ _ ih₁ ih₂)

-- [core] `σ` gives every declared variable a value of its declared type
def StoreOk (Γ : Ctx) (σ : Store) : Prop :=
  ∀ x τ, Γ x = some τ → (σ x).ty = τ

theorem evalUnOp_ne_typeError {op : UnOp} {v : Val} {τ : Ty}
    (h : op.ty v.ty = some τ) : evalUnOp op v ≠ .error .typeError := by
  cases op <;> cases v <;> simp_all [evalUnOp, UnOp.ty, Val.ty]

theorem evalBinOp_ne_typeError {op : BinOp} {v₁ v₂ : Val} {τ : Ty}
    (h : op.ty v₁.ty v₂.ty = some τ) : evalBinOp op v₁ v₂ ≠ .error .typeError := by
  cases op <;> cases v₁ <;> cases v₂ <;> simp_all [evalBinOp, BinOp.ty, Val.ty] <;> split <;> simp_all

theorem Val.ty_bool {v : Val} (h : v.ty = .bool) : ∃ b, v = .bool b := by
  cases v <;> simp_all [Val.ty]

-- [core] type soundness
theorem eval_typed (Γ : Ctx) (σ : Store) (e : Expr) (τ : Ty)
    (h : HasType Γ e τ) (hσ : StoreOk Γ σ) :
    eval σ e ≠ .error .typeError ∧ (∀ v, eval σ e = .ok v → v.ty = τ) := by
  induction h with
  | lit => simp [eval]
  | var => simp_all [eval, StoreOk]
  | unop op e τ _ _ hop ih =>
    cases he : eval σ e with
    | error err =>
      have ha : err ≠ .typeError := fun h => ih.1 (h ▸ he)
      simp [eval, he, bind, Except.bind, ha]
    | ok v =>
      have hv : v.ty = τ := ih.2 v he
      subst hv
      simp only [eval, he, bind, Except.bind]
      let x := evalUnOp_ne_typeError hop
      exact ⟨evalUnOp_ne_typeError hop, fun v' hv' => evalUnOp_typed hop hv'⟩
  | binop op e₁ e₂ τ₁ τ₂ _ _ _ hop ih₁ ih₂ =>
    cases he₁ : eval σ e₁ with
    | error err =>
      have ha : err ≠ .typeError := fun h => ih₁.1 (h ▸ he₁)
      simp [eval, he₁, bind, Except.bind, ha]
    | ok v₁ =>
      cases he₂ : eval σ e₂ with
      | error err =>
        simp only [eval, he₁, bind, Except.bind]
        have ha : err ≠ .typeError := fun h => ih₂.1 (h ▸ he₂)
        split <;> simp_all
      | ok v₂ =>
        have hv₁ : v₁.ty = τ₁ := ih₁.2 v₁ he₁
        have hv₂ : v₂.ty = τ₂ := ih₂.2 v₂ he₂
        subst hv₁ hv₂
        simp_all [eval, bind, Except.bind]
        exact ⟨evalBinOp_ne_typeError hop, fun v' hv' => evalBinOp_typed hop hv'⟩
  | and e₁ e₂ _ _ ih₁ ih₂ =>
    cases he₁ : eval σ e₁ with
    | error err =>
      have ha₁ : err ≠ .typeError := fun h => ih₁.1 (h ▸ he₁)
      simp [eval, he₁, bind, Except.bind, ha₁]
    | ok v₁ =>
      obtain ⟨b₁, rfl⟩ := Val.ty_bool (ih₁.2 _ he₁)
      cases b₁
      · simp [eval, he₁, bind, Except.bind, pure, Except.pure, Val.ty]
      · cases he₂ : eval σ e₂ with
        | error err =>
          have ha₂ : err ≠ .typeError := fun h => ih₂.1 (h ▸ he₂)
          simp [eval, he₁, he₂, bind, Except.bind, ha₂]
        | ok v₂ =>
          obtain ⟨b₂, rfl⟩ := Val.ty_bool (ih₂.2 _ he₂)
          simp [eval, he₁, he₂, bind, Except.bind, pure, Except.pure, Val.ty]
  | or e₁ e₂ _ _ ih₁ ih₂ =>
    cases he₁ : eval σ e₁ with
    | error err =>
      have ha₁ : err ≠ .typeError := fun h => ih₁.1 (h ▸ he₁)
      simp [eval, he₁, bind, Except.bind, ha₁]
    | ok v₁ =>
      obtain ⟨b₁, rfl⟩ := Val.ty_bool (ih₁.2 _ he₁)
      cases b₁
      · cases he₂ : eval σ e₂ with
        | error err =>
          have ha₂ : err ≠ .typeError := fun h => ih₂.1 (h ▸ he₂)
          simp [eval, he₁, he₂, bind, Except.bind, ha₂]
        | ok v₂ =>
          obtain ⟨b₂, rfl⟩ := Val.ty_bool (ih₂.2 _ he₂)
          simp [eval, he₁, he₂, bind, Except.bind, pure, Except.pure, Val.ty]
      · simp [eval, he₁, bind, Except.bind, pure, Except.pure, Val.ty]

end Boa
