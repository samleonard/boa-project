namespace Boa

-- [core]
abbrev Ident := String

-- [core]
inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  deriving Repr, DecidableEq

-- [core]
inductive UnOp where
  | neg | not
  deriving Repr, DecidableEq

-- [core]
inductive BinOp where
  | add | sub | mul | div | mod
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq

-- [core]
inductive Expr where
  | lit (v : Val)
  | var (x : Ident)
  | unop (op : UnOp) (e : Expr)
  | binop (op : BinOp) (e₁ e₂ : Expr)
  | and (e₁ e₂ : Expr)
  | or (e₁ e₂ : Expr)
  deriving Repr, DecidableEq

-- [core]
inductive Error where
  | typeError | divByZero | assertFail
  deriving Repr, DecidableEq

-- [core]
abbrev Store := Ident → Val

-- [core]
def evalUnOp : UnOp → Val → Except Error Val
  | .neg, .int n => .ok (.int (-n))
  | .not, .bool b => .ok (.bool !b)
  | _, _ => .error .typeError

-- [core]
def evalBinOp : BinOp → Val → Val → Except Error Val
  | .add, .int a, .int b => .ok (.int (a+b))
  | .sub, .int a, .int b => .ok (.int (a-b))
  | .mul, .int a, .int b => .ok (.int (a*b))
  | .div, .int _, .int 0 => .error .divByZero
  | .div, .int a, .int b => .ok (.int (.fdiv a b))
  | .mod, .int _, .int 0 => .error .divByZero
  | .mod, .int a, .int b => .ok (.int (.fmod a b))
  | .eq, .int a, .int b | .eq, .bool a, .bool b => .ok (.bool (a=b))
  | .ne, .int a, .int b | .ne, .bool a, .bool b => .ok (.bool (a≠b))
  | .lt, .int a, .int b => .ok (.bool (a<b))
  | .le, .int a, .int b => .ok (.bool (a≤b))
  | .gt, .int a, .int b => .ok (.bool (a>b))
  | .ge, .int a, .int b => .ok (.bool (a≥b))
  | _, _, _ => .error .typeError

-- [core]
def eval (σ : Store) : Expr → Except Error Val
  | .lit v => .ok v
  | .var x => .ok (σ x)
  | .unop op e => do
    let v ← eval σ e
    return ← evalUnOp op v
  | .binop op e₁ e₂ => do
    let v₁ ← eval σ e₁
    let v₂ ← eval σ e₂
    return ← evalBinOp op v₁ v₂
  | .and e₁ e₂ => do
    match ← eval σ e₁ with
    | .bool true =>
      match ← eval σ e₂ with
      | .bool b => return .bool b
      | _ => throw .typeError
    | .bool false => return .bool false
    | _ => throw .typeError
  | .or e₁ e₂ => do
    match ← eval σ e₁ with
    | .bool true => return .bool true
    | .bool false =>
      match ← eval σ e₂ with
      | .bool b => return .bool b
      | _ => throw .typeError
    | _ => throw .typeError

-- [study]
theorem eval_and_false (σ : Store) (e : Expr) :
    eval σ (.and (.lit (.bool false)) e) = .ok (.bool false) := by
  simp [eval, bind, Except.bind, pure, Except.pure]

-- [study]
theorem eval_or_true (σ : Store) (e : Expr) :
    eval σ (.or (.lit (.bool true)) e) = .ok (.bool true) := by
  simp [eval, bind, Except.bind, pure, Except.pure]

-- [study]
theorem not_not_counterexample :
    ∃ (σ : Store) (e : Expr), eval σ (.unop .not (.unop .not e)) ≠ eval σ e := by
  exists fun _ => .int 0, Expr.lit (.int 1)
  simp [eval, bind, Except.bind, evalUnOp]

-- [study]
theorem eval_not_not (σ : Store) (e : Expr) (b : Bool) (h : eval σ e = .ok (.bool b)) :
    eval σ (.unop .not (.unop .not e)) = eval σ e := by
  simp [h, eval, bind, Except.bind, evalUnOp]

-- [study]
theorem mul_zero_counterexample :
    ∃ (σ : Store) (e : Expr), eval σ (.binop .mul e (.lit (.int 0))) ≠ .ok (.int 0) := by
  exists fun _ => .int 0, Expr.lit (.bool true)
  simp [eval, bind, Except.bind, evalBinOp]

-- [study]
theorem eval_mul_zero (σ : Store) (e : Expr) (n : Int) (h : eval σ e = .ok (.int n)) :
    eval σ (.binop .mul e (.lit (.int 0))) = .ok (.int 0) := by
  simp [h, eval, bind, Except.bind, evalBinOp]

def mkUnOp : UnOp → Expr → Expr
  | op, .lit v => match evalUnOp op v with
    | .ok v' => .lit v'
    | .error _ => .unop op (.lit v)
  | op, e => .unop op e

theorem eval_mkUnOp (σ : Store) (op : UnOp) (e : Expr) :
    eval σ (mkUnOp op e) = eval σ (.unop op e) := by
  simp only [eval, bind, Except.bind, mkUnOp]
  cases e with
  | lit v =>
    simp only [eval]
    cases h : evalUnOp op v with
    | ok => simp [eval]
    | error => simp [eval, bind, Except.bind, h]
  | _ => simp [eval, bind, Except.bind]

#check Eq

def mkBinOp : BinOp → Expr → Expr → Expr
  | op, .lit v₁, .lit v₂ => match evalBinOp op v₁ v₂ with
    | .ok v' => .lit v'
    | .error _ => .binop op (.lit v₁) (.lit v₂)
  | op, e₁, e₂ => .binop op e₁ e₂

theorem eval_mkBinOp (σ : Store) (op : BinOp) (e₁ : Expr) (e₂ : Expr) :
    eval σ (mkBinOp op e₁ e₂) = eval σ (.binop op e₁ e₂) := by
  simp only [eval, bind, Except.bind, mkBinOp]
  cases e₁ with
  | lit v₁ =>
    cases e₂ with
    | lit v₂ =>
      simp only [eval]
      cases h : evalBinOp op v₁ v₂ with
      | ok => simp [eval]
      | error => simp [eval, bind, Except.bind, h]
    | _ => simp [eval, bind, Except.bind]
  | _ => simp [eval, bind, Except.bind]

def mkAnd : Expr → Expr → Expr
  | .lit (.bool false), _ => .lit (.bool false)
  | e₁, e₂ => .and e₁ e₂

theorem eval_mkAnd (σ : Store) (e₁ : Expr) (e₂ : Expr) :
    eval σ (mkAnd e₁ e₂) = eval σ (.and e₁ e₂) := by
  unfold mkAnd
  split <;> rfl

def mkOr : Expr → Expr → Expr
  | .lit (.bool true), _ => .lit (.bool true)
  | e₁, e₂ => .or e₁ e₂

theorem eval_mkOr (σ : Store) (e₁ : Expr) (e₂ : Expr) :
    eval σ (mkOr e₁ e₂) = eval σ (.or e₁ e₂) := by
  unfold mkOr
  split <;> rfl

-- [core]
def simplify : Expr → Expr
  | .lit v  => .lit v
  | .var x => .var x
  | .unop op e => mkUnOp op (simplify e)
  | .binop op e₁ e₂ => mkBinOp op (simplify e₁) (simplify e₂)
  | .and e₁ e₂ => mkAnd (simplify e₁) (simplify e₂)
  | .or e₁ e₂ => mkOr (simplify e₁) (simplify e₂)

-- [core]
theorem eval_simplify (σ : Store) (e : Expr) : eval σ (simplify e) = eval σ e := by
  induction e with
  | lit => simp [simplify, eval]
  | var => simp [simplify, eval]
  | unop op e => simp_all [simplify, eval, eval_mkUnOp]
  | binop op e₁ e₂ => simp_all [simplify, eval, eval_mkBinOp]
  | and e₁ e₂ => simp_all [simplify, eval, eval_mkAnd]
  | or e₁ e₂ => simp_all [simplify, eval, eval_mkOr]

end Boa
