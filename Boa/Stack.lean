import Boa.Arith
namespace Boa

inductive Instr where
  | push (n : Int)
  | load (x : String)
  | add
  | sub
  | mul
  | neg
  deriving Repr, DecidableEq

def exec (env : Env) : List Instr → List Int → Option (List Int)
  | [], s => some s
  | (.push n)::xs, s => exec env xs (n::s)
  | (.load x)::xs, s => exec env xs ((env x)::s)
  | .neg::xs, a::s => exec env xs (-a::s)
  | .add::xs, b::a::s => exec env xs ((a+b)::s)
  | .sub::xs, b::a::s => exec env xs ((a-b)::s)
  | .mul::xs, b::a::s => exec env xs ((a*b)::s)
  | _, _ => none

def compile : Expr → List Instr
  | .num n => [.push n]
  | .var x => [.load x]
  | .neg e => (compile e) ++ [.neg]
  | .add e₁ e₂ => (compile e₁) ++ (compile e₂) ++ [.add]
  | .sub e₁ e₂ => (compile e₁) ++ (compile e₂) ++ [.sub]
  | .mul e₁ e₂ => (compile e₁) ++ (compile e₂) ++ [.mul]

theorem exec_compile_append (env : Env) (e : Expr) (is : List Instr) (s : List Int) :
    exec env (compile e ++ is) s = exec env is (eval env e :: s) := by
  induction e generalizing s is with
  | num => simp [eval, compile, exec]
  | var => simp [eval, compile, exec]
  | neg e h => simp [compile, eval, exec, h]
  | _ e₁ e₂ h₁ h₂ => simp [compile, eval, exec, h₁, h₂]

theorem exec_compile (env : Env) (e : Expr) :
    exec env (compile e) [] = some [eval env e] := by
    simpa [eval, compile, exec] using exec_compile_append env e [] []

theorem exec_append (env : Env) (is₁ is₂ : List Instr) (s : List Int) :
    exec env (is₁ ++ is₂) s = (exec env is₁ s).bind (exec env is₂) := by
  induction is₁ generalizing s is₂ with
  | nil => simp [exec]
  | cons x _ ih =>
    cases x with
    | push => simp [exec, ih]
    | load => simp [exec, ih]
    | neg =>
      cases s with
      | nil => simp [exec]
      | cons => simp [exec, ih]
    | _ =>
      rcases s with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp [exec]
      · simp [exec]
      · simp [exec, ih]

def height : List Instr → Nat → Option Nat
  | [], n => some n
  | (.push _)::xs, n => height xs (n+1)
  | (.load _)::xs, n => height xs (n+1)
  | .neg::xs, n+1 => height xs (n+1)
  | _::xs, n+2 => height xs (n+1)
  | _, _ => none

theorem height_append (is₁ is₂ : List Instr) (n : Nat) :
    height (is₁ ++ is₂) n = (height is₁ n).bind (height is₂) := by
    induction is₁ generalizing n is₂ with
    | nil => simp [height]
    | cons x xs ih =>
      cases x with
      | push => simp [height, ih]
      | load => simp [height, ih]
      | neg =>
        cases n with
        | zero => simp [height]
        | succ => simp [height, ih]
      | _ =>
        rcases n with _ | _ | n
        · simp [height]
        · simp [height]
        · simp [height, ih]



theorem height_compile (e : Expr) (n : Nat) :
    height (compile e) n = some (n + 1) := by
    induction e generalizing n with
    | num _ => simp [compile, height]
    | var _ => simp [compile, height]
    | neg _ h => simp [compile, height, h, height_append]
    | _ _ _ h₁ h₂ =>
      simp [compile, height, height_append, h₁, h₂]

theorem exec_of_height (env : Env) (is : List Instr) (s : List Int) (m : Nat)
    (h : height is s.length = some m) :
    ∃ s', exec env is s = some s' ∧ s'.length = m := by
    induction is generalizing m s with
    | nil =>
      simp_all [exec, height]
    | cons x xs ih =>
      cases x with
      | push | load =>
        simp [height] at h
        simp [exec]
        exact ih _ _ h
      | neg =>
        cases s
        · simp [height] at h
        · simp [height] at h
          simp [exec]
          exact ih _ _ h
      | _ =>
        cases s with
        | nil => simp [height] at h
        | cons y ys =>
          cases ys
          · simp [height] at h
          · simp [height] at h
            simp [exec]
            exact ih _ _ h

end Boa
