namespace Boa.Warmup

def hello : String := "Hello, Boa!"

def app {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: app xs ys


def rev {α : Type} : List α → List α
  | [] => []
  | x :: xs => app (rev xs) [x]


def len {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => 1 + len xs

theorem len_app {α : Type} (xs ys : List α) :
  len (app xs ys) = len xs + len ys := by
    induction xs with
    | nil =>
      rw [app, len]
      omega
    | cons x xs ih =>
      rw [app, len]
      rw [len]
      omega

theorem app_nil {α : Type} (xs : List α) : app xs [] = xs := by
  induction xs with
  | nil => rw [app]
  | cons x xs h =>
    rw [app, h]

theorem app_assoc {α : Type} (xs ys zs : List α) :
  app (app xs ys) zs = app xs (app ys zs) := by
  induction xs with
  | nil =>
    repeat rw [app]
  | cons x xs hx =>
    repeat rw [app]
    rw [hx]


theorem rev_app {α : Type} (xs ys : List α) :
  rev (app xs ys) = app (rev ys) (rev xs) := by
  induction xs with
  | nil =>
    rw [app, rev, app_nil]
  | cons z zs hz =>
    rw [app, rev, hz, rev, app_assoc]


theorem rev_rev {α : Type} (xs : List α) : rev (rev xs) = xs := by
  induction xs with
  | nil =>
    repeat rw [rev]
  | cons x xs hx =>
    rw [rev]
    induction xs with
    | nil =>
      rw [rev, app]
      repeat rw [rev]
      rw [app]
    | cons y ys hy =>
      rw [rev_app, hx, rev, rev, app, app, app]

inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (x : α) (r : Tree α)

def mirror {α : Type} : Tree α → Tree α
  | .leaf => Tree.leaf
  | .node l x r => .node (mirror r) x (mirror l)

def size {α : Type} : Tree α → Nat
  | .leaf => 0
  | .node l _ r => (size l) + 1 + (size r)

theorem mirror_mirror {α : Type} (t : Tree α) : mirror (mirror t) = t := by
  induction t with
  | leaf => repeat rw [mirror]
  | node l x r hl hr =>
    repeat rw [mirror]
    rw [hl, hr]

theorem size_mirror {α : Type} (t : Tree α) : size (mirror t) = size t := by
  induction t with
  | leaf => rw [mirror]
  | node l x r hl hr =>
    rw [mirror, size, size]
    rw [hl, hr]
    omega


end Boa.Warmup
