import Std

/-! Report 439. Finite, type-changing iteration.
The theorem is parametric in the semantic transport rules. It does not
assume the existence of solutions to recursive equations on list indices.
The lambda-calculus interpretation is the separate argument in the note. -/
namespace Church.ForestReset

inductive Ix
| nil
| cons (entry tail : Ix)

open Ix

inductive Below : Ix → Ix → Prop
| top (t) : Below t nil
| pair {u v s t} : Below v u → Below s t → Below (cons u s) (cons v t)

theorem refl (a : Ix) : Below a a := by
  induction a with
  | nil => exact .top _
  | cons _ _ ih jh => exact .pair ih jh

def alt : Nat → Ix → Ix
| 0, _ => nil
| 1, t => cons t nil
| n+2, t => cons t (cons nil (alt n t))

theorem alt_le {a b : Nat} {s t : Ix} (len : b ≤ a) (entry : Below t s) :
    Below (alt a s) (alt b t) := by
  match b with
  | 0 => exact .top _
  | 1 =>
    cases a with
    | zero => omega
    | succ a =>
      cases a <;> exact .pair entry (.top _)
  | b+2 =>
    match a with
    | 0 | 1 => omega
    | a+2 => exact .pair entry (.pair (.top _) (alt_le (by omega : b ≤ a) entry))
termination_by b

/-- Swap the parameters and shorten the old width before recursing. -/
def tree (a b : Nat) : Ix :=
  if a = 0 then nil else alt a (tree b (a-4))
termination_by a+b
decreasing_by omega

theorem tree_le {a b c d : Nat} (h : c ≤ a) (k : b ≤ d) :
    Below (tree a b) (tree c d) := by
  rw [tree.eq_def a b, tree.eq_def c d]
  split
  · rename_i e
    rw [ite_eq_left (by omega : c = 0)]
    exact .top _
  split
  · exact .top _
  · exact alt_le h (tree_le k (by omega : c-4 ≤ a-4))
termination_by a+b+c+d
decreasing_by omega

def start (L i : Nat) := tree (i-3) L
def out (L i : Nat) := alt L (start L (i-1))

def stack (L : Nat) : Nat → Ix
| 0 => nil
| n+1 => cons (out L (n+1)) (stack L n)

def row (L i : Nat) : Nat → Ix
| 0 => start L i
| j+1 => cons (start L (i-1)) (cons nil (row L i j))

theorem out_start {L i j : Nat} (hi : i ≤ L+3) (hj : j ≤ L+4) :
    Below (out L j) (start L i) := by
  unfold out start
  rw [tree.eq_def (i-3) L]
  split
  · exact .top _
  · exact alt_le (by omega) (tree_le (by omega) (by omega))

theorem alt_stack {L n z : Nat} {t : Ix} (h : n ≤ z)
    (ht : ∀ j, 1 ≤ j → j ≤ n → Below (out L j) t) :
    Below (alt z t) (stack L n) := by
  match n with
  | 0 => exact .top _
  | 1 =>
    match z with
    | 0 => omega
    | 1 | _+2 => exact .pair (ht 1 (by omega) (by omega)) (.top _)
  | n+2 =>
    match z with
    | 0 | 1 => omega
    | z+2 =>
      exact .pair (ht _ (by omega) (by omega))
        (.pair (.top _) (alt_stack (by omega : n ≤ z) (fun j a b => ht j a (by omega))))
termination_by n

theorem wide {L i : Nat} (hi : i ≤ L+3) (j n : Nat) (hn : n ≤ i-3) :
    Below (row L i j) (stack L n) := by
  induction j generalizing n with
  | zero =>
    simp only [row, start]
    rw [tree.eq_def (i-3) L]
    split
    · have h : n = 0 := by omega
      subst n
      exact .top _
    apply alt_stack hn
    intro k _ hk
    unfold out start
    rw [tree.eq_def L (i-3-4)]
    split
    · exact .top _
    exact alt_le (by omega) (tree_le (by omega) (by omega))
  | succ j ih =>
    match n with
    | 0 => exact .top _
    | 1 => exact .pair (out_start (by omega) (by simp <;> omega)) (.top _)
    | n+2 => exact .pair (out_start (by omega) (by simp <;> omega)) (.pair (.top _) (ih n (by omega)))

theorem repeatable {L i : Nat} (hi : i ≤ L+3) (j : Nat) :
    Below (row L i (j+1)) (stack L (i-1)) := by
  match i with
  | 0 | 1 => exact .top _
  | 2 => exact .pair (out_start (by omega) (by simp <;> omega)) (.top _)
  | i+3 =>
    exact .pair (out_start (by omega) (by simp <;> omega)) (.pair (.top _) (wide hi j i (by omega)))

theorem finish (L i j : Nat) :
    Below (row L i j) (alt (2*j) (start L (i-1))) := by
  induction j with
  | zero => exact .top _
  | succ j ih =>
    rw [Nat.mul_succ]
    exact .pair (refl _) (.pair (.top _) ih)

/-- The interface to the semantic proof of report 439. -/
structure Rules (α : Type) (K : Nat) where
  app : α → α → α
  Y : α → α
  seed : α
  J : Ix → Ix → α → Prop
  normal : α → Prop
  rigid : ∀ a b, J a b seed
  test : ∀ {a b x}, J a b x → normal x
  probe : ∀ {a b x}, (∀ z, J nil nil z → J a b (app x z)) → normal x
  weaken : ∀ {a b c x}, Below b c → J a b x → J a c x
  first : ∀ {a b y}, Below b a → J a b y →
    J nil (cons nil (cons nil b)) (app (Y seed) y)
  reset : ∀ {a b r d w x y}, Below b a → J a b y →
    (∀ z, J nil r z → J d w (Nat.repeat (app x) K z)) →
    J (cons w d) (cons r (cons nil b)) (app (Y x) y)

variable {α : Type} {K : Nat} (R : Rules α K)

def x (i : Nat) := Nat.repeat R.Y i R.seed

/-- At each positive rank i, the preceding level supplies the inner K-fold
    call. The intermediate target moves after every use. -/
theorem batch (pos : K > 0) (i : Nat) (hi : i+1 ≤ 2*K+3) (z : α)
    (hz : R.J nil (start (2*K) (i+1)) z) :
    R.J (stack (2*K) i) (out (2*K) (i+1))
      (Nat.repeat (R.app (x R (i+1))) K z) := by
  induction i generalizing z with
  | zero =>
    have h (j : Nat) : R.J nil (row (2*K) 1 j) (Nat.repeat (R.app (x R 1)) j z) := by
      induction j with
      | zero => exact hz
      | succ j ih =>
        have empty : start (2*K) (1-1) = nil := by
          unfold start
          rw [tree.eq_def]
          rfl
        rw [row, empty]
        exact R.first (.top _) ih
    exact R.weaken (finish (2*K) 1 K) (h K)
  | succ i previous =>
    let f := R.app (x R (i+2))
    have step {a b y} (hy : R.J a b y) (le : Below b a) :
        R.J (stack (2*K) (i+1)) (cons (start (2*K) (i+1)) (cons nil b)) (f y) := by
      exact R.reset (x := x R (i+1)) le hy (previous (by omega))
    have h (j : Nat) : R.J (stack (2*K) (i+1)) (row (2*K) (i+2) (j+1))
        (Nat.repeat f (j+1) z) := by
      induction j with
      | zero => exact step hz (.top _)
      | succ j ih =>
        exact step ih (repeatable hi j)
    have hh := h (K-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ K)] at hh
    exact R.weaken (finish (2*K) (i+2) K) hh

theorem normal (pos : K > 0) (n : Nat) (hn : n ≤ 2*K+3) : R.normal (x R n) := by
  cases n with
  | zero => exact R.test (R.rigid nil nil)
  | succ i =>
    cases i with
    | zero => exact R.probe (fun z hz => R.first (.top _) hz)
    | succ i =>
      exact R.probe (fun z hz => R.reset (x := x R (i+1)) (.top _) hz
        (batch R pos i (by omega)))

theorem base24 {β : Type} (M : Rules β 16777216) :
    M.normal (x M 33554432) :=
  normal M (by decide) _ (by decide)

end Church.ForestReset
