import Church.Fifth
import Church.Stock
import Church.Pressure

/-! The exact four-frame restart and its numerical comparison. -/
namespace Church.Restart
open T Buchholz Buchholz.Term
local infixl:70 " ⊙ " => T.app
local notation "S" => T.atom 1

def first (i : Nat) := (atom (i+1) ⊙ atom (i+1)) ⊙ atom (i+1)
def second (i : Nat) := atom (i+1) ⊙ atom (i+1)
def trigger (i : Nat) := atom (i+2) ⊙ second i ⊙ first i

def surround (i : Nat) (z : T) := grow z (i+1) 2 ⊙ second i ⊙ first i ⊙ atom i

def many (i : Nat) : Nat → T → T
  | 0, t => t
  | k+1, t => surround i (many i k t)

/-- Fire on the last trigger and trim its original siblings only after
the copy has moved inside the fourth high frame. -/
theorem fire (n i k : Nat) :
    Basic n 2 (rep (trigger i) (k+1) (atom i))
      (surround i (rep (trigger i) k (atom i))) := by
  let y := rep (trigger i) k (atom i)
  have cut : Basic n 2 y (atom i) := Basic.fewer (trigger i) (atom i) (Nat.zero_le _)
  exact (Basic.pos (i+1) (second i) (first i) y).trans (cut.right _)

theorem restart (n i x : Nat) (hi : 1 ≤ i) :
    Basic n 2 (rep (trigger i) (x+3) (atom i))
      (many i (x+1) (Carry.pad S)) := by
  induction x with
  | zero =>
    have low : Basic n 2 (trigger i) S := Carry.toRoot _ (by change 1 ≤ i+1; omega)
    have fin := low.repBoth (Basic.lower (n:=n) (c:=2) hi) 2
    exact (fire n i 2).trans ((((fin.growBoth (Nat.le_refl (i+1)) 2).left _).left _).left _)
  | succ x ih =>
    exact (fire n i (x+3)).trans ((((ih.growBoth (Nat.le_refl (i+1)) 2).left _).left _).left _)

open Pressure

private theorem two {b : Term} (p : OT (D 0 b)) (h : nil < b) :
    OT (plusOne (plusOne (D 0 b))) :=
  .cons p.expose.1 p.expose.2
    (.cons .nil (below_nil _ _) (.single .nil (below_nil _ _)) (.inr rfl)) (.inl (Less.arg h))

private theorem small {b : Term} {n : Nat} (hn : 3 ≤ n) (h : nil < b)
    (p : Fits n b) (q : ∀ u, load u b ≤ n) : Fits n (plusOne (plusOne (D 0 b))) := by
  change Fits n (cons 0 b (copies 0 nil 2))
  refine .cons p (fit_copies _ _ hn) ?_ (fun u _ => q u)
  have ne : nil ≠ b := fun e => contra h (.inr e.symm)
  simp only [copies,run,ne,and_false,ite_false]
  omega

private theorem short {n : Nat} (hn : 5 ≤ n) (u : Nat) :
    Fits n (Fourth.bound u 3) ∧ ∀ j, load j (Fourth.bound u 3) ≤ n := by
  have aux (k : Nat) (hk : k+2 ≤ n) :
      Fits n (Fourth.bound u k) ∧ ∀ j, load j (Fourth.bound u k) ≤ k+2 := by
    induction k with
    | zero =>
      constructor
      · exact .cons (.cons .nil .nil (by simp [run]; omega) (by simp [load]))
          .nil (by simp [run]; omega) (by intro j _; simp [one,D,load]; omega)
      · intro j
        simp only [Fourth.bound,D,one,load]
        repeat' first | omega | split
    | succ k ih =>
      have t := ih (by omega)
      constructor
      · exact .cons t.1 .nil (by simp [run]; omega) (fun j _ => Nat.le_trans (t.2 j) (by omega))
      · intro j
        have := t.2 j
        rw [Fourth.bound, D, load, load]
        repeat' first | omega | split
  exact ⟨(aux 3 hn).1,fun j => Nat.le_trans ((aux 3 hn).2 j) hn⟩

def row (u : Nat) : CountableOT := ⟨Fifth.row u,Fifth.row_ot u,Less.index (by decide)⟩
def old (u : Nat) : CountableOT :=
  ⟨plusOne (plusOne (Fourth.limit u)),two (Fourth.limit_ot u) Less.nil,Less.index (by decide)⟩

theorem beats {n : Nat} (hn : 5 ≤ n) (u : Nat) :
    (old u).F n < (row u).F n :=
  F_strict (Fifth.improves u) (by omega)
    (small (by omega) Less.nil (short hn u).1 (short hn u).2)

def fourth (u : Nat) : CountableOT :=
  ⟨Fourth.limit u,Fourth.limit_ot u,Less.index (by decide)⟩
def previous (u : Nat) : CountableOT :=
  ⟨plusOne (plusOne (Clusters.row u)),two (Clusters.row_ot u) Less.nil,Less.index (by decide)⟩

theorem fourth_beats {n : Nat} (hn : 4 ≤ n) (u : Nat) :
    (previous u).F n < (fourth u).F n := by
  have lt := trans (Fourth.improves u 2 (Nat.le_refl _)) ((Fourth.branches u).smaller 2)
  apply F_strict lt (by omega)
  exact small (b:=Pressure.body (u+1) 1 3) (by omega) Less.nil (fit_body (u+1) 1 3 (by omega) (by omega) (by omega))
    (fun j => Nat.le_trans (load_body _ _ _ j) hn)

end Church.Restart
