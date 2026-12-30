import Church.Skip
import Church.LowEntry
import Church.Restart

/-! Report 549. Two low positions followed by four high ones. -/
namespace Church.Seventh
open T
local infixl:70 " ⊙ " => T.app
local notation "S" => T.atom 1

def trigger (i : Nat) := grow (atom (i+2)) (i+1) 2
def stock (i k : Nat) := rep (trigger i) k (atom i)
def second (i : Nat) := atom (i+1) ⊙ atom i
def first (i : Nat) := second i ⊙ atom i
def block (i : Nat) (t : T) := grow (grow t (i+1) 4 ⊙ second i ⊙ first i) i 4

variable {i n : Nat}

theorem fire (n i k : Nat) : Basic n 2 (stock i (k+1))
    (grow (stock i k) (i+1) 4 ⊙ stock i k) :=
  .pos (i+1) (atom (i+1)) (atom (i+1)) (stock i k)

theorem tag (n i k : Nat) : Basic n 2 (stock i (k+1)) (second i) :=
  (Carry.toRoot (trigger i) (Nat.le_refl (i+1))).both
    (Basic.fewer (trigger i) (atom i) (Nat.zero_le k))

theorem pair (hn : 2 ≤ n) (k : Nat) (hk : 1 ≤ k) :
    Basic n 2 (stock i (k+3)) (block i (stock i k)) := by
  let a := atom (i+1)
  let t := stock i (k+1)
  have cut : Basic n 2 (stock i (k+2)) (atom i) :=
    Basic.fewer (trigger i) (atom i) (Nat.zero_le _)
  have prep : Basic n 2 (stock i (k+2)) (S ⊙ t) :=
    (Carry.toRoot (trigger i) (Nat.succ_pos i)).left _
  have fan := Stairs.four hn (Or.inl rfl : 2 = 2 ∨ 2 = 3) t a a
  have two := ((prep.left a).left a).trans (fan.trans
    ((Basic.fewer t a (show 2 ≤ 4 by decide)).left a))
  have small : Basic n 2 (stock i k) (second i) := by
    cases k with
    | zero => omega
    | succ k => exact tag _ _ _
  have left : Basic n 2 t (grow (stock i k) (i+1) 4 ⊙ second i) :=
    (fire n i k).trans (small.right _)
  have right : Basic n 2 (t ⊙ a) (first i) :=
    (tag n i k).both (.lower (Nat.le_succ i))
  have main := two.trans ((left.both right).both (.lower (Nat.le_succ i)))
  exact (fire n i (k+2)).trans ((main.growBoth (Nat.le_succ i) 2).both cut)

def blocks (i : Nat) : Nat → T
  | 0 => Carry.pad S
  | k+1 => block i (blocks i k)

theorem restart (hn : 2 ≤ n) (hi : 1 ≤ i) (x : Nat) :
    Basic n 2 (stock i (3*x+2)) (blocks i x) := by
  induction x with
  | zero =>
    have h : Basic n 2 (trigger i) S := Carry.toRoot _ (Nat.succ_pos i)
    exact h.repBoth (.lower hi) 2
  | succ x ih =>
    rw [show 3*(x+1)+2 = (3*x+2)+3 by omega]
    refine (pair hn _ (by omega)).trans ?_
    exact (((ih.growBoth (Nat.le_refl (i+1)) 4).left _).left _).growBoth (Nat.le_refl i) 4

open Carry

def frames (i : Nat) := [first i, second i, atom (i+1), atom (i+1), atom (i+1), atom (i+1)]
def packed (i : Nat) := Carry.ready (frames i) (S ⊙ S)

/-- The periodic transfer of report 547 can start from the same five
triggers as the first six-frame block. Its initial path need not be supplied. -/
theorem periodic (hn : 2 ≤ n) (hi : 1 ≤ i) (k r : Nat)
    (hk : k+1 ≤ budget n) (hr : 2*r+1 ≤ budget n) :
    Basic n 2 (stock i 5)
      (grow (Skip.nested i k (first i) (second i) (atom (i+1)) (atom (i+1)) (atom (i+1))
        (atom i) r (packed i ⊙ atom i)) i 3) := by
  let a := atom (i+1)
  have ha : i < root a := Nat.lt_succ_self i
  have pos : high 0 (frames i) := by
    intro f h
    simp only [frames,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact hi | exact Nat.succ_pos _
  have ret : Returns n 2 (pad S) (S ⊙ S) := ⟨Nat.zero_lt_one, fun _ => .refl _⟩
  have rise := (ret.path (Stairs.four hn (.inl rfl)) pos).2 (atom i)
  have start : Basic n 2 (stock i 5) (grow (S ⊙ packed i ⊙ atom i) i 3) :=
    (restart hn hi 1).trans (rise.growBoth (Nat.le_refl i) 3)
  have work : Basic n 2 (packed i) (Skip.entry i (first i) (second i) a a a) := by
    have e : Basic n 2 (S ⊙ (S ⊙ S ⊙ a)) (S ⊙ a) := (Basic.erase _ _).right S
    have drop {t u : T} (p : Basic n 2 t u) (f : T) : Basic n 2 (S ⊙ (t ⊙ f)) (u ⊙ f) :=
      (Basic.erase _ _).trans (p.left f)
    exact drop (drop (drop (drop ((e.left a).right S) a) a) (second i)) (first i)
  have many := (Steps.smallFan (j:=0) (packed i) (atom i) (atom i) hn (by omega) hr).toBasic hn (.inl rfl)
  have sub := Skip.substitute hn hi ha ha ha (x:=first i) (b:=second i) (Nat.le_refl i)
    (Nat.le_refl i) (t:=atom i) rfl k hk (w:=packed i) hi work r
  exact start.trans ((many.trans (sub.left (atom i))).growBoth (Nat.le_refl i) 2)

open Buchholz Buchholz.Term Pressure

def row (u : Nat) : CountableOT :=
  ⟨Fifth.ceiling u 6, Fifth.ceiling_ot u 6, Less.index (by decide)⟩

private theorem two {b : Term} (p : OT (D 0 b)) (h : nil < b) :
    OT (plusOne (plusOne (D 0 b))) :=
  .cons p.expose.1 p.expose.2
    (.cons .nil (below_nil _ _) (.single .nil (below_nil _ _)) (.inr rfl)) (.inl (Less.arg h))

def old (u : Nat) : CountableOT :=
  ⟨plusOne (plusOne (Fifth.row u)),two (Fifth.row_ot u) Less.nil,Less.index (by decide)⟩

theorem beats (hn : 5 ≤ n) (u : Nat) : (old u).F n < (row u).F n := by
  apply F_strict (by exact Less.arg (Less.arg (Less.arg (Less.arg (Less.arg (Less.arg Less.nil)))))) (by omega)
  let d := Pressure.body (u+1) 1 4
  change Fits n (cons 0 d (copies 0 nil 2))
  refine .cons (fit_body (u+1) 1 4 (by omega) (by omega) (by omega)) (fit_copies _ _ (by omega)) ?_ ?_
  · have ne : nil ≠ d := by
      intro h
      exact contra (show nil < d from Less.nil) (.inr h.symm)
    simp only [copies,run,ne,and_false,ite_false]
    omega
  · intro j _
    exact Nat.le_trans (load_body (u+1) 1 4 j) hn

end Church.Seventh
