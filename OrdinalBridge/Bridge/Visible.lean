import Bridge.Play
import Bridge.RankOps

noncomputable section
namespace Bridge.TreeRank
open Church Church.T Church.Paint Church.Buchholz Church.Buchholz.Term

open Classical in
def cup (a b : Term) := if a < b then b else a

variable {a b c d : Term}
theorem cup_l (a b : Term) : a ≤ cup a b := by
  unfold cup
  split
  · exact Or.inl (by assumption)
  · exact Or.inr rfl
theorem cup_r (a b : Term) : b ≤ cup a b := by
  unfold cup
  split
  · exact Or.inr rfl
  · exact flip (by assumption)
theorem cup_le (p : a ≤ c) (q : b ≤ c) : cup a b ≤ c := by
  unfold cup
  split <;> assumption
theorem cup_case (a b : Term) : cup a b = a ∨ cup a b = b := by
  unfold cup
  split <;> simp
theorem cup_mono (p : a ≤ c) (q : b ≤ d) : cup a b ≤ cup c d :=
  cup_le (le_le p (cup_l _ _)) (le_le q (cup_r _ _))

variable [cut : Ceiling]

/-- At each node store the sorted list of child principals and a
function giving the largest visible argument for each threshold. -/
def dataT : T → Term × (Nat → Term)
 | atom _ => (nil, fun _ => nil)
 | app f a =>
    let p := dataT f
    let q := dataT a
    let b := push (p.2 (root f)) p.1
    (ins (root f) b q.1, fun i =>
      cup (if i ≤ root f then cup b (p.2 i) else nil) (q.2 i))

def R (t : T) := (dataT t).1
def M (t : T) (i : Nat) := (dataT t).2 i
def A (t : T) := push (M t (root t)) (R t)
def V (t : T) := D (root t) (A t)
def vis (t : T) (i : Nat) := if i ≤ root t then cup (A t) (M t i) else nil

@[simp] theorem R_atom (j : Nat) : R (atom j) = nil := rfl
@[simp] theorem M_atom (j i : Nat) : M (atom j) i = nil := rfl
@[simp] theorem R_app (f a : T) : R (app f a) = ins (root f) (A f) (R a) := rfl
@[simp] theorem M_app (f a : T) (i : Nat) :
    M (app f a) i = cup (vis f i) (M a i) := rfl

/-- Physical labels must be below the auxiliary index used in push. -/
def Safe : T → Prop
 | atom j => j < (cut.offset+2)
 | app f a => Safe f ∧ Safe a

theorem root_safe {t : T} (h : Safe t) : root t < (cut.offset+2) := by
  induction t with
  | atom => exact h
  | app _ _ _ ih => exact ih h.2

end Bridge.TreeRank
