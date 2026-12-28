import Church.Game

/-! Termination of the single-tree game from report 315, including
arbitrary finite copy depths and repetition counts.

The auxiliary special move needs every ancestor above its cutoff. In
particular, we add it at the *whole tree* only. Using Hit.left on a
special move would skip the check on a newly attached ancestor.
-/
namespace Church.Paint
open T
local infixl:70 " ⊙ " => T.app

namespace Proof315

variable {a b t u : T} {i j : Nat}

theorem changed (i : Nat) (a : T) : root (changeRoot i a) = i := by
  induction a with
  | atom => rfl
  | app _ _ _ ih => exact ih

theorem same (a : T) : changeRoot (root a) a = a := by
  induction a with
  | atom => rfl
  | app f a _ ih => exact congrArg (app f) ih

theorem twice (i j : Nat) (a : T) : changeRoot i (changeRoot j a) = changeRoot i a := by
  induction a with
  | atom => rfl
  | app f a _ ih => exact congrArg (app f) ih

theorem lower (h : i < root a) : Trim (changeRoot i a) a := by
  induction a with
  | atom => exact .lower h
  | app f a _ ih => exact .right f (ih h)

theorem trimmed (h : Trim a b) : Ordinary a b := by
  induction h with
  | drop => exact .drop _ _
  | lower lt => exact .lower lt
  | left _ _ ih => exact .left _ ih
  | right _ h => exact .right _ h

theorem trimChange (h : Trim a b) (i : Nat) :
    changeRoot i a = changeRoot i b ∨ Trim (changeRoot i a) (changeRoot i b) := by
  induction h with
  | drop => exact .inr (.drop _ _)
  | lower => exact .inl rfl
  | left _ h _ => exact .inr (.left _ h)
  | right f _ ih =>
    rcases ih with eq | trim
    · exact .inl (congrArg (app f) eq)
    · exact .inr (.right f trim)

theorem trimLe (h : Trim a b) : root a ≤ root b := by
  induction h with
  | drop | left => exact Nat.le_refl _
  | lower lt => exact Nat.le_of_lt lt
  | right _ _ ih => exact ih

theorem ordinaryLe (h : Ordinary a b) : root a ≤ root b := by
  induction h with
  | drop | left | copy => exact Nat.le_refl _
  | lower lt => exact Nat.le_of_lt lt
  | right _ h => simp only [root]; exact trimLe h
  | contract t i _ => exact Nat.le_of_eq (changed i t)
  | «repeat» a b k => exact Nat.le_of_eq (root_rep a b k)
  | special _ _ _ _ _ no => exact no.elim

def weight : T → Nat
  | atom j => j+1
  | f ⊙ a => weight f + weight a + 1

theorem smaller (h : Trim a b) : weight a < weight b := by
  induction h <;> simp only [weight] <;> omega

theorem last (xs : List T) : xs = [] ∨ ∃ ys u, xs = ys ++ [u] := by
  induction xs with
  | nil => exact .inl rfl
  | cons a xs ih =>
    rcases ih with rfl | ⟨ys,u,rfl⟩
    · exact .inr ⟨[],a,rfl⟩
    · exact .inr ⟨a :: ys,u,rfl⟩

/-- Only ordinary moves can be lifted past an arbitrary new ancestor.
Special moves have to pass the ancestor test along their whole spine. -/
def Aug (ok : Nat → T → Prop) (a b : T) : Prop :=
  Ordinary a b ∨ ∃ j xs z, a = plug z xs ∧ b = plug (atom (j+1)) xs ∧
    (∀ t ∈ xs, j < root t) ∧ root z ≤ j ∧ ok j z

variable {p q : Nat → T → Prop}

theorem augLe (h : Aug p a b) : root a ≤ root b := by
  rcases h with raw | ⟨j,xs,z,rfl,rfl,_,lo,_⟩
  · exact ordinaryLe raw
  rcases last xs with rfl | ⟨ys,v,rfl⟩
  · exact Nat.le_trans lo (Nat.le_succ j)
  · rw [plug_end, plug_end]
    exact Nat.le_refl _

theorem allowBelow (h : Aug p a b) (hb : root b ≤ i)
    (inc : ∀ j, j < i → ∀ z, p j z → q j z) : Aug q a b := by
  rcases h with raw | ⟨j,xs,z,rfl,rfl,hi,lo,ok⟩
  · exact .inl raw
  refine .inr ⟨j,xs,z,rfl,rfl,hi,lo,inc j ?_ z ok⟩
  rcases last xs with rfl | ⟨ys,v,rfl⟩
  · exact hb
  · rw [plug_end] at hb
    exact Nat.lt_of_lt_of_le (hi v (by simp)) hb

theorem restrict (inc : ∀ j, j < i → ∀ z, q j z → p j z)
    (h : Acc (Aug p) a) (ha : root a ≤ i) : Acc (Aug q) a := by
  induction h with
  | intro a _ ih =>
    exact .intro _ fun b step =>
      ih b (allowBelow step ha inc) (Nat.le_trans (augLe step) ha)

/-- For a replacement with root at most i, allow special moves only at
strictly smaller cutoffs. The recursion is on natural numbers alone. -/
def allow (i : Nat) (a : T) : Prop :=
  Acc (Aug (fun j z => if _h : j < i then allow j z else False)) a
termination_by i
decreasing_by assumption

abbrev Safe := Acc (Aug allow)

theorem permission (ha : root a ≤ i) : allow i a ↔ Safe a := by
  rw [allow]
  constructor
  · exact fun h => restrict (fun j hj z hz => by simpa [hj] using hz) h ha
  · exact fun h => restrict (fun j hj z hz => by simpa [hj] using hz) h ha

theorem leaf (i : Nat) : Safe (atom i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    refine .intro _ ?_
    intro z move
    rcases move with raw | ⟨j,xs,v,rfl,eq,hi,lo,ok⟩
    · generalize hb : atom i = t at raw
      cases raw with
      | lower lt => cases hb; exact ih _ lt
      | special _ _ _ _ _ no => exact no.elim
      | drop | left | right | contract | «repeat» | copy => contradiction
    · rcases last xs with rfl | ⟨ys,w,rfl⟩
      · exact (permission lo).mp ok
      · rw [plug_end] at eq
        contradiction


def Strong (a : T) : Prop := ∀ i, Safe (changeRoot i a)

theorem Strong.safe (h : Strong a) : Safe a := by
  simpa only [same] using h (root a)

theorem Strong.change (h : Strong a) (j : Nat) : Strong (changeRoot j a) := by
  intro i
  rw [twice]
  exact h i

theorem Strong.trim (h : Strong a) (m : Trim b a) : Strong b := by
  intro i
  rcases trimChange m i with eq | tr
  · rw [eq]; exact h i
  · exact (h i).inv (.inl (trimmed tr))

theorem safeLower (h : Safe t) (le : i ≤ root t) : Safe (changeRoot i t) := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · rwa [same]
  · exact h.inv (.inl (trimmed (lower lt)))

/-- The induction hypothesis on the active child is simultaneous in
all residual trees with arbitrary changes of root label. -/
def Attach (t : T) : Prop := ∀ u, Strong u → Safe (t ⊙ u)

theorem replicated (h : Attach t) (hu : Strong u) (k : Nat) :
    Strong (rep t k u) := by
  induction k with
  | zero => exact hu
  | succ k ih => exact fun i => h _ (ih.change i)

/-- The nested replacement is legal at the original child for every k.
Its k+1 case is itself obtained by attaching to the k case. -/
theorem nested (j : Nat) (xs : List T) (hi : ∀ t ∈ xs, j < root t)
    (ih : ∀ y, Aug allow y (plug (atom (j+1)) xs) → Attach y)
    (hu : Strong u) (k : Nat) : Attach (plug (nest xs (changeRoot j u) k) xs) := by
  induction k with
  | zero =>
    have lo : root (atom 0) ≤ j := Nat.zero_le _
    exact ih _ (.inr ⟨j,xs,atom 0,rfl,rfl,hi,lo,(permission lo).mpr (leaf _)⟩)
  | succ k prev =>
    let z := nest xs (changeRoot j u) (k+1)
    have lo : root z ≤ j := Nat.le_of_eq (changed _ _)
    have ok : Safe z := prev _ (hu.change j)
    exact ih _ (.inr ⟨j,xs,z,rfl,rfl,hi,lo,(permission lo).mpr ok⟩)

theorem attached (h : Safe t) : Attach t := by
  induction h with
  | intro t below ih =>
    intro u hu
    induction u using (measure weight).wf.induction with
    | h u small =>
      refine .intro _ ?_
      intro z step
      rcases step with raw | ⟨j,xs,v,rfl,eq,hi,lo,ok⟩
      · generalize e : t ⊙ u = w at raw
        cases raw with
        | drop =>
          cases e
          exact hu.safe
        | lower => contradiction
        | left _ p =>
          cases e
          exact ih _ (.inl p) _ hu
        | right _ p =>
          cases e
          exact small _ (smaller p) (hu.trim p)
        | contract a i le =>
          cases e
          exact safeLower (.intro _ below) le
        | «repeat» a b k =>
          cases e
          exact (replicated (ih _ (.inl (.drop _ _))) hu k).safe
        | copy j xs a k hi _ =>
          cases e
          exact nested j xs hi ih hu k _ hu
        | special _ _ _ _ _ no => exact no.elim
      · rcases last xs with rfl | ⟨ys,w,rfl⟩
        · contradiction
        rw [plug_end] at eq ⊢
        cases eq
        exact ih _ (.inr ⟨j,ys,v,rfl,rfl,fun x h => hi x (by simp [h]),lo,ok⟩) _ hu

theorem allStrong (t : T) : Strong t := by
  induction t with
  | atom => exact leaf
  | app f a h g => exact fun i => attached h.safe _ (g.change i)

theorem forget (h : Safe t) : Acc Ordinary t := by
  induction h with
  | intro _ _ ih => exact .intro _ fun _ p => ih _ (.inl p)

end Proof315

theorem ordinary_wf : WellFounded Ordinary :=
  ⟨fun t => Proof315.forget (Proof315.allStrong t).safe⟩

end Church.Paint
