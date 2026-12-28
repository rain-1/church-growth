import Church.Window

/-! The three-link positive simulation of report 315, after the nested
copy move. No general right congruence is assumed. The only edits in a
right operand prune siblings or lower the label. -/
namespace Church.Paint
open T
local infixl:70 " ⊙ " => T.app

/-- Prune all siblings and keep a single parent with the requested label. -/
theorem prune_right (f t : T) {i : Nat} (h : i ≤ root t) :
    Many (f ⊙ t) (f ⊙ atom i) := by
  induction t with
  | atom j =>
    rcases Nat.eq_or_lt_of_le h with eq | lt
    · change i = j at eq
      rw [eq]
      exact .refl _
    · exact .single (.right f (.lower lt))
  | app a b _ ih => exact .trans (.single (.right f (.drop a b))) (ih h)

theorem Many.attach {a b : T} (h : Many a b) {t : T} {i : Nat}
    (hi : i ≤ Church.root t) : Many (a ⊙ t) (b ⊙ atom i) :=
  .trans (h.left t) (prune_right b t hi)

/-- Contract an arbitrary high segment while retaining the whole subtree
at the bottom. Each contraction exposes the next residual parent. -/
theorem contract_path (j : Nat) (xs : List T)
    (hi : ∀ t ∈ xs, j < root t) (h u : T) :
    Many (plug h xs ⊙ changeRoot j u) (h ⊙ atom j) := by
  induction xs generalizing h with
  | nil => exact prune_right h _ (by simp)
  | cons a xs ih =>
    have e := ih (fun t ht => hi t (.tail _ ht)) (h ⊙ a)
    have c := Hit.contract (Allow:=fun _ _ => False) (h ⊙ a) j
      (Nat.le_of_lt (hi a (.head _)))
    exact e.trans (.trans (.single c) (prune_right h (changeRoot j a) (by simp)))

/-- Each extra context copy supplies one more parent, of any label ≤ j. -/
theorem Many.extra {j k : Nat} {xs : List T} {u b : T}
    (h : Many (nest xs (changeRoot j u) k) b)
    (hi : ∀ t ∈ xs, j < Church.root t) {i : Nat} (le : i ≤ j) :
    Many (nest xs (changeRoot j u) (k+1)) (b ⊙ atom i) :=
  .trans (contract_path j xs hi _ u) (h.attach (t:=atom j) le)

/-- The gap to the first lower ancestor is 3 + ys.length.
Exactly 1 + max(0, 3 - ys.length) copies suffice for all gaps. -/
theorem nest_target_count (j : Nat) (a b u : T) (ys : List T)
    (hi : ∀ t ∈ a :: b :: ys, j < root t) (lo : root u ≤ j)
    (W : T) (h : Many (ys.headD u) W) (p q : Nat)
    (hp : p ≤ j ∨ 1 < ys.length ∧ p ≤ root (ys[1]?.getD u))
    (hq : q ≤ j ∨ 2 < ys.length ∧ q ≤ root (ys[2]?.getD u)) :
    Many (nest (a :: b :: ys) (changeRoot j u) (3 - ys.length + 1))
      (W ⊙ atom p ⊙ atom q ⊙ atom j) := by
  have uj : j ≤ root (changeRoot j u) := by simp
  have z : ∀ w, Many (atom 0 ⊙ a ⊙ b ⊙ w) w := fun _ => .drop _ _
  cases ys with
  | nil =>
    have lp : p ≤ j := by simpa using hp
    have lq : q ≤ j := by simpa using hq
    have lower := Many.root (t:=changeRoot j u) (i:=root u) (by simpa using lo)
    rw [change_change, change_self] at lower
    have inn : Many (nest [a,b] (changeRoot j u) 1) W :=
      (z _).trans (lower.trans h)
    exact ((inn.extra hi lp).extra hi lq).extra hi (Nat.le_refl j)
  | cons w ys =>
    have keep := (z w).trans h
    cases ys with
    | nil =>
      have lp : p ≤ j := by simpa using hp
      have lq : q ≤ j := by simpa using hq
      have inn : Many (nest [a,b,w] (changeRoot j u) 1) (W ⊙ atom p) :=
        keep.attach (Nat.le_trans lp uj)
      exact (inn.extra hi lq).extra hi (Nat.le_refl j)
    | cons r ys =>
      have lp : p ≤ root r := hp.elim
        (fun le => Nat.le_trans le (Nat.le_of_lt (hi r (by simp)))) (fun hs => hs.2)
      have pr := keep.attach lp
      cases ys with
      | nil =>
        have lq : q ≤ j := by simpa using hq
        have inn : Many (nest [a,b,w,r] (changeRoot j u) 1) (W ⊙ atom p ⊙ atom q) :=
          pr.attach (Nat.le_trans lq uj)
        exact inn.extra hi (Nat.le_refl j)
      | cons s ys =>
        have lq : q ≤ root s := hq.elim
          (fun le => Nat.le_trans le (Nat.le_of_lt (hi s (by simp)))) (fun hs => hs.2)
        have ht : ∀ t ∈ ys, j < root t := fun t ht => hi t (by simp [ht])
        have c := contract_path j ys ht (atom 0 ⊙ a ⊙ b ⊙ w ⊙ r ⊙ s) u
        rw [show 3 - (w :: r :: s :: ys).length = 0 by simp]
        exact c.trans ((pr.attach lq).left _)

theorem nest_target (j : Nat) (a b u : T) (ys : List T)
    (hi : ∀ t ∈ a :: b :: ys, j < root t) (lo : root u ≤ j)
    (W : T) (h : Many (ys.headD u) W) (p q : Nat)
    (hp : p ≤ j ∨ 1 < ys.length ∧ p ≤ root (ys[1]?.getD u))
    (hq : q ≤ j ∨ 2 < ys.length ∧ q ≤ root (ys[2]?.getD u)) :
    ∃ k, Many (nest (a :: b :: ys) (changeRoot j u) k)
      (W ⊙ atom p ⊙ atom q ⊙ atom j) :=
  ⟨_, nest_target_count j a b u ys hi lo W h p q hp hq⟩

end Church.Paint
