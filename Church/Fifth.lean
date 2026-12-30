import Church.Fourth

/-!
The maximum run of identical top labels along a path is a parameter.
Lower labels reset the run. The same proof covers every finite bound h,
including h = 0. The final section specializes it to four full frames.
-/
namespace Church.Fifth
open Buchholz Buchholz.Term

/-- Label i is maximal. The root has k slots left and any descent through
a strictly smaller principal replenishes the full budget h. -/
inductive Allows (h i : Nat) : Nat → Term → Prop
  | nil {k} : Allows h i k .nil
  | low {j k a t} (lt : j < i) (body : Allows h i h a) (tail : Allows h i k t) :
      Allows h i k (.cons j a t)
  | top {k a t} (body : Allows h i k a) (tail : Allows h i (k+1) t) :
      Allows h i (k+1) (.cons i a t)

variable {a d : Term} {u h i j k r : Nat} {C : Term → Term}

def tower (u : Nat) : Nat → Term → Term
  | 0 => id
  | k+1 => fun z => D (u+1) (tower u k z)

def ceiling (u h : Nat) := D 0 (tower u h (cap u))

theorem ceiling_eq (u h : Nat) : ceiling u h = D 0 (Clusters.unary (u+1) (h+1)) := by
  have eq : tower u h (cap u) = Clusters.unary (u+1) (h+1) := by
    induction h with
    | zero => rfl
    | succ h ih => exact congrArg (D (u+1)) ih
  exact congrArg (D 0) eq

theorem Allows.raise (p : Allows h i k a) (n : Nat) : Allows (h+n) i (k+n) a := by
  induction p with
  | nil => exact .nil
  | low lt _ _ ha ht => exact .low lt ha ht
  | @top k _ _ _ _ ha ht =>
    rw [Nat.succ_add] at ht ⊢
    exact .top ha ht

theorem Allows.shorter (p : Allows h (u+1) k a) : a < tower u k (cap u) := by
  induction p with
  | @nil k => cases k <;> exact Less.nil
  | @low j k _ _ lt => cases k <;> exact Less.index lt
  | top _ _ ih => exact Less.arg ih

theorem Allows.lt_ceiling (p : Allows h (u+1) h a) (ct : a < D 1 Term.nil) :
    a < ceiling u h := by
  cases ct with
  | nil => exact Less.nil
  | arg q | rest q => cases q
  | @index j _ b t _ _ p' =>
    have : j = 0 := by omega
    subst j
    cases p with
    | low _ body => exact Less.arg body.shorter

theorem tower_path (u h : Nat) : Path u (tower u h) := by
  induction h with
  | zero => exact .hole
  | succ h ih => exact .wrap ih (Nat.lt_succ_self _)

private theorem more (u h : Nat) :
    tower u h (cap u) < tower u (h+1) (cap u) := by
  induction h with
  | zero => exact Less.arg Less.nil
  | succ h ih => exact Less.arg ih

theorem ceiling_strict (u h : Nat) : ceiling u h < ceiling u (h+1) :=
  Less.arg (more u h)

private theorem valid (u h : Nat) :
    OT (tower u h (cap u)) ∧ ∀ j, Below j (tower u h (cap u)) (tower u h (cap u)) := by
  induction h with
  | zero =>
    refine ⟨OT.single .nil (below_nil _ _), ?_⟩
    intro j e p
    cases p with
    | top => exact Less.nil
    | body _ q | tail q => cases q
  | succ h ih =>
    refine ⟨ih.1.single (ih.2 _), ?_⟩
    intro j e p
    cases p with
    | top => exact more u h
    | body _ q => exact trans (ih.2 j _ q) (more u h)
    | tail q => cases q

theorem ceiling_ot (u h : Nat) : OT (ceiling u h) :=
  (valid u h).1.single ((valid u h).2 0)

private def GoodAt (h i k : Nat) : View → Prop
  | .zero => True
  | .succ a => Allows h i k a
  | .lim f => ∀ n, Allows h i k (f n)
  | .openHole u C => u < i ∧ ∀ z, (∀ m, Allows h i m z) → Allows h i k (C z)

private theorem seed_good (lt : u < i)
    (ok : ∀ z, (∀ m, Allows h i m z) → Allows h i h (C z)) (n k : Nat) :
    Allows h i k (seed u C n) := by
  induction n generalizing k with
  | zero => exact .low (Nat.zero_lt_of_lt lt) .nil .nil
  | succ n ih => exact .low lt (ok _ ih) .nil

private def Build (h i k j r : Nat) :=
  ∀ {a t}, Allows h i r a → Allows h i k t → Allows h i k (cons j a t)

private theorem wrap {x : View} (make : Build h i k j r)
    (kind : (j < i ∧ r = h) ∨ j = i)
    (ha : GoodAt h i r x) : GoodAt h i k (wrapView j x) := by
  cases x with
  | zero =>
    cases j with
    | zero => exact Allows.nil
    | succ j =>
      change j < i ∧ _
      exact ⟨by omega, fun _ p => p k⟩
  | succ s =>
    change Allows h i r s at ha
    change ∀ n, Allows h i k (copies j s n)
    intro n
    induction n with
    | zero => exact .nil
    | succ n ih => exact make ha ih
  | lim f =>
    change ∀ n, Allows h i r (f n) at ha
    exact fun n => make (ha n) .nil
  | openHole u C =>
    obtain ⟨lt,ok⟩ := ha
    simp only [wrapView]
    split
    · have eq : r = h := by omega
      subst r
      exact fun n => make (ok _ (seed_good lt ok n)) .nil
    · exact ⟨lt, fun z g => make (ok z g) .nil⟩

private theorem compose {x y : View} (make : Build h i k j r)
    (kind : (j < i ∧ r = h) ∨ j = i) (body : Allows h i r a)
    (ha : GoodAt h i r x) (ht : GoodAt h i k y) :
    GoodAt h i k (consView j a x y) := by
  cases y with
  | zero => exact wrap make kind ha
  | succ => exact make body ht
  | lim f =>
    change ∀ n, Allows h i k (f n) at ht
    exact fun n => make body (ht n)
  | openHole u C =>
    obtain ⟨lt,ok⟩ := ht
    exact ⟨lt, fun z g => make body (ok z g)⟩

private theorem scan (p : Allows h i k a) : GoodAt h i k (view a) := by
  induction p with
  | nil => trivial
  | low lt body _ ha ht =>
    exact compose (fun p q => .low lt p q) (.inl ⟨lt,rfl⟩) body ha ht
  | top body _ ha ht =>
    exact compose (fun p q => .top p q) (.inr rfl) body ha ht

/-- Uniform closure, including all earlier siblings, at every request. -/
theorem Allows.closed (p : Allows h i k a) (x : Nat) : Allows h i k (step a x) := by
  have ok := scan p
  unfold step
  cases eq : view a <;> rw [eq] at ok
  · exact .nil
  · exact ok
  · exact .nil
  · exact ok x

private theorem tower_open (u h : Nat) :
    view (tower u h (cap u)) = .openHole u (tower u h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change wrapView (u+1) (view (tower u h (cap u))) = _
    rw [ih]
    simp only [wrapView, show ¬ (u+1 ≤ u) by omega, ite_false]
    rfl

theorem ceiling_view (u h : Nat) :
    view (ceiling u h) = .lim (collapse 0 u (tower u h)) := by
  change wrapView 0 (view (tower u h (cap u))) = _
  rw [tower_open]
  simp only [wrapView, Nat.zero_le, ite_true]

theorem ceiling_branch (u h : Nat) : Branch (step (ceiling u h)) (ceiling u h) := by
  have eq : step (ceiling u h) = collapse 0 u (tower u h) := by
    funext x
    simp only [step, ceiling_view]
  rw [eq]
  exact collapse_branch (tower_path u h) (Nat.zero_le _)

private theorem tower_good (p : Allows h (u+1) 0 a) (k : Nat) :
    Allows h (u+1) k (tower u k a) := by
  induction k with
  | zero => exact p
  | succ k ih => exact .top ih .nil

theorem ceiling_prepared (u h x : Nat) : Allows h (u+1) h (step (ceiling u h) x) := by
  simp only [step, ceiling_view]
  exact .low (Nat.zero_lt_succ _) (tower_good
    (seed_good (Nat.lt_succ_self u) (fun _ f => tower_good (f 0) h) x 0) h) .nil

/-- Every legal notation strictly below the ceiling is exceeded by an
admissible branch, for arbitrarily large requests. -/
theorem ceiling_cofinal (u h : Nat) (od : OT d) (lt : d < ceiling u h) (lo : Nat) :
    ∃ x ≥ lo, let e := step (ceiling u h) x
              OT e ∧ e < D 1 nil ∧ Allows h (u+1) h e ∧ d < e ∧ e < ceiling u h := by
  have br := ceiling_branch u h
  obtain ⟨x,hx,p⟩ := br.cofinal d od lt lo
  exact ⟨x, hx, br.valid (ceiling_ot u h) x, trans (br.smaller x) (Less.index (by decide)),
    ceiling_prepared u h x, p, br.smaller x⟩

/-- The immediate benefit is visible on the first *positive* request.
Any finite suffix on the zeroth principal is allowed in this comparison. -/
theorem positive_branch (u h n : Nat) (tail : Term) :
    cons 0 (tower u h one) tail < step (ceiling u h) (n+1) := by
  simp only [step, ceiling_view]
  apply Less.arg
  apply (tower_path u h).mono
  have nz : nil < seed u (tower u h) n := by cases n <;> exact Less.nil
  cases u with
  | zero => exact Less.arg ((tower_path 0 h).positive nz)
  | succ u => exact Less.index (Nat.zero_lt_succ _)

-- Concrete statements at four frames, in the notation of Church.Clusters.
abbrev Fits (i k : Nat) := Allows 4 i k
def high (u : Nat) := tower u 4
def row (u : Nat) := ceiling u 4

theorem extendsFourth (p : Fourth.Fits i k a) : Fits i (k+1) a := by
  induction p with
  | nil => exact .nil
  | low lt _ _ ha ht => exact .low lt ha ht
  | top _ _ ha ht => exact .top ha ht
  | bare _ ih => exact .top .nil ih

theorem shorter (p : Fits (u+1) k a) : a < Clusters.unary (u+1) (k+1) := by
  induction p with
  | nil => exact Less.nil
  | low lt => exact Less.index lt
  | top _ _ ih => exact Less.arg ih

theorem below (p : Fits (u+1) 4 a) (ct : a < D 1 nil) : a < row u :=
  p.lt_ceiling ct

theorem closed (p : Fits i k a) (x : Nat) : Fits i k (step a x) :=
  p.closed x

theorem row_ot (u : Nat) : OT (row u) := ceiling_ot u 4

theorem row_eq (u : Nat) : row u = D 0 (Clusters.unary (u+1) 5) := rfl

theorem first_branch (u : Nat) :
    view (row u) = .lim (collapse 0 u (high u)) := ceiling_view u 4

theorem branches (u : Nat) : Branch (step (row u)) (row u) := ceiling_branch u 4

theorem prepared (u x : Nat) : Fits (u+1) 4 (step (row u) x) := ceiling_prepared u 4 x

theorem cofinal (u : Nat) (od : OT d) (lt : d < row u) (lo : Nat) :
    ∃ x ≥ lo, let e := step (row u) x
              OT e ∧ e < D 1 nil ∧ Fits (u+1) 4 e ∧ d < e ∧ e < row u :=
  ceiling_cofinal u 4 od lt lo

theorem zero_branch (u : Nat) : step (row u) 0 = Fourth.limit u := by
  simp only [step, first_branch]
  rfl

theorem improves_branch (u n : Nat) :
    plusOne (plusOne (Fourth.limit u)) < step (row u) (n+1) :=
  positive_branch u 4 n (plusOne one)

theorem improves (u : Nat) : plusOne (plusOne (Fourth.limit u)) < row u :=
  trans (improves_branch u 0) ((branches u).smaller 1)

end Church.Fifth
