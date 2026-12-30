import Church.Buchholz

/-! Report 539. Ordinal grammar for the three top frames. The restriction
applies along paths and is independent of the width of waiting lists. -/
namespace Church.Clusters
open Buchholz Buchholz.Term

/-- k is the number of unused slots for immediate top constructors.
Each lower label resets it to three. -/
inductive Fits (i : Nat) : Nat → Term → Prop
  | nil {k} : Fits i k .nil
  | low {j k a t} (lt : j < i) (body : Fits i 3 a) (tail : Fits i k t) :
      Fits i k (.cons j a t)
  | top {k a t} (body : Fits i k a) (tail : Fits i (k+1) t) :
      Fits i (k+1) (.cons i a t)

variable {a b d t : Term} {u i j k r : Nat} {C : Term → Term}

def unary (i : Nat) : Nat → Term
  | 0 => nil
  | m+1 => D i (unary i m)

theorem shorter (h : Fits i k a) : a < unary i (k+1) := by
  induction h with
  | nil => exact Less.nil
  | low lt => exact Less.index lt
  | top _ _ ih => exact Less.arg ih

def row (u : Nat) := D 0 (unary (u+1) 4)

theorem below (h : Fits (u+1) 3 a) (ct : a < D 1 nil) : a < row u := by
  cases ct with
  | nil => exact Less.nil
  | arg q | rest q => cases q
  | @index j _ b t _ _ p =>
    have : j = 0 := by omega
    subst j
    cases h with
    | low _ body => exact Less.arg (shorter body)

private theorem more (i m : Nat) : unary i m < unary i (m+1) := by
  induction m with
  | zero => exact Less.nil
  | succ m ih => exact Less.arg ih

private theorem valid (i m : Nat) :
    OT (unary i m) ∧ ∀ j, Below j (unary i m) (unary i m) := by
  induction m with
  | zero => exact ⟨.nil, fun j => below_nil j _⟩
  | succ m ih =>
    refine ⟨ih.1.single (ih.2 i), ?_⟩
    intro j e h
    cases h with
    | top => exact more i m
    | body _ q => exact trans (ih.2 j _ q) (more i m)
    | tail q => cases q

theorem row_ot (u : Nat) : OT (row u) :=
  (valid (u+1) 4).1.single ((valid (u+1) 4).2 0)

private def GoodAt (i k : Nat) : View → Prop
  | .zero => True
  | .succ a => Fits i k a
  | .lim f => ∀ n, Fits i k (f n)
  | .openHole u C => u < i ∧ ∀ z, (∀ m, Fits i m z) → Fits i k (C z)

private theorem seed_good (lt : u < i)
    (ok : ∀ z, (∀ m, Fits i m z) → Fits i 3 (C z)) (n k : Nat) :
    Fits i k (seed u C n) := by
  induction n generalizing k with
  | zero => exact .low (Nat.zero_lt_of_lt lt) .nil .nil
  | succ n ih => exact .low lt (ok _ ih) .nil

private def Build (i k j r : Nat) :=
  ∀ {a t}, Fits i r a → Fits i k t → Fits i k (cons j a t)

private theorem wrap {x : View} (make : Build i k j r)
    (kind : (j < i ∧ r = 3) ∨ j = i)
    (ha : GoodAt i r x) : GoodAt i k (wrapView j x) := by
  cases x with
  | zero =>
    cases j with
    | zero => exact Fits.nil
    | succ j =>
      change j < i ∧ _
      exact ⟨by omega, fun _ h => h k⟩
  | succ s =>
    change Fits i r s at ha
    change ∀ n, Fits i k (copies j s n)
    intro n
    induction n with
    | zero => exact .nil
    | succ n ih => exact make ha ih
  | lim f =>
    change ∀ n, Fits i r (f n) at ha
    exact fun n => make (ha n) .nil
  | openHole u C =>
    obtain ⟨lt,ok⟩ := ha
    simp only [wrapView]
    split
    · have eq : r = 3 := by omega
      subst r
      exact fun n => make (ok _ (seed_good lt ok n)) .nil
    · exact ⟨lt, fun z g => make (ok z g) .nil⟩

private theorem compose {x y : View} (make : Build i k j r)
    (kind : (j < i ∧ r = 3) ∨ j = i) (body : Fits i r a)
    (ha : GoodAt i r x) (ht : GoodAt i k y) :
    GoodAt i k (consView j a x y) := by
  cases y with
  | zero => exact wrap make kind ha
  | succ => exact make body ht
  | lim f =>
    change ∀ n, Fits i k (f n) at ht
    exact fun n => make body (ht n)
  | openHole u C =>
    obtain ⟨lt,ok⟩ := ht
    exact ⟨lt, fun z g => make body (ok z g)⟩

private theorem scan (h : Fits i k a) : GoodAt i k (view a) := by
  induction h with
  | nil => trivial
  | low lt body _ ha ht =>
    exact compose (fun p q => .low lt p q) (.inl ⟨lt,rfl⟩) body ha ht
  | top body _ ha ht =>
    exact compose (fun p q => .top p q) (.inr rfl) body ha ht

/-- Uniform closure, including all earlier siblings, at every request. -/
theorem closed (h : Fits i k a) (x : Nat) : Fits i k (step a x) := by
  have ok := scan h
  unfold step
  cases eq : view a <;> rw [eq] at ok
  · exact .nil
  · exact ok
  · exact .nil
  · exact ok x

def high (u : Nat) (z : Term) := D (u+1) (D (u+1) (D (u+1) z))

theorem first_branch (u : Nat) :
    view (row u) = .lim (collapse 0 u (high u)) := by
  simp [row, unary, D, view, consView, wrapView, show ¬ (u+1 ≤ u) by omega]
  rfl

private theorem high_good (ok : Fits (u+1) 0 a) :
    Fits (u+1) 3 (high u a) :=
  .top (.top (.top ok .nil) .nil) .nil

theorem prepared (u x : Nat) : Fits (u+1) 3 (step (row u) x) := by
  simp only [step, first_branch]
  exact .low (Nat.zero_lt_succ _) (high_good
    (seed_good (Nat.lt_succ_self u) (fun _ f => high_good (f 0)) x 0)) .nil

/-- Precisely cofinal below D₀ D_(u+1)^4 0. No fourth consecutive
constructor is required in any generated branch. -/
theorem cofinal (u : Nat) (od : OT d) (lt : d < row u) (lo : Nat) :
    ∃ x ≥ lo, let e := step (row u) x
              OT e ∧ e < D 1 nil ∧ Fits (u+1) 3 e ∧ d < e ∧ e < row u := by
  have br : Branch (step (row u)) (row u) := by
    have g := view_good (row u)
    rw [first_branch] at g
    change Branch (fun x => step (row u) x) (row u)
    simp only [step, first_branch]
    have out : ∀ {a : Term} {f : Nat → Term}, Good a (.lim f) → Branch f a := by
      intro a f v
      cases v with
      | lim h => exact h
    exact out g
  obtain ⟨x,hx,p⟩ := br.cofinal d od lt lo
  exact ⟨x, hx, br.valid (row_ot u) x, trans (br.smaller x) (Less.index (by decide)),
    prepared u x, p, br.smaller x⟩

end Church.Clusters
