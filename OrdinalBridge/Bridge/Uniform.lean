import Church.WellFounded

/-! A uniform modulus of cofinality. The bound depends only on the
shape of the competitor, even when the limit varies. -/
namespace Church.Buchholz
open Term

variable {a d t : Term} {u v i n : Nat} {C : Term → Term} {f : Nat → Term}

/-- The depth charged at a collapsing hole counts edges, not labels. -/
def nesting : Term → Nat
  | nil => 0
  | cons _ a t => max (nesting a) (nesting t) + 1

/-- Copies need one more step than the matched list. Wrapping a branch
costs nothing. A collapse compares the body by nesting alone. -/
def cost : Term → Nat
  | nil => 1
  | cons _ a t => max (nesting a) (max (cost a) (cost t + 1))

private theorem nested {e : Term} (h : Seen i d e) : nesting e < nesting d := by
  induction h <;> simp only [nesting] <;> omega

/-- At a collapsing hole each further comparison costs one seed
iteration and replaces the competitor by a proper subterm. -/
private theorem uniform_beat (p : Path u C) (vu : v ≤ u) (lt : d < C (cap u))
    (vis : Below v d (C (cap u))) (h : nesting d ≤ n) : d < C (seed u C n) := by
  induction n generalizing d with
  | zero =>
    cases d with
    | nil => exact p.positive (a:=one) Less.nil
    | cons => simp only [nesting] at h; omega
  | succ n ih =>
    rcases p.compare vu lt with all | ⟨e, seen, win⟩
    · exact all _
    · have small := nested seen
      exact win _ (ih (vis e seen) (fun b sb => vis b (seen.through sb)) (by omega))

private def Uniform (f : Nat → Term) (a : Term) : Prop :=
  ∀ {d : Term}, OT d → d < a → ∀ {n : Nat}, cost d ≤ n → d < f n

private theorem uniform_collapse (p : Path u C) (vu : v ≤ u) :
    Uniform (collapse v u C) (D v (C (cap u))) := by
  intro d od lt n h
  cases lt with
  | nil => exact Less.nil
  | index q => exact Less.index q
  | rest q => cases q
  | arg q =>
    cases od with
    | cons _ ok =>
      simp only [cost] at h
      exact Less.arg (uniform_beat p vu q (fun e g => trans (ok e g) q) (by omega))

private theorem uniform_copies_beat (ot : OT d) (fr : front i a d) (h : cost d ≤ n) :
    d < copies i a n := by
  induction n generalizing d with
  | zero =>
    cases d <;> simp only [cost] at h <;> omega
  | succ n ih =>
    cases ot with
    | nil => exact Less.nil
    | @cons j b t _ _ tail ord =>
      change D j b ≤ D i a at fr
      rcases fr with lt|eq
      · cases lt with
        | index q => exact Less.index q
        | arg q => exact Less.arg q
        | rest q => cases q
      · unfold D at eq
        cases eq
        simp only [cost] at h
        exact Less.rest (ih tail ord (by omega))

private theorem uniform_copies (i : Nat) (a : Term) : Uniform (copies i a) (D i (plusOne a)) := by
  intro d od lt n h
  apply uniform_copies_beat od _ h
  cases lt with
  | nil => trivial
  | index q => exact Or.inl (Less.index q)
  | arg q =>
    rcases plusOne_cut q with e|rfl
    · exact Or.inl (Less.arg e)
    · exact Or.inr rfl
  | rest q => cases q

private theorem Uniform.pre (b : Uniform f t) (i : Nat) (a : Term) :
    Uniform (fun n => cons i a (f n)) (cons i a t) := by
  intro d od lt n h
  cases lt with
  | nil => exact Less.nil
  | index q => exact Less.index q
  | arg q => exact Less.arg q
  | rest q =>
    cases od with
    | cons _ _ tail =>
      simp only [cost] at h
      exact Less.rest (b tail q (by omega))

private theorem Uniform.wrap (b : Uniform f t) (i : Nat) :
    Uniform (fun n => D i (f n)) (D i t) := by
  intro d od lt n h
  cases lt with
  | nil => exact Less.nil
  | index q => exact Less.index q
  | rest q => cases q
  | arg q =>
    cases od with
    | cons body =>
      simp only [cost] at h
      exact Less.arg (b body q (by omega))

private def UniformView (a : Term) (x : View) : Prop :=
  ∀ f, x = .lim f → Uniform f a

private theorem uniform_wrap {x : View} (g : Good a x) (h : UniformView a x) (i : Nat) :
    UniformView (D i a) (wrapView i x) := by
  intro f eq
  cases g with
  | zero => cases i <;> cases eq
  | succ s =>
    cases eq
    exact uniform_copies i s
  | @openHole u C p =>
    simp only [wrapView] at eq
    split at eq
    · cases eq
      exact uniform_collapse p (by assumption)
    · cases eq
  | lim b =>
    cases eq
    exact Uniform.wrap (h _ rfl) i

private theorem uniform_cons {x y : View} (ga : Good a x) (gt : Good t y)
    (ha : UniformView a x) (ht : UniformView t y) (i : Nat) :
    UniformView (cons i a t) (consView i a x y) := by
  cases gt with
  | zero => exact uniform_wrap ga ha i
  | succ s => intro f eq; cases eq
  | openHole p => intro f eq; cases eq
  | lim b =>
    intro f eq
    cases eq
    exact Uniform.pre (ht _ rfl) i a

private theorem uniform_view (a : Term) : UniformView a (view a) := by
  induction a with
  | nil => intro f eq; cases eq
  | cons i a t ha ht => exact uniform_cons (view_good a) (view_good t) ha ht i

/-- All smaller legal notations of cost at most n lie strictly below
the nth step at any nonzero countable limit. -/
theorem uniform_step (oa : OT a) (ca : a < D 1 nil) (nz : a ≠ nil)
    (lim : ∀ s, a ≠ plusOne s) (od : OT d) (lt : d < a) {n : Nat} (h : cost d ≤ n) :
    d < step a n := by
  rcases view_countable oa ca nz with ⟨s, _, eq⟩|⟨f, eq, _⟩
  · exact False.elim (lim s eq)
  · simp only [step,eq]
    exact uniform_view a f eq od lt h

end Church.Buchholz
