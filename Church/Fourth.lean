import Church.Clusters

/-! Report 543. A fourth top can appear only as an atom. The number
of those atoms at the same position in a list is unrestricted. -/
namespace Church.Fourth
open Buchholz Buchholz.Term

/-- k unused slots for immediate, unrestricted top constructors.
A lower label resets to three. With no slots one can still use D_i 0. -/
inductive Fits (i : Nat) : Nat → Term → Prop
  | nil {k} : Fits i k .nil
  | low {j k a t} (lt : j < i) (body : Fits i 3 a) (tail : Fits i k t) :
      Fits i k (.cons j a t)
  | top {k a t} (body : Fits i k a) (tail : Fits i (k+1) t) :
      Fits i (k+1) (.cons i a t)
  | bare {t} (tail : Fits i 0 t) : Fits i 0 (.cons i .nil t)

variable {a b d t : Term} {u i j k r n : Nat} {C : Term → Term}

theorem extend (h : Clusters.Fits i k a) : Fits i k a := by
  induction h with
  | nil => exact .nil
  | low lt _ _ ha ht => exact .low lt ha ht
  | top _ _ ha ht => exact .top ha ht

/-- A partial result of scanning a list must preserve its slots. An open
hole accepts any substitution that fits even with zero slots. -/
private def Scan (i k : Nat) : View → Prop
  | .zero => True
  | .succ a => Fits i k a
  | .lim f => ∀ n, Fits i k (f n)
  | .openHole u C => u < i ∧ ∀ z, (∀ m, Fits i m z) → Fits i k (C z)

private theorem fill (lt : u < i)
    (ok : ∀ z, (∀ m, Fits i m z) → Fits i 3 (C z)) (n k : Nat) :
    Fits i k (seed u C n) := by
  induction n generalizing k with
  | zero => exact .low (Nat.zero_lt_of_lt lt) .nil .nil
  | succ n ih => exact .low lt (ok _ ih) .nil

private theorem wrap {x : View}
    (make : ∀ {a}, Fits i r a → Fits i k (D j a))
    (kind : (j < i ∧ r = 3) ∨ j = i)
    (ha : Scan i r x) : Scan i k (wrapView j x) := by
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
    have root := make ha
    intro n
    induction n with
    | zero => exact .nil
    | succ n ih =>
      cases root with
      | low lt p => exact .low lt p ih
      | top p => exact .top p ih
      | bare => exact .bare ih
  | lim f =>
    change ∀ n, Fits i r (f n) at ha
    exact fun n => make (ha n)
  | openHole u C =>
    obtain ⟨lt,ok⟩ := ha
    simp only [wrapView]
    split
    · have eq : r = 3 := by omega
      subst r
      exact fun n => make (ok _ (fill lt ok n))
    · exact ⟨lt, fun z g => make (ok z g)⟩

private theorem prepend {x y : View}
    (make : ∀ {s}, Fits i k s → Fits i k (cons j a s))
    (hw : Scan i k (wrapView j x)) (ht : Scan i k y) :
    Scan i k (consView j a x y) := by
  cases y with
  | zero => exact hw
  | succ => exact make ht
  | lim f =>
    change ∀ n, Fits i k (f n) at ht
    exact fun n => make (ht n)
  | openHole u C =>
    obtain ⟨lt,ok⟩ := ht
    exact ⟨lt, fun z g => make (ok z g)⟩

private theorem scan (h : Fits i k a) : Scan i k (view a) := by
  induction h with
  | nil => trivial
  | low lt body _ ha ht =>
    exact prepend (fun q => .low lt body q)
      (wrap (fun p => .low lt p .nil) (.inl ⟨lt,rfl⟩) ha) ht
  | top body _ ha ht =>
    exact prepend (fun q => .top body q)
      (wrap (fun p => .top p .nil) (.inr rfl) ha) ht
  | @bare t _ ht =>
    apply prepend (fun q => .bare q) _ ht
    cases i with
    | zero => exact Fits.nil
    | succ i => exact ⟨Nat.lt_succ_self i, fun _ g => g 0⟩

theorem closed (h : Fits i k a) (x : Nat) : Fits i k (step a x) := by
  have ok := scan h
  unfold step
  cases eq : view a <;> rw [eq] at ok
  · exact .nil
  · exact ok
  · exact .nil
  · exact ok x

/-- Parameter u is one below the top label i = u+1. -/
def J (u t : Nat) := D 0 (Clusters.high u (copies (u+1) nil t))

theorem member (u t : Nat) : Fits (u+1) 3 (J u t) := by
  have h : Fits (u+1) 0 (copies (u+1) nil t) := by
    induction t with
    | zero => exact .nil
    | succ _ ih => exact .bare ih
  exact .low (Nat.zero_lt_succ _) (.top (.top (.top h .nil) .nil) .nil) .nil

theorem one_copy (u : Nat) : J u 1 = Clusters.row u := rfl

theorem improves (u t : Nat) (ht : 2 ≤ t) :
    plusOne (plusOne (Clusters.row u)) < J u t := by
  cases t with
  | zero => omega
  | succ t =>
    cases t with
    | zero => omega
    | succ => exact Less.arg (Less.arg (Less.arg (Less.arg (Less.rest Less.nil))))

/-- The ceiling for k unrestrained slots followed by any number of
fourth-level atoms is k+1 unary copies applied to 1. -/
def bound (u : Nat) : Nat → Term
  | 0 => D (u+1) one
  | k+1 => D (u+1) (bound u k)

def limit (u : Nat) := D 0 (bound u 3)

theorem shorter (h : Fits (u+1) k a) : a < bound u k := by
  induction h with
  | @nil k => cases k <;> exact Less.nil
  | @low j k _ _ lt => cases k <;> exact Less.index lt
  | top _ _ ih => exact Less.arg ih
  | bare => exact Less.arg Less.nil

theorem below (h : Fits (u+1) 3 a) (ct : a < D 1 nil) : a < limit u := by
  cases ct with
  | nil => exact Less.nil
  | arg q | rest q => cases q
  | @index j _ b t _ _ p =>
    have : j = 0 := by omega
    subst j
    cases h with
    | low _ body => exact Less.arg (shorter body)

private theorem more (u k : Nat) : bound u k < bound u (k+1) := by
  induction k with
  | zero => exact Less.arg (Less.index (Nat.zero_lt_succ u))
  | succ k ih => exact Less.arg ih

private theorem valid (u k : Nat) :
    OT (bound u k) ∧ ∀ j, Below j (bound u k) (bound u k) := by
  induction k with
  | zero =>
    have unit : OT one := OT.single .nil (below_nil _ _)
    have small : Below (u+1) one one := by
      intro _ h
      cases h with
      | top => exact Less.nil
      | body _ q | tail q => cases q
    refine ⟨unit.single small, ?_⟩
    intro j e h
    cases h with
    | top => exact Less.index (Nat.zero_lt_succ _)
    | body _ q =>
      cases q with
      | top => exact Less.nil
      | body _ r | tail r => cases r
    | tail q => cases q
  | succ k ih =>
    refine ⟨ih.1.single (ih.2 _), ?_⟩
    intro j e h
    cases h with
    | top => exact more u k
    | body _ q => exact trans (ih.2 j _ q) (more u k)
    | tail q => cases q

theorem limit_ot (u : Nat) : OT (limit u) :=
  (valid u 3).1.single ((valid u 3).2 0)

theorem branches (u : Nat) : Branch (J u) (limit u) :=
  ((((copies_branch (u+1) nil).wrap (u+1)).wrap (u+1)).wrap (u+1)).wrap 0

theorem branch_eq (u t : Nat) : step (limit u) t = J u t := rfl

theorem J_ot (u t : Nat) : OT (J u t) :=
  (branches u).valid (limit_ot u) t

theorem strict (u t : Nat) : J u t < J u (t+1) :=
  (branches u).strict t

theorem cofinal (u : Nat) (od : OT d) (lt : d < limit u) (lo : Nat) :
    ∃ t ≥ lo, OT (J u t) ∧ J u t < D 1 nil ∧ Fits (u+1) 3 (J u t) ∧
      d < J u t ∧ J u t < limit u := by
  obtain ⟨x,hx,p⟩ := (branches u).cofinal d od lt lo
  exact ⟨x, hx, J_ot u x, Less.index (by decide), member u x,
    p, (branches u).smaller x⟩

end Church.Fourth
