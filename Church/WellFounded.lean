import Church.Buchholz

/-!
A finite stratification proof of well-foundedness. The ambient order on all
unrestricted syntax is *not* supposed well founded. Every induction proving
accessibility below is over structural syntax, a natural, or a previously
constructed accessibility proof. No ordinals from a library are required.
-/
namespace Church.Buchholz
open Term

variable {a b c d e s t : Term} {i j m : Nat} {U V : Term → Prop}

/-- Only the predecessor is required to be admissible. -/
def Rel (U : Term → Prop) (s t : Term) := U s ∧ s < t

def GoodAcc (U : Term → Prop) (t : Term) := Acc (Rel U) t

theorem shrink (inc : ∀ a, V a → U a) (acc : GoodAcc U t) : GoodAcc V t := by
  change Acc (Rel U) t at acc
  induction acc with
  | intro t _ ih =>
    exact Acc.intro _ (fun y h => ih y ⟨inc y h.1, h.2⟩)

theorem localize (acc : GoodAcc V t) (inc : ∀ a, a < t → U a → V a) : GoodAcc U t := by
  change Acc (Rel V) t at acc
  induction acc with
  | intro t _ ih =>
    refine Acc.intro _ (fun y hy => ?_)
    exact ih y ⟨inc y hy.2 hy.1, hy.2⟩ (fun z hz => inc z (trans hz hy.2))

theorem nilAcc (U : Term → Prop) : GoodAcc U nil := by
  refine Acc.intro _ (fun a h => ?_)
  cases h.2

/-- At threshold j, ignore the contents of every strictly lower principal.
The newly tested j-principals must be accessible relative to U. -/
def Guard (U : Term → Prop) (j : Nat) : Term → Prop
  | .nil => True
  | .cons i a s =>
    (j ≤ i → Guard U j a) ∧ (i = j → GoodAcc U (D i a)) ∧ Guard U j s

def Up (U : Term → Prop) (j : Nat) (t : Term) : Prop := U t ∧ Guard U j t

/-- A hereditary class that has already settled all indices below j. -/
structure Stage (U : Term → Prop) (j : Nat) : Prop where
  valid : ∀ {t}, U t → OT t
  tail : ∀ {i a s}, U (cons i a s) → U s
  body : ∀ {i a s}, U (cons i a s) → j ≤ i → U a
  previous : ∀ {i a s}, U (cons i a s) → i < j → GoodAcc U (D i a)

theorem Stage.advance (st : Stage U j) : Stage (Up U j) (j+1) := by
  constructor
  · exact fun h => st.valid h.1
  · intro i a s h
    exact ⟨st.tail h.1, h.2.2.2⟩
  · intro i a s h ji
    have le : j ≤ i := by omega
    exact ⟨st.body h.1 le, h.2.1 le⟩
  · intro i a s h ij
    apply shrink (U := U) (fun _ x => x.1)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ij) with il | ie
    · exact st.previous h.1 il
    · exact h.2.2.1 ie

theorem front_lt (fs : front i a s) (h : D i a < D j b) : s < D j b := by
  cases s with
  | nil => exact Less.nil
  | cons k c t =>
    have lt : D k c < D j b := le_lt fs h
    cases lt with
    | index q => exact Less.index q
    | arg q => exact Less.arg q
    | rest q => cases q

/-- All j-visible arguments of a legal predecessor of D_j b are below b. -/
theorem pred_bound (ot : OT t) (lt : t < D j b) : Below j t b := by
  induction ot with
  | nil => exact below_nil _ _
  | @cons i a s _ ok _ fr _ ih =>
    have h : D i a < D j b := by
      cases lt with
      | index q => exact Less.index q
      | arg q => exact Less.arg q
      | rest q => cases q
    intro e g
    cases g with
    | tail q => exact ih (front_lt fr h) _ q
    | top ji =>
      cases h with
      | index q => omega
      | arg q => exact q
      | rest q => cases q
    | body ji q =>
      cases h with
      | index l => omega
      | arg l => exact trans (ok e q) l
      | rest l => cases l

theorem Stage.promote (st : Stage U j) (h : U t)
    (ih : ∀ a, Up U j a → GoodAcc U (D j a)) : Up U j t := by
  induction t with
  | nil => exact ⟨h,trivial⟩
  | cons i a s ha hs =>
    refine ⟨h, fun le => (ha (st.body h le)).2, ?_, (hs (st.tail h)).2⟩
    intro eq
    subst i
    exact ih a (ha (st.body h (Nat.le_refl j)))

theorem Stage.promote_below (st : Stage U j) (h : U t) (small : Below j t b)
    (ih : ∀ a, Up U j a → a < b → GoodAcc U (D j a)) : Up U j t := by
  induction t with
  | nil => exact ⟨h,trivial⟩
  | cons i a s ha hs =>
    have inner (le : j ≤ i) := ha (st.body h le) (fun e x => small e (.body le x))
    refine ⟨h, fun le => (inner le).2, ?_,
      (hs (st.tail h) (fun e x => small e (.tail x))).2⟩
    intro eq
    subst i
    exact ih a (inner (Nat.le_refl j)) (small a (.top (Nat.le_refl j)))

def AllAcc (U : Term → Prop) := ∀ t, U t → GoodAcc U t

/-- The central argument. Assume accessibility in the more restricted class.
Induct there on *arguments*. For a smaller legal sum, every visible argument
is below b by pred_bound. Its own smaller visible arguments suffice to put
it in the restricted class, so the induction hypothesis applies. -/
theorem Stage.settle (st : Stage U j) (wf : AllAcc (Up U j))
    (h : Up U j b) : GoodAcc U (D j b) := by
  have ab : Acc (Rel (Up U j)) b := wf b h
  clear h
  induction ab with
  | intro b _ ih =>
    have below (t : Term) (lt : t < D j b) (ut : U t) : Up U j t :=
      st.promote_below ut (pred_bound (st.valid ut) lt) (fun a ha l => ih a ⟨ha,l⟩)
    refine Acc.intro _ (fun t ht => ?_)
    exact localize (wf t (below t ht.2 ht.1))
      (fun a l => below a (trans l ht.2))

theorem Stage.descend (st : Stage U j) (wf : AllAcc (Up U j)) : AllAcc U := by
  have sub (t : Term) (h : U t) : Up U j t :=
    st.promote h (fun _ x => st.settle wf x)
  exact fun t h => shrink sub (wf t (sub _ h))

/-- If a sum and its tail are legal, accessibility of its head principal
and its tail suffice. This uses the order on proper prefixes. -/
theorem consAcc (st : Stage U j) (ha : GoodAcc U (D i a)) (ht : GoodAcc U t) :
    GoodAcc U (cons i a t) := by
  change Acc (Rel U) t at ht
  induction ht with
  | intro t _ ih =>
    refine Acc.intro _ (fun y hy => ?_)
    obtain ⟨hu, lt⟩ := hy
    cases lt with
    | nil => exact nilAcc _
    | index h => exact (Acc.inv ha ⟨hu,Less.index h⟩)
    | arg h => exact (Acc.inv ha ⟨hu,Less.arg h⟩)
    | rest h => exact ih _ ⟨st.tail hu,h⟩


/-- Only the leading index needs to be bounded to finish the ascent.
Every tail is again admissible by the stage invariant. -/
theorem Stage.finish (st : Stage U m) (bound : ∀ t, U t → t < D m nil) : AllAcc U := by
  intro t
  induction t with
  | nil => exact fun _ => nilAcc _
  | cons i a t _ ih =>
    intro h
    have im : i < m := by
      cases bound _ h with
      | index p => exact p
      | arg p | rest p => cases p
    exact consAcc st (st.previous h im) (ih (st.tail h))

theorem Stage.climb (n : Nat) (st : Stage U j) (bound : ∀ t, U t → t < D (j+n) nil) :
    AllAcc U := by
  induction n generalizing U j with
  | zero => exact st.finish bound
  | succ n ih =>
    apply st.descend
    apply ih st.advance
    intro t h
    rw [show j+1+n = j+(n+1) by omega]
    exact bound t h.1

/-- Cut off all j-visible arguments at a sufficiently large cardinal symbol.
Lower-index principals are already accessible and their contents may be hidden. -/
def Cut (j m : Nat) (t : Term) := OT t ∧ t < D m nil ∧ Below j t (D m nil)

theorem cut_stage (prior : ∀ i, i < j → ∀ a, GoodAcc OT (D i a)) (m : Nat) :
    Stage (Cut j m) j := by
  constructor
  · exact fun h => h.1
  · intro i a s h
    have im : i < m := by
      cases h.2.1 with
      | index p => exact p
      | arg p | rest p => cases p
    cases h.1 with
    | cons _ _ tail fr =>
      exact ⟨tail,front_lt fr (Less.index im),fun _ g => h.2.2 _ (.tail g)⟩
  · intro i a s h le
    cases h.1 with
    | cons body _ _ _ =>
      exact ⟨body,h.2.2 _ (.top le),fun _ g => h.2.2 _ (.body le g)⟩
  · intro i a s _ lt
    exact shrink (fun _ x => x.1) (prior i lt a)

theorem large_cap (j : Nat) (b : Term) :
    ∃ n, j < j+n ∧ b < D (j+n) nil := by
  cases b with
  | nil => exact ⟨1, Nat.lt_succ_self _, Less.nil⟩
  | cons k _ _ => exact ⟨k+1, by omega, Less.index (by omega)⟩

/-- Accessibility of every principal. The stronger formulation allows even
a non-normal root because only legal predecessors enter Rel. -/
theorem principal_accessible (j : Nat) (b : Term) : GoodAcc OT (D j b) := by
  induction j using Nat.strongRecOn generalizing b with
  | ind j prior =>
    obtain ⟨n, jm, bm⟩ := large_cap j b
    have wf : AllAcc (Cut j (j+n)) :=
      Stage.climb n (cut_stage prior _) (fun _ h => h.2.1)
    have cut (t : Term) (lt : t < D j b) (ot : OT t) : Cut j (j+n) t :=
      ⟨ot, trans lt (Less.index jm), fun _ g => trans (pred_bound ot lt _ g) bm⟩
    refine Acc.intro _ (fun t h => ?_)
    exact localize (wf _ (cut _ h.2 h.1)) (fun s st => cut s (trans st h.2))

theorem global_wf : WellFounded (Rel OT) := by
  constructor
  intro a
  obtain ⟨n, _, l⟩ := large_cap 0 a
  exact Acc.intro _ (fun t h => Acc.inv (principal_accessible (0+n) nil)
    ⟨h.1,trans h.2 l⟩)

/-- The induced strict order on any collection of legal terms. -/
theorem subtype_wf {P : Term → Prop} (legal : ∀ t, P t → OT t) :
    WellFounded (fun a b : {t : Term // P t} => a.val < b.val) := by
  constructor
  intro t
  suffices lift : ∀ a : Term, Acc (Rel OT) a →
      ∀ p : P a,
        Acc (fun a b : {t : Term // P t} => a.val < b.val) (⟨a,p⟩ : {t // P t}) by
    exact lift t.val (global_wf.apply _) t.property
  intro a acc
  induction acc with
  | intro a _ ih =>
    intro p
    exact Acc.intro _ (fun b h => ih b.val ⟨legal b.val b.property,h⟩ b.property)

theorem ot_wf : WellFounded (fun a b : {t // OT t} => a.val < b.val) :=
  subtype_wf (fun _ h => h)

abbrev CountableOT := {a : Term // OT a ∧ a < D 1 nil}

theorem countable_wf : WellFounded (fun a b : CountableOT => a.val < b.val) :=
  subtype_wf (fun _ h => h.1)

/- The hierarchy also has an executable definition. Its specification
in report 352 uses inputs at least two. The same equations define a
total extension to all naturals because the descent is strict even at
requests zero and one. -/
namespace CountableOT

def zero : CountableOT := ⟨nil, .nil, Less.nil⟩

def next (a : CountableOT) (n : Nat) (nz : a.val ≠ nil) : CountableOT :=
  let proof := step_descent a.property.1 a.property.2 nz n
  ⟨step a.val n, proof.1, trans proof.2 a.property.2⟩

theorem next_lt (a : CountableOT) (n : Nat) (nz : a.val ≠ nil) :
    (next a n nz).val < a.val := (step_descent a.property.1 a.property.2 nz n).2

def successor (a : Term) : Bool :=
  match view a with
  | .succ _ => true
  | _ => false

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => f (iter f n x)

local instance : WellFoundedRelation CountableOT :=
  ⟨fun a b => a.val < b.val, countable_wf⟩

def F (a : CountableOT) (n : Nat) : Nat :=
  if nz : a.val = nil then
    n + 1
  else if successor a.val then
    iter (F (next a n nz)) n n
  else
    F (next a n nz) n
termination_by a
decreasing_by all_goals exact next_lt a _ nz

theorem F_zero (n : Nat) : F zero n = n+1 := by
  rw [F]
  simp [zero]

theorem F_predecessor (a s : CountableOT) (prev : view a.val = .succ s.val) (n : Nat) :
    F a n = iter (F s) n n := by
  have nz : a.val ≠ nil := by
    intro eq
    rw [eq] at prev
    contradiction
  have ns : next a n nz = s := by
    apply Subtype.ext
    change step a.val n = s.val
    simp [step, prev]
  have yes : successor a.val = true := by simp [successor, prev]
  rw [F, dite_eq_right nz, ite_eq_left yes, ns]

theorem F_limit (a : CountableOT) (nz : a.val ≠ nil)
    (lim : ∀ s, a.val ≠ plusOne s) (n : Nat) :
    F a n = F (next a n nz) n := by
  have no : ¬successor a.val = true := by
    rcases view_countable a.property.1 a.property.2 nz with ⟨s,_,eq⟩|⟨_,h,_⟩
    · exact (lim s eq).elim
    · simp [successor,h]
  rw [F, dite_eq_right nz, ite_eq_right no]


theorem view_plusOne (s : Term) : view (plusOne s) = .succ s := by
  induction s with
  | nil => rfl
  | cons i a t _ ih => simp only [plusOne, view, ih, consView]

theorem F_successor (a s : CountableOT) (eq : a.val = plusOne s.val) (n : Nat) :
    F a n = iter (F s) n n :=
  F_predecessor a s (by rw [eq,view_plusOne]) n

theorem iter_ge {g : Nat → Nat} (h : ∀ x, 2 ≤ x → x + 1 ≤ g x)
    (k x : Nat) (hx : 2 ≤ x) : x + k ≤ iter g k x := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [iter]
    have gt := h (iter g k x) (by omega)
    omega

/-- All rows grow. Every nonzero row at least doubles above 1. -/
theorem F_bounds (a : CountableOT) (n : Nat) (hn : 2 ≤ n) :
    n + 1 ≤ F a n ∧ (a.val ≠ nil → n + n ≤ F a n) := by
  induction a using countable_wf.induction generalizing n with
  | h a ih =>
    by_cases nz : a.val = nil
    · have eq : a = zero := Subtype.ext nz
      rw [eq,F_zero]
      exact ⟨Nat.le_refl _, fun g => False.elim (g rfl)⟩
    have lt := next_lt a n nz
    have grow := ih (next a n nz) lt
    rw [F,dite_eq_right nz]
    suffices h : n+n ≤ if successor a.val then iter (F (next a n nz)) n n
        else F (next a n nz) n from ⟨Nat.le_trans (by omega) h, fun _ => h⟩
    split
    · exact iter_ge (fun x hx => (grow x hx).1) n n hn
    · rename_i no
      have pos : (next a n nz).val ≠ nil := by
        rcases view_countable a.property.1 a.property.2 nz with ⟨s,h,_⟩|⟨f,h,branch⟩
        · exact False.elim (no (by simp [successor, h]))
        · change step a.val n ≠ nil
          simp only [step,h]
          cases n with
          | zero => omega
          | succ m =>
            intro eq
            have bad := branch.strict m
            rw [eq] at bad
            exact contra bad (min_le _)
      exact (grow n hn).2 pos

/-- The diagonal uses B_n = D₀ D_n 0 when n ≥ 1. -/
def endpoint (n : Nat) : Nat :=
  F ⟨diagonal (n-1), diagonal_ot _, Less.index (Nat.zero_lt_succ 0)⟩ n

end CountableOT

end Church.Buchholz
