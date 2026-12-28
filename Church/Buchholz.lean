import Std

/-!
Report 352. The syntax here is finite. We do not assume well-foundedness of the
notation system. In particular, cofinality below is a theorem about the order
on terms. All recursive calls in the cofinality proof are on smaller syntax.
-/
namespace Church.Buchholz

/-- Lists of principals. `cons i a t` denotes D_i(a) followed by the list t. -/
inductive Term where
  | nil
  | cons (i : Nat) (a t : Term)
  deriving Repr, DecidableEq

open Term
def D (i : Nat) (a : Term) := cons i a nil
def one := D 0 nil
def cap (u : Nat) := D (u+1) nil

inductive Less : Term → Term → Prop where
  | nil {i : Nat} {a t : Term} : Less .nil (.cons i a t)
  | index {i j : Nat} {a b s t} (h : i < j) : Less (.cons i a s) (.cons j b t)
  | arg {i a b s t} (h : Less a b) : Less (.cons i a s) (.cons i b t)
  | rest {i a s t} (h : Less s t) : Less (.cons i a s) (.cons i a t)

instance : LT Term := ⟨Less⟩
instance : LE Term := ⟨fun a b => a < b ∨ a = b⟩

variable {a b c d e s t z : Term} {i j k v u : Nat}

theorem trans (h : a < b) (g : b < c) : a < c := by
  change Less a b at h
  change Less b c at g
  induction h generalizing c with
  | nil => cases g <;> exact Less.nil
  | index p =>
    cases g with
    | index q => exact Less.index (Nat.lt_trans p q)
    | _ => exact Less.index p
  | arg p ih =>
    cases g with
    | index q => exact Less.index q
    | arg q => exact Less.arg (ih q)
    | rest => exact Less.arg p
  | rest p ih =>
    cases g with
    | index q => exact Less.index q
    | arg q => exact Less.arg q
    | rest q => exact Less.rest (ih q)

theorem irrefl (a : Term) : ¬ a < a := by
  induction a with
  | nil => intro h; cases h
  | cons i b t hb ht =>
    intro h
    cases h with
    | index p => exact Nat.lt_irrefl _ p
    | arg p => exact hb p
    | rest p => exact ht p

theorem flip (h : ¬ a < b) : b ≤ a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Or.inr rfl
    | cons => exact False.elim (h Less.nil)
  | cons i a s ha hs =>
    cases b with
    | nil => exact Or.inl Less.nil
    | cons j b t =>
      by_cases ji : j < i
      · exact Or.inl (Less.index ji)
      have eq : i = j := Nat.le_antisymm (Nat.le_of_not_gt ji)
        (Nat.le_of_not_gt (fun lt => h (Less.index lt)))
      subst j
      rcases ha (b := b) (fun lt => h (Less.arg lt)) with lt | eq
      · exact Or.inl (Less.arg lt)
      subst b
      rcases hs (b := t) (fun lt => h (Less.rest lt)) with lt | eq
      · exact Or.inl (Less.rest lt)
      · exact Or.inr (by rw [eq])

theorem lt_le (h : a < b) (g : b ≤ c) : a < c := by
  rcases g with g|rfl
  · exact trans h g
  · exact h

theorem le_lt (h : a ≤ b) (g : b < c) : a < c := by
  rcases h with h|rfl
  · exact trans h g
  · exact g

theorem le_le (h : a ≤ b) (g : b ≤ c) : a ≤ c := by
  rcases h with h|rfl
  · exact Or.inl (lt_le h g)
  · exact g

theorem contra (h : a < b) (g : b ≤ a) : False := irrefl _ (lt_le h g)

theorem min_le (a : Term) : nil ≤ a := by
  cases a
  · exact Or.inr rfl
  · exact Or.inl Less.nil

/-- Membership e ∈ G_j(t). -/
inductive Seen (j : Nat) : Term → Term → Prop where
  | top {i : Nat} {a t : Term} (h : j ≤ i) : Seen j (.cons i a t) a
  | body {i : Nat} {a t e : Term} (h : j ≤ i) (q : Seen j a e) : Seen j (.cons i a t) e
  | tail {i : Nat} {a t e : Term} (q : Seen j t e) : Seen j (.cons i a t) e

theorem Seen.smaller (h : Seen j a b) : sizeOf b < sizeOf a := by
  induction h <;> simp only [Term.cons.sizeOf_spec] <;> omega

theorem Seen.threshold (h : Seen j a b) (ij : i ≤ j) : Seen i a b := by
  induction h with
  | top p => exact .top (Nat.le_trans ij p)
  | body p _ ih => exact .body (Nat.le_trans ij p) ih
  | tail _ ih => exact .tail ih

theorem Seen.through (h : Seen j a b) (g : Seen j b c) : Seen j a c := by
  induction h with
  | top p => exact .body p g
  | body p _ ih => exact .body p (ih g)
  | tail _ ih => exact .tail (ih g)

def Below (i : Nat) (a b : Term) : Prop := ∀ e, Seen i a e → e < b

def front (i : Nat) (a : Term) : Term → Prop
  | .nil => True
  | .cons j b _ => D j b ≤ D i a

inductive OT : Term → Prop where
  | nil : OT .nil
  | cons {i : Nat} {a t : Term} (body : OT a) (ok : Below i a a) (tail : OT t)
      (ordered : front i a t) : OT (.cons i a t)

theorem OT.single (p : OT a) (q : Below i a a) : OT (D i a) := .cons p q .nil trivial

theorem OT.expose (p : OT (D i a)) : OT a ∧ Below i a a := by
  cases p with
  | cons body ok => exact ⟨body, ok⟩

/-- A context with a rightmost hole and all enclosing labels above u. -/
inductive Path (u : Nat) : (Term → Term) → Prop where
  | hole : Path u id
  | wrap {C i} (path : Path u C) (hi : u < i) : Path u (fun z => D i (C z))
  | pre {C} (path : Path u C) (i : Nat) (a : Term) :
      Path u (fun z => .cons i a (C z))

variable {C : Term → Term}
theorem Path.mono (p : Path u C) (lt : a < b) : C a < C b := by
  induction p with
  | hole => exact lt
  | wrap _ _ ih => exact Less.arg ih
  | pre _ _ _ ih => exact Less.rest ih

theorem Path.positive (p : Path u C) (lt : nil < a) : nil < C a := by
  cases p
  · exact lt
  · exact Less.nil
  · exact Less.nil

def seed (u : Nat) (C : Term → Term) : Nat → Term
  | 0 => one
  | n+1 => D u (C (seed u C n))

def collapse (v u : Nat) (C : Term → Term) (n : Nat) := D v (C (seed u C n))

theorem seed_below (u : Nat) (C : Term → Term) (n : Nat) : seed u C n < cap u := by
  cases n
  · exact Less.index (Nat.zero_lt_succ _)
  · exact Less.index (Nat.lt_succ_self _)

theorem seed_strict (p : Path u C) (n : Nat) : seed u C n < seed u C (n+1) := by
  induction n with
  | zero =>
    cases u with
    | zero => exact Less.arg (p.positive (a := one) Less.nil)
    | succ k => exact Less.index (Nat.zero_lt_succ k)
  | succ k ih => exact Less.arg (p.mono ih)

theorem collapse_lt (p : Path u C) (v n : Nat) : collapse v u C n < D v (C (cap u)) :=
  Less.arg (p.mono (seed_below u C n))

theorem collapse_strict (p : Path u C) (v n : Nat) : collapse v u C n < collapse v u C (n+1) :=
  Less.arg (p.mono (seed_strict p n))

/-- Either d loses before reaching the hole, or matching the leading
D_u at the hole gives a strictly smaller competitor e. -/
theorem Path.compare (p : Path u C) (vu : v ≤ u) (lt : d < C (cap u)) :
    (∀ x, d < C (D u x)) ∨
    (∃ e, Seen v d e ∧ ∀ x, e < x → d < C (D u x)) := by
  induction p generalizing d with
  | hole =>
    change Less d (.cons (u+1) nil nil) at lt
    cases lt with
    | nil => exact .inl (fun _ => Less.nil)
    | index h =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h|h
      · exact .inl (fun _ => Less.index h)
      · subst_vars
        exact .inr ⟨_, .top vu, fun _ q => Less.arg q⟩
    | arg h => cases h
    | rest h => cases h
  | wrap _ hi ih =>
    cases lt with
    | nil => exact .inl (fun _ => Less.nil)
    | index h => exact .inl (fun _ => Less.index h)
    | rest h => cases h
    | arg h =>
      rcases ih h with all | ⟨e, vis, win⟩
      · exact .inl (fun x => Less.arg (all x))
      · exact .inr ⟨e, .body (Nat.le_trans vu (Nat.le_of_lt hi)) vis,
            fun x q => Less.arg (win x q)⟩
  | pre _ _ _ ih =>
    cases lt with
    | nil => exact .inl (fun _ => Less.nil)
    | index h => exact .inl (fun _ => Less.index h)
    | arg h => exact .inl (fun _ => Less.arg h)
    | rest h =>
      rcases ih h with all | ⟨e, vis, win⟩
      · exact .inl (fun x => Less.rest (all x))
      · exact .inr ⟨e, .tail vis, fun x q => Less.rest (win x q)⟩

/-- The difficult comparison. The index r may be taken past any prescribed bound. -/
theorem beat {d : Term} (p : Path u C) (vu : v ≤ u) (lo : Nat)
    (lt : d < C (cap u)) (vis : Below v d (C (cap u))) :
    ∃ r ≥ lo, d < C (seed u C r) := by
  rcases p.compare vu lt with all | ⟨e, seen, win⟩
  · exact ⟨lo + 1, Nat.le_succ _, all _⟩
  · obtain ⟨r, hr, h⟩ := beat p vu lo (vis e seen)
      (fun f sf => vis f (seen.through sf))
    exact ⟨r + 1, Nat.le.step hr, win _ h⟩
termination_by sizeOf d
decreasing_by exact seen.smaller

def Cofinal (f : Nat → Term) (t : Term) : Prop :=
  ∀ d, OT d → d < t → ∀ lo, ∃ r ≥ lo, d < f r

theorem collapse_cofinal (p : Path u C) (vu : v ≤ u) :
    Cofinal (collapse v u C) (D v (C (cap u))) := by
  intro d od lt lo
  cases lt with
  | nil => exact ⟨lo, Nat.le_refl _, Less.nil⟩
  | index h => exact ⟨lo, Nat.le_refl _, Less.index h⟩
  | rest h => cases h
  | arg h =>
    cases od with
    | cons _ ok =>
      obtain ⟨r, hr, win⟩ := beat p vu lo h (fun e g => trans (ok e g) h)
      exact ⟨r, hr, Less.arg win⟩

def diagonal (n : Nat) : Term := D 0 (cap n)

theorem diagonal_strict (n : Nat) : diagonal n < diagonal (n+1) :=
  Less.arg (Less.index (Nat.lt_succ_self _))

theorem below_nil (i : Nat) (a : Term) : Below i nil a := by
  intro _ h
  cases h

theorem diagonal_ot (n : Nat) : OT (diagonal n) := by
  apply OT.single (OT.single OT.nil (below_nil _ _))
  intro e h
  cases h with
  | top => exact Less.nil
  | body _ q | tail q => cases q

/-- Syntactic cofinality at the upper endpoint. Here diagonal n = B_{n+1}. -/
theorem diagonal_cofinal (a : Term) (countable : a < D 1 nil) (lo : Nat) :
    ∃ n ≥ lo, a < diagonal n := by
  cases countable with
  | nil => exact ⟨lo, Nat.le_refl _, Less.nil⟩
  | arg h | rest h => cases h
  | @index i _ a _ _ _ h =>
    have eq : i = 0 := by omega
    subst i
    cases a with
    | nil => exact ⟨lo, Nat.le_refl _, Less.arg Less.nil⟩
    | cons j _ _ => exact ⟨lo+j, by omega, Less.arg (Less.index (by omega))⟩

/-- The support comparison of 352, expressed by transfer of strict upper bounds.
The intervening list d need not itself be in OT. -/
def Shield (z s t : Term) : Prop :=
  ∀ (d : Term), s ≤ d → d ≤ t → ∀ (j : Nat) (q : Term),
    nil < q → Below j d q → Below j z q → Below j s q

theorem shield_small {e : Term} (shield : Shield z s t)
    (hi : Below v s t) (pos : nil < s) (hz : Below v z s)
    (vis : Seen v s e) : e < s := by
  apply Classical.byContradiction
  intro fail
  have bd : Below v e s := by
    intro f h
    exact shield_small shield hi pos hz (vis.through h)
  exact irrefl s (le_lt (flip fail)
    (shield e (flip fail) (Or.inl (hi _ vis)) v s pos bd hz e vis))
termination_by sizeOf e
decreasing_by exact h.smaller

theorem Shield.inheritBelow (sh : Shield z s t) (lt : s < t)
    (ht : Below v t t) (hz : Below v z s) : Below v s s := by
  cases s with
  | nil => exact below_nil _ _
  | cons _ _ _ =>
    have hi := sh t (Or.inl lt) (Or.inr rfl) v t (trans Less.nil lt) ht
      (fun e h => trans (hz e h) lt)
    exact fun _ h => shield_small sh hi Less.nil hz h

theorem between {a b s t d : Term} (l : cons i a s ≤ d) (r : d ≤ cons i b t) :
    ∃ c w, d = cons i c w ∧ a ≤ c ∧ c ≤ b := by
  cases d with
  | nil =>
    rcases l with h|h <;> cases h
  | cons j c w =>
    have e1 : j ≤ i := Nat.le_of_not_gt (fun h => contra (Less.index h) r)
    have e2 : i ≤ j := Nat.le_of_not_gt (fun h => contra (Less.index h) l)
    have eq := Nat.le_antisymm e1 e2
    subst j
    exact ⟨c,w,rfl, flip (fun h => contra (Less.arg h) l),
      flip (fun h => contra (Less.arg h) r)⟩

theorem Shield.pre (sh : Shield z s t) (i : Nat) (a : Term) :
    Shield z (cons i a s) (cons i a t) := by
  intro d l r j q pos hd hz e seen
  obtain ⟨b,w,rfl,ab,ba⟩ := between l r
  rcases ab with h|rfl
  · exact False.elim (contra h ba)
  cases seen with
  | top h => exact hd _ (.top h)
  | body h g => exact hd _ (.body h g)
  | tail g =>
    have sw : s ≤ w := flip (fun h => contra (Less.rest h) l)
    have wt : w ≤ t := flip (fun h => contra (Less.rest h) r)
    exact sh w sw wt j q pos (fun _ x => hd _ (.tail x)) hz e g

theorem Shield.wrap (sh : Shield z s t) (i : Nat) :
    Shield z (D i s) (D i t) := by
  intro d l r j q pos hd hz e seen
  obtain ⟨b,w,rfl,sb,bt⟩ := between l r
  cases seen with
  | top h => exact le_lt sb (hd _ (.top h))
  | body h g => exact sh b sb bt j q pos (fun _ x => hd _ (.body h x)) hz _ g
  | tail h => cases h

theorem Path.shield (p : Path u C) (z : Term) : Shield z (C z) (C (cap u)) := by
  induction p with
  | hole => exact fun _ _ _ _ _ _ _ hz => hz
  | wrap _ _ ih => exact ih.wrap _
  | pre _ _ _ ih => exact ih.pre _ _

theorem front_smaller (h : s < t) (ft : front i a t) : front i a s := by
  cases h with
  | nil => trivial
  | index h => exact Or.inl (lt_le (Less.index h) ft)
  | arg h => exact Or.inl (lt_le (Less.arg h) ft)
  | rest => exact ft


theorem seed_hidden (hi : u < i) (n : Nat) (C : Term → Term) (s : Term) :
    Below i (seed u C n) s := by
  intro e h
  cases n <;> cases h with
  | top p => omega
  | body p => omega
  | tail g => cases g

theorem Path.subst (p : Path u C) (ht : OT (C (cap u))) (oz : OT z)
    (lt : z < cap u) (hidden : ∀ i, u < i → ∀ s, Below i z s) : OT (C z) := by
  induction p with
  | hole => exact oz
  | @wrap P i w hi ih =>
    obtain ⟨body, ok⟩ := ht.expose
    exact (ih body).single ((w.shield z).inheritBelow (w.mono lt) ok (hidden i hi _))
  | pre w _ _ ih =>
    cases ht with
    | cons body ok tail ordered =>
      exact .cons body ok (ih tail) (front_smaller (w.mono lt) ordered)

theorem collapse_ot (p : Path u C) (vu : v ≤ u) (ht : OT (D v (C (cap u)))) (n : Nat) :
    OT (collapse v u C n) := by
  obtain ⟨body, ok⟩ := ht.expose
  suffices ready : OT (seed u C n) ∧ Below v (seed u C n) (C (seed u C n)) by
    obtain ⟨oz, bz⟩ := ready
    have lt := seed_below u C n
    exact (p.subst body oz lt (fun _ hi s => seed_hidden hi n C s)).single
      ((p.shield _).inheritBelow (p.mono lt) ok bz)
  induction n with
  | zero =>
    refine ⟨OT.nil.single (below_nil _ _), ?_⟩
    intro e h
    cases h with
    | top => exact p.positive (a := one) Less.nil
    | body _ g | tail g => cases g
  | succ n ih =>
    obtain ⟨oz, bz⟩ := ih
    have lt := seed_below u C n
    have valid := (p.shield _).inheritBelow (p.mono lt) ok bz
    have sub := p.subst body oz lt (fun _ hi s => seed_hidden hi n C s)
    refine ⟨sub.single (fun e he => valid e (he.threshold vu)), ?_⟩
    intro e h
    have inc := p.mono (seed_strict p n)
    cases h with
    | top => exact inc
    | body _ g => exact trans (valid _ g) inc
    | tail g => cases g

theorem seed_support (p : Path u C) (n : Nat) (lo : C (seed u C n) ≤ d)
    (hi : d ≤ C (cap u)) (pos : nil < t) (dt : d < t) (bd : Below j d t) :
    Below j (C (seed u C n)) t := by
  induction n with
  | zero =>
    apply p.shield _ d lo hi j t pos bd
    intro e h
    cases h with
    | top => exact pos
    | body _ g | tail g => cases g
  | succ n ih =>
    apply p.shield _ d lo hi j t pos bd
    have prev : C (seed u C n) < d := lt_le (p.mono (seed_strict p n)) lo
    intro e h
    cases h with
    | top => exact trans prev dt
    | body _ g => exact ih (Or.inl prev) e g
    | tail g => cases g

theorem collapse_shield (p : Path u C) (v n : Nat) :
    Shield nil (collapse v u C n) (D v (C (cap u))) := by
  intro d l r j q pos hd _ e seen
  obtain ⟨b,w,rfl,sb,bt⟩ := between l r
  cases seen with
  | top h => exact le_lt sb (hd _ (.top h))
  | body h g =>
    exact seed_support p n sb bt pos (hd _ (.top h))
      (fun _ x => hd _ (.body h x)) _ g
  | tail h => cases h

/-- All four properties needed to apply an inner branch under larger terms. -/
structure Branch (f : Nat → Term) (a : Term) : Prop where
  smaller : ∀ n, f n < a
  strict : ∀ n, f n < f (n+1)
  valid : OT a → ∀ n, OT (f n)
  support : ∀ n, Shield nil (f n) a
  cofinal : Cofinal f a

theorem collapse_branch (p : Path u C) (vu : v ≤ u) :
    Branch (collapse v u C) (D v (C (cap u))) :=
  ⟨collapse_lt p v, collapse_strict p v, collapse_ot p vu,
    collapse_shield p v, collapse_cofinal p vu⟩

variable {f : Nat → Term}

theorem Branch.pre (h : Branch f t) (i : Nat) (a : Term) :
    Branch (fun n => cons i a (f n)) (cons i a t) := by
  refine ⟨fun n => Less.rest (h.smaller n), fun n => Less.rest (h.strict n), ?_,
    fun n => (h.support n).pre i a, ?_⟩
  · intro ot n
    cases ot with
    | cons body ok tail ordered =>
      exact .cons body ok (h.valid tail n) (front_smaller (h.smaller n) ordered)
  · intro d od lt lo
    cases lt with
    | nil => exact ⟨lo, Nat.le_refl _, Less.nil⟩
    | index q => exact ⟨lo, Nat.le_refl _, Less.index q⟩
    | arg q => exact ⟨lo, Nat.le_refl _, Less.arg q⟩
    | rest q =>
      cases od with
      | cons _ _ tail =>
        obtain ⟨r, hr, win⟩ := h.cofinal _ tail q lo
        exact ⟨r, hr, Less.rest win⟩

theorem Branch.wrap (h : Branch f t) (i : Nat) :
    Branch (fun n => D i (f n)) (D i t) := by
  refine ⟨fun n => Less.arg (h.smaller n), fun n => Less.arg (h.strict n), ?_,
    fun n => (h.support n).wrap i, ?_⟩
  · intro ot n
    obtain ⟨body,ok⟩ := ot.expose
    exact (h.valid body n).single
      ((h.support n).inheritBelow (h.smaller n) ok (below_nil _ _))
  · intro d od lt lo
    cases lt with
    | nil => exact ⟨lo, Nat.le_refl _, Less.nil⟩
    | index q => exact ⟨lo, Nat.le_refl _, Less.index q⟩
    | rest q => cases q
    | arg q =>
      cases od with
      | cons body =>
        obtain ⟨r, hr, win⟩ := h.cofinal _ body q lo
        exact ⟨r, hr, Less.arg win⟩

/-- Add one on the right. -/
def plusOne : Term → Term
  | .nil => one
  | .cons i a s => .cons i a (plusOne s)

theorem plusOne_lt (s : Term) : s < plusOne s := by
  induction s with
  | nil => exact Less.nil
  | cons _ _ _ _ ih => exact Less.rest ih

theorem plusOne_cut (lt : d < plusOne s) : d ≤ s := by
  induction s generalizing d with
  | nil =>
    cases lt with
    | nil => exact Or.inr rfl
    | index p => omega
    | arg p | rest p => cases p
  | cons _ _ _ _ ih =>
    cases lt with
    | nil => exact Or.inl Less.nil
    | index p => exact Or.inl (Less.index p)
    | arg p => exact Or.inl (Less.arg p)
    | rest p =>
      rcases ih p with g|g
      · exact Or.inl (Less.rest g)
      · exact Or.inr (by rw [g])

theorem plusOne_shield (s : Term) : Shield nil s (plusOne s) := by
  induction s with
  | nil => exact fun _ _ _ _ _ _ _ _ => below_nil _ _
  | cons _ _ _ _ ih => exact ih.pre _ _

theorem plusOne_ot (ot : OT (plusOne s)) : OT s := by
  induction s with
  | nil => exact OT.nil
  | cons i b t _ ih =>
    cases ot with
    | cons body ok tail ord =>
      exact .cons body ok (ih tail) (front_smaller (plusOne_lt t) ord)

def copies (i : Nat) (a : Term) : Nat → Term
  | 0 => nil
  | n+1 => cons i a (copies i a n)

theorem copies_lt (i : Nat) (a : Term) (n : Nat) :
    copies i a n < D i (plusOne a) := by
  cases n
  · exact Less.nil
  · exact Less.arg (plusOne_lt a)

theorem copies_strict (i : Nat) (a : Term) (n : Nat) :
    copies i a n < copies i a (n+1) := by
  induction n with
  | zero => exact Less.nil
  | succ _ ih => exact Less.rest ih

theorem copies_ot (ot : OT (D i (plusOne a))) (n : Nat) : OT (copies i a n) := by
  obtain ⟨body,ok⟩ := ot.expose
  induction n with
  | zero => exact OT.nil
  | succ n ih =>
    refine .cons (plusOne_ot body)
      ((plusOne_shield a).inheritBelow (plusOne_lt a) ok (below_nil _ _)) ih ?_
    cases n
    · trivial
    · exact Or.inr rfl

theorem copies_seen (seen : Seen j (copies i a k) e) : Seen j (D i a) e := by
  induction k with
  | zero => cases seen
  | succ _ ih =>
    cases seen with
    | top h => exact .top h
    | body h g => exact .body h g
    | tail g => exact ih g

theorem copies_shield (i : Nat) (a : Term) (n : Nat) :
    Shield nil (copies i a n) (D i (plusOne a)) := by
  cases n with
  | zero => exact fun _ _ _ _ _ _ _ _ => below_nil _ _
  | succ n =>
    intro d l r j q pos hd hz e seen
    obtain ⟨b,w,rfl,lo,hi⟩ := between l r
    cases copies_seen seen with
    | top h => exact le_lt lo (hd _ (.top h))
    | body h g => exact plusOne_shield a b lo hi j q pos (fun _ x => hd _ (.body h x)) hz _ g
    | tail h => cases h

theorem copies_beat (ot : OT d) (fr : front i a d) (lo : Nat) :
    ∃ r ≥ lo, d < copies i a r := by
  induction ot with
  | nil => exact ⟨lo+1, Nat.le_succ _, Less.nil⟩
  | @cons j b t _ _ _ ord _ ih =>
    change D j b ≤ D i a at fr
    rcases fr with lt|eq
    · cases lt with
      | index h => exact ⟨lo+1, Nat.le_succ _, Less.index h⟩
      | arg h => exact ⟨lo+1, Nat.le_succ _, Less.arg h⟩
      | rest h => cases h
    · unfold D at eq
      cases eq
      obtain ⟨r, hr, win⟩ := ih ord
      exact ⟨r+1, Nat.le.step hr, Less.rest win⟩

theorem copies_cofinal (i : Nat) (a : Term) :
    Cofinal (copies i a) (D i (plusOne a)) := by
  intro d od lt lo
  apply copies_beat od _ lo
  cases lt with
  | nil => trivial
  | index h => exact Or.inl (Less.index h)
  | arg h =>
    rcases plusOne_cut h with p|rfl
    · exact Or.inl (Less.arg p)
    · exact Or.inr rfl
  | rest h => cases h

theorem copies_branch (i : Nat) (a : Term) : Branch (copies i a) (D i (plusOne a)) :=
  ⟨copies_lt i a, copies_strict i a, copies_ot, copies_shield i a,
    copies_cofinal i a⟩

/-- Result of scanning the rightmost path. The open case transports the
hole up through all strictly higher indices until the correct anchor. -/
inductive View where
  | zero
  | succ (prev : Term)
  | openHole (u : Nat) (C : Term → Term)
  | lim (f : Nat → Term)

inductive Good : Term → View → Prop where
  | zero : Good nil .zero
  | succ (s : Term) : Good (plusOne s) (.succ s)
  | openHole {u : Nat} {C : Term → Term} (p : Path u C) : Good (C (cap u)) (.openHole u C)
  | lim {a : Term} {f : Nat → Term} (h : Branch f a) : Good a (.lim f)

def wrapView (i : Nat) : View → View
  | .zero =>
    match i with
    | 0 => .succ nil
    | u+1 => .openHole u id
  | .succ a => .lim (copies i a)
  | .openHole u C =>
    if i ≤ u then .lim (collapse i u C) else .openHole u (fun z => D i (C z))
  | .lim f => .lim (fun n => D i (f n))

def consView (i : Nat) (a : Term) (head : View) : View → View
  | .zero => wrapView i head
  | .succ s => .succ (cons i a s)
  | .openHole u C => .openHole u (fun z => cons i a (C z))
  | .lim f => .lim (fun n => cons i a (f n))

def view : Term → View
  | .nil => .zero
  | .cons i a t => consView i a (view a) (view t)

theorem Good.wrap {x : View} (h : Good a x) (i : Nat) :
    Good (D i a) (wrapView i x) := by
  cases h with
  | zero =>
    cases i with
    | zero => exact Good.succ nil
    | succ u => exact Good.openHole (Path.hole (u := u))
  | succ s => exact Good.lim (copies_branch i s)
  | @openHole u C p =>
    simp only [wrapView]
    split
    · exact Good.lim (collapse_branch p (by assumption))
    · exact Good.openHole (p.wrap (Nat.lt_of_not_ge (by assumption)))
  | lim branch => exact Good.lim (branch.wrap i)

theorem Good.consView {x y : View} (ha : Good a x) (ht : Good t y) (i : Nat) :
    Good (cons i a t) (consView i a x y) := by
  cases ht with
  | zero => exact ha.wrap i
  | succ s => exact Good.succ (cons i a s)
  | openHole p => exact Good.openHole (p.pre i a)
  | lim b => exact Good.lim (b.pre i a)

theorem view_good (a : Term) : Good a (view a) := by
  induction a with
  | nil => exact Good.zero
  | cons i _ _ ha ht => exact ha.consView ht i

theorem Path.high (p : Path u C) (ot : OT (C (cap u))) :
    D u nil < C (cap u) ∧ ∃ i a t, C (cap u) = cons i a t ∧ u < i := by
  suffices hi : ∃ i a t, C (cap u) = cons i a t ∧ u < i by
    refine ⟨?_, hi⟩
    obtain ⟨i,a,t,he,lt⟩ := hi
    rw [he]
    exact Less.index lt
  induction p with
  | hole => exact ⟨_,_,_,rfl,Nat.lt_succ_self _⟩
  | wrap _ hi => exact ⟨_,_,_,rfl,hi⟩
  | @pre P _ i a ih =>
    cases ot with
    | cons _ _ tail ord =>
      obtain ⟨j,b,t,he,lt⟩ := ih tail
      rw [he] at ord
      have ji : j ≤ i := Nat.le_of_not_gt (fun h => contra (Less.index h) ord)
      exact ⟨_,_,_,rfl,Nat.lt_of_lt_of_le lt ji⟩

theorem view_countable (ot : OT a) (countable : a < D 1 nil) (nz : a ≠ nil) :
    (∃ s, view a = .succ s ∧ a = plusOne s) ∨
    (∃ f, view a = .lim f ∧ Branch f a) := by
  have g := view_good a
  generalize eq : view a = y at g
  cases g with
  | zero => exact False.elim (nz rfl)
  | succ s => exact Or.inl ⟨s,rfl,rfl⟩
  | lim h => exact Or.inr ⟨_,rfl,h⟩
  | openHole p =>
    obtain ⟨_, i,b,t,he,lt⟩ := p.high ot
    rw [he] at countable
    cases countable with
    | index h => omega
    | arg h | rest h => cases h

/-- Only the zero and open cases return nil by default. Neither can
occur when stepping a nonzero countable OT. -/
def step (a : Term) (n : Nat) : Term :=
  match view a with
  | .zero | .openHole .. => nil
  | .succ s => s
  | .lim f => f n

theorem step_descent (ot : OT a) (countable : a < D 1 nil) (nz : a ≠ nil) (n : Nat) :
    OT (step a n) ∧ step a n < a := by
  rcases view_countable ot countable nz with ⟨s, h, eq⟩|⟨f, h, b⟩
  · simp only [step,h]
    rw [eq] at ot ⊢
    exact ⟨plusOne_ot ot, plusOne_lt s⟩
  · simp only [step,h]
    exact ⟨b.valid ot n, b.smaller n⟩

theorem step_limit (ot : OT a) (countable : a < D 1 nil) (nz : a ≠ nil)
    (limit : ∀ s, a ≠ plusOne s) : Branch (step a) a := by
  rcases view_countable ot countable nz with ⟨s, _, eq⟩|⟨f, h, b⟩
  · exact False.elim (limit s eq)
  · have eq : step a = f := by funext n; simp only [step,h]
    rw [eq]
    exact b

end Church.Buchholz
