import Bridge.Uniform

/-! Sorted multiset insertion and ordinal addition by one high principal.
These comparisons work on raw terms even before legality is established. -/
noncomputable section
namespace Bridge.TreeRank
open Church Church.Buchholz Church.Buchholz.Term
open Classical

def len : Term → Nat
  | nil => 0
  | cons _ _ t => len t + 1

/-- Add one principal to a multiset in descending order. -/
def ins (i : Nat) (a : Term) : Term → Term
  | nil => D i a
  | cons j b t => if D j b < D i a then cons i a (cons j b t)
      else cons j b (ins i a t)

def insMany (i : Nat) (a t : Term) : Nat → Term
  | 0 => t
  | k+1 => ins i a (insMany i a t k)

/-- The fresh paint is offset + 2. It must exceed paint 1. -/
class Ceiling where
  offset : Nat

section
variable [cut : Ceiling]

/-- Add one principal at the fresh index. Discard a suffix at its first smaller principal. -/
def push : Term → Term → Term
  | nil, r => D (cut.offset+2) r
  | cons i a t, r => if D i a < D (cut.offset+2) r then D (cut.offset+2) r
      else cons i a (push t r)

end

variable {a b c d e m r s t : Term} {i j k : Nat}

private theorem head_lt (h : D i a < D j b) : cons i a s < cons j b t := by
  cases h with
  | index lt => exact Less.index lt
  | arg lt => exact Less.arg lt
  | rest lt => cases lt

private theorem head_le (i : Nat) (a t : Term) : D i a ≤ cons i a t := by
  cases t with
  | nil => exact .inr rfl
  | cons => exact .inl (.rest .nil)

private theorem compare_cons (h : cons i a s < cons j b t)
    (lt : D i a < D j b → False) : D i a = D j b ∧ s < t := by
  cases h with
  | index p => exact False.elim (lt (Less.index p))
  | arg p => exact False.elim (lt (Less.arg p))
  | rest p => exact ⟨rfl,p⟩

private theorem not_lt_of_le {x y : Term} (h : x ≤ y) : ¬ y < x :=
  fun l => contra l h

private theorem rest_le (i : Nat) (a : Term) (h : s ≤ t) :
    cons i a s ≤ cons i a t := by
  rcases h with l|rfl
  · exact .inl (Less.rest l)
  exact .inr rfl

theorem ins_gt (i : Nat) (a t : Term) : t < ins i a t := by
  induction t with
  | nil => exact Less.nil
  | cons j b t _ ih =>
    rw [ins]
    split
    · exact head_lt (by assumption)
    exact Less.rest ih

private theorem ins_le (i : Nat) (a t : Term) : D i a ≤ ins i a t := by
  cases t with
  | nil => exact .inr rfl
  | cons j b t =>
    rw [ins]
    split
    · exact head_le _ _ _
    next h => exact le_le (Buchholz.flip h) (head_le _ _ _)

private theorem mono_head (h : D i a < D j b) (k : Nat) (c s t : Term) :
    ins k c (cons i a s) < ins k c (cons j b t) := by
  rw [ins,ins]
  split
  next l =>
    split
    · exact Less.rest (head_lt h)
    next n =>
      rcases Buchholz.flip n with lt|eq
      · exact head_lt lt
      unfold D at eq
      cases eq
      exact Less.rest (lt_le (head_lt l : cons i a s < D j b) (ins_le j b t))
  next n =>
    rw [ite_eq_right (fun l => n (Buchholz.trans h l))]
    exact head_lt h

theorem ins_mono (i : Nat) (a : Term) (h : s < t) : ins i a s < ins i a t := by
  change Less s t at h
  induction h with
  | nil =>
    rw [ins,ins]
    split
    · exact Less.rest Less.nil
    next n =>
      rcases Buchholz.flip n with lt|eq
      · exact head_lt lt
      unfold D at eq
      cases eq
      exact Less.rest (le_lt (min_le _) (ins_gt _ _ _))
  | index p => exact mono_head (Less.index p) _ _ _ _
  | arg p => exact mono_head (Less.arg p) _ _ _ _
  | rest l ih =>
    rw [ins,ins]
    split
    · exact Less.rest (Less.rest l)
    · exact Less.rest ih

private theorem many_cons {c : Term} (h : D i a ≤ D j b) (k : Nat) :
    insMany i a (cons j b c) k = cons j b (insMany i a c k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [insMany, ih, ins, ite_eq_right (not_lt_of_le h), insMany]

private theorem many_lt (h : D i a < D j b) (ht : t < D j b) (k : Nat) :
    insMany i a t k < D j b := by
  induction k with
  | zero => exact ht
  | succ k ih =>
    rw [insMany]
    generalize insMany i a t k = z at ih ⊢
    cases z with
    | nil => exact h
    | cons l c z =>
      rw [ins]
      split
      · exact head_lt h
      by_cases p : D l c < D j b
      · exact head_lt p
      have := (compare_cons ih p).2
      cases this

/-- Any number of smaller copies costs less than one old principal in the
descending multiset order, even among unchanged siblings. -/
theorem ins_repeat (h : D i a < D j b) (t : Term) (k : Nat) :
    insMany i a t k < ins j b t := by
  induction t with
  | nil => exact many_lt h Less.nil _
  | cons l c t _ ih =>
    rw [ins]
    split
    next p => exact lt_le (many_lt h (head_lt p) _) (head_le _ _ _)
    next n =>
      rw [many_cons (Buchholz.le_le (.inl h) (Buchholz.flip n))]
      exact Less.rest ih

theorem ins_strict (h : D i a < D j b) (t : Term) : ins i a t < ins j b t :=
  ins_repeat h t 1

private theorem front_ins (h : D i a ≤ D j b) (ht : front j b t) :
    front j b (ins i a t) := by
  cases t with
  | nil => exact h
  | cons =>
    rw [ins]
    split
    · exact h
    exact ht

theorem ins_ot (ha : OT (D i a)) (ht : OT t) : OT (ins i a t) := by
  induction ht with
  | nil => exact ha
  | @cons j b t ob ok ot fr _ ih =>
    rw [ins]
    split
    next p => exact .cons ha.expose.1 ha.expose.2 (.cons ob ok ot fr) (.inl p)
    next n => exact .cons ob ok ih (front_ins (Buchholz.flip n) fr)

theorem ins_seen (h : Seen j (ins i a t) e) : Seen j (D i a) e ∨ Seen j t e := by
  induction t with
  | nil => exact .inl h
  | cons k b t _ ih =>
    rw [ins] at h
    split at h
    · cases h with
      | top p => exact .inl (.top p)
      | body p q => exact .inl (.body p q)
      | tail q => exact .inr q
    · cases h with
      | top p => exact .inr (.top p)
      | body p q => exact .inr (.body p q)
      | tail q => exact (ih q).imp_right Seen.tail

theorem ins_nesting (i : Nat) (a t : Term) :
    nesting (ins i a t) ≤ max (nesting a + len t) (nesting t) + 1 := by
  induction t with
  | nil => exact Nat.le_refl _
  | cons j b t _ ih =>
    rw [ins]
    split <;> simp only [nesting,len] <;> omega

theorem ins_cap (hi : i < j) (ht : t < D j nil) (a : Term) :
    ins i a t < D j nil := by
  exact many_lt (Less.index hi) ht 1

theorem ins_len (i : Nat) (a t : Term) : len (ins i a t) = len t + 1 := by
  induction t with
  | nil => rfl
  | cons j b t _ ih =>
    rw [ins]
    split <;> simp only [len,ih]

variable [cut : Ceiling]

theorem push_gt (m r : Term) : m < push m r := by
  induction m with
  | nil => exact Less.nil
  | cons i a m _ ih =>
    rw [push]
    split
    · exact head_lt (by assumption)
    exact Less.rest ih

private theorem push_le (m r : Term) : D (cut.offset+2) r ≤ push m r := by
  cases m with
  | nil => exact .inr rfl
  | cons i a t =>
    rw [push]
    split
    · exact .inr rfl
    next n => exact le_le (Buchholz.flip n) (head_le _ _ _)

theorem push_low (m r : Term) : D (cut.offset+2) nil ≤ push m r := by
  apply le_le _ (push_le m r)
  rcases min_le r with lt|eq
  · exact .inl (.arg lt)
  rw [eq]
  exact .inr rfl

theorem push_cap (hm : m < D (cut.offset+3) nil) (r : Term) : push m r < D (cut.offset+3) nil := by
  cases m with
  | nil => exact Less.index (by omega)
  | cons i a t =>
    rw [push]
    split
    · exact Less.index (by omega)
    by_cases q : D i a < D (cut.offset+3) nil
    · exact head_lt q
    have := (compare_cons hm q).2
    cases this

private theorem push_head (h : D i a < D j b) (s t r : Term) :
    push (cons i a s) r ≤ push (cons j b t) r := by
  rw [push]
  split
  · exact push_le _ _
  next n =>
    rw [push, ite_eq_right (fun l => n (Buchholz.trans h l))]
    exact .inl (head_lt h)

theorem push_mono (h : s ≤ t) (r : Term) : push s r ≤ push t r := by
  rcases h with l|rfl
  · change Less s t at l
    induction l with
    | nil => exact push_le _ _
    | index p => exact push_head (Less.index p) _ _ _
    | arg p => exact push_head (Less.arg p) _ _ _
    | rest _ ih =>
      rw [push,push]
      split
      · exact .inr rfl
      exact rest_le _ _ ih
  exact .inr rfl

private theorem push_small (h : a < b) (x : s < D (cut.offset+2) b) : push s a < D (cut.offset+2) b := by
  cases s with
  | nil => exact Less.arg h
  | cons i c t =>
    rw [push]
    split
    · exact Less.arg h
    by_cases q : D i c < D (cut.offset+2) b
    · exact head_lt q
    have := (compare_cons x q).2
    cases this

/-- After any strict decrease, appending a lesser principal remains
strictly below the old bound. This pays for each successive nesting. -/
theorem push_below (h : a < b) (x : s < push t b) : push s a < push t b := by
  induction t generalizing s with
  | nil => exact push_small h x
  | cons i c t _ ih =>
    rw [push] at x ⊢
    split at x
    next p =>
      rw [ite_eq_left p]
      exact push_small h x
    next n =>
      rw [ite_eq_right n]
      have l : D (cut.offset+2) a < D i c := lt_le (Less.arg h) (Buchholz.flip n)
      cases s with
      | nil => exact head_lt l
      | cons j d u =>
        rw [push]
        split
        · exact head_lt l
        by_cases q : D j d < D i c
        · exact head_lt q
        obtain ⟨eq,r⟩ := compare_cons x q
        unfold D at eq
        cases eq
        exact Less.rest (ih r)

theorem push_strict (m : Term) (h : a < b) : push m a < push m b :=
  push_below h (push_gt _ _)

private theorem front_push (h : D (cut.offset+2) r ≤ D i a) (ht : front i a t) :
    front i a (push t r) := by
  cases t with
  | nil => exact h
  | cons =>
    rw [push]
    split
    · exact h
    exact ht

theorem push_ot (hm : OT m) (hr : OT (D (cut.offset+2) r)) : OT (push m r) := by
  induction hm with
  | nil => exact hr
  | cons ob ok _ fr _ ih =>
    rw [push]
    split
    · exact hr
    next n => exact .cons ob ok ih (front_push (Buchholz.flip n) fr)

theorem push_seen (h : Seen j (push m r) e) : Seen j m e ∨ Seen j (D (cut.offset+2) r) e := by
  induction m with
  | nil => exact .inr h
  | cons i a m _ ih =>
    rw [push] at h
    split at h
    · exact .inr h
    · cases h with
      | top p => exact .inl (.top p)
      | body p q => exact .inl (.body p q)
      | tail q => exact (ih q).imp_left Seen.tail

theorem push_nesting (m r : Term) :
    nesting (push m r) ≤ max (nesting m) (len m + 1 + nesting r) := by
  induction m with
  | nil => simp only [push,D,nesting,len]; omega
  | cons i a t _ ih =>
    rw [push]
    split <;> simp only [D,nesting,len] <;> omega

theorem push_len (m r : Term) : len (push m r) ≤ len m + 1 := by
  induction m with
  | nil => exact Nat.le_refl _
  | cons i a t _ ih =>
    rw [push]
    split <;> simp only [D,len] <;> omega

end Bridge.TreeRank
