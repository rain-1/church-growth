import Bridge.Visible

/-!
Report 359, §§2 and 4. Every physical tree with paints below the fresh
index gives a legal notation. Its comparison cost is bounded in
terms of physical nodes, even when the unshared notation is much larger.
-/
namespace Bridge.TreeRank
open Church Church.T Church.Buchholz Church.Buchholz.Term
section
variable [cut : Ceiling]

variable {a b e : Term} {t : T} {r i : Nat}

/-- A dependency of an argument is either a child list (hence small)
or bounded by an argument already included in the visible maximum. -/
private def Paid (e m : Term) := e < D (cut.offset+2) nil ∨ e ≤ m

private theorem Paid.mono (h : Paid e a) (l : a ≤ b) : Paid e b :=
  h.imp_right fun p => le_le p l

private structure Valid (t : T) : Prop where
  ro : OT (R t)
  mo : ∀ i, OT (M t i)
  low : R t < D (cut.offset+2) nil
  fresh : ∀ e, Seen (cut.offset+2) (R t) e → False
  high : ∀ i, M t i < D (cut.offset+3) nil
  rs : ∀ r e, Seen r (R t) e → Paid e (M t r)
  ms : ∀ r i e, r ≤ i → Seen r (M t i) e → Paid e (M t r)

private theorem Valid.arg (h : Valid t) : OT (A t) :=
  push_ot (h.mo _) (h.ro.single (fun e s => False.elim (h.fresh e s)))

private theorem Valid.arg_seen (h : Valid t) (l : r ≤ root t)
    (s : Seen r (A t) e) : Paid e (M t r) := by
  rcases push_seen s with g | g
  · exact h.ms r _ _ l g
  cases g with
  | top => exact Or.inl h.low
  | body _ q => exact h.rs r _ q
  | tail q => cases q

private theorem Valid.val (h : Valid t) : OT (V t) := by
  apply h.arg.single
  intro e s
  rcases h.arg_seen (Nat.le_refl _) s with lo | le
  · exact lt_le lo (push_low _ _)
  · exact le_lt le (push_gt _ _)

private theorem Valid.vo (h : Valid t) (i : Nat) : OT (vis t i) := by
  unfold vis
  split
  · rcases cup_case (A t) (M t i) with eq | eq
    · rw [eq]; exact h.arg
    · rw [eq]; exact h.mo _
  · exact .nil

private theorem Valid.vhigh (h : Valid t) (i : Nat) : vis t i < D (cut.offset+3) nil := by
  unfold vis
  split
  · rcases cup_case (A t) (M t i) with eq | eq
    · rw [eq]; exact push_cap (h.high _) _
    · rw [eq]; exact h.high _
  · exact Less.nil

/-- The threshold at which we inspect a prefix can be lower than the
threshold at which that prefix was chosen. -/
private theorem Valid.vs (h : Valid t) (l : r ≤ i)
    (s : Seen r (vis t i) e) : Paid e (vis t r) := by
  unfold vis at *
  split at s
  next hi =>
    have hr := Nat.le_trans l hi
    rw [ite_eq_left hr]
    rcases cup_case (A t) (M t i) with eq | eq
    · rw [eq] at s
      exact (h.arg_seen hr s).mono (cup_r _ _)
    · rw [eq] at s
      exact (h.ms _ _ _ l s).mono (cup_r _ _)
  next => cases s

private theorem Valid.vr (h : Valid t) (s : Seen r (V t) e) :
    Paid e (vis t r) := by
  unfold vis
  cases s with
  | top l =>
    rw [ite_eq_left l]
    exact Or.inr (cup_l _ _)
  | body l q =>
    rw [ite_eq_left l]
    exact (h.arg_seen l q).mono (cup_r _ _)
  | tail q => cases q

private theorem valid (h : Safe t) : Valid t := by
  induction t with
  | atom j =>
    exact ⟨.nil, fun _ => .nil, Less.nil, fun _ s => (by cases s), fun _ => Less.nil,
      fun _ _ s => (by cases s), fun _ _ _ _ s => (by cases s)⟩
  | app f a hf ha =>
    have g := hf h.1
    have d := ha h.2
    have hflo := root_safe h.1
    refine ⟨ins_ot g.val d.ro, ?_, ins_cap hflo d.low _, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [M_app]
      rcases cup_case (vis f i) (M a i) with eq | eq
      · rw [eq]; exact g.vo _
      · rw [eq]; exact d.mo _
    · intro e s
      rcases ins_seen s with z | z
      · cases z with
        | top l | body l _ => exact Nat.not_le.mpr hflo l
        | tail q => cases q
      · exact d.fresh _ z
    · intro i
      rw [M_app]
      rcases cup_case (vis f i) (M a i) with eq | eq
      · rw [eq]; exact g.vhigh _
      · rw [eq]; exact d.high _
    · intro r e s
      rcases ins_seen s with z | z
      · exact (g.vr z).mono (cup_l _ _)
      · exact (d.rs _ _ z).mono (cup_r _ _)
    · intro r i e l s
      rw [M_app] at s
      rcases cup_case (vis f i) (M a i) with eq | eq
      · rw [eq] at s
        exact (g.vs l s).mono (cup_l _ _)
      · rw [eq] at s
        exact (d.ms _ _ _ l s).mono (cup_r _ _)

theorem legal (h : Safe t) : OT (V t) := (valid h).val

theorem rank_bounds (h : Safe t) (z : root t = 0) :
    D 0 (D 1 nil) ≤ V t ∧ V t < D 0 (D (cut.offset+3) nil) := by
  rw [V, z]
  exact ⟨Or.inl (Less.arg (lt_le (Less.index (by omega : 1 < cut.offset+2)) (push_low _ _))),
    Less.arg (push_cap ((valid h).high _) _)⟩

end

private theorem cost_height (a : Term) : cost a ≤ nesting a + 1 := by
  induction a <;> simp only [cost, nesting] <;> omega

private def sq2 (s : Nat) := 2*s*s

private theorem sq_mono {n m : Nat} (h : n ≤ m) : sq2 n ≤ sq2 m :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h

private theorem sq_succ (n : Nat) : sq2 (n+1) = sq2 n + 4*n + 2 := by
  simp only [sq2, Nat.mul_add, Nat.add_mul, Nat.mul_one]
  omega

private theorem mass_positive (t : T) : 1 ≤ mass t := by
  induction t <;> simp only [mass] <;> omega

variable [cut : Ceiling]

variable {t : T}

/-- Charge child lists for the mass below the root. A visible prefix
comes from a proper descendant and can have at most that many entries. -/
private structure Costed (t : T) : Prop where
  lenR : len (R t) ≤ mass t - 1
  lenM : ∀ i, len (M t i) ≤ mass t - 1
  htM : ∀ i, nesting (M t i) ≤ sq2 (mass t - 1)
  htR : nesting (R t) ≤ (mass t - 1) + sq2 (mass t - 1)

private theorem Costed.lenA (h : Costed t) : len (A t) ≤ mass t := by
  have := Nat.le_trans (push_len (M t (root t)) (R t)) (Nat.succ_le_succ (h.lenM _))
  have pos := mass_positive t
  unfold A
  omega

private theorem Costed.htA (h : Costed t) : nesting (A t) ≤ sq2 (mass t) := by
  have pos := mass_positive t
  have step := sq_succ (mass t - 1)
  rw [Nat.sub_add_cancel pos] at step
  unfold A
  refine Nat.le_trans (push_nesting _ _) ?_
  have := h.lenM (root t)
  have := h.htM (root t)
  have := h.htR
  omega

private theorem Costed.lenV (h : Costed t) (i : Nat) : len (vis t i) ≤ mass t := by
  unfold vis
  split
  · rcases cup_case (A t) (M t i) with eq | eq
    · rw [eq]; exact h.lenA
    · rw [eq]; exact Nat.le_trans (h.lenM _) (Nat.sub_le _ _)
  · exact Nat.zero_le _

private theorem Costed.htV (h : Costed t) (i : Nat) : nesting (vis t i) ≤ sq2 (mass t) := by
  unfold vis
  split
  · rcases cup_case (A t) (M t i) with eq | eq
    · rw [eq]; exact h.htA
    · rw [eq]; exact Nat.le_trans (h.htM _) (sq_mono (Nat.sub_le _ _))
  · exact Nat.zero_le _

private theorem costed (t : T) : Costed t := by
  induction t with
  | atom j => exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, Nat.zero_le _⟩
  | app f a hf ha =>
    have fp := mass_positive f
    have ap := mass_positive a
    have fl : mass f ≤ mass (app f a) - 1 := by rw [mass]; omega
    have al : mass a - 1 ≤ mass (app f a) - 1 := by rw [mass]; omega
    have hright : mass a - 1 + 1 ≤ mass (app f a) - 1 := by rw [mass]; omega
    refine ⟨?_,?_,?_,?_⟩
    · rw [R_app, ins_len]
      exact Nat.le_trans (Nat.succ_le_succ ha.lenR) hright
    · intro i
      rw [M_app]
      rcases cup_case (vis f i) (M a i) with eq | eq
      · rw [eq]; exact Nat.le_trans (hf.lenV _) fl
      · rw [eq]; exact Nat.le_trans (ha.lenM _) al
    · intro i
      rw [M_app]
      rcases cup_case (vis f i) (M a i) with eq | eq
      · rw [eq]; exact Nat.le_trans (hf.htV _) (sq_mono fl)
      · rw [eq]; exact Nat.le_trans (ha.htM _) (sq_mono al)
    · rw [R_app]
      refine Nat.le_trans (ins_nesting _ _ _) ?_
      have fa := Nat.le_trans hf.htA (sq_mono fl)
      have aa := Nat.le_trans ha.htR (Nat.add_le_add (Nat.le_refl _) (sq_mono al))
      have hleft : 1 ≤ mass (app f a) - 1 := Nat.le_trans fp fl
      have la := ha.lenR
      omega

theorem cost_ok (_h : Safe t) : cost (V t) ≤ 2*mass t*mass t+2 := by
  refine Nat.le_trans (cost_height _) ?_
  have := (costed t).htA
  simp only [V, D, nesting, sq2] at *
  omega

end Bridge.TreeRank
