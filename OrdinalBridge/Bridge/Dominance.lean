import Bridge.Uniform

/-! A uniform bound on the number of substitutions sufficient at every
limit lets us turn ordinal comparison into numerical comparison. -/
namespace Church.Buchholz
open Term

private theorem second_iterate (a : CountableOT) (n : Nat) (hn : 2 ≤ n) :
    a.F n < CountableOT.iter a.F n n := by
  have grow (k : Nat) :
      CountableOT.iter a.F k n < CountableOT.iter a.F (k+1) n := by
    have le := CountableOT.iter_ge (g:=a.F) (fun x hx => (a.F_bounds x hx).1) k n hn
    rw [CountableOT.iter]
    exact (a.F_bounds _ (by omega)).1
  have g : ∀ k, 1 < k → a.F n < CountableOT.iter a.F k n := by
    intro k h
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le (show 1 ≤ k by omega) with e|l
      · subst k
        exact grow 1
      · exact Nat.lt_trans (ih l) (grow k)
  exact g n hn

theorem F_strict {a d : CountableOT} {n : Nat} (lt : d.val < a.val)
    (hn : 2 ≤ n) (hd : cost d.val ≤ n) : d.F n < a.F n := by
  induction a using countable_wf.induction with
  | h a ih =>
    have nz : a.val ≠ nil := fun e => by rw [e] at lt; exact contra lt (min_le _)
    by_cases h : ∃ t, a.val = plusOne t
    · obtain ⟨t,e⟩ := h
      have l : t < a.val := e.symm ▸ plusOne_lt t
      let b : CountableOT := ⟨t,plusOne_ot (e ▸ a.property.1),trans l a.property.2⟩
      rw [a.F_successor b e]
      apply Nat.lt_of_le_of_lt _ (second_iterate b n hn)
      rw [e] at lt
      rcases plusOne_cut lt with win|eq
      · exact Nat.le_of_lt (ih b l win)
      · have : d = b := Subtype.ext eq
        exact Nat.le_of_eq (congrArg (fun c : CountableOT => c.F n) this)
    · have lim := not_exists.mp h
      rw [a.F_limit nz lim]
      exact ih _ (a.next_lt n nz) (uniform_step a.property.1 a.property.2 nz lim d.property.1 lt hd)

theorem cost_bound (d : Term) : nesting d ≤ sizeOf d ∧ cost d ≤ sizeOf d := by
  induction d <;> simp only [Term.nil.sizeOf_spec, Term.cons.sizeOf_spec, nesting, cost] <;> omega

/-- The leading argument's label is already charged to sizeOf. -/
theorem below_tower_size (d : CountableOT) {i : Nat} (h : sizeOf d.val ≤ i) :
    d.val < diagonal (i-1) := by
  obtain ⟨d,_,ct⟩ := d
  change sizeOf d ≤ i at h
  change d < _
  cases ct with
  | nil => exact Less.nil
  | arg l | rest l => cases l
  | @index k _ t _ _ _ l =>
    have eq : k = 0 := by omega
    subst k
    cases t with
    | nil => exact Less.arg Less.nil
    | cons j b r =>
      have ge : j ≤ sizeOf j := by simp
      simp only [Term.cons.sizeOf_spec] at h
      exact Less.arg (Less.index (by omega))

end Church.Buchholz
