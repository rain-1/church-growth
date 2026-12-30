import Church.Code

/-!
Report 533. The branch requested at x of the i-th tower uses indices
only through i-1. Its staircase can end with the compact code for one.
-/
namespace Church.Dynamic
open T Buchholz Buchholz.Term Readout Stairs

private def payload (a : T) : List Nat → T
  | [] => a
  | j :: js => app (ready j js) a

private theorem put {R i j : Nat} {b : Term} {xs ys : List Nat}
    (sh : Shape R i b xs j) (arg : Enc R b (atom j) (payload (atom j) ys))
    (a : T) : Enc R (D i b) a (payload a (xs ++ j :: ys)) := by
  obtain ⟨k, ks, e⟩ : ∃ k ks, xs ++ j :: ys = k :: ks := by
    cases xs <;> exact ⟨_, _, rfl⟩
  have eq : wrap xs (payload (atom j) ys) = ready k ks := by
    have q := wrap_ready xs j ys k ks e
    cases ys <;> exact q
  rw [e, payload, ← eq]
  exact .cons sh arg (.empty _)

private theorem inner (R x : Nat) :
    ∃ ys : List Nat, ys.length = 5*x+1 ∧ (∀ j ∈ ys, 1 ≤ j ∧ j ≤ R+1) ∧
      ∀ a, Enc R (seed R id x) a (payload a ys) := by
  induction x with
  | zero =>
    refine ⟨[1], rfl, by simp, fun a => ?_⟩
    exact put (xs:=[]) (ys:=[]) (j:=1) (.unit rfl rfl rfl rfl) (.empty _) a
  | succ x ih =>
    obtain ⟨ys, len, ok, enc⟩ := ih
    refine ⟨List.replicate 4 (R+1) ++ (R+1) :: ys, ?_, ?_, fun a => ?_⟩
    · simp only [List.length_append, List.length_replicate, List.length_cons, len]
      omega
    · intro j hj
      simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hj
      rcases hj with ⟨_,rfl⟩|rfl|hy
      · omega
      · omega
      · exact ok j hy
    · exact put (.long (Nat.le_refl R) 0 (by simp [stairs])) (enc _) a

/-- A nonempty path for B_i[x] bounded by raw label i. The branch row
agrees with B_i at this request, not necessarily at a later request. -/
theorem exact_branch {i x : Nat} (hi : 1 ≤ i) (hx : 2 ≤ x) :
    ∃ js : List Nat, js.length ≤ 5*(i+x)+2 ∧ js ≠ [] ∧ (∀ j ∈ js, 1 ≤ j ∧ j ≤ i) ∧
      Code (i-1) ((tower i).next x (by intro h; cases h)) (ready 1 js) := by
  let R := i-1
  have ir : i = R+1 := by unfold R; omega
  have nz : (tower i).val ≠ nil := by intro h; cases h
  let a := (tower i).next x nz
  have ea : a.val = D 0 (seed R id x) := rfl
  obtain ⟨ys, len, ok, enc⟩ := inner R x
  let L := (List.range (R+1)).flatMap fun j => List.replicate 5 (j+1)
  have size := (ladder_good R).1
  change (L ++ List.replicate 5 (R+1)).length = _ at size
  simp only [List.length_append, List.length_replicate] at size
  have ex : ∀ l : List Nat, 0 < l.length → ∃ xs j, l = xs ++ [j] := by
    intro l
    induction l with
    | nil => simp
    | cons h t ih =>
      intro _
      by_cases ht : 0 < t.length
      · obtain ⟨xs, j, e⟩ := ih ht
        exact ⟨h :: xs, j, by rw [e]; rfl⟩
      · have e := List.length_eq_zero_iff.mp (show t.length = 0 by omega)
        exact ⟨[], h, by rw [e]; rfl⟩
  obtain ⟨xs, j, e⟩ := ex L (by omega)
  have sh : Shape R 0 (seed R id x) xs j := .long (Nat.zero_le _) 0 (by
    simp [stairs, L] at e ⊢
    exact e.symm)
  refine ⟨L ++ ys, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append]; omega
  · intro h
    have h' := Nat.le_trans hx (show x ≤ (L ++ ys).length by
      rw [List.length_append]; omega)
    rw [h] at h'
    contradiction
  · intro j hj
    rcases List.mem_append.mp hj with h|h
    · have h' := (ladder_good R).2 j (List.mem_append_left _ h)
      omega
    · have h' := ok j h
      omega
  · change Code (i-1) a _
    unfold Code
    rw [ea, e, List.append_assoc, List.singleton_append]
    refine ⟨_, put sh (enc _) (atom 1), ?_⟩
    cases xs <;> rfl

theorem branch_code {i x : Nat} (hi : 1 ≤ i) (hx : 2 ≤ x) :
    ∃ js : List Nat, js.length ≤ 5*(i+x)+2 ∧ js ≠ [] ∧ (∀ j ∈ js, 1 ≤ j ∧ j ≤ i) ∧
      ∃ a : CountableOT, Code (i-1) a (ready 1 js) ∧ a.F x = (tower i).F x := by
  obtain ⟨js, len, ne, good, code⟩ := exact_branch hi hx
  have lim : ∀ t, (tower i).val ≠ plusOne t := by
    intro t h
    have hv : view (tower i).val = .lim (collapse 0 (i-1) id) := rfl
    rw [h, CountableOT.view_plusOne] at hv
    contradiction
  exact ⟨js,len,ne,good,_,code,((tower i).F_limit (by intro h; cases h) lim x).symm⟩

end Church.Dynamic
