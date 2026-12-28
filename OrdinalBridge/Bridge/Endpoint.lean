import Bridge.Rows

/-! The endpoint and concrete numerical comparisons at Bachmann–Howard.
The indices here are ordinals. The choice of fundamental sequences is
fixed by the executable hierarchy. -/
noncomputable section
namespace Bridge
open Church Church.Buchholz

theorem B_below (i : ℕ) : B i < topCollapse :=
  (notationIso (Readout.tower i)).property

theorem top_eq : topCollapse = ⨆ n, B (n+1) := by
  refine le_antisymm ?_ (Ordinal.iSup_le (fun n => (B_below _).le))
  apply le_of_forall_lt
  intro x h
  obtain ⟨a,eq⟩ := notationIso.surjective ⟨x,h⟩
  have e : concrete.value a.val = x := congrArg Subtype.val eq
  obtain ⟨n,_,lt⟩ := diagonal_cofinal a.val a.property.2 0
  exact Ordinal.lt_iSup_iff.mpr ⟨n,e.symm.trans_lt
    (concrete.value_lt a.property.1 (diagonal_ot n) lt)⟩

theorem B_row (i : ℕ) : row ⟨B i, B_below i⟩ = (Readout.tower i).F :=
  row_eval (Readout.tower i)

def atBH : Index := ⟨BH, (BH_lt_B (le_refl 3)).trans (B_below 3)⟩

theorem BH_eq : BH = ψ (some 0) (Ordinal.epsilon (Ω 1 + 1)) := by
  rw [BH, E_eq_epsilon]

theorem BH_row : row atBH = (Readout.tower 2).F := by
  have e : atBH = ⟨B 2, B_below 2⟩ := Subtype.ext B_two.symm
  rw [e, B_row]

theorem record_rows :
    B 11 = ψ (some 0) (Ordinal.epsilon (Ω 10 + 1)) ∧
    B 12 = ψ (some 0) (Ordinal.epsilon (Ω 11 + 1)) :=
  ⟨level 9,level 10⟩

theorem comparison :
    ψ (some 0) (Ordinal.epsilon (Ω 1 + 1)) = B 2 ∧
    B 2 < B 11 ∧ B 11 < B 12 ∧ B 12 < topCollapse ∧
    topCollapse = ⨆ n, B (n+1) :=
  ⟨BH_eq.symm.trans B_two.symm, B_strict (by decide) (by decide),
    B_strict (by decide) (by decide), B_below 12, top_eq⟩

theorem program61_BH {n : ℕ} (h : 7 ≤ n) :
    ∃ p, Results.FunctionBound (Beta.linear 2) 61 n p (n-5) ∧ row atBH n < p := by
  rw [BH_row]
  exact beats_BH61 h

theorem records_BH :
    let target := 5 * 2 ^ CountableOT.iter (row atBH) 4 4 + 6
    Records.BBLower 87 target ∧ Records.BBLower 94 target := by
  rw [BH_row]
  exact bb_both 2 le_rfl (by decide)

theorem diagonal69 {n : ℕ} (h : 3 ≤ n) :
    ∃ p, Results.FunctionBound (Beta.square 2) 69 n p n ∧
      BH < B n ∧ row ⟨B n, B_below n⟩ n < p := by
  obtain ⟨p,hp,lt,all⟩ := above69 h
  rw [B_row]
  exact ⟨p,hp,lt,all n (by omega) le_rfl⟩

end Bridge
