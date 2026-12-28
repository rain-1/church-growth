import Bridge.Endpoint
import Bridge.Dominance

/-! Numerical comparison on genuine ordinal indices. The certificate for
each fixed lower row works simultaneously against all larger rows. -/
noncomputable section
namespace Bridge
open Church Church.Buchholz

def charge (x : Index) : ℕ := cost (notationIso.symm x).val

theorem row_strict {x y : Index} (h : x < y) {n : ℕ} (hn : 2 ≤ n) (hx : charge x ≤ n) :
    row x n < row y n :=
  F_strict (notationIso.symm.map_rel_iff.mpr h) hn hx

theorem charge_B (i : ℕ) : charge ⟨B i, B_below i⟩ = 2 := by
  change cost (notationIso.symm (notationIso (Readout.tower i))).val = 2
  rw [RelIso.symm_apply_apply]
  rfl

theorem BH_strict_all {x : Index} (h : BH < x.val) {n : ℕ} (hn : 2 ≤ n) :
    row atBH n < row x n := by
  have e : atBH = ⟨B 2, B_below 2⟩ := Subtype.ext B_two.symm
  apply row_strict (x:=atBH) (y:=x) h hn
  rw [e,charge_B]
  exact hn

theorem tower_strict {i j n : ℕ} (hi : 1 ≤ i) (h : i < j) (hn : 2 ≤ n) :
    (Readout.tower i).F n < (Readout.tower j).F n := by
  rw [← B_row, ← B_row]
  exact row_strict (B_strict hi h) hn ((charge_B i).trans_le hn)

theorem at_four :
    row atBH 4 < (Readout.tower 11).F 4 ∧
    (Readout.tower 11).F 4 < (Readout.tower 12).F 4 := by
  rw [BH_row]
  exact ⟨tower_strict (by decide) (by decide) (by decide),
    tower_strict (by decide) (by decide) (by decide)⟩

/-- All rows of small enough notation size are beaten by the *same*
numeral. The labels matter here because they determine which tower is above x. -/
def Covers (n p i : ℕ) : Prop :=
  ∀ x : Index, sizeOf (notationIso.symm x).val ≤ i → row x n < p

theorem covers {n p i : ℕ} (hn : 2 ≤ n) (le : i ≤ n)
    (win : (Readout.tower i).F n < p) : Covers n p i := by
  intro x h
  have hc := (cost_bound (notationIso.symm x).val).2
  exact Nat.lt_trans (F_strict (a:=Readout.tower i) (d:=notationIso.symm x)
    (below_tower_size _ h) hn (hc.trans (h.trans le))) win

theorem envelope61 {n : ℕ} (hn : 7 ≤ n) :
    ∃ p, Results.FunctionBound (Beta.linear 2) 61 n p (n-5) ∧
      row atBH n < p ∧ Covers n p (n-5) := by
  rcases Nat.eq_or_lt_of_le hn with e|l
  · subst n
    obtain ⟨p,h,win⟩ := program61_BH le_rfl
    refine ⟨p,h,win,covers (by decide) (by decide) ?_⟩
    rwa [BH_row] at win
  obtain ⟨p,h,_,w⟩ := above61 l
  exact ⟨p,h,by rw [BH_row]; exact w 2 le_rfl (by omega),
    covers (by omega) (by omega) (w _ (by omega) le_rfl)⟩

/-- The threshold is effective on a notation, without computing the row. -/
theorem beyond61 (x : Index) {n : ℕ} (hn : max 7 (sizeOf (notationIso.symm x).val + 5) ≤ n) :
    ∃ p, Results.FunctionBound (Beta.linear 2) 61 n p (n-5) ∧ row x n < p := by
  obtain ⟨p,h,_,w⟩ := envelope61 (n:=n) (by omega)
  exact ⟨p,h,w x (by omega)⟩

theorem envelope65 {n : ℕ} (hn : 8 ≤ n) :
    ∃ p, Results.FunctionBound (Beta.extra (Beta.linear 2)) 65 n p (n-5) ∧
      BH < B (n-5) ∧ Covers n p (n-5) := by
  obtain ⟨p,h,b,w⟩ := above65 hn
  exact ⟨p,h,b,covers (by omega) (by omega) (w _ (by omega) le_rfl)⟩

theorem envelope68 {n : ℕ} (hn : 7 ≤ n) :
    ∃ p, Results.FunctionBound (Beta.linear 3) 68 n p (n-4) ∧
      BH < B (n-4) ∧ Covers n p (n-4) := by
  obtain ⟨p,h,b,w⟩ := above68 hn
  exact ⟨p,h,b,covers (by omega) (by omega) (w _ (by omega) le_rfl)⟩

theorem envelope69 {n : ℕ} (hn : 3 ≤ n) :
    ∃ p, Results.FunctionBound (Beta.square 2) 69 n p n ∧
      BH < B n ∧ row ⟨B n, B_below n⟩ n < p ∧ Covers n p n := by
  obtain ⟨p,h,b,w⟩ := diagonal69 hn
  refine ⟨p,h,b,w,covers (by omega) le_rfl ?_⟩
  rwa [B_row] at w

end Bridge
