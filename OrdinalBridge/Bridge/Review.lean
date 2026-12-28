import Bridge.Control
import Bridge.Confluence
import Church.Records

/-! The 87-bit submission and the separate comparison with Patcail's
90-bit term. Bridge.Ranking proves the rank certificate below. -/
namespace Bridge.Review
open Church Church.Beta Church.Beta.T Church.Buchholz

/-- All full normal forms of this literal satisfy the bound. Existence
is part of Records.review87, not an assumption that this implication uses. -/
theorem all_answers87 {v : Beta.T} (r : Red (candidate 2) v) (hn : Normal v) :
    Records.target 11 ≤ bits v := by
  obtain ⟨_,h⟩ := Two.bound87
  rw [r.normal_unique h.answer.1 hn h.answer.2.2.1, Records.target, Readout.iter_same]
  exact h.lower

/-- (λm.m m H₃ m m m m) C₂. The 94-bit clock has one more m. -/
def pat90 : Beta.T :=
  app (lam (copies (app (app (var 0) (var 0)) (H 3)) 4 (var 0))) (C 2)

theorem literal90 :
    encode pat90 =
      ("010001010101010110100000000001010101010110111101111011110111011010101010100000011100111010".toList.map
        (fun ch => ch == '1')) := by decide

theorem source90 : Closed pat90 ∧ bits pat90 = 90 := by
  refine ⟨?_, by decide⟩
  unfold Closed pat90
  simp only [Scoped]
  refine ⟨copies_scoped _ ?_ (Nat.zero_lt_succ _), numeral_closed _⟩
  exact ⟨⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩, H_scoped _ _⟩

theorem launch90 : Red pat90 (launch 3 4 2) := by
  unfold pat90
  refine (Red.beta _ _).trans ?_
  simp [sub]
  refine (copies_left ((C_pow 1 2).left _) 4 _).trans ?_
  exact (((C_iter _ _ _).left _).left _).left _

theorem answer90 : ∃ m, Run 2 3 (start 4) m ∧ HasAnswer pat90 (2^(2^m)) := by
  obtain ⟨m,r⟩ := Three.observed (n:=2) (by decide) (Church.T.atom 4)
  exact ⟨m,r,readout (launch90.trans (r.answer (by decide)).1)⟩

/-- Tree-ranking obligation of report 373. See Bridge.Review.rank90. m counts saves, k counts moves. -/
def Rank90 : Prop :=
  ∀ m, Run 2 3 (start 4) m → ∃ (a : CountableOT) (k : ℕ),
    Control.Chain 2 a 4 k ∧ a.val < (Readout.tower 11).val ∧ m ≤ k

theorem compare90 (rank : Rank90) :
    ∃ p q, HasAnswer (candidate 2) p ∧ HasAnswer pat90 q ∧ bits (C q) < bits (C p) := by
  obtain ⟨m,r,h⟩ := answer90
  obtain ⟨a,k,chain,top,mk⟩ := rank m r
  obtain ⟨_,_,_,p,rp,cl,norm,len,bound⟩ := Records.review87
  refine ⟨p,_,⟨rp,cl,norm,len⟩,h,?_⟩
  let b := Readout.tower 11
  let y := CountableOT.iter b.F 3 4
  have hq : 2^(2^m) < y := chain.below87 top m mk
  have ge : 4+3 ≤ y := CountableOT.iter_ge (g:=b.F)
    (fun u hu => (b.F_bounds u hu).1) 3 4 (by decide)
  have growth : y < b.F y := (b.F_bounds y (by omega)).1
  have win : 2^(2^m) < p :=
    (hq.trans growth).trans_le (Nat.le_trans Nat.lt_two_pow_self.le bound)
  rw [numeral_bits, len]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left win (by decide)) _

end Bridge.Review
