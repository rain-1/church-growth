import Church.Feedback
import Church.Trade
import Bridge.Gap

/-! The two submissions, with four completed normal forms. -/
namespace Bridge.Review

open Church Church.Beta Church.Flat.Sources Church.Feedback

/-- The strict comparison and gap hold for any two complete reduction paths. -/
theorem all_answers83vs82 {a b : Beta.T} (ra : Red power a) (rb : Red wiki82 b)
    (na : Normal a) (nb : Normal b) :
    2^(2^(bits b)) < bits a ∧ bits b < bits a := by
  obtain ⟨_,_,p,q,_,h⟩ := gap83
  rw [ra.normal_unique p.1 na p.2.2.1, rb.normal_unique q.1 nb q.2.2.1]
  exact h

/-- The two-copy launches have the same seed and heights 4 and 16. -/
theorem all_answers87vs83 {a b : Beta.T} (ra : Red (candidate 2) a) (rb : Red power b)
    (na : Normal a) (nb : Normal b) : bits b < bits a := by
  obtain ⟨_,p⟩ := Two.observed 2 (Church.T.atom 16)
  obtain ⟨_,q⟩ := Two.observed 2 (Church.T.atom 4)
  have lower := Trade.taller (H:=16) (h:=4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) p q
  have hp := p.candidate_answer
  have hq := readout (power_launch.trans (q.answer (by decide)).1)
  rw [ra.normal_unique hp.1 na hp.2.2.1, rb.normal_unique hq.1 nb hq.2.2.1,
    numeral_bits, numeral_bits]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left lower (by decide)) _

/-- One normal form per source, shared by every comparison. -/
theorem submissions :
    ∃ i j k l, HasAnswer wiki82 i ∧ HasAnswer power j ∧
      HasAnswer (candidate 2) k ∧ HasAnswer pat90 l ∧
      bits (C i) < bits (C j) ∧ bits (C j) < bits (C k) ∧ bits (C l) < bits (C k) ∧
      2^(2^(bits (C i))) < bits (C j) ∧
      2^(Readout.tower 11).F (bits (C l)) < bits (C k) := by
  obtain ⟨_,_,pj,pi,_,gap,ij⟩ := gap83
  obtain ⟨_,_,pk,pl,lk⟩ := beats90
  exact ⟨_,_,_,_,pi,pj,pk,pl,ij,all_answers87vs83 pk.1 pj.1 pk.2.2.1 pj.2.2.1,lk,gap,
    gap_bits pk.1 pl.1 pk.2.2.1 pl.2.2.1⟩

end Bridge.Review
