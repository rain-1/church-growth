import Bridge.Gap

/-!
The uniform comparison with the closed 87-bit term. A single bound on
the initial number of nodes suffices, with no restriction on the branching
of the tree or the depth of the run.
-/

namespace Bridge.TreeRank
open Church Church.T Church.Paint Church.Buchholz

variable {t : T}

private theorem mass_change (i : Nat) (t : T) : mass (changeRoot i t) = mass t := by
  induction t with
  | atom => rfl
  | app f a _ ih => rw [changeRoot,mass,ih,mass]

theorem mass_paint (t : T) : mass (paint t) = mass t := by
  induction t with
  | atom => rfl
  | app f a ih ig => rw [paint,mass,mass_change,ih,ig,mass]

-- As in Ranking, this is a parameter local to the proof.
set_option linter.concreteInstances false
variable [cut : Ceiling]

private theorem Safe.window_lt (s : Safe t) (d : Nat) : window d t < cut.offset+2 := by
  induction t generalizing d with
  | atom => cases d with
    | zero => exact Nat.zero_lt_succ _
    | succ => exact s
  | app f a ih ig =>
    cases d with
    | zero => exact Nat.zero_lt_succ _
    | succ k =>
      rw [window]
      exact Nat.max_lt.mpr ⟨ih s.1 k,ig s.2 _⟩

theorem Safe.painted (s : Safe t) : Safe (paint t) := by
  induction t with
  | atom => exact s
  | app f a ih ig => exact ⟨ih s.1, (ig s.2).change (s.window_lt 3)⟩

end Bridge.TreeRank

namespace Bridge.Review
local instance forestPaint : TreeRank.Ceiling := ⟨8⟩

@[local simp] private theorem offset_forest : TreeRank.Ceiling.offset = 8 := rfl
open Church Church.Buchholz Church.Beta TreeRank

/-- The gap holds throughout the prefix ending at the other output size. -/
def Outgrown (u : Beta.T) : Prop :=
  ∃ p q, HasAnswer (candidate 2) p ∧ HasAnswer u q ∧ bits (C q) < bits (C p) ∧
    ∀ x, 2 ≤ x → x ≤ bits (C q) → 2 ^ (Readout.tower 11).F x ≤ p

private theorem known_answer {u : Beta.T} {q : Nat}
    (ans : HasAnswer u q) (hq : bits (C q) < CountableOT.iter (Readout.tower 11).F 3 4) :
    Outgrown u := by
  obtain ⟨k,r⟩ := Two.observed 2 (Church.T.atom 16)
  have pay := fun x lo (hi : x ≤ bits (C q)) => request87 r (x:=x) lo (hi.trans hq.le)
  refine ⟨_,q,r.candidate_answer,ans,?_,pay⟩
  have low : 2 ≤ bits (C q) := by rw [numeral_bits]; omega
  have big := pay _ low le_rfl
  have adv := ((Readout.tower 11).F_bounds _ low).1
  have inc : (Readout.tower 11).F (bits (C q)) < 2 ^ (Readout.tower 11).F (bits (C q)) :=
    Nat.lt_two_pow_self
  rw [numeral_bits (2^(2^k))]
  omega

private theorem bounded_run {t : Church.T} (sat : Sat 0 t) (labels : Safe t)
    (budget : 2*TreeRank.mass t*TreeRank.mass t+4 ≤ CountableOT.iter (Readout.tower 11).F 2 4) :
    ∃ m, Run 2 3 t m ∧ bits (C (2^(2^m))) < CountableOT.iter (Readout.tower 11).F 3 4 := by
  obtain ⟨m,r⟩ := Three.total (n:=2) (by decide) sat
  obtain ⟨a,k,chain,top,mk⟩ := rank_run sat labels.painted r
  rw [mass_paint] at chain
  exact ⟨m,r,size_budget chain top mk budget⟩

theorem compare_tree {t : Church.T} (sat : Sat 0 t) (labels : Safe t)
    (budget : 2*TreeRank.mass t*TreeRank.mass t+4 ≤ CountableOT.iter (Readout.tower 11).F 2 4) :
    Outgrown (den 2 3 t) := by
  obtain ⟨m,r,hq⟩ := bounded_run sat labels budget
  exact known_answer (r.answer (by decide)) hq

private theorem affordable {s : Nat} (small : s ≤ 181) :
    2*s*s+4 ≤ CountableOT.iter (Readout.tower 11).F 2 4 := by
  have b := Nat.mul_le_mul (Nat.mul_le_mul_left 2 small) small
  exact (Nat.add_le_add_right b 4).trans
    ((by decide : 2*181*181+4 ≤ 65536).trans first_two)

/-- Covers all saturated trees on labels 0,...,9 with at most 181 nodes. -/
theorem compare181 {t : Church.T} (sat : Sat 0 t) (labels : Safe t)
    (small : TreeRank.mass t ≤ 181) : Outgrown (den 2 3 t) :=
  compare_tree sat labels (affordable small)

/-- Every program reducing to a three-copy height-h launch with seed two
and h ≤ 10 is covered, independently of its source encoding. When the
height is positive, run the first copy before imposing the paint ceiling.
It produces a seven-node tree and decreases the maximum label by one. -/
theorem compare_clock {h : Nat} {u : Beta.T} (small : h ≤ 10)
    (clock : Red u (launch 3 h 2)) : Outgrown u := by
  suffices goal : ∃ m, Run 2 3 (start h) m ∧
      bits (C (2^(2^m))) < CountableOT.iter (Readout.tower 11).F 3 4 by
    obtain ⟨m,r,hq⟩ := goal
    exact known_answer (readout (clock.trans (r.answer (by decide)).1)) hq
  let z := Church.T.atom 0
  cases h with
  | zero =>
    exact bounded_run (t:=start 0) (sat_observe z)
      (by simp [start,triple,Safe]) (affordable (by decide : 4 ≤ 181))
  | succ h =>
    let t := grow z h 3
    have labels : Safe (observe t) := by
      simp [observe,triple,t,grow,z,Safe]
      omega
    obtain ⟨m,r,hq⟩ := bounded_run (sat_observe t) labels
      (affordable (by decide : 7 ≤ 181))
    exact ⟨m,Run.pos h z z z [] r,hq⟩

end Bridge.Review
