import Bridge.Ranking

/-!
The fourth call can use the size of the other program's entire normal
form as its input. We make the request directly in the finite run to
avoid any assumption that a fast-growing row is monotone in its input.
-/

namespace Bridge.Review
open Church Church.Buchholz Church.Beta
open Church.Readout (tower)

/-- Two calls fund the initial size. -/
theorem first_two : 65536 ≤ CountableOT.iter (Readout.tower 11).F 2 4 := by
  let f := (Readout.tower 11).F
  have low : 16 ≤ f 4 := Control.exp_tower 11 4 (by decide)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) low).trans
    (Control.exp_tower 11 (f 4) (by omega))

private theorem fifth (m : ℕ) :
    bits (C (2^(2^m))) ≤ CountableOT.iter (fun z => 2^z) 5 m := by
  let q := 2^(2^m)
  rw [numeral_bits]
  change 5*q+6 ≤ 2^(2^(2^q))
  have pos : 1 ≤ q := Nat.pow_pos (by decide)
  have inc : q+1 ≤ 2^q := Nat.lt_two_pow_self
  have two : q+3 ≤ 2^(2^q) := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) inc)
    rw [Nat.pow_succ]
    omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) two)
  rw [Nat.pow_add]
  rw [show (2:ℕ)^3 = 8 by decide]
  omega

/-- Upper bound on the unshared bit length, including both binders.
We pay for five exponentiations via thirteen iterations of the rank row. -/
theorem size_budget {a : CountableOT} {k m S : Nat}
    (chain : Control.Chain 2 a S k) (top : a.val < (Readout.tower 11).val)
    (mk : m ≤ k) (budget : 2*S*S+4 ≤ CountableOT.iter (Readout.tower 11).F 2 4) :
    bits (C (2^(2^m))) < CountableOT.iter (Readout.tower 11).F 3 4 := by
  let x := CountableOT.iter (Readout.tower 11).F 2 4
  have high : 65536 ≤ x := first_two
  have fit : Control.Fits 2 S x := ⟨by omega,by omega,budget⟩
  have cheap : cost a.val + 1 ≤ x :=
    (Nat.add_le_add_right chain.cost_bound 1).trans ((Nat.le_succ _).trans budget)
  have fuel : 3 + 2 * 5 ≤ x := by omega
  exact lt_of_le_of_lt (fifth m) ((chain.towers (by decide) fit m mk 5 fuel).trans_le
    (Control.inherit_bound top cheap (by omega)))

theorem size90 {m : ℕ} (r : Run 2 3 (start 4) m) :
    bits (C (2^(2^m))) < CountableOT.iter (tower 11).F 3 4 := by
  obtain ⟨a,k,h,top,mk⟩ := rank90 m r
  exact size_budget h top mk (le_trans (by decide) first_two)

/-- The last call may choose any affordable request, regardless of
which earlier request supplied the credit. -/
theorem request87 {k x : ℕ} (r : Run 2 2 (start 16) k)
    (hx : 2 ≤ x) (pay : x ≤ CountableOT.iter (tower 11).F 3 4) :
    2 ^ (tower 11).F x ≤ 2^(2^k) := by
  have hn : 2 ≤ 2 := le_rfl
  obtain ⟨j,hj,rj⟩ := Church.Finite.launched hn (.inl rfl) r launch87
  change Run 2 2 (observe (rep (Church.row 11) 4 (Church.T.atom 0))) j at rj
  obtain ⟨a,_,ra⟩ := Run.extra (a:=rep (Church.row 11) 3 (Church.T.atom 0))
    (f:=Church.row 11) rj hn
  have act := Church.Finite.realizes hn (Or.inl (rfl : 2 = 2))
    (Stairs.tower_code (by decide : 1 ≤ 11))
  have prev := act.iterate hn (Readout.tower_doubles 11).advances
    (by decide : 2 ≤ 4) (by decide) (observe_seed 2 2) ra
  rw [Readout.iter_same] at pay
  have last := act _ x a j hx (pay.trans prev) ra rj
  exact Nat.pow_le_pow_right (by decide) (last.trans hj)

/-- The output index of the 87-bit term bounds a whole finite prefix
of the row, extending through the other program's unshared bit size. -/
theorem gap90 :
    ∃ p q, HasAnswer (candidate 2) p ∧ HasAnswer pat90 q ∧
      ∀ x, 2 ≤ x → x ≤ bits (C q) → 2 ^ (tower 11).F x ≤ p := by
  obtain ⟨k,r⟩ := Two.observed 2 (Church.T.atom 16)
  obtain ⟨m,s,h⟩ := answer90
  exact ⟨_,_,r.candidate_answer,h,fun _ lo hi =>
    request87 r lo (hi.trans (size90 s).le)⟩

/-- A comparison purely in output bits, valid for arbitrary full normal forms. -/
theorem gap_bits {u v : Beta.T} (r : Red (candidate 2) u) (s : Red pat90 v)
    (hu : Normal u) (hv : Normal v) :
    2 ^ (tower 11).F (bits v) < bits u := by
  obtain ⟨p,q,hp,hq,win⟩ := gap90
  rw [r.normal_unique hp.1 hu hp.2.2.1, s.normal_unique hq.1 hv hq.2.2.1]
  have low : 2 ≤ bits (C q) := by rw [numeral_bits]; omega
  exact lt_of_le_of_lt (win _ low le_rfl) (by rw [numeral_bits]; omega)

end Bridge.Review
