import Church.Field

/-! Local prices for the two-copy construction in report 340.
The head covers 10 * (i+1), so the flat floor 10*i is already
implied by the contribution from its parent to each new link. -/
namespace Church.Reserve

private def first (w a : F) : F :=
  ⟨max (w.a-6) (a.b-4), max (w.a-6) (a.c-1), max (w.a-6) (a.a-1)⟩

private def second (w a : F) : F :=
  ⟨max (w.a-3) (a.c-5), max (w.a-3) (a.a-2), max (w.a-3) (a.b-5)⟩

/-- Only the later link can need extra payment. In that case the
old ancestor already reserved the amount (h+1) * (w.a-3). -/
theorem prices {h i H rb ra : Nat} {w b a : F}
    (bw : Box w) (bb : Box b) (ba : Box a) (wb : Edge w b) (ab : Edge b a)
    (ah : 10*(i+1) ≤ a.a+3) (le : i+1 ≤ h) (bh : charge h a (i+1) ≤ H)
    (br : rate h b ≤ rb) (ar : rate h a ≤ ra) : Nonempty (Links h i w b a H rb ra) := by
  let x := first w a
  let y := second w a
  let j := rate h x
  let q := max j ((h+1)*(w.a-3))
  unfold Box at bw bb ba
  unfold Edge at wb ab
  have xa : x.a < a.a := by simp only [x, first]; omega
  have xb : x.a < b.a := by simp only [x, first]; omega
  have ya : y.a ≤ x.a ∨ y.a ≤ w.a-3 := by simp only [y, second, x, first]; omega
  have cheap : j + (h+1) ≤ rate h a := by
    have := Nat.mul_le_mul_left (h+1) xa
    rw [Nat.mul_succ] at this
    exact this
  have jb : j < rb :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left xb (Nat.succ_pos h)) br
  have ja : j < ra := by omega
  simp only [charge, Nat.succ_ne_zero, ite_false] at bh
  have jH : j < H := by omega
  have outer : charge h a i < H := by unfold charge; split <;> omega
  refine ⟨⟨x,y,j,q,?_,?_,?_,?_,?_,?_,?_,Nat.le_refl _,?_,ja,jb,jH,outer,
    Nat.le_max_left _ _,?_⟩⟩
  · simp only [Box, x, first]
    omega
  · simp only [Box, y, second]
    omega
  · simp only [Edge, x, first]
    omega
  · simp only [Edge, x, first, y, second]
    omega
  · simp only [Edge, y, second, flat]
    omega
  · simp only [x, first]
    omega
  · simp only [y, second]
    omega
  · rcases ya with p|p
    · exact Nat.le_trans (Nat.mul_le_mul_left _ p) (Nat.le_max_left _ _)
    · exact Nat.le_trans (Nat.mul_le_mul_left _ p) (Nat.le_max_right _ _)
  · unfold q
    omega

end Church.Reserve
