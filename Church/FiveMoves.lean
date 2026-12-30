import Church.Saturation
import Church.OrderedRepair

/-! Report 536. A short exact execution and the necessary slack for
a class of local reserve proofs. No assumption of global reachability. -/
namespace Church.FiveMoves
open T Game Reserve OrderedRepair
local notation "M" => T.atom 0
local notation "U" => T.atom 1
local notation "V" => T.atom 2
local infixl:70 " ⊙ " => T.app

/-- A is an arbitrary residual ancestor. The last of the five steps
copies it unchanged. The two middle zeros repeat n+1 times each. -/
theorem witness (A : T) (n : Nat) :
    let X := rep V n V
    let Y := rep U n U
    let t := atom 3 ⊙ A ⊙ M ⊙ M
    let t₁ := M ⊙ V ⊙ V ⊙ A ⊙ M ⊙ M
    let t₂ := V ⊙ X ⊙ A ⊙ M ⊙ M
    let t₃ := M ⊙ U ⊙ U ⊙ X ⊙ A ⊙ M ⊙ M
    let t₄ := U ⊙ Y ⊙ X ⊙ A ⊙ M ⊙ M
    let t₅ := A ⊙ M ⊙ M ⊙ Y ⊙ X ⊙ A ⊙ M ⊙ M
    Next (n+1) 2 t₁ t ∧ Next (n+1) 2 t₂ t₁ ∧ Next (n+1) 2 t₃ t₂ ∧
    Next (n+1) 2 t₄ t₃ ∧ Next (n+1) 2 t₅ t₄ :=
  ⟨next_pos _ 2 2 A M M [], next_zero _ 2 V V [A,M,M],
    next_pos _ 2 1 (rep V n V) A M [M], next_zero _ 2 U U [rep V n V,A,M,M],
    next_pos _ 2 0 (rep U n U) (rep V n V) A [M,M]⟩

/-- Prices of the three successive first links decrease. The second
link and copy at the end can each regain at most d, as can the price
of the waiting child's raw label. No upper bound on the other prices. -/
theorem slack {d q b j₁ j₂ j₃ y z : Nat}
    (cheap : b + 2*d ≤ q)
    (one : j₁ < b) (two : j₂ < j₁) (three : j₃ < j₂)
    (link : y ≤ j₃ + d) (copy : z ≤ y + d) (waiting : q ≤ z + d) :
    3 ≤ d := by omega

/-- In a second test with a single active leaf of charge q,
the first link of charge p fits below its grandparent's price b. -/
theorem step {d p q b j : Nat} (cheap : b + 2*d ≤ q)
    (margin : j < b) (label : p ≤ j + d) : p + d + 1 ≤ q := by omega

/-- Sharpness of the coefficient four, assuming both test inputs
can be repaired at the stated prices. -/
theorem four {d p q : Nat}
    (long : ∃ b u v w y z : Nat, b + 2*d ≤ q ∧ u < b ∧ v < u ∧ w < v ∧
      y ≤ w + d ∧ z ≤ y + d ∧ q ≤ z + d)
    (short : ∃ b j : Nat, b + 2*d ≤ q ∧ j < b ∧ p ≤ j + d) :
    p + 4 ≤ q := by
  obtain ⟨b,u,v,w,y,z,h,o,t,r,l,c,e⟩ := long
  have := slack h o t r l c e
  obtain ⟨b',j,h',o',t'⟩ := short
  exact Nat.le_trans (by omega) (step h' o' t')

/-- Report 534 actually permits the two tests with d=3. In the
five-step test C (label k+1) precedes the active leaf 3. In the
one-step test k+1 itself is active. The tuples describe a local
neighbourhood and need not be the initial assignment. -/
theorem admissible (k : Nat) (hk : 2 ≤ k) :
    let q := floor (k+1)
    let w := flat (q-6)
    let b := flat (q-6)
    let a := flat (q-3)
    let s := flat q
    Good q w 0 ∧ Good q b 0 ∧ Good q a 0 ∧ Good q s (k+1) ∧ Good q s 3 ∧
    Edge w b ∧ Edge b a ∧ Edge a s ∧ Grand w 0 a ∧ Grand b 0 s ∧
    Earlier a s s ∧ b.a + 2*3 = q ∧ floor k + 4 = q := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [Good, Box, Edge, Earlier, Grand, eff, flat, floor]
    repeat' apply And.intro
    all_goals omega

end Church.FiveMoves
