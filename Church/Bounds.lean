import Church.Finite
import Church.Compiler

/-! The six numerical bounds of report 354. Each takes just the one
actual run under discussion. No totality on other inputs is needed. -/
namespace Church.Finite

open T Buchholz
open Readout (tower iter tower_doubles)
open Results (FunctionBound ClosedBound)
local notation "M" => T.atom 0
variable {n c i k h x : Nat}

theorem launched (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3)
    (r : Run n c (start h) k) (launch : Steps n c (start h) (observed n i)) :
    ∃ j ≤ n^k, Run n c (observe (rep (row i) (n^n) M)) j := by
  obtain ⟨l,le,rl⟩ := r.projection hn hc launch
  obtain ⟨j,lj,rj⟩ := project hn (observe_append (a:=rep M n (row i)) rl)
    (Basic.clock n c n (row i) M)
  exact ⟨j,Nat.le_trans lj (Nat.pow_le_pow_right (by omega) le),rj⟩

private theorem power (hn : 2 ≤ n) (m : Nat) : m < n^m :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hn m)

theorem lower (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) (hi : 1 ≤ i)
    (r : Run n c (start h) k) (launch : Steps n c (start h) (observed n i))
    (hx : 2 ≤ x) (pay : x ≤ n^n) :
    n ^ iter (tower i).F (n^n) x ≤ n^(n^k) ∧ (tower i).F x < n^(n^k) := by
  obtain ⟨j,hj,rj⟩ := launched hn hc r launch
  have adv := (tower_doubles i).advances
  have act := realizes hn hc (Stairs.tower_code hi)
  have size := Nat.le_trans (act.iterate hn adv hx pay (observe_seed n c) rj) hj
  exact ⟨Nat.pow_le_pow_right (by omega) size,
    Nat.lt_of_le_of_lt (Nat.le_trans (Readout.iter_first adv hx (Nat.pow_pos (by omega))) size)
      (power hn _)⟩

theorem diagonal (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) (hi : 2 ≤ i) (small : i ≤ n)
    (r : Run n c (start h) k) (launch : Steps n c (start h) (observed n i)) :
    CountableOT.endpoint i < n^(n^k) :=
  (lower hn hc (by omega) r launch hi (Nat.le_trans small (Nat.le_of_lt (power hn _)))).2

/-- Four calls. The first two provide at least 8 and 16. The third can
request i directly. This avoids comparing different rows or arguments. -/
theorem closed (hc : c = 2 ∨ c = 3) (hi : 2 ≤ i) (cap : i ≤ 16)
    (r : Run 2 c (start 16) k) (launch : Steps 2 c (start 16) (observed 2 i)) :
    CountableOT.endpoint i < 2^(2^k) ∧
    5 * 2 ^ iter (tower i).F 4 4 + 6 ≤ Beta.bits (Beta.C (2^(2^k))) := by
  have hn : 2 ≤ 2 := Nat.le_refl _
  have small : 1 ≤ i := by omega
  constructor
  · obtain ⟨j,hj,rj⟩ := launched hn hc r launch
    change Run 2 c (observe (rep (row i) 4 M)) j at rj
    obtain ⟨a,aj,ra⟩ := Run.extra (a:=rep (row i) 3 M) (f:=row i) rj hn
    obtain ⟨b,ba,rb⟩ := Run.extra (a:=rep (row i) 2 M) (f:=row i) ra hn
    have act := realizes hn hc (Stairs.tower_code small)
    have h := act.iterate hn (tower_doubles i).advances (by decide : 2 ≤ 4)
      (by decide) (observe_seed 2 c) rb
    have f4 := tower_doubles i 4 (by decide)
    have f8 := tower_doubles i ((tower i).F 4) (by omega)
    simp only [iter] at h
    have pay : i ≤ b := by omega
    exact Nat.lt_of_le_of_lt (act _ i _ _ hi pay rb ra)
      (Nat.lt_trans aj (Nat.lt_of_le_of_lt hj (power hn _)))
  · rw [Beta.numeral_bits]
    have size := (lower hn hc small r launch (by decide : 2 ≤ 4) (by decide)).1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 5 size) 6

theorem bound87 (r : Run 2 2 (start 16) k) :
    ClosedBound (Beta.candidate 2) 87 (2^(2^k)) 11 :=
  let p := closed (.inl rfl) (by decide) (by decide) r launch87
  ⟨Beta.candidate_closed _, Beta.source_sizes.2.2.2.2.1, r.candidate_answer, p.1, p.2⟩

theorem bound94 (r : Run 2 3 (start 16) k) :
    ClosedBound (Beta.candidate 3) 94 (2^(2^k)) 12 :=
  let p := closed (.inr rfl) (by decide) (by decide) r launch94
  ⟨Beta.candidate_closed _, Beta.source_sizes.2.2.2.2.2, r.candidate_answer, p.1, p.2⟩

theorem bound61 (hn : 7 ≤ n) (r : Run n 2 (start n) k) :
    FunctionBound (Beta.linear 2) 61 n (n^(n^k)) (n-5) :=
  ⟨Beta.linear_closed _, Beta.source_sizes.1, r.linear_answer (by omega),
    diagonal (by omega) (.inl rfl) (by omega) (by omega) r (launch61 hn)⟩

theorem bound65 (hn : 7 ≤ n) (r : Run n 2 (start n) k) :
    FunctionBound (Beta.extra (Beta.linear 2)) 65 n (n^(n^(n^k))) (n-5) :=
  ⟨Beta.extra_linear_closed _, Beta.source_sizes.2.1, r.extra_answer (by omega),
    Nat.lt_trans (bound61 hn r).beats (power (by omega) _)⟩

theorem bound68 (hn : 6 ≤ n) (r : Run n 3 (start n) k) :
    FunctionBound (Beta.linear 3) 68 n (n^(n^k)) (n-4) :=
  ⟨Beta.linear_closed _, Beta.source_sizes.2.2.1, r.linear_answer (by omega),
    diagonal (by omega) (.inr rfl) (by omega) (by omega) r (launch68 hn)⟩

theorem bound69 (hn : 3 ≤ n) (r : Run n 2 (start (n^2)) k) :
    FunctionBound (Beta.square 2) 69 n (n^(n^(n^k))) n := by
  refine ⟨Beta.square_closed _, Beta.source_sizes.2.2.2.1, r.square_answer (by omega), ?_⟩
  rw [Nat.pow_two] at r
  exact Nat.lt_trans (diagonal (by omega) (.inl rfl) (by omega) (Nat.le_refl _) r (launch69 hn))
    (power (by omega) _)

/-- Likewise the direct, executable generator works on each completed run. -/
theorem direct (hc : c = 2 ∨ c = 3) (a : CountableOT)
    (r : Run (n+2) c (observe (Stairs.program a)) k) :
    Beta.Closed (emit c (Stairs.program a)) ∧
    Beta.HasAnswer (Beta.T.app (emit c (Stairs.program a)) (Beta.C n))
      ((n+2)^((n+2)^k)) ∧
    (n+2) ^ a.F (n+2) ≤ (n+2)^((n+2)^k) := by
  have hn : 2 ≤ n+2 := by omega
  have h := realizes hn hc (Stairs.program_code a)
  have pay := Nat.le_of_lt (power hn (n+2))
  exact ⟨emit_closed _ _, r.emit_answer, Nat.pow_le_pow_right (by omega)
    (h _ _ _ _ hn pay (observe_seed _ _) (observe_append r))⟩

end Church.Finite
