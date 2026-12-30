import Church.Two
import Church.BranchLaunch
import Church.BranchCode

/-! Report 533. Interpret a five-node operator as the row at a limit
by generating its requested branch each time it is applied. -/
namespace Church.Dynamic
open T Buchholz
open Readout (tower iter tower_doubles)
local notation "M" => T.atom 0
variable {n c i x y k z s : Nat} {v : T}

private theorem power (hn : 2 ≤ n) (j : Nat) : j < n^j :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hn j)

/-- Actual saves on v fund the fan, even if v has very few visible children. -/
theorem call (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) (hi : 1 ≤ i)
    (hx : 2 ≤ x) (pay : x ≤ y) (width : i+x+1 ≤ n^y)
    (rv : Run n c (observe v) y)
    (r : Run n c (observe (app (generator i) v)) k) :
    (tower i).F x ≤ k := by
  obtain ⟨js,len,_,labels,a,code,eq⟩ := branch_code hi hx
  have fan : Basic n c (app (generator i) v) (app (stack i (i+x+1)) v) := by
    rcases hc with rfl | rfl
    · exact fan_two rv 0 (chunk i) (atom i) width
    · exact fan_three rv 0 (chunk i) (atom i)
        (Nat.le_trans width (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt (power hn _))))
  have tr := path (k:=i+x+1) (c:=c) hn hi (by omega) (by omega) labels v
  obtain ⟨l,le,rl⟩ := Finite.project hn r (fan.trans (tr.toBasic hn hc))
  rw [← eq]
  exact Nat.le_trans (Finite.realizes hn hc code _ _ _ _ hx pay rv rl) le

/-- After the initial call at x the requested argument is at least 2*x.
Keeping the first payment separate permits a base of two at height 16. -/
theorem repeat_calls (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) (hi : 1 ≤ i)
    (hx : 2 ≤ x) (pay : x ≤ n^n) (first : i+x+1 ≤ budget n)
    (later : ∀ t, 2*x ≤ t → i+t+1 ≤ n^t)
    (r : Run n c (observe (rep (generator i) z M)) k) :
    iter (tower i).F z x ≤ k := by
  induction z generalizing k with
  | zero =>
    have eq := (observe_seed n c).unique r
    exact Nat.le_trans pay (Nat.le_of_eq eq)
  | succ z ih =>
    rw [rep] at r
    obtain ⟨l,_,rl⟩ := r.extra hn
    have fund := ih rl
    have le := Readout.iter_ge (tower_doubles i).advances hx z
    refine call hn hc hi (by omega) fund ?_ rl r
    cases z with
    | zero =>
      have eq := (observe_seed n c).unique rl
      rw [← eq]
      exact first
    | succ z =>
      have big := Nat.le_trans (tower_doubles i x hx)
        (Readout.iter_first (tower_doubles i).advances hx (Nat.succ_pos z))
      exact Nat.le_trans (later _ big) (Nat.pow_le_pow_right (by omega) fund)

theorem bound (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) (hi : 1 ≤ i)
    (hz : z+1 ≤ budget n) (hx : 2 ≤ x) (pay : x ≤ n^n) (first : i+x+1 ≤ budget n)
    (later : ∀ t, 2*x ≤ t → i+t+1 ≤ n^t)
    (r : Run n c (start (i+(6-c))) s) :
    iter (tower i).F (n^z) x ≤ n^s := by
  obtain ⟨l,le,rl⟩ := r.projection hn hc (launch hn hz hc)
  obtain ⟨j,lj,rj⟩ := Finite.project hn (observe_append (a:=rep M z (generator i)) rl)
    (Basic.clock n c z (generator i) M)
  exact Nat.le_trans (repeat_calls hn hc hi hx pay first later rj)
    (Nat.le_trans lj (Nat.pow_le_pow_right (by omega) le))

private theorem enough (hn : 2 ≤ n) (hi : i+1 ≤ n) (hx : 2 ≤ x) :
    i+x+1 ≤ n^x := by
  have aux : ∀ t : Nat, 2 ≤ t → n+t ≤ n^t := by
    intro t ht
    induction ht with
    | refl =>
      have h := Nat.mul_le_mul_left n hn
      rw [Nat.pow_succ, Nat.pow_one]
      omega
    | @step t ht ih =>
      rw [Nat.pow_succ]
      have h := Nat.mul_le_mul_left (n^t) hn
      omega
  have := aux x hx
  omega

def calls (n : Nat) := n^(budget n - 1)

/-- The generator pays for each new request at both copy counts. -/
theorem linear (hn : 5 ≤ n) (hc : c = 2 ∨ c = 3)
    (r : Run n c (start n) s) (hx : 2 ≤ x) (pay : x ≤ n^n) :
    iter (tower (n-(6-c))).F (calls n) x ≤ n^s := by
  let i := n-(6-c)
  have he : i+(6-c)=n := by unfold i; omega
  have ri : Run n c (start (i+(6-c))) s := by rw [he]; exact r
  have lo : 2 ≤ n := by omega
  have h1 : i+1 ≤ n := by omega
  exact bound (z:=budget n - 1) lo hc (by omega) (by have := nPlus lo; omega) hx pay
    (Nat.le_trans (enough lo h1 hx) (Nat.pow_le_pow_right (by omega) pay))
    (fun _ h => enough lo h1 (by omega)) ri

/-- Use one call to raise the request, then restart iteration at a
possibly smaller argument. This uses no monotonicity of the row in x. -/
theorem restart (hn : 5 ≤ n) (r : Run n 2 (start n) s)
    (hx : 2 ≤ x) (pay : x ≤ (tower (n-4)).F (n^n)) :
    iter (tower (n-4)).F (calls n-1) x ≤ n^s := by
  let i := n-4
  have h2 : 2 ≤ n := by omega
  have hi : 1 ≤ i := by unfold i; omega
  have cap : i+1 ≤ n := by unfold i; omega
  have act : Finite.Realizes n 2 (generator i) (tower i).F := by
    intro w t m k ht funds rv rw
    exact call h2 (.inl rfl) hi ht funds
      (Nat.le_trans (enough h2 cap ht) (Nat.pow_le_pow_right (by omega) funds)) rv rw
  obtain ⟨l,le,rl⟩ := r.projection h2 (.inl rfl)
    (show Steps n 2 (start n) (observe (rep M (budget n-1) (generator i))) by
      have g := launch (i:=i) (z:=budget n-1) h2 (by have := nPlus h2; omega) (.inl rfl)
      rwa [show i+(6-2)=n by unfold i; omega] at g)
  obtain ⟨j,lj,rj⟩ := Finite.project h2
    (observe_append (a:=rep M (budget n-1) (generator i)) rl)
    (Basic.clock n 2 (budget n-1) (generator i) M)
  have he : calls n = 1 + (calls n-1) := by
    have pos : 0 < calls n := Nat.pow_pos (by omega)
    omega
  change Run n 2 (observe (rep (generator i) (calls n) M)) j at rj
  rw [he, rep_add] at rj
  obtain ⟨m,rm⟩ := Two.observed n (rep (generator i) 1 M)
  have big := act M (n^n) _ _ (by have := power h2 n; omega) (Nat.le_refl _)
    (observe_seed n 2) rm
  exact Nat.le_trans (act.iterate h2 (tower_doubles i).advances hx
    (Nat.le_trans pay big) rm rj) (Nat.le_trans lj (Nat.pow_le_pow_right (by omega) le))

theorem hydra61 (hn : 6 ≤ n) :
    ∃ s, Run n 2 (start n) s ∧ Results.FunctionBound (Beta.linear 2) 61 n
      (n^(n^s)) (n-4) ∧ ∀ x, 2 ≤ x → x ≤ n^n →
        iter (tower (n-4)).F (calls n) x ≤ n^s := by
  obtain ⟨s,r⟩ := Two.observed n (atom n)
  have run : Run n 2 (start n) s := r
  refine ⟨s,run,⟨Beta.linear_closed _, Beta.source_sizes.1, run.linear_answer (by omega), ?_⟩,
    fun x => linear (by omega) (.inl rfl) run⟩
  have hx : 2 ≤ n-4 := by omega
  have pay : n-4 ≤ n^n := by have := power (n:=n) (by omega) n; omega
  change (tower (n-4)).F (n-4) < n^(n^s)
  exact Nat.lt_of_le_of_lt (Nat.le_trans
    (Readout.iter_first (tower_doubles (n-4)).advances hx
      (show 0 < calls n from Nat.pow_pos (by omega)))
    (linear (by omega) (.inl rfl) run hx pay)) (power (by omega) _)

theorem witness87 :
    ∃ p, Beta.HasAnswer (Beta.candidate 2) p ∧
      5 * 2 ^ iter (tower 12).F 32768 3 + 6 ≤ Beta.bits (Beta.C p) := by
  obtain ⟨s,r⟩ := Two.observed 2 (atom 16)
  have run : Run 2 2 (start 16) s := r
  have fund : ∀ t : Nat, 2*3 ≤ t → 12+t+1 ≤ 2^t := by
    intro t ht
    induction ht with
    | refl => decide
    | step _ ih => rw [Nat.pow_succ]; omega
  have b := bound (n:=2) (c:=2) (i:=12) (z:=15) (x:=3) (by decide)
    (.inl rfl) (by decide) (by decide) (by decide) (by decide) (by decide) fund run
  refine ⟨_,run.candidate_answer,?_⟩
  rw [Beta.numeral_bits]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide) b)) 6

end Church.Dynamic
