import Church.Trade

/-! Spending the remaining height-three calls after the trade, report 377. -/
namespace Church.TradeGap
open T Trade Flat
local infixl:70 " ⊙ " => T.app
local notation "M" => T.atom 0
local notation "S" => T.atom 1
local notation "X" => T.atom 2
local notation "W" => (T.atom 3 ⊙ M ⊙ M)
local notation "Proj" => Basic 2 2

def G (x : Nat) := Readout.iter U x x

variable {x k r : Nat} {v : T}

private theorem bigEnough (k : Nat) : k < tower k :=
  Nat.lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self

private theorem floor (x : Nat) : x ≤ ν (rep Z x M) := by
  induction x with
  | zero => omega
  | succ x ih =>
    have inc := (succ Z).pay (rep Z x M) _ (by have := floor4 (rep Z x M); omega)
      (Nat.le_refl (ν (rep Z x M)))
    exact Nat.le_trans (Nat.succ_le_succ ih) inc

/-- x calls to make width, 2x calls for the diagonal, one to convert. -/
theorem amplify (hx : 2 ≤ x) :
    Proj (rep Z (x+2*x+1) M) (rep M (G x) M) := by
  let v := rep Z (2*x) (rep Z x M)
  have last : Proj (Z ⊙ v) (observe v ⊙ M ⊙ M) :=
    .trans (.pos 1 M M v) (.both (((((Basic.refl v).both (.seed S)).both
      (.seed S)).left M).left M) (.seed v))
  rw [rep, rep_add _ _ x (2*x)]
  refine .trans last ((pure (runs v).append_seed.append_seed).trans (.fewer _ _ ?_))
  have paid : G x ≤ ν v + 2 :=
    many x (rep Z x M) hx (Nat.le_trans (floor x) (Nat.le_add_right _ _))
  have a := Nat.lt_two_pow_self (n:=ν v)
  have b := Nat.lt_two_pow_self (n:=2^(ν v))
  omega

private theorem enough (hx : 4 ≤ x) : 2*x ≤ 2^(x-1) ∧ x+2*x+1 ≤ 2^x := by
  have double (j : Nat) : 4 ≤ j → 4*j ≤ 2^j := by
    induction j with
    | zero => omega
    | succ j ih =>
      intro h
      by_cases e : j = 3
      · subst j; decide
      have := ih (by omega)
      rw [Nat.pow_succ]; omega
  have h := double x hx
  have e : 2^x = 2^(x-1)*2 := by rw [← Nat.pow_succ, show (x-1).succ = x by omega]
  omega

/-- V need only project to k outer seed applications. Its numeral
index 2^(2^k) can now be spent on a variable number of calls to U. -/
theorem spend (hx : 4 ≤ x) (cost : x ≤ tower k) (vpaid : Proj v (rep M k M)) :
    Proj (W ⊙ v) (rep M (G x) M) := by
  have first : Proj (v ⊙ X ⊙ X) (rep X x X) := by
    refine .trans ((vpaid.left X).left X) ?_
    exact ((Basic.clock 2 2 k M X).left X).trans
      ((Basic.clock _ _ _ _ _).trans (.fewer _ _ cost))
  have trim : Proj (rep X x X) (rep M (x-1) (X ⊙ M)) := by
    rw [show rep X x X = rep X (x-1) (X ⊙ X) from by
          simpa only [rep, show 1+(x-1)=x by omega] using (rep_add X X 1 (x-1))]
    exact (Basic.seed X).repBoth (.both (.refl _) (.seed _)) _
  have mid : Proj (rep (X ⊙ M) (2^(x-1)) M) (rep M x Z) := by
    refine .trans (.fewer _ _ (show 1+x ≤ 2^(x-1) by have := (enough hx).1; omega)) ?_
    rw [rep_add _ _ 1 x]
    exact (Basic.seed (X ⊙ M)).repBoth (.refl Z) x
  have step : Proj (v ⊙ X ⊙ X ⊙ M ⊙ M) (rep M (G x) M) := by
    refine .trans (((((first.trans trim).left M).trans (.clock _ _ _ _ _)).trans mid).left M) ?_
    exact (Basic.clock _ _ _ _ _).trans ((Basic.fewer _ _ (enough hx).2).trans
      (amplify (by omega)))
  refine .trans (.pos 2 M M v) ((step.both (.seed v)).trans ?_)
  exact (Basic.clock 2 2 (G x) M M).trans (.fewer _ _ (Nat.le_of_lt Nat.lt_two_pow_self))

theorem G_adv : Readout.Advances G := fun _ hx => Readout.iter_ge U_adv hx _

theorem repeat_calls (hx : 4 ≤ x) (cost : x ≤ tower k) (vpaid : Proj v (rep M k M))
    (r : Nat) (hr : 0 < r) :
    Proj (rep W r v) (rep M (Readout.iter G r x) M) := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => exact spend hx cost vpaid
    | succ r =>
      have lo := Readout.iter_ge G_adv (show 2 ≤ x by omega) (r+1)
      exact spend (Nat.le_trans hx lo) (Nat.le_of_lt (bigEnough _)) (ih (by omega))

/-- The buffered simulation, at p=3 and q=0, already covers the full
bit length of the ternary normal form, including the two binders and every variable occurrence. -/
theorem size (hk : 3 ≤ k) : 5*3^(3^k)+6 ≤ tower (4*k) := by
  have high : 3^k ≤ 2^(2*k) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have gap : 4 + 2 * 3^k ≤ 2^(4*k) := by
    have grow := Nat.pow_le_pow_right (n:=2) (by decide) (show 2+2*k ≤ 4*k by omega)
    rw [Nat.pow_add] at grow
    have pos := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ 2*k by omega)
    omega
  refine Nat.le_trans ?_ (Nat.pow_le_pow_right (n:=2) (by decide) gap)
  rw [Nat.pow_add, Nat.pow_mul]
  have low := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (3^k)
  have pos := Nat.pow_pos (by decide : 0 < 3) (n:=3^k)
  omega

def calls := 2^4092 - 4

private theorem allotment : 3+0+1+calls ≤ 2^4092 ∧ 0 < calls := by
  have large := Nat.lt_two_pow_self (n:=4092)
  unfold calls
  omega

theorem enter (small : Run 3 2 (start 3) k) :
    Proj (start 4) (rep W calls (rep M (4*k) M)) := by
  have buffer := surplus (n:=2) (c:=2) (h:=3) (p:=3) (q:=0) (s:=12) (t:=4092)
    (r:=calls) (by decide) (by decide) (by decide) (by decide) (by decide) allotment.1
  have pay := simulate (n:=2) (p:=3) (q:=0) (by decide) (by decide) small
  rw [Nat.zero_add] at pay
  exact buffer.trans ((Basic.refl W).repBoth pay calls)

theorem gap (big : Run 2 2 (start 4) r) (small : Run 3 2 (start 3) k) :
    Readout.iter G calls (5*3^(3^k)+6) ≤ r := by
  have mass := small.mass_le (by decide)
  simp only [start,triple,Church.mass] at mass
  have pay := size (show 3 ≤ k by omega)
  have move := (enter small).trans
    (repeat_calls (by omega) pay (.refl _) calls allotment.2)
  obtain ⟨l,le,t⟩ := big.basicProjection (by decide) move
  have endRun (i : Nat) : Run 2 2 (rep M i M) i := by
    induction i with
    | zero => exact .done
    | succ i ih => exact .save ih
  rwa [t.unique (endRun _)] at le

open Flat.Sources in
theorem beyond :
    ∃ a b, Beta.HasAnswer power a ∧ Beta.HasAnswer square83 a ∧
      Beta.HasAnswer ternary b ∧
      tower (Readout.iter G calls (Beta.bits (Beta.C b))) ≤ a := by
  obtain ⟨_,big⟩ := Two.observed 2 (atom 4)
  obtain ⟨_,small⟩ := Two.observed 3 (atom 3)
  have top := (big.answer (by decide)).1
  refine ⟨_,_,Beta.readout (power_launch.trans top),Beta.readout (square83_launch.trans top),
    small.linear_answer (by decide),?_⟩
  rw [Beta.numeral_bits]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (gap big small))

end Church.TradeGap
