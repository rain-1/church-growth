import Church.Feedback

/-! Report 381. One-copy raw runs terminate at every height.
A spare height buys four exponentiations of the preceding index. -/

namespace Church.One
open T Depth
local infixl:70 " ⊙ " => T.app
local notation "M" => T.atom 0
variable {n m k l h d H : Nat}

theorem atom_comp (n h : Nat) : Comp n 1 3 (atom h) := by
  induction h with
  | zero => exact seed _ _ _
  | succ h ih =>
    intro a ha b hb y hy
    obtain ⟨_,r⟩ := hy
    have front := (of_run r 4).app ih
    obtain ⟨_,finish⟩ := ((front.app ha).app hb).app (of_run r 0)
    exact ⟨_,Run.pos h a b y [] finish⟩

theorem total (n h : Nat) : ∃ k, Run n 1 (start h) k :=
  (((atom_comp n h).app (seed _ _ _)).app (seed _ _ _)).app (seed _ _ _)

/-- Move the pair of copies past two operands. The outer occurrence
can then act on the entire smaller run. -/
theorem step (hn : 2 ≤ n) (hh : 1 ≤ h) :
    Basic n 1 (start (h+1)) (observe (start h) ⊙ M) := by
  let x := atom h
  have two (a : T) : Basic n 1 (M ⊙ a ⊙ M) (a ⊙ (a ⊙ M)) :=
    .trans (.zero _ _) (.fewer a M hn)
  have first : Basic n 1 (start (h+1)) (x ⊙ (x ⊙ M) ⊙ M ⊙ M) :=
    .trans (.pos h M M M) (((two x).left M).left M)
  have shift (a : T) : Basic n 1 (a ⊙ (a ⊙ M) ⊙ M)
      (a ⊙ M ⊙ (a ⊙ M ⊙ M)) :=
    .trans (((Basic.seed a).left (a ⊙ M)).left M) (two (a ⊙ M))
  refine first.trans (((shift x).left M).trans ((shift (x ⊙ M)).trans ?_))
  cases h with
  | zero => omega
  | succ j =>
    exact .trans (.pos j M M (start (j+1)))
      (.both ((((Basic.refl _).both (.seed _)).left M).left M) (.seed _))

def up (d x : Nat) := Readout.iter (fun z => 2^z) d x

private theorem extra (hn : 2 ≤ n) (hh : 1 ≤ h) (big : Run n 1 (start (h+1)) l)
    (small : Run n 1 (start h) k) : n^(n^(n^(n^k))) ≤ l := by
  obtain ⟨_,le,t⟩ := big.basicProjection (by omega) (step hn hh)
  rwa [t.unique small.observe_count.append_seed] at le

private theorem four (hn : 2 ≤ n) {a b : Nat} (le : a ≤ b) :
    up 4 a ≤ n^(n^(n^(n^b))) := by
  have go {x y : Nat} (p : x ≤ y) : 2^x ≤ n^y :=
    Nat.le_trans (Nat.pow_le_pow_left hn x) (Nat.pow_le_pow_right (by omega) p)
  exact go (go (go (go le)))

theorem up_add (i j x : Nat) : up (i+j) x = up j (up i x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change 2^up (i+j) x = 2^up j (up i x)
    rw [ih]

theorem height (hn : 2 ≤ n) (hh : 1 ≤ h) (big : Run n 1 (start (h+d)) l)
    (small : Run n 1 (start h) k) : up (4*d) (n^(n^k)) ≤ n^(n^l) := by
  induction d generalizing l with
  | zero =>
    rw [big.unique small]
    exact Nat.le_refl _
  | succ d ih =>
    obtain ⟨_,mid⟩ := total n (h+d)
    have le := extra hn (by omega : 1 ≤ h+d) big mid
    rw [Nat.mul_succ,up_add]
    exact Nat.le_trans (four hn (ih mid))
      (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) le))

private theorem up_mono {x y : Nat} (le : x ≤ y) (i : Nat) : up i x ≤ up i y := by
  induction i with
  | zero => exact le
  | succ i ih => exact Nat.pow_le_pow_right (by decide : 0 < 2) ih

theorem scale (hm : 2 ≤ m) (hmn : m ≤ n) (hh : 1 ≤ h) (fit : h+d ≤ H)
    (big : Run n 1 (start H) l) (small : Run m 1 (start h) k) :
    up (4*d) (m^(m^k)) ≤ n^(n^l) := by
  have low : Basic n 1 (start H) (start (h+d)) := (((Basic.lower fit).left M).left M).left M
  obtain ⟨_,le,r⟩ := big.basicProjection (by omega) low
  obtain ⟨_,le',r'⟩ := Flat.smaller r (by omega : 0 < m) hmn
  have go {x y : Nat} (p : x ≤ y) : m^x ≤ n^y :=
    Nat.le_trans (Nat.pow_le_pow_left hmn x) (Nat.pow_le_pow_right (by omega) p)
  exact Nat.le_trans (height hm hh r' small) (go (go (Nat.le_trans le' le)))

/-- Even the four atoms of the initial tree force three saves. -/
theorem floor (hn : 2 ≤ n) (r : Run n 1 (start h) k) : 256 ≤ n^(n^k) := by
  have mass := r.mass_le hn
  simp only [start,triple,Church.mass] at mass
  have go {x y : Nat} (p : x ≤ y) : 2^x ≤ n^y :=
    Nat.le_trans (Nat.pow_le_pow_left hn x) (Nat.pow_le_pow_right (by omega) p)
  exact go (go (by omega : 3 ≤ k))

/-- The first call of the feedback program has a whole height to spare. -/
theorem first_floor (r : Run 2 1 (start 2) k) : up 4 256 ≤ 2^(2^k) := by
  obtain ⟨_,base⟩ := total 2 1
  exact Nat.le_trans (up_mono (floor (by decide) base) 4)
    (height (d:=1) (by decide) (by decide) r base)

private theorem room {a : Nat} (ha : 6 ≤ a) : 5*a+6 ≤ 2^a := by
  induction ha with
  | refl => decide
  | step h ih => rw [Nat.pow_succ]; omega

open Beta

private theorem up_more {i j : Nat} (le : i ≤ j) (x : Nat) : up i x ≤ up j x := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)

/-- Spend one exponent on the whole BLC size of the smaller normal form. -/
theorem bits_scale {e : Nat} (hm : 2 ≤ m) (hmn : m ≤ n) (hh : 1 ≤ h)
    (fit : h+d ≤ H) (cost : 1+e ≤ 4*d)
    (big : Run n 1 (start H) l) (small : Run m 1 (start h) k) :
    up e (bits (C (m^(m^k)))) < bits (C (n^(n^l))) := by
  have le := Nat.le_trans (up_more cost _) (scale hm hmn hh fit big small)
  rw [up_add] at le
  have pay : bits (C (m^(m^k))) ≤ up 1 (m^(m^k)) := by
    rw [numeral_bits]
    have := floor hm small
    exact room (by omega)
  refine Nat.lt_of_le_of_lt (Nat.le_trans (up_mono pay e) le) ?_
  rw [numeral_bits]
  omega

/-- Replacing (C₂ C₂) C₂ by C₃ C₃ changes the height from 16 to 27. -/
def source81 :=
  Beta.T.app (Beta.T.lam (copies
    (Beta.T.app (Beta.T.app (Beta.T.var 0) (Beta.T.var 0)) (Beta.H 1)) 4 (Beta.T.var 0))) (C 3)

theorem open81 : Red source81 (launch 1 27 3) := by
  unfold source81
  refine (Red.beta _ _).trans ?_
  simp [sub]
  refine (copies_left ((C_pow 2 3).left _) 4 _).trans ?_
  exact (((C_iter _ _ _).left _).left _).left _

theorem closed81 : Closed source81 := by
  unfold Closed source81
  simp only [Scoped]
  refine ⟨copies_scoped _ ?_ (Nat.zero_lt_succ _), numeral_closed _⟩
  exact ⟨⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩, H_scoped _ _⟩

private theorem up_ge (i x : Nat) : x ≤ up i x := up_more (Nat.zero_le i) x

private theorem spend {e t : Nat} (ht : 256 ≤ t) (he : e ≤ t) :
    1+e ≤ 4*(t-27) := by omega

open Feedback

theorem gap81 :
    ∃ a b c, HasAnswer (candidate 1) a ∧ HasAnswer source81 b ∧ HasAnswer wiki82 c ∧
      up 43 (bits (C a)) < bits (C b) ∧ up 915 (bits (C b)) < bits (C c) ∧
      up (up 4 256) (bits (C b)) < bits (C c) ∧
      bits (C a) < bits (C b) ∧ bits (C b) < bits (C c) := by
  obtain ⟨_,small⟩ := total 2 16
  obtain ⟨_,middle⟩ := total 3 27
  obtain ⟨k,first⟩ := total 2 2
  let t := 2^(2^k)
  have ht : 256 ≤ t := floor (by decide) first
  obtain ⟨_,big⟩ := total t t
  have top := open82.trans ((Red.right _ (first.linear_answer (by decide)).1).trans
    (big.linear_answer (by omega : 0 < t)).1)
  have p := bits_scale (d:=11) (e:=43) (by decide) (by decide) (by decide)
    (by decide) (by decide) middle small
  have q := bits_scale (d:=229) (e:=915) (by decide) (by omega) (by decide)
    (by omega) (by decide) big middle
  have r := bits_scale (d:=t-27) (by decide) (by omega) (by decide)
    (by omega) (spend ht (first_floor first)) big middle
  exact ⟨_,_,_,small.candidate_answer,readout (open81.trans (middle.answer (by decide)).1),
    readout top,p,q,r,Nat.lt_of_le_of_lt (up_ge 43 _) p,Nat.lt_of_le_of_lt (up_ge 915 _) q⟩

/-- Three literal closed programs, their exact budgets, and both
tower gaps on the unshared sizes of their full normal forms. -/
theorem review81 :
    encode (candidate 1) =
      ("01000101010101010110101000000000010101011011110111011010101010100000011100111010".toList.map
        (fun ch => ch == '1')) ∧
    encode source81 =
      ("010001010101010110100000000001010101101111011101101010101010000001110011100111010".toList.map
        (fun ch => ch == '1')) ∧
    encode wiki82 =
      ("0100010110000101010101100000000001010101101111011101101010101010100000011100111010".toList.map
        (fun ch => ch == '1')) ∧
    Closed (candidate 1) ∧ bits (candidate 1) = 80 ∧
    Closed source81 ∧ bits source81 = 81 ∧ Closed wiki82 ∧ bits wiki82 = 82 ∧
    ∃ a b c, HasAnswer (candidate 1) a ∧ HasAnswer source81 b ∧ HasAnswer wiki82 c ∧
      up 43 (bits (C a)) < bits (C b) ∧ up 915 (bits (C b)) < bits (C c) ∧
      up (up 4 256) (bits (C b)) < bits (C c) ∧
      bits (C a) < bits (C b) ∧ bits (C b) < bits (C c) := by
  exact ⟨by decide,by decide,review83vs82.2.1,candidate_closed _,by decide,closed81,by decide,
    review83vs82.2.2.2.2.1,by decide,gap81⟩

end Church.One
