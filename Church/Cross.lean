import Church.TradeGap

/-! Report 378. Compare two and three copies at base two by testing
arguments at their remaining arity. Only the guest uses exact β reductions.
The host supplies an extra exponent at ground type. -/

namespace Church.Cross

open T
local infixl:70 " ⊙ " => T.app
local notation "M" => T.atom 0
local notation "S" => T.atom 1
local notation "X" => T.atom 2
local notation "Proj" => Basic 2 2
local notation "G" => den 2 3
local notation "Red" => Beta.Red
local notation "C" => Beta.C

def pad := rep M 4 S
abbrev Pairing := T → T → Prop

def Num (g h : T) : Prop :=
  ∃ s : Nat, Red (G g) (C (2^s)) ∧ Proj h (rep M s M)

def Test (R : Pairing) (g h : T) : Prop := (g = M ∧ h = M) ∨ R g h

def Arr (A B : Pairing) (g h : T) : Prop :=
  ∀ ⦃x y⦄, A x y → B (g ⊙ x) (h ⊙ y)

def R1 := Arr (Test Num) Num
def R2 := Arr (Test R1) R1
def R3 := Arr R2 R2
def R4 := Arr R3 R3
def R5 := Arr R4 R4

variable {a b y u v w g h : T} {r s : Nat}

private theorem saves (k : Nat) : Run 2 2 (rep M k M) k := by
  induction k with
  | zero => exact .done
  | succ k ih => exact .save ih

private theorem ν_ge (p : Proj (observe h) (rep M s M)) : s ≤ Flat.ν h := by
  obtain ⟨_,le,t⟩ := (Flat.runs h).basicProjection (by decide) p
  rwa [t.unique (saves _)] at le

/-- Each extra probe preserves the one-exponent advantage. -/
theorem probe (q : Num g h) : Num (g ⊙ M) (h ⊙ M) := by
  obtain ⟨s,e,p⟩ := q
  refine ⟨2^s,?_,(p.left M).trans (.clock _ _ _ _ _)⟩
  generalize he : (2:Nat)^s = t at *
  cases t with
  | zero => exact False.elim ((Nat.ne_of_gt (Nat.pow_pos (by decide) (n:=s))) he)
  | succ k => exact Beta.final_arg e

private theorem stable {A B : Pairing}
    (lift : ∀ {g h x z}, Red (G g) (G x) → Proj h z → B x z → B g h)
    {g h x z} (e : Red (G g) (G x)) (p : Proj h z) (q : Arr A B x z) :
    Arr A B g h := by
  intro i j t
  exact @lift (g ⊙ i) (h ⊙ j) (x ⊙ i) (z ⊙ j) (e.left _) (p.left _) (q t)

private theorem num_back {g h x z} (e : Red (G g) (G x)) (p : Proj h z) (q : Num x z) :
    Num g h := by
  obtain ⟨s,d,k⟩ := q
  exact ⟨s,e.trans d,p.trans k⟩

private theorem iterate {A : Pairing} (f : Arr A A a u) (b0 : A b v) (i : Nat) :
    A (rep a i b) (rep u i v) := by
  induction i with
  | zero => exact b0
  | succ i ih => exact f ih

/-- The two sides spend the same positive repetition count. -/
def Fan (a b y u v w t : T) : Prop :=
  ∃ i : Nat, 0 < i ∧ Red (G (triple S a b y)) (G (rep a i b ⊙ y)) ∧
    Proj (triple t u v w) (rep u i v ⊙ w)

private theorem paid (q : Num (observe y) (observe w)) (a b u v : T) :
    Fan a b y u v w S := by
  obtain ⟨s,e,p⟩ := q
  refine ⟨2^s,Nat.pow_pos (by decide),?_,fan_two (Flat.runs w) 0 u v
    (Nat.pow_le_pow_right (by decide) (ν_ge p))⟩
  rw [den,den_rep]
  exact Beta.fan_three _ _ e

private theorem funded (q : (y = M ∧ w = M) ∨ Num (observe y) (observe w))
    (a b u v : T) : Fan a b y u v w pad := by
  rcases q with ⟨rfl,rfl⟩ | q
  · have eq : Red (G (observe M)) (C 65536) :=
      ((observe_seed 2 3).answer (by decide)).1
    refine ⟨65536,by decide,?_,?_⟩
    · rw [den,den_rep]
      exact Beta.fan_three _ _ eq
    · have low : Proj pad (rep M 4 M) := (Basic.refl M).repBoth (.seed _) 4
      exact ((((low.left u).trans (.clock _ _ _ _ _)).left v).trans
        (.clock _ _ _ _ _)).left M
  · obtain ⟨i,hi,e,p⟩ := paid q a b u v
    have low : Proj pad S := Basic.fewer M S (Nat.zero_le 4)
    exact ⟨i,hi,e,(((low.left u).left v).left w).trans p⟩

theorem level3 : R3 S pad := by
  intro a u ha b v hb y w hy
  have q : (y = M ∧ w = M) ∨ Num (observe y) (observe w) :=
    hy.imp_right (fun k => probe (probe (probe k)))
  obtain ⟨i,hi,e,p⟩ := funded q a b u v
  cases i with
  | zero => omega
  | succ i =>
    have step : Arr (Test R1) (Test R1) a u := fun _ _ t => Or.inr (ha t)
    exact num_back e p (ha (iterate step hb i) hy)

theorem level4 : R4 S pad := by
  intro a u ha b v hb y w hy
  have q : (y = M ∧ w = M) ∨ Num (observe y) (observe w) :=
    hy.imp_right (fun k => probe (probe (k (Or.inl ⟨rfl,rfl⟩))))
  obtain ⟨i,_,e,p⟩ := funded q a b u v
  exact stable num_back e p (iterate ha hb i hy)

theorem level5 : R5 S S := by
  intro a u ha b v hb y w hy
  have q : Num (observe y) (observe w) :=
    probe (hy (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩))
  obtain ⟨i,_,e,p⟩ := paid q a b u v
  exact stable (stable num_back) e p (iterate ha hb i hy)

private theorem low_seed (t : Test Num y w) :
    ∃ s : Nat, Red (G y) (C (2^s)) ∧ s ≤ Flat.ν w := by
  rcases t with ⟨rfl,rfl⟩ | ⟨s,e,p⟩
  · exact ⟨1,.refl _,Nat.le_trans (by decide : 1 ≤ 4) (Flat.floor4 _)⟩
  · refine ⟨s,e,Nat.le_trans ?_ (ν_ge (h:=w) (s:=2^(2^(2^s))) ?_)⟩
    · exact Nat.le_of_lt (Nat.lt_trans Nat.lt_two_pow_self
        (Nat.lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self))
    · have step := (p.left M).trans (.clock _ _ _ _ _)
      have next := (step.left M).trans (.clock _ _ _ _ _)
      exact (next.left M).trans (.clock _ _ _ _ _)

private theorem addTwo (w : T) : Flat.ν w + 2 ≤ 2^Flat.ν w := by
  have hh := Flat.floor4 w
  generalize Flat.ν w = t at *
  cases t with
  | zero => omega
  | succ k =>
    have := Nat.lt_two_pow_self (n:=k)
    rw [Nat.pow_succ]
    omega

/-- S M substitutes for the doubling operator. Even a bare M as the
next argument must give a fully funded result on every numerical input. -/
theorem level2 : R2 M (S ⊙ M) := by
  intro b v hb y w hy
  have step : Red (G (M ⊙ b ⊙ y)) (G (b ⊙ (b ⊙ y))) := den_step_zero 2 3 b y []
  rcases hb with ⟨rfl,rfl⟩ | h
  · obtain ⟨s,e,le⟩ := low_seed hy
    refine ⟨s*4,?_,?_⟩
    · have double (j : Nat) : Red (Beta.T.app (C 2) (C (2^j))) (C (2^(j*2))) := by
        rw [Nat.pow_mul]
        exact Beta.C_pow 1 _
      rw [show s*4=s*2*2 by omega]
      exact step.trans ((Beta.Red.right _ ((Beta.Red.right _ e).trans (double s))).trans (double (s*2)))
    · have fan := fan_two (Flat.runs w) 0 M M
        (Nat.le_trans (Nat.add_le_add_right le 2) (addTwo w))
      have fit : s*4 ≤ 2^(s+2) := by
        rw [Nat.pow_add]
        exact Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
      exact fan.trans ((Basic.clock 2 2 (s+2) M w).trans
        ((Basic.fewer _ _ fit).trans ((Basic.refl M).repBoth (.seed w) _)))
  · have fan := fan_two (Flat.runs w) 0 M v
      (Nat.le_trans (show 1 ≤ Flat.ν w + 2 by omega) (addTwo w))
    have go : Proj (S ⊙ M ⊙ v ⊙ w) (v ⊙ (v ⊙ w)) :=
      fan.trans (Basic.clock 2 2 1 v w)
    exact num_back step go (h (Or.inr (h hy)))

/-- Delay padding the bottom S until its argument is in view. This
saves one entire level of initial height. -/
theorem delayed : R3 S (S ⊙ pad ⊙ X) := by
  intro a u ha
  have copies := fan_two (Flat.runs u) 0 pad X (Nat.le_trans (Flat.floor4 _)
    (Nat.le_of_lt Nat.lt_two_pow_self))
  have p : Proj (S ⊙ pad ⊙ X ⊙ u) (pad ⊙ u) :=
    copies.trans (((Basic.seed pad).repBoth (.lower (show 1 ≤ 2 by decide)) 4).left u)
  exact stable (stable num_back) (.refl _) p (level3 ha)

def guest (i : Nat) := observe (rep (S ⊙ S) i S)
def model (i : Nat) := triple (rep (S ⊙ pad) i (S ⊙ pad ⊙ X)) (S ⊙ M) M M

theorem simulate (i : Nat) : Num (guest i) (model i) :=
  iterate (A:=R3) (level5 level4) delayed i level2 (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩)

theorem opening : Red (G (start 2)) (G (guest 65536)) := by
  refine (den_step_pos 2 3 1 M M M []).trans ?_
  refine (den_step_zero 2 3 S S [S,M,M,M]).trans ?_
  have eq : Red (G (observe M)) (C 65536) :=
    ((observe_seed 2 3).answer (by decide)).1
  have next : Red (G (triple S (S ⊙ S) S M)) (G (rep (S ⊙ S) 65536 S ⊙ M)) := by
    rw [den,den_rep]
    exact Beta.fan_three _ _ eq
  exact (next.left _).left _

local notation "W" => (T.atom 3 ⊙ M ⊙ M)

private theorem clock2 (i : Nat) (a b : T) :
    Proj (rep M i M ⊙ a ⊙ b) (rep a (2^(2^i)) b) :=
  ((Basic.clock 2 2 i M a).left b).trans (.clock _ _ _ _ _)

/-- At height three the first two expansions already yield sixteen
copies of X X. Leave one X for the delayed padding of the bottom S. -/
theorem launch_family (i : Nat) (hi : i < 2^251) : Proj (start 3) (model i) := by
  let q := X ⊙ X
  let d := S ⊙ M
  let f := q ⊙ d
  let z := rep M 3 M
  have first : Proj (start 3) (rep q 16 M ⊙ M ⊙ M) :=
    .trans (.pos 2 M M M) (.trans ((((Basic.zero X X).left M).left M).left M)
      ((fan_two (observe_seed 2 2) 1 q M (by decide : 16 ≤ 2^4)).left M))
  have mid : Proj (rep q 16 M) (rep M 3 f) := by
    have low : Proj q S := .trans (.erase X X) (.lower (by decide))
    have two : Proj (rep q 2 M) f := (low.left M).right q
    refine .trans (.fewer q M (show 2+3 ≤ 16 by decide)) ?_
    rw [rep_add q M 2 3]
    exact (Basic.seed q).repBoth two 3
  have endStep : Proj (rep M 3 f ⊙ M) (f ⊙ z) :=
    (Basic.clock 2 2 3 f M).trans (Trade.split f M (i:=3) (o:=0) (by decide))
  have setup : Proj (start 3) (f ⊙ z ⊙ M) :=
    first.trans (((mid.left M).trans endStep).left M)
  have supply : Proj (z ⊙ S ⊙ S) (rep M 251 (S ⊙ pad)) :=
    (clock2 3 S S).trans (Trade.split S S (i:=4) (o:=251) (by decide))
  have main : Proj (z ⊙ S ⊙ S ⊙ X) (rep (S ⊙ pad) i (S ⊙ pad ⊙ X)) := by
    refine (supply.left X).trans ((Basic.clock 2 2 251 (S ⊙ pad) X).trans ?_)
    rw [show S ⊙ pad ⊙ X = rep (S ⊙ pad) 1 X by rfl, ← rep_add]
    exact Basic.fewer _ _ (by omega)
  exact setup.trans (((Basic.pos 1 X d z).trans
    ((main.left d).both (.seed z))).left M)

theorem launch : Proj (start 3) (model 65536) := launch_family _ (by decide)

private theorem paid_index {n j k : Nat} (hn : 2 ≤ n) (hj : 3 ≤ j)
    (big : Run n 2 (start j) k) (p : Proj (start 3) (rep M s M)) :
    2^(2^s) ≤ n^(n^k) := by
  obtain ⟨l,le,t⟩ := Flat.smaller big (by decide : 0 < 2) hn
  have move : Proj (start j) (start 3) := (((Basic.lower hj).left M).left M).left M
  obtain ⟨_,lt,u⟩ := t.basicProjection (by decide) (move.trans p)
  rw [u.unique (saves _)] at lt
  have mono {a b : Nat} (e : a ≤ b) : 2^a ≤ n^b :=
    Nat.le_trans (Nat.pow_le_pow_left hn a) (Nat.pow_le_pow_right (by omega) e)
  exact mono (mono (Nat.le_trans lt le))

/-- The extra exponent survives at every larger two-copy height and base. -/
theorem family (i : Nat) (hi : i < 2^251) :
    ∃ b, Beta.HasAnswer (G (guest i)) b ∧
      ∀ {n j k : Nat}, 2 ≤ n → 3 ≤ j → Run n 2 (start j) k → 2^b ≤ n^(n^k) := by
  obtain ⟨s,e,p⟩ := simulate i
  exact ⟨2^s,Beta.readout e,fun hn hj big =>
    paid_index hn hj big ((launch_family i hi).trans p)⟩

def challenger := Beta.T.app (Beta.linear 3) (C 2)

theorem bridge :
    ∃ b, Beta.HasAnswer challenger b ∧
      ∀ {n j k : Nat}, 2 ≤ n → 3 ≤ j → Run n 2 (start j) k → 2^b ≤ n^(n^k) := by
  obtain ⟨b,t,le⟩ := family 65536 (by decide)
  exact ⟨b,Beta.readout ((Beta.linear_launch 3 2).trans (opening.trans t.1)),le⟩

open Flat.Sources in
theorem podium :
    ∃ a b c, Beta.HasAnswer power a ∧ Beta.HasAnswer square83 a ∧
      Beta.HasAnswer ternary b ∧ Beta.HasAnswer challenger c ∧ c < b ∧ b < a := by
  obtain ⟨_,big⟩ := Two.observed 2 (atom 4)
  obtain ⟨_,mid⟩ := Two.observed 3 (atom 3)
  obtain ⟨c,small,le⟩ := bridge
  have top := (big.answer (by decide)).1
  refine ⟨_,_,c,Beta.readout (power_launch.trans top),Beta.readout (square83_launch.trans top),
    mid.linear_answer (by decide),small,?_,?_⟩
  · exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (le (by decide) (by decide) mid)
  · exact Trade.trade (h:=3) (by decide) (by decide) (by decide) (by decide) (by decide) big mid

def calls := 2^32767 - 2

theorem supply : Proj (start 4) (rep W calls (W ⊙ model 65536)) := by
  have prep : Proj (start 4) (rep (atom 3) 16 M ⊙ M ⊙ M) :=
    Trade.open_height (by decide) (by decide) (by decide)
  have p : Proj (rep (atom 3) 16 M ⊙ M) (rep (atom 3 ⊙ M) (2^15) M) :=
    (((Basic.seed (atom 3)).repBoth (.refl (atom 3 ⊙ M)) 15).left M).trans (.clock _ _ _ _ _)
  have q : Proj (rep (atom 3 ⊙ M) (2^15) M ⊙ M) (rep W (2^32767) M) := by
    rw [show (2:Nat)^15 = 1+32767 by decide, rep_add _ _ 1 32767]
    exact (((Basic.seed (atom 3 ⊙ M)).repBoth (.refl W) 32767).left M).trans
      (Basic.clock 2 2 32767 W M)
  have eq : 2^32767 = 2+calls := by
    have := Nat.lt_two_pow_self (n:=32767)
    unfold calls
    omega
  refine prep.trans (((p.left M).trans q).trans ?_)
  rw [eq, rep_add W M 2 calls]
  exact (Basic.refl W).repBoth (launch.right W) calls

private theorem budget (i : Nat) (hi : 1 ≤ i) : 5*i+6 ≤ 2^(2^(2^i)) := by
  have a : i + 3 ≤ 2^(2^i) := by
    have grow := Nat.pow_le_pow_right (n:=2) (by decide)
      (show i + 1 ≤ 2^i from Nat.lt_two_pow_self)
    rw [Nat.pow_succ] at grow
    have := Nat.lt_two_pow_self (n:=i)
    omega
  have grow := Nat.pow_le_pow_right (n:=2) (by decide) a
  rw [Nat.pow_add] at grow
  have := Nat.lt_two_pow_self (n:=i)
  omega

private theorem boost (p : Proj h (rep M s M)) :
    Proj (W ⊙ h) (rep M (5*2^s+6) M) := by
  have pr : Proj (W ⊙ h) (observe (rep M s M) ⊙ M ⊙ M) :=
    .trans (.pos 2 M M h) (.both (((p.both (.seed X)).both (.seed X) |>.left M).left M)
      (.seed h))
  have run := (saves s).append_seed.append_seed.append_seed.append_seed.append_seed
  exact pr.trans ((Flat.pure run).trans (.fewer M M
    (Nat.le_trans (budget (2^s) (Nat.pow_pos (by decide))) (Nat.le_of_lt Nat.lt_two_pow_self))))

theorem literal :
    Beta.encode challenger =
      "01000101010101100000000001010101010110111101111011110111011010101010100000011100111010".toList.map
        (fun ch => ch == '1') ∧ Beta.bits challenger = 86 ∧ Beta.Closed challenger :=
  ⟨by decide, by decide, Beta.linear_closed _, Beta.numeral_closed _⟩

/-- The gap is measured from the unshared length of the actual 86-bit answer. -/
theorem gap (big : Run 2 2 (start 4) r) :
    ∃ b, Beta.HasAnswer challenger b ∧
      Readout.iter TradeGap.G calls (Beta.bits (C b)) ≤ r := by
  obtain ⟨s,e,p⟩ := simulate 65536
  refine ⟨2^s,Beta.readout ((Beta.linear_launch 3 2).trans (opening.trans e)),?_⟩
  rw [Beta.numeral_bits]
  have pos : 0 < calls := by
    have := Nat.lt_two_pow_self (n:=32767)
    unfold calls
    omega
  have room (n : Nat) : n ≤ Flat.tower n :=
    Nat.le_of_lt (Nat.lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self)
  have extend := TradeGap.repeat_calls (by omega : 4 ≤ 5*2^s+6) (room _) (boost p) calls pos
  obtain ⟨l,le,t⟩ := big.basicProjection (by decide) (supply.trans extend)
  rwa [t.unique (saves _)] at le

open Flat.Sources in
theorem twins :
    ∃ a b, Beta.HasAnswer power a ∧ Beta.HasAnswer square83 a ∧
      Beta.HasAnswer challenger b ∧ b < a ∧
      Flat.tower (Readout.iter TradeGap.G calls (Beta.bits (C b))) ≤ a := by
  obtain ⟨r,big⟩ := Two.observed 2 (atom 4)
  obtain ⟨b,small,h⟩ := gap big
  have top := (big.answer (by decide)).1
  refine ⟨_,b,Beta.readout (power_launch.trans top),Beta.readout (square83_launch.trans top),
    small,?_,Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)⟩
  rw [Beta.numeral_bits] at h
  have lower := Readout.iter_ge TradeGap.G_adv (by omega : 2 ≤ 5*b+6) calls
  have h₁ := Nat.lt_two_pow_self (n:=r)
  have h₂ := Nat.lt_two_pow_self (n:=2^r)
  omega

end Church.Cross
