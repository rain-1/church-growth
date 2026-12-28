import Church.Feedback
import Church.Placement

/-! A shared 82-bit source between the 83-bit placements.
See report 384. -/
namespace Church.Shared

open T Flat

local infixl:70 " ⊙ " => T.app
local notation "M" => T.atom 0
local notation "X" => T.atom 2
local notation "Proj" => Basic 2 2

def B := X ⊙ (X ⊙ M)
def W := B ⊙ (B ⊙ M)
def launch := W ⊙ (W ⊙ M)

theorem sat : Sat 0 launch := by simp [launch,W,B,Sat]

theorem down : Emb launch fold1 :=
  .both (.both (.refl B) (.drop B (.refl M))) (.drop W (.refl M))

/-- Keep two Xs instead of one in the inner projection of Flat.launch3.
Repetition of the new operator is paid for by the very same fan. -/
theorem up : Proj (start 3) (rep W 3 M) := by
  have fan (a b : T) : Proj (triple X a b M) (rep a 16 b ⊙ M) :=
    fan_two (observe_seed 2 2) 1 a b (by decide)
  refine .trans (.pos 2 M M M) ?_
  refine .trans ((((Basic.zero X X).left M).left M).left M) ?_
  have step : Proj (X ⊙ (X ⊙ X) ⊙ M ⊙ M) (rep X 16 M ⊙ M) :=
    ((Basic.refl X).both (.erase X X) |>.left M |>.left M).trans (fan X M)
  refine .trans (step.left M) ?_
  have trim : Proj (rep X 15 M) B := .fewer X M (by decide : 2 ≤ 15)
  refine .trans (((((Basic.refl X).both trim).left M).left M).trans (fan B M)) ?_
  have short : Proj (rep B 16 M) (rep M 14 W) :=
    (Basic.seed B).repBoth (.refl W) 14
  exact (short.left M).trans ((Basic.clock _ _ _ _ _).trans (.fewer W M (by decide : 3 ≤ 2^14)))

theorem placed :
    ∃ a b c, Run 2 2 fold1 a ∧ Run 2 2 launch b ∧ Run 2 2 (start 3) c ∧
      lower ≤ a ∧ a < b ∧ b < c := by
  obtain ⟨b,t⟩ := Two.total 2 sat
  obtain ⟨a,lt,r⟩ := t.pruneStrict (by decide) down (by simp [launch,W,B,fold1,mass])
  have low := projected r (fold1_launch.trans (.fewer Flat.Z M (by decide : 2*16383+1 ≤ 2^15)))
  obtain ⟨c,u⟩ := Two.observed 2 (atom 3)
  obtain ⟨d,hd,v⟩ := u.basicProjection (by decide) up
  have e : Emb (rep W 3 M) launch := .drop W (.refl launch)
  obtain ⟨m,hm,w⟩ := v.pruneStrict (by decide) e (by simp [launch,rep,W,B,mass])
  have := t.unique w
  exact ⟨a,b,c,r,t,u,low,lt,by omega⟩

open Beta Beta.T Flat.Sources
local infixl:70 " ⬝ " => Beta.T.app

def source := lam (var 0 ⬝ (var 0 ⬝ lam (var 0 ⬝ (var 0 ⬝ var 1))) ⬝ H 2) ⬝ C 2
def F := lam (var 0 ⬝ (var 0 ⬝ C 2))

theorem duplicate {a b : Beta.T} (r : Red a b) : Red (F ⬝ a) (b ⬝ (b ⬝ C 2)) := by
  refine ((Red.right F r).trans (Red.beta _ _)).trans ?_
  simp [sub,Red.refl]

theorem opening : Red source (den 2 2 launch) := by
  unfold source
  refine (Red.beta _ _).trans ?_
  simp [sub]
  refine (iter_C_pow 2 2 F (H 2)).trans ?_
  exact duplicate (duplicate (duplicate (duplicate (Red.refl _))))

private theorem length {i j : Nat} (h : i < j) : bits (C (2^(2^i))) < bits (C (2^(2^j))) := by
  rw [numeral_bits,numeral_bits]
  have := Nat.pow_lt_pow_right (by decide : 1 < 2)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) h)
  omega

theorem ranking :
    ∃ p a b c d, HasAnswer Feedback.wiki82 p ∧ HasAnswer (mixed 1) a ∧
      HasAnswer source b ∧ HasAnswer power c ∧ HasAnswer ternary d ∧
      2^(2^bits (C p)) < bits (C a) ∧ bits (C a) < bits (C b) ∧
      bits (C b) < bits (C c) ∧ bits (C b) < bits (C d) := by
  obtain ⟨p,hp,lt⟩ := Feedback.bound82
  obtain ⟨i,j,k,r,t,u,low,ab,bc⟩ := placed
  obtain ⟨l,w⟩ := Two.observed 2 (atom 4)
  have kl : k < l := by
    obtain ⟨_,_,_,_,_,q,_,_,_,s,h1,h2,h3,h4⟩ :=
      Placement.chain (n:=2) (h:=3) (r:=2) (by decide) (by decide) (by decide) (by decide)
    have := u.unique s
    have := w.unique q
    omega
  obtain ⟨m,y⟩ := Two.observed 3 (atom 3)
  obtain ⟨_,le,z⟩ := smaller y (by decide : 0 < 2) (by decide)
  rw [← u.unique z] at le
  refine ⟨p,_,_,_,_,hp,readout (mixed1.trans (r.answer (by decide)).1),
    readout (opening.trans (t.answer (by decide)).1),
    readout (power_launch.trans (w.answer (by decide)).1), y.linear_answer (by decide),
    ?_,length ab,length (Nat.lt_trans bc kl),?_⟩
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_of_lt_of_le lt low))
    rw [numeral_bits (2^(2^i))]
    omega
  · refine Nat.lt_of_lt_of_le (length (Nat.lt_of_lt_of_le bc le)) ?_
    have a := Nat.pow_le_pow_left (by decide : 2 ≤ 3) m
    have b := Nat.le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (2^m))
      (Nat.pow_le_pow_right (by decide) a)
    rw [numeral_bits,numeral_bits]
    omega

theorem review82 :
    encode source =
      ("0100010110011000011001101100000000001010101011011110111101110110100000011100111010".toList.map
        (fun ch => ch == '1')) ∧ Closed source ∧ bits source = 82 ∧
    encode Feedback.wiki82 =
      ("0100010110000101010101100000000001010101101111011101101010101010100000011100111010".toList.map
        (fun ch => ch == '1')) ∧ Closed Feedback.wiki82 ∧ bits Feedback.wiki82 = 82 ∧
    ∃ p a b c d, HasAnswer Feedback.wiki82 p ∧ HasAnswer (mixed 1) a ∧
      HasAnswer source b ∧ HasAnswer power c ∧ HasAnswer ternary d ∧
      2^(2^bits (C p)) < bits (C a) ∧ bits (C a) < bits (C b) ∧
      bits (C b) < bits (C c) ∧ bits (C b) < bits (C d) := by
  refine ⟨by decide,?_,by decide,by decide,Feedback.review83vs82.2.2.2.2.1,by decide,ranking⟩
  simp [Closed,Scoped,source,C,iter,H,copies]

end Church.Shared
