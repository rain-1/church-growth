import Church.Trade
import Bridge.ForestBound

/-!
Report 455. Trade one copy for a higher clock or an extra iteration.
All size comparisons concern full β-normal forms, with no η rule.
-/

namespace Bridge.Leap
open Church Church.Beta
open Church.Buchholz (cost)
open Church.Readout (tower)

variable {t h k m n d : Nat}

/-- A fresh paint h+2 works for any launch at height h. The row above
that paint pays both for the descent and for the final two powers. -/
theorem ceiling (ht : 1 ≤ t) (r : Run t 3 (start h) m)
    {x : Nat} (large : 256 ≤ x) (fits : t ≤ x) :
    t^(t^m) < (tower (h+3)).F x := by
  cases t with
  | zero => omega
  | succ t =>
    let seed : TreeRank.Seed := ⟨t⟩
    let cut : TreeRank.Ceiling := ⟨h⟩
    have safe : TreeRank.Safe (start h) := by
      have off : TreeRank.Ceiling.offset = h := rfl
      simp [start, triple, TreeRank.Safe, off]
    obtain ⟨a,j,chain,top,mj⟩ := TreeRank.rank_general (sat_observe (Church.T.atom h))
      safe.painted r
    rw [TreeRank.mass_paint] at chain
    change Control.Chain (t+1) a 4 j at chain
    have fit : Control.Fits (t+1) 4 x := ⟨large, fits, by omega⟩
    have pay : cost a.val + 1 ≤ x := by have := chain.cost_bound; omega
    exact (chain.readout ht fit m mj).trans_le (Control.inherit_bound top pay (by omega))

private theorem fuel (hn : 2 ≤ n) : n < n^n :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hn _)

/-- Start the same row at the same request on both sides. The first call
funds the ceiling theorem and the second bounds the guest. The host can
make at least sixteen calls and still has an outer exponential. -/
theorem overtake (ht : 1 ≤ t) (hn : 2 ≤ n) (enough : 16 ≤ n^n)
    (base : t ≤ n^n) (width : h+6 ≤ n^n) (height : h+8 ≤ d)
    (r : Run n 2 (start d) k) (s : Run t 3 (start h) m) :
    256 ≤ n^(n^k) ∧ t^(t^m)+8 ≤ n^(n^k) ∧
      2 ^ bits (C (t^(t^m))) ≤ n^(n^k) := by
  let f := (tower (h+3)).F
  have large : 256 ≤ f (n^n) :=
    le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ n^n))
      (Control.exp_tower (h+3) (n^n) (by omega))
  have small : t ≤ f (n^n) :=
    base.trans ((Nat.le_succ _).trans ((tower (h+3)).F_bounds (n^n) (by omega)).1)
  have upper : t^(t^m) < f (f (n^n)) := ceiling ht s large small
  have b : h+6 ≤ budget n :=
    width.trans (Nat.pow_le_pow_right (by omega) (fuel hn).le)
  have path : Steps n 2 (start d) (observed n (h+3)) := by
    rw [show d = d-4+4 by omega]
    exact launch_two (l:=d-4) hn (by omega) b (by omega)
  have lower := (Church.Finite.lower hn (Or.inl rfl) (by omega) r path
    (by omega : 2 ≤ n^n) le_rfl).1
  let y := Readout.iter f (n^n) (n^n)
  have reach : y < n^(n^k) := lt_of_lt_of_le
    (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hn y)) lower
  have inc : f (n^n) < f (f (n^n)) := ((tower (h+3)).F_bounds _ (by omega)).1
  have dbl : ∀ i, 2 ≤ i → 2*i ≤ f i := Readout.tower_doubles _
  have g := dbl (f (f (n^n))) (by omega)
  have j := dbl (f (f (f (n^n)))) (by omega)
  have l := dbl (f (f (f (f (n^n))))) (by omega)
  have extra : 8 * f (f (n^n)) ≤ y := by
    refine le_trans ?_ (Readout.iter_increases (Readout.tower_doubles (h+3)).advances
      (by omega : 2 ≤ n^n) (by omega : 5 ≤ n^n))
    change _ ≤ f (f (f (f (f (n^n)))))
    omega
  refine ⟨by omega,by omega,?_⟩
  rw [numeral_bits]
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 5*(t^(t^m))+6 ≤ y)) ((Nat.pow_le_pow_left hn y).trans lower)

private theorem floor_run {c : Nat} (hn : 2 ≤ n) (r : Run n c (start d) k) :
    65536 ≤ n^(n^k) ∧ n < n^(n^k) := by
  obtain ⟨l,le,u⟩ := Church.Finite.project (P:=Church.T.atom d) hn r
    (Basic.seed _)
  have a : n^n ≤ k := ((observe_seed n c).unique u).le.trans le
  have four : 4 ≤ n^n := (Nat.pow_le_pow_left hn 2).trans (Nat.pow_le_pow_right (by omega) hn)
  have b : n^n ≤ n^k := Nat.pow_le_pow_right (by omega) ((fuel hn).le.trans a)
  have c4 : 16 ≤ n^k := (Nat.pow_le_pow_left hn 4).trans
    (Nat.pow_le_pow_right (by omega) (four.trans a))
  have c16 : 65536 ≤ n^(n^k) := (Nat.pow_le_pow_left hn 16).trans
    (Nat.pow_le_pow_right (by omega) (by omega : 16 ≤ n^k))
  exact ⟨c16, (fuel hn).trans_le (Nat.pow_le_pow_right (by omega) ((fuel hn).le.trans b))⟩

open Church.Beta.T
local infixl:70 " ⬝ " => Beta.T.app

/-- A numerical lead that is large enough to start the next comparison. -/
def Lead (p q : Nat) := 256 ≤ p ∧ q+8 ≤ p ∧ 2 ^ bits (C q) ≤ p

def Wins (a b : Beta.T) := ∃ p q, HasAnswer a p ∧ HasAnswer b q ∧ 2 ≤ q ∧ Lead p q

theorem Wins.normal {a b u v : Beta.T} (w : Wins a b)
    (r : Red a u) (s : Red b v) (hu : Normal u) (hv : Normal v) :
    2 ^ bits v < bits u ∧ bits v < bits u := by
  obtain ⟨p,q,hp,hq,_,_,_,e⟩ := w
  rw [r.normal_unique hp.1 hu hp.2.2.1, s.normal_unique hq.1 hv hq.2.2.1]
  have lt : 2 ^ bits (C q) < bits (C p) := e.trans_lt (by rw [numeral_bits]; omega)
  exact ⟨lt, Nat.lt_two_pow_self.trans lt⟩

private theorem Wins.pre {a b u v : Beta.T} (w : Wins a b)
    (r : Red u a) (s : Red v b) : Wins u v := by
  obtain ⟨p,q,hp,hq,gt,e⟩ := w
  exact ⟨p,q,readout (r.trans hp.1),readout (s.trans hq.1),gt,e⟩

/-- The diagonal steps re-establish their own hypotheses. -/
private theorem step (ht : 2 ≤ t) (hn : 256 ≤ n) (gap : t+8 ≤ n)
    (r : Run n 2 (start n) k) (s : Run t 3 (start t) m) :
    Lead (n^(n^k)) (t^(t^m)) := by
  have := fuel (by omega : 2 ≤ n)
  exact overtake (by omega) (by omega) (by omega) (by omega) (by omega) gap r s

def orbit (c j : Nat) := Beta.iter (linear c) j (C 2)

private theorem next {a : Beta.T} {c : Nat} (h : Red a (C n))
    (hn : 2 ≤ n) (r : Run n c (start n) k) :
    Red (linear c ⬝ a) (C (n^(n^k))) :=
  (Red.right _ h).trans ((linear_launch c n).trans (r.answer (by omega)).1)

private theorem first : ∃ p, Red (orbit 2 1) (C p) ∧ 65536 ≤ p := by
  obtain ⟨k,r⟩ := Two.observed 2 (Church.T.atom 2)
  exact ⟨_,next (.refl _) (by decide : 2 ≤ 2) r,(floor_run (by decide : 2 ≤ 2) r).1⟩

/-- One extra two-copy iteration suffices at every depth, including zero.
The result compares the complete, unshared Church outputs. -/
theorem feedback (i j : Nat) (lt : j < i) : Wins (orbit 2 i) (orbit 3 j) := by
  induction j generalizing i with
  | zero =>
    induction i with
    | zero => omega
    | succ i ih =>
      cases i with
      | zero =>
        obtain ⟨p,hp,b⟩ := first
        exact ⟨p,2,readout hp,readout (.refl _),by decide,by omega,by omega,b⟩
      | succ i =>
        obtain ⟨p,q,hp,hq,hq2,a,b,e⟩ := ih (by omega)
        obtain ⟨k,r⟩ := Two.observed p (Church.T.atom p)
        have g := (floor_run (by omega : 2 ≤ p) r).2
        exact ⟨_,q,readout (next hp.1 (by omega) r),hq,hq2,by omega,by omega,e.trans g.le⟩
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨p,q,hp,hq,hq2,a,b,e⟩ := ih i (by omega)
      obtain ⟨k,r⟩ := Two.observed p (Church.T.atom p)
      obtain ⟨m,s⟩ := Three.observed (n:=q) (by omega) (Church.T.atom q)
      exact ⟨_,_,readout (next hp.1 (by omega) r),readout (next hq.1 hq2 s),
        by have := (floor_run hq2 s).1; omega,step hq2 a b r s⟩

/-- The extra m costs four bits. Switching from H₃ to H₂ saves seven. -/
def loop (c j : Nat) :=
  lam (copies (var 0) j (var 0) ⬝ linear c ⬝ var 0) ⬝ C 2

def calls : Nat → Nat
  | 0 => 2
  | j+1 => 2 ^ calls j

private theorem ticks (j : Nat) :
    Red (copies (C 2) j (C 2)) (C (calls j)) := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    have pos : 0 < calls j := by cases j <;> simp [calls]
    rw [copies, calls]
    apply (ih.left _).trans
    generalize calls j = l at *
    cases l with
    | zero => omega
    | succ l => exact C_pow l 2

theorem unroll (c j : Nat) : Red (loop c j) (orbit c (calls j)) := by
  unfold loop
  refine (Red.beta _ _).trans ?_
  simp [sub, sub_scoped _ (linear_closed c)]
  exact (((ticks j).left _).left _).trans (C_iter _ _ _)

theorem loop_closed (c j : Nat) : Closed (loop c j) := by
  have v : Scoped 1 (var 0) := by exact Nat.zero_lt_succ _
  have p : Scoped 1 (linear c) :=
    copies_scoped 4 (show Scoped 2 (var 0 ⬝ H c) from
      ⟨Nat.zero_lt_succ _, H_scoped _ _⟩) (Nat.zero_lt_succ _)
  unfold Closed loop
  simp only [Scoped]
  exact ⟨⟨⟨copies_scoped _ v v,p⟩,v⟩,numeral_closed _⟩

theorem loop_size (c j : Nat) : bits (loop c j) = 28 + 4*j + bits (linear c) := by
  have aux : (encode (copies (var 0) j (var 0))).length = 2+4*j := by
    induction j with
    | zero => rfl
    | succ j ih => simp [copies,encode,ih]; omega
  have h : (encode (C 2)).length = 16 := rfl
  simp [bits,loop,encode,aux,h]
  omega

/-- An infinite list of exact three-bit savings. -/
theorem shorter (j : Nat) :
    Closed (loop 2 (j+1)) ∧ Closed (loop 3 j) ∧
    bits (loop 2 (j+1)) + 3 = bits (loop 3 j) ∧ Wins (loop 2 (j+1)) (loop 3 j) := by
  refine ⟨loop_closed _ _,loop_closed _ _,?_,?_⟩
  · rw [loop_size,loop_size,show bits (linear 2) = 61 by decide,
      show bits (linear 3) = 68 by decide]
    omega
  · exact (feedback (calls (j+1)) (calls j) Nat.lt_two_pow_self).pre (unroll _ _) (unroll _ _)

def cube (c : Nat) :=
  lam (copies (var 0 ⬝ var 0 ⬝ H c) 4 (var 0)) ⬝ C 3

theorem cube_closed (c : Nat) : Closed (cube c) := by
  unfold Closed cube
  simp only [Scoped]
  refine ⟨copies_scoped _ ?_ (Nat.zero_lt_succ _), numeral_closed _⟩
  exact ⟨⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩, H_scoped _ _⟩

theorem cube_launch (c : Nat) : Red (cube c) (launch c 27 3) := by
  unfold cube
  refine (Red.beta _ _).trans ?_
  simp [sub]
  refine (copies_left ((C_pow 2 3).left _) 4 _).trans ?_
  exact (((C_iter _ _ _).left _).left _).left _

theorem beats94 : Wins (cube 2) (candidate 3) := by
  obtain ⟨k,r⟩ := Two.observed 3 (Church.T.atom 27)
  obtain ⟨m,s⟩ := Three.observed (n:=2) (by decide) (Church.T.atom 16)
  have w := overtake (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) (by decide) (by decide)
    (by decide : 16+6 ≤ 3^3) (by decide : 16+8 ≤ 27) r s
  exact ⟨_,_,readout ((cube_launch 2).trans (r.answer (by decide)).1),
    candidate_readout (s.answer (by decide)).1,
    by have := (floor_run (by decide : 2 ≤ 2) s).1; omega,w⟩

theorem beats95 : Wins (loop 2 0) (cube 3) := by
  obtain ⟨p,hp,b⟩ := first
  obtain ⟨k,r⟩ := Two.observed p (Church.T.atom p)
  obtain ⟨m,s⟩ := Three.observed (n:=3) (by decide) (Church.T.atom 27)
  have := fuel (by omega : 2 ≤ p)
  have w := overtake (by decide : 1 ≤ 3) (by omega : 2 ≤ p) (by omega) (by omega)
    (by omega : 27+6 ≤ p^p) (by omega : 27+8 ≤ p) r s
  exact ⟨_,_,readout ((unroll 2 0).trans (next hp (by omega) r)),
    readout ((cube_launch 3).trans (s.answer (by decide)).1),
    by have := (floor_run (by decide : 2 ≤ 3) s).1; omega,w⟩

private theorem more {p : Nat} (j : Nat) (hp : 2 ≤ p) :
    ∃ q, Red (Beta.iter (linear 2) (j+1) (C p)) (C q) ∧ p < q := by
  induction j with
  | zero =>
    obtain ⟨k,r⟩ := Two.observed p (Church.T.atom p)
    exact ⟨_,next (.refl _) hp r,(floor_run hp r).2⟩
  | succ j ih =>
    obtain ⟨q,hq,pq⟩ := ih
    obtain ⟨k,r⟩ := Two.observed q (Church.T.atom q)
    exact ⟨_,next hq (by omega) r,pq.trans (floor_run (by omega : 2 ≤ q) r).2⟩

/-- All four improve on our previous 87-bit submission and each other.
The inequalities are between indices, hence also between output lengths. -/
theorem ladder :
    ∃ a b c d e, HasAnswer (candidate 2) a ∧ HasAnswer (cube 2) b ∧
      HasAnswer (loop 2 0) c ∧ HasAnswer (loop 2 1) d ∧ HasAnswer (loop 2 2) e ∧
      a < b ∧ b < c ∧ c < d ∧ d < e := by
  obtain ⟨l,u⟩ := Two.observed 2 (Church.T.atom 16)
  obtain ⟨k,r⟩ := Two.observed 3 (Church.T.atom 27)
  obtain ⟨p,hp,b⟩ := first
  obtain ⟨m,s⟩ := Two.observed p (Church.T.atom p)
  have ab := Trade.lex (H:=27) (h:=16) (by decide : 2 ≤ 3) (by decide : 2 ≤ 2)
    (by decide) (by decide) (by decide) (.inl (by decide)) r u
  have bc := Trade.lex (H:=p) (h:=27) (by omega : 2 ≤ p) (by decide : 2 ≤ 3)
    (by decide) (by decide) (by decide) (.inl (by omega)) s r
  have c := next hp (by omega) s
  have hc := (floor_run (by omega : 2 ≤ p) s).1
  obtain ⟨d,v,cd⟩ := more 1 (by omega : 2 ≤ p^(p^m))
  have hd : Red (orbit 2 4) (C d) := (iter_congr (linear 2) 2 c).trans v
  obtain ⟨e,w,de⟩ := more 11 (by omega : 2 ≤ d)
  have he : Red (orbit 2 16) (C e) := (iter_congr (linear 2) 12 hd).trans w
  exact ⟨_,_,_,_,_,u.candidate_answer,readout ((cube_launch 2).trans (r.answer (by decide)).1),
    readout ((unroll 2 0).trans c),readout ((unroll 2 1).trans hd),
    readout ((unroll 2 2).trans he),ab,bc,cd,de⟩

/-- The two strings, budgets and source closure, plus existence and an
exponential separation for arbitrary choices of full normal forms. -/
def Match (a b : Beta.T) (i j : Nat) (u v : String) : Prop :=
  encode a = u.toList.map (fun ch => ch == '1') ∧
  encode b = v.toList.map (fun ch => ch == '1') ∧
  Closed a ∧ Closed b ∧ bits a = i ∧ bits b = j ∧ Wins a b ∧
    ∀ x y, Red a x → Red b y → Normal x → Normal y →
      2 ^ bits y < bits x ∧ bits y < bits x

theorem review88vs94 : Match (cube 2) (candidate 3) 88 94
    "0100010101010101101000000000010101010110111101111011101101010101010000001110011100111010"
    "0100010101010101011010100000000001010101010110111101111011110111011010101010100000011100111010" :=
  ⟨by decide,by decide,cube_closed 2,candidate_closed 3,by decide,by decide,
    beats94,fun _ _ => beats94.normal⟩

theorem review89vs95 : Match (loop 2 0) (cube 3) 89 95
    "01000101100001010101011000000000010101010110111101111011101101010101010100000011100111010"
    "01000101010101011010000000000101010101011011110111101111011101101010101010000001110011100111010" :=
  ⟨by decide,by decide,loop_closed _ _,cube_closed _,by decide,by decide,
    beats95,fun _ _ => beats95.normal⟩

theorem review93vs96 : Match (loop 2 1) (loop 3 0) 93 96
    "010001010110100001010101011000000000010101010110111101111011101101010101010100000011100111010"
    "010001011000010101010110000000000101010101011011110111101111011101101010101010100000011100111010" :=
  ⟨by decide,by decide,loop_closed _ _,loop_closed _ _,by decide,by decide,
    (shorter 0).2.2.2,fun _ _ => (shorter 0).2.2.2.normal⟩

theorem review97vs100 : Match (loop 2 2) (loop 3 1) 97 100
    "0100010101011010100001010101011000000000010101010110111101111011101101010101010100000011100111010"
    "0100010101101000010101010110000000000101010101011011110111101111011101101010101010100000011100111010" :=
  ⟨by decide,by decide,loop_closed _ _,loop_closed _ _,by decide,by decide,
    (shorter 1).2.2.2,fun _ _ => (shorter 1).2.2.2.normal⟩

end Bridge.Leap
