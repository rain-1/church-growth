import Church.Flat
import Church.Records

/-! Moving a numeral iterator one place earlier strictly increases the
result, for a whole family of positive heights and multiplicities. -/
namespace Church.Placement
open T
local infixl:70 " ⊙ " => T.app
local notation "M" => T.atom 0

def first (h r : Nat) := rep (atom h) r M ⊙ M ⊙ M
def second (h r : Nat) := rep (atom h ⊙ M) r M ⊙ M
def third (h r : Nat) := rep (atom h ⊙ M ⊙ M) r M

variable {a b d : T} {n h r k j : Nat}

def Out (n : Nat) (a : T) := ∃ k, Run n 2 a k

theorem finish (n h r : Nat) :
    Out n (first h r) ∧ Out n (second h r) ∧ Out n (third h r) := by
  have sm (i) : Sat i M := Or.inl rfl
  have sx : Sat 3 (atom h) := sat_deep (by decide) _
  have s1 : Sat 2 (atom h ⊙ M) := ⟨sx, sm _⟩
  have s2 : Sat 1 (atom h ⊙ M ⊙ M) := ⟨s1, sm _⟩
  exact ⟨Two.total n (t := first h r) ⟨⟨sx.rep (sm 2) r, sm _⟩, sm _⟩,
    Two.total n (t := second h r) ⟨s1.rep (sm 1) r, sm _⟩,
    Two.total n (t := third h r) (s2.rep (sm 0) r)⟩

private theorem strict (hn : 2 ≤ n) (ra : Run n 2 a k) (rb : Run n 2 b j)
    (pr : Basic n 2 a d) (e : Emb d b) (gap : mass b < mass d) : j < k := by
  obtain ⟨l,le,t⟩ := ra.basicProjection (by omega) pr
  obtain ⟨m,lt,u⟩ := t.pruneStrict hn e gap
  rw [rb.unique u]
  omega

theorem higher (hn : 2 ≤ n) (hh : 0 < h) (hr : r < n^(n^n))
    (ra : Run n 2 (start (h+1)) k) (rb : Run n 2 (first h r) j) : j < k := by
  cases h with
  | zero => omega
  | succ i =>
    let x := atom (i+1)
    have pr : Basic n 2 (start (i+2)) (first (i+1) (r+1)) := by
      refine .trans (.pos (i+1) M M M) ?_
      refine .trans ((((Basic.zero x x).left M).left M).left M) ?_
      have trim : Basic n 2 (rep x n x) (x ⊙ x) :=
        .fewer x x (show 1 ≤ n by omega)
      exact (((trim.left M).left M).trans
        (fan_two (observe_seed n 2) i x M hr)).left M
    apply strict hn ra rb pr
    · exact .both (.both (.drop _ (.refl _)) (.refl _)) (.refl _)
    · simp [first, rep, mass]

theorem earlier1 (hn : 2 ≤ n) (hh : 0 < h) (lo : 2 ≤ r) (hi : r < n^(n^n))
    (ra : Run n 2 (first h r) k) (rb : Run n 2 (second h r) j) : j < k := by
  cases h with
  | zero => omega
  | succ i =>
    have pr : Basic n 2 (first (i+1) r) (second (i+1) (r+1)) :=
      (((Basic.fewer _ _ lo).left M).left M).trans
        (fan_two (observe_seed n 2) i (atom (i+1) ⊙ M) M hi)
    apply strict hn ra rb pr
    · exact .both (.drop _ (.refl _)) (.refl _)
    · simp [second, rep, mass]

theorem earlier2 (hn : 2 ≤ n) (hh : 0 < h) (lo : 2 ≤ r) (hi : r < n^(n^n))
    (ra : Run n 2 (second h r) k) (rb : Run n 2 (third h r) j) : j < k := by
  cases h with
  | zero => omega
  | succ i =>
    have pr : Basic n 2 (second (i+1) r) (third (i+1) (r+1)) := by
      refine .trans ((Basic.fewer _ _ lo).left M) ?_
      refine .trans (fan_two (observe_seed n 2) i M (atom (i+1) ⊙ M ⊙ M)
        (Nat.le_refl _)) ?_
      exact (Basic.clock _ _ _ _ _).trans (.fewer _ _ (by
        have := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=n^(n^n)))
          (Nat.pow_le_pow_left hn (n^(n^n)))
        omega))
    apply strict hn ra rb pr
    · exact .drop _ (.refl _)
    · simp [third, rep, mass]

theorem last (hn : 2 ≤ n) (lo : 2 ≤ r)
    (ra : Run n 2 (third h r) k) (rb : Run n 2 (start h) j) : j < k := by
  have pr : Basic n 2 (third h r) (third h 2) := .fewer _ _ lo
  apply strict hn ra rb pr
  · exact .drop _ (.refl _)
  · simp [third, start, triple, rep, mass]

/-- Every comparison concerns actual save counts in terminating runs.
The final numeral index n^(n^k) strictly preserves that order. -/
theorem chain (hn : 2 ≤ n) (hh : 0 < h) (lo : 2 ≤ r) (hi : r < n^(n^n)) :
    ∃ a b c d e, Run n 2 (start (h+1)) a ∧ Run n 2 (first h r) b ∧
      Run n 2 (second h r) c ∧ Run n 2 (third h r) d ∧ Run n 2 (start h) e ∧
      e < d ∧ d < c ∧ c < b ∧ b < a := by
  obtain ⟨a,A⟩ := Two.observed n (atom (h+1))
  obtain ⟨⟨b,B⟩,⟨c,C⟩,⟨d,D⟩⟩ := finish n h r
  obtain ⟨e,E⟩ := Two.observed n (atom h)
  exact ⟨a,b,c,d,e,A,B,C,D,E,last hn lo D E,earlier2 hn hh lo hi C D,
    earlier1 hn hh lo hi B C,higher hn hh hi A B⟩

end Church.Placement

namespace Church.Flat.Sources
open Church.Beta Church.Beta.T

def linear79 := app (linear 2) (C 2)

theorem mixed3 : Red (mixed 3) (den 2 2 (Placement.third 2 2)) := by
  unfold mixed
  refine (Red.beta _ _).trans ?_
  simp [sub]
  refine (copies_left (.right _ (((C_iter 2 (H 2) (C 2)).left _).left _)) 1 _).trans ?_
  exact C_iter _ _ _

theorem pair_bits : Closed (mixed 3) ∧ bits (mixed 3) = 83 ∧
    Closed linear79 ∧ bits linear79 = 79 :=
  ⟨mixed_closed _, by decide, And.intro (linear_closed _) (numeral_closed _), by decide⟩

private theorem index_strict {a b : Nat} (h : a < b) : 2^(2^a) < 2^(2^b) :=
  Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) h)

/-- The last three placements have descending indices. The two
height-four clocks tie, and the 79-bit source finishes last. -/
theorem order83 :
    ∃ a b c d e, HasAnswer power a ∧ HasAnswer square83 a ∧
      HasAnswer (mixed 1) b ∧ HasAnswer (mixed 2) c ∧ HasAnswer (mixed 3) d ∧
      HasAnswer linear79 e ∧ e < d ∧ d < c ∧ c < b ∧ b < a := by
  obtain ⟨m,_,_,_,j,r,_,_,_,s,lt,lt',lt'',lt'''⟩ :=
    Placement.chain (n:=2) (h:=3) (r:=2) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨i,b,c,d,e,t,u,v,w,z,l,l',l'',l'''⟩ :=
    Placement.chain (n:=2) (h:=2) (r:=2) (by decide) (by decide) (by decide) (by decide)
  have eq := s.unique t
  have cmp : b < m := by omega
  have top := (r.answer (by decide)).1
  exact ⟨_,_,_,_,_,readout (power_launch.trans top),readout (square83_launch.trans top),
    readout (mixed1.trans (u.answer (by decide)).1),
    readout (mixed2.trans (v.answer (by decide)).1),
    readout (mixed3.trans (w.answer (by decide)).1),z.linear_answer (by decide),
    index_strict l,index_strict l',index_strict l'',index_strict cmp⟩

theorem bb83 : Records.BBLower 83 (5 * 2^(2^lower) + 6) := by
  obtain ⟨_,cl,len,k,le,h⟩ := first83
  refine ⟨power,_,cl,len,h.1,h.2.1,h.2.2.1,?_⟩
  rw [h.2.2.2]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) le))) _

end Church.Flat.Sources
