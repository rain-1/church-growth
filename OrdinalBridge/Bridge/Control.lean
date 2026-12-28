import Bridge.Ordinals
import Bridge.Dominance
import Church.OrdRead

/-! An ordinal descent with controlled growth of its notation costs
bounds both its length and a double-exponential readout. The rank
assignment for the painted game is a separate argument in report 359. -/
namespace Bridge.Control
open Church Church.Buchholz Church.Buchholz.Term

private def oneOT : CountableOT :=
  ⟨Buchholz.one, .single .nil (below_nil _ _), Less.index (by decide)⟩

private def twoOT : CountableOT :=
  ⟨cons 0 nil Buchholz.one, .cons .nil (below_nil _ _) oneOT.property.1 (.inr rfl),
    Less.index (by decide)⟩

theorem exp_tower (i x : ℕ) (hx : 3 ≤ x) : 2^x ≤ (Readout.tower i).F x := by
  have above : twoOT.val < (Readout.tower i).val := Less.arg Less.nil
  apply le_trans _ (F_strict (a:=Readout.tower i) (d:=twoOT) above (by omega)
    (show 3 ≤ x from hx)).le
  rw [twoOT.F_successor oneOT rfl]
  have claim (k : ℕ) : 2^k ≤ CountableOT.iter oneOT.F k x := by
    induction k with
    | zero => rw [CountableOT.iter,pow_zero]; omega
    | succ k ih =>
      have ge := CountableOT.iter_ge (g:=oneOT.F) (fun u hu => (oneOT.F_bounds u hu).1)
        k x (by omega)
      have dbl := (oneOT.F_bounds (CountableOT.iter oneOT.F k x) (by omega)).2
        (by intro h; cases h)
      rw [Nat.pow_succ, CountableOT.iter]
      omega
  exact claim x

private theorem extend {i : ℕ} {a t : Term} (h : front i a t) : front i a (plusOne t) := by
  cases t with
  | nil =>
    change D 0 nil ≤ D i a
    cases i with
    | zero =>
      cases a with
      | nil => exact .inr rfl
      | cons => exact .inl (Less.arg Less.nil)
    | succ i => exact .inl (Less.index (by omega))
  | cons => exact h

private theorem next_ot {a : Term} (h : OT a) : OT (plusOne a) := by
  induction h with
  | nil => exact oneOT.property.1
  | cons ob ok _ f _ ih => exact .cons ob ok ih (extend f)

private theorem next_low {a : Term} (h : a < D 1 nil) : plusOne a < D 1 nil := by
  cases h with
  | nil => exact Less.index (by decide)
  | index h => exact Less.index h
  | arg h | rest h => cases h

def up (a : CountableOT) : CountableOT :=
  ⟨plusOne a.val,next_ot a.property.1,next_low a.property.2⟩

private theorem cost_up (a : Term) : cost (plusOne a) ≤ cost a + 1 := by
  induction a with
  | nil => exact le_rfl
  | cons i b t _ ih =>
    rw [plusOne,cost,cost]
    omega

private theorem above_cut {a b : Term} (h : a < b) : plusOne a ≤ b :=
  Church.Buchholz.flip (fun lt => contra h (plusOne_cut lt))

variable {a b : CountableOT} {n S x y z k : ℕ}

private theorem lower (hi : (Readout.tower 1).val ≤ a.val) (hx : 4 ≤ x) :
    2^x ≤ a.F x := by
  have small : cost (Readout.tower 1).val ≤ x := show 2 ≤ x by omega
  have l := exp_tower 1 x (by omega)
  rcases hi with h|h
  · exact l.trans (F_strict (a:=a) (d:=Readout.tower 1) h (by omega) small).le
  · have eq : Readout.tower 1 = a := Subtype.ext h
    rwa [← eq]

private theorem sq (hx : 4 ≤ x) : x*x ≤ 2^x := by
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ x h ih =>
    have := Nat.mul_le_mul_right x h
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    omega

private theorem jump (hi : (Readout.tower 1).val ≤ a.val) (hx : 4 ≤ x) :
    x*x ≤ a.F x := (sq hx).trans (lower hi hx)

def Fits (n S x : ℕ) : Prop := 256 ≤ x ∧ n ≤ x ∧ 2*S*S+4 ≤ x

private theorem scale {T : ℕ} (hi : (Readout.tower 1).val ≤ a.val)
    (h : Fits n S x) (g : T ≤ max (2*n) 21 * S) :
    Fits n T (a.F (a.F x)) := by
  obtain ⟨floor,nx,mass⟩ := h
  have adv := (a.F_bounds x (by omega)).1
  have adv' := (a.F_bounds (a.F x) (by omega)).1
  refine ⟨by omega,by omega,?_⟩
  have cost : 2*T*T+4 ≤ (x*x)*(x*x) := calc
    _ ≤ 2*(2*x*S)*(2*x*S) + 4 := by
      have l := g.trans (Nat.mul_le_mul_right S (show max (2*n) 21 ≤ 2*x by omega))
      exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ l) l) _
    _ = (x*x)*(4*(2*S*S)) + 4 := by
      rw [show 4 = 2*2 from rfl]
      ac_rfl
    _ ≤ (x*x)*(4*(2*S*S)+4) := by
      rw [Nat.mul_add]
      have pos : 1 ≤ x*x := Nat.mul_pos (by omega) (by omega)
      omega
    _ ≤ (x*x)*(x*x) := Nat.mul_le_mul_left _ (by
      have := Nat.mul_le_mul_right x floor
      omega)
  exact cost.trans ((Nat.mul_le_mul (jump hi (by omega)) (jump hi (by omega))).trans
    (jump hi (by omega)))

private theorem exp_pay (hi : (Readout.tower 1).val ≤ a.val)
    (hx : 4 ≤ x) (nx : n ≤ x) : n^x < a.F (a.F x) := calc
  n^x < (2^x)^x := Nat.pow_lt_pow_left (nx.trans_lt Nat.lt_two_pow_self) (by omega)
  _ = 2^(x*x) := (Nat.pow_mul ..).symm
  _ ≤ 2^(a.F x) := Nat.pow_le_pow_right (by decide) (jump hi hx)
  _ ≤ a.F (a.F x) := lower hi (by have := (a.F_bounds x (by omega)).1; omega)

private theorem inherit_bound (desc : b.val < a.val)
    (pay : cost b.val + 1 ≤ y) (hy : 2 ≤ y) : (up b).F y ≤ a.F y := by
  rcases above_cut desc with l | e
  · exact (F_strict (a:=a) (d:=up b) l hy ((cost_up _).trans pay)).le
  · have eq : up b = a := Subtype.ext e
    rw [eq]

/-- Every link is a strict ordinal decrease at the cost of a bounded
increase in the number of encoded nodes. k counts links. -/
inductive Chain (n : ℕ) : CountableOT → ℕ → ℕ → Prop
  | stop {a : CountableOT} {s : ℕ} (hi : (Readout.tower 1).val ≤ a.val)
      (costOK : cost a.val ≤ 2*s*s+2) : Chain n a s 0
  | more {a b : CountableOT} {s t k : ℕ} (hi : (Readout.tower 1).val ≤ a.val)
      (costOK : cost a.val ≤ 2*s*s+2) (desc : b.val < a.val)
      (grow : t ≤ max (2*n) 21 * s) (tail : Chain n b t k) : Chain n a s (k+1)

theorem Chain.cost_bound (h : Chain n a S k) : cost a.val ≤ 2*S*S+2 := by
  cases h <;> assumption

theorem Chain.above (h : Chain n a S k) : (Readout.tower 1).val ≤ a.val := by
  cases h <;> assumption

private theorem iter_mono (a : CountableOT) (hx : 2 ≤ x) :
    Monotone (fun k => CountableOT.iter a.F k x) := by
  apply monotone_nat_of_le_succ
  intro j
  have g := CountableOT.iter_ge (g:=a.F) (fun u hu => (a.F_bounds u hu).1) j x hx
  exact Nat.le_of_succ_le (a.F_bounds _ (by omega)).1

/-- Two iterations grow the control parameter. One more pays for the
entire remaining descent, even if the successor is a limit notation. -/
theorem Chain.duration (h : Chain n a S k) (p : Fits n S x) :
    x + k < CountableOT.iter a.F 3 x := by
  induction h generalizing x with
  | @stop a s hi c =>
    have := CountableOT.iter_ge (g:=a.F) (fun u hu => (a.F_bounds u hu).1) 3 x
      (by have := p.1; omega)
    omega
  | @more a b s t k hi c desc grow tail ih =>
    let y := a.F (a.F x)
    have fit : Fits n t y := scale hi p grow
    have low := fit.1
    have payment : cost b.val + 1 ≤ y := by
      have := tail.cost_bound
      have := fit.2.2
      omega
    have h1 := (a.F_bounds x (by have := p.1; omega)).1
    have h2 : a.F x + 1 ≤ y := (a.F_bounds _ (by have := p.1; omega)).1
    have up_eq := (up b).F_successor b rfl y
    have pay := inherit_bound desc payment (by omega)
    rw [up_eq] at pay
    have ge := iter_mono (x:=y) b (by omega) (show 3 ≤ y by omega)
    exact lt_of_le_of_lt (by omega : x + (k+1) ≤ y + k)
      ((ih fit).trans_le (ge.trans pay))

/-- Arbitrary final towers. Each extra exponentiation costs two calls. -/
theorem Chain.pay (hn : 1 ≤ n) (h : Chain n a S k) (p : Fits n S x)
    (m : ℕ) (mk : m ≤ k) (i : ℕ) :
    CountableOT.iter (fun z => n^z) i m < CountableOT.iter a.F (3 + 2*i) x := by
  have x0 := p.1
  have nx := p.2.1
  have go (j : ℕ) : CountableOT.iter (fun z => n^z) j m <
      CountableOT.iter a.F (3 + 2*j) x := by
    induction j with
    | zero =>
      have big := h.duration p
      exact lt_of_le_of_lt (by omega : m ≤ x + k) big
    | succ j ih =>
      have ge := CountableOT.iter_ge (g:=a.F) (fun u hu => (a.F_bounds u hu).1)
        (3 + 2*j) x (by omega)
      rw [show 3 + 2*(j+1) = 3 + 2*j + 2 by omega]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right hn ih.le)
        (exp_pay (n:=n) (x:=CountableOT.iter a.F (3 + 2*j) x) h.above (by omega) (by omega))
  exact go i

theorem Chain.towers (hn : 1 ≤ n) (h : Chain n a S k) (p : Fits n S x)
    (m : ℕ) (mk : m ≤ k) (i : ℕ) (fuel : 3 + 2*i ≤ x) :
    CountableOT.iter (fun z => n^z) i m < (up a).F x := by
  have x0 := p.1
  rw [(up a).F_successor a rfl]
  exact (h.pay hn p m mk i).trans_le (iter_mono (x:=x) a (by omega) fuel)

theorem Chain.readout (hn : 1 ≤ n) (h : Chain n a S k) (p : Fits n S x) (m : ℕ) (mk : m ≤ k) :
    n^(n^m) < (up a).F x :=
  h.towers hn p m mk 2 (by have := p.1; omega)

def K (n : ℕ) := 10*n*(n+1)+2

/-- Sufficient certificate for the 61-bit upper bound. The premise
includes the rank sequence, and is not inferred by this theorem. -/
theorem ceiling_towers {t : ℕ} (hn : 7 ≤ n) (ht : 1 ≤ t) (tn : t ≤ n) (h : Chain t a 11 k)
    (top : a.val < (Readout.tower (K n)).val) (m : ℕ) (mk : m ≤ k) :
    ∀ i, 3 + 2*i ≤ K n → CountableOT.iter (fun z => t^z) i m < CountableOT.endpoint (K n) := by
  intro i fuel
  have fit : Fits t 11 (K n) := by
    have := Nat.mul_le_mul_right (n+1) (show 70 ≤ 10*n by omega)
    unfold Fits K
    omega
  have pay : cost a.val + 1 ≤ K n := by
    have := h.cost_bound
    have := fit.1
    omega
  exact (h.towers ht fit m mk i fuel).trans_le (inherit_bound top pay (by have := fit.1; omega))

theorem ceiling_prefix {t : ℕ} (hn : 7 ≤ n) (ht : 1 ≤ t) (tn : t ≤ n) (h : Chain t a 11 k)
    (top : a.val < (Readout.tower (K n)).val) (m : ℕ) (mk : m ≤ k) :
    t^(t^m) < CountableOT.endpoint (K n) :=
  ceiling_towers hn ht tn h top m mk 2
    (by have := Nat.mul_le_mul_right (n+1) (show 70 ≤ 10*n by omega); unfold K; omega)

theorem ceiling61 (hn : 7 ≤ n) (h : Chain n a 11 k)
    (top : a.val < (Readout.tower (K n)).val) (m : ℕ) (mk : m ≤ k) :
    n^(n^m) < CountableOT.endpoint (K n) :=
  ceiling_prefix hn (by omega) le_rfl h top m mk

/-- Report 359b. Store decrement credits in physical chain lengths.
One extra call of the starting row funds the larger initial tree. -/
def L (n : ℕ) := 10*n+2

theorem linear_prefix {t v : ℕ} (hn : 7 ≤ n) (ht : 1 ≤ t) (tv : t ≤ v) (vn : v ≤ n)
    (h : Chain (2*v) a (5*v+1) k) (cheap : cost a.val + 1 ≤ L n)
    (top : a.val < (Readout.tower (L n)).val) (m : ℕ) (mk : m ≤ k) :
    t^(t^m) < CountableOT.endpoint (L n) ∧ t^(t^(t^m)) < CountableOT.endpoint (L n) := by
  let x := L n
  have large : 72 ≤ x := by unfold x L; omega
  have sx : 2*(5*v+1) ≤ x := by unfold x L; omega
  have jump1 : x*x ≤ a.F x := jump h.above (by omega)
  have size := Nat.mul_le_mul sx sx
  rw [show (2*(5*v+1))*(2*(5*v+1)) = 2*(2*(5*v+1)*(5*v+1)) by ac_rfl] at size
  have high : 256 ≤ x*x := Nat.mul_le_mul (by omega : 16 ≤ x) (by omega : 16 ≤ x)
  have fit : Fits (2*v) (5*v+1) (a.F x) := by
    have := (a.F_bounds x (by omega)).1
    unfold Fits
    omega
  have share : (up a).F x ≤ CountableOT.endpoint (L n) :=
    inherit_bound top cheap (by omega : 2 ≤ x)
  rw [(up a).F_successor a rfl] at share
  have eight : CountableOT.iter a.F 8 x ≤ CountableOT.endpoint (L n) :=
    (iter_mono (x:=x) a (by omega) (show 8 ≤ x by omega)).trans share
  have ten : CountableOT.iter a.F 10 x ≤ CountableOT.endpoint (L n) :=
    (iter_mono (x:=x) a (by omega) (show 10 ≤ x by omega)).trans share
  have mono {i j : ℕ} (ij : i ≤ j) : t^i ≤ (2*v)^j :=
    (Nat.pow_le_pow_left (by omega : t ≤ 2*v) i).trans (Nat.pow_le_pow_right (by omega) ij)
  have b := mono (mono (le_refl m))
  exact ⟨b.trans_lt ((h.pay (by omega) fit m mk 2).trans_le eight),
    (mono b).trans_lt ((h.pay (by omega) fit m mk 3).trans_le ten)⟩

/-- Numerical part of the 90-bit comparison. The rank assignment for
the three-copy run is a handwritten premise, not a result of this lemma. -/
theorem Chain.below87 (h : Chain 2 a 4 k)
    (top : a.val < (Readout.tower 11).val) (m : ℕ) (mk : m ≤ k) :
    2^(2^m) < CountableOT.iter (Readout.tower 11).F 3 4 := by
  let f := (Readout.tower 11).F
  have low : 16 ≤ f 4 := exp_tower 11 4 (by decide)
  have pay : 256 ≤ f (f 4) :=
    le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (le_trans (by decide : 8 ≤ 16) low)) (exp_tower 11 (f 4) (by omega))
  have fit : Fits 2 4 (f (f 4)) :=
    ⟨pay, le_trans (by decide) pay, le_trans (by decide) pay⟩
  have cheap : cost a.val + 1 ≤ f (f 4) :=
    le_trans (Nat.add_le_add_right h.cost_bound 1) (le_trans (by decide) pay)
  exact (h.readout (by decide) fit m mk).trans_le
    (inherit_bound top cheap (le_trans (by decide) pay))

end Bridge.Control
