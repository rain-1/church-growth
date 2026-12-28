import Church.Placement

/-! Report 379. A strict numerical upper bound leaves room to split
a clock into two batches, even when it asks for an odd number of calls.
This proves an upper bound on the actual 82-bit program by β-reduction. -/

namespace Church.Feedback
open Flat
open Beta
local infixl:70 " ⬝ " => Beta.T.app

variable {x y m n i j r k t : Nat} {f : Fn} {B : Op}

/-- All estimates are on inputs at least four. -/
def Good (f : Fn) := ∀ x, 4 ≤ x → x < f x
def Strong (B : Op) := ∀ ⦃f⦄, Good f → ∀ ⦃x⦄, 4 ≤ x → D f x ≤ B f x

theorem good_succ : Good Nat.succ := fun _ _ => Nat.lt_succ_self _
theorem strong_D : Strong D := fun _ _ _ _ => Nat.le_refl _

private theorem gain (hf : Good f) (hx : 4 ≤ x) (k : Nat) :
    x + k ≤ Readout.iter f k x := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [Readout.iter]
    have := hf (Readout.iter f k x) (by omega)
    omega

private theorem iter_more (hf : Good f) (hx : 4 ≤ x) (h : i ≤ j) :
    Readout.iter f i x ≤ Readout.iter f j x := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have := gain hf hx j
    exact Nat.le_trans ih (Nat.le_of_lt (hf _ (by omega)))

theorem Strong.grows (h : Strong B) (hf : Good f) (hx : 4 ≤ x) :
    f x ≤ B f x :=
  Nat.le_trans (iter_more hf hx (show 1 ≤ x by omega)) (h hf hx)

theorem Strong.good (h : Strong B) (hf : Good f) : Good (B f) :=
  fun x hx => Nat.lt_of_lt_of_le (hf x hx) (h.grows hf hx)

theorem Strong.loop (h : Strong B) (hf : Good f) (i : Nat) : Good (times B i f) := by
  induction i with
  | zero => exact hf
  | succ _ ih => exact h.good ih

theorem Strong.more (h : Strong B) (hf : Good f) (hx : 4 ≤ x) (le : i ≤ j) :
    times B i f x ≤ times B j f x := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih => exact Nat.le_trans ih (h.grows (h.loop hf j) hx)

def Raises (F : Op → Op) :=
  ∀ ⦃B⦄, Strong B → ∀ ⦃f⦄, Good f → ∀ ⦃x⦄, 4 ≤ x → B f x ≤ F B f x

variable {F : Op → Op}

theorem Raises.strong (p : Raises F) (h : Strong B) : Strong (F B) :=
  fun _ hf _ hx => Nat.le_trans (h hf hx) (p h hf hx)

theorem Raises.loop (p : Raises F) (h : Strong B) (k : Nat) : Strong (times F k B) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact p.strong ih

theorem Raises.more (p : Raises F) (h : Strong B) (hf : Good f) (hx : 4 ≤ x) (le : i ≤ j) :
    times F i B f x ≤ times F j B f x := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih => exact Nat.le_trans ih (p (p.loop h j) hf hx)

theorem raises (j : Nat) : Raises (E j) := by
  induction j with
  | zero =>
    intro B h f hf x hx
    exact h.more hf hx (show 1 ≤ x by omega)
  | succ j ih =>
    intro B h f hf x hx
    exact ih.more h hf hx (show 0 ≤ x by omega)

theorem level (h : Strong B) (hf : Good f) (hx : 4 ≤ x) (le : i ≤ j) :
    E i B f x ≤ E j B f x := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih => exact Nat.le_trans ih ((raises j).more h hf hx (show 1 ≤ x by omega))

private theorem double (h : Strong B) (hf : Good f) (hx : 4 ≤ x) : x+x ≤ B f x :=
  Nat.le_trans (gain hf hx x) (h hf hx)

/-- Keep the factor x throughout the second loop. -/
private theorem multiply (h : Strong B) (hf : Good f) (hx : 4 ≤ x) :
    x*x ≤ B (B f) x := by
  suffices grow : ∀ k, x*2^k ≤ Readout.iter (B f) k x from
    Nat.le_trans (Nat.mul_le_mul_left x (Nat.le_of_lt Nat.lt_two_pow_self))
      (Nat.le_trans (grow x) (h (h.good hf) hx))
  intro k
  induction k with
  | zero => simp [Readout.iter]
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Readout.iter]
    have := gain (h.good hf) hx k
    have := double h hf (x:=Readout.iter (B f) k x) (by omega)
    omega

theorem large (h : Strong B) (hf : Good f) (hx : 4 ≤ x) :
    x^x ≤ E 0 B f x := by
  have grow (k : Nat) : x^k ≤ Readout.iter (B (B f)) k x := by
    induction k with
    | zero => rw [Nat.pow_zero, Readout.iter]; omega
    | succ k ih =>
      rw [Nat.pow_succ, Readout.iter]
      have := gain (h.good (h.good hf)) hx k
      exact Nat.le_trans (Nat.mul_le_mul ih (by omega : x ≤ Readout.iter (B (B f)) k x))
        (multiply h hf (by omega))
  exact Nat.le_trans (Nat.le_trans (grow x) (h (h.good (h.good hf)) hx))
    (h.more hf hx (show 3 ≤ x by omega))


variable {a b v w : Beta.T}

/-- A strict upper bound on a numeral index. -/
def Below (v : Beta.T) (x : Nat) : Prop :=
  ∃ m : Nat, 2 ≤ m ∧ m < x ∧ Red v (C m)

def Acts (t : Nat) (v : Beta.T) (f : Fn) :=
  ∀ ⦃x m : Nat⦄, t ≤ x → 2 ≤ m → m < x → Below (v ⬝ C m) (f x)

def Maps (t : Nat) (v : Beta.T) (B : Op) :=
  ∀ ⦃r w f⦄, t ≤ r → Good f → Acts r w f → Acts r (v ⬝ w) (B f)

def Lifts (t j : Nat) (v : Beta.T) :=
  ∀ ⦃r a B⦄, t ≤ r → Strong B → Maps r a B → Maps r (v ⬝ a) (E j (E j B))

theorem Below.mono (h : Below v x) (le : x ≤ y) : Below v y := by
  obtain ⟨m,hm,lt,e⟩ := h
  exact ⟨m,hm,Nat.lt_of_lt_of_le lt le,e⟩

theorem Below.back (h : Below v x) (e : Red w v) : Below w x := by
  obtain ⟨m,hm,lt,d⟩ := h
  exact ⟨m,hm,lt,e.trans d⟩

theorem Acts.tail (h : Acts t v f) (le : t ≤ r) : Acts r v f :=
  fun _ _ hr => h (Nat.le_trans le hr)

theorem Maps.tail (h : Maps t v B) (le : t ≤ r) : Maps r v B :=
  fun _ _ _ hr => h (Nat.le_trans le hr)

theorem Acts.apply (h : Acts t v f) (hx : t ≤ x) (p : Below w x) :
    Below (v ⬝ w) (f x) := by
  obtain ⟨m,hm,lt,e⟩ := p
  exact (h hx hm lt).back (.right v e)

theorem Acts.repeat (h : Acts t v f) (hf : Good f) (ht : 4 ≤ t)
    (hx : t ≤ x) (p : Below w x) (i : Nat) :
    Below (Beta.iter v i w) (Readout.iter f i x) := by
  induction i with
  | zero => exact p
  | succ i ih =>
    have := gain hf (Nat.le_trans ht hx) i
    exact h.apply (by omega) ih

theorem Maps.repeat (h : Maps t a B) (hB : Strong B) (hv : Acts t v f)
    (hf : Good f) (i : Nat) : Acts t (Beta.iter a i v) (times B i f) := by
  induction i with
  | zero => exact hv
  | succ i ih => exact h (Nat.le_refl _) (hB.loop hf i) ih

theorem seed (ht : 4 ≤ t) (lt : n < t) : Maps t (C n) D := by
  intro r v f hr hf hv x m hx hm hm'
  have smaller := hv.repeat hf (by omega) hx (w:=C m) ⟨m,hm,hm',.refl _⟩ n
  exact (smaller.mono (iter_more hf (by omega) (by omega : n ≤ x))).back (C_iter _ _ _)

/-- The first copy of E₀ buys a larger argument z. At that argument
the iteration budget covers the whole n^m clock of the guest. -/
theorem first (ht : 4 ≤ t) (lt : n < t) : Lifts t 0 (X 1 1 n) := by
  intro r a B hr hB ha q v f hq hf hv x m hx hm hm'
  have h4 : 4 ≤ x := by omega
  let g := E 0 B f
  let z := g x
  have huge : x^x ≤ z := large hB hf h4
  have hg : Good g := ((raises 0).strong hB).good hf
  have xz : x < z := hg _ h4
  have cost : n^m ≤ z := Nat.le_trans
    (Nat.le_trans (Nat.pow_le_pow_left (by omega : n ≤ x) m)
      (Nat.pow_le_pow_right (by omega : 0 < x) (by omega : m ≤ x))) huge
  have work := (ha.tail hq).repeat hB hv hf (n^m)
  have pay : times B (n^m) f z ≤ E 0 (E 0 B) f x := by
    refine Nat.le_trans (hB.more hf (by omega : 4 ≤ z) cost) ?_
    have twice : g (g x) ≤ E 0 B g x :=
      Nat.le_trans (iter_more hg h4 (show 2 ≤ x by omega)) (((raises 0).strong hB) hg h4)
    exact Nat.le_trans twice (((raises 0).strong hB).more hf h4 (show 2 ≤ x by omega))
  refine ((work (show q ≤ z by omega) hm (by omega)).mono pay).back ?_
  refine (X_step 1 0 n a v (C m)).trans ?_
  cases m with
  | zero => omega
  | succ k =>
    exact ((((C_pow k n).left a).left v).left _).trans ((C_iter _ _ _).left _)


theorem Lifts.repeat (l : Lifts t j v) (hr : t ≤ r)
    (hB : Strong B) (ha : Maps r a B) (i : Nat) :
    Maps r (Beta.iter v i a) (times (E j) (2*i) B) := by
  induction i with
  | zero => rw [Nat.mul_zero]; exact ha
  | succ i ih =>
    rw [Nat.mul_succ]
    exact l hr ((raises j).loop hB (2*i)) ih

/-- A batch bounded by half the current input costs one operation
at the next level. The bound also holds at every later input. -/
theorem Lifts.batch (l : Lifts t j v) (hr : t ≤ r) (ht : 4 ≤ t)
    (hB : Strong B) (ha : Maps r a B) (cost : 2*i ≤ r) :
    Maps r (Beta.iter v i a) (E (j+1) B) := by
  intro q w f hq hf hw y m hy hm lt
  have work := l.repeat hr hB ha i hq hf hw hy hm lt
  exact work.mono ((raises j).more hB hf (by omega) (by omega : 2*i ≤ y))

/-- The extra unit from m < x lets two half-budgets cover an odd m. -/
theorem next (ht : 4 ≤ t) (l : Lifts t j (X 1 (j+1) n)) :
    Lifts t (j+1) (X 1 (j+2) n) := by
  intro r a B hr hB ha q v f hq hf hv x m hx hm lt
  have inner := l.batch (r:=x) (by omega) ht hB (ha.tail (by omega))
    (show 2*(m/2) ≤ x by omega)
  have outer := l.batch (r:=x) (by omega) ht ((raises (j+1)).strong hB) inner
    (show 2*((m+1)/2) ≤ x by omega)
  have work := outer (Nat.le_refl _) hf (hv.tail hx) (Nat.le_refl _) hm lt
  refine work.back ((X_step 1 (j+1) n a v (C m)).trans ?_)
  rw [← Beta.iter_add, show (m+1)/2 + m/2 = m by omega]
  exact ((C_iter _ _ _).left v).left _

theorem lift_all (ht : 4 ≤ t) (lt : n < t) (j : Nat) :
    Lifts t j (X 1 (j+1) n) := by
  induction j with
  | zero => exact first ht lt
  | succ j ih => exact next ht ih

private theorem seed_function (ht : 4 ≤ t) (hn : 2 ≤ n) (lt : n < t) (j : Nat) :
    Acts t (C n) (E j (E j D) Nat.succ) := by
  intro x m hx hm hmx
  have h4 : 4 ≤ x := by omega
  have le : x^x ≤ E j (E j D) Nat.succ x :=
    Nat.le_trans (large strong_D good_succ h4)
      (Nat.le_trans (level strong_D good_succ h4 (Nat.zero_le j))
        (raises j ((raises j).strong strong_D) good_succ h4))
  have lo : 2 ≤ m^n := Nat.le_trans hm
    (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0 < m) (show 1 ≤ n by omega))
  have hi : m^n < x^x := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : m ≤ x) n)
    (Nat.pow_lt_pow_right (by omega) (by omega : n < x))
  refine ⟨m^n,lo,Nat.lt_of_lt_of_le hi le,?_⟩
  cases n with
  | zero => omega
  | succ i => exact C_pow i _

/-- The seed uses one further application of the same transformer. -/
private theorem fit (hx : 4 ≤ x) (hj : j+1 ≤ x) :
    let B := E j (E j D)
    B (B Nat.succ) x ≤ U x := by
  let B := E j (E j D)
  have p := raises j
  have hB : Strong B := p.strong (p.strong strong_D)
  have a : B (B Nat.succ) x ≤ E 0 B Nat.succ x :=
    hB.more good_succ hx (show 2 ≤ x by omega)
  have b : E j B Nat.succ x ≤ E (j+1) D Nat.succ x :=
    p.more strong_D good_succ hx (show 3 ≤ x by omega)
  exact Nat.le_trans a (Nat.le_trans (level hB good_succ hx (Nat.zero_le j))
    (Nat.le_trans b (level strong_D good_succ hx hj)))

theorem upper (hx : 4 ≤ x) (hn : 2 ≤ n) (lt : n < x) :
    Below (linear 1 ⬝ C n) (U x) := by
  cases n with
  | zero => omega
  | succ j =>
    have top := lift_all hx lt j (Nat.le_refl _) strong_D (seed hx lt)
    have arg := seed_function hx hn lt j
    have hg := ((raises j).strong ((raises j).strong strong_D)).good good_succ
    have work := top (Nat.le_refl _) hg arg (Nat.le_refl _) hn lt
    exact (work.mono (fit hx (by omega : j+1 ≤ x))).back (linear_launch 1 (j+1))


/-- Each upper bound is an input budget for the next application. -/
theorem feedback (hx : 4 ≤ x) (p : Below v x) (i : Nat) :
    Below (Beta.iter (linear 1) i v) (Readout.iter U i x) := by
  induction i with
  | zero => exact p
  | succ i ih =>
    obtain ⟨m,hm,lt,e⟩ := ih
    have le := Readout.iter_ge U_adv (by omega : 2 ≤ x) i
    exact (upper (by omega) hm lt).back (.right _ e)

theorem index (i : Nat) (hn : 2 ≤ n) (lt : n < 6) :
    Below (Beta.iter (linear 1) i (C n)) (Readout.iter U i 6) :=
  feedback (by decide) ⟨n,hn,lt,.refl _⟩ i

private theorem room (hx : 6 ≤ x) : 5*x+6 ≤ U x := by
  have grow := large strong_D good_succ (by omega : 4 ≤ x)
  have sq : 6*x ≤ x^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hx
  have pow := Nat.pow_le_pow_right (by omega : 0 < x) (by omega : 2 ≤ x) (n:=x)
  exact Nat.le_trans (by omega : 5*x+6 ≤ x^x)
    (Nat.le_trans grow (level strong_D good_succ (by omega) (Nat.zero_le x)))

theorem length (h : Below v x) (hx : 6 ≤ x) :
    ∃ b, HasAnswer v b ∧ bits (C b) < U x := by
  obtain ⟨b,_,lt,e⟩ := h
  refine ⟨b,readout e,?_⟩
  rw [numeral_bits]
  have := room hx
  omega

private theorem initialSegment (hi : i ≤ j) : Readout.iter U i 6 ≤ Readout.iter U j 6 := by
  induction hi with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have := Readout.iter_ge U_adv (by decide : 2 ≤ 6) j
    exact Nat.le_trans ih (U_adv _ (by omega))

def wiki82 := Beta.T.lam (Beta.T.var 0 ⬝ linear 1 ⬝ Beta.T.var 0) ⬝ C 2

theorem open82 : Red wiki82 (Beta.iter (linear 1) 2 (C 2)) := by
  unfold wiki82
  refine (Red.beta _ _).trans ?_
  simp [linear,sub]
  exact C_iter 2 (linear 1) (C 2)

private theorem bound (hi : i ≤ 16382) (hn : 2 ≤ n) (lt : n < 6) :
    ∃ b, HasAnswer (Beta.iter (linear 1) i (C n)) b ∧ bits (C b) < Flat.lower := by
  obtain ⟨b,h,hb⟩ := length (index i hn lt) (Readout.iter_ge U_adv (by decide : 2 ≤ 6) i)
  exact ⟨b,h,Nat.lt_of_lt_of_le hb (initialSegment (by omega : i+1 ≤ 16383))⟩

theorem bound82 : ∃ q, HasAnswer wiki82 q ∧ bits (C q) < Flat.lower := by
  obtain ⟨q,h,lt⟩ := bound (by decide : 2 ≤ 16382) (by decide : 2 ≤ 2) (by decide)
  exact ⟨q,readout (open82.trans h.1),lt⟩

open Flat.Sources

/-- This covers up to 16,382 successive calls to the 54-bit operator
on any of four seeds. The wiki term uses two calls on seed two. -/
theorem whole_family (hi : i ≤ 16382) (hn : 2 ≤ n) (lt : n < 6) :
    ∃ p q, HasAnswer power p ∧ HasAnswer (Beta.iter (linear 1) i (C n)) q ∧
      2^(2^(bits (C q))) < p := by
  obtain ⟨q,h,low⟩ := bound hi hn lt
  obtain ⟨_,_,_,k,hk,hp⟩ := first83
  exact ⟨_,q,hp,h,Nat.pow_lt_pow_right (by decide)
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_of_lt_of_le low hk))⟩

theorem gap83 :
    ∃ p q, HasAnswer power p ∧ HasAnswer wiki82 q ∧
      5 * 2^(2^Flat.lower) + 6 ≤ bits (C p) ∧
      2^(2^(bits (C q))) < bits (C p) ∧ bits (C q) < bits (C p) := by
  obtain ⟨q,hq,lt⟩ := bound82
  obtain ⟨_,_,_,k,hk,hp⟩ := first83
  refine ⟨_,q,hp,hq,?_,?_,?_⟩
  · rw [numeral_bits]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hk))) _
  · have step := Nat.pow_lt_pow_right (by decide : 1 < 2)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_of_lt_of_le lt hk))
    rw [hp.2.2.2]
    omega
  · have hi := Nat.lt_trans (Nat.lt_two_pow_self (n:=k)) Nat.lt_two_pow_self
    rw [hp.2.2.2]
    omega

/-- Both literals, budgets and completed full normal forms appear in the
same statement. The lower bound uses the recurrence of Church.Flat. -/
theorem review83vs82 :
    encode power =
      ("01000101010101011010000000000101010101101111011110111011010101010100000011100111010".toList.map
        (fun ch => ch == '1')) ∧
    encode wiki82 =
      ("0100010110000101010101100000000001010101101111011101101010101010100000011100111010".toList.map
        (fun ch => ch == '1')) ∧
    Closed power ∧ bits power = 83 ∧ Closed wiki82 ∧ bits wiki82 = 82 ∧
    ∃ p q, HasAnswer power p ∧ HasAnswer wiki82 q ∧
      5 * 2^(2^Flat.lower) + 6 ≤ bits (C p) ∧
      2^(2^(bits (C q))) < bits (C p) ∧ bits (C q) < bits (C p) := by
  refine ⟨first83.1,by decide,first83.2.1,first83.2.2.1,?_,by decide,gap83⟩
  unfold Closed wiki82
  refine ⟨⟨⟨Nat.zero_lt_succ _, ?_⟩,Nat.zero_lt_succ _⟩, numeral_closed _⟩
  simp [linear,copies,Scoped,H]

end Church.Feedback
