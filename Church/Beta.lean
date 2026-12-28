import Std

/-!
Directed β-reductions for the Church programs of reports 349 and 354.

Indices in terms are zero-based. The bit encoder uses i+1 ones followed by
a zero for index i. Reductions include congruence under λ and never use η.
-/

namespace Church.Beta

inductive T where
  | var (i : Nat)
  | lam (body : T)
  | app (f x : T)
  deriving DecidableEq, Repr

open T
local infixl:70 " ⬝ " => T.app

def shift (k d : Nat) : T → T
  | var i => if i < d then var i else var (i+k)
  | lam t => lam (shift k (d+1) t)
  | f ⬝ a => shift k d f ⬝ shift k d a

def sub (x : T) (d : Nat) : T → T
  | var i => if i < d then var i else if i = d then shift d 0 x else var (i-1)
  | lam t => lam (sub x (d+1) t)
  | f ⬝ a => sub x d f ⬝ sub x d a

def Scoped (d : Nat) : T → Prop
  | var i => i < d
  | lam t => Scoped (d+1) t
  | f ⬝ a => Scoped d f ∧ Scoped d a

def Closed := Scoped 0

def Normal : T → Prop
  | var _ => True
  | lam t => Normal t
  | (lam _) ⬝ _ => False
  | f ⬝ a => Normal f ∧ Normal a

def encode : T → List Bool
  | var i => List.replicate (i+1) true ++ [false]
  | lam t => false :: false :: encode t
  | f ⬝ a => false :: true :: (encode f ++ encode a)

def bits (t : T) : Nat := (encode t).length

inductive Red : T → T → Prop where
  | refl (a : T) : Red a a
  | beta (t x : T) : Red (lam t ⬝ x) (sub x 0 t)
  | trans {a b c} : Red a b → Red b c → Red a c
  | left {a b} : Red a b → (c : T) → Red (a ⬝ c) (b ⬝ c)
  | right {a b} (c : T) : Red a b → Red (c ⬝ a) (c ⬝ b)
  | under {a b} : Red a b → Red (lam a) (lam b)

@[simp] theorem shift_zero (d : Nat) (t : T) : shift 0 d t = t := by
  induction t generalizing d <;> simp_all [shift]

@[simp] theorem sub_shift (a : T) (k d : Nat) (t : T) :
    sub a (d+k) (shift (k+1) d t) = shift k d t := by
  induction t generalizing d with
  | var i =>
    by_cases h : i < d
    · simp [shift, sub, h, show i < d+k by omega]
    · simp [shift, sub, h, show ¬ i+(k+1) < d+k by omega,
        show i+(k+1) ≠ d+k by omega]
  | lam t ih => simp [shift, sub, show d+k+1=d+1+k by omega, ih]
  | app f x ihf ihx => simp [shift, sub, ihf, ihx]

@[simp] theorem sub_shift_one (a t : T) : sub a 0 (shift 1 0 t) = t := by
  simpa using sub_shift a 0 0 t

/-- Right-nested iteration, in contrast to successive arguments below. -/
def iter (f : T) : Nat → T → T
  | 0, x => x
  | k+1, x => f ⬝ (iter f k x)

@[simp] theorem shift_iter (k d : Nat) (f : T) (n : Nat) (x : T) :
    shift k d (iter f n x) = iter (shift k d f) n (shift k d x) := by
  induction n <;> simp_all [iter, shift]

@[simp] theorem sub_iter (a : T) (d : Nat) (f : T) (n : Nat) (x : T) :
    sub a d (iter f n x) = iter (sub a d f) n (sub a d x) := by
  induction n <;> simp_all [iter, sub]

theorem iter_add (f : T) (k m : Nat) (x : T) :
    iter f (k+m) x = iter f k (iter f m x) := by
  induction k <;> simp_all [iter, Nat.succ_add]

theorem iter_congr (f : T) (k : Nat) {a b : T} (h : Red a b) :
    Red (iter f k a) (iter f k b) := by
  induction k with
  | zero => exact h
  | succ k ih => exact Red.right _ ih

theorem iter_mul {f g : T} {k : Nat} (H : ∀ a, Red (f ⬝ a) (iter g k a))
    (n : Nat) (a : T) : Red (iter f n a) (iter g (k*n) a) := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact Red.refl _
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (k*n) k, iter_add g]
    exact (H _).trans (iter_congr _ _ ih)

def C (n : Nat) := lam (lam (iter (var 1) n (var 0)))

@[simp] theorem shift_C (k d n : Nat) : shift k d (C n) = C n := by
  simp [C, shift, show 1 < d+1+1 by omega]

@[simp] theorem sub_C (a : T) (d n : Nat) : sub a d (C n) = C n := by
  simp [C, sub, show 1 < d+1+1 by omega]

theorem numeral_closed (n : Nat) : Closed (C n) := by
  simp only [C, Closed, Scoped]
  induction n <;> simp_all [Scoped, iter]

theorem numeral_normal (n : Nat) : Normal (C n) := by
  simp only [C, Normal]
  induction n <;> simp_all [Normal, iter]

theorem numeral_bits (n : Nat) : bits (C n) = 5*n+6 := by
  have aux : (encode (iter (var 1) n (var 0))).length = 5*n+2 := by
    induction n with
    | zero => rfl
    | succ k ih => simp [iter, encode, ih]; omega
  simp [bits, C, encode, aux, Nat.add_assoc]

theorem C_one_arg (n : Nat) (f : T) :
    Red (C n ⬝ f) (lam (iter (shift 1 0 f) n (var 0))) := by
  simpa [C, sub] using Red.beta (lam (iter (var 1) n (var 0))) f

theorem C_iter (n : Nat) (f x : T) :
    Red (C n ⬝ f ⬝ x) (iter f n x) := by
  refine ((C_one_arg n f).left x).trans ?_
  simpa [sub] using Red.beta (iter (shift 1 0 f) n (var 0)) x

/-- (C_n iterated m times around f) applied to a is f iterated n^m times. -/
theorem iter_C_pow (n m : Nat) (f a : T) :
    Red (iter (C n) m f ⬝ a) (iter f (n^m) a) := by
  induction m generalizing a with
  | zero => exact Red.refl _
  | succ m ih =>
    rw [Nat.pow_succ]
    exact (C_iter _ _ _).trans (iter_mul ih _ _)

theorem C_pow (m n : Nat) :
    Red (C (m+1) ⬝ C n) (C (n^(m+1))) := by
  have h := C_one_arg (m+1) (C n)
  rw [shift_C, iter] at h
  apply h.trans
  apply Red.under
  have h' := C_one_arg n (iter (C n) m (var 0))
  rw [shift_iter, shift_C, shift] at h'
  apply h'.trans
  rw [C, Nat.pow_succ]
  apply Red.under
  exact iter_mul (iter_C_pow n m (var 1)) n (var 0)

/-- Left-associated application to m copies of a common argument. -/
def copies (t : T) : Nat → T → T
  | 0, _ => t
  | m+1, x => copies t m x ⬝ x

@[simp] theorem sub_copies (a : T) (d : Nat) (t : T) (m : Nat) (x : T) :
    sub a d (copies t m x) = copies (sub a d t) m (sub a d x) := by
  induction m <;> simp_all [copies, sub]

theorem copies_left {t u : T} (r : Red t u) (m : Nat) (x : T) :
    Red (copies t m x) (copies u m x) := by
  induction m with
  | zero => exact r
  | succ k ih => exact ih.left _

/-- The extra copy count c is independent of the arity, fixed at three. -/
def H (c : Nat) := lam (lam (lam (lam
    (copies (var 0) c (var 3) ⬝ var 2 ⬝ var 1 ⬝ var 0))))

@[simp] theorem sub_H (a : T) (d c : Nat) : sub a d (H c) = H c := by
  simp [H, sub, show 3 < d+1+1+1+1 by omega, show 2 < d+1+1+1+1 by omega,
    show 1 < d+1+1+1+1 by omega]

/-- A raw hydra expansion. Even open arguments are allowed. -/
theorem H_action (c : Nat) (g a b y : T) :
    Red (H c ⬝ g ⬝ a ⬝ b ⬝ y) (copies y c g ⬝ a ⬝ b ⬝ y) := by
  unfold H
  refine ((((Red.beta _ _).left a).left b).left y).trans ?_
  simp only [sub, sub_copies]
  refine (((Red.beta _ _).left b).left y).trans ?_
  simp only [sub, sub_copies]
  refine ((Red.beta _ _).left y).trans ?_
  simp only [sub, sub_copies]
  refine (Red.beta _ _).trans ?_
  have step (x t : T) (d : Nat) : sub x d (shift (d+1) 0 t) = shift d 0 t := by
    simpa using sub_shift x d 0 t
  simp [sub, step, Red.refl]

def sat (x m : T) := x ⬝ m ⬝ m ⬝ m

def X (c h n : Nat) := iter (H c) h (C n)

def launch (c h n : Nat) := sat (X c h n) (C n)

theorem X_step (c h n : Nat) (a b y : T) :
    Red (X c (h+1) n ⬝ a ⬝ b ⬝ y) (copies y c (X c h n) ⬝ a ⬝ b ⬝ y) :=
  H_action _ _ _ _ _

theorem X_zero (c n : Nat) (a b y : T) :
    Red (X c 0 n ⬝ a ⬝ b ⬝ y) (iter a n b ⬝ y) :=
  (C_iter _ _ _).left _

theorem iter_readout (n k : Nat) (P : T) :
    Red (iter (C n) k P ⬝ C n) (iter P (n^k) (C n)) :=
  iter_C_pow _ _ _ _

/-- Clock m, used by the 61 and 68 bit programs. -/
def linear (c : Nat) := lam (copies (var 0 ⬝ H c) 4 (var 0))

def extra (t : T) : T := match t with
  | lam f => lam (f ⬝ var 0)
  | f => f

/-- Clock m² with one extra final argument, 69 bits at c = 2. -/
def square (c : Nat) := lam (copies (var 0 ⬝ (var 0 ⬝ H c)) 5 (var 0))

/-- The closed 87 and 94 bit programs with the clock (m m) m. -/
def candidate (c : Nat) :=
  lam (copies (var 0 ⬝ var 0 ⬝ var 0 ⬝ H c) 4 (var 0)) ⬝ C 2

theorem linear_launch (c n : Nat) : Red (linear c ⬝ C n) (launch c n n) := by
  unfold linear
  refine (Red.beta _ _).trans ?_
  simp [sub]
  exact (((C_iter _ _ _).left _).left _).left _

theorem extra_linear_launch (c n : Nat) :
    Red (extra (linear c) ⬝ C n) (launch c n n ⬝ C n) := by
  unfold linear extra
  refine (Red.beta _ _).trans ?_
  simp [sub]
  exact ((((C_iter _ _ _).left _).left _).left _).left _

theorem square_launch (c n : Nat) :
    Red (square c ⬝ C n) (launch c (n^2) n ⬝ C n) := by
  unfold square
  refine (Red.beta _ _).trans ?_
  simp [sub]
  exact ((((iter_C_pow n 2 (H c) (C n)).left _).left _).left _).left _

theorem clock_16 : Red (C 2 ⬝ C 2 ⬝ C 2) (C 16) :=
  ((C_pow 1 2).left _).trans (C_pow 3 2)

theorem candidate_launch (c : Nat) : Red (candidate c) (launch c 16 2) := by
  unfold candidate
  refine (Red.beta _ _).trans ?_
  simp [sub]
  refine (copies_left (clock_16.left _) 4 _).trans ?_
  exact (((C_iter _ _ _).left _).left _).left _

def ident := lam (var 0)

theorem zero_app (x : T) : Red (C 0 ⬝ x) ident := C_one_arg 0 x

theorem ident_app (x : T) : Red (ident ⬝ x) x := by
  simpa [sub, ident] using Red.beta (var 0) x

theorem zero_launch (c : Nat) : Red (launch c 0 0) ident :=
  (((zero_app (C 0)).left _).left _).trans (((ident_app (C 0)).left _).trans (zero_app _))

theorem linear_zero (c : Nat) : Red (linear c ⬝ C 0) ident :=
  (linear_launch c 0).trans (zero_launch _)

theorem extra_linear_zero (c : Nat) : Red (extra (linear c) ⬝ C 0) (C 0) :=
  (extra_linear_launch c 0).trans (((zero_launch c).left _).trans (ident_app _))

theorem square_zero (c : Nat) : Red (square c ⬝ C 0) (C 0) :=
  (square_launch c 0).trans (((zero_launch c).left _).trans (ident_app _))

/-- Three copies at label one can spend the entire numerical answer to Y. -/
theorem fan_three {n p : Nat} {y : T} (a b : T) (h : Red (sat y (C n)) (C p)) :
    Red (X 3 1 n ⬝ a ⬝ b ⬝ y) (iter a p b ⬝ y) :=
  (X_step 3 0 n a b y).trans
    ((((h.left _).left _).left _).trans ((C_iter p a b).left _))

/-- Restore k saved numerical applications, including the case k = 0. -/
theorem restore (n k t : Nat) :
    Red (iter (C (n+1)) k (C t)) (C (t^((n+1)^k))) := by
  induction k with
  | zero => simp [iter, Red.refl]
  | succ k ih =>
    rw [iter, Nat.pow_succ (n+1), Nat.pow_mul]
    exact (Red.right _ ih).trans (C_pow _ _)

/-- The last outer numeral can be used to read the next exponent. -/
theorem final_arg {v : T} {p n : Nat} (h : Red v (C (p+1))) :
    Red (v ⬝ C n) (C (n^(p+1))) :=
  (h.left _).trans (C_pow p n)

def HasAnswer (a : T) (n : Nat) : Prop :=
  Red a (C n) ∧ Closed (C n) ∧ Normal (C n) ∧ bits (C n) = 5*n+6

theorem readout {a : T} {n : Nat} (h : Red a (C n)) : HasAnswer a n :=
  ⟨h, numeral_closed n, numeral_normal n, numeral_bits n⟩

theorem candidate_readout {c p : Nat} (h : Red (launch c 16 2) (C p)) :
    HasAnswer (candidate c) p :=
  readout ((candidate_launch c).trans h)

/-- The exact numeral obtained from k saved applications in a saturated game. -/
theorem game_readout {a : T} {n k : Nat}
    (h : Red a (iter (C (n+1)) k (C (n+1)))) :
    HasAnswer a ((n+1)^((n+1)^k)) :=
  readout (h.trans (restore _ _ _))

theorem copies_scoped {t x : T} {d : Nat} (m : Nat) (ht : Scoped d t)
    (hx : Scoped d x) : Scoped d (copies t m x) := by
  induction m with
  | zero => exact ht
  | succ m ih => exact And.intro ih hx

theorem H_scoped (d c : Nat) : Scoped d (H c) := by
  simp only [H, Scoped]
  refine ⟨⟨⟨copies_scoped _ ?_ ?_, ?_⟩, ?_⟩, ?_⟩ <;> change _ < _ <;> omega

theorem linear_closed (c : Nat) : Closed (linear c) :=
  copies_scoped 4 (show Scoped 1 (var 0 ⬝ H c) from ⟨Nat.zero_lt_succ _, H_scoped _ _⟩)
    (Nat.zero_lt_succ _)

theorem extra_linear_closed (c : Nat) : Closed (extra (linear c)) :=
  And.intro (show Scoped 1 (copies (var 0 ⬝ H c) 4 (var 0)) from linear_closed c)
    (show Scoped 1 (var 0) from Nat.zero_lt_succ _)

theorem square_closed (c : Nat) : Closed (square c) :=
  copies_scoped 5 (show Scoped 1 (var 0 ⬝ (var 0 ⬝ H c)) from
    ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, H_scoped _ _⟩) (Nat.zero_lt_succ _)

theorem candidate_closed (c : Nat) : Closed (candidate c) := by
  unfold Closed candidate
  simp only [Scoped]
  refine ⟨copies_scoped _ ?_ (Nat.zero_lt_succ _), numeral_closed _⟩
  exact ⟨⟨⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩, Nat.zero_lt_succ _⟩, H_scoped _ _⟩

theorem source_sizes :
    bits (linear 2) = 61 ∧ bits (extra (linear 2)) = 65 ∧ bits (linear 3) = 68 ∧
    bits (square 2) = 69 ∧ bits (candidate 2) = 87 ∧ bits (candidate 3) = 94 := by
  decide

theorem candidate_literal :
    encode (candidate 2) =
      ("010001010101010101101010000000000101010101101111011110111011010101010100000011100111010".toList.map
      (fun ch => ch == '1')) := by
  decide

/-- The compiler in buchholz_blc.py takes C_n to C_(n+2) first. -/
def seedBody := lam (lam (var 1 ⬝ (var 1 ⬝ (var 2 ⬝ var 1 ⬝ var 0))))

theorem seed_reduction (n : Nat) : Red (sub (C n) 0 seedBody) (C (n+2)) := by
  simp [seedBody, sub]
  exact Red.under (Red.under (Red.right _ (Red.right _ (C_iter _ _ _))))

theorem sub_scoped {t : T} {d : Nat} (a : T) (ht : Scoped d t) : sub a d t = t := by
  induction t generalizing d with
  | var i => simp [sub, show i < d from ht]
  | lam t ih => simp [sub, ih (d := d+1) ht]
  | app f x ihf ihx =>
    simp only [Scoped] at ht
    simp [sub, ihf ht.1, ihx ht.2]

/-- Within the inner body the free variables are h (index 0), m (index 1). -/
def emitted (c : Nat) (body : T) :=
  lam (lam (lam (sat body (var 1)) ⬝ H c) ⬝ seedBody)

theorem emitted_closed {body : T} (c : Nat) (hc : Scoped 2 body) :
    Closed (emitted c body) := by
  simp only [Closed, emitted, seedBody, sat, Scoped, H_scoped]
  have h : ∀ t d, Scoped d t → Scoped (d+1) t := by
    intro t d ht
    induction t generalizing d with
    | var i => exact Nat.lt_succ_of_lt ht
    | lam t ih => exact ih _ ht
    | app f a ihf iha => exact And.intro (ihf d (And.left ht)) (iha d (And.right ht))
  simp [h _ _ hc]

theorem emitted_launch {body : T} (c n : Nat) (hc : Scoped 2 body) :
    Red (emitted c body ⬝ C n)
        (sat (sub (H c) 0 (sub (C (n+2)) 1 body)) (C (n+2))) := by
  unfold emitted
  refine (Red.beta _ _).trans ?_
  simp only [sat, sub, sub_H, sub_scoped _ hc]
  refine (Red.right _ (seed_reduction n)).trans ?_
  refine (Red.beta _ _).trans ?_
  simp only [sub, sub_H]
  refine (Red.beta _ _).trans ?_
  simp [sub, Red.refl]

end Church.Beta
