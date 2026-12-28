import Church.Placement

/-! Report 377. Simulate a larger repetition base by placing a buffer
before every argument. Copying an ancestor restores its own buffers.
None of the projection lemmas assumes normalization of the whole system. -/
namespace Church.Trade
open T
local infixl:70 " ⊙ " => T.app
local notation "M" => T.atom 0
variable {n m c p q j k l h r : Nat} {a b y u v : T}

/-- q extra zeros on a numerical atom, p between the operand and its operator. -/
def code (p q : Nat) : T → T
  | atom 0 => rep M q M
  | atom (j+1) => atom (j+1)
  | app f x => code p q f ⊙ rep M p (code p q x)

def buf (p q : Nat) (x : T) := rep M p (code p q x)

/-- Keep one intact copy, with i zeros inside it and o outside it. -/
theorem split (a b : T) {i o : Nat} (fit : i+1+o ≤ r) :
    Basic n c (rep a r b) (rep M o (a ⊙ rep M i b)) := by
  refine .trans (.fewer a b fit) ?_
  rw [rep_add a b (i+1) o, rep]
  exact (Basic.seed a).repBoth (((Basic.seed a).repBoth (.refl b) i).right a) o

private theorem slot (j : Nat) (fit : p+q+1+p ≤ r) (a : T) :
    Basic n c (rep a r (atom j)) (rep M p (a ⊙ buf p q (atom j))) := by
  cases j with
  | zero =>
    unfold buf
    rw [code, ← rep_add]
    exact split _ _ (by omega)
  | succ j =>
    exact split _ _ (i:=p) (by omega)

/-- On each fresh link one block creates both the new argument padding
and an intact block for the following link. -/
theorem restore (price : p+q+1+p ≤ n^p) (y : T) (j c : Nat) :
    Basic n c (grow (buf p q y) j c) (code p q (grow y j c)) := by
  suffices aux : ∀ t, Basic n c (grow (buf p q y) j t) (buf p q (grow y j t)) by
    exact (aux c).trans (.fewer _ _ (Nat.zero_le p))
  intro t
  induction t with
  | zero => exact .refl _
  | succ t ih =>
    refine .trans (ih.left (atom j)) ?_
    exact (Basic.clock n c p _ _).trans (slot j price _)

private theorem more (step : Basic n c (code p q u) (code p q v)) (xs : List T) :
    Basic n c (code p q (plug u xs)) (code p q (plug v xs)) := by
  induction xs generalizing u v with
  | nil => exact step
  | cons x xs ih => exact ih (u:=u ⊙ x) (v:=v ⊙ x) (step.left _)

theorem positive (price : p+q+1+p ≤ n^p) (j : Nat) (a b y : T) :
    Basic n c (code p q (triple (atom (j+1)) a b y))
      (code p q (triple (grow y j c) a b y)) :=
  (Basic.pos j (buf p q a) (buf p q b) (buf p q y)).trans
    ((((restore price y j c).left _).left _).left _)

/-- Partition the repeated block into operators separated by padding. -/
private theorem groups (p q m : Nat) (a b : T) :
    Basic n c (rep (code p q a) ((p+1)*m) (code p q b)) (code p q (rep a m b)) := by
  induction m with
  | zero => rw [Nat.mul_zero]; exact .refl _
  | succ m ih =>
    rw [Nat.mul_succ, rep_add _ _ ((p+1)*m) (p+1), rep]
    exact ((Basic.seed _).repBoth ih p).right _

theorem zero (bill : (p+1)*m ≤ n^(p+n^q)) (a b : T) :
    Basic n c (code p q (M ⊙ a ⊙ b)) (code p q (rep a m b)) := by
  have act : Basic n c (code p q (M ⊙ a)) (rep M (p+n^q) (code p q a)) := by
    rw [rep_add M _ p]
    exact Basic.clock n c q M _
  refine .trans (act.left (buf p q b)) ?_
  refine .trans (.clock _ _ _ _ _) ?_
  refine .trans ((Basic.refl _).repBoth (b:=code p q a)
    (Basic.fewer M (code p q b) (Nat.zero_le p)) _) ?_
  exact (Basic.fewer _ _ bill).trans (groups _ _ _ _ _)

/-- A simulation of every terminating raw run, even under further
applications. Each original save contributes p + n^q new ones. -/
theorem simulate (price : p+q+1+p ≤ n^p) (bill : (p+1)*m ≤ n^(p+n^q))
    (run : Run m c a k) :
    Basic n c (code p q a) (rep M (q+(p+n^q)*k) M) := by
  induction run with
  | done =>
    rw [Nat.mul_zero, Nat.add_zero]
    exact .refl _
  | @save a k r ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, rep_add _ _ (q+(p+n^q)*k) (p+n^q)]
    have act : Basic n c (code p q (M ⊙ a)) (rep M (p+n^q) (code p q a)) := by
      rw [rep_add M _ p]
      exact Basic.clock n c q M _
    exact act.trans ((Basic.refl M).repBoth ih _)
  | zero a b xs r ih => exact (more (zero bill a b) xs).trans ih
  | pos j a b y xs r ih => exact (more (positive price j a b y) xs).trans ih

/-- Project any c ≥ 2 to its last two links for the opening move. -/
private theorem two_links (hc : 2 ≤ c) (j : Nat) :
    Basic n c (grow M j c) (M ⊙ atom j ⊙ atom j) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [Nat.add_comm]
  exact ((Basic.seed (grow M j d)).left _).left _

private theorem fan (hc : 2 ≤ c) (j : Nat) (a b : T) :
    Basic n c (triple (atom (j+1)) a b M) (rep a (budget n) b ⊙ M) := by
  refine .trans (.pos j a b M) ?_
  have reduce : Basic n c (grow M j c) (rep M n M) :=
    (two_links hc j).trans (.trans (.both (.both (.refl _) (.seed _)) (.seed _)) (.zero M M))
  exact ((((reduce.left a).trans (.clock _ _ _ _ _)).left b).trans (.clock _ _ _ _ _)).left M

theorem open_height (hn : 2 ≤ n) (hc : 2 ≤ c) (hh : 1 ≤ h) :
    Basic n c (start (h+1)) (rep (atom h) (budget n) M ⊙ M ⊙ M) := by
  cases h with
  | zero => omega
  | succ i =>
    let x := atom (i+1)
    refine .trans (.pos (i+1) M M M) ?_
    have trim : Basic n c (rep x n x) (x ⊙ x) :=
      .fewer x x (show 1 ≤ n by omega)
    have step := (two_links (n:=n) hc (i+1)).trans ((Basic.zero x x).trans trim)
    exact ((((step.left M).left M).trans (fan hc i x M)).left M)

/-- Convert a block of r copies on M to a full call on a padded M,
with r outer zeroes available to pay for the next argument. -/
private theorem fill (fit : p+q+1+r ≤ k) (a : T) :
    Basic n c (rep a k M) (rep M r (a ⊙ buf p q M)) := by
  unfold buf
  rw [code, ← rep_add]
  exact split _ _ (by omega)

theorem launch (hn : 2 ≤ n) (hc : 2 ≤ c) (hh : 1 ≤ h)
    (startCost : p+q+1+p ≤ budget n) (price : p+q+1+p ≤ n^p) :
    Basic n c (start (h+1)) (code p q (start h)) := by
  refine .trans (open_height hn hc hh) ?_
  refine .trans ((((fill startCost (atom h)).left M).trans (.clock _ _ _ _ _)).left M) ?_
  refine .trans (((fill price _).left M).trans (.clock _ _ _ _ _)) ?_
  cases h with
  | zero => omega
  | succ i =>
    exact fill (p:=p) (q:=q) (r:=0) (by omega) _

private theorem saves (n c k : Nat) : Run n c (rep M k M) k := by
  induction k with
  | zero => exact .done
  | succ k ih => exact .save ih

/-- Only two individual runs are needed. Neither the termination theorem
nor an ordinal analysis enters the simulation. -/
theorem counts (hn : 2 ≤ n) (hc : 2 ≤ c) (hh : 1 ≤ h)
    (startCost : p+q+1+p ≤ budget n) (price : p+q+1+p ≤ n^p)
    (bill : (p+1)*m ≤ n^(p+n^q))
    (big : Run n c (start (h+1)) l) (small : Run m c (start h) k) :
    q+(p+n^q)*k ≤ l := by
  have move := (launch hn hc hh startCost price).trans (simulate price bill small)
  obtain ⟨u,le,r⟩ := big.basicProjection (by omega) move
  rwa [r.unique (saves _ _ _)] at le

/-- The arithmetic comparison tracks both exponentiations in the answer. -/
theorem compare_indices (hn : 2 ≤ n) (hp : 0 < p) (hk : 0 < k)
    (range : m ≤ n^(n^q)) (le : q+(p+n^q)*k ≤ l) :
    m^(m^k) < n^(n^l) := by
  have pos := Nat.mul_pos hp hk
  rw [Nat.add_mul] at le
  have high : m^(m^k) ≤ (n^(n^q))^((n^(n^q))^k) :=
    Nat.le_trans (Nat.pow_le_pow_left range _)
      (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (Nat.pow_le_pow_left range k))
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add] at high
  exact Nat.lt_of_le_of_lt high
    (Nat.pow_lt_pow_right hn (Nat.pow_lt_pow_right hn (by omega)))

/-- The first block has size n^(n^n). Allocate n^n zeros per edge
and spend the remaining space on the representation of zero. -/
def free (n : Nat) := budget n - (n^n+1+n^n)
def capacity (n : Nat) := n^(n^(free n))

theorem enough (hn : 2 ≤ n) : n^n + free n + 1 + n^n ≤ budget n := by
  have four : 4 ≤ n^n :=
    Nat.le_trans (by decide : 4 ≤ 2^2)
      (Nat.le_trans (Nat.pow_le_pow_left hn 2) (Nat.pow_le_pow_right (by omega) hn))
  have small : ∀ t : Nat, 4 ≤ t → t+1+t ≤ 2^t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases e : t = 3
      · subst t; decide
      have := ih (by omega)
      rw [Nat.pow_succ]; omega
  have aux : n^n+1+n^n ≤ budget n :=
    Nat.le_trans (small _ four) (Nat.pow_le_pow_left hn _)
  unfold free
  omega

theorem trade (hn : 2 ≤ n) (hm : 2 ≤ m) (hc : 2 ≤ c) (hh : 1 ≤ h)
    (range : m ≤ capacity n) (big : Run n c (start (h+1)) l)
    (small : Run m c (start h) k) : m^(m^k) < n^(n^l) := by
  have bill : (n^n+1)*m ≤ n^(n^n+n^(free n)) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_left hn _)) range
  have mass := small.mass_le hm
  simp only [start,triple,Church.mass] at mass
  have hp : 0 < n^n := Nat.pow_pos (by omega)
  exact compare_indices hn hp (by omega) range
    (counts hn hc hh (enough hn) (enough hn) bill big small)

theorem binary : free 2 = 7 ∧ capacity 2 = 2^128 := by decide

/-- All two-copy heights have answers. The comparison is on the indices
of the literal normal forms from directed reductions. -/
theorem two (hn : 2 ≤ n) (hm : 2 ≤ m) (hh : 1 ≤ h) (range : m ≤ capacity n) :
    ∃ a b, Beta.HasAnswer (Beta.launch 2 (h+1) n) a ∧
      Beta.HasAnswer (Beta.launch 2 h m) b ∧ b < a := by
  obtain ⟨_,big⟩ := Two.observed n (atom (h+1))
  obtain ⟨_,small⟩ := Two.observed m (atom h)
  exact ⟨_,_,big.answer (by omega),small.answer (by omega),
    trade hn hm (by decide) hh range big small⟩

open Flat.Sources in
theorem twins :
    ∃ a b, Beta.HasAnswer power a ∧ Beta.HasAnswer square83 a ∧
      Beta.HasAnswer ternary b ∧ b < a := by
  obtain ⟨a,b,t,u,lt⟩ := two (n:=2) (m:=3) (h:=3)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨a,b,Beta.readout (power_launch.trans t.1),Beta.readout (square83_launch.trans t.1),
    Beta.readout ((Beta.linear_launch 2 3).trans u.1),lt⟩

theorem three (hn : 2 ≤ n) (hm : 2 ≤ m) (hh : 1 ≤ h) (range : m ≤ capacity n) :
    ∃ a b, Beta.HasAnswer (Beta.launch 3 (h+1) n) a ∧
      Beta.HasAnswer (Beta.launch 3 h m) b ∧ b < a := by
  obtain ⟨_,big⟩ := Three.observed (n:=n) (by omega) (atom (h+1))
  obtain ⟨_,small⟩ := Three.observed (n:=m) (by omega) (atom h)
  exact ⟨_,_,big.answer (by omega),small.answer (by omega),
    trade hn hm (by decide) hh range big small⟩

/-- Smaller buffers can leave r intact operators after the simulation. -/
theorem surplus {s t : Nat} (hn : 2 ≤ n) (hc : 2 ≤ c) (hh : 1 ≤ h)
    (first : p+q+1+s ≤ budget n) (second : p+q+1+t ≤ n^s) (last : p+q+1+r ≤ n^t) :
    Basic n c (start (h+1))
      (rep (atom h ⊙ M ⊙ M) r (code p q (start h))) := by
  refine .trans (open_height hn hc hh) ?_
  refine .trans ((((fill first (atom h)).left M).trans (.clock _ _ _ _ _)).left M) ?_
  refine .trans (((fill second _).left M).trans (.clock _ _ _ _ _)) ?_
  let f := atom h ⊙ buf p q M ⊙ buf p q M
  refine .trans (.fewer f M last) ?_
  rw [rep_add f M (p+q+1) r]
  have drop : Basic n c f (atom h ⊙ M ⊙ M) := .both (.both (.refl _) (.seed _)) (.seed _)
  apply drop.repBoth
  cases h with
  | zero => omega
  | succ i =>
    exact fill (p:=p) (q:=q) (r:=0) (by omega) _

variable {H : Nat}

theorem taller (hn : 2 ≤ n) (hm : 2 ≤ m) (hc : 2 ≤ c) (hh : 1 ≤ h)
    (lt : h < H) (range : m ≤ capacity n) (big : Run n c (start H) l)
    (small : Run m c (start h) k) : m^(m^k) < n^(n^l) := by
  have move : Basic n c (start H) (start (h+1)) :=
    (((Basic.lower lt).left M).left M).left M
  obtain ⟨_,le,u⟩ := big.basicProjection (by omega) move
  exact Nat.lt_of_lt_of_le (trade hn hm hc hh range u small)
    (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) le))

theorem larger (hm : 2 ≤ m) (lt : m < n)
    (big : Run n c (start h) l) (small : Run m c (start h) k) :
    m^(m^k) < n^(n^l) := by
  obtain ⟨_,le,u⟩ := Flat.smaller big (by omega : 0 < m) (Nat.le_of_lt lt)
  rw [← small.unique u] at le
  have high := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt lt) k)
    (Nat.pow_le_pow_right (by omega) le)
  exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left lt (Nat.ne_of_gt (Nat.pow_pos (n:=k) (by omega))))
    (Nat.pow_le_pow_right (by omega) high)

/-- One convenient common interval for lexicographic comparison, for
every positive height. At physical bases above 2 the interval is larger. -/
theorem lex (hn : 2 ≤ n) (hm : 2 ≤ m) (hc : 2 ≤ c) (hh : 1 ≤ h)
    (bound : m ≤ 2^128) (lt : h < H ∨ (h = H ∧ m < n))
    (big : Run n c (start H) l) (small : Run m c (start h) k) :
    m^(m^k) < n^(n^l) := by
  rcases lt with hi | ⟨rfl,lo⟩
  · obtain ⟨_,le,u⟩ := Flat.smaller big (by decide : 0 < 2) hn
    have top := taller (by decide) hm hc hh hi (by rw [binary.2]; exact bound) u small
    have mid := Nat.le_trans (Nat.pow_le_pow_left hn _) (Nat.pow_le_pow_right (by omega) le)
    exact Nat.lt_of_lt_of_le top
      (Nat.le_trans (Nat.pow_le_pow_left hn _) (Nat.pow_le_pow_right (by omega) mid))
  · exact larger hm lo big small

end Church.Trade
