import Church.Trade

/-! Report 378. In the other direction, holding height two fixed,
the third copy strictly improves the index at every base n ≥ 2. -/
namespace Church.Third
open T

local infixl:70 " ⊙ " => T.app
local notation "M" => T.atom 0
local notation "S" => T.atom 1

/-- A common raw tree. The two-copy side reduces exactly and the
three-copy side can pay for the same number of saved applications. -/
def Num (n : Nat) (t : T) : Prop :=
  ∃ k : Nat, Beta.Red (den n 2 t) (Beta.C (n^(n^k))) ∧ Basic n 3 t (rep M k M)

def Endo (R : T → Prop) (t : T) : Prop := ∀ ⦃u⦄, R u → R (t ⊙ u)
def L1 (n : Nat) := Endo (Num n)
def L2 (n : Nat) := Endo (L1 n)
def L3 (n : Nat) := Endo (L2 n)
def L4 (n : Nat) := Endo (L3 n)

variable {n k : Nat} {t u a b y : T}

private theorem iterate {R : T → Prop} (f : Endo R t) (v : R u) (i : Nat) :
    R (rep t i u) := by
  induction i with
  | zero => exact v
  | succ i ih => exact f ih

private theorem back (r : Beta.Red (den n 2 t) (den n 2 u)) (p : Basic n 3 t u)
    (q : Num n u) : Num n t := by
  obtain ⟨k,e,v⟩ := q
  exact ⟨k,r.trans e,p.trans v⟩

private theorem m0 (n : Nat) : Num n M := by
  refine ⟨0,?_,.refl _⟩
  rw [Nat.pow_zero,Nat.pow_one]
  exact .refl _

private theorem m1 (hn : 2 ≤ n) : L1 n M := by
  intro u q
  obtain ⟨k,e,p⟩ := q
  refine ⟨k+1,?_,p.right M⟩
  rw [Nat.pow_succ n k, Nat.pow_mul]
  cases n with
  | zero => omega
  | succ j => exact (Beta.Red.right _ e).trans (Beta.C_pow j _)

private theorem m2 (n : Nat) : L2 n M := by
  intro a ha b hb
  exact back (den_step_zero n 2 a b []) (.zero a b) (iterate ha hb n)

private theorem power (hn : 2 ≤ n) (k : Nat) : k < n^k :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hn k)

private theorem probe (hn : 2 ≤ n) (q : Num n t) : Num n (t ⊙ M) := by
  obtain ⟨k,e,p⟩ := q
  refine ⟨n^k,?_,(p.left M).trans (.clock _ _ _ _ _)⟩
  have pos := Nat.pow_pos (by omega : 0 < n) (n:=n^k)
  generalize he : n^(n^k) = i at *
  cases i with
  | zero => omega
  | succ j => exact Beta.final_arg e

/-- Any numerical two-probe test can supply the exact two-copy fan.
Drop the surplus saved applications from the third probe. -/
private theorem fan (hn : 2 ≤ n) (q : Num n (y ⊙ M ⊙ M)) (a b : T) :
    ∃ i : Nat, Beta.Red (den n 2 (triple S a b y)) (den n 2 (rep a i b ⊙ y)) ∧
      Basic n 3 (triple S a b y) (rep a i b ⊙ y) := by
  obtain ⟨k,e,p⟩ := q
  refine ⟨n^(n^k),?_,?_⟩
  · have head := den_step_pos n 2 0 a b y []
    have use : Beta.Red (den n 2 (y ⊙ M ⊙ M ⊙ a ⊙ b ⊙ y))
        (den n 2 (rep a (n^(n^k)) b ⊙ y)) := by
      conv => rhs; rw [den,den_rep]
      exact (((e.left _).left _).left _).trans ((Beta.C_iter _ _ _).left _)
    exact head.trans use
  · have prep := ((p.left M).trans (.clock _ _ _ _ _)).trans
      (Basic.fewer M M (Nat.le_of_lt (power hn k)))
    exact .trans (.pos 0 a b y)
      (((((prep.left a).trans (.clock _ _ _ _ _)).left b).trans (.clock _ _ _ _ _)).left y)

private theorem s3 (hn : 2 ≤ n) : L3 n S := by
  intro a ha b hb y hy
  obtain ⟨i,e,p⟩ := fan hn (probe hn (probe hn hy)) a b
  exact back e p (iterate ha hb i hy)

private theorem s4 (hn : 2 ≤ n) : L4 n S := by
  intro a ha b hb y hy v hv
  obtain ⟨i,e,p⟩ := fan hn (probe hn (hy (m0 _))) a b
  exact back (u:=rep a i b ⊙ y ⊙ v) (e.left _) (p.left v) (iterate ha hb i hy hv)

/-- A family of common trees with no bound on the width. -/
theorem common (hn : 2 ≤ n) (i : Nat) :
    Num n (observe (rep S i S)) :=
  iterate (s4 hn) (s3 hn) i (m2 _) (m1 hn) (m0 _)

private theorem copies (hn : 2 ≤ n) :
    Basic n 3 (start 2) (observe (rep S (n+1) S)) := by
  cases n with
  | zero => omega
  | succ j =>
    let q := rep S j S
    have low : Basic (j+1) 3 q S := Basic.fewer S S (Nat.zero_le j)
    have fit : j+1+1 ≤ (j+1)^((j+1)^((j+1)^(j+1))) :=
      Nat.le_trans (power hn (j+1))
        (Nat.le_trans (Nat.le_of_lt (power hn _)) (Nat.le_of_lt (power hn _)))
    have spread := fan_three (observe_seed (j+1) 3) 0 q S fit
    exact .trans (.pos 1 M M M) (.trans (((((Basic.zero S S).left S).left M).left M).left M)
      (((spread.trans ((low.repBoth (.refl S) _).left M)).left M).left M))

theorem improves (hn : 2 ≤ n) :
    ∃ a b, Beta.HasAnswer (Beta.launch 2 2 n) a ∧
      Beta.HasAnswer (Beta.launch 3 2 n) b ∧ a < b := by
  obtain ⟨k,e,p⟩ := common hn n
  have startRed : Beta.Red (den n 2 (start 2)) (den n 2 (observe (rep S n S))) :=
    (den_step_pos n 2 1 M M M []).trans (den_step_zero n 2 S S [M,M,M])
  obtain ⟨j,big⟩ := Three.observed (n:=n) (by omega) (atom 2)
  obtain ⟨l,le,t⟩ := big.basicProjection (by omega) (copies hn)
  obtain ⟨m,lt,r⟩ := t.extra hn
  obtain ⟨u,lo,z⟩ := r.basicProjection (by omega) p
  have run (i : Nat) : Run n 3 (rep M i M) i := by
    induction i with
    | zero => exact .done
    | succ i ih => exact .save ih
  rw [z.unique (run _)] at lo
  refine ⟨_,_,Beta.readout (startRed.trans e),big.answer (by omega),?_⟩
  exact Nat.pow_lt_pow_right (by omega) (Nat.pow_lt_pow_right (by omega) (by omega))

end Church.Third
