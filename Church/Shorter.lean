import Church.Melo

/-! Arithmetic comparison of the exact normal-form recurrences of the
wiki's 43-bit and 44-bit programs. The reductions are in report 461. -/
namespace Church.Beta.Shorter
open Melo
def f (x : Nat) := x^(2^x)
def B (n x : Nat) := n^(2^x)
def g (x : Nat) := x * times f x 2
def S (n : Nat) := times (B n) (5*n-1) n
def G (t : Nat) := times S (t/2) 2
def next (k : Nat) := times g (k-1) 16
def tree (k : Nat) := 22 * 2^k - 18
def nested (m : Nat) := (m+56)*2^(m-1) - 24

variable {x y n k t : Nat}

private theorem twice (x : Nat) : 2*x ≤ 2^x := by
  induction x with
  | zero => decide
  | succ x ih =>
    rw [Nat.pow_succ]
    cases x with
    | zero => decide
    | succ x => omega

private theorem high {a b : Nat} (ha : 2 ≤ a) (hb : 2*x ≤ b) : x*x ≤ a^b := by
  have h : x ≤ 2^x := Nat.le_of_lt Nat.lt_two_pow_self
  refine Nat.le_trans (Nat.mul_le_mul h h) ?_
  rw [← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_left ha _) (Nat.pow_le_pow_right (by omega) (by omega))

private theorem fbig (hx : 2 ≤ x) : 2^x ≤ f x :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by have := twice x; omega : x ≤ 2^x))
    (Nat.pow_le_pow_left hx _)

private theorem fa : Advances f := fun _ h => Nat.lt_of_lt_of_le Nat.lt_two_pow_self (fbig h)
private theorem ba (hn : 2 ≤ n) : Advances (B n) := by
  intro x hx
  exact Nat.lt_of_lt_of_le (incr hx) (high hn (twice x))

private theorem gb (hx : 2 ≤ x) : 16*x ≤ g x := by
  have a := more fa (by decide : 2 ≤ 2) (show 1 ≤ x by omega)
  change 16 + _ ≤ times f x 2 at a
  unfold g
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left x (show 16 ≤ times f x 2 by omega)

private theorem ga : Advances g := by
  intro x h
  have := gb h
  omega
private theorem bridge (hn : 2 ≤ n) (_hx : 2 ≤ x) (le : x ≤ y) :
    f x ≤ B n (B n y) := by
  have a : x ≤ 2^x := Nat.le_of_lt Nat.lt_two_pow_self
  have b : 2^y ≤ B n y := Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt Nat.lt_two_pow_self : y ≤ 2^y))
    (Nat.pow_le_pow_left hn _)
  have c := twice y
  have d : x*2^x ≤ 2^(B n y) := by
    refine Nat.le_trans (Nat.mul_le_mul_right (2^x) a) ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine Nat.le_trans (Nat.pow_le_pow_left a (2^x)) ?_
  rw [← Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left hn _) (Nat.pow_le_pow_right (by omega) d)

/-- One long block covers at least one, at most two short blocks. -/
theorem lower : Below g S := by
  intro x n hx hn
  have h : 2 ≤ n := by omega
  have step (i : Nat) : times f i 2 ≤ times (B n) (2*i) n := by
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [show 2*(i+1) = 2*i+1+1 by omega]
      exact bridge h (by have := pay fa (by decide : 2 ≤ 2) i; omega) ih
  have m := more (ba h) h (show 2*x+1 ≤ 5*n-1 by omega)
  have b := pay fa (by decide : 2 ≤ 2) x
  have l := step x
  let z := times (B n) (2*x) n
  have p : g x ≤ z*z := Nat.mul_le_mul (by unfold z; omega) l
  have q : z*z ≤ B n z := high h (twice z)
  exact Nat.le_trans (Nat.le_trans p q) (Nat.le_trans (Nat.le_add_right _ _) m)

private theorem sa : Advances S := fun x hx => Nat.lt_of_lt_of_le (ga x hx) (lower x x hx (Nat.le_refl x))

theorem upper : Below S (fun x => g (g x)) := by
  intro n x hn le
  have hx : 2 ≤ x := by omega
  have step (i : Nat) : times (B n) i n ≤ times f (x+i) 2 := by
    induction i with
    | zero => have := pay fa (by decide : 2 ≤ 2) x; rw [times,Nat.add_zero]; omega
    | succ i ih =>
      have := pay fa (by decide : 2 ≤ 2) (x+i)
      refine Nat.le_trans (Nat.pow_le_pow_left (by omega : n ≤ times f (x+i) 2) _) ?_
      exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) ih)
  have b := gb hx
  have a := more fa (by decide : 2 ≤ 2) (show x+(5*n-1) ≤ g x by omega)
  exact Nat.le_trans (step _) (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) a)
    (Nat.le_mul_of_pos_left _ (by omega)))

private theorem gmono : Below g g := by
  intro x y _ le
  have b := more fa (by decide : 2 ≤ 2) le
  exact Nat.mul_le_mul le (by omega : times f x 2 ≤ times f y 2)

private theorem sandwich (t : Nat) :
    times g (t/2) 2 ≤ G t ∧ G t ≤ times g t 16 := by
  refine ⟨cmp ga sa lower (Nat.le_refl _) (by decide) (Nat.le_refl _),?_⟩
  have step (i : Nat) : times S i 2 ≤ times g (2*i) 16 := by
    induction i with
    | zero => exact (by decide : 2 ≤ 16)
    | succ i ih =>
      rw [show 2*(i+1) = 2*i+1+1 by omega]
      exact upper _ _ (by have := pay sa (by decide : 2 ≤ 2) i; omega) ih
  have a := more ga (by decide : 2 ≤ 16) (show 2*(t/2) ≤ t by omega)
  exact Nat.le_trans (step _) (Nat.le_trans (Nat.le_add_right _ _) a)

private theorem bump (m : Nat) : times g m 16 ≤ times g (m+1) 2 := by
  induction m with
  | zero =>
    simp only [times]
    have h := gb (by decide : 2 ≤ 2)
    exact Nat.le_trans (by decide : 16 ≤ 16*2) h
  | succ m ih => exact gmono _ _ (by have := pay ga (by decide : 2 ≤ 16) m; omega) ih

theorem spare (hk : 2 ≤ k) (lo : 2*(k+1) ≤ t) (hi : t+2 ≤ next k) :
    g (next k) ≤ G t ∧ g (G t) ≤ next (next k) := by
  have ⟨a,b⟩ := sandwich t
  have c := pay ga (by decide : 2 ≤ 16) (k-1)
  change 16 + (k-1) ≤ next k at c
  constructor
  · have d : next k ≤ times g k 2 := by
      have l := bump (k-1)
      rw [Nat.sub_add_cancel (by omega)] at l
      exact l
    have e := gmono _ _ (show 2 ≤ next k by omega) d
    have m := more ga (by decide : 2 ≤ 2) (show k+1 ≤ t/2 by omega)
    exact Nat.le_trans e (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) m) a)
  · have p := pay ga (by decide : 2 ≤ 16) t
    have e := gmono _ _ (show 2 ≤ G t from Nat.le_trans (Nat.le_add_right _ _) (pay sa (by decide : 2 ≤ 2) (t/2))) b
    have m := more ga (by decide : 2 ≤ 16) (show t+1 ≤ next k-1 by omega)
    exact Nat.le_trans e (Nat.le_trans (Nat.le_add_right _ _) m)

theorem separate (hk : 2 ≤ k) (lo : 2*(k+1) ≤ t) (hi : t+2 ≤ next k) :
    16*next k ≤ G t ∧ 16*G t ≤ next (next k) := by
  have ⟨a,b⟩ := spare hk lo hi
  have c := pay sa (by decide : 2 ≤ 2) (t/2)
  change 2 + t/2 ≤ G t at c
  exact ⟨Nat.le_trans (gb (by omega)) a,Nat.le_trans (gb (by omega)) b⟩

private theorem huge (hx : 2 ≤ x) : 2^(2*x) ≤ g x := by
  have many (i : Nat) : 2+2*i ≤ times f i 2 := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      have h := twice (times f i 2)
      have a := fbig (show 2 ≤ times f i 2 by omega)
      rw [times]
      omega
  have h := many (x-1)
  have b := fbig (show 2 ≤ times f (x-1) 2 by omega)
  change _ ≤ times f (x-1+1) 2 at b
  rw [Nat.sub_add_cancel (by omega)] at b
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2*x ≤ times f (x-1) 2 by omega)) (Nat.le_trans b (Nat.le_mul_of_pos_left _ (by omega)))

def H (n : Nat) := times (fun x => 2^x) n 1

private theorem init (i n : Nat) (li : 3 ≤ i) (hi : i+2 ≤ n) (eq : n = 16) :
    2*(n+1) ≤ H (i+1) ∧ H (i+1)+2 ≤ next n := by
  have low (j : Nat) : 65536 ≤ H (j+4) := by
    induction j with
    | zero => decide
    | succ j ih =>
      exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)
  have y (j : Nat) : H (j+1) ≤ times f j 2 := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      have c := pay fa (by decide : 2 ≤ 2) j
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ih) (fbig (by omega))
  have z := more fa (by decide : 2 ≤ 2) (show i ≤ n by omega)
  have w : times f n 2 ≤ g n := Nat.le_mul_of_pos_left _ (by omega)
  have aux (m : Nat) (hm : 2 ≤ m) : g m ≤ times g (m-1) m := by
    have v := more ga hm (show 1 ≤ m-1 by omega)
    exact Nat.le_trans (Nat.le_add_right _ _) v
  have h := low (i-3)
  rw [show i-3+4 = i+1 by omega] at h
  refine ⟨by omega,?_⟩
  unfold next
  rw [← eq]
  have b := y i
  have c := aux n (by omega)
  omega

private theorem seed : 2*(16+1) ≤ H (7+1) ∧ H (7+1)+2 ≤ next 16 := by
  exact init 7 16 (by decide) (by decide) rfl

private theorem keep (hk : 2 ≤ k) (lo : 2*(k+1) ≤ t) (hi : t+2 ≤ next k) :
    2*(next k+1) ≤ G t ∧ G t+2 ≤ next (next k) := by
  have ⟨a,b⟩ := separate hk lo hi
  omega

private theorem score_order {m l : Nat} (hk : 16 ≤ k) (lo : 16*k ≤ m) (hi : 16*m ≤ l) :
    tree k + 2 < nested m ∧ nested m < tree l := by
  have e : 2^k ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have p := Nat.mul_le_mul (by omega : 56 ≤ m+56) e
  have q : k < 2^k := Nat.lt_two_pow_self
  have r : m+56 ≤ 2^m := by have := twice m; omega
  have s := Nat.mul_le_mul_right (2^(m-1)) r
  rw [← Nat.pow_add] at s
  have u : 2^(m+(m-1)) ≤ 2^l := Nat.pow_le_pow_right (by decide) (by omega)
  have v : l < 2^l := Nat.lt_two_pow_self
  unfold tree nested
  omega

/-- At every further round G stays strictly between adjacent left spines. -/
theorem interleave (a b : Nat) (low : 2*(a+1) ≤ b) (hi : b+2 ≤ next a) (start : 16 ≤ a) (i : Nat) :
    let k := times next i a
    let m := times G i b
    2*(k+1) ≤ m ∧ m+2 ≤ next k ∧ 16 ≤ k := by
  induction i with
  | zero => simp only [times]; exact ⟨low,hi,start⟩
  | succ i ih =>
    simp only [times]
    obtain ⟨a,b,c⟩ := ih
    have d := keep (by omega) a b
    exact ⟨d.1,d.2,by omega⟩

theorem gaps (a b : Nat) (low : 2*(a+1) ≤ b) (hi : b+2 ≤ next a) (start : 16 ≤ a) (i : Nat) :
    let k := times next (i+1) a
    let m := times G (i+1) b
    16*k ≤ m ∧ 16*m ≤ next k ∧ tree k + 2 < nested m ∧ nested m < tree (next k) := by
  simp only [times]
  obtain ⟨a,b,c⟩ := interleave a b low hi start i
  have ⟨p,q⟩ := separate (by omega) a b
  exact ⟨p,q,score_order (by omega) p q⟩

private theorem cases2 (a b : Nat) (low : 2*(a+1) ≤ b) (hi : b+2 ≤ next a) (start : 16 ≤ a) :
    tree (next (next a)) + 2 < nested (G (G b)) ∧ nested (G (G b)) < tree (next (next (next a))) := by
  simpa only [times] using (gaps a b low hi start 1).2.2

theorem review :
    let k4 := next (next 16)
    let m := G (G (H (7+1)))
    tree k4 + 2 < nested m ∧ nested m < tree (next k4) :=
  cases2 16 (H (7+1)) seed.1 seed.2 (Nat.le_refl _)

private theorem outrun {m l : Nat} (hk : 16 ≤ k) (lo : g k ≤ m) (hi : g m ≤ l) :
    2^(tree k + 2) < nested m ∧ 2^(nested m) < tree l := by
  have h := gb (by omega : 2 ≤ k)
  have a := huge (by omega : 2 ≤ k)
  have b := huge (by omega : 2 ≤ m)
  have c := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k+5 ≤ 2*k)
  rw [Nat.pow_add] at c
  have d : tree k + 2 ≤ m-1 := by unfold tree; omega
  have u := Nat.pow_le_pow_right (by decide : 0 < 2) d
  have v := Nat.mul_le_mul_right (2^(m-1)) (by omega : 56 ≤ m+56)
  have w : m-1 < 2^(m-1) := Nat.lt_two_pow_self
  have r : m+56 ≤ 2^m := by have := twice m; omega
  have s := Nat.mul_le_mul_right (2^(m-1)) r
  rw [← Nat.pow_add] at s
  have z := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+(m-1) ≤ 2*m by omega)
  have q : nested m ≤ l := by unfold nested; omega
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) q
  have p : l < 2^l := Nat.lt_two_pow_self
  exact ⟨by unfold nested; omega, by unfold tree; omega⟩

theorem jump (a b : Nat) (low : 2*(a+1) ≤ b) (hi : b+2 ≤ next a) (start : 16 ≤ a) (i : Nat) :
    let k := times next (i+1) a
    let m := times G (i+1) b
    2^(tree k + 2) < nested m ∧ 2^(nested m) < tree (next k) := by
  simp only [times]
  obtain ⟨a,b,c⟩ := interleave a b low hi start i
  have ⟨p,q⟩ := spare (by omega) a b
  exact outrun (by omega) p q

private theorem round2 (a b : Nat) (low : 2*(a+1) ≤ b) (hi : b+2 ≤ next a) (start : 16 ≤ a) :
    2^(tree (next (next a)) + 2) < nested (G (G b)) ∧ 2^(nested (G (G b))) < tree (next (next (next a))) := by
  simpa only [times] using jump a b low hi start 1

theorem exponential :
    let k4 := next (next 16)
    let m := G (G (H (7+1)))
    2^(tree k4 + 2) < nested m ∧ 2^(nested m) < tree (next k4) :=
  round2 16 (H (7+1)) seed.1 seed.2 (Nat.le_refl _)

end Church.Beta.Shorter
