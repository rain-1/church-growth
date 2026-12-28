import Church.Fan

/-! Numerical readout from a projection (reports 353–354).

The interfaces below expose precisely what is required of the concrete lambda
semantics and the ordinal compiler. These are hypotheses of the theorems.
No monotonicity of a row in its input, or of rows in their ordinal index,
is used. -/
namespace Church.Readout

open T

abbrev M : T := atom 0
abbrev observe (t : T) : T := triple t M M M

def iter (F : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => F (iter F k x)

/-- A score is the Church *index*, before conversion to BLC size. -/
structure Semantics (n c : Nat) (ν score : T → Nat) : Prop where
  seed : ν M = n^n
  index : ∀ t, score t = n ^ ν (app t M)
  sound : ∀ {t u}, Steps n c (observe t) (observe u) → score u ≤ score t
  clock : ∀ P, ν (app (rep M n P) M) = ν (rep P (n^n) M)

/-- P pays for the row F on *any* argument with enough available credit. -/
def Realizes (ν : T → Nat) (P : T) (F : Nat → Nat) : Prop :=
  ∀ V x, 2 ≤ x → x ≤ ν V → F x ≤ ν (app P V)

def Doubles (F : Nat → Nat) : Prop := ∀ x, 2 ≤ x → 2*x ≤ F x
def Advances (F : Nat → Nat) : Prop := ∀ x, 2 ≤ x → x ≤ F x
def bits (i : Nat) := 5*i + 6

variable {n c x k : Nat} {ν score : T → Nat} {F : Nat → Nat} {t P V : T}

theorem Doubles.advances (hd : Doubles F) : Advances F := by
  intro i hi
  have := hd i hi
  omega

theorem iter_ge (hf : Advances F) (hx : 2 ≤ x) (k : Nat) :
    x ≤ iter F k x := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (hf _ (Nat.le_trans hx ih))

/-- The achieved lower bound can itself be the request for the next call. -/
theorem Realizes.iterate (p : Realizes ν P F) (hf : Advances F)
    (hx : 2 ≤ x) (pay : x ≤ ν V) (k : Nat) :
    iter F k x ≤ ν (rep P k V) := by
  induction k with
  | zero => exact pay
  | succ k ih => exact p _ _ (Nat.le_trans hx (iter_ge hf hx k)) ih

/-- Only the map sending a credit to an actual output index is exponentiated. -/
theorem transfer (hn : 2 ≤ n) (s : Semantics n c ν score)
    (launch : Steps n c (observe t) (observe (rep M n P)))
    (hle : x ≤ ν (rep P (n^n) M)) :
    n ^ x ≤ score t := by
  apply Nat.le_trans _ (s.sound launch)
  rw [s.index, s.clock]
  exact Nat.pow_le_pow_right (by omega) hle

/-- The boxed numerical inequality of report 354. -/
theorem readout (hn : 2 ≤ n) (s : Semantics n c ν score)
    (launch : Steps n c (observe t) (observe (rep M n P)))
    (p : Realizes ν P F) (hf : Advances F)
    (hx : 2 ≤ x) (pay : x ≤ n^n) :
    n ^ iter F (n^n) x ≤ score t := by
  apply transfer hn s launch
  apply p.iterate hf hx
  rw [s.seed]
  exact pay

theorem iter_first (hf : Advances F) (hx : 2 ≤ x) (hk : 0 < k) :
    F x ≤ iter F k x := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have h := ih (Nat.zero_lt_succ _)
      exact Nat.le_trans h (hf _ (Nat.le_trans (Nat.le_trans hx (hf _ hx)) h))

theorem beats_row (hn : 2 ≤ n) (s : Semantics n c ν score)
    (launch : Steps n c (observe t) (observe (rep M n P)))
    (p : Realizes ν P F) (hf : Advances F)
    (hx : 2 ≤ x) (pay : x ≤ n^n) : F x < score t := by
  have h := iter_first hf hx (Nat.pow_pos (n := n) (a := n) (by omega))
  exact Nat.lt_of_le_of_lt h
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.le_trans (Nat.pow_le_pow_left hn _) (readout hn s launch p hf hx pay)))

theorem size_readout (hn : 2 ≤ n) (s : Semantics n c ν score)
    (launch : Steps n c (observe t) (observe (rep M n P)))
    (p : Realizes ν P F) (hf : Advances F)
    (hx : 2 ≤ x) (pay : x ≤ n^n) :
    5 * n ^ iter F (n^n) x + 6 ≤ bits (score t) :=
  Nat.add_le_add_right (Nat.mul_le_mul_left 5 (readout hn s launch p hf hx pay)) 6

/-- At height 16 the first two requests need only be 4 and 8. The third
request can then be *any* number from 2 through 16. -/
theorem closed (s : Semantics 2 c ν score)
    (launch : Steps 2 c (start 16) (observe (rep M 2 P)))
    (p : Realizes ν P F) (hd : Doubles F) :
    5 * 2 ^ iter F 4 4 + 6 ≤ bits (score (atom 16)) ∧
    ∀ i, 2 ≤ i → i ≤ 16 → F i < score (atom 16) := by
  constructor
  · exact size_readout (t := atom 16) (x := 4) (by decide : 2 ≤ 2) s launch p hd.advances
      (by decide) (by decide)
  intro i hi hi'
  have pay₄ : 4 ≤ ν M := by rw [s.seed]; decide
  have pay₈ : 8 ≤ ν (rep P 1 M) :=
    Nat.le_trans (hd 4 (by decide)) (p M 4 (by decide) pay₄)
  have pay₁₆ : 16 ≤ ν (rep P 2 M) :=
    Nat.le_trans (hd 8 (by decide)) (p (rep P 1 M) 8 (by decide) pay₈)
  have pay₃ : F i ≤ ν (rep P 3 M) :=
    p (rep P 2 M) i hi (Nat.le_trans hi' pay₁₆)
  have hfi := Nat.le_trans hi (hd.advances i hi)
  have pay₄' : F i ≤ ν (rep P 4 M) :=
    Nat.le_trans (hd.advances _ hfi) (p (rep P 3 M) _ hfi pay₃)
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (transfer (t := atom 16) (by decide : 2 ≤ 2) s launch pay₄')

theorem closed87 (s : Semantics 2 2 ν score)
    (launch : Steps 2 2 (start 16) (observe (rep M 2 P)))
    (p : Realizes ν P F) (hd : Doubles F) :
    5 * 2 ^ iter F 4 4 + 6 ≤ bits (score (atom 16)) ∧ F 11 < score (atom 16) :=
  ⟨(closed s launch p hd).1, (closed s launch p hd).2 11 (by decide) (by decide)⟩

theorem closed94 (s : Semantics 2 3 ν score)
    (launch : Steps 2 3 (start 16) (observe (rep M 2 P)))
    (p : Realizes ν P F) (hd : Doubles F) :
    5 * 2 ^ iter F 4 4 + 6 ≤ bits (score (atom 16)) ∧ F 12 < score (atom 16) :=
  ⟨(closed s launch p hd).1, (closed s launch p hd).2 12 (by decide) (by decide)⟩

/-! It is enough to realize one branch at a time.

`Branch` records the numerical recurrence and proof obligations for an
arbitrary notation system. The successor and limit obligations depend on
one local `Basic` certificate, for each request and each representation.
In particular they do not assume any lower bound for the code being proved.
A concrete instantiation still needs well-foundedness and those certificates.
-/

/-- Semantic facts used by the local-to-global induction.
`zero` is the extra-zero lemma, `iterate` the Church iteration identity. -/
structure LocalLaws (n c : Nat) (ν : T → Nat) : Prop where
  zero : ∀ v, ν v + 1 ≤ ν (app M v)
  sound : ∀ {p q}, Basic n c p q → ν q ≤ ν p
  iterate : ∀ q x v, ν (app (rep M x q) v) = ν (rep q (n^x) v)

/-- Exact inequality for every operator, even for an empty ordinal list. -/
theorem LocalLaws.extra (laws : LocalLaws n c ν) (P V : T) :
    ν V + 1 ≤ ν (app P V) :=
  Nat.le_trans (laws.zero V) (laws.sound ((Basic.seed P).left V))

theorem iter_grows (hf : ∀ i, 2 ≤ i → i+1 ≤ F i) (hx : 2 ≤ x) (k : Nat) :
    x+k ≤ iter F k x := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [iter]
    have := hf (iter F k x) (by omega)
    omega

theorem iter_increases (hf : Advances F) (hx : 2 ≤ x) {l : Nat} (hkl : k ≤ l) :
    iter F k x ≤ iter F l x := by
  induction l with
  | zero =>
    have : k = 0 := by omega
    rw [this]
    exact Nat.le_refl _
  | succ l ih =>
    by_cases h : k = l+1
    · rw [h]
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (hf _ (Nat.le_trans hx (iter_ge hf hx l)))

variable {A : Type} {R : A → A → Prop} {row : A → Nat → Nat}
  {code : A → T → Prop} {a : A}

/-- The local obligations of report 353, separated by branch type. -/
inductive Branch (n c : Nat) (ν : T → Nat) (R : A → A → Prop)
    (row : A → Nat → Nat) (code : A → T → Prop) (positive : A → Prop) (a : A) : Prop
  | zero (eqn : ∀ x, 2 ≤ x → row a x = x+1) (hz : ¬ positive a)
  | succ (b : A) (smaller : R b a)
      (eqn : ∀ x, 2 ≤ x → row a x = iter (row b) x x)
      (edit : ∀ P, code a P → ∀ V x, 2 ≤ x → x ≤ ν V →
        ∃ Q, code b Q ∧ Basic n c (app P V) (app (rep M x Q) V))
  | limit (b : Nat → A) (smaller : ∀ x, 2 ≤ x → R (b x) a)
      (pos : ∀ x, 2 ≤ x → positive (b x))
      (eqn : ∀ x, 2 ≤ x → row a x = row (b x) x)
      (edit : ∀ P, code a P → ∀ V x, 2 ≤ x → x ≤ ν V →
        ∃ Q, code (b x) Q ∧ Basic n c (app P V) (app Q V))

structure Conclusion (ν : T → Nat) (row : A → Nat → Nat)
    (code : A → T → Prop) (positive : A → Prop) (a : A) : Prop where
  grows : ∀ x, 2 ≤ x → x+1 ≤ row a x
  doubles : positive a → Doubles (row a)
  realizes : ∀ P, code a P → Realizes ν P (row a)

variable {positive : A → Prop}

/-- Well-founded induction on one-step edits. The branch proofs can use
different list widths and return a different code for every request. -/
theorem branches (hn : 2 ≤ n) (laws : LocalLaws n c ν)
    (wf : WellFounded R) (localEdits : ∀ a, Branch n c ν R row code positive a)
    (a : A) : Conclusion ν row code positive a := by
  induction a using wf.induction with
  | h a ih =>
    cases localEdits a with
    | zero eqn hz =>
      constructor
      · intro x hx
        rw [eqn x hx]
        exact Nat.le_refl _
      · intro h
        exact False.elim (hz h)
      · intro P _ V x hx pay
        rw [eqn x hx]
        exact Nat.le_trans (Nat.succ_le_succ pay) (laws.extra P V)
    | succ b smaller eqn edit =>
      have prev := ih b smaller
      have hf : Advances (row b) := fun x hx =>
        Nat.le_trans (Nat.le_succ x) (prev.grows x hx)
      have hd : Doubles (row a) := by
        intro x hx
        rw [eqn x hx, Nat.two_mul]
        exact iter_grows prev.grows hx x
      constructor
      · intro x hx
        have := hd _ hx
        omega
      · exact fun _ => hd
      · intro P hp V x hx pay
        obtain ⟨Q, hq, m⟩ := edit P hp V x hx pay
        have hs := laws.sound m
        rw [laws.iterate] at hs
        rw [eqn _ hx]
        have hcount : x ≤ n^x := Nat.le_trans
          (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hn x)
        exact Nat.le_trans (iter_increases hf hx hcount)
          (Nat.le_trans ((prev.realizes _ hq).iterate hf hx pay _) hs)
    | limit b smaller pos eqn edit =>
      constructor
      · intro x hx
        rw [eqn x hx]
        exact (ih _ (smaller x hx)).grows _ hx
      · intro _ x hx
        rw [eqn x hx]
        exact (ih _ (smaller x hx)).doubles (pos x hx) _ hx
      · intro P hp V x hx pay
        obtain ⟨Q, hq, m⟩ := edit P hp V x hx pay
        rw [eqn x hx]
        exact Nat.le_trans ((ih _ (smaller x hx)).realizes _ hq V x hx pay) (laws.sound m)

/-- End-to-end numerical implication. The remaining premises are explicit:
the lambda semantic laws, well-founded ordinal system, symbolic edits, and launch. -/
theorem from_branches (hn : 2 ≤ n) (s : Semantics n c ν score)
    (laws : LocalLaws n c ν)
    (wf : WellFounded R) (localEdits : ∀ a, Branch n c ν R row code positive a)
    (launch : Steps n c (observe t) (observe (rep M n P))) (hp : code a P)
    (hx : 2 ≤ x) (pay : x ≤ n^n) :
    n ^ iter (row a) (n^n) x ≤ score t ∧ row a x < score t := by
  have h := branches hn laws wf localEdits a
  have hf : Advances (row a) := fun y hy => Nat.le_trans (Nat.le_succ y) (h.grows _ hy)
  exact ⟨readout hn s launch (h.realizes _ hp) hf hx pay,
    beats_row hn s launch (h.realizes _ hp) hf hx pay⟩

end Church.Readout
