import Church.Raw
import Church.Evaluation

/-! Ordered root-preserving tree embeddings under finite runs, report 342.
In `Emb a b`, tree a is the larger tree and b the smaller.
The theorem needs no saturation premise once a finite run on a is supplied. -/
namespace Church
open T

inductive Emb : T → T → Prop where
  | lower {i j : Nat} (h : i ≤ j) : Emb (atom j) (atom i)
  | both {f g x y : T} (hf : Emb f g) (hx : Emb x y) : Emb (app f x) (app g y)
  | drop {x y : T} (f : T) (hx : Emb x y) : Emb (app f x) y

variable {a b d f g x y : T} {n c k j i : Nat}

theorem Emb.refl (a : T) : Emb a a := by
  induction a with
  | atom => exact .lower (Nat.le_refl _)
  | app _ _ ihf ihx => exact .both ihf ihx

theorem Emb.trans (h₁ : Emb a b) (h₂ : Emb b d) : Emb a d := by
  induction h₁ generalizing d with
  | lower p =>
    cases h₂ with
    | lower q => exact .lower (Nat.le_trans q p)
  | drop f _ ih => exact .drop f (ih h₂)
  | both _ _ ihf ihx =>
    cases h₂ with
    | both u v => exact .both (ihf u) (ihx v)
    | drop _ v => exact .drop _ (ihx v)

theorem Emb.seed (t : T) : Emb t (atom 0) := by
  induction t with
  | atom j => exact .lower (Nat.zero_le _)
  | app f _ _ ih => exact .drop f ih

theorem Emb.observe (e : Emb a b) : Emb (Church.observe a) (Church.observe b) :=
  .both (.both (.both e (.refl _)) (.refl _)) (.refl _)

theorem Emb.rep (ef : Emb f g) (ex : Emb x y) (m : Nat) :
    Emb (Church.rep f m x) (Church.rep g m y) := by
  induction m with
  | zero => exact ex
  | succ m ih => exact .both ef ih

theorem Emb.dropRep (f : T) (m : Nat) (ex : Emb x y) :
    Emb (Church.rep f m x) y := by
  induction m with
  | zero => exact ex
  | succ m ih => exact .drop f ih

theorem Emb.grow (ex : Emb x y) (e : i ≤ j) (r : Nat) :
    Emb (Church.grow x j r) (Church.grow y i r) := by
  induction r with
  | zero => exact ex
  | succ r ih => exact .both ih (.lower e)

/-- Matching the outer application spine carries along all waiting arguments. -/
inductive Args : List T → List T → Prop where
  | nil : Args [] []
  | cons {x y : T} {xs ys : List T} (e : Emb x y) (es : Args xs ys) :
      Args (x :: xs) (y :: ys)

variable {xs ys : List T}

theorem Emb.plug (e : Emb a b) (es : Args xs ys) :
    Emb (Church.plug a xs) (Church.plug b ys) := by
  induction es generalizing a b with
  | nil => exact e
  | cons h _ ih => exact ih (.both e h)

/-- Either some outer application erases the entire focus, or it is exposed
with all arguments still present and independently pruned. -/
theorem split_spine (e : Emb (plug a xs) b) :
    (∀ t, Emb (plug t xs) b) ∨
    ∃ d ys, Emb a d ∧ Args xs ys ∧ b = plug d ys := by
  induction xs generalizing a with
  | nil => exact .inr ⟨b, [], e, .nil, rfl⟩
  | cons x xs ih =>
    rcases ih (a := app a x) e with skip | ⟨d, ys, ed, es, rfl⟩
    · exact .inl (fun t => skip (app t x))
    cases ed with
    | drop _ h => exact .inl (fun t => Emb.plug (a := app t x) (.drop t h) es)
    | @both _ u _ v h₁ h₂ =>
      exact .inr ⟨u, v :: ys, h₁, .cons h₂ es, rfl⟩

/-- If the zero is pruned, the new copies still contain the original residual
parent (hence n must be positive). Otherwise both sides can repeat. -/
theorem match_zero (hn : 0 < n)
    (e : Emb (app (app (atom 0) a) b) d) :
    Emb (rep a n b) d ∨ ∃ u v,
      d = app (app (atom 0) u) v ∧ Emb a u ∧ Emb b v := by
  cases e with
  | drop _ eb => exact .inl (.dropRep _ _ eb)
  | both inner eb =>
    cases inner with
    | drop _ ea =>
      cases n with
      | zero => contradiction
      | succ m => exact .inl (.both ea (.dropRep a m eb))
    | both ez ea =>
      cases ez with
      | @lower i _ hi =>
        have : i = 0 := by omega
        subst i
        exact .inr ⟨_, _, rfl, ea, eb⟩

/-- An erased positive leaf or a leaf lowered to zero need not move on the
small side. Even a chain of length zero still contains a seed. -/
theorem match_positive
    (e : Emb (triple (atom (j+1)) a b y) d) (c : Nat) :
    Emb (triple (grow y j c) a b y) d ∨ ∃ i u v w,
      d = triple (atom (i+1)) u v w ∧
      i ≤ j ∧ Emb a u ∧ Emb b v ∧ Emb y w := by
  cases e with
  | drop _ ey => exact .inl (.drop _ ey)
  | both pair ey =>
    cases pair with
    | drop _ eb => exact .inl (.both (.drop _ eb) ey)
    | both inner eb =>
      cases inner with
      | drop _ ea => exact .inl (.both (.both (.drop _ ea) eb) ey)
      | both leaf ea =>
        cases leaf with
        | @lower i _ hi =>
          cases i with
          | zero => exact .inl (.both (.both (.both (.seed _) ea) eb) ey)
          | succ i =>
            exact .inr ⟨i, _, _, _, rfl, Nat.le_of_succ_le_succ hi, ea, eb, ey⟩

/-- Monotonicity of finite runs under the complete ordered embedding.
Every original pending outer application on the small side can be paid by
one on the large side. The statement even covers one-copy and zero-copy rules. -/
theorem Run.prune (r : Run n c a k) (hn : 0 < n) (e : Emb a b) :
    ∃ l ≤ k, Run n c b l := by
  induction r generalizing b with
  | done =>
    cases e with
    | @lower i _ hi =>
      have : i = 0 := by omega
      subst i
      exact ⟨0, Nat.le_refl _, .done⟩
  | save r ih =>
    cases e with
    | drop _ ed =>
      obtain ⟨l, hl, small⟩ := ih ed
      exact ⟨l, by omega, small⟩
    | both ez ed =>
      cases ez with
      | @lower i _ hi =>
        have : i = 0 := by omega
        subst i
        obtain ⟨l, hl, small⟩ := ih ed
        exact ⟨l+1, Nat.succ_le_succ hl, .save small⟩
  | zero a x xs r ih =>
    rcases split_spine e with skip | ⟨d, ys, ed, es, rfl⟩
    · exact ih (skip _)
    rcases match_zero hn ed with kept | ⟨u, v, rfl, ea, ex⟩
    · exact ih (kept.plug es)
    obtain ⟨l, hl, small⟩ := ih ((ea.rep ex n).plug es)
    exact ⟨l, hl, .zero u v ys small⟩
  | pos j a x y xs r ih =>
    rcases split_spine e with skip | ⟨d, ys, ed, es, rfl⟩
    · exact ih (skip _)
    rcases match_positive ed c with kept | ⟨i, u, v, w, rfl, hi, ea, ex, ey⟩
    · exact ih (kept.plug es)
    obtain ⟨l, hl, small⟩ := ih ((Emb.both (.both (.both (ey.grow hi c) ea) ex) ey).plug es)
    exact ⟨l, hl, .pos i u v w ys small⟩

/-! Strict improvement for any actual deletion.

Count atoms rather than applications or lambda bits. At n ≥ 2 a zero move
adds (n−1) times the parent mass minus one. A positive move adds the mass of
the third argument plus c minus one. Both amounts are nonnegative, and if
both sides step the larger argument pays at least the smaller amount. Thus
a strict difference in mass cannot disappear before an outer application
is saved on only the larger side. -/

def mass : T → Nat
  | atom _ => 1
  | app op arg => mass op + mass arg

theorem mass_positive (a : T) : 0 < mass a := by
  induction a with
  | atom => exact Nat.zero_lt_one
  | app f t hf ht => simp only [mass]; omega

theorem Emb.mass_le (e : Emb a b) : mass b ≤ mass a := by
  induction e with
  | lower => exact Nat.le_refl _
  | both _ _ ih₁ ih₂ => exact Nat.add_le_add ih₁ ih₂
  | drop _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

private def spineMass : List T → Nat
  | [] => 0
  | x :: xs => mass x + spineMass xs

private theorem mass_plug (a : T) (xs : List T) :
    mass (plug a xs) = mass a + spineMass xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [plug, ih, mass, spineMass, Nat.add_assoc]

private theorem mass_rep (a : T) (n : Nat) (b : T) :
    mass (rep a n b) = n * mass a + mass b := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep, mass, ih, Nat.succ_mul]; omega

private theorem mass_grow (y : T) (j c : Nat) :
    mass (grow y j c) = mass y + c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [grow, mass, mass, ih, Nat.add_assoc]

private theorem zero_ge (a b : T) (xs : List T) (hn : 2 ≤ n) :
    mass (plug (app (app (atom 0) a) b) xs) ≤ mass (plug (rep a n b) xs) := by
  have hh := Nat.mul_le_mul_right (mass a) hn
  have hp := mass_positive a
  simp only [mass_plug, mass_rep, mass]
  omega

private theorem positive_ge (j : Nat) (a b y : T) (xs : List T) (c : Nat) :
    mass (plug (triple (atom (j+1)) a b y) xs) ≤ mass (plug (triple (grow y j c) a b y) xs) := by
  have hp := mass_positive y
  simp only [mass_plug, mass_grow, triple, mass]
  omega

private theorem zero_gap {u v : T}
    (hn : 2 ≤ n) (ea : Emb a u)
    (gap : mass (plug (app (app (atom 0) u) v) ys) <
      mass (plug (app (app (atom 0) a) b) xs)) :
    mass (plug (rep u n v) ys) < mass (plug (rep a n b) xs) := by
  cases n with
  | zero => omega
  | succ m =>
    have hh := Nat.mul_le_mul_left m ea.mass_le
    simp only [mass_plug, mass_rep, mass, Nat.succ_mul] at gap ⊢
    omega

private theorem positive_gap {u v w : T}
    (ey : Emb y w) (c : Nat)
    (gap : mass (plug (triple (atom (i+1)) u v w) ys) <
      mass (plug (triple (atom (j+1)) a b y) xs)) :
    mass (plug (triple (grow w i c) u v w) ys) <
    mass (plug (triple (grow y j c) a b y) xs) := by
  have hh := ey.mass_le
  simp only [mass_plug, mass_grow, triple, mass] at gap ⊢
  omega

/-- Deleting any operator subtree makes the readout strictly smaller.
This strengthens the extra-zero lemma, including unsaturated trees with a
known finite run. Pure label lowerings alone need not decrease mass. -/
theorem Run.pruneStrict (r : Run n c a k) (hn : 2 ≤ n) (e : Emb a b)
    (gap : mass b < mass a) : ∃ l < k, Run n c b l := by
  induction r generalizing b with
  | done =>
    have := mass_positive b
    simp only [mass] at gap
    omega
  | save r ih =>
    cases e with
    | drop _ ed =>
      obtain ⟨l, hl, small⟩ := r.prune (by omega) ed
      exact ⟨l, by omega, small⟩
    | both ez ed =>
      cases ez with
      | @lower i _ hi =>
        have : i = 0 := by omega
        subst i
        simp only [mass] at gap
        obtain ⟨l, hl, small⟩ := ih ed (by omega)
        exact ⟨l+1, Nat.succ_lt_succ hl, .save small⟩
  | zero a x xs r ih =>
    have gap' := Nat.lt_of_lt_of_le gap (zero_ge a x xs hn)
    rcases split_spine e with skip | ⟨d, ys, ed, es, rfl⟩
    · exact ih (skip _) gap'
    rcases match_zero (by omega : 0 < n) ed with kept | ⟨u, v, rfl, ea, ex⟩
    · exact ih (kept.plug es) gap'
    obtain ⟨l, hl, small⟩ := ih ((ea.rep ex n).plug es) (zero_gap hn ea gap)
    exact ⟨l, hl, .zero u v ys small⟩
  | pos j a x y xs r ih =>
    have gap' := Nat.lt_of_lt_of_le gap (positive_ge j a x y xs c)
    rcases split_spine e with skip | ⟨d, ys, ed, es, rfl⟩
    · exact ih (skip _) gap'
    rcases match_positive ed c with kept | ⟨i, u, v, w, rfl, hi, ea, ex, ey⟩
    · exact ih (kept.plug es) gap'
    obtain ⟨l, hl, small⟩ := ih ((Emb.both (.both (.both (ey.grow hi c) ea) ex) ey).plug es)
      (positive_gap ey c gap)
    exact ⟨l, hl, .pos i u v w ys small⟩

/-- The extra-application inequality from report 342 as a finite-run fact. -/
theorem Run.extra (r : Run n c (observe (app f a)) k) (hn : 2 ≤ n) :
    ∃ l < k, Run n c (observe a) l := by
  apply r.pruneStrict hn (Emb.drop f (.refl a)).observe
  have := mass_positive f
  simp only [observe, triple, mass]
  omega

theorem mass_width (a : T) : width a < mass a := by
  induction a with
  | atom => exact Nat.zero_lt_one
  | app f a _ ih =>
    have := mass_positive f
    simp only [mass, width]
    omega

/-- Each permanent outer removal occurs only on a save. -/
theorem Run.mass_le (r : Run n c a k) (hn : 2 ≤ n) : mass a ≤ k+1 := by
  induction r with
  | done => exact Nat.le_refl _
  | save r ih => simp only [mass]; omega
  | zero a x xs _ ih => exact Nat.le_trans (zero_ge a x xs hn) ih
  | pos j a x y xs _ ih => exact Nat.le_trans (positive_ge j a x y xs c) ih

private theorem drop_one (f x : T) :
    ∃ b, Emb (app f x) b ∧ mass (app f x) = mass b + 1 := by
  induction f generalizing x with
  | atom j => exact ⟨x, .drop _ (.refl _), by simp [mass, Nat.add_comm]⟩
  | app f g hf _ =>
    obtain ⟨b, hb, eq⟩ := hf g
    refine ⟨app b x, .both hb (.refl _), ?_⟩
    rw [mass, eq, mass]
    omega

/-- All the atoms, even deeply buried ones, contribute. Deleting a single
leaf at a time is stronger than counting the waiting children only. -/
theorem Run.mass_credit (r : Run n c (observe a) k) (hn : 2 ≤ n) :
    n^n + mass a ≤ k+1 := by
  generalize he : mass a = m
  induction m generalizing a k with
  | zero =>
    have := mass_positive a
    omega
  | succ m ih =>
    cases a with
    | atom j =>
      obtain ⟨l, hl, rr⟩ := r.prune (by omega) (Emb.seed (atom j)).observe
      have hh := rr.unique (observe_seed n c)
      rw [← he, mass]
      omega
    | app f x =>
      obtain ⟨b, hb, eq⟩ := drop_one f x
      obtain ⟨l, hl, rr⟩ := r.pruneStrict hn hb.observe (by
        simp only [observe, triple, mass] at eq ⊢
        omega)
      have := ih rr (by omega)
      omega

/-- The conservative structural budget used by Church.Move.fan. -/
theorem Run.fan_budget (r : Run n c (observe a) k) (hn : 2 ≤ n) :
    max (n^n) (width a) ≤ k := by
  have hh := mass_width a
  have hm := r.mass_credit hn
  omega

end Church
