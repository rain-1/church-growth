import Church.Launch

/-! Report 540. A label invariant even with contextual contraction of
the positive-head rule in reverse. Zero repetition remains forward. -/
namespace Church.Context540
open T

def cap (h d : Nat) := if d < 3 then 0 else h - (d-3)%5

def tip (h d : Nat) := if d < 3 then 0 else
  max (cap h d) (min (cap h d) (cap h (d+1)) + 1)

/-- The flag says that an additional child is already attached by the
surrounding application context. -/
def Good (h d : Nat) (flag : Bool) : T → Prop
  | atom j => j ≤ if flag then cap h d else tip h d
  | app f a => Good h (d+1) false f ∧ Good h d true a

variable {h d j : Nat} {f a b y t : T} {flag : Bool}

theorem weaken (g : Good h d true a) : Good h d flag a := by
  cases a with
  | app => exact g
  | atom i =>
    cases flag
    · change i ≤ cap h d at g
      change i ≤ tip h d
      unfold tip
      split
      · unfold cap at g; split at g <;> omega
      · omega
    · exact g

theorem shift (g : Good h d flag a) : Good h (d+5) flag a := by
  induction a generalizing d flag with
  | atom i =>
    have inc (s : Nat) : cap h s ≤ cap h (s+5) := by
      unfold cap; split <;> split <;> omega
    have le : tip h d ≤ tip h (d+5) := by
      have := inc d
      have p := inc (d+1)
      rw [show d+1+5=d+5+1 by omega] at p
      unfold tip; split <;> split <;> omega
    have := inc d
    cases flag
    · exact Nat.le_trans g le
    · exact Nat.le_trans g this
  | app f a ih ia =>
    exact ⟨ih g.1,ia g.2⟩

theorem links (hh : 5 ≤ h) :
    tip h (d+3) ≤ min (cap h (d+3)) (cap h (d+4)) + 1 := by
  unfold tip cap
  simp only [Nat.not_lt.mpr (Nat.le_add_left _ _), ite_false]
  split <;> omega

/-- Structural overapproximation. Repetition can take any width,
even if the operand has not paid for it. -/
inductive Edit : T → T → Prop where
  | lower {i j : Nat} (h : i ≤ j) : Edit (atom j) (atom i)
  | erase (f a : T) : Edit (app f a) a
  | op {f y : T} (a : T) (h : Edit f y) : Edit (app f a) (app y a)
  | arg {a b : T} (f : T) (h : Edit a b) : Edit (app f a) (app f b)
  | many (j k : Nat) (a b : T) : Edit (app (app (atom j) a) b) (rep a k b)
  | forward (j : Nat) (a b y : T) :
      Edit (triple (atom (j+1)) a b y) (triple (grow y j 2) a b y)
  | backward (j : Nat) (a b y : T) :
      Edit (triple (grow y j 2) a b y) (triple (atom (j+1)) a b y)

theorem Edit.preserve (hh : 5 ≤ h) (e : Edit a b)
    (g : Good h d flag a) : Good h d flag b := by
  induction e generalizing d flag with
  | lower l => exact Nat.le_trans l g
  | erase => exact weaken g.2
  | op _ _ ih => exact ⟨ih g.1, g.2⟩
  | arg _ _ ih => exact ⟨g.1, ih g.2⟩
  | many i k a b =>
    have ga : Good h (d+1) false a := weaken g.1.2
    have gb : Good h d true b := g.2
    apply weaken
    induction k with
    | zero => exact gb
    | succ k ih => exact ⟨ga,ih⟩
  | forward j a b y =>
    have high : j+1 ≤ tip h (d+3) := g.1.1.1
    have := links (d:=d) hh
    have moved : Good h (d+5) false y := shift (weaken g.2)
    exact ⟨⟨⟨⟨⟨moved, show j ≤ cap h (d+4) by omega⟩,
      show j ≤ cap h (d+3) by omega⟩, g.1.1.2⟩, g.1.2⟩, g.2⟩
  | backward j a b y =>
    have i : j ≤ cap h (d+3) := g.1.1.1.2
    have k : j ≤ cap h (d+3+1) := g.1.1.1.1.2
    have rise : j+1 ≤ tip h (d+3) := by unfold tip; split <;> omega
    exact ⟨⟨⟨rise, g.1.1.2⟩, g.1.2⟩, g.2⟩

inductive Reach (h : Nat) : T → Prop where
  | start : Reach h (Church.start h)
  | step {a b : T} (p : Reach h a) (e : Edit a b) : Reach h b

theorem limit (hh : 5 ≤ h) (r : Reach h t) : Good h 0 false t := by
  induction r with
  | start => simp [start, triple, Good, cap, tip]; omega
  | step _ e ih => exact e.preserve hh ih

/-- The actual raw rules are included. The inverse positive rule is extra. -/
theorem move {n : Nat} (e : Move n 2 a b) : Edit a b := by
  induction e with
  | lower l => exact .lower l
  | erase => exact .erase _ _
  | op _ _ ih => exact .op _ ih
  | arg _ _ ih => exact .arg _ ih
  | zero => exact .many _ _ _ _
  | pos => exact .forward _ _ _ _
  | fan => exact .op _ (.many _ _ _ _)

/-- Both heights fit at depth seven if the higher one occurs at a leaf. -/
theorem reverse_gain (hh : 5 ≤ h) :
    cap h 7 = h-4 ∧ tip h 7 = h-3 := by
  change h-4 = h-4 ∧ max (h-4) (min (h-4) (h-0) + 1) = h-3
  omega

/-- Exactly when a reverse zero repetition preserves the invariant.
The operator being grouped must be able to accept a new child. -/
theorem guard_zero {n : Nat} (p : Good h d flag (rep a (n+1) b)) :
    Good h d flag (app (app (atom 0) a) b) ↔ Good h (d+1) true a := by
  constructor
  · intro back
    exact back.1.2
  · intro strong
    have old : Good h d true (rep a n b) := p.2
    have keep (m : Nat) (q : Good h d true (rep a m b)) : Good h d true b := by
      induction m with
      | zero => exact q
      | succ _ ih => exact ih q.2
    exact ⟨⟨Nat.zero_le _,strong⟩, keep n old⟩

/-- A counterexample to preservation under inverse zero. The tree
respects the caps. Reachability of this example is not claimed. -/
theorem reverse_zero (hh : 5 ≤ h) (n : Nat) :
    Good h 6 false (rep (atom (h-3)) n (atom 0)) ∧
    ¬ Good h 6 false (app (app (atom 0) (atom (h-3))) (atom 0)) := by
  constructor
  · apply weaken
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih => exact ⟨Nat.le_of_eq (reverse_gain hh).2.symm,ih⟩
  · intro g
    have low : h-3 ≤ cap h 7 := g.1.2
    rw [(reverse_gain hh).1] at low
    omega

structure Word where
  len : Nat
  atPos : Nat → Nat

def Pair (w : Word) (p : Nat) :=
  ∃ i, i+1 < w.len ∧ w.atPos i ≤ p ∧ w.atPos (i+1) ≤ p

/-- A full sweep cannot skip two consecutive marks. Every chosen
mark transfers a payload under two strictly smaller adjacent links. -/
def Sweep (u v : Word) : Prop :=
  ∃ choose : Nat → Prop,
    (∀ i, i+1 < u.len → choose i ∨ choose (i+1)) ∧
    ∀ j, j < u.len → choose j →
      ∃ k, k+1 < v.len ∧ v.atPos k < u.atPos j ∧ v.atPos (k+1) < u.atPos j

private theorem next_pair {p : Nat} {u v : Word}
    (i : Nat) (_lt : i < u.len) (small : u.atPos i ≤ p)
    (out : ∃ k, k+1 < v.len ∧ v.atPos k < u.atPos i ∧ v.atPos (k+1) < u.atPos i) :
    ∃ q, q < p ∧ Pair v q := by
  obtain ⟨k, size, x, y⟩ := out
  exact ⟨p-1, by omega, k, size, by omega, by omega⟩

theorem Sweep.pair {p : Nat} {u v : Word} (r : Sweep u v) (pu : Pair u p) :
    ∃ q, q < p ∧ Pair v q := by
  obtain ⟨i,len,lo,hi⟩ := pu
  obtain ⟨ch,covers,out⟩ := r
  rcases covers i len with a|b
  · exact next_pair i (by omega : i < u.len) lo (out i (by omega) a)
  · exact next_pair (i+1) len hi (out (i+1) len b)

inductive Cascade : Word → Nat → Word → Prop where
  | stop (u : Word) : Cascade u 0 u
  | more {u v w : Word} {k : Nat} (s : Sweep u v) (c : Cascade v k w) :
      Cascade u (k+1) w

theorem Cascade.debit {u v : Word} {p k : Nat} (c : Cascade u k v) (pu : Pair u p) :
    k ≤ p ∧ Pair v (p-k) := by
  induction c generalizing p with
  | stop => exact ⟨Nat.zero_le _,pu⟩
  | more s _ ih =>
    obtain ⟨q,lt,pv⟩ := s.pair pu
    obtain ⟨le,i,len,x,y⟩ := ih pv
    exact ⟨by omega,i,len,by omega,by omega⟩

/-- Any six consecutive sites above depth two include a pair of phases
three and four. At these sites even the tip bound is at most h-3. -/
theorem bottleneck {u : Word} (hh : 5 ≤ h) (hd : 3 ≤ d) (len : 6 ≤ u.len)
    (fits : ∀ i, i < u.len → u.atPos i ≤ tip h (d+i)) : Pair u (h-3) := by
  let i := 4 - ((d+3)%5)
  have size : i+1 < u.len := by unfold i; omega
  have phase : (d+i-3)%5 = 3 := by unfold i; omega
  have phase' : (d+(i+1)-3)%5 = 4 := by omega
  refine ⟨i,size,Nat.le_trans (fits i (by omega)) ?_,Nat.le_trans (fits (i+1) size) ?_⟩
  · have := links (d:=d+i-3) hh
    rw [show d+i-3+3 = d+i by omega, show d+i-3+4 = d+(i+1) by omega] at this
    unfold cap at this
    split at this <;> split at this <;> omega
  · have := links (d:=d+(i+1)-3) hh
    rw [show d+(i+1)-3+3 = d+(i+1) by omega] at this
    unfold cap at this
    split at this <;> split at this <;> omega

theorem bound {u v : Word} {k : Nat} (hh : 5 ≤ h) (hd : 3 ≤ d) (len : 6 ≤ u.len)
    (fits : ∀ i, i < u.len → u.atPos i ≤ tip h (d+i)) (c : Cascade u k v)
    (positive : ∀ j, j < v.len → 1 ≤ v.atPos j) : k+4 ≤ h := by
  obtain ⟨le,i,len,x,y⟩ := c.debit (bottleneck hh hd len fits)
  have := positive (i+1) len
  omega

local notation "Z" => T.atom 0

def raised (i : Nat) := triple (grow (atom (i+1)) i 4) Z Z Z

/-- Two waiting branches suffice to break the original leaf bound.
All moves in the prefix have their actual fan budgets. -/
theorem witness (i : Nat) {n : Nat} (hn : 2 ≤ n) :
    ∃ t, Steps n 2 (start (i+4)) t ∧ Edit t (raised i) ∧ cap (i+4) 7 < i+1 := by
  refine ⟨triple (grow (atom i) i 6) Z Z Z, ?_, ?_, ?_⟩
  · have pre := (prepare_two i hn).trans
      ((prepare_end (c:=2) i 2 hn (by decide)
        (by have := nPlus hn; omega)).trans (stack_path i 2).observe)
    have trim (r : Nat) : Steps n 2 (grow (atom i) i (4+r)) (grow (atom i) i r) := by
      induction r with
      | zero => exact .drop _ _
      | succ _ e => exact e.left _
    exact pre.trans (trim 6).observe
  · exact .op _ (.op _ (.op _ (.op _ (.backward i (atom i) (atom i) (atom i)))))
  · change i+4-4 < i+1
    omega

/-- The forward system charges even bare leaves to the old cap. -/
def Plain (h d : Nat) : T → Prop
  | atom i => i ≤ cap h d
  | app f a => Plain h (d+1) f ∧ Plain h d a

private theorem next (p : Plain h d t) : Plain h (d+5) t := by
  induction t generalizing d with
  | atom i =>
    have inc : cap h d ≤ cap h (d+5) := by
      unfold cap; split <;> split <;> omega
    exact Nat.le_trans p inc
  | app f a ih ia => exact ⟨ih p.1,ia p.2⟩

private theorem repeatPlain (p : Plain h (d+1) a) (q : Plain h d b) (k : Nat) :
    Plain h d (rep a k b) := by
  induction k with
  | zero => exact q
  | succ k ih => exact ⟨p,ih⟩

theorem plain {n : Nat} (hh : 5 ≤ h) (e : Steps n 2 a b)
    (p : Plain h d a) : Plain h d b := by
  induction e generalizing d with
  | refl => exact p
  | trans _ _ ih ik => exact ik (ih p)
  | single e =>
    induction e generalizing d with
    | lower l => exact Nat.le_trans l p
    | erase => exact p.2
    | op _ _ ih => exact ⟨ih p.1, p.2⟩
    | arg _ _ ih => exact ⟨p.1, ih p.2⟩
    | zero => exact repeatPlain p.1.2 p.2 _
    | fan => exact ⟨repeatPlain p.1.1.2 p.1.2 _,p.2⟩
    | pos i a b y =>
      have high : i+1 ≤ cap h (d+3) := p.1.1.1
      have also : i ≤ cap h (d+4) := by
        unfold cap at high ⊢
        split at high <;> split <;> omega
      exact ⟨⟨⟨⟨⟨next p.2,also⟩,show i ≤ cap h (d+3) by omega⟩,p.1.1.2⟩,p.1.2⟩,p.2⟩

theorem separation {i n : Nat} (hi : 1 ≤ i) :
    ¬ Steps n 2 (start (i+4)) (raised i) := by
  intro e
  have p := plain (h:=i+4) (d:=0) (by omega) e (by simp [Plain,start,triple,cap])
  have impossible : i+1 ≤ i+4-4 := p.1.1.1.1.1.1.1
  omega

end Church.Context540
