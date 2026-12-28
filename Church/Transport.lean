import Church.Embedding
import Church.Fan
import Church.Parallel
import Church.Readout

/-! Composition of finite-run projections in an arbitrary context.
The basic theorem `Run.basicProjection` has no global termination premise.
Structural fans use only the terminating all-zero fragment. -/
namespace Church
open T

namespace Transport

inductive Chain (n c : Nat) : T → T → Prop where
  | emb {a b} (e : Emb a b) : Chain n c a b
  | par {a b} (p : Par n c a b) : Chain n c a b
  | trans {a b d} : Chain n c a b → Chain n c b d → Chain n c a d

variable {a b x y : T} {n c k : Nat}

theorem Chain.left (h : Chain n c a b) (t : T) : Chain n c (app a t) (app b t) := by
  induction h with
  | emb e => exact .emb (.both e (.refl _))
  | par p => exact .par (.app p (.refl _ _ _))
  | trans _ _ i j => exact .trans i j

theorem Chain.right (h : Chain n c a b) (t : T) : Chain n c (app t a) (app t b) := by
  induction h with
  | emb e => exact .emb (.both (.refl _) e)
  | par p => exact .par (.app (.refl _ _ _) p)
  | trans _ _ i j => exact .trans i j

theorem chain (h : Basic n c a b) : Chain n c a b := by
  induction h with
  | lower p => exact .emb (.lower p)
  | erase _ _ => exact .emb (.drop _ (.refl _))
  | both _ _ i j => exact .trans (i.left _) (j.right _)
  | zero _ _ => exact .par (.zero (.refl _ _ _) (.refl _ _ _))
  | pos j _ _ _ => exact .par (.pos j (.refl _ _ _) (.refl _ _ _) (.refl _ _ _))
  | trans _ _ i j => exact .trans i j

theorem Chain.run (h : Chain n c a b) (r : Run n c a k) (hn : 0 < n) :
    ∃ l ≤ k, Run n c b l := by
  induction h generalizing k with
  | emb e => exact r.prune hn e
  | par p => exact ⟨_, Nat.le_refl _, r.par p⟩
  | trans _ _ i j =>
    obtain ⟨_, hi, ri⟩ := i r
    obtain ⟨l, hj, rj⟩ := j ri
    exact ⟨l, Nat.le_trans hj hi, rj⟩

/-- A finite run on a pruned tree already pays the structural fan budget. -/
theorem flatten (n c : Nat) (y : T) : ∃ z k, Basic n c y z ∧ width z = width y ∧
    Run n c z k := by
  induction y with
  | atom => exact ⟨_, _, .seed _, rfl, .done⟩
  | app _ _ _ ih =>
    obtain ⟨z,k,h,w,r⟩ := ih
    exact ⟨_, _, .both (.seed _) h, congrArg Nat.succ w, .save r⟩

/-- Only prune the copied occurrence. The original y must survive. -/
theorem paidFan (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3)
    {z y : T} (pr : Basic n c y z) (r : Run n c (observe z) k) (j : Nat) (a b : T)
    {q : Nat} (pay : q ≤ n^k) :
    Basic n c (triple (atom (j+1)) a b y) (app (rep a q b) y) := by
  have g : Basic n c (grow y j c) (grow z 0 c) :=
    pr.growBoth (Nat.zero_le _) _
  refine .trans (.pos j a b y) (.trans (((g.left a).left b).left y) ?_)
  rcases hc with rfl | rfl
  · have f : Basic n 2 (app (grow z 0 2) a) (rep (atom 0) k a) := r.one_mark a
    exact ((f.left b).trans ((Basic.clock _ _ _ _ _).trans (.fewer a b pay))).left y
  · have f : Basic n 3 (grow z 0 3) (rep (atom 0) k (atom 0)) := r.one_mark (atom 0)
    have h : k ≤ n^k := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left hn k)
    exact ((((f.left a).trans (Basic.clock _ _ _ _ _)).left b).trans
      ((Basic.clock _ _ _ _ _).trans (.fewer a b
        (Nat.le_trans pay (Nat.pow_le_pow_right (by omega) h))))).left y

theorem basic (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) (m : Move n c a b) : Basic n c a b := by
  induction m with
  | lower h => exact .lower h
  | erase _ _ => exact .erase _ _
  | op _ _ ih => exact ih.left _
  | arg _ _ ih => exact ih.right _
  | zero _ _ => exact .zero _ _
  | pos _ _ _ _ => exact .pos _ _ _ _
  | fan j a b y _ budget =>
    obtain ⟨z,k,h,w,r⟩ := flatten n c y
    have cap := r.observe_count.fan_budget hn
    rw [w] at cap
    exact paidFan hn hc h r.observe_count j a b
      (Nat.le_trans budget (Nat.pow_le_pow_right (by omega) cap))

end Transport

variable {a b : T} {n c k : Nat}

theorem Run.basicProjection (r : Run n c a k) (hn : 0 < n) (h : Basic n c a b) :
    ∃ l ≤ k, Run n c b l := (Transport.chain h).run r hn

theorem Steps.toBasic (st : Steps n c a b) (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3)
    : Basic n c a b := by
  induction st with
  | refl => exact .refl _
  | single m => exact Transport.basic hn hc m
  | trans _ _ i j => exact .trans i j

theorem Run.projection (r : Run n c a k) (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3)
    (st : Steps n c a b) :
    ∃ l ≤ k, Run n c b l :=
  r.basicProjection (by omega) (st.toBasic hn hc)

namespace Transport

/-- Contextual equality of saved counts in the contracting direction. -/
def Exact (n c : Nat) (a b : T) : Prop :=
  ∀ C : T → T, (∀ {x y}, Par n c x y → Par n c (C x) (C y)) →
  ∀ {k}, Run n c (C a) k → Run n c (C b) k

theorem Exact.ofPar (p : Par n c a b) : Exact n c a b :=
  fun _ lift _ r => r.par (lift p)

theorem Exact.refl (n c : Nat) (a : T) : Exact n c a a :=
  fun _ _ _ r => r

theorem Exact.trans {d : T} (p : Exact n c a b) (q : Exact n c b d) :
    Exact n c a d :=
  fun C lift _ r => q C lift (p C lift r)

theorem Exact.right (p : Exact n c a b) (t : T) :
    Exact n c (app t a) (app t b) :=
  fun C lift _ r => p (fun x => C (app t x)) (fun h => lift (.app (.refl _ _ _) h)) r

theorem exactClock (n c m : Nat) (a b : T) :
    Exact n c (app (rep (atom 0) m a) b) (rep a (n^m) b) := by
  induction m generalizing b with
  | zero => rw [Nat.pow_zero]; exact .refl _ _ _
  | succ m ih =>
    have it (k : Nat) :
        Exact n c (rep (rep (atom 0) m a) k b) (rep a (n^m*k) b) := by
      induction k with
      | zero => rw [Nat.mul_zero]; exact .refl _ _ _
      | succ k h =>
        rw [Nat.mul_succ, rep_add a b (n^m*k) (n^m)]
        exact .trans (h.right _) (ih _)
    rw [Nat.pow_succ]
    exact .trans (.ofPar (.zero (.refl _ _ _) (.refl _ _ _))) (it n)

def score (n : Nat) (ν : T → Nat) (a : T) := n^(n^(ν a))

variable {ν : T → Nat}

theorem creditClock (runs : ∀ a, Run n c (observe a) (ν a)) (q : T) (x : Nat) (v : T) :
    ν (app (rep (atom 0) x q) v) = ν (rep q (n^x) v) := by
  have lift : ∀ {a b}, Par n c a b → Par n c (observe a) (observe b) :=
    fun p => .app (.app (.app p (.refl _ _ _)) (.refl _ _ _)) (.refl _ _ _)
  exact ((exactClock n c x q v) observe lift (runs _)).unique (runs _)

theorem semantics (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3)
    (runs : ∀ a, Run n c (observe a) (ν a)) :
    Readout.Semantics n c ν (score n ν) := by
  constructor
  · exact (runs _).unique (observe_seed n c)
  · intro t
    have eq := (runs _).unique (observe_append (runs t))
    unfold score Readout.M
    rw [eq]
  · intro a b st
    obtain ⟨l, hl, rr⟩ := (runs a).projection hn hc st
    have cmp : ν b ≤ ν a := by rw [(runs b).unique rr]; exact hl
    exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) cmp)
  · exact fun P => creditClock runs P n (atom 0)

theorem localLaws (hn : 2 ≤ n)
    (runs : ∀ a, Run n c (observe a) (ν a)) :
    Readout.LocalLaws n c ν := by
  refine ⟨?_, ?_, creditClock runs⟩
  · intro v
    obtain ⟨l, hl, rr⟩ := (runs (app Readout.M v)).extra hn
    rw [(runs v).unique rr]
    exact hl
  · intro a b st
    obtain ⟨l, hl, rr⟩ := (runs a).basicProjection (by omega)
      (((st.left _).left _).left _)
    rw [(runs b).unique rr]
    exact hl

end Transport

end Church
