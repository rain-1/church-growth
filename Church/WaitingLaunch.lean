import Church.Waiting
import Church.Two

/-! Report 542. Build a descending sequence of nested protected generators
directly from the two-copy hydra. -/
namespace Church.Waiting
open T Buchholz Buchholz.Term
local infixl:70 " ⊙ " => T.app
local notation "S" => T.atom 1
local notation "M" => T.atom 0
variable {n i k x : Nat} {A : T}

/-- Each lower level occurs k times in the previous one. -/
def nested (k : Nat) : Nat → Term
  | 0 => nil
  | i+1 => copies 0 (cons (i+1) nil (nested k i)) k

def body (k : Nat) : Nat → T
  | 0 => M
  | 1 => chunk 1
  | i+2 => rep (S ⊙ body k (i+1)) k (chunk (i+2))

def bud (i : Nat) :=
  let p := atom (i+1)
  rep p 2 p ⊙ p

private theorem top (k i : Nat) : nested k i < D 1 nil := by
  cases i with
  | zero => exact Less.nil
  | succ i =>
    rw [nested]
    cases k with
    | zero => exact Less.nil
    | succ k => exact Less.index (by omega)

private theorem legal (k i : Nat) :
    OT (nested k i) ∧ (∀ j, i < j → ∀ t e, Seen 0 (nested k i) e → e < cons j nil t) := by
  induction i with
  | zero => exact ⟨OT.nil, fun _ _ _ _ q => by cases q⟩
  | succ i ih =>
    let b := cons (i+1) nil (nested k i)
    have bodyOT : OT b := by
      refine .cons .nil (below_nil _ _) ih.1 ?_
      cases i with
      | zero => trivial
      | succ i =>
        rw [nested]
        cases k with
        | zero => trivial
        | succ k => exact .inl (Less.index (by omega))
    have vis {j : Nat} (h : i+1 ≤ j) (t e : Term) (q : Seen 0 b e) :
        e < cons j nil t := by
      unfold b at q
      cases q with
      | top => exact Less.nil
      | body _ q => cases q
      | tail q => exact ih.2 j (by omega) _ _ q
    suffices all : ∀ r, OT (copies 0 b r) ∧
        ∀ j, i+1 < j → ∀ t e, Seen 0 (copies 0 b r) e → e < cons j nil t by
      exact all k
    intro r
    induction r with
    | zero => exact ⟨OT.nil,fun _ _ _ _ q => by cases q⟩
    | succ r hr =>
      have front' : front 0 b (copies 0 b r) := by
        cases r
        · trivial
        · exact .inr rfl
      refine ⟨.cons bodyOT (vis (Nat.le_refl _) _) hr.1 front', ?_⟩
      intro j lt t e q
      cases q with
      | top => exact Less.index lt
      | body _ q => exact vis (by omega) _ _ q
      | tail q => exact hr.2 j lt _ _ q

def row (k i : Nat) : CountableOT :=
  ⟨nested k i,(legal k i).1,top k i⟩

theorem build (cap : i+2 ≤ n) (k : Nat) :
    Tape n (nested k i) (chunk (i+1)) (body k (i+1)) := by
  induction i with
  | zero => exact .empty _
  | succ i ih =>
    exact Tape.many (Tape.empty (chunk (i+2))) (ih (by omega)) (Nat.succ_pos i) (by omega)
      (show i+1 ≤ i+3 by omega) k

private theorem fan (hn : 2 ≤ n) (cap : k ≤ budget n) (lo : 1 ≤ k)
    (j : Nat) (a b v : T) : Basic n 2 (atom (j+1) ⊙ a ⊙ b ⊙ v) (rep a k b ⊙ v) :=
  (Steps.smallFan a b v hn lo cap).toBasic hn (.inl rfl)

/-- The last p[p] is fired. Its third operand is the entire outer
prefix. Keep a single leaf from that copy and fan on it. -/
theorem descend (hn : 2 ≤ n) (room : i+1 ≤ root A) :
    Basic n 2 (bud (i+1) ⊙ A) (bud i ⊙ chunk (i+1) ⊙ A) := by
  let p := atom (i+2)
  let q := atom (i+1)
  have f := fan hn (by have := nPlus hn; omega : 2 ≤ budget n) (by decide)
    (i+1) (p ⊙ p) p A
  have act : Basic n 2 (p ⊙ p ⊙ chunk (i+1) ⊙ A)
      (A ⊙ q ⊙ q ⊙ p ⊙ chunk (i+1) ⊙ A) := .pos _ _ _ _
  have small : Basic n 2 (A ⊙ q ⊙ q ⊙ p) (q ⊙ q ⊙ q ⊙ q) :=
    (((Carry.toRoot A room).left q).left q).both (.lower (Nat.le_succ _))
  have g := fan hn (by have := nPlus hn; omega : 2 ≤ budget n) (by decide)
    i q q q
  exact f.trans (act.trans (((small.trans g).left _).left _))

private theorem body_root (k i : Nat) : root (body k (i+1)) = i+2 := by
  cases i with
  | zero => rfl
  | succ i => rw [body,root_rep]; rfl

/-- Two spares on the completed block. The inner spare is part of the
tag, and the other makes k copies and restores two spares one level up. -/
theorem fill (hn : 2 ≤ n) (cap : k+2 ≤ budget n) (room : i+1 ≤ root A) :
    Basic n 2 (bud (i+1) ⊙ A) (S ⊙ (S ⊙ body k (i+1)) ⊙ A) := by
  induction i generalizing A with
  | zero =>
    let p := atom 2
    have f := fan hn (by have := nPlus hn; omega : 3 ≤ budget n) (by decide)
      1 (p ⊙ p) p A
    have low : Basic n 2 (p ⊙ p) S := Carry.toRoot _ (by decide)
    exact f.trans ((low.both (low.left (chunk 1))).left A)
  | succ i ih =>
    have next := ih (A:=chunk (i+2)) (show i+1 ≤ i+3 by omega)
    let w := S ⊙ body k (i+1)
    have f := fan hn cap (by omega) 0 w (chunk (i+2)) A
    have low : Basic n 2 w S := Carry.toRoot _ (by
      change 1 ≤ root (body k (i+1))
      rw [body_root]; omega)
    exact (descend hn room).trans ((next.left A).trans
      (f.trans ((low.both (low.left (body k (i+2)))).left A)))

def program (k i : Nat) := S ⊙ rep (S ⊙ body k (i+1)) k (atom (i+1))

theorem launch {z : Nat} (hn : 2 ≤ n) (cap : k+2 ≤ budget n)
    (last : k+1+z ≤ budget n) :
    Basic n 2 (start (i+5)) (observe (rep M z (program k i))) := by
  let w := S ⊙ body k (i+1)
  have f := fan hn last (by omega) 0 w (atom (i+1)) M
  have low : Basic n 2 w S := Carry.toRoot _ (by
    change 1 ≤ root (body k (i+1))
    rw [body_root]; omega)
  have h : Basic n 2 (rep w (k+1+z) (atom (i+1))) (rep M z (program k i)) := by
    rw [rep_add]
    exact (Basic.seed w).repBoth (low.left _) z
  have e := (prepare_two (i+1) hn).toBasic hn (.inl rfl)
  have go := fill (A:=atom (i+1)) hn cap (Nat.le_refl (i+1))
  exact e.trans (((((go.left M).trans f).trans (h.left M)).left M).left M)

theorem code (cap : i+2 ≤ n) (k : Nat) :
    Finite.Realizes n 2 (program k i) (row k (i+1)).F := by
  have p := Tape.many (Tape.empty (atom (i+1))) (build cap k)
    (Nat.succ_pos i) cap (Nat.le_refl (i+1)) k
  exact realizes (a:=row k (i+1)) (by omega) (.inl rfl) p

theorem bound {s z : Nat} (hn : n = i+5) (cap : k+2 ≤ budget n)
    (last : k+1+z ≤ budget n) (hx : 2 ≤ x) (le : x ≤ n^n)
    (r : Run n 2 (start n) s) :
    Readout.iter (row k (i+1)).F (n^z) x ≤ n^s := by
  have lo : 2 ≤ n := by omega
  have h := launch (i:=i) lo cap last
  rw [← hn] at h
  obtain ⟨l,le',rl⟩ := r.basicProjection (by omega) h
  obtain ⟨j,lj,rj⟩ := Finite.project lo
    (observe_append (a:=rep M z (program k i)) rl)
    (Basic.clock n 2 z (program k i) M)
  have adv : Readout.Advances (row k (i+1)).F :=
    fun t ht => Nat.le_trans (Nat.le_succ t) ((row k (i+1)).F_bounds t ht).1
  have big := (code (n:=n) (i:=i) (by omega) k).iterate lo adv hx le (observe_seed n 2) rj
  exact Nat.le_trans big (Nat.le_trans lj (Nat.pow_le_pow_right (by omega) le'))

theorem hydra (hn : 5 ≤ n) :
    ∃ s, Run n 2 (start n) s ∧
      Beta.HasAnswer (.app (Beta.linear 2) (Beta.C n)) (n^(n^s)) ∧
      ∀ k z, k+2 ≤ budget n → k+1+z ≤ budget n →
      ∀ x, 2 ≤ x → x ≤ n^n → Readout.iter (row k (n-4)).F (n^z) x ≤ n^s := by
  obtain ⟨s,r⟩ := Two.observed n (T.atom n)
  have run : Run n 2 (start n) s := r
  refine ⟨s,run,run.linear_answer (by omega),?_⟩
  intro k z cap last x hx le
  rw [show n-4 = n-5+1 by omega]
  exact bound (by omega) cap last hx le run

end Church.Waiting
