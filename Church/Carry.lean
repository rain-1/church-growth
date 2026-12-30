import Church.Fan

/-! The context replication round of report 353. Applications are oriented with
the active child on the left. The frames in a list start at the outermost
position and each frame is a whole residual tree, retaining its earlier children.
The only external comparison needed for these rounds is the four-copy fan. -/
namespace Church.Carry
open T
local infixl:70 " ⊙ " => T.app
local notation "S" => T.atom 1
variable {n c l : Nat} {a b u v x y z : T} {fs : List T}

def Four (n c : Nat) : Prop :=
  ∀ a b y : T, Basic n c (S ⊙ a ⊙ b ⊙ y) (rep a 4 b ⊙ y)

def pad (a : T) := S ⊙ (S ⊙ a)

def path : List T → T → T
  | [], t => t
  | a :: fs, t => path fs t ⊙ a

def marked : List T → T → T
  | [], t => t
  | a :: fs, t => atom (root (marked fs t)) ⊙ (marked fs t ⊙ a)

def high (l : Nat) (fs : List T) := ∀ f ∈ fs, l < root f

theorem toRoot (a : T) (h : l ≤ root a) : Basic n c a (atom l) := by
  induction a with
  | atom => exact .lower h
  | app _ _ _ ih => exact .trans (.erase _ _) (ih h)

theorem high_marked (hf : high l fs) (hz : l < root z) :
    l < root (marked fs z) := by
  cases fs with
  | nil => exact hz
  | cons a _ => exact hf a (.head _)

theorem path_map (h : Basic n c x y) (fs : List T) :
    Basic n c (path fs x) (path fs y) := by
  induction fs with
  | nil => exact h
  | cons _ _ ih => exact ih.left _

theorem strip (fs : List T) (z : T) : Basic n c (marked fs z) (path fs z) := by
  induction fs with
  | nil => exact .refl _
  | cons _ _ ih => exact .trans (.erase _ _) (ih.left _)

theorem pad_drop (t : T) : Basic n c (pad t) t :=
  .trans (.erase _ _) (.erase _ _)

theorem fan_mark (fan : Four n c) (h : 0 < root x) (a y : T) :
    Basic n c (S ⊙ x ⊙ a ⊙ y) (pad (atom (root x) ⊙ (x ⊙ a)) ⊙ y) :=
  .trans (fan x a y)
    (.both (.both (toRoot _ h) (.both (toRoot _ h)
      (.both (toRoot _ (Nat.le_refl _)) (.refl _)))) (.refl _))

theorem mark_path (fan : Four n c) (hf : high l fs) (hz : l < root z)
    (a y : T) :
    Basic n c (path (a :: fs) (S ⊙ z) ⊙ y) (pad (marked (a :: fs) z) ⊙ y) := by
  induction fs generalizing a y with
  | nil => exact fan_mark fan (Nat.zero_lt_of_lt hz) a y
  | cons b fs ih =>
    have ht : high l fs := fun f h => hf f (.tail _ h)
    have h := ih ht b a
    refine .trans (h.left y) ?_
    have t : 0 < root (marked (b :: fs) z) := Nat.zero_lt_of_lt (high_marked hf hz)
    exact .trans (.both (.both (.erase _ _) (.refl _)) (.refl _)) (fan_mark fan t a y)

theorem fan_pad (fan : Four n c) (h : 0 < root x) (a y : T) :
    Basic n c (S ⊙ x ⊙ a ⊙ y) (pad (x ⊙ a) ⊙ y) :=
  .trans (fan x a y)
    (.both (.both (toRoot _ h) (.both (toRoot _ h) (.erase _ _))) (.refl _))

/-- Pass a disposable spare through an arbitrary positive unary chain. -/
theorem bubble (fan : Four n c) (hl : 0 < l) (hb : 0 < root b)
    (k : Nat) (a y : T) :
    Basic n c (grow (S ⊙ b) l k ⊙ a ⊙ y) (pad (grow b l k ⊙ a) ⊙ y) := by
  induction k generalizing a y with
  | zero => exact fan_pad fan hb _ _
  | succ k ih =>
    refine .trans ((ih (atom l) a).left y) ?_
    have h : 0 < root (grow b l (k + 1)) := hl
    exact .trans (.both (.both (.erase _ _) (.refl _)) (.refl _)) (fan_pad fan h a y)

theorem grow_plus (t : T) (l i j : Nat) :
    grow (grow t l i) l j = grow t l (i + j) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun z => z ⊙ atom l) ih

theorem grow_one (t : T) (l i : Nat) :
    grow (t ⊙ atom l) l i = grow t l (i + 1) := by
  rw [Nat.add_comm i 1]
  exact grow_plus t l 1 i

/-- Use a mark two places ahead to push the stored copy one place down.
The residual trees a, b and y, including all earlier children, survive intact. -/
theorem shiftAt {j : Nat} (fan : Four n c) (hl : 0 < l) (hy : l ≤ root y)
    (hq : l < j) (hu : 0 < root u)
    (keep : Basic n c (x ⊙ (atom j ⊙ b ⊙ a)) u) (v : T) :
    Basic n c (pad (x ⊙ (atom j ⊙ b ⊙ a)) ⊙ y ⊙ v)
      (pad (grow u l (c + 1) ⊙ b) ⊙ a ⊙ y ⊙ v) := by
  let t := S ⊙ (x ⊙ (atom j ⊙ b ⊙ a))
  have p : Basic n c t (atom (l+1) ⊙ b ⊙ a) :=
    .trans (.erase _ _) (.trans (.erase _ _) (.both (.both (.lower hq) (.refl _)) (.refl _)))
  have q : Basic n c (t ⊙ y) (S ⊙ u ⊙ y) := (keep.right S).left y
  refine .trans (fan t y v) ?_
  refine .trans ((Basic.fewer (n:=n) (c:=c) t y (show 2 ≤ 4 by decide)).left v) ?_
  refine .trans ((p.both q).left v) ?_
  refine .trans ((Basic.pos l b a (S ⊙ u ⊙ y)).left v) ?_
  have h : Basic n c (S ⊙ u ⊙ y) (grow (S ⊙ u) l 1) :=
    .both (.refl _) (toRoot _ hy)
  have g := h.growBoth (Nat.le_refl l) c
  change Basic n c _ (grow (S ⊙ u ⊙ atom l) l c) at g
  rw [grow_one] at g
  refine .trans ((((g.left _).left _).both (.erase _ _)).left v) ?_
  exact ((bubble fan hl hu (c+1) b a).left y).left v

theorem shift (fan : Four n c) (hl : 0 < l) (hy : l ≤ root y)
    (hq : l < root z) (hu : 0 < root u)
    (keep : Basic n c (x ⊙ (atom (root z) ⊙ (z ⊙ b) ⊙ a)) u) (v : T) :
    Basic n c (pad (x ⊙ (atom (root z) ⊙ (z ⊙ b) ⊙ a)) ⊙ y ⊙ v)
      (pad (grow u l (c + 1) ⊙ (z ⊙ b)) ⊙ a ⊙ y ⊙ v) :=
  shiftAt fan hl hy hq hu keep v

/-- Each shift after the first contributes c+2 unary nodes. -/
theorem carry (fan : Four n c) (hl : 0 < l) (hy : l ≤ root y)
    (ha : l ≤ root a) (hf : high l fs) (hz : l < root z) (t v : T) :
    Basic n c (pad (t ⊙ (marked fs z ⊙ a)) ⊙ y ⊙ v)
      (path (a :: fs) (grow t l (fs.length * (c+2))) ⊙ y ⊙ v) := by
  induction fs generalizing a y t v with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, grow, path]
    exact .both (.both (.trans (pad_drop _) (.both (.refl _) (.erase _ _))) (.refl _)) (.refl _)
  | cons b fs ih =>
    have ht : high l fs := fun f h => hf f (.tail _ h)
    have hb : l ≤ root b := Nat.le_of_lt (hf b (.head _))
    have keep : Basic n c (t ⊙ (marked (b :: fs) z ⊙ a)) (t ⊙ atom l) :=
      .both (.refl _) (toRoot _ ha)
    have sh := shift fan hl hy (high_marked ht hz) (show 0 < root (t ⊙ atom l) from hl)
      (b:=b) (a:=a) keep v
    rw [grow_one] at sh
    refine .trans sh ?_
    have rest := (ih ha hb ht (grow t l (c+2)) y).left v
    rw [grow_plus] at rest
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (fs.length * (c+2))]
    exact rest

/-- The anchor itself contributes the last label in the new run.
Consequently the number of unary nodes above the copy is m(c+2) - 1. -/
def width (c : Nat) (fs : List T) := fs.length * (c+2) - 1

theorem width_length (c : Nat) (hm : 5 ≤ fs.length) :
    5 ≤ width c fs + 1 ∧ width c fs + 1 = fs.length * (c+2) := by
  unfold width
  rw [Nat.mul_add, Nat.mul_two]
  omega

theorem one (fan : Four n c) (hl : 0 < l) (hy : l ≤ root y)
    (ha : root a = l) (hf : high l fs) (hm : 1 ≤ fs.length) (hz : l < root z) (v : T) :
    Basic n c (path (a :: fs) (S ⊙ z) ⊙ y ⊙ v)
      (path (a :: fs) (grow (path (a :: fs) z) l (width c fs)) ⊙ y ⊙ v) := by
  cases fs with
  | nil => simp at hm
  | cons b fs =>
    have ht : high l fs := fun f h => hf f (.tail _ h)
    have hb : l ≤ root b := Nat.le_of_lt (hf b (.head _))
    let u := marked (a :: b :: fs) z
    have hu : 0 < root u := show 0 < root a by omega
    refine .trans ((mark_path fan hf hz a y).left v) ?_
    have sh := shift fan hl hy (high_marked ht hz) hu (a:=a) (b:=b)
      (x:=atom (root (marked (b :: fs) z))) (.refl u) v
    refine .trans sh ?_
    have rest := (carry fan hl (Nat.le_of_eq ha.symm) hb ht hz (grow u l (c+1)) y).left v
    rw [grow_plus] at rest
    refine .trans rest ?_
    have hw : width c (b :: fs) = c + 1 + fs.length * (c+2) := by
      unfold width
      rw [List.length_cons, Nat.succ_mul]
      omega
    rw [hw]
    have drop := (strip (n:=n) (c:=c) (a :: b :: fs) z).growBoth (Nat.le_refl l)
      (c+1 + fs.length * (c+2))
    exact ((path_map drop (a :: b :: fs)).left y).left v

def rounds (a : T) (fs : List T) (l c : Nat) : Nat → T → T
  | 0, z => path (a :: fs) z
  | k+1, z => path (a :: fs) (grow (rounds a fs l c k z) l (width c fs))

theorem grow_lift {r : Nat} (hr : 2 ≤ r)
    (h : Basic n c (a ⊙ atom l ⊙ atom l) (b ⊙ atom l ⊙ atom l)) :
    Basic n c (grow a l r) (grow b l r) := by
  induction hr with
  | refl => exact h
  | step _ ih => exact ih.left _

/-- Arbitrarily many rounds retain both outer arguments and every frame.
In a staircase take z = rep S 2 (atom (l+1)).
No dependence on the number, sizes or labels of the earlier children. -/
theorem iterate (fan : Four n c) (hl : 0 < l) (hy : l ≤ root y)
    (ha : root a = l) (hf : high l fs) (hm : 1 ≤ fs.length)
    (hw : 2 ≤ width c fs) (hz : l < root z) (k : Nat) (v : T) :
    Basic n c (path (a :: fs) (rep S k z) ⊙ y ⊙ v)
      (rounds a fs l c k z ⊙ y ⊙ v) := by
  induction k generalizing y v with
  | zero => exact .refl _
  | succ k ih =>
    have ht : l < root (rep S k z) := by rw [root_rep]; exact hz
    refine .trans (one fan hl hy ha hf hm ht v) ?_
    exact ((path_map (grow_lift hw (ih (y:=atom l) (Nat.le_refl l) (atom l))) _).left y).left v

/-- A ready frame has its spare restored. On the way up a second spare
is available, so this construction composes across arbitrary boundaries. -/
def ready : List T → T → T
  | [], t => t
  | a :: fs, t => S ⊙ (ready fs t ⊙ a)

def readyGrow (l : Nat) : Nat → T → T
  | 0, t => t
  | i+1, t => S ⊙ (readyGrow l i t ⊙ atom l)

/-- Explicit final shape after replication, including the unit at the bottom. -/
def result (a : T) (fs : List T) (l c : Nat) : Nat → T
  | 0 => ready (a :: fs) (S ⊙ S)
  | k+1 => ready (a :: fs) (readyGrow l (width c fs) (result a fs l c k))

def Returns (n c : Nat) (x u : T) : Prop :=
  0 < root u ∧ ∀ y, Basic n c (x ⊙ y) (S ⊙ u ⊙ y)

theorem Returns.frame (h : Returns n c x u) (fan : Four n c) (ha : 0 < root a) :
    Returns n c (x ⊙ a) (S ⊙ (u ⊙ a)) :=
  ⟨ha, fun y => .trans ((h.2 a).left y) (fan_pad fan h.1 a y)⟩

theorem Returns.path (h : Returns n c x u) (fan : Four n c) (hf : high 0 fs) :
    Returns n c (Carry.path fs x) (ready fs u) := by
  induction fs with
  | nil => exact h
  | cons a fs ih =>
    exact (ih (fun f g => hf f (.tail _ g))).frame fan (hf a (.head _))

theorem Returns.links (h : Returns n c x u) (fan : Four n c) (hl : 0 < l) (i : Nat) :
    Returns n c (grow x l i) (readyGrow l i u) := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih.frame fan (a:=atom l) hl

theorem finish (fan : Four n c) (hl : 0 < l) (hf : high 0 (a :: fs)) (k : Nat) :
    Returns n c (rounds a fs l c k (pad (atom (l+1)))) (result a fs l c k) := by
  induction k with
  | zero =>
    have unit : Returns n c (pad (atom (l+1))) (S ⊙ S) :=
      ⟨Nat.zero_lt_one, fun _ =>
        .both (.both (.refl _) (.both (.refl _) (.lower (Nat.succ_pos _)))) (.refl _)⟩
    exact unit.path fan hf
  | succ k ih => exact (ih.links fan hl (width c fs)).path fan hf

/-- Report 353, from the tokenized positive terminal to the complete ready
return at the anchor. The extra disposable S at the anchor is available
for continuing the return outside this segment. -/
theorem positive (fan : Four n c) (hl : 0 < l) (hy : l ≤ root y)
    (ha : root a = l) (hf : high l fs) (hm : 5 ≤ fs.length) (k : Nat) (v : T) :
    Basic n c (path (a :: fs) (rep S (k+2) (atom (l+1))) ⊙ y ⊙ v)
      (S ⊙ result a fs l c k ⊙ y ⊙ v) := by
  have hw : 2 ≤ width c fs := by
    have := (width_length c hm).1
    omega
  have hp : high 0 (a :: fs) := by
    intro f h
    rcases List.mem_cons.mp h with rfl | hh
    · omega
    · exact Nat.zero_lt_of_lt (hf f hh)
  have he : rep S (k+2) (atom (l+1)) = rep S k (pad (atom (l+1))) := by
    rw [Nat.add_comm k 2, rep_add]
    rfl
  rw [he]
  refine .trans (iterate fan hl hy ha hf (by omega) hw
    (z:=pad (atom (l+1))) (Nat.lt_succ_self l) k v) ?_
  exact ((finish fan hl hp k).2 y).left v

end Church.Carry
