import Church.Carry

/-! Reports 543 and 544. Move a supply of spent copies through
a marked path whose last mark has no children. -/
namespace Church.Stock
open T Carry
local infixl:70 " ⊙ " => T.app
local notation "S" => T.atom 1
variable {n c l : Nat} {a b e y z : T} {fs : List T}

theorem tail (fan : Four n c) (hl : 0 < l) (hy : l ≤ root y)
    (ha : l ≤ root a) (hf : high l fs) (he : l < root e) (t v : T) :
    Basic n c (pad (t ⊙ (marked fs (atom (l+1) ⊙ e) ⊙ a)) ⊙ y ⊙ v)
      (path (a :: (fs ++ [e])) (grow t l ((fs.length+1)*(c+2))) ⊙ y ⊙ v) := by
  induction fs generalizing a y t v with
  | nil =>
    have keep : Basic n c (t ⊙ (atom (l+1) ⊙ e ⊙ a)) (t ⊙ atom l) :=
      .both (.refl _) (toRoot _ ha)
    have sh := shiftAt fan hl hy (Nat.lt_succ_self l)
      (show 0 < root (t ⊙ atom l) from hl) keep v
    rw [grow_one] at sh
    simp only [List.length_nil, Nat.zero_add, Nat.one_mul, List.nil_append, path]
    exact sh.trans ((((pad_drop _).left a).left y).left v)
  | cons b fs ih =>
    have ht : high l fs := fun f h => hf f (.tail _ h)
    have hb : l ≤ root b := Nat.le_of_lt (hf b (.head _))
    let z := atom (l+1) ⊙ e
    have keep : Basic n c (t ⊙ (marked (b :: fs) z ⊙ a)) (t ⊙ atom l) :=
      .both (.refl _) (toRoot _ ha)
    have sh := shift fan hl hy (high_marked ht (show l < root z from he))
      (show 0 < root (t ⊙ atom l) from hl) (b:=b) (a:=a) keep v
    rw [grow_one] at sh
    have rest := (ih ha hb ht (grow t l (c+2)) y).left v
    rw [grow_plus] at rest
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm ((fs.length+1)*(c+2))]
    exact sh.trans rest

/-- All the stock stays in the copy. Trim it off the original side. -/
theorem one (fan : Four n c) (hl : 0 < l) (hy : l ≤ root y)
    (ha : root a = l) (hf : high l (b::fs)) (he : l < root e)
    (k : Nat) (w v : T) :
    Basic n c (path (rep w k a :: b :: fs) (S ⊙ (atom (l+1) ⊙ e)) ⊙ y ⊙ v)
      (path (a :: b :: (fs ++ [e])) (grow (rep w k a) l
        (Carry.width c (b :: (fs ++ [e])))) ⊙ y ⊙ v) := by
  let u := rep w k a
  let z := atom (l+1) ⊙ e
  have lu : root u = l := by unfold u; rw [root_rep, ha]
  have hu : 0 < root u := by omega
  have ht : high l fs := fun f h => hf f (.tail _ h)
  have hb : l ≤ root b := Nat.le_of_lt (hf b (.head _))
  have hz : l < root z := he
  refine .trans ((mark_path fan hf hz u y).left v) ?_
  have keep : Basic n c (marked (u :: b :: fs) z) u :=
    .trans (.erase _ _) (.erase _ _)
  have sh := shift fan hl hy (high_marked ht hz) hu (a:=u) (b:=b)
    (x:=atom (root (marked (b :: fs) z))) keep v
  refine .trans sh ?_
  have rest := (tail fan hl (Nat.le_of_eq lu.symm) hb ht he (grow u l (c+1)) y).left v
  rw [grow_plus] at rest
  refine .trans rest ?_
  have hw : Carry.width c (b :: (fs ++ [e])) = c + 1 + (fs.length+1)*(c+2) := by
    simp only [Carry.width, List.length_cons, List.length_append, List.length_nil]
    rw [Nat.succ_mul]
    omega
  rw [hw]
  have drop : Basic n c u a := Basic.fewer w a (Nat.zero_le _)
  exact ((drop.right _).left y).left v

def nest (a : T) (gs : List T) (l c : Nat) : Nat → T → T
  | 0, t => t
  | k+1, t => path (a :: gs) (grow (nest a gs l c k t) l (Carry.width c gs))

/-- Each round consumes exactly one copy. The last copy is still available
for the operation that builds the final unit. -/
theorem iterate (fan : Four n c) (hl : 0 < l) (hy : l ≤ root y)
    (ha : root a = l) (hf : high l (b::fs)) (he : l < root e)
    (hw : Basic n c z (path (b :: fs) (S ⊙ (atom (l+1) ⊙ e))))
    (k : Nat) (v : T) :
    Basic n c (rep z (k+1) a ⊙ y ⊙ v)
      (nest a (b :: (fs ++ [e])) l c k (z ⊙ a) ⊙ y ⊙ v) := by
  induction k generalizing y v with
  | zero => exact .refl _
  | succ k ih =>
    refine .trans (((hw.left (rep z (k+1) a)).left y).left v) ?_
    refine .trans (one fan hl hy ha hf he (k+1) z v) ?_
    have width : 2 ≤ Carry.width c (b :: (fs ++ [e])) := by
      simp only [Carry.width, List.length_cons, List.length_append, List.length_nil]
      rw [Nat.mul_add, Nat.mul_two]
      omega
    exact ((path_map (grow_lift width (ih (y:=atom l) (Nat.le_refl l) (atom l))) _).left y).left v

end Church.Stock
