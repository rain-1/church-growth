import Church.Stock

/-! Report 549. The first mark can advance through two low frames
simultaneously. The earlier copy at the anchor provides the spare for
resuming the ordinary transfer after this double step. -/
namespace Church.LowEntry
open T Carry
local infixl:70 " ⊙ " => T.app
local notation "S" => T.atom 1
variable {n c i : Nat} {f g e w : T} {fs : List T}

def input (i : Nat) (f g e : T) (fs : List T) :=
  path (f :: g :: fs) (S ⊙ (atom (i+1) ⊙ e))

def wrap (i c : Nat) (f g e : T) (fs : List T) (y : T) :=
  path (f :: g :: (fs ++ [e])) (grow y i (c+(fs.length+1)*(c+2)))

/-- The label of f only has to match i. The label of g only has
to match i as well. In particular neither is needed as a high mark. -/
theorem one (fan : Four n c) (pos : 0 < i)
    (hf : i ≤ root f) (hg : i ≤ root g)
    (hs : high i fs) (he : i < root e)
    (y : T) (hy : root y = i) :
    Basic n c (input i f g e fs ⊙ (S ⊙ y)) (wrap i c f g e fs y ⊙ y) := by
  let z := atom (i+1) ⊙ e
  have hz : i < root z := he
  let a := marked fs z ⊙ g
  have mark : Basic n c (input i f g e fs) (atom (i+1) ⊙ a ⊙ f) :=
    (mark_path fan hs hz g f).trans
      (((pad_drop _).trans ((Basic.lower (high_marked hs hz)).left a)).left f)
  refine .trans (mark.left _) ?_
  refine .trans (Basic.pos i a f (S ⊙ y)) ?_
  have p := bubble fan pos (show 0 < root y by omega) c a f
  refine .trans (p.both (.erase _ _)) ?_
  have rest := Stock.tail fan pos hf hg hs he (grow y i c) y
  rw [grow_plus] at rest
  exact rest

def nest (i c : Nat) (f g e : T) (fs : List T) (y : T) : Nat → T → T
  | 0, t => t
  | k+1, t => wrap i c f g e fs (nest i c f g e fs y k t) ⊙ y

theorem iterate (fan : Four n c) (pos : 0 < i)
    (hf : i ≤ root f) (hg : i ≤ root g)
    (hs : high i fs) (he : i < root e)
    (work : Basic n c w (input i f g e fs)) (hw : 0 < root w)
    (k : Nat) (y : T) (hy : root y = i) :
    Basic n c (rep w (2*k+1) y)
      (nest i c f g e fs y k (w ⊙ y)) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_right_comm (2*k) 2 1]
    let r := rep w (2*k+1) y
    have cut := work.both ((toRoot (n:=n) (c:=c) w hw).left r)
    have fwd := one fan pos hf hg hs he r (by unfold r; rw [root_rep,hy])
    have drop : Basic n c r y := Basic.fewer w y (Nat.zero_le _)
    refine cut.trans (fwd.trans ?_)
    exact (path_map (ih.growBoth (Nat.le_refl i) _) _).both drop

def shortNest (i c : Nat) (f g y : T) : Nat → T → T
  | 0, t => t
  | k+1, t => grow (shortNest i c f g y k t) i c ⊙ g ⊙ f ⊙ y

/-- Two intervening low frames and a bare terminal. With no remaining
high path the stock needs neither a split nor a return fan. -/
theorem short (work : Basic n c w (atom (i+1) ⊙ g ⊙ f)) (k : Nat) (y : T) :
    Basic n c (rep w (k+1) y) (shortNest i c f g y k (w ⊙ y)) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    let t := rep w (k+1) y
    have cut : Basic n c t y := Basic.fewer w y (Nat.zero_le _)
    exact (work.left t).trans ((Basic.pos i g f t).trans
      ((((ih.growBoth (Nat.le_refl i) c).left g).left f).both cut))

end Church.LowEntry
