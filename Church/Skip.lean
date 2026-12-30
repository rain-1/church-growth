import Church.Anchor

/-! Report 547. Preserve the high root in a copied packet. One of two
duplicates can reopen a path after a weak position. -/
namespace Church.Skip
open T Carry
local infixl:70 " ⊙ " => T.app
local notation "S" => T.atom 1
variable {n l j : Nat} {x y f a b u t w z : T}

def packet (l : Nat) (y t : T) := grow (t ⊙ y) l 2

/-- Keep the high root y until its two distinct uses. -/
theorem splitStart (fan : Four n 2)
    (work : Basic n 2 w (atom (l+1) ⊙ a ⊙ f))
    (keep : Basic n 2 w u) (v : T) :
    Basic n 2 (pad w ⊙ y ⊙ v)
      (packet l y (S ⊙ u) ⊙ a ⊙ f ⊙ y ⊙ v) := by
  let r := S ⊙ w
  have p : Basic n 2 r (atom (l+1) ⊙ a ⊙ f) :=
    .trans (.erase _ _) work
  have q : Basic n 2 (r ⊙ y) (S ⊙ u ⊙ y) := (keep.right S).left y
  refine .trans (fan r y v) ?_
  refine .trans ((Basic.fewer (n:=n) (c:=2) r y (show 2 ≤ 4 by decide)).left v) ?_
  refine .trans ((p.both q).left v) ?_
  refine .trans ((Basic.pos l a f (S ⊙ u ⊙ y)).left v) ?_
  exact (((Basic.erase _ _).right _).left v)

/-- Bubble the spare up the packet. Split the whole packet at the last fan. -/
theorem split (fan : Four n 2) (hl : 0 < l) (hy : 0 < root y)
    (hu : 0 < root u) (a f : T) :
    Basic n 2 (packet l y (S ⊙ u) ⊙ a ⊙ f)
      (packet l y u ⊙ (packet l y u ⊙ a) ⊙ f) := by
  have b := fan_pad fan hu y (atom l)
  have d := fan_pad fan (show 0 < root (u ⊙ y) from hy) (atom l) (atom l)
  have e := fan_pad fan (show 0 < root ((u ⊙ y) ⊙ atom l) from hl) (atom l) a
  refine .trans (((b.left _).left _).left _) ?_
  refine .trans ((((((Basic.erase _ _).right S).left _).left _).left _).left _) ?_
  refine .trans ((d.left _).left _) ?_
  refine .trans (((((Basic.erase _ _).right S).left _).left _).left _) ?_
  refine .trans (e.left _) ?_
  refine .trans ((((Basic.erase _ _).right S).left _).left _) ?_
  exact (fan (packet l y u) a f).trans
    ((Basic.fewer _ _ (show 2 ≤ 4 by decide)).left _)

/-- The inner high label is the new active mark. -/
theorem second (hy : l < root y) (ha : l ≤ root a) (u : T) :
    Basic n 2 (packet l y u ⊙ (packet l y u ⊙ a)) (grow u l 8 ⊙ a) := by
  let p := packet l y u
  have trig : Basic n 2 p (grow (atom (l+1)) l 2) :=
    (toRoot (u ⊙ y) hy).growBoth (Nat.le_refl l) 2
  have keep : Basic n 2 (p ⊙ a) (grow u l 4) :=
    .both (((toRoot y (Nat.le_of_lt hy)).right u).growBoth (Nat.le_refl l) 2) (toRoot _ ha)
  refine .trans (trig.left _) ?_
  refine .trans (Basic.pos l (atom l) (atom l) (p ⊙ a)) ?_
  exact (keep.growBoth (Nat.le_refl l) 4).both (.erase _ _)

theorem jump (fan : Four n 2) (hl : 0 < l) (hy : l < root y)
    (ha : l ≤ root a) (hu : 0 < root u)
    (keep : Basic n 2 (t ⊙ (atom (l+1) ⊙ a ⊙ f)) u) (v : T) :
    Basic n 2 (pad (t ⊙ (atom (l+1) ⊙ a ⊙ f)) ⊙ y ⊙ v)
      (grow u l 8 ⊙ a ⊙ f ⊙ y ⊙ v) := by
  refine .trans (splitStart fan (Basic.erase t _) keep v) ?_
  refine .trans (((split fan hl (Nat.lt_trans hl hy) hu a f).left y).left v) ?_
  exact (((second hy ha u).left f).left y).left v


/-- Duplicate the *inner* low link for a transfer to the high node
after the gap. A spare survives on the payload. -/
theorem twins (fan : Four n 2) (hy : l < root y)
    (hu : 0 < root u) (a : T) :
    let inner := (u ⊙ y) ⊙ atom l
    Basic n 2 (packet l y (S ⊙ u) ⊙ a)
      (inner ⊙ (inner ⊙ atom l) ⊙ a) := by
  have b := fan_pad fan hu y (atom l)
  have d := fan_pad fan (show 0 < root (u ⊙ y) from Nat.zero_lt_of_lt hy) (atom l) (atom l)
  refine .trans ((b.left _).left _) ?_
  refine .trans (((((Basic.erase _ _).right S).left _).left _).left _) ?_
  refine .trans (d.left _) ?_
  refine .trans ((((Basic.erase _ _).right S).left _).left _) ?_
  exact (fan ((u ⊙ y) ⊙ atom l) (atom l) a).trans
    ((Basic.fewer _ _ (show 2 ≤ 4 by decide)).left _)

/-- Cross two consecutive low nodes and resume in z. All information in
z is supplied by the duplicate of the first packet. -/
theorem bridgeAt (fan : Four n 2) (hl : 0 < l) (hy : l < root y) (hu : 0 < root u)
    (work : Basic n 2 w (atom (l+1) ⊙ a ⊙ f))
    (keep : Basic n 2 w (S ⊙ u))
    (supply : Basic n 2 (S ⊙ u ⊙ y ⊙ atom l) (atom (l+1) ⊙ z ⊙ atom l)) (v : T) :
    Basic n 2 (pad w ⊙ y ⊙ v)
      (grow (pad (grow u l 5 ⊙ z)) l 2 ⊙ a ⊙ f ⊙ y ⊙ v) := by
  let r := S ⊙ u
  let p := (r ⊙ y) ⊙ atom l
  let k := p ⊙ atom l
  have clip : Basic n 2 p (atom (l+1) ⊙ z ⊙ atom l) :=
    supply
  have low : Basic n 2 k (grow r l 3) :=
    (((toRoot y (Nat.le_of_lt hy)).right r).growBoth (Nat.le_refl l) 2)
  have go : Basic n 2 (p ⊙ k) (grow (pad (grow u l 5 ⊙ z)) l 2) := by
    refine .trans (clip.left _) ?_
    refine .trans (Basic.pos l z (atom l) k) ?_
    refine .trans (((low.growBoth (Nat.le_refl l) 2).left _).left _ |>.both (.erase _ _)) ?_
    exact (bubble fan hl hu 5 z (atom l)).left _
  refine .trans (splitStart fan work keep v) ?_
  refine .trans ((((twins fan hy (show 0 < root r from hu) a).left f).left y).left v) ?_
  exact (((go.left a).left f).left y).left v


theorem bridge (fan : Four n 2) (hl : 0 < l) (hy : l < root y) (hu : 0 < root u)
    (work : Basic n 2 w (atom (l+1) ⊙ a ⊙ f))
    (keep : Basic n 2 w (S ⊙ u))
    (supply : Basic n 2 (u ⊙ y) (atom (l+1) ⊙ z)) (v : T) :
    Basic n 2 (pad w ⊙ y ⊙ v)
      (grow (pad (grow u l 5 ⊙ z)) l 2 ⊙ a ⊙ f ⊙ y ⊙ v) :=
  bridgeAt fan hl hy hu work keep ((((Basic.erase S u).left y).trans supply).left _) v

def stack (l k : Nat) (a : T) := rep S k (atom (l+1) ⊙ a)
def frame (l k : Nat) (f a : T) := stack l k a ⊙ f
def current (l k : Nat) (f a t : T) := pad (S ⊙ (t ⊙ frame l k f a))

/-- The extra child at the innermost level lets the reopened high node
regenerate an entire marked continuation. -/
theorem supply (fan : Four n 2) (hf : l < root f) (ha : l < root a)
    (k : Nat) (t y : T) :
    Basic n 2 (S ⊙ (t ⊙ frame l (k+1) f a) ⊙ y ⊙ atom l)
      (atom (l+1) ⊙ (atom (l+1) ⊙ frame l k f a ⊙ y) ⊙ atom l) := by
  let u := t ⊙ frame l (k+1) f a
  let v := stack l k a
  have hh : l < root v := by unfold v stack; rw [root_rep]; exact ha
  have q : Basic n 2 (u ⊙ y) (atom (l+1) ⊙ (v ⊙ f) ⊙ y) := by
    refine .trans ((Basic.erase _ _).left y) ?_
    refine .trans (fan v f y) ?_
    refine .trans ((Basic.fewer v f (show 2 ≤ 4 by decide)).left _) ?_
    exact ((toRoot v hh).left _).left _
  refine .trans (fan u y (atom l)) ?_
  refine .trans ((Basic.fewer u y (show 2 ≤ 4 by decide)).left _) ?_
  exact ((toRoot u hf).both q).left _

theorem bubble3 (fan : Four n 2) (hl : 0 < l) (hu : 0 < root u)
    (k : Nat) (a y : T) :
    Basic n 2 (grow (S ⊙ u) l (k+1) ⊙ a ⊙ y)
      (pad (S ⊙ (grow u l (k+1) ⊙ a)) ⊙ y) := by
  refine .trans ((bubble fan hl hu k (atom l) a).left y) ?_
  refine .trans ((((Basic.erase _ _).right S).left _).left _) ?_
  refine .trans (fan (grow u l (k+1)) a y) ?_
  have sm : Basic n 2 (grow u l (k+1)) S := toRoot _ hl
  exact (sm.both (sm.both (sm.left _))).left _

/-- One complete period. The frame data y, f and a are unrestricted,
but recur identically five depths lower. The payload grows by ten. -/
theorem period (fan : Four n 2) (hl : 0 < l) (hy : l < root y)
    (hf : l < root f) (ha : l < root a) (k : Nat) (t v : T) :
    Basic n 2 (current l (k+1) f a t ⊙ y ⊙ v)
      (grow (current l k f a (grow t l 10) ⊙ y) l 2 ⊙ a ⊙ f ⊙ y ⊙ v) := by
  let u := t ⊙ frame l (k+1) f a
  let z := atom (l+1) ⊙ frame l k f a ⊙ y
  have hu : 0 < root u := Nat.zero_lt_of_lt hf
  have work : Basic n 2 (S ⊙ u) (atom (l+1) ⊙ a ⊙ f) :=
    .trans (.erase _ _) (.trans (.erase _ _) ((Basic.fewer S _ (Nat.zero_le (k+1))).left _))
  refine .trans (bridgeAt fan hl hy hu work (.refl _) (supply fan hf ha k t y) v) ?_
  have cut : Basic n 2 u (grow t l 1) := (toRoot (frame l (k+1) f a) (Nat.le_of_lt hf)).right t
  have work' : Basic n 2 (grow u l 5 ⊙ z) z := .erase _ _
  have save : Basic n 2 (grow u l 5 ⊙ z) (grow t l 7) :=
    (cut.growBoth (Nat.le_refl l) 5).both (toRoot _ (Nat.le_of_lt hy))
  have p := splitStart (y:=atom l) fan work' save (atom l)
  have b := bubble3 fan hl (show 0 < root (grow t l 7) from hl) 2
    (frame l k f a) y
  exact ((((p.trans ((b.left _).left _)).left _).left _).left _).left _

def periods (l : Nat) (y f a : T) : Nat → T → T
  | 0, tail => tail
  | k+1, tail => grow (periods l y f a k tail) l 2 ⊙ a ⊙ f ⊙ y

theorem finish (fan : Four n 2) (hl : 0 < l) (hy : l < root y)
    (hf : l < root f) (a t v : T) :
    Basic n 2 (current l 0 f a t ⊙ y ⊙ v)
      (pad (grow t l 4 ⊙ a) ⊙ f ⊙ y ⊙ v) := by
  let w := t ⊙ frame l 0 f a
  have keep : Basic n 2 w (t ⊙ atom l) :=
    (toRoot (frame l 0 f a) (Nat.le_of_lt hf)).right t
  have r : Basic n 2 (current l 0 f a t) (pad w) := ((Basic.erase _ _).right S).right S
  refine .trans ((r.left y).left v) ?_
  exact shiftAt (u:=t ⊙ atom l) fan hl (Nat.le_of_lt hy) (Nat.lt_succ_self l) hl
    (a:=f) (b:=a) (x:=t) keep v

/-- A supplied triple of high frames suffices for arbitrary many periods.
In the usual stock transfer t contains the still-unused copies. -/
theorem iterate (fan : Four n 2) (hl : 0 < l) (hy : l < root y)
    (hf : l < root f) (ha : l < root a) (k : Nat) (t v : T) :
    Basic n 2 (current l k f a t ⊙ y ⊙ v)
      (periods l y f a k (pad (grow t l (10*k+4) ⊙ a) ⊙ f ⊙ y) ⊙ v) := by
  induction k generalizing t v with
  | zero => exact finish fan hl hy hf a t v
  | succ k ih =>
    refine .trans (period fan hl hy hf ha k t v) ?_
    have h := ih (grow t l 10) (atom l)
    rw [grow_plus,show 10+(10*k+4)=10*(k+1)+4 by omega] at h
    exact ((((h.left _).left _).left _).left _).left _

def seed (l : Nat) (f a t : T) := pad (S ⊙ (t ⊙ (S ⊙ atom (l+1) ⊙ a ⊙ f)))

/-- Pay for the whole trajectory using a single additional leaf. -/
theorem generate (hn : 2 ≤ n) (hl : 0 < l) (hy : l < root y)
    (hf : l < root f) (ha : l < root a) (k : Nat) (hk : k+1 ≤ budget n) (t v : T) :
    Basic n 2 (seed l f a t ⊙ y ⊙ v)
      (periods l y f a k (pad (grow t l (10*k+4) ⊙ a) ⊙ f ⊙ y) ⊙ v) := by
  let p := atom (l+1)
  have g : Basic n 2 (S ⊙ p ⊙ a ⊙ f) (frame l k f a) := by
    refine .trans ((Steps.smallFan (j:=0) p a f hn (by omega) hk).toBasic hn (.inl rfl)) ?_
    rw [Nat.add_comm k 1, rep_add]
    exact ((Basic.lower (Nat.succ_pos l)).repBoth (.refl _) k).left _
  refine .trans ((((((g.right t).right S).right S).right S).left y).left v) ?_
  exact iterate (Stairs.four hn (.inl rfl)) hl hy hf ha k t v

def entry (l : Nat) (x b y f a : T) :=
  path [x,b,y,f] (S ⊙ (S ⊙ atom (l+1) ⊙ a))

def exit (l k : Nat) (x b y f a t : T) :=
  periods l y f a k (pad (grow t l (10*k+14) ⊙ a) ⊙ f ⊙ y) ⊙ b ⊙ x ⊙ t

/-- Two low entry positions suffice. The initial trigger and all
subsequent periods use raw marks only at the four high phases. -/
theorem enter (hn : 2 ≤ n) (hl : 0 < l) (hy : l < root y)
    (hf : l < root f) (ha : l < root a) (hx : l ≤ root x) (hb : l ≤ root b)
    (ht : root t = l) (k : Nat) (hk : k+1 ≤ budget n) :
    Basic n 2 (entry l x b y f a ⊙ (S ⊙ t)) (exit l k x b y f a t) := by
  let fan := Stairs.four hn (Or.inl (rfl : 2 = 2))
  let r := S ⊙ atom (l+1) ⊙ a
  let z := r ⊙ f
  let u := marked [f] r
  let v := marked [y,f] r
  have hr : l < root r := ha
  have hi : high l [y,f] := by
    intro w hw
    simp at hw
    rcases hw with rfl | rfl <;> assumption
  have cut : Basic n 2 (entry l x b y f a) (atom (l+1) ⊙ (v ⊙ b) ⊙ x) :=
    (mark_path fan hi hr b x).trans
      (((pad_drop _).trans ((Basic.lower (high_marked hi hr)).left _)).left x)
  refine .trans (cut.left _) ?_
  refine .trans (Basic.pos l (v ⊙ b) x (S ⊙ t)) ?_
  refine .trans ((bubble fan hl (show 0 < root t by omega) 2 (v ⊙ b) x).both (.erase _ _)) ?_
  have step : Basic n 2 (grow t l 2 ⊙ (v ⊙ b)) (grow t l 3) :=
    (toRoot (v ⊙ b) hb).right _
  have s1 := shift fan hl hx (show l < root u from hf) (show 0 < root (grow t l 3) from hl)
    (a:=b) (b:=y) (x:=grow t l 2) step t
  refine .trans s1 ?_
  let w := grow (grow t l 3) l 3 ⊙ (u ⊙ y)
  have cut2 : Basic n 2 w (atom (l+1) ⊙ z ⊙ y) :=
    .trans (.erase _ _) (((Basic.lower hr).left _).left _)
  have keep : Basic n 2 w (grow t l 7) :=
    (toRoot (u ⊙ y) (Nat.le_of_lt hy)).right _
  have s2 := splitStart (y:=b) fan cut2 keep x
  refine .trans (s2.left t) ?_
  have small : Basic n 2 (packet l b (S ⊙ grow t l 7)) (grow (S ⊙ grow t l 7) l 3) :=
    ((toRoot b hb).right _).growBoth (Nat.le_refl l) 2
  refine .trans (((((small.left z).left y).left b).left x).left t) ?_
  have third := bubble3 fan hl (show 0 < root (grow t l 7) from hl) 2 z y
  refine .trans (((third.left b).left x).left t) ?_
  have result := generate hn hl hy hf ha k hk (grow t l 10) b
  rw [grow_plus,show 10+(10*k+4)=10*k+14 by omega] at result
  exact (result.left x).left t

def nested (l k : Nat) (x b y f a d : T) : Nat → T → T
  | 0, t => t
  | r+1, t =>
    periods l y f a k (grow (nested l k x b y f a d r t) l (10*k+14) ⊙ a ⊙ f ⊙ y) ⊙ b ⊙ x ⊙ d

theorem editPeriods {k : Nat} (y f a : T) (p : Basic n 2 t u) :
    Basic n 2 (periods l y f a k t) (periods l y f a k u) := by
  induction k with
  | zero => exact p
  | succ k ih => exact ((((ih.growBoth (Nat.le_refl l) 2).left _).left _).left _)

/-- Repeated restart using one pair of waiting siblings per substitution.
Both the number of periods and the number of substitutions are parameters. -/
theorem substitute (hn : 2 ≤ n) (hl : 0 < l) (hy : l < root y)
    (hf : l < root f) (ha : l < root a) (hx : l ≤ root x) (hb : l ≤ root b)
    (ht : root t = l) (k : Nat) (hk : k+1 ≤ budget n)
    (hw : 0 < root w) (work : Basic n 2 w (entry l x b y f a)) (r : Nat) :
    Basic n 2 (rep w (2*r+1) t)
      (nested l k x b y f a t r (w ⊙ t)) := by
  induction r with
  | zero => exact .refl _
  | succ r ih =>
    rw [Nat.mul_succ, Nat.add_right_comm (2*r) 2 1]
    let d := rep w (2*r+1) t
    have cut := work.both ((toRoot (n:=n) (c:=2) w hw).left d)
    refine cut.trans ((enter hn hl hy hf ha hx hb (show root d = l by unfold d; rw [root_rep,ht]) k hk).trans ?_)
    have drop : Basic n 2 d t := Basic.fewer w t (Nat.zero_le _)
    have p := ((pad_drop _).trans ((ih.growBoth (Nat.le_refl l) (10*k+14)).left a)).left f
    exact (((editPeriods (k:=k) y f a (p.left y)).left b).left x).both drop

end Church.Skip
