import Church.Field

/-! The local two-copy reserve update of report 534. The charge of a raw
label may use the second coordinate. Ordered siblings let a copied
root raise its first coordinate in the exceptional case. This file
checks the local invariant, not the ordinal ranking or its growth bound. -/
namespace Church.OrderedRepair
open Reserve

def floor : Nat → Nat
  | 0 => 0
  | i+1 => 4*i + 7

def eff (s : F) (i : Nat) : Nat := max s.a (floor i)

def Good (H : Nat) (s : F) (i : Nat) : Prop :=
  Box s ∧ eff s i ≤ s.b ∧ s.a ≤ H

def Grand (p : F) (i : Nat) (s : F) : Prop := eff p i ≤ s.a + 5

/-- Child s is earlier than child t of the same parent p. -/
def Earlier (p s t : F) : Prop := p.a ≤ t.a → t.a ≤ s.a

def first (a : F) (ew eb : Nat) : F :=
  let v := max (ew-6) (eb-5)
  ⟨max v (a.b-4), max v (a.c-1), max v (a.a-1)⟩

def second (a : F) (ew ea l : Nat) : F :=
  let v := max (ew-3) (ea-5)
  ⟨max v (max (l-3) (a.c-5)), max v (max l (a.a-2)), max v (max (l-3) (a.b-5))⟩

def copied (w : F) (ew l : Nat) : F :=
  let r := max w.a (l-4)
  ⟨r,max r ew,r⟩

/-- Inequalities extracted from the old active path W, B, A, head. -/
structure Data (H : Nat) (w b a : F) (ew eb ea l : Nat) : Prop where
  wb : Box w
  bb : Box b
  ab : Box a
  web : Edge w b
  bea : Edge b a
  we : w.a ≤ ew
  wc : ew ≤ w.b
  bc : eb ≤ b.b
  ac : ea ≤ a.b
  grand : ew ≤ a.a + 5
  floor : l + 1 ≤ a.a
  cheap : 4 ≤ a.a
  wh : w.a ≤ H
  ah : a.a ≤ H

variable {H i iw ib ia : Nat} {w b a head s u : F} {ew eb ea l : Nat}

theorem extract (gw : Good H w iw) (gb : Good H b ib) (ga : Good H a ia)
    (gh : Good H head (i+1)) (wb : Edge w b) (ba : Edge b a) (ah : Edge a head)
    (wa : Grand w iw a) :
    Data H w b a (eff w iw) (eff b ib) (eff a ia) (floor i) := by
  have above := gh.2.1
  simp only [eff, floor, Edge] at above ah
  exact ⟨gw.1, gb.1, ga.1, wb, ba, Nat.le_max_left _ _, gw.2.1, gb.2.1, ga.2.1,
    wa, by cases i <;> simp only [floor] <;> omega, by omega, gw.2.2, ga.2.2⟩

private theorem left (d : Data H w b a ew eb ea l) :
    let x := first a ew eb
    Box x ∧ l ≤ x.b ∧ x.a < a.a ∧ x.a < b.a ∧ Edge a x ∧ eb ≤ x.a + 5 ∧
    l ≤ x.a + 3 := by
  rcases d with ⟨_,bb,ab,wb,ba,_,wc,bc,_,g,f,c,_,_⟩
  simp only [first, Box, Edge] at *
  repeat' apply And.intro
  all_goals omega

private theorem middleBox (d : Data H w b a ew eb ea l) :
    let y := second a ew ea l
    Box y ∧ l ≤ y.b ∧ ea ≤ y.a + 5 := by
  have ab := d.ab
  simp only [second, Box] at *
  repeat' apply And.intro
  all_goals omega

set_option maxHeartbeats 650000 in
private theorem middle (d : Data H w b a ew eb ea l) :
    let x := first a ew eb
    let y := second a ew ea l
    y.a ≤ max x.a (ew-3) ∧ Edge x y := by
  rcases d with ⟨_,bb,ab,wb,ba,we,_,bc,ac,_,f,_,_,_⟩
  simp only [first, second, Box, Edge] at *
  repeat' apply And.intro
  all_goals omega

private theorem finalEdge (d : Data H w b a ew eb ea l) :
    let x := first a ew eb
    let y := second a ew ea l
    let z := copied w ew l
    Box z ∧ z.a ≤ H ∧ Edge y z ∧ max x.a l ≤ z.a + 5 ∧ w.a ≤ z.a ∧
    max x.a (ew-3) ≤ max x.a w.a ∧ z.a ≤ max x.a w.a := by
  rcases d with ⟨wb,bb,ab,web,ba,_,wc,bc,ac,_,f,_,wh,ah⟩
  simp only [first, second, copied, Box, Edge] at *
  repeat' apply And.intro
  all_goals omega

/-- The rise is exactly one. Every earlier child is three units above
the old root, so its physical chain needs no inherited guard upgrade. -/
theorem rise (d : Data H w b a ew eb ea l) (bs : Box s) (ws : Edge w s)
    (ord : Earlier w s b) (up : w.a < (copied w ew l).a) :
    (copied w ew l).a = w.a + 1 ∧ s.a = w.a + 3 ∧ s.b = w.a + 3 ∧ s.c = w.a + 3 := by
  have ba := d.bea
  have ab := d.ab
  have f := d.floor
  have wb := d.web
  simp only [copied, Box, Edge, Earlier] at *
  repeat' apply And.intro
  all_goals omega

private theorem waitingCharge (d : Data H w b a ew eb ea l)
    (ws : Edge w s) (ord : Earlier w s b) :
    max (second a ew ea l).a l ≤ s.a + 5 := by
  have ba := d.bea
  have ab := d.ab
  have f := d.floor
  have wb := d.web
  have wc := d.wc
  have bw := d.wb
  have ac := d.ac
  simp only [second, Box, Edge, Earlier] at *
  omega

/-- All obligations at one arbitrary waiting child, including its whole
earlier sibling list and any of its children. The last inequality says
that an existing physical paint covering the old requirements suffices. -/
theorem waiting (d : Data H w b a (eff w iw) eb ea (floor i))
    (bs : Box s) (ws : Edge w s) (ord : Earlier w s b) :
    let z := copied w (eff w iw) (floor i)
    let y := second a (eff w iw) ea (floor i)
    Edge z s ∧ Grand y i s ∧
    (∀ u, Edge s u → Grand w iw u → Grand z iw u) ∧
    (∀ u, Earlier w u s → Earlier z u s) ∧
    z.a ≤ max w.a s.a := by
  have charge := waitingCharge d ws ord
  by_cases up : w.a < (copied w (eff w iw) (floor i)).a
  · have paid := rise d bs ws ord up
    have bw := d.wb
    have wc := d.wc
    simp only [copied, Edge, Box, Earlier, Grand, eff] at *
    refine ⟨?_,charge,?_,?_,?_⟩
    · repeat' apply And.intro
      all_goals omega
    · intro u su _
      omega
    · intro u eq
      omega
    · omega
  · have wc := d.wc
    have bw := d.wb
    simp only [copied, Edge, Box, Earlier, Grand, eff] at *
    refine ⟨?_,charge,?_,?_,?_⟩
    · repeat' apply And.intro
      all_goals omega
    · intro u _ wu
      omega
    · intro u eq
      omega
    · omega

/-- The arithmetic and order obligations of one local repair. The final
two clauses cover every inherited subtree, and the supplier of the
second chain when its cost exceeds that of the first. -/
structure Repaired (H i iw ib ia : Nat) (w b a x y z : F) (q : Nat) : Prop where
  gx : Good H x i
  gy : Good H y i
  gz : Good H z iw
  ax : Edge a x
  xy : Edge x y
  yz : Edge y z
  bx : Grand b ib x
  ay : Grand a ia y
  xz : Grand x i z
  firstMargin : x.a < a.a
  secondMargin : x.a < b.a
  firstPaid : x.a ≤ q
  secondPaid : y.a ≤ q
  available : q ≤ max x.a w.a
  copyPaid : z.a ≤ max x.a w.a
  earlierX : ∀ s, Earlier a s x
  earlierW : ∀ s, Box s → Edge w s → Earlier w s b →
    Edge z s ∧ Grand y i s ∧
    (∀ u, Edge s u → Grand w iw u → Grand z iw u) ∧
    (∀ u, Earlier w u s → Earlier z u s) ∧ z.a ≤ max w.a s.a
  supplier : ∀ p, Edge p w → q ≤ max x.a p.a

private theorem capacity {x y z : F} {q : Nat} (ah : a.a ≤ H) (wh : w.a ≤ H)
    (margin : x.a < a.a) (xy : y.a ≤ q) (funds : q ≤ max x.a w.a)
    (bx : Box x) (by' : Box y) (bz : Box z)
    (fx : floor i ≤ x.b) (fy : floor i ≤ y.b)
    (fz : floor iw ≤ z.b) (zh : z.a ≤ H) :
    Good H x i ∧ Good H y i ∧ Good H z iw := by
  simp only [Box, Good, eff] at *
  repeat' apply And.intro
  all_goals omega

/-- All updated coordinates and costs are fixed by the formulas of report 534. -/
theorem repair (gw : Good H w iw) (gb : Good H b ib) (ga : Good H a ia)
    (gh : Good H head (i+1)) (wb : Edge w b) (ba : Edge b a) (ah : Edge a head)
    (wa : Grand w iw a) :
    let x := first a (eff w iw) (eff b ib)
    let y := second a (eff w iw) (eff a ia) (floor i)
    let z := copied w (eff w iw) (floor i)
    Repaired H i iw ib ia w b a x y z (max x.a (eff w iw - 3)) := by
  have d := extract gw gb ga gh wb ba ah wa
  obtain ⟨bx,fx,ma,mb,ax,hbx,_⟩ := left d
  obtain ⟨by',fy,hay⟩ := middleBox d
  obtain ⟨pay,xy⟩ := middle d
  obtain ⟨bz,zh,yz,hxz,_,funds,funded⟩ := finalEdge d
  have fz : floor iw ≤ (copied w (eff w iw) (floor i)).b :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  obtain ⟨gx,gy,gz⟩ := capacity d.ah d.wh ma pay funds bx by' bz fx fy fz zh
  refine ⟨gx,gy,gz,ax,xy,yz,hbx,hay,hxz,ma,mb,Nat.le_max_left _ _,pay,
    funds,funded,?_,fun _ hs hw ho => waiting d hs hw ho,?_⟩
  · intro s hs
    exact False.elim (Nat.not_le_of_lt ma hs)
  · intro p pw
    have le := Nat.le_trans d.wc pw.1
    omega

/-- Near the root no additional supplier above W is needed. -/
theorem rootPaid (hw : w.a = H-1) (ha : a.b = H) :
    max (first a (eff w 0) eb).a (eff w 0 - 3) = (first a (eff w 0) eb).a := by
  simp only [first, eff, floor]
  omega

end Church.OrderedRepair
