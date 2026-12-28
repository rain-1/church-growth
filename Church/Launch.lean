import Church.Raw

/-! The launch of report 354 for arbitrary eligible heights and seeds. -/
namespace Church
open T
local infixl:70 " ⊙ " => T.app
local notation "Z" => T.atom 0
local notation "S" => T.atom 1
variable {n c : Nat} {t u v : T}

theorem Steps.left (h : Steps n c t u) (a : T) : Steps n c (t ⊙ a) (u ⊙ a) := by
  induction h with
  | refl => exact .refl _
  | single m => exact .single (.op _ m)
  | trans _ _ i j => exact .trans i j

theorem Steps.right (h : Steps n c t u) (f : T) : Steps n c (f ⊙ t) (f ⊙ u) := by
  induction h with
  | refl => exact .refl _
  | single m => exact .single (.arg _ m)
  | trans _ _ i j => exact .trans i j

theorem Steps.both {a b : T} (h : Steps n c t u) (g : Steps n c a b) :
    Steps n c (t ⊙ a) (u ⊙ b) := .trans (h.left a) (g.right u)

theorem Steps.repBoth {a b : T} (h : Steps n c t u) (g : Steps n c a b) (k : Nat) :
    Steps n c (rep t k a) (rep u k b) := by
  induction k with
  | zero => exact g
  | succ k ih => exact h.both ih

theorem Steps.drop (f a : T) : Steps n c (f ⊙ a) a := .single (.erase _ _)

theorem Steps.lower {i j : Nat} (h : i ≤ j) : Steps n c (atom j) (atom i) :=
  .single (.lower h)

theorem Steps.observe (h : Steps n c t u) :
    Steps n c (triple t Z Z Z) (triple u Z Z Z) := ((h.left Z).left Z).left Z

theorem Steps.fewer {j k : Nat} (f a : T) (h : j ≤ k) :
    Steps n c (rep f k a) (rep f j a) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact .trans (.drop _ _) ih

theorem Steps.bare (f a : T) (k : Nat) : Steps n c (rep f k a) a :=
  Steps.fewer (j := 0) f a (Nat.zero_le _)

def budget (n : Nat) := n ^ (n ^ n)

theorem nPlus (h : 2 ≤ n) : n+2 ≤ budget n := by
  have hn : n ≤ n ^ n := by simpa using Nat.pow_le_pow_right (n := n) (by omega) (show 1 ≤ n by omega)
  have := Nat.pow_le_pow_right (n := n) (by omega) (show 2 ≤ n ^ n by omega)
  have h2 := Nat.mul_le_mul_right n h
  simp [Nat.pow_succ] at this
  unfold budget
  omega

theorem Steps.smallFan {k j : Nat} (a b y : T) (h : 2 ≤ n)
    (lo : 0 < k) (hi : k ≤ budget n) :
    Steps n c (atom (j+1) ⊙ a ⊙ b ⊙ y) (rep a k b ⊙ y) :=
  .single (.fan j a b y lo (Nat.le_trans hi
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))))

def chunk (l : Nat) := atom (l+1) ⊙ atom (l+1) ⊙ atom (l+1)
def stack (l k : Nat) := rep (chunk l) k (atom l)

theorem stack_path (l k : Nat) :
    Steps n c (stack l k) (grow (atom l) l ((c+3)*k)) := by
  induction k with
  | zero => simp [stack, rep, grow, Steps.refl]
  | succ k ih =>
    have go (r : Nat) : Steps n c (grow (stack l k) l r)
        (grow (atom l) l ((c+3)*k+r)) := by
      induction r with
      | zero => exact ih
      | succ _ e => exact e.left _
    rw [Nat.mul_succ]
    have w : Steps n c (stack l k) (atom l) := Steps.bare _ _ _
    have a : Steps n c (atom (l+1)) (atom l) := .lower (by omega)
    exact .trans (.single (.pos l (atom (l+1)) (atom (l+1)) (stack l k)))
      ((((go c).both a).both a).both w)

theorem prepare_two (l : Nat) (hn : 2 ≤ n) :
    Steps n 2 (start (l+4))
      (triple (rep (atom (l+1)) 2 (atom (l+1)) ⊙ atom (l+1) ⊙ atom l) Z Z Z) := by
  let p := atom (l+1)
  let q := atom (l+2)
  let r := atom (l+3)
  have a : Steps n 2 (start (l+4)) (triple (r ⊙ r) Z Z Z) :=
    .trans (.single (.pos (l+3) Z Z Z)) (((Steps.drop Z r).left r).observe)
  have b : Steps n 2 (r ⊙ r ⊙ Z ⊙ Z) (q ⊙ q ⊙ r ⊙ Z ⊙ Z) :=
    .trans (.single (.pos (l+2) r Z Z)) (((((Steps.drop Z q).left q).left r).left Z).left Z)
  have d : Steps n 2 (q ⊙ q ⊙ r ⊙ Z) (rep p 2 p ⊙ p ⊙ atom l ⊙ Z) :=
    .trans (.single (.pos (l+1) q r Z))
      (((((Steps.single (.zero p p)).trans (Steps.fewer p p hn)).both
          (.lower (show l+1 ≤ l+2 by omega))).both (.lower (by omega))).left Z)
  exact a.trans ((b.left Z).trans ((d.left Z).left Z))

theorem prepare_three (l : Nat) (hn : 2 ≤ n) :
    Steps n 3 (start (l+3))
      (triple (rep (atom (l+1)) 2 (atom (l+1)) ⊙ atom (l+1) ⊙ atom l) Z Z Z) := by
  let p := atom (l+1)
  let q := atom (l+2)
  have a : Steps n 3 (start (l+3)) (triple (q ⊙ q ⊙ q) Z Z Z) :=
    .trans (.single (.pos (l+2) Z Z Z)) ((((Steps.drop Z q).left q).left q).observe)
  have b : Steps n 3 (q ⊙ q ⊙ q ⊙ Z) (p ⊙ p ⊙ p ⊙ q ⊙ q ⊙ Z) :=
    .trans (.single (.pos (l+1) q q Z))
      ((((((Steps.drop Z p).left p).left p).left q).left q).left Z)
  have d : Steps n 3 (p ⊙ p ⊙ p ⊙ q) (rep p 2 p ⊙ p) :=
    .trans (Steps.smallFan (j:=l) (k:=2) p p q hn (by decide)
      (by have := nPlus hn; omega)) ((Steps.lower (show l+1 ≤ l+2 by omega)).right _)
  exact a.trans (((b.left Z).left Z).trans ((d.both (.lower (by omega))).observe))

theorem prepare_end (l k : Nat) (hn : 2 ≤ n) (lo : 0 < k) (hi : k ≤ budget n) :
    Steps n c (triple (rep (atom (l+1)) 2 (atom (l+1)) ⊙ atom (l+1) ⊙ atom l) Z Z Z)
      (triple (stack l k) Z Z Z) := by
  let p := atom (l+1)
  have a : Steps n c (rep p 2 p ⊙ p ⊙ atom l) (p ⊙ chunk l ⊙ atom l) :=
    .trans (Steps.smallFan (j:=l) (k:=2) (p ⊙ p) p (atom l) hn (by decide)
      (by have := nPlus hn; omega))
      (((Steps.drop p p).left (chunk l)).left (atom l))
  exact a.observe.trans (((Steps.smallFan (j:=l) (chunk l) (atom l) Z hn lo hi).left Z).left Z)

/-- A positive unary path equipped with one spare at every node. -/
def ready (h : Nat) : List Nat → T
  | [] => S ⊙ atom h
  | j :: js => S ⊙ (ready j js ⊙ atom h)

theorem ready_low {h : Nat} (hh : 1 ≤ h) (js : List Nat) :
    Steps n c (ready h js) S := by
  cases js with
  | nil => exact .trans (.drop _ _) (.lower hh)
  | cons j js => exact .trans (.drop _ _) (.trans (.drop _ _) (.lower hh))

theorem prepare_path (l k : Nat) (hn : 2 ≤ n) (hl : 1 ≤ l)
    (h : Nat) (js : List Nat) (hh : 1 ≤ h ∧ h ≤ l)
    (hjs : ∀ a ∈ js, 1 ≤ a ∧ a ≤ l) (hk : js.length+2 ≤ k) (a b : T) :
    Steps n c (grow (atom l) l k ⊙ a ⊙ b) (S ⊙ ready h js ⊙ a ⊙ b) := by
  have cut (r : Nat) : Steps n c (grow (atom l) l r) S := by
    cases r with
    | zero => exact .lower hl
    | succ r => exact .trans (.drop _ _) (.lower hl)
  have bd := nPlus hn
  induction js generalizing k h a b with
  | nil =>
    cases k with
    | zero => simp at hk
    | succ k =>
      cases k with
      | zero => simp at hk
      | succ k =>
        have e : Steps n c (grow (atom l) l (k+2)) (S ⊙ S ⊙ atom h) :=
          ((cut k).both (.lower hl)).both (.lower hh.2)
        exact .trans ((e.left a).left b)
          ((Steps.smallFan (j:=0) (k:=2) S (atom h) a hn (by decide) (by omega)).left b)
  | cons j js ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hj := hjs j (by simp)
      have e := ih k j hj (fun i hi => hjs i (by simp [hi])) (by simp at hk; omega) (atom l) a
      have f : Steps n c (S ⊙ ready j js ⊙ atom l ⊙ a)
          (S ⊙ ready j js ⊙ atom h ⊙ a) :=
        ((Steps.lower hh.2).right _).left _
      have g := Steps.smallFan (c:=c) (k:=3) (j:=0) (ready j js) (atom h) a hn
        (by decide) (by omega)
      have p := ready_low (n:=n) (c:=c) hj.1 js
      exact (((e.trans f).trans g).trans ((p.both (p.left _)).left a)).left b

def ladder (i : Nat) : List Nat :=
  ((List.range (i+1)).flatMap fun j => List.replicate 5 (j+1)) ++ List.replicate 5 (i+1)

theorem ladder_good (i : Nat) :
    (ladder i).length = 5*(i+2) ∧ ∀ j ∈ ladder i, 1 ≤ j ∧ j ≤ i+1 := by
  have len (xs : List Nat) :
      (xs.flatMap fun j => List.replicate 5 (j+1)).length = 5*xs.length := by
    induction xs with
    | nil => rfl
    | cons h t ih => simp only [List.flatMap_cons, List.length_append, List.length_replicate,
        List.length_cons, ih]; omega
  constructor
  · simp only [ladder, List.length_append, len, List.length_range, List.length_replicate]
    omega
  · intro j hj
    simp [ladder, List.mem_flatMap] at hj
    rcases hj with ⟨k, hk, hj⟩ | hj <;> omega

def row (i : Nat) := ready 1 (ladder i)
def observed (n i : Nat) := triple (rep Z n (row i)) Z Z Z

theorem rep_add (f a : T) (p q : Nat) :
    rep f (p+q) a = rep f q (rep f p a) := by
  induction q with
  | zero => rfl
  | succ q ih => exact congrArg (app f) ih

theorem finish_path {l i k : Nat} (hn : 2 ≤ n) (hl : i+1 ≤ l)
    (hk : 5*(i+2)+2 ≤ k) :
    Steps n c (triple (grow (atom l) l k) Z Z Z) (observed n i) := by
  obtain ⟨len, h⟩ := ladder_good i
  unfold observed row
  cases k with
  | zero => omega
  | succ k =>
    cases he : ladder i with
    | nil => rw [he] at len; simp at len
    | cons j js =>
      rw [he] at h len
      simp only [List.length_cons] at len
      have hj := h j (by simp)
      have a := prepare_path (c:=c) l k hn (by omega) j js (by omega)
        (by intro a ha; have := h a (by simp [ha]); omega) (by omega) (atom l) Z
      have b : Steps n c (S ⊙ ready j js ⊙ atom l ⊙ Z) (S ⊙ ready j js ⊙ S ⊙ Z) :=
        ((Steps.lower (show 1 ≤ l by omega)).right _).left _
      have d := Steps.smallFan (c:=c) (k:=n+2) (j:=0) (ready j js) S Z hn (by omega) (nPlus hn)
      have e : Steps n c (ready j js) S := ready_low hj.1 js
      have f : Steps n c (rep (ready j js) (n+2) S) (rep Z n (ready 1 (j::js))) := by
        rw [Nat.add_comm n 2, rep_add]
        exact (e.trans (.lower (by decide))).repBoth (e.left _) _
      exact ((((a.trans b).trans d).trans (f.left Z)).left Z).left Z

theorem launch_two {l i k : Nat} (hn : 2 ≤ n) (hi : i+1 ≤ l) (hk : k ≤ budget n)
    (enough : 5*(i+2)+2 ≤ 5*k) :
    Steps n 2 (start (l+4)) (observed n i) :=
  (prepare_two l hn).trans ((prepare_end l k hn (by omega) hk).trans
    ((stack_path l k).observe.trans (finish_path hn hi enough)))

theorem launch_three {l i k : Nat} (hn : 2 ≤ n) (hi : i+1 ≤ l) (hk : k ≤ budget n)
    (enough : 5*(i+2)+2 ≤ 6*k) :
    Steps n 3 (start (l+3)) (observed n i) :=
  (prepare_three l hn).trans ((prepare_end l k hn (by omega) hk).trans
    ((stack_path l k).observe.trans (finish_path hn hi enough)))

theorem launch87 : Steps 2 2 (start 16) (observed 2 11) :=
  launch_two (l:=12) (k:=14) (by decide) (by decide) (by decide) (by decide)

theorem launch94 : Steps 2 3 (start 16) (observed 2 12) :=
  launch_three (l:=13) (k:=12) (by decide) (by decide) (by decide) (by decide)

theorem launch61 (hn : 7 ≤ n) : Steps n 2 (start n) (observed n (n-5)) := by
  have h := launch_two (l:=n-4) (i:=n-5) (k:=n) (n:=n) (by omega)
    (by omega) (by have := nPlus (n:=n) (by omega); omega) (by omega)
  rwa [show n-4+4 = n by omega] at h

theorem launch68 (hn : 6 ≤ n) : Steps n 3 (start n) (observed n (n-4)) := by
  have h := launch_three (l:=n-3) (i:=n-4) (k:=n) (n:=n) (by omega)
    (by omega) (by have := nPlus (n:=n) (by omega); omega) (by omega)
  rwa [show n-3+3 = n by omega] at h

theorem launch69 (hn : 3 ≤ n) : Steps n 2 (start (n*n)) (observed n n) := by
  have hl := Nat.mul_le_mul_right n hn
  have p := Nat.pow_le_pow_right (n:=n) (by omega) (show 2 ≤ n ^ n by
    have := Nat.pow_le_pow_right (n:=n) (by omega) (show 1 ≤ n by omega)
    simp at this
    omega)
  simp [Nat.pow_succ] at p
  have h := launch_two (l:=n*n-4) (i:=n) (k:=n+3) (n:=n) (by omega)
    (by omega) (by unfold budget; omega) (by omega)
  rwa [show n*n-4+4 = n*n by omega] at h

end Church
