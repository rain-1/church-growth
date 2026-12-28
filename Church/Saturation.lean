import Church.Evaluation

/-!
Report 315, the active raw game. Saturation is the condition that all
nodes at tree distance < 3 from the root are zero. Here the operand
stays at the same distance and the operator lies one level deeper.

Accessibility of the *one actual next move* suffices. No determinism or
progress hypothesis needs to be discharged by the hydra simulation.
-/
namespace Church
open T
local infixl:70 " ⊙ " => T.app
local notation "M" => T.atom 0

def Sat (d : Nat) : T → Prop
  | atom j => j = 0 ∨ 3 ≤ d
  | app f a => Sat (d+1) f ∧ Sat d a

variable {n c d e k : Nat} {a b y t u : T}

theorem Sat.mono (h : Sat d t) (le : d ≤ e) : Sat e t := by
  induction t generalizing d e with
  | atom j => simp only [Sat] at *; omega
  | app f x ih iz =>
    exact ⟨ih h.1 (Nat.succ_le_succ le), iz h.2 le⟩

theorem sat_deep (h : 3 ≤ d) (t : T) : Sat d t := by
  induction t generalizing d with
  | atom => exact Or.inr h
  | app f x ih iz => exact ⟨ih (by omega), iz h⟩

theorem sat_observe (t : T) : Sat 0 (observe t) :=
  ⟨⟨⟨sat_deep (Nat.le_refl 3) t, Or.inl rfl⟩, Or.inl rfl⟩, Or.inl rfl⟩

theorem Sat.rep (ha : Sat (d+1) a) (hb : Sat d b) (n : Nat) :
    Sat d (Church.rep a n b) := by
  induction n with
  | zero => exact hb
  | succ _ ih => exact ⟨ha, ih⟩

/-- Decomposing an application spine into its operator and arguments
also decomposes the distance invariant. -/
private theorem sat_plug (d : Nat) (t : T) (xs : List T) :
    Sat d (plug t xs) ↔ Sat (d+xs.length) t ∧ Sat d (plug M xs) := by
  induction xs generalizing t with
  | nil => exact ⟨fun h => ⟨h,Or.inl rfl⟩, fun h => h.1⟩
  | cons x xs ih =>
    rw [plug, plug, ih (app t x), ih (app M x)]
    simp only [Sat, List.length_cons, ← Nat.add_assoc, true_or, true_and, and_assoc]

namespace Game

def spine : T → List T → Nat × List T
  | atom j, xs => (j,xs)
  | app f x, xs => spine f (x::xs)

theorem spine_plug (t : T) (xs ys : List T) :
    spine (plug t xs) ys = spine t (xs ++ ys) := by
  induction xs generalizing t with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem unspine (t : T) (xs : List T) :
    plug (atom (spine t xs).1) (spine t xs).2 = plug t xs := by
  induction t generalizing xs with
  | atom => rfl
  | app _ _ ih _ => exact ih _

def action (n c : Nat) : Nat × List T → Option T
  | (0,[a]) => some a
  | (0,a::b::xs) => some (plug (rep a n b) xs)
  | (j+1,a::b::y::xs) => some (plug (triple (grow y j c) a b y) xs)
  | _ => none

/-- Successor on the left, so induction uses Lean's Acc directly. -/
def Next (n c : Nat) (u t : T) := action n c (spine t []) = some u

theorem next_save (n c : Nat) (a : T) : Next n c a (M ⊙ a) := rfl

theorem next_zero (n c : Nat) (a b : T) (xs : List T) :
    Next n c (plug (rep a n b) xs) (plug (M ⊙ a ⊙ b) xs) := by
  unfold Next
  rw [spine_plug, List.append_nil]
  rfl

theorem next_pos (n c j : Nat) (a b y : T) (xs : List T) :
    Next n c (plug (triple (grow y j c) a b y) xs)
      (plug (triple (atom (j+1)) a b y) xs) := by
  unfold Next
  rw [spine_plug, List.append_nil]
  rfl

theorem Next.unique {v : T} (p : Next n c u t) (q : Next n c v t) : u = v :=
  Option.some.inj (p.symm.trans q)

/-- Every active move preserves saturation, and a terminating successor
can be lifted back through the move. -/
theorem Next.back (p : Next n c u t) (h : Sat d t) :
    Sat d u ∧ ((∃ k, Run n c u k) → ∃ k, Run n c t k) := by
  have eq := unspine t []
  change _ = t at eq
  unfold Next at p
  cases hsp : spine t [] with
  | mk j xs =>
    rw [hsp] at eq p
    rw [← eq] at h ⊢
    change Sat d (plug (atom j) xs) at h
    change Sat d u ∧ ((∃ k, Run n c u k) → ∃ k, Run n c (plug (atom j) xs) k)
    match j,xs with
    | 0,[x] =>
      have e : x = u := Option.some.inj p
      subst u
      exact ⟨h.2, fun ⟨_,r⟩ => ⟨_,.save r⟩⟩
    | 0,x::z::rs =>
      have e : plug (rep x n z) rs = u := Option.some.inj p
      subst u
      have g := (sat_plug d (M ⊙ x ⊙ z) rs).mp h
      exact ⟨(sat_plug _ _ _).mpr ⟨g.1.1.2.rep g.1.2 n,g.2⟩,
        fun ⟨_,r⟩ => ⟨_,.zero _ _ _ r⟩⟩
    | j+1,x::z::w::rs =>
      have e : plug (triple (grow w j c) x z w) rs = u := Option.some.inj p
      subst u
      have g := (sat_plug d (triple (atom (j+1)) x z w) rs).mp h
      exact ⟨(sat_plug _ _ _).mpr
          ⟨⟨⟨⟨sat_deep (by omega) _,g.1.1.1.2⟩,g.1.1.2⟩,g.1.2⟩,g.2⟩,
        fun ⟨_,r⟩ => ⟨_,.pos _ _ _ _ _ r⟩⟩
    | 0,[] | _+1,[] | _+1,[_] | _+1,[_,_] => contradiction

theorem progress (n c : Nat) (h : Sat 0 t) : t = M ∨ ∃ u, Next n c u t := by
  have eq := unspine t []
  change _ = t at eq
  cases hsp : spine t [] with
  | mk j xs =>
    rw [hsp] at eq
    rw [← eq] at h ⊢
    have top := ((sat_plug 0 (atom j) xs).mp h).1
    match j,xs with
    | 0,[] => exact .inl rfl
    | 0,[_] => exact .inr ⟨_,next_save _ _ _⟩
    | 0,_::_::_ => exact .inr ⟨_,next_zero _ _ _ _ _⟩
    | _+1,_::_::_::_ => exact .inr ⟨_,next_pos _ _ _ _ _ _ _⟩
    | _+1,[] | _+1,[_] | _+1,[_,_] => simp [Sat] at top

theorem run_of_acc (acc : Acc (Next n c) t) (h : Sat 0 t) : ∃ k, Run n c t k := by
  induction acc with
  | intro t _ ih =>
    rcases progress n c h with rfl | ⟨u,p⟩
    · exact ⟨_,.done⟩
    obtain ⟨g,lift⟩ := p.back h
    exact lift (ih u p g)

private theorem before (p : Next n c u t) (acc : Acc (Next n c) u) : Acc (Next n c) t :=
  Acc.intro _ (fun _ q => p.unique q ▸ acc)

end Game
open Game

theorem Run.accessible (r : Run n c t k) : Acc (Next n c) t := by
  induction r with
  | done =>
    refine Acc.intro _ (fun u p => ?_)
    change none = some u at p
    contradiction
  | save _ ih => exact Game.before (next_save _ _ _) ih
  | zero _ _ _ _ ih => exact Game.before (next_zero _ _ _ _ _) ih
  | pos _ _ _ _ _ _ ih => exact Game.before (next_pos _ _ _ _ _ _ _) ih

theorem run_iff_accessible (h : Sat 0 t) :
    (∃ k, Run n c t k) ↔ Acc (Next n c) t :=
  ⟨fun ⟨_,r⟩ => r.accessible, fun acc => run_of_acc acc h⟩

theorem observation_iff_accessible (n c : Nat) (t : T) :
    (∃ k, Run n c (observe t) k) ↔ Acc (Next n c) (observe t) :=
  run_iff_accessible (sat_observe _)

/-- Interface for a future hydra simulation. One may use a transitive
closure for R to send one action to several strict decreases. -/
theorem run_of_simulation {α : Type} {R : α → α → Prop} (wf : WellFounded R)
    (paint : T → α)
    (lower : ∀ {u t}, Sat 0 t → Next n c u t → R (paint u) (paint t))
    (h : Sat 0 t) : ∃ k, Run n c t k := by
  apply run_of_acc _ h
  have aux (x : α) (ha : Acc R x) : ∀ t, Sat 0 t → paint t = x → Acc (Next n c) t := by
    induction ha with
    | intro x _ ih =>
      rintro s hs rfl
      exact Acc.intro s (fun v p => ih _ (lower hs p) v (p.back hs).1 rfl)
  exact aux _ (wf.apply _) t h rfl

/-- All-zero trees have a direct arithmetic interpretation, including n=0. -/
def AllZero : T → Prop
  | atom j => j = 0
  | app f a => AllZero f ∧ AllZero a

def evalZero (n : Nat) : T → Nat
  | atom _ => 0
  | app f a => evalZero n a + n ^ evalZero n f

theorem AllZero.run (n c : Nat) (h : AllZero t) : Run n c t (evalZero n t) := by
  induction t with
  | atom j => change j = 0 at h; subst j; exact .done
  | app f a ih ig => exact (ih h.1).composite (ig h.2)

namespace Depth

/-- Logical relation for terms with d arguments still to come. -/
def Comp (n c : Nat) : Nat → T → Prop
  | 0, t => ∃ k, Run n c t k
  | d+1, t => ∀ x, Comp n c d x → Comp n c d (t ⊙ x)

theorem Comp.app (op : Comp n c (d+1) t) (arg : Comp n c d a) : Comp n c d (t ⊙ a) :=
  op _ arg

theorem Comp.iter (op : Comp n c (d+1) t) (arg : Comp n c d a) (m : Nat) :
    Comp n c d (rep t m a) := by
  induction m with
  | zero => exact arg
  | succ _ ih => exact op.app ih

/-- A raw head contraction that still works in all longer spines may
be expanded in every stratum of the logical relation. -/
theorem Comp.expand (p : Comp n c d u)
    (lift : ∀ (xs : List T) {k}, Run n c (plug u xs) k → Run n c (plug t xs) k) :
    Comp n c d t := by
  induction d generalizing t u with
  | zero =>
    obtain ⟨k,r⟩ := p
    exact ⟨k,lift [] r⟩
  | succ d ih =>
    intro x h
    exact ih (p.app h) (fun xs => lift (x::xs))

theorem seed (n c d : Nat) : Comp n c d M := by
  match d with
  | 0 => exact ⟨_,.done⟩
  | 1 =>
    intro x h
    obtain ⟨k,r⟩ := h
    exact ⟨_,.save r⟩
  | d+2 =>
    intro x hx y hy
    exact (hx.iter hy n).expand (fun xs => .zero x y xs)

private theorem plug_append (t : T) (xs ys : List T) :
    plug (plug t xs) ys = plug t (xs ++ ys) := by
  induction xs generalizing t with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- Every term with a run belongs to every stratum. -/
theorem of_run (r : Run n c t k) (d : Nat) : Comp n c d t := by
  induction r generalizing d with
  | done => exact seed _ _ _
  | save _ ih => exact (seed n c (d+1)).app (ih d)
  | zero a b xs r ih =>
    apply Comp.expand (ih d)
    intro ys k hy
    rw [plug_append] at hy ⊢
    exact .zero _ _ _ hy
  | pos j a b y xs r ih =>
    apply Comp.expand (ih d)
    intro ys k hy
    rw [plug_append] at hy ⊢
    exact .pos _ _ _ _ _ hy

theorem reset (h : Comp n c d y) (le : d ≤ c) (e : Nat) :
    Comp n c e (grow y 0 c) := by
  suffices q : ∀ m, d ≤ m → Comp n c 0 (grow y 0 m) by
    obtain ⟨_,r⟩ := q c le
    exact of_run r e
  clear le
  intro m
  induction m generalizing d y with
  | zero =>
    intro le
    have : d = 0 := by omega
    subst d
    exact h
  | succ m ih =>
    intro le
    cases d with
    | zero =>
      obtain ⟨_,r⟩ := ih h (Nat.zero_le _)
      exact ⟨_,r.append_seed⟩
    | succ d =>
      have eq : grow y 0 (m+1) = grow (y ⊙ M) 0 m := by
        clear ih le
        induction m with
        | zero => rfl
        | succ m i => exact congrArg (fun u => u ⊙ M) i
      rw [eq]
      exact ih (h.app (seed _ _ _)) (by omega)

theorem one (n : Nat) (le : d ≤ c) : Comp n c (d+3) (atom 1) := by
  intro a ha b hb y hy
  have base := reset hy le (d+3)
  exact (((base.app ha).app hb).app hy).expand (fun xs => .pos 0 a b y xs)


private theorem two_body (hy : Comp n c 0 y) (m d : Nat) (le : d + m ≤ c+1) :
    Comp n c (d+3) (grow y 1 m) := by
  induction m generalizing d with
  | zero =>
    obtain ⟨_,r⟩ := hy
    exact of_run r _
  | succ m ih =>
    have op := ih (d+1) (by omega)
    exact op.app (one n (by omega))

theorem two (n c : Nat) : Comp n c 3 (atom 2) := by
  intro a ha b hb y hy
  have base := two_body hy c 0 (by omega)
  exact (((base.app ha).app hb).app hy).expand (fun xs => .pos 1 a b y xs)

/-- A syntactic sufficient condition. Zero is unrestricted. Ones may
occur between depths 3 and c+3, twos at depth 3. No limit on width. -/
def Valid (c d : Nat) : T → Prop
  | atom j => j = 0 ∨ (j = 1 ∧ 3 ≤ d ∧ d ≤ c+3) ∨ (j = 2 ∧ d = 3)
  | app f a => Valid c (d+1) f ∧ Valid c d a

theorem Valid.comp (n : Nat) (h : Valid c d t) : Comp n c d t := by
  induction t generalizing d with
  | atom j =>
    simp only [Valid] at h
    rcases h with rfl | ⟨rfl,lo,hi⟩ | ⟨rfl,rfl⟩
    · exact seed _ _ _
    · rw [show d = d-3+3 by omega]
      exact one n (by omega)
    · exact two _ _
  | app f a ih ig => exact (ih h.1).app (ig h.2)

theorem Valid.run (n : Nat) (h : Valid c 0 t) : ∃ k, Run n c t k := h.comp n

theorem Valid.observe (n : Nat) (h : Valid c 3 t) :
    ∃ k, Run n c (Church.observe t) k :=
  (((h.comp n).app (seed _ _ _)).app (seed _ _ _)).app (seed _ _ _)

end Depth

/-- All base indices and copy counts at heights 0, 1, 2. -/
theorem start_small (n c : Nat) {j : Nat} (hj : j ≤ 2) : ∃ k, Run n c (start j) k := by
  have valid : Depth.Valid c 3 (atom j) := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (.inl ⟨rfl,Nat.le_refl _,by omega⟩)
    · exact Or.inr (.inr ⟨rfl,rfl⟩)
  exact valid.observe n

theorem linear_small (c : Nat) {n : Nat} (hp : 0 < n) (hn : n ≤ 2) :
    ∃ k, Beta.HasAnswer (Beta.T.app (Beta.linear c) (Beta.C n)) (n^(n^k)) := by
  obtain ⟨k,r⟩ := start_small n c hn
  exact ⟨k,r.linear_answer hp⟩

end Church
