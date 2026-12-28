import Church.Fan

/-! The extra-zero lemma from report 342. Descend on an actual finite run,
with the extra leaf distinguished. This works at every arity-three copy count. -/
namespace Church
open T
local infixl:70 " ⊙ " => T.app
local notation "M" => T.atom 0

inductive Extra : T → T → Prop
  | here (a : T) : Extra a (M ⊙ a)
  | left {a b} (h : Extra a b) (x : T) : Extra (a ⊙ x) (b ⊙ x)
  | right {a b} (h : Extra a b) (x : T) : Extra (x ⊙ a) (x ⊙ b)

variable {n c : Nat} {a b d e : T}

theorem Extra.undo (h : Extra a b) : Basic n c b a := by
  induction h with
  | here => exact .erase _ _
  | left _ _ ih => exact ih.left _
  | right _ _ ih => exact ih.right _

theorem promote (hn : 2 ≤ n) (a b : T) :
    Basic n c (M ⊙ a ⊙ b) (M ⊙ (a ⊙ b)) :=
  .trans (.zero _ _) (.trans (.fewer _ _ hn) ((Basic.seed a).left _))

/-- If the extra reaches the head anywhere in the spine we can push it out. -/
theorem Extra.split (hn : 2 ≤ n) (h : Extra (a ⊙ b) d) :
    Basic n c d (M ⊙ (a ⊙ b)) ∨
    (∃ x, Extra a x ∧ d = x ⊙ b) ∨ ∃ x, Extra b x ∧ d = a ⊙ x := by
  cases h with
  | here => exact .inl (.refl _)
  | left h =>
    cases h with
    | here => exact .inl (promote hn _ _)
    | left h => exact .inr (.inl ⟨_, .left h _, rfl⟩)
    | right h => exact .inr (.inl ⟨_, .right h _, rfl⟩)
  | right h => exact .inr (.inr ⟨_,h,rfl⟩)

def Preserves (n c : Nat) (a b : T) : Prop :=
  Basic n c a b ∧ ∀ d, Extra a d → ∃ e, Extra b e ∧ Basic n c d e

theorem Preserves.plugged (p : Preserves n c a b) (xs : List T) :
    Preserves n c (plug a xs) (plug b xs) := by
  induction xs generalizing a b with
  | nil => exact p
  | cons x xs ih =>
    apply ih
    refine ⟨p.1.left x, ?_⟩
    intro d h
    cases h with
    | here => exact ⟨_, .here _, (p.1.left x).right _⟩
    | left h =>
      obtain ⟨e, he, be⟩ := p.2 _ h
      exact ⟨_, he.left _, be.left _⟩
    | right h => exact ⟨_, h.right _, p.1.left _⟩

theorem zero_preserves (hn : 2 ≤ n) (a b : T) :
    Preserves n c (M ⊙ a ⊙ b) (rep a n b) := by
  have raw : Basic n c (M ⊙ a ⊙ b) (rep a n b) := .zero a b
  refine ⟨raw, ?_⟩
  intro d h
  rcases h.split (c:=c) hn with q|⟨x,g,rfl⟩|⟨x,g,rfl⟩
  · exact ⟨_, .here _, q.trans (raw.right _)⟩
  · rcases g.split (c:=c) hn with q|⟨z,j,rfl⟩|⟨z,j,rfl⟩
    · exact ⟨_, .here _, (q.left _).trans ((promote hn _ _).trans (raw.right _))⟩
    · cases j with
      | here =>
        exact ⟨_, .here _, ((promote hn M a).left _).trans
          ((promote hn _ _).trans (raw.right _))⟩
    · cases n with
      | zero => omega
      | succ k =>
        exact ⟨_, j.left _, .trans (.zero _ _) ((j.undo.repBoth (.refl b) k).right z)⟩
  · have j : Extra (rep a n b) (rep a n x) := by
      clear hn raw
      induction n with
      | zero => exact g
      | succ k ih => exact ih.right _
    exact ⟨_,j,.zero _ _⟩

theorem pos_preserves (hn : 2 ≤ n) (j : Nat) (a b y : T) :
    Preserves n c (triple (atom (j+1)) a b y) (triple (grow y j c) a b y) := by
  have raw : Basic n c (triple (atom (j+1)) a b y) (triple (grow y j c) a b y) :=
    .pos j a b y
  refine ⟨raw, ?_⟩
  intro d h
  unfold triple at h
  rcases h.split (c:=c) hn with q|⟨x,g,rfl⟩|⟨x,g,rfl⟩
  · exact ⟨_, .here _, q.trans (raw.right _)⟩
  · rcases g.split (c:=c) hn with q|⟨z,k,rfl⟩|⟨z,k,rfl⟩
    · exact ⟨_, .here _, (q.left _).trans ((promote hn _ _).trans (raw.right _))⟩
    · rcases k.split (c:=c) hn with q|⟨w,r,rfl⟩|⟨w,r,rfl⟩
      · exact ⟨_, .here _, (((q.left _).trans (promote hn _ _)).left _).trans
          ((promote hn _ _).trans (raw.right _))⟩
      · cases r with
        | here =>
          exact ⟨_, .here _, ((((promote hn _ _).left _).trans (promote hn _ _)).left _).trans
            ((promote hn _ _).trans (raw.right _))⟩
      · exact ⟨_, ((r.right _).left b).left y, .pos _ _ _ _⟩
    · exact ⟨_, (k.right _).left y, .pos _ _ _ _⟩
  · exact ⟨_, g.right _, .trans (.pos j a b x)
      ((((g.undo.growBoth (Nat.le_refl j) c).left a).left b).left x)⟩

theorem mark_id (h : root a = 0) : mark M a = a := by
  induction a with
  | atom i => change i = 0 at h; subst i; rfl
  | app f a _ ih => exact congrArg (app f) (ih h)

theorem Run.bonus {dest : T} {k : Nat} (r : Run n c a k) (hn : 2 ≤ n) (h : Extra a dest) :
    Basic n c dest (rep M (k+1) M) := by
  induction r generalizing dest with
  | done =>
    cases h
    exact .refl _
  | @save a k r ih =>
    have plain : Basic n c a (rep M k M) := by
      have z := r.one_mark M
      rwa [mark_id r.root_zero] at z
    cases h with
    | here => exact (plain.right M).right M
    | left h =>
      cases h
      exact (promote hn M a).trans ((plain.right M).right M)
    | right h => exact (ih h).right _
  | zero a b xs r ih =>
    obtain ⟨t,extra,m⟩ := ((zero_preserves (c:=c) hn a b).plugged xs).2 _ h
    exact m.trans (ih extra)
  | pos j a b y xs r ih =>
    obtain ⟨t,extra,m⟩ := ((pos_preserves (c:=c) hn j a b y).plugged xs).2 _ h
    exact m.trans (ih extra)

end Church
