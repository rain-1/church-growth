import Bridge.Play

/-!
Physical encoding for the three-copy game. A virtual node may be
represented by several physical nodes. Inactive physical branches
need not be pruned until they obstruct the current move.
-/
namespace Bridge.TreeRank
open Church Church.T Church.Paint
local infixl:70 " ⊙ " => T.app

/-- At the root of a right operand we must still be able to append
further siblings. Elsewhere we can use a whole chain of spacers.
Skipped branches have no corresponding logical child. -/
inductive Enc : Bool → T → T → Prop
  | leaf {b t i} : i ≤ root t → Enc b t (atom i)
  | app {b x y f a} : Enc true x f → Enc false y a → Enc b (x ⊙ y) (f ⊙ a)
  | skip {b x y a} : Enc b y a → Enc b (x ⊙ y) a
  | wrap {x y a} : Enc true x a → root a ≤ root y → Enc true (x ⊙ y) a

abbrev Full := Enc true
abbrev Core := Enc false

variable {b : Bool} {x y z p q r u v w a f t : T} {i j k : Nat} {xs ys : List T}

theorem Enc.root_le (h : Enc b p t) : root t ≤ root p := by
  induction h with
  | leaf h => exact h
  | app _ _ _ ih => exact ih
  | skip _ ih => exact ih
  | wrap _ h => exact h

theorem Enc.ident (t : T) : Enc b t t := by
  induction t generalizing b with
  | atom => exact .leaf (Nat.le_refl _)
  | app _ _ hf ha => exact .app hf ha

theorem Enc.relax (h : Enc false p t) : Full p t := by
  generalize he : false = e at h
  induction h with
  | leaf h => exact .leaf h
  | app f a => exact .app f a
  | skip _ ih => exact .skip (ih he)
  | wrap _ _ => contradiction

theorem Enc.relax' (h : Enc false p t) : Enc b p t := by
  cases b
  · exact h
  · exact h.relax

/-- A logical lowering reuses the physical tree. -/
theorem Enc.lower (h : Enc b p t) (le : i ≤ root t) : Enc b p (changeRoot i t) := by
  induction h with
  | leaf h => exact .leaf (Nat.le_trans le h)
  | app f _ _ ih => exact .app f (ih le)
  | skip _ ih => exact .skip (ih le)
  | wrap _ h ih => exact .wrap (ih le) (by rw [root_change]; exact Nat.le_trans le h)

/-- The chosen physical node can also be given a new logical label
whenever its physical paint is high enough. -/
theorem Enc.rename (h : Enc false p t) (le : i ≤ root p) :
    Core p (changeRoot i t) := by
  generalize he : false = e at h
  induction h with
  | leaf => exact .leaf le
  | app f _ _ ih => exact .app f (ih le rfl)
  | skip _ ih => exact .skip (ih le he)
  | wrap _ _ => contradiction

theorem Enc.reset (h : Enc false p t) (i : Nat) :
    Core (changeRoot i p) (changeRoot i t) := by
  generalize he : false = e at h
  induction h with
  | leaf => exact .leaf (by rw [root_change]; exact Nat.le_refl _)
  | app f _ _ ih => exact .app f (ih rfl)
  | skip _ ih => exact .skip (ih he)
  | wrap _ _ => contradiction

/-- Deletion is virtual, via a skipped child. -/
theorem Enc.erase (h : Enc b p (x ⊙ y)) : Enc b p y := by
  generalize he : x ⊙ y = t at h
  induction h with
  | leaf => contradiction
  | app _ ha => cases he; exact .skip ha.relax'
  | skip _ ih => exact .skip (ih he)
  | wrap _ h ih => cases he; exact .wrap (ih rfl) h

/-- Contracting an only child keeps a physical spacer at the parent. -/
theorem Enc.contract (h : Enc b p (t ⊙ atom i)) (le : i ≤ root t) :
    Full p (changeRoot i t) := by
  generalize he : t ⊙ atom i = s at h
  induction h with
  | leaf => contradiction
  | app hf ha => cases he; exact .wrap (hf.lower le) (by rw [root_change]; exact ha.root_le)
  | skip _ ih => exact .skip (ih he)
  | wrap _ h ih =>
    cases he
    exact .wrap (ih rfl) (by rw [root_change]; exact h)

theorem Enc.leftEdit (h : Enc b p (x ⊙ y))
    (edit : ∀ {q}, Full q x → Full q z) : Enc b p (z ⊙ y) := by
  generalize he : x ⊙ y = t at h
  induction h with
  | leaf => contradiction
  | app hf ha => cases he; exact .app (edit hf) ha
  | skip _ ih => exact .skip (ih he)
  | wrap _ h ih => cases he; exact .wrap (ih rfl) h

theorem Enc.rightEdit (h : Enc b p (x ⊙ y)) (le : root z ≤ root y)
    (edit : ∀ {q}, Core q y → Core q z) : Enc b p (x ⊙ z) := by
  generalize he : x ⊙ y = t at h
  induction h with
  | leaf => contradiction
  | app hf ha => cases he; exact .app hf (edit ha)
  | skip _ ih => exact .skip (ih he)
  | wrap _ h ih => cases he; exact .wrap (ih rfl) (Nat.le_trans le h)

theorem parentTrim (h : Trim x y) : root x ≤ root y := by
  induction h with
  | drop | left => exact Nat.le_refl _
  | lower h => exact Nat.le_of_lt h
  | right _ _ ih => exact ih

theorem Enc.trim (h : Enc b p y) (e : Trim x y) : Enc b p x := by
  induction e generalizing p b with
  | drop => exact h.erase
  | lower lt => exact .leaf (Nat.le_trans (Nat.le_of_lt lt) h.root_le)
  | left _ _ ih => exact h.leftEdit (fun g => ih g)
  | right _ ht ih => exact h.rightEdit (parentTrim ht) (fun g => ih g)

theorem Enc.edit (h : Full p y) (e : Edit x y) : Full p x := by
  induction e generalizing p with
  | drop => exact h.erase
  | lower lt => exact .leaf (Nat.le_trans (Nat.le_of_lt lt) h.root_le)
  | left _ _ ih => exact h.leftEdit (fun g => ih g)
  | right _ ht => exact h.rightEdit (parentTrim ht) (fun g => g.trim ht)
  | contract _ _ le => exact h.contract le

theorem Enc.edits (h : Full p y) (e : Edits y x) : Full p x := by
  induction e with
  | refl => exact h
  | single e => exact h.edit e
  | trans _ _ i j => exact j (i h)

namespace Spacer
abbrev Strict := Relation.TransGen Phys
def Thin (p q : T) : Prop :=
  (p = q ∨ Strict q p) ∧ mass q ≤ mass p ∧ root q ≤ root p

theorem under (xs : List T) (h : Strict q p) :
    Strict (plug q xs) (plug p xs) := by
  induction xs generalizing p q with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    induction h with
    | single e => exact .single (.left _ e)
    | tail _ e ih => exact .tail ih (.left _ e)

theorem mass_weak (xs : List T) (h : mass q ≤ mass p) :
    mass (plug q xs) ≤ mass (plug p xs) := by
  induction xs generalizing p q with
  | nil => exact h
  | cons x xs ih => exact ih (Nat.add_le_add_right h _)

theorem root_weak (xs : List T) (h : root q ≤ root p) :
    root (plug q xs) ≤ root (plug p xs) := by
  induction xs generalizing p q with
  | nil => exact h
  | cons x xs ih => exact ih (Nat.le_refl _)

theorem Thin.refl (p : T) : Thin p p := ⟨.inl rfl,Nat.le_refl _,Nat.le_refl _⟩

theorem Thin.trans (h : Thin p q) (g : Thin q r) : Thin p r := by
  refine ⟨?_,Nat.le_trans g.2.1 h.2.1,Nat.le_trans g.2.2 h.2.2⟩
  rcases h.1 with rfl|e
  · exact g.1
  rcases g.1 with rfl|d
  · exact .inr e
  exact .inr (d.trans e)

theorem Thin.lift (h : Thin p q) (xs : List T) : Thin (plug p xs) (plug q xs) := by
  refine ⟨?_,mass_weak xs h.2.1,root_weak xs h.2.2⟩
  rcases h.1 with rfl|e
  · exact .inl rfl
  · exact .inr (under xs e)

theorem Thin.right (h : Thin p q) (x : T) : Thin (p ⊙ x) (q ⊙ x) := h.lift [x]

theorem Thin.drop (f a : T) : Thin (f ⊙ a) a :=
  ⟨.inr (.single (.drop f a)),Nat.le_add_left _ _,Nat.le_refl _⟩

theorem Thin.expose (le : i ≤ root p) : Thin p (atom i) := by
  induction p with
  | atom j =>
    change i ≤ j at le
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact .refl _
    exact ⟨.inr (.single (.lower lt)),Nat.le_refl _,le⟩
  | app f a _ ih => exact (Thin.drop f a).trans (ih le)

theorem Thin.before (h : Thin p q) (d : Strict r q) : Strict r p := by
  rcases h.1 with rfl|e
  · exact d
  exact d.trans e

theorem Thin.after (h : Thin q r) (d : Strict q p) : Strict r p := by
  rcases h.1 with rfl|e
  · exact d
  exact e.trans d

def High (j : Nat) (xs : List T) := ∀ t ∈ xs, j < root t
def Weak (j : Nat) (xs : List T) := ∀ t ∈ xs, j ≤ root t

theorem wrap_many (h : Full p t) (w : Weak (root t) ys) :
    Full (plug p ys) t := by
  induction ys generalizing p with
  | nil => exact h
  | cons y ys ih => exact ih (.wrap h (w _ (.head _))) (fun u m => w _ (.tail _ m))

theorem peel (h : Enc b p (x ⊙ y)) :
    ∃ f a ws, Full f x ∧ Core a y ∧ Weak (root y) ws ∧ Thin p (plug (f ⊙ a) ws) := by
  generalize he : x ⊙ y = t at h
  induction h with
  | leaf => contradiction
  | app hf ha =>
    cases he
    exact ⟨_,_,[],hf,ha,(by intro t m; cases m),.refl _⟩
  | skip _ ih =>
    obtain ⟨f,a,ws,F,A,W,D⟩ := ih he
    exact ⟨f,a,ws,F,A,W,(Thin.drop _ _).trans D⟩
  | @wrap x' y' _ _ h ih =>
    cases he
    obtain ⟨f,a,ws,F,A,W,D⟩ := ih rfl
    refine ⟨f,a,ws ++ [y'],F,A,?_,?_⟩
    · intro u m
      rcases List.mem_append.mp m with m|m
      · exact W u m
      rw [List.mem_singleton.mp m]
      exact h
    · rw [depth_join]
      exact D.right _

def Lift (ys xs : List T) : Prop :=
  ∀ {p t}, Full p t → Full (plug p ys) (plug t xs)

theorem unwind (h : Full p (plug t xs)) (high : High j xs) :
    ∃ q ys, Full q t ∧ High j ys ∧ Thin p (plug q ys) ∧ Lift ys xs := by
  induction xs generalizing t with
  | nil => exact ⟨_,[],h,(by intro w m; cases m),.refl _,fun F => F⟩
  | cons x xs ih =>
    obtain ⟨g,ys,G,H,T,L⟩ := ih (t:=t ⊙ x) h (fun u m => high u (.tail x m))
    obtain ⟨f,a,ws,F,A,W,D⟩ := peel G
    have low := high x (.head _)
    refine ⟨f,(a :: ws) ++ ys,F,?_,?_,?_⟩
    · intro u m
      rcases List.mem_append.mp m with m|m
      · rcases List.mem_cons.mp m with rfl|m
        · exact Nat.lt_of_lt_of_le low A.root_le
        · exact Nat.lt_of_lt_of_le low (W u m)
      exact H u m
    · rw [depth_join]
      exact T.trans (D.lift ys)
    · intro p t E
      rw [depth_join]
      exact L (wrap_many (ys:=ws) (Enc.app E A) W)

theorem rep_mass (a b : T) (k : Nat) : mass (rep a k b) = k*mass a + mass b := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep,mass,ih,Nat.succ_mul]; omega

theorem dup (a b : T) (xs : List T) (k : Nat) :
    Strict (rep (plug a xs) k b) (plug (atom 0 ⊙ a) xs ⊙ b) := by
  induction xs generalizing a with
  | nil => exact .single (.repeat a b k)
  | cons x xs ih =>
    have cut : Thin (a ⊙ (a ⊙ x)) (atom 0 ⊙ (a ⊙ x)) :=
      (Thin.expose (Nat.zero_le _)).right _
    have ud : Strict (a ⊙ (a ⊙ x)) (atom 0 ⊙ a ⊙ x) :=
      .single (.repeat a x 2)
    have d := under (xs ++ [b]) (cut.after ud)
    rw [depth_join,depth_join] at d
    exact (ih (a ⊙ x)).trans d

theorem attach (F : Full x f) (A : Core y a) (k : Nat) :
    Core (rep x k y) (rep f k a) := by
  induction k with
  | zero => exact A
  | succ _ ih => exact .app F ih

section
variable [seed : Seed]

/-- Positive copies cost at most five. A zero can use the whole base. -/
def factor := max 5 (seed.pred+1)

theorem five_le : 5 ≤ factor := Nat.le_max_left _ _

theorem mass_rep_weak (p q : T) (hk : k ≤ seed.pred+1) :
    mass (rep p k q) ≤ factor * mass (p ⊙ q) := by
  rw [rep_mass,mass]
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_trans hk (Nat.le_max_right _ _)))
    (Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide) five_le))

omit seed in
theorem stack_size {r : Nat} (hr : 0 < r) (xs : List T) (h : mass q ≤ r * mass p) :
    mass (plug q xs) ≤ r * mass (plug p xs) := by
  induction xs generalizing p q with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    simp only [mass, Nat.mul_add]
    exact Nat.add_le_add h (Nat.le_mul_of_pos_left _ hr)

theorem drop (h : Full p (x ⊙ y)) :
    ∃ q, Full q y ∧ Strict q p ∧ mass q ≤ factor * mass p := by
  obtain ⟨f,a,ws,F,A,W,D⟩ := peel h
  have lower : mass (plug a ws) ≤ mass p := Nat.le_trans
    (mass_weak ws ((Thin.drop f a).2.1)) D.2.1
  exact ⟨_,wrap_many A.relax W,D.before (under ws (.single (.drop f a))),
    Nat.le_trans lower (Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide) five_le))⟩

theorem dup_main (h : Full p (atom 0 ⊙ a ⊙ y)) (hk : k ≤ seed.pred+1) :
    ∃ q, Full q (rep a k y) ∧ Strict q p ∧ mass q ≤ factor * mass p := by
  obtain ⟨f,b,zs,F,B,Z,D⟩ := peel h
  obtain ⟨l,x,ws,L,X,W,C⟩ := peel F
  have expose := ((Thin.expose L.root_le).right x).lift ws
  have base := C.trans expose
  have prep := D.trans ((base.right b).lift zs)
  have size := mass_weak ws (show mass x ≤ mass (atom 0 ⊙ x) from Nat.le_add_left _ _)
  have raw : mass (rep (plug x ws) k b) ≤ factor * mass (plug (atom 0 ⊙ x) ws ⊙ b) := by
    have aux := mass_rep_weak (plug x ws) b hk
    exact Nat.le_trans aux (Nat.mul_le_mul_left _ (by simp only [mass]; omega))
  have rooteq : root (rep a k y) = root y := by
    clear hk raw
    induction k with
    | zero => rfl
    | succ _ ih => exact ih
  refine ⟨_,wrap_many (attach (wrap_many X.relax W) B k).relax
    (by rw [rooteq]; exact Z),prep.before (under zs (dup x b ws k)),?_⟩
  exact Nat.le_trans (stack_size (by have := five_le; omega) zs raw) (Nat.mul_le_mul_left _ prep.2.1)

end

def weight : List T → Nat
  | [] => 0
  | t :: ts => mass t + weight ts

theorem size_plug (t : T) (xs : List T) :
    mass (plug t xs) = mass t + weight xs := by
  induction xs generalizing t with
  | nil => simp [weight,plug]
  | cons x xs ih => rw [plug,ih,mass,weight,Nat.add_assoc]

theorem size_change (t : T) (i : Nat) : mass (changeRoot i t) = mass t := by
  induction t with
  | atom => rfl
  | app _ _ _ ih => rw [changeRoot,mass,ih]; rfl

theorem size_nest (xs : List T) (u : T) (k : Nat) :
    mass (nest xs u k) = 1 + k * (weight xs + mass u) := by
  induction k with
  | zero => simp [nest,mass]
  | succ k ih => rw [nest,mass,size_plug,ih,Nat.succ_mul]; omega

/-- Each extra context has size at most the initial physical size. -/
theorem pay (xs : List T) (u : T) (rest : List T) (hi : High j xs)
    (lo : root u ≤ j) (hk : k ≤ 4) :
    let before := plug (plug (atom (j+1)) xs ⊙ u) rest
    let after := plug (plug (nest xs (changeRoot j u) k) xs ⊙ u) rest
    Strict after before ∧ mass after ≤ 5 * mass before := by
  refine ⟨under rest (.single (.copy j xs u k hi lo)),stack_size (by decide : 0 < 5) rest ?_⟩
  rw [mass,mass,size_plug,size_plug,size_nest,size_change,mass]
  have := Nat.mul_le_mul_right (weight xs + mass u) hk
  omega

theorem lift_nest {xs ys : List T}
    (lift : ∀ {p t}, Full p t → Full (plug p ys ⊙ v) (plug t xs ⊙ u)) (k : Nat) :
    Full (nest ys v k) (nest xs u k) := by
  induction k with
  | zero => exact .leaf (Nat.le_refl _)
  | succ k ih => exact lift ih

/-- The extra frames of an overreaching physical copy all have
paint above j. They can be used as spacers, including waiting branches.
No cleanup is necessary when the copy is formed. -/
theorem anchor {ys : List T} (L : Lift ys xs) (U : Core a u)
    (hi : High j ys) (hk : k ≤ 4) (rest : List T)
    (z : root (plug (plug (atom (j+1)) ys ⊙ a) rest) = 0) :
    ∃ s, Full s (nest xs (changeRoot j u) k) ∧
      Strict (plug (plug s ys ⊙ a) rest) (plug (plug (atom (j+1)) ys ⊙ a) rest) ∧
      mass (plug (plug s ys ⊙ a) rest) ≤ 5 * mass (plug (plug (atom (j+1)) ys ⊙ a) rest) := by
  by_cases ha : root a ≤ j
  · have eq := lift_nest (xs:=xs) (ys:=ys) (u:=changeRoot j u)
      (v:=changeRoot j a) (fun F => .app (L F) (U.reset j)) k
    exact ⟨_,eq,pay ys a rest hi ha hk⟩
  have above := Nat.lt_of_not_ge ha
  have ne : rest ≠ [] := by
    rintro rfl
    change root a = 0 at z
    omega
  obtain ⟨ws,b,tail,eq,H,lo⟩ :=
    firstLow j _ rest ne (show root (plug (plug (atom (j+1)) ys ⊙ a) rest) ≤ j by omega)
  subst rest
  have reaches : High j (ys ++ a :: ws) := by
    intro w m
    rcases List.mem_append.mp m with m|m
    · exact hi w m
    rcases List.mem_cons.mp m with rfl|m
    · exact above
    exact H w m
  have extend {p t} (F : Full p t) :
      Full (plug p (ys ++ a :: ws) ⊙ changeRoot j b) (plug t xs ⊙ changeRoot j u) := by
    rw [depth_join]
    have w : Weak j ws := fun v m => Nat.le_of_lt (H v m)
    have body : Full (plug p ys ⊙ a) (plug t xs ⊙ changeRoot j u) :=
      .app (L F) (U.rename (Nat.le_of_lt above))
    refine .wrap (wrap_many (ys:=ws) body ?_) ?_
    · change Weak (root (changeRoot j u)) ws
      rw [root_change]
      exact w
    · change root (changeRoot j u) ≤ root (changeRoot j b)
      rw [root_change,root_change]
      exact Nat.le_refl _
  refine ⟨_,lift_nest (xs:=xs) (ys:=ys ++ a :: ws) (v:=changeRoot j b) extend k,?_⟩
  have step := pay _ b tail reaches lo hk
  dsimp only at step
  rw [depth_join,depth_join] at step
  rw [depth_join,depth_join]
  exact step

variable [seed : Seed]

def Perform (p t : T) : Prop :=
  ∀ (rest : List T), root (plug p rest) = 0 →
    ∃ q, Full q t ∧ Strict (plug q rest) (plug p rest) ∧
      mass (plug q rest) ≤ factor * mass (plug p rest)

theorem Perform.under_stack (res : ∃ q, Full q t ∧ Strict q p ∧ mass q ≤ factor * mass p) :
    Perform p t := by
  intro rest _
  obtain ⟨q,h,d,m⟩ := res
  exact ⟨q,h,under rest d,stack_size (by have := five_le; omega) rest m⟩

theorem Perform.pre (cut : Thin p q) (after : Perform q t) : Perform p t := by
  intro rest z
  have trim := cut.lift rest
  have zero : root (plug q rest) = 0 := by have := trim.2.2; omega
  obtain ⟨s,h,d,m⟩ := after rest zero
  exact ⟨s,h,trim.before d,Nat.le_trans m (Nat.mul_le_mul_left _ trim.2.1)⟩

theorem Perform.wrap (W : Weak (root a) xs) (after : Perform (x ⊙ y) (f ⊙ a)) :
    Perform (plug (x ⊙ y) xs) (f ⊙ a) := by
  intro rest z
  obtain ⟨q,h,d,m⟩ := after (xs ++ rest) (by rwa [depth_join])
  rw [depth_join,depth_join] at d m
  exact ⟨_,wrap_many h W,d,m⟩

theorem copy_main (h : Full p (plug (atom (j+1)) xs ⊙ u))
    (hi : High j xs) (hk : k ≤ 4) :
    Perform p (plug (nest xs (changeRoot j u) k) xs ⊙ u) := by
  obtain ⟨f,a,ws,F,U,W,D⟩ := peel h
  obtain ⟨l,ys,G,H,T,L⟩ := unwind F hi
  have E := T.trans ((Thin.expose G.root_le).lift ys)
  apply Perform.pre D
  apply Perform.wrap W
  apply Perform.pre (E.right a)
  intro rest z
  obtain ⟨s,B,d,m⟩ := anchor L U H hk rest z
  exact ⟨_,.app (L B) U,d,Nat.le_trans m (Nat.mul_le_mul_right _ five_le)⟩

theorem burst (h : Full p t) (e : Burst v t) : Perform p v := by
  induction e generalizing p with
  | drop => exact Perform.under_stack (drop h)
  | «repeat» _ _ _ hk => exact Perform.under_stack (dup_main h hk)
  | copy _ _ _ _ hi _ hk => exact copy_main h hi hk
  | left _ _ ih =>
    obtain ⟨f,a,ws,F,A,W,D⟩ := peel h
    apply Perform.pre D
    apply Perform.wrap W
    intro rest z
    obtain ⟨q,B,d,m⟩ := ih F (a :: rest) z
    exact ⟨_,.app B A,d,m⟩

end Spacer

def Rep (logical physical : T) := Full physical logical

theorem Rep.same (t : T) : Rep t t := Enc.ident t

variable [seed : Seed]

/-- Each logical burst and its subsequent edits have a nonempty
physical implementation. At most four copies of the old tree are
added. A zero move can also use the full seed. -/
theorem simulate_scaled {a b p : T} (r : Rep a p) (h : Logical a b) (z : root p = 0) :
    ∃ q, Rep b q ∧ Relation.TransGen Phys q p ∧ mass q ≤ Spacer.factor * mass p := by
  obtain ⟨v,e,g⟩ := h
  obtain ⟨q,Q,d,m⟩ := Spacer.burst r e [] z
  exact ⟨q,Q.edits g,d,m⟩

omit seed in
theorem simulate_five {a b p : T} (r : Rep a p) (h : @Logical ⟨1⟩ a b) (z : root p = 0) :
    ∃ q, Rep b q ∧ Relation.TransGen Phys q p ∧ mass q ≤ 5 * mass p :=
  @simulate_scaled ⟨1⟩ _ _ _ r h z

end Bridge.TreeRank
