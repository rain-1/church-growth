import Church.Beta

/-! Parallel reduction on the actual de Bruijn syntax used for the programs.
Contracting all original redexes gives a common successor for any two
parallel steps. We use this to compare arbitrary successful paths with
the particular normal-form witnesses produced by the hydra simulation. -/
namespace Church.Beta
open T

private theorem shifts_far (t : T) (k d r j : Nat) :
    shift k (d+r+j) (shift r j t) = shift r j (shift k (d+j) t) := by
  induction t generalizing j with
  | var i =>
    by_cases h : i < j
    · simp [shift,h,show i < d+j by omega,show i < d+r+j by omega]
    by_cases h' : i < d+j
    · simp [shift,h,h',show i+r < d+r+j by omega]
    · simp [shift,h,h',show ¬i+r < d+r+j by omega,show ¬i+k < j by omega,
        show i+r+k=i+k+r by omega]
  | lam t ih =>
    simp only [shift, Nat.add_assoc, T.lam.injEq]
    simpa only [Nat.add_assoc] using ih (j+1)
  | app _ _ f x => simp only [shift, f, x]

private theorem shifts_near (t : T) (k r j d : Nat) (h : j ≤ r) :
    shift k (j+d) (shift r d t) = shift (r+k) d t := by
  induction t generalizing d with
  | var i =>
    simp only [shift]
    split <;> simp only [shift] <;> split <;> first | rfl | omega | congr 1; omega
  | lam t ih => simpa only [shift, Nat.add_assoc, T.lam.injEq] using ih (d+1)
  | app _ _ f x => simp only [shift, f, x]

private theorem sub_inside (t x : T) (j r d : Nat) (h : j ≤ r) :
    sub x (j+d) (shift (r+1) d t) = shift r d t := by
  induction t generalizing d with
  | var i =>
    by_cases g : i < d
    · simp [shift,sub,g,show i < j+d by omega]
    · simp [shift,sub,g,show ¬i+(r+1) < j+d by omega,show i+(r+1) ≠ j+d by omega]
  | lam t ih => simpa only [sub, shift, Nat.add_assoc, T.lam.injEq] using ih (d+1)
  | app _ _ f a => simp only [shift, sub, f, a]

private theorem shift_beta (t x : T) (k d r : Nat) :
    shift k (d+r) (sub x r t) = sub (shift k d x) r (shift k (d+r+1) t) := by
  induction t generalizing r with
  | var i =>
    rcases Nat.lt_trichotomy i r with h|rfl|h
    · simp [sub,shift,h,show i < d+r+1 by omega,show i < d+r by omega]
    · simp [sub,shift,show i < d+i+1 by omega]
      exact shifts_far x k d i 0
    · by_cases s : i < d+r+1
      · simp [sub,shift,s,show i-1 < d+r by omega,show ¬i < r by omega,Ne.symm (Nat.ne_of_lt h)]
      · simp [sub,shift,s,show ¬i < r by omega,Ne.symm (Nat.ne_of_lt h),show ¬i-1 < d+r by omega,
          show ¬i+k < r by omega,show i+k ≠ r by omega,show i-1+k=i+k-1 by omega]
  | lam t ih => simpa only [sub,shift,Nat.add_assoc,T.lam.injEq] using ih (r+1)
  | app _ _ f a => simp only [shift,sub,f,a]

private theorem sub_above (t x : T) (k d r : Nat) (h : r ≤ d) :
    sub x (d+k) (shift k r t) = shift k r (sub x d t) := by
  induction t generalizing d r with
  | var i =>
    rcases Nat.lt_trichotomy i d with l|rfl|l
    · by_cases s : i < r
      · simp [sub,shift,s,l,show i < d+k by omega]
      · simp [sub,shift,s,l]
    · simp [sub,shift,Nat.not_lt.mpr h]
      exact (shifts_near x k i r 0 h).symm
    · simp [sub,shift,show ¬i < r by omega,show ¬i < d by omega,Ne.symm (Nat.ne_of_lt l),
        show ¬i-1 < r by omega,show i+k-1=i-1+k by omega]
  | lam t ih =>
    simpa only [sub,shift, Nat.add_right_comm d k 1,T.lam.injEq] using
      ih (d+1) (r+1) (by omega)
  | app _ _ f a => simp only [sub,shift,f _ _ h,a _ _ h]

private theorem twice (t x y : T) (d r : Nat) :
    sub x (d+r) (sub y r t) = sub (sub x d y) r (sub x (d+r+1) t) := by
  induction t generalizing r with
  | var i =>
    rcases Nat.lt_trichotomy i r with h|rfl|h
    · simp [sub,h,show i < d+r+1 by omega,show i < d+r by omega]
    · simp [sub,show i < d+i+1 by omega,sub_above y x i d 0 (Nat.zero_le _)]
    · rcases Nat.lt_trichotomy i (d+r+1) with l|rfl|l
      · simp [sub,l,show ¬i < r by omega,Ne.symm (Nat.ne_of_lt h),show i-1 < d+r by omega]
      · simp [sub,show ¬d+r+1 < r by omega,show d+r+1 ≠ r by omega]
        exact (sub_inside x (sub x d y) r (d+r) 0 (by omega)).symm
      · simp [sub,show ¬i < d+r+1 by omega,Ne.symm (Nat.ne_of_lt l),show ¬i < r by omega,Ne.symm (Nat.ne_of_lt h),
          show ¬i-1 < d+r by omega,show i-1 ≠ d+r by omega,show ¬i-1 < r by omega,
          show i-1 ≠ r by omega]
  | lam t ih => simpa only [sub,Nat.add_assoc,T.lam.injEq] using ih (r+1)
  | app _ _ f a => simp only [sub,f,a]

/-- Contract any set of original redexes, including nested ones. -/
inductive Sim : T → T → Prop
  | var (i : Nat) : Sim (.var i) (.var i)
  | lam {a b} : Sim a b → Sim (.lam a) (.lam b)
  | app {a b x y} : Sim a b → Sim x y → Sim (.app a x) (.app b y)
  | beta {a b x y} : Sim a b → Sim x y → Sim (.app (.lam a) x) (sub y 0 b)

variable {a b c x y : T}

theorem Sim.refl (a : T) : Sim a a := by
  induction a with
  | var => exact .var _
  | lam _ h => exact .lam h
  | app _ _ f x => exact .app f x

theorem Sim.shifted (h : Sim a b) (k d : Nat) : Sim (shift k d a) (shift k d b) := by
  induction h generalizing d with
  | var => exact .refl _
  | lam _ ih => exact .lam (ih _)
  | app _ _ ih ig => exact .app (ih d) (ig d)
  | @beta a b x y _ _ ih ig =>
    have e := shift_beta b y k d 0
    simp only [Nat.add_zero] at e
    rw [e]
    exact .beta (ih (d+1)) (ig d)

theorem Sim.subst (h : Sim a b) (g : Sim x y) (d : Nat) : Sim (sub x d a) (sub y d b) := by
  induction h generalizing d with
  | var =>
    simp only [sub]
    split
    · exact .refl _
    split
    · exact g.shifted _ _
    · exact .refl _
  | lam _ ih => exact .lam (ih _)
  | app _ _ ih ig => exact .app (ih d) (ig d)
  | @beta a b v w _ _ ih ig =>
    have e := twice b y w d 0
    simp only [Nat.add_zero] at e
    rw [e]
    exact .beta (ih (d+1)) (ig d)

/-- Fully develop the redexes already present. -/
def develop : T → T
  | var i => var i
  | lam a => lam (develop a)
  | app (lam a) x => sub (develop x) 0 (develop a)
  | app a x => app (develop a) (develop x)

theorem Sim.finish (h : Sim a b) : Sim b (develop a) := by
  induction h with
  | var => exact .var _
  | lam _ ih => exact .lam ih
  | beta _ _ ih ig => exact ih.subst ig 0
  | @app a b x y f _ ih ig =>
    cases a with
    | var => exact .app ih ig
    | app => exact .app ih ig
    | lam a =>
      cases f
      cases ih with
      | lam u => exact .beta u ig

theorem Sim.reduce (h : Sim a b) : Red a b := by
  induction h with
  | var => exact .refl _
  | lam _ ih => exact .under ih
  | app _ _ f x => exact (f.left _).trans (Red.right _ x)
  | beta _ _ f x => exact ((f.under.left _).trans (Red.right _ x)).trans (.beta _ _)

private inductive Chain : T → T → Prop
  | done (a : T) : Chain a a
  | cons {a b c : T} : Sim a b → Chain b c → Chain a c

private theorem Chain.trans (h : Chain a b) (g : Chain b c) : Chain a c := by
  induction h with
  | done => exact g
  | cons f _ ih => exact .cons f (ih g)

private theorem Chain.map (h : Chain a b) (f : T → T)
    (step : ∀ {u v}, Sim u v → Sim (f u) (f v)) : Chain (f a) (f b) := by
  induction h with
  | done => exact .done _
  | cons g _ ih => exact .cons (step g) ih

private theorem Red.chain (h : Red a b) : Chain a b := by
  induction h with
  | refl => exact .done _
  | beta => exact .cons (.beta (.refl _) (.refl _)) (.done _)
  | trans _ _ f g => exact f.trans g
  | left _ x ih => exact ih.map (fun t => app t x) (fun u => .app u (.refl x))
  | right x _ ih => exact ih.map (app x) (fun u => .app (.refl x) u)
  | under _ ih => exact ih.map lam (fun u => .lam u)

private theorem Chain.strip (h : Chain a b) (g : Sim a c) :
    ∃ d, Sim b d ∧ Chain c d := by
  induction h generalizing c with
  | done => exact ⟨_, g, .done _⟩
  | cons f _ ih =>
    obtain ⟨d,u,v⟩ := ih f.finish
    exact ⟨d,u,.cons g.finish v⟩

private theorem Chain.join (h : Chain a b) (g : Chain a c) :
    ∃ d, Chain b d ∧ Chain c d := by
  induction h generalizing c with
  | done => exact ⟨_,g,.done _⟩
  | cons f _ ih =>
    obtain ⟨u,i,j⟩ := g.strip f
    obtain ⟨d,p,q⟩ := ih j
    exact ⟨d,p,.cons i q⟩

private theorem Chain.reduce (h : Chain a b) : Red a b := by
  induction h with
  | done => exact .refl _
  | cons f _ ih => exact f.reduce.trans ih

theorem Red.confluent (h : Red a b) (g : Red a c) : ∃ d, Red b d ∧ Red c d := by
  obtain ⟨d,u,v⟩ := h.chain.join g.chain
  exact ⟨d,u.reduce,v.reduce⟩

theorem Red.fixed (h : Red a b) (normal : Normal a) : a = b := by
  induction h with
  | refl => rfl
  | beta => exact False.elim normal
  | trans _ _ f g =>
    have e := f normal
    exact e.trans (g (e ▸ normal))
  | @left a b _ x ih =>
    have n : Normal a := by cases a <;> first | exact And.left normal | exact False.elim normal
    exact congrArg (fun t => app t x) (ih n)
  | @right a b x _ ih =>
    have n : Normal a := by cases x <;> first | exact And.right normal | exact False.elim normal
    exact congrArg (app x) (ih n)
  | under _ ih => exact congrArg lam (ih normal)

theorem Red.normal_unique (h : Red a b) (g : Red a c) (hb : Normal b) (hc : Normal c) :
    b = c := by
  obtain ⟨_,u,v⟩ := h.confluent g
  exact (u.fixed hb).trans (v.fixed hc).symm

end Church.Beta
