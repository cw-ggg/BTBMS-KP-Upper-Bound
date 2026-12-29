import R5KNextFixedLevels
set_option autoImplicit false
noncomputable section
namespace R5KNextFixed
open R5KLowerRestart R5KLowerRestart.Inner R5KLowerGap R5KVarySeed Ordinal BTBMS
open R5KFairLevels (O)
open R5KFairCompile (D OrderD Inc)
open R5KLowerRestart.FairRun (graph X route)
variable {p q : Key} {k t i : ℕ} {o : OrderD} {α β : O} {P : Family k}

/-- 只需严格高于 J₀ 的边。即使未达到 J₁ 也能添入任意多个早名。 -/
theorem enlarge {f : ℕ → X} {x y z : X} (a : Early i f x) (s : Scoped i q)
    (e : route.Edge x y (cost f q)) (low : J 0 < q) (zx : z < x) (n : ℕ) :
    ∃ g, Early (i+n) g x ∧ route.Edge x y (cost g q) := by
  induction n with
  | zero => exact ⟨f,a,e⟩
  | succ n ih =>
    obtain ⟨g,h,u⟩ := ih
    have sc := s.mono (Nat.le_add_right i n)
    obtain ⟨v,_,l,b,_⟩ := fresh h sc u ((Certificate.rung 0).mono (Nat.zero_le _)) le_rfl low zx
    let r (j : ℕ) := if j < i+n then g j else v
    have eq : cost r q = cost g q := by
      funext w
      exact sc.eq (f:=w ∘ r) (g:=w ∘ g) fun j hj => congrArg w (if_pos hj)
    refine ⟨r,⟨?_,?_⟩,by rw [eq]; exact u⟩
    · intro j k jk m
      unfold r; rw [if_pos (show j < i+n by omega)]
      split
      next w => exact h.inc j k jk w
      exact b.low j (by omega)
    intro j m
    unfold r; split
    next w => exact h.low j w
    exact l

def Uniform (o : OrderD) (p : Key) (α : O) := ∀ i, Credit o i p α

theorem Uniform.raise (h : Uniform o p α) (pos : 0 < α) (cert : Certificate i p)
    (lo : J 0 ≤ p) (lt : p < q) : Uniform o q (α * omega0) := by
  intro j
  constructor
  intro f x y r a s l e z zx
  obtain ⟨g,b,u⟩ := enlarge a s e ((lo.trans_lt lt).trans_le l) (z:=z.val) zx i
  have v := (h (j+i)).raise pos (cert.mono (Nat.le_add_left i j)) lo lt
  exact v.bound (x:=x) b (s.mono (Nat.le_add_right _ _)) l u z zx

theorem Flex.credit (g : Flex P β) (r : Ready P t p q) (pt : 0 < t)
    (lo : J 0 ≤ p) (h : Uniform o p α) (pos : 0 < α) : Uniform o q (α * omega0 ^ β) := by
  induction g generalizing q with
  | zero => rw [opow_zero,mul_one]; exact fun i => (h i).mono (r.valid pt lo).1
  | up s _ ih =>
    obtain ⟨u,l,v⟩ := r.save pt s
    obtain ⟨le,j,c⟩ := v.valid pt lo
    rw [opow_succ,← mul_assoc]
    exact (ih v).raise (mul_pos pos (opow_pos _ omega0_pos)) c (lo.trans le) l
  | via s _ ih =>
    obtain ⟨u,l,v⟩ := r.move pt s
    exact fun i => (ih v i).mono l
  | lim l f cf _ ih =>
    intro j
    constructor
    intro u x y w early sq le e z zx
    apply le_of_not_gt
    intro low
    have norm := ((isNormal_add_right (Inc o z)).comp (isNormal_mul_right pos)).comp
      (isNormal_opow one_lt_omega0)
    obtain ⟨a,v,b⟩ := (norm.lt_iff_exists_lt l).mp low
    obtain ⟨n,m⟩ := cf a v
    exact (b.trans (norm.strictMono m)).not_ge ((ih n r j).bound early sq le e z zx)

variable {b n : ℕ} {x z : D} {y : X}

theorem step (h : Uniform o (J b) α) (p : 0 < α) : Uniform o (J (b+1)) (α * Z 3) := by
  have a := (series 3 0).credit (ladderReady b) (Nat.succ_pos _) (prices.monotone (Nat.zero_le _)) h p
  rw [fixed] at a
  simpa using a

theorem steps (h : Uniform o (J b) α) (p : 0 < α) (n : ℕ) :
    Uniform o (J (b+(2+(n+1)))) (α * stage n) := by
  obtain ⟨F,g,m⟩ := nextPath (series 3) 0 (n+1)
  have u := g.credit (moreReady m b) (Nat.succ_pos _) (prices.monotone (Nat.zero_le _)) h p
  rw [← stageFixed n]; exact u

theorem Uniform.bound (h : Uniform o (J n) α) (e : graph.edge (J n) x.val y) (l : z < x) :
    Inc o z + α ≤ Inc o x := by
  let f : ℕ → X := fun _ => x.val
  have a : Early 0 f x.val := ⟨fun _ _ _ m => by omega,fun _ m => by omega⟩
  apply (h 0).bound (x:=x) (y:=y) a (closed_J _) le_rfl _ z l
  rw [cost_J]; exact e

theorem single (o : OrderD) (e : graph.edge (J 1) x.val y) (l : z < x) :
    Inc o z + Z 3 ≤ Inc o x := by
  have h : Uniform o (J 0) 1 := fun i => R5KVarySeed.unit o i _
  simpa using (step h one_pos).bound e l

theorem interval (o : OrderD) (e : graph.edge (J (2+(n+1))) x.val y) (l : z < x) :
    Inc o z + stage n ≤ Inc o x := by
  have h : Uniform o (J 0) 1 := fun i => R5KVarySeed.unit o i _
  have v := steps h one_pos n
  rw [Nat.zero_add,one_mul] at v
  exact v.bound e l

#print axioms single
#print axioms interval
end R5KNextFixed
