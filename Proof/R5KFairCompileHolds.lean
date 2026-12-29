import R5KFairCompileFrame

/-! The numerical and the NNF fragments use one well-founded recursion.
Raw contracts are defined for all inputs. The proof interpreter checks
availability of the assignment separately, including at eigenvariables. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairCompile
open R5KLowerGap R5KLowerRestart.FairRun R5KLogic R5KWorlds
abbrev Obj := ℕ × List X
def shift (f : X → X) (u : Obj) : Obj := (u.1,u.2.map f)
def Avail (w : World) (u : Obj) := ∀ x ∈ u.2, x ∈ w.S

inductive Tag where
  | num (s : Bool) (a : NumF)
  | src (a : N Obj)
open Tag

def move (f : X → X) : Tag → Tag
  | num s a => num s a
  | src a => src (a.map (shift f))

def flip : Tag → Tag
  | num s a => num (!s) a
  | src a => src a.dual

def positive : Tag → Bool
  | num s _ => s
  | src (.atom s _ _ _) | src (.bin s _ _) => s
  | src (.quant s _) => !s

def depth : Tag → ℕ
  | num _ a => a.depth
  | src a => a.depth

def fee (t : Tag) := 2 * depth t + if positive t then 1 else 2

@[simp] theorem shift_id : shift id = id := by funext u; simp [shift]
@[simp] theorem shift_comp (g f : X → X) : shift g ∘ shift f = shift (g ∘ f) := by
  funext u; simp [shift]
@[simp] theorem map_id {α} (a : N α) : a.map id = a := by
  induction a <;> simp_all [N.map]
@[simp] theorem move_id (t : Tag) : move id t = t := by cases t <;> simp [move]
@[simp] theorem move_comp (g f : X → X) (t : Tag) : move g (move f t) = move (g ∘ f) t := by
  cases t <;> simp [move]
@[simp] theorem flip_flip (t : Tag) : flip (flip t) = t := by cases t <;> simp [flip]
@[simp] theorem move_flip (f : X → X) (t : Tag) : move f (flip t) = flip (move f t) := by
  cases t <;> simp [move,flip]
@[simp] theorem depth_flip (t : Tag) : depth (flip t) = depth t := by cases t <;> simp [depth,flip]
@[simp] theorem pos_flip (t : Tag) : positive (flip t) = !positive t := by
  cases t with
  | num => rfl
  | src a => cases a <;> rfl
@[simp] theorem pos_move (f : X → X) (t : Tag) : positive (move f t) = positive t := by
  cases t with
  | num => rfl
  | src a => cases a <;> rfl
@[simp] theorem fee_move (f : X → X) (t : Tag) : fee (move f t) = fee t := by
  have h : depth (move f t) = depth t := by cases t <;> simp [depth,move]
  simp [fee,h]

abbrev Body := World → (Tag → Prop) → Obj → Obj → Prop

def duty (B : Body) (v : World) (h : Tag → Prop) (t : Tag) : Prop :=
  if positive t then match t with
    | num _ (.test p) => p
    | num _ (.num i) => i ∈ v.A
    | num _ (.imp a b) => h (num true a) → ¬h (num false b)
    | num _ (.all _ A) => ∀ i, ¬h (num false (A i))
    | src (.atom _ eq x y) => if eq then x = y else B v h x y
    | src (.bin _ a b) => ¬h (src a.dual) ∧ ¬h (src b.dual)
    | src (.quant _ p) => ∀ u, Avail v u → ¬h (src (p.inst u).dual)
  else ¬h (flip t)

def step (B : Body) (o : OrderD) (ρ : Valuation) (w : World)
    (h : (v : World) → v.d < w.d → Tag → Prop) (t : Tag) :=
  ∃ x ∈ w.S, fee t ≤ w.L ∧ Edge (fee t) x w.d.val ∧
    ∀ (v : World) f (j : Future w v x f), Lose o ρ v → duty B v (h v j.lt) (move f t)

def H (B : Body) (o : OrderD) (ρ : Valuation) : World → Tag → Prop :=
  (o.wf.onFun (f := World.d)).fix (C := fun _ => Tag → Prop) (step B o ρ)

variable {w v : World} {q r : ℕ} {f : X → X} {o : OrderD} {ρ : Valuation} {B : Body} {t : Tag}

theorem holds : H B o ρ w t ↔ ∃ x ∈ w.S, fee t ≤ w.L ∧ Edge (fee t) x w.d.val ∧
    ∀ (v : World) f, Future w v x f → Lose o ρ v → duty B v (H B o ρ v) (move f t) := by
  unfold H
  rw [WellFounded.fix_eq]; rfl

theorem H.carry (h : H B o ρ w t) (p : Keep w v q f) (l : fee t < q) :
    H B o ρ v (move f t) := by
  obtain ⟨x,m,j,e,d⟩ := holds.mp h
  rw [holds,fee_move]
  exact ⟨_,p.mem (whole m),j.trans p.reg,p.terminal m j l e,
    fun u g k => by rw [move_comp]; exact d u _ (compose p.toPlace (whole m) k)⟩

theorem expose (l : Lose o ρ w) (h : H B o ρ w t) :
    ∃ v f, Keep w v (fee t) f ∧ v.A = w.A ∧ Lose o ρ v ∧ duty B v (H B o ρ v) (move f t) := by
  obtain ⟨_,m,_,e,d⟩ := holds.mp h
  obtain ⟨v,f,p,k,_,a,_⟩ := reflect m e 0
  have lv := l.down k.lt.le a
  exact ⟨v,f,p,a,lv,d _ _ k lv⟩

theorem clash (l : Lose o ρ w) (h : H B o ρ w t) (k : H B o ρ w (flip t))
    (p : positive t = true) : False := by
  obtain ⟨_,_,u,_,_,d⟩ := expose l k
  rw [duty.eq_def,pos_move,pos_flip,p] at d
  simp only [Bool.not_true,Bool.false_eq_true,if_false,move_flip,flip_flip] at d
  exact d (h.carry u (by simp [fee,p]))

theorem conflict (l : Lose o ρ w) (h : H B o ρ w t) (k : H B o ρ w (flip t)) : False := by
  cases p : positive t with
  | true => exact clash l h k p
  | false => exact clash l k (by rwa [flip_flip]) (by simp [p])

structure Down (o : OrderD) (ρ : Valuation) (w v : World) (q r : ℕ) (f : X → X) : Prop
    extends Keep w v q f where
  lose : Lose o ρ v
  paid : Pay v r

theorem attempt (l : Lose o ρ w) (pay : Pay w q) (lt : r < q) (low : fee t < r) :
    ∃ v f, Down o ρ w v q r f ∧
      (H B o ρ v (move f t) ∨ ¬duty B v (H B o ρ v) (move f t)) := by
  obtain ⟨v,f,x,a⟩ := fresh pay lt
  by_cases d : ∀ u g, Future v u x g → Lose o ρ u → duty B u (H B o ρ u) (move g (move f t))
  · refine ⟨v,f,⟨a.toKeep,l.down a.lt.le a.same,a.paid⟩,.inl ?_⟩
    rw [holds,fee_move]
    exact ⟨x,a.memx,low.le.trans a.registered,lower a.edge low.le,d⟩
  push Not at d
  obtain ⟨u,g,h,lv,bad⟩ := d
  obtain ⟨p,k⟩ := a.follow h
  rw [move_comp] at bad
  exact ⟨u,_,⟨p,lv,k⟩,.inr bad⟩

theorem chooseTag (l : Lose o ρ w) (pay : Pay w q) (lt : r < q) (low : 2*depth t + 2 < r) :
    ∃ v f, Down o ρ w v q r f ∧
      (H B o ρ v (move f t) ∨ H B o ρ v (move f (flip t))) := by
  have chooseNeg {a : Tag} (p : positive a = false) (low' : 2*depth a + 2 < r) :
      ∃ v f, Down o ρ w v q r f ∧
        (H B o ρ v (move f a) ∨ H B o ρ v (move f (flip a))) := by
    obtain ⟨v,f,k,h⟩ := attempt (B := B) (t := a) l pay lt (by simpa [fee,p] using low')
    simp only [duty,pos_move,p,Bool.false_eq_true,if_false,not_not,move_flip] at h ⊢
    exact ⟨v,f,k,h⟩
  cases p : positive t with
  | false => exact chooseNeg p low
  | true =>
    obtain ⟨v,f,k,h⟩ := chooseNeg (a := flip t) (by simp [p]) (by simpa using low)
    rw [flip_flip] at h
    exact ⟨v,f,k,h.symm⟩

theorem fail (l : Lose o ρ w) (pay : Pay w q) (lt : r < q) (low : 2*depth t + 2 < r)
    (neg : H B o ρ w (flip t)) : ∃ v f, Down o ρ w v q r f ∧ ¬duty B v (H B o ρ v) (move f t) := by
  obtain ⟨v,f,k,h|d⟩ := attempt (B := B) (t := t) l pay lt (by unfold fee; split <;> omega)
  · have n := neg.carry k.toKeep (by rw [fee,depth_flip]; split <;> omega)
    rw [move_flip] at n
    exact (conflict k.lose h n).elim
  exact ⟨v,f,k,d⟩
end R5KFairCompile
