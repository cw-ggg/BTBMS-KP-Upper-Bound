import R5KClosureOrder

/-! First-order local laws for the compiled program. Only the elementary
arithmetic laws cross the truth transfer. -/
set_option autoImplicit false
namespace R5KClosure
open OneY.PairPTO.ACA Geo Transfer PlanLanguage PairClause Raw Function
open OneY.PairPTO.Calibration
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} {P : N → Prop}

def names : ℕ → ℕ
  | 0 => fstIndex
  | 1 => sndIndex
  | 2 => lookupIndex
  | 3 => succIndex
  | _ => zeroIndex

def ops (R : RawModel W) : ℕ → N → N
  | 0 => R.left
  | 1 => R.right
  | 2 => R.lookup
  | 3 => R.S
  | _ => fun _ => R.zero

structure Fits (R : RawModel W) : Prop where
  left : W leftIndex = fun x y => R.left x = y
  right : W rightIndex = fun x y => R.right x = y

theorem fits (h : Transfer standard W P) (R : RawModel W) : Fits R where
  left := by
    rw [Second.Uniform.index_eq h (i:=leftIndex) (j:=fstIndex) (by
      rw [standard_left]
      exact funext fun x => funext fun y => propext (eq_comm.trans (standardModel.fst_graph x y).symm))]
    exact funext fun x => funext fun y => propext ((R.fst_graph x y).trans eq_comm)
  right := by
    rw [Second.Uniform.index_eq h (i:=rightIndex) (j:=sndIndex) (by
      rw [standard_right]
      exact funext fun x => funext fun y => propext (eq_comm.trans (standardModel.snd_graph x y).symm))]
    exact funext fun x => funext fun y => propext ((R.snd_graph x y).trans eq_comm)

theorem fit_nat : Fits RawModel.standardModel := ⟨standard_left,standard_right⟩

def chart (R : RawModel W) (q : Fits R) : Chart W names where
  G := ⟨R.pair,R.left,R.right,R.left_pair,R.right_pair,R.pair_unpair,q.left,q.right⟩
  op := ops R
  graph i := by
    funext x y
    apply propext
    match i with
    | 0 => exact (R.fst_graph _ _).trans eq_comm
    | 1 => exact (R.snd_graph _ _).trans eq_comm
    | 2 => exact (R.lookup_graph _ _).trans eq_comm
    | 3 => exact (R.succ_graph _ _).trans eq_comm
    | _+4 => exact (R.zero_graph _ _).trans eq_comm

abbrev slice (R : Raw W) (s : ℕ) (k x y : N) := W s (R.pair k x) (R.pair k y)

namespace Laws
open Term

def test (i : ℕ) := atom names (some i)
def lt := test lessIndex
def eqt := atom names none
def d (x i : Term) : Term := app 2 (pair (app 1 x) i)
def value (x i : Term) : Term := app 0 (d x i)

def agree (k : Term) := all' 4 (arr (lt (v 4) k) (eqt (d (v 1) (v 4)) (d (v 2) (v 4))))

def kb (f s : ℕ) :=
  let x := v 1
  let y := v 2
  let k := v 3
  let a := test f (v 0) x
  let b := test f (v 0) y
  let lx := app 0 x
  let ly := app 0 y
  let diff := Fml.ex 3 ((lt k lx).and ((lt k ly).and ((agree k).and (lt (d x k) (d y k)))))
  let ext := (agree ly).and (alt (lt ly lx) ((eqt lx ly).and (lt x y)))
  arr (test s (pair (v 0) x) (pair (v 0) y))
    (alt (a.neg.and (alt b (lt x y))) (a.and (b.and (alt diff ext))))

def localStep (f r : ℕ) (base : Bool) :=
  let k := v 0
  let x := v 1
  let i := v 2
  let j := app 3 i
  let a := value x j
  let b := value x i
  if base then arr (test f (app 4 k) x) (arr (lt j (app 0 x)) (test r a b))
  else arr (test f (app 3 k) x) (arr (lt j (app 0 x)) (test r (pair k a) (pair k b)))

def primary (s : ℕ) := arr (test s (v 0) (v 1)) (lt (app 0 (v 1)) (app 0 (v 0))).neg

theorem pure (f s b : ℕ) : (kb f s).Pure ∧ (localStep f b true).Pure ∧
    (localStep f s false).Pure ∧ (primary s).Pure := by
  simp [kb,agree,localStep,primary,all',arr,alt,eqt,lt,test,Fml.Pure,atom_pure]

variable (R : RawModel W) (q : Fits R) (f s : ℕ) (ρ : ℕ → N)
include q

set_option maxHeartbeats 850000 in
theorem kb_real : (kb f s).Real W P ρ ↔ (slice R.toRaw s (ρ 0) (ρ 1) (ρ 2) →
    GuardKB.Lt (W f (ρ 0)) (Raw.len R) (Raw.digit R) (ρ 1) (ρ 2)) := by
  simp (disch:=decide) only [kb,agree,lt,test,eqt,d,real_arr,real_alt,real_all,Fml.Real,
    real_atom (chart R q),PlanLanguage.read,Term.val,chart,ops,update_self,update_of_ne,
    R.less,slice,GuardKB.Lt,Raw.len,Raw.digit]

def Desc (R : RawModel W) (p : N → Prop) (L : N → N → Prop) (x i : N) :=
  p x → R.S i < Raw.len R x → L (R.left (Raw.digit R x (R.S i))) (R.left (Raw.digit R x i))

theorem base_real : (localStep f s true).Real W P ρ ↔
    Desc R (W f R.zero) (W s) (ρ 1) (ρ 2) := by
  simp only [localStep,lt,test,value,d,real_arr,real_atom (chart R q),PlanLanguage.read,Term.val,
    chart,ops,R.less,Desc,Raw.len,Raw.digit,if_true]

theorem next_real : (localStep f s false).Real W P ρ ↔
    Desc R (W f (R.S (ρ 0))) (slice R.toRaw s (ρ 0)) (ρ 1) (ρ 2) := by
  simp only [localStep,lt,test,value,d,real_arr,real_atom (chart R q),PlanLanguage.read,Term.val,
    chart,ops,R.less,Desc,Raw.len,Raw.digit,Bool.false_eq_true,if_false,slice]

theorem primary_real : (primary s).Real W P ρ ↔ (W s (ρ 0) (ρ 1) → ¬R.left (ρ 1) < R.left (ρ 0)) := by
  simp only [primary,lt,test,real_arr,Fml.Real,real_atom (chart R q),PlanLanguage.read,Term.val,
    chart,ops,R.less]
end Laws

abbrev index (B : Presentation) := indexOf (whole B).index

theorem nat_slice (B : Presentation) (k : ℕ) :
    slice RawModel.standardModel.toRaw (index B) k = tree (edge B k) := by
  funext x y
  change standard (indexOf (whole B).index) (Nat.pair k x) (Nat.pair k y) = _
  rw [standard_order]
  change sum B (Nat.pair k x) (Nat.pair k y) = _
  simp [sum,lab]

structure Local (R : RawModel W) (f s b : ℕ) : Prop where
  kb : ∀ k x y, slice R.toRaw s k x y →
    GuardKB.Lt (W f k) (Raw.len R) (Raw.digit R) x y
  base : ∀ x i, Laws.Desc R (W f R.zero) (W b) x i
  next : ∀ k x i, Laws.Desc R (W f (R.S k)) (slice R.toRaw s k) x i
  primary : ∀ x y, W s x y → ¬R.left y < R.left x

open Laws

theorem natural (B : Presentation) {f : ℕ} (e : standard f = flags B) :
    Local RawModel.standardModel f (index B) (indexOf B.index) where
  kb k x y := by
    rw [e,nat_slice]
    exact id
  base x i := by
    unfold Desc
    rw [standard_order,e,show RawModel.standardModel.S = (fun i : ℕ => i+1) from rfl,
      show RawModel.standardModel.left = lab from rfl]
    exact fun h l => sound B _ _ (h i l)
  next k x i := by
    unfold Desc
    rw [nat_slice,e,show RawModel.standardModel.S = (fun i : ℕ => i+1) from rfl,
      show RawModel.standardModel.left = lab from rfl]
    exact fun h l => h i l
  primary x y := by
    rw [index,standard_order]
    change sum B x y → ¬ lab y < lab x
    rintro (l|⟨l,_⟩)
    · exact l.not_gt
    exact not_lt.mpr l.le

def env (a b c : N) (i : ℕ) : N := if i = 0 then a else if i = 1 then b else c

theorem transfer (B : Presentation) (R : RawModel W) (h : Transfer standard W P) :
    ∃ f, Local R f (index B) (indexOf B.index) := by
  obtain ⟨f,e⟩ := h.pr (flags_pr B)
  have nat := natural B e
  obtain ⟨p,q,r,u⟩ := Laws.pure f (index B) (indexOf B.index)
  have t := fits h R
  refine ⟨f,?_⟩
  constructor
  · intro k x y
    exact (kb_real R t _ _ (env k x y) (P:=P)).mp
      (h.truth _ p (fun ρ => (kb_real _ fit_nat _ _ ρ).mpr (nat.kb _ _ _)) _)
  · intro x i
    exact (base_real R t _ _ (env x x i) (P:=P)).mp
      (h.truth _ q (fun ρ => (base_real _ fit_nat _ _ ρ).mpr (nat.base _ _)) _)
  · intro k x i
    exact (next_real R t _ _ (env k x i) (P:=P)).mp
      (h.truth _ r (fun ρ => (next_real _ fit_nat _ _ ρ).mpr (nat.next _ _ _)) _)
  · intro x y
    exact (primary_real R t _ (env x y y) (P:=P)).mp
      (h.truth _ u (fun ρ => (primary_real _ fit_nat _ ρ).mpr (nat.primary _ _)) _)
end
end R5KClosure
