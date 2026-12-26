import R5TranslateAtoms
import R5TranslateNumberConcrete

/-! 调用参数用原数域的配对编码。只把既有检查和地址程序取成图，不增加头检验。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5TranslateMatrix
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslateVerified
open R5TranslatePool (AtomRule Diagram Maps Bundle recover small)
open R5TranslateNumber (State Call Room Tracks Reads Tags Form MatrixRead)
open Raw (PR PRPred)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)

section
variable {α : Type} [LinearOrder α] [_root_.Zero α] {W : ℕ → α → α → Prop} (r : RawModel W)

def bound (z : α) := r.left (r.left z)
def limit (z : α) := r.left (r.right (r.left z))
def ctx (z : α) := r.right (r.right (r.left z))
def result (z : α) := out r (ctx r z) (r.right z)
def destAt (s : Bool) (w : α) := dst r s (ctx r (r.left w)) (r.right w)

def clearAt (s : Bool) (z : α) := ∀ i, i < bound r z →
  r.S (dep r (r.right z)) < dst r s (ctx r z) i

def ready (z : α) := Syntax r r.zero (r.right z) ∧ r.right z < bound r z ∧
  Fits r (limit r z) (ctx r z) (r.right z) ∧ Forest r (limit r z) (bound r z) ∧
  clearAt r false z ∧ clearAt r true z

theorem pr_clear (s : Bool) : PRPred (fun r => clearAt r s) := by
  have d := (heightP.pr.comp PR.id.left.right).succ
  have u := (destP s).pr.comp (PR.id.left.left.right.right.pair PR.id.right)
  refine ((d.lt u).allBound PR.id.left.left).of_iff ?_
  intro N l z W r i
  simp only [clearAt,bound,dep,R5TranslateVerified.dst,ctx,r.left_pair,r.right_pair]

theorem pr_ready : PRPred ready := by
  have b := PR.id.left.left
  have l := PR.id.left.right.left
  have e := PR.id.left.right.right
  have p := PR.id.right
  exact (pr_syntax PR.zero p).and ((p.lt b).and ((pr_fits l e p).and
    ((pr_forest l b).and ((pr_clear false).and (pr_clear true)))))
end

theorem graph_pr {f : Raw.Func} (a : PR f) : ∃ g, GraphOf L (f R) g := by
  obtain ⟨c,_,p⟩ := a
  obtain ⟨g,t⟩ := R5AdmissibleModel.graph L.original (Raw.runIndex c)
  refine ⟨g,fun i j => (t i j).trans ((R.graph c i j).trans ?_)⟩
  exact ⟨fun h => R.functional _ _ _ _ h (p R i),fun h => h.symm ▸ p R i⟩

theorem set_pr {P : Raw.Pred} (a : PRPred P) : ∃ g, ∀ i : N L,
    Mem (inL V) i.val g ↔ P R i := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨c,_,p⟩ := a
  obtain ⟨g,t⟩ := R5AdmissibleModel.graph L.original (Raw.runIndex c)
  obtain ⟨b,d⟩ := L.H.class_kp.separate L.H.natural
    (P:=fun i => Graph.Entry (inL V) g i R.one.val) (by kp_form)
  exact ⟨b,fun i => (d _).trans ((and_iff_right i.property).trans
    ((t i _).trans ((R.graph c i _).trans (p R i))))⟩

structure Tables where
  checks : Obj V
  output : Obj V
  validCodes : Obj V
  names : Obj V
  slots : Bool → Obj V
  checked : ∀ z : N L, Mem (inL V) z.val checks ↔ ready R z
  produced : GraphOf L (result R) output
  valid : ∀ p : N L, Mem (inL V) p.val validCodes ↔ ∃ x, Syntax R x p
  covered : ∀ w : N L, Mem (inL V) w.val names ↔ R.right w < bound R (R.left w)
  address : ∀ s, GraphOf L (destAt R s) (slots s)

theorem tables : Nonempty (Tables R) := by
  obtain ⟨a,u⟩ := set_pr R pr_ready
  obtain ⟨b,v⟩ := graph_pr R (bodyP.pr.comp (PR.id.left.right.right.pair PR.id.right))
  obtain ⟨c,w⟩ := R5TranslatePool.valid_set R
  obtain ⟨d,t⟩ := set_pr R (PR.id.right.lt PR.id.left.left.left)
  choose e h using fun s => graph_pr R ((destP s).pr.comp
    (PR.id.left.left.right.right.pair PR.id.right))
  exact ⟨a,b,c,d,e,u,v,w,t,h⟩

def pack (b l e k : N L) := R.pair (R.pair b (R.pair l e)) k

variable {R J} {k z b l e : N L}

theorem ready_iff : ready R z ↔ Call R (bound R z) (limit R z) (ctx R z) (R.right z) ∧
    Room R (bound R z) (ctx R z) (R.right z) := by
  constructor
  · rintro ⟨a,c,d,f,u,v⟩
    exact ⟨⟨a,c,d,f⟩,by rintro (_|_); exact u; exact v⟩
  rintro ⟨h,u⟩
  exact ⟨h.tree,h.bound,h.span,h.forest,u false,u true⟩

end
end R5TranslateMatrix
