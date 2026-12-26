import R5TranslateEndLine
import R5TruthArithmeticEnd

/-! 用同一头的两处数据读燃料。投影和后继按原固定符号读，不假定它们的
    任意非标准解释能由燃料测试恢复。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateEnd
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function
open R5UpperTranslation R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5AdmissibleModel
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}

def Runs (e x y : N L) := ∃ t, R5UpperTruth.Yes (R5TruthArithmetic.fuel D) e x y t

def dict (d e : N L) : ℕ → N L → N L → Prop :=
  symbols (Runs d) (Runs e) (E L Raw.fstIndex) (E L Raw.sndIndex) (E L Raw.succIndex)

def restrict (b : Bool) (d e x y : N L) :=
  (if b then Runs d x x else True) ∧ (if b then Runs d y y else True) ∧ Runs e x y

theorem lookup_real (d e : N L) {ρ : ℕ → N L} {η : ℕ → N L → Prop} {A : (N L → Prop) → Prop}
    (i x : ℕ) (hi : i≠4) (hx : x≠4) :
    (lookup i x).Real (dict d e) A ρ η ↔ Descent.At (E L) (η 0) (ρ i) (ρ x) := by
  simp only [lookup,Real,update_self,update_of_ne hi,update_of_ne hx]; rfl

theorem link_real (b : Bool) (d e : N L) {ρ : ℕ → N L} {η : ℕ → N L → Prop}
    {A : (N L → Prop) → Prop} :
    (link b).Real (dict d e) A ρ η ↔ restrict b d e (ρ 3) (ρ 1) := by
  cases b <;> simp [link,inside,Real,restrict,dict,symbols]

theorem template_real (b : Bool) (d e : N L) {ρ : ℕ → N L} {η : ℕ → N L → Prop}
    {A : (N L → Prop) → Prop} :
    (template b).Real (dict d e) A ρ η ↔
    ¬∃ X, A X ∧ Descent.Path (E L) (restrict b d e) X := by
  simp (disch:=decide) only [template,matrix,Real,real_all,real_imp,lookup_real,link_real,
    update_self,update_of_ne,Descent.Path]
  rfl

theorem records_same (h x y t : N L) : Record L B h x y t ↔ Record L D h x y t := Iff.rfl

variable [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))

theorem S_ne (i : N L) : R.S i ≠ R.zero := by
  rw [R.s,R.z]
  exact ((R.M.zero i).trans_lt (R.M.lt_next i)).ne'

theorem tag_dom (b : Bool) (d x : N L) :
    R5UpperTruth.Dom (R5TruthArithmetic.fuel D) (Tag R b d) x ↔
      (if b then Runs d x x else True) := by
  have z : R.zero = (K L).zero :=
    (R5TruthArithmetic.zero_real R.zero R.zero).mp ((R.zero_graph _ _).mpr rfl)
  have s : R.S = (K L).S := funext fun i => (next L _ _).mp ((R.succ_graph i _).mpr rfl)
  change (Tag R b d = (K L).zero ∨ ∃ j, Tag R b d = (K L).S j ∧ Runs j x x) ↔ _
  rw [← z,← s]
  cases b <;> simp [Tag,S_ne R,R.succ_injective.eq_iff]

theorem edge_record {h d : N L} {b : Bool} (a : R.left (R.right h) = Tag R b d)
    (x y : N L) : restrict b d (R.right (R.right h)) x y ↔ ∃t, Record L B h x y t := by
  have v := R5UpperTruth.edge_iff (R5TruthArithmetic.fuel D) h x y
  change R5UpperTruth.Edge _ ((K L).left ((K L).right h)) ((K L).right ((K L).right h)) x y ↔ _ at v
  rw [← (proj L R).1,← (proj L R).2,a,R5UpperTruth.Edge,tag_dom,tag_dom] at v
  exact v

variable {G : L.M} {h d : N L} {b : Bool} {F : R5UpperTruth.Frame L} (J : F.Context G)

def ReadsEdges (h : N L) (G : L.M) := ∀ x y : N L,
    Graph.Entry (inL V) G.val x.val y.val ↔ ∃t, Record L B h x y t

theorem at_graph (g : ReadsEdges h G) (a : R.left (R.right h) = Tag R b d)
    (x y : N L) : Graph.Entry (inL V) (J.ρ 4).val x.val y.val ↔
      restrict b d (R.right (R.right h)) x y := by
  rw [J.edge,g x y,edge_record R a]

theorem at_end (g : ReadsEdges h G) (a : R.left (R.right h) = Tag R b d)
    {f : Obj V} (u : J.End f) (ρ : ℕ → N L) (η : ℕ → N L → Prop) :
    Graph.Entry (inL V) F.t f J.v ↔
    (template b).Real (dict d (R.right (R.right h))) (Reals L.source) ρ η := by
  rw [R5TruthArithmetic.end_iff F J u,template_real]
  apply not_congr
  constructor
  · rintro ⟨X,m,t⟩
    exact ⟨_,⟨X,(F.shared _).mp m,rfl⟩,R5TruthArithmetic.path_of_trace F J m t
      (fun x y k => (edge_record R a x y).mpr ((g _ _).mp k))⟩
  rintro ⟨X,m,t⟩
  exact J.trace_of_path m t fun x y k => (g _ _).mpr ((edge_record R a x y).mp k)

end
end R5TranslateEnd
