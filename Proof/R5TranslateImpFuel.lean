import R5TranslateImpCore

/-! k 是实际所用的燃料检验器的外部索引。d、e、头和燃料实参仍是内部数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5TranslateImp
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second BoundedDef Parse Truth Formula Function
open GapStudy.ThreeSort.Arithmetic
open R5AdmissibleModel R5AdmissibleSemantics R5UpperKB R5UpperTranslation R5TranslateEnd
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} (k : ℕ)

def runs (e x y : N L) := ∃t, R5UpperTruth.Yes k e x y t

def tests (d e : N L) := symbols (runs k d) (runs k e) (E L Raw.fstIndex)
    (E L Raw.sndIndex) (E L Raw.succIndex)

def step (b : Bool) (d e x y : N L) :=
  (if b then runs k d x x else True) ∧ (if b then runs k d y y else True) ∧ runs k e x y

theorem formula (b : Bool) (d e : N L) {ρ : ℕ → N L} {η : ℕ → N L → Prop} :
    (template b).Real (tests k d e) (Reals L.source) ρ η ↔
    ¬∃ X, Reals L.source X ∧ OmegaY.PTO.Gap.Descent.Path (E L) (step k b d e) X := by
  have atPair {σ : ℕ → N L} {ζ : ℕ → N L → Prop} (i x : ℕ) (hi : i≠4) (hx : x≠4) :
      (lookup i x).Real (tests k d e) (Reals L.source) σ ζ ↔ OmegaY.PTO.Gap.Descent.At (E L) (ζ 0) (σ i) (σ x) := by
    simp only [lookup,Real,update_self,update_of_ne hi,update_of_ne hx]; rfl
  have edge {σ : ℕ → N L} {ζ : ℕ → N L → Prop} :
      (link b).Real (tests k d e) (Reals L.source) σ ζ ↔ step k b d e (σ 3) (σ 1) := by
    cases b <;> simp [link,R5TranslateEnd.inside,Real,step,tests,symbols]
  simp (disch:=decide) only [template,R5TranslateEnd.matrix,Real,real_all,real_imp,atPair,edge,
    update_self,update_of_ne,OmegaY.PTO.Gap.Descent.Path]
  rfl

variable [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
  {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G) {h d : N L} {b : Bool}
  {c : R5AdmissibleRoot.Checker} (P : Machine.Parts c)

theorem tag_iff (b : Bool) (d x : N L) : R5UpperTruth.Dom k (Tag R b d) x ↔
    (if b then runs k d x x else True) := by
  have z : R.zero = (K L).zero :=
    (R5TruthArithmetic.zero_real R.zero R.zero).mp ((R.zero_graph _ _).mpr rfl)
  have s : R.S = (K L).S := funext fun i => (next L _ _).mp ((R.succ_graph i _).mpr rfl)
  change (Tag R b d = (K L).zero ∨ ∃ j, Tag R b d = (K L).S j ∧ runs k j x x) ↔ _
  rw [← z,← s]
  cases b <;> simp [Tag,S_ne R,R.succ_injective.eq_iff]

theorem step_iff (a : R.left (R.right h) = Tag R b d) (x y : N L) :
    step (R5TruthArithmetic.fuel P) b d (R.right (R.right h)) x y ↔ ∃t, Record L P h x y t := by
  have v := R5UpperTruth.edge_iff (R5TruthArithmetic.fuel P) h x y
  change R5UpperTruth.Edge _ ((K L).left ((K L).right h)) ((K L).right ((K L).right h)) x y ↔ _ at v
  rw [← (proj L R).1,← (proj L R).2,a,R5UpperTruth.Edge,tag_iff,tag_iff] at v
  exact v

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
/-- 只约束图的数域部分。 -/
def Edges (h : N L) (G : L.M) := ∀ x y : N L,
    Graph.Entry (inL V) G.val x.val y.val ↔ ∃t, Record L P h x y t

variable {q f pool T : Obj V} {I : Image L}

theorem value (edges : Edges P h G) (a : R.left (R.right h) = Tag R b d) (e : J.End f)
    {ρ : ℕ → N L} {η : ℕ → N L → Prop} :
    (template b).Real (tests (R5TruthArithmetic.fuel P) d (R.right (R.right h)))
      (Reals L.source) ρ η ↔ Graph.Entry (inL V) F.t f J.v := by
  let τ := fun i : ℕ => if i=5 then (K L).left ((K L).right h) else (K L).right ((K L).right h)
  have m : R5TruthArithmetic.SameHead h τ := ⟨rfl,rfl⟩
  have eq := funext fun x => funext fun y => propext (step_iff R P a x y)
  rw [R5TruthArithmetic.record_end F J P h m edges e η,Real,R5TruthArithmetic.descent_real P h m,
    formula,eq]

theorem witness_for (edges : Edges P h G)
    (graphs : Graphs J (tests (R5TruthArithmetic.fuel P) d (R.right (R.right h))))
    (a : R.left (R.right h) = Tag R b d)
    (tree : RenderAt R (Atom J) (liftFormula (template b)) (size R J).val (initial J) q)
    (e : J.End f) : Well (inL V) q (size R J).val ∧ Witness J q f := by
  obtain ⟨z,t⟩ := commonC F
  obtain ⟨w,m,ap⟩ := F.row.1.2.2 _ J.mv _ z.property
  have r := appended J R graphs tree m ap
  exact ⟨r.1,z,t,w,m,ap,r.2.trans ((guard_abs F _ z t _).trans (value R J P edges a e))⟩

end
end R5TranslateImp
