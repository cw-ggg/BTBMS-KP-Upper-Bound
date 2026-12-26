import R5TranslateProgramShift

/-! 在同一扩充图上合并换槽、扩张和局部叶义务。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5TranslateProgram
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateEnd R5TranslateImp R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open R5AdmissibleModel R5AdmissibleSemantics
open R5TranslateSymbols (P fuel ruleFor)
open R5TranslateVerified (Tests leaves)
open R5UpperChecker (checker)
open R5TranslateShifts (Templates)
open R5TranslateRows (Shifts Expand Read)
open R5TranslateExpand (Selected needed_selected)
open R5UpperKB.Machine (implementation Parts)
noncomputable section

variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L)) {h : N L}

/-- 任意模板扩充都在自身那一张图上同时满足换槽与扩张。 -/
theorem unified (F : R5UpperTruth.Frame L) (ok : Accepted L program h) :
    ∃ G : L.M, Edges P h G ∧ (∀ x y : N L, Graph.Entry (inL V) G.val x.val y.val ↔
      ∃ t, Machine.Cert R program h x y t) ∧
    ∀ J : F.Context G, ∃ K : F.Context G, Sub (inL V) J.v K.v ∧
      K.l=J.l ∧ K.r=J.r ∧ K.R=J.R ∧ (∀ i, i<8 → K.σ i=J.σ i) ∧
    ∃ b d, Data K R program h b d ∧ ∀ A : AtomRule (inL V),
      Single A → Supplies A K.n L → Templates A K.n →
      ∃ W : DiagramFor K R A h d, ∃ T S q f, Terminal K R A h b d W T S q f ∧
      Shifts R h (I K W) ∧ (∀ C, Expand R h C (I K W)) ∧
      (∀ i a p, Occurs R h i a p → ∀ n : N L, Sub (inL V) K.n n.val → ∀ X Y σ, Maps L n.val X Y σ →
        ∃! g, I K W p n.val σ g ∧ Well (inL V) g n.val ∧ Read R W.d T p n g ∧ Read R W.d S p n g) ∧
      (OtherLeaves K W h → ¬∃ X, Mem (inL V) X F.B.D.val ∧ K.Describes X) := by
  obtain ⟨G,eg,cert,prepare⟩ := actual R F ok
  refine ⟨G,eg,cert,?_⟩
  intro J
  obtain ⟨K,sub,l,r,g,p,b,d,v,build⟩ := prepare J
  refine ⟨K,sub,l,r,g,p,b,d,v,?_⟩
  intro A one all t
  obtain ⟨W,T,S,q,f,u,exp,occ,finish⟩ := build A one all
  have sh := R5TranslateShifts.shifts_rule K W v.shared ((checks R h).mp ok).1.1 t
  exact ⟨W,T,S,q,f,u,sh,exp,occ,finish sh⟩

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
/-- 允许按任意关系号使用固定程序图槽，槽图的读值正确性仍需逐叶核实。 -/
theorem entries_rule {base route : Obj V} (r : Routes L base route)
    (inside : ∀a i, Graph.Entry (inL V) route a i → Mem (inL V) i base)
    (one : ∀a i j, Graph.Entry (inL V) route a i → Graph.Entry (inL V) route a j → i=j) :
    Single (entries L route) ∧ Supplies (entries L route) base L ∧ Templates (entries L route) base :=
  ⟨entry_single L (fun {_ _ _} => one _ _ _),r.supply,R5TranslateShifts.entries_templates inside one⟩

/-- 无目录外语义假设的句法实例。等式实例不对这些程序号主张读值正确性。 -/
theorem concrete (F : R5UpperTruth.Frame L) (ok : Accepted L program h) :
    ∃ G : L.M, Edges P h G ∧ ∃ K : F.Context G, ∃ b d, Data K R program h b d ∧
    ∃ W : DiagramFor K R (R5TranslateSymbols.equality L) h d, ∃ T S q f,
      Terminal K R (R5TranslateSymbols.equality L) h b d W T S q f ∧
      Shifts R h (I K W) ∧ (∀ C, Expand R h C (I K W)) ∧
      (OtherLeaves K W h → ¬∃ X, Mem (inL V) X F.B.D.val ∧ K.Describes X) := by
  obtain ⟨G,eg,_,prepare⟩ := unified R F ok
  obtain ⟨J⟩ := F.context G
  obtain ⟨K,_,_,_,_,_,b,d,v,build⟩ := prepare J
  obtain ⟨W,T,S,q,f,u,sh,exp,_,finish⟩ := build _ (R5TranslateSymbols.eq_one L)
    (R5TranslateSymbols.eq_total L K.n) (R5TranslateShifts.equality_templates L K.n)
  exact ⟨G,eg,K,b,d,v,W,T,S,q,f,u,sh,exp,finish⟩

/-- 可逐头、逐前缀选模板。无需为模板规则另交付 Shifts 或 Expand。 -/
def TemplateLeaves := ∀ {X : Type} [Nonempty X] {Y : Relation X} {M : Layer Y}
    {F' : R5UpperTruth.Frame M} {G' : M.M} (K : F'.Context G')
    [LinearOrder (N M)] [_root_.Zero (N M)] (r : RawModel (E M)) (j : N M) (b : Bool) (k : N M),
    Data K r program j b k → ∃ A : AtomRule (inL Y), Single A ∧ Supplies A K.n M ∧ Templates A K.n ∧
    ∀ W : DiagramFor K r A j k, OtherLeaves K W j

theorem residual (a : TemplateLeaves) : Residual := by
  intro _ _ _ _ _ _ K _ _ r j b k v
  obtain ⟨A,one,all,t,l⟩ := a K r j b k v
  have need := needed_selected r ((checks r j).mp v.accepted).2.1
  exact ⟨A,one,all,fun W => ⟨(wiring v need all t W).1,l W⟩⟩

theorem combined (a : TemplateLeaves) : HeadSound program ∧
    R5AdmissibleRoot.Internal (implementation program) ∧ ∀ p : R5AdmissibleDomain.PerSeed,
      R5AdmissibleDomain.B p.globalWO < Bare.pto Syntax.D₁Named ∧
      R5AdmissibleDomain.B p.globalWO < Bare.pto R5UpperEnumeration.UNamed := by
  have u : Residual := residual a
  exact ⟨stack_sound leaves (reduced_iff.mpr u),checked_internal u,fun p =>
    ⟨checked_bound u p,checked_upper u p⟩⟩

end
end R5TranslateProgram
