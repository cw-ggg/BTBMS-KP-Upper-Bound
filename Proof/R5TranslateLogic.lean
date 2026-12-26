import R5TranslateLogicProgram

/-! 同一头、同一前缀与实际原行。只在剩余的数值叶与分型叶上保留局部义务。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslatePool R5AdmissibleSemantics
open R5TruthLogic (Logical)
open R5TranslateRows (ValidAt Shifts Expand Read)
open R5UpperChecker (pr_logic)
open R5TranslateSymbols (equality)
open R5TranslateShifts (Templates)
open R5TranslateProgram (Data DiagramFor LeavesAt I Terminal)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} {J : F.Context G}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)} {h d : N L} {b : Bool}
    {A : AtomRule (inL V)} {W : DiagramFor J R A h d} {T S q f : Obj V}

def Covers (J : F.Context G) (R : RawModel (E L)) (h : N L) {D : AtomRule (inL V)}
    (Q : Diagram R D) (T S : Obj V) :=
  ∀ i, i < R.S (top R h) → Run R (leafTest pr_logic) (slot R h i) →
    ∀ (n : N L) σ g, I J Q (stmt R h i) n.val σ g →
      Logical (inL V) n.val g ∧ Read R Q.d T (stmt R h i) n g ∧ Read R Q.d S (stmt R h i) n g ∧
      Well (inL V) g n.val ∧ TrueLine (inL V) F.c F.d F.t J.v n.val g

theorem covers (ok : Accepted L program h) (u : Terminal J R A h b d W T S q f)
    (t : Uniform L A J.n) : Covers J R h W T S := by
  intro i m hit n σ g a
  have z := u.original
  have l := logic_row z.one (uniform z.agreed t) a.1 z.decoder ((joint R h).mp ok).2 m hit a.2
  have wf := u.decode.well a
  exact ⟨l,(z.decoder.read _ _ _).mpr ⟨σ,a.2⟩,(u.decode.read _ _ _).mpr ⟨σ,a⟩,wf,valid J _ _ l wf⟩

/-- 同一行有受支持的原环境时，交付该环境上的实际译本和表键。 -/
theorem copy_logic (ok : Accepted L program h) (u : Terminal J R A h b d W T S q f)
    (t : Uniform L A J.n) {i n : N L} (m : i < R.S (top R h))
    (hit : Run R (leafTest pr_logic) (slot R h i)) (sub : Sub (inL V) J.n n.val)
    {X Y : Obj V} {σ : Env L} (a : Maps L n.val X Y σ) :
    ∃! g, W.I (stmt R h i) n.val σ g ∧ Logical (inL V) n.val g ∧ Read R W.d T (stmt R h i) n g ∧
      Read R W.d S (stmt R h i) n g ∧ Well (inL V) g n.val ∧ TrueLine (inL V) F.c F.d F.t J.v n.val g := by
  have c := (line R ((joint R h).mp ok).2 i m).1.1
  obtain ⟨g,v,j⟩ := u.original.general sub a c
  exact ⟨g,⟨v,covers ok u t i m hit n σ g ⟨sub,v⟩⟩,fun _ w => j _ w.1⟩

/-- 加强头对原 `program` 只增添逻辑检验，投影和量词证书均取自同一 W。 -/
theorem actual (R : RawModel (E L)) (F : R5UpperTruth.Frame L) (ok : Accepted L program h) :
    ∃ G : L.M, R5TranslateImp.Edges program h G ∧
      (∀ x y : N L, Graph.Entry (inL V) G.val x.val y.val ↔ ∃ t, Machine.Cert R program h x y t) ∧
    ∀ J : F.Context G, ∃ K : F.Context G, Sub (inL V) J.v K.v ∧ (∀ i, i<8 → K.σ i=J.σ i) ∧
    ∃ b d, Data K R program h b d ∧ ∀ A : AtomRule (inL V),
      Single A → Supplies A K.n L → Templates A K.n → Uniform L A K.n →
      ∃ W : DiagramFor K R A h d, ∃ T S q f, Terminal K R A h b d W T S q f ∧
      Shifts R h (I K W) ∧ (∀ C, Expand R h C (I K W)) ∧ Covers K R h W T S ∧
      ValidAt K (Logical (inL V)) ∧ (LeavesAt K W h ↔ Rest K R h W) ∧
      (Rest K R h W → ¬∃ X, Mem (inL V) X F.B.D.val ∧ K.Describes X) := by
  obtain ⟨G,eg,cert,p⟩ := R5TranslateProgram.unified R F ((joint R h).mp ok).1
  refine ⟨G,eg,cert,?_⟩
  intro J
  obtain ⟨K,sub,_,_,_,keep,b,d,v,k⟩ := p J
  have data : Data K R program h b d :=
    ⟨v.scene,ok,v.base,v.edges,v.normalized,v.domain,v.code,v.graphs,v.shared⟩
  refine ⟨K,sub,keep,b,d,data,?_⟩
  intro A one all temp t
  obtain ⟨W,T,S,q,f,u,sh,exp,_,_⟩ := k A one all temp
  have iff := rest_iff (W:=W) data one t
  exact ⟨W,T,S,q,f,u,sh,exp,covers ok u t,valid K,iff,fun r => u.reject ⟨sh,exp _,iff.mpr r⟩⟩

theorem concrete (R : RawModel (E L)) (F : R5UpperTruth.Frame L) (ok : Accepted L program h) :
    ∃ G : L.M, R5TranslateImp.Edges program h G ∧ ∃ K : F.Context G, ∃ b d,
      Data K R program h b d ∧ ∃ W : DiagramFor K R (equality L) h d, ∃ T S q f,
      Terminal K R (equality L) h b d W T S q f ∧ Shifts R h (I K W) ∧
      (∀ C, Expand R h C (I K W)) ∧ Covers K R h W T S ∧ ValidAt K (Logical (inL V)) ∧
      (LeavesAt K W h ↔ Rest K R h W) := by
  obtain ⟨G,e,_,prepare⟩ := actual R F ok
  obtain ⟨J⟩ := F.context G
  obtain ⟨K,_,_,b,d,v,k⟩ := prepare J
  obtain ⟨W,T,S,q,f,u,sh,exp,r,a,y,_⟩ := k _ (R5TranslateSymbols.eq_one L)
    (R5TranslateSymbols.eq_total L _) (R5TranslateShifts.equality_templates L _) (eq_uniform L _)
  exact ⟨G,e,K,b,d,v,W,T,S,q,f,u,sh,exp,r,a,y⟩

def Residual := ∀ {X : Type} [Nonempty X] {Y : Relation X} {M : Layer Y}
    {F' : R5UpperTruth.Frame M} {G' : M.M} (K : F'.Context G')
    [LinearOrder (N M)] [_root_.Zero (N M)] (r : RawModel (E M)) (j : N M) (b : Bool) (k : N M),
    Data K r program j b k → ∃ A : AtomRule (inL Y), Single A ∧ Supplies A K.n M ∧ Templates A K.n ∧
    Uniform M A K.n ∧ ∀ W : DiagramFor K r A j k, Rest K r j W

theorem reduce (a : Residual) : R5TranslateProgram.Reduced program := by
  intro _ _ _ _ _ _ K _ _ r j b k v
  obtain ⟨A,one,all,t,u,l⟩ := a K r j b k v
  have need := R5TranslateExpand.needed_selected r
    ((R5TranslateProgram.checks r j).mp ((joint r j).mp v.accepted).1).2.1
  exact ⟨A,one,all,fun W => ⟨(R5TranslateProgram.wiring v need all t W).1,(rest_iff v one u).mpr (l W)⟩⟩

theorem upper (a : Residual) (p : R5AdmissibleDomain.PerSeed) :
    R5AdmissibleDomain.B p.globalWO < Bare.pto R5UpperEnumeration.UNamed :=
  R5TranslateProgram.stack_upper _ (reduce a) p

end
end R5TranslateLogic
