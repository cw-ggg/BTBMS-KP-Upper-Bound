import R5TranslateProgramCopies

/-! 同一实际 P 记录。分别在有限目录和任意单值扩充上保留原副本及受限副本。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateProgram
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateEnd R5TranslateImp R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open R5AdmissibleModel R5AdmissibleSemantics
open R5TranslateRows (Read Decoder Shifts Expand Axioms cap width ValidAt Inputs)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {D : AtomRule (inL V)} (Q : Diagram R D) {T S q f : Obj V} {b : Bool} {d h : N L}

open R5TranslateSymbols (P fuel ruleFor Result)

/-- 这里单独展示有限目录的结论，不对它断言全体程序都有原子读法。 -/
theorem finite_tail (R : RawModel (E L)) (ok : Accepted L P h) (edges : Edges P h G) :
    ∃ K : F.Context G, Sub (inL V) J.v K.v ∧ K.l=J.l ∧ K.r=J.r ∧ K.R=J.R ∧
      ∃ b d, ∃ W : PoolFor K R d (R.right (R.right h)), ∃ T S p u,
      Correct R (R5TruthArithmetic.fuel P) ∧ Single ((catalogue K).rule (env R d (R.right (R.right h)))) ∧
      W.Reads T ∧ Decoder R W.d T W.I ∧ Copy R K h W.d T W.I (Atom K) b d p ∧
      Restricts K W T S ∧ Decoder R W.d S (I K W) ∧ Copy R K h W.d S (I K W) (Atom K) b d p ∧
      Graphs K (tests fuel d (R.right (R.right h))) ∧ Shared K (tests fuel d (R.right (R.right h))) ∧
      K.End u ∧ Well (inL V) u K.n ∧ Witness K p u ∧ R5TranslateRows.Local K (size R K).val p u ∧
      Tail K (size R K).val p u := by
  obtain ⟨K,m,l,r,g,v,k,W,U,p,u,a,c,y,z,e,w,t,br,tl,_⟩ :=
    R5TranslateImp.terminal J R P (R5TranslateSymbols.strict R ok) edges
  have dec := R5TranslateSymbols.decoder_P R K z W a
  obtain ⟨B,s,b',c'⟩ := filtered K W dec c
  exact ⟨K,m,l,r,g,v,k,W,U,B,p,u,R5TranslateSymbols.correct_P R,R5TranslateSymbols.single_P R K z,
    a,dec,c,s,b',c',y,z,e,w,t,br,tl⟩

def LeavesAt (h : N L) := ∃ extra,
    Axioms R h (cap R h (width J R)) (I J Q) (fun n t => J.Leaf n t ∨ extra n t) ∧ ValidAt J extra

def Remaining (h : N L) := Shifts R h (I J Q) ∧ Expand R h (cap R h (width J R)) (I J Q) ∧
    LeavesAt J Q h

/-- 在任一具体图中使用同一 p。受限投影由原投影构造。 -/
theorem finish (ok : Accepted L P h) (edges : Edges P h G)
    (g : Graphs J (tests fuel d (R.right (R.right h))))
    (u : Decoder R Q.d T Q.I) (c : Copy R J h Q.d T Q.I (Atom J) b d q)
    (a : Remaining J Q h) : ¬∃ X, Mem (inL V) X F.B.D.val ∧ J.Describes X := by
  obtain ⟨_,_,dec,cp⟩ := filtered J Q u c
  obtain ⟨sh,exp,extra,ax,val⟩ := a
  obtain ⟨_,e,w⟩ := J.has_end
  exact R5TranslateImp.reject J R P (R5TranslateSymbols.strict R ok).1 edges g cp
    ⟨dec,sh,exp,ax,cp.ordinary⟩ val e w

variable {A : AtomRule (inL V)}

abbrev DiagramFor (R : RawModel (E L)) (A : AtomRule (inL V)) (h d : N L) :=
  Diagram R (ruleFor J R A d (R.right (R.right h)))

/-- 同一 K、图和末行的两种投影。原 `Result` 含逐位置树、语义见证与 Local。 -/
structure Terminal (R : RawModel (E L)) (A : AtomRule (inL V)) (h : N L) (b : Bool) (d : N L)
    (W : DiagramFor J R A h d) (T S q f : Obj V) : Prop where
  accepted : Accepted L P h
  original : Result R J h A b d W T q f
  subset : Restricts J W T S
  decode : Decoder R W.d S (I J W)
  last : Copy R J h W.d S (I J W) (Atom J) b d q

/-- 不对无域标签作消去后唯一性推断，直接用头部检验提供的零填充。 -/
theorem normalized (R : RawModel (E L)) (ok : Accepted L P h) : ∃ b d,
    (b=false → d=R.zero) ∧ R.left (R.right h) = Tag R b d ∧
    lastProg.val R (R.right h) = source R b d (R.right (R.right h)) := by
  rcases (R5TranslateSymbols.strict R ok).2 with ⟨z,p⟩|⟨j,_,a,m⟩
  · exact ⟨false,R.zero,fun _ => rfl,z,p⟩
  exact ⟨true,j,by simp,a,m⟩

theorem terminal (R : RawModel (E L)) (ok : Accepted L P h) (edges : Edges P h G) :
    ∃ K : F.Context G, Sub (inL V) J.v K.v ∧ K.l=J.l ∧ K.r=J.r ∧ K.R=J.R ∧
      (∀ i, i<8 → K.σ i=J.σ i) ∧ ∃ b d, (b=false → d=R.zero) ∧
      R.left (R.right h) = Tag R b d ∧
      lastProg.val R (R.right h) = source R b d (R.right (R.right h)) ∧
      Graphs K (tests fuel d (R.right (R.right h))) ∧ Shared K (tests fuel d (R.right (R.right h))) ∧
      ∀ B' : AtomRule (inL V), Single B' → Supplies B' K.n L →
      ∃ W : DiagramFor K R B' h d, ∃ T S q f, Terminal K R B' h b d W T S q f := by
  obtain ⟨v,k,n,t,c⟩ := normalized R ok
  obtain ⟨K,sub,l,r,g,p,y,z⟩ := prepare fuel k (R.right (R.right h)) J
  refine ⟨K,sub,l,r,g,p,v,k,n,t,c,y,z,?_⟩
  intro B' one all
  obtain ⟨W,U,i,j,e⟩ := R5TranslateSymbols.result R K B' (R5TranslateSymbols.strict R ok) edges t c y z one all
  obtain ⟨H,a,u,w⟩ := filtered K W e.decoder e.last
  exact ⟨W,U,H,i,j,ok,e,a,u,w⟩

variable {J} {W : DiagramFor J R A h d}

theorem Terminal.inputs (t : Terminal J R A h b d W T S q f) (a : Remaining J W h) :
    ∃ extra, Inputs J R h extra W.d S (I J W) (initial J) q ∧ ValidAt J extra ∧
      R5TranslateRows.Local J (width J R).val q f := by
  obtain ⟨sh,exp,extra,ax,val⟩ := a
  exact ⟨extra,⟨t.decode,sh,exp,ax,t.last.ordinary⟩,val,t.original.localTruth⟩

theorem Terminal.reject (t : Terminal J R A h b d W T S q f) (a : Remaining J W h) :
    ¬∃ X, Mem (inL V) X F.B.D.val ∧ J.Describes X := by
  obtain ⟨_,rows,val,loc⟩ := t.inputs a
  exact R5TranslateRows.reject (R5TranslateSymbols.strict R t.accepted).1 rows val
    t.original.final t.original.wf loc

end
end R5TranslateProgram
