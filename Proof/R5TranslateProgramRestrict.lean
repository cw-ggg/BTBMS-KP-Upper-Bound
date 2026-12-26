import R5TranslateImp
import R5TranslateSymbols

/-! 固定原语法池、槽图和前缀。只在已有投影上按元数筛选，保留每个环境的全部副本。 -/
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

def I : Image L := fun p n σ f => Sub (inL V) J.n n ∧ Q.I p n σ f

def Restricts (T S : Obj V) := ∀ p n f,
    Read R Q.d S p n f ↔ Sub (inL V) J.n n.val ∧ Read R Q.d T p n f

theorem projection (T : Obj V) : ∃ S, Restricts J Q T S := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  let w := L.H.natural
  let P := fun z f => Graph.Entry (inL V) T z f ∧ ∃ n, Mem (inL V) n w ∧
    Graph.Entry (inL V) Q.r z n ∧ ∀ x, Mem (inL V) x J.n → Mem (inL V) x n
  obtain ⟨S,e⟩ := L.H.class_kp.relation w Q.d (R:=P) (D1.bounded (by unfold P; kp_form))
  refine ⟨S,fun p n f => ?_⟩
  unfold Read R5TranslateRows.Entry
  rw [e]
  constructor
  · rintro ⟨m,_,_,t,k,u,y,l⟩
    have b : (⟨k,u⟩ : N L) = n := ((Q.right _ ⟨k,u⟩).mp y).trans (R.right_pair p n)
    obtain rfl : k=n.val := congrArg Subtype.val b
    exact ⟨l,m,t⟩
  rintro ⟨l,m,t⟩
  exact ⟨m,(R.pair p n).property,m,t,n.val,n.property,(Q.right _ _).mpr (R.right_pair _ _).symm,l⟩

theorem decoder (u : Decoder R Q.d T Q.I) (s : Restricts J Q T S) :
    Decoder R Q.d S (I J Q) := by
  refine ⟨?_,fun a => u.well a.2,fun a b => u.single a.2 b.2,?_,?_,?_⟩
  · intro p n f
    rw [s,u.read]
    exact ⟨fun ⟨m,σ,a⟩ => ⟨σ,m,a⟩,fun ⟨σ,m,a⟩ => ⟨m,σ,a⟩⟩
  · rintro _ _ _ _ ⟨m,a⟩
    obtain ⟨g,k,b⟩ := u.neg a
    exact ⟨g,k,m,b⟩
  · rintro _ _ _ _ _ ⟨m,a⟩
    obtain ⟨z,g,t,k,l,b,c⟩ := u.and a
    exact ⟨z,g,t,k,l,⟨m,b⟩,m,c⟩
  rintro v _ _ n _ _ ⟨m,a⟩
  obtain ⟨g,k,b⟩ := u.bind v a
  exact ⟨g,k,fun x y => (R5TranslateRows.succ R n x).mpr (.inl (m _ y)),b⟩

theorem copy (s : Restricts J Q T S) (c : Copy R J h Q.d T Q.I (Atom J) b d q) :
    Copy R J h Q.d S (I J Q) (Atom J) b d q := by
  have m : Sub (inL V) J.n (size R J).val := fun x y => (successor R J x).mpr (.inl y)
  have a := (s _ _ _).mpr ⟨m,c.member,c.key⟩
  exact ⟨c.domain,c.code,c.row,c.occurs,c.inference,⟨m,c.ordinary⟩,c.well,c.tree,a.1,a.2⟩

theorem filtered (u : Decoder R Q.d T Q.I) (c : Copy R J h Q.d T Q.I (Atom J) b d q) :
    ∃ S, Restricts J Q T S ∧ Decoder R Q.d S (I J Q) ∧ Copy R J h Q.d S (I J Q) (Atom J) b d q := by
  obtain ⟨S,s⟩ := projection J Q T
  exact ⟨S,s,decoder J Q u s,copy J Q s c⟩

end
end R5TranslateProgram
