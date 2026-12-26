import R5TranslateMatrixCompare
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

variable {R J} {D : AtomRule (inL V)} (Q : Diagram R D) (T : Tables R)
    {k z z' n i y b l e : N L} {σ ρ τ : Env L} {A B v f u w g : Obj V}

theorem common (a : Compare Q T J y.val k.val) (p : Live Q J k z A v f ρ)
    (q : Live Q J k z' B w g τ) (h : Form.Same y ρ τ) :
    Graph.Entry (inL V) F.t f v ↔ Graph.Entry (inL V) F.t g w := by
  have side {z A v f ρ} (d : Live Q J k z A v f ρ) : Mem (inL V) A L.c ∧
      Mem (inL V) v F.d ∧ Mem (inL V) f Q.d := by
    obtain ⟨_,_,_,_,s,m,_,e⟩ := d
    exact ⟨m.fst.mem,s.mv,e.1⟩
  obtain ⟨ma,mv,mf⟩ := side p
  obtain ⟨mb,mw,mg⟩ := side q
  refine a _ z.property _ ma _ mv _ mf ((view_iff Q T).mpr ⟨_,p⟩) _ z'.property _ mb _ mw _ mg
    ((view_iff Q T).mpr ⟨_,q⟩) ?_
  intro j mj
  let i : N L := ⟨j,mj⟩
  have u (s : Bool) (e : ρ s i = τ s i) : Agree Q T F s z.val A v z'.val B w j := by
    intro x _ y _ b c
    exact ((value_iff Q T s p (i:=i)).mp b).2.trans
      (e.trans ((value_iff Q T s q (i:=i)).mp c).2.symm)
  exact ⟨u false (h.1 i),fun ne => u true (h.2 i (fun v => ne (congrArg Subtype.val v)))⟩

def test (J : F.Context G) (y k : N L) (ρ : Env L) := ∃ z A v f τ,
  Live Q J k z A v f τ ∧ Form.Same y ρ τ ∧ Graph.Entry (inL V) F.t f v

theorem realize (s : State R J b l e k n σ ρ v) (i : Q.I (out R e k) n.val σ f) :
    ∃ z A, Live Q J k z A v f ρ := by
  obtain ⟨h,A,B,p,w⟩ := i
  refine ⟨pack R b l e k,A,?_,n,σ,B,?_,p,?_,?_⟩ <;>
    simp only [result,ctx,limit,bound,pack,R.left_pair,R.right_pair] <;> assumption

theorem test_stable (J : F.Context G) (k : N L) (h : Form.Same y ρ τ) :
    test Q J y k ρ ↔ test Q J y k τ := by
  unfold test
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr_right fun _ => and_congr_left' ?_
  unfold Form.Same
  exact and_congr (forall_congr' fun i => by rw [h.1 i])
    (forall_congr' fun i => imp_congr_right fun ne => by rw [h.2 i ne])

theorem read_test (a : Compare Q T J y.val k.val) : Reads J Q k (test Q J y k) := by
  intro b l e n σ ρ v f s i
  obtain ⟨z,A,p⟩ := realize Q s i
  constructor
  · exact fun t => ⟨z,A,v,f,ρ,p,⟨fun _ => rfl,fun _ _ => rfl⟩,t⟩
  rintro ⟨_,_,_,_,_,q,h,t⟩
  exact (common Q T a p q h).mpr t

theorem equivalence : Compare Q T J y.val k.val ↔ Stable Q J y k :=
  ⟨fun a => ⟨_,read_test Q T a,fun _ _ => test_stable Q J k⟩,stable_compare Q T⟩

end
end R5TranslateMatrix
