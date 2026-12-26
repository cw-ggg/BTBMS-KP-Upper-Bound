import R5TranslateProgramFinish
import R5UpperEnumeration

/-! 仅在实际接受的头上调用局部义务。整个证明期间都在 P 的记录关系上。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateProgram
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateEnd R5TranslateImp R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5AdmissibleModel
open R5TranslateSymbols (P fuel)
open R5UpperChecker (checker proofs)
open R5AdmissibleDomain (PerSeed)
open R5UpperKB.Machine (implementation Parts)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
    (C : Parts checker)

structure Data (h : N L) (b : Bool) (d : N L) : Prop where
  scene : L.ActualScene
  accepted : Accepted L C h
  base : Accepted L P h
  edges : Edges P h G
  normalized : b=false → d=R.zero
  domain : R.left (R.right h) = Tag R b d
  code : lastProg.val R (R.right h) = source R b d (R.right (R.right h))
  graphs : Graphs J (tests fuel d (R.right (R.right h)))
  shared : Shared J (tests fuel d (R.right (R.right h)))

/-- 只选择目录外的有界原子规则。实际图和两张投影由 terminal 生成。 -/
def Sufficient (h d : N L) := ∃ A : AtomRule (inL V), Single A ∧ Supplies A J.n L ∧
    ∀ W : DiagramFor J R A h d, Remaining J W h

def Duties := ∀ {X : Type} [Nonempty X] {Y : Relation X} {M : Layer Y}
    {F' : R5UpperTruth.Frame M} {G' : M.M} (K : F'.Context G')
    [LinearOrder (N M)] [_root_.Zero (N M)] (r : RawModel (E M)) (j : N M) (b : Bool) (k : N M),
    Data K r C j b k → Sufficient K r j k

structure Keeps : Prop where
  same : R5TruthArithmetic.fuel C = fuel
  head : ∀ {X : Type} [Nonempty X] {Y : Relation X} (M : Layer Y) (j : N M),
    Accepted M C j → Accepted M P j

variable {C}

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem Keeps.record (s : Keeps C) (h x y t : N L) : Record L C h x y t ↔ Record L P h x y t := by
  have e : indexOf C.fuel.code = indexOf P.fuel.code := s.same
  unfold Record
  rw [e]

theorem heads (s : Keeps C) (u : Duties C) : HeadSound C := by
  intro X _ Y M scene j accepted
  obtain ⟨ord,z,⟨r⟩⟩ := model M
  obtain ⟨F'⟩ := R5UpperTruth.frame M
  obtain ⟨G',eg⟩ := graph_record P M F' j
  obtain ⟨J'⟩ := F'.context G'
  have a := s.head M j accepted
  obtain ⟨K,_,_,_,_,_,b,d,n,t,c,y,v,build⟩ := terminal J' r a eg
  obtain ⟨A,one,all,rows⟩ := u K r j b d ⟨scene,accepted,a,eg,n,t,c,y,v⟩
  obtain ⟨W,_,_,_,_,endp⟩ := build A one all
  rintro ⟨_,m,path⟩
  apply endp.reject (rows W)
  apply K.trace_of_path m path
  exact fun y x => (eg y x).mpr ∘ (exists_congr (s.record j y x)).mp

theorem internal_of (s : Keeps C) (u : Duties C) : R5AdmissibleRoot.Internal (implementation C) :=
  R5UpperKB.internal C (heads s u)

theorem keeps_P : Keeps P := ⟨rfl,fun _ _ a => a⟩

theorem internal (u : Duties P) : R5AdmissibleRoot.Internal (implementation P) := internal_of keeps_P u

/-- 严格一步来自一个固定实现的根，所有种子的外部界只用非严格比较。 -/
theorem chain (s : Keeps C) (u : Duties C) (p : PerSeed) :
    let root := R5AdmissibleRoot.position (proofs.sound R5AdmissibleDomain.standard_valid) []
    let order := R5AdmissibleRoot.declared (implementation C)
      (proofs.sound R5AdmissibleDomain.standard_valid)
    R5AdmissibleDomain.B p.globalWO ≤ R5AdmissibleDomain.sizeS ∧ R5AdmissibleDomain.sizeS ≤ root ∧
    root < order.otp ∧ order.otp ≤ Bare.pto Syntax.D₁Named ∧ order.otp = root + 1 ∧
    Bare.proves Syntax.D₁Named order :=
  R5AdmissibleRoot.chain (implementation C) proofs (internal_of s u) p

theorem bound_of (s : Keeps C) (u : Duties C) (p : PerSeed) :
    R5AdmissibleDomain.B p.globalWO < Bare.pto Syntax.D₁Named :=
  R5AdmissibleRoot.ordinary_strict (implementation C) proofs (internal_of s u) p

theorem upper_of (s : Keeps C) (u : Duties C) (p : PerSeed) :
    R5AdmissibleDomain.B p.globalWO < Bare.pto R5UpperEnumeration.UNamed :=
  (bound_of s u p).trans_le R5UpperEnumeration.monotone

theorem bound (u : Duties P) (p : PerSeed) :
    R5AdmissibleDomain.B p.globalWO < Bare.pto Syntax.D₁Named := bound_of keeps_P u p

theorem upper (u : Duties P) (p : PerSeed) :
    R5AdmissibleDomain.B p.globalWO < Bare.pto R5UpperEnumeration.UNamed := upper_of keeps_P u p

end
end R5TranslateProgram
