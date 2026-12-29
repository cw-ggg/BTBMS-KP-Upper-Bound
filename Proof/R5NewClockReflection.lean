import R5NewClockLimit
import R5NewSmall

/-! 同一小表和大表上的反射，排除原受检头的全部内部反例。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7500
noncomputable section
namespace R5NewClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Obj GapStudy.ThreeSort.Double OneY.PairPTO.ACA IBLP IBLP.Shift
/-- 同一截断中的小表查询给出 CA 和 Clock 的两类内部码读值。 -/
theorem alignment : Alignment := by
  intro M D inst W K s A H lo z U
  obtain ⟨t,q,r⟩ := Proof.Low.Small.prepare U A H s A.nums.omega
  refine ⟨_,t,q,?_⟩
  intro F P g w E
  exact ⟨Proof.Low.Small.sections q r s.schemas rfl P w E,
    Proof.Low.Small.matrix q r s.schemas rfl P w E⟩

theorem good (M : Model) (m : Numeric M) (l : LevelCA M 1) : Good M :=
  of_alignment m l (fun s => alignment s)

open R5TranslateCombined.Eval (checked)
open R5UpperKB.Machine (Pass Cert)

/-- 任何通过头均不能有工作域实数见证的下降路径。没有头、证明、程序或燃料的标准性要求。 -/
theorem no_descent {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    (s : Prepared W 1 K) (A : Frame W) [LinearOrder M.N] [Zero M.N] (U : RawModel M.pred)
    {h : M.N} {X : M.N → Prop} (pass : Pass U checked h) (real : Reals A.view X) :
    ¬ OmegaY.PTO.Gap.Descent.Path M.pred (fun x y => ∃ b, Cert U checked h x y b) X := by
  intro path
  obtain ⟨H⟩ := ground A
  obtain ⟨_,t,q,r⟩ := alignment s A H U
  obtain ⟨F,P,g,w,E⟩ := Proof.assemble A U s q.rich.has
  exact Proof.reject_run A U H q pass real path P w E (Proof.labels A U q.rich.has)
    (Proof.secondary A _) (r F P g w E)

theorem no_obstruction : ¬ Obstruction := by
  rintro ⟨_,_,_,_,⟨D,o,W,K,s,⟨A⟩⟩,b⟩
  obtain ⟨l,z,U,f,_,_,_,⟨pass,X,real,path⟩,_⟩ := b D o W s.schemas A
  exact @no_descent _ D o W K s A l z U _ _ pass real path

theorem witness : Witness := alternative.resolve_right no_obstruction

end R5NewClock
