import R5NewClockJoin

/-! 同一 t 中反例只能出现在低型模式的小表语义。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7500
noncomputable section
namespace R5NewClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj GapStudy.ThreeSort.Arithmetic OneY.PairPTO.ACA Proof
open R5TranslateCombined.Eval (checked)

/-- 指定框架上的低型矩阵，每种类型只读同一张原七标签真表。 -/
def Aligned {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} (K : Space D)
    (A : Frame W) (H : Ground A.view) [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred) :=
  ∃ a t, ∃ q : Cut.Hull A H K a t, ∀ F, Pool W (sets A R t) F → ∀ g,
    W.has g → TruthAt A R t F g → Matrices A R (labels A R q.rich.has) H F g

/-- 任一一级反例使所有截断、所有对应真表至少有一条矩阵对齐律失效。 -/
theorem matrix_failure {M : Model} (m : Numeric M) (l : LevelCA M 1) (n : ¬ Good M) :
    ∃ (D : Basis M) (_ : OrderedBasis D) (W : Scope D) (K : Space D),
      Prepared W 1 K ∧ ∃ A : Frame W, ∃ (_ : LinearOrder M.N) (_ : Zero M.N)
        (R : RawModel M.pred), ∀ H : Ground A.view, ∀ a t, ∀ q : Cut.Hull A H K a t,
        ∀ F, Pool W (sets A R t) F → ∀ g, W.has g → TruthAt A R t F g →
          ¬ Matrices A R (labels A R q.rich.has) H F g := by
  obtain ⟨D,u,W,K,s,A,r,z,R,f,_,_,_,pass,X,real,path⟩ := raw_failure m l n
  refine ⟨D,u,W,K,s,A,r,z,R,?_⟩
  intro H a t q F P g w E d
  exact reject_run A R H q pass real path P w E (labels A R q.rich.has) (secondary A _) d

theorem of_alignment {M : Model} (m : Numeric M) (l : LevelCA M 1)
    (align : ∀ {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D},
      Prepared W 1 K → ∀ (A : Frame W) (H : Ground A.view) [LinearOrder M.N] [Zero M.N]
        (R : RawModel M.pred), Aligned K A H R) : Good M := by
  by_contra n
  obtain ⟨D,u,W,K,s,A,r,z,R,j⟩ := matrix_failure m l n
  obtain ⟨H⟩ := ground A
  obtain ⟨a,t,q,k⟩ := align s A H R
  obtain ⟨F,P,g,w,E⟩ := assemble A R s q.rich.has
  exact j H a t q F P g w E (k F P g w E)

def Alignment := ∀ {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D},
  Prepared W 1 K → ∀ (A : Frame W) (H : Ground A.view) [LinearOrder M.N] [Zero M.N]
    (R : RawModel M.pred), Aligned K A H R

end R5NewClock
