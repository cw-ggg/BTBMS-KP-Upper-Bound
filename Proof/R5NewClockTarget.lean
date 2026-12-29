import R5NewClockLimit
import R5NewStationTree
import R5NewSyntaxBound

/-! 真实原树的有效支撑与普通 BTBMS 的严格谱界。
唯一待接的低型读值由 `Aligned` 标明。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7500
noncomputable section
namespace R5NewClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Obj GapStudy.ThreeSort.Double OneY.PairPTO.ACA IBLP IBLP.Shift
open R5NewStation (tree tree_eq tree_min)
open R5NewLogic (Minima)
open R5NewLogic.Search (refuted)
open R5NewSyntax (program decodes fits)
open R5IblpStations (G Q)
open R5AdmissibleDomain (B sizeS)
open R5TRExtraComplete (globalWO)

theorem minima (h : Alignment) : Minima tree :=
  fun _ m l => (tree_min m).mpr (of_alignment m l (fun s => h s))

def Support (i : ℕ) :=
  refuted (program tree) i = true ∧ (∀ j, refuted (program tree) j = true → i ≤ j) ∧
  B globalWO ≤ sizeS ∧ sizeS ≤ R (G i) ∧ sizeS < R (G (i+1)) ∧
  R (G (i+1)) ≤ R (op Q (i+2)) ∧ R (op Q (i+2)) < R Q

theorem support (e : Minima tree) : Support (R5NewLogic.index (program tree) (decodes tree) e) :=
  R5NewLogic.effective (decodes tree) e (fits tree) tree_eq.symm.le

theorem effective (h : Alignment) : ∃ i, Support i := ⟨_,support (minima h)⟩

theorem strict_of_support {i : ℕ} (c : Support i) : B globalWO ≤ sizeS ∧ sizeS < R Q := by
  obtain ⟨_,_,a,_,b,c,d⟩ := c
  exact ⟨a,(b.trans_le c).trans d⟩

theorem target (h : Alignment) : B globalWO ≤ sizeS ∧ sizeS < R Q :=
  strict_of_support (support (minima h))

theorem below (h : Alignment) : @Ordinal.type BTBMS.Std BTBMS.Std.lt globalWO < R (op IBLP.D 2) :=
  (target h).1.trans_lt (target h).2

/-- 不取真算术。若原树的有限支撑不存在，每个域截断均留下低型局部缺口。 -/
theorem fail_or_support : (∃ i, Support i) ∨ ∃ (M : Model) (_ : Numeric M) (_ : LevelCA M 1)
    (D : Basis M) (_ : OrderedBasis D) (W : Scope D) (K : Space D), Prepared W 1 K ∧
    ∃ A : Frame W, ∃ (_ : LinearOrder M.N) (_ : Zero M.N) (U : RawModel M.pred),
      ∀ H : Ground A.view, ∀ a t, ∀ q : Cut.Hull A H K a t,
        ∀ F, Proof.Pool W (Proof.sets A U t) F → ∀ g, W.has g → Proof.TruthAt A U t F g →
          ¬ Proof.Matrices A U (Proof.labels A U q.rich.has) H F g := by
  by_cases e : Minima tree
  · exact .inl ⟨_,support e⟩
  right
  unfold Minima at e
  push Not at e
  obtain ⟨M,m,l,n⟩ := e
  exact ⟨M,m,l,matrix_failure m l (mt (tree_min m).mpr n)⟩

end R5NewClock
