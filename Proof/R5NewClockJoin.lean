import R5NewClockReady
import R5NewEnd
import R5NewSix
import R5NewNumber
import R5NewAtomsHull
import R5NewFixed
import R5NewModes
import R5NewRename

/-! 同一次截断、个体域、赋值集合和真表上的反射归约。
末句和局部叶只在当前通过头上读取。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7500
noncomputable section
namespace R5NewClock.Proof
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj GapStudy.ThreeSort.Arithmetic OneY.PairPTO.ACA
open R5UpperTranslation OmegaY.PTO.Gap R5UpperKB.Machine Pool
open R5TranslateCombined.Eval (checked)
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    (A : Frame W) {u a t : Obj D}

theorem domain_pool (s : Prepared W 1 K) (v : W.has u) : ∃ F, Pool W (domains A u) F := by
  apply pool s
  intro b
  cases b
  · exact v
  exact A.power.1

theorem secondary (u : Obj D) : ∃ z, mem z (domains A u true) :=
  ⟨omegaObj D,(A.power.2 _).mpr ⟨A.nums.omega,Sub.refl _⟩⟩

variable [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {g : Obj D}
    {h : M.N} {X : M.N → Prop}

open R5TranslateLow (moved CA)
open R5TranslateVerified (dep)

structure Matrices (T : Tags R A B V t) (H : Ground A.view) (F : Bool → Obj D) (g : Obj D) : Prop where
  sections : ∀ {b p} k, CA R k b p → Low.CAData T F g k b
  matrix : ∀ {b p}, let m := moved R true R.zero b
    R5TranslateLow.Clock R b p → Low.Spine R m → ∀ y, mem y (domain F) →
      Low.Guard R g (dep R (Low.ax R m)) (Low.ax R m) y → Low.ClockRead T H F g m y

theorem accepts (H : Ground A.view) (q : Cut.Hull A H K a t) (pass : Pass R checked h)
    (P : Pool W B F) (w : W.has g) {L : Obj D → Obj D → Prop}
    (E : Equations R (domain F) g (atoms R A B F V L) (change B F))
    (T : Tags R A B V t) (d : Matrices A R T H F g) : Cases R h (domain F) g := by
  refine ⟨logic_rows R A P w E pass,fun _ _ => Six.fixed R A P E T H q,
    fun _ _ => R5NewNumber.clock P w E T,?_⟩
  intro i _
  exact Low.modes P E T H q.rich.has (Six.fixed R A P E T H q) d.sections
    (fun _ s _ m u => Low.Fixed.pieces P w E T H s m u) d.matrix

/-- 局部矩阵对齐后，在相同的真表上排除受检头与下降图并存。 -/
theorem reject_run (H : Ground A.view) (q : Cut.Hull A H K a t) (pass : Pass R checked h)
    (real : Reals A.view X) (path : Descent.Path M.pred (fun x y => ∃ b, Cert R checked h x y b) X)
    (P : Pool W B F) (w : W.has g) {L : Obj D → Obj D → Prop}
    (E : Equations R (domain F) g (atoms R A B F V L) (change B F))
    (T : Tags R A B V t) (b : ∃ z, mem z (B true)) (d : Matrices A R T H F g) : False := by
  have c := accepts A R H q pass P w E T d
  have r := reads A P.has w P.change_plain E P.slots (atom_agree R A)
  have z := derive A P.has w r pass (c.leaves R)
  obtain ⟨flag,i,l,e⟩ := source R pass
  rw [e] at z
  obtain ⟨_,I,_,k⟩ := q.designated
  have f := Six.last R A P E T ⟨I,k.1⟩ b z
  refine End.reject R A real ?_ f
  intro j
  obtain ⟨n,h₁,h₂,k,m,h₃,h₄,b,h₅⟩ := path j
  exact ⟨n,h₁,h₂,k,m,h₃,h₄,cert R l h₅⟩

abbrev sets (t : Obj D) := domains A (R5NewAtoms.base R A t)

def labels (w : W.has t) : Tags R A (sets A R t) (R5NewAtoms.V R A t) t :=
  R5NewAtoms.tags R A w rfl

abbrev TruthAt (t : Obj D) (F : Bool → Obj D) (g : Obj D) :=
  Equations R (domain F) g (atoms R A (sets A R t) F (R5NewAtoms.V R A t) mem)
    (change (sets A R t) F)

theorem inside (H : Ground A.view) (q : Cut.Hull A H K a t) : ∀ b, Sub (sets A R t b) t :=
  R5NewAtoms.domains_sub R A q

theorem assemble (s : Prepared W 1 K) (w : W.has t) :
    ∃ F, Pool W (sets A R t) F ∧ ∃ g, W.has g ∧ TruthAt A R t F g := by
  obtain ⟨F,P⟩ := domain_pool A s (R5NewAtoms.has R A w)
  have l : LocalRelation W mem := fun _ _ _ _ x y => Plain.mem x y
  obtain ⟨g,h,E,_⟩ := table_for R A s.schemas P (R5NewAtoms.plain R A w) l
  exact ⟨F,P,g,h,E⟩

end R5NewClock.Proof
