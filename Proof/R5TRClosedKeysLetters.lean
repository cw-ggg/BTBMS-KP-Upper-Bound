import R5TRClosedKeysWeak
import R5TRClosedListBase
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedKeys
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock
open R5TRSplit (startAt total part)
open R5TRLastWord (trunk)
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
open TBMS.Native (Expr ExprLt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R)
open R5TRClosed (pr_norm physicalAddr record firstPool pool)
open R5TRSplit (owner root body piece count raw)
open R5TRClosedList (Live Keys)
variable (q : M.R)

abbrev code (s a i : M.N) := G.numeral (digit R (f.p.stateAt s) a i)

theorem liveLow {s a i : X → M.N} (u : Local.Num Γ s) (v : Local.Num Γ a) (t : Local.Num Γ i) :
    Simple Γ (fun j => Live f q (s j) (a j) (i j)) := by
  have l := t.lt (countLow f u v)
  simp only [R.less] at l
  refine Simple.and (Simple.and (closedLow f u v) (exN ?_)) l
  exact fun _ r _ w => (G.col_def (Real.const _) (num w)).eq (motherLow G (u.comp r) (v.comp r) (Real.const _))

def alphabet : Axis M := ⟨fun x => ∃ s a i, Live f q s a i ∧ x = code f s a i, G.edge (nativeCmp f)⟩

theorem defined : (alphabet f q).Defined := by
  refine ⟨?_,fun x y => G.edge_def (Term.const _) x y⟩
  intro _ _ _ x
  refine exN ?_
  intro _ _ _ u _ s
  refine exN ?_
  intro _ _ _ v _ a
  refine exN ?_
  intro _ _ _ r _ i
  let t := num ((v.trans r).num s)
  let b := num (r.num a)
  exact (liveLow f q t b (num i)).and ((real ((u.trans (v.trans r)).real x)).eq
    ((digitLow f t b (num i)).numeral G))

theorem numeral {x : M.R} (h : (alphabet f q).has x) : ∃ z, x = G.numeral z := by
  obtain ⟨_,_,_,_,e⟩ := h; exact ⟨_,e⟩
theorem linear (facts : Facts M) : Linear M (alphabet f q).has (alphabet f q).lt := by
  constructor
  · intro x h
    obtain ⟨a,rfl⟩ := numeral f q h
    exact fun e => (laws R facts a a a).1 ((nativeAt f _ _).mp e)
  · intro x y z u v w
    obtain ⟨a,rfl⟩ := numeral f q u
    obtain ⟨b,rfl⟩ := numeral f q v
    obtain ⟨c,rfl⟩ := numeral f q w
    exact fun l t => (nativeAt f _ _).mpr ((laws R facts a b c).2.1
      ((nativeAt f _ _).mp l) ((nativeAt f _ _).mp t))
  intro x y u v
  obtain ⟨a,rfl⟩ := numeral f q u
  obtain ⟨b,rfl⟩ := numeral f q v
  rcases (laws R facts a b b).2.2 with l|l|l
  · exact .inl ((nativeAt f _ _).mpr l)
  · exact .inr (.inl (congrArg G.numeral l))
  exact .inr (.inr ((nativeAt f _ _).mpr l))


theorem keys (facts : Facts M) : Keys f q (alphabet f q) (code f) where
  low := fun u v t => (digitLow f u v t).numeral G
  mem := fun h => ⟨_,_,_,h,rfl⟩
  weak := fun h l => weak facts h.1.1 h.2 ((nativeAt f _ _).mp l)
  aligned := by
    intro s a t b i u v e
    have g := aligned facts u.1.1 v.1.1 u.2 v.2 e
    exact ⟨fun h => congrArg G.numeral (g.1 h),fun h => (nativeAt f _ _).mpr (g.2 h)⟩
end
end R5TRClosedKeys
