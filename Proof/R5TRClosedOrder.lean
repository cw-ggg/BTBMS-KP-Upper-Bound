import R5TRClosedBody
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosed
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
open R5TRTerminal (forests closed Body Children)
open R5TRReadback (Letters)
open R5TRAssembly (Start Page)
open R5TRFibres (Static axis)
open R5TRPropagate (Window event limit Table)
open R5TRBooks (col pos Tag domain domainAt memHead writtenTag unique)
variable {f} {facts : Facts M} (A : Start f facts) {x y u v : M.R} {s a b c : M.N}
local notation "freeName" => free G (G.numeral G.zero)
local notation "initial" => event G G.zero false
open R5TRTerminal (selected)
variable {q r : M.R}

include facts in
theorem transitive : R5TRReadback.Transitive (pool f) := by
  rintro _ _ _ ⟨s,a,c,rfl,h⟩ ⟨t,b,d,rfl,k⟩ ⟨u,e,g,rfl,j⟩ i l
  have p : Closed f s a := ⟨_,h⟩
  have z : Closed f t b := ⟨_,k⟩
  have w : Closed f u e := ⟨_,j⟩
  exact (compareAt f p w).mpr ((laws R facts _ _ _).2.1 ((compareAt f p z).mp i) ((compareAt f z w).mp l))

include facts in
theorem irrefl (h : (pool f).has x) : ¬ (pool f).lt x x := by
  obtain ⟨s,a,c,rfl,w⟩ := h
  have k : Closed f s a := ⟨_,w⟩
  exact fun h => (laws R facts _ R.zero R.zero).1 ((compareAt f k k).mp h)

include facts in
theorem byIndex (h : Stream G (pool f).has (pool f).lt q) (i j : M.N) :
    (pool f).lt (G.col q i) (G.col q j) ↔ M.pred lessIndex j i := by
  have tr := transitive (facts:=facts) (f:=f)
  have step (j : M.N) : ∀ i, M.pred lessIndex j i → (pool f).lt (G.col q i) (G.col q j) := by
    have d := R5TRTerminal.closedLow f (closedCmp f)
    have low : Simple (numCtx M) (fun i => M.pred lessIndex j i → (pool f).lt (G.col q i) (G.col q j)) := by
      have a := num (numId M)
      exact ((Local.Num.const j).lt a).imp ((G.col_def (Real.const q) a).binary (Real.const _) d.lt)
    refine G.induction low (fun z => (G.ar.zero _ z).elim) ?_
    intro i ih l
    rcases Words.beforeNext G l with b|rfl
    · exact tr _ _ _ (h.1 _) (h.1 _) (h.1 _) (h.2 _) (ih b)
    exact h.2 _
  refine ⟨fun l => ?_,step j i⟩
  rcases Words.triN G j i with u|rfl|u
  · exact u
  · exact (irrefl (facts:=facts) (h.1 _) l).elim
  exact (irrefl (facts:=facts) (h.1 _) (tr _ _ _ (h.1 _) (h.1 _) (h.1 _) l (step i j u))).elim

/-- A strict comparison between two selected records is precisely the
reverse comparison of their positions, even at nonstandard indices. -/
def reindex {B : Axis M} (facts : Facts M) (h : Stream G (pool f).has (pool f).lt q)
    (k : Stream G (pool f).has (pool f).lt r) (d : Body G (selected G (pool f) r) B) :
    Body G (selected G (pool f) q) B := by
  let E (x u : M.R) := ∃ i, G.col q i = x ∧ G.edge d.blocks.graph (G.col r i) u
  have low : Binary (M:=M) E := by
    intro _ _ _ _ x u
    refine exN ?_
    intro _ _ _ t _ j
    exact ((G.col_def (Real.const q) (num j)).eq (real (t.real x))).and
      ((G.col_def (Real.const r) (num j)).edge G (real (t.real u)) (Term.const _))
  let H := binary_family G low
  refine ⟨d.children,H.choose,?_,?_⟩
  · rintro _ ⟨_,i,rfl⟩
    obtain ⟨z,b,e⟩ := d.blocks.total _ ⟨k.1 i,i,rfl⟩
    exact ⟨z,b,(H.choose_spec _ _).mpr ⟨i,rfl,e⟩⟩
  intro x y u v _ _ l a b g p
  obtain ⟨i,rfl,w⟩ := (H.choose_spec _ _).mp g
  obtain ⟨j,rfl,t⟩ := (H.choose_spec _ _).mp p
  exact d.blocks.strict _ _ _ _ ⟨k.1 i,i,rfl⟩ ⟨k.1 j,j,rfl⟩
    ((byIndex (facts:=facts) k i j).mpr ((byIndex (facts:=facts) h i j).mp l)) a b w t
end
end R5TRClosed
