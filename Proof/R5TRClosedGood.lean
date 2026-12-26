import R5TRClosedWidth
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
open R5TRSplit (owner root)
variable {q : M.R} {W : Window G}

/-- Replacement only crosses the seam preceding the chosen coordinate. -/
theorem replaceShort (h : Chosen G (short f W) (pool f) q) (mem : (pool f).has x)
    {i : M.N} (small : breadth f x < breadth f (G.col q i))
    (seam : ∀ j, G.succ j = i → (pool f).lt x (G.col q j)) : GoodAt G (pool f) x := by
  refine ⟨mem,?_⟩
  rintro ⟨v,l,rfl⟩
  obtain ⟨u,p,e,g⟩ := R5TRPropagate.insertStream G q v i
  refine h.2 u ⟨?_,?_⟩ i ⟨p,by rw [e]; exact .inl small⟩
  · intro j
    by_cases t : M.pred lessIndex j i
    · rw [p j t]; exact h.1.1 _
    obtain ⟨k,w,_⟩ := g _ t
    rw [w]; exact l.1 _
  intro j
  by_cases t : M.pred lessIndex j i
  · rw [p j t]
    by_cases a : M.pred lessIndex (G.succ j) i
    · rw [p _ a]; exact h.1.2 _
    have same := G.ar.linear.trichotomous _ _ a ((G.ar.succ j i).mpr t)
    rw [same,e]; exact seam _ same
  obtain ⟨k,u',v'⟩ := g _ t
  rw [u',v']; exact l.2 _

include facts in
theorem oldChild (h : Chosen G (short f W) (pool f) q) {i j : M.N}
    (sel : G.col q j = record G s a) (cl : Closed f s a)
    (rank : i < total R (owner R a) (trunk R (f.p.stateAt s) a)) :
    let H := trunk R (f.p.stateAt s) a
    let b := physicalAddr R a (root R a H i)
    Closed f s b → (∀ k, G.succ k = j → (pool f).lt (record G s b) (G.col q k)) →
      GoodAt G (pool f) (record G s b) := by
  intro _ _ c cut
  exact replaceShort h (closedAt.mpr c) (i:=j) (by rw [sel]; exact shorter (facts:=facts) cl rank) cut

include facts in
theorem oldFirst (h : Chosen G (short f W) (pool f) q) {i : M.N}
    (sel : G.col q G.zero = record G s a) (cl : Closed f s a)
    (rank : i < total R (owner R a) (trunk R (f.p.stateAt s) a)) :
    let H := trunk R (f.p.stateAt s) a
    let b := physicalAddr R a (root R a H i)
    Closed f s b → GoodAt G (pool f) (record G s b) := by
  intro _ _ c
  exact oldChild (facts:=facts) h sel cl rank c fun j e => (G.ar.succ_ne j e).elim

/- A nonincreasing comparison of cleared keys suffices, including ties. -/
include facts in
theorem oldWeak (h : Chosen G (short f W) (pool f) q) {i j : M.N}
    (sel : G.col q j = record G s a) (cl : Closed f s a)
    (rank : i < total R (owner R a) (trunk R (f.p.stateAt s) a)) :
    let H := trunk R (f.p.stateAt s) a
    let b := physicalAddr R a (root R a H i)
    Closed f s b → ¬ Before R (key R (f.p.stateAt s) a) (key R (f.p.stateAt s) b) →
      GoodAt G (pool f) (record G s b) := by
  intro _ b c w
  refine oldChild (facts:=facts) h sel cl rank c ?_
  rintro k rfl
  have d := h.1.2 k
  rw [sel] at d
  obtain ⟨u,t,y,e,g⟩ := h.1.1 k
  rw [e] at d ⊢
  have z : Closed f u t := ⟨_,g⟩
  have l := (compareAt f cl z).mp d
  apply (compareAt f c z).mpr
  rcases (laws R facts (key R (f.p.stateAt s) a) (key R (f.p.stateAt s) b) R.zero).2.2 with p|p|p
  · exact (w p).elim
  · rw [←p]; exact l
  exact (laws R facts _ _ _).2.1 p l
end
end R5TRClosed
