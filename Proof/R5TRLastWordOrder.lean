import R5TRLastWordGraph
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRLastWord
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback R5TRSplit
open Primrec (fst snd const)
noncomputable section
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window Table limit)
open R5TRBooks
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R) (D : Frozen G)

def Earlier (k l : M.R) := ∃ u v, Reads f D k u ∧ Reads f D l v ∧ D.Lt u v

theorem earlierLow : Binary (M:=M) (Earlier f D) := by
  intro _ _ _ _ k l
  refine exR ?_
  intro _ _ _ a _ u
  refine exR ?_
  intro _ _ _ b _ v
  have c := a.trans b
  exact (readsLow f D (c.real k) (b.real u)).and
    ((readsLow f D (c.real l) v).and (D.ltLow (b.real u) v))

variable (W : Window G) (facts : Facts M)

def L := (binary_family G (earlierLow f (frozen W f facts))).choose
abbrev C := R5TRBooks.compare W f (L f W facts)

variable {f W D} {x y u v k l : M.R}
local notation "A" => frozen W f facts

theorem edge (k l : M.R) : G.edge (L f W facts) k l ↔ Earlier f A k l :=
  (binary_family G (earlierLow f A)).choose_spec _ _

theorem onReads (r : Reads f A k u) (s : Reads f A l v) :
    G.edge (L f W facts) k l ↔ (A).Lt u v := by
  rw [edge]
  refine ⟨?_,fun h => ⟨_,_,r,s,h⟩⟩
  rintro ⟨_,_,a,b,h⟩
  rwa [single a r,single b s] at h

theorem irr (r : Reads f D k u) (p : D.Lt u u) : False := by
  obtain ⟨i,_,h⟩ := p
  exact D.alphabetPaid.order.irrefl _ (mem r i) h
theorem trans {m' w : M.R} (a : Reads f D k u) (b : Reads f D l v) (c : Reads f D m' w)
    (p : D.Lt u v) (q : D.Lt v w) : D.Lt u w := by
  obtain ⟨i,s,d⟩ := p
  obtain ⟨j,t,e⟩ := q
  rcases Words.triN G i j with h|rfl|h
  · exact ⟨i,fun o g => (s o g).trans (t o (G.ar.linear.trans _ _ _ g h)),by rwa [←t i h]⟩
  · exact ⟨i,fun o g => (s o g).trans (t o g),
      D.alphabetPaid.order.trans _ _ _ (mem a i) (mem b i) (mem c i) d e⟩
  exact ⟨j,fun o g => (s o (G.ar.linear.trans _ _ _ g h)).trans (t o g),by rwa [s j h]⟩

theorem terminal : Terminal W f (L f W facts) := by
  constructor
  · intro _ _ _ _ h
    obtain ⟨_,_,r,s,p⟩ := (edge facts _ _).mp h
    exact irr r (by rwa [single s r] at p)
  intro _ _ _ _ _ _ _ _ _ _ p q
  obtain ⟨_,_,a,b,h⟩ := (edge facts _ _).mp p
  obtain ⟨_,_,d,c,t⟩ := (edge facts _ _).mp q
  rw [single d b] at t
  exact (edge facts _ _).mpr ⟨_,_,a,c,trans a b c h t⟩
end
end R5TRLastWord
