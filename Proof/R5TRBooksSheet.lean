import R5TRBooksRetain
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRBooks
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode R5TRFibres
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (facts : Facts M) {X : Type} {Γ : Ctx M X}
variable {W F f} {L H : M.F} {P : Axis M} {s q tok : M.R}
local notation "C" => compare W f L
local notation "α" => G.pair q tok
local notation "a₀" => stamp G α

/-- A price is fixed once for all cells and requests. -/
structure Price (W : Window G) (F : M.F) (f : Frame path R) (P : Axis M) : Prop where
  paid : Paid P
  support : ∀ x, M.upper x (domain W F f) → P.has x

include facts in
theorem sheet (w : HasW G) (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H) (p : Price W F f P) (tails : Terminal W f L)
    (e : Nest W H f) (t : G.edge (tokens W F) q tok)
    (r : Presentation (T f (frozen W f facts) (axisPaid W) F 0) q)
    (n : Needed W F f C H q tok) (hs : (old G).has s) (k : Option M.N)
    (cursor : ∀ x, pos f s x = (book W F f C H P w α).pos R k x) :
    (book W F f C H P w α).Sheet R s k := by
  have g := beforeAt W F f w C H P α s
  have v := onSheet W F f w C H P α s
  constructor
  · exact fun _ u => p.support _ u.1
  · intro x b u
    rw [v,tagAt,←cursor]
    exact and_iff_right ((g _).mp u)
  · intro x u
    have z := (g _).mp u
    obtain ⟨b,hb,y⟩ := total facts c h e hs z
    exact ⟨_,hb,(v _ _).mpr ⟨z,y⟩⟩
  · intro x b
    rw [v,g]
    change ((allRows W F f C H w s).row b).has x ↔ _
    rw [allAt]
    exact ⟨fun j => ⟨j.1,j⟩,And.right⟩
  · intro x y b
    rw [←cursor,←cursor]
    exact relationAt f C s b x y
  · intro b x y z
    change let U := (allRows W F f C H w s).row b
           U.has x → U.has y → U.has z → U.lt x y → U.lt y z → U.lt x z
    rw [allAt]
    intro _ _ _ _ l m
    exact (compareAt W f L x (pos f s x) z (pos f s z)).mpr (lexTrans facts tails
      ((compareAt W f L x (pos f s x) y (pos f s y)).mp l)
      ((compareAt W f L y (pos f s y) z (pos f s z)).mp m))
  · exact (fibreAt W F f w C H s a₀).trans (allAt W F f w C H s a₀).symm
  · exact fun _ u => (g _).mpr (selectedBefore h hs u)
  intro u y i
  change Chosen G P ((fibre W F f C H w a₀).row s) u at y
  rw [fibreAt] at y
  have named : (names W).has a₀ := .inr (stamped W _)
  exact (selectedAt W H _ _).mpr ⟨_,named,(read h hs named _).mpr
    ⟨admitted facts w c h t r n hs ⟨u,y.1⟩,u,y,i,rfl⟩⟩

end
end R5TRBooks
