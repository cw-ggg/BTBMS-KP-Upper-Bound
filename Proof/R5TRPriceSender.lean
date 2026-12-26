import R5TRPriceAlias
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRPrice
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open scoped R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {X : Type} {Γ : Ctx M X}
  {W : Window G} {F H C : M.F} {P : Axis M} {x y z q tok t : M.R}
variable {v b u : M.R} {L : M.F} {w : HasW G}

/-- A selected alias at this label belongs to every least bad sequence
of the full row. No selection of the whole written domain is used. -/
theorem coordinate (facts : Facts M) (w : HasW G)
    (c : Chart G (axis W) (Update f) F) (h : Chart G (cells W) (Rule W F f C P) H)
    (p : Price W F f P) (ht : (old G).has t)
    (sel : InUnion W H t y) (tag : Tag f y (R5TRBooks.pos f t y) b)
    (pick : Chosen G P (Row W F f C H t b) v) : ∃ j, G.col v j = y := by
  obtain ⟨a,ha,g⟩ := sel
  obtain ⟨_,z,k,i,rfl⟩ := (read h ht ha _).mp g
  have d := (k.1.1 i).1.1
  have eq := R5TRBooks.unique facts (memHead W F f c d (k.1.1 i).2) (memHead W F f c d tag)
  subst b
  have low : (Row W F f C H t a).Defined := by
    rw [←readInput W F f w C]; exact (input W F f C w).defined _ _
  have a' := chooseBad G P _ p.paid low (fun _ m => p.support _ m.1.1) ⟨z,k.1⟩
  exact ⟨i,congrArg (fun r => G.col r i) (a'.unique pick k)⟩

local notation "P₀" => price f W F w
local notation "C₀" => compare W f L

theorem senderAt (facts : Facts M) (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P₀) H) (ht : (old G).has t)
    (sel : InUnion W H t y) (tag : Tag f y (R5TRBooks.pos f t y) b)
    (pick : Chosen G P₀ (Row W F f C H t b) v) (link : Ancestor f x y) :
    ∃ j, G.col v j = y ∧ cost f x < cost f (G.col v j) ∧ (P₀).lt x (G.col v j) := by
  obtain ⟨j,e⟩ := coordinate facts w c h (certified f W F w) ht sel tag pick
  exact ⟨j,e,by rw [e]; exact link.strict facts,by rw [e]; exact link.priceLt facts W F w⟩

end
end R5TRPrice
