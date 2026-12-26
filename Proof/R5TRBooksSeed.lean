import R5TRBooksChosen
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
variable {path : R5TRClock.Path 3 G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (facts : Facts M) {X : Type} {Γ : Ctx M X}

/-- At the genuine seed the same alias has both physical heads. The final
membership test is exactly preselection and is not asserted unconditionally. -/
theorem seed (w : HasW G) (c : Chart G (axis W) (Update f) F) (C H : M.F) (P : Axis M) :
    ∃ q tok x, let B := book W F f C H P w (G.pair q tok)
               G.edge (tokens W F) q tok ∧
               G.edge F B.α (G.col x G.zero) ∧ M.upper x B.domain ∧
               (B.fibres.row (event G G.zero false)).has x ∧
               B.tag R x (B.pos R none x) B.α ∧
               ((B.fibres.row (last G)).has x ↔ B.X (last G) x) ∧
               ¬ Presentation (T f (frozen W f facts) (axisPaid W) F 1) q := by
  obtain ⟨q,tok,x,_,ne,u,v,b,k,_⟩ := R5TRFibres.seed W F (n:=0) f facts c
    (relation f C (event G G.zero false))
  have d := (actualBottom facts c _ u x).mp b
  have y := (domainAt W F f x).mpr ⟨d.1,_,stamped W _,v⟩
  have z := (lastTag facts c y _).mpr k
  refine ⟨q,tok,x,u,v,y,?_,?_,?_,ne⟩
  · rw [←start facts w c u H C] at b; exact b
  · rw [tagAt]; rw [lastPos] at z; exact z
  rw [beforeAt]
  change ((fibre W F f C H w _).row _).has _ ↔ _
  rw [fibreAt]
  exact ⟨And.left,fun l => ⟨l,z⟩⟩

end
end R5TRBooks
