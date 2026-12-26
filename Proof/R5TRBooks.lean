import R5TRBooksSender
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
variable {W F f} {L H : M.F} {P : Axis M} {q tok : M.R}
local notation "C" => compare W f L
local notation "α" => G.pair q tok

include facts in
theorem cuts (w : HasW G) (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H) (p : Price W F f P) (tails : Terminal W f L)
    (e : Nest W H f) (t : G.edge (tokens W F) q tok)
    (r : Presentation (T f (frozen W f facts) (axisPaid W) F 0) q)
    (n : Needed W F f C H q tok) (one : One W F f L H P α) :
    Cuts W F f facts (book W F f C H P w α) q tok (relation f C (event G G.zero false))
      (live W F f H w) (relation f C (last G)) := by
  have fin (k v) := sheet facts w c h p tails e t r n (here G k v) (some k) (finitePos f k v)
  have b : Table.Book f (book W F f C H P w α) :=
    ⟨letters W F f facts w L H P α c p.paid tails,fin,
      sheet facts w c h p tails e t r n (endHere G) none (lastPos f),
      fun k _ _ u v l => sender facts w c h p tails e one fin k u v l⟩
  refine ⟨⟨b,rfl,fun x u => ((domainAt W F f x).mp u).2,?_,?_⟩,?_,?_,?_⟩
  · exact fun x u v => (domainAt W F f x).mpr ⟨u,_,stamped W _,v⟩
  · exact fun x k _ => (lookupAt f x k (stamp G α)).trans (queried W f facts _ _ _).symm
  · exact fun x => (beforeAt W F f w C H P α _ x).trans (liveAt W F f w H α x).symm
  · intro x y
    rw [relationAt,Less,finitePos,finitePos]; rfl
  intro x y
  rw [relationAt,Less,lastPos,lastPos]; rfl

/-- The outstanding physical tests are on the constructed chart. -/
structure Checks (W : Window G) (F : M.F) (f : Frame path R) (facts : Facts M) (L H : M.F)
    (P : Axis M) : Prop where
  nest : Nest W H f
  localTests : ∀ q, Presentation (T f (frozen W f facts) (axisPaid W) F 0) q →
    ∀ tok, G.edge (tokens W F) q tok →
      Needed W F f (compare W f L) H q tok ∧ One W F f L H P (G.pair q tok)

theorem books (w : HasW G) (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H) (p : Price W F f P) (tails : Terminal W f L)
    (v : Checks W F f facts L H P) :
    Books W F f facts (relation f C (event G G.zero false)) (live W F f H w)
      (relation f C (last G)) := by
  intro q r tok t
  obtain ⟨n,o⟩ := v.localTests _ r _ t
  exact ⟨_,cuts facts w c h p tails v.nest t r n o⟩

theorem assemble (w : HasW G) (sch : RealClock.Scheme G)
    (c : Chart G (axis W) (Update f) F) (p : Price W F f P) (tails : Terminal W f L) :
    ∃ H, Chart G (cells W) (Rule W F f C P) H ∧
      (Checks W F f facts L H P → Books W F f facts (relation f C (event G G.zero false))
        (live W F f H w) (relation f C (last G))) ∧
      (Checks W F f facts L H P →
        Split W F f (frozen W f facts) 0 (relation f C (event G G.zero false)) →
        Paid (T f (frozen W f facts) (axisPaid W) F 0).colors) := by
  obtain ⟨D,h⟩ := build W F f w C P sch p.paid
  have r := books facts w c h p tails
  exact ⟨D,h,r,fun v s => R5TRFibres.paid w c s (r v)⟩

end
end R5TRBooks
