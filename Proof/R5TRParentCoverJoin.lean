import R5TRParentCoverLive
import R5TRAbsentBodyWalk
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace R5TRParentCover
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRAssembly R5TRHigher R5TRHigher.Join R5TRBooks R5TRRegistration R5TRPropagate
open R5TRFibres R5TRPrice
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s}
  {n : ℕ} {r t b x y v q tok : M.R}
open scoped R5WCode
open R5TRTrack
variable {z : M.R}
local notation "pg" => u.r.p

open R5TRAdvance
local notation "hx" => Drop u n q tok t r x b

/-- 固定切、降标、首母别名和任意给定的最小坏列。可重取该列的坐标。 -/
theorem reselectOfBoundary (bd : ParentBoundary u n q tok)
    (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (h : hx) (p : Sender u q t r b x z y) (pick : Chosen G a.P ((pg).row a r b) v) :
    ∃ i, let w := G.col v i
         Sender u q t r b x z w ∧ Hit u n q tok r b x z w ∧
         ((pg).row a r b).lt x w ∧ a.P.lt x w :=
  liveOfBoundary bd tr real paid h (R5TRAbsentBody.sender_ne h p) p.source p.selected pick

/-- 只检查当前旧槽实际使用的请求母号。 -/
theorem exitAtOfBoundary (bd : ParentBoundary u n q tok)
    (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok)
    (moms : ∀ t r x b, Drop u n q tok t r x b → Support f u.r.p r x (u.r.p.cursor.atCut t x) q) :
    R5TRDictionary.Exit u (G.pair q tok) := by
  intro r t x b e old hit lt
  by_cases bad : Bad G (u.r.p.row a r b)
  · obtain ⟨v,pick,_⟩ := choose u.r.sound bad
    have h := drop tr e old hit lt bad
    have oldBd : Boundary u n q tok := fun t r x b h live _ => bd t r x b h live
    obtain ⟨z,_,p⟩ := senderOfMatch tr real paid token (moms _ _ _ _ h) (matching oldBd) h pick
    obtain ⟨i,_,_,diff,priceLt⟩ := reselectOfBoundary bd tr real paid h p pick
    exact .inr ⟨v,i,pick,diff,priceLt⟩
  exact .inl bad

theorem exitOfBoundary (bd : ParentBoundary u n q tok)
    (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok)
    (moms : ∀ i, M.upper (Register.mom G q i) (a.mothersOf s)) :
    R5TRDictionary.Exit u (G.pair q tok) :=
  exitAtOfBoundary bd tr real paid token (fun _ _ _ _ h i _ => family h.adj.2.1 moms i)

theorem testsOfBoundary (bd : ParentBoundary u n q tok)
    (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok)
    (moms : ∀ i, M.upper (Register.mom G q i) (a.mothersOf s)) :
    ∃ c, u.r.Tests c (G.pair q tok) s.colors n :=
  R5TRDictionary.tests real tr (exitOfBoundary bd tr real paid token moms)

end
end R5TRParentCover
