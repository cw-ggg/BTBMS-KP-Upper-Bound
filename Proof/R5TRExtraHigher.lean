import R5TRExtraHigherPair
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 6500
namespace R5TRExtraHigher
open scoped R5WCode
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRHigher R5TRHigher.Join R5TRRegistration R5TRPropagate R5TRFibres
open R5TRExtraStart
open Port.R5TRAssembly (Start Program)
open Port.R5TRAdvance
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s}
  {n : ℕ} {q tok : M.R}
open Port.R5TRCursor (program)
open R5TRAssembly.Request (allSlots)

/-- 同一实际请求、同一令牌，按实际页投影取实选母号。 -/
theorem exit (tr : (program a).Trace n s u)
    (real : a.L = Core.R5TRLastWord.L f a.W facts) (paid : a.P = R5TRPrice.price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok)
    (moms : ∀ i, M.upper (Register.mom G q i) (a.mothersOf s)) :
    Port.R5TRDictionary.Exit u (G.pair q tok) := by
  intro r t x b e old hit lt
  by_cases bad : Bad G (Port.R5TRAssembly.Page.row u.r.p a r b)
  · obtain ⟨v,pick,_⟩ := Port.R5TRAdvance.choose u.r.sound bad
    have h := Port.R5TRAdvance.drop tr e old hit lt bad
    obtain ⟨i,l,g⟩ := charge tr real paid token (family h.adj.2.1 moms) h pick
    exact .inr ⟨v,i,pick,l,g⟩
  exact .inl bad

variable {w : HasW G} {sch : RealClock.Scheme G}
local notation "A" => Start.actual f facts w sch
local notation "Q" => allSlots G q

theorem offerExit {u : Program.State A s} (tr : (program A).Trace n s u)
    (h : (A).Offers n ((A).mothersOf s) q) (token : G.edge (tokens (A).W (A).F) q tok) :
    Port.R5TRDictionary.Exit u (G.pair q tok) :=
  exit tr rfl rfl token (offered h)

theorem requestExit {u : Program.State A s} (tr : (program A).Trace n s u)
    (h : ((A).rows n s).Request q) (token : G.edge (tokens (A).W (A).F) q tok) :
    Port.R5TRDictionary.Exit u (G.pair q tok) :=
  offerExit tr ⟨h.1.1,h.2⟩ token

theorem pageCheck (f : Frame path R) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G) :
    PageCheck f facts w sch :=
  fun _ _ _ _ _ h _ _ _ => requestExit h.trace h.request h.token

theorem offerTests {u : Program.State A s} (tr : (program A).Trace n s u)
    (h : (A).Offers n ((A).mothersOf s) q) (token : G.edge (tokens (A).W (A).F) q tok) :
    ∃ c, u.r.Tests c (G.pair q tok) s.colors n :=
  Port.R5TRDictionary.tests rfl tr (offerExit tr h token)

/-- 全槽情形不需要为任何母号附加槽高见证。 -/
theorem finalExit {u : Program.State A s} (tr : (program A).Trace n s u)
    (h : Chosen G (A).P u.r.mothers q) (token : G.edge (tokens (A).W (A).F) Q tok) :
    Port.R5TRDictionary.Exit u (G.pair Q tok) :=
  exit tr rfl rfl token (Port.R5TRAdvance.final h)

theorem finalTests {u : Program.State A s} (tr : (program A).Trace n s u)
    (h : Chosen G (A).P u.r.mothers q) (token : G.edge (tokens (A).W (A).F) Q tok) :
    ∃ c, u.r.Tests c (G.pair Q tok) s.colors n :=
  Port.R5TRDictionary.tests rfl tr (finalExit tr h token)
end
end R5TRExtraHigher
