import R5TRAdvanceSender
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace R5TRAdvance
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRAssembly R5TRHigher R5TRHigher.Join R5TRBooks R5TRRegistration R5TRPropagate
open R5TRFibres R5TRPrice
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s} {J : Program a}
  {n : ℕ} {p d : Page G} {r t b x y v q tok : M.R}

/-- The two outstanding physical conditions are local to the given trace. -/
theorem exitAt (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok)
    (moms : ∀ t r x b, Drop u n q tok t r x b → Support f u.r.p r x (u.r.p.cursor.atCut t x) q)
    (skip : NoSkip u n q tok) (caps : Caps u n q tok) :
    R5TRDictionary.Exit u (G.pair q tok) := by
  intro r t x b e old hit lt
  by_cases bad : Bad G (u.r.p.row a r b)
  · obtain ⟨v,pick,_⟩ := choose u.r.sound bad
    have h := drop tr e old hit lt bad
    obtain ⟨_,i,_,l,g⟩ := charge tr real paid token (moms _ _ _ _ h) skip caps h pick
    exact .inr ⟨v,i,pick,l,g⟩
  exact .inl bad

theorem exit (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok)
    (moms : ∀ i, M.upper (Register.mom G q i) (a.mothersOf s))
    (skip : NoSkip u n q tok) (caps : Caps u n q tok) :
    R5TRDictionary.Exit u (G.pair q tok) :=
  exitAt tr real paid token (fun _ _ _ _ h i _ => family h.adj.2.1 moms i) skip caps

theorem tests (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok)
    (moms : ∀ i, M.upper (Register.mom G q i) (a.mothersOf s))
    (skip : NoSkip u n q tok) (caps : Caps u n q tok) :
    ∃ c, u.r.Tests c (G.pair q tok) s.colors n :=
  R5TRDictionary.tests real tr (exit tr real paid token moms skip caps)

variable {w : HasW G} {sch : RealClock.Scheme G}
local notation "A" => Start.actual f facts w sch

theorem offerTests {u : Program.State A s} (tr : (R5TRCursor.program A).Trace n s u)
    (h : (A).Offers n ((A).mothersOf s) q) (token : G.edge (tokens (A).W (A).F) q tok)
    (skip : NoSkip u n q tok) (caps : Caps u n q tok) :
    ∃ c, u.r.Tests c (G.pair q tok) s.colors n :=
  tests tr rfl rfl token (offered h) skip caps

local notation "Q" => Request.allSlots G q

theorem finalTests {u : Program.State A s} (tr : (R5TRCursor.program A).Trace n s u)
    (h : Chosen G (A).P u.r.mothers q) (token : G.edge (tokens (A).W (A).F) Q tok)
    (skip : NoSkip u n Q tok) (caps : Caps u n Q tok) :
    ∃ c, u.r.Tests c (G.pair Q tok) s.colors n :=
  tests tr rfl rfl token (final h) skip caps

end
end R5TRAdvance
