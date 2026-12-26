import R5TRAdvanceMatch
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
open scoped R5WCode
open R5TRTrack
open R5TRNest (Logged idNum seesEarlier atPrefix)
variable {z e A : M.R} {l D L i j k c h : M.N}
local notation "adr" => R.M.atIndex D
local notation "pg" => u.r.p
local notation "j₀" => u.r.p.cursor.atCut t x
local notation "j₁" => u.r.p.cursor.atCut r x

theorem senderOfMatch (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok) (fam : Support f (pg) r x j₀ q)
    (fit : Matching u n q tok) (h : Drop u n q tok t r x b)
    (pick : Chosen G a.P ((pg).row a r b) v) :
    ∃ z i, Sender u q t r b x z (G.col v i) := by
  obtain ⟨z,_,src,sel,_⟩ := used u.r.sound h.adj.2.1 token fam (u.r.sound.source _ h.old.1.1) h.old.2
  obtain ⟨i,walk⟩ := locateOfMatch tr h fit src sel pick
  have anc := walk.2.1
  refine ⟨z,i,src,sel,walk,same tr real h.adj.2.1 h.hit (pick.1.1 i) anc,anc.strict facts,?_⟩
  rw [paid]; exact anc.priceLt facts a.W a.F a.w

local notation "atR" => u.r.p.cursor.atCut r
local notation "K" => Table.key (G:=G)
theorem chargeOfMatch (tr : (R5TRCursor.program a).Trace n s u) (real : a.L = R5TRLastWord.L f a.W facts)
    (paid : a.P = price f a.W a.F a.w) (token : G.edge (tokens a.W a.F) q tok)
    (fam : Support f (pg) r x j₀ q) (skip : Matching u n q tok) (caps : Caps u n q tok)
    (h : Drop u n q tok t r x b) (pick : Chosen G a.P ((pg).row a r b) v) :
    ∃ z i, let y := G.col v i
           Sender u q t r b x z y ∧ ((pg).row a r b).lt x y ∧ a.P.lt x y := by
  obtain ⟨z,i,g⟩ := senderOfMatch tr real paid token fam skip h pick
  have hy := pick.1.1 i
  obtain ⟨lt,_,_⟩ := atHeads (w:=a.w) facts a.writes (u.r.sound.source _ h.hit.1.1)
    (u.r.sound.source _ hy.1.1) h.hit.2 hy.2 g.reach.2.1 (caps t r x b h z _ g)
  refine ⟨z,i,g,?_,g.cheaper⟩
  change G.edge (R5TRBooks.compare a.W f a.L) (K x ((atR) x)) (K (G.col v i) ((atR) (G.col v i)))
  rw [real]; exact lt

theorem exitAtMatch (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok)
    (moms : ∀ t r x b, Drop u n q tok t r x b → Support f u.r.p r x (u.r.p.cursor.atCut t x) q)
    (skip : Matching u n q tok) (caps : Caps u n q tok) :
    R5TRDictionary.Exit u (G.pair q tok) := by
  intro r t x b e old hit lt
  by_cases bad : Bad G (u.r.p.row a r b)
  · obtain ⟨v,pick,_⟩ := choose u.r.sound bad
    have h := drop tr e old hit lt bad
    obtain ⟨_,i,_,l,g⟩ := chargeOfMatch tr real paid token (moms _ _ _ _ h) skip caps h pick
    exact .inr ⟨v,i,pick,l,g⟩
  exact .inl bad

theorem exitOfMatch (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok)
    (moms : ∀ i, M.upper (Register.mom G q i) (a.mothersOf s))
    (skip : Matching u n q tok) (caps : Caps u n q tok) :
    R5TRDictionary.Exit u (G.pair q tok) :=
  exitAtMatch tr real paid token (fun _ _ _ _ h i _ => family h.adj.2.1 moms i) skip caps

theorem testsOfMatch (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok)
    (moms : ∀ i, M.upper (Register.mom G q i) (a.mothersOf s))
    (skip : Matching u n q tok) (caps : Caps u n q tok) :
    ∃ c, u.r.Tests c (G.pair q tok) s.colors n :=
  R5TRDictionary.tests real tr (exitOfMatch tr real paid token moms skip caps)

variable {w : HasW G} {sch : RealClock.Scheme G}
local notation "A" => Start.actual f facts w sch

theorem offerOfMatch {u : Program.State A s} (tr : (R5TRCursor.program A).Trace n s u)
    (h : (A).Offers n ((A).mothersOf s) q) (token : G.edge (tokens (A).W (A).F) q tok)
    (skip : Matching u n q tok) (caps : Caps u n q tok) :
    ∃ c, u.r.Tests c (G.pair q tok) s.colors n :=
  testsOfMatch tr rfl rfl token (offered h) skip caps

local notation "Q" => Request.allSlots G q

theorem finalOfMatch {u : Program.State A s} (tr : (R5TRCursor.program A).Trace n s u)
    (h : Chosen G (A).P u.r.mothers q) (token : G.edge (tokens (A).W (A).F) Q tok)
    (skip : Matching u n Q tok) (caps : Caps u n Q tok) :
    ∃ c, u.r.Tests c (G.pair Q tok) s.colors n :=
  testsOfMatch tr rfl rfl token (final h) skip caps

end
end R5TRAdvance
