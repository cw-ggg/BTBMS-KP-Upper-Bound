import R5TRAdvanceDrop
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
variable {z : M.R}
local notation "pg" => u.r.p
local notation "j₀" => u.r.p.cursor.atCut t x
local notation "atR" => u.r.p.cursor.atCut r
local notation "K" => Table.key (G:=G)

def NoSkip (u : Program.State a s) (n : ℕ) (q tok : M.R) :=
  ∀ t r x b, Drop u n q tok t r x b → b ≠ absent G → ¬u.r.p.First a r b →
    ∀ z, Used f x (u.r.p.cursor.atCut t x) q z → G.edge u.r.p.marks r z →
    ∀ y e, Along a u.r.p r b x z y e → ¬(names a.W).lt e b

def Same (a : Start f facts) (p : Page G) (r b x y : M.R) :=
  let i := p.cursor.atCut r x
  let j := p.cursor.atCut r y
  (b = absent G ∧ i = program pr_count R (col f x) ∧ j = program pr_count R (col f y) ∧
    ((p.row a r b).lt x y ↔ G.edge a.L (K x i) (K y j))) ∨
  (b ≠ absent G ∧ ∃ t u d v g a₀ H J,
    G.col x G.zero = mother G t u d ∧ G.col y G.zero = mother G t v g ∧
    f.At t u i (R.S (program pr_number R a₀)) H ∧ f.At t v j (R.S (program pr_number R a₀)) J ∧
    R5TRNest.sees R u a₀ ∧ R5TRNest.sees R v a₀ ∧
    cost f x < cost f y ∧ cost f y < R5TRPrice.size R (f.p.stateAt t) a₀)

theorem same (tr : (R5TRCursor.program a).Trace n s u) (real : a.L = R5TRLastWord.L f a.W facts)
    (hr : (pg).axis.has r) (hx : ((pg).row a r b).has x) (hy : ((pg).row a r b).has y)
    (anc : Ancestor f x y) : Same a (pg) r b x y := by
  by_cases e : b = absent G
  · subst b
    have h := bodies tr hr hx hy real
    have ex := exhausted tr hr hx
    have ey := exhausted tr hr hy
    exact .inl ⟨rfl,ex,ey,by rw [ex,ey]; exact h⟩
  exact .inr ⟨e,anc.commonExit facts a.writes (u.r.sound.source _ hx.1.1)
    (u.r.sound.source _ hy.1.1) hx.2 hy.2 e⟩

structure Sender (u : Program.State a s) (q t r b x z y : M.R) : Prop where
  source : Used f x (u.r.p.cursor.atCut t x) q z
  selected : G.edge u.r.p.marks r z
  reach : Along a u.r.p r b x z y b
  common : Same a u.r.p r b x y
  costLt : cost f x < cost f y
  cheaper : a.P.lt x y

theorem sender (tr : (R5TRCursor.program a).Trace n s u) (real : a.L = R5TRLastWord.L f a.W facts)
    (paid : a.P = price f a.W a.F a.w) (token : G.edge (tokens a.W a.F) q tok)
    (fam : Support f (pg) r x j₀ q) (skip : NoSkip u n q tok) (h : Drop u n q tok t r x b)
    (pick : Chosen G a.P ((pg).row a r b) v) :
    ∃ z i, Sender u q t r b x z (G.col v i) := by
  obtain ⟨z,_,src,sel,_⟩ := used u.r.sound h.adj.2.1 token fam (u.r.sound.source _ h.old.1.1) h.old.2
  obtain ⟨i,walk⟩ := locate tr h.adj.2.1 src.choose_spec.2.2 sel pick
    (fun ne g => skip _ _ _ _ h ne g z src sel)
  have anc := walk.2.1
  refine ⟨z,i,src,sel,walk,same tr real h.adj.2.1 h.hit (pick.1.1 i) anc,anc.strict facts,?_⟩
  rw [paid]; exact anc.priceLt facts a.W a.F a.w

open R5TRLastWord (Reads)
/-- The physical cover is tested only on a real path to the same exit. -/
def Caps (u : Program.State a s) (n : ℕ) (q tok : M.R) :=
  ∀ t r x b, Drop u n q tok t r x b → ∀ z y, Sender u q t r b x z y →
  let i := u.r.p.cursor.atCut r x
  let j := u.r.p.cursor.atCut r y
  ¬(bare f (x,i) ∧ ¬bare f (y,j)) → ∀ l d e g h,
    G.col x G.zero = mother G l d g → G.col y G.zero = mother G l e h →
    ∀ U V, Reads f a.D (K x i) U → Reads f a.D (K y j) V →
      Cover a.D R (sub R (program pr_number R d) (program pr_number R e)) U V

theorem charge (tr : (R5TRCursor.program a).Trace n s u) (real : a.L = R5TRLastWord.L f a.W facts)
    (paid : a.P = price f a.W a.F a.w) (token : G.edge (tokens a.W a.F) q tok)
    (fam : Support f (pg) r x j₀ q) (skip : NoSkip u n q tok) (caps : Caps u n q tok)
    (h : Drop u n q tok t r x b) (pick : Chosen G a.P ((pg).row a r b) v) :
    ∃ z i, let y := G.col v i
           Sender u q t r b x z y ∧ ((pg).row a r b).lt x y ∧ a.P.lt x y := by
  obtain ⟨z,i,g⟩ := sender tr real paid token fam skip h pick
  have hy := pick.1.1 i
  obtain ⟨lt,_,_⟩ := atHeads (w:=a.w) facts a.writes (u.r.sound.source _ h.hit.1.1)
    (u.r.sound.source _ hy.1.1) h.hit.2 hy.2 g.reach.2.1 (caps t r x b h z _ g)
  refine ⟨z,i,g,?_,g.cheaper⟩
  change G.edge (R5TRBooks.compare a.W f a.L) (K x ((atR) x)) (K (G.col v i) ((atR) (G.col v i)))
  rw [real]; exact lt
end
end R5TRAdvance
