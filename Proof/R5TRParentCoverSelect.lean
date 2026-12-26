import R5TRParentCoverPath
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
local notation "j₀" => u.r.p.cursor.atCut t x
local notation "atR" => u.r.p.cursor.atCut r
local notation "K" => Table.key (G:=G)
open R5TRLastWord (Reads)
variable {U V : M.R}
open R5TRAdvanceCover
open R5TRNest (Logged)
open R5TRAdvance
local notation "hx" => Drop u n q tok t r x b

/-- 已到目标时只检验实际游标两侧。其余位置只要原生响应与本槽相同。
   限制在确有原生来路和余路的实选祖先。 -/
def Check (u : Program.State a s) (n : ℕ) (q tok r x b z : M.R) :=
  ∀ l L D A j, Logged f x l L D A → j < L → G.col A j = b →
    let X := R.M.atIndex D L
    let query := R.pair X (u.r.p.cursor.atCut r x)
    ∀ y d, Good a u.r.p r b x z y d l query (R.M.atIndex D j) →
    (d ≠ b → Respond f l query y (u.r.p.cursor.atCut r y)) ∧
    (d = b → ∀ Y g, G.col y G.zero = mother G l Y g → Adjacent u n q tok r x y X Y)

/-- 命中点和实际母号均固定，不改变原始日志、时刻和地址。 -/
def Hit (u : Program.State a s) (n : ℕ) (q tok r b x z y : M.R) :=
  ∀ l d₁ d₂ e g, G.col x G.zero = mother G l d₁ e → G.col y G.zero = mother G l d₂ g →
    Following a u.r.p r b z y l (R.pair d₁ (u.r.p.cursor.atCut r x)) ∧ Adjacent u n q tok r x y d₁ d₂

theorem select (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (h : hx) (ne : b ≠ absent G) (use : Used f x j₀ q z) (sel : G.edge (pg).marks r z)
    (pick : Chosen G a.P ((pg).row a r b) v) (test : Check u n q tok r x b z) :
    ∃ i, let y := G.col v i
         Sender u q t r b x z y ∧ Hit u n q tok r b x z y := by
  obtain ⟨l,L,D,A,j,m',hj,lab,start⟩ := goal h ne use
  have checks := test l L D A j m' hj lab
  obtain ⟨i,good⟩ := locate tr h use sel pick m' hj lab start (fun _ _ w => (checks _ _ w).1)
  have anc := good.1.2.1
  have cheap := anc.priceLt facts a.W a.F a.w
  rw [←paid] at cheap
  refine ⟨i,⟨use,sel,good.1,same tr real h.adj.2.1 h.hit (pick.1.1 i) anc,anc.strict facts,cheap⟩,?_⟩
  intro l' d₁ d₂ e g ex ey
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (m'.2.1.symm.trans ex)
  exact ⟨good.2.2,(checks _ _ good).2 rfl _ _ ey⟩

theorem strict (h : hx) (p : Sender u q t r b x z y) (hit : Hit u n q tok r b x z y)
    (ux : Reads f a.D (K x ((atR) x)) U) (vy : Reads f a.D (K y ((atR) y)) V) :
    a.D.Lt U V := by
  obtain ⟨_,_,_,_,_,_,_,ex,_,_,_,ey⟩ := p.reach.2.1
  obtain ⟨way,atY⟩ := hit _ _ _ _ _ ex ey
  exact (aligned h p ex ey (follow h p ex ey way) atY ux vy).strict facts f
    (R5TRLastWord.mem ux) (R5TRLastWord.mem vy)
end
end R5TRParentCover
