import R5TRAdvanceSelection
import R5TRCursor
import R5TRPriceHigher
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
variable {X : Type} {Γ : Ctx M X} {z : M.R} {j : M.N}
open OmegaY.PTO.Gap.SetTree (Term)

/-- A physical response at the given slot, with the entire mother record. -/
def Parent (f : Frame path R) (x : M.R) (j : M.N) (y : M.R) := ∃ s u v e g,
  G.col x G.zero = mother G s u e ∧ G.col y G.zero = mother G s v g ∧ f.Points s u j v

theorem parentLow (f : Frame path R) {x y : X → M.R} {j : X → M.N}
    (hx : Real Γ x) (hj : Local.Num Γ j) (hy : Real Γ y) :
    Simple Γ (fun w => Parent f (x w) (j w) (y w)) := by
  refine exN ?_
  intro _ _ _ a _ s
  refine exN ?_
  intro _ _ _ b _ u
  refine exN ?_
  intro _ _ _ c _ v
  refine exR ?_
  intro _ _ _ d _ e
  refine exR ?_
  intro _ _ _ h _ g
  have k := d.trans h
  have l := c.trans k
  have o := b.trans l
  have i := a.trans o
  have t := num (o.num s)
  have r := num (l.num u)
  have p := num (k.num v)
  exact ((G.col_def (hx.comp i) (Local.Num.const _)).eq (motherLow G t r (real (h.real e)))).and
    (((G.col_def (hy.comp i) (Local.Num.const _)).eq (motherLow G t p (real g))).and
      (f.pointsLow t r (hj.comp i) p))

/-- Only the first edge uses the old slot. Every further edge uses the new cut. -/
def Hop (a : Start f facts) (p : Page G) (r b x y : M.R) :=
  G.edge p.marks r y ∧ Parent f x (p.cursor.atCut r x) y ∧
  ∃ q tok i, G.edge (tokens a.W a.F) q tok ∧
    Tag f x (p.cursor.atCut r x) (stamp G (G.pair q tok)) ∧
    (names a.W).lt b (stamp G (G.pair q tok)) ∧ G.col y G.zero = Register.mom G q i

theorem hopLow (a : Start f facts) (p : Page G) (r b : M.R) {x y : X → M.R}
    (hx : Real Γ x) (hy : Real Γ y) : Simple Γ (fun w => Hop a p r b (x w) (y w)) := by
  have j := p.cursor.low (Real.const r) hx
  refine ((Real.const r).edge G hy (Term.const _)).and ((parentLow f hx j hy).and (exR ?_))
  intro _ _ _ d _ q
  refine exR ?_
  intro _ _ _ h _ tok
  refine exN ?_
  intro _ _ _ k _ i
  have l := h.trans k
  have e := d.trans l
  have y := real (l.real q)
  have z := real (k.real tok)
  have sig := (Real.const (G.numeral G.one)).pair G (y.pair G z)
  exact (y.edge G z (Term.const _)).and ((tagLow f (hx.comp e) (j.comp e) sig).and
    (((Real.const b).binary sig (namesPaid a.W).low.lt).and
    ((G.col_def (hy.comp e) (Local.Num.const _)).eq (Register.momLow y (num i)))))

def Walk (a : Start f facts) (p : Page G) (r b z y : M.R) := ∃ w l,
  G.col w G.zero = z ∧ G.col w l = y ∧ ∀ i, M.pred lessIndex i l →
    Hop a p r b (G.col w i) (G.col w (G.succ i))

theorem walkLow (a : Start f facts) (p : Page G) (r b z : M.R) :
    Unary (M:=M) (Walk a p r b z) := by
  intro _ _ _ y
  refine exR ?_
  intro _ _ _ h _ w
  refine exN ?_
  intro _ _ _ k _ l
  have t := real (k.real w)
  refine ((G.col_def t (Local.Num.const _)).eq (Real.const _)).and
    (((G.col_def t (num l)).eq (real ((h.trans k).real y))).and (allN ?_))
  exact fun _ e _ i => ((num i).lt (num (e.num l))).imp (hopLow a p r b
    (G.col_def (t.comp e) (num i)) (G.col_def (t.comp e) ((num i).next G)))

theorem refl (a : Start f facts) (p : Page G) (r b z : M.R) : Walk a p r b z z := by
  obtain ⟨w,h⟩ := R5TRCursor.tabulate G (fun _ => z) (fun _ => Real.const _)
  exact ⟨w,G.zero,h _,h _,fun i l => (G.ar.zero _ l).elim⟩

theorem Walk.next (h : Walk a p r b z x) (e : Hop a p r b x y) : Walk a p r b z y := by
  obtain ⟨w,l,hz,hx,step⟩ := h
  obtain ⟨w',eq,old⟩ := R5TRCursor.update G w l y
  refine ⟨w',G.succ l,(old _ (G.ar.zero _)).trans hz,eq,?_⟩
  intro i hi
  rcases Words.beforeNext G hi with j|rfl
  · rw [old _ (fun k => G.ar.linear.irrefl _ (G.ar.linear.trans _ _ _ j k)),
      old _ ((G.ar.succ _ _).mpr j)]
    exact step i j
  rw [eq,old _ (G.ar.linear.irrefl _),hx]
  exact e
end
end R5TRAdvance
