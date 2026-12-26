import R5TRReadbackGood

/-! Static aliases are retained. The physical slot at the bottom is read
from the actual one-empty-key query, independently of the alias. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TRReadback
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment
open scoped R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)

/-- Each extension is indexed by its issuing sign and its unchanged mother.
The last argument is a static alias. No residual-slot assertion about tag. -/
def Origin (issued : M.F) (q token t : M.R) := ∃ i s a j d x b tag e,
  G.col q i = G.pair x (Frame.name G s a j d) ∧
  G.edge issued (G.pair (G.pair q token) (Frame.mother G s a d)) t ∧
  t = Frame.name G s b tag e ∧ InHeight R (R.pair a j) b ∧
  Link R (f.p.stateAt s) b a

/-- The original slot, not a slot in a renumbered remainder. -/
theorem offer {T : Rows G} {n : ℕ} (c : f.Certified n T) {u : M.R} (h : T.Offer u)
    {s a j : M.N} {x d : M.R} (e : u = G.pair x (Frame.name G s a j d)) :
    T.At (Frame.mother G s a d) j x ∧ ∃ k H, f.At s a j k H ∧
      (readings path).level H = Frame.grade G n := by
  obtain ⟨v,b,l,⟨y,w,r⟩,bnd⟩ := c _ h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Frame.nameInj (G.pair_eq (r.symm.trans e)).2
  refine ⟨?_,bnd⟩
  obtain ⟨p,i,z,h,rfl⟩ := h
  obtain ⟨rfl,k⟩ := G.pair_eq e
  obtain ⟨rfl,g⟩ := G.pair_eq k
  obtain rfl := G.numeral_inj g
  exact h

/-- At the bottom, each alias has a genuine edge from the offer to the
first remaining slot. It can be different from the tag in the alias. -/
theorem firstReturn (facts : Facts M) {T : Rows G} {n : ℕ} (c : f.Certified n T)
    {q token t : M.R} {issued : M.F} (r : T.Request q) (o : Origin f issued q token t) :
    ∃ i s b tag e col, t = Frame.name G s b tag e ∧
      program pr_column R (R.pair (f.p.stateAt s) b) = R.S col ∧
      G.edge (f.returns n) (G.col q i) (Frame.name G s b (program pr_skip R col) e) ∧
      ∃ y, G.edge f.residual (Frame.name G s b (program pr_skip R col) e) (G.numeral y) ∧
        M.pred lessIndex y (Frame.grade G n) := by
  obtain ⟨i,s,a,j,d,x,b,tag,e,eq,_,nam,h,col,k,H,p,v,w,l,u⟩ := o
  have actual := slot_of_column R facts v (program pr_skip R col)
  rw [←(firstLaw R facts col).2.2.2,w,l] at actual
  have hit : f.Hit (G.col q i) (Frame.name G s b (program pr_skip R col) e) :=
    ⟨s,a,j,b,_,d,e,x,eq,rfl,h,p,H,actual,u⟩
  have edge := f.hitEdge c (r.1.1 i) hit
  have dst : f.At s b (program pr_skip R col) (R.S p) H := actual
  have res := (f.residualAt dst e _).mpr rfl
  exact ⟨i,s,b,tag,e,col,nam,v,edge,_,res,f.strict facts (r.1.1 i) edge res⟩

omit [LinearOrder M.N] [Zero M.N] in
/-- The range signature is a presentation of distinct mothers. There is no
order premise for its keys in this local constructor. -/
def Presentation (T : Rows G) (q : M.R) := (∀ i, T.Offer (G.col q i)) ∧
  ∀ i j, M.pred lessIndex i j → Rows.mother G (G.col q i) ≠ Rows.mother G (G.col q j)

/-- Local data for one issuance. The bottom pool and its strict comparison
are supplied by the first table, not defined by the decomposition. -/
structure Slice (T : Rows G) (bottom : Pools G) (issued : M.F) (q token : M.R) where
  letters : Letters G
  lists : letters.Lists T q
  cases : ∀ a, letters.classes.has a → letters.Earlier a ∨
    letters.Preserves a (bottom.row q) ∧ ∀ t, letters.Used a t →
      Origin f issued q token t ∧ (bottom.row q).has t

structure Layout (n : ℕ) (T : Rows G) (bottom : Pools G) where
  sources : f.Certified n T
  issued : M.F
  tokens : M.F
  localData : ∀ q, Presentation T q → ∃ tok, G.edge tokens q tok ∧
    Nonempty (Slice f T bottom issued q tok)

variable {f} {n : ℕ} {T : Rows G} {bottom : Pools G}

theorem witness (w : HasW G) (h : Layout f n T bottom) (q : M.R) (r : T.Request q) :
    ∃ tok v, G.edge h.tokens q tok ∧ Stream G (bottom.row q).has (bottom.row q).lt v ∧
      ∀ i, Origin f h.issued q tok (G.col v i) := by
  obtain ⟨tok,sign,⟨s⟩⟩ := h.localData q ⟨r.1.1,r.2⟩
  let fresh (a : M.R) := ∀ t, s.letters.Used a t → Origin f h.issued q tok t
  obtain ⟨v,d,a,k,u⟩ := s.letters.extract w r s.lists (bottom.row q)
    (bottom.input.defined bottom.carrier q) fresh (by
      intro a ha
      exact (s.cases a ha).imp_right fun e =>
        ⟨fun t b => (e.2 t b).1,e.1,fun t b => (e.2 t b).2⟩)
  exact ⟨tok,v,sign,d,fun i => k _ (u i)⟩

theorem readback (w : HasW G) (h : Layout f n T bottom) : ∀ q, T.Request q → bottom.bad q := by
  intro q r
  obtain ⟨_,v,_,d,_⟩ := witness w h q r
  exact ⟨v,d⟩
end
end R5TRReadback
