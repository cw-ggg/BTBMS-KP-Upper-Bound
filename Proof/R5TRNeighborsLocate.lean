import R5TRNeighborsPull
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRNeighbors
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

variable {f} {A tag : M.R} {L U : M.N}
open OmegaY.PTO.Gap.SetTree (Term)
variable (f)

def Inherit (p x : M.R) := ∀ h z, Ref f (G.col x G.zero) h z → Ref f p h z

theorem inheritLow : Binary (M:=M) (Inherit f) := by
  intro _ _ _ _ p x
  refine allN ?_
  intro _ _ _ r _ h
  refine allR ?_
  intro _ _ _ t _ z
  have l := r.trans t
  exact (refLow f (G.col_def (real (l.real x)) (Local.Num.const _)) (num (t.num h)) (real z)).imp
    (refLow f (real (l.real p)) (num (t.num h)) (real z))

/-- The old representative stores an offer and a root rank. Its price
witness has the same time and physical root, with inherited names. -/
def Located (q u x : M.R) := ∃ z s a j d k H i e,
    G.col q z = G.pair (Rows.key G (G.col q z)) (name G s a j d) ∧
    f.At s a j k H ∧ i < count R a H ∧ u = G.pair (G.col q z) (G.numeral i) ∧
    G.col x G.zero = mother G s (addrAt R a j H i) e ∧ Inherit f (mother G s a d) x

theorem locatedLow (q : M.R) : Binary (M:=M) (Located f q) := by
  intro _ _ _ _ u x
  refine exN ?_
  intro _ _ _ p _ z
  refine exN ?_
  intro _ _ _ v _ b
  refine exN ?_
  intro _ _ _ w _ c
  refine exN ?_
  intro _ _ _ g _ l
  refine exR ?_
  intro _ _ _ r _ d
  refine exN ?_
  intro _ _ _ h _ k
  refine exN ?_
  intro _ _ _ m _ H
  refine exN ?_
  intro _ _ _ t _ i
  refine exR ?_
  intro _ _ _ y _ e
  have ir := t.trans y
  have kr := m.trans ir
  have dr := h.trans kr
  have jr := r.trans dr
  have ar := g.trans jr
  have sr := w.trans ar
  have zr := v.trans sr
  have a' := p.trans zr
  have s := num (sr.num b)
  have a := num (ar.num c)
  have j := num (jr.num l)
  have d' := real (dr.real d)
  have offer' := G.col_def (Real.const q) (num (zr.num z))
  have src := f.atLow s a j (num (kr.num k)) (num (ir.num H))
  have o := ((appLow (R:=R) (program_pr pr_number) a).next G).pair G (num (ir.num H))
  have n := num (y.num i)
  have lim := n.lt (appLow (R:=R) (program_pr pr_total) o)
  have start := appLow (R:=R) (program_pr pr_place) (o.pair G n)
  have child' := (appLow (R:=R) (program_pr pr_heightPath) (a.pair G j)).pair G start
  have eq := (G.col_def (real (a'.real x)) (Local.Num.const G.zero)).eq (motherLow G s child' (real e))
  simp only [R.less] at lim
  simp only [Ground.pack,Ground.succ,f.p.pack,f.p.succ] at lim eq
  exact (offer'.eq ((G.col_def offer' (Local.Num.const _)).pair G (nameLow s a j d'))).and
    (src.and (lim.and (((real (a'.real u)).eq (offer'.pair G (n.numeral G))).and
      (eq.and ((motherLow G s a d').binary (real (a'.real x)) (inheritLow f))))))

variable {f}
theorem inherited {E : M.N} {B : M.R} (log : Log f s L U A) (l : i < L)
    (p : Prefix R G i U E A B) (g : G.col B i = G.col A i)
    (ex : G.col x G.zero = mother G s b (data G (R.M.S i) E B)) :
    Inherit f (mother G s (R.M.atIndex U L) (data G L U A)) x := by
  rintro h z ⟨_,_,_,_,r,u,_,t,c,v⟩
  obtain ⟨rfl,_,eq⟩ := motherInj (ex.symm.trans u)
  obtain ⟨rfl,rfl,rfl⟩ := dataInj eq
  have le := R.M.lt_next_iff.mp t
  refine ⟨s,L,U,A,r,rfl,log,le.trans_lt l,by rw [←p.1 _ le]; exact c,?_⟩
  rcases le.eq_or_lt with rfl|lt
  · exact g.symm.trans v
  exact (p.2 _ lt).symm.trans v
end
end R5TRNeighbors
