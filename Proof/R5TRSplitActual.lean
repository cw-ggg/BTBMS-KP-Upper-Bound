import R5TRSplitClasses
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRSplit
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window limit)
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (D : Frozen G) (W : Window G) (F : M.F) (q tok : M.R)

/-- Old candidates retain the complete offer and the index of the actual
block. Fresh realizations must be aliases of this very physical child. -/
def Target (s a b : M.N) (o t : M.R) :=
  (¬Link R (f.p.stateAt s) b a ∧ t = o) ∨
  Link R (f.p.stateAt s) b a ∧ Origin f (issued W F f) q tok t ∧
    ∃ i e, t = name G s b i e

theorem targetLow {s a b : X → M.N} {o t : X → M.R}
    (h : Local.Num Γ s) (u : Local.Num Γ a) (l : Local.Num Γ b) (g : Real Γ o) (r : Real Γ t) :
    Simple Γ (fun i => Target f W F q tok (s i) (a i) (b i) (o i) (t i)) := by
  have d := linkLow f h l u
  refine (d.neg.and (r.eq g)).or (d.and ((originLow f _ (Real.const _) (Real.const _) r).and (exN ?_)))
  intro _ _ _ k _ i
  exact exR fun _ w _ e => (r.comp (k.trans w)).eq (nameLow (h.comp (k.trans w))
    (l.comp (k.trans w)) (num (w.num i)) (real e))

def Site (y t : M.R) := ∃ z s a j d k H i,
    G.col q z = G.pair (Rows.key G (G.col q z)) (name G s a j d) ∧
    f.At s a j k H ∧ i < total R (owner R a) H ∧
    Key D R (mother G s a d) a H (root R a H i) (root R a H (R.S i)) y ∧
    Target f W F q tok s a (addrAt R a j H i) (G.pair (G.col q z) (G.numeral i)) t

theorem siteLow : Binary (M:=M) (Site f D W F q tok) := by
  intro _ _ _ _ y t
  refine exN ?_
  intro _ _ _ p _ z
  refine exN ?_
  intro _ _ _ u _ b
  refine exN ?_
  intro _ _ _ w _ c
  refine exN ?_
  intro _ _ _ g _ e
  refine exR ?_
  intro _ _ _ r _ d
  refine exN ?_
  intro _ _ _ h _ k
  refine exN ?_
  intro _ _ _ l _ H
  refine exN ?_
  intro _ _ _ v _ i
  have kr := l.trans v
  have dr := h.trans kr
  have jr := r.trans dr
  have ar := g.trans jr
  have sr := w.trans ar
  have zr := u.trans sr
  have m := p.trans zr
  have s := num (sr.num b)
  have a := num (ar.num c)
  have j := num (jr.num e)
  have d' := real (dr.real d)
  have offer' := G.col_def (Real.const q) (num (zr.num z))
  have src := f.atLow s a j (num (kr.num k)) (num (v.num H))
  have o := ((appLow (R:=R) (program_pr pr_number) a).next G).pair G (num (v.num H))
  have n := num i
  have lim := n.lt (appLow (R:=R) (program_pr pr_total) o)
  have start := appLow (R:=R) (program_pr pr_place) (o.pair G n)
  have end' := appLow (R:=R) (program_pr pr_place) (o.pair G (n.next G))
  have child' := (appLow (R:=R) (program_pr pr_heightPath) (a.pair G j)).pair G start
  have letter := keyLow D f (((s.pair G a).numeral G).pair G d') a (num (v.num H)) start end' (real (m.real y))
  have paid := targetLow f W F q tok s a child' (offer'.pair G (n.numeral G)) (real (m.real t))
  simp only [R.less] at lim
  simp only [Ground.pack,Ground.succ,f.p.pack,f.p.succ] at lim letter paid
  simp only [mother,Ground.pack,f.p.pack]
  exact (offer'.eq ((G.col_def offer' (Local.Num.const _)).pair G (nameLow s a j d'))).and
    (src.and (lim.and (letter.and paid)))

def actual := (binary_family G (siteLow f D W F q tok)).choose

def children (w : HasW G) := letters G (colors D) (actual f D W F q tok) (colorsPaid D) w

variable {f D W F q tok} {n : ℕ} {x y t v : M.R}

theorem site : G.edge (actual f D W F q tok) y t ↔ Site f D W F q tok y t :=
  (binary_family G (siteLow f D W F q tok)).choose_spec _ _

theorem hasColors (facts : Facts M) (u : Site f D W F q tok y t) :
    ∀ i, (colors D).has (G.col y i) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,key,_⟩ := u
  exact fun i => (changeAt D f facts _).mem _ _ (D.letterMem ..) (key i)

theorem represents (facts : Facts M) (w : HasW G) :
    (children f D W F q tok w).Rep y x t ↔ price G y = x ∧ Site f D W F q tok y t := by
  unfold children
  rw [rep,site]
  exact ⟨And.right,fun h => ⟨hasColors facts h.2,h⟩⟩
end
end R5TRSplit
