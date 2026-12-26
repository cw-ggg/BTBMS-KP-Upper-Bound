import R5TRReadbackRange

/-! A named lower graph for querying range membership. The original q and
its repetition token are both kept in the graph index. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5TRReadback
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment
open OmegaY.PTO.Gap.SetTree (Term)
open scoped R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)
  {X : Type} {Γ : Ctx M X} {s b a : X → M.N}

theorem linkLow (ss : Local.Num Γ s) (bb : Local.Num Γ b) (aa : Local.Num Γ a) :
    Simple Γ (fun z => Link R (f.p.stateAt (s z)) (b z) (a z)) := by
  unfold Link
  rw [←f.p.pack,←f.p.succ]
  refine exN ?_
  intro _ _ _ i _ w
  refine exN ?_
  intro _ _ _ j _ t
  refine exN ?_
  intro _ _ _ l _ u
  refine exN ?_
  intro _ _ _ v _ y
  have r := l.trans v
  have d := j.trans r
  have p := i.trans d
  have col := num (d.num w)
  have k := num (r.num t)
  have h := num (v.num u)
  have read := Frame.appLow (R:=R) (program_pr pr_column) ((f.stateLow (ss.comp p)).pair G (bb.comp p))
  have first := Frame.appLow (R:=R) (program_pr pr_first) (Frame.appLow (R:=R) (program_pr pr_cut) col)
  have parent := Frame.appLow (R:=R) (program_pr pr_resolve) ((bb.comp p).pair G (num y))
  exact (read.eq (col.next G)).and ((first.eq ((k.pair G h).next G)).and
    ((k.eq ((num y).next G)).and (parent.eq ((aa.comp p).next G))))

variable (issued : M.F)

theorem originLow {q token t : X → M.R} (p : Real Γ q) (r : Real Γ token) (z : Real Γ t) :
    Simple Γ (fun w => Origin f issued (q w) (token w) (t w)) := by
  refine exN ?_
  intro _ _ _ l _ ki
  refine exN ?_
  intro _ _ _ u _ ks
  refine exN ?_
  intro _ _ _ v _ ka
  refine exN ?_
  intro _ _ _ w _ kj
  refine exR ?_
  intro _ _ _ m' _ kd
  refine exR ?_
  intro _ _ _ h _ kx
  refine exN ?_
  intro _ _ _ n _ kb
  refine exN ?_
  intro _ _ _ o _ kt
  refine exR ?_
  intro _ _ _ j _ ke
  have br := o.trans j
  have xr := n.trans br
  have dr := h.trans xr
  have jr := m'.trans dr
  have ar := w.trans jr
  have sr := v.trans ar
  have ir := u.trans sr
  have all := l.trans ir
  have ss := num (sr.num ks)
  have aa := num (ar.num ka)
  have jj := num (jr.num kj)
  have bb := num (br.num kb)
  have dd := real (dr.real kd)
  have mother := ((ss.pair G aa).numeral G).pair G dd
  have head := (G.col_def (p.comp all) (num (ir.num ki))).eq
    ((real (xr.real kx)).pair G (Frame.nameLow (G:=G) ss aa jj dd))
  have side := (((p.pair G r).comp all).pair G mother).edge G (z.comp all) (Term.const issued)
  exact head.and (side.and (((z.comp all).eq (Frame.nameLow (G:=G) ss bb (num (j.num kt)) (real ke))).and
    ((f.inLow aa jj bb).and (linkLow f ss bb aa))))

def RangeGraph (sign t : M.R) := ∃ q tok, G.pair q tok = sign ∧ Origin f issued q tok t

theorem rangeLow : Binary (M:=M) (RangeGraph f issued) := by
  intro X Γ sign t a b
  refine exR ?_
  intro _ _ _ l _ c
  refine exR ?_
  intro _ _ _ h _ d
  exact (G.pair_def (h.real c) d ((l.trans h).real a)).and
    (originLow f issued (real (h.real c)) (real d) (real ((l.trans h).real b)))

def ranges := (binary_family G (rangeLow f issued)).choose

theorem ranges_iff (q tok t : M.R) : G.edge (ranges f issued) (G.pair q tok) t ↔
    Origin f issued q tok t := by
  rw [ranges,(binary_family G (rangeLow f issued)).choose_spec]
  constructor
  · rintro ⟨p,u,e,h⟩
    obtain ⟨rfl,rfl⟩ := G.pair_eq e
    exact h
  exact fun h => ⟨_,_,rfl,h⟩

variable {f}

/-- A single descent whose every term can be checked in the named range
family. No quantification over families occurs in the range test. -/
theorem checked {T : Rows G} {n : ℕ} {bottom : Pools G} (w : HasW G)
    (h : Layout f n T bottom) (q : M.R) (r : T.Request q) :
    ∃ tok v, G.edge h.tokens q tok ∧ Stream G (bottom.row q).has (bottom.row q).lt v ∧
      ∀ i, G.edge (ranges f h.issued) (G.pair q tok) (G.col v i) := by
  obtain ⟨tok,v,e,b,s⟩ := witness w h q r
  exact ⟨tok,v,e,b,fun i => (ranges_iff f h.issued _ _ _).mpr (s i)⟩
end
end R5TRReadback
