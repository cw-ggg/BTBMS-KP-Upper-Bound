import R5TRBooksHistory
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRBooks
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode R5TRFibres
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (facts : Facts M) {X : Type} {Γ : Ctx M X}

def domain := (unary_family G.low (P:=fun x => Static f x ∧
    M.upper (G.col x G.zero) (written G (axisPaid W) F))
  (fun t => (staticLow f (real t)).and ((G.col_def (real t) (Local.Num.const _)).elem
    (Term.const _)))).choose

theorem domainAt (x : M.R) : M.upper x (domain W F f) ↔
    Static f x ∧ Written G (axis W) F (G.col x G.zero) := by
  rw [←written_iff G (axisPaid W) F]
  exact (unary_family G.low (P:=fun x => Static f x ∧
    M.upper (G.col x G.zero) (written G (axisPaid W) F))
    (fun t => (staticLow f (real t)).and ((G.col_def (real t) (Local.Num.const _)).elem
      (Term.const _)))).choose_spec _

theorem sourceLow {x : X → M.R} {c : X → M.N} (a : Real Γ x) (b : Local.Num Γ c) :
    Simple Γ (fun w => R5TRPropagate.Source f (x w) (c w)) := by
  unfold R5TRPropagate.Source
  rw [←f.p.pack,←f.p.succ]
  refine exN ?_
  intro _ _ _ q _ i
  refine exN ?_
  intro _ _ _ r _ j
  refine exR ?_
  intro _ _ _ k _ d
  have l := r.trans k
  have v := q.trans l
  have s := num (l.num i)
  have u := num (k.num j)
  exact ((a.comp v).eq (nameLow s u (appLow (R:=R) (program_pr pr_zeros) (b.comp v))
    (real d))).and ((appLow (R:=R) (program_pr pr_column) ((f.stateLow s).pair G u)).eq
    ((b.comp v).next G))

open scoped Classical in
def col (x : M.R) := if h : Static f x then h.choose else G.zero

theorem source {x : M.R} (h : Static f x) : R5TRPropagate.Source f x (col f x) := by
  rw [col,dif_pos h]; exact h.choose_spec

theorem colLow {x : X → M.R} (a : Real Γ x) : Local.Num Γ (fun w => col f (x w)) := by
  constructor
  intro _ Δ π r jx t
  refine ((sourceLow f (a.comp r) (num t)).or ((staticLow f (a.comp r)).neg.and
    ((Local.Num.const G.zero).eq (num t)))).congr ?_
  intro w
  constructor
  · rintro (h|⟨h,e⟩)
    · obtain ⟨s,i,d,u,v⟩ := source f ⟨_,h⟩
      obtain ⟨_,_,_,e,b⟩ := h
      obtain ⟨rfl,rfl,_⟩ := nameInj (u.symm.trans e)
      exact R.succ_injective (v.symm.trans b)
    dsimp only [Function.comp] at h; rwa [col,dif_neg h]
  intro e
  rw [←e]
  by_cases h : Static f (x (π w))
  · exact .inl (source f h)
  exact .inr ⟨h,by rw [col,dif_neg h]⟩

def Fin (s : M.R) (k : M.N) := s = event G k false ∨ s = event G k true

omit [LinearOrder M.N] [Zero M.N] in
theorem finLow {s : X → M.R} {k : X → M.N} (a : Real Γ s) (b : Local.Num Γ k) :
    Simple Γ (fun w => Fin (G:=G) (s w) (k w)) := by
  have v (r) := (Real.const (G.numeral G.zero)).pair G
    ((b.numeral G).pair G (Real.const (side G r)))
  exact (a.eq (v false)).or (a.eq (v true))

open scoped Classical in
def pos (s x : M.R) := if h : ∃ k, Fin (G:=G) s k then
  index R (col f x) (R.S h.choose) else limit R (col f x)

theorem finitePos (k : M.N) (r : Bool) (x : M.R) : pos f (event G k r) x =
    index R (col f x) (R.S k) := by
  have h : ∃ n, Fin (G:=G) (event G k r) n := ⟨k,by cases r; exact .inl rfl; exact .inr rfl⟩
  have e : k = h.choose := by
    rcases h.choose_spec with t|t <;> exact G.numeral_inj (G.pair_eq (G.pair_eq t).2).1
  rw [pos,dif_pos h,← e]

theorem lastPos (x : M.R) : pos f (last G) x = limit R (col f x) := by
  rw [pos,dif_neg]
  rintro ⟨_,h|h⟩ <;> exact G.ar.succ_ne _ (G.numeral_inj (G.pair_eq h).1)

include f in
theorem indexLow {c k : X → M.N} (a : Local.Num Γ c) (b : Local.Num Γ k) :
    Local.Num Γ (fun w => index R (c w) (R.S (k w))) := by
  have z := appLow (R:=R) (program_pr pr_zeros) a
  constructor
  intro _ Δ π r jx t
  have j := (b.next G).comp r
  have e := z.comp r
  refine (((j.lt e).and (j.eq (num t))).or ((j.lt e).neg.and (e.eq (num t)))).congr ?_
  intro w
  unfold index
  simp only [R.less,Function.comp_apply,Ground.succ,f.p.succ]
  by_cases h : R.S (k (π w)) < limit R (c (π w))
  · simp only [h,min_eq_left h.le,true_and,not_true_eq_false,false_and,or_false]
  simp only [h,min_eq_right (le_of_not_gt h),false_and,not_false_eq_true,true_and,false_or]

theorem posLow {s x : X → M.R} (a : Real Γ s) (b : Real Γ x) :
    Local.Num Γ (fun w => pos f (s w) (x w)) := by
  constructor
  intro _ Δ π r jx t
  have h := (colLow f b).comp r
  have d : Simple Δ (fun u => (∃ i, Fin (G:=G) (s (π u)) i ∧ index R (col f (x (π u))) (R.S i) = jx u) ∨
      (¬ ∃ i, Fin (G:=G) (s (π u)) i) ∧ limit R (col f (x (π u))) = jx u) := by
    refine Simple.or (exN ?_) ((Simple.neg (exN ?_)).and ((appLow (R:=R) (program_pr pr_zeros) h).eq (num t)))
    · exact fun _ k _ i => (finLow (a.comp (r.trans k)) (num i)).and
        ((indexLow f (h.comp k) (num i)).eq (num (k.num t)))
    · exact fun _ k _ i => finLow (a.comp (r.trans k)) (num i)
  refine d.congr ?_
  intro w
  constructor
  · rintro (⟨i,e|e,t⟩|⟨h',e⟩)
    · rwa [e,finitePos]
    · rwa [e,finitePos]
    rwa [pos,dif_neg h']
  rw [pos]; split
  · next e => exact fun z => .inl ⟨_,e.choose_spec,z⟩
  next e => exact fun z => .inr ⟨e,z⟩

end
end R5TRBooks
