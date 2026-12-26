import R5TRTerminalInitial

/-! Closed blocks and unrestricted child readback at an exhausted root. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TRTerminal
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment
open R5WCode Encodable Denumerable
open TBMS.Native (Entry Column)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section

open Words
variable {M : Model} {G : Ground M}


def good (G : Ground M) (B : Axis M) : Axis M := ⟨GoodAt G B,B.lt⟩

theorem goodWF (w : HasW G) {B : Axis M} (d : B.Defined) :
    InternalWF M (good G B).has (good G B).lt := by
  have vis : (good G B).Defined := by
    refine ⟨?_,d.lt⟩
    intro X Γ x a
    exact (d.has a).and (Simple.neg (exR fun _ r _ b => (streamLow G B d b).and
      ((G.col_def (real b) (Local.Num.const _)).eq (real (r.real a)))))
  apply wf_of_good w vis
  rintro ⟨u,h⟩
  exact (h.1 G.zero).2 ⟨u,⟨fun j => (h.1 j).1,h.2⟩,rfl⟩

/-- One or more occurrence records may spell the same letter. Only strict
comparisons of distinct letters have to lift. -/
structure Read (G : Ground M) (A B : Axis M) where
  graph : M.F
  total : ∀ x, A.has x → ∃ u, B.has u ∧ G.edge graph x u
  strict : ∀ x y u v, A.has x → A.has y → A.lt x y → B.has u → B.has v →
    G.edge graph x u → G.edge graph y v → B.lt u v

theorem Read.wf {A B : Axis M} (u : Read G A B) (a : A.Defined)
    (b : InternalWF M B.has B.lt) : InternalWF M A.has A.lt := by
  rintro F ⟨x,h,f⟩
  obtain ⟨Y,e⟩ := unary_family G.low (P:=fun v => ∃ y, A.has y ∧ M.upper y F ∧ G.edge u.graph y v)
    (fun t => exR fun _ r _ c => (a.has c).and ((Simple.elem c (Term.const _)).and
      (G.edge_def (Term.const _) c (r.real t))))
  obtain ⟨v,s,g⟩ := u.total _ h
  obtain ⟨z,m,n,l⟩ := b Y ⟨_,s,(e _).mpr ⟨_,h,f,g⟩⟩
  obtain ⟨y,k,p,q⟩ := (e _).mp n
  refine ⟨y,k,p,fun j d t r => ?_⟩
  obtain ⟨i,w,c⟩ := u.total _ d
  exact l i w (u.strict _ _ _ _ d k t w m c q) ((e _).mpr ⟨_,d,r,c⟩)

/-- Each child class reads into the new full bottom pool or a single old
good part. The paid class index may include the head type and the earlier name. -/
structure Children (G : Ground M) (B : Axis M) where
  letters : Axis M
  defined : letters.Defined
  linear : Linear M letters.has letters.lt
  groups : Axis M
  paid : Paid groups
  parts : M.F
  cover : ∀ x, letters.has x → ∃ b, groups.has b ∧ G.edge parts b x
  priority : ∀ b c x y, groups.has b → groups.has c → letters.has x → letters.has y →
    G.edge parts b x → G.edge parts c y → letters.lt x y → groups.lt b c ∨ b = c
  source : ∀ b, groups.has b → let S := filter letters (G.edge parts b)
    Nonempty (Read G S B) ∨ ∃ D : Axis M, D.Defined ∧ Nonempty (Read G S (good G D))

namespace Children
variable {B : Axis M} (C : Children G B)

theorem paidLetters (w : HasW G) (d : B.Defined) (h : ¬Bad G B) : Paid C.letters := by
  refine ⟨C.defined,C.linear,?_⟩
  rintro F ⟨x,k,t⟩
  obtain ⟨Y,e⟩ := unary_family G.low (P:=fun b => ∃ y, C.letters.has y ∧ M.upper y F ∧ G.edge C.parts b y)
    (fun q => exR fun _ r _ v => (C.defined.has v).and ((Simple.elem v (Term.const _)).and
      (G.edge_def (Term.const _) (r.real q) v)))
  obtain ⟨b,r,s⟩ := C.cover _ k
  obtain ⟨c,u,v,l⟩ := C.paid.wf Y ⟨b,r,(e _).mpr ⟨_,k,t,s⟩⟩
  obtain ⟨y,m,n,o⟩ := (e _).mp v
  let S := filter C.letters (G.edge C.parts c)
  have vis : S.Defined := ⟨fun a => (C.defined.has a).and (G.edge_def (Term.const _)
    (Term.const _) a),C.defined.lt⟩
  have wf : InternalWF M S.has S.lt := by
    have src := C.source c u
    dsimp only at src
    rcases src with read|⟨_,low,read⟩
    · exact (Classical.choice read).wf vis (wf_of_good w d h)
    exact (Classical.choice read).wf vis (goodWF w low)
  obtain ⟨z,⟨r',g⟩,a,j⟩ := wf F ⟨y,⟨m,o⟩,n⟩
  refine ⟨z,r',a,fun x' hx lt fx => ?_⟩
  obtain ⟨i,o',b'⟩ := C.cover _ hx
  rcases C.priority _ _ _ _ o' u hx r' b' g lt with lt'|rfl
  · exact l _ o' lt' ((e _).mpr ⟨_,hx,fx,b'⟩)
  exact j _ ⟨hx,b'⟩ lt fx

end Children

/-- These are local word comparisons including the boundary after a complete
sibling block. At the last cut there is no residual root row to encode. -/
structure Body (G : Ground M) (A B : Axis M) where
  children : Children G B
  blocks : Read G A (words G children.letters)

theorem Body.bad {A B : Axis M} (r : Body G A B) (w : HasW G) (a : A.Defined)
    (d : B.Defined) (h : Bad G A) : Bad G B := by
  by_contra goodB
  have t := wordsPaid G _ (r.children.paidLetters w d goodB)
  obtain ⟨q,m⟩ := h
  exact (r.blocks.wf a t.wf).no_stream G q m

/-- Restrict the reconstruction to the mothers that actually appear in q. -/
def selected (G : Ground M) (A : Axis M) (q : M.R) := filter A (fun x => ∃ i, G.col q i = x)

theorem readback {A B : Axis M} {q} (w : HasW G) (a : A.Defined) (d : B.Defined)
    (s : Stream G A.has A.lt q) (r : Body G (selected G A q) B) : Bad G B := by
  refine r.bad w ⟨?_,a.lt⟩ d ⟨q,fun i => ⟨s.1 i,i,rfl⟩,s.2⟩
  exact fun t => (a.has t).and (exN fun _ p _ u =>
    (G.col_def (Real.const q) (num u)).eq (real (p.real t)))

variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R)

/-- Occurrences in different forests are kept separate. Compare by the native
comparison reader, never by the time number. -/
def forests : Axis M where
  has x := ∃ i, x = G.numeral i
  lt x y := ∃ i j, x = G.numeral i ∧ y = G.numeral j ∧
    program pr_cmpPair R (R.pair (f.p.stateAt i) (f.p.stateAt j)) =
      OmegaY.PTO.Sentence.num R.toRaw (encode Ordering.lt)

theorem forestLow : (forests f).Defined := by
  refine ⟨fun a => exN fun _ p _ u => (real (p.real a)).eq ((num u).numeral G),?_⟩
  intro _ _ _ _ a b
  refine exN ?_
  intro _ _ _ r _ v
  refine exN ?_
  intro _ _ _ k _ u
  have I := num (k.num v)
  have p := r.trans k
  refine ((real (p.real a)).eq (I.numeral G)).and (((real (p.real b)).eq
    ((num u).numeral G)).and ?_)
  rw [←f.p.pack]
  exact (Frame.appLow (R:=R) (program_pr pr_cmpPair)
    ((f.stateLow I).pair G (f.stateLow (num u)))).eq (Local.Num.const _)

theorem pathBad : Bad G (forests f) := by
  obtain ⟨u,e⟩ := G.of_bits (P:=fun i j => M.lower j (G.numeral i))
    (fun i j => (num j).mem ((num i).numeral G))
  have t (i) : G.col u i = G.numeral i := M.real_ext (e i)
  exact ⟨u,fun i => ⟨_,t i⟩,fun i => ⟨_,_,t _,t _,f.p.down i⟩⟩

/-- Two instances of the local reconstruction, first on outer siblings and
then on the proper children of the selected closed roots. -/
structure Start (B : Axis M) where
  closed : Axis M
  lower : closed.Defined
  tie : Axis M
  paid : Paid tie
  support : ∀ x, closed.has x → tie.has x
  outer : Body G (forests f) closed
  inner : ∀ q, Chosen G tie closed q → Body G (selected G closed q) B

theorem startBad (w : HasW G) {B : Axis M} (d : B.Defined) (r : Start f B) : Bad G B := by
  have h := r.outer.bad w (forestLow f) r.lower (pathBad f)
  obtain ⟨q,t,_⟩ := chooseBad G _ _ r.paid r.lower r.support h
  exact readback w r.lower d t.1 (r.inner q t)

end
end R5TRTerminal
