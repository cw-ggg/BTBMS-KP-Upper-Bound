import R5TRFibresIssued
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRFibres
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) {X : Type} {Γ : Ctx M X}

/-- A query reads the stamp at the *physical* one-based parent number
inside the immutable log on this very record. -/
def Ref (p : M.R) (k : M.N) (b : M.R) := ∃ s L U A i,
  p = mother G s (R.M.atIndex U L) (data G L U A) ∧ Log f s L U A ∧
  i < L ∧ k = R.S (program pr_number R (R.M.atIndex U i)) ∧ G.col A i = b

theorem refLow {p b : X → M.R} {k : X → M.N} (z : Real Γ p) (l : Local.Num Γ k)
    (x : Real Γ b) : Simple Γ (fun u => Ref f (p u) (k u) (b u)) := by
  unfold Ref
  simp only [←R.less,←f.p.succ]
  refine exN ?_
  intro _ _ _ r _ s
  refine exN ?_
  intro _ _ _ u _ L
  refine exN ?_
  intro _ _ _ t _ U
  refine exR ?_
  intro _ _ _ y _ A
  refine exN ?_
  intro _ _ _ w _ i
  have g := y.trans w
  have j := t.trans g
  have h := u.trans j
  have a := r.trans h
  have s' := num (h.num s)
  have L' := num (j.num L)
  have U' := num (g.num U)
  have A' := real (w.real A)
  have d := dataLow G L' U' A'
  have k' := appLow (R:=R) (program_pr pr_number) (idxLow f U' (num i))
  exact ((z.comp a).eq (motherLow G s' (idxLow f U' L') d)).and
    ((logLow f s' L' U' A').and (((num i).lt L').and
      (((l.comp a).eq (k'.next G)).and ((G.col_def A' (num i)).eq (x.comp a)))))

theorem refUnique (facts : Facts M) {p b c : M.R} {k : M.N} (h : Ref f p k b)
    (v : Ref f p k c) : b = c := by
  obtain ⟨s,L,U,A,i,rfl,log,l,rfl,rfl⟩ := h
  obtain ⟨_,_,_,_,j,e,_,r,z,rfl⟩ := v
  obtain ⟨rfl,_,eq⟩ := motherInj e
  obtain ⟨rfl,rfl,rfl⟩ := dataInj eq
  have u := R.succ_injective z
  rcases lt_trichotomy i j with a|rfl|a
  · exact ((log.record facts).increasing facts _ _ a r.le).ne u |>.elim
  · rfl
  exact ((log.record facts).increasing facts _ _ a l.le).ne u.symm |>.elim

def Query (p : M.R) (k : M.N) (b : M.R) := (Ref f p k b ∧ (axis W).has b) ∨
  (¬∃ y, Ref f p k y ∧ (axis W).has y) ∧ b = free G (G.numeral G.zero)

theorem queryLow {p b : X → M.R} {k : X → M.N} (z : Real Γ p) (l : Local.Num Γ k)
    (x : Real Γ b) : Simple Γ (fun u => Query W f (p u) (k u) (b u)) := by
  refine ((refLow f z l x).and (x.unary (axisPaid W).low.has)).or
    ((Simple.neg (exR ?_)).and (x.eq (Real.const _)))
  exact fun _ r _ t => (refLow f (z.comp r) (l.comp r) (real t)).and ((axisPaid W).low.has t)

theorem querySingle (facts : Facts M) (p : M.R) (k : M.N) : ∃! b, Query W f p k b := by
  by_cases h : ∃ b, Ref f p k b ∧ (axis W).has b
  · obtain ⟨b,u⟩ := h
    exact ⟨b,.inl u,fun _ v => refUnique f facts (v.resolve_right (fun n => n.1 ⟨b,u⟩)).1 u.1⟩
  exact ⟨_,.inr ⟨h,rfl⟩,fun _ v => (v.resolve_left (fun b => h ⟨_,b⟩)).2⟩

def All (p x : M.R) := ∀ k, Query W f p k (G.col x k)

theorem allLow : Binary (M:=M) (All W f) := by
  intro _ _ _ _ p x
  exact allN fun _ r _ k => queryLow W f (real (r.real p)) (num k)
    (G.col_def (real (r.real x)) (num k))

theorem allSingle (facts : Facts M) (p : M.R) : ∃! x, All W f p x := by
  obtain ⟨x,v⟩ := G.of_bits (P:=fun i j => ∃ b, Query W f p i b ∧ M.lower j b)
    (fun i j => exR fun _ r _ b => (queryLow W f (Real.const _) (num (r.num i)) (real b)).and
      (Simple.mem (r.num j) b))
  have u : All W f p x := by
    intro i
    obtain ⟨b,q,h⟩ := querySingle W f facts p i
    have e : G.col x i = b := by
      refine M.real_ext fun j => (v i j).trans ⟨?_,fun z => ⟨b,q,z⟩⟩
      rintro ⟨t,w,z⟩; exact h t w ▸ z
    rwa [e]
  refine ⟨x,u,fun y t => ?_⟩
  by_contra h
  obtain ⟨i,_,k⟩ := Words.first G h
  exact k ((querySingle W f facts p i).unique (t i) (u i))

def frozen (facts : Facts M) : Frozen G where
  names := axis W
  paid := axisPaid W
  lookup := (binary_family G (allLow W f)).choose
  single := by
    intro p
    simp only [(binary_family G (allLow W f)).choose_spec]
    exact allSingle W f facts p
  support := by
    intro p x e i
    rcases ((binary_family G (allLow W f)).choose_spec _ _).mp e i with h|⟨_,h⟩
    · exact h.2
    rw [h]; exact .inl ⟨_,rfl,rfl⟩

theorem queried (facts : Facts M) (p α : M.R) (k : M.N) :
    G.col ((frozen W f facts).data p) k = stamp G α ↔ Ref f p k (stamp G α) := by
  have q := ((binary_family G (allLow W f)).choose_spec p _).mp
    ((frozen W f facts).single p).choose_spec.1 k
  refine ⟨fun e => ?_,fun h => (querySingle W f facts p k).unique q (.inl ⟨h,stamped W α⟩)⟩
  change Query W f p k (G.col ((frozen W f facts).data p) k) at q
  rw [e] at q
  rcases q with t|⟨_,t⟩
  · exact t.1
  exact (G.ar.succ_ne _ (G.numeral_inj (G.pair_eq t).1)).elim

/-- An actual head reading a stamp is equivalent to the registration
label of that very slot, including the request real and its token. -/
theorem label (facts : Facts M) {s L U j k H : M.N} {A α : M.R}
    (log : Log f s L U A) (v : f.At s (R.M.atIndex U L) j k H) :
    G.col ((frozen W f facts).data (mother G s (R.M.atIndex U L) (data G L U A))) k =
      stamp G α ↔ Label f s L U A j α := by
  rw [queried]
  constructor
  · rintro ⟨_,_,_,_,i,e,_,l,rfl,t⟩
    obtain ⟨rfl,_,eq⟩ := motherInj e
    obtain ⟨rfl,rfl,rfl⟩ := dataInj eq
    exact ⟨i,H,l,t,v⟩
  rintro ⟨i,J,l,t,h⟩
  have e := congrArg R.left (R.succ_injective (Eq.trans (Eq.symm v) h))
  rw [R.left_pair,R.left_pair] at e
  exact ⟨_,_,_,_,i,rfl,log,l,e,t⟩

end
end R5TRFibres
