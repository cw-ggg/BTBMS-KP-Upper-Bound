import R5TRLater
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRSibling
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRAssembly.Request (allSlots)
open R5WCode Encodable Denumerable
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {facts : Facts M} {a : Start f facts} {r : Span a} {q tok d e : M.R} {s b u j : M.N}
  {X : Type} {Γ : Ctx M X} {x y z p α β : M.R} {k l i : M.N}
open R5TRLastWord

/-- The physical part of an immutable log. Issue is checked separately. -/
def Chain (f : Frame path R) (s L D : M.N) :=
  Closed f s (R.M.atIndex D 0) ∧ ∀ i, i < L →
    Step f s (R.M.atIndex D i) (R.M.atIndex D (R.M.S i))

variable {L D E : M.N} {A B : M.R}

theorem chain (h : Log f s L D A) : Chain f s L D := ⟨h.1,fun i hi => (h.2 i hi).1⟩

def Chain.record (h : Chain f s L D) (facts : Facts M) : Record f.p where
  time := s
  log := D
  last := L
  root := by obtain ⟨c,v,_⟩ := h.1; exact ⟨c,v⟩
  chain := fun i hi => (step_iff f facts _ _ _).mp (h.2 i hi)

theorem Chain.extend (h : Chain f s L D) (pre : Prefix R G L E D B A)
    (st : Step f s (R.M.atIndex D L) (R.M.atIndex E (R.M.S L))) : Chain f s (R.M.S L) E := by
  refine ⟨by rw [←pre.1 _ (R.M.zero _)]; exact h.1,fun i hi => ?_⟩
  rcases R.M.cleave hi with lt|rfl
  · rw [←pre.1 i lt.le,←pre.1 _ ((R.M.next _ _).mpr lt)]; exact h.2 i lt
  rw [←pre.1 _ le_rfl]; exact st

variable (W : Window G) (f : Frame path R)
theorem chainLow {s L D : X → M.N} (t : Local.Num Γ s) (n : Local.Num Γ L) (d : Local.Num Γ D) :
    Simple Γ (fun w => Chain f (s w) (L w) (D w)) := by
  unfold Chain
  simp only [←R.less,←R.s,←f.p.succ]
  refine (closedLow f t (idxLow f d (Local.Num.const 0))).and (allN ?_)
  intro _ _ _ m _ i
  exact ((num i).lt (n.comp m)).imp (stepLow f (t.comp m) (idxLow f (d.comp m) (num i))
    (idxLow f (d.comp m) ((num i).next G)))

def AtName (p : M.R) (k : M.N) (b : M.R) := ∃ s L U A i,
  p = mother G s (R.M.atIndex U L) (data G L U A) ∧ Chain f s L U ∧
  i < L ∧ k = R.S (program pr_number R (R.M.atIndex U i)) ∧ G.col A i = b

theorem atLow {p b : X → M.R} {k : X → M.N} (z : Real Γ p) (l : Local.Num Γ k)
    (x : Real Γ b) : Simple Γ (fun u => AtName f (p u) (k u) (b u)) := by
  unfold AtName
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
    ((chainLow f s' L' U').and (((num i).lt L').and
      (((l.comp a).eq (k'.next G)).and ((G.col_def A' (num i)).eq (x.comp a)))))

theorem oneName (facts : Facts M) {p b c : M.R} {k : M.N} (h : AtName f p k b)
    (v : AtName f p k c) : b = c := by
  obtain ⟨s,L,U,A,i,rfl,log,l,rfl,rfl⟩ := h
  obtain ⟨_,_,_,_,j,e,_,r,z,rfl⟩ := v
  obtain ⟨rfl,_,eq⟩ := motherInj e
  obtain ⟨rfl,rfl,rfl⟩ := dataInj eq
  have u := R.succ_injective z
  rcases lt_trichotomy i j with a|rfl|a
  · exact ((log.record facts).increasing facts _ _ a r.le).ne u |>.elim
  · rfl
  exact ((log.record facts).increasing facts _ _ a l.le).ne u.symm |>.elim


def Look (p : M.R) (k : M.N) (b : M.R) := (AtName f p k b ∧ (axis W).has b) ∨
  (¬∃ y, AtName f p k y ∧ (axis W).has y) ∧ b = free G (G.numeral G.zero)

theorem lookLow {p b : X → M.R} {k : X → M.N} (z : Real Γ p) (l : Local.Num Γ k)
    (x : Real Γ b) : Simple Γ (fun u => Look W f (p u) (k u) (b u)) := by
  refine ((atLow f z l x).and (x.unary (axisPaid W).low.has)).or
    ((Simple.neg (exR ?_)).and (x.eq (Real.const _)))
  exact fun _ r _ t => (atLow f (z.comp r) (l.comp r) (real t)).and ((axisPaid W).low.has t)

theorem lookOne (facts : Facts M) (p : M.R) (k : M.N) : ∃! b, Look W f p k b := by
  by_cases h : ∃ b, AtName f p k b ∧ (axis W).has b
  · obtain ⟨b,u⟩ := h
    exact ⟨b,.inl u,fun _ v => oneName f facts (v.resolve_right (fun n => n.1 ⟨b,u⟩)).1 u.1⟩
  exact ⟨_,.inr ⟨h,rfl⟩,fun _ v => (v.resolve_left (fun b => h ⟨_,b⟩)).2⟩

def ReadsAll (p x : M.R) := ∀ k, Look W f p k (G.col x k)

theorem readsAllLow : Binary (M:=M) (ReadsAll W f) := by
  intro _ _ _ _ p x
  exact allN fun _ r _ k => lookLow W f (real (r.real p)) (num k)
    (G.col_def (real (r.real x)) (num k))

theorem readOne (facts : Facts M) (p : M.R) : ∃! x, ReadsAll W f p x := by
  obtain ⟨x,v⟩ := G.of_bits (P:=fun i j => ∃ b, Look W f p i b ∧ M.lower j b)
    (fun i j => exR fun _ r _ b => (lookLow W f (Real.const _) (num (r.num i)) (real b)).and
      (Simple.mem (r.num j) b))
  have u : ReadsAll W f p x := by
    intro i
    obtain ⟨b,q,h⟩ := lookOne W f facts p i
    have e : G.col x i = b := by
      refine M.real_ext fun j => (v i j).trans ⟨?_,fun z => ⟨b,q,z⟩⟩
      rintro ⟨t,w,z⟩; exact h t w ▸ z
    rwa [e]
  refine ⟨x,u,fun y t => ?_⟩
  by_contra h
  obtain ⟨i,_,k⟩ := Words.first G h
  exact k ((lookOne W f facts p i).unique (t i) (u i))

def dictionary (facts : Facts M) : Frozen G where
  names := axis W
  paid := axisPaid W
  lookup := (binary_family G (readsAllLow W f)).choose
  single := by
    intro p
    simp only [(binary_family G (readsAllLow W f)).choose_spec]
    exact readOne W f facts p
  support := by
    intro p x e i
    rcases ((binary_family G (readsAllLow W f)).choose_spec _ _).mp e i with h|⟨_,h⟩
    · exact h.2
    rw [h]; exact .inl ⟨_,rfl,rfl⟩

theorem readAll (facts : Facts M) (p : M.R) : ReadsAll W f p ((dictionary W f facts).data p) :=
  ((binary_family G (readsAllLow W f)).choose_spec _ _).mp ((dictionary W f facts).single p).choose_spec.1

variable {f W}

theorem oldAt (h : Registered f p) : AtName f p k β ↔ Ref f p k β := by
  constructor
  · rintro ⟨t,n,U,C,j,rfl,c,l,r,g⟩
    exact ⟨t,n,U,C,j,rfl,unpack f ((table_iff f _).mpr h),l,r,g⟩
  rintro ⟨t,n,U,C,j,rfl,c,l,r,g⟩
  exact ⟨t,n,U,C,j,rfl,chain c,l,r,g⟩

theorem readOld (facts : Facts M) (W : Window G) (h : Registered f p) :
    (dictionary W f facts).data p = (frozen W f facts).data p := by
  refine (allSingle W f facts p).unique ?_ (((binary_family G (allLow W f)).choose_spec _ _).mp
    ((frozen W f facts).single p).choose_spec.1)
  intro j
  simpa only [Look,R5TRFibres.Query,oldAt h] using readAll W f facts p j

theorem readName (facts : Facts M) (h : AtName f p k β) (v : (axis W).has β) :
    G.col ((dictionary W f facts).data p) k = β :=
  (lookOne W f facts p k).unique (readAll W f facts p k) (.inl ⟨h,v⟩)
end
end R5TRSibling
