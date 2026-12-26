import R5TRClockBase

/-! Rows are supplied by the *selected* entrance chart. A slot of the
current grade points to its literal key. Bounds are internal numbers. -/
set_option autoImplicit false
namespace R5TRClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local R5AdmissibleDomain
open OmegaY.PTO.Gap.SetTree (Term)
open OneY.PairPTO.ACA (lessIndex)
noncomputable section
variable {M : Model} {G : Ground M}

structure Rows (G : Ground M) where
  selected : M.F
  slots : M.F
  cmp : M.F

namespace Rows
variable (T : Rows G) {X : Type} {Γ : Ctx M X}

def At (m : M.R) (i : M.N) (x : M.R) :=
  M.upper m T.selected ∧ G.edge T.slots (G.pair m (G.numeral i)) x

def colors : Axis M := ⟨fun x => ∃ m i, T.At m i x, G.edge T.cmp⟩

structure FiniteRows : Prop where
  bound : ∀ m, ∃ b, ∀ i x, T.At m i x → M.pred lessIndex i b
  unique : ∀ m i x y, T.At m i x → T.At m i y → x = y
  linear : Linear M T.colors.has T.colors.lt

theorem atLow {m x : X → M.R} {i : X → M.N} (a : Real Γ m) (b : Local.Num Γ i)
    (c : Real Γ x) : Simple Γ (fun w => T.At (m w) (i w) (x w)) :=
  (a.elem (Term.const _)).and ((a.pair G (b.numeral G)).edge G c (Term.const _))

theorem colorsLow : T.colors.Defined := by
  refine ⟨?_,fun a b => G.edge_def (Term.const _) a b⟩
  intro X Γ x h
  refine exR ?_
  intro Y Δ π r m a
  refine exN ?_
  intro Z Θ ρ k i b
  exact T.atLow (real (k.real a)) (num b) (real ((r.trans k).real h))

def InRow (D : M.F) (m : M.R) (b : M.N) (x : M.R) :=
  M.upper x D ∧ ∃ i, M.pred lessIndex i b ∧ T.At m i x

theorem inLow (D : M.F) (m : M.R) {b : X → M.N} {x : X → M.R}
    (n : Local.Num Γ b) (u : Real Γ x) : Simple Γ (fun w => T.InRow D m (b w) (x w)) := by
  refine (u.elem (Term.const D)).and (exN ?_)
  intro Y Δ π r i a
  exact ((num a).lt (n.comp r)).and (T.atLow (Real.const _) (num a) (u.comp r))

def Minimal (D : M.F) (m : M.R) (x : M.R) :=
  M.upper x D ∧ (∃ i, T.At m i x) ∧ ∀ y, M.upper y D → (∃ j, T.At m j y) → ¬ T.colors.lt y x

theorem rowMin (h : T.FiniteRows) (D : M.F) (m x : M.R) (dx : M.upper x D)
    (s : ∃ i, T.At m i x) : ∃ y, T.Minimal D m y := by
  let p (b : M.N) := (∃ y, T.InRow D m b y) →
    ∃ y, T.InRow D m b y ∧ ∀ z, T.InRow D m b z → ¬T.colors.lt z y
  have low : Simple (numCtx M) p := by
    refine Simple.imp (exR ?_) (exR ?_)
    · exact fun _ l _ a => T.inLow D m (num (l.num (numId M))) (real a)
    intro Y Δ π r y a
    refine (T.inLow D m (num (r.num (numId M))) (real a)).and (allR ?_)
    intro Z Θ ρ k z t
    exact (T.inLow D m (num ((r.trans k).num (numId M))) (real t)).imp
      (T.colorsLow.lt t (k.real a)).neg
  have has {b y} (a : T.InRow D m b y) : T.colors.has y := by
    obtain ⟨_,i,_,t⟩ := a
    exact ⟨_,_,t⟩
  have result : ∀ b, p b := by
    apply G.induction low
    · rintro ⟨_,_,i,a,_⟩; exact (G.ar.zero i a).elim
    intro b ih ne
    have split (y) (a : T.InRow D m (G.succ b) y) : T.InRow D m b y ∨ T.At m b y := by
      obtain ⟨d,i,l,e⟩ := a
      by_cases q : M.pred lessIndex i b
      · exact .inl ⟨d,i,q,e⟩
      obtain rfl := G.ar.linear.trichotomous _ _ q (fun z => (G.ar.succ b i).mpr z l)
      exact .inr e
    by_cases old : ∃ z, T.InRow D m b z
    · obtain ⟨y,a,v⟩ := ih old
      have ay : T.InRow D m (G.succ b) y := by
        obtain ⟨d,i,l,e⟩ := a
        exact ⟨d,i,G.ar.linear.trans _ _ _ l (G.ar.lt_succ _),e⟩
      by_cases smaller : ∃ z, T.InRow D m (G.succ b) z ∧ T.colors.lt z y
      · obtain ⟨z,c,e⟩ := smaller
        have t := (split _ c).resolve_left (fun u => v _ u e)
        refine ⟨z,c,fun w f l => ?_⟩
        rcases split _ f with k|k
        · exact v _ k (h.linear.trans _ _ _ (has f) (has c) (has a) l e)
        obtain rfl := h.unique _ _ _ _ k t
        exact h.linear.irrefl _ (has f) l
      exact ⟨y,ay,fun z c e => smaller ⟨z,c,e⟩⟩
    obtain ⟨z,c⟩ := ne
    have t (w) (u : T.InRow D m (G.succ b) w) := (split _ u).resolve_left (fun v => old ⟨_,v⟩)
    refine ⟨z,c,fun y a l => ?_⟩
    obtain rfl := h.unique _ _ _ _ (t _ a) (t _ c)
    exact h.linear.irrefl _ (has a) l
  obtain ⟨b,r⟩ := h.bound m
  obtain ⟨i,t⟩ := s
  obtain ⟨y,⟨d,j,_,u⟩,v⟩ := result b ⟨x,dx,i,r _ _ t,t⟩
  refine ⟨y,d,⟨j,u⟩,?_⟩
  rintro z a ⟨k,c⟩
  exact v z ⟨a,k,r _ _ c,c⟩

def Offer (z : M.R) := ∃ m i x, T.At m i x ∧ z = G.pair x (G.pair m (G.numeral i))

def key (G : Ground M) (z : M.R) := G.col z G.zero
def mother (G : Ground M) (z : M.R) := G.col (G.col z G.one) G.zero

theorem fields (m x : M.R) (i : M.N) :
    key G (G.pair x (G.pair m (G.numeral i))) = x ∧
    mother G (G.pair x (G.pair m (G.numeral i))) = m := by
  have l (x y) : G.col (G.pair x y) G.zero = x :=
    M.real_ext fun j => (G.col_mem _ _ _).trans (G.left _ _ _)
  have r (x y) : G.col (G.pair x y) G.one = y :=
    M.real_ext fun j => (G.col_mem _ _ _).trans (G.right _ _ _)
  exact ⟨l _ _,by rw [mother,r,l]⟩

theorem offerLow : Unary (M:=M) T.Offer := by
  intro X Γ z h
  refine exR ?_
  intro Y Δ π r m a
  refine exN ?_
  intro Z Θ ρ k i b
  refine exR ?_
  intro W Ξ σ l x c
  have ma := real ((k.trans l).real a)
  have ib := num (l.num b)
  exact (T.atLow ma ib (real c)).and
    ((real ((r.trans (k.trans l)).real h)).eq ((real c).pair G (ma.pair G (ib.numeral G))))

def Candidate (D : M.F) (z : M.R) :=
  T.Offer z ∧ M.upper (key G z) D ∧ ∀ u, T.Offer u → M.upper (key G u) D →
    mother G u = mother G z → ¬T.colors.lt (key G u) (key G z)

theorem keyLow {z : X → M.R} (a : Term Γ.real z) : Real Γ (fun w => key G (z w)) :=
  G.col_def (real a) (Local.Num.const _)

theorem motherLow {z : X → M.R} (a : Term Γ.real z) : Real Γ (fun w => mother G (z w)) :=
  G.col_def (G.col_def (real a) (Local.Num.const _)) (Local.Num.const _)

theorem candidateLow (D : M.F) : Unary (M:=M) (T.Candidate D) := by
  intro X Γ z a
  refine (T.offerLow a).and (((keyLow (G:=G) a).elem (Term.const D)).and (allR ?_))
  intro Y Δ π r u b
  have k := keyLow (G:=G) b
  exact (T.offerLow b).imp ((k.elem (Term.const D)).imp
    (((motherLow (G:=G) b).eq (motherLow (r.real a))).imp
      (k.binary (keyLow (r.real a)) T.colorsLow.lt).neg))

theorem offerKey {z} (h : T.Offer z) : T.colors.has (key G z) := by
  obtain ⟨m,i,x,t,rfl⟩ := h
  rw [(fields m x i).1]
  exact ⟨m,i,t⟩

theorem lowerCandidate (h : T.FiniteRows) (D : M.F) (x : M.R) (a : T.colors.has x)
    (d : M.upper x D) : ∃ z, T.Candidate D z ∧ (key G z = x ∨ T.colors.lt (key G z) x) := by
  obtain ⟨m,i,s⟩ := a
  obtain ⟨y,dy,⟨j,u⟩,v⟩ := T.rowMin h D m x d ⟨_,s⟩
  refine ⟨G.pair y (G.pair m (G.numeral j)),⟨⟨_,_,_,u,rfl⟩,?_,?_⟩,?_⟩
  · rwa [(fields m y j).1]
  · rintro _ ⟨n,l,t,q,rfl⟩
    rw [(fields n t l).1,(fields n t l).2,(fields m y j).2,(fields m y j).1]
    rintro b rfl
    exact v _ b ⟨_,q⟩
  rw [(fields m y j).1]
  rcases h.linear.tri y x ⟨_,_,u⟩ ⟨_,_,s⟩ with l|l|l
  · exact .inr l
  · exact .inl l
  exact (v x d ⟨i,s⟩ l).elim

def below (u z : M.R) := T.colors.lt (key G u) (key G z)

def Request (q : M.R) := Stream G T.Offer T.below q ∧
  ∀ i j, M.pred lessIndex i j → mother G (G.col q i) ≠ mother G (G.col q j)

theorem belowLow : Binary (M:=M) T.below := fun a b =>
  (keyLow (G:=G) a).binary (keyLow b) T.colorsLow.lt

theorem distinct (h : T.FiniteRows) {D : M.F} {q : M.R}
    (s : Stream G (T.Candidate D) T.below q) : T.Request q := by
  have has (i) := T.offerKey (s.1 i).1
  refine ⟨⟨fun i => (s.1 i).1,s.2⟩,?_⟩
  intro i j l e
  let p (n : M.N) := M.pred lessIndex i n → T.below (G.col q n) (G.col q i)
  have d : Simple (numCtx M) p :=
    ((Local.Num.const i).lt (num (numId M))).imp
      ((G.col_def (Real.const q) (num (numId M))).binary (Real.const _) T.belowLow)
  have b : ∀ n, p n := by
    apply G.induction d
    · exact fun a => (G.ar.zero _ a).elim
    intro n ih a
    by_cases r : M.pred lessIndex i n
    · exact h.linear.trans _ _ _ (has _) (has n) (has i) (s.2 n) (ih r)
    obtain rfl := G.ar.linear.trichotomous _ _ r (fun k => (G.ar.succ n i).mpr k a)
    exact s.2 _
  exact (s.1 i).2.2 _ (s.1 j).1 (s.1 j).2.1 e.symm (b j l)

/-- A failure of the third-sort minimum condition produces one real
listing actual slots with pairwise distinct mothers. No new clock is used. -/
theorem request (w : HasW G) (h : T.FiniteRows)
    (bad : ¬InternalWF M T.colors.has T.colors.lt) : ∃ q, T.Request q := by
  unfold InternalWF at bad
  rw [not_forall] at bad
  obtain ⟨D,f⟩ := bad
  obtain ⟨⟨x,a,d⟩,none⟩ := Classical.not_imp.mp f
  obtain ⟨z,b,_⟩ := T.lowerCandidate h D x a d
  obtain ⟨E,I,k,o⟩ := w
  have sel : Selection M (fun u => M.upper u I) (G.edge E) :=
    ⟨o.2.2.2,fun {_ _} => o.2.2.1 _ _,fun s t => G.edge_def (Term.const _) s t⟩
  suffices ∃ q, Stream G (T.Candidate D) T.below q by
    obtain ⟨q,t⟩ := this
    exact ⟨q,T.distinct h t⟩
  refine stream_of_failure G sel (T.candidateLow D) T.belowLow (fun i _ => k i)
    (F:=I) ⟨z,b,k z⟩ ?_
  rintro ⟨u,c,_,m⟩
  apply none
  refine ⟨_,T.offerKey c.1,c.2.1,fun y hy l dy => ?_⟩
  obtain ⟨r,v,t⟩ := T.lowerCandidate h D y hy dy
  apply m r v _ (k r)
  rcases t with e|e
  · rwa [below,e]
  exact h.linear.trans _ _ _ (T.offerKey v.1) hy (T.offerKey c.1) e l

end Rows
end
end R5TRClock
