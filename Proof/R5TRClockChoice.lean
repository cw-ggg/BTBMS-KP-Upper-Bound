import R5TRClockPay

/-! A closed set of descending streams has its lexicographically first
member in the same model. No uniform choice of outside reals is needed. -/
set_option autoImplicit false
namespace R5TRClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local Words
open OmegaY.PTO.Gap.SetTree (Term)
open OneY.PairPTO.ACA (lessIndex)
noncomputable section
variable {M : Model} (G : Ground M) (A : Axis M) (L : M.R → Prop)

theorem coherent (h : Paid A) (sub : ∀ u, L u → ∀ i, A.has (G.col u i))
    {u v : M.R} {n m i : M.N} (a : optimal G A L u n) (b : optimal G A L v m)
    (l : M.pred lessIndex i n) (r : M.pred lessIndex i m) : G.col u i = G.col v i := by
  by_contra ne
  obtain ⟨j,p,t⟩ := first G (show u ≠ v from fun e => ne (e ▸ rfl))
  have before (k) (s : M.pred lessIndex i k) : M.pred lessIndex j k := by
    rcases triN G j i with d|rfl|d
    · exact G.ar.linear.trans _ _ _ d s
    · exact s
    exact (ne (p _ d)).elim
  rcases h.order.tri _ _ (sub _ a.1 j) (sub _ b.1 j) with d|d|d
  · exact b.2 _ a.1 j (before _ r) ⟨p,d⟩
  · exact t d
  exact a.2 _ b.1 j (before _ l) ⟨fun k s => (p k s).symm,d⟩

theorem collect (h : Paid A) (low : Unary (M:=M) L)
    (sub : ∀ u, L u → ∀ i, A.has (G.col u i)) (ne : ∃ w, L w) :
    ∃ q, ∀ u n, optimal G A L u n → same G q u n := by
  let p (i j : M.N) := ∃ u, optimal G A L u (G.succ i) ∧ M.lower j (G.col u i)
  have d : ∀ {X : Type} {Γ : Ctx M X} {i j}, Term Γ.num i → Term Γ.num j →
      Simple Γ (fun w => p (i w) (j w)) := by
    intro X Γ i j a b
    refine exR ?_
    intro Y Δ π m u c
    exact (optimalLow G A L h.low low c ((num (m.num a)).next G)).and
      ((num (m.num b)).mem (G.col_def (real c) (num (m.num a))))
  obtain ⟨q,v⟩ := G.of_bits (P:=p) d
  refine ⟨q,fun u n a i l => M.real_ext fun j => (v i j).trans ?_⟩
  constructor
  · rintro ⟨w,t,c⟩
    rwa [←coherent G A L h sub t a (G.ar.lt_succ _) l]
  intro c
  obtain ⟨w,t⟩ := optimalExists G A L h low sub ne (G.succ i)
  exact ⟨w,t,by rwa [coherent G A L h sub t a (G.ar.lt_succ _) l]⟩

variable (P : Axis M)

def Chosen (q : M.R) := Stream G P.has P.lt q ∧
  ∀ u, Stream G P.has P.lt u → ∀ i, ¬wins G A u q i

theorem streamLow (d : P.Defined) : Unary (M:=M) (Stream G P.has P.lt) := by
  intro X Γ q t
  refine Simple.and (allN ?_) (allN ?_)
  · exact fun _ r _ a => (G.col_def (real (r.real t)) (num a)).unary d.has
  intro Y Δ π r i a
  have v := real (r.real t)
  exact (G.col_def v ((num a).next G)).binary (G.col_def v (num a)) d.lt

theorem chooseBad (h : Paid A) (d : P.Defined) (sub : ∀ x, P.has x → A.has x)
    (e : Bad G P) : ∃! q, Chosen G A P q := by
  have sub' (u) (m : Stream G P.has P.lt u) (i) := sub _ (m.1 i)
  obtain ⟨q,a⟩ := collect G A _ h (streamLow G P d) sub' e
  have get := optimalExists G A _ h (streamLow G P d) sub' e
  have s : Stream G P.has P.lt q := by
    constructor
    · intro i
      obtain ⟨u,b⟩ := get (G.succ i)
      rw [a _ _ b i (G.ar.lt_succ _)]
      exact b.1.1 i
    intro i
    obtain ⟨u,b⟩ := get (G.succ (G.succ i))
    rw [a _ _ b _ (G.ar.lt_succ _),a _ _ b i
      (G.ar.linear.trans _ _ _ (G.ar.lt_succ _) (G.ar.lt_succ _))]
    exact b.1.2 i
  have m (v) (t : Stream G P.has P.lt v) (i) : ¬wins G A v q i := by
    rintro ⟨f,l⟩
    obtain ⟨u,b⟩ := get (G.succ i)
    have g := a _ _ b
    exact b.2 _ t i (G.ar.lt_succ _) ⟨fun j r => (f j r).trans
      (g j (G.ar.linear.trans _ _ _ r (G.ar.lt_succ _))),by rwa [←g i (G.ar.lt_succ _)]⟩
  refine ⟨q,⟨s,m⟩,?_⟩
  intro v t
  by_contra ne
  obtain ⟨i,p,r⟩ := first G ne
  rcases h.order.tri _ _ (sub' _ t.1 i) (sub' _ s i) with l|l|l
  · exact m _ t.1 _ ⟨p,l⟩
  · exact r l
  exact t.2 _ s _ ⟨fun j b => (p j b).symm,l⟩

/-- The pool and its comparison can depend on every earlier cell and on
named tables of previous grades. They cannot bind another chart. -/
structure Input (M : Model) where
  pool : M.F → M.R → Axis M
  mem : Lower (M:=M) (fun H i => (pool H i).has)
  cmp : ∀ {X : Type} {Γ : Ctx M X} {H i x y}, Term Γ.fam H → Term Γ.real i →
    Term Γ.real x → Term Γ.real y → Simple Γ (fun w => (pool (H w) (i w)).lt (x w) (y w))

def GoodAt (x : M.R) := P.has x ∧ ¬∃ q, Stream G P.has P.lt q ∧ G.col q G.zero = x

namespace Input
variable (U : Input M) {X : Type} {Γ : Ctx M X}
    {H : X → M.F} {i x : X → M.R}

theorem defined (H : M.F) (i : M.R) : (U.pool H i).Defined :=
  ⟨fun t => U.mem (Term.const _) (Term.const _) t,
   fun t v => U.cmp (Term.const _) (Term.const _) t v⟩

theorem stream (f : Term Γ.fam H) (t : Term Γ.real i) (u : Term Γ.real x) :
    Simple Γ (fun w => Stream G (U.pool (H w) (i w)).has (U.pool (H w) (i w)).lt (x w)) := by
  refine Simple.and (allN ?_) (allN ?_)
  · intro Y Δ π r n b
    exact (G.col_def (real (r.real u)) (num b)).use
      (P:=fun w z => (U.pool (H (π w)) (i (π w))).has z)
      (fun _ k _ c => U.mem ((r.trans k).fam f) ((r.trans k).real t) c)
  intro Y Δ π r n b
  have v := real (r.real u)
  refine (G.col_def v ((num b).next G)).use
    (P:=fun w z => (U.pool (H (π w)) (i (π w))).lt z (G.col (x (π w)) (n w))) ?_
  intro Z Θ ρ k y c
  refine ((G.col_def v (num b)).comp k).use
    (P:=fun w z => (U.pool (H (π (ρ w))) (i (π (ρ w)))).lt (y w) z) ?_
  intro W Ξ σ l j d
  have a := r.trans (k.trans l)
  exact U.cmp (a.fam f) (a.real t) (l.real c) d

theorem chosenLow (d : A.Defined) : Lower (M:=M) (fun F j => Chosen G A (U.pool F j)) := by
  intro X Γ F j q f t u
  refine (U.stream G f t u).and (allR ?_)
  intro Y Δ π r v b
  refine (U.stream G (r.fam f) (r.real t) b).imp (allN ?_)
  intro Z Θ ρ k n c
  exact (winsLow G A d (real (k.real b)) (real ((r.trans k).real u)) (num c)).neg

theorem goodLow : Lower (M:=M) (fun F j => GoodAt G (U.pool F j)) := by
  intro X Γ F j q f t u
  refine (U.mem f t u).and (Simple.neg (exR ?_))
  intro Y Δ π r v b
  exact (U.stream G (r.fam f) (r.real t) b).and
    ((G.col_def (real b) (Local.Num.const G.zero)).eq (real (r.real u)))

end Input

/-- Disjoint tags for two lower fields, including fields other than the
choice and good part. -/
def fields (P Q : M.F → M.R → M.R → Prop) (H : M.F) (i z : M.R) :=
  (∃ x, G.pair (G.numeral G.zero) x = z ∧ P H i x) ∨
  (∃ x, G.pair (G.numeral G.one) x = z ∧ Q H i x)

theorem fieldsLow {P Q : M.F → M.R → M.R → Prop} (a : Lower (M:=M) P) (b : Lower (M:=M) Q) :
    Lower (M:=M) (fields G P Q) := by
  intro X Γ H i z f t u
  refine Simple.or (exR ?_) (exR ?_)
  · exact fun _ r _ c => (G.pair_def (Term.const _) c (r.real u)).and
      (a (r.fam f) (r.real t) c)
  exact fun _ r _ c => (G.pair_def (Term.const _) c (r.real u)).and
    (b (r.fam f) (r.real t) c)

theorem fieldsRead {P Q : M.F → M.R → M.R → Prop} (F : M.F) (i x : M.R) :
    (fields G P Q F i (G.pair (G.numeral G.zero) x) ↔ P F i x) ∧
    (fields G P Q F i (G.pair (G.numeral G.one) x) ↔ Q F i x) := by
  have inj {x y a b : M.R} : G.pair a x = G.pair b y ↔ a = b ∧ x = y :=
    ⟨G.pair_eq,by rintro ⟨rfl,rfl⟩; rfl⟩
  have ne : G.numeral G.one ≠ G.numeral G.zero := fun e => G.ar.succ_ne _ (G.numeral_inj e)
  simp [fields,inj,ne,Ne.symm ne]

def answer (U : Input M) := fields G (fun H i => GoodAt G (U.pool H i))
  (fun H i => Chosen G A (U.pool H i))

theorem answerLow (U : Input M) (t : Paid A) : Lower (M:=M) (answer G A U) :=
  fieldsLow G (U.goodLow G) (U.chosenLow G A t.low)

/-- One real for the entire least bad sequence, readable even by the
very next cell. For a good pool the choice field is empty. -/
theorem answerSpec (U : Input M) (t : Paid A) (H : M.F) (i : M.R)
    (sub : ∀ x, (U.pool H i).has x → A.has x) :
    (∀ x, answer G A U H i (G.pair (G.numeral G.zero) x) ↔ GoodAt G (U.pool H i) x) ∧
    (Bad G (U.pool H i) ↔ ∃! q, answer G A U H i (embed G q)) := by
  unfold answer embed
  refine ⟨fun x => (fieldsRead G H i x).1,?_⟩
  simp only [(fieldsRead G H i _).2]
  exact ⟨chooseBad G A _ t (U.defined H i) sub,fun ⟨q,v,_⟩ => ⟨q,v.1⟩⟩

end
end R5TRClock
