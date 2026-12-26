import R5TRClockTables

/-! Fixed-label fusion through an already named family of full fibres.
At a limit only the eventual presence of an adjacent pair is tested. -/
set_option autoImplicit false
namespace R5TRClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local Words
open OmegaY.PTO.Gap.SetTree (Term)
open OneY.PairPTO.ACA (lessIndex)
noncomputable section
variable {M : Model} {G : Ground M}

def Pools.input (P : Pools G) : Input M where
  pool _ := P.row
  mem := fun _ t u => G.edge_def (Term.const _) t u
  cmp := fun _ t u v => (real t).edge G ((real u).pair G (real v)) (Term.const _)

namespace Fusion
variable (A D : Axis M) (P : Pools G)

def pick (s q : M.R) := Chosen G A (P.row s) q

def past (s q : M.R) := ∃ j, D.has j ∧ D.lt j s ∧ pick A P j q

def nonincrease (s : M.R) := ∃ q, pick A P s q ∧
  ∀ u, past A D P s u → ∀ i, ¬wins G A u q i

theorem pickLow (a : Paid A) : Binary (M:=M) (pick A P) :=
  fun t u => P.input.chosenLow G A a.low (Term.const P.carrier) t u

theorem pastLow (a : Paid A) (d : Paid D) : Binary (M:=M) (past A D P) := by
  intro X Γ s q t u
  exact exR fun _ k _ b => (d.low.has b).and ((d.low.lt b (k.real t)).and
    (pickLow A P a b (k.real u)))

theorem nonincreaseLow (a : Paid A) (d : Paid D) : Unary (M:=M) (nonincrease A D P) := by
  intro X Γ s t
  refine exR ?_
  intro Y Δ π k q b
  refine (pickLow A P a (k.real t) b).and (allR ?_)
  intro Z Θ ρ l u c
  refine (pastLow A D P a d ((k.trans l).real t) c).imp (allN ?_)
  intro W Ξ σ m i h
  exact (winsLow G A a.low (real (m.real c)) (real ((l.trans m).real b)) (num h)).neg

/-- The transfer condition for a single pair. At an immediate successor
this follows from preservation of the predecessor's whole sequence. At
a limit it uses only fixed occurrences and eventual physical comparison. -/
def Pairs := ∀ s, D.has s → ∀ i x y, (∃ j, D.has j ∧ D.lt j s ∧
    ∀ k, D.has k → (j = k ∨ D.lt j k) → D.lt k s → ∀ u, pick A P k u →
      G.col u i = x ∧ G.col u (G.succ i) = y) →
  (P.row s).has x ∧ (P.row s).lt y x

def Support := ∀ s, D.has s → ∀ x, (P.row s).has x → A.has x

theorem less_eq (h : Paid A) {x y z : M.R} (b : ∀ i, A.has (G.col y i))
    (c : ∀ i, A.has (G.col z i)) (a : ∀ i, A.has (G.col x i))
    (r : ∀ i, ¬wins G A x y i) (l : ∀ i, ¬wins G A y z i) : ∀ i, ¬wins G A x z i := by
  rintro i ⟨s,e⟩
  by_cases eq : x = y
  · subst y; exact l _ ⟨s,e⟩
  obtain ⟨j,t,f⟩ := first G eq
  have q : A.lt (G.col y j) (G.col x j) := by
    rcases h.order.tri _ _ (a j) (b j) with w|w|w
    · exact (r _ ⟨t,w⟩).elim
    · exact (f w).elim
    exact w
  rcases triN G j i with p|rfl|p
  · exact l _ ⟨fun k v => (t _ v).symm.trans (s k (G.ar.linear.trans _ _ _ v p)),by rwa [←s j p]⟩
  · exact l _ ⟨fun k v => (t _ v).symm.trans (s k v),h.order.trans _ _ _ (b _) (a _) (c _) q e⟩
  exact l _ ⟨fun k v => (t _ (G.ar.linear.trans _ _ _ v p)).symm.trans (s k v),by rwa [←t _ p]⟩

theorem stable (a : Paid A) {L : M.R → Prop} (sub : ∀ u, L u → ∀ i, A.has (G.col u i))
    {u v : M.R} {n : M.N} (p : optimal G A L u n) (b : L v)
    (m : ∀ i, ¬wins G A u v i) : same G u v n := by
  intro i l
  by_contra ne
  obtain ⟨j,t,f⟩ := first G (show u ≠ v from fun e => ne (e ▸ rfl))
  have q : M.pred lessIndex j n := by
    rcases triN G j i with d|rfl|d
    · exact G.ar.linear.trans _ _ _ d l
    · exact l
    exact (ne (t _ d)).elim
  rcases a.order.tri _ _ (sub _ p.1 j) (sub _ b j) with e|e|e
  · exact m _ ⟨t,e⟩
  · exact f e
  exact p.2 _ b _ q ⟨fun k w => (t k w).symm,e⟩

theorem fuse (a : Paid A) (d : Paid D) (sub : Support A D P) (pairs : Pairs A D P)
    {s} (hs : D.has s) (ne : ∃ u, past A D P s u)
    (ih : ∀ k, D.has k → D.lt k s → nonincrease A D P k) :
    ∃ q, Stream G (P.row s).has (P.row s).lt q ∧
      ∀ u, past A D P s u → ∀ i, ¬wins G A u q i := by
  have low : Unary (M:=M) (past A D P s) := fun t => pastLow A D P a d (Term.const _) t
  have inc (u) (p : past A D P s u) (i) : A.has (G.col u i) := by
    obtain ⟨j,b,_,k⟩ := p
    exact sub j b _ (k.1.1 i)
  obtain ⟨q,g⟩ := collect G A _ a low inc ne
  have get := optimalExists G A _ a low inc ne
  have atPair (i) : (P.row s).has (G.col q i) ∧ (P.row s).lt (G.col q (G.succ i)) (G.col q i) := by
    obtain ⟨u,p⟩ := get (G.succ (G.succ i))
    obtain ⟨j,b,c,t⟩ := p.1
    refine pairs s hs i _ _ ⟨j,b,c,?_⟩
    intro k r f l v w
    have cmp : ∀ i, ¬wins G A u v i := by
      rcases f with rfl|f
      · exact w.2 u t.1
      obtain ⟨y,o,m⟩ := ih k r l
      have e := chooseBad G A _ a (P.input.defined P.carrier k) (sub _ r) ⟨v,w.1⟩
      obtain rfl := e.unique o w
      exact m _ ⟨_,b,f,t⟩
    have st := stable A a inc p ⟨k,r,l,w⟩ cmp
    have eq (n) (e : M.pred lessIndex n (G.succ (G.succ i))) :=
      (st n e).symm.trans (g _ _ p n e).symm
    exact ⟨eq i (G.ar.linear.trans _ _ _ (G.ar.lt_succ _) (G.ar.lt_succ _)),
      eq _ (G.ar.lt_succ _)⟩
  refine ⟨q,⟨fun i => (atPair i).1,fun i => (atPair i).2⟩,?_⟩
  rintro v t i ⟨f,l⟩
  obtain ⟨u,b⟩ := get (G.succ i)
  have r := g _ _ b
  exact b.2 _ t i (G.ar.lt_succ _) ⟨fun j h => (f j h).trans
    (r j (G.ar.linear.trans _ _ _ h (G.ar.lt_succ _))),by rwa [←r i (G.ar.lt_succ _)]⟩

/-- This induction is on a *named* axis, using only a lower predicate.
No cofinal sequence in the cut order is required. -/
theorem propagate (a : Paid A) (d : Paid D) (sub : Support A D P) (pairs : Pairs A D P)
    (initial : ∀ s, D.has s → (¬∃ j, D.has j ∧ D.lt j s) → P.bad s) :
    ∀ s, D.has s → nonincrease A D P s := by
  refine d.wf.simple G.low (nonincreaseLow A D P a d (realId M)) ?_
  intro s b ih
  have get := chooseBad G A (P.row s) a (P.input.defined P.carrier s) (sub _ b)
  by_cases ne : ∃ j, D.has j ∧ D.lt j s
  · obtain ⟨j,c,l⟩ := ne
    obtain ⟨u,t,_⟩ := ih j c l
    obtain ⟨q,p,r⟩ := fuse A D P a d sub pairs b ⟨u,j,c,l,t⟩ ih
    obtain ⟨v,k,_⟩ := get ⟨q,p⟩
    refine ⟨v,k,?_⟩
    rintro w h
    obtain ⟨i,m,e,o⟩ := h
    exact less_eq A a (fun n => sub _ b _ (p.1 n)) (fun n => sub _ b _ (k.1.1 n))
      (fun n => sub _ m _ (o.1.1 n)) (r _ ⟨i,m,e,o⟩) (k.2 _ p)
  obtain ⟨q,k,_⟩ := get (initial _ b ne)
  refine ⟨q,k,?_⟩
  rintro _ ⟨j,c,l,_⟩
  exact (ne ⟨j,c,l⟩).elim

end Fusion
end
end R5TRClock
