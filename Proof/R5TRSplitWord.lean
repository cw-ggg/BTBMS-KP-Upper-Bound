import R5TRSplitActual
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
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {D : Frozen G}
  {W : Window G} {F : M.F} {q tok x y t v : M.R} {n : ℕ} {i z : M.N}

theorem fromOffer (facts : Facts M) (p : (T f D (axisPaid W) F n).Offer t) :
    ∃! v, G.edge (graph D f) t v := by
  obtain ⟨b,j,r,h,rfl⟩ := p
  obtain ⟨_,s,a,d,k,H,rfl,u,_⟩ := (R5TRFibres.read f D (axisPaid W) F n _ _ _).mp h
  obtain ⟨v,g,l⟩ := rowExists D f facts (mother G s a d) a H
  refine ⟨v,(R5TRSplit.readGraph ..).mpr ⟨s,a,j,d,k,H,?_,u,g⟩,fun w e => ?_⟩
  · rw [(Rows.fields _ _ _).1]; rfl
  obtain ⟨s',a',j',d',k',H',eq,h',g'⟩ := (R5TRSplit.readGraph ..).mp e
  obtain ⟨rfl,rfl,rfl,rfl⟩ := nameInj (show name G s a j d = name G s' a' j' d' from (G.pair_eq eq).2)
  have same := congrArg R.right (R.succ_injective (Eq.trans (Eq.symm h') u))
  rw [R.right_pair,R.right_pair] at same
  subst H'
  exact l _ g'

theorem realized (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (u : G.edge (tokens W F) q tok) (p : (T f D (axisPaid W) F n).Offer (G.col q z))
    (e : G.edge (graph D f) (G.col q z) v) (r : G.col v i = embed G y) :
    ∃ t, Site f D W F q tok y t := by
  obtain ⟨s,a,j,d,k,H,eq,src,g⟩ := (R5TRSplit.readGraph ..).mp e
  rcases g i with ⟨h,b,key,c⟩|⟨_,b⟩
  · obtain rfl := (G.pair_eq (c.trans r)).2
    by_cases l : Link R (f.p.stateAt s) (addrAt R a j H i) a
    · obtain ⟨inside,col,_⟩ := rootAt facts src h
      obtain ⟨_,_,o,_⟩ := issue facts chart u p eq inside l col
      exact ⟨_,z,s,a,j,d,k,H,i,eq,src,h,key,.inr ⟨l,o,_,_,rfl⟩⟩
    exact ⟨_,z,s,a,j,d,k,H,i,eq,src,h,key,.inl ⟨l,rfl⟩⟩
  exact (apart G _ _ (b.trans r)).elim

theorem rowMem (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (w : HasW G) (u : G.edge (tokens W F) q tok)
    (p : (T f D (axisPaid W) F n).Offer (G.col q z))
    (e : G.edge (graph D f) (G.col q z) v) :
    (∀ i, (sum G (point G) (children f D W F q tok w).alphabet).has (G.col v i)) ∧
      ∃ j, ∀ i, j ≤ i → G.col v i = stop G := by
  obtain ⟨s,a,j,d,k,H,_,_,g⟩ := (R5TRSplit.readGraph ..).mp e
  constructor
  · intro i
    rcases g i with ⟨_,y,_,r⟩|⟨_,r⟩
    · obtain ⟨t,h⟩ := realized facts chart u p e r.symm
      exact .inr ⟨y,⟨hasColors facts h,t,site.mpr h⟩,r⟩
    exact .inl ⟨_,rfl,r⟩
  exact ⟨total R (owner R a) H,fun i h => ((g i).resolve_left (fun b => (not_lt.mpr h) b.1)).2.symm⟩

omit [LinearOrder M.N] [Zero M.N] in
theorem weak {A : Axis M} (d : A.Defined) (l : Linear M A.has A.lt)
    (mem : ∀ i, A.has (G.col v i)) (step : ∀ i, ¬A.lt (G.col v i) (G.col v (G.succ i)))
    (i j : M.N) (h : M.pred lessIndex i j) : ¬A.lt (G.col v i) (G.col v j) := by
  let P := fun k => M.pred lessIndex i k → ¬A.lt (G.col v i) (G.col v k)
  have low : Simple (numCtx M) P := ((Local.Num.const i).lt (num (numId M))).imp
    ((Real.const _).binary (G.col_def (Real.const v) (num (numId M))) d.lt).neg
  refine G.induction low (fun a => (G.ar.zero _ a).elim) ?_ j h
  intro k ih g lt
  rcases Words.beforeNext G g with b|rfl
  · rcases l.tri _ _ (mem k) (mem (G.succ k)) with a|a|a
    · exact step _ a
    · exact ih b (a.symm ▸ lt)
    exact ih b (l.trans _ _ _ (mem i) (mem _) (mem _) lt a)
  exact step _ lt

omit [LinearOrder M.N] [Zero M.N] in
theorem paddedLinear (L : Letters G) : Linear M (sum G (point G) L.alphabet).has
    (sum G (point G) L.alphabet).lt := by
  let A := sum G (point G) L.alphabet
  have r {x y} (a : L.alphabet.has x) (b : L.alphabet.has y) :
      A.lt (embed G x) (embed G y) ↔ L.alphabet.lt x y := by
    constructor
    · rintro (⟨⟨_,_,e⟩,_⟩|⟨_,_,h⟩)
      · exact (apart G _ _ e).elim
      exact (tagLt G _ _ _ _).mp h
    exact fun h => .inr ⟨⟨_,a,rfl⟩,⟨_,b,rfl⟩,_,_,h,rfl,rfl⟩
  have n {x} : ¬A.lt x (stop G) := by
    rintro (⟨_,⟨_,_,e⟩|⟨_,_,p,_⟩⟩|⟨_,⟨_,_,e⟩,_⟩)
    · exact apart G _ _ e.symm
    · exact p.1 rfl
    exact apart G _ _ e.symm
  have s {x} (a : L.alphabet.has x) : A.lt (stop G) (embed G x) :=
    .inl ⟨⟨_,rfl,rfl⟩,.inl ⟨_,a,rfl⟩⟩
  have cases' {x} (h : A.has x) : x = stop G ∨ ∃ y, L.alphabet.has y ∧ x = embed G y := by
    rcases h with ⟨_,e,rfl⟩|⟨_,b,rfl⟩
    · exact .inl (congrArg _ e)
    exact .inr ⟨_,b,rfl⟩
  constructor
  · intro x a
    rcases cases' a with rfl|⟨_,h,rfl⟩
    · exact n
    exact fun t => L.linear.irrefl _ h ((r h h).mp t)
  · intro x y z a b c u v
    obtain rfl|⟨_,k,rfl⟩ := cases' c
    · exact (n v).elim
    obtain rfl|⟨_,j,rfl⟩ := cases' b
    · exact (n u).elim
    obtain rfl|⟨_,i,rfl⟩ := cases' a
    · exact s k
    exact (r i k).mpr (L.linear.trans _ _ _ i j k ((r i j).mp u) ((r j k).mp v))
  intro x y a b
  rcases cases' a with rfl|⟨_,i,rfl⟩ <;> rcases cases' b with rfl|⟨_,j,rfl⟩
  · exact .inr (.inl rfl)
  · exact .inl (s j)
  · exact .inr (.inr (s i))
  exact (L.linear.tri _ _ i j).imp (r i j).mpr (Or.imp (congrArg _) (r j i).mpr)

omit [LinearOrder M.N] [Zero M.N] in
theorem paddedDef (L : Letters G) : (sum G (point G) L.alphabet).Defined := by
  let T := tagged G L.alphabet (G.numeral G.one)
  have s := (tagPaid G _ (pointPaid G) (G.numeral G.zero)).low
  have t : T.Defined := by
    constructor
    · intro X Γ x a
      exact exR fun _ r _ b => (L.defined.has b).and (G.pair_def (Term.const _) b (r.real a))
    intro X Γ x y a b
    refine exR ?_
    intro Y Δ π r u c
    refine exR ?_
    intro Z Θ ρ k v d
    exact (L.defined.lt (k.real c) d).and ((G.pair_def (Term.const _) (k.real c)
      ((r.trans k).real a)).and (G.pair_def (Term.const _) d ((r.trans k).real b)))
  exact ⟨fun a => (s.has a).or (t.has a),fun a b =>
    ((s.has a).and ((t.has b).or (s.lt a b))).or ((t.has a).and ((t.has b).and (t.lt a b)))⟩

/-- Only adjacent actual roots must still be compared. Neither padding
nor pairs at a nonstandard distance require a new forest argument. -/
theorem valid (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (w : HasW G) (u : G.edge (tokens W F) q tok)
    (p : (T f D (axisPaid W) F n).Offer (G.col q z))
    (e : G.edge (graph D f) (G.col q z) v)
    (adj : ∀ i x y, G.col v i = embed G x → G.col v (G.succ i) = embed G y →
      ∀ j, ¬Words.wins G (colors D) x y j) :
    (words G (children f D W F q tok w).alphabet).has v := by
  obtain ⟨mem,k,tail⟩ := rowMem facts chart w u p e
  let L := children f D W F q tok w
  refine ⟨mem,weak (paddedDef L) (paddedLinear L) mem ?_,k,tail _ le_rfl⟩
  intro i lt
  obtain ⟨_,_,_,_,_,_,_,_,row⟩ := (R5TRSplit.readGraph ..).mp e
  rcases lt with ⟨⟨_,_,a⟩,⟨_,_,b⟩|⟨_,_,c,_⟩⟩|⟨⟨x,_,a⟩,⟨y,_,b⟩,c⟩
  · rcases row i with ⟨_,_,_,h⟩|⟨d,_⟩
    · exact apart G _ _ (a.trans h.symm)
    rcases row (G.succ i) with ⟨h,_⟩|⟨_,h⟩
    · unfold Ground.succ at h
      rw [f.p.succ,R.s] at h
      exact d ((R.M.lt_next _).trans h)
    exact apart G _ _ (h.trans b.symm)
  · exact c.1 rfl
  rw [←a,←b] at c
  obtain ⟨j,g⟩ := (tagLt G L.alphabet _ x y).mp c
  exact adj i _ _ a.symm b.symm j g
end
end R5TRSplit
