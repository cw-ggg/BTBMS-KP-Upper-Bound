import R5TRSplitCompare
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
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {D : Frozen G}
  {W : Window G} {F : M.F} {q tok x y t v : M.R} {n : ℕ}

theorem decode (p : (T f D (axisPaid W) F n).Offer t) (e : G.edge (graph D f) t v) :
    ∃ s a j d k H, t = G.pair (Rows.key G t) (name G s a j d) ∧ f.At s a j k H ∧ D.Whole R (Rows.mother G t) a H (Rows.key G t) ∧
      Row R D (Rows.mother G t) a H v := by
  obtain ⟨b,j,r,h,rfl⟩ := p
  obtain ⟨_,s,a,d,k,H,rfl,u,_,g⟩ := (R5TRFibres.read f D (axisPaid W) F n _ _ _).mp h
  obtain ⟨s',a',j',d',k',H',eq,h',g'⟩ := (R5TRSplit.readGraph ..).mp e
  obtain ⟨rfl,rfl,rfl,rfl⟩ := nameInj (show name G s a j d = name G s' a' j' d' from (G.pair_eq eq).2)
  have same := congrArg R.right (R.succ_injective (Eq.trans (Eq.symm h') u))
  rw [R.right_pair,R.right_pair] at same
  subst H'
  rw [(Rows.fields _ _ _).1,(Rows.fields _ _ _).2]
  exact ⟨_,_,_,_,_,_,rfl,u,g,g'⟩

/-- Numerical alignment at a token discrepancy. It does not mention
any order on the resulting letters or the first table. -/
def Align (f : Frame path R) (D : Frozen G) (q : M.R) := ∀ z z' s s' a b j j' d d' k k' H J i,
  G.col q z = G.pair (Rows.key G (G.col q z)) (name G s a j d) →
  G.col q z' = G.pair (Rows.key G (G.col q z')) (name G s' b j' d') →
  f.At s a j k H → f.At s' b j' k' J →
  Words.wins G D.alphabet (Rows.key G (G.col q z)) (Rows.key G (G.col q z')) i →
  ∃ r, Geometry R a H b J i r

def Neighbors (f : Frame path R) (D : Frozen G) (q : M.R) := ∀ z s a j d k H i x y,
  G.col q z = G.pair (Rows.key G (G.col q z)) (name G s a j d) → f.At s a j k H →
  R.S i < count R a H →
  Key D R (Rows.mother G (G.col q z)) a H (root R a H i) (root R a H (R.S i)) x →
  Key D R (Rows.mother G (G.col q z)) a H (root R a H (R.S i)) (root R a H (R.S (R.S i))) y →
  ∀ l, ¬Words.wins G (colors D) x y l

theorem readDigit {p : M.R} {a H i : M.N} (h : Row R D p a H v)
    (e : G.col v i = embed G x) : i < count R a H ∧
    Key D R p a H (root R a H i) (root R a H (R.S i)) x := by
  rcases h i with ⟨l,b,g,w⟩|⟨_,w⟩
  · obtain rfl := (G.pair_eq (w.trans e)).2
    exact ⟨l,g⟩
  exact (apart G _ _ (w.trans e)).elim

def lists (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (w : HasW G) (r : Presentation (T f D (axisPaid W) F n) q) (u : G.edge (tokens W F) q tok)
    (adj : Neighbors f D q) (parse : Align f D q) :
    (children f D W F q tok w).Lists (T f D (axisPaid W) F n) q where
  graph := graph D f
  total i := (fromOffer facts (r.1 i)).exists
  valid := by
    intro z v e
    obtain ⟨_,_,_,_,_,_,seq,src,_,row⟩ := decode (r.1 z) e
    apply valid facts chart w u (r.1 z) e
    intro i x y hx hy
    unfold Ground.succ at hy
    rw [f.p.succ] at hy
    obtain ⟨l,ky⟩ := readDigit row hy
    exact adj _ _ _ _ _ _ _ _ _ _ seq src l (readDigit row hx).2 ky
  first := by
    intro z z' v v' e e' lt
    obtain ⟨_,_,_,_,_,_,seq,src,sx,row⟩ := decode (r.1 z) e
    obtain ⟨_,_,_,_,_,_,seq',src',sz,row'⟩ := decode (r.1 z') e'
    obtain ⟨i,d⟩ := (D.compare f n (written G (axisPaid W) F) _ _).mp lt
    obtain ⟨j,g⟩ := parse _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ seq seq' src src' d
    obtain ⟨s,b,c,o⟩ := transferFirst f facts sx sz row row' d g
    have mem {z v y} (ev : G.edge (graph D f) (G.col q z) v) (eq : G.col v j = embed G y) :
        (children f D W F q tok w).alphabet.has y := by
      obtain ⟨t,h⟩ := realized facts chart u (r.1 z) ev eq
      exact ⟨hasColors facts h,t,site.mpr h⟩
    refine ⟨j,s,?_⟩
    rcases o with a|⟨y,a,h⟩
    · exact .inl ⟨⟨_,rfl,a.symm⟩,.inl ⟨_,mem e' c,c.symm⟩⟩
    exact .inr ⟨⟨_,mem e a,a.symm⟩,⟨_,mem e' c,c.symm⟩,_,_,h,a.symm,c.symm⟩

/-- For a class consisting of actual current returns, the issuer and
bottom membership require no additional assumptions. -/
theorem fresh (facts : Facts M) (w : HasW G) (u : G.edge (tokens W F) q tok)
    (cmp : M.F) (b : M.R)
    (isNew : ∀ z s a j d k H i y,
      G.col q z = G.pair (Rows.key G (G.col q z)) (name G s a j d) → f.At s a j k H →
      i < count R a H → Key D R (mother G s a d) a H (root R a H i) (root R a H (R.S i)) y →
      price G y = b → Link R (f.p.stateAt s) (addrAt R a j H i) a)
    (used : (children f D W F q tok w).Used b t) :
    ((bottom W F f cmp).row q).has t ∧ ∃ p, G.edge (issued W F f) (G.pair (G.pair q tok) p) t := by
  obtain ⟨y,r⟩ := used
  obtain ⟨hc,z,s,a,j,d,k,H,i,eq,src,l,key,v⟩ := (represents facts w).mp r
  have link := isNew _ _ _ _ _ _ _ _ _ eq src l key hc
  have o := (v.resolve_left (fun h => h.1 link)).2.1
  refine ⟨(bottomAt W F f cmp u t).mpr o,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e,_⟩ := o
  exact ⟨_,e⟩
end
end R5TRSplit
