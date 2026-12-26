import R5TRPropagateStep
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5TRPropagate.Table
open OneY.PairPTO.ACA GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5TRClock R5TRTrack R5TRAlignment R5UpperSeeds
noncomputable section
variable {M : Model} {G : Ground M} [LinearOrder M.N] [Zero M.N]
    {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G} {f : Frame path R}
    {T : Table G} {s t x y : M.R} {n : M.N}

/-- Same-fibre always means the entire new carrier at that label. -/
structure Book (f : Frame path R) (T : Table G) : Prop extends Letters f T where
  finite : ∀ k r, T.Sheet R (event G k r) (some k)
  final : T.Sheet R (last G) none
  sender : ∀ k z c, (T.fibres.row (event G k true)).has z →
    G.edge (T.labels (event G (R.S k) false)) z c → T.names.lt c T.α →
    T.Sender (event G (R.S k) false) z c

theorem pre (d : Paid (old G)) (h : Book f T) {i : M.N} {r : Bool}
    (hs : (old G).has s) 
    (adj : ∀ j v, (old G).lt (event G j v) s →
      event G j v = event G i r ∨ (old G).lt (event G j v) (event G i r))
    {u : M.R} (g : Fusion.pick T.tie T.fibres (event G i r) u) (k : M.N) :
    T.X s (G.col u k) := by
  have z := (h.finite i r).union _ g k
  have y := (h.finite i r).selected _ z
  refine ⟨y.1,?_⟩
  intro t ht e
  rcases view G ht with rfl|⟨j,v,rfl⟩
  · exact (notLast G d hs e).elim
  rcases adj j v e with w|w
  · rwa [w]
  exact y.2 _ ht w

/-- Equal physical cuts need only the selected-carrier update. -/
theorem unchanged {n k : Option M.N} (a : T.Sheet R s n) (v : T.Sheet R t k)
    (dx : T.X t x) (ex : T.pos R n x = T.pos R k x) (ey : T.pos R n y = T.pos R k y)
    (b : (T.fibres.row s).has x) (l : (T.fibres.row s).lt y x) :
    (T.fibres.row t).has x ∧ (T.fibres.row t).lt y x := by
  rw [a.retained,a.full] at b
  rw [a.retained,a.cmp,ex,ey] at l
  rw [v.retained,v.full,v.cmp,v.tag _ _ dx,←ex]
  exact ⟨⟨dx,(a.tag _ _ b.1).mp b.2⟩,by rwa [ex]⟩

theorem transfer (facts : Facts M) (h : Book f T) {u : M.R}
    (g : Fusion.pick T.tie T.fibres (event G n true) u)
    (carrier : ∀ i, T.X (event G (R.S n) false) (G.col u i)) :
    let B := T.fibres.row (event G (R.S n) false)
    Stream G B.has B.lt u := by
  let s := event G n true
  let t := event G (R.S n) false
  let z := G.col u
  have a := h.finite n true
  have v := h.finite (R.S n) false
  have oldMem (i) : (T.fibres.row s).has (z i) := g.1.1 i
  have oldTag (i) : T.tag R (z i) (front T R n (z i)) T.α := by
    have e := g.1.1 i
    rw [a.retained,a.full] at e
    exact (a.tag _ _ e.1).mp e.2
  have newTag (i b) (r : G.edge (T.labels t) (z i) b) :
      T.tag R (z i) (front T R (R.S n) (z i)) b := (v.tag _ _ (carrier i)).mp r
  have cmp (i) : T.lt (z (G.succ i)) (front T R (R.S n) (z (G.succ i)))
      (z i) (front T R (R.S n) (z i)) := by
    have l := g.1.2 i
    rw [a.retained,a.cmp] at l
    obtain ⟨b,_,p⟩ := v.total _ (carrier i)
    obtain ⟨c,_,q⟩ := v.total _ (carrier (G.succ i))
    exact compareStep facts h.toLetters (carrier i).1 (carrier (G.succ i)).1
      (oldTag i) (oldTag _) (newTag _ b p) (newTag _ c q) l
  have stay := noExit h.names h.tie (T.full t)
    (fun b _ x dx => v.support _ ((v.full x b).mp dx).1) (u:=u) h.named (T.labels t)
    (by
      intro i
      obtain ⟨b,o,p⟩ := v.total _ (carrier i)
      exact ⟨b,o,p,(advance facts h.toLetters (carrier i).1 (oldTag i) (newTag _ b p)).1⟩)
    (by
      intro i b c o r p q
      rcases h.names.order.tri _ _ r o with l|l|l
      · exact .inr l
      · exact .inl l
      exact (h.asymm _ _ _ _ (carrier _).1 (carrier i).1 (cmp i)
        (h.priority _ _ _ _ _ _ (carrier i).1 (carrier _).1 (newTag _ b p) (newTag _ c q) l)).elim)
    (fun i b _ _ _ => (v.cmp _ _ b).mpr (cmp i))
    (by
      intro i b _ p l
      have mem := (v.full _ b).mpr ⟨carrier i,p⟩
      rcases h.sender n _ _ (oldMem i) p l with good | ⟨w,j,k,c,r⟩
      · exact ⟨mem,fun ⟨q,o,_⟩ => good ⟨q,o⟩⟩
      exact cheaper k mem c r (v.trans b))
  dsimp only
  rw [v.retained]
  exact ⟨fun i => (v.full _ _).mpr ⟨carrier i,stay i⟩,fun i => (v.cmp _ _ _).mpr (cmp i)⟩

end
end R5TRPropagate.Table
