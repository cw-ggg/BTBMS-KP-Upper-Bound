import R5TRClockNative

/-! The antecedent of `Fusion.Pairs` is universal over picks. Only use it
on a strict past on which picks have already been constructed. -/
set_option autoImplicit false
namespace R5TRPropagate
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local R5TRClock Fusion
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {D A : Axis M} {P : Pools G}

def Prior (A D : Axis M) (P : Pools G) (s : M.R) :=
  ∀ k, D.has k → D.lt k s → ∃ u, pick A P k u

def Tail (A D : Axis M) (P : Pools G) (s : M.R) (i : M.N) (x y : M.R) :=
  ∃ j, D.has j ∧ D.lt j s ∧ ∀ k, D.has k → (j = k ∨ D.lt j k) → D.lt k s →
    ∀ u, pick A P k u → G.col u i = x ∧ G.col u (G.succ i) = y

theorem guarded (a : Paid A) (d : Paid D) (sub : Support A D P)
    (start : ∀ s, D.has s → (¬∃ j, D.has j ∧ D.lt j s) → P.bad s)
    (step : ∀ s, D.has s → Prior A D P s → ∀ i x y, Tail A D P s i x y →
      (P.row s).has x ∧ (P.row s).lt y x) : Pairs A D P := by
  have ready : ∀ s, D.has s → nonincrease A D P s := by
    refine d.wf.simple G.low (nonincreaseLow A D P a d (realId M)) ?_
    intro s hs ih
    let L := fun t => t = s ∨ D.lt t s
    let E := R5TRClock.filter D L
    have de : Paid E := d.filter G (P:=L) fun t =>
      (Simple.eqR t (Term.const _)).or (d.low.lt t (Term.const _))
    have below {j k} (u : E.has k) (v : D.has j) (l : D.lt j k) : D.lt j s := by
      rcases u.2 with rfl | p
      · exact l
      exact d.order.trans _ _ _ v u.1 hs l p
    have b : Pairs A E P := by
      rintro t ht i x y ⟨j,hj,l,c⟩
      refine step t ht.1 ?_ i x y ⟨j,hj.1,l,fun k hk r v => c k ⟨hk,.inr (below ht hk v)⟩ r v⟩
      intro k hk lk
      obtain ⟨u,w,_⟩ := ih k hk (below ht hk lk)
      exact ⟨u,w⟩
    have z := propagate A E P a de (fun j hj => sub j hj.1) b
      (fun j hj r => start j hj.1 (by
        rintro ⟨k,hk,l⟩; exact r ⟨k,⟨hk,.inr (below hj hk l)⟩,l⟩)) s ⟨hs,.inl rfl⟩
    obtain ⟨q,w,f⟩ := z
    refine ⟨q,w,?_⟩
    rintro u ⟨k,hk,l,v⟩
    exact f u ⟨k,⟨hk,.inr l⟩,l,v⟩
  intro s hs
  refine step s hs ?_
  intro k hk _
  obtain ⟨u,h,_⟩ := ready k hk
  exact ⟨u,h⟩

/-- Use the minimum attained output label, then the good part at that one
label. Neither a descending tail nor a sequence of stages is needed as data. -/
theorem noExit {L : Axis M} (l : Paid L) (a : Paid A) (F : Pools G)
    (sub : ∀ b, L.has b → ∀ x, (F.row b).has x → A.has x)
    {α u : M.R} (ha : L.has α) (label : M.F)
    (total : ∀ i, ∃ b, L.has b ∧ G.edge label (G.col u i) b ∧ (b = α ∨ L.lt b α))
    (down : ∀ i b c, L.has b → L.has c → G.edge label (G.col u i) b →
      G.edge label (G.col u (G.succ i)) c → c = b ∨ L.lt c b)
    (same : ∀ i b, L.has b → G.edge label (G.col u i) b →
      G.edge label (G.col u (G.succ i)) b → (F.row b).lt (G.col u (G.succ i)) (G.col u i))
    (exit : ∀ i b, L.has b → G.edge label (G.col u i) b → L.lt b α →
      GoodAt G (F.row b) (G.col u i)) : ∀ i, G.edge label (G.col u i) α := by
  obtain ⟨H,h⟩ := unary_family G.low (P:=fun b => ∃ i, G.edge label (G.col u i) b)
    (fun t => exN fun _ r _ j => (G.col_def (Real.const _) (num j)).edge G
      (real (r.real t)) (Term.const _))
  intro i
  obtain ⟨b,hb,v,rfl|lt⟩ := total i
  · exact v
  obtain ⟨c,hc,q,m⟩ := l.wf H ⟨b,hb,(h b).mpr ⟨i,v⟩⟩
  have small : L.lt c α := by
    rcases l.order.tri c b hc hb with t|rfl|t
    · exact l.order.trans _ _ _ hc hb ha t lt
    · exact lt
    exact (m b hb t ((h b).mpr ⟨i,v⟩)).elim
  obtain ⟨j,e⟩ := (h c).mp q
  let X := fun x => ∃ k, G.col u k = x ∧ G.edge label x c
  obtain ⟨D,d⟩ := unary_family G.low (P:=X) (fun t => exN fun _ r _ k =>
    ((G.col_def (Real.const _) (num k)).eq (real (r.real t))).and
      (G.edge_def (Term.const _) (r.real t) (Term.const _)))
  have wf : InternalWF M (GoodAt G (F.row c)) (F.row c).lt := by
    apply (no_stream_iff G (U:=A.has) (R:=A.lt)
      ⟨a.wf,fun {_ _} => a.order.tri _ _,a.low.lt⟩
      (fun t => F.input.goodLow G (Term.const F.carrier) (Term.const c) t)
      (F.input.defined F.carrier c).lt (fun x hx => sub _ hc x hx.1)).mp
    exact fun w s => (s.1 G.zero).2 ⟨w,⟨fun k => (s.1 k).1,s.2⟩,rfl⟩
  obtain ⟨x,_,dx,p⟩ := wf D ⟨_,exit j c hc e small,(d _).mpr ⟨j,rfl,e⟩⟩
  obtain ⟨k,rfl,g⟩ := (d x).mp dx
  obtain ⟨t,ht,r,_⟩ := total (G.succ k)
  have eq := (down k c t hc ht g r).resolve_right
    (fun z => m t ht z ((h t).mpr ⟨_,r⟩))
  subst t
  exact (p _ (exit _ c hc r small) (same k c hc g r) ((d _).mpr ⟨_,rfl,r⟩)).elim

end
end R5TRPropagate
