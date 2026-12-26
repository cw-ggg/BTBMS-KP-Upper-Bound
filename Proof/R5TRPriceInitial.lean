import R5TRPriceSender
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRPrice
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open scoped R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {X : Type} {Γ : Ctx M X}
  {W : Window G} {F H C : M.F} {P : Axis M} {x y z q tok t : M.R}
variable {v b u : M.R} {L : M.F} {w : HasW G}

theorem ancestorLow (f : Frame path R) (x : M.R) : Unary (M:=M) (Ancestor f x) := by
  intro _ _ _ y
  unfold Ancestor
  simp only [←R.less]
  refine exN ?_
  intro _ _ _ a _ s
  refine exN ?_
  intro _ _ _ b _ n
  refine exN ?_
  intro _ _ _ c _ D
  refine exR ?_
  intro _ _ _ d _ A
  refine exN ?_
  intro _ _ _ e _ i
  refine exN ?_
  intro _ _ _ g _ E
  refine exR ?_
  intro _ _ _ h _ B
  have r := g.trans h
  have p := e.trans r
  have l := d.trans p
  have o := c.trans l
  have q := b.trans o
  have t := num (q.num s)
  have j := num (o.num n)
  have u := num (l.num D)
  have v := real (p.real A)
  have k := num (r.num i)
  have z := num (h.num E)
  exact ((Real.const _).eq (motherLow G t (idxLow f u j) (dataLow G j u v))).and
    ((logLow f t j u v).and ((k.lt j).and ((prefixLow f k u z v (real B)).and
      ((G.col_def (real ((a.trans q).real y)) (Local.Num.const _)).eq
        (motherLow G t (idxLow f u k) (dataLow G k z (real B)))))))

/-- Minimize only over earlier occurrences on this log that really have a
selection bit. This works for a nonstandard log as well. -/
theorem initialAncestor (facts : Facts M) (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H) (ht : (old G).has t)
    (start : ∃ y, InUnion W H t y ∧ Ancestor f x y) :
    ∃ d y, (names W).has d ∧ Picked (G:=G) H t d y ∧ Ancestor f x y ∧
      Tag f y (R5TRBooks.pos f t y) d ∧ FirstPool W F f C H t d := by
  have low : Unary (M:=M) (fun d => ∃ y, Picked (G:=G) H t d y ∧ Ancestor f x y) := by
    intro _ _ _ a
    refine exR ?_
    exact fun _ r _ y => (((Real.const t).pair G (real (r.real a))).edge G
      ((Real.const _).pair G (real y)) (Term.const _)).and (ancestorLow f x y)
  obtain ⟨Y,e⟩ := unary_family G.low (P:=fun d => ∃ y, Picked (G:=G) H t d y ∧ Ancestor f x y) low
  obtain ⟨z,⟨a,ha,q⟩,link⟩ := start
  obtain ⟨b,hb,y,least⟩ := (namesPaid W).wf Y ⟨a,ha,(e _).mpr ⟨z,q,link⟩⟩
  obtain ⟨r,chosen,anc⟩ := (e _).mp y
  obtain ⟨adm,u,p,i,rfl⟩ := (read h ht hb r).mp chosen
  have m := p.1.1 i
  refine ⟨_,_,hb,chosen,anc,m.2,adm.resolve_left ?_⟩
  rintro ⟨⟨v,tok,rfl,_,family⟩,_⟩
  obtain ⟨j,_,_,_,_,_,_,_,_,_,_,_,get⟩ := originAt facts c m.1.1 m.2
  obtain ⟨d,s,hd,lt,w,sel⟩ := family j
  exact least _ hd lt ((e _).mpr ⟨s,sel,anc.trans (get _ w)⟩)

local notation "P₀" => price f W F w

theorem initialPrice (facts : Facts M) (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P₀) H) (ht : (old G).has t)
    (start : ∃ y, InUnion W H t y ∧ Ancestor f x y)
    (first : FirstPool W F f C H t b) (pick : Chosen G P₀ (Row W F f C H t b) v) :
    ∃ j, Ancestor f x (G.col v j) ∧ cost f x < cost f (G.col v j) ∧ (P₀).lt x (G.col v j) := by
  obtain ⟨a,y,ha,py,anc,tag,init⟩ := initialAncestor facts c h ht start
  have hb := (memHead W F f c (pick.1.1 G.zero).1.1 (pick.1.1 G.zero).2).2
  rcases (namesPaid W).order.tri _ _ ha hb with l|rfl|l
  · obtain ⟨_,z,r,_⟩ := (read h ht ha y).mp py
    exact (first _ ha l ⟨z,r.1⟩).elim
  · obtain ⟨j,rfl,e,v'⟩ := senderAt facts c h ht ⟨a,ha,py⟩ tag pick anc
    exact ⟨j,anc,e,v'⟩
  exact (init _ hb l ⟨v,pick.1⟩).elim

theorem absentFirst (W : Window G) (F : M.F) (f : Frame path R) (C H : M.F)
    (s : M.R) : FirstPool W F f C H s (absent G) := by
  rintro d _ (⟨_,r|r⟩|⟨_,r,_⟩)
  · exact (notAbsent W r rfl).elim
  · exact (r.1 rfl).elim
  exact (notAbsent W r rfl).elim

/-- If the least attained label is also the initial bad label (in particular
if it is absent), every hit admits a strict price comparison. -/
theorem initialHit (facts : Facts M) (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P₀) H) {k : M.N}
    (family : Family W H (event G (R.S k) false) q)
    (oldPick : Chosen G P₀ (Row W F f C H (event G k true) (stamp G (G.pair q tok))) u)
    (hit : Hit f (event G (R.S k) false) u b)
    (init : b = absent G ∨ FirstPool W F f C H (event G (R.S k) false) b)
    (pick : Chosen G P₀ (Row W F f C H (event G (R.S k) false) b) v) :
    ∃ i j, let r := G.col u i
           let a := G.col v j
           Tag f r (R5TRBooks.pos f (event G (R.S k) false) r) b ∧
           Ancestor f r a ∧ cost f r < cost f a ∧ (P₀).lt r a := by
  obtain ⟨i,tag⟩ := hit
  have d := oldPick.1.1 i
  have start := selectedParent facts c d.1.1 d.2 family
  obtain ⟨j,u'⟩ := initialPrice facts c h (here G _ _) start
    (init.elim (fun e => e.symm ▸ absentFirst W F f C H _) id) pick
  exact ⟨i,j,tag,u'⟩

end
end R5TRPrice
