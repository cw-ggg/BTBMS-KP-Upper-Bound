import R5KUBMaps

/-! 通过无穷延伸的坏表传递归纳，只搬运原表已写下的值。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace R5KUB
open OneY.PairPTO OneY.PairPTO.ACA Calibration Geo Second
open scoped Classical

variable {k b e : ℕ} {N : Type} {W : ℕ → N → N → Prop} {Y Z : N → Prop}
section Internal
variable [LinearOrder N] [Zero N] {R : RawModel W}

theorem advance (a : Laws R e k b) (bad : Ad R.M Z)
    (step : ∀ x, ¬Z x → ∃ y, W e y x ∧ ¬Z y) (x : N) (h : ¬Z x) (t : N) :
    ∃ y, ¬Z y ∧ W e y x ∧ t < Raw.len R y := by
  have d : Ad R.M (fun i => ∃ y, ¬Z y ∧ W e y x ∧ i < Raw.len R y) :=
    R.M.ex (p:=fun i y => ¬Z y ∧ W e y x ∧ i < Raw.len R y) fun di dy =>
      (bad.neg.subst dy).and ((R.relation e dy (R.M.K x)).and (di.lt ((Raw.len_fn R).comp dy)))
  obtain ⟨y,r,p⟩ := step x h
  refine R.M.ind d ⟨y,p,r,(R.M.zero _).trans_lt (a.grow _ _ r)⟩ ?_ t
  rintro i ⟨v,n,l,m⟩
  obtain ⟨u,s,q⟩ := step v n
  exact ⟨u,q,a.trans _ _ _ s l,((R.M.next ..).mpr m).trans_lt (a.grow _ _ s)⟩

theorem byMap (a : Laws R e k b) (u : TI R.M (W b)) (bad : Ad R.M Z)
    (step : ∀ x, ¬Z x → ∃ y, W e y x ∧ ¬Z y) {z : N} (hz : ¬Z z)
    (p : Ad R.M Y) (prog : ∀ i, (∀ j, W k j i → Y j) → Y i) : ∀ i, Y i := by
  let ans (v : N) := ∀ x, ¬Z x → ∀ i, i < Raw.len R x → Raw.digit R x i = v → Y i
  have ad : Ad R.M ans := by
    apply R.M.all (p:=fun v x => ¬Z x → ∀ i, i < Raw.len R x → Raw.digit R x i = v → Y i)
    intro v x dv dx
    apply (bad.neg.subst dx).imp
    apply R.M.all (p:=fun j i => i < Raw.len R (x j) → Raw.digit R (x j) i = v j → Y i)
    intro j i dj di
    exact (di.lt ((Raw.len_fn R).comp (dx.comp dj))).imp
      (((Raw.digit_fn R (dx.comp dj) di).eq (dv.comp dj)).imp (p.subst di))
  have all : ∀ v, ans v := by
    apply u _ ad
    intro v ih x nx i m d
    apply prog i
    intro j l
    obtain ⟨t,r⟩ := a.limit _ _ l
    obtain ⟨y,ny,s,g⟩ := advance a bad step _ nx (max t j)
    have q := r y x s ((le_max_left ..).trans_lt g)
    rw [a.copy _ _ i s m,d] at q
    exact ih _ q y ny j ((le_max_right ..).trans_lt g) rfl
  intro i
  obtain ⟨x,n,_,l⟩ := advance a bad step z hz i
  exact all _ x n i l rfl
end Internal

variable {D : (N → Prop) → Prop}

theorem transfer [Nonempty N] (t : ModelOf numberTruth W D) (g : standard e = Extend k b)
    (a : ¬Induct D (W e)) (u : Induct D (W b)) : Induct D (W k) := by
  unfold Induct at a
  push Not at a
  obtain ⟨Z,hz,p,z,n⟩ := a
  have step (x) (l : ¬Z x) : ∃ y, W e y x ∧ ¬Z y := by
    by_contra! h
    exact l (p x h)
  intro Y hy prog
  obtain ⟨P,h,r,s,_⟩ := Second.join (t.transfer (fun _ => False)) t.base hz hy hy
  obtain ⟨O,ord,o,su,pred⟩ := (OmegaY.PTO.Sentence.raw_of_truth t).raw
  obtain ⟨lo,ze,R,eq⟩ := RawModel.of_raw O ord o su pred (t.ti_with h)
  have ti : TI R.M (W b) := by
    intro X hx
    rw [Ad,eq] at hx
    exact u _ (t.closed h hx)
  exact byMap (laws R (t.transfer P) g) ti (by rw [Ad,eq]; exact r) step n
    (by rw [Ad,eq]; exact s) prog

end R5KUB
