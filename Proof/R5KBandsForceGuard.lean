import R5KBandsForceLock

/- 由 CompDescend 与 CompTarget 的归纳式读出首票。询问关系 P 可以与被证明的 Q 不同。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsForce
open OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Comp OmegaY.PTO.Gap.Comp.Numeric
open OmegaY.PTO.Gap.Aux Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m n : ℕ} {R O W : Type} {D : Data K r m R O W} {P : ℕ → ℕ → Prop}
    {w : W} {v v' : Vals R O} {Q : Presentation} {M : Numeric D P}

def Guard (M : Numeric D P) (Q : Presentation) (w : W) (x : ℕ) :=
  ∀ u f, D.Push w u f → f.real M.outside = M.outside → M.Live true 24 u →
    ∀ y, Q.lt y x → M.ticket u y → False

theorem bar (a : M.Dual w v) (l : M.Live true 24 w)
    (ok : D.ok w v') (e : v'.real 0 = v.real 1)
    (p : D.has w true v' (premise (indexOf Q.index)))
    (y : ℕ) (lt : Q.lt y (v'.num 0)) (tk : M.ticket w y) : False := by
  have oy := M.write ok (M.num _ y) 1
  obtain ⟨_,_,z,j,b⟩ := l.univYes
    (p := arr (.atom (.test (indexOf Q.index) 1 0)) (mem 1)) ok p (M.num _ y)
  obtain ⟨_,_,c,k,h|h⟩ := j.arrYes (z.ok oy) b
  · refine k.loss (M.yes (.test _ _ _) ?_ (c.ok (z.ok oy)) (k.start 1).cost h)
    simpa [standard_order,Ren.act,put] using lt
  have m := z.trans c
  apply (a.move m).clash k _ h
  · simpa [put,Ren.act] using m.keep rfl _ tk
  simp [Ren.act,chain,put,e]


def Found (M : Numeric D P) (Q : Presentation) (n t : ℕ) :=
  ∃ u x, M.Live true (n+24) u ∧ M.ticket u t ∧ M.ticket u x ∧ Guard M Q u x

theorem find (a : M.Dual w v) (l : M.Live true (n+46) w)
    (ok : D.ok w v') (e : v'.real 0 = v.real 1)
    (p : D.has w false v' (progress (indexOf Q.index))) {t : ℕ} (tk : M.ticket w t) :
    Found M Q n t := by
  obtain ⟨_,_,z,j,x,hx,b⟩ := l.univNo
    (p := arr (premise (indexOf Q.index)) (mem 0)) ok p
  have ox := M.write (z.ok ok) hx 0
  obtain ⟨_,_,c,k,t,h⟩ := j.arrNo ox b
  have m := z.trans c
  obtain ⟨_,_,s,d,kt⟩ := (a.move m).make k (by simp [Ren.act,chain,put,e]) h
  have ms := m.trans s
  refine ⟨_,_,d,ms.keep rfl _ tk,kt,?_⟩
  intro u f push eq pay y lt ytk
  exact bar ((a.move ms).push push eq) pay
    (push.ok (s.ok (c.ok ox))) (by simp [Ren.act,chain,put,e])
    (push.has (s.ok (c.ok ox)) (s.has (c.ok ox) t)) y lt ytk

theorem viaInd (a : M.Dual w v) (l : M.Live true (n+61) w)
    (ok : D.ok w v') (p : D.has w true v' (induction (indexOf Q.index)))
    {x : ℕ} (tk : M.ticket w x) : Found M Q n x := by
  have name := M.read a.ok .set 1
  have ox := M.write ok name 0
  obtain ⟨_,_,z,j,b⟩ := l.univYes
    (p := arr (progress (indexOf Q.index)) total) ok p name
  obtain ⟨_,_,c,k,h|h⟩ := j.arrYes (z.ok ox) b
  · exact find (a.move (z.trans c)) k (c.ok (z.ok ox))
      (congrArg (chain _ _).real (by simp [put,Comp.get])) h ((z.trans c).keep rfl _ tk)
  have m := z.trans c
  obtain ⟨_,_,s,d,t⟩ := k.univYes (p := mem 0) (m.ok ox) h (M.num _ x)
  have ms := m.trans s
  refine ((a.move ms).clash (d.lower (by omega)) ?_ t ?_).elim
  · simp [Ren.act,chain,put,Comp.get]
  simpa [Ren.act,put] using ms.keep rfl _ tk

theorem guarded (M : Numeric D P) (n : ℕ) (comp : D.supplies (F.compre 0 1 (F.atom (.mem 0 0)).neg))
    (d : D.contradiction (Aux.target Q)) :
    ∃ k, ∀ w v x, D.pay k w → D.ok w v → M.ticket w x → ¬D.win w → Found M Q n x := by
  obtain ⟨i,hi⟩ := d
  obtain ⟨j,hj⟩ := comp
  refine ⟨i+j+n+68,?_⟩
  intro w v x pay ok tk loss
  have l : M.Live true (i+j+n+68) w := ⟨pay,loss⟩
  have ov := M.sub ok (Env.read 0)
  obtain ⟨u,f,a,k,ti⟩ := l.force (p := induction (indexOf Q.index)) ov (by
    intro u f a k h
    apply hi u (f.act v) (M.lower (by omega) k.cost) (a.ok ok)
    simp only [Aux.target,List.mem_singleton]
    rintro _ rfl
    exact h)
  have vo := M.write (a.ok ok) (M.ext _ ) 0
  obtain ⟨_,g,c,r,y⟩ := k.force (p := F.ex .set 1 dual) vo (by
    intro t g c r h
    exact hj _ _ (M.lower (by omega) r.cost) (c.ok vo) h)
  obtain ⟨t,b,s,m,o,no,e⟩ := r.witness (c.ok vo) y
  have z : M.Dual t (put (b.act (g.act (put (f.act v) .set 0 M.outside))) .set 1 o) :=
    ⟨M.write (s.ok (c.ok vo)) no 1,by simp [put,Ren.act,c.stable rfl,s.stable rfl],e⟩
  exact viaInd z (m.lower (by omega)) (s.ok (c.ok (a.ok ov)))
    (s.has (c.ok (a.ok ov)) (c.has (a.ok ov) ti)) (((a.trans c).trans s).keep rfl _ tk)

end R5KBandsForce
