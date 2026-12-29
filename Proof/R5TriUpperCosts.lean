import R5IblpStations

/-! 在原版 0302 的实际位置上保留阈值。使用上游的站、箭头、正事实和账簿。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
noncomputable section
namespace R5TriUpper
open GapStudy GapStudy.Station GapStudy.Refutation GapStudy.Refutation.Lineage
open GapStudy.ThreeSort.Arithmetic.Primitive IBLP IBLP.Shift IBLP.WF030
open R5IblpStations (local_rules)
abbrev geom := Position.geo 0
abbrev atlas := geom.atlas local_rules.start.ticks
abbrev sc := geom.scale
abbrev store (q : Presented) := atlas.store q
abbrev book (q : Presented) := (store q).ledger (local_rules.realize.moves q)
abbrev ext (q : Presented) := Storage.external (local_rules.realize.moves q) (atlas.external q)

def cost (b : ℕ) := 2*b+2

/-- 对上游 `Position.reserve` 和 `Geometry.Local.realize` 取出横移的实际成本。 -/
theorem horizontal (b : ℕ) (w : Position 0) (hw : cost b ≤ w.n) :
    ∃ u, ∃ _f : sc.G.Hom w u, b ≤ sc.pay u ∧ ∃ v, ∃ g : sc.G.Hom u v,
      b ≤ sc.pay v ∧ atlas.stored u v ∧ (lineages 0).Here (atlas.key u) (atlas.key v) ∧
      atlas.arc 0 (atlas.send g) := by
  unfold cost at hw
  have l : b ≤ w.n := by omega
  have e : b+1+b < w.n := by omega
  obtain ⟨a,r⟩ := w.advance_step (Nat.zero_lt_succ b) e
  have keep : geom.Retained (w.trim l) (w.advance e.le) := by
    intro u h
    apply r.retained
    change Position.Stored u (w.trim l) at h
    exact ⟨h.rank,h.place,h.localRows⟩
  have q : geom.SimpleStep (w.trim l) (w.advance e.le) := ⟨r.height,keep,r.edge⟩
  have y : Continues (0+1) w.loc (w.trim l).loc := Continues.refl _ _
  obtain ⟨g,j⟩ := q.strong
  exact ⟨w.trim l,⟨y.move,(w.keep_trim l).full le_rfl y⟩,le_rfl,
    w.advance e.le,g,le_rfl,w.stash l (Nat.lt_succ_self b) e,a,j⟩

/-- 任意已准请求均用同一横移阈值。 -/
theorem record (q : Presented) (b : ℕ) {w : Position 0} (p : atlas.stock.Request w)
    (a : atlas.rights.allowed 0 p) (l : cost b ≤ w.n)
    (z : ∀ ⦃v⦄ (f : sc.G.Hom w v), b ≤ sc.pay v →
      ¬atlas.rights.attack ((store q).pos v) (p.map f)) :
    ∃ v, ∃ g : sc.G.Hom w v, b ≤ sc.pay v ∧ (store q).pos v (p.public.map g) := by
  obtain ⟨u,f,c,v,g,t,r,o,d⟩ := horizontal b w l
  refine ⟨v,sc.G.comp f g,t,((store q).pos_iff _).mpr (.inr ⟨u,p.map f,?_,?_⟩)⟩
  · refine ⟨r,?_⟩
    rw [Supplies.Fact.map_comp,← Supplies.Request.public_map]
    exact Atlas.place (local_rules.realize.permit _ a) g o d
  intro x k n _
  have e := z (sc.G.comp f k) (c.trans n)
  rwa [Supplies.Request.map_comp] at e

/-- 深度 d 的门表需要 d+1 次横移。 -/
theorem mask (d b : ℕ) (w : Position 0) (l : cost^[d+1] b ≤ w.n)
    (a : (lineages 0).Env (atlas.key w)) :
    ∃ v, ∃ f : sc.G.Hom w v, b ≤ sc.pay v ∧ ∃ t, Mask.OK d t ((atlas.send f).env a) := by
  induction d generalizing w b with
  | zero =>
    obtain ⟨u,f,_,v,g,c,_,e,h⟩ := horizontal b w l
    refine ⟨v,sc.G.comp f g,c,?_⟩
    rw [Change.env_eq _ (atlas.comp _ _),Change.env_comp,Change.env_eq _ (atlas.local_id e h)]
    exact ⟨_,Mask.begin _ _⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply] at l
    obtain ⟨u,f,p,t,k⟩ := ih (cost b) w l a
    obtain ⟨v,r,_,y,m,c,_,e,h⟩ := horizontal b u p
    refine ⟨y,sc.G.comp (sc.G.comp f r) m,c,?_⟩
    rw [Change.env_eq _ (atlas.comp _ _),Change.env_comp,Change.env_eq _ (atlas.comp f r),
      Change.env_comp,Change.env_eq _ (atlas.local_id e h)]
    exact ⟨_,(k.move _).next e⟩

/-- `Station.Batch` 的位置同时支持任意长的数归纳。结论为一阶可写的形式。 -/
theorem through (q : Presented) (b : ℕ) {w : Position 0} (X : (book q).R.D w)
    (p : b < w.n) (h0 : (book q).lower.has (w:=w) 0 X)
    (hs : ∀ ⦃u⦄ (f : sc.G.Hom w u), b ≤ sc.pay u → (book q).Step ((book q).R.map f X))
    (n : ℕ) : ∃ z, ∃ k : sc.G.Hom w z, b ≤ sc.pay z ∧
      (book q).lower.has (w:=z) n ((book q).R.map k X) := by
  obtain ⟨Y,r,v,a⟩ := Position.roll_input (Nat.zero_lt_of_lt p)
  obtain ⟨E,h⟩ := r.repeat_all n
  let g := fun i => Position.group p h (n-i) (Nat.sub_le ..)
  have z := (r.strict n).trans_le v
  have e : w.first ≤ (w.B w.u).atN w.cap := w.path.track.le
    ((cell_mono le_rfl (Nat.zero_le _)).trans (Position.cap_le (Nat.zero_lt_of_lt p))) w.cap_before.le
  have y := a.trans (r.retained n ((Nat.sub_le _ 1).trans_lt (e.trans_lt r.far)))
  let t (i) := Position.group_move p h (i:=n-i) (Nat.sub_le ..)
  let f (i) : sc.G.Hom w (g i) :=
    ⟨(t i).move,(Position.keep w (g i) z.le (Position.group_first p h _) y).full z.le (t i)⟩
  have j (i) (l : i ≤ n) : ∃ u, ∃ k : sc.G.Hom (g i) u, b ≤ sc.pay u ∧
      (book q).lower.has (w:=u) i ((book q).R.map k ((book q).R.map (f i) X)) := by
    induction i with
    | zero => exact ⟨_,sc.G.unit _,le_rfl,(book q).lower.keep _ ((book q).lower.keep _ h0)⟩
    | succ i ih =>
      obtain ⟨u,k,c,d⟩ := ih (by omega)
      have m := hs (sc.G.comp (f i) k) c
      rw [Fibre.two] at m
      obtain ⟨u',k',s⟩ := m i d
      have st : Position.Stored (g (i+1)) (g i) ∧ Mark.same (g (i+1)).loc (g i).loc := by
        have r' : n-i = (n-(i+1))+1 := by omega
        dsimp only [g]
        simp only [r']
        exact Position.group_stash p h (by omega)
      obtain ⟨u'',k'',c',d'⟩ := local_rules.realize.restore q (f (i+1)) (f i) st.1 st.2
        (fun x a' => ((t (i+1)).unmoved x ⟨false,a'⟩).trans ((t i).unmoved x ⟨false,a'⟩).symm)
        (sc.G.comp k k') X (i+1)
      refine ⟨_,k'',c',Storage.carries _ _ d' ?_⟩
      rw [← Fibre.two] at s
      exact s
  obtain ⟨u,k,c,t'⟩ := j n le_rfl
  exact ⟨u,sc.G.comp (f n) k,c,by rwa [Fibre.two]⟩

/-- 与 `Operations.allocate` 一样，分配后任意新数均有读权。 -/
theorem makeN (k : ℕ) (p : Body) (b : ℕ) {w : Position 0} (a : atlas.stock.Args w)
    (l : b < w.n) : ∃ v, ∃ f : sc.G.Hom w v, b ≤ sc.pay v ∧ ∃ x : atlas.stock.R.D v,
    ∀ ⦃u⦄ (g : sc.G.Hom v u) (n : ℕ),
      atlas.rights.nums k p (atlas.stock.R.map g x)
        ((atlas.stock.act g (atlas.stock.act f a)).number n) := by
  obtain ⟨v,c,o,t,_⟩ := w.startAt l
  obtain ⟨f,j⟩ := t.strong
  have r : (lineages 0).Old (atlas.key w) (atlas.key v) := o
  refine ⟨v,f,c,named r k p a,?_⟩
  intro u g n
  have e : atlas.useN (w:=v) k p (named r k p a) (((atlas.send f).env a).number n) :=
    ⟨_,r,_,rfl,atlas.send f,j,n,rfl⟩
  exact local_rules.realize.sendN g e

/-- 对族输出，后来的任意实数名都可作为读入。 -/
theorem makeR (k : ℕ) (p : Body) (b : ℕ) {w : Position 0} (a : atlas.stock.Args w)
    (l : cost b ≤ w.n) : ∃ v, ∃ f : sc.G.Hom w v, b ≤ sc.pay v ∧ ∃ x : atlas.stock.F.D v,
    ∀ ⦃u⦄ (g : sc.G.Hom v u) (z : atlas.stock.R.D u),
      atlas.rights.sets k p (atlas.stock.F.map g x)
        ((atlas.stock.act g (atlas.stock.act f a)).real z) := by
  obtain ⟨v,f,_,z,j,q,_,o,t⟩ := horizontal b w l
  let d := (atlas.send f).env a
  refine ⟨z,sc.G.comp f j,q,named o k p d,?_⟩
  intro u g x
  obtain ⟨v,m,y⟩ := local_rules.realize.auth g (ahead o) (atlas.send j) t
  change atlas.useR (w:=u) k p ((atlas.send g).name (named o k p d))
    (((atlas.send g).env ((atlas.send (sc.G.comp f j)).env a)).real x)
  refine ⟨_,_,_,Change.named _ _ _ _ _,v,m,x,?_⟩
  rw [← Change.env_comp ((atlas.send g).sub (ahead o)) v,Change.env_eq _ y,Change.env_comp,
    Change.env_comp]
end R5TriUpper
