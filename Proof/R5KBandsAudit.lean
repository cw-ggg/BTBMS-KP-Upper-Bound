import R5KBandsAuditGraph
import R5KBandsAuditPower
import R5KPriceRanksSource
set_option autoImplicit false
noncomputable section
namespace R5KBandsAudit
open Ordinal R5KLowerRestart R5KLowerRestart.FairRun R5KFullRoute OmegaY.PTO Gap
open GapStudy.Separation OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second
open OmegaY.Expansion Dynamics
open R5KPriceRanks (Single Adaptive Skip capacity total)
variable {Q : Declared.Order}

abbrev W := @type GeneratedExpr (fun s t => List.Lex (· < ·) s.val.val t.val.val)
  omegaY_generated_isWellOrder
abbrev pos (o : OrderD) := @typein D (· < ·) o

theorem audit (o : IsWellOrder (Set.Iio FairRun.route.last) (· < ·)) :
    IsWellOrder R5KLowerRestart.Price (· < ·) ∧ total ≤ mu 1 1 ∧
    @type (Set.Ioo Price.mark Price.top) (· < ·) (by letI := R5KPriceRanks.full.1; infer_instance) < alpha ∧
    alpha < W ∧ W < sSup {a : Ordinal.{0} | ∃ Q : Declared.Order,
      Derives (Readback.thin ∅) (insert Schema.lMarker Schema.K) (Original.wo Q) ∧ Q.otp = a} ∧
    W < @type (Set.Iio FairRun.route.last) (· < ·) o ∧
    (Handles Q ↔ @type {x // Descent.inside standard Q.dom x}
      (fun x y => standard Q.rel x.val y.val) Q.wo ≤ mass o) :=
  ⟨R5KPriceRanks.full.1,R5KPriceRanks.full.2 _,R5KPriceRanks.cap_lt,R5KIndexedHost.belowOmega,
    R5KStrictAudit.endpoints,R5KPriceRanks.Moving.highMass o,R5KFullRoute.exact o⟩

theorem large : omega0 < W := R5KIndexedHost.omegaLt.trans R5KIndexedHost.belowOmega

theorem gain (o : OrderD) : ∃ x y : D, x < y ∧ y < graph.a ∧
    graph.edge (R5KLowerGap.J 1) x.val y.val ∧ W ^ W < pos o x := by
  letI := o
  obtain ⟨x,y,l,t,e⟩ := graph.pair 1
  obtain ⟨z,b,g⟩ := graph.reflect 0 e (R5KLowerGap.between 1).1 (R5KLowerGap.prices (by decide))
  let u : D := ⟨z,b.trans x.property⟩
  have h : W < pos o x := (common o (x:=u) (y:=x) g).1.trans_lt ((typein_lt_typein _).mpr b)
  have r := (common o (x:=x) (y:=y) (Route.weaken (P:=FairRun.route) e (Price.rung_fits 0 0)
    (R5KLowerGap.between 0).1 (R5KLowerGap.prices (by decide : 0 < 1)).le)).2
  have m := isPrincipal_mul_omega0_opow_opow (pos o x)
  change omega0 ^ pos o x = pos o x at r
  rw [r,r] at m
  refine ⟨x,y,l,t,e,(opow_le_opow_left W (isNormal_opow one_lt_omega0).strictMono.le_apply).trans_lt ?_⟩
  rw [← opow_mul]
  exact ((isNormal_opow one_lt_omega0).strictMono (m h h)).trans_eq r

theorem high (o : OrderD) : W ^ W < mass o := by
  letI := o
  obtain ⟨x,_,_,_,_,l⟩ := gain o
  exact l.trans (typein_lt_type _ x)

theorem handles (h : Q.otp ≤ W ^ W) : Handles Q :=
  R5KPriceRanks.handles_iff.mpr fun o => (h.trans_lt (high o)).le

theorem limitK : W ^ omega0 ≤ κ := by
  apply le_of_forall_lt
  intro x l
  have norm := isNormal_opow (one_lt_omega0.trans large)
  obtain ⟨b,t,r⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).mp l
  obtain ⟨n,rfl⟩ := lt_omega0.mp t
  obtain ⟨A,_,_,u,v⟩ := Power.host n
  rw [← opow_natCast] at u
  exact ((r.trans (norm.strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self n)))).trans u).trans v

theorem same_type (h : W ≤ Q.otp) : Q.full.otp = Q.otp := by
  have u : omega0 < omega0 ^ (omega0 : Ordinal.{0}) := by
    simpa using (isNormal_opow one_lt_omega0).strictMono one_lt_omega0
  have l := ((R5KIndexedHost.opowLt R5KIndexedHost.omegaLt R5KIndexedHost.omegaLt).trans
    R5KIndexedHost.belowOmega).le.trans h
  have s : omega0 + Q.otp = Q.otp := by
    calc
      _ = omega0 + (omega0 ^ omega0 + (Q.otp - omega0 ^ omega0)) := by rw [Ordinal.add_sub_cancel_of_le l]
      _ = Q.otp := by rw [← add_assoc,(isPrincipal_add_omega0_opow _).add_eq_right u,Ordinal.add_sub_cancel_of_le l]
  exact le_antisymm ((R5KFairLevels.padding Q).trans_eq s) Q.bound

/-- 行按原图的实际点实现，且对每次更小请求都有一串真 Job。 -/
def Named (o : OrderD) (Q : Declared.Order) := ∃ f : Row Q → D,
    (∀ i, pos o (f i) = R5KFullRoute.rank Q i) ∧ (∀ i j, f i < f j ↔ Prior Q i j) ∧
    ∀ i (s : ℕ), (f i).val.born ≤ s → ∀ j, Prior Q j i → ∃ t, (f j).val.born ≤ t ∧
      Drop (FairRun.route.graph s) (FairRun.route.pos (f i).val s)
        (FairRun.route.graph t) (FairRun.route.pos (f j).val t)

theorem named (o : OrderD) (h : Handles Q) : Named o Q := by
  letI := o
  letI := Q.wo
  have k := (R5KFullRoute.exact o).mp h
  choose f u using fun i : Row Q => typein_surj ((· < ·) : D → D → Prop)
    ((typein_lt_type (Prior Q) i).trans_le k)
  have b (i j : Row Q) : f i < f j ↔ Prior Q i j := by
    rw [← typein_lt_typein ((· < ·) : D → D → Prop),u,u,typein_lt_typein]
  exact ⟨f,u,b,fun i _ l j e => reply l (y:=(f j).val) ((b j i).mpr e)⟩

def Witness (Q : Declared.Order) : Prop := SourceTree Q ∧ Handles Q ∧
    (∀ o : OrderD, Named o Q) ∧ Q.full.otp = Q.otp ∧
    (¬∃ f : Row Q → R5KLowerRestart.Price, ∀ {x y}, Prior Q x y → f x < f y) ∧
    ¬∃ n, Skip Q n

theorem witness (s : SourceTree Q) (h : W ≤ Q.otp) (p : Handles Q) : Witness Q :=
  ⟨s,p,fun o => named o p,same_type h,R5KPriceRanks.exhausted (R5KIndexedHost.belowOmega.le.trans h)⟩

theorem family (n : ℕ) : ∃ B : Presentation, NoSearch B.index ∧ SourceTree (Declared.ofFull B) ∧
    W ^ (n+2) < B.otp ∧ B.otp < κ ∧
    ∀ a : Ordinal.{0}, W ≤ a → a ≤ W ^ (n+2) →
      ∃ Q, Slice (Declared.ofFull B) Q ∧ Q.rel = indexOf B.index ∧ Q.otp = a ∧ Witness Q := by
  obtain ⟨B,t,p,h,l⟩ := Power.host (n+1)
  refine ⟨B,t,source p,h,l,?_⟩
  intro a low up
  obtain ⟨Q,q,e⟩ := slice p ((up.trans_lt h).trans_eq (R5KStrictAudit.full_eq B).symm)
  have g : Q.otp ≤ W ^ W := by
    rw [e]
    rw [← opow_natCast] at up
    exact up.trans (opow_le_opow_right (omega0_pos.trans large) ((natCast_lt_omega0 _).trans large).le)
  exact ⟨Q,q,q.1,e,witness q.2.1 (low.trans_eq e.symm) (handles g)⟩

theorem interval {a : Ordinal.{0}} (low : W ≤ a) (h : a < W ^ omega0) :
    ∃ Q, Q.otp = a ∧ Witness Q := by
  obtain ⟨Q,p,e⟩ := R5KFairBoundary.spectrum (h.trans_le limitK)
  have g := (isNormal_opow (one_lt_omega0.trans large)).strictMono large
  exact ⟨Q,e,witness (source p) (low.trans_eq e.symm) (handles (e.trans_lt (h.trans g)).le)⟩

theorem square : W < W * W ∧ ∃ Q, Q.otp = W * W ∧ Witness Q := by
  have l : W < W * W := by
    simpa using (isNormal_mul_right (omega0_pos.trans large)).strictMono (one_lt_omega0.trans large)
  obtain ⟨_,_,_,_,_,s⟩ := family 0
  obtain ⟨Q,_,_,e,w⟩ := s (W * W) l.le (by simp [pow_succ])
  exact ⟨l,Q,e,w⟩

/-- 所有合法 Job 都能在任意晚的阶段按实际重标执行。 -/
theorem jobs (s u : ℕ) (J : Job) (v : J.Valid (FairRun.route.graph s)) :
    ∃ t, s ≤ t ∧ u ≤ t ∧ (FairRun.route.step t).job = J.map (FairRun.route.carry s t) :=
  fair.serve v u

/-- 原始 a 在每一阶段紧邻末槽，D 中不存在更大的点。 -/
theorem greatest (x : D) : x ≤ graph.a := by
  have h := FairRun.route.node_spec (s:=0) (a:=0) (by decide)
  have born : a.born = 0 := Nat.eq_zero_of_le_zero h.1
  have gap (t : ℕ) : FairRun.route.pos a t + 1 = FairRun.route.pos FairRun.b t := by
    induction t with
    | zero => exact congrArg Nat.succ h.2
    | succ t ih =>
      have lt := (FairRun.route.step t).lt
      have bd := (FairRun.route.step t).bound
      have mx : FairRun.route.pos FairRun.b t + 1 = (FairRun.route.graph t).width := FairRun.route.max_at t
      rw [Route.next (show a.born ≤ t by omega),Route.next (show FairRun.b.born ≤ t from Nat.zero_le _),
        Turn.old,QB.shift,QB.shift,if_pos (by omega),if_pos (by omega)]
      omega
  let t := x.val.born
  have k := (Route.lt_at (a:=x.val) (b:=FairRun.b) (t:=t) le_rfl (Nat.zero_le _)).mp x.property
  change x.val ≤ a
  apply not_lt.mp
  rw [Route.lt_at (t:=t) (by omega) le_rfl]
  exact Nat.not_lt.mpr (Nat.le_of_lt_succ (k.trans_eq (gap t).symm))

theorem top (o : OrderD) : mass o = Order.succ (pos o graph.a) := by
  letI := o
  refine le_antisymm ?_ (Order.succ_le_iff.mpr (typein_lt_type _ graph.a))
  apply le_of_forall_lt
  intro x l
  obtain ⟨i,rfl⟩ := typein_surj ((· < ·) : D → D → Prop) l
  exact Order.lt_succ_of_le ((typein_le_typein _).mpr (greatest i).not_gt)

/-- 反例以原图 M 是否落在 K 谱内为条件。 -/
theorem boundary (o : OrderD) (h : mass o < κ) : ∃ Q : Declared.Order, Q.otp = mass o ∧
    Witness Q ∧ ¬graph.Script o Q ∧ ∃ f : Prior Q ≃r ((· < ·) : D → D → Prop),
      ∃ i, f i = graph.a ∧ R5KFullRoute.rank Q i = pos o graph.a := by
  letI := o
  obtain ⟨Q,p,e⟩ := R5KFairBoundary.spectrum h
  letI := Q.wo
  obtain ⟨f⟩ := type_eq.mp e
  have w := witness (source p) ((R5KPriceRanks.Moving.highMass o).trans_eq e.symm).le
    ((R5KFullRoute.exact o).mpr e.le)
  refine ⟨Q,e,w,fun s => e.not_lt (script_lt s),f,f.symm graph.a,f.apply_symm_apply _,?_⟩
  exact typein_apply f.symm.toInitialSeg graph.a

theorem atCut (ac : Acc BTBMS.Std.lt R5KLowerGap.tip) :
    W ^ W < mass (order ac) ∧ mass (order ac) + omega0 ≤ height ac cut ∧
      height ac cut < R5KLowerGap.rho ac :=
  ⟨high _,margin ac FairRun.route (order ac)⟩


/-- 每枚带键的低价最终都能在原图的同一条 J₀ 边上合法送出。 -/
theorem tickets {K : ℕ} {x y : D} {q : Tag K} (e : graph.edge (R5KLowerGap.J 0) x.val y.val)
    (h : Fits q x) (j : ℕ) :
    ∃ s, ∀ t ≥ s, let i := FairRun.route.pos x.val t
                  let u := FairRun.route.pos y.val t
                  ∃ p : Ticket 0 (i+1), fee j q = Route.roll (FairRun.route.node t) p.price ∧
                    Job.Valid (FairRun.route.graph t) ⟨i,u,Price.rung 0,[(i,p.price)]⟩ := by
  have a : FairRun.route.Edge x.val y.val (fun _ => R5KLowerGap.J 0) := e
  obtain ⟨r,k⟩ := a.eventually fair
  obtain ⟨s,b⟩ := legal (j:=j) h
  refine ⟨r+s,?_⟩
  intro t l
  obtain ⟨_,_,p,v,w⟩ := k t (by omega)
  obtain ⟨u,f,g,d⟩ := b t (by omega)
  have m := (roof j q (fun z => FairRun.route.pos z t)).trans (cap _)
  have eq : fee j q (fun z => FairRun.route.pos z t) = u.key := by
    rw [d]
    refine Eq.trans ((Certificate.scope f).eq (g := id) ?_) (unit _)
    exact fun _ l => (FairRun.route.node_spec (l.trans_le (v.bounds.1.trans v.bounds.2))).2
  let ticket : Ticket 0 (FairRun.route.pos x.val t+1) := ⟨u,f,g,eq.symm.trans_lt m⟩
  have paid : Paid (FairRun.route.graph t) (FairRun.route.pos x.val t) (FairRun.route.pos y.val t)
      (Price.rung 0) := by
    have price : Price.rung 0 = p := Price.ext (Route.eval v w)
    rwa [price]
  exact ⟨ticket,d,ticket.job le_rfl paid⟩

/-- 同码截段能有空声明域。此时全域补序与原比较不同。 -/
theorem empty_cut : ∃ Q, SourceTree Q ∧ Q.otp = 0 ∧ Q.full.otp = omega0 ∧ Handles Q := by
  obtain ⟨Q,p,e⟩ := R5KFairBoundary.spectrum ((omega0_pos.trans large).trans R5KStrictFinal.strict)
  letI := Q.wo
  letI := Q.full.wo
  have none (i) : ¬ Descent.inside standard Q.dom i := fun h =>
    (not_lt_of_ge bot_le) ((typein_lt_type (Prior Q) ⟨i,h⟩).trans_eq e)
  have iso : Q.full.lt ≃r ((· < ·) : ℕ → ℕ → Prop) :=
    ⟨Equiv.refl _,by
      intro x y
      change x < y ↔ Declared.padded standard Q.dom Q.rel x y
      rw [Declared.outside (none y),standard_less]
      exact ⟨fun l => ⟨none _,l⟩,And.right⟩⟩
  exact ⟨Q,source p,e,(type_eq.mpr ⟨iso⟩).trans type_nat_lt,handles (e.le.trans bot_le)⟩

theorem alternative (o : OrderD) : κ ≤ mass o ∨
    ∃ Q : Declared.Order, W ^ W < Q.otp ∧ Q.otp = mass o ∧ Witness Q ∧ ¬graph.Script o Q := by
  rcases le_or_gt κ (mass o) with l|l
  · exact .inl l
  obtain ⟨Q,e,w,n,_⟩ := boundary o l
  exact .inr ⟨Q,(high o).trans_eq e.symm,e,w,n⟩

#print axioms tickets
#print axioms empty_cut
#print axioms alternative
#print axioms audit
#print axioms gain
#print axioms handles
#print axioms family
#print axioms interval
#print axioms square
#print axioms top
#print axioms boundary
#print axioms atCut
end R5KBandsAudit
