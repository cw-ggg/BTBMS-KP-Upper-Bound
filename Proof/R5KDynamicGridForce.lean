import R5KDynamicGridProbe
import R5KCriticalPrice
import R5KFixedTestsPrice

/-! 任意合法高价键的格点乘积。这里只使用动态游戏的世界与否定标签。 -/
set_option autoImplicit false
noncomputable section
namespace R5KDynamicGrid
open R5KLowerGap R5KWorlds R5KVarySeed.Game R5KFixedTests R5KCritical BTBMS
open R5KFairCompile (OrderD Inc)
open R5KFairSpan (Segment segment)
open R5KLowerRestart.FairRun (X)
open R5KFairOneTest (Visible earliest pack Packed)
open OmegaY.PTO.Gap Ordinal
open scoped Classical
variable {Q : Declared.Order} {i n : ℕ} {p q : Key} {o : OrderD} {w : World} {ρ : Valuation}
  {B : Body} {x : X} {α β : O}

def Bound (o : OrderD) (q : Key) (α : O) := ∀ ⦃B ρ Q i w x⦄, Core B o ρ Q i 5 w →
  x ∈ w.S → Paid q x w.d.val → α ≤ rank Q i

theorem ofForce (h : Force q α) : Bound o q α := by
  intro B ρ Q i w x c m e
  let v := { w with L := insert q w.L }
  have keep : Keep w v 14 id :=
    ⟨⟨fun r => r.1,fun _ _ l => l,fun _ => le_rfl,Finset.Subset.refl _,Finset.subset_insert ..,
      fun _ _ _ u => u⟩,fun _ _ _ u => u⟩
  have bad : Bad B o ρ Q i [q] :=
    ⟨v,⟨c.lose,c.len,H.carry c.num keep (show 1 < 14 by decide),H.carry c.bad keep
      (show 11 < 14 by decide)⟩,x,whole (w:=v) m,Finset.mem_insert_self ..,e,trivial⟩
  have low : Earn B o ρ Q [] 0 := fun _ _ => bot_le
  simpa using h.add low i bad

/-- 可在同一键上带回任意尾链。 -/
theorem toForce (v : Valid q) (cap : J 16 < q) (a : Bound o q α) : Force q α := by
  refine ⟨v,?_⟩
  intro B o' ρ Q S d earn i bad
  letI := Q.full.wo
  have lo := earn i (reset bad (rung (by decide : 14 ≤ 16)) cap 0)
  by_contra! lt
  have small : rank Q i - d < α := by
    apply (isNormal_add_right d).strictMono.lt_iff_lt.mp
    rwa [Ordinal.add_sub_cancel_of_le lo]
  obtain ⟨j,e⟩ := typein_surj Q.full.lt ((Ordinal.sub_le_self _ d).trans_lt (typein_lt_type Q.full.lt i))
  change rank Q j = rank Q i - d at e
  obtain ⟨s,mi,le,dom⟩ := segment i lo e.ge
  obtain ⟨w,c,x,m,_,ed,tail⟩ := bad
  rcases inspect cap le_rfl (legalJ _) c m.1 ed tail s mi with ⟨u,r,_,mx,k⟩ | ⟨z,y,_,mz,l,nm,t,f,_⟩
  · exact small.not_ge ((a k mx (by change Paid q x u.d.val; rwa [r])).trans (le.trans_eq e))
  obtain ⟨h,b⟩ := registered t f c
  have by' : Bad B o' ρ Q y (J 16::S) := ⟨_,b,h.2.2.2⟩
  exact nm ((dom y).mpr ⟨earn _ (reset by' (rung le_rfl) (prices (by decide)) 0),
    ((typein_lt_typein Q.full.lt).mpr l).le.trans ((dom z).mp mz).2⟩)

theorem exactFloor (cap : 17 ≤ n) : Floor o n α ↔ Force (J n) α := by
  constructor
  · intro h
    exact toForce (o:=o) (rung (by omega)) (prices (by omega)) fun B ρ _ _ w x c m e =>
      h ⟨B,ρ,w,c,x,m,e⟩
  exact fun h _ _ => floor h

/-- 原标记任意。重选估值、支撑与数表，保持端点、付款边和档位。 -/
theorem normalize (cap : J 16 < q) (c : Core B o ρ Q i 5 w)
    (m : x ∈ w.S) (e : Paid q x w.d.val) :
    ∃ j σ v, rank Q j ≤ rank Q i ∧ Packed o σ Q 16 j ∧
      v.d = w.d ∧ v.A = {j} ∧ x ∈ v.S ∧ Core B o σ Q j 5 v := by
  letI := Q.full.wo
  obtain ⟨j,ji,vis,high,bot⟩ := earliest (Q:=Q) (d:=w.d) (n:=16)
    ⟨x,w.below x m,edge_iff.mp (rungPay e cap.le)⟩ (c.lose i (member c.lose c.num))
  have z : Core B o ρ Q j 5 (add w j) := by
    have loss : Lose o ρ (add w j) := by
      intro y a
      rcases Finset.mem_insert.mp a with rfl|b
      · exact high
      exact c.lose y b
    obtain ⟨y,a,p,r,_⟩ := holds.mp c.num
    exact ⟨loss,le_rfl,holds.mpr ⟨y,a,p,r,fun _ _ t _ => t.nums (Finset.mem_insert_self ..)⟩,
      H.carry c.bad (addKeep w j 14) (show 11 < 14 by decide)⟩
  let R := fun y => Visible o ρ Q 16 y ∧ rank Q y ≤ rank Q j
  obtain ⟨s,dom,le,packed⟩ := pack (R:=R) (i:=j) ⟨vis,le_rfl⟩ (fun _ a => a.1) (fun _ a => a.2)
  change Map Q Q at s
  have mj : s.dom j := dom.symm ▸ (show R j from ⟨vis,le_rfl⟩)
  rcases inspect cap le_rfl (legalJ _) z m e (S:=[]) trivial s mj with
    ⟨v,d,a,mx,k⟩ | ⟨b,y,u,mb,l,out,r,f,_⟩
  case inr =>
    obtain ⟨t,h,_,ed,_⟩ := r.2.2.2
    exact (out (dom.symm ▸ (show R y from ⟨⟨u.d,⟨t,h.2,edge_iff.mp ed⟩,f⟩,
      ((typein_lt_typein _).mpr l).le.trans (show R b from dom ▸ mb).2⟩))).elim
  have single : (s.world v).A = {s.map j} := by
    ext y
    rw [Finset.mem_singleton]
    constructor
    · intro t
      obtain ⟨b,h,rfl⟩ := Finset.mem_image.mp t
      obtain ⟨bv,bm⟩ := Finset.mem_filter.mp h
      have bj := (show R b from dom ▸ bm).2
      have lt : Inc o w.d < ρ b := by
        exact z.lose b (a ▸ bv)
      exact congrArg s.map ((typein_inj Q.full.lt).mp (bj.antisymm
        ((typein_le_typein _).mpr fun p => lt.not_ge (bot b p))))
    rintro rfl
    exact (s.mem mj).mpr (by rw [a]; exact Finset.mem_insert_self ..)
  exact ⟨_,_,s.world v,le.trans ji,packed,d,single,mx,k⟩

theorem fan (cap : J 16 < p) (c : Core B o ρ Q i 5 w)
    (m : x ∈ w.S) (e : Paid p x w.d.val) (a : Bound o p β) :
    Spread Q i β (fun y => ∃ u, Road o ρ w (J 16) [] u 0 ∧ First o ρ Q u.d y) := by
  apply spread
  intro s mi last cover
  rcases inspect cap le_rfl (legalJ _) c m e (S:=[]) trivial s mi with
    ⟨u,d,_,mx,k⟩ | ⟨j,y,u,mj,l,out,r,f,_⟩
  · exact a k mx (by change Paid p x u.d.val; rwa [d])
  letI := Q.full.wo
  have yi := (typein_lt_typein Q.full.lt).mp (((typein_lt_typein _).mpr l).trans_le (last _ mj))
  exact (out (cover y yi ⟨_,r,f⟩)).elim

/-- 在任意高键上保留高档下界，左乘严格较低的合法键下界。 -/
theorem product (cap : J 16 < p) (lt : p < q) (leg : Legal p) (pos : 0 < β)
    (high : Bound o q α) (low : Bound o p β) : Bound o q (β * α) := by
  intro B ρ Q i w x c m e
  letI := Q.full.wo
  obtain ⟨j,σ,v,le,packed,d,_,mx,k⟩ := normalize (cap.trans lt) c m e
  apply le_trans _ le
  apply absorb pos
  apply spread
  intro s mj last cover
  have edge : Paid q x v.d.val := by rwa [d]
  rcases inspect lt cap.le leg k mx edge (S:=[]) trivial s mj with
    ⟨u,du,_,mu,h⟩ | ⟨b,y,u,mb,l,_,r,f,tag⟩
  · exact high h mu (by change Paid q x u.d.val; rwa [du])
  obtain ⟨t,c'⟩ := registered r f k
  obtain ⟨x',m',_,e',_⟩ := t.2.2.2
  obtain ⟨z,a,⟨w',road,first⟩,za,ay,grid⟩ := touches pos (fan cap c' m'.1 e' low)
  have ab := ay.trans_lt ((typein_lt_typein Q.full.lt).mpr l)
  have aj := ab.trans_le (last b mb)
  have inside := cover a ((typein_lt_typein _).mp aj) grid
  obtain ⟨_,g⟩ := road.1
  have keep := chain (addKeep u y 16) g le_rfl
  obtain ⟨x'',m'',_,ed,_⟩ := road.2.2.2
  have cash : Pay w' 16 := ⟨x'',m''.1,ed⟩
  exact (ban (T:=fun a => s.dom a ∧ Q.full.lt a b) (y:=a) (rules B o le_rfl)
    road.2.2.1 cash (H.carry tag keep (show 5 < 16 by decide))
    (first.1.trans_le (increasing packed z a za aj.le))
    ⟨inside,(typein_lt_typein _).mp ab⟩).elim

theorem legal (h : Valid p) : Legal p := by
  obtain ⟨i,c⟩ := h.legal
  exact ⟨(prices.monotone (by decide : 0 ≤ 14)).trans h.floor,i,c,
    .inr ((prices.monotone (by decide : 1 ≤ 14)).trans h.floor)⟩

theorem power (o : OrderD) (cap : J 16 < p) (lt : p < q) (v : Valid q) (pos : 1 < β)
    (f : Force p β) : Force q (β ^ omega0) := by
  apply toForce (o:=o) v (cap.trans lt)
  have low (k : ℕ) : Bound o q (β ^ (k : O)) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero,opow_zero]
      intro B ρ Q i w x c m e
      obtain ⟨a,t⟩ := e
      obtain ⟨b,r,_⟩ := t.discount lt (legal f.toValid)
      exact pos.le.trans (ofForce f c m ⟨b,r⟩)
    | succ k ih =>
      rw [R5KFairCompile.castNext,opow_succ,commuteNat]
      exact product cap lt (legal f.toValid) (one_pos.trans pos) ih (ofForce f)
  exact fun _ _ _ _ _ _ c m e => powers pos (fun k => low k c m e)

#print axioms exactFloor
#print axioms normalize
#print axioms product
#print axioms power
end R5KDynamicGrid
