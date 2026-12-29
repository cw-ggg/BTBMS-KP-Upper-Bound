import R5KCriticalOld
import R5KCriticalKeys

/-! 正后继倍数抽样。若每个被漏首数下方仍能展开整段，则较高档吸收较低档的左乘。 -/
set_option autoImplicit false
noncomputable section
namespace R5KCritical
open R5KLowerGap R5KWorlds R5KFairSpan OmegaY.PTO.Gap Ordinal
open R5KFairLevels (O)
open R5KFairCompile (OrderD)
variable {Q : Declared.Order} {i j y : ℕ} {β α : O} {o : OrderD} {ρ : Valuation}

def Grid (Q : Declared.Order) (β : O) (i : ℕ) := ∃ b : O, rank Q i = β * Order.succ b

/-- 一个 β 长的子列无法避开其上端以下全部正后继倍数的下闭包。 -/
theorem touches {P : ℕ → Prop} (b : 0 < β) (s : Spread Q y β P) :
    ∃ z a, P z ∧ rank Q z ≤ rank Q a ∧ rank Q a ≤ rank Q y ∧ Grid Q β a := by
  letI := Q.full.wo
  obtain ⟨f,t,h⟩ := s
  by_contra miss
  let γ := β * (rank Q y / β)
  have gy : γ ≤ rank Q y := Ordinal.mul_div_le ..
  have low (x : Set.Iio β) : γ ≤ rank Q (f x) := by
    by_contra! sm
    let k := rank Q (f x) / β
    have lt : k < rank Q y / β := (isNormal_mul_right b).strictMono.lt_iff_lt.mp
      ((Ordinal.mul_div_le ..).trans_lt sm)
    have l := ((isNormal_mul_right b).strictMono.monotone (Order.succ_le_iff.mpr lt)).trans gy
    obtain ⟨a,e⟩ := typein_surj Q.full.lt (l.trans_lt (typein_lt_type Q.full.lt y))
    exact miss ⟨_,a,(h x).2.2,(Ordinal.lt_mul_succ_div _ b.ne').le.trans_eq e.symm,
      e.trans_le l,k,e⟩
  have large (x : Set.Iio β) : γ + x.val ≤ rank Q (f x) := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_contra! l
      have lt : rank Q (f x) - γ < x.val := by
        apply (isNormal_add_right γ).strictMono.lt_iff_lt.mp
        rwa [Ordinal.add_sub_cancel_of_le (low x)]
      let u : Set.Iio β := ⟨_,lt.trans x.property⟩
      have l' : γ + (rank Q (f x) - γ) < rank Q (f x) := (ih u lt).trans_lt (t (show u < x from lt))
      rw [Ordinal.add_sub_cancel_of_le (low x)] at l'
      exact (lt_irrefl _ l')
  let v : Set.Iio β := ⟨_,Ordinal.mod_lt (rank Q y) b.ne'⟩
  have lt : β * (rank Q y / β) + rank Q y % β < rank Q y :=
    (large v).trans_lt ((typein_lt_typein _).mpr (h v).2.1)
  rw [Ordinal.div_add_mod] at lt
  exact lt_irrefl _ lt

theorem absorb (b : 0 < β) (s : Spread Q i α (Grid Q β)) : β * α ≤ rank Q i := by
  letI := Q.full.wo
  obtain ⟨f,t,h⟩ := s
  have low (x : Set.Iio α) : β * Order.succ x.val ≤ rank Q (f x) := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      obtain ⟨u,e⟩ := (h x).2.2
      rw [e]
      apply (isNormal_mul_right b).strictMono.monotone
      apply Order.succ_le_succ
      by_contra! l
      let y : Set.Iio α := ⟨u,l.trans x.property⟩
      exact (t (show y < x from l)).not_ge (e.le.trans (ih y l))
  by_contra! sm
  have lt : rank Q i / β < α := (isNormal_mul_right b).strictMono.lt_iff_lt.mp
    ((Ordinal.mul_div_le ..).trans_lt sm)
  let x : Set.Iio α := ⟨_,lt⟩
  exact (Ordinal.lt_mul_succ_div (rank Q i) b.ne').not_ge
    ((low x).trans ((typein_lt_typein _).mpr (h x).2.1).le)

/-- 若挑战标签保留至较低档，就不准在其排除范围内插入任何数。 -/
theorem ban {W : Type} {A : Arena R5KFairCompile.D W} {w : W} {T : ℕ → Prop}
    (r : A.Rules (R5KFairCompile.Inc o)) (l : A.losing (R5KFairCompile.Inc o) ρ w)
    (p : A.pay 3 w) (h : A.tag ρ w true (Segment.first T))
    (hi : R5KFairCompile.Inc o (A.endAt w) < ρ y) (m : T y) : False := by
  obtain ⟨_,a,u⟩ := r.insert l p y hi
  obtain ⟨_,b,g⟩ := r.useAll a.lose a.paid (a.keep h (show 2 ≤ 5 by decide)) y le_rfl (by decide)
  obtain ⟨_,c,n⟩ := r.accept b.lose b.paid (b.nums u)
  obtain ⟨_,d,t⟩ := r.useImp c.lose c.paid (c.keep g (show 1 ≤ 5 by decide)) n (show 1 ≤ 5 by decide)
  exact r.truth d.lose t m

def Increasing (Q : Declared.Order) (i : ℕ) (ρ : Valuation) :=
  ∀ x y, rank Q x ≤ rank Q y → rank Q y ≤ rank Q i → ρ x ≤ ρ y

variable {n q : ℕ}
namespace Old
open R5KFairCompile R5KFairAudit R5KFairSimultaneous
variable {w : World} 

theorem multiply (pos : 0 < β) (cap : 17 ≤ q) (lt : q < n)
    (c : Core emptyB o ρ Q i 5 w) (p : Pay w n) (inc : Increasing Q i ρ)
    (high : R5KFairSpan.Floor o n α) (low : R5KFairSpan.Floor o q β) : β * α ≤ rank Q i := by
  letI := Q.full.wo
  apply absorb pos
  apply spread
  intro s m last cover
  by_contra! small
  obtain ⟨j,y,v,mj,l,_,r,fst,tag⟩ := breach 0 lt (by omega) c p high s m small
  obtain ⟨t,c'⟩ := registered r fst c (by omega)
  obtain ⟨x,mx,_,e,_⟩ := t.2.2.2
  have p' : Pay (add v y) q := ⟨x,mx.1,e⟩
  obtain ⟨z,a,⟨u,road,first,_⟩,za,ay,grid⟩ := touches pos
    (fan 0 (q:=q-1) (by omega) (by omega) c' p' low)
  have aj := ay.trans_lt ((typein_lt_typein Q.full.lt).mpr l)
  have ai := aj.trans_le (last j mj)
  have inside := cover a ((typein_lt_typein _).mp ai) grid
  obtain ⟨_,k⟩ := road.1
  have keep := chain (addKeep v y (q-1)) k le_rfl
  obtain ⟨x',b,_,ed,_⟩ := road.2.2.2
  have cash : Pay u (q-1) := ⟨x',b.1,ed⟩
  exact ban (T:=fun a => s.dom a ∧ Q.full.lt a j) (y:=a) (rules emptyB o le_rfl)
    road.2.2.1 (cash.lower (show 16 ≤ q-1 by omega))
    (H.carry tag keep (show 5 < q-1 by omega)) (first.1.trans_le (inc z a za ai.le))
    ⟨inside,(typein_lt_typein _).mp aj⟩
end Old

namespace Keys
open R5KFairLevels
variable {w : World} {B : Body}

theorem multiply (pos : 0 < β) (cap : 17 ≤ q) (lt : q < n)
    (c : Core B o ρ Q i 5 w) (p : Pay w n) (inc : Increasing Q i ρ)
    (high : R5KFairBoundary.Floor o n α) (low : R5KFairBoundary.Floor o q β) : β * α ≤ rank Q i := by
  letI := Q.full.wo
  apply absorb pos
  apply spread
  intro s m last cover
  by_contra! small
  obtain ⟨j,y,v,mj,l,_,r,fst,tag⟩ := breach 0 lt (by omega) c p high s m small
  obtain ⟨t,c'⟩ := registered r fst c (by omega)
  obtain ⟨x,mx,_,e,_⟩ := t.2.2.2
  have p' : Pay (add v y) q := ⟨x,mx.1,e⟩
  obtain ⟨z,a,⟨u,road,first,_⟩,za,ay,grid⟩ := touches pos
    (fan 0 (q:=q-1) (by omega) (by omega) c' p' low)
  have aj := ay.trans_lt ((typein_lt_typein Q.full.lt).mpr l)
  have ai := aj.trans_le (last j mj)
  have inside := cover a ((typein_lt_typein _).mp ai) grid
  obtain ⟨_,k⟩ := road.1
  have keep := chain (addKeep v y (q-1)) k le_rfl
  obtain ⟨x',b,_,ed,_⟩ := road.2.2.2
  have cash : Pay u (q-1) := ⟨x',b.1,ed⟩
  exact ban (T:=fun a => s.dom a ∧ Q.full.lt a j) (y:=a) (rules B o le_rfl)
    road.2.2.1 (cash.lower (show 16 ≤ q-1 by omega))
    (H.carry tag keep (show 5 < q-1 by omega)) (first.1.trans_le (inc z a za ai.le))
    ⟨inside,(typein_lt_typein _).mp aj⟩
end Keys

end R5KCritical
