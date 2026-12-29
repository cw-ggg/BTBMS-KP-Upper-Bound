import R5KFairOneTestRecord

/-! 在原端点装回反射像。测试直接用原边，九次答辩费在支点下取得。 -/
set_option autoImplicit false
noncomputable section
namespace R5KFairOneTest.Keys
open R5KLowerGap R5KWorlds R5KFairLevels R5KFairCheckpoint BTBMS
open R5KFairCompile (OrderD Edge lower fee)
open R5KFairSpan (Segment segment)
open R5KFairBoundary (Floor)
open R5KLowerRestart.FairRun (X)
open R5KFairLevels (O)
open OmegaY.PTO.Gap Ordinal
open NumF (excludes)
open scoped Classical
open R5KFairCompile (bank Inc)
open R5KFairBoundary
variable {Q P : Declared.Order} {i n : ℕ} {o : OrderD} {w : World} {ρ : Valuation}
  {S : List Key} {B : Body} {x : X} {α : O}

open R5KFairBoundary.FiniteKeys (emptyB)

/-- 原标记任意。重选估值、支撑与数表，保持端点、付款边和档位。 -/
theorem normalize {k : ℕ} (cap : n = k+22) (c : Core emptyB o ρ Q i 5 w)
    (m : x ∈ w.S) (e : Edge n x w.d.val) :
    ∃ j σ v, rank Q j ≤ rank Q i ∧ Packed o σ Q (k+16) j ∧
      v.d = w.d ∧ v.A = {j} ∧ x ∈ v.S ∧ Core emptyB o σ Q j 5 v := by
  letI := Q.full.wo
  obtain ⟨j,ji,vis,high,bot⟩ := earliest (Q:=Q) (d:=w.d) (n:=k+16)
    ⟨x,w.below x m,lower e (by omega)⟩ (c.lose i (member c.lose c.num))
  have z : Core emptyB o ρ Q j 5 (add w j) := by
    have loss : Lose o ρ (add w j) := by
      intro y a
      rcases Finset.mem_insert.mp a with rfl|b
      · exact high
      exact c.lose y b
    obtain ⟨y,a,p,r,_⟩ := holds.mp c.num
    exact ⟨loss,le_rfl,holds.mpr ⟨y,a,p,r,fun _ _ t _ => t.nums (Finset.mem_insert_self ..)⟩,
      H.carry c.bad (addKeep w j 14) (show 11 < 14 by decide)⟩
  let R := fun y => Visible o ρ Q (k+16) y ∧ rank Q y ≤ rank Q j
  obtain ⟨s,dom,le,packed⟩ := pack (R:=R) (i:=j) ⟨vis,le_rfl⟩ (fun _ a => a.1) (fun _ a => a.2)
  change Map Q Q at s
  have mj : s.dom j := dom.symm ▸ (show R j from ⟨vis,le_rfl⟩)
  obtain ⟨v,d,a,l,num,mx,reg,after⟩ := prepare (w:=add w j) (show k+21 < n by omega)
    m e (by omega) (S:=[]) trivial z
  have single : (s.world v).A = {s.map j} := by
    ext y
    rw [Finset.mem_singleton]
    constructor
    · intro t
      obtain ⟨b,h,rfl⟩ := Finset.mem_image.mp t
      obtain ⟨bv,bm⟩ := Finset.mem_filter.mp h
      have bj := (show R b from dom ▸ bm).2
      have lt : Inc o w.d < ρ b := by
        have u := l b bv
        rw [d] at u; exact u
      exact congrArg s.map ((typein_inj Q.full.lt).mp (bj.antisymm
        ((typein_le_typein _).mpr fun p => lt.not_ge (bot b p))))
    rintro rfl
    exact (s.mem mj).mpr (by rw [a]; exact Finset.mem_insert_self ..)
  refine ⟨s.map j,s.vals ρ,s.world v,le.trans ji,packed,d,single,mx,
    s.lose l,le_rfl,s.numSend mj l num,?_⟩
  have edge : Edge n x v.d.val := by rw [d]; exact e
  rw [holds]
  refine ⟨x,mx,reg 11 (by omega),lower edge (show 11 ≤ n by omega),?_⟩
  intro V g b lv y neg
  obtain ⟨t,p,loss₀,rfl⟩ := s.back l b lv
  by_cases ymem : ∃ j, s.dom j ∧ s.map j = y
  case neg =>
    refine Map.forced ?_ lv neg
    intro v' loss num _
    exact ymem (s.out loss (member loss num))
  obtain ⟨j₀,m₀,rfl⟩ := ymem
  let pred := fun r => s.dom r ∧ Q.full.lt r j₀
  have fail : At emptyB o ρ t false (Segment.reject pred j₀) :=
    s.pullNeg (a:=Segment.reject pred j₀) (a':=excludes Q (s.map j₀)) rfl
      (s.excludesSend m₀ (fun _ h => h)) loss₀ neg
  obtain ⟨core,cash⟩ := after p loss₀
  obtain ⟨u,h,_,ed,_⟩ := cash
  have price : (game emptyB o 5).pay (k+8) t :=
    ⟨u,h.1,by rw [show bank 5 (k+8) = k+21 by unfold bank; omega]; exact ed⟩
  have edgeAt : ∀ {v}, (game emptyB o 5).pay (k+3) v →
      ∃ y, y < v.d.val ∧ Edge (k+16) y v.d.val := by
    rintro v ⟨y,b,edge'⟩
    refine ⟨y,v.below _ b,?_⟩
    rw [show k+16 = bank 5 (k+3) by unfold bank; omega]; exact edge'
  obtain ⟨y',lt,visible,out⟩ := detect (n:=k+16) (k:=k) (Q:=Q) (j:=j₀) (T:=pred)
    (rules emptyB o le_rfl) edgeAt (by intro v p loss neg pos; exact Map.forced (a:=.test p) (fun _ => pos) loss neg)
    core.lose price core.bad fail
  exact out ⟨dom.symm ▸ (show R y' from ⟨visible,((typein_lt_typein _).mpr lt).le.trans
    (show R j₀ from dom ▸ m₀).2⟩),lt⟩

#print axioms normalize
end R5KFairOneTest.Keys
