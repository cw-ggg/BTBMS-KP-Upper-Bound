import R5TriUpperCosts
import R5KTruthUpperRoot

/-! 从外部名字在给定站数的非空性读出准确的秩差和原图。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
noncomputable section
namespace R5TriUpper
open GapStudy GapStudy.Station GapStudy.Refutation GapStudy.Refutation.Lineage
open GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Arithmetic.Primitive
open IBLP IBLP.Shift IBLP.WF030 Ordinal
open R5IblpStations (local_rules G Q seat spec least)
open R5AdmissibleDomain (sizeS S)
open R5KTruthUpper (upperOrder order_exact)
open R5TRExtraComplete (globalWO perSeed)

abbrev B := R5AdmissibleDomain.B globalWO

/-- 从上界稿逐种子结论直接进入三类理论，含全域时钟。 -/
theorem source : B ≤ sizeS ∧ upperOrder.otp = sizeS + 1 ∧
    ∀ q : OmegaY.PTO.Gap.Declared.Order, derives S q ↔
      ∀ (M : ThreeSort.Model) (g : ThreeSort.Local.Ground M),
        RealClock.Scheme g → R5AdmissibleDomain.HasW g → WO M q :=
  ⟨perSeed.bound,order_exact,R5AdmissibleDomain.derives_iff⟩

def marks (q : Presented) (w : Position 0) (n : ℕ) :=
  (book q).lower.has (w:=w) n ((ext q).E w)

def start (q : Presented) (d : ℕ) := ∃ w : Position 0, d ≤ w.n ∧ ∃ n, marks q w n

/-- 一次换层即够，输入阈值 b+1。 -/
theorem back (q : Presented) (b : ℕ) (w : Position 0) (l : b < w.n)
    (n : ℕ) (h : marks q w n) :
    ∃ v : Position 0, Nonempty (sc.G.Hom w v) ∧ b ≤ v.n ∧
      ∃ j, marks q v j ∧ q.relation j n := by
  obtain ⟨v,c,_,t,s⟩ := w.startAt l
  obtain ⟨f,_⟩ := t.strong
  obtain ⟨j,e,r⟩ := Answer.less q s (((ext q).correct w n).mp h)
  exact ⟨v,⟨f⟩,c,j,((ext q).correct v j).mpr e,r⟩

/-- 一致阈值 d 处有正事实，恰需严格超过最小图秩的后继。 -/
theorem start_iff (q : Presented) (d : ℕ) : start q d ↔ R (G d) + 1 < q.otp := by
  rw [← Order.succ_eq_add_one]
  constructor
  · rintro ⟨w,c,n,t⟩
    obtain ⟨e,l⟩ := ((ext q).correct w n).mp t
    letI := q.well
    exact (Order.succ_le_of_lt ((least w c).trans_lt l)).trans_lt
      (typein_lt_type (Answer.r q) ⟨n,e⟩)
  intro h
  obtain ⟨x,e⟩ := Answer.choose q h
  exact ⟨seat d,(spec d).1,x.val,((ext q).correct _ _).mpr
    ⟨x.property,(Order.lt_succ _).trans_eq e.symm⟩⟩

/-- 用可计算的实际展开表示界，零号展开单独读取。 -/
theorem location {q : Presented} {d : ℕ} (big : upperOrder.otp < q.otp)
    (h : ¬start q d) :
    B ≤ sizeS ∧ sizeS < R (G d) ∧ R (G d) ≤ R (expand Q d) ∧ R (expand Q d) < R Q := by
  have t := big.trans_le (not_lt.mp (mt (start_iff q d).mpr h))
  rw [order_exact,← Order.succ_eq_add_one,← Order.succ_eq_add_one] at t
  exact ⟨perSeed.bound,Order.succ_lt_succ_iff.mp t,R5IblpStations.bounded d⟩

/-- 取额外一个顶点后，整棵原受检树也放得下。 -/
theorem child {q : Presented} {d : ℕ} (big : upperOrder.otp < q.otp)
    (h : ¬start q (d+1)) :
    B < R (op Q (d+2)) ∧ upperOrder.otp ≤ R (op Q (d+2)) ∧ R (op Q (d+2)) < R Q := by
  obtain ⟨u,v,_,t⟩ := location big h
  have l := v.trans_le (R5IblpStations.actual_child d)
  rw [order_exact,← Order.succ_eq_add_one,expand_op (Seed.rolls 0).pos]
  rw [expand_op (Seed.rolls 0).pos] at l
  exact ⟨u.trans_lt l,Order.succ_le_of_lt l,t⟩

/-- 树上各真延长严格下降，头覆盖原谱，空根后还有一个点。
    此处只收取高度证书，与判定具体程序是否可证无关。 -/
theorem above_checked {c : R5AdmissibleRoot.Checker} {f : List ℕ → Ordinal.{0}}
    (a : R5AdmissibleRoot.Decreases c f) (u : R5AdmissibleRoot.Covers c (derives S))
    {q : Presented} (t : f [] + 1 < q.otp) : upperOrder.otp < q.otp := by
  have e : sizeS ≤ f [] := R5AdmissibleRoot.at_root a u
  rw [order_exact]
  exact (add_le_add_left e 1).trans_lt t

/-- 每个确由一级理论证明的本原呈示都不能在任意站数上标记。
    此定理自身没有提供有效的站数。 -/
theorem ceiling {q : Presented} (h : derives (ThreeSort.Tagged.T 1) q.declared) :
    ∃ d, ¬start q d := by
  have e : q.otp < R Q := Joint.finite_bound 0 q h
  obtain ⟨n,⟨t,_⟩,_⟩ := R5IblpStations.window _ e
  exact ⟨n,fun a => t.not_ge ((le_self_add.trans ((start_iff q n).mp a).le))⟩
end R5TriUpper
