import R5NewLogicHigh
import R5NewStationModel

/-! 原程序与固定比较公式共用一套有限反驳出口。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5NewLogic
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Arithmetic.Primitive
open R5NewStation
open IBLP (expand op)
open GapStudy.Station IBLP.Shift Ordinal
open R5IblpStations (G Q increasing bounded actual_child)
open R5KTruthUpper (upperOrder order_exact)
open R5AdmissibleDomain (sizeS)
open R5TriUpper (B)

/-- 有限解释的存在，无满射或可数性要求。 -/
def Fragment (T : Theory) (d : ℕ) :=
  ∃ U : Type, ∃ R : Relations U, ∃ x : U, ∀ i ≤ d, (T i).holds R x []

def Fits (T : Theory) (q : Presented) :=
  ∀ d, (actual q).Base q → (∀ i ≤ d, (actual q).start i) → Fragment T d

def Decodes (T : Theory) (q : Presented) :=
  ∀ R : Relations Domain, (∀ i, (T i).holds R (fun _ => 0) []) →
    ∃ D : Table, D.Base q ∧ (∀ i, D.start i) ∧ Nonempty (Coding R (fun _ => 0) D)

def ReadsFormula (T : Theory) (p : Low) :=
  ∀ R : Relations Domain, (∀ i, (T i).holds R (fun _ => 0) []) →
    ∃ D : Table, D.Rules ∧ Reads D p ∧ (∀ i, D.start i) ∧ Nonempty (Coding R (fun _ => 0) D)

variable {T : Theory} {q : Presented} {d : ℕ}

theorem stops (a : Decodes T q) (e : Minima q) : ∃ i, Search.refuted T i = true := by
  apply Search.compact
  intro R s m
  obtain ⟨D,b,j,⟨c⟩⟩ := a R m
  exact from_program c s b e j

theorem stops_of_proof (a : Decodes T q) (e : derives (Tagged.T 1) q.declared) :
    ∃ i, Search.refuted T i = true :=
  stops a (fun M n l => ((level_WO 1 _).mp e M n l).2)

theorem stops_of_formula {p : Low} (a : ReadsFormula T p) (l : Refutation.Pure p)
    (e : Reflected (prevents p)) : ∃ i, Search.refuted T i = true := by
  apply Search.compact
  intro R s m
  obtain ⟨D,h,b,j,⟨c⟩⟩ := a R m
  exact from_min c s h l b e j

theorem ceiling (a : Fits T q) (e : Search.refuted T d = true) : q.otp ≤ R (G d) + 1 := by
  apply not_lt.mp
  intro l
  obtain ⟨b,t⟩ := (model_iff q d).mpr l
  obtain ⟨U,V,x,f⟩ := a d b t
  exact Search.sound e V x f

theorem exact_support (a : Fits T q) (e : Search.refuted T d = true)
    (b : upperOrder.otp < q.otp) : B ≤ sizeS ∧ sizeS < R (G d) ∧
      R (G d) ≤ R (expand Q d) ∧ R (expand Q d) < R Q :=
  R5TriUpper.location b (fun h => ((R5TriUpper.start_iff q d).mp h).not_ge (ceiling a e))

/-- 弱覆盖就能输出原版真子项，增一站免去额外顶元。 -/
theorem one_more (a : Fits T q) (e : Search.refuted T d = true)
    (b : upperOrder.otp ≤ q.otp) : B ≤ sizeS ∧ sizeS ≤ R (G d) ∧ sizeS < R (G (d+1)) ∧
    R (G (d+1)) ≤ R (op Q (d+2)) ∧ R (op Q (d+2)) < R Q := by
  have l := b.trans (ceiling a e)
  rw [order_exact,← Order.succ_eq_add_one,← Order.succ_eq_add_one,Order.succ_le_succ_iff] at l
  refine ⟨R5TriUpper.source.1,l,l.trans_lt (increasing (Nat.lt_succ_self _)),actual_child d,?_⟩
  rw [expand_op (Seed.rolls 0).pos]
  exact (bounded _).2

/-- 不用受检序的额外顶元，只需弱覆盖目标本身。 -/
theorem two_more (a : Fits T q) (e : Search.refuted T d = true)
    (b : B ≤ q.otp) : B ≤ R (G (d+1)) ∧ B < R (G (d+2)) ∧
    R (G (d+2)) ≤ R (op Q (d+3)) ∧ R (op Q (d+3)) < R Q := by
  have l := b.trans (ceiling a e)
  rw [← Order.succ_eq_add_one] at l
  have u := l.trans (Order.succ_le_of_lt (increasing (Nat.lt_succ_self d)))
  refine ⟨u,u.trans_lt (increasing (Nat.lt_succ_self _)),actual_child (d+1),?_⟩
  rw [expand_op (Seed.rolls 0).pos]
  exact (bounded _).2

/-- 结果为反驳支撑的末下标。自然数计算只依赖语法枚举 T。 -/
def index (T : Theory) {q : Presented} (a : Decodes T q) (e : Minima q) :=
  Search.first T (stops a e)

theorem effective (a : Decodes T q) (e : Minima q) (f : Fits T q)
    (b : upperOrder.otp ≤ q.otp) :
    let i := index T a e
    Search.refuted T i = true ∧ (∀ j, Search.refuted T j = true → i ≤ j) ∧
    B ≤ sizeS ∧ sizeS ≤ R (G i) ∧ sizeS < R (G (i+1)) ∧
    R (G (i+1)) ≤ R (op Q (i+2)) ∧ R (op Q (i+2)) < R Q := by
  have t : Search.refuted T (index T a e) = true := Nat.find_spec (stops a e)
  exact ⟨t,fun _ v => Nat.find_min' (stops a e) v,one_more f t b⟩
end R5NewLogic
