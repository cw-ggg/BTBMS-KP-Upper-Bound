import R5TRClosedStrict
import R5TROldColumnPay
import R5TRRestore
import R5TRParentCover
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
namespace R5TRFinalAssembly
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRNeighbors R5TRJoined R5TRHigher
open R5TRCursor (program)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {q tok : M.R} {n : ℕ} {S : M.F}
  {s : Stage G} {u : Program.State a s}

/-- 闭池只需同一物理根在原价所选列上出现。 -/
def SelectedRoot (a : Start f facts) (q : M.R) :=
  ∀ v x y, Located f q v x → ClosedPair f x y →
    ∃ i, root G y = root G (G.col (chosen a).choose i)

theorem parts (d : Actual a) (inc : ∀ x, M.upper x S → M.upper x a.U)
    (sel : ∀ q, a.Offers n S q → SelectedRoot a q) :
    Parts a.W a.F f facts n S a.bottomCmp := by
  apply R5TRRestore.parts d.tail inc
  intro q off tok sign
  exact ⟨fun v x y loc pair => (R5TRClosedStrict.bound_iff a pair).mpr (sel q off v x y loc pair),
    R5TROldColumn.oldOffers d.tail d.price inc off sign⟩

/-- 零段不需要进位条件。每一段只在已经到达的轨迹上读取本段选域。 -/
def Ordinary (a : Start f facts) :=
  ∀ i, i < m-1 → ∀ s (u : Program.State a s), (program a).Trace i s u →
    ∀ q, a.Offers i (a.mothersOf s) q → SelectedRoot a q

variable {w : HasW G} {sch : RealClock.Scheme G}
local notation "T₀" => Start.actual f facts w sch

theorem prepared {u : Program.State T₀ s} (h : Ordinary T₀) (tr : (program T₀).Trace n s u) (hi : n < m-1) :
    Prepared (T₀).W (T₀).F f facts n ((T₀).mothersOf s) s.colors u.r.p.axis := by
  have d := actual f facts w sch
  have inc := u.r.sub u.projects
  have data := h n hi s u tr
  have split := parts d inc data
  cases n with
  | zero =>
    cases tr
    refine ⟨(T₀).bottomCmp,live (T₀).W (T₀).F f (T₀).H (T₀).w,relation f (T₀).cmp (last G),split,?_⟩
    intro q off tok t
    exact selectedCuts facts (T₀).w (T₀).writes (T₀).chart (T₀).price (T₀).tails (T₀).nest off t
      (firstExit d inc off tok)
  | succ j =>
    refine ⟨(T₀).bottomCmp,u.r.rel,split,?_⟩
    intro q off tok t
    obtain ⟨c,y⟩ := R5TRParentCover.offerTests tr off t
    have fields := (T₀).fields ((T₀).family inc off) t (firstExit d inc off tok)
    refine ⟨_,_,rfl,fields,u.r.roster c _ u.projects,u.r.book c _ t rfl fields.book y,?_,
      fun x y => (u.r.relAt _ x y).symm⟩
    intro x y
    rw [Start.bottomCmp,relationAt,Less,finitePos,finitePos]; rfl

/-- 对已完成的段数作外部归纳。下一段用到的颜色由当前段的物理数据取得。 -/
theorem reached (h : Ordinary T₀)
    (done : (program T₀).plan.Done (base G) n s) (hi : n ≤ m-1) :
    ∃ u, (program T₀).Trace n s u := by
  induction n generalizing s with
  | zero => change s = base G at done; subst s; exact ⟨_,.origin⟩
  | succ j ih =>
    obtain ⟨t,K,prev,chart,rfl⟩ := done
    obtain ⟨v,tr⟩ := ih prev (Nat.le_of_succ_le hi)
    exact ⟨_,.push tr K ((prepared h tr hi).paid (T₀).w (T₀).writes) chart⟩

theorem step (h : Ordinary T₀) (i : ℕ) (hi : i < m-1) (s : Stage G)
    (done : (program T₀).plan.Done (base G) i s) :
    ((program T₀).plan.rows i s).FiniteRows ∧ Nonempty (f.Physical i ((program T₀).plan.rows i s)) ∧
      Lower (M:=M) ((program T₀).plan.rule i s) := by
  obtain ⟨v,tr⟩ := reached h done hi.le
  have data := prepared h tr hi
  have paid := cutsPaid G _ _ (T₀).w v.paid (data.paid (T₀).w (T₀).writes)
  exact ⟨(T₀).D.finite f i _ facts,data.physical (T₀).w (T₀).writes,((program T₀).slice i s paid).lower T₀⟩
end
end R5TRFinalAssembly
