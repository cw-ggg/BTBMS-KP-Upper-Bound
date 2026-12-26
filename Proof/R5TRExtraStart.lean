import R5TRExtraStartFault
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
namespace R5TRExtraStart
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRHigher
open R5TRAssembly (base)
open Port.R5TRAssembly (Start Program)
open Port.R5TRCursor (program)
open R5TRAssembly.Request (allSlots)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) (facts : Facts M)
  (w : HasW G) (sch : RealClock.Scheme G)
local notation "A" => Start.actual f facts w sch
local notation "J" => program A

/-- 三个局部目标只在已达阶段使用。 -/
def Checks := ∀ i, i < m-1 → ∀ s (u : Program.State A s), (J).Trace i s u → LocalAt i u

variable {s : Stage G} {n : ℕ} {u : Program.State (Start.actual f facts w sch) s}

theorem paid (h : Checks f facts w sch) (hi : n < m-1) (tr : (J).Trace n s u) :
    Paid ((A).rows n s).colors := by
  obtain ⟨p⟩ := physical tr hi (ordinary f facts w sch) rfl rfl (h n hi s u tr)
  exact pay w ((A).D.finite f n _ facts) ((f.layer facts p).receipt (falls path facts))

theorem reached (h : Checks f facts w sch) (done : (J).plan.Done (base G) n s) (hi : n ≤ m-1) :
    ∃ u, (J).Trace n s u := by
  induction n generalizing s with
  | zero => change s = base G at done; subst s; exact ⟨_,.origin⟩
  | succ j ih =>
    obtain ⟨t,K,prev,chart,rfl⟩ := done
    obtain ⟨v,tr⟩ := ih prev (Nat.le_of_succ_le hi)
    exact ⟨_,.push tr K (paid f facts w sch h hi tr) chart⟩
theorem step (h : Checks f facts w sch) (i : ℕ) (hi : i < m-1) (s : Stage G)
    (done : (J).plan.Done (base G) i s) :
    ((J).plan.rows i s).FiniteRows ∧ Nonempty (f.Physical i ((J).plan.rows i s)) ∧
      Lower (M:=M) ((J).plan.rule i s) := by
  obtain ⟨v,tr⟩ := reached f facts w sch h done hi.le
  have cut := cutsPaid G _ _ w v.paid (paid f facts w sch h hi tr)
  exact ⟨(A).D.finite f i _ facts,physical tr hi (ordinary f facts w sch) rfl rfl (h i hi s v tr),
    Port.R5TRAssembly.Slice.lower A ((J).slice i s cut)⟩

/-- 由原时钟运行到指定层，保留该层的实际轨迹与同一个状态。 -/
theorem through (h : Checks f facts w sch) (n : ℕ) (hi : n ≤ m-1) :
    ∃ s, (J).plan.Done (base G) n s ∧ ∃ u, (J).Trace n s u ∧
      History (J).plan (base G) n s u.r.p.axis ∧
      ∀ t, u.r.p.axis.has t → ∃ b, (names (A).W).has b ∧
        Bad G (Port.R5TRAssembly.Page.row u.r.p A t b) := by
  obtain ⟨s,v,_⟩ := (J).plan.through sch w n (base G) (namesPaid (A).W) (pointPaid G) (by
    intro j l t d _
    obtain ⟨r,⟨p⟩,y⟩ := step f facts w sch h j (l.trans_le hi) t d
    exact ⟨r,⟨(f.layer facts p).receipt (falls path facts)⟩,y⟩)
  obtain ⟨u,tr⟩ := reached f facts w sch h v hi
  exact ⟨s,v,u,tr,Port.R5TRAssembly.Program.history tr,fun _ h =>
    Port.R5TRPage.badAt rfl tr (Port.badFirst f facts w sch) h⟩

theorem last (h : Checks f facts w sch) (hm : 2 ≤ m) :
    ∃ s, (J).plan.Done (base G) (m-1) s ∧ ∃ u, (J).Trace (m-1) s u ∧
      ∃! q, Chosen G (A).P u.r.mothers q := by
  obtain ⟨s,v,u,tr,_⟩ := through f facts w sch h (m-1) le_rfl
  exact ⟨s,v,u,tr,Port.R5TRPage.chosen hm rfl tr (Port.badFirst f facts w sch)⟩

theorem everyLast (hm : 2 ≤ m) (tr : (J).Trace (m-1) s u) :
    (∃! q, Chosen G (A).P u.r.mothers q) ∧
      ∀ q, Chosen G (A).P u.r.mothers q → Port.R5TRMixed.Roots A q ∧
        ∃! tok, G.edge (tokens (A).W (A).F) (allSlots G q) tok :=
  ⟨Port.R5TRPage.chosen hm rfl tr (Port.badFirst f facts w sch),fun _ v =>
    ⟨terminalRoots f facts w sch (u:=u) v,u.r.token v⟩⟩

def Blocked (n : ℕ) := ∃ i, i < n ∧ ∃ s, (J).plan.Done (base G) i s ∧
  ∃ u, (J).Trace i s u ∧ History (J).plan (base G) i s u.r.p.axis ∧
  ¬ Paid ((A).rows i s).colors ∧ ∃ q, ((A).rows i s).Request q ∧
  (A).FamilyAt q ∧ (∃! tok, G.edge (tokens (A).W (A).F) q tok) ∧
  ∀ tok, G.edge (tokens (A).W (A).F) q tok → Fault i u q tok

/-- 不预设三项局部比较。在实际已经重算的表上逐段推进，首次不能支付则有
同一阶段、同一实迹、同一请求与其唯一令牌见证的局部障碍。 -/
theorem advance (n : ℕ) (hi : n ≤ m-1) :
    (∃ s, (J).plan.Done (base G) n s ∧ ∃ u, (J).Trace n s u) ∨ Blocked f facts w sch n := by
  induction n with
  | zero => exact .inl ⟨_,rfl,_,.origin⟩
  | succ i ih =>
    rcases ih (Nat.le_of_succ_le hi) with ⟨s,done,v,tr⟩|⟨k,l,b⟩
    · by_cases p : Paid ((A).rows i s).colors
      · have cut := cutsPaid G _ _ w v.paid p
        have low : Lower (M:=M) ((J).plan.rule i s) :=
          Port.R5TRAssembly.Slice.lower A ((J).slice i s cut)
        obtain ⟨K,c⟩ := (schedulePaid G _ _ w (namesPaid (A).W) v.paid p).recurse sch low
        exact .inl ⟨_,⟨_,_,done,c,rfl⟩,_,.push tr K p c⟩
      have fin := (A).D.finite f i ((A).mothersOf s) facts
      obtain ⟨q,r⟩ := ((A).rows i s).request w fin (fun wf => p ⟨((A).rows i s).colorsLow,fin.linear,wf⟩)
      have off : (A).Offers i ((A).mothersOf s) q := ⟨r.1.1,r.2⟩
      have fam := (A).family (v.r.sub v.projects) off
      exact .inr ⟨i,Nat.lt_succ_self _,s,done,v,tr,Port.R5TRAssembly.Program.history tr,p,q,r,fam,
        R5TRAssembly.Request.grant _ _ _ (fun j => (A).written _ (fam j)),
        fun _ t => fault tr hi (ordinary f facts w sch) rfl rfl r t⟩
    exact .inr ⟨k,Nat.lt_succ_of_lt l,b⟩

theorem frontier (hm : 2 ≤ m) :
    (∃ s, (J).plan.Done (base G) (m-1) s ∧ ∃ u, (J).Trace (m-1) s u ∧
      ∃! q, Chosen G (A).P u.r.mothers q) ∨ Blocked f facts w sch (m-1) := by
  refine (advance f facts w sch (m-1) le_rfl).imp_left ?_
  rintro ⟨s,d,v,tr⟩
  exact ⟨s,d,v,tr,(everyLast f facts w sch hm tr).1⟩
end
end R5TRExtraStart
