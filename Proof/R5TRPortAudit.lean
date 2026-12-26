import R5TRReselectStart
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
namespace R5TRPortAudit
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRHigher
open R5TRReselectStart
open R5TRAssembly (base)
open Port.R5TRAssembly (Start Program)
open Port.R5TRCursor (program)
open R5TRClosedSelect (Seeded alternative initial)
noncomputable section
section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) (facts : Facts M)
  (w : HasW G) (sch : RealClock.Scheme G)
local notation "T" => R5TRAssembly.Start.actual f facts w sch
local notation "A" => Start.actual f facts w sch
local notation "J" => program A

theorem filterAt : (A).W = (T).W ∧ (A).L = (T).L ∧ (A).P.lt = (T).P.lt ∧
    (Port.R5TRJoined.chosen A).choose = (R5TRJoined.chosen T).choose ∧
    (∀ p, Port.R5TRClosedSelect.Seeded A p ↔ Seeded T p) ∧
    (∀ t p, G.edge (A).F t p ↔ G.edge (T).F t p ∧ Seeded T p) ∧
    (∀ x, (A).P.has x ↔ (T).P.has x ∧ Seeded T (G.col x G.zero)) ∧
    Chart G (axis (A).W) (guarded T) (A).F ∧
    Chart G (cells (A).W) (Rule (A).W (A).F f (A).cmp (A).P) (A).H :=
  ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl,R5TRClosedSelect.writesAt T,
    R5TRClosedSelect.domainIff T,chart T,(A).chart⟩

/-- 抽象 Gate 能把全部边筛空，实际实例却在自由标签上保留整条已选列的边。 -/
theorem gateScope :
    (∃ F, Gate f (axis (T).W) F ∧ ∀ t p, ¬ G.edge F t p) ∧
    ∀ i, G.edge (A).F (free G (G.numeral G.zero))
      (G.col (G.col (alternative f facts w sch).choose_spec.choose i) G.zero) := by
  constructor
  · obtain ⟨F,e⟩ := binary_family G (E:=fun _ p => ¬ p = p) (fun _ p => (Simple.eqR p p).neg)
    have empty (t p) (v : G.edge F t p) : False := (e t p).mp v rfl
    refine ⟨F,⟨(T).F,fun _ _ => False,(T).writes,fun _ _ _ h => (empty _ _ h).elim,?_⟩,empty⟩
    exact fun _ _ _ _ _ _ _ => ⟨fun h => (empty _ _ h).elim,fun h => h.2.elim⟩
  intro i
  have v := (alternative f facts w sch).choose_spec.choose_spec.2.1.1.1 i
  exact (R5TRClosedSelect.writesAt T _ _).mpr ⟨((R5TRClosed.memFirst T _).mp v.1).2,v.2⟩

/-- 普通段中的下降请求被排除。它强于只要求母号互异的 Offers。 -/
theorem noRequest {i : ℕ} (hi : i < m-1) {s : Stage G} (d : (J).plan.Done (base G) i s) :
    ∀ q, ¬ ((J).plan.rows i s).Request q := by
  obtain ⟨_,⟨p⟩,_⟩ := R5TRReselectStart.step f facts w sch i hi s d
  let a := (f.layer facts p).receipt (falls path facts)
  intro q req
  obtain ⟨b,e⟩ := a.late q req
  obtain ⟨z,t⟩ := a.transfer q b req e (a.readback q req)
  exact a.empty req e _ (t.1 G.zero)

theorem winner : (R5TRClosedSelect.rowChosen f facts w sch).choose =
    (alternative f facts w sch).choose_spec.choose ↔
    ∀ i, (initial T).has (G.col (R5TRClosedSelect.rowChosen f facts w sch).choose i) :=
  R5TRClosedSelect.agree (R5TRClosedSelect.rowChosen f facts w sch).choose_spec.1
    (alternative f facts w sch).choose_spec.choose_spec.2.1

/- 判据只看原赢家的物理子地址和一次闭根前驱，去掉日志、签名和同名消歧。 -/
open R5TRJoined (root rootAt) in
open R5TRClosed (record) in
open R5TRClosedSelect (physical atPhysical) in
theorem winnerPhysical :
    let v := (R5TRClosedSelect.rowChosen f facts w sch).choose
    v = (alternative f facts w sch).choose_spec.choose ↔
      ∀ i, ∃ s a b j, root G (G.col v i) = record G s b ∧ Closed f s a ∧
        Step f s a b ∧ record G s a = G.col (physical T) j := by
  intro v
  refine (winner f facts w sch).trans ?_
  have original (i) : (R5TRClosed.firstPool T).has (G.col v i) := by
    rw [R5TRClosedSelect.rowEq]
    exact (R5TRClosedSelect.rowChosen f facts w sch).choose_spec.1.1.1 i
  have freeMem : (axis (T).W).has (free G (G.numeral G.zero)) := .inl ⟨_,rfl,rfl⟩
  constructor
  · intro h i
    have e := ((R5TRClosed.memFirst T _).mp (original i)).2
    obtain ⟨p,m,g,o⟩ := (chartAt (T).writes freeMem).mp e
    have k := R5TRClosedSelect.backGrow m g (h i).2
    rcases o with ⟨⟨_,_,_,_,r⟩,_⟩ | ⟨_,_,_,l⟩
    · obtain ⟨s,L,D,B,c,rfl,j,t⟩ := k
      have z : L = 0 := (dataInj (motherInj r).2.2).1.trans (f.p.zero.trans R.z)
      subst L
      obtain ⟨_,_,_,_,_,_,src,dst,_,_,step,_⟩ := g
      obtain ⟨rfl,eq,_⟩ := motherInj src
      rw [←eq] at step
      exact ⟨_,_,_,j,rootAt dst,c.1,step,by rw [atPhysical]; exact t⟩
    exact (R5TRPrice.noFree (T).W l).elim
  intro h i
  obtain ⟨s,a,b,j,e,c,d,r⟩ := h i
  obtain ⟨t,_,u,_,_,_,_,_,x,w₀⟩ := R5TRClosed.fromRoot T (original i)
  have y := congrArg (fun z => G.col z G.zero) x
  rw [aliasMother] at y
  obtain ⟨rfl,rfl,_⟩ := motherInj ((rootAt y).symm.trans e)
  refine ⟨original i,?_⟩
  change Seeded T (G.col (G.col v i) G.zero)
  rw [y]
  exact R5TRClosedSelect.atStep ⟨_,freeMem,w₀⟩ c d r.symm

/-- 保留给定历史每一步的 K，连同其精确的轴 E。 -/
theorem every {n : ℕ} (hi : n ≤ m-1) {s : Stage G} {E : Axis M}
    (h : History (J).plan (base G) n s E) :
    (J).plan.Done (base G) n s ∧ ∃ u, (J).Trace n s u ∧ u.r.p.axis = E := by
  induction n generalizing s E with
  | zero =>
    change s = base G ∧ E = point G at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,_,.origin,rfl⟩
  | succ i ih =>
    obtain ⟨t,Z,K,p,k,rfl,rfl⟩ := h
    obtain ⟨d,u,tr,rfl⟩ := ih (Nat.le_of_succ_le hi) p
    have b := Port.R5TRFinalAssembly.prepared (ordinary f facts w sch) tr hi
    exact ⟨⟨t,K,d,k,rfl⟩,_,.push tr K (Port.R5TRHigher.Prepared.paid b (A).w (A).writes) k,rfl⟩

/-- 给定任一末迹，存在令牌，且每个合格令牌都不能给出 BodyAt。 -/
theorem everyLast (hm : 2 ≤ m) {s : Stage G} {u : Program.State A s}
    (tr : (J).Trace (m-1) s u) :
    (∃! q, Chosen G (A).P u.r.mothers q) ∧
    ∀ q, Chosen G (A).P u.r.mothers q →
      Port.R5TRMixed.Roots A q ∧
      (∃! tok, G.edge (tokens (A).W (A).F) (R5TRAssembly.Request.allSlots G q) tok) ∧
      ∀ tok, G.edge (tokens (A).W (A).F) (R5TRAssembly.Request.allSlots G q) tok →
        ¬ Port.R5TRFinalAssembly.BodyAt u.r q tok := by
  refine ⟨Port.R5TRPage.chosen hm rfl tr (Port.badFirst f facts w sch),?_⟩
  intro q v
  exact ⟨terminalRoots f facts w sch (u:=u) v,u.r.token v,fun _ sign b =>
    Port.R5TRSiblingBound.oldGood hm tr v sign
      (Port.R5TRFinalAssembly.readback (Port.R5TRJoined.actual f facts w sch) v sign b)⟩
end

/-- 原模型内任一反轨迹的整条状态函数和图均原样进入 Frame。 -/
theorem traceInPlace {M : Model} {G : Ground M} {m : ℕ} (path : R5TRClock.Path m G)
    (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G) :
    ∃ (_ : LinearOrder M.N) (_ : Zero M.N) (R : RawModel M.pred) (f : Frame path R),
      f.p.stateAt = path.state ∧ f.p.graph = path.graph ∧
      ∀ n, n ≤ m-1 → ∀ s E, let j := program (Start.actual f facts w sch)
        History j.plan (base G) n s E → ∃ u, j.Trace n s u ∧ u.r.p.axis = E := by
  obtain ⟨_,_,R,⟨f⟩⟩ := frame facts path
  exact ⟨_,_,R,f,f.state,f.graph,fun _ hi _ _ h => (every f facts w sch hi h).2⟩

open GapStudy.ThreeSort.Arithmetic in
theorem modelExists : ∃ (M : Model) (G : Ground M), RealClock.Scheme G ∧ HasW G ∧ Facts M := by
  obtain ⟨g⟩ := Local.ground all_arithmetic (d := 0) (fun k p _ => all_ca k p.full)
  exact ⟨_,g,ordinary_scheme g,ordinary_W g,fun f => f.trueOnN⟩

/-- 取消 Frame 和全部筛选量词后的准确剩余条件。 -/
def StopsAll := ∀ m, 2 ≤ m → ∀ (M : Model) (G : Ground M),
  RealClock.Scheme G → HasW G → Facts M → ¬ Trajectory m G

theorem exactInputs : Inputs ↔ StopsAll := by
  constructor
  · rintro h n hn M G sch w facts ⟨x,u,r,a,b⟩
    let path : R5TRClock.Path n G := ⟨x,u,r,a,b⟩
    obtain ⟨_,_,R,⟨f⟩⟩ := frame facts path
    exact noTerminal f facts w sch hn (h n hn M G sch w facts path f)
  intro stop n hn M G sch w facts path _ _ R f
  exact (stop n hn M G sch w facts ⟨path.state,path.graph,path.reads,path.initial,path.moves⟩).elim

theorem exactMixed : MixedInputs ↔ StopsAll := by
  refine ⟨fun h => exactInputs.mp (mixed h),?_⟩
  intro stop n hn M G sch w facts path _ _ R f
  exact (stop n hn M G sch w facts ⟨path.state,path.graph,path.reads,path.initial,path.moves⟩).elim

open OmegaY.PTO.Gap
theorem programs (h : Inputs) (m : ℕ) :
    ∃ q : R5AdmissibleDomain.Program m, Matches q ∧ q.claim ∧
      (∀ i, Descent.inside standard (some q.d) i ↔ R5AdmissibleDomain.domain m i) ∧
      ∀ i j, R5AdmissibleDomain.domain m i → R5AdmissibleDomain.domain m j → (standard q.r i j ↔ prior i j) := by
  have stop : native.Stops m := by
    rcases Nat.lt_or_ge m 2 with small|hm
    · exact native.small (by omega)
    intro M G sch w facts run
    exact exactInputs.mp h m hm M G sch w facts (project facts G run)
  obtain ⟨q,v,d⟩ := seedProof stop
  exact ⟨q,v,d,q.dom,q.rel⟩

open R5TranslateCombined.Eval R5UpperKB.Machine OmegaY.PTO.Gap.Thin
theorem checkedProgram : R5AdmissibleRoot.Internal (implementation checked) ∧
    ∀ p e, standard (indexOf checked.head.code) p e ↔ R5UpperChecker.checker.verify p e :=
  ⟨checked_internal, R5TranslateCombined.standard_head⟩

theorem endpoint (h : Inputs) :
    let s := R5UpperChecker.proofs.sound standard_valid
    let root := R5AdmissibleRoot.position s []
    let order := R5AdmissibleRoot.declared (implementation checked) s
    @Ordinal.type BTBMS.Std BTBMS.Std.lt (R5TRReselectStart.perSeed h).globalWO ≤ sizeS ∧
    sizeS ≤ root ∧ order.otp = root + 1 ∧ Bare.proves R5AdmissibleModel.Syntax.D₁Named order ∧
    root < order.otp ∧ order.otp ≤ Bare.pto R5AdmissibleModel.Syntax.D₁Named ∧
    Bare.pto R5AdmissibleModel.Syntax.D₁Named ≤ Bare.pto R5UpperEnumeration.UNamed := by
  obtain ⟨b,c,d,e,g,k⟩ := checked_chain (R5TRReselectStart.perSeed h)
  exact ⟨b,c,g,k,d,e,R5UpperEnumeration.monotone⟩
end
end R5TRPortAudit
