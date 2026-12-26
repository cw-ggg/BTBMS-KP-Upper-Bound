import R5TRFinalAssemblySelect
import R5TRFinalAssemblyBase
import R5TRClosedKeys
import R5TRSiblingBoundBody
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
open Request (allSlots)
open R5TRTerminal (Body)
variable {r : Span a}

/-- 两种回读均回到原申请池。混合池仅用于构造回读。 -/
def BodyAt (r : Span a) (q tok : M.R) :=
  Nonempty (Body G (R5TRTerminal.selected G r.mothers q) ((Request.pool a).row q)) ∨
  Nonempty (Body G (R5TRTerminal.selected G r.mothers q) ((R5TRSibling.pool a).row q)) ∧
    (R5TRSibling.Bounded f q ∨ ∃ b, Nonempty (R5TRSibling.Proxies r q tok b))

theorem readback (d : Actual a) (v : Chosen G a.P r.mothers q)
    (sign : G.edge (tokens a.W a.F) (allSlots G q) tok) (h : BodyAt r q tok) :
    (Request.pool a).bad q := by
  rcases h with body|⟨⟨mixed⟩,cover⟩
  · exact R5TRTerminal.readback a.w (R5TRSibling.rowDefined r) ((Request.pool a).input.defined a.H q) v.1 body.some
  rcases cover with small|⟨b,⟨proxy⟩⟩
  · exact R5TRSibling.readback d.tail v small mixed
  exact R5TRSibling.withProxies d.tail d.price v sign proxy
    (R5TRTerminal.readback a.w (R5TRSibling.rowDefined r) ((R5TRSibling.pool a).input.defined a.H q) v.1 mixed)

theorem bodies_iff (d : Actual a) (v : Chosen G a.P r.mothers q)
    (sign : G.edge (tokens a.W a.F) (allSlots G q) tok) : BodyAt r q tok ↔ Bodies r q := by
  refine ⟨fun h => (R5TRSiblingBound.bodies_iff d v).mpr (readback d v sign h),?_⟩
  rintro (rebuild|⟨small,mixed⟩)
  · obtain ⟨w,sp,lt⟩ := R5TRLater.bodyStream d.tail v
    exact .inl ((rebuild_iff d.tail v sp).mp (rebuild w sp lt))
  exact .inr ⟨mixed,.inl small⟩

def TerminalAt (a : Start f facts) :=
  ∀ s (u : Program.State a s), (program a).Trace (m-1) s u →
    ∀ q, Chosen G a.P u.r.mothers q → ∀ tok, G.edge (tokens a.W a.F) (allSlots G q) tok →
      BodyAt u.r q tok

section
variable {w : HasW G} {sch : RealClock.Scheme G}
local notation "T₀" => Start.actual f facts w sch

theorem lastLaws {u : Program.State T₀ s} (hm : 2 ≤ m)
    (h : TerminalAt T₀) (tr : (program T₀).Trace (m-1) s u) : LastLaws (readings path) m u.r.rows := by
  have d := actual f facts w sch
  have first := R5TRClosedKeys.badFirst f facts w sch
  have last := h s u tr
  have bad (q) (v : Chosen G (T₀).P u.r.mothers q) : (Request.pool T₀).bad q := by
    obtain ⟨tok,t,_⟩ := u.r.token v
    exact readback d v t (last q v tok t)
  refine ⟨(T₀).price.paid,fun _ v => (T₀).price.support _ (u.r.sound.source _ v.1.1),
    R5TRSibling.rowDefined u.r,R5TRPage.survives hm d.tail tr first,bad,?_,?_,?_⟩
  · intro q v
    obtain ⟨tok,t,_⟩ := u.r.token v
    exact ⟨_,(Request.keptAt _ _ _).mpr ⟨tok,rfl,t⟩⟩
  · intro q b v t
    obtain ⟨tok,rfl,sign⟩ := (Request.keptAt _ _ _).mp t
    obtain ⟨_,test⟩ := R5TRParentCover.finalTests tr v sign
    exact u.r.route v sign (lastExit d v tok) test (bad q v)
  intro q b x _ t v
  obtain ⟨tok,rfl,_⟩ := (Request.keptAt _ _ _).mp t
  obtain ⟨_,_,pre⟩ := R5TRCursor.fromTrace tr
  change ((u.r.p.full T₀ u.r.top).row _).has x at v
  rw [Page.fullAt] at v
  exact (notAbsent (T₀).W (stamped (T₀).W _) (Span.absentAt hm (pre (absent G)) v)).elim

end

structure LocalInputs (a : Start f facts) : Prop where
  ordinary : Ordinary a
  terminal : TerminalAt a

variable (f) (facts) (w : HasW G) (sch : RealClock.Scheme G)
local notation "T₀" => Start.actual f facts w sch

noncomputable def construction (hm : 2 ≤ m) (h : LocalInputs T₀) : f.Construction := by
  refine ⟨(program T₀).plan,base G,(program T₀).lastRows,namesPaid (T₀).W,pointPaid G,
    fun i hi s done _ => step h.ordinary i hi s done,?_⟩
  intro s done _
  have v := reached h.ordinary done le_rfl
  rw [Program.lastRows,dif_pos v]
  exact lastLaws hm h.terminal v.choose_spec

def Inputs := ∀ m, 2 ≤ m → ∀ (M : Model) (G : Ground M),
  ∀ (sch : RealClock.Scheme G) (w : HasW G) (facts : Facts M) (path : R5TRClock.Path m G),
  ∀ [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R),
  LocalInputs (Start.actual f facts w sch)

theorem perSeed (h : Inputs) : PerSeed := by
  apply R5TRAlignment.perSeed
  intro n hn N K scheme has facts path inst z R frame
  exact ⟨construction frame facts has scheme hn (h n hn N K scheme has facts path frame)⟩

theorem upper_checked (h : Inputs) : R5AdmissibleDomain.B (perSeed h).globalWO <
    OmegaY.PTO.Gap.Thin.Bare.pto R5UpperEnumeration.UNamed :=
  R5TranslateCombined.Eval.upper_checked (perSeed h)
end
end R5TRFinalAssembly
