import R5TRExtraPropagateFirst
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRExtraPropagate
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open R5TRSibling (AtName Chain dictionary)
open R5TRExtraOrder (Back)
open R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {F H C : M.F} {W : Window G} {q tok p b d t y x s : M.R} {i j k : M.N}
  {X : Type} {Γ : Ctx M X}

open R5TRExtraStart R5TRHigher
open R5TRAssembly.Request (allSlots)
variable {B : Table G} {J : Run G} {D : Frozen G} {P : Axis M}
local notation "e₀" => event G G.zero false

/-- 只用原始行、末游标和实槽证据排除耗尽后的有名引用。 -/
theorem exhausted (facts : Facts M) (hm : 2 ≤ m) (h : Run.Book f B J D P (m-1))
    (x : M.R) : ¬(J.fibres.row J.top).has x := by
  intro v
  obtain ⟨dx,t⟩ := Run.mem h h.endAt v
  obtain ⟨_,_,_,_,e⟩ := h.base.source _ dx.1.1
  obtain ⟨_,_,g,_⟩ := Table.read h.base.toLetters t
  unfold Table.head at g
  rw [h.stop _ dx,grade,Nat.sub_add_cancel (show 1 ≤ m by omega),R5TRTerminal.exhausted f facts hm e,
    show entry R (B.columns x) _ = R.zero from R5TRTerminal.end_read facts R _,←f.p.zero,←f.p.succ] at g
  exact G.ar.succ_ne _ g.symm

/-- 拼接两段的对象始终是实际签名纤维，入口的比较也由同一表给出。 -/
theorem route (facts : Facts M) (w : HasW G) {n : ℕ} (h : Run.Book f B J D P n)
    (bad : Bad G (B.fibres.row e₀)) :
    Nonempty (R5TRClock.Route G (B.fibres.row e₀) (J.fibres.row J.top)) := by
  let b := Table.route facts w h.base rfl rfl bad
  let y := Run.route h facts rfl rfl (b.carry bad)
  have greatest (i) (hi : (old G).has i) : i = last G ∨ (old G).lt i (last G) := by
    rcases R5TRPropagate.view G hi with e|⟨j,l,rfl⟩
    · exact .inl e
    exact .inr (prior G _ _)
  exact Join.chain (endHere G) greatest h.beginAt h.first b.first bad (Run.initEq h).symm
    y.last b.clocks.2 b.clocks.1 y.clocks.1 b.support y.support b.pairs y.pairs

theorem noBad (facts : Facts M) (w : HasW G) (hm : 2 ≤ m) (h : Run.Book f B J D P (m-1)) :
    ¬Bad G (B.fibres.row e₀) := by
  intro bad
  obtain ⟨r⟩ := route facts w h bad
  obtain ⟨_,k,_⟩ := r.carry bad
  exact exhausted facts hm h _ (k G.zero)

variable (f : Frame path R) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G)
local notation "T" => Port.R5TRAssembly.Start.actual f facts w sch
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok

theorem noBody (hm : 2 ≤ m) (u : G.edge (tokens (T).W (T).F) Q tok)
    (h : Run.Book f (table T σ) J D P (m-1)) {U : Axis M} (defn : U.Defined)
    (stream : Stream G U.has U.lt q) : ¬Nonempty (R5TRTerminal.Body G (R5TRTerminal.selected G U q)
      ((R5TRExtraBody.pool (sheet T)).row q)) := by
  rintro ⟨body⟩
  have bad := R5TRTerminal.readback w defn
    ((R5TRExtraBody.pool (sheet T)).input.defined (T).H q) stream body
  exact noBad facts w hm h ((actualBad f facts w sch u).mp bad)
end
end R5TRExtraPropagate
