import R5TRSiblingBoundSlot
import R5TRParentCover
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRSiblingBound
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRAssembly.Request (allSlots)
open R5WCode Encodable Denumerable
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {facts : Facts M} {a : Start f facts} {r : Span a} {q tok d e : M.R} {s b u j : M.N}
  {X : Type} {Γ : Ctx M X} {x y z p α β : M.R} {k l i : M.N}
open R5TRSibling R5TRLastWord
open OmegaY.PTO.Gap.SetTree (Term)
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok
local notation "B" => Pools.row (R5TRSibling.pool a) q
local notation "O" => Pools.row (Request.pool a) q
local notation "D" => dictionary a.W f facts
variable {st : Stage G} {v : Program.State a st}

abbrev Mixed (r : Span a) (q : M.R) := R5TRTerminal.Body G
    (R5TRTerminal.selected G r.mothers q) ((pool a).row q)

theorem mixedBad (ch : Chosen G a.P r.mothers q) (body : Mixed r q) : (pool a).bad q :=
  R5TRTerminal.readback a.w (rowDefined r) ((pool a).input.defined a.H q) ch.1 body

/-- Direct interface to `R5TRJoined.Selected.terminal`. -/
theorem bodies (hm : 2 ≤ m) (actual : R5TRJoined.Actual a)
    (tr : (R5TRCursor.program a).Trace (m-1) st v) (ch : Chosen G a.P v.r.mothers q)
    (sign : G.edge (tokens a.W a.F) Q tok) (body : Mixed v.r q)
    (cover : Separates v.r q tok) : R5TRJoined.Bodies v.r q :=
  (bodies_iff actual ch).mpr (ofSeparates hm actual tr ch sign cover (mixedBad ch body))

variable {W : HasW G} {sch : RealClock.Scheme G}
local notation "A" => Start.actual f facts W sch
variable {v : Program.State (Start.actual f facts W sch) st}

/-- One direction from the unmodified final exit tests alone. -/
theorem oldGood (hm : 2 ≤ m)
    (tr : (R5TRCursor.program (A)).Trace (m-1) st v) (ch : Chosen G (A).P v.r.mothers q)
    (sign : G.edge (tokens (A).W (A).F) Q tok) :
    ¬ (Request.pool (A)).bad q := by
  have actual := R5TRJoined.actual f facts W sch
  intro bad
  obtain ⟨c,test⟩ := R5TRParentCover.finalTests tr ch sign
  obtain ⟨path⟩ := v.r.route ch sign (R5TRJoined.lastExit actual ch tok) test bad
  obtain ⟨z,h⟩ := path.carry bad
  have u := h.1 G.zero
  rw [Page.fullAt] at u
  exact notAbsent (A).W (stamped (A).W _) (Span.absentAt hm test.pre u)

/-- Conditional obstruction, without claiming existence of this trace.
The chosen mixed descent has an entire suffix crossing no old item. -/
theorem obstruction (hm : 2 ≤ m)
    (tr : (R5TRCursor.program (A)).Trace (m-1) st v) (ch : Chosen G (A).P v.r.mothers q)
    (sign : G.edge (tokens (A).W (A).F) Q tok)
    (body : Mixed v.r q) :
    ¬Separates v.r q tok ∧ ¬Bounded f q ∧ (∀ b, ¬Nonempty (Proxies v.r q tok b)) ∧ ¬Short f q ∧
    ∃ z w, Chosen G (tie (A)) ((pool A).row q) z ∧ Branch (A) q tok w ∧
      (∃ d, ∀ x, ((Request.pool A).row q).has x → ¬ Near (A) w x d) ∧
      ∀ b, ∃ k, ∀ n, k < n → (∀ t, Empty (A) q (G.col z n) (G.col z t)) ∧
        ∃ i s l, b < i ∧ b < s ∧ b < l ∧ Site v.r q tok w (G.col z n) i s l ∧ Near (A) w (G.col z n) b := by
  have actual := R5TRJoined.actual f facts W sch
  have good := oldGood hm tr ch sign
  have bad := mixedBad ch body
  have n : ¬Separates v.r q tok := fun h => good (ofSeparates hm actual tr ch sign h bad)
  have nr : ¬Reflects (A) q tok := fun h => n (separates v.r sign h)
  obtain ⟨z,h,_⟩ := choice (A) bad
  obtain ⟨w,br,u⟩ := sites hm actual tr ch sign h.1 good
  obtain ⟨j,g⟩ := gap actual sign h.1 good
  refine ⟨n,fun t => nr (prior actual ch (.inl t)),fun b t => nr (prior actual ch (.inr ⟨b,t⟩)),
    fun t => nr (ofShort t),z,w,h,br,oldThin actual sign good w,fun b => ?_⟩
  obtain ⟨k,t⟩ := u b
  refine ⟨max j k,fun n l => ?_⟩
  obtain ⟨l₁,l₂⟩ := max_lt_iff.mp l
  exact ⟨fun i => g n i l₁,t n l₂⟩

/-- A genuine chosen final row cannot itself satisfy the Joined field. -/
theorem noBodies (hm : 2 ≤ m)
    (tr : (R5TRCursor.program A).Trace (m-1) st v) (ch : Chosen G (A).P v.r.mothers q) :
    ¬R5TRJoined.Bodies v.r q := by
  obtain ⟨_,t,_⟩ := v.r.token ch
  exact fun b => oldGood hm tr ch t (R5TRJoined.readback (R5TRJoined.actual f facts W sch) ch b)

/-- The pair test is exact on a terminal trace, without a mixed body assumption. -/
theorem separates_iff (hm : 2 ≤ m)
    (tr : (R5TRCursor.program A).Trace (m-1) st v) (ch : Chosen G (A).P v.r.mothers q)
    (sign : G.edge (tokens (A).W (A).F) Q tok) :
    Separates v.r q tok ↔ ¬(pool A).bad q := by
  have actual := R5TRJoined.actual f facts W sch
  refine ⟨fun sep bad => oldGood hm tr ch sign (ofSeparates hm actual tr ch sign sep bad),?_⟩
  intro good
  refine separates v.r sign ?_
  intro w _ live
  have wf := R5TRTerminal.wf_of_good (A).w ((pool A).input.defined (A).H q) good
  obtain ⟨n,k⟩ := thin (q:=q) (a:=A) (C:=(pool A).row q) wf (fun _ _ _ _ t => t) w
  obtain ⟨_,_,_,p,h⟩ := live G.zero n
  exact (k _ p.1 h).elim
end
end R5TRSiblingBound
