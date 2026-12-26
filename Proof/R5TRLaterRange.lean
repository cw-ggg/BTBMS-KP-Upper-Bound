import R5TRAssemblyEnd
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRLater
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

theorem uniqueParent {x b' : M.N} (h : Link R x u b) (k : Link R x u b') : b = b' := by
  obtain ⟨c,_,H,l,v,w,rfl,t⟩ := h
  obtain ⟨c',_,H',l',v',w',rfl,t'⟩ := k
  obtain rfl := R.succ_injective (v.symm.trans v')
  have p := congrArg R.left (R.succ_injective (w.symm.trans w'))
  rw [R.left_pair,R.left_pair] at p
  obtain rfl := R.succ_injective p
  exact R.succ_injective (t.symm.trans t')

theorem outside (facts : Facts M) (same : R.left b = R.left u) :
    ¬ InHeight R (R.pair b j) u := by
  have t := transfer facts R (P:=fun B z =>
    B.left (B.left (B.left z)) = B.left (B.right z) → ¬InHeight B (B.left z) (B.right z))
    (by unfold InHeight; track_pr) (by
      intro z
      unfold InHeight
      action_std
      rw [unpair (α:=Addr) (β:=ℕ),unpair (α:=Route) (β:=ℕ),unpair (α:=Route) (β:=ℕ)]
      intro eq h
      have p := congrArg List.length (encode_injective h)
      simp only [heightPath,List.length_append,List.length_singleton,List.length_take,eq] at p
      exact (Nat.not_succ_le_self _ (p.trans_le (min_le_right _ _)))) (R.pair (R.pair b j) u)
  simp only [R.left_pair,R.right_pair] at t
  exact t same

local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok

theorem origin (a : Start f facts) (link : Link R (f.p.stateAt s) u b)
    (g : G.edge a.F (stamp G σ) (mother G s u e)) :
    ∃ d, Sent f s b u d σ ∧ Grow f (stamp G σ) (mother G s b d) (mother G s u e) := by
  obtain ⟨p,_,gr,_⟩ := (chartAt a.writes (stamped a.W _)).mp g
  obtain ⟨n,L,D,A,E,B,h,y,_,_,st,is⟩ := id gr
  obtain ⟨rfl,rfl,_⟩ := motherInj y
  obtain rfl := uniqueParent link ((step_iff f facts _ _ _).mp st)
  rw [h] at gr
  exact ⟨_,sentOfStamp f is,gr⟩

theorem range (a : Start f facts) (v : G.edge (tokens a.W a.F) Q tok)
    (link : Link R (f.p.stateAt s) u b) :
    (∃ j e, ((Request.pool a).row q).has (name G s u j e)) ↔
    (∃ i d, G.col (G.col q i) G.zero = mother G s b d) ∧
    ∃ j k H, f.At s b j k H ∧ InHeight R (R.pair b j) u := by
  constructor
  · rintro ⟨j,e,h⟩
    rw [Request.poolAt,actualBottom facts a.writes _ v,aliasMother] at h
    obtain ⟨d,z,_⟩ := origin a link h.2
    obtain ⟨⟨i,y⟩,t⟩ := Request.sent.mp z
    exact ⟨⟨i,d,y⟩,t⟩
  rintro ⟨⟨i,d,h⟩,t⟩
  obtain ⟨e,j,w,_⟩ := Request.issue a v (d:=d) (Request.sent.mpr ⟨⟨i,h⟩,t⟩) link
  exact ⟨j,e,w⟩

theorem noStamp (a : Start f facts) (link : Link R (f.p.stateAt s) u b)
    (same : R.left b = R.left u) : ¬ G.edge a.F (stamp G σ) (mother G s u e) := by
  intro g
  obtain ⟨_,z,_⟩ := origin a link g
  obtain ⟨_,_,_,_,_,h⟩ := Request.sent.mp z
  exact outside facts same h

theorem noAlias (a : Start f facts) (link : Link R (f.p.stateAt s) u b)
    (same : R.left b = R.left u) : ¬ ((Request.pool a).row q).has (name G s u j e) := by
  rw [Request.poolAt]
  intro h
  obtain ⟨tok,v,_⟩ := (binary_family G (bottomLow a.W a.F f)).choose_spec _ _ |>.mp h
  rw [actualBottom facts a.writes _ v,aliasMother] at h
  exact noStamp a link same h.2

theorem exactRange (v : Chosen G a.P r.mothers q) {x : M.R}
    (hx : (R5TRTerminal.selected G r.mothers q).has x)
    (eq : G.col x G.zero = mother G s b d) (link : Link R (f.p.stateAt s) u b) :
    (∃ j e, ((Request.pool a).row q).has (name G s u j e)) ↔
    ∃ j k H, f.At s b j k H ∧ InHeight R (R.pair b j) u := by
  obtain ⟨tok,t,_⟩ := r.token v
  obtain ⟨i,rfl⟩ := hx.2
  rw [range a t link]
  exact and_iff_right ⟨i,d,eq⟩
end
end R5TRLater
