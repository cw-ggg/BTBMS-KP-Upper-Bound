import R5TRBoundaryCut
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 4000
namespace R5TRBoundary
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRAssembly R5TRHigher R5TRHigher.Join R5TRBooks R5TRRegistration R5TRPropagate
open R5TRFibres R5TRPrice R5TRTrack R5TRAdvance
open R5TRCursor (Seen Made)
open R5TRSplit (owner)
open R5WCode
open scoped R5KProgram
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s} {c : Codes G} {n : ℕ}
  {x y e g r t v w q tok b : M.R} {l X Y i j H J k N : M.N}
local notation "pg" => u.r.p
local notation "cut" => u.r.p.cursor.atCut
local notation "dist" => R5TRTrack.sub R (program pr_number R X) (program pr_number R Y)
local notation "go" => scan R (owner R Y) dist (col f x) (col f y) N


theorem mono (m : Made a n s u c) (ht : (pg).axis.has t) (hr : (pg).axis.has r)
    (p : Seen (pg).axis t r) (hx : (pg).XAt r x) : cut t x ≤ cut r x := by
  rcases p with rfl|l
  · exact le_rfl
  let α := last G
  exact Run.monotone (u.r.clock c α (m.prefixes α)) hr ht l ((u.r.dom c α _ _).mpr hx)
    ((u.r.dom c α _ _).mpr (past hx ht (.inr l)))

/-- At an internal limit, both readings are already attained at one earlier cut. -/
theorem atLimit (m : Made a n s u c) (hr : (pg).axis.has r)
    (hx : (pg).XAt r x) (hy : (pg).XAt r y) (lim : ¬∃ t, Adj (pg).axis t r)
    (nt : (pg).axis.lt u.r.init r) :
    ∃ v, (pg).axis.has v ∧ (pg).axis.lt v r ∧ cut v x = cut r x ∧ cut v y = cut r y := by
  let α := last G
  have cl := u.r.clock c α (m.prefixes α)
  have prior {z t} (h : (pg).XAt r z) (ht : (pg).axis.has t) (p : (pg).axis.lt t r) :
      ∃ v, (pg).axis.has v ∧ (pg).axis.lt v r ∧ Seen (pg).axis t v ∧ cut v z = cut r z := by
    exact Run.earlier cl hr ((u.r.dom c α _ _).mpr h)
      (fun _ hk l => (u.r.dom c α _ _).mpr (past h hk (.inr l)))
      (fun ⟨k,a,b⟩ => lim ⟨k,a,hr,b⟩) ht p
  obtain ⟨k,hk,b,_,eq⟩ := prior hx u.r.here nt
  obtain ⟨v,hv,d,l,f⟩ := prior hy hk b
  exact ⟨v,hv,d,le_antisymm (mono m hv hr (.inr d) hx)
    (eq ▸ mono m hk hv l (past hx hv (.inr d))),f⟩

theorem badLow (r out) :
    Unary (M:=M) (fun v => Seen (pg).axis v r ∧ go (cut v x) (cut v y) ≠ out) := by
  intro _ _ _ v
  have seen := ((real v).eq (Real.const r)).or ((real v).binary (Real.const r) (pg).paid.low.lt)
  have dx := appLow (R:=R) (program_pr pr_drop)
    (((pg).cursor.low (real v) (Real.const x)).pair G (Local.Num.const (Native.part R (col f x) N)))
  have dy := appLow (R:=R) (program_pr pr_drop)
    (((pg).cursor.low (real v) (Real.const y)).pair G (Local.Num.const (program pr_entries R (col f y))))
  have z := appLow (R:=R) (program_pr R5KProgram.pr_retain)
    ((Local.Num.const (R.pair (owner R Y) dist)).pair G (dy.pair G dx))
  unfold Ground.pack at z
  rw [f.p.pack] at z
  exact seen.and (z.eq (Local.Num.const out)).neg

/-- The final step of the original query is a real advance. Hence the query
has a head left at every strictly earlier cut, even after a limit. -/
theorem through (m : Made a n s u c) (h : Drop u n q tok t r x b) (live : b ≠ absent G)
    (hy : (pg).XAt r y) (anc : Ancestor f x y)
    (ex : G.col x G.zero = mother G l X e) (ey : G.col y G.zero = mother G l Y g)
    (hN : N = cut r x) :
    N < program pr_count R (col f x) ∧ go (cut r x) (cut r y) = go (cut u.r.init x) (cut u.r.init y) := by
  have hr := h.adj.2.1
  have hx := h.hit.1
  constructor
  · obtain ⟨_,_,slot,_⟩ := h.hit.2.resolve_left (fun z => live z.2)
    have src := exactColumn (a:=a) (u.r.sound.source _ hx.1) ex
    have bound := rowLength f facts src ((slot_of_column R facts src _).trans slot)
    rw [R.less] at bound
    exact hN.trans_lt bound
  let out := go (cut u.r.init x) (cut u.r.init y)
  let P v := Seen (pg).axis v r ∧ go (cut v x) (cut v y) ≠ out
  obtain ⟨B,eq⟩ := unary_family G.low (P:=P) (badLow (u:=u) (x:=x) (y:=y) (X:=X) (Y:=Y) (N:=N) r out)
  by_contra bad
  obtain ⟨v,hv,vb,least⟩ := (pg).paid.wf B ⟨r,hr,(eq _).mpr ⟨.inl rfl,bad⟩⟩
  obtain ⟨vr,fail⟩ := (eq v).mp vb
  have pre {w} (hw : (pg).axis.has w) (lt : (pg).axis.lt w v) : go (cut w x) (cut w y) = out := by
    by_contra no
    exact least w hw lt ((eq _).mpr ⟨Seen.trans (pg).paid hw hv hr (.inr lt) vr,no⟩)
  have vx := past hx hv vr
  have vy := past hy hv vr
  by_cases adv : ∃ w, Adj (pg).axis w v
  · obtain ⟨w,adj⟩ := adv
    have wr : (pg).axis.lt w r := by
      rcases vr with rfl|o
      · exact adj.2.2.1
      exact (pg).paid.order.trans _ _ _ adj.1 hv hr adj.2.2.1 o
    have wt : Seen (pg).axis w t := h.adj.2.2.2 w adj.1 wr
    have less : cut w x < N := by
      rw [hN,h.step,R.s]
      exact (mono m adj.1 h.adj.1 wt h.old.1).trans_lt (R.M.lt_next _)
    have endAt : N ≤ R5TRCursor.endAt f n x := hN.trans_le (m.tracks.range _ _ hr hx).2
    exact fail ((adjScan m adj vx vy anc ex ey less endAt).symm.trans (pre adj.1 adj.2.2.1))
  rcases u.r.first _ hv with rfl|lt
  · exact fail rfl
  obtain ⟨w,hw,p,ax,ay⟩ := atLimit m hv vx vy adv lt
  apply fail
  rw [←ax,←ay]
  exact pre hw p
end
end R5TRBoundary
