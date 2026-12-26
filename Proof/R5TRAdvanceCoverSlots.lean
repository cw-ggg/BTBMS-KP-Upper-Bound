import R5TRBoundary
import R5TRAdvanceCoverEnds
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 4000
namespace R5TRAdvanceCover
open R5TRBoundary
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



/-- 取 Boundary.through 的守恒部分。源切等于列长时也只用旧切严格小于新切。 -/
theorem conserved (m : Made a n s u c) (h : Drop u n q tok t r x b)
    (hy : (pg).XAt r y) (anc : Ancestor f x y)
    (ex : G.col x G.zero = mother G l X e) (ey : G.col y G.zero = mother G l Y g)
    (hN : N = cut r x) :
    go (cut r x) (cut r y) = go (cut u.r.init x) (cut u.r.init y) := by
  have hr := h.adj.2.1
  have hx := h.hit.1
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

theorem actualAdjacent (h : Drop u n q tok t r x b)
    (mark : G.edge (pg).marks r y) (anc : Ancestor f x y)
    (ex : G.col x G.zero = mother G l X e) (ey : G.col y G.zero = mother G l Y g) :
    Adjacent u n q tok r x y X Y := by
  obtain ⟨c,m,right,_⟩ := h.event
  have item := (u.r.sound.prev _ h.adj.2.1 _ mark).1
  have eq := conserved m h item anc ex ey rfl
  rw [u.r.cursor x,u.r.cursor y] at eq
  refine ⟨c,m,right,fun k lo hi _ => ?_⟩
  have z := endpoints R facts (owner R Y) dist (col f x) (col f y) (cut r x) (cut r y) k
  have rest := (z.1 (R5TRAdvance.length h).1 (not_lt.mpr (R5TRAdvance.length h).2)).trans
    (eq.symm.trans z.2.1)
  refine (z.2.2 rest hi).trans ?_
  rw [(m.prefixes (G.pair q tok)).passed _ _ h.adj.2.1 item,or_iff_right (not_lt.mpr lo),and_iff_right lo]

theorem readMother (h : Drop u n q tok t r x b) (mark : G.edge (pg).marks r y)
    (anc : Ancestor f x y) (ex : G.col x G.zero = mother G l X e) :
    Respond f l (R.pair X (cut r x)) y (cut r y) := by
  intro Y g ey
  have raw := exactColumn (a:=a) (u.r.sound.source _ (u.r.sound.prev _ h.adj.2.1 _ mark).1.1) ey
  have src := exactColumn (a:=a) (u.r.sound.source _ h.hit.1.1) ex
  obtain ⟨lo,hi⟩ := bounds h mark ey (actualAdjacent h mark anc ex ey)
  exact Native.localTest R facts _ _ _ _ _ _ _ src raw lo hi

variable {z : M.R} {B : M.N}

theorem followed {Q : M.N} (way : PathAt f l Q B y)
    (read : Respond f l Q y (cut r y)) (step : Parent f y (cut r y) z)
    (dy : M.upper y (domain a.W a.F f)) : PathAt f l Q B z := by
  obtain ⟨c,d,k,atC,run⟩ := way
  obtain ⟨_,_,_,_,_,atI,atNext,q',H,hit,seen⟩ := step
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (atC.symm.trans atI)
  have colI := exactColumn (a:=a) dy atC
  have ht := (read _ _ atC).trans ((slot_of_column R facts colI _).symm.trans hit)
  have num := resolveNumber facts seen
  rw [←num] at ht seen
  exact ⟨_,_,_,atNext,(extend facts R _ _ _ _ _ _ _).2 run ht seen⟩
end
end R5TRAdvanceCover
