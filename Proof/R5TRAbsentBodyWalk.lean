import R5TRAbsentBodyGate
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace R5TRAbsentBody
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRAssembly R5TRHigher R5TRHigher.Join R5TRBooks R5TRRegistration R5TRPropagate
open R5TRFibres R5TRPrice R5TRAdvance R5TRCursor
open scoped R5WCode
open R5TRTrack (pr_column pr_number pr_count InHeight)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s} {n : ℕ}
  {r t b x y v z q tok : M.R} {c : Codes G}
local notation "pg" => u.r.p
local notation "atR" => u.r.p.cursor.atCut r
local notation "atT" => u.r.p.cursor.atCut t
local notation "size" => fun w => R5TRTrack.program pr_count R (col f w)

/-- 两切在同一正段中。即使后切是旧段的嵌入，三项界也使用同一个等级。 -/
theorem band (made : Made a n s u c) (e : Adj (pg).axis t r) {w : M.R} (ev : c.right w = r) :
    ∃ g, ∀ x, R5TRTerminal.pos R (col f x) g ≤ (atT) x ∧
      R5TRTerminal.pos R (col f x) g ≤ (atR) x ∧
      (atR) x ≤ R5TRTerminal.pos R (col f x) (R.S g) := by
  induction made generalizing r t w with
  | origin => exact (e.2.2.1.1 rfl).elim
  | @push n s u c v K pay h ih =>
    let d := setup (a:=a) u.paid pay
    let p := ((program a).slice n s (cutsPaid G _ _ a.w u.paid pay)).page a K
    change Adj (sum G u.r.p.axis p.axis) t r at e
    change (glue d c).right w = r at ev
    rcases e.2.1 with ⟨r,m,rfl⟩|⟨r,m,rfl⟩
    · obtain ⟨t,rfl,adj⟩ := R5TRDictionary.priorOld e
      obtain ⟨g,bounds⟩ := ih adj (R5TRDictionary.oldEvent ev)
      refine ⟨g,fun x => ?_⟩
      erw [Page.cutL,Page.cutL]; exact bounds x
    have rEq : r = tick G w true := R5TRDictionary.newEvent ev
    subst r
    obtain ⟨hw,hit⟩ := R5TRDictionary.identify (L:=s.colors) (H:=(a.rows n s).colors) m
    have pair := (paired (G:=G) (A:=R5TRClock.filter (words G (sum G s.colors (a.rows n s).colors))
      (involves G (a.rows n s).colors)) (q:=w) ⟨hw,hit⟩).leftSide (G:=G) (point G)
    have tEq : t = right G (tick G w false) := R5TRDictionary.priorUnique (u.r.p.join p).paid e (pair.rightSide _)
    subst t
    refine ⟨grade G n,fun x => ?_⟩
    have cut (b : Bool) : (u.r.p.join p).cursor.atCut (right G (tick G w b)) x = d.read (tick G w b) x := by
      rw [Page.cutR]; change ((program a).cursor n s).atCut _ _ = _
      rw [programAt d]; rfl
    have eq : grade G (n+1) = R.S (grade G n) := congrFun f.p.succ _
    erw [cut false,cut true,←eq]
    exact ⟨(d.bounds _ _).1,d.bounds _ _⟩

variable {k g l i j : M.N} {d e : M.R}

theorem columnOf (dx : M.upper x (domain a.W a.F f)) (ex : G.col x G.zero = mother G l i d) :
    R5TRTrack.program pr_column R (R.pair (f.p.stateAt l) i) = R.S (col f x) := by
  obtain ⟨_,_,_,eq,src⟩ := R5TRBooks.source f ((domainAt _ _ _ _).mp dx).1
  have mx := (congrArg (fun z => G.col z G.zero) eq).trans (aliasMother G _ _ _ _)
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans mx)
  exact src

theorem incoming (h : Drop u n q tok t r x b)
    (dx : M.upper v (domain a.W a.F f)) (ex : G.col v G.zero = mother G l i d)
    (mark : G.edge (pg).marks r y) (ey : G.col y G.zero = mother G l j e)
    (pt : f.Points l i k j) {h₀ : M.N} (inc : InHeight R (R.pair j h₀) i)
    (lo : R5TRTerminal.pos R (col f v) g ≤ k)
    (hi : (atR) y ≤ R5TRTerminal.pos R (col f y) (R.S g)) : (atR) y < (size) y := by
  have dy := u.r.sound.source _ (u.r.sound.prev _ h.adj.2.1 _ mark).1.1
  obtain ⟨m,H,ent,res⟩ := pt
  rw [←resolveNumber facts res] at ent
  exact hi.trans_lt (gate facts (f.p.valid l) (columnOf (a:=a) dx ex) (columnOf (a:=a) dy ey) inc ent lo)

theorem uniqueParent {j' : M.N} (p : f.Points l i k j) (p' : f.Points l i k j') : j = j' := by
  obtain ⟨q,J,h,w⟩ := p
  obtain ⟨q',J',h',w'⟩ := p'
  have eq := congrArg R.left (R.succ_injective (h.symm.trans h'))
  rw [R.left_pair,R.left_pair] at eq
  rw [R.succ_injective eq] at w
  exact R.succ_injective (w.symm.trans w')

/-- 零步用真实旧槽，正步只看最终一跳的真实新槽。内部长度无须是标准数。 -/
theorem walkLive (h : Drop u n q tok t r x b)
    (src : Used f x ((atT) x) q z) (sel : G.edge (pg).marks r z)
    (walk : Walk a (pg) r d z y) : (atR) y < (size) y := by
  obtain ⟨c,made,right,_⟩ := h.event
  obtain ⟨g,bounds⟩ := band made h.adj right
  obtain ⟨w,L,first,last,hops⟩ := walk
  rcases G.ar.pred L with rfl|⟨k,rfl⟩
  · obtain rfl := first.symm.trans last
    obtain ⟨_,eq,⟨_,_,_,_,_,_,ex,ey,inc,pt⟩,_⟩ := src
    exact incoming h (u.r.sound.source _ h.old.1.1) ex sel (eq.trans ey) pt inc
      (bounds _).1 (bounds _).2.2
  have mark : G.edge (pg).marks r (G.col w k) := by
    rcases G.ar.pred k with rfl|⟨i,rfl⟩
    · rwa [first]
    exact (hops i (G.ar.linear.trans _ _ _ (G.ar.lt_succ i) (G.ar.lt_succ _))).1
  have dx := u.r.sound.source _ (u.r.sound.prev _ h.adj.2.1 _ mark).1.1
  have step := hops k (G.ar.lt_succ _)
  rw [last] at step
  obtain ⟨my,⟨_,_,_,_,_,vx,vy,pt⟩,_,_,_,_,tg,_⟩ := step
  obtain ⟨_,_,_,_,_,_,_,ex,_,_,inc,pt',_⟩ := originAt facts a.writes dx tg
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (vx.symm.trans ex)
  rw [uniqueParent pt pt'] at vy
  exact incoming h dx vx my vy pt' inc (bounds _).2.1 (bounds _).2.2

theorem sender_ne (h : Drop u n q tok t r x b) (p : Sender u q t r b x z y) : b ≠ absent G := by
  intro eq
  have done := (p.common.resolve_right (fun v => v.1 eq)).2.2.1
  exact (walkLive h p.source p.selected p.reach.1).ne done
end
end R5TRAbsentBody
