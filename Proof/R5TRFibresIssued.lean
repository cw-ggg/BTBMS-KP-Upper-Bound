import R5TRFibresTokens
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRFibres
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) {X : Type} {Γ : Ctx M X}

def Static (t : M.R) := ∃ c, R5TRPropagate.Source f t c

theorem staticLow {t : X → M.R} (h : Real Γ t) : Simple Γ (fun u => Static f (t u)) := by
  unfold Static R5TRPropagate.Source
  rw [←f.p.pack,←f.p.succ]
  refine exN ?_
  intro _ _ _ p _ c
  refine exN ?_
  intro _ _ _ q _ i
  refine exN ?_
  intro _ _ _ r _ b
  refine exR ?_
  intro _ _ _ k _ d
  have l := r.trans k
  have v := q.trans l
  have s := num (l.num i)
  have a := num (k.num b)
  have col := num (v.num c)
  exact ((h.comp (p.trans v)).eq (nameLow s a (appLow (R:=R) (program_pr pr_zeros) col)
    (real d))).and ((appLow (R:=R) (program_pr pr_column) ((f.stateLow s).pair G a)).eq
    (col.next G))

def Release (z t : M.R) := ∃ α p, z = G.pair α p ∧
  (∃ b, Past W F p b ∧ (axis W).lt b (stamp G α)) ∧
  G.edge F (stamp G α) (G.col t G.zero) ∧
  Grow f (stamp G α) p (G.col t G.zero) ∧ Static f t

theorem releaseLow : Binary (M:=M) (Release W F f) := by
  intro _ _ _ _ z t
  refine exR ?_
  intro _ _ _ i _ α
  refine exR ?_
  intro _ _ _ j _ p
  have l := i.trans j
  have b := real (j.real α)
  have a := (Real.const (G.numeral G.one)).pair G b
  have v := real (l.real t)
  have y := G.col_def v (Local.Num.const G.zero)
  refine ((real (l.real z)).eq (b.pair G (real p))).and (Simple.and (exR ?_)
    ((a.edge G y (Term.const _)).and ((growLow f a (real p) y).and (staticLow f v))))
  exact fun _ k _ u => (pastLow W F (real (k.real p)) (real u)).and
    ((real u).binary (a.comp k) (axisPaid W).low.lt)

def issued := (binary_family G (releaseLow W F f)).choose

theorem released (z t : M.R) : G.edge (issued W F f) z t ↔ Release W F f z t :=
  (binary_family G (releaseLow W F f)).choose_spec z t

def Bottom (q t : M.R) := ∃ tok, G.edge (tokens W F) q tok ∧ Origin f (issued W F f) q tok t

theorem bottomLow : Binary (M:=M) (Bottom W F f) := by
  intro _ _ _ _ q t
  exact exR fun _ k _ u => (G.edge_def (Term.const _) (k.real q) u).and
    (originLow f _ (real (k.real q)) (real u) (real (k.real t)))

def bottom (cmp : M.F) : Pools G := ⟨(binary_family G (bottomLow W F f)).choose,cmp⟩

theorem bottomAt (cmp : M.F) {q tok : M.R} (u : G.edge (tokens W F) q tok) (t : M.R) :
    ((bottom W F f cmp).row q).has t ↔ Origin f (issued W F f) q tok t := by
  refine ((binary_family G (bottomLow W F f)).choose_spec q t).trans ?_
  refine ⟨?_,fun o => ⟨tok,u,o⟩⟩
  rintro ⟨b,v,h⟩
  obtain rfl := uniqueToken W F u v
  exact h

variable {W F f} {q tok : M.R} {n : ℕ} {D : Frozen G}

/-- Each step is written by an actual extension at the chosen stamp. The
static alias is fixed at the first positive position (possibly exhausted).
The extra conclusion supplies any lower entrance visible at that position. -/
theorem issue (facts : Facts M) (c : Chart G (axis W) (Update f) F)
    (u : G.edge (tokens W F) q tok) {i s a j b r : M.N} {d x : M.R}
    (src : (T f D (axisPaid W) F n).Offer (G.col q i))
    (eq : G.col q i = G.pair x (name G s a j d))
    (inside : InHeight R (R.pair a j) b) (link : Link R (f.p.stateAt s) b a)
    (col : program pr_column R (R.pair (f.p.stateAt s) b) = R.S r) :
    ∃ e, let t := name G s b (limit R r) e
         G.edge F (stamp G (G.pair q tok)) (mother G s b e) ∧
         Origin f (issued W F f) q tok t ∧
         ∀ g cmp, First f g s b (limit R r) → f.Points s b (limit R r) a →
           ((fullTarget f (axisPaid W) F g cmp).row (G.pair q tok)).has t := by
  obtain ⟨_,k,H,h,_⟩ := offer f (D.sources f n _) src eq
  obtain ⟨β,⟨hb,prev⟩,lt⟩ := ((tokenAt W F q tok).mp u).1 i
  rw [eq,name,(Rows.fields _ _ _).2] at prev
  obtain ⟨t,L,U,A,log,z⟩ := chartRegistered c hb prev
  obtain ⟨ts,rfl,rfl⟩ := motherInj z
  subst t
  let α := G.pair q tok
  have sent : Sent f s (R.M.atIndex U L) b (data G L U A) α :=
    ⟨q,tok,i,j,x,k,H,rfl,eq,h,inside⟩
  have step := (step_iff f facts _ _ _).mpr link
  obtain ⟨V,B,_,last',pre,tag,w⟩ := addChild facts c (stamped W α) log step
    (.inr ⟨α,rfl,sent⟩) (.inr ⟨β,prev,hb,lt⟩)
  let e := data G (R.M.S L) V B
  refine ⟨e,w,⟨i,_,_,j,_,x,b,_,e,eq,?_,rfl,inside,link⟩,?_⟩
  · apply (released W F f _ _).mpr
    rw [Release,aliasMother]
    refine ⟨α,_,rfl,⟨β,⟨hb,prev⟩,lt⟩,w,⟨s,L,U,A,V,B,rfl,?_,pre,tag,?_,?_⟩,_,_,_,_,rfl,col⟩
    · rw [last']
    · rwa [last']
    rw [last']; exact .inr ⟨α,rfl,sent⟩
  intro g cmp first' pt
  obtain ⟨p,J,slot,res⟩ := pt
  apply (fullAt (axisPaid W) c _ _ _ _).mpr
  refine ⟨s,R.M.S L,V,B,limit R r,?_,?_,⟨L,J,R.M.lt_next _,tag,?_⟩,?_⟩
  · rw [last']; exact ⟨_,stamped W α,w⟩
  · rwa [last']
  · rw [last',←pre.1 L le_rfl,resolveNumber facts res]; exact slot
  rw [last']

end
end R5TRFibres
