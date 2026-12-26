import R5TRClosedSelect
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRReselectStart
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRTrack R5TRFibres R5TRAssembly R5TRClosedSelect
open R5TRPropagate (Window)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {N : Axis M} {W : Window G} {F : M.F} {i b s : M.N} {A tag y : M.R}

/-- 保留整条日志的初址。允许按任意物理闭根谓词筛选。 -/
def Gate (f : Frame path R) (N : Axis M) (F : M.F) :=
  ∃ (B : M.F) (ok : M.N → M.N → Prop), Chart G N (Update f) B ∧
    (∀ t, N.has t → ∀ p, G.edge F t p → G.edge B t p) ∧
    ∀ t, N.has t → ∀ s L D A b,
      G.edge F t (mother G s b (data G L D A)) ↔
      G.edge B t (mother G s b (data G L D A)) ∧ ok s (R.M.atIndex D 0)

open OmegaY.PTO.Gap.SetTree (Term)

/-- 只限制初发的实际递归。 -/
def guarded (a : Start f facts) (H : M.F) (t y : M.R) :=
  ∃ p, M.upper p (table f) ∧ Grow f t p y ∧
    ((Root G p ∧ Seeded a p ∧ ∃ tok, t = free G tok) ∨ ∃ β, G.edge H β p)

theorem guardedLow (a : Start f facts) : Lower (M:=M) (guarded a) := by
  intro _ _ _ _ _ h t y
  refine exR ?_
  intro _ _ _ i _ p
  refine (Simple.elem p (Term.const _)).and ((growLow f (real (i.real t)) (real p)
    (real (i.real y))).and (Simple.or ((rootLow G p).and ((seededLow a p).and (exR ?_))) (exR ?_)))
  · exact fun _ j _ tok => (real ((i.trans j).real t)).eq ((Real.const _).pair G (real tok))
  exact fun _ j _ b => G.edge_def ((i.trans j).fam h) b (j.real p)

/-- 在整个实数域重建 Earlier，不能只检查可拆成对子的位置。 -/
theorem chart (a : Start f facts) : Chart G (axis a.W) (guarded a) (writes a) := by
  intro t ht
  obtain ⟨H,h,_⟩ := a.writes t ht
  obtain ⟨K,k⟩ := unary_family G.low (P:=fun z => M.upper z H ∧ M.upper z (writes a))
    (fun z => (Simple.elem z (Term.const _)).and (Simple.elem z (Term.const _)))
  have prev : Earlier G (axis a.W) (writes a) t K := by
    intro z
    rw [k,h]
    refine ⟨fun ⟨⟨_,p⟩,e⟩ => ⟨e,p⟩,?_⟩
    rintro ⟨e,β,hβ,l,p,rfl⟩
    exact ⟨⟨((writesAt a β p).mp e).1,β,hβ,l,p,rfl⟩,e⟩
  refine ⟨K,prev,fun y => ?_⟩
  simp only [guarded,prev.read,R5TRClosedSelect.recursion ht]

/-- 原 Update 恰要求每次自由初发都能通过闭根检查。 -/
theorem full_iff (a : Start f facts) : Chart G (axis a.W) (Update f) (writes a) ↔
    ∀ t p y, (axis a.W).has t → M.upper p (table f) → Grow f t p y →
      Root G p → (∃ tok, t = free G tok) → Seeded a p := by
  constructor
  · intro c t p y h m g r e
    have z := (chartAt c h).mpr ⟨p,m,g,.inl ⟨r,e⟩⟩
    exact backGrow m g ((writesAt a t y).mp z).2
  intro all t h
  obtain ⟨K,k,l⟩ := chart a t h
  refine ⟨K,k,fun y => (l y).trans ?_⟩
  constructor
  · rintro ⟨p,m,g,r⟩
    exact ⟨p,m,g,r.imp_left fun o => ⟨o.1,o.2.2⟩⟩
  rintro ⟨p,m,g,r⟩
  exact ⟨p,m,g,r.imp_left fun o => ⟨o.1,all t p y h m g o.1 o.2,o.2⟩⟩

/-- 若硬套原 Chart，需保留整个自由首池，包含未入选项。 -/
theorem full_pool (a : Start f facts) : Chart G (axis a.W) (Update f) (writes a) ↔
    R5TRClosed.firstPool a = initial a := by
  constructor
  · intro c
    refine axisEq ?_ (fun _ _ => Iff.rfl)
    intro x
    refine ⟨fun v => ⟨v,?_⟩,fun v => v.1⟩
    obtain ⟨s,b,d,r,u,_,_,_,rfl,g⟩ := R5TRClosed.fromRoot a v
    rw [aliasMother]
    have h : (axis a.W).has (free G (G.numeral G.zero)) := .inl ⟨_,rfl,rfl⟩
    obtain ⟨p,m,grow,old⟩ := (chartAt a.writes h).mp g
    rcases old with o|⟨β,_,_,l⟩
    · exact along ((full_iff a).mp c _ _ _ h m grow o.1 o.2) grow
    exact (R5TRPrice.noFree a.W l).elim
  intro eq
  apply (full_iff a).mpr
  intro t p y ht m g r e
  have w := (chartAt a.writes ht).mpr ⟨p,m,g,.inl ⟨r,e⟩⟩
  apply backGrow m g
  have val : t = free G (G.numeral G.zero) := by
    rcases ht with ⟨_,rfl,rfl⟩|⟨_,_,q⟩
    · rfl
    obtain ⟨_,e⟩ := e
    exact (G.ar.succ_ne _ (G.numeral_inj (G.pair_eq (q.trans e)).1)).elim
  obtain ⟨s,L,D,B,E,C,_,rfl,_,_,⟨c,_,src,_⟩,_⟩ := g
  let x := name G s (R.M.atIndex E (R.M.S L)) (R5TRPropagate.limit R c) (data G (R.M.S L) E C)
  have mem : (R5TRClosed.firstPool a).has x := (R5TRClosed.memFirst a _).mpr
    ⟨⟨_,_,_,_,rfl,src⟩,by rw [←val,show G.col x G.zero = _ from aliasMother G _ _ _ _]; exact w⟩
  rw [eq] at mem
  have z : Seeded a (G.col x G.zero) := mem.2
  rw [show G.col x G.zero = _ from aliasMother G _ _ _ _] at z
  exact z

theorem gate (a : Start f facts) : Gate f (axis a.W) (writes a) := by
  refine ⟨a.F,fun s x => ∃ i, R5TRClosed.record G s x = R5TRJoined.root G
    (G.col (R5TRJoined.chosen a).choose i),a.writes,fun _ _ _ e => ((writesAt a _ _).mp e).1,?_⟩
  intro t ht s L D A b
  rw [writesAt]
  constructor
  · rintro ⟨g,_,_,_,_,_,e,k⟩
    obtain ⟨rfl,_,d⟩ := motherInj e
    obtain ⟨rfl,rfl,rfl⟩ := dataInj d
    exact ⟨g,k⟩
  rintro ⟨g,k⟩
  obtain ⟨_,_,_,_,log,e⟩ := chartRegistered a.writes ht g
  obtain ⟨rfl,_,d⟩ := motherInj e
  obtain ⟨rfl,rfl,rfl⟩ := dataInj d
  exact ⟨g,_,_,_,_,log,e,k⟩

theorem read (a : Gate f N F) (u : N.has tag) (v : G.edge F tag y) :
    ∃ p, M.upper p (table f) ∧ Grow f tag p y ∧
      ((Root G p ∧ ∃ tok, tag = free G tok) ∨ ∃ β, G.edge F β p ∧ N.has β ∧ N.lt β tag) := by
  obtain ⟨B,ok,c,sub,atLog⟩ := a
  obtain ⟨p,r,g,k⟩ := (chartAt c u).mp (sub _ u _ v)
  refine ⟨p,r,g,?_⟩
  rcases k with z | ⟨β,e,h,l⟩
  · exact .inl z
  obtain ⟨s,L,D,A,E,C,rfl,rfl,pre,_⟩ := g
  have z := ((atLog _ u _ _ _ _ _).mp v).2
  rw [←pre.1 0 (R.M.zero _)] at z
  exact .inr ⟨β,(atLog _ h _ _ _ _ _).mpr ⟨e,z⟩,h,l⟩

theorem extend (facts : Facts M) (a : Gate f N F) (u : N.has tag)
    {s L D b : M.N} {A : M.R} (h : Log f s L D A)
    (e : Step f s (R.M.atIndex D L) b)
    (z : Issued f s (R.M.atIndex D L) b (data G L D A) tag)
    (v : ∃ β, G.edge F β (mother G s (R.M.atIndex D L) (data G L D A)) ∧ N.has β ∧ N.lt β tag) :
    ∃ E B, Log f s (R.M.S L) E B ∧ R.M.atIndex E (R.M.S L) = b ∧
      Prefix R G L E D B A ∧ G.col B L = tag ∧
      G.edge F tag (mother G s b (data G (R.M.S L) E B)) := by
  obtain ⟨_,_,c,_,atLog⟩ := a
  obtain ⟨β,g,hβ,l⟩ := v
  obtain ⟨p,k⟩ := (atLog _ hβ _ _ _ _ _).mp g
  obtain ⟨E,B,r,i,pre,t,w⟩ := addChild facts c u h e z (.inr ⟨β,p,hβ,l⟩)
  exact ⟨E,B,r,i,pre,t,(atLog _ u _ _ _ _ _).mpr ⟨w,by rw [←pre.1 0 (R.M.zero _)]; exact k⟩⟩

variable {L U : M.N}

/-- 重发即便发生在零址，也只用已实写日志的初址。 -/
theorem reissue (facts : Facts M) (chart : Gate f (axis W) F)
    (mem : (axis W).has tag)
    (e : G.edge F tag (mother G s (R.M.atIndex U L) (data G L U A)))
    (lt : i < L) (step : Step f s (R.M.atIndex U i) b)
    (res : program pr_resolve R (R.pair b (program pr_number R (R.M.atIndex U L))) =
      R.S (R.M.atIndex U L)) :
    ∃ C V E B, Prefix R G (R.M.S i) U C A V ∧ (axis W).has (G.col A i) ∧
      G.edge F (G.col A i) (mother G s (R.M.atIndex U (R.M.S i)) (data G (R.M.S i) C V)) ∧
      Prefix R G i U E A B ∧ R.M.atIndex E (R.M.S i) = b ∧ G.col B i = G.col A i ∧
      Log f s (R.M.S i) E B ∧ G.edge F (G.col A i) (mother G s b (data G (R.M.S i) E B)) := by
  obtain ⟨_,_,c,_,atLog⟩ := chart
  obtain ⟨w,k⟩ := (atLog _ mem _ _ _ _ _).mp e
  obtain ⟨C,V,E,B,p,h,x,q,j,t,g,y⟩ := R5TRNeighbors.reissue facts c mem w lt step res
  exact ⟨C,V,E,B,p,h,(atLog _ h _ _ _ _ _).mpr ⟨x,by rw [p.1 0 (R.M.zero _)]; exact k⟩,
    q,j,t,g,(atLog _ h _ _ _ _ _).mpr ⟨y,by rw [q.1 0 (R.M.zero _)]; exact k⟩⟩
end
end R5TRReselectStart
