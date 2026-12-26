import R5TRSiblingTail
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRSibling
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
open R5TRLastWord
open OmegaY.PTO.Gap.SetTree (Term)
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok
local notation "B" => Pools.row (pool a) q

/-- Actual return occurrences with a late enough selected source. -/
def LateChild (a : Start f facts) (q tok : M.R) (bound : M.N) : Axis M :=
  R5TRClock.filter ((pool a).row q) (fun x => ∃ i, bound ≤ i ∧
    Fork f (G.pair (allSlots G q) tok) (G.col (G.col q i) G.zero) (G.col x G.zero))

theorem defined (a : Start f facts) (q tok : M.R) (b : M.N) : (LateChild a q tok b).Defined := by
  have h := (pool a).input.defined a.H q
  refine ⟨?_,h.lt⟩
  intro _ _ _ x
  refine (h.has x).and (exN ?_)
  intro _ _ _ u _ i
  have l := ((num i).lt (Local.Num.const b)).neg
  simp only [R.less,not_lt] at l
  exact l.and (forkLow f (Real.const _) (G.col_def (G.col_def (Real.const q) (num i)) (Local.Num.const _))
    (G.col_def (real (u.real x)) (Local.Num.const _)))

/-- A concrete, possibly multivalued graph into the actual terminal row.
No assumption about its good part or about any bad streams. -/
structure Proxies (r : Span a) (q tok : M.R) (b : M.N) where
  graph : M.F
  covers : ∀ x, (LateChild a q tok b).has x → ∃ y i u v,
    r.mothers.has y ∧ G.edge graph x y ∧
    Fork f (G.pair (allSlots G q) tok) (G.col (G.col q i) G.zero) (G.col x G.zero) ∧
    R5TRPrice.cost f y ≤ R5TRPrice.cost f x ∧
    R5TRLater.Spells a y u ∧ R5TRLater.Spells a (G.col q i) v ∧ (a.D.Lt u v ∨ u = v)
  strict : ∀ x y u v, (LateChild a q tok b).has x → (LateChild a q tok b).has y →
    ((pool a).row q).lt x y → r.mothers.has u → r.mothers.has v →
    G.edge graph x u → G.edge graph y v → r.mothers.lt u v

theorem rowDefined (r : Span a) : r.mothers.Defined := by
  rw [Span.mothers,←Page.rowAt r.sound]; exact R5TRTerminal.Initial.defined _ _ _

def Proxies.read (e : Proxies r q tok b) (actual : a.L = L f a.W facts)
    (price : a.P = R5TRPrice.price f a.W a.F a.w) (v : Chosen G a.P r.mothers q) :
    R5TRTerminal.Read G (LateChild a q tok b) (R5TRTerminal.good G r.mothers) := by
  refine ⟨e.graph,?_,fun x y u w h k l t g => e.strict x y u w h k l t.1 g.1⟩
  intro x h
  obtain ⟨y,i,u,w,hy,edge,step,cost,s,t,le⟩ := e.covers x h
  obtain ⟨_,_,_,_,_,_,eq,z,_,_,st,_⟩ := step
  rw [R5TRPrice.costAt f z] at cost
  exact ⟨y,(siblingProxy actual price v eq ((step_iff f facts _ _ _).mp st) hy cost s t le).1,edge⟩

theorem withProxies (actual : a.L = L f a.W facts) (price : a.P = R5TRPrice.price f a.W a.F a.w)
    (v : Chosen G a.P r.mothers q) (sign : G.edge (tokens a.W a.F) Q tok)
    (e : Proxies r q tok b) (bad : (pool a).bad q) : (Request.pool a).bad q := by
  by_contra old
  obtain ⟨z,h⟩ := bad
  obtain ⟨k,t⟩ := escape actual v sign h old b
  have wf := (e.read actual price v).wf (defined a q tok b)
    (R5TRTerminal.goodWF a.w (rowDefined r))
  have late (n : M.N) (l : k < n) : (LateChild a q tok b).has (G.col z n) := by
    obtain ⟨_,⟨i,j,u⟩,w⟩ := t _ l
    exact ⟨h.1 n,i,w _ _ u,u.1⟩
  obtain ⟨F,g⟩ := unary_family G.low (P:=fun x => ∃ n, M.pred lessIndex k n ∧ G.col z n = x)
    (fun x => exN fun _ u _ n => ((Local.Num.const _).lt (num n)).and
      ((G.col_def (Real.const _) (num n)).eq (real (u.real x))))
  simp only [R.less] at g
  obtain ⟨x,_,m,w⟩ := wf F ⟨_,late _ (R.M.lt_next k),(g _).mpr ⟨_,R.M.lt_next k,rfl⟩⟩
  obtain ⟨n,l,rfl⟩ := (g _).mp m
  have step : n < G.succ n := by rw [Ground.succ,f.p.succ,R.s]; exact R.M.lt_next _
  exact w _ (late _ (l.trans step)) (h.2 n) ((g _).mpr ⟨_,l.trans step,rfl⟩)

/-- A bridge into the unmodified route. Neither test for the route is inferred from issuance. -/
theorem route {C : R5TRAssembly.Codes G} {A : Axis M}
    (actual : a.L = L f a.W facts) (price : a.P = R5TRPrice.price f a.W a.F a.w)
    (v : Chosen G a.P r.mothers q) (sign : G.edge (tokens a.W a.F) Q tok)
    (cover : Bounded f q ∨ ∃ b, Nonempty (Proxies r q tok b))
    (body : R5TRTerminal.Body G (R5TRTerminal.selected G r.mothers q) (B))
    (one : a.Exit Q tok) (test : r.Tests C σ A (m-1)) :
    Nonempty (R5TRClock.Route G ((Request.pool a).row q) ((r.p.full a r.top).row (stamp G σ))) := by
  apply r.route v sign one test
  rcases cover with small|⟨b,⟨e⟩⟩
  · exact readback actual v small body
  exact withProxies actual price v sign e
    (R5TRTerminal.readback a.w (rowDefined r) ((pool a).input.defined a.H q) v.1 body)

theorem actualPrice (f : Frame path R) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G) :
    let a := Start.actual f facts w sch
    a.P = R5TRPrice.price f a.W a.F a.w := rfl

/-- All and only the old half have a registered log. Its actual return is strict. -/
theorem splitReceipt (v : Chosen G a.P r.mothers q) (sign : G.edge (tokens a.W a.F) Q tok)
    (h : (B).has x) :
    (Registered f (G.col x G.zero) ∧ ((Request.pool a).row q).has x ∧
      ∃ i s b d j k H u c e l J, G.col (G.col q i) G.zero = mother G s b d ∧
        f.At s b j k H ∧ InHeight R (R.pair b j) u ∧ x = name G s u (limit R c) e ∧
        f.At s u (program pr_skip R c) (R.S l) J ∧ program pr_resolve R (R.pair u l) = R.S b ∧
        M.pred lessIndex ((readings path).level J) ((readings path).level H)) ∨
    (¬ Registered f (G.col x G.zero) ∧ Extended a σ (G.col x G.zero) ∧
      ∃ i s b d u e, G.col (G.col q i) G.zero = mother G s b d ∧ G.col x G.zero = mother G s u e ∧
        R.left u = R.left b ∧ Link R (f.p.stateAt s) u b ∧
        ∀ j, ¬InHeight R (R.pair b j) u) := by
  rcases (member sign).mp h with o|⟨_,g⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,eq,_,src,inside,t,_,_,_,atU,res,lt⟩ :=
      R5TRLater.strictReceipt v o sign
    exact .inl ⟨(oldIff sign h).mp o,o,_,_,_,_,_,_,_,_,_,_,_,_,eq,src,inside,t,atU,res,lt⟩
  obtain ⟨_,_,_,_,_,_,eq,t,p,u,_,_,link⟩ := recover g
  exact .inr ⟨notRegistered facts p,g,_,_,_,_,_,_,eq,t,u,link,fun _ => R5TRLater.outside facts u.symm⟩
end
end R5TRSibling
