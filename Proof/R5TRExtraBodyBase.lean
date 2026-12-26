import R5TRExtraOrder
import R5TRMixedBody
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
namespace R5TRExtraBody
open R5TRNeighbors
open R5TRLastWord (trunk)
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}
open R5TRLastWord (Reads)
open R5TRPropagate (limit Table entry)
open R5TRAssembly.Request (allSlots)
open R5TRClosed (physicalAddr record)
open R5TRClosedKeys (trunkLow countLow childLow)
open R5TRTerminal (Read Body Children selected good)
open R5TRSibling (AtName dictionary firstKey Chain)
open R5TRBooks (col domainAt graphAt)
open R5TRMixed (rootAt oldIndex currentIff)
open OmegaY.PTO.Gap.SetTree (Term)
variable {facts : Facts M} {u v w e τ γ : M.R} {X : Type} {Γ : Ctx M X}
  {A : Axis M} {L U : M.N} {V tag : M.R}
/-- 允许按起点筛选。实际签发行 F 与构表时的全表 raw 分开。 -/
structure Sheet (f : Frame path R) (facts : Facts M) where
  w : HasW G
  W : Window G
  F : M.F
  raw : M.F
  chart : Chart G (axis W) (R5TRExtraLog.Update f) raw
  sub : ∀ {b p}, (axis W).has b → G.edge F b p → G.edge raw b p
  keep : ∀ {s L U V b n E B c}, (axis W).has b →
    G.edge F b (mother G s (R.M.atIndex U L) (data G L U V)) →
    R.M.atIndex E 0 = R.M.atIndex U 0 → (axis W).has c →
    G.edge raw c (mother G s (R.M.atIndex E n) (data G n E B)) →
    G.edge F c (mother G s (R.M.atIndex E n) (data G n E B))

def full (facts : Facts M) (w : HasW G) (chart : Chart G (axis W) (R5TRExtraLog.Update f) F) :
    Sheet f facts := ⟨w,W,F,F,chart,fun _ e => e,fun _ _ _ _ e => e⟩
variable {T : Sheet f facts}
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q τ
local notation "H₀" => trunk R (f.p.stateAt s) a
local notation "B₀" => physicalAddr R a (root R a H₀ i)
local notation "D₀" => dictionary T.W f facts

abbrev Sheet.D (T : Sheet f facts) := dictionary T.W f facts

theorem Sheet.written (T : Sheet f facts) (h : Written G (axis T.W) T.F p) :
    Written G (axis T.W) T.raw p := by
  obtain ⟨b,u,v⟩ := h
  exact ⟨b,u,T.sub u v⟩

theorem Sheet.log (T : Sheet f facts) (h : Written G (axis T.W) T.F p) : R5TRExtraLog.Registered f p := by
  obtain ⟨_,u,v⟩ := T.written h
  exact R5TRExtraLog.chartRegistered T.chart u v

theorem Sheet.back (T : Sheet f facts) : R5TRExtraOrder.Back T.W T.F f := by
  intro t y ht w
  obtain ⟨s,n,U,V,E,B,rfl,h,p,g,o⟩ := R5TRExtraOrder.actual T.chart _ _ ht (T.sub ht w)
  refine ⟨_,_,_,_,_,_,rfl,h,p,g,o.imp_right ?_⟩
  rintro ⟨b,⟨hb,v⟩,l⟩
  exact ⟨b,⟨hb,T.keep ht w (p.1 0 (R.M.zero _)) hb v⟩,l⟩

theorem rawToken (t : G.edge (tokens T.W T.F) Q τ) : G.edge (tokens T.W T.raw) Q τ := by
  have w (i) : Written G (axis T.W) T.F (Rows.mother G (G.col Q i)) := by
    obtain ⟨b,⟨m,r⟩,_⟩ := ((tokenAt ..).mp t).1 i
    exact ⟨b,m,r⟩
  exact (T.back.tokenIff (R5TRExtraOrder.actual T.chart) w (fun i => T.written (w i))).mp t

theorem prev (tok : G.edge (tokens T.W T.F) Q τ) (eq : G.col (G.col q z) G.zero = mother G s a p) :
    ∃ β, Past T.W T.F (mother G s a p) β ∧ (axis T.W).lt β (stamp G σ) := by
  obtain ⟨β,⟨hb,w⟩,lt⟩ := ((tokenAt _ _ _ _).mp tok).1 (G.pack z G.zero)
  rw [R5TRAssembly.Request.motherAt,Ground.pack,G.ar.raw.left_pair,eq] at w
  exact ⟨β,⟨hb,w⟩,lt⟩

theorem issue (tok : G.edge (tokens T.W T.F) Q τ) (eq : G.col (G.col q z) G.zero = mother G s a p)
    (link : Link R (f.p.stateAt s) b a) :
    ∃ e, G.edge T.F (stamp G σ) (mother G s b e) ∧
      R5TRExtraLog.Grow f (stamp G σ) (mother G s a p) (mother G s b e) := by
  obtain ⟨β,⟨hb,w⟩,_⟩ := prev tok eq
  obtain ⟨d,g,gr⟩ := R5TRExtraLog.issue facts T.chart (rawToken tok) eq link
  refine ⟨d,?_,gr⟩
  obtain ⟨_,_,_,_,_,_,h,e,u,_⟩ := gr
  rw [h] at w
  rw [e] at g ⊢
  exact T.keep hb w (u.1 0 (R.M.zero _)).symm (stamped _ _) g

/-- 首切行仅由实际签名、静态别名和完整冻结词确定。 -/
def row (T : Sheet f facts) (γ : M.R) : Axis M :=
  ⟨fun x => Static f x ∧ G.edge T.F γ (G.col x G.zero),
   fun x y => G.edge (R5TRExtraOrder.cmp f T.W facts) (firstKey f x) (firstKey f y)⟩

theorem rowDefined (T : Sheet f facts) (γ : M.R) : (row T γ).Defined :=
  ⟨fun x => (staticLow f (real x)).and ((Real.const γ).edge G
    (G.col_def (real x) (Local.Num.const _)) (Term.const _)),fun x y =>
      (R5TRSibling.firstKeyLow f (real x)).edge G (R5TRSibling.firstKeyLow f (real y)) (Term.const _)⟩

theorem rowTrans (T : Sheet f facts) (γ : M.R) : Transitive (row T γ) := by
  intro x y z hx hy hz a b
  obtain ⟨_,p,_⟩ := R5TRLastWord.available T.D hx.1 (program pr_skip R (col f x))
  obtain ⟨_,q,_⟩ := R5TRLastWord.available T.D hy.1 (program pr_skip R (col f y))
  obtain ⟨_,r,_⟩ := R5TRLastWord.available T.D hz.1 (program pr_skip R (col f z))
  rw [R5TRLastWord.readAt] at p q r
  exact (R5TRExtraOrder.edge facts p r).mpr (R5TRLastWord.trans p q r
    ((R5TRExtraOrder.edge facts p q).mp a) ((R5TRExtraOrder.edge facts q r).mp b))

def Member (T : Sheet f facts) (q x : M.R) := ∃ τ, G.edge (tokens T.W T.F) (allSlots G q) τ ∧
  (row T (stamp G (G.pair (allSlots G q) τ))).has x

theorem memberLow (T : Sheet f facts) : Binary (M:=M) (Member T) := by
  intro _ _ _ _ q x
  refine exR ?_
  intro _ _ _ h _ t
  have v := R5TRAssembly.Request.low G (real (h.real q))
  have a := real (h.real x)
  exact (v.edge G (real t) (Term.const _)).and ((staticLow f a).and
    (((Real.const _).pair G (v.pair G (real t))).edge G (G.col_def a (Local.Num.const _)) (Term.const _)))

def pool (T : Sheet f facts) : Pools G :=
  ⟨R5TRBooks.graph G (memberLow T),R5TRBooks.relation f (R5TRExtraOrder.cmp f T.W facts)
    (R5TRPropagate.event G G.zero false)⟩

theorem poolAt (tok : G.edge (tokens T.W T.F) Q τ) : (pool T).row q = row T (stamp G σ) := by
  apply axisEq
  · intro x
    refine (graphAt G (memberLow T) q x).trans ⟨?_,fun h => ⟨_,tok,h⟩⟩
    rintro ⟨_,t,h⟩
    obtain rfl := uniqueToken _ _ tok t
    exact h
  intro x y
  refine (R5TRBooks.relationAt f _ _ q x y).trans ?_
  have eq (z) : R5TRBooks.pos f (R5TRPropagate.event G G.zero false) z = program pr_skip R (col f z) := by
    rw [R5TRBooks.finitePos,Ground.zero,f.p.zero,R5TRPropagate.starts R facts]
  rw [R5TRBooks.Less,eq,eq]; rfl

theorem exactRange (tok : G.edge (tokens T.W T.F) Q τ) :
    (∃ j e, ((pool T).row q).has (name G s b j e)) ↔
      ∃ i a d, G.col (G.col q i) G.zero = mother G s a d ∧ Link R (f.p.stateAt s) b a := by
  rw [poolAt tok]
  constructor
  · rintro ⟨j,e,_,g⟩
    rw [aliasMother] at g
    exact (R5TRExtraLog.exactRange facts T.chart (rawToken tok)).mp ⟨e,T.sub (stamped _ _) g⟩
  rintro ⟨i,a,d,h,l⟩
  obtain ⟨e,g,_⟩ := issue tok h l
  obtain ⟨c,_,src,_⟩ := (step_iff f facts _ _ _).mpr l
  exact ⟨limit R c,e,⟨_,_,_,_,rfl,src⟩,by rw [aliasMother]; exact g⟩

theorem freeRange (w : HasW G) (c : Chart G (axis W) (R5TRExtraLog.Update f) F) (facts : Facts M) :
    (∃ j e, (row (full facts w c) (free G (G.numeral G.zero))).has (name G s b j e)) ↔
      ∃ a, Closed f s a ∧ Step f s a b := by
  constructor
  · rintro ⟨_,e,_,g⟩
    rw [aliasMother] at g
    exact (R5TRExtraLog.firstIff facts c).mp ⟨e,g⟩
  intro h
  obtain ⟨d,g⟩ := (R5TRExtraLog.firstIff facts c).mpr h
  obtain ⟨_,_,c,_,src,_⟩ := h
  exact ⟨limit R c,d,⟨_,_,_,_,rfl,src⟩,by rw [aliasMother]; exact g⟩
end
end R5TRExtraBody
