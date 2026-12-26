import R5TRExtraStartStep
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
namespace R5TRExtraStart
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres
open R5TRPropagate (Window event Register)
open R5TRBooks (Picked InUnion cells names namesPaid domainAt)
open Port.R5TRAssembly (Start)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {W : Window G} {F C S : M.F} {P : Axis M} {x y A tag : M.R} {s L U i : M.N}
open R5TRPropagate (Table)
open R5TRBooks (pos domain)
open R5TRLastWord (Reads onSource readExists)
variable {a : Start f facts} {q tok : M.R} {T : Rows G}
open R5TRPropagate (old last)
open R5TRHigher (Run)
open Port.R5TRAssembly (Program)
open Port.R5TRCursor (program)
variable {n : ℕ} {st : Stage G} {u : Program.State a st}
local notation "α" => G.pair q tok
local notation "first₀" => event G G.zero false
local notation "B" => a.B α
local notation "bt" => Core.R5TRFibres.bottom a.W a.F f a.bottomCmp
open Port.R5TRJoined (row)
open Core.R5TRNeighbors (Located OldPair)
open R5TRAssembly (base)

/-- 只读当前一个下降请求，不要求整张新表的所有呈示有分块。 -/
theorem readRequest (tr : (program a).Trace n st u) (hi : n < m-1)
    (roots : Port.R5TRFinalAssembly.Ordinary a)
    (tail : a.L = Core.R5TRLastWord.L f a.W facts) (price : a.P = R5TRPrice.price f a.W a.F a.w)
    (r : (a.rows n st).Request q) (t : G.edge (tokens a.W a.F) q tok)
    (strict : Strict a q) : (bt).bad q := by
  have off : a.Offers n (a.mothersOf st) q := ⟨r.1.1,r.2⟩
  have sub := u.r.sub u.projects
  have h : Nonempty (Core.R5TRFibres.Blocks a.W a.F f a.D n a.bottomCmp q tok) := by
    unfold Port.R5TRAssembly.Start.bottomCmp Port.R5TRAssembly.Start.cmp
    rw [tail]
    apply Port.R5TRRestore.blocks facts (S:=a.H) a.writes a.w (a.lift sub off) t
    · exact fun v x y l p => ((Port.R5TRClosedStrict.bound_iff a p).mpr (roots _ hi _ u tr q off v x y l p)).2
    intro γ v x y loc pair hx hy z cz
    have tab := a.chart
    have fam := a.back (a.family sub off) (R5TRPropagate.here G G.zero false)
    have lt := strict γ v x y loc pair
    unfold row Port.R5TRAssembly.Start.cmp at lt
    rw [tail] at lt
    rw [tail,price] at tab
    exact Port.R5TROldColumn.belowPair facts a.writes tab (fun _ => fam) loc pair hx hy
      (lt hx hy ⟨z,cz.1⟩) z cz
  obtain ⟨b⟩ := h
  have lists : b.letters.Lists (a.rows n st) q :=
    ⟨b.lists.graph,b.lists.total,b.lists.valid,b.lists.first⟩
  obtain ⟨v,win,_⟩ := b.letters.extract a.w r lists ((bt).row q)
    ((bt).input.defined (bt).carrier q) (fun _ => True) (by
      intro c k
      refine (b.cases c k).imp_right fun d => ⟨trivial,d.1,?_⟩
      intro x used
      obtain ⟨_,w⟩ := d.2 x used
      exact (Core.R5TRFibres.bottomAt _ _ _ _ t _).mpr (releaseOrigin _ _ _ facts w))
  exact ⟨v,win⟩

/-- 失败只在同一真实请求上定位。若旧名比较成功，整条真实实签行坏。 -/
def Fault (n : ℕ) (u : Program.State a st) (q tok : M.R) :=
  (∃ γ v x y, Located f q v x ∧ OldPair f γ x y ∧ (row a γ).has x ∧ (row a γ).has y ∧
    Bad G (row a γ) ∧ ¬ (row a γ).lt x y) ∨
  (Bad G (bottom a q tok) ∧ (¬ a.Exit q tok ∨ (0 < n ∧ ¬ Port.R5TRDictionary.Exit u (G.pair q tok))))

theorem fault (tr : (program a).Trace n st u) (hi : n < m-1)
    (roots : Port.R5TRFinalAssembly.Ordinary a)
    (tail : a.L = Core.R5TRLastWord.L f a.W facts) (price : a.P = R5TRPrice.price f a.W a.F a.w)
    (r : (a.rows n st).Request q) (t : G.edge (tokens a.W a.F) q tok) : Fault n u q tok := by
  by_cases lt : Strict a q
  · have bad := readRequest tr hi roots tail price r t lt
    have off : a.Offers n (a.mothersOf st) q := ⟨r.1.1,r.2⟩
    right
    refine ⟨(ordinaryBottom off t) ▸ bad,or_iff_not_imp_left.mpr fun yes => ?_⟩
    have out : ¬ Port.R5TRDictionary.Exit u α := by
      intro h
      obtain ⟨p⟩ := routes tr tail off t (not_not.mp yes) h bad
      obtain ⟨_,v⟩ := p.carry bad
      exact empty off u.r.rel _ (v.1 G.zero)
    refine ⟨?_,out⟩
    rcases Nat.eq_zero_or_pos n with rfl|p
    · cases tr
      exact (out (fun _ _ _ _ adj => (adj.2.2.1.1 rfl).elim)).elim
    exact p
  left
  unfold Strict at lt
  push Not at lt
  exact lt
end
end R5TRExtraStart
