import R5TRExtraStartPhysical
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8000
namespace R5TRExtraStart
run_elab liftDecls [`R5TRReselectStart.Port.R5TRAssembly.Program.Trace.casesOn]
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

/-- 只在坏的旧行上要求严格差。 -/
def Strict (a : Start f facts) (q : M.R) := ∀ γ v x y, Located f q v x → OldPair f γ x y →
    (row a γ).has x → (row a γ).has y → Bad G (row a γ) → (row a γ).lt x y

/-- 展开三项局部条件，未假定颜色、迭代或整张表的比较。 -/
def LocalAt (n : ℕ) (u : Program.State a st) :=
  ∀ q, a.Offers n (a.mothersOf st) q → ∀ tok, G.edge (tokens a.W a.F) q tok →
    Strict a q ∧ a.Exit q tok ∧ (0 < n → Port.R5TRDictionary.Exit u (G.pair q tok))

theorem parts (tr : (program a).Trace n st u) (hi : n < m-1)
    (roots : Port.R5TRFinalAssembly.Ordinary a)
    (tail : a.L = Core.R5TRLastWord.L f a.W facts) (price : a.P = R5TRPrice.price f a.W a.F a.w)
    (h : LocalAt n u) : Core.R5TRHigher.Parts a.W a.F f facts n (a.mothersOf st) a.bottomCmp := by
  have sub := u.r.sub u.projects
  apply Port.R5TRRestore.parts tail sub
  intro q off tok t
  refine ⟨fun v x y l p => (Port.R5TRClosedStrict.bound_iff a p).mpr (roots _ hi _ u tr q off v x y l p),?_⟩
  intro γ v x y loc pair hx hy
  have tab := a.chart
  have fam := a.back (a.family sub off) (R5TRPropagate.here G G.zero false)
  have lt := (h q off tok t).1 γ v x y loc pair hx hy
  unfold row Port.R5TRAssembly.Start.cmp at hx hy lt ⊢
  rw [tail] at hx hy lt ⊢
  rw [tail,price] at tab
  intro z cz
  exact Port.R5TROldColumn.belowPair facts a.writes tab (fun _ => fam) loc pair hx hy
    (lt ⟨z,cz.1⟩) z cz

theorem physical (tr : (program a).Trace n st u) (hi : n < m-1)
    (roots : Port.R5TRFinalAssembly.Ordinary a)
    (tail : a.L = Core.R5TRLastWord.L f a.W facts) (price : a.P = R5TRPrice.price f a.W a.F a.w)
    (h : LocalAt n u) : Nonempty (f.Physical n (a.rows n st)) := by
  have d := parts tr hi roots tail price h
  let target := Core.R5TRRegistration.fullTarget f (axisPaid a.W) a.F (grade G n) u.r.rel
  refine ⟨R5TRReadback.physical a.w d.layout target ?_ ?_ ?_⟩
  · intro q tok req t
    have off : a.Offers n (a.mothersOf st) q := ⟨req.1.1,req.2⟩
    obtain ⟨_,one,out⟩ := h q off tok t
    refine routes tr tail off t one ?_ (R5TRReadback.readback a.w d.layout q req)
    rcases Nat.eq_zero_or_pos n with rfl|p
    · cases tr
      intro r s _ _ adj
      exact (adj.2.2.1.1 rfl).elim
    exact out p
  · intro q tok x req _ e
    exact locate (a:=a) (n:=n) (T:=a.rows n st) (q:=q) (tok:=tok) ⟨req.1.1,req.2⟩ _ e
  intro b x e
  obtain ⟨s,_,_,_,j,_,⟨⟨k,H,v,y⟩,_⟩,_,rfl⟩ := (Port.R5TRRegistration.fullAt (axisPaid a.W) a.writes _ _ _ _).mp e
  exact ⟨s,_,j,_,k,H,rfl,v,y⟩

end
end R5TRExtraStart
