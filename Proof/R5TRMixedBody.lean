import R5TRMixedEarlier
import R5TRSiblingProxy
import R5TRMixedSources
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRMixed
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
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

open R5TRAssembly (Start Span)
open R5TRAssembly.Request (allSlots)
open R5TRClosed (physicalAddr record)
open R5TRClosedKeys (trunkLow countLow childLow)
open R5TRTerminal (Read Body Children selected good)
open R5TRPropagate (limit)
open R5TRSibling (Fork AtName dictionary)
open R5TRBooks (col domainAt)
variable {f} {facts : Facts M} {T : Start f facts} {ρ : Span T}
  {u v w e τ γ : M.R} {X : Type} {Γ : Ctx M X}
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q τ
local notation "H₀" => trunk R (f.p.stateAt s) a
local notation "B₀" => physicalAddr R a (root R a H₀ i)
local notation "D₀" => dictionary T.W f facts
local notation "mixed" => Pools.row (R5TRSibling.pool T) q

open R5TRJoined (Actual Bodies)
open R5TRAssembly (Request.pool)
open R5TRBooks (graphAt)
open R5TRSibling (Bounded Proxies)

def children (d : Actual T) (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (seed : PaidClosed T q) (test : Earlier T q) : Children G (mixed) where
  letters := (keys T q).alphabet
  defined := (keys T q).defined
  linear := (keys T q).linear
  groups := prices G (colors T.D) 4
  paid := pricesPaid T.w (colorsPaid T.D) 4
  parts := parts G
  cover := by
    intro x h
    exact ⟨price G x,priced h.1 G.zero 4,
      (graphAt G (E:=fun z x => price G x = z) (partsLow G) _ _).mpr rfl⟩
  priority := by
    rintro b c x y _ _ hx hy e g ⟨i,win⟩
    rw [←same (T:=T) (q:=q) ⟨hx,e⟩,←same (T:=T) (q:=q) ⟨hy,g⟩]
    exact monotone win 4
  source := fun b _ => source d v tok seed test b

/-- The graph is the actual row at each terminal mother, in the given chosen stream. -/
def body (d : Actual T) (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (seed : Roots T q) (test : Earlier T q) : Body G (selected G ρ.mothers q) (mixed) :=
  ⟨children d v tok (paidOfRoots seed) test,rows d.tail v⟩

theorem bodies (d : Actual T) (v : Chosen G T.P ρ.mothers q)
    (seed : Roots T q) (test : Earlier T q) (small : Bounded f q) : Bodies ρ q := by
  obtain ⟨τ,t,_⟩ := ρ.token v
  exact .inr ⟨small,⟨body d v t seed test⟩⟩

theorem route {C : R5TRAssembly.Codes G} {A : Axis M} (d : Actual T) (v : Chosen G T.P ρ.mothers q)
    (tok : G.edge (tokens T.W T.F) Q τ) (seed : Roots T q) (test : Earlier T q)
    (cover : Bounded f q ∨ ∃ b, Nonempty (Proxies ρ q τ b))
    (one : T.Exit Q τ) (tests : ρ.Tests C σ A (m-1)) :
    Nonempty (R5TRClock.Route G ((R5TRAssembly.Request.pool T).row q)
      ((ρ.p.full T ρ.top).row (stamp G σ))) :=
  R5TRSibling.route d.tail d.price v tok cover (body d v tok seed test) one tests

def bodyOfPaid (d : Actual T) (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (paid : PaidClosed T q) : Body G (selected G ρ.mothers q) (mixed) :=
  ⟨children d v tok paid (earlier d q),rows d.tail v⟩

/-- The physical old comparison needs no additional premise. -/
def bodyOfRoots (d : Actual T) (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (seed : Roots T q) : Body G (selected G ρ.mothers q) (mixed) :=
  body d v tok seed (earlier d q)

theorem bodiesOfRoots (d : Actual T) (v : Chosen G T.P ρ.mothers q)
    (seed : Roots T q) (small : Bounded f q) : Bodies ρ q :=
  bodies d v seed (earlier d q) small

theorem routeOfRoots {C : R5TRAssembly.Codes G} {A : Axis M}
    (d : Actual T) (v : Chosen G T.P ρ.mothers q)
    (tok : G.edge (tokens T.W T.F) Q τ) (seed : Roots T q)
    (cover : Bounded f q ∨ ∃ b, Nonempty (Proxies ρ q τ b))
    (tests : ρ.Tests C σ A (m-1)) :
    Nonempty (R5TRClock.Route G ((R5TRAssembly.Request.pool T).row q)
      ((ρ.p.full T ρ.top).row (stamp G σ))) :=
  route d v tok seed (earlier d q) cover (R5TRJoined.lastExit d v τ) tests
end
end R5TRMixed
