import R5TRClosedSelectFirst
/- The closed-key graph is read on the physical projection of the original rate choice. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedSelect
open R5TRClosedKeys
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock
open R5TRSplit (startAt total part)
open R5TRLastWord (trunk)
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
open TBMS.Native (Expr ExprLt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R)
open R5TRClosed (pr_norm physicalAddr record firstPool pool)
open R5TRSplit (owner root body piece count raw)
open R5TRClosedList (Live)
open R5TRReadback (Frozen)
open R5TRAssembly (Start)
open R5TRBooks (col)
open R5TRFibres (Static axis)
open R5TRPropagate (limit Table)
open R5TRTerminal (good Read Children)
open R5TRClosed (shortChosen)
variable {f} {s a i b j t k : M.N} {q p x y : M.R} {facts : Facts M} (A : Start f facts)
local notation "freeName" => free G (G.numeral G.zero)
local notation "Q" => physical A

def oldRead : Read G (R5TRClock.filter (alphabet f Q) (G.edge (parts f Q) (G.numeral R.zero)))
    (good G (pool f)) where
  graph := graph Q A (G.numeral R.zero)
  total := by
    rintro x ⟨_,d⟩
    obtain ⟨s,a,i,p,e,v⟩ := (partAt f Q _ _).mp d
    have z := (G.numeral_inj e).symm
    refine ⟨record G s (addr f s a i),?_,(graphAt Q A _ _ _).mpr ⟨_,_,_,⟨p,e,v⟩,.inl ⟨rfl,rfl⟩⟩⟩
    exact paidChild p (isClosed (facts:=facts) p z)
  strict := by
    intro x y u v _ _ l _ _ g d
    obtain ⟨s,a,i,⟨p,e,rfl⟩,m⟩ := (graphAt Q A _ _ _).mp g
    obtain ⟨t,b,k,⟨r,j,rfl⟩,n⟩ := (graphAt Q A _ _ _).mp d
    obtain ⟨_,rfl⟩ := m.resolve_right (fun h => h.1 rfl)
    obtain ⟨_,rfl⟩ := n.resolve_right (fun h => h.1 rfl)
    exact closedStrict (facts:=facts) p r (G.numeral_inj e).symm (G.numeral_inj j).symm l

variable (f) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G)
local notation "T" => Start.actual f facts w sch
local notation "V" => physical T

def newRead (z : M.R) (nz : z ≠ G.numeral R.zero) :
    Read G (R5TRClock.filter (alphabet f V) (G.edge (parts f V) z)) (initial T) where
  graph := graph V T z
  total := by
    rintro x ⟨_,d⟩
    obtain ⟨s,a,i,p,e,v⟩ := (partAt f V _ _).mp d
    obtain ⟨y,mem,u⟩ := issue T p (fun h => nz (e.trans (congrArg G.numeral h)))
    exact ⟨y,keepAlias p mem u,(graphAt V T _ _ _).mpr ⟨_,_,_,⟨p,e,v⟩,.inr ⟨nz,u⟩⟩⟩
  strict := by
    intro x y u v _ _ l hu hv g d
    obtain ⟨s,a,i,⟨p,e,rfl⟩,m⟩ := (graphAt V T _ _ _).mp g
    obtain ⟨t,b,k,⟨r,j,rfl⟩,n⟩ := (graphAt V T _ _ _).mp d
    exact firstStrict w sch p r (G.numeral_inj (e.symm.trans j)) l hu.1 hv.1
      (m.resolve_left (fun h => nz h.1)).2 (n.resolve_left (fun h => nz h.1)).2

def children : Children G (initial T) where
  letters := alphabet f V
  defined := defined f V
  linear := linear f V facts
  groups := numbers G
  paid := numbersPaid G
  parts := parts f V
  cover := by
    rintro _ ⟨s,a,i,p,rfl⟩
    exact ⟨_,⟨_,rfl⟩,(partAt f V _ _).mpr ⟨_,_,_,p,rfl,rfl⟩⟩
  priority := by
    intro z c x y _ _ _ _ d g l
    obtain ⟨s,a,i,p,rfl,rfl⟩ := (partAt f V _ _).mp d
    obtain ⟨t,b,k,r,rfl,rfl⟩ := (partAt f V _ _).mp g
    rcases priority facts p r l with h|⟨h,_⟩
    · exact .inl ⟨_,_,rfl,rfl,by rw [R.less]; exact h⟩
    exact .inr (congrArg G.numeral h)
  source := by
    intro z _
    by_cases e : z = G.numeral R.zero
    · subst z; exact .inr ⟨_,R5TRTerminal.closedLow f _,⟨oldRead T⟩⟩
    exact .inl ⟨newRead f facts w sch z e⟩


def body : R5TRTerminal.Body G (R5TRTerminal.selected G (pool f) V) (initial T) :=
  R5TRClosedList.body facts (children f facts w sch) (keys f V facts)

theorem bad : Bad G (initial T) :=
  R5TRTerminal.readback w (R5TRTerminal.closedLow f _) (initialLow T) (descends T) (body f facts w sch)

theorem choice : ∃! v, Chosen G (T).P (initial T) v := by
  apply chooseBad G _ _ (T).price.paid (initialLow T) _ (bad f facts w sch)
  exact fun _ h => (T).price.support _ (R5TRClosed.inDomain T h.1)
end
end R5TRClosedSelect
