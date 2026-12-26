import R5TRExtraPropagateBase
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRExtraPropagate
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open R5TRSibling (AtName Chain dictionary)
open R5TRExtraOrder (Back)
open R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {F H C : M.F} {W : Window G} {q tok p b d t y x s : M.R} {i j k : M.N}
  {X : Type} {Γ : Ctx M X}

variable {D : Table G}

/-- 按实际签名从老切和静态别名读全纤维。 -/
def Member (W : Window G) (F : M.F) (f : Frame path R) (H : M.F) (s x b : M.R) :=
  BeforeCut W F f H s x ∧ Tag f x (pos f s x) b

/-- 接合只查逐点方程。没有要求任何反向的实写到选择。 -/
structure Reads (W : Window G) (F : M.F) (f : Frame path R) (H : M.F) (D : Table G) : Prop where
  marks : D.selected = selected W H
  source : D.domain = domain W F f
  prior : ∀ s x, (old G).has s → G.edge D.selected s x → BeforeCut W F f H s x
  label : ∀ s x b, G.edge (D.labels s) x b ↔ Member W F f H s x b
  row : ∀ s b, (D.full s).row b = ⟨fun x => Member W F f H s x b,Less f D.compare s⟩

variable (W F f H) (w : HasW G)
include w in
theorem memberLow {s x b : X → M.R} (u : Real Γ s) (v : Real Γ x) (z : Real Γ b) :
    Simple Γ (fun a => Member W F f H (s a) (x a) (b a)) :=
  (beforeLow W F f w (Term.const _) u v).and (tagLow f v (posLow f u v) z)

variable {W F f H}
namespace Reads
variable (a : Reads W F f H D)

def chart (a : Reads W F f H D) : ChartData D where
  signs := graph G (E:=fun t b => Member W F f H (G.col t G.zero) (G.col t G.one) b)
    (fun t b => memberLow (W:=W) (F:=F) (f:=f) (H:=H) w (G.col_def (real t) (Local.Num.const _))
      (G.col_def (real t) (Local.Num.const _)) (real b))
  pools := ⟨graph G (E:=fun t x => Member W F f H (G.col t G.zero) x (G.col t G.one))
    (fun t x => memberLow (W:=W) (F:=F) (f:=f) (H:=H) w (G.col_def (real t) (Local.Num.const _)) (real x)
      (G.col_def (real t) (Local.Num.const _))),
    graph G (E:=fun t z => Less f D.compare (G.col t G.zero) (G.col z G.zero) (G.col z G.one))
      (fun t z => lessLow f D.compare (G.col_def (real t) (Local.Num.const _))
        (G.col_def (real z) (Local.Num.const _)) (G.col_def (real z) (Local.Num.const _)))⟩
  labels := by
    intro s x b
    erw [a.label,graphAt,(sides G s x).1,(sides G s x).2]
  full := by
    intro s b
    rw [a.row]
    apply axisEq
    · intro x
      dsimp only [Pools.row]
      erw [graphAt,(sides G s b).1,(sides G s b).2]
    intro x y
    dsimp only [Pools.row]
    erw [graphAt,(sides G s b).1,(sides G x y).1,(sides G x y).2]
end Reads

/-- 选择图按母号投影，同时保留这一别名的实际标签。 -/
def Recorded (D : Table G) (c : ChartData D) (s z : M.R) := ∃ j,
  let x := G.pair (G.col z G.zero) (G.numeral j)
  G.edge D.selected s x ∧ G.edge c.signs (G.pair s x) (G.col z G.one)

omit [LinearOrder M.N] [Zero M.N] in
theorem recordedLow (D : Table G) (c : ChartData D) : Binary (M:=M) (Recorded D c) := by
  intro _ _ _ _ s z
  refine exN ?_
  intro _ _ _ u _ j
  have x := (G.col_def (real (u.real z)) (Local.Num.const G.zero)).pair G ((num j).numeral G)
  exact ((real (u.real s)).edge G x (Term.const _)).and (((real (u.real s)).pair G x).edge G
    (G.col_def (real (u.real z)) (Local.Num.const _)) (Term.const _))

def register (c : ChartData D) : Register G :=
  ⟨old G,last G,graph G (E:=Recorded D c) (recordedLow D c),history G,historyLow G⟩

omit [LinearOrder M.N] [Zero M.N] in
theorem registerAt (c : ChartData D) (s p b : M.R) : (register c).atCut s p b ↔
    ∃ j, G.edge D.selected s (G.pair p (G.numeral j)) ∧
      G.edge (D.labels s) (G.pair p (G.numeral j)) b := by
  simp only [Register.atCut,register,graphAt,Recorded,(sides G p b).1,(sides G p b).2,c.labels]

namespace Reads
variable (a : Reads W F f H D)
include a

theorem roster (facts : Facts M) (u : Back W F f) (c : ChartData D) :
    Register.Roster (register c) D (mothers W H) := by
  refine ⟨rfl,rfl,fun s p b _ => registerAt c s p b,?_,?_,?_⟩
  · intro p v
    rw [a.marks]; exact (mothersAt W H p).mp v
  · intro s x hs h
    have v := a.prior _ _ hs h
    obtain ⟨b,_,r⟩ := visible facts u v.1 (skipLe facts f x s hs)
    refine ⟨?_,b,(a.label _ _ _).mpr ⟨v,r⟩⟩
    simp only [Table.X,a.source,a.marks,selectedAt]
    exact v
  intro s p j b _ _ e
  have v := frozenTag ((a.label _ _ _).mp e).2
  rw [(sides G p _).1] at v
  exact v

theorem laws (facts : Facts M) (u : Back W F f) :
    (register (a.chart w)).Laws (mothers W H) :=
  Register.rosterLaws w (a.roster facts u _)
end Reads
end
end R5TRExtraPropagate
