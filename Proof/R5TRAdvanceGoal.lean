import R5TRAdvance
import R5TRAdvancePeel
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace R5TRAdvance
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRAssembly R5TRHigher R5TRHigher.Join R5TRBooks R5TRRegistration R5TRPropagate
open R5TRFibres R5TRPrice
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s} {J : Program a}
  {n : ℕ} {p d : Page G} {r t b x y v q tok : M.R}
open scoped R5WCode
open R5TRTrack
open R5TRNest (Logged idNum seesEarlier atPrefix)
variable {z e A : M.R} {l D L i j k c h : M.N}
local notation "adr" => R.M.atIndex D
local notation "pg" => u.r.p
local notation "j₀" => u.r.p.cursor.atCut t x
local notation "j₁" => u.r.p.cursor.atCut r x

theorem pointed {g : M.N} (pt : f.Points l c k g) (a : f.At l c k (R.S (program pr_number R h)) j)
    (v : R5TRNest.sees R c h) : g = h := by
  obtain ⟨q,J,u,m⟩ := pt
  have eq := congrArg R.left (R.succ_injective (Eq.symm u |>.trans a))
  rw [R.left_pair,R.left_pair] at eq
  rw [R.succ_injective eq] at m
  exact R.succ_injective (m.symm.trans v)

def Aim (f : Frame path R) (l Q B : M.N) (y : M.R) := ∃ c d k,
  G.col y G.zero = mother G l c d ∧ program pr_number R B < program pr_number R c ∧
  Native.runs R (f.p.stateAt l) Q c k = R.S B

theorem aimLow (f : Frame path R) (l Q B : M.N) : Unary (M:=M) (Aim f l Q B) := by
  intro _ _ _ y
  refine exN ?_
  intro _ _ _ r _ c
  refine exR ?_
  intro _ _ _ h _ d
  refine exN ?_
  intro _ _ _ e _ k
  have o := h.trans e
  have v := num (o.num c)
  have z := ((Local.Num.const (R.pair (f.p.stateAt l) Q)).pair G v).pair G (num k)
  have g := (appLow (R:=R) (program_pr Native.pr_walk) z).eq (Local.Num.const (R.S B))
  unfold Ground.pack at g
  rw [f.p.pack] at g
  simp only [←R.less]
  exact ((G.col_def (real ((r.trans o).real y)) (Local.Num.const _)).eq
    (motherLow G (Local.Num.const _) v (real (e.real d)))).and
    (((Local.Num.const _).lt (appLow (R:=R) (program_pr pr_number) v)).and g)

/-- Bring the actual prefix through the old slot to condition A. -/
theorem goal (h : Drop u n q tok t r x b) (ne : b ≠ absent G)
    (use : Used f x j₀ q z) :
    ∃ l L D A j, Logged f x l L D A ∧ j < L ∧ G.col A j = b ∧
      Aim f l (R.pair (R.M.atIndex D L) j₁) (R.M.atIndex D j) z := by
  have dx := u.r.sound.source _ h.old.1.1
  obtain ⟨l,L,D,A,m⟩ := R5TRNest.logged a.writes dx
  obtain ⟨i,H,hi,sig,old⟩ := m.tag h.old.2 (notAbsent a.W (stamped a.W _))
  obtain ⟨j,J,hj,lab,hit⟩ := m.tag h.hit.2 ne
  have lt : j < i := (m.below a.writes dx hi hj).mp (by rw [lab,sig]; exact h.lt)
  have s₀ := (slot_of_column R facts m.2.2 _).trans old
  have s₁ := (slot_of_column R facts m.2.2 _).trans hit
  rw [h.step] at s₁
  have p₀ := seesEarlier facts m.1 hi le_rfl
  obtain ⟨k,path⟩ := Native.route facts (f.p.valid l) m.2.2 s₀ s₁ p₀ (seesEarlier facts m.1 hj le_rfl)
  obtain ⟨_,ey,⟨_,_,_,_,_,_,ex,eg,_,pt⟩,_⟩ := use
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans m.2.1)
  rw [pointed pt s₀ p₀] at eg
  refine ⟨_,_,_,_,_,m,hj,lab,_,_,k,ey.trans eg,(m.1.record facts).increasing facts _ _ lt hi.le,?_⟩
  rw [h.step]; exact path

/-- Only compare a single residual entry, before inferring any label order. -/
def Respond (f : Frame path R) (l Q : M.N) (y : M.R) (k : M.N) := ∀ c d,
  G.col y G.zero = mother G l c d →
  Native.current R (f.p.stateAt l) Q c = R5TRPropagate.entry R (col f y) k

variable {Q : M.N}
theorem forward (dx : M.upper x (domain a.W a.F f)) (dy : M.upper y (domain a.W a.F f))
    (m : Logged f x l L D A) (hj : j < L) (lab : G.col A j = b)
    (anc : Ancestor f x y) (aim : Aim f l Q ((adr) j) y)
    (tag : Tag f y k e) (eq : Respond f l Q y k) :
    e = b ∨ (names a.W).lt b e ∧ ∀ v, Parent f y k v → Aim f l Q ((adr) j) v := by
  obtain ⟨_,_,_,_,i,E,B,xEq,_,hi,p,yEq⟩ := anc
  obtain ⟨hl,_,logEq⟩ := motherInj (xEq.symm.trans m.2.1)
  subst hl
  obtain ⟨hn,hD,hA⟩ := dataInj logEq
  subst hn hD hA
  obtain ⟨c,d,v,u,gt,way⟩ := aim
  obtain ⟨_,hc,hd⟩ := motherInj (u.symm.trans yEq)
  subst c d
  have head := eq _ _ yEq
  have ne : e ≠ absent G := by
    intro h
    rcases tag with ⟨z,_⟩|⟨_,_,_,ref⟩
    · exact (Native.peel R facts _ _ _ _ _ R.zero R.zero way gt).1 (head.trans z)
    exact notAbsent a.W (refMem a.writes ((domainAt _ _ _ _).mp dy).2 ref) h
  have z := atPrefix a.writes dy p yEq
  obtain ⟨i',H,lt,sig,read⟩ := z.tag tag ne
  have lab' := (p.2 _ lt).symm.trans sig
  unfold idNum at read
  rw [p.1 _ lt.le] at read
  have vis := seesEarlier facts m.1 lt hi.le
  obtain ⟨_,bar,tail⟩ := (Native.peel R facts _ _ _ _ _ _ _ way gt).2 (head.trans read) vis
  rcases lt_trichotomy j i' with l|rfl|l
  · refine .inr ⟨by rw [←lab,←lab']; exact (m.below a.writes dx (lt.trans hi) hj).mpr l,?_⟩
    rintro w ⟨_,_,_,_,_,ey,ew,pt⟩
    obtain ⟨rfl,rfl,rfl⟩ := motherInj (ey.symm.trans yEq)
    have col := z.2.2
    rw [p.1 _ le_rfl] at col
    rw [pointed pt ((slot_of_column R facts col _).trans read) vis] at ew
    exact ⟨_,_,_,ew,(m.1.record facts).increasing facts _ _ l (lt.trans hi).le,tail⟩
  · exact .inl (lab'.symm.trans lab)
  exact (bar ((m.1.record facts).increasing facts _ _ l hj.le)).elim
end
end R5TRAdvance
