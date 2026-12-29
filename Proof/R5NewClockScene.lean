import R5NewClockRaw
import R5NewGrammar

/-! 无真算术的实际真表与原非标准头。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj GapStudy.ThreeSort.Arithmetic OneY.PairPTO.ACA R5UpperTranslation
open R5UpperKB.Machine
open R5TranslateCombined.Eval (checked)
open Pool
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {L : Obj D → Obj D → Prop}
    {h : M.N} {g : Obj D}

theorem grammar : TaggedRead R A := fun p => Grammar.read R A p

theorem table_for (s : Schemas W 1) (P : Pool W B F) (v : LocalRow W V) (l : LocalRelation W L) :
    ∃ g, W.has g ∧ Equations R (domain F) g (atoms R A B F V L) (change B F) ∧
      Reads R (domain F) g (updates (change B F)) := actual R A s (grammar R A) P v l

/-- 恢复原末句的具体域标签，包括无域检验的分支。 -/
theorem source (w : Pass R checked h) :
    ∃ (flag : Bool) (d : M.N), R.left (R.right h) = (if flag then R.S d else R.zero) ∧
      lastProg.val R (R.right h) = R5TranslateEnd.source R flag d (R.right (R.right h)) := by
  rcases (checks R w).1.2 with ⟨e,k⟩|⟨d,_,e,k⟩
  · exact ⟨false,R.zero,e,k⟩
  exact ⟨true,d,e,k⟩

def reach (k i j : M.N) := ∃ f, Yes R R5TranslateEval.P k i j f

def link (flag : Bool) (d e x y : M.N) :=
  (flag = true → reach R d x x) ∧ (flag = true → reach R d y y) ∧ reach R e x y

theorem dom {flag : Bool} {d x t : M.N}
    (e : R.left (R.right h) = (if flag then R.S d else R.zero)) (q : Dom R checked h x t) :
    flag = true → reach R d x x := by
  rintro rfl
  change R.left (R.right h) = R.S d at e
  rcases q with l|⟨j,_,k,v⟩
  · have p := e.symm.trans l
    rw [R.s,R.z] at p
    exact ((R.M.zero d).trans_lt (R.M.lt_next _)).ne p.symm |>.elim
  have f := e.symm.trans k
  rw [R.s] at f
  have p := R.M.lt_next d
  have r := R.M.lt_next j
  rw [f] at p
  rw [← f] at r
  obtain rfl := le_antisymm (R.M.lt_next_iff.mp p) (R.M.lt_next_iff.mp r)
  exact ⟨_,v⟩

theorem cert {flag : Bool} {d x y t : M.N}
    (e : R.left (R.right h) = (if flag then R.S d else R.zero)) (q : Cert R checked h x y t) :
    link R flag d (R.right (R.right h)) x y :=
  ⟨dom R e q.1,dom R e q.2.1,_,q.2.2⟩

open OmegaY.PTO.Gap

theorem terminal (s : Schemas W 1) (P : Pool W B F) (v : LocalRow W V) (l : LocalRelation W L)
    (w : Pass R checked h) {X : M.N → Prop}
    (q : Descent.Path M.pred (fun x y => ∃ b, Cert R checked h x y b) X)
    (c : ∀ g, W.has g → Equations R (domain F) g (atoms R A B F V L) (change B F) →
      Reads R (domain F) g (updates (change B F)) → Cases R h (domain F) g) :
    ∃ g, W.has g ∧ Equations R (domain F) g (atoms R A B F V L) (change B F) ∧
      Reads R (domain F) g (updates (change B F)) ∧
      ∃ flag d e, Valid D (domain F) g (R5TranslateEnd.source R flag d e) ∧
        Descent.Path M.pred (link R flag d e) X := by
  obtain ⟨g,a,b,p,t⟩ := conclude R A s (grammar R A) P v l w c
  obtain ⟨flag,d,k,j⟩ := source R w
  rw [j] at t
  refine ⟨g,a,b,p,flag,d,_,t,?_⟩
  intro i
  obtain ⟨x,r,z,u,y,r',z',b,e⟩ := q i
  exact ⟨x,r,z,u,y,r',z',cert R k e⟩

end R5NewClock.Proof
