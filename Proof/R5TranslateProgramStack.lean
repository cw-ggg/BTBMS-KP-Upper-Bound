import R5TranslateProgramBound
import R5TranslateExpandDomain
import R5TranslateExpandActive
import R5TranslateVerifiedLeaves

/-! 把附加检验叠在 P 上。原头另保留只查实际消去行的条件版。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateProgram
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateEnd R5TranslateImp R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open R5AdmissibleModel R5TranslateExpand
open R5TranslateSymbols (P fuel ruleFor)
open R5TranslateVerified (Extra strengthen accepted_more Tests leaves)
open R5UpperChecker (checker)
open R5UpperKB.Machine (implementation Parts)
open R5TranslateRows (Shifts Expand width cap Read)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} {J : F.Context G}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {A : AtomRule (inL V)} {b : Bool} {h d : N L} {W : DiagramFor J R A h d}
    {T S q f : Obj V}

theorem Terminal.occurrence (t : Terminal J R A h b d W T S q f) (v : Needed R h)
    {i p n : N L} {a : ℕ} {σ : Env L} {X Y : Obj V} (o : Occurs R h i a p)
    (m : Sub (inL V) J.n n.val) (z : Maps L n.val X Y σ) :
    ∃! g, I J W p n.val σ g ∧ Well (inL V) g n.val ∧ Read R W.d T p n g ∧ Read R W.d S p n g := by
  obtain ⟨g,j,l⟩ := R5TranslateExpand.occurrence W t.original.all t.original.one
    (R5TranslateSymbols.strict R t.accepted).1 v o m z
  exact ⟨g,⟨j,t.decode.well j,(t.original.reads _ _ _).mpr ⟨σ,j.2⟩,
    (t.decode.read _ _ _).mpr ⟨σ,j⟩⟩,fun _ y => l _ y.1⟩

variable {C : Parts checker}

def LocalRows (J : F.Context G) (R : RawModel (E L)) (h d : N L) :=
  ∃ B' : AtomRule (inL V), Single B' ∧ Supplies B' J.n L ∧
    ∀ Q : DiagramFor J R B' h d, Shifts R h (I J Q) ∧ LeavesAt J Q h

theorem sufficient_iff (v : Data J R C h b d) :
    Sufficient J R h d ↔ Needed R h ∧ LocalRows J R h d := by
  have ok := (R5TranslateSymbols.strict R v.base).1
  constructor
  · rintro ⟨B',one,all,r⟩
    obtain ⟨Q⟩ := R5TranslatePool.graph R (ruleFor J R B' d (R.right (R.right h)))
    exact ⟨(expand_iff Q J (R5TranslateSymbols.totalFor J R B' all _ _) ok).mp (r Q).2.1,
      B',one,all,fun M => ⟨(r M).1,(r M).2.2⟩⟩
  rintro ⟨k,B',one,all,r⟩
  exact ⟨B',one,all,fun Q => ⟨(r Q).1,
    R5TranslateExpand.expand Q (R5TranslateSymbols.totalFor J R B' all _ _) ok k,(r Q).2⟩⟩

def Reduced (C : Parts checker) := ∀ {X : Type} [Nonempty X] {Y : Relation X} {M : Layer Y}
    {F' : R5UpperTruth.Frame M} {G' : M.M} (K : F'.Context G')
    [LinearOrder (N M)] [_root_.Zero (N M)] (r : RawModel (E M)) (j : N M) (b : Bool) (k : N M),
    Data K r C j b k → LocalRows K r j k

variable (X : Extra checker)

def stack := strengthen P (selected.both X)

theorem stack_accepted (R : RawModel (E L)) (h : N L) :
    Accepted L (stack X) h ↔ Accepted L P h ∧ Selected R h ∧ X.check R h :=
  accepted_more P _ L R h

theorem keeps_stack : Keeps (stack X) := by
  refine ⟨rfl,?_⟩
  intro _ _ _ M j e
  obtain ⟨_,_,⟨r⟩⟩ := model M
  exact ((stack_accepted X r j).mp e).1

theorem stack_iff : Duties (stack X) ↔ Reduced (stack X) := by
  constructor
  · intro a _ _ _ _ _ _ K _ _ r j l k v
    exact ((sufficient_iff v).mp (a K r j l k v)).2
  intro a _ _ _ _ _ _ K _ _ r j l k v
  have t := ((stack_accepted X r j).mp v.accepted).2.1
  exact (sufficient_iff v).mpr ⟨needed_selected r t,a K r j l k v⟩

theorem stack_sound (u : Reduced (stack X)) : HeadSound (stack X) :=
  heads (keeps_stack X) ((stack_iff X).mpr u)

theorem stack_internal (u : Reduced (stack X)) : R5AdmissibleRoot.Internal (implementation (stack X)) :=
  R5UpperKB.internal _ (stack_sound X u)

theorem stack_bound (u : Reduced (stack X)) (p : R5AdmissibleDomain.PerSeed) :
    R5AdmissibleDomain.B p.globalWO < Bare.pto Syntax.D₁Named :=
  bound_of (keeps_stack X) ((stack_iff X).mpr u) p

theorem stack_upper (u : Reduced (stack X)) (p : R5AdmissibleDomain.PerSeed) :
    R5AdmissibleDomain.B p.globalWO < Bare.pto R5UpperEnumeration.UNamed :=
  upper_of (keeps_stack X) ((stack_iff X).mpr u) p

end
end R5TranslateProgram
