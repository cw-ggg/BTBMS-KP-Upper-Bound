import R5TruthSchemeInduction

/-! 原演算 inductionOn lessIndex 的集合变量实例。 -/
set_option autoImplicit false
namespace R5TruthScheme
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth
open R5AdmissibleSemantics R5AdmissibleModel R5UpperTruth
variable {U : Type} {V : Relation U} {a d t n m i j k f g v w x y z p q : U}

def Number (V : Relation U) (n f i j : U) := Mem V j n ∧
  ∃h g m k p q, BAll V n f j h g ∧ Well V g h ∧ Progress V h g i m k p q ∧
    MemAt V m p h n ∧ MemAt V k q m n

variable (H : Core V) (R : RowTest V a d t)
include H

theorem singleton (x : U) : ∃b, ∀y, Mem V y b ↔ y=x := by
  obtain ⟨u,_,z⟩ := H.least.1.1
  obtain ⟨b,q⟩ := H.kp.adjoin u x
  exact ⟨b,fun y => (q y).trans (or_iff_right (z y))⟩

theorem mem_shift {h : U} (c : FiniteOrd V h) (s : Check.Succ V h m) (u : Check.Succ V m k)
    (a : Mem V n h) (l : MemAt V m p h n) (r : MemAt V k q m n) : Shift V h p q := by
  obtain ⟨b,g⟩ := singleton H q
  obtain ⟨w,pa⟩ := kp_pair H p q
  obtain ⟨r',e⟩ := singleton H w
  refine ⟨b,r',⟨(g _).mpr rfl,_,(e _).mpr rfl,pa⟩,?_⟩
  rintro f t ⟨_,z,hz,j⟩
  obtain rfl := (e _).mp hz
  obtain ⟨rfl,rfl⟩ := j.injective pa
  have mh := (s _).mpr (.inr rfl)
  have nm := (s _).mpr (.inl a)
  have mk := (u _).mpr (.inr rfl)
  have nk := (u _).mpr (.inl nm)
  have cm := succ_fin H c s
  refine ⟨m,k,mem_well H l cm mh nm,mem_well H r (succ_fin H cm u) mk nk,?_⟩
  obtain ⟨_,l,a'⟩ := l
  obtain ⟨_,r,b'⟩ := r
  exact .atom true l r a' b' mh nm mk nk (.inr ⟨fun z => H.kp.asymmetric z z,s⟩) (.inl ⟨a,rfl⟩)

theorem make_number (c : FiniteOrd V n) (mi : Mem V i n) (mj : Mem V j n) :
    ∃f, Number V n f i j ∧ Well V f n := by
  obtain ⟨h,a,ch⟩ := kp_finite_succ H c
  obtain ⟨m,s,cm⟩ := kp_finite_succ H ch
  obtain ⟨k,u,ck⟩ := kp_finite_succ H cm
  obtain ⟨p,l⟩ := make_mem H m h n
  obtain ⟨q,r⟩ := make_mem H k m n
  have nh := (a _).mpr (.inr rfl)
  have nm := (s _).mpr (.inl nh)
  have wp := mem_well H l cm ((s _).mpr (.inr rfl)) nm
  have wq := mem_well H r ck ((u _).mpr (.inr rfl)) ((u _).mpr (.inl nm))
  obtain ⟨g,v,wg⟩ := make_progress H ch s u ((a _).mpr (.inl mi)) wp wq (mem_shift H ch s u nh l r)
  obtain ⟨f,b⟩ := make_all H a j g
  exact ⟨f,⟨mj,h,g,m,k,p,q,b,wg,v,l,r⟩,all_well H b c mj wg⟩

include R in
theorem number_true [Nonempty U] (sh : Number V n f i j) : TrueLine V a d t v n f := by
  obtain ⟨mj,_,_,_,_,_,_,all,wg,pr,_⟩ := sh
  intro w mw _ fw
  have lw := (fits_iff R mw).mp fw
  obtain ⟨_,e,_⟩ := lw.2 _ mj
  apply (all_iff H R all wg mw lw e).mpr
  intro x _ _ z mz az
  exact progress_true H R pr mz (kp_push_length H R mz lw all.1 az)

section Model
variable [Nonempty U] {L : Layer V} {A : Frame L} {E : L.M}
omit H in
theorem less (i j : N L) : test L lessIndex i j ↔ Mem (inL V) i.val j.val := by
  rw [show test L lessIndex i j ↔ KitEval.tests (kit L) lessIndex i j from
    BareRun.correct (BareRun.canonical L.original) _ i j, BareRun.order]
  rfl

omit H in
theorem has_number (J : A.Context E) :
    ∃f, Number (inL V) J.n f (J.σ 0) (J.σ 1) ∧ Well (inL V) f J.n :=
  make_number L.H.innerCore J.fin (J.slots 0) (J.slots 1)
end Model
end R5TruthScheme
