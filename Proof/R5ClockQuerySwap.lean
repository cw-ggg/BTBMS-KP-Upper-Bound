import R5ClockQueryParams
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ClockQuery
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified R5TranslateLow
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
open R5UpperTruth (Frame MemAt EqualTruth Both memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps)
open R5TranslateRows (Decoder succ)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q x y d w n b e i : N L} {f g v u : Obj V} {σ τ : Env L}
open R5TranslatePool (Codes small Supplies)
open R5TranslateRepresent (Prefix Transfer)
open BoundedDef
open Classical
variable {a c d₀ P z : Obj V}

def flipAt (a c x : Obj V) := if x=a then c else if x=c then a else x

omit [Nonempty U] [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem flip_iff {x y : Obj V} : y=flipAt a c x ↔
    (x=a ∧ y=c) ∨ (x≠a ∧ x=c ∧ y=a) ∨ (x≠a ∧ x≠c ∧ y=x) := by
  unfold flipAt; split_ifs <;> simp_all

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem flip_codes {B : Obj V} {ρ : N L → Obj V} (h : Codes L d₀ B ρ)
    (fin : FiniteOrd (inL V) d₀) (ma : Mem (inL V) a d₀) (mc : Mem (inL V) c d₀) :
    ∃ C, Codes L d₀ C (fun i => flipAt a c (ρ i)) := by
  letI : Nonempty L.M := ⟨L.numObj⟩
  let lift := fun x (m : Mem (inL V) x L.H.natural) => (⟨x,L.trans _ L.numObj.property _ m⟩ : L.M)
  let A := lift _ (small L fin ma)
  let D := lift _ (small L fin mc)
  let U := (⟨B,h.mem⟩ : L.M)
  let rel := fun i y : L.M => ∃ x, Mem (inner (inL V) L.c) x L.numObj ∧
    Graph.Entry (inner (inL V) L.c) U i x ∧ ((x=A ∧ y=D) ∨ (x≠A ∧ x=D ∧ y=A) ∨ (x≠A ∧ x≠D ∧ y=x))
  obtain ⟨C,e⟩ := L.model.relation L.numObj L.numObj (R:=rel) (D1.bounded (by unfold rel; kp_form))
  let t := L.H.innerCore.passage L.trans L.numObj.property
  refine ⟨_,C.property,?_,?_⟩
  · intro i
    unfold flipAt; split_ifs <;> first | assumption | exact h.slot _
  intro i y my
  let I := lift _ i.property
  let Y := lift _ my
  have eq (x : L.M) : ((x=A ∧ Y=D) ∨ (x≠A ∧ x=D ∧ Y=A) ∨ (x≠A ∧ x≠D ∧ Y=x)) ↔
      y=flipAt a c x.val := by
    rw [flip_iff]
    simp only [ne_eq,← Subtype.val_inj]
    rfl
  refine (t.entry C I Y).symm.trans ((e I Y).trans ?_)
  constructor
  · rintro ⟨_,_,x,mx,r,k⟩
    have b := (h.entry i x.val mx).mp ((t.entry U I x).mp r)
    rw [← b]; exact (eq x).mp k
  intro m
  let X := lift _ (small L fin (h.slot i))
  exact ⟨i.property,my,X,small L fin (h.slot i),(t.entry U I X).mpr (h.get fin i),(eq X).mpr m⟩

abbrev ar (R : RawModel (E L)) (n : N L) := R.S (R.S (R.S (R.S n)))
def flipped (R : RawModel (E L)) (n : N L) (σ : Env L) : Env L :=
  fun s i => if s then σ s i else flipAt (R.S n).val (R.S (R.S n)).val (σ s i)

theorem swapped_image (s : Supplies A J.n L) (sub : Sub (inL V) J.n n.val)
    (h : Q.I p (ar R n).val σ f) : ∃ g, Q.I p (ar R n).val (flipped R n σ) g ∧ Mem (inL V) g L.c := by
  obtain ⟨⟨x,k⟩,B,C,m,_⟩ := h
  have a := succ R n
  have c := succ R (R.S n)
  have d := succ R (R.S (R.S n))
  have e := succ R (R.S (R.S (R.S n)))
  obtain ⟨D,r⟩ := flip_codes m.fst m.fin ((e _).mpr (.inl ((d _).mpr (.inl ((c _).mpr (.inr rfl))))))
    ((e _).mpr (.inl ((d _).mpr (.inr rfl))))
  have u : Maps L (ar R n).val D C (flipped R n σ) := ⟨m.fin,r,m.snd⟩
  have t : Sub (inL V) J.n (ar R n).val := fun j l =>
    (e _).mpr (.inl ((d _).mpr (.inl ((c _).mpr (.inl ((a _).mpr (.inl (sub j l))))))))
  obtain ⟨g,hg⟩ := Q.total s t u k
  exact ⟨g,⟨⟨x,k⟩,D,C,u,hg⟩,Q.pool.inside _ hg.1⟩
end
end R5ClockQuery
