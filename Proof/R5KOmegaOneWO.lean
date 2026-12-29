import R5KOmegaOneLevel

/-! 命名版保留原来的可证 WO 句。按 KPLevels.DoubleHead 的方式比对旧域和内部数字。 -/
set_option autoImplicit false
noncomputable section
namespace R5KOmegaOneRule
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function
variable {U : Type} {V : Relation U} {A w : U}
namespace Frame
variable [Nonempty U] (H : Frame V w A) (Z : D V A)

def old : Old (H.smallWorld Z) ≃ Old (H.world Z) where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,Z.property.down x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def numbers : Num (H.smallWorld Z) ≃ Num (H.world Z) where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,H.natural.down x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem old_iso : SameLanguage (part (H.smallWorld Z)) (part (H.world Z)) (H.old Z) := by
  constructor
  intro k x y
  match k with
  | 3 | 5 | 7 => exact Subtype.val_inj.symm
  | 0 | 1 | 2 | 4 | 6 | 8 | 9 | _+10 => rfl

theorem reals (P : Num (H.world Z) → Prop) :
    Reals (H.world Z) P ↔ Reals (H.smallWorld Z) (P ∘ H.numbers Z) := by
  constructor
  · rintro ⟨r,m,rfl⟩
    obtain ⟨t,f,s,v,q⟩ := H.natural
    have h := H.sub s q (x := r) (fun _ e => s _ v _ (m _ e))
    exact ⟨⟨r,h⟩,fun y => m y.val,rfl⟩
  rintro ⟨r,m,h⟩
  refine ⟨r.val,fun y l => m ⟨y,r.property.down l⟩ l,?_⟩
  funext x
  obtain ⟨i,rfl⟩ := (H.numbers Z).surjective x
  exact congrFun h i

variable (r : RealLevel V A Z.val)
include r

def bigHead : HeadData (H.world Z) where
  base := (H.kp.retag w A Z.val).basic
  carrier := Z.val
  height := A
  omega := w
  nameA := fun _ => Iff.rfl
  nameHeight := fun _ => Iff.rfl
  nameOmega := fun _ => Iff.rfl
  old := fun _ => Iff.rfl
  trans := (H.kp.named_room H.construct H.least H.first r).tr
  least := H.least
  numbers := fun _ => Iff.rfl
  shared := (H.kp.named_room H.construct H.least H.first r).omega
  ordinals := (H.kp.head H.construct H.least H.first r).ord H.kp H.least H.first
  model := (H.kp.named_room H.construct H.least H.first r).model

def littleHead : HeadData (H.smallWorld Z) where
  base := (H.class_kp.retag H.natObj H.topObj Z).basic
  carrier := Z
  height := H.topObj
  omega := H.natObj
  nameA := fun _ => Iff.rfl
  nameHeight := fun _ => Iff.rfl
  nameOmega := fun _ => Iff.rfl
  old := fun _ => Iff.rfl
  trans := (transitive _).mpr (H.bigHead Z r).trans
  least := H.same_numbers
  numbers := fun _ => Iff.rfl
  shared := (H.bigHead Z r).shared
  ordinals := fun x => ((H.bigHead Z r).ordinals x.val).trans
    (and_congr Iff.rfl (same_ord x).symm)
  model := by
    have u : SameLanguage (part (H.world Z)) (part (H.smallWorld Z)) (H.old Z).symm := by
      constructor
      intro k x y
      simpa only [Equiv.apply_symm_apply] using
        ((H.old_iso Z).rel k ((H.old Z).symm x) ((H.old Z).symm y)).symm
    exact u.head (H.bigHead Z r).model

theorem numbers_iso : SameLanguage (Eliminate.relation (H.littleHead Z r))
    (Eliminate.relation (H.bigHead Z r)) (H.numbers Z) := by
  constructor
  intro k i j
  exact (H.old_iso Z).run (BareRun.formula k) (NatPlus.wObj (H.littleHead Z r))
    (OldInduction.old (H.littleHead Z r) i) (OldInduction.old (H.littleHead Z r) j)

theorem carry (Q : Declared.Order) (d : Bare.proves named Q) :
    Valid (H.world Z) (fun _ => True) (Original.wo Q) := by
  letI : Nonempty (D V A) := ⟨H.natObj⟩
  have p := (Bare.proof_iff (fun _ e => named_first e) Q).mp d _ (H.expanded Z r)
  have k := (Bare.valid_translation (H.littleHead Z r) (Descent.declaredWO Q.dom Q.rel)).mp p
  exact (Bare.valid_translation (H.bigHead Z r) (Descent.declaredWO Q.dom Q.rel)).mpr
    ((H.numbers_iso Z r).valid (H.reals Z) k)
end Frame

/-- 由原 K 的命名模型出发。两次转移分别处理遗传小子域和构造类。 -/
theorem back [Nonempty U] (h : Schema.Models V Schema.KNamed)
    {Q : Declared.Order} (d : Bare.proves named Q) : Valid V (fun _ => True) (Original.wo Q) := by
  obtain ⟨B,t⟩ := Schema.head_of_named h
  letI : Nonempty (Obj V) := ⟨B.H.natural⟩
  let H : Frame (inL V) B.H.natural B.a := ⟨B.H.class_kp,B.H.class_vl,B.H.same_numbers,B.least⟩
  let Z : D (inL V) B.a := ⟨B.z,H.contains_level B.level⟩
  have v : Valid B.source (fun _ => True) (Original.wo Q) := H.carry Z B.level Q d
  rw [t]; exact B.carry Q v

theorem sameWO (Q : Declared.Order) : Bare.proves Schema.KNamed Q ↔ Bare.proves named Q := by
  rw [Bare.proof_iff (fun _ e => Schema.named_first e),Bare.proof_iff (fun _ e => named_first e)]
  constructor
  · exact fun p _ _ V h => p V (forget h)
  intro d _ _ _ h
  exact back h ((Bare.proof_iff (fun _ e => named_first e) Q).mpr d)

theorem sameTypes : Bare.types named = Bare.types Schema.KNamed := Set.ext fun _ =>
  exists_congr fun Q => and_congr (sameWO Q).symm Iff.rfl

theorem samePTO : Bare.pto named = Bare.pto Schema.KNamed := congrArg sSup sameTypes

def FiniteWO (Q : Declared.Order) := ∃ F : Set Formula, F.Finite ∧ F ⊆ named ∧ Bare.proves F Q

theorem finiteWO (Q : Declared.Order) : Bare.proves Schema.KNamed Q ↔ FiniteWO Q := by
  rw [sameWO]
  constructor
  · intro h; exact h.support
  rintro ⟨F,_,s,d⟩
  exact (Bare.proof_iff (fun _ e => named_first e) Q).mpr fun V h =>
    (Bare.proof_iff (fun _ e => named_first (s e)) Q).mp d V (fun _ e => h _ (s e))
end R5KOmegaOneRule
