import R5KUniformSourceFinal
import R5KUniformSourceNumerals
import R5KUniformSourceHead

/-! 从纯语法的可检验推导取得标准良序。没有把良序或全停性放在检验条件中。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace R5KUniformSource
open Nat.Partrec (Code)
open OneY.PairPTO OneY.PairPTO.ACA Second Calibration OmegaY.PTO.Gap Thin Reduct
open GapStudy.Separation Syntax Derivation
open scoped Classical

def RawProof (c : Code) := Derives (Readback.thin ∅) R5KOmegaOneRule.named (lastWO c)
/-- 在尚未取得外部良序时，把固定 Ω 理论的末句送回具名模型。
    依 R5KOmegaOneRule.back、KPLevels.CarryWO 的模型比较，参数只取程序。 -/
theorem rawBack {c : Code} (d : RawProof c) {U : Type} [Nonempty U] {W : Relation U}
    (h : Schema.Models W Schema.KNamed) : Valid W (fun _ => True) (lastWO c) := by
  obtain ⟨B,t⟩ := Schema.head_of_named h
  letI : Nonempty (Obj W) := ⟨B.H.natural⟩
  let G : R5KOmegaOneRule.Frame (inL W) B.H.natural B.a :=
    ⟨B.H.class_kp,B.H.class_vl,B.H.same_numbers,B.least⟩
  let Z : R5KOmegaOneRule.D (inL W) B.a := ⟨B.z,G.contains_level B.level⟩
  letI : Nonempty (R5KOmegaOneRule.D (inL W) B.a) := ⟨G.natObj⟩
  let p := Descent.declaredWO none (indexOf c)
  have a := Second.sound d (fun _ e => (Set.notMem_empty _ e).elim) (G.expanded Z B.level)
  have q := (Bare.valid_translation (G.littleHead Z B.level) p).mp a
  have l : Valid B.source (fun _ => True) (lastWO c) :=
    (Bare.valid_translation (G.bigHead Z B.level) p).mpr
      ((G.numbers_iso Z B.level).valid (G.reals Z) q)
  have v := B.numbers_iso.valid B.reals ((Bare.valid_translation B.original p).mp l)
  let H := B.lifted
  letI : Nonempty (Num B.target) := GapStudy.Joint.Old.numbers H
  obtain ⟨P,e⟩ := GapStudy.Joint.Old.exists_set H
  obtain ⟨r,i⟩ := (Descent.declared_real (GapStudy.Joint.Old.arithmetic H) _ _).mp
    (v (fun _ => Classical.arbitrary _) (fun _ => P) (fun _ => e))
  rw [t]
  exact (Bare.valid_translation H p).mpr fun _ _ _ =>
    (Descent.declared_real (Bare.Reglue.arithmetic H) _ _).mpr ⟨r,GapStudy.Joint.Old.outward H i⟩

theorem sound {c : Code} (k : NoSearch c) (b : RawProof c) :
    IsWellOrder ℕ (standard (indexOf c)) := by
  obtain ⟨W,H,h,all⟩ := Model.full
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num W) := g.frame.sorts.num
  have m := Bare.Reglue.arithmetic H
  have v := rawBack b h
  have d := (Bare.valid_translation H (Descent.declaredWO none (indexOf c))).mp v
  obtain ⟨r,i⟩ := (Descent.declared_real m _ _).mp
    (d (fun _ => Classical.arbitrary _) (fun _ _ => False) (fun _ => all _))
  let L := Eliminate.relation H (indexOf c)
  have u : IsWellOrder (Num W) L := by
    refine { wf := ⟨fun x => ?_⟩, trichotomous := ?_ }
    · exact i (Acc L) (all _) (fun y _ z => .intro _ fun a t => z a trivial t) x trivial
    intro x y l n
    exact congrArg Subtype.val (r.trichotomous ⟨x,trivial⟩ ⟨y,trivial⟩ l n)
  obtain ⟨R,o,_,s,_,p⟩ := m.pa
  let f : standard (indexOf c) ↪r L := ⟨⟨Numeric.num R,Numeric.inj R o s⟩,
    fun {_ _} => Numeric.compare R o s p k _ _⟩
  exact f.isWellOrder

/-- 位化对所有内部输入保真。 -/
theorem toBit {c : Code} (k : NoSearch c) (b : RawProof c) : RawProof (Raw.bit c) := by
  have fp : (lastWO (Raw.bit c)).firstOrder := Eliminate.first (tr_pure _)
  apply Second.complete
  intro U _ V D ne _ hyp
  refine (Defined.pure_valid ne fp).mpr ?_
  have g : Schema.Models V R5KOmegaOneRule.named := fun _ e =>
    (Defined.pure_valid ne (R5KOmegaOneRule.named_first e)).mp (hyp _ e)
  obtain ⟨B,t⟩ := Schema.head_of_named (R5KOmegaOneRule.forget g)
  have d := Second.sound b (fun _ e => (Set.notMem_empty _ e).elim) g
  rw [t] at d ⊢
  let H := B.lifted
  let W := Eliminate.relation H
  letI : Nonempty (Num B.target) := GapStudy.Joint.Old.numbers H
  have m := Bare.Reglue.arithmetic H
  obtain ⟨O,ord,z,s,pred,_⟩ := m.pa
  obtain ⟨Y,r⟩ := m.existsSet
  obtain ⟨o,zero,R,_⟩ := RawModel.of_raw O ord z s pred (m.ti_with r)
  have eq : W (indexOf (Raw.bit c)) = W (indexOf c) := by
    funext x y; apply propext
    exact (R.test ..).trans ((R.bit_iff c k _).trans (R.test ..).symm)
  have a := (Bare.valid_translation H (Descent.declaredWO none (indexOf c))).mp d
  apply (Bare.valid_translation H (Descent.declaredWO none (indexOf (Raw.bit c)))).mpr
  intro σ η h
  rw [Descent.declared_real m]
  have l := (Descent.declared_real m _ _).mp (a σ η h)
  exact ⟨by rw [show (fun x y : {x // Descent.inside W none x} => W (indexOf (Raw.bit c)) x.val y.val) =
      fun x y => W (indexOf c) x.val y.val from by rw [eq]]; exact l.1,
    fun Y hY pr x hx => l.2 Y hY (fun i hi ih => pr i hi fun j hj e => ih j hj ((congrFun (congrFun eq j) i).mp e)) x hx⟩

theorem bitRelation (c : Code) (k : NoSearch c) : standard (indexOf (Raw.bit c)) = standard (indexOf c) := by
  let R := RawModel.standardModel
  funext x y; apply propext
  exact (R.test ..).trans ((R.bit_iff c k _).trans (R.test ..).symm)

def block (c : Code) (k : NoSearch c) (p : RawProof c) : Presentation where
  index := Raw.bit c
  lt := standard (indexOf c)
  wo := sound k p
  computes x y := by
    let R := RawModel.standardModel
    rw [← bitRelation c k,R.test]
    split
    · exact Part.eq_some_iff.mpr (by assumption)
    · rename_i h
      exact Part.eq_some_iff.mpr ((R.bit_output c k (R.pair x y)).resolve_right h)
end R5KUniformSource
