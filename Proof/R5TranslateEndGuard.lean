import R5TranslateEndLift
import R5UpperTranslationTree

/-! 空集同时通过三种守卫。自由变量全部指向最后追加的这一槽，
    原 J 的常量前缀不变。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateEnd
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy.ThreeSort Formula Function
open R5UpperTranslation R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} (F : R5UpperTruth.Frame L)

def Common (z : Obj V) := Mem (inL V) z L.H.natural ∧ Mem (inL V) z F.B.D.val ∧
  Mem (inL V) z F.fam

theorem common : ∃ z, Common F z := by
  obtain ⟨z,m,v⟩ := L.H.same_numbers.1.1
  exact ⟨z,m,(F.shared _).mpr (fun y a => (v y a).elim),
    (F.families _).mpr ⟨L.trans _ L.numObj.property _ m,fun y a => (v y a).elim⟩⟩

def onC (u : ℕ → N L → N L → Prop) (k : ℕ) (x y : F.C) := labels F u k x.val y.val

theorem in_dom {u : ℕ → N L → N L → Prop} (k : Kind)
    (x : Tagged.dom (labels F u) (Tagged.KindIndex k)) : Mem (inL V) x.val F.c := by
  cases k
  · exact F.trans _ (F.inside L.numObj) _ x.property
  exact F.trans _ (F.inside F.B.D) _ x.property

theorem low_abs (u : ℕ → N L → N L → Prop) (p : Low) (s : Tagged.Slots) (ρ : ℕ → F.C) :
    (Tagged.lowCode p s).Real (onC F u) (fun _ => True) ρ (fun _ _ => False) ↔
    (Tagged.lowCode p s).Real (labels F u) (fun _ => True) (Subtype.val ∘ ρ) (fun _ _ => False) := by
  induction p generalizing s ρ with
  | eq => exact Subtype.val_inj.symm
  | rel | mem | elem => exact Iff.rfl
  | neg _ ih => exact not_congr (ih _ _)
  | and _ _ ih jh => exact and_congr (ih _ _) (jh _ _)
  | all k p ih =>
    rw [Tagged.lowCode,Tagged.sortedAll_real,Tagged.sortedAll_real]
    let j := Tagged.lowDepth p+2
    have eq (x : F.C) : Subtype.val ∘ update ρ j x = update (Subtype.val ∘ ρ) j x.val := by
      funext i
      by_cases a : i=j <;> simp [a]
    constructor
    · intro t x
      let y : F.C := ⟨x.val,in_dom F k x⟩
      have e := (ih _ _).mp (t ⟨y,x.property⟩)
      rw [eq y] at e
      exact e
    intro t x
    apply (ih _ _).mpr
    rw [eq x.val]
    exact t ⟨x.val.val,x.property⟩

theorem guard_abs (u : ℕ → N L → N L → Prop) (z : F.C) (a : Common F z.val)
    (p : Formula) :
    (Arithmetic.liftFormula p).Real (onC F u) (fun _ => True) (fun _ => z) (fun _ _ => False) ↔
    p.Real u (Reals L.source) (fun _ => ⟨z.val,a.1⟩) (fun _ => Reduct.read L.source z.val) := by
  let h := sorted F u
  let M := Tagged.model h
  let ρ : GapStudy.ThreeSort.Env M := ⟨fun _ => ⟨z.val,a.1⟩,fun _ => ⟨z.val,a.2.1⟩,
    fun _ => ⟨z.val,a.2.2⟩⟩
  let q := Arithmetic.embed p id id
  let s := Tagged.freeSlots (Tagged.lowDepth q)
  have typed : Tagged.typed (onC F u) s (fun _ => z) (Tagged.lowWidth q) := fun _ _ => a
  have ag : s.agrees h (Subtype.val ∘ fun _ => z) ρ (Tagged.lowWidth q) := fun _ _ => ⟨rfl,rfl,rfl⟩
  rw [Arithmetic.liftFormula,Tagged.statement,real_imp,Tagged.guards_real,Tagged.depth,Tagged.width,imp_iff_right typed,
    Tagged.code,low_abs,Tagged.low_real q (Tagged.free_fresh _) ag]
  have e := Arithmetic.embed_eval p id id ρ
  unfold M h at e
  rw [preds,reals] at e
  exact e

variable [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
    {G : L.M} {h d : N L} {b : Bool} (J : F.Context G)

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem commonC : ∃ z : F.C, Common F z.val := by
  obtain ⟨z,a⟩ := common F
  exact ⟨⟨z,F.trans _ (F.inside L.numObj) _ a.1⟩,a⟩

theorem guard_end (g : ReadsEdges h G) (a : R.left (R.right h) = Tag R b d)
    {f : Obj V} (u : J.End f) {z : F.C} (t : Common F z.val) :
    (Arithmetic.liftFormula (template b)).Real (onC F (dict d (R.right (R.right h))))
      (fun _ => True) (fun _ => z) (fun _ _ => False) ↔ Graph.Entry (inL V) F.t f J.v :=
  (guard_abs F _ z t _).trans (at_end R J g a u _ _).symm

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem end_ne_imp {f x y : Obj V} (e : J.End f) : ¬Imp (inL V) J.n f x y := by
  obtain ⟨q,r,_,u,v,_⟩ := e
  rintro ⟨p,_,_,a,c,_⟩
  obtain rfl := (u.kp_unique L.H.innerCore a).2.2
  exact (by decide : (4:ℕ) ≠ 3) (v.kp_unique L.H.innerCore c).2.1

end
end R5TranslateEnd
