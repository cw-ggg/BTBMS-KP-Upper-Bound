import R5TranslateEndFuel

/-! 在同一层以实际的数、实数和族作三类守卫。各占位符的关系由 dict 指定。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateEnd
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy.ThreeSort
open R5UpperTranslation R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5AdmissibleModel
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} (F : R5UpperTruth.Frame L)

def labels (u : ℕ → N L → N L → Prop) : ℕ → Obj V → Obj V → Prop
  | 0, x, _ => Mem (inL V) x L.H.natural
  | 1, x, _ => Mem (inL V) x F.B.D.val
  | 2, x, _ => Mem (inL V) x F.fam
  | 3, x, y => Mem (inL V) x y
  | 4, x, y => Mem (inL V) x y
  | k+5, x, y => ∃ i j : N L, i.val = x ∧ j.val = y ∧ u k i j

theorem sorted (u : ℕ → N L → N L → Prop) : Tagged.Sorted (labels F u) := by
  obtain ⟨X⟩ := F.B.model.real
  refine ⟨⟨⟨_,(K L).zero.property⟩⟩,⟨⟨_,(F.real_iff _).mpr ⟨X,rfl⟩⟩⟩,
    ⟨⟨_,(F.fam_iff _).mpr ⟨F.W,rfl⟩⟩⟩,?_,?_⟩
  · intro x y e
    apply Subtype.ext
    apply L.H.innerCore.ext
    intro z
    exact ⟨fun a => (e ⟨z,(F.shared _).mp x.property _ a⟩).mp a,
      fun a => (e ⟨z,(F.shared _).mp y.property _ a⟩).mpr a⟩
  intro x y e
  apply Subtype.ext
  apply L.H.innerCore.ext
  intro z
  exact ⟨fun a => (e ⟨z,((F.families _).mp x.property).2 _ a⟩).mp a,
    fun a => (e ⟨z,((F.families _).mp y.property).2 _ a⟩).mpr a⟩

theorem preds (u : ℕ → N L → N L → Prop) :
    (Tagged.model (sorted F u)).pred = u := by
  funext k i j
  apply propext
  change labels F u (5+k) i.val j.val ↔ _
  rw [Nat.add_comm]
  change (∃ a b : N L, a.val = i.val ∧ b.val = j.val ∧ u k a b) ↔ u k i j
  constructor
  · rintro ⟨a,b,v,w,p⟩
    rwa [← show a = i from Subtype.ext v,← show b = j from Subtype.ext w]
  exact fun t => ⟨i,j,rfl,rfl,t⟩

theorem reals (u : ℕ → N L → N L → Prop) :
    Arithmetic.Reals (Tagged.model (sorted F u)) = Reduct.Reals L.source := by
  funext A
  apply propext
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨r.val,(F.shared _).mp r.property,rfl⟩
  rintro ⟨a,m,rfl⟩
  exact ⟨⟨a,(F.shared _).mpr m⟩,rfl⟩

theorem lifted (u : ℕ → N L → N L → Prop) (p : Formula) :
    Valid (labels F u) (fun _ => True) (Arithmetic.liftFormula p) ↔
    Valid u (Reduct.Reals L.source) p := by
  rw [Arithmetic.lift_valid (sorted F u) ⟨fun _ => False,trivial⟩ p,preds,reals]
  rfl

variable [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
    {G : L.M} {h d : N L} {b : Bool} (J : F.Context G)

theorem lifted_end (g : ReadsEdges h G) (a : R.left (R.right h) = Tag R b d)
    {f : Obj V} (u : J.End f) :
    Valid (labels F (dict d (R.right (R.right h)))) (fun _ => True)
      (Arithmetic.liftFormula (template b)) ↔ Graph.Entry (inL V) F.t f J.v := by
  rw [lifted]
  constructor
  · intro t
    let P := Reduct.read L.source L.H.natural
    have v : Reals L.source P := ⟨_,fun _ k => k,rfl⟩
    exact (at_end R J g a u _ _).mpr (t (fun _ => h) (fun _ => P) (fun _ => v))
  exact fun t ρ η _ => (at_end R J g a u ρ η).mp t

end
end R5TranslateEnd
