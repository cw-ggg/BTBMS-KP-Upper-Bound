import R5TranslateVerifiedLeaves
import R5UpperAssembly

/-! 同一头的实际运行、逐行判据、边记录及普通整域的条件上界。 -/
set_option autoImplicit false
namespace R5TranslateVerified
open OneY.PairPTO.ACA R5UpperChecker R5UpperKB R5UpperKB.Machine R5UpperTranslation
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5AdmissibleModel
open R5UpperSeeds (native)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel

theorem pass_B (h : α) : Pass R B h ↔ Check R h ∧ Tests R h :=
  (pass_more R D leaves h).trans (and_congr_left' (pass R h))

theorem synchronize (h : ℕ) : Pass M B h ↔ checker.verify (tag h) (val h) := pass_standard B h

theorem standard_head (p e : ℕ) : standard (indexOf B.head.code) p e ↔ checker.verify p e := by
  rw [std_test,R5AdmissibleRoot.accepts,Nat.unpair_pair]

theorem guard {x : α} (g : Guard R B x) (n : R.zero < Len B R x) :
    Check R (Dig R B x R.zero) ∧ Tests R (Dig R B x R.zero) := (pass_B R _).mp (g.2.1 n)

theorem comparison : W (indexOf (implementation B).index) = Cmp R B := same B R

variable {U : Type} [Nonempty U] {V : Relation U} (L : Layer V)
section
variable [LinearOrder (N L)] [_root_.Zero (N L)] (r : RawModel (E L))

theorem accepted_B (h : N L) : Accepted L B h ↔ Check r h ∧ Tests r h :=
  (accepts_pass B L r h).trans (pass_B r h)

theorem line {h i : N L} (a : Accepted L B h)
    (m : Mem (inL V) i.val (r.S (top r h)).val) :
    Row r h i (slot r h i) ∧ (Run r (leafTest pr_number) (slot r h i) ↔ Number r (slot r h i)) := by
  obtain ⟨c,t⟩ := (accepted_B L r h).mp a
  have e := (order L r _ _).mpr m
  exact ⟨c.step r e,t i e⟩

theorem branch {g : N L → N L} (a : Through L B r g) :
    (Check r (g r.zero) ∧ Tests r (g r.zero)) ∧
    Record L B (g r.zero) (r.left (g (r.S (r.S r.zero)))) (g (r.S r.zero))
      (r.right (g (r.S (r.S r.zero)))) ∧
    ∀ i, Record L B (g r.zero) (r.left (g (r.S (r.S (r.S i))))) (r.left (g (r.S (r.S i))))
      (r.right (g (r.S (r.S (r.S i))))) := by
  obtain ⟨ok,t⟩ := R5UpperKB.fixed L B r a
  exact ⟨(accepted_B L r _).mp ok,initial L B r a,t⟩

end

theorem decode_B {h : N L} (a : Accepted L B h) :
    ∃ (_ : LinearOrder (N L)) (_ : _root_.Zero (N L)) (r : RawModel (E L)),
    ∃ u v w, GraphOf L (slot r h) u ∧ GraphOf L (cells r h) v ∧ GraphOf L (stmt r h) w ∧
      Check r h ∧ Tests r h ∧ ∀ i p : N L, Mem (inL V) i.val (r.S (top r h)).val →
        Graph.Entry (inL V) u i.val p.val → Row r h i p ∧ Validate r p := by
  obtain ⟨l,z,⟨r⟩⟩ := model L
  obtain ⟨u,v,w,b,c,d⟩ := graphs L r h
  obtain ⟨ok,t⟩ := (accepted_B L r h).mp a
  refine ⟨l,z,r,u,v,w,b,c,d,ok,t,?_⟩
  intro i p m e
  rw [(b _ _).mp e]
  exact line L r a m

theorem record_B (h x y t : N L) : Record L B h x y t ↔ Record L D h x y t := Iff.rfl

theorem graph_B (F : R5UpperTruth.Frame L) (h : N L) :
    ∃ G : L.M, ∀ y x : N L, Graph.Entry (inL V) G.val y.val x.val ↔ ∃ t, Record L B h y x t :=
  graph_record B L F h

variable (C : Parts checker)

theorem joint_checks [LinearOrder (N L)] [_root_.Zero (N L)] (r : RawModel (E L)) (h : N L) :
    Accepted L (meet B C) h ↔ (Check r h ∧ Tests r h) ∧ Accepted L C h := by
  rw [accepted_meet,accepted_B L r]

theorem joint_record (fuel : indexOf D.fuel.code = indexOf C.fuel.code) (h x y t : N L) :
    Record L (meet B C) h x y t ↔ Record L C h x y t := record_meet B C L fuel h x y t

variable {extra : Leaves}

theorem upper (higher : ∀ m, 2 ≤ m → native.Stops m)
    (leaf : LeafSound extra) (tr : Translate B extra) :
    R5AdmissibleDomain.B (R5UpperAssembly.wo higher) < Bare.pto R5UpperEnumeration.UNamed :=
  R5UpperAssembly.upper higher leaf tr

theorem joint_upper (higher : ∀ m, 2 ≤ m → native.Stops m)
    (leaf : LeafSound extra) (tr : Translate (meet B C) extra) :
    R5AdmissibleDomain.B (R5UpperAssembly.wo higher) < Bare.pto R5UpperEnumeration.UNamed :=
  R5UpperAssembly.upper higher leaf tr

end
end R5TranslateVerified
