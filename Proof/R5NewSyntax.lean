import R5NewSyntaxTargets
import R5NewGraph
import R5NewChart
import R5NewLogicHigh

/-! §5 统一理论。第 i 句同时要求第 i 个起点和一个底表实例。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5NewSyntax
open GapStudy.ThreeSort R5NewStation FO

variable (q : Arithmetic.Primitive.Presented)

def programAt (dom rel : ℕ) := R5NewGraph.translate (theoryAt (dom,rel))

def program := programAt (indices q).1 (indices q).2

theorem finiteModel (D : Table) (b : D.Base q) (d : ℕ) (s : ∀ i ≤ d, D.start i) :
    ∃ M : Model, ∃ x : M.U, ∀ i ≤ d, (theory q i).holds M x [] := by
  obtain ⟨M,⟨C⟩⟩ := R5NewChart.exists_chart D
  exact ⟨M,C.d,fun i e => ⟨rows_ok C q b i,(spec_start C i).mpr (s i e)⟩⟩

theorem finite (D : Table) (b : D.Base q) (d : ℕ) (s : ∀ i ≤ d, D.start i) :
    ∃ U : Type, ∃ R : R5NewLogic.Relations U, ∃ x : U, ∀ i ≤ d, (program q i).holds R x [] := by
  obtain ⟨M,x,h⟩ := finiteModel q D b d s
  exact R5NewGraph.finite (theory q) M x d h

section
open R5NewLogic
variable {U : Type} {M : R5NewSyntax.Model} {D : Table}

theorem coding (C : Chart M D) (h : D.Rules) (R : Relations U) (x : U)
    (π : U → M.U) (onto : Function.Surjective π)
    (e : ∀ (p : Sentence) (a : List U), p.holds M C.d (a.map π) ↔ (R5NewGraph.compile p).holds R x a) :
    Nonempty (Coding R x D) := by
  classical
  let tag (z : U) := ∃ w, C.W w = π z
  let world (z : U) := if t : tag z then t.choose else Classical.choice h.worlds
  have right {z : U} (t : tag z) : C.W (world z) = π z := by
    simp only [world,dif_pos t]
    exact t.choose_spec
  have pull (P : D.S.W → Prop) (n : Named C P) :
      Definable R x (fun z => tag z ∧ P (world z)) := by
    obtain ⟨b,p,k⟩ := n
    let inv := Function.surjInv onto
    have same : (b.map inv).map π = b := by
      simp [List.map_map,inv,Function.comp_def,Function.surjInv_eq]
    let t := both (isW (var b.length)) p
    refine ⟨R5NewGraph.compile (t (b.length+1)),b.map inv,fun z => ?_⟩
    rw [← e,List.map_cons,same]
    change tag z ∧ P (world z) ↔ sat C.d (π z :: b) t
    simp only [t,sat_both,isW,sat_test,val_blank,val_var,List.length_cons,Nat.sub_self,
      List.getD_cons_zero,C.isW]
    apply and_congr_right
    intro g
    rw [← right g,k]
  refine ⟨⟨world,tag,?_,fun i => pull _ (starts C i),fun w r i => pull _ (targets C w r i)⟩⟩
  intro v
  obtain ⟨z,j⟩ := onto (C.W v)
  have t : tag z := ⟨v,j.symm⟩
  exact ⟨z,t,C.injW ((right t).trans j)⟩

theorem decodeAll (R : Relations U) (x : U) (h : ∀ i, (program q i).holds R x []) :
    ∃ D : Table, D.Base q ∧ (∀ i, D.start i) ∧ Nonempty (Coding R x D) := by
  obtain ⟨M,π,o,a,e⟩ := R5NewGraph.decode (theory q) R x h
  obtain ⟨D,C,u,b,s⟩ := decodeModel q M (π x) a
  rw [← u] at e
  exact ⟨D,b,s,coding C b.toRules R x π o e⟩

theorem decode (R : Relations Domain) (h : ∀ i, (program q i).holds R (fun _ => 0) []) :
    ∃ D : Table, D.Base q ∧ (∀ i, D.start i) ∧ Nonempty (Coding R (fun _ => 0) D) :=
  decodeAll q R _ h
end
end R5NewSyntax
