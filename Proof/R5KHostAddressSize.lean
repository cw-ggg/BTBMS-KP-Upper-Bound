import R5KHostAddressRepeat

/-! 已定位行在每个自然数标签尾段中都恰有 min κ A 的序型。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostAddress
open Ordinal R5KFullRoute R5KFairOrdinary R5KUniformSource
open OneY.PairPTO
open scoped Classical

def capacity (a : ℕ) : O := if h : Approved a then (guide h.2).size else 0

def total : ℕ → O := Nat.rec 0 (fun i b => b + capacity i)

theorem total_lt (i : ℕ) : total i < C := by
  induction i with
  | zero => exact omega0_pos.trans high
  | succ i ih =>
    apply plus ih
    unfold capacity
    split
    · exact (guide _).low
    exact omega0_pos.trans high

def value (x : Chosen) := total (label x) + loc x

theorem under (x : Chosen) : value x < total (label x + 1) := by
  change total _ + _ < total (label x) + capacity (label x)
  rw [capacity,dif_pos x.property]
  exact add_lt_add_right ((localChart x).chart.bound _) _

theorem inc {x y : Chosen} (h : prior x y) : value x < value y := by
  rcases (lex x y).mp h with l|⟨e,_⟩
  · have v : Monotone total := monotone_nat_of_le_succ fun _ => le_self_add
    exact (under x).trans_le ((v l).trans le_self_add)
  rw [value,value,e]
  exact add_lt_add_right (inside_block x y e h) _

abbrev Tail (k : ℕ) := {x : Chosen // k < label x}
abbrev tailRel (k : ℕ) := Subrel prior (fun x => k < label x)

instance chosenOrder : IsWellOrder Chosen prior := by
  letI := host.wo
  unfold prior
  infer_instance

theorem tail_large (k : ℕ) : C ≤ type (tailRel k) := by
  apply le_of_forall_lt
  intro ξ l
  obtain ⟨_,T,n,_,_,s,h,v,t,_⟩ := late k l
  let f := copy s.plain v
  letI := T.wo
  let g : T.lt ↪r tailRel k := {
    toFun := fun x => ⟨f x,(show label (f x) = stamp n T.index from put_label v x).symm ▸ h⟩
    inj' := fun _ _ e => f.injective (congrArg Subtype.val e)
    map_rel_iff' := f.map_rel_iff }
  exact ((epsilonAbove_lt ξ).trans t).trans_le g.ordinal_type_le

theorem exact_size : type prior = C ∧ ∀ k, type (tailRel k) = C := by
  have u : type prior ≤ C := by
    have h (x : Chosen) : typein prior x ≤ value x := by
      induction x using chosenOrder.wf.induction with
      | h x ih =>
        apply le_of_forall_lt
        intro α l
        obtain ⟨y,rfl⟩ := typein_surj prior (l.trans (typein_lt_type _ _))
        have s := (typein_lt_typein prior).mp l
        exact (ih y s).trans_lt (inc s)
    apply le_of_forall_lt
    intro α l
    obtain ⟨x,rfl⟩ := typein_surj prior l
    exact (h x).trans_lt ((under x).trans (total_lt _))
  have v (k : ℕ) : type (tailRel k) ≤ type prior := by
    let f : tailRel k ↪r prior := ⟨⟨Subtype.val,Subtype.val_injective⟩,Iff.rfl⟩
    exact f.ordinal_type_le
  exact ⟨le_antisymm u ((tail_large 0).trans (v 0)),fun k => le_antisymm ((v k).trans u) (tail_large k)⟩

end R5KHostAddress
