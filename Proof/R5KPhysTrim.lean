import R4HistoryBridge
import R4PrefixArchive

/-! Transfer a raw derivation back to its native address. The atom-prefix
lemma cuts through arbitrary intermediate heights, including inner parents. -/
set_option autoImplicit false
namespace QB.History.Phys
open BTBMS
open R4Validity (enc enc_node enc_snoc enc_empty col_snoc)
open TBMSY.BTBMS.NER
variable {e v : F} {O : List Column} {S : Column} {y c : Nat} {P : Word Nat}

private theorem path_address (he : IsStd e) {x : TBMS.Native.Expr}
    (p : R4Prefix.Path x (enc e)) : ∃ w, Reach e w ∧ enc w = x := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨e,⟨[],rfl⟩,rfl⟩
  | head step _ ih =>
    obtain ⟨w,h,rfl⟩ := ih
    obtain ⟨_,n,hs⟩ := step
    rw [R4Validity.fs_eq (Closure.std_inL (h.std he))] at hs
    obtain ⟨z,hz,eq⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨z,(h.then_pos (.single hz)).reach,eq⟩

theorem reach_of_raw (he : IsStd e) (p : R4Prefix.Path (enc v) (enc e)) : Reach e v := by
  obtain ⟨_,h,g⟩ := path_address he p
  exact R4Validity.enc_injective g ▸ h

theorem reach_atom (he : IsStd e) (p : R4Prefix.AtomPrefix (enc v) (enc e)) : Reach e v :=
  reach_of_raw he (R4Prefix.Archive.atom (R4Validity.generated_of_std he) p)

def rawFrame (O : List Column) (S : Column) (y : Nat) : R4Lower.Frame :=
  ⟨enc (.node O), R4Validity.col S, y+1⟩

def Stable (O : List Column) (S : Column) (y : Nat) : Prop :=
  R4Lower.Donors (rawFrame O S y) O.length

theorem seed_stable : Stable [[]] [] 0 := by
  refine ⟨?_,by decide,?_,?_,.inl ⟨rfl,rfl⟩⟩
  · simp [rawFrame,R4Validity.columns,Tree.cols]
  · rw [rawFrame]; simp [R4Validity.columns,Tree.cols,R4Validity.col_nil]
  · intro i pos lt; simp at lt; omega

theorem enc_frame (O : List Column) (S : Column) (y : Nat) (D : List Column) :
    enc (frame O S y D) = (rawFrame O S y).put (enc (.node D)) := by
  rw [frame,enc_snoc,col_snoc]; rfl

theorem enc_inside_snoc (O : List Column) (S : Column) (y : Nat) (P : Word Nat) (r : Row Nat) :
    enc (inside O S y (P ++ [r])) = (rawFrame O S y).put
      ((enc (height O.length P)).snoc (R4Validity.col (col O.length r))) := by
  rw [inside,enc_frame]
  have e : (height O.length (P ++ [r])).cols =
      (height O.length P).cols ++ [col O.length r] := by simp [height,Tree.cols]
  rw [e,enc_snoc]; rfl

theorem trim_native {q : Second Nat} (he : IsStd (inside O S y (P ++ [⟨some c,q⟩]))) :
    Reach (inside O S y (P ++ [⟨some c,q⟩])) (prepared O S y P [] c) := by
  apply reach_atom he
  rw [enc_inside_snoc, prepared,enc_frame,enc_snoc]
  apply R4Prefix.AtomPrefix.inside
  apply R4Prefix.AtomPrefix.heads
  · simp [R4Validity.col_nil,control]
  · rw [R4Validity.entries,R4Validity.entries]
    exact ⟨[R4Validity.cell (right O.length q,.empty)],rfl⟩

#print axioms trim_native
end QB.History.Phys
