import R5KFairOverflowBranch
set_option autoImplicit false
noncomputable section
namespace R5KFairOverflow.Deep
open R5KLowerRestart R5KLowerRestart.Inner Ordinal BTBMS
open R5KFairSpan (trace head erase)
open R5KLowerPrice.Bridge (suffix)
open R5KFairLevels (O)
variable {k j c t : ℕ} {U : Word} {P B : Row} {F : Forest k}

/-- Intervening copies of preceding siblings remain present. -/
def gap (k : ℕ) : Forest k where
  fits _ _ W := ∀ i ∈ trace W, k ≤ i
  high h := h
  move := by
    intro c t W b d h _
    simpa [trace,List.map_map,Function.comp_def] using h

noncomputable def path (k j : ℕ) : ℕ → Forest k
  | 0 => empty
  | n+1 => node j (append (gap k) (path k j n))

theorem pathFits (len : U.length = t+1) (le : c ≤ t) (hi : Clear k c U) (p : Low k P)
    (n : ℕ) : (path k j n).fits c t (blocks U c (P ++ [(c,k+1+j)]) n) := by
  let L := U.length-c
  let Q := P ++ [(c,k+1+j)]
  let f := fun r : ℕ => (push c (r*L) Q ++ push c ((r+1)*L) (suffix U c Q)) ::
    (U.drop (c+1)).map (push c ((r+1)*L))
  suffices aux : ∀ r : ℕ, (path k j n).fits (c+r*L) (t+r*L)
      ((List.range n).flatMap fun i => f (r+i)) by
    simpa only [Nat.zero_mul,Nat.add_zero,Nat.zero_add,blocks,f,L,Q,suffix] using aux 0
  induction n with
  | zero => intro r; rfl
  | succ n ih =>
    intro r
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    let V := (U.drop (c+1)).map (push c ((r+1)*L))
    refine ⟨_,_,rfl,?_,V,_,rfl,?_,?_⟩
    · refine ⟨_,push c ((r+1)*L) (suffix U c Q),lowPush p c (r*L),?_⟩
      simp [push,Q,QB.shift]
    · change ∀ i ∈ trace V, k ≤ i
      simpa [trace,V,List.map_map,Function.comp_def,Clear] using hi
    · have a : t+r*L+1=c+(r+1)*L := by rw [Nat.succ_mul]; unfold L; omega
      have b : t+r*L+1+V.length=t+(r+1)*L := by
        rw [Nat.succ_mul]; simp only [V,List.length_map,List.length_drop]; unfold L; omega
      rw [b,a]
      simpa [Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (r+1)

theorem toPath (n : ℕ) : Step (node (j+1) F) (path k j (n+1)) := by
  rintro U W c t len pos le hi ⟨R,V,rfl,⟨P,B,p,rfl⟩,_⟩ g
  rw [← List.singleton_append,← List.append_assoc] at g ⊢
  have src := erase g (by simp; omega)
  let Q := P ++ [(c,k+1+j)]
  have cut : History 0 (U ++ blocks U c Q (n+1)) :=
    .cut (P:=P) (a:=k+1+(j+1)) (B:=B) src (by omega) (by omega)
      (fun x m => by rw [p x m]; omega) (by omega)
  refine ⟨_,pathFits len le hi p (n+1),cut,?_⟩
  have tail : Inner.print 0 (U ++ [P ++ (c,k+1+(j+1))::B]) ≤
      Inner.print 0 (U ++ [P ++ (c,k+1+(j+1))::B] ++ V) := by
    cases V with
    | nil => simp
    | cons a v => exact le_of_lt (by simpa only [List.append_nil] using
        (R5KFairLevels.cmp (U ++ [P ++ (c,k+1+(j+1))::B]) [] (a::v) (by simp)).mpr rfl)
  apply le_trans _ tail
  rw [blocks,List.range_succ_eq_map,List.flatMap_cons,Nat.zero_mul]
  rw [show push c 0 (P ++ [(c,k+1+j)]) = P ++ [(c,k+1+j)] by simp [push,QB.shift],
    List.append_assoc P,List.singleton_append,List.cons_append]
  exact (cheaper (k:=k+1+j) (by omega) _ _ _ _ _).le
#print axioms toPath
end R5KFairOverflow.Deep
