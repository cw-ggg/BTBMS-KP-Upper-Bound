import R5KVarySeedBridge
/-! Support-parametric form of the strip construction of R5KNextHead. -/
set_option autoImplicit false
noncomputable section
namespace R5KVarySeed.Strip
open R5KLowerRestart R5KLowerRestart.Inner Ordinal
open R5KFairOverflow (Forest Low Root lowAppend append)
open R5KFairOverflow.Deep (Branch node gap Clear clear theta level normal pos fix first)
open R5KFairSpan (trace head tower scanHigh unshift)
open R5KLowerPrice.Bridge (blocks_next suffix shape RowAt)
open R5KFairLevels (O)
variable {r j i c t : ℕ} {U V W : Word} {R A Q P B : Row} {n m : Forest (r+2)}

theorem stackFits (len : U.length = t+1) (le : c ≤ t) (cl : Clear r c U) (rr : Branch r (j+1) c R)
    (v : (run n).fits (t+1) (t+1) V) (B : Row) (k : ℕ) :
    (stack j n k).fits c t (R::V ++ blocks (U ++ [R] ++ V) c ((t+1+V.length,r+1)::B) (k+1)) := by
  let D := U ++ [R] ++ V
  let L := D.length-c
  let Q := (t+1+V.length,r+1)::B
  let row := fun i : ℕ => push c (i*L) Q ++ push c ((i+1)*L) (suffix D c Q)
  let f := fun i : ℕ => row i ::
    (D.drop (c+1)).map (push c ((i+1)*L))
  have drop : D.drop (c+1) = U.drop (c+1) ++ (R::V) := by
    unfold D; rw [List.append_assoc,List.drop_append_of_le_length (by omega)]; rfl
  have gapMove (V : Word) (hv : ∀ x ∈ trace V, r ≤ x) (d a b : ℕ) :
      (gap r).fits a b (V.map (push c d)) := by
    change ∀ x ∈ trace (V.map (push c d)), r ≤ x
    simpa [trace,List.map_map,Function.comp_def] using hv
  have aft : ∀ x ∈ trace (D.drop (c+1)), r ≤ x := by
    rw [drop,R5KFairSpan.trace_append]
    exact fun x m => (List.mem_append.mp m).elim (cl x)
      ((strip j n).high (c:=c) (t:=t) ⟨R,V,rfl,rr,v⟩ x)
  suffices aux : ∀ i : ℕ, (stack j n k).fits (c+i*L) (t+i*L)
      (((R::V).map (push c (i*L))) ++ (List.range (k+1)).flatMap fun j => f (i+j)) by
    have e : push c 0 = id := by funext S; simp [push,QB.shift]
    simpa only [Nat.zero_mul,Nat.add_zero,Nat.zero_add,e,List.map_id,blocks,f,row,L,Q,suffix] using aux 0
  induction k with
  | zero =>
    intro i
    rw [List.range_succ_eq_map,List.flatMap_cons,Nat.add_zero]
    have a := (strip j n).move (d:=i*L) (b:=c) ⟨R,V,rfl,rr,v⟩ le
    rw [QB.shift,if_pos le_rfl] at a
    refine ⟨(R::V).map (push c (i*L)) ++ [row i],(D.drop (c+1)).map (push c ((i+1)*L)),?_,⟨_,_,rfl,a,row i,rfl,?_⟩,gapMove _ aft _ _ _⟩
    · simp [List.append_assoc,f]
    · change r < r+1; omega
  | succ k ih =>
    intro i
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,Nat.add_zero i]
    have a := (strip j n).move (d:=i*L) (b:=c) ⟨R,V,rfl,rr,v⟩ le
    rw [QB.shift,if_pos le_rfl] at a
    let H := (U.drop (c+1)).map (push c ((i+1)*L))
    have ef : f i = row i :: (H ++ (R::V).map (push c ((i+1)*L))) := by
      unfold f; rw [drop,List.map_append]
    rw [ef,List.cons_append,List.append_assoc H]
    have use {s u : ℕ} {X Y : Word} {F : Forest r} (p : (strip j n).fits s u X)
        (q : F.fits (u+X.length) (u+X.length) Y) :
        (node (j+1) (bridge n F)).fits s u (X ++ Y) := by
      obtain ⟨A,B,rfl,ra,rb⟩ := p
      exact ⟨A,_,rfl,ra,rfl,B,Y,rfl,rb,by rw [show u+1+B.length=u+(A::B).length by simp; omega]; exact q⟩
    apply use a
    refine ⟨row i,_,rfl,?_,H,_,rfl,gapMove _ cl _ _ _,?_⟩
    · refine ⟨[],push c (i*L) B ++ push c ((i+1)*L) (suffix D c Q),by simp [Low],?_⟩
      simp only [row,Q,push,List.map_cons,List.cons_append,List.nil_append]
      rw [QB.shift,if_pos (by omega),List.length_cons,List.length_map,
        show t+1+V.length+i*L=t+i*L+(V.length+1) by omega]
    · rw [List.length_map,List.length_cons]
      have b : t+i*L+(V.length+1)+1=c+(i+1)*L := by
        rw [Nat.succ_mul]; simp only [L,D,List.length_append,List.length_singleton,len]; omega
      have d : c+(i+1)*L+H.length=t+(i+1)*L := by
        simp only [H,List.length_map,List.length_drop,len]; omega
      rw [b,d]
      simpa [Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (i+1)

theorem unfoldStrip (s : Reserve m n) (k : ℕ) : Step (strip j m) (stack j n k) := by
    rintro i U W c t len pos le cl ⟨R,X,rfl,rr,v⟩ g
    rw [← List.singleton_append,← List.append_assoc] at g ⊢
    obtain ⟨V,A,u,a,z,l⟩ := s (by simp [len]) (by omega) le_rfl (clear (by simp [len])) v g
    have q : (run n).fits (t+1) (t+1) V := u
    obtain ⟨P,B,p,nz,src⟩ := atRoot len le rr (readRun q) a.high z
    let D := U ++ [R] ++ V
    let Q := P ++ [(c,r+1+j)]
    have cut : History i (D ++ blocks D c Q (k+1)) := .cut (a:=r+1+(j+1)) (B:=B) (P:=P)
      src (by simp [D,len]; omega) (by omega) (fun x m => by rw [p x m]; omega) (by omega)
    have eq : ∃ T, Q = (t+1+V.length,r+1)::T := by
      obtain ⟨T,e⟩ := raw src (by simp; omega)
      cases P with
      | nil => contradiction
      | cons x P =>
        rw [List.cons_append] at e
        have fx : x.1 = _ := congrArg Prod.fst (List.cons.inj e).1
        have xx : x = (t+1+V.length,r+1) := Prod.ext (by simp [len] at fx; omega) (p x List.mem_cons_self)
        exact ⟨P ++ [(c,r+1+j)],by unfold Q; rw [List.cons_append,xx]⟩
    obtain ⟨T,e⟩ := eq
    refine ⟨R::V ++ blocks D c Q (k+1),by rw [e]; exact stackFits len le cl rr u T k,
      by simpa [D] using cut,?_⟩
    rw [← List.append_assoc,← List.singleton_append,← List.append_assoc]
    apply le_trans _ l
    rw [e,blocks,List.range_succ_eq_map,List.flatMap_cons,Nat.zero_mul,
      show push c 0 ((t+1+V.length,r+1)::T) = (t+1+V.length,r+1)::T by simp [push,QB.shift],List.cons_append]
    obtain ⟨S,s⟩ := raw z (by simp; omega)
    rw [show (U ++ [R] ++ V).length - 1 = t+1+V.length by simp [len]] at s
    rw [s]
    exact (less (P:=[]) (by simp) (show r+1 < head A from a.high) _ _ _ _).le

end R5KVarySeed.Strip
