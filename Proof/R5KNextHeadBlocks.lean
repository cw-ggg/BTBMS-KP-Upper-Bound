import R5KNextHeadStack
set_option autoImplicit false
noncomputable section
namespace R5KNextHead
open R5KLowerRestart R5KLowerRestart.Inner BTBMS
open R5KFairOverflow R5KFairOverflow.Deep
open R5KFairSpan (trace head erase raw)
open R5KLowerPrice.Bridge (suffix)

open R5KFairCheckpoint (Pattern)
variable {c t : ℕ} {n m : Pattern 2} {U V : Word} {R A P : Row}

theorem stackFits (len : U.length = t+1) (le : c ≤ t) (r : Branch 0 3 c R)
    (v : (run n).fits (t+1) (t+1) V) (B : Row) (k : ℕ) :
    (stack n k).fits c t (R::V ++ blocks (U ++ [R] ++ V) c ((t+1+V.length,1)::B) (k+1)) := by
  let D := U ++ [R] ++ V
  let L := D.length-c
  let Q := (t+1+V.length,1)::B
  let row := fun i : ℕ => push c (i*L) Q ++ push c ((i+1)*L) (suffix D c Q)
  let f := fun i : ℕ => row i ::
    (D.drop (c+1)).map (push c ((i+1)*L))
  have drop : D.drop (c+1) = U.drop (c+1) ++ (R::V) := by
    unfold D; rw [List.append_assoc,List.drop_append_of_le_length (by omega)]; rfl
  suffices aux : ∀ i : ℕ, (stack n k).fits (c+i*L) (t+i*L)
      (((R::V).map (push c (i*L))) ++ (List.range (k+1)).flatMap fun j => f (i+j)) by
    have e : push c 0 = id := by funext S; simp [push,QB.shift]
    simpa only [Nat.zero_mul,Nat.add_zero,Nat.zero_add,e,List.map_id,blocks,f,row,L,Q,suffix] using aux 0
  induction k with
  | zero =>
    intro i
    rw [List.range_succ_eq_map,List.flatMap_cons,Nat.add_zero]
    have a := (strip n).move (d:=i*L) (b:=c) ⟨R,V,rfl,r,v⟩ le
    rw [QB.shift,if_pos le_rfl] at a
    refine ⟨(R::V).map (push c (i*L)) ++ [row i],(D.drop (c+1)).map (push c ((i+1)*L)),?_,⟨_,_,rfl,a,row i,rfl,?_⟩,anyGap _ _ _⟩
    · simp [List.append_assoc,f]
    · change 0 < 1; decide
  | succ k ih =>
    intro i
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,Nat.add_zero i]
    have a := (strip n).move (d:=i*L) (b:=c) ⟨R,V,rfl,r,v⟩ le
    rw [QB.shift,if_pos le_rfl] at a
    let H := (U.drop (c+1)).map (push c ((i+1)*L))
    have ef : f i = row i :: (H ++ (R::V).map (push c ((i+1)*L))) := by
      unfold f; rw [drop,List.map_append]
    rw [ef,List.cons_append,List.append_assoc H]
    have use {s u : ℕ} {X Y : Word} {F : Forest 0} (p : (strip n).fits s u X)
        (q : F.fits (u+X.length) (u+X.length) Y) :
        (node 3 (bridge n F)).fits s u (X ++ Y) := by
      obtain ⟨A,B,rfl,ra,rb⟩ := p
      exact ⟨A,_,rfl,ra,rfl,B,Y,rfl,rb,by rw [show u+1+B.length=u+(A::B).length by simp; omega]; exact q⟩
    apply use a
    refine ⟨row i,_,rfl,?_,H,_,rfl,anyGap _ _ _,?_⟩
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

theorem unfoldStrip (s : R5KFairCheckpoint.Next m n) (k : ℕ) : Step (strip m) (stack n k) := by
    rintro U W c t len pos le _ ⟨R,X,rfl,r,v⟩ g
    rw [← List.singleton_append,← List.append_assoc] at g ⊢
    obtain ⟨V,A,u,a,z,l⟩ := s (by simp [len]) (by omega) v g
    have q : (run n).fits (t+1) (t+1) V := u
    obtain ⟨P,B,p,nz,src⟩ := atRoot len le r (readRun q) a z
    let D := U ++ [R] ++ V
    let Q := P ++ [(c,3)]
    have cut : History 0 (D ++ blocks D c Q (k+1)) := .cut (a:=4) (B:=B) (P:=P)
      src (by simp [D,len]; omega) (by decide) (fun x m => by rw [p x m]; decide) (by omega)
    have eq : ∃ T, Q = (t+1+V.length,1)::T := by
      obtain ⟨T,e⟩ := raw src (by simp; omega)
      cases P with
      | nil => contradiction
      | cons x P =>
        rw [List.cons_append] at e
        have fx : x.1 = _ := congrArg Prod.fst (List.cons.inj e).1
        have xx : x = (t+1+V.length,1) := Prod.ext (by simp [len] at fx; omega) (p x List.mem_cons_self)
        exact ⟨P ++ [(c,3)],by unfold Q; rw [List.cons_append,xx]⟩
    obtain ⟨T,e⟩ := eq
    refine ⟨R::V ++ blocks D c Q (k+1),by rw [e]; exact stackFits len le r u T k,
      by simpa [D] using cut,?_⟩
    rw [← List.append_assoc,← List.singleton_append,← List.append_assoc]
    apply le_trans _ l
    rw [e,blocks,List.range_succ_eq_map,List.flatMap_cons,Nat.zero_mul,
      show push c 0 ((t+1+V.length,1)::T) = (t+1+V.length,1)::T by simp [push,QB.shift],List.cons_append]
    obtain ⟨S,s⟩ := raw z (by simp; omega)
    rw [show (U ++ [R] ++ V).length - 1 = t+1+V.length by simp [len]] at s
    rw [s]
    exact (R5KFairCheckpoint.cheaperFirst (by simp) (show 1 < head A from a) _ _ _).le
end R5KNextHead
