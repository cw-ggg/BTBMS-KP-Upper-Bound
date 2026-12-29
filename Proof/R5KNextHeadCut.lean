import R5KFairOverflowResult
set_option autoImplicit false
noncomputable section
namespace R5KNextHead
open R5KLowerRestart R5KLowerRestart.Inner BTBMS
open R5KFairOverflow R5KFairOverflow.Deep
open R5KFairSpan (trace head erase pivot raw)
open R5KLowerPrice.Bridge (blocks_next suffix)

open R5KFairCheckpoint (Pattern)
variable {c t : ℕ} {n : Pattern 2} {U V : Word} {R A Q : Row}

def run (n : Pattern 2) : Forest 0 where
  fits _ t W := n.fits t W
  high := fun _ _ _ => Nat.zero_le _
  move := fun h l => n.move h l

abbrev strip (n : Pattern 2) := node 3 (run n)

theorem anyGap (U : Word) (c t : ℕ) : (gap 0).fits c t U := fun _ _ => Nat.zero_le _

theorem readRun (a : (run n).fits c t V) : ∀ i ∈ trace V, 1 < i := n.high a

theorem scanOne (a : Branch 0 3 c R) (l : Low 1 Q) (nz : Q ≠ []) :
    ∃ B, scan R Q = (c,4)::B := by
  obtain ⟨P,B,p,rfl⟩ := a
  refine ⟨B,?_⟩
  induction P with
  | nil => exact R5KFairSpan.scanHigh (a:=1) (by change 1 < 4; decide) (fun x m => (l x m).le)
  | cons x P ih =>
    cases Q with
    | nil => contradiction
    | cons y Q =>
      rw [List.cons_append,scan,if_pos (by rw [p x List.mem_cons_self,l y List.mem_cons_self]; decide)]
      exact ih fun z m => p z (List.mem_cons_of_mem _ m)

theorem atRoot (len : U.length = t+1) (le : c ≤ t) (a : Branch 0 3 c R)
    (hi : ∀ i ∈ trace V, 1 < i) (la : 1 < head A)
    (src : History 0 (U ++ [R] ++ V ++ [A])) :
    ∃ P B, Low 1 P ∧ P ≠ [] ∧ History 0 (U ++ [R] ++ V ++ [P ++ (c,4)::B]) := by
  obtain ⟨P,B,b,l,k,h⟩ := pivot (U:=U ++ [R]) (c:=t+1) (by simp [len]) (by omega) hi la src
  let W := U ++ [R] ++ V
  let D := P ++ [(t+1,1)]
  have low : Low 1 D := lowAppend l (by simp [Low])
  have cut : History 0 (W ++ blocks W (t+1) D 1) :=
    .cut h (by simp [W,len]) k (fun x m => (l x m).le) (by decide)
  have get : W.getD (t+1) [] = R := by
    unfold W; rw [List.append_assoc,List.getD_append_right _ _ _ _ len.le]; simp [len]
  obtain ⟨S,e⟩ := scanOne a low (by simp [D])
  rw [blocks_next,suffix,if_neg (Nat.succ_ne_zero t),get,e,Nat.zero_mul,
    show push (t+1) 0 D = D by simp [push,QB.shift],show blocks W (t+1) D 0 = [] from rfl,
    List.nil_append,← List.singleton_append,← List.append_assoc] at cut
  have hd (d : ℕ) : push (t+1) d ((c,4)::S) = (c,4)::push (t+1) d S := by
    simp [push,QB.shift,show ¬ t < c by omega]
  rw [hd] at cut
  exact ⟨D,_,low,by simp [D],erase cut (by simp [len]; omega)⟩

/-- A spare positive column after the strip buys a second sibling. -/
def extra : Forest 0 where
  fits _ _ W := ∃ A, W = [A] ∧ 0 < head A
  high := fun _ _ _ => Nat.zero_le _
  move := by
    rintro c t W b d ⟨A,rfl,a⟩ _
    exact ⟨_,rfl,by rwa [R5KFairSpan.head_push]⟩

abbrev spare (n : Pattern 2) := append (strip n) extra

theorem twice (n : Pattern 2) : Step (spare n) (append (strip n) (strip n)) := by
  rintro U W c t len pos le _ ⟨_,_,rfl,⟨R,V,rfl,r,v⟩,A,rfl,a⟩ g
  rw [← List.append_assoc,← List.singleton_append,← List.append_assoc] at g ⊢
  have hi : ∀ i ∈ trace V, 0 < i := fun i m => Nat.lt_trans (by decide : 0 < 1) (readRun v i m)
  obtain ⟨P,B,b,l,k,h⟩ := pivot (U:=U ++ [R]) (c:=t+1) (by simp [len]) (by omega) hi a g
  let D := U ++ [R] ++ V
  let Q := P ++ [(t+1,0)]
  have q : Low 0 Q := lowAppend l (by simp [Low])
  have cut : History 0 (D ++ blocks D (t+1) Q 1) :=
    .cut h (by simp [D,len]) k (fun x m => (l x m).le) (by decide)
  refine ⟨_,Deep.copyFits len le r v q 1,by simpa [D] using cut,?_⟩
  have tr := R5KFairSpan.trace_blocks (U:=U ++ [R]) (c:=t+1) (T:=V)
    (by simp [len]) (Q:=Q) (by simp [Q]) 1
  have hd : head Q = 0 := by
    cases P with
    | nil => rfl
    | cons p P => exact l p List.mem_cons_self
  rw [hd,R5KFairSpan.times,List.replicate_succ,List.flatten_cons,List.cons_append] at tr
  obtain ⟨L,T,e,m⟩ := R5KFairSpan.first tr
  rw [← List.append_assoc,← List.singleton_append,← List.append_assoc,e]
  rw [e] at cut
  obtain ⟨S,s⟩ := raw g (by simp; omega)
  obtain ⟨F,d⟩ := raw (erase (T:=T) (by simpa [D] using cut : History 0 (D ++ [L] ++ T))
    (by simp [D]; omega)) (by simp [D]; omega)
  rw [m] at d
  rw [s,d]
  exact (R5KFairCheckpoint.cheaperFirst (by simp) a F S T).le
end R5KNextHead

