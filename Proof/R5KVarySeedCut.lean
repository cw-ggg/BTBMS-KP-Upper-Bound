import R5KVarySeedPivot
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

def run (n : Forest (r+2)) : Forest r where
  fits _ t W := n.fits t t W
  high := fun h i m => (Nat.le_add_right r 2).trans (n.high h i m)
  move := by
    intro c t W b d h l
    have g := n.move (d:=d) h l
    rwa [QB.shift,if_pos l] at g

abbrev strip (j : ℕ) (n : Forest (r+2)) := node (j+1) (run n)

theorem readRun (a : (run n).fits c t V) : ∀ i ∈ trace V, r+1 < i := n.high a

theorem scanOne (a : Branch r (j+1) c R) (l : Low (r+1) Q) (nz : Q ≠ []) :
    ∃ B, scan R Q = (c,r+1+(j+1))::B := by
  obtain ⟨P,B,p,rfl⟩ := a
  refine ⟨B,?_⟩
  induction P with
  | nil => exact R5KFairSpan.scanHigh (a:=r+1) (by change r+1 < r+1+(j+1); omega) (fun x m => (l x m).le)
  | cons x P ih =>
    cases Q with
    | nil => contradiction
    | cons y Q =>
      rw [List.cons_append,scan,if_pos (by rw [p x List.mem_cons_self,l y List.mem_cons_self]; omega)]
      exact ih fun z m => p z (List.mem_cons_of_mem _ m)

theorem atRoot (len : U.length = t+1) (le : c ≤ t) (a : Branch r (j+1) c R)
    (hi : ∀ i ∈ trace V, r+1 < i) (la : r+1 < head A)
    (src : History i (U ++ [R] ++ V ++ [A])) :
    ∃ P B, Low (r+1) P ∧ P ≠ [] ∧ History i (U ++ [R] ++ V ++ [P ++ (c,r+1+(j+1))::B]) := by
  obtain ⟨P,B,b,l,k,h⟩ := pivot (U:=U ++ [R]) (c:=t+1) (by simp [len]) (by omega) hi la src
  let W := U ++ [R] ++ V
  let D := P ++ [(t+1,r+1)]
  have low : Low (r+1) D := lowAppend l (by simp [Low])
  have cut : History i (W ++ blocks W (t+1) D 1) :=
    .cut h (by simp [W,len]) k (fun x m => (l x m).le) (by decide)
  have get : W.getD (t+1) [] = R := by
    unfold W; rw [List.append_assoc,List.getD_append_right _ _ _ _ len.le]; simp [len]
  obtain ⟨S,e⟩ := scanOne a low (by simp [D])
  rw [blocks_next,suffix,if_neg (Nat.succ_ne_zero t),get,e,Nat.zero_mul,
    show push (t+1) 0 D = D by simp [push,QB.shift],show blocks W (t+1) D 0 = [] from rfl,
    List.nil_append,← List.singleton_append,← List.append_assoc] at cut
  have hd (d : ℕ) : push (t+1) d ((c,r+1+(j+1))::S) = (c,r+1+(j+1))::push (t+1) d S := by
    simp [push,QB.shift,show ¬ t < c by omega]
  rw [hd] at cut
  exact ⟨D,_,low,by simp [D],erase cut (by simp [len]; omega)⟩

def extra (r : ℕ) : Forest r where
  fits _ _ W := ∃ A, W = [A] ∧ r < head A
  high := by
    rintro _ _ _ ⟨A,rfl,a⟩ _ m
    obtain rfl := List.mem_singleton.mp m
    exact a.le
  move := by
    rintro c t W b d ⟨A,rfl,a⟩ _
    exact ⟨_,rfl,by rwa [R5KFairSpan.head_push]⟩

abbrev spare (j : ℕ) (n : Forest (r+2)) := append (strip j n) (extra r)

theorem twice (n : Forest (r+2)) : Step (spare j n) (append (strip j n) (strip j n)) := by
  rintro i U W c t len pos le _ ⟨_,_,rfl,⟨R,V,rfl,rr,v⟩,A,rfl,a⟩ g
  rw [← List.append_assoc,← List.singleton_append,← List.append_assoc] at g ⊢
  have hi : ∀ i ∈ trace V, r < i := fun i m => Nat.lt_trans (Nat.lt_succ_self r) (readRun v i m)
  obtain ⟨P,B,b,l,k,h⟩ := pivot (U:=U ++ [R]) (c:=t+1) (by simp [len]) (by omega) hi a g
  let D := U ++ [R] ++ V
  let Q := P ++ [(t+1,r)]
  have q : Low r Q := lowAppend l (by simp [Low])
  have cut : History i (D ++ blocks D (t+1) Q 1) :=
    .cut h (by simp [D,len]) k (fun x m => (l x m).le) (by decide)
  refine ⟨_,R5KFairOverflow.Deep.copyFits len le rr v q 1,by simpa [D] using cut,?_⟩
  have tr := R5KFairSpan.trace_blocks (U:=U ++ [R]) (c:=t+1) (T:=V)
    (by simp [len]) (Q:=Q) (by simp [Q]) 1
  have hd : head Q = r := by
    cases P with
    | nil => rfl
    | cons p P => exact l p List.mem_cons_self
  rw [hd,R5KFairSpan.times,List.replicate_succ,List.flatten_cons,List.cons_append] at tr
  obtain ⟨L,T,e,m⟩ := R5KFairSpan.first tr
  rw [← List.append_assoc,← List.singleton_append,← List.append_assoc,e]
  rw [e] at cut
  obtain ⟨S,s⟩ := raw g (by simp; omega)
  obtain ⟨F,d⟩ := raw (erase (T:=T) (by simpa [D] using cut : History i (D ++ [L] ++ T))
    (by simp [D]; omega)) (by simp [D]; omega)
  rw [m] at d
  rw [s,d]
  exact (less (P:=[]) (by simp) a _ F S T).le

end R5KVarySeed.Strip
