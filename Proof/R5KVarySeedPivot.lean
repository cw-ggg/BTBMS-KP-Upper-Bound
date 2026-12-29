import R5KVarySeedScript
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

variable {a : ℕ} {T : Word}

def Pivot (i : ℕ) (W : Word) (c a : ℕ) := ∃ (P B : Row) (b : ℕ),
  (∀ x ∈ P, x.2 = a) ∧ a < b ∧ History i (W ++ [P ++ (c,b)::B])

theorem pivot (len : U.length = c+1) (pos : 0 < c)
    (hi : ∀ i ∈ trace T, a < i) {A : Row} (la : a < head A)
    (src : History i (U ++ T ++ [A])) : Pivot i (U ++ T) c a := by
  induction T generalizing U c with
  | nil =>
    rw [List.append_nil] at src ⊢
    have m := (shape src).last
    rcases m.2 with ⟨e,_⟩|⟨p,b,B,e,rfl⟩
    · omega
    have eq : p = c := by omega
    subst p
    exact ⟨[],B,b,by simp,la,src⟩
  | cons R T ih =>
    rw [show U ++ R::T = U ++ [R] ++ T by simp] at src ⊢
    have rh : a < head R := hi _ List.mem_cons_self
    obtain ⟨P,B,b,low,lt,h⟩ := ih (U:=U ++ [R]) (c:=c+1) (by simp [len]) (by omega)
      (fun i e => hi i (List.mem_cons_of_mem _ e)) src
    let W := U ++ [R] ++ T
    let Q := P ++ [(c+1,a)]
    have cap : c+1 < W.length := by simp [W,len]
    have below : ∀ x ∈ P, x.2 ≤ a := fun x m => (low x m).le
    have cut : History i (W ++ blocks W (c+1) Q 1) := .cut h cap lt below (by decide)
    have rr : RowAt (c+1) R := by
      have g := ((shape src).left.left).last
      rwa [len] at g
    have get : W.getD (c+1) [] = R := by
      unfold W; rw [List.append_assoc,List.getD_append_right _ _ _ _ len.le]; simp [len]
    have same : suffix W (c+1) Q = R := by
      unfold suffix; rw [if_neg (Nat.succ_ne_zero c),get]
      apply scanHigh rh
      intro x m
      rcases List.mem_append.mp m with p|p
      · exact below x p
      obtain rfl := List.mem_singleton.mp p; exact le_rfl
    rw [blocks_next,same,unshift rr,Nat.zero_mul,show push (c+1) 0 Q = Q by simp [push,QB.shift],
      show blocks W (c+1) Q 0 = [] from rfl,List.nil_append,← List.singleton_append,
      ← List.append_assoc] at cut
    have out := erase cut (by simp; omega)
    rcases rr.2 with ⟨e,_⟩|⟨p,b',B',e,rfl⟩
    · omega
    have eq : p = c := by omega
    subst p
    refine ⟨Q,B',b',?_,rh,out⟩
    intro x m
    rcases List.mem_append.mp m with p|p
    · exact low x p
    obtain rfl := List.mem_singleton.mp p; rfl

theorem raw {A : Row} (h : History i (U ++ [A])) (len : 2 ≤ U.length) :
    ∃ B : Row, A = (U.length-1,head A)::B := by
  rcases (shape h).last.2 with ⟨e,_⟩|⟨p,b,B,e,rfl⟩
  · omega
  rw [e]; exact ⟨B,rfl⟩

theorem less {a b : ℕ} (len : 0 < U.length) (l : a < b)
    (P : Row) (c : ℕ) (R B : Row) (T : Word) :
    Inner.print i (U ++ (P ++ (c,a)::R)::T) < Inner.print i (U ++ [P ++ (c,b)::B]) := by
  induction b,l using Nat.le_induction generalizing B with
  | base => exact cheaper i len P c R B T
  | succ b _ ih => exact (ih []).trans (cheaper i len P c [] B [])


end R5KVarySeed.Strip
