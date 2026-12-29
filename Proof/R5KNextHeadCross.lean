import R5KNextHeadCut
set_option autoImplicit false
noncomputable section
namespace R5KNextHead
open R5KLowerRestart R5KLowerRestart.Inner BTBMS
open R5KFairOverflow R5KFairOverflow.Deep
open R5KFairSpan (trace head erase raw)
open R5KLowerPrice.Bridge (blocks_next suffix)

variable {c t : ℕ} {U V W : Word} {R A P B : Row}
theorem lowerAux (len : 0 < U.length) (P : Row) (c : ℕ) {a b : ℕ} (l : a < b) (R B : Row) :
    Inner.print 0 (U ++ [P ++ (c,a)::R]) < Inner.print 0 (U ++ [P ++ (c,b)::B]) := by
  induction b,l using Nat.le_induction generalizing B with
  | base => exact cheaper len P c R B []
  | succ b _ ih => exact (ih []).trans (cheaper len P c [] B [])


/-- Pass a reserved head across an arbitrary number of intervening high columns. -/
theorem cross (len : U.length = t+1) (pos : 0 < t) (hi : ∀ i ∈ trace V, 1 < i)
    {a : ℕ} (p : Low 0 P) (ha : 0 < a)
    (h : History 0 (U ++ V ++ W ++ [P ++ (t+V.length,a)::B])) :
    ∃ R, Root 0 t R ∧ History 0 (U ++ V ++ W ++ [R]) ∧
      Inner.print 0 (U ++ V ++ W ++ [R]) ≤ Inner.print 0 (U ++ V ++ W ++ [P ++ (t+V.length,a)::B]) := by
  induction V using List.reverseRecOn generalizing W P B a with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at h ⊢
    by_cases m : a = 1
    · subst a; exact ⟨_,⟨P,B,p,rfl⟩,h,le_rfl⟩
    let D := U ++ [] ++ W
    let Q := P ++ [(t,1)]
    have cut : History 0 (D ++ blocks D t Q 1) := .cut (P:=P) (B:=B) (a:=a)
      h (by simp [D,len]; omega) (by omega) (fun x i => by rw [p x i]; decide) (by decide)
    rw [blocks_next,Nat.zero_mul,show push t 0 Q = Q by simp [push,QB.shift],
      show blocks D t Q 0 = [] from rfl,List.nil_append,← List.singleton_append,
      ← List.append_assoc] at cut
    unfold Q at cut
    rw [List.append_assoc P,List.singleton_append] at cut
    refine ⟨_,⟨P,_,p,rfl⟩,erase cut (by simp [D]; omega),?_⟩
    exact (lowerAux (by simp; omega) P t (by omega : 1 < a) _ B).le
  | append_singleton V S ih =>
    let d := t+V.length+1
    let D := U ++ V ++ [S] ++ W
    let Q := P ++ [(d,0)]
    rw [List.length_append,List.length_singleton,← Nat.add_assoc,← List.append_assoc] at h ⊢
    rw [R5KFairSpan.trace_append] at hi
    have hs : 1 < head S := hi _ (List.mem_append_right _ List.mem_cons_self)
    have cap : d < D.length := by simp [D,d,len]; omega
    have cut : History 0 (D ++ blocks D d Q 1) := .cut (P:=P) (B:=B) (a:=a)
      h cap ha (fun x i => (p x i).le) (by decide)
    have get : D.getD d [] = S := by
      have el : (U ++ V).length = d := by simp [len,d]; omega
      unfold D; rw [List.append_assoc,List.getD_append_right _ _ _ _ el.le]; simp [el]
    have q : Low 0 Q := lowAppend p (by simp [Low])
    have ee : suffix D d Q = S := by
      rw [suffix,if_neg (show d ≠ 0 by unfold d; omega),get]
      exact R5KFairSpan.scanHigh (by omega : 0 < head S) (fun x i => (q x i).le)
    have ss := erase (T:=W) (R5KFairSpan.erase h (by simp; omega) : History 0 (U ++ V ++ [S] ++ W)) (by simp; omega)
    have rs := (R5KLowerPrice.Bridge.shape ss).last
    have el : (U ++ V).length = d := by simp [len,d]; omega
    obtain ⟨T,st⟩ := raw ss (by simp; omega)
    rw [el] at rs st
    rw [blocks_next,ee,R5KFairSpan.unshift rs,Nat.zero_mul,show push d 0 Q = Q by simp [push,QB.shift],
      show blocks D d Q 0 = [] from rfl,List.nil_append,← List.singleton_append,
      ← List.append_assoc] at cut
    have step : History 0 (D ++ [Q ++ (t+V.length,head S)::T]) := by
      have e : History 0 (D ++ [Q ++ S]) := erase cut (by simp [D]; omega)
      exact (show Q ++ S = Q ++ (t+V.length,head S)::T from congrArg (Q ++ ·) st) ▸ e
    unfold D at step
    rw [List.append_assoc (U ++ V) [S] W] at step
    obtain ⟨A,r,z,b⟩ := ih (W:=[S] ++ W) (fun i m => hi i (List.mem_append_left _ m)) q
      (by omega : 0 < head S) step
    rw [← List.append_assoc (U ++ V) [S] W] at z b
    refine ⟨A,r,z,b.trans ?_⟩
    unfold Q
    rw [List.append_assoc P,List.singleton_append]
    exact (lowerAux (by simp) P d ha _ _).le
end R5KNextHead
