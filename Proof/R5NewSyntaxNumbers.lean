import R5NewSyntaxBind

/-! 数公理只用赋值名读出。每个固定式只看有限前缀，压栈律保证前缀均可出现。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
namespace R5NewSyntax.FO
open GapStudy.ThreeSort GapStudy.Refutation R5NewStation
variable {M : Model} {D : Table} (C : Chart M D)

def numeric : Low → E → E → P
  | .eq i j, w, a => eq (readN i w a) (readN j w a)
  | .rel k i j, w, a => rel k (readN i w a) (readN j w a)
  | .neg p, w, a => no (bind w a (numeric p))
  | .and p q, w, a => both (bind w a (numeric p)) (bind w a (numeric q))
  | .all .num p, w, a => allN fun n => bind w (number w a n) (numeric p)
  | _, _, _ => bad

theorem sat_stack (d : M.U) (x y : M.U) (b : List M.U) (p : E → E → P) :
    sat d (x :: y :: b) (stacked p) ↔ sat d (x :: y :: b) (p (var (b.length+1)) (var b.length)) := Iff.rfl

theorem sat_num (h : D.Rules) (p : Low) (w : D.S.W) (a : D.A.D w) (b : List M.U) :
    sat C.d (C.W w :: C.A a :: b) (stacked (numeric p)) ↔ D.eval (D.read a).n p := by
  induction p generalizing a b with
  | all k p ih =>
    cases k
    · change sat C.d _ (numeric (.all .num p) (var (b.length+1)) (var b.length)) ↔ _
      simp only [numeric,allN,sat_all,sat_imp,sat_bind,sat_test,isN,number,val_op,val_var,val_blank,
        List.length_cons,Nat.add_assoc,Nat.reduceAdd,Nat.add_sub_add_left,Nat.reduceSub,Nat.sub_self,
        List.getD_cons_zero,List.getD_cons_succ,C.isN,C.number,all_guard,ih,h.readN]
      exact Iff.rfl
    exact ⟨fun z => z rfl,False.elim⟩
  | neg p ih | and p q ip iq | eq | rel =>
    rw [sat_stack]
    simp only [numeric,sat_no,sat_both,sat_bind,sat_test,sat_eq,readN,rel,val_op,val_var,val_blank,
      List.length_cons,Nat.add_assoc,Nat.reduceAdd,Nat.add_sub_add_left,Nat.reduceSub,Nat.sub_self,
      List.getD_cons_zero,List.getD_cons_succ,C.readN,C.rel,C.injN.eq_iff, *]
    exact Iff.rfl
  | mem | elem => exact ⟨fun z => z rfl,False.elim⟩

def width : Low → ℕ
  | .eq i j | .rel _ i j => max i j + 1
  | .neg p | .all _ p => width p
  | .and p q => max (width p) (width q)
  | _ => 0

theorem depends (p : Low) (a b : ℕ → D.N) (h : ∀ i < width p, a i = b i) :
    D.eval a p ↔ D.eval b p := by
  induction p generalizing a b with
  | eq i j | rel _ i j =>
    simp only [width] at h
    simp only [Table.eval,h i (by omega),h j (by omega)]
  | neg p ih => exact not_congr (ih _ _ h)
  | and p q ip iq =>
    simp only [width] at h
    exact and_congr (ip a b (fun _ e => h _ (by omega))) (iq a b (fun _ e => h _ (by omega)))
  | all k p ih =>
    cases k
    · refine forall_congr' fun n => ih (cons a n) (cons b n) ?_
      rintro (_|i) l
      · rfl
      exact h i (Nat.lt_of_succ_lt l)
    exact Iff.rfl
  | mem | elem => exact Iff.rfl

theorem realizePrefix (h : D.Rules) (w : D.S.W) (m : ℕ) (a : ℕ → D.N) :
    ∃ z : D.A.D w, ∀ i < m, (D.read z).n i = a i := by
  induction m generalizing a with
  | zero => exact ⟨Classical.choice (h.names w).2.2.1,by simp⟩
  | succ m ih =>
    obtain ⟨z,k⟩ := ih (a ∘ Nat.succ)
    refine ⟨D.number z (a 0),?_⟩
    rw [h.readN]
    rintro (_|i) e
    · rfl
    exact k i (Nat.lt_of_succ_lt_succ e)
end R5NewSyntax.FO
