import R5KLowerPriceCertificate
import R5KLowerRestartCut

/-! Discharge the outer simulation's single local lowering obligation. -/
set_option autoImplicit false
namespace R5KLowerPrice.Bridge
open BTBMS QB.History.Phys R5KLowerRestart R5KLowerRestart.Price
variable {T : Tape} {j c i n : Nat} {A B : Line} {p q β : Price}

theorem firstPrint (h : FitsAt (i+1) p) :
    R4Lower.First (R4Validity.col (printLine (i+1) ((i,p)::A))) (i+1) := by
  refine ⟨_,(printLine (i+1) A).map R4Validity.cell,?_,begins_price h⟩
  rw [R4Validity.entries,printLine,List.map_cons,List.map_cons]; rfl

theorem donors (g : Good T (j+1)) (l : T j = A ++ (c,p)::B) :
    Stable (tapeCols T j) (printLine j A) c := by
  have len : (tapeCols T j).length = j := by simp [tapeCols]
  have here := g j (Nat.lt_succ_self _)
  rw [l] at here
  have lt : c < j := (here.early (c,p) (by simp)).1
  unfold Stable rawFrame
  rw [len]
  refine ⟨by simp [R4Validity.columns,Tree.cols,len],by omega,?_,?_,?_⟩
  · have nil : T 0 = [] := by
      cases e : T 0 with
      | nil => rfl
      | cons x L => exact (Nat.not_lt_zero _ ((g 0 (by omega)).early x (by rw [e]; simp)).1).elim
    simp [R4Validity.columns,Tree.cols,tape_get (show 0<j by omega),nil,printLine,R4Validity.col_nil]
  · intro i hi le
    obtain _|i := i
    · omega
    have row := g (i+1) (by omega)
    rcases row.first with z|⟨r,L,e⟩
    · omega
    change T (i+1) = (i,r)::L at e
    have ok := (row.early (i,r) (by rw [e]; simp)).2
    exact ⟨_,by simp [R4Validity.columns,Tree.cols,tape_get le,e],firstPrint (A:=L) ok⟩
  · obtain _|j := j
    · omega
    rcases here.first with z|⟨r,L,e⟩
    · omega
    cases A with
    | nil => exact .inl ⟨by simp [printLine,R4Validity.col_nil],by rw [(Prod.mk.inj (List.cons.inj e).1).1]; rfl⟩
    | cons x A =>
      rw [List.cons_append,List.cons.injEq] at e
      have ok := (here.early x (by simp)).2
      rw [e.1] at ok ⊢
      exact .inr (firstPrint ok)

theorem lower_line (g : Good T (j+1)) (l : T j = A ++ (c,p)::B) (h : q < p) (b : FitsAt j q)
    (std : IsStd (.node (tapeCols T j ++ [printLine j (A ++ [(c,p)])]))) :
    NonemptyReach (.node (tapeCols T j ++ [printLine j (A ++ [(c,p)])]))
      (.node (tapeCols T j ++ [QB.History.Phys.control (printLine j (A ++ [(c,q)])) c])) := by
  have hi := ((g j (Nat.lt_succ_self _)).early (c,p) (by rw [l]; simp)).2
  have len : (tapeCols T j).length = j := by simp [tapeCols]
  have step := decoded_lower (k:=p.key) (q:=q.key) (donors g l)
    (by rw [len]; exact hi) (by rw [len]; exact b) h
  rw [len] at step
  simpa [printLine,QB.History.Phys.control] using step (by simpa [printLine] using std)

theorem native : Lower where
  spare g l h b _ std := (lower_line g l h b std).reach

end R5KLowerPrice.Bridge
