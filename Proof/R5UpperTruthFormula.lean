import R5UpperTruthPath

/-! 固定外壳的变量表。末句用 0=ω，1=D，2、3 为数值投影，4 为边图，5 为实数。
良序句另用 0=D，1 为指定关系的集合图，2 为族域。 -/
set_option autoImplicit false
namespace R5UpperTruth
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
open R5AdmissibleModel R5AdmissibleSemantics
open Val.Bounded (every every_real)
open Val (all_matrix imp_matrix alt_matrix)
variable {U : Type} {V : Relation U} {σ : ℕ → U} {D : (U → Prop) → Prop} {ζ : ℕ → U → Prop}

def digit (i x : ℕ) := bounded 10 5 (.and (Graph.entry 2 10 i) (Graph.entry 3 10 x))

def body : Formula := .and (bel 5 1) (every 6 0 (bounded 7 0 (.and (digit 6 7)
  (.and (every 8 0 (.imp (digit 6 8) (.eq 7 8)))
    (bounded 8 0 (bounded 9 0 (.and (Check.succOf 6 8) (.and (digit 8 9) (Graph.entry 4 9 7)))))))))

theorem digit_real (i x : ℕ) (hi : i ≠ 10) (hx : x ≠ 10) :
    (digit i x).Real V D σ ζ ↔ Digit V (σ 2) (σ 3) (σ 5) (σ i) (σ x) := by
  simp (disch:=first | exact hi | exact hx | decide) only
    [digit,Digit,bounded,Real,Graph.entry_real,bel,Mem,update_self,update_of_ne]

theorem body_real : body.Real V D σ ζ ↔ Mem V (σ 5) (σ 1) ∧
    Trace V (σ 0) (σ 2) (σ 3) (σ 4) (σ 5) := by
  simp (disch:=decide) only [body,Trace,every_real,bounded,real_imp,Real,digit_real,
    Graph.entry_real,Check.succ_real,bel,Mem,update_self,update_of_ne]

theorem every_matrix {p : Formula} {i j : ℕ} (h : i ≠ j) (m : Matrix false p) :
    Matrix false (every i j p) := .neg (.bd _ _ h (.neg m))

theorem digit_matrix (i x : ℕ) : Matrix false (digit i x) :=
  .bd _ _ (by decide) (.both (Pure.entry_matrix _ _ _) (Pure.entry_matrix _ _ _))

theorem body_matrix : Matrix false body := .both (.mem _ _) (every_matrix (by decide)
  (.bd _ _ (by decide) (.both (digit_matrix _ _)
    (.both (every_matrix (by decide) (imp_matrix (digit_matrix _ _) (.eq _ _)))
      (.bd _ _ (by decide) (.bd _ _ (by decide) (.both (Pure.succ_matrix _ _)
        (.both (digit_matrix _ _) (Pure.entry_matrix _ _ _)))))))))

def order : Formula := .and Schema.lineAx (every 3 2 (.imp (bounded 4 0 (bel 4 3))
  (bounded 4 0 (.and (bel 4 3) (every 5 0 (.imp (bel 5 3) (.neg (Graph.entry 1 5 4))))))))

theorem order_real : order.Real V D σ ζ ↔ Linear V (σ 0) (σ 1) ∧
    ∀b, Mem V b (σ 2) → (∃x, Mem V x (σ 0) ∧ Mem V x b) →
      ∃x, Mem V x (σ 0) ∧ Mem V x b ∧ ∀y, Mem V y (σ 0) → Mem V y b →
        ¬Graph.Entry V (σ 1) y x := by
  simp (disch:=decide) only [order,Schema.line_real,every_real,bounded,real_imp,Real,
    Graph.entry_real,bel,Mem,update_self,update_of_ne]

theorem line_matrix : Matrix false Schema.lineAx := by
  unfold Schema.lineAx
  repeat' first
    | apply all_matrix | apply imp_matrix | apply Pure.entry_matrix | apply alt_matrix
    | apply Matrix.both | apply Matrix.neg | apply Matrix.mem | apply Matrix.eq

theorem order_matrix : Matrix false order :=
  .both line_matrix (every_matrix (by decide) (imp_matrix (.bd _ _ (by decide) (.mem _ _))
    (.bd _ _ (by decide) (.both (.mem _ _) (every_matrix (by decide)
      (imp_matrix (.mem _ _) (.neg (Pure.entry_matrix _ _ _))))))))

end R5UpperTruth
