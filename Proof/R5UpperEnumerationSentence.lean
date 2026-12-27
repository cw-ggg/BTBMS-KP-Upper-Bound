import R5UpperEnumerationGraph

/-! Ω(ω₁+1) 存在的一阶式。外层 0,3,4,5,6,7 分别存 ω₁、ω、末下标 s、定义域 d、枚举图 f 和末值 t。
    核验可容许性时 0 改存待验序数，1,2 存层历史与末层，4 供 checked 读取。 -/
set_option autoImplicit false
namespace R5UpperEnumeration
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Formula Function R5AdmissibleModel
variable {X : Type} {V : Relation X} {D : (X → Prop) → Prop}
    {σ : ℕ → X} {ζ : ℕ → X → Prop}

namespace Sentence

def admissible : Formula := .ex 2 (.and (.ex 1 (Levels.history Truth.checks))
  (.and (bel 3 2) (.ex 4 (.and (.eq 4 2) Syntax.checked))))

def increasing : Formula := .all 8 (.all 9 (.all 10 (.all 11
  (.imp (Graph.entry 6 8 10) (.imp (Graph.entry 6 9 11) (.imp (bel 8 9) (bel 10 11)))))))

def enumerates : Formula := .and (Graph.onDomain 6 5) (.and (Graph.entry 6 4 7)
  (.and increasing (.and (.all 8 (.all 0 (.imp (Graph.entry 6 8 0) admissible)))
    (.all 0 (.imp (alt (bel 0 7) (.eq 0 7)) (.imp admissible (.ex 8 (Graph.entry 6 8 0))))))))

def existsGraph : Formula := .ex 0 (.ex 3 (.and Schema.natural (.and Schema.initial
  (.ex 4 (.ex 5 (.ex 6 (.ex 7 (.and (Check.succOf 0 4)
    (.and (Check.succOf 4 5) enumerates)))))))))

theorem admissible_real : admissible.Real V D σ ζ ↔ Admissible V (σ 3) (σ 0) := by
  simp (disch:=decide) only [admissible,Admissible,RealLevel,Real,bel,Mem,
    Levels.history_real (Truth.checked V),Syntax.checked_real,update_self,update_of_ne,
    exists_eq_left]

theorem increasing_real : increasing.Real V D σ ζ ↔ Increasing V (σ 6) := by
  simp (disch:=decide) only [increasing,Increasing,real_all,real_imp,Graph.entry_real,
    bel,Mem,Real,update_self,update_of_ne]

theorem enumerates_real : enumerates.Real V D σ ζ ↔
    Enumerates V (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) := by
  simp (disch:=decide) only [enumerates,Enumerates,Upto,real_all,real_imp,real_alt,
    Graph.onDomain_real,Graph.entry_real,admissible_real,increasing_real,
    bel,Mem,Real,update_self,update_of_ne]

theorem existsGraph_real : existsGraph.Real V D σ ζ ↔ HasEnumeration V := by
  simp (disch:=decide) only [existsGraph,HasEnumeration,Real,Schema.natural_real,
    Schema.initial_real,Check.succ_real,enumerates_real,update_self,update_of_ne]

/-- 只允许已绑定的对象变量、等号和关系 0。 -/
private noncomputable def checkClosed (ctx : List ℕ) (p : Formula) : Bool :=
  Formula.rec (motive := fun _ => List ℕ → Bool)
    (fun x y c => c.contains x && c.contains y)
    (fun r x y c => match r with
      | 0 => c.contains x && c.contains y
      | _ + 1 => false)
    (fun _ _ _ => false) (fun _ b => b)
    (fun _ _ b d c => b c && d c)
    (fun x _ b c => b (x :: c)) (fun _ _ _ _ => false) p ctx

private theorem checkClosed_sound (p : Formula) (ctx : List ℕ) (h : checkClosed ctx p) :
    Matrix false p ∧ ∀ s i, p.free s i → s = false ∧ i ∈ ctx := by
  induction p generalizing ctx with
  | eq x y =>
    refine ⟨.eq x y,?_⟩
    simp only [checkClosed,Bool.and_eq_true,List.contains_iff_mem] at h
    rintro _ _ ⟨a,rfl|rfl⟩
    · exact ⟨a,h.1⟩
    exact ⟨a,h.2⟩
  | rel r x y =>
    cases r with
    | zero =>
      refine ⟨.mem x y,?_⟩
      simp only [checkClosed,Bool.and_eq_true,List.contains_iff_mem] at h
      rintro _ _ ⟨a,rfl|rfl⟩
      · exact ⟨a,h.1⟩
      exact ⟨a,h.2⟩
    | succ => simp [checkClosed] at h
  | mem | exSet => simp [checkClosed] at h
  | neg p ih =>
    obtain ⟨m,b⟩ := ih ctx h
    exact ⟨.neg m,b⟩
  | and p q ip iq =>
    simp only [checkClosed,Bool.and_eq_true] at h
    obtain ⟨m,b⟩ := ip ctx h.1
    obtain ⟨n,c⟩ := iq ctx h.2
    exact ⟨.both m n,fun s i f => Or.elim f (b s i) (c s i)⟩
  | ex x p ih =>
    obtain ⟨m,b⟩ := ih (x :: ctx) h
    refine ⟨.exists' x rfl m,?_⟩
    rintro s i ⟨a,f⟩
    obtain ⟨e,u⟩ := b s i f
    exact ⟨e,(List.mem_cons.mp u).resolve_left (a e)⟩

theorem existsGraph_syntax : Matrix false existsGraph ∧ ∀ s i, ¬existsGraph.free s i := by
  obtain ⟨m,b⟩ := checkClosed_sound existsGraph [] (by rfl)
  exact ⟨m,fun s i f => List.not_mem_nil (b s i f).2⟩

theorem existsGraph_first : existsGraph.firstOrder := existsGraph_syntax.1.first
end Sentence

/-- 原始纯隶属理论和用于同一程序 WO 句的具名版本。 -/
def UPure : Set Formula := insert Sentence.existsGraph Schema.K
def UNamed : Set Formula := insert Sentence.existsGraph Schema.KNamed

theorem pure_first {p} (h : p ∈ UPure) : p.firstOrder :=
  Or.elim h (fun e => e.symm ▸ Sentence.existsGraph_first) Schema.k_first

theorem named_first {p} (h : p ∈ UNamed) : p.firstOrder :=
  Or.elim h (fun e => e.symm ▸ Sentence.existsGraph_first) Schema.named_first

variable [Nonempty X]

theorem graph_models (T : Set Formula) :
    Schema.Models V (insert Sentence.existsGraph T) ↔ Schema.Models V T ∧ HasEnumeration V := by
  constructor
  · intro h
    exact ⟨fun _ m => h _ (.inr m),Sentence.existsGraph_real.mp (h _ (.inl rfl)
      (fun _ => Classical.arbitrary X) (fun _ _ => False) (fun _ => trivial))⟩
  rintro ⟨h,g⟩ p (rfl|m)
  · exact fun _ _ _ => Sentence.existsGraph_real.mpr g
  exact h _ m

theorem pure_models : Schema.Models V UPure ↔ Schema.Models V Schema.K ∧ HasEnumeration V :=
  graph_models _

theorem named_models : Schema.Models V UNamed ↔ Schema.Models V Schema.KNamed ∧ HasEnumeration V :=
  graph_models _

end R5UpperEnumeration
