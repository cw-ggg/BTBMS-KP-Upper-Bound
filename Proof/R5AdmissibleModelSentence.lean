import R5AdmissibleModelScene

/-! 在上游一阶演算内写出单个存在可容许层的句子。历史和集合满足表
使用原语言的检查式。参数槽 4,5,6,7,8 依次为层、赋值域、真值表、公式和赋值。 -/
namespace R5AdmissibleModel.Syntax
open GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function Parse Formula
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
    {σ : ℕ → U} {ζ : ℕ → U → Prop}

def branch : Formula := .and (node 10 11 4 12)
  (.ex 13 (.ex 14 (.ex 15 (.ex 16 (.ex 17 (.ex 18
    (.and (Check.succOf 11 13) (.and (node 12 13 3 14)
      (.and (Graph.pair 14 15 16) (.and (node 15 13 1 17)
        (.and (Graph.pair 17 11 18) (.and (bel 18 11) (bel 16 9)))))))))))))

def small : Formula := .ex 9 (.and (bel 7 9) (.all 10 (.imp (bel 10 9)
  (.ex 11 (.ex 12 (alt (alt (node 10 11 0 12) (node 10 11 1 12))
    (alt (.and (node 10 11 2 12) (bel 12 9))
      (alt (.and (node 10 11 3 12) (.ex 15 (.ex 16
        (.and (Graph.pair 12 15 16) (.and (bel 15 9) (bel 16 9)))))) branch))))))))

def arguments : Formula := .and (bel 8 5) (.ex 9 (.ex 10 (.ex 11
  (.and (Thin.Pure.length 8 9) (.and (Check.succOf 9 10) (.and (Check.succOf 10 11) (well 7 11)))))))

def readTwo (x y : ℕ) : Formula := .ex 13 (.and (bel 13 5) (.and (Val.append 8 x 13)
  (.ex 14 (.and (bel 14 5) (.and (Val.append 13 y 14) (Graph.entry 6 7 14))))))

theorem small_real : small.Real V D σ ζ ↔ SmallCode V (σ 7) := by
  simp (disch:=decide) only [small,branch,SmallCode,SmallStep,real_all,real_imp,real_alt,Real,
    node_real,Check.succ_real,Graph.pair_real,bel,Mem,update_self,update_of_ne]

theorem arguments_real : arguments.Real V D σ ζ ↔ Args V (σ 5) (σ 7) (σ 8) := by
  simp (disch:=decide) only [arguments,Args,Real,Thin.Pure.length_real,Check.succ_real,
    well_real,bel,Mem,update_self,update_of_ne]

theorem readTwo_real (x y : ℕ) (a : x < 13) (b : y < 13) :
    (readTwo x y).Real V D σ ζ ↔ ReadTwo V (σ 5) (σ 6) (σ 7) (σ 8) (σ x) (σ y) := by
  simp (disch:=omega) only [readTwo,ReadTwo,Real,Val.append_real,Graph.entry_real,bel,Mem,
    update_self,update_of_ne]

def each (i : ℕ) (p : Formula) := Formula.all i (.imp (bel i 4) p)
def someIn (i : ℕ) (p : Formula) := bounded i 4 p

theorem each_real {i : ℕ} {p : Formula} (h : 4 ≠ i) : (each i p).Real V D σ ζ ↔
    ∀ x : Inside V (σ 4), p.Real V D (update σ i x.val) ζ := by
  rw [each,real_all]
  simp only [real_imp,bel,Real,update_self,update_of_ne h]
  exact ⟨fun q x => q _ x.property,fun q x m => q ⟨x,m⟩⟩

theorem someIn_real {i : ℕ} {p : Formula} (h : 4 ≠ i) : (someIn i p).Real V D σ ζ ↔
    ∃ x : Inside V (σ 4), p.Real V D (update σ i x.val) ζ := by
  simp only [someIn,bounded,bel,Real,update_self,update_of_ne h]
  exact ⟨fun ⟨x,m,q⟩ => ⟨⟨x,m⟩,q⟩,fun ⟨x,q⟩ => ⟨x.val,x.property,q⟩⟩

def inductionAx : Formula := each 10 (.imp
  (each 9 (.imp (each 11 (.imp (bel 11 9) (readTwo 11 10))) (readTwo 9 10)))
  (each 9 (readTwo 9 10)))

def sepAx : Formula := each 10 (someIn 12
  (each 9 (iffF (bel 9 12) (.and (bel 9 11) (readTwo 9 10)))))

def collectAx : Formula := .imp
  (each 9 (.imp (bel 9 11) (someIn 10 (readTwo 9 10))))
  (someIn 12 (each 9 (.imp (bel 9 11) (someIn 10 (.and (bel 10 12) (readTwo 9 10))))))

def schemeAx : Formula := .all 7 (.all 8 (.imp arguments (.and inductionAx
  (.imp small (each 11 (.and sepAx collectAx))))))

theorem scheme_real : schemeAx.Real V D σ ζ ↔ Schemes V (σ 4) (σ 5) (σ 6) := by
  simp (disch:=decide) only [schemeAx,inductionAx,sepAx,collectAx,Schemes,Schema.Inducts,
    Separated,Collected,real_all,real_imp,real_iffF,Real,arguments_real,small_real,
    each_real,someIn_real,readTwo_real,bel,Mem,inner,update_self,update_of_ne]
  rfl

def safe : Formula := .and (transSet 4) (.and
  (.all 7 (.imp (bel 7 4) (bounded 8 4 (.and
    (.all 9 (.imp (bel 9 7) (.all 10 (.imp (bel 10 9) (bel 10 8)))))
    (.all 10 (.imp (bel 10 8) (bounded 9 7 (bel 10 9))))))))
  (.all 7 (.imp (bel 7 4) (.all 8 (.imp (bel 8 4) (bounded 9 4 (Graph.double 9 7 8)))))))

theorem safe_real : safe.Real V D σ ζ ↔ SafeHull V (σ 4) := by
  simp (disch:=decide) only [safe,SafeHull,SumOf,KDouble,Head.trans_real,real_all,real_imp,
    Real,bounded,Graph.double_real,bel,Mem,update_self,update_of_ne]

def checked : Formula := .and safe (.ex 5 (.ex 6 (.and Truth.row schemeAx)))

theorem checked_real : checked.Real V D σ ζ ↔ CheckedKP V (σ 4) := by
  simp (disch:=decide) only [checked,CheckedKP,Real,safe_real,Truth.row_real,scheme_real,
    update_self,update_of_ne]

/-- `0` 先存 ω₁，转存 `7` 后用 `0,1,2` 核验层历史。 -/
def above : Formula := .ex 0 (.ex 3 (.and Schema.natural (.and Schema.initial
  (.ex 7 (.and (.eq 7 0) (.ex 0 (.ex 1 (.ex 2 (.and (bel 7 0)
    (.and (Levels.history Truth.checks) (.ex 4 (.and (.eq 4 2) checked))))))))))))

theorem above_real : above.Real V D σ ζ ↔
    ∃ ω₁ w, Head.Omega V w ∧ LeastUncountable V ω₁ w ∧ ∃ μ g c,
      Mem V ω₁ μ ∧ Levels.History.Runs V μ g c ∧ CheckedKP V c := by
  simp (disch:=decide) only [above,Real,Schema.natural_real,Schema.initial_real,
    Levels.history_real (Truth.checked V),checked_real,bel,Mem,update_self,update_of_ne,
    exists_eq_left]

theorem above_first : above.firstOrder := by
  have k := Schema.k_first (p:=Schema.uncountable) (.inr rfl)
  have p (i j a b) := (Parse.node_matrix i j a b).first
  have l (i j) := (Thin.Pure.length_matrix i j).first
  have z (i j) := (Thin.Pure.succ_matrix i j).first
  have w (i j) := (Parse.well_matrix i j).first
  have a (i j k) := (Val.append_matrix i j k).first
  simp only [above,firstOrder,k.1,k.2,bel,Levels.history_first,checked,safe,transSet,
    Formula.imp,Formula.all,bounded,Graph.double_first,Truth.row_matrix.first,schemeAx,
    arguments,small,branch,each,someIn,inductionAx,collectAx,sepAx,readTwo,iffF,alt,
    p,l,z,w,a,Graph.entry_first,Graph.pair_first,and_self]

def D₁Pure : Set Formula := insert above Schema.K
def D₁Named : Set Formula := insert above Schema.KNamed

theorem pure_first {p} (h : p ∈ D₁Pure) : p.firstOrder :=
  Or.elim h (fun e => e.symm ▸ above_first) Schema.k_first

theorem named_first {p} (h : p ∈ D₁Named) : p.firstOrder :=
  Or.elim h (fun e => e.symm ▸ above_first) Schema.named_first

variable [Nonempty U]

theorem pure_models : Schema.Models V D₁Pure ↔ D₁ V := by
  constructor
  · intro h
    obtain ⟨M,_⟩ := (Schema.k_models (V:=V)).mp fun _ k => h _ (.inr k)
    obtain ⟨ω₁,w,n,q,μ,g,c,u,l,t⟩ := above_real.mp (h _ (.inl rfl)
      (fun _ => Classical.arbitrary U) (fun _ _ => False) (fun _ => trivial))
    exact ⟨M,w,ω₁,μ,c,n,(M.w1_iff n ω₁).mp q,u,⟨g,l⟩,t⟩
  rintro ⟨M,w,ω₁,μ,c,n,q,u,⟨g,l⟩,t⟩ p (rfl|k)
  · exact fun _ _ _ => above_real.mpr ⟨ω₁,w,n,(M.w1_iff n ω₁).mpr q,μ,g,c,u,l,t⟩
  exact Schema.k_models.mpr ⟨M,w,ω₁,n,q⟩ _ k

theorem named_models : Schema.Models V D₁Named ↔ D₁ V ∧ Schema.Models V Schema.KNamed := by
  constructor
  · intro h
    have k : Schema.Models V Schema.KNamed := fun _ m => h _ (.inr m)
    exact ⟨pure_models.mp fun p m => Or.elim m (fun e => h p (.inl e))
      (Schema.forget_K k p),k⟩
  rintro ⟨h,k⟩ p (rfl|m)
  · exact pure_models.mpr h _ (.inl rfl)
  exact k _ m

end
end R5AdmissibleModel.Syntax
