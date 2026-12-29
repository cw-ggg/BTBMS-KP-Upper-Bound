import R5BhoPtoExact

/-! 任意一族附加的程序归纳公理。上下界用同一套扩张，
不要求整族有效可枚举。 -/
set_option autoImplicit false
namespace R5BhoPto
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second OmegaY.PTO Ordinal
variable (S : Set Presentation)

def extended := insert allBands (unionTheory ∪ {p | ∃ A ∈ S, p = wo A.index})

def sources := insert R5KZero.whole S

theorem smaller {b : Ordinal.{0}} (h : omegaType ≤ b) {j : ℕ} (M : Separation b j) :
    ∀ p ∈ allowed, Valid M.W (Definable M.W M.P) p := by
  let L : Separation omegaType j := { M with
    small := fun i r => M.small i (by
      obtain ⟨f,s,l⟩ := r
      exact ⟨f,s,fun x => (l x).trans_le h⟩) }
  exact upper_model L

theorem finite_bound {t : Set Formula} (fin : t.Finite) (sub : t ⊆ extended S) :
    ∃ A ∈ sources S, omegaType ≤ A.otp ∧
      ∀ p ∈ t, p ∈ allowed ∨ ∃ B : Presentation, B.otp ≤ A.otp ∧ p = wo B.index := by
  induction t,fin using Set.Finite.induction_on with
  | empty => exact ⟨_,Set.mem_insert _ _,R5KZero.exact_type.ge,by simp⟩
  | @insert p t _ _ ih =>
    obtain ⟨A,a,h,c⟩ := ih ((Set.subset_insert _ _).trans sub)
    have d : p ∈ allowed ∨ ∃ B ∈ S, p = wo B.index := by
      rcases sub (Set.mem_insert _ _) with e|e|e
      · exact .inl (.inr (.inl e))
      · exact .inl (.inr (.inr (.inl e)))
      exact .inr e
    by_cases good : p ∈ allowed ∨ ∃ B : Presentation, B.otp ≤ A.otp ∧ p = wo B.index
    · exact ⟨A,a,h,by rintro q (rfl|t'); exact good;exact c q t'⟩
    obtain ⟨B,b,e⟩ := d.resolve_left (fun u => good (.inl u))
    have l : A.otp ≤ B.otp := le_of_not_ge (fun g => good (.inr ⟨B,g,e⟩))
    refine ⟨B,Set.mem_insert_of_mem _ b,h.trans l,?_⟩
    rintro q (rfl|t')
    · exact .inr ⟨B,le_rfl,e⟩
    rcases c q t' with u|⟨C,r,g⟩
    · exact .inl u
    exact .inr ⟨C,r.trans l,g⟩

theorem per_proof {T : Presentation} (p : Proven aca₀ (extended S) T) :
    ∃ A ∈ sources S, T.otp ≤ epsilonAbove A.otp := by
  obtain ⟨t,fin,sub,d⟩ := Derives.support p
  obtain ⟨A,a,l,w⟩ := finite_bound S fin sub
  refine ⟨A,a,obstruction pa_correct (omega_otp A) T d ?_⟩
  intro M q u
  rcases w q u with g|⟨B,h,rfl⟩
  · exact smaller l M q g
  exact induction_valid (M.small _ (presented_ranked B h))

theorem per_source {A : Presentation} (a : A ∈ sources S) :
    epsilonAbove A.otp ≤ woPTO strongBase (extended S) := by
  have p : Proven arithmeticTruth (extended S) A := by
    rcases a with e|e
    · rw [e];exact bottom (.inr (Set.mem_insert _ _))
    exact Derives.hyp (.inr (.inr ⟨A,e,rfl⟩))
  have b : BddAbove (spectrum strongBase (extended S)) := by
    apply (Ordinal.bddAbove_of_small (s:=Set.range Presentation.otp)).mono
    rintro x ⟨T,_,rfl⟩
    exact ⟨T,rfl⟩
  apply nfp_le
  intro n
  obtain ⟨T,_,q,l⟩ := cofinal A p n
  exact l.trans (le_csSup b ⟨T,q,rfl⟩)

theorem family : woPTO aca₀ (extended S) = (⨆ A : sources S, epsilonAbove A.val.otp) ∧
    woPTO strongBase (extended S) = (⨆ A : sources S, epsilonAbove A.val.otp) := by
  letI : Nonempty (sources S) := ⟨⟨R5KZero.whole,Set.mem_insert _ _⟩⟩
  have high : woPTO aca₀ (extended S) ≤ (⨆ A : sources S, epsilonAbove A.val.otp) := by
    apply csSup_le'
    rintro _ ⟨T,p,rfl⟩
    obtain ⟨A,a,l⟩ := per_proof S p
    exact l.trans (Ordinal.le_iSup (fun A : sources S => epsilonAbove A.val.otp) ⟨A,a⟩)
  have low : (⨆ A : sources S, epsilonAbove A.val.otp) ≤ woPTO strongBase (extended S) :=
    ciSup_le fun A => per_source S A.property
  have bd : BddAbove (spectrum aca₀ (extended S)) := by
    apply (Ordinal.bddAbove_of_small (s:=Set.range Presentation.otp)).mono
    rintro x ⟨T,_,rfl⟩
    exact ⟨T,rfl⟩
  have mid : woPTO strongBase (extended S) ≤ woPTO aca₀ (extended S) := by
    apply csSup_le'
    rintro _ ⟨T,p,rfl⟩
    exact le_csSup bd ⟨T,strong_sub p,rfl⟩
  exact ⟨le_antisymm high (low.trans mid),le_antisymm (mid.trans high) low⟩
end R5BhoPto
