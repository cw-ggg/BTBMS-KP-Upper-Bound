import R5UpperEnumerationSentence
import R5AdmissibleRoot

/-! 在原程序命名约定下，从枚举图理论推出 D₁，并接上普通整域严格界。 -/
set_option autoImplicit false
namespace R5UpperEnumeration
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open BoundedDef R5AdmissibleModel R5AdmissibleRoot R5AdmissibleDomain
variable {X : Type} {V : Relation X}

/-- 图的存在性只依赖于关系 0。 -/
theorem same_graph {W : Relation X} (e : Mem V = Mem W) :
    HasEnumeration V ↔ HasEnumeration W := by
  change HasEnumeration (fun _ => Mem V) ↔ HasEnumeration (fun _ => Mem W)
  rw [e]

variable [Nonempty X]

theorem expand (h : Schema.Models V UPure) :
    ∃ W : Relation X, Mem V = Mem W ∧ Schema.Models W UNamed := by
  obtain ⟨k,g⟩ := pure_models.mp h
  obtain ⟨W,e,m⟩ := Schema.name_K k
  exact ⟨W,e,named_models.mpr ⟨m,(same_graph e).mp g⟩⟩

theorem forget (h : Schema.Models V UNamed) : Schema.Models V UPure := by
  obtain ⟨k,g⟩ := named_models.mp h
  exact pure_models.mpr ⟨Schema.forget_K k,g⟩

theorem conservative {p : Formula} (m : Matrix false p) :
    Derives (Readback.thin ∅) UNamed p ↔ Derives (Readback.thin ∅) UPure p := by
  rw [Schema.proof (fun _ e => named_first e) m.first,
    Schema.proof (fun _ e => pure_first e) m.first]
  constructor
  · intro h Y _ W a σ ζ l
    obtain ⟨T,e,b⟩ := expand a
    exact (pure_same e m σ ζ ζ _ _).mpr (h T b σ ζ l)
  intro h Y _ W a
  exact h W (forget a)

theorem entails_pure (h : Schema.Models V UPure) : Schema.Models V Syntax.D₁Pure := by
  obtain ⟨k,g⟩ := pure_models.mp h
  exact Syntax.pure_models.mpr (g.to_D₁ (Schema.k_models.mp k).1)

theorem entails (h : Schema.Models V UNamed) : Schema.Models V Syntax.D₁Named :=
  Syntax.named_models.mpr ⟨Syntax.pure_models.mp (entails_pure (forget h)),(named_models.mp h).1⟩

theorem proves_above : Derives (Readback.thin ∅) UPure Syntax.above :=
  (Schema.proof (fun _ e => pure_first e) Syntax.above_first).mpr fun _ h =>
    entails_pure h _ (.inl rfl)

theorem transfer {Q : Declared.Order} (p : Bare.proves Syntax.D₁Named Q) :
    Bare.proves UNamed Q :=
  (Bare.proof_iff (fun _ e => named_first e) Q).mpr fun W h =>
    (Bare.proof_iff (fun _ e => Syntax.named_first e) Q).mp p W (entails h)

theorem monotone : Bare.pto Syntax.D₁Named ≤ Bare.pto UNamed :=
  Bare.pto_le fun _ h => Bare.otp_le (transfer h)

/-- 同一实现的三个前段输入保留在类型里。末段不再需要理论变量或模型蕴涵假设。 -/
theorem upper {c : Checker} (k : Implementation c) (pr : Proofs c S) (u : Internal k)
    (p : PerSeed) : B p.globalWO < Bare.pto UNamed :=
  R5AdmissibleRoot.upper k pr u p (fun _ e => named_first e) (fun _ h => entails h)

end R5UpperEnumeration
