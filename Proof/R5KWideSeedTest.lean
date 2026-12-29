import R5KWideSeedRun

/-! 一个严格递增的自然数函数同时控制所有真源。 -/
set_option autoImplicit false
noncomputable section
namespace R5KWideSeed
open BTBMS Ordinal OmegaY.PTO.Gap Thin R5KFullRoute
open R5TRExtraComplete (globalWO)
open R5KFairOrdinary (ρ B)

/-- 同一张表覆盖所有码不超过 n 的输入。 -/
theorem uniform {A : Type} {tag : A → ℕ} (inj : Function.Injective tag) (cost : A → ℕ) :
    ∃ h : ℕ → ℕ, StrictMono h ∧ ∀ x n, tag x ≤ n → cost x ≤ h n := by
  have finite (n : ℕ) : {x | tag x ≤ n}.Finite :=
    Set.Finite.of_injOn (f := tag) (fun _ t => t) inj.injOn (Set.finite_Iic n)
  choose b high using fun n => ((finite n).image cost).bddAbove
  let h (n : ℕ) := (Finset.range (n+1)).sup b + n
  refine ⟨h,?_ ,fun x n l => ?_⟩
  · intro i j l
    exact Nat.add_lt_add_of_le_of_lt (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ l.le))) l
  exact (high n ⟨x,l,rfl⟩).trans ((Finset.le_sup (f := b) (Finset.mem_range.mpr
    (Nat.lt_succ_self n))).trans (Nat.le_add_right ..))

abbrev Sources := {Q : Declared.Order // SourceTree Q}
abbrev Entry := Σ t : Sources, Row t.val

def number (Q : Declared.Order) (x : Row Q) := Encodable.encode (Q.dom,Q.rel,x.val)

def tag (a : Entry) := number a.1.val a.2

theorem tag_inj : Function.Injective tag := by
  rintro ⟨⟨⟨d,r,_,_,_⟩,_⟩,⟨x,_⟩⟩ ⟨⟨⟨e,s,_,_,_⟩,_⟩,⟨y,_⟩⟩ h
  have eq : (d,r,x) = (e,s,y) := Encodable.encode_injective h
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  rfl

def Demand (p : List ℕ) : Prop := ∃ Q, SourceTree Q ∧ ∃ x, Asks (Prior Q) (number Q) x p

def Survives (E : Forest) (h : ℕ → ℕ) := ∀ p, Demand p → (play E (p.map h)).isSome

theorem once (z : BTBMS.Std) : (∃ h, StrictMono h ∧ Survives z.val h) ↔ κ ≤ ρ z := by
  letI := globalWO
  constructor
  · rintro ⟨h,_,b⟩
    apply Bare.pto_le
    intro Q a
    letI := Q.wo
    have ok : Pass z.val (Prior Q) (number Q) h := fun x p d =>
      Option.isSome_iff_exists.mp (b p ⟨Q,source a,x,d⟩)
    obtain ⟨f,_⟩ := ok.embedding (z := z)
    exact f.ordinal_type_le.trans_eq (type_subrel BTBMS.Std.lt z)
  intro l
  have embeds (t : Sources) : Nonempty (Prior t.val ↪r prior z) := by
    letI := t.val.wo
    exact type_le_iff'.mp ((Bare.otp_le t.property.1).trans
      (l.trans_eq (type_subrel BTBMS.Std.lt z).symm))
  let f (t : Sources) := (embeds t).some
  obtain ⟨h,g,k⟩ := uniform tag_inj (fun a => Scan.mu (f a.1 a.2).val.val + 1)
  refine ⟨h,g,?_⟩
  rintro p ⟨Q,t,x,d⟩
  let u : Sources := ⟨Q,t⟩
  apply Option.isSome_iff_exists.mpr
  exact enough (r := Prior Q) (code := number Q) (h := h) (f u)
    (fun _ _ a => (f u).map_rel_iff.mpr a) (fun y => k ⟨u,y⟩) x p d

theorem fixed : κ < B ↔ ∃ m : ℕ, 5 ≤ m ∧ ∃ h, StrictMono h ∧ Survives (seed m) h := by
  letI := globalWO
  constructor
  · intro l
    obtain ⟨x,e⟩ := typein_surj BTBMS.Std.lt l
    obtain ⟨n,b⟩ := R5AdmissibleDomain.cofinal x
    refine ⟨n+5,by omega,(once ⟨_,.seed (n+5)⟩).mpr (e.ge.trans ?_)⟩
    exact ((typein_lt_typein BTBMS.Std.lt).mpr (b.trans
      (R5AdmissibleDomain.seed_strict (by omega : n < n+5)))).le
  rintro ⟨m,_,b⟩
  exact ((once ⟨_,.seed m⟩).mp b).trans_lt (typein_lt_type _ _)

#print axioms once
#print axioms fixed
end R5KWideSeed
