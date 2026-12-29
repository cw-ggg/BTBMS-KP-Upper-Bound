import R5KSeedSource
import R5KOmegaOneWO

/-! 证明标签的有限截断。真假只在外部判定，合并时保留各域程序的内部检验。 -/
set_option autoImplicit false
noncomputable section
namespace R5KUniformSource
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OmegaY.PTO.Gap
open R5KSeedSource R5KFullRoute Ordinal
open scoped Classical

def Legit (P : ℕ → Prop) := ∀ a, P a → ∃ T : Presentation,
  indexOf T.index = a.unpair.2 ∧ provable (Declared.ofFull T)

def Covers (P : ℕ → Prop) := ∀ T : Presentation, NoSearch T.index →
  provable (Declared.ofFull T) → ∃ (B : Presentation) (t : ℕ), B.lt = T.lt ∧ P (tag t B.index)

abbrev key (i : ℕ) := i.unpair.1
abbrev Live (P : ℕ → Prop) (i : ℕ) := P (key i)
abbrev Line (P : ℕ → Prop) := {i // Live P i}
abbrev Before (P : ℕ → Prop) (x y : Line P) := standard lex x.val y.val

structure Stage (P : ℕ → Prop) (n : ℕ) where
  Q : Declared.Order
  proof : SourceTree Q
  code : Q.rel = lex
  exact_rows : ∀ i, inside Q i ↔ Live P i ∧ key i < n

variable {P : ℕ → Prop} {n : ℕ}

theorem emptyStage (P : ℕ → Prop) : Nonempty (Stage P 0) := by
  obtain ⟨s⟩ := Piece.start (show 0 < κ from zero_le.trans_lt R5KStrictFinal.strict)
  letI := s.order.wo
  refine ⟨s.order,s.tree,s.same,fun i => iff_of_false (fun h => ?_) (fun h => Nat.not_lt_zero _ h.2)⟩
  exact ((typein_lt_type (Prior s.order) ⟨i,h⟩).trans_eq s.size).not_ge zero_le

theorem Stage.next (u : Stage P n) (h : Legit P) : Nonempty (Stage P (n+1)) := by
  by_cases e : P n
  · obtain ⟨T,g,p⟩ := h _ e
    have eq : tag n.unpair.1 T.index = n := by rw [tag,g,Nat.pair_unpair]
    let B := sorted T n.unpair.1
    have same (i) : inside B i ↔ key i = n := (std_domain T n.unpair.1 i).trans (by rw [eq])
    have split : Split u.Q B n := ⟨u.code,rfl,fun i v => ((u.exact_rows i).mp v).2,
      fun i v => ((same i).mp v).ge⟩
    obtain ⟨Z,r,t,_,d⟩ := split.combine u.proof.1 (sorted_proof _ _ p)
    refine ⟨Z,t,r,fun i => ?_⟩
    rw [d,u.exact_rows,same,Nat.lt_succ_iff_lt_or_eq]
    exact ⟨fun v => v.elim (fun z => ⟨z.1,.inl z.2⟩) (fun z => ⟨(show P (key i) from z.symm ▸ e),.inr z⟩),
      fun z => z.2.imp_left fun l => ⟨z.1,l⟩⟩
  refine ⟨u.Q,u.proof,u.code,fun i => ?_⟩
  rw [u.exact_rows,Nat.lt_succ_iff_lt_or_eq]
  exact and_congr_right fun l => (or_iff_left (show key i ≠ n from fun a => e (a ▸ l))).symm

def stage (h : Legit P) (n : ℕ) : Stage P n :=
  Nat.rec (Classical.choice (emptyStage P)) (fun _ u => Classical.choice (u.next h)) n

namespace Stage
variable (u : Stage P n)

def embed : InitialSeg (Prior u.Q) (Before P) where
  toFun x := ⟨x.val,((u.exact_rows _).mp x.property).1⟩
  inj' := fun _ _ t => Subtype.ext (congrArg (fun i : Line P => i.val) t)
  map_rel_iff' := by
    intro x y
    change standard lex x.val y.val ↔ standard u.Q.rel x.val y.val
    rw [u.code]
  mem_range_of_rel' := by
    intro x y l
    have k : key y.val < n := (asc RawModel.standardModel _ _ l).trans_lt
      ((u.exact_rows _).mp x.property).2
    exact ⟨⟨y.val,(u.exact_rows _).mpr ⟨y.property,k⟩⟩,rfl⟩

def back (x : Line P) (l : key x.val < n) : Row u.Q :=
  ⟨x.val,(u.exact_rows _).mpr ⟨x.property,l⟩⟩

theorem accessible (x : Row u.Q) : Acc (Before P) (u.embed x) := by
  induction x using u.Q.wo.wf.induction with
  | h i ih =>
    refine .intro _ fun y m => ?_
    obtain ⟨j,rfl⟩ := u.embed.mem_range_of_rel m
    exact ih j (u.embed.map_rel_iff.mp m)
end Stage

theorem wellOrder (h : Legit P) : IsWellOrder (Line P) (Before P) := by
  refine { wf := ⟨fun x => ?_⟩, trichotomous := ?_ }
  · exact (stage h (key x.val + 1)).accessible ((stage h _).back x (Nat.lt_succ_self _))
  · intro x y a b
    let u := stage h (key x.val + key y.val + 1)
    let i := u.back x (by omega)
    let j := u.back y (by omega)
    exact congrArg u.embed (u.Q.wo.trichotomous i j (fun l => a (u.embed.map_rel_iff.mpr l))
      (fun l => b (u.embed.map_rel_iff.mpr l)))
abbrev position (h : Legit P) := @typein _ (Before P) (wellOrder h)

theorem prefixAt (h : Legit P) (x : Line P) : ∃ Q, SourceTree Q ∧ Q.rel = lex ∧
    Q.otp = position h x ∧ ∀ i, inside Q i ↔ Live P i ∧ standard lex i x.val := by
  letI := wellOrder h
  let u := stage h (key x.val + 1)
  letI := u.Q.wo
  let j := u.back x (Nat.lt_succ_self _)
  obtain ⟨Q,r,p,e,d⟩ := R5KFairBoundary.cut u.proof.1 j
  refine ⟨Q,source p,r.trans u.code,e.trans (typein_apply u.embed j).symm,fun i => ?_⟩
  rw [show inside Q i ↔ inside u.Q i ∧ standard u.Q.rel i x.val from d i,u.exact_rows,u.code]
  exact ⟨fun v => ⟨v.1.1,v.2⟩,fun v => ⟨⟨v.1,Nat.lt_succ_of_le (asc RawModel.standardModel _ _ v.2)⟩,v.2⟩⟩
end R5KUniformSource
