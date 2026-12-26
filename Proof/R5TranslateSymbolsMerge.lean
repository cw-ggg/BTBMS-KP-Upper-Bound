import R5TranslateEnd

/-! 任意语法规则都可以只在给定的十个位置上覆写。目录外保留原查询等价。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateSymbols
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateEnd R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open R5AdmissibleModel
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} {base : Obj V}
    (C : Catalogue L base) (u : ℕ → N L) (D : AtomRule (inL V))

def Named (m : ℕ) (a : Obj V) := ∃k, k ≤ m ∧ a=(u k).val

theorem named_def {X : Type} {Γ : Set (X → Obj V)} {a : X → Obj V} (h : Term Γ a) (m : ℕ) :
    Def (inL V) Γ (fun z => Named u m (a z)) := by
  induction m with
  | zero => simpa only [Named,Nat.le_zero,exists_eq_left] using Def.eq h (.const (u 0).val)
  | succ m ih =>
    apply (ih.or (Def.eq h (.const (u (m+1)).val))).congr
    intro z
    constructor
    · rintro (⟨k,l,b⟩|b)
      · exact ⟨k,Nat.le_succ_of_le l,b⟩
      exact ⟨_,le_rfl,b⟩
    rintro ⟨k,l,b⟩
    rcases Nat.eq_or_lt_of_le l with rfl|t
    · exact .inr b
    exact .inl ⟨k,Nat.le_of_lt_succ t,b⟩

def merge : AtomRule (inL V) where
  read n a i j f := (C.rule u).read n a i j f ∨ (¬Named u 9 a ∧ D.read n a i j f)
  test n a i j f := ((C.rule u).test n a i j f).or ((named_def u a 9).neg.and (D.test n a i j f))

variable {C u D} {a n i j f : Obj V}

theorem on_named (m : Named u 9 a) :
    (merge C u D).read n a i j f ↔ (C.rule u).read n a i j f :=
  ⟨fun t => t.resolve_right fun k => k.1 m,Or.inl⟩

theorem elsewhere (m : ¬Named u 9 a) : (merge C u D).read n a i j f ↔ D.read n a i j f := by
  constructor
  · rintro (⟨k,l,b,_⟩|b)
    · exact (m ⟨k,l,b⟩).elim
    exact b.2
  exact fun b => .inr ⟨m,b⟩

theorem merge_single (one : Single (C.rule u)) (other : Single D) : Single (merge C u D) := by
  intro n a i j f g h p
  by_cases m : Named u 9 a
  · exact one ((on_named m).mp h) ((on_named m).mp p)
  exact other ((elsewhere m).mp h) ((elsewhere m).mp p)

theorem chosen (s : Supply (C.rule u) C.atom base u) : Supply (merge C u D) C.atom base u := by
  intro k n i j a b p q
  obtain ⟨f,w,r,t⟩ := s k n i j a b p q
  exact ⟨f,w,.inl r,t⟩

theorem merge_total (s : Supply (C.rule u) C.atom base u) (r : Supplies D base L) :
    Supplies (merge C u D) base L := by
  intro n v b a m i j p q
  by_cases e : Named u 9 a
  · obtain ⟨k,_,rfl⟩ := e
    obtain ⟨f,w,o,_⟩ := s k n i j v b p q
    exact ⟨f,w,.inl o⟩
  obtain ⟨f,w,o⟩ := r n v b a m i j p q
  exact ⟨f,w,.inr ⟨e,o⟩⟩

/-- 只为目录外尚无语义约束的语法存在性提供一个二元等式实例。 -/
def equality (L : Layer V) : AtomRule (inL V) where
  read n _ i j f := InBuild L n (names i i j) (.eq 1 2) f
  test := by
    intro X Γ n a i j f h _ b c d
    apply inBuild_def L _ h d
    intro k
    unfold names
    split_ifs <;> assumption

theorem eq_one (L : Layer V) : Single (equality L) := by
  intro n a i j f g h t
  exact build_single L.H.innerCore h.2 t.2

theorem eq_total (L : Layer V) (b : Obj V) : Supplies (equality L) b L := by
  intro n v _ _ _ i j p q
  obtain ⟨f,t⟩ := R5UpperTruth.build L.H.innerCore (.eq 1 2) v (names i i j)
  have w := well_build L.H.innerCore t v (by intro k; unfold names; split_ifs <;> assumption)
  obtain ⟨_,l⟩ := pool L
  exact ⟨f,w,l.inside _ (l.child w).1,t⟩

end
end R5TranslateSymbols
