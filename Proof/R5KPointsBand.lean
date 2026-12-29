import R5KPointsStable
namespace R5KPoints
open GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : X → U}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z : U}
open R5KVector
variable [Nonempty U] {D : Stage V a k}

theorem two_positive (L : Constructible Truth.checks V)
    (Q : FirstUncountable V a D.C.omega) (g : U) :
    ∃ p e, Mem V D.C.omega p ∧ Mem V p e ∧ Mem V e a ∧ Positive D g p ∧ Positive D g e := by
  obtain ⟨B⟩ := stock D
  obtain ⟨c,s,_,ac,bt,_⟩ := D.C.ready a B.tuples B.forms
  obtain ⟨_,_,p,e,l,r,t⟩ := two_cuts D.C L Q s ac [B.request c g]
  exact ⟨p,e,r.start,l,t.below,r.positive s ac bt (by simp),t.positive s ac bt (by simp)⟩

theorem positive_above (L : Constructible Truth.checks V)
    (Q : FirstUncountable V a D.C.omega) (g : U) (seed : Mem V x a) :
    ∃ p, Mem V x p ∧ Mem V D.C.omega p ∧ Mem V p a ∧ Positive D g p := by
  obtain ⟨B⟩ := stock D
  obtain ⟨c,s,_,ac,bt,_⟩ := D.C.ready a B.tuples B.forms
  obtain ⟨_,p,l,r⟩ := cut_above D.C L Q s ac seed [B.request c g]
  exact ⟨p,l,r.start,r.below,r.positive s ac bt (by simp)⟩

/-- 先固定一张集合表，再在任意内部下界以上取得两个闭合点。 -/
theorem cofinal_table (D : Stage V a k) (L : Constructible Truth.checks V)
    (Q : FirstUncountable V a D.C.omega) :
    ∃ g, Rows D g ∧ ∀ x, Mem V x a → ∃ p e, Mem V x p ∧ Band D g p e := by
  obtain ⟨g,rows⟩ := solve D
  refine ⟨g,rows,?_⟩
  intro x seed
  obtain ⟨p,xp,wp,pa,left⟩ := positive_above L Q g seed
  obtain ⟨e,pe,_,ea,right⟩ := positive_above L Q g pa
  refine ⟨p,e,xp,wp,pe,ea,?_,?_,?_,?_⟩
  · intro q qk
    exact (right.agreement rows ea qk p pe).mpr (left.initial rows pa qk)
  · exact fun bl qk xl edge => ((rows _ bl _ qk _ xl).mp edge).1
  · exact fun bl qk xl => rows.weaken bl qk xl
  exact fun bl qk xl edge nw w => ((rows _ bl _ qk _ xl).mp edge).2 _ nw _ w

theorem construct (D : Stage V a k) (L : Constructible Truth.checks V)
    (Q : FirstUncountable V a D.C.omega) : ∃ g p e, Band D g p e := by
  obtain ⟨g,_,h⟩ := cofinal_table D L Q
  obtain ⟨p,e,_,b⟩ := h _ (Q.omega D.C.kp D.C.least)
  exact ⟨g,p,e,b⟩

omit [Nonempty U] in
theorem omega_eq (C : Core V) (H : HeadData V) : C.omega = H.omega :=
  C.ext _ _ fun _ => ⟨C.least.2 _ H.least.1 _, H.least.2 _ C.least.1 _⟩

theorem band (m : Schema.Models V Schema.Marked) (H : HeadData V)
    (k : Num V) (D : Stage V H.height k.val) : ∃ g p e, Band D g p e := by
  apply construct D (Schema.marked_models.mp m).2.1
  rw [omega_eq D.C H]
  exact first m H

/-- 末点也保留在截段内，同一个集合单射见证整个标签集可数。 -/
theorem countable_band (m : Schema.Models V Schema.Marked) (H : HeadData V) (k : Num V) :
    ∃ D : Stage V H.height k.val, ∃ g p e b f, Band D g p e ∧ Mem V H.omega p ∧
      Check.Succ V e b ∧ Mem V b H.height ∧ Injection V b H.omega f := by
  obtain ⟨D⟩ := R5KVector.marked m H k
  obtain ⟨g,p,e,t⟩ := band m H k D
  have Q := first m H
  obtain ⟨_,u⟩ := Q.2.2 e t.bound
  obtain ⟨b,s⟩ := D.C.kp.successor e
  obtain ⟨f,r⟩ := u.more D.C.kp H.least s
  have small := Q.below D.C.kp (KP.succ_ord (PairLex.member_ord Q.1 t.bound) s) r
  exact ⟨D,g,p,e,b,f,t,omega_eq D.C H ▸ t.start,s,small,r⟩

end
end R5KPoints
