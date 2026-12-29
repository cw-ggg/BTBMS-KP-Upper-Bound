import R5NewSmallData
import R5NewAtoms
import R5NewGrammar

/-! 个体图为静态参数，动态赋值以标签 3 表示未写入。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Low.Small
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5TranslateVerified (Eqn Rel Con)
open R5NewAtoms
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {X : Type} {τ : Input D X} {f g i z : X → Obj D}

abbrev Params (D : Basis M) := (((Obj D × Obj D) × Obj D) × Obj D) × Obj D
abbrev Args (D : Basis M) := Truth.Inputs D (Params D)
abbrev source (D : Basis M) := extra (extra (extra (extra (OneArg D))))
abbrev argsInput (D : Basis M) := extra (extra (extra (source D)))

def blank (D : Basis M) [OrderedBasis D] := tagged R 3 (label R D 0)

def splitEntry (z i : Obj D) (Q : Obj D → Obj D → Prop) :=
  ∃ w, before w z ∧ At z i w ∧ ∃ k, before k w ∧ ∃ u, before u w ∧ w = pair k u ∧ Q k u

omit [LinearOrder M.N] [Zero M.N] in
theorem split_plain {Q : X → Obj D → Obj D → Prop} (a : Mark W τ z) (b : Mark W τ i)
    (q : Atomic W τ Q) : Plain W τ (fun x => splitEntry (z x) (i x) (Q x)) := by
  refine Plain.existsPart true a ?_
  intro Y υ π m w h
  refine (Plain.entry (m.pull a) (m.pull b) h).and (Plain.existsPart true h ?_)
  intro Z κ σ n k l
  refine Plain.existsPart true (n.pull h) ?_
  intro L ξ ρ t u d
  exact (Plain.pair ((n.trans t).pull h) (t.pull l) d).and (q ((m.trans n).trans t) (t.pull l) d)

omit [LinearOrder M.N] [Zero M.N] in
theorem split_iff (z i : Obj D) (Q : Obj D → Obj D → Prop) :
    splitEntry z i Q ↔ ∃ k u, At z i (pair k u) ∧ Q k u := by
  constructor
  · rintro ⟨_,_,a,k,_,u,_,rfl,q⟩
    exact ⟨_,_,a,q⟩
  rintro ⟨k,u,h,q⟩
  exact ⟨_,h.bounds.2,h,_,(before_pair k u).1,_,(before_pair k u).2,rfl,q⟩

def fetch (p : Args D) (z i : Obj D) (Q : Obj D → Obj D → Prop) :=
  splitEntry z i (fun k u => k ≠ label R D 3 ∧ Q k u) ∨
    (At z i (blank R D) ∧ ((i = p.1.1.1.1.2 ∧ Q p.1.1.1.2 p.2) ∨
      (i ≠ p.1.1.1.1.2 ∧ ((i = p.1.1.1.1.1.2 ∧ Q (label R D 1) p.1.2) ∨
      (i ≠ p.1.1.1.1.1.2 ∧ ((i = p.1.1.1.1.1.1.2 ∧ Q (label R D 2) p.1.1.2) ∨
      (i ≠ p.1.1.1.1.1.1.2 ∧ splitEntry p.1.1.1.1.1.1.1 i Q)))))))

include A in
theorem blank_has : W.has (blank R D) := Scope.pair (label_has R A 3) (label_has R A 0)

include A in
theorem fetch_plain {p : X → Args D} {Q : X → Obj D → Obj D → Prop}
    (m : Subst W τ (argsInput D) p) (a : Mark W τ z) (b : Mark W τ i)
    (q : Atomic W τ Q) : Plain W τ (fun x => fetch R (p x) (z x) (i x) (Q x)) := by
  have k (n) := Mark.const (τ:=τ) (label_has R A n)
  have h := m.pull (Mark.snd W (OneArg D)).fst.fst.fst.fst.fst.fst
  have j := m.pull (Mark.snd W (extra (OneArg D))).fst.fst.fst.fst.fst
  have x := m.pull (Mark.snd W (extra (extra (OneArg D)))).fst.fst.fst.fst
  have t := m.pull (Mark.snd W (extra (extra (extra (OneArg D))))).fst.fst.fst
  have u := m.pull (Mark.snd W (source D)).fst.fst
  have v := m.pull (Mark.snd W (extra (source D))).fst
  have w := m.pull (Mark.snd W (extra (extra (source D))))
  have l := m.pull (Mark.id W).fst.fst.fst.fst.fst.fst.fst
  have e := Plain.eq b x
  have r := Plain.eq b j
  have d := Plain.eq b h
  have o := Subst.refl W τ
  refine (split_plain a b ?_).or ((Plain.entry a b (Mark.const (blank_has R A))).and
    ((e.and (q o t w)).or (e.neg.and ((r.and (q o (k 1) v)).or (r.neg.and
      ((d.and (q o (k 2) u)).or (d.neg.and (split_plain l b q))))))))
  intro Y υ π s k' v' y j'
  exact (Plain.eq y (s.pull (k 3))).neg.and (q s y j')

def look (p : Args D) (z i v : Obj D) := fetch R p z i (fun k u => v = pair k u)

include A in
theorem look_plain {p : Args D} (m : Active W (argsInput D) p) : LocalRow W (look R p) := by
  intro X τ z i v a b c
  exact fetch_plain R A (Subst.constant m τ) a b (fun _ _ _ n _ _ y w => Plain.pair (n.pull c) y w)

open Classical in
def override (p : Args D) (i v : Obj D) :=
  if i = p.1.1.1.1.2 then v = pair p.1.1.1.2 p.2 else
  if i = p.1.1.1.1.1.2 then v = tagged R 1 p.1.2 else
  if i = p.1.1.1.1.1.1.2 then v = tagged R 2 p.1.1.2 else At p.1.1.1.1.1.1.1 i v

theorem fetch_eq (p : Args D) (z i : Obj D) (P : Obj D → Obj D → Prop) :
    fetch R p z i P ↔ ∃ k u, ((At z i (pair k u) ∧ k ≠ label R D 3) ∨
      (At z i (blank R D) ∧ override R p i (pair k u))) ∧ P k u := by
  have pa : ∀ a b c d : Obj D, pair a b = pair c d ↔ a = c ∧ b = d :=
    fun _ _ _ _ => ⟨pair_injective,by rintro ⟨rfl,rfl⟩;rfl⟩
  simp only [fetch,split_iff,override,tagged]
  by_cases x : i = p.1.1.1.1.2
  · simp [x,pa,or_and_right,exists_or,and_assoc]
  simp only [x, if_false,ne_eq, not_false_eq_true, false_and, false_or, true_and]
  by_cases j : i = p.1.1.1.1.1.2
  · simp [j,pa,or_and_right,exists_or,and_assoc]
  simp only [j, if_false, not_false_eq_true, false_and, false_or, true_and]
  by_cases h : i = p.1.1.1.1.1.1.2 <;> simp [h,pa,or_and_right,exists_or,and_assoc]

theorem look_iff (p : Args D) (z i k u : Obj D) : look R p z i (pair k u) ↔
    (At z i (pair k u) ∧ k ≠ label R D 3) ∨ (At z i (blank R D) ∧ override R p i (pair k u)) := by
  rw [look,fetch_eq]
  constructor
  · rintro ⟨a,b,h,e⟩
    obtain ⟨rfl,rfl⟩ := pair_injective e
    exact h
  exact fun h => ⟨_,_,h,rfl⟩

theorem fetch_iff (p : Args D) (z i : Obj D) (Q : Obj D → Obj D → Prop) :
    fetch R p z i Q ↔ ∃ k u, look R p z i (pair k u) ∧ Q k u := by
  simp only [look_iff,fetch_eq]

end R5NewClock.Proof.Low.Small
