import R5AdmissibleSemanticsRec
import KPLevels.Generate

/-! 真值查询的正反证书。参数列 p 是模型中的单个对象，可有非标准长度。
固定的载体 A 加上严格过去 G，赋值顺次追加 G、行号 i 和被查询的实数 x。 -/
namespace R5AdmissibleSemantics
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth
variable {U X : Type} {V : Relation U} {Γ : Set (X → U)}
  {f₀ f₁ f₂ f₃ f₄ f₅ f₆ : X → U} {a c d t i x p f G : U}

def env (a d t : U) (n : ℕ) := if n=4 then a else if n=5 then d else t

def RowHere (V : Relation U) (c a d t : U) := InFrame V c row (env a d t)

theorem check_RowHere (u : Term Γ f₀) (v : Term Γ f₁) (w : Term Γ f₂) (h : Term Γ f₃) :
    Def V Γ (fun z => RowHere V (f₀ z) (f₁ z) (f₂ z) (f₃ z)) := by
  apply frame_def _ u (σ:=fun j z => env (f₁ z) (f₂ z) (f₃ z) j)
  intro j
  by_cases l : j=4
  · subst j;exact v
  by_cases m : j=5
  · subst j;exact w
  simp only [env,l,m,if_false];exact h

variable [Nonempty U] (H : Core V)

theorem row_here (s : SafeHull V c) (w : Mem V H.omega c) (ha : Mem V a c)
    (hd : Mem V d c) (ht : Mem V t c) : RowHere V c a d t ↔ RowTest V a d t := by
  let σ := env (U:=Inside V c) ⟨a,ha⟩ ⟨d,hd⟩ ⟨t,ht⟩
  have e : (fun j => (σ j).val) = env a d t := by
    funext j;unfold σ env;split_ifs <;> rfl
  unfold RowHere;rw [←e]
  exact (in_frame _ row_matrix σ).trans ((row_real (σ:=σ)).trans
    ((H.asWindow s w).kp_row_absolute H (σ 4) (σ 5) (σ 6)))

def Query (V : Relation U) (push : U → U → U → Prop) (f p a d t G i x : U) :=
  Mem V p d ∧ Mem V i a ∧ Mem V x a ∧ Mem V G a ∧
    ∃u, Mem V u d ∧ push p G u ∧ ∃v, Mem V v d ∧ push u i v ∧
    ∃z, Mem V z d ∧ push v x z ∧ Graph.Entry V t f z

theorem check_Query (f p : U) (u₀ : Term Γ f₀) (u₁ : Term Γ f₁) (u₂ : Term Γ f₂)
    (u₃ : Term Γ f₃) (u₄ : Term Γ f₄) (u₅ : Term Γ f₅) (u₆ : Term Γ f₆) :
    Def V Γ (fun z => Query V (TestAppend V (f₀ z)) f p (f₁ z) (f₂ z) (f₃ z)
      (f₄ z) (f₅ z) (f₆ z)) := by unfold Query;kp_form

omit [Nonempty U] in
theorem query_here (s : SafeHull V c) (w : Mem V H.omega c) (ha : Mem V a c)
    (hd : Mem V d c) :
    Query V (TestAppend V c) f p a d t G i x ↔ Query V (Val.Append V) f p a d t G i x := by
  refine and_congr_right fun mp => and_congr_right fun mi => and_congr_right fun mx =>
    and_congr_right fun mG => exists_congr fun u => and_congr_right fun mu => ?_
  have l := s.1 _ hd
  have k := s.1 _ ha
  refine and_congr (test_append H s.1 w (l _ mp) (k _ mG) (l _ mu))
    (exists_congr fun v => and_congr_right fun mv => ?_)
  refine and_congr (test_append H s.1 w (l _ mu) (k _ mi) (l _ mv))
    (exists_congr fun z => and_congr_right fun mz => ?_)
  exact and_congr (test_append H s.1 w (l _ mv) (k _ mx) (l _ mz)) Iff.rfl

/-- 真值在唯一的内层赋值域和真值表上读取。 -/
def ReadAt (V : Relation U) (A f p G i x : U) :=
  ∃a d t, Adjoins V A G a ∧ RowTest V a d t ∧ Query V (Val.Append V) f p a d t G i x

def signed (b : Bool) (P : Prop) := if b then P else ¬P

omit [Nonempty U] in
theorem signed_def {P : X → Prop} (b : Bool) (h : Def V Γ P) :
    Def V Γ (fun z => signed b (P z)) := by cases b; exact h.neg; exact h

def Cert (V : Relation U) (b : Bool) (ω A f p G i x c : U) :=
  SafeHull V c ∧ Mem V ω c ∧ ∃a, Mem V a c ∧ Adjoins V A G a ∧
    ∃d, Mem V d c ∧ ∃t, Mem V t c ∧ RowHere V c a d t ∧
    signed b (Query V (TestAppend V c) f p a d t G i x)

theorem check_Cert (b : Bool) (ω A f p : U) (v : Term Γ f₀) (u : Term Γ f₁)
    (l : Term Γ f₂) (j : Term Γ f₃) :
    Def V Γ (fun z => Cert V b ω A f p (f₀ z) (f₁ z) (f₂ z) (f₃ z)) := by
  unfold Cert
  kp_form
  all_goals first | apply signed_def; apply check_Query <;> kp_form | apply check_RowHere <;> kp_form

include H

theorem read_iff {A : U} (ad : Adjoins V A G a) (r : RowTest V a d t) :
    ReadAt V A f p G i x ↔ Query V (Val.Append V) f p a d t G i x := by
  constructor
  · rintro ⟨a',d',t',ad',r',h⟩
    obtain rfl := H.ext a' a fun z => (ad' _).trans (ad _).symm
    obtain ⟨rfl,rfl⟩ := kp_row_unique H r' r
    exact h
  exact fun h => ⟨a,d,t,ad,r,h⟩

theorem cert_iff (b : Bool) (A f p G i x : U) :
    (∃c, Cert V b H.omega A f p G i x c) ↔ signed b (ReadAt V A f p G i x) := by
  constructor
  · rintro ⟨c,s,w,a,ha,ad,d,hd,t,ht,r,ans⟩
    rw [read_iff H ad ((row_here H s w ha hd ht).mp r), ←query_here H s w ha hd]
    exact ans
  intro ans
  obtain ⟨a,ad⟩ := H.kp.adjoin A G
  obtain ⟨d,t,r⟩ := H.satisfaction a
  obtain ⟨c,s,w,ha,hd,ht⟩ := H.ready a d t
  refine ⟨c,s,w,a,ha,ad,d,hd,t,ht,(row_here H s w ha hd ht).mpr r,?_⟩
  rw [query_here H s w ha hd,←read_iff H (A:=A) ad r]
  exact ans

theorem read_delta (A f p : U) (v : Term Γ f₀) (u : Term Γ f₁) (l : Term Γ f₂) :
    D1 V Γ (fun z => ReadAt V A f p (f₀ z) (f₁ z) (f₂ z)) := by
  have h (b : Bool) : E1 V Γ (fun z => signed b (ReadAt V A f p (f₀ z) (f₁ z) (f₂ z))) :=
    (E1.some (P:=fun z c => Cert V b H.omega A f p (f₀ z) (f₁ z) (f₂ z) c) (check_Cert b H.omega A f p (v.fst id) (u.fst id) (l.fst id) (.snd _ _))).congr
      (fun z => cert_iff H b A f p (f₀ z) (f₁ z) (f₂ z))
  exact ⟨h true,h false⟩

end R5AdmissibleSemantics
