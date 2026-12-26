import R5AdmissibleDomainWords
import R5AdmissibleDomainStandard

/-! §8, for separately proved sentences with the actual program indices.
The external well-order is derived after choosing the program. -/
set_option autoImplicit false
namespace R5AdmissibleDomain
open OneY.PairPTO.ACA OmegaY.PTO.Gap
open GapStudy GapStudy.ThreeSort.Arithmetic

/-- The weaker, recursive interface. As in `Declared.Order`, the comparison
only needs to be decidable and correct on the declared domain. -/
structure Program (m : ℕ) where
  d : ℕ
  r : ℕ
  domain_dec : ComputablePred (Descent.inside standard (some d))
  edge_dec : ComputablePred (fun z : ℕ × ℕ => Descent.restrict standard (some d) r z.1 z.2)
  dom : ∀ i, Descent.inside standard (some d) i ↔ domain m i
  rel : ∀ i j, domain m i → domain m j → (standard r i j ↔ prior i j)

namespace Program
variable {m : ℕ} (q : Program m)

def claim := Proves (some q.d) q.r

def declared (h : q.claim) : Declared.Order where
  dom := some q.d
  rel := q.r
  domain_dec := q.domain_dec
  edge_dec := q.edge_dec
  wo := sound_wo h

noncomputable def read : RelIso (earlier m)
    (fun x y : {i // Descent.inside standard (some q.d) i} => standard q.r x.val y.val) where
  toEquiv := Equiv.subtypeEquivRight (fun i => (q.dom i).symm)
  map_rel_iff' := fun {x y} => q.rel x.val y.val x.property y.property

theorem localWO (h : q.claim) : LocalWO m := by
  letI := sound_wo (d := some q.d) (r := q.r) h
  exact ((iso m).trans q.read).toRelEmbedding.isWellOrder

theorem exact_type (h : q.claim) : segmentType m (q.localWO h) = (q.declared h).otp := by
  letI := q.localWO h
  letI := sound_wo (d := some q.d) (r := q.r) h
  exact ((iso m).trans q.read).ordinalType_congr

theorem derives_same (h : q.claim) : derives S (q.declared h) := h

end Program

/-- External existence per index. There is no uniform derivation in S here. -/
def PerSeed : Prop := ∀ m, ∃ q : Program m, q.claim

theorem PerSeed.localWO (p : PerSeed) (m : ℕ) : LocalWO m := by
  obtain ⟨q,h⟩ := p m
  exact q.localWO h

theorem PerSeed.globalWO (p : PerSeed) : GlobalWO := R5AdmissibleDomain.globalWO p.localWO

theorem PerSeed.bound (p : PerSeed) : B p.globalWO ≤ sizeS := by
  rw [type_eq p.localWO]
  apply Ordinal.iSup_le
  intro m
  obtain ⟨q,h⟩ := p m
  exact (q.exact_type h).trans_le
    (Fragments.instance_le convention (q := q.declared h) (q.derives_same h))

/-- Recoding changes the program. The strict comparison is only per index. -/
theorem PerSeed.larger_primitive (p : PerSeed) (m : ℕ) :
    ∃ T : Primitive.Presented, derives S T.declared ∧ segmentType m (p.localWO m) < T.otp := by
  obtain ⟨q,h⟩ := p m
  obtain ⟨T,d,l⟩ := Recode.strict low (q.derives_same h)
  exact ⟨T,d,(q.exact_type h).trans_lt l⟩

theorem PerSeed.primitive_bound (p : PerSeed) :
    B p.globalWO ≤ Fragments.size Primitive.reading S := by
  rw [Recode.equivalent low]
  exact p.bound

namespace Tests
variable {m : ℕ} (t : Tests m)

def claim := Proves (some (indexOf t.d)) (indexOf t.r)

theorem domain_eq : Descent.inside standard (some (indexOf t.d)) = domain m := by
  funext i; rw [Descent.inside,t.domain_test.exact]

theorem well (h : t.claim) : IsWellOrder (Carrier m) (earlier m) := by
  have w := sound_wo (d := some (indexOf t.d)) (r := indexOf t.r) h
  rw [t.domain_eq,t.prior_test.exact] at w
  exact w

def presented (h : t.claim) : Primitive.Presented where
  domain := domain m
  relation := prior
  domain_pr := t.domain_pr
  relation_pr := t.prior_pr
  domain_code := t.d
  relation_code := t.r
  domain_test := t.domain_test
  relation_test := t.prior_test
  well := t.well h

theorem derives_same (h : t.claim) : derives S (t.presented h).declared := h

theorem localWO (h : t.claim) : LocalWO m := by
  letI := t.well h
  exact (iso m).toRelEmbedding.isWellOrder

theorem exact_type (h : t.claim) : segmentType m (t.localWO h) = (t.presented h).declared.otp := by
  rw [(t.presented h).same_type]
  letI := t.well h
  letI := t.localWO h
  exact (iso m).ordinalType_congr

def program : Program m where
  d := indexOf t.d
  r := indexOf t.r
  domain_dec := t.domain_eq.symm ▸ t.domain_pr.computablePred
  edge_dec := by
    unfold Descent.restrict
    rw [t.domain_eq,t.prior_test.exact]
    exact ((t.domain_pr.comp Primrec.fst).and ((t.domain_pr.comp Primrec.snd).and
      (t.prior_pr.comp Primrec.fst Primrec.snd))).computablePred
  dom i := Iff.of_eq (congrFun t.domain_eq i)
  rel _ _ _ _ := by rw [t.prior_test.exact]

end Tests

/-- This alternative input asks directly for proofs about search-free tests
on the unpadded history domain, with no recoding of those tests. -/
def PrimitivePerSeed : Prop := ∀ m, ∃ t : Tests m, t.claim

theorem PrimitivePerSeed.recursive (p : PrimitivePerSeed) : PerSeed := by
  intro m
  obtain ⟨t,h⟩ := p m
  exact ⟨t.program,h⟩

theorem upper (p : PerSeed) : ∃ w : GlobalWO, B w ≤ sizeS := ⟨p.globalWO,p.bound⟩

theorem primitive_upper (p : PrimitivePerSeed) : ∃ w : GlobalWO, B w ≤ sizeS := upper p.recursive

end R5AdmissibleDomain
