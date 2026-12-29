import R5KForestUniformSize

/-! 对角检验只用已有 standard 枚举与有界运行。用实票号和限步见证一同搜索。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace R5KForestUniform
open OneY.PairPTO OneY.PairPTO.ACA Calibration Second Geo OmegaY.PTO Gap
open Thin Reduct GapStudy.Separation Ordinal R5KFullRoute R5KUniformSource
open Nat.Partrec (Code)
open scoped Classical Ordinal

variable {N : Type} {W : ℕ → N → N → Prop} {T U : Presentation}

theorem no_diagonal : ¬ REPred (fun i => ¬standard i i i) := by
  intro h
  obtain ⟨n,r⟩ := standard_names (fun i _ => ¬standard i i i) (h.comp Computable.fst)
  have e : standard n n n ↔ ¬standard n n n := (congrFun (congrFun r n) n).to_iff
  exact (fun l => (e.mp l) l) (e.mpr (fun l => e.mp l l))

theorem search {p : ℕ → ℕ → Prop} (b : PrimrecRel p) : REPred (fun i => ∃ n, p i n) := by
  have f : Partrec (fun i => Nat.rfind fun n => Part.some (decide (p i n))) :=
    Partrec.rfind b.computablePred.decide.partrec
  refine f.dom_re.of_eq fun i => ?_
  constructor
  · intro h
    obtain ⟨k,hk,_⟩ := Nat.rfind_dom.mp h
    exact ⟨k,of_decide_eq_true (Part.mem_some_iff.mp hk).symm⟩
  rintro ⟨k,hk⟩
  exact Nat.rfind_dom.mpr ⟨k,Part.mem_some_iff.mpr (decide_eq_true hk).symm,fun _ => trivial⟩

theorem stamp_pr : Primrec₂ stamp := by
  have b : Primrec Raw.bit := Code.primrec₂_comp.comp (Primrec.const _)
    (Code.primrec₂_pair.comp (Primrec.const _) Primrec.id)
  exact Primrec₂.natPair.comp (Primrec₂.natPair.comp Primrec.fst (indexOf_pr.comp Primrec.snd))
    (indexOf_pr.comp (b.comp Primrec.snd))

variable {P : ℕ → Prop}

def sees (P : ℕ → Prop) (c : Code) := ∃ n, test (stamp n c) ∧ P (stamp n c)

theorem sees_re {g : ℕ → Code} (d : Primrec g) (r : REPred P) : REPred (fun e => sees P (g e)) := by
  obtain ⟨n,v⟩ := standard_names (fun i _ => P i) (r.comp Computable.fst)
  let a (e t : ℕ) := stamp t.unpair.1 (g e)
  have b : Primrec₂ a := stamp_pr.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    (d.comp Primrec.fst)
  let u (e t : ℕ) := test (a e t) ∧ Code.evaln t.unpair.2 (Denumerable.ofNat Code n)
    (Nat.pair (a e t) 0) = some 1
  have j : PrimrecRel u := (testP.comp b).and (standard_test.comp
    (((Primrec.const n).pair (Primrec.pair b (Primrec.const 0))).pair
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))))
  refine (search j).of_eq fun e => ?_
  constructor
  · rintro ⟨t,q,w⟩
    have l : standard n (a e t) 0 := ⟨_,w⟩
    rw [v] at l
    exact ⟨_,q,l⟩
  rintro ⟨i,q,w⟩
  have l : standard n (stamp i (g e)) 0 := by rw [v]; exact w
  obtain ⟨k,z⟩ := l
  refine ⟨Nat.pair i k,?_⟩
  simp only [u,a,Nat.unpair_pair]
  exact ⟨q,z⟩

/-- 对固定本原递归程序族，任一可枚举的准入谓词若收齐所有未命中者，则必收命中者。 -/
theorem leak {g : ℕ → Code} (d : Primrec g) (r : REPred P)
    (complete : ∀ e, ¬standard e e e → sees P (g e)) : ∃ e, standard e e e ∧ sees P (g e) := by
  by_contra bad
  exact no_diagonal ((sees_re d r).of_eq (fun e =>
    ⟨fun h l => bad ⟨e,l,h⟩,complete e⟩))

end R5KForestUniform
