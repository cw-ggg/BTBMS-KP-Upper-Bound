import R5KSeedSourceSum

/-! 任意严格递增的真源型列都可逐行相容，且可使并域不可枚举。 -/
set_option autoImplicit false
noncomputable section
namespace R5KSeedSource
open OneY.PairPTO OneY.PairPTO.ACA OmegaY.PTO Gap R5KFullRoute Ordinal
open R5KFairOrdinary (source_iff)
open scoped Classical

variable {α β : Ordinal.{0}}

theorem fresh (b : ℕ) (h : α < κ) : ∃ (Q : Declared.Order) (a : ℕ),
    SourceTree Q ∧ Q.rel = lex ∧ Q.otp = α ∧ b ≤ a ∧ ∀ i, inside Q i → i.unpair.1 = a := by
  obtain ⟨P,s,rfl⟩ := source_iff.mpr h
  obtain ⟨T,_,p,l⟩ := R5KClosure.witness P s.1
  have t := sorted_proof T b p
  obtain ⟨Q,k,e⟩ := slice t (((epsilonAbove_lt _).trans l).trans_eq (sorted_otp T b).symm)
  refine ⟨Q,tag b T.index,k.2.1,k.1,e,Nat.left_le_pair _ _,?_⟩
  obtain ⟨_,_,_,w⟩ := k
  exact fun i hi => (std_domain T b i).mp ((w i).mp hi).1

structure Piece (α : Ordinal.{0}) where
  order : Declared.Order
  cap : ℕ
  tree : SourceTree order
  same : order.rel = lex
  size : order.otp = α
  bound : ∀ i, inside order i → i.unpair.1 < cap

namespace Piece
variable {γ : Ordinal.{0}} {p : Piece α} {q : Piece β} {r : Piece γ}

def Extends (p : Piece α) (q : Piece β) := p.cap ≤ q.cap ∧
  ∀ i : ℕ, i.unpair.1 < p.cap → (inside p.order i ↔ inside q.order i)

theorem Extends.trans (e : Extends p q) (f : Extends q r) : Extends p r :=
  ⟨e.1.trans f.1,fun i l => (e.2 i l).trans (f.2 i (l.trans_le e.1))⟩

def Differs (p : Piece α) (n : ℕ) :=
  ∃ i : ℕ, i.unpair.1 < p.cap ∧ ¬ (inside p.order i ↔ standard n i i)

theorem start (h : α < κ) : Nonempty (Piece α) := by
  obtain ⟨Q,a,s,r,e,_,v⟩ := fresh 0 h
  exact ⟨Q,a+1,s,r,e,fun i hi => Nat.lt_succ_of_le (v i hi).le⟩

theorem append (p : Piece α) (l : α < β) (h : β < κ) (b : ℕ) (u : p.cap ≤ b) :
    ∃ q : Piece β, Extends p q ∧ b < q.cap ∧
      (∀ i : ℕ, i.unpair.1 < b → (inside p.order i ↔ inside q.order i)) ∧
      ∃ i : ℕ, b ≤ i.unpair.1 ∧ inside q.order i := by
  obtain ⟨Q,a,s,r,e,w,v⟩ := fresh b ((Ordinal.sub_le_self β α).trans_lt h)
  have j : Split p.order Q a := ⟨p.same,r,fun i hi => (p.bound _ hi).trans_le (u.trans w),
    fun i hi => (v i hi).ge⟩
  obtain ⟨Z,t,g,k,d⟩ := j.combine p.tree.1 s.1
  have eq : Z.otp = β := by rw [k,p.size,e,Ordinal.add_sub_cancel_of_le l.le]
  have bound (i) (hi : inside Z i) : i.unpair.1 < a+1 := by
    rcases (d i).mp hi with h|h
    · exact (j.low i h).trans (Nat.lt_succ_self _)
    exact Nat.lt_succ_of_le (v i h).le
  have fix (i : ℕ) (lt : i.unpair.1 < b) : inside p.order i ↔ inside Z i := by
    rw [d,or_iff_left (show ¬ inside Q i from fun f => lt.not_ge (w.trans (j.high i f)))]
  have pos : 0 < Q.otp := by rw [e,← lt_add_iff_pos_right α,Ordinal.add_sub_cancel_of_le l.le]; exact l
  letI := Q.wo
  obtain ⟨i,_⟩ := typein_surj (Prior Q) pos
  exact ⟨⟨Z,a+1,g,t,eq,bound⟩,⟨u.trans (w.trans (Nat.le_succ _)),fun i z => fix i (z.trans_le u)⟩,
    Nat.lt_succ_of_le w,fix,i.val,w.trans (j.high _ i.property),(d _).mpr (.inr i.property)⟩

theorem step (p : Piece α) (l : α < β) (h : β < κ) (n : ℕ) :
    ∃ q : Piece β, Extends p q ∧ Differs q n := by
  by_cases e : ∃ i : ℕ, p.cap ≤ i.unpair.1 ∧ standard n i i
  · obtain ⟨i,a,g⟩ := e
    obtain ⟨q,s,b,f,_⟩ := p.append l h _ (a.trans (Nat.le_succ _))
    exact ⟨q,s,i,(Nat.lt_succ_self _).trans b,fun v => a.not_gt
      (p.bound i ((f i (Nat.lt_succ_self _)).mpr (v.mpr g)))⟩
  obtain ⟨q,s,_,_,i,a,g⟩ := p.append l h _ le_rfl
  exact ⟨q,s,i,q.bound i g,fun v => e ⟨i,a,v.mp g⟩⟩

def includeRow (e : Extends p q) : InitialSeg (Prior p.order) (Prior q.order) where
  toFun x := ⟨x.val,(e.2 _ (p.bound _ x.property)).mp x.property⟩
  inj' := fun _ _ t => Subtype.ext (congrArg (fun x : Row q.order => x.val) t)
  map_rel_iff' := by
    intro x y
    change standard q.order.rel x.val y.val ↔ standard p.order.rel x.val y.val
    rw [p.same,q.same]
  mem_range_of_rel' := by
    intro x y h
    change standard q.order.rel y.val x.val at h
    rw [q.same] at h
    have l := (asc RawModel.standardModel _ _ h).trans_lt (p.bound _ x.property)
    exact ⟨⟨y.val,(e.2 _ l).mpr y.property⟩,rfl⟩

theorem cut (e : Extends p q) (h : α < β) : Slice q.order p.order := by
  letI := p.order.wo
  letI := q.order.wo
  have u : p.order.otp < q.order.otp := p.size.trans_lt (h.trans_eq q.size.symm)
  obtain ⟨z,t⟩ := typein_surj (Prior q.order) u
  refine ⟨p.same.trans q.same.symm,p.tree,z,?_⟩
  intro i
  constructor
  · intro g
    let x : Row p.order := ⟨i,g⟩
    have l := (typein_lt_typein _).mp ((typein_apply (includeRow e) x).trans_lt
      ((typein_lt_type _ x).trans_eq t.symm))
    exact ⟨(includeRow e x).property,l⟩
  rintro ⟨g,l⟩
  let y : Row q.order := ⟨i,g⟩
  obtain ⟨x,k⟩ := typein_surj (Prior p.order)
    (((typein_lt_typein _).mpr (show Prior q.order y z from l)).trans_eq t)
  have hit := (typein_inj _).mp ((typein_apply (includeRow e) x).trans k)
  have same : x.val = i := congrArg (fun v : Row q.order => v.val) hit
  exact same ▸ x.property
end Piece

variable {f : ℕ → Ordinal.{0}}
structure Chain (f : ℕ → Ordinal.{0}) where
  atN : ∀ n, Piece (f n)
  more : ∀ n, Piece.Extends (atN n) (atN (n+1))
  diagonal : ∀ n, Piece.Differs (atN (n+1)) n

theorem construct (inc : StrictMono f) (lt : ∀ n, f n < κ) : Nonempty (Chain f) := by
  let g (n : ℕ) (p : Piece (f n)) := p.step (inc (Nat.lt_succ_self n)) (lt (n+1)) n
  let fam : ∀ n, Piece (f n) := Nat.rec (Classical.choice (Piece.start (lt 0)))
    (fun n p => (g n p).choose)
  exact ⟨fam,fun n => (g n (fam n)).choose_spec.1,fun n => (g n (fam n)).choose_spec.2⟩
end R5KSeedSource
