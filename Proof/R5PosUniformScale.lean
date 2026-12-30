import R5PosClosureTotal
set_option autoImplicit false
noncomputable section
namespace R5Pos.Uniform
open Ordinal Enum
open scoped Ordinal
variable {α β θ a b : Ordinal.{0}}

/-- 非零层由所有低层的对角共同不动点确定，零层可任取。 -/
structure Scale where
  H : Ordinal.{0} → Base
  law : ∀ θ ≠ 0, (H θ).fn = derivFamily (fun i : Set.Iio θ => (H i.val).diagonal)

namespace Scale

def initial : Scale := ⟨Closure.H, fun _ h => Closure.above h⟩

noncomputable def build (F : Base) (θ : Ordinal.{0}) : Base :=
  if p : θ = 0 then F else Closure.collect (fun (⟨i,_⟩ : Set.Iio θ) => build F i) ⟨0,(show θ ≠ 0 from p).bot_lt⟩
termination_by θ

def ofBase (F : Base) : Scale := ⟨build F, fun θ p => by rw [build,dif_neg p];rfl⟩

theorem start (F : Base) : (ofBase F).H 0 = F := by change build F 0 = F; rw [build,dif_pos rfl]

variable (S : Scale)
abbrev diag (θ : Ordinal.{0}) := (S.H θ).diagonal
abbrev lower (θ : Ordinal.{0}) (i : Set.Iio θ) := S.diag i.val

theorem above (p : θ ≠ 0) : (S.H θ).fn = derivFamily (S.lower θ) := S.law θ p

theorem fp (p : α < θ) (x : Ordinal.{0}) : S.diag α ((S.H θ).fn x) = (S.H θ).fn x := by
  rw [S.above p.ne_bot]
  exact derivFamily_fp (f:=S.lower θ) (i:=⟨α,p⟩) (S.H α).continuous _

theorem descend (f : S.diag θ a = a) (p : α ≤ θ) : S.diag α a = a := by
  rcases p.eq_or_lt with rfl|p
  · exact f
  have u := Enum.down (F:=S.H θ) f
  exact (congrArg (S.diag α) u.symm).trans ((S.fp p a).trans u)

abbrev firstVal (θ : Ordinal.{0}) := (S.H θ).fn 0

theorem first_strict : StrictMono S.firstVal := by
  intro i j l
  have u := ((S.H i).regular 0).strictMono ((S.H j).pos)
  have e : (S.H i).level 0 ((S.H j).fn 0) ≤ (S.H j).fn 0 := by
    have t := S.fp l 0
    rw [(S.H i).zero];exact (Enum.down (F:=S.H i) t).le
  rw [(S.H i).zero] at u e
  exact u.trans_le e

theorem first_normal : Order.IsNormal S.firstVal := by
  refine ⟨S.first_strict,?_⟩
  intro a ha b hb
  let values := fun j : Set.Iio a => S.firstVal j.val
  have u : (⨆ j, values j) ≤ b := Ordinal.iSup_le_iff.mpr fun j => hb ⟨j.val,j.property,rfl⟩
  rw [firstVal,S.above ha.ne_bot,Ordinal.derivFamily_zero]
  refine le_trans (Ordinal.nfpFamily_le_fp (f:=S.lower a) (fun i => (S.H i.val).continuous.monotone) bot_le ?_) u
  intro i
  letI : Nonempty (Set.Iio a) := ⟨i⟩
  change (S.H i.val).diagonal _ ≤ _
  rw [(S.H i.val).continuous.map_iSup Ordinal.bddAbove_of_small]
  apply Ordinal.iSup_le_iff.mpr
  intro j
  let t : Set.Iio a := ⟨max (Order.succ i.val) j.val,max_lt (ha.succ_lt i.property) j.property⟩
  have p : i.val < t.val := (Order.lt_succ i.val).trans_le (le_max_left ..)
  have q : values j ≤ values t := S.first_strict.monotone (le_max_right ..)
  exact ((S.H i.val).continuous.monotone q).trans ((S.fp p 0).le.trans (Ordinal.le_iSup values t))

theorem succ (θ : Ordinal.{0}) : S.H (θ+1) = (S.H θ).next := by
  apply Closure.ext
  rw [S.above (θ:=θ+1) (Order.lt_succ θ).ne_bot]
  apply Set.ext
  intro x
  rw [mem_range_derivFamily (f:=S.lower _) (fun i => (S.H i.val).continuous)]
  change _ ↔ x ∈ Set.range (deriv (S.diag θ))
  rw [mem_range_deriv (S.H θ).continuous]
  exact ⟨fun p => p ⟨θ,Order.lt_succ θ⟩, fun p i => S.descend p (Order.lt_succ_iff.mp i.property)⟩

theorem family (bound : ∀ t < θ, ∃ r, a ≤ r ∧ r ≤ b ∧ S.diag t r = r) (pos : θ ≠ 0) :
    nfpFamily (S.lower θ) a ≤ b := by
  apply le_of_not_gt
  intro h
  obtain ⟨l,q⟩ := lt_nfpFamily_iff.mp h
  have maxL (s : List (Set.Iio θ)) : ∃ t < θ, ∀ i ∈ s, i.val ≤ t := by
    induction s with
    | nil => exact ⟨0,pos.bot_lt,by simp⟩
    | cons i s ih =>
      obtain ⟨t,y,m⟩ := ih
      refine ⟨max i.val t,max_lt i.property y,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact le_max_left ..
      exact (m j hj).trans (le_max_right ..)
  obtain ⟨t,ht,m⟩ := maxL l
  obtain ⟨r,u0,u1,f⟩ := bound t ht
  apply q.not_ge
  refine le_trans ?_ u1
  clear q
  induction l with
  | nil => exact u0
  | cons i s ih =>
    exact ((S.H i.val).continuous.monotone (ih (fun j h => m j (List.mem_cons_of_mem i h)))).trans_eq
      (S.descend f (m i List.mem_cons_self))


def derivative : Base where
  fn := deriv S.firstVal
  normal := isNormal_deriv _
  pos := (S.H (deriv S.firstVal 0)).pos.trans_eq (deriv_fp S.first_normal 0)

def next := ofBase S.derivative

theorem next_zero : S.next.H 0 = S.derivative := start _

theorem inherit {x : Ordinal.{0}} (h : S.next.firstVal x = x) : S.firstVal x = x := by
  have p := (S.next.H x).pos.trans_eq h
  have f := (congrArg (S.next.diag 0) h.symm).trans ((S.next.fp p 0).trans h)
  rw [diag,next_zero] at f
  have t : deriv S.firstVal x = x := Enum.down (F:=S.derivative) f
  exact (congrArg S.firstVal t.symm).trans ((deriv_fp S.first_normal _).trans t)

end Scale

noncomputable def stage : ℕ → Scale
  | 0 => Scale.initial
  | n+1 => (stage n).next

abbrev E (n : ℕ) := (stage n).firstVal

theorem down {i j : ℕ} (l : i ≤ j) (h : E j α = α) : E i α = α := by
  induction l with
  | refl => exact h
  | @step j _ ih => exact ih ((stage j).inherit h)

theorem origin : E 0 = Closure.firstVal := rfl

#print axioms down
#print axioms Scale.first_normal
end R5Pos.Uniform
