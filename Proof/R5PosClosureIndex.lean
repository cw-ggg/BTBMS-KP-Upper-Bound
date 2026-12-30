import R5PosEnumTotal
set_option autoImplicit false
noncomputable section
namespace R5Pos.Closure
open Ordinal Enum
open scoped Ordinal
variable {α β θ a b : Ordinal.{0}}

/-- 每个非零下标枚举全部较低对角的共同不动点。 -/

def collect {ι : Type 1} [Small.{0} ι] (f : ι → Base) (i : ι) : Base where
  fn := derivFamily fun j => (f j).diagonal
  normal := isNormal_derivFamily _
  pos := by
    have h := derivFamily_fp (f:=fun j => (f j).diagonal) (i:=i) (f i).continuous 0
    exact ((f i).positive _ _).trans_eq h

noncomputable def H (θ : Ordinal.{0}) : Base :=
  if p : θ = 0 then gammaBase else collect (fun (⟨i,_⟩ : Set.Iio θ) => H i) ⟨0,(show θ ≠ 0 from p).bot_lt⟩
termination_by θ

abbrev diag (θ : Ordinal.{0}) := (H θ).diagonal

abbrev lower (θ : Ordinal.{0}) (i : Set.Iio θ) := diag i.val

theorem zero : H 0 = gammaBase := by rw [H,dif_pos rfl]

theorem above (p : θ ≠ 0) : (H θ).fn = derivFamily (lower θ) := by rw [H,dif_neg p];rfl

theorem fp (p : α < θ) (x : Ordinal.{0}) : diag α ((H θ).fn x) = (H θ).fn x := by
  rw [above p.ne_bot]
  exact derivFamily_fp (f:=lower θ) (i:=⟨α,p⟩) (H α).continuous _

theorem descend (f : diag θ a = a) (p : α ≤ θ) : diag α a = a := by
  rcases p.eq_or_lt with rfl|p
  · exact f
  have u := Enum.down (F:=H θ) f
  exact (congrArg (diag α) u.symm).trans ((fp p a).trans u)

abbrev firstVal (θ : Ordinal.{0}) := (H θ).fn 0

theorem first_strict : StrictMono firstVal := by
  intro i j l
  have u := ((H i).regular 0).strictMono ((H j).pos)
  have e : (H i).level 0 ((H j).fn 0) ≤ (H j).fn 0 := by
    have t := fp l 0
    rw [(H i).zero];exact (Enum.down (F:=H i) t).le
  rw [(H i).zero] at u e
  exact u.trans_le e

theorem first_normal : Order.IsNormal firstVal := by
  refine ⟨first_strict,?_⟩
  intro a ha b hb
  let S := fun j : Set.Iio a => firstVal j.val
  have u : (⨆ j, S j) ≤ b := Ordinal.iSup_le_iff.mpr fun j => hb ⟨j.val,j.property,rfl⟩
  rw [firstVal,above ha.ne_bot,Ordinal.derivFamily_zero]
  refine le_trans (Ordinal.nfpFamily_le_fp (f:=lower a) (fun i => (H i.val).continuous.monotone) bot_le ?_) u
  intro i
  letI : Nonempty (Set.Iio a) := ⟨i⟩
  change (H i.val).diagonal _ ≤ _
  rw [(H i.val).continuous.map_iSup Ordinal.bddAbove_of_small]
  apply Ordinal.iSup_le_iff.mpr
  intro j
  let t : Set.Iio a := ⟨max (Order.succ i.val) j.val,max_lt (ha.succ_lt i.property) j.property⟩
  have p : i.val < t.val := (Order.lt_succ i.val).trans_le (le_max_left ..)
  have q : S j ≤ S t := first_strict.monotone (le_max_right ..)
  exact ((H i.val).continuous.monotone q).trans ((fp p 0).le.trans (Ordinal.le_iSup S t))

theorem ext {F G : Base} (h : Set.range F.fn = Set.range G.fn) : F = G := by
  have v := (enumOrd_range F.normal.strictMono).symm.trans ((congrArg enumOrd h).trans (enumOrd_range G.normal.strictMono))
  cases F;cases G;congr

theorem succ (θ : Ordinal.{0}) : H (θ+1) = (H θ).next := by
  apply ext
  rw [above (θ:=θ+1) (Order.lt_succ θ).ne_bot]
  apply Set.ext
  intro x
  rw [mem_range_derivFamily (f:=lower _) (fun i => (H i.val).continuous)]
  change _ ↔ x ∈ Set.range (deriv (diag θ))
  rw [mem_range_deriv (H θ).continuous]
  exact ⟨fun p => p ⟨θ,Order.lt_succ θ⟩, fun p i => descend p (Order.lt_succ_iff.mp i.property)⟩

theorem family (bound : ∀ t < θ, ∃ r, a ≤ r ∧ r ≤ b ∧ diag t r = r) (pos : θ ≠ 0) :
    nfpFamily (lower θ) a ≤ b := by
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
    exact ((H i.val).continuous.monotone (ih (fun j h => m j (List.mem_cons_of_mem i h)))).trans_eq
      (descend f (m i List.mem_cons_self))

#print axioms succ
#print axioms family
end R5Pos.Closure
