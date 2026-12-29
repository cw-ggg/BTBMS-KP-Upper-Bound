import OrdinalBridge.Refresh.Front

/-! An explicit second return at name 6557 of every one-band Fair order
with at least two coordinates. -/
set_option autoImplicit false
namespace OrdinalBridge.Deeper
open OmegaY.PTO OmegaY.Keys OneY.PairPTO Source.Schedule Ordinal
open FairSeed (diag first_edge two diagonal_seed diagonal_fixed diagonal_jump jump)
open scoped Ordinal
noncomputable section
variable {k m j x y : ℕ} {s : Fair.Stage (k+1) 1}

theorem schedule_code (n : ℕ) : Source.schedule (code 0 (code n (code 2 (code 0 0)))) = ⟨0,n,2,0⟩ := by
  simp only [Source.schedule,split_code]

theorem schedule : Source.schedule 6555 = ⟨0,9,2,0⟩ := by
  have t : 6555 = code 0 (code 9 (code 2 (code 0 0))) := rfl
  exact (congrArg Source.schedule t).trans (schedule_code 9)

theorem decode (k : ℕ) : Fair.unpack (k+1) 9 = axis k 2 := by
  have t (n : ℕ) : Sparse.Least.entry 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ i ih => exact ih
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change Fair.coord (Sparse.Least.entry 0 i.val) = ⊤
    rw [t];rfl

theorem event (k : ℕ) :
    (Fair.event (k+1) 0 6555).i=0 ∧ (Fair.event (k+1) 0 6555).q=axis k 2 ∧
    (Fair.event (k+1) 0 6555).x=2 ∧ (Fair.event (k+1) 0 6555).y=0 := by
  have u := Fair.persists (by decide : 1 ≤ 6555) (first_edge k 0)
  unfold Fair.event
  rw [schedule]
  rw [← decode k] at u
  unfold Fair.choose
  rw [dif_pos u]
  exact ⟨rfl,decode k,rfl,rfl⟩

theorem diag_map {X Y : Type} (f : X → Y) (x : X) (k j : ℕ) :
    mapKey f (diag k j x) = diag k j (f x) := by
  funext i
  simp only [mapKey,diag,Pi.toLex_apply]
  split <;> rfl

theorem fit (x k j : ℕ) : Fits (diag k j x) x := by
  constructor
  · intro a b ab
    simp only [diag,Pi.toLex_apply]
    split_ifs <;> first | exact le_rfl | exact le_top | omega
  · intro i y e
    simp only [diag,Pi.toLex_apply] at e
    split at e
    · exact (WithTop.coe_eq_coe.mp e).ge
    · simp at e

theorem earlier (x : ℕ) (h : j≤k) : diag k (j+1) x < diag k j x := by
  refine ⟨⟨j,Nat.lt_succ_of_le h⟩,?_,?_⟩
  · intro a l
    change a.val < j at l
    simp [diag,l,l.le]
  · simp [diag]

theorem birth (d : s.Move) (i : d.i=0) (e : d.q=diag k j d.x) (l : j≤k) :
    d.result.Held 0 (diag k (j+1) s.n) s.n d.x := by
  have r := d.copied (x:=d.x) ⟨d.ok.1,d.ok.2.1,d.cu⟩
  have name : d.read d.x=s.n := by
    change (if s.pos d.x<s.pos d.x then d.x else s.n+(s.pos d.x-s.pos d.x)) = s.n
    simp
  rw [name] at r
  refine ⟨r.1,d.ok.1.trans d.grows,?_,?_⟩
  · intro i z a
    simp only [diag,Pi.toLex_apply] at a
    split at a
    · have eq : s.n = z := WithTop.coe_eq_coe.mp a
      rw [←eq];exact r.1
    · simp at a
  rw [diag_map,r.2,d.position d.ok.1]
  have z := d.ok.2.2.2
  rw [i,e,diag_map] at z
  have a := s.good.weak z (fit _ _ (j+1)) (earlier _ l).le
  have f : diag k (j+1) (s.pos d.x) < d.key := by
    rw [Fair.Stage.Move.key,e,diag_map]
    exact earlier _ l
  exact ⟨fit _ _ _,_,.endpoint a (.inr ⟨i.symm,f⟩),le_rfl⟩

theorem born (h : 1 ≤ k) :
    (Fair.atTime (k+1) 0 6556).Held 0 (diag k 2 6557) 6557 2 := by
  obtain ⟨i,q,x,_⟩ := event k
  have t : (Fair.event (k+1) 0 6555).q = diag k 1 (Fair.event (k+1) 0 6555).x := by
    rw [q,x]
    funext a
    cases a using Fin.cases <;> simp [axis,headKey,high,diag]
  have a := birth _ i t h
  rw [x,(front k 6555 le_rfl).size] at a
  exact a

theorem third_return (h : 2 ≤ k) :
    ∃ m z, (Fair.atTime (k+1) 0 m).Held 0 (diag k 3 z) z 6557 := by
  obtain ⟨n,_,i,q,x,_⟩ := Fair.receive (born (by omega : 1 ≤ k))
  have t : (Fair.event (k+1) 0 n).q = diag k 2 (Fair.event (k+1) 0 n).x := by rw [q,x]
  have a := birth _ i t h
  rw [x] at a
  exact ⟨n+1,_,a⟩

section Named
variable {X : Type} [LinearOrder X] (d : Fair.Naming (k+1) 0 X)

theorem edge (u : (Fair.atTime (k+1) 0 m).Held 0 (diag k j x) x y) :
    d.witness.R 0 (diag k j (d.name.symm x)) (d.name.symm x) (d.name.symm y) := by
  refine ⟨m,?_⟩
  unfold Fair.Naming.Holds
  rw [diag_map,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact u

variable [WellFoundedLT X] [Countable X]
local notation "rk" => typein ((· < ·) : X → X → Prop)

theorem window (h : 2 ≤ k) :
    b (k+1) < rk (d.name.symm 6557) ∧ rk (d.name.symm 6557) < rk (d.name.symm 2) ∧
      ω ^ rk (d.name.symm 6557) = rk (d.name.symm 6557) ∧
      jump (k-1) (b (k+1)) ≤ rk (d.name.symm 6557) := by
  have e := edge d (born (by omega : 1 ≤ k))
  have z := (d.witness.valid e).2.2
  have edge0 : (Fair.atTime (k+1) 0 1).Held 0 (diag k 1 2) 2 0 := by
    have t : diag k 1 2 = axis k 2 := by
      funext a
      cases a using Fin.cases <;> simp [axis,headKey,high,diag]
    rw [t];exact first_edge k 0
  have u : d.name.symm 2 < d.witness.p := (d.witness.valid (edge d edge0)).2.2
  obtain ⟨m,w,t⟩ := third_return h
  have g := edge d t
  have v := (d.witness.valid g).2.2
  have l := diagonal_seed g (by simp [diag]) (v.trans (z.trans u))
    ((z.trans u).trans d.witness.lt).le
  have p := l.trans_lt ((typein_lt_typein _).mpr v)
  exact ⟨p,(typein_lt_typein _).mpr z,diagonal_fixed e (by simp [diag]),
    diagonal_jump (by omega) e p⟩
end Named

def inner (k : ℕ) := typein (Fair.Lt (k+1) 0) 6557

theorem inner_window (h : 2 ≤ k) :
    b (k+1) < inner k ∧ inner k < two k ∧ ω ^ inner k = inner k ∧
      jump (k-1) (b (k+1)) ≤ inner k := by
  let o := IsWellOrder.linearOrder (Fair.Lt (k+1) 0)
  let d : @Fair.Naming (k+1) 0 ℕ o := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  exact @window k ℕ o d ⟨Fair.wellFounded _ _⟩ inferInstance h

theorem third : b 3 < typein (Fair.Lt 3 0) 6557 ∧ typein (Fair.Lt 3 0) 6557 < two 2 ∧
    Gap.Original.nextLimit (b 3) ≤ typein (Fair.Lt 3 0) 6557 := by
  obtain ⟨a,w,_,g⟩ := inner_window (k:=2) le_rfl
  exact ⟨a,w,g⟩

#print axioms schedule
#print axioms event
#print axioms birth
#print axioms born
#print axioms third_return
#print axioms inner_window
#print axioms third
end
end OrdinalBridge.Deeper
