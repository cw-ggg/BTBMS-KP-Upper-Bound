import OrdinalBridge.Cap.Route

/-! Uniform static-model bound for H using two increasing sequences of reflection levels. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Reach
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
variable {δ : ℕ → ℕ}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F : Key} {d c i : ℕ}
variable {β : Ordinal.{0}}

theorem levels [IsWellOrder ℕ L] (W : Static L ((· < ·) : X → X → Prop))
    (ha : ω+ω+(R four+1)+1 < type L) :
    ∃ k q ρ δ j n, Pays W k epsilon ∧ L k q ∧ ScalePair L q ρ δ ∧ (∀ i, L (δ i) j) ∧ L j n ∧ R four ≤ typein L j := by
  obtain ⟨n,hn⟩ := typein_surj L ha
  have hi : ω+ω+(R four+1) < typein L n := (Order.lt_succ _).trans_eq hn.symm
  obtain ⟨j,hj⟩ := typein_surj L (hi.trans (typein_lt_type _ _))
  have jn := (typein_lt_typein L).mp (hj.trans_lt hi)
  have second (a : ℕ) : ω+(a : Ordinal.{0}) < typein L j :=
    (add_lt_add_right (natCast_lt_omega0 a) ω).trans_le (le_self_add.trans_eq hj.symm)
  choose r hr using fun a => typein_surj L ((second a).trans (typein_lt_type _ _))
  have up {a b : ℕ} (l : a < b) : L (r a) (r b) := by
    apply (typein_lt_typein L).mp
    rw [hr,hr];exact add_lt_add_right (Nat.cast_lt.mpr l) _
  have small (n : ℕ) : (n : Ordinal.{0}) < typein L (r 0) :=
    by rw [hr,Nat.cast_zero,add_zero];exact natCast_lt_omega0 n
  choose i eq using fun n => typein_surj L ((small n).trans (typein_lt_type _ _))
  let I : Beyond.Levels L := ⟨i,fun n => (typein_lt_typein L).mp (by rw [eq,eq];simp)⟩
  let ρ (N : ℕ) := i (3+N)
  have scale : Scale L (i 3) ρ := by
    refine ⟨rfl,?_⟩
    intro a b ab
    apply (typein_lt_typein L).mp
    unfold ρ
    rw [eq,eq];exact Nat.cast_lt.mpr (by omega)
  have below (N : ℕ) : L (ρ N) (r 0) := (typein_lt_typein L).mp ((eq _).trans_lt (small _))
  have p : Pays W (i 2) epsilon := pay_fn I 0
  have mid (a b : ℕ) : L (ρ a) (r b) := by
    cases b with
    | zero => exact below a
    | succ b => exact _root_.trans (below a) (up (Nat.zero_lt_succ _))
  exact ⟨i 2,i 3,ρ,r,j,n,p,I.lt 2,⟨scale,mid,fun h => up h⟩,
    fun a => (typein_lt_typein L).mp ((hr _).trans_lt (second _)),jn,
    (Order.lt_succ _).le.trans (le_add_self.trans_eq hj.symm)⟩

theorem place [IsWellOrder ℕ L] {n : ℕ} (pay : Pays W k epsilon) (lo : L k q) (r : ScalePair L q ρ δ)
    (hi : ∀ i, L (δ i) j) (jn : L j n) (h : R four ≤ typein L j) (i : ℕ) (p : Path IBLP.D (blocks i)) :
    ∃ S, Below S W.p ∧ Strong W S (R (blocks i)) := by
  let C : Env X := ⟨∅,∅,by simp⟩
  obtain ⟨x,_,xp⟩ := send (W.initial n) jn (C:=C) (by simp [Fits,C])
  obtain ⟨a,b,ga,gb,ab,bp⟩ := Higher.pair (W.initial n) jn (C:=C.guard j x)
    (Fits.guard.mpr ⟨by simp [Fits,C],xp⟩)
  have kj := _root_.trans lo (show L q j by rw [←r.low.base];exact _root_.trans (r.below _ 0) (hi _))
  have xa := W.weaken (Fits.guard.mp ga).2 kj
  have xb := W.weaken (Fits.guard.mp gb).2 kj
  have site : Seat δ W k q ρ x Nested.blank 0 x {a,b} four :=
    .base (by decide) ((height ab h).mono (Finset.subset_insert ..)) (by simp [xa,xb])
  have below : Below {a,b} W.p := by simp [Below,W.valid bp,W.valid (W.trans ab bp)]
  obtain ⟨z,v,gz,_,zv,vp⟩ := Higher.pair (W.initial n) jn (C:=(C.guard j x).more {a,b})
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨by simp [Fits,C],xp⟩,below⟩)
  have xz := (Fits.guard.mp (Fits.more.mp gz).1).2
  have b' := (Fits.more.mp gz).2
  have ih : Prior δ W k q ρ (R (blocks i)) := fun s t b a p _ => tree_cost r pay lo s t b a p
  have cost := bundle_bound r lo ih site (.global _) b' (W.weaken xz (hi i)) (W.weaken zv (hi _)) p rfl
  exact ⟨_,(Finset.forall_mem_insert ..).mpr ⟨W.valid xp,Finset.forall_mem_union.mpr
    ⟨below,by simp [W.valid (W.trans zv vp),W.valid vp]⟩⟩,cost⟩

theorem static_H {Y : Type} {R' : Y → Y → Prop} [w : IsWellOrder Y R']
    [IsWellOrder ℕ L] (W : Static L R') (ha : ω+ω+(R four+1)+1 < type L) :
    R H ≤ typein R' W.p := by
  letI o := IsWellOrder.linearOrder R'
  letI wf : WellFoundedLT Y := ⟨w.wf⟩
  obtain ⟨k,q,ρ,δ,j,n,pay,lo,r,hi,jn,h⟩ := levels W ha
  rw [H_rank]
  refine Ordinal.iSup_le_iff.mpr fun i => ?_
  have p := H_path.next (i+2) ((sound030.ofPath H_path).always _)
  rw [H_op] at p
  obtain ⟨S,b,c⟩ := place pay lo r hi jn h _ p
  let C : Env Y := ⟨∅,∅,by simp⟩
  exact c.bound (C:=C) (by simp [All,Fits,C]) (fun _ ht => (typein_lt_typein R').mpr (b _ ht))

theorem H_stage : ∃ n, R H < Tower.rank (n+1) := by
  have l : R four < type Before := YNext.one.trans_lt strict_bounds.1
  have o := one_lt_omega0.trans Tower.omega_lt
  have h := delta_add (delta_add (delta_add Tower.omega_lt Tower.omega_lt) (delta_add (l.trans_eq native_delta) o)) o
  obtain ⟨n,hn⟩ := Tower.exists_gt h
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  exact ⟨n,(static_H (Fair.witness (Tower.rel n)) hn).trans_lt (typein_lt_type _ _)⟩

theorem H_lt : R H < type Before := by
  obtain ⟨n,h⟩ := H_stage
  exact (h.trans (Tower.below _)).trans_eq native_delta.symm

theorem I_H : R Next.inner < R H := start_chain.1.trans (start_chain.2.trans (H_child 2))

#print axioms levels
#print axioms place
#print axioms static_H
#print axioms H_stage
#print axioms H_lt
#print axioms I_H
end
end OrdinalBridge.TbmsLower.Higher.Multi.Reach
