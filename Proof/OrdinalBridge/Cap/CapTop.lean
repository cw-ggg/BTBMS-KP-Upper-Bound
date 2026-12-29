import OrdinalBridge.Cap.CapFrame

/-! Use two successive sequences of reflection levels for the inner and outer controls. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Next
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I S T : Finset X}
  {k q j n t : ℕ} {C : Env X} {V B : Diagram} {ρ : ℕ → ℕ} {m o : Key}

/-- The initial marked block is still present at every stage of Build. -/
inductive Build : Key → ℕ → Diagram → Prop
  | start : Build ⟨5,[]⟩ 5 Q
  | next {m o : Key} {t : ℕ} {V B : Diagram} : Build m t V →
      (Global m t V.length o B ∨ ∃ P a b d, Use m P a b d ∧ Local P a b d t V.length o B) →
      Build o (V.length+1) (V ++ B)

theorem Build.frame [IsWellOrder ℕ L] (s : Build m t V) (r : Setup W k q ρ j n)
    (h : R four ≤ typein L j) : Frame W k q ρ j m t V := by
  induction s with
  | start => exact ready r.lo r.scale r.mid r.hi h W
  | next _ g ih => exact ih.more r.scale r.mid r.hi g

theorem outer [IsWellOrder ℕ L] (W : Static L ((· < ·) : X → X → Prop))
    (ha : ω+ω+(R four+1)+1 < type L) :
    ∃ k q ρ j n, Setup W k q ρ j n ∧ Fund box W k q ∧ R four ≤ typein L j := by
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
  let σ (i : ℕ) := r (1+i)
  have u : Scale L (r 1) σ := ⟨rfl,fun h => up (by omega)⟩
  have uj (a : ℕ) : L (σ a) j := (typein_lt_typein L).mp ((hr _).trans_lt (second _))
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
  have inner : Setup W (i 2) (i 3) ρ (r 0) (r 1) := ⟨p,I.lt 2,scale,below,up (by decide)⟩
  have low := _root_.trans inner.lo (_root_.trans (below 0) inner.hi)
  exact ⟨i 2,r 1,σ,j,n,⟨p,low,u,uj,jn⟩,box_fund inner,
    (Order.lt_succ _).le.trans (le_add_self.trans_eq hj.symm)⟩

def Built (V : Diagram) := ∃ m t, Build m t V

theorem static_built {Y : Type} {R' : Y → Y → Prop} [w : IsWellOrder Y R']
    [IsWellOrder ℕ L] (W : Static L R') (ha : ω+ω+(R four+1)+1 < type L) :
    ∀ {V}, Built V → Path IBLP.D V → R V ≤ typein R' W.E := by
  letI o := IsWellOrder.linearOrder R'
  letI wf : WellFoundedLT Y := ⟨w.wf⟩
  obtain ⟨k,q,ρ,j,n,s,f,h⟩ := outer W ha
  rintro V ⟨m,t,v⟩ p
  exact (v.frame s h).bound p f s.pay s.lo s.scale s.mid

theorem uniform_built : ∃ N, ∀ {V}, Built V → Path IBLP.D V → R V < Tower.rank (N+1) := by
  have l : R four < type Before := YNext.one.trans_lt strict_bounds.1
  have o := one_lt_omega0.trans Tower.omega_lt
  have h := delta_add (delta_add (delta_add Tower.omega_lt Tower.omega_lt) (delta_add (l.trans_eq native_delta) o)) o
  obtain ⟨n,hn⟩ := Tower.exists_gt h
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  exact ⟨n,fun b p => (static_built (Fair.witness (Tower.rel n)) hn b p).trans_lt (typein_lt_type _ _)⟩

theorem Built.lt (b : Built V) (p : Path IBLP.D V) : R V < type Before := by
  obtain ⟨N,h⟩ := uniform_built
  exact ((h b p).trans (Tower.below _)).trans_eq native_delta.symm

#print axioms outer
#print axioms static_built
#print axioms uniform_built
#print axioms Built.lt
end
end OrdinalBridge.TbmsLower.Higher.Multi.Next
