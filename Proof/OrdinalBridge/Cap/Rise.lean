import OrdinalBridge.Cap.Threshold

/-! Iterate packet realization below one endpoint. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Next
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I S T : Finset X}
  {k q j n t : ℕ} {C : Env X} {V B : Diagram} {ρ : ℕ → ℕ} {m o : Key}

theorem resume [IsWellOrder ℕ L] {u : ℕ} (r : Setup W k q ρ j n) (high : L n u)
    (s : Site W k q ρ x blank 0 x S V) (b : Below S W.p) (h : W.edge j x W.p)
    (p : Path IBLP.D (locked V)) :
    ∃ T, Site W k q ρ x blank 0 x T (locked V) ∧ Below T W.p := by
  let C : Env X := ⟨∅,∅,by simp⟩
  obtain ⟨z,v,gz,gv,e,vp⟩ := Higher.pair (W.initial u) high (C:=(C.guard j x).more S)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨by simp [Fits,C],h⟩,b⟩)
  obtain ⟨r₀,bz⟩ := Fits.more.mp gz
  have xz := (Fits.guard.mp r₀).2
  have xv := (Fits.guard.mp (Fits.more.mp gv).1).2
  have kj := _root_.trans r.lo (show L q j by rw [←r.scale.base];exact r.mid 0)
  have cost := lock_strong r s bz xz e p
  have low := s.low r.lo
  exact ⟨_,.base (by rw [lock_eq,List.length_append,List.length_singleton];omega) cost
    (Finset.forall_mem_union.mpr ⟨low,by simp [W.weaken xz kj,W.weaken xv kj]⟩),
    Finset.forall_mem_union.mpr ⟨b,by simp [W.valid (W.trans e vp),W.valid vp]⟩⟩

theorem batch [IsWellOrder ℕ L] {u : ℕ} (r : Setup W k q ρ j n) (high : L n u)
    (s : Site W k q ρ x blank 0 x S V) (b : Below S W.p) (h : W.edge j x W.p) (i : ℕ)
    (p : Path IBLP.D (series V (resetRows V.length) i)) :
    ∃ T, Site W k q ρ x blank 0 x T (series V (resetRows V.length) i) ∧ Below T W.p := by
  induction i with
  | zero => exact ⟨_,s,b⟩
  | succ i ih =>
    rw [next_packet s.bounds.1] at p ⊢
    have pre : Path IBLP.D (series V (resetRows V.length) i) := p.trans (Path.append _ _)
    obtain ⟨T,t,d⟩ := ih pre
    exact resume r high t d h p

theorem seed_site [IsWellOrder ℕ L] (W : Static L ((· < ·) : X → X → Prop))
    (ha : ω+(R four+1)+1+1 < type L) :
    ∃ k q ρ j n u x S, Setup W k q ρ j n ∧ L n u ∧ Site W k q ρ x blank 0 x S four ∧
      Below S W.p ∧ W.edge n x W.p := by
  obtain ⟨u,hu⟩ := typein_surj L ha
  have hi : ω+(R four+1)+1 < typein L u := (Order.lt_succ _).trans_eq hu.symm
  obtain ⟨n,hn⟩ := typein_surj L (hi.trans (typein_lt_type _ _))
  have nu := (typein_lt_typein L).mp (hn.trans_lt hi)
  have hj : ω+(R four+1) < typein L n := (Order.lt_succ _).trans_eq hn.symm
  obtain ⟨j,hj'⟩ := typein_surj L (hj.trans (typein_lt_type _ _))
  have jn := (typein_lt_typein L).mp (hj'.trans_lt hj)
  have small (n : ℕ) : (n : Ordinal.{0}) < typein L j :=
    (natCast_lt_omega0 n).trans_le (le_self_add.trans_eq hj'.symm)
  choose i eq using fun n => typein_surj L ((small n).trans (typein_lt_type _ _))
  let I : Beyond.Levels L := ⟨i,fun n => (typein_lt_typein L).mp (by rw [eq,eq];simp)⟩
  let ρ (N : ℕ) := i (3+N)
  have scale : Scale L (i 3) ρ := by
    refine ⟨rfl,?_⟩
    intro a b ab
    apply (typein_lt_typein L).mp
    unfold ρ
    rw [eq,eq];exact Nat.cast_lt.mpr (by omega)
  have below (N : ℕ) : L (ρ N) j := (typein_lt_typein L).mp ((eq _).trans_lt (small _))
  have h : R four ≤ typein L j := (Order.lt_succ _).le.trans (le_add_self.trans_eq hj'.symm)
  let C : Env X := ⟨∅,∅,by simp⟩
  obtain ⟨x,_,xp⟩ := send (W.initial u) nu (C:=C) (by simp [Fits,C])
  obtain ⟨y,z,gy,gz,yz,zp⟩ := Higher.pair (W.initial u) nu (C:=C.guard n x)
    (Fits.guard.mpr ⟨by simp [Fits,C],xp⟩)
  have kn : L (i 2) n := _root_.trans (I.lt 2) (_root_.trans (below 0) jn)
  have xy := W.weaken (Fits.guard.mp gy).2 kn
  have xz := W.weaken (Fits.guard.mp gz).2 kn
  exact ⟨i 2,i 3,ρ,j,n,u,x,{y,z},⟨pay_fn I 0,I.lt 2,scale,below,jn⟩,nu,.base (by decide)
    ((height (W.weaken yz jn) h).mono (Finset.subset_insert ..)) (by simp [xy,xz]),
      by simp [Below,W.valid zp,W.valid (W.trans yz zp)],xp⟩

theorem static_gate {Y : Type} {R' : Y → Y → Prop} [w : IsWellOrder Y R']
    [IsWellOrder ℕ L] (W : Static L R') (ha : ω+(R four+1)+1+1 < type L) :
    R gate < type R' := by
  letI o := IsWellOrder.linearOrder R'
  letI wf : WellFoundedLT Y := ⟨w.wf⟩
  obtain ⟨k,q,ρ,j,n,u,x,S,r,nu,s,b,e⟩ := seed_site W ha
  rw [gate_rank]
  refine lt_of_le_of_lt (Ordinal.iSup_le_iff.mpr ?_) (typein_lt_type R' W.p)
  intro i
  have p := gate_path.next (i+2) ((sound030.ofPath gate_path).always _)
  rw [gate_op] at p
  obtain ⟨T,t,bT⟩ := batch r nu s b (W.weaken e r.hi) (i+2) p
  cases t with
  | base _ st _ =>
    let C : Env Y := ⟨∅,∅,by simp⟩
    apply st.bound (C:=C) (by simp [All,Fits,C])
    intro y hy
    apply (typein_lt_typein R').mpr
    rcases Finset.mem_insert.mp hy with rfl|g
    · exact W.valid e
    exact bT _ g

theorem large_stage : ∃ n, ω+(R four+1)+1+1 < Tower.rank n := by
  have l : R four < type Before := YNext.one.trans_lt strict_bounds.1
  have o := one_lt_omega0.trans Tower.omega_lt
  have h := delta_add (delta_add Tower.omega_lt (delta_add (l.trans_eq native_delta) o)) o
  exact Tower.exists_gt (delta_add h o)

theorem gate_stage : ∃ n, R gate < Tower.rank (n+1) := by
  obtain ⟨n,h⟩ := large_stage
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  exact ⟨n,static_gate (Fair.witness (Tower.rel n)) h⟩

theorem gate_lt : R gate < type Before := by
  obtain ⟨n,h⟩ := gate_stage
  exact (h.trans (Tower.below _)).trans_eq native_delta.symm

#print axioms resume
#print axioms seed_site
#print axioms static_gate
#print axioms gate_lt
end
end OrdinalBridge.TbmsLower.Higher.Multi.Next
