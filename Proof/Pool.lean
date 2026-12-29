import OrdinalBridge.Cap.MoreCheck

/-! Reuse a supported prefix below the same point for each socket iteration. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Further
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked More
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j n : ℕ} {C D : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {α β : Ordinal.{0}}

structure Inner (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) (δ : Bands) (j n : ℕ) : Prop where
  pay : Pays W k epsilon
  lo : L k q
  scale : ScalePair L q ρ δ
  hi : L δ.high j
  step : L j n

def Pool (W : Static L ((· < ·) : X → X → Prop)) (C : Env X) (j : ℕ) (x : X) (α : Ordinal.{0}) :=
  ∀ D, Extends W C D j x → ∃ S, All W D S ∧ Below S x ∧ Strong W S α

theorem Pool.start (h : Strong W (insert x S) α) (g : All W C S) (e : W.edge n x z)
    (d : ∀ t ∈ S, W.edge j x t) (b : Below S z) : Pool W C j x α := by
  intro D r
  obtain ⟨K,keep⟩ := h.support
  obtain ⟨f,c,a,u,_⟩ := reflect e (Finset.mem_insert_self x S) (C:=D)
    ((Finset.forall_mem_insert ..).mpr ⟨r.1,fun t ht => r.2 _ (g _ ht) (d _ ht)⟩)
    ((Finset.forall_mem_insert ..).mpr ⟨W.valid e,b⟩) K
  exact ⟨_,a,u,keep f c⟩

theorem after_guard (r : Extends W C D j x) (e : W.edge j y x) : Extends W C (D.guard j y) j x :=
  ⟨Fits.guard.mpr ⟨r.1,e⟩,fun _ ht h => Fits.guard.mpr ⟨r.2 _ ht h,W.trans e h⟩⟩

theorem Pool.power (a : Pool W C j x α) (e : W.edge n x z) (l : L j n) : Pool W C j x (ω ^ α) := by
  intro D r
  obtain ⟨y,gy,yx⟩ := send e l r.1
  obtain ⟨S,g,b,h⟩ := a _ (after_guard r yx)
  exact ⟨insert y S,(Finset.forall_mem_insert ..).mpr ⟨gy,fun _ ht => (Fits.guard.mp (g _ ht)).1⟩,
    (Finset.forall_mem_insert ..).mpr ⟨W.valid yx,b⟩,h.power (k:=j) (fun _ ht => (Fits.guard.mp (g _ ht)).2)⟩

theorem Pool.succ (a : Pool W C j x α) (e : W.edge n x z) (l : L j n) : Pool W C j x (α+1) := by
  intro D r
  obtain ⟨S,g,b,h⟩ := a _ r
  obtain ⟨y,gy,yx⟩ := send e l (C:=D.more S) (Fits.more.mpr ⟨r.1,b⟩)
  obtain ⟨gy',sy⟩ := Fits.more.mp gy
  exact ⟨S ∪ {y},Finset.forall_mem_union.mpr ⟨g,by simpa using gy'⟩,
    Finset.forall_mem_union.mpr ⟨b,by simpa using W.valid yx⟩,h.add .one (by simpa using sy)⟩

theorem Pool.bundle [IsWellOrder ℕ L] (o : Inner W k q ρ δ j n) (e : W.edge n x z)
    (v : 0 < V.length) (a : Pool W C j x (R V)) {P : Trail} (b : Pool W C j x (More.mass P))
    (valid : ValidTail P) (ne : P ≠ []) (p : Path IBLP.D (V ++ body 0 1 V.length P)) :
    Pool W C j x (R (V ++ body 0 1 V.length P)) := by
  intro D r
  obtain ⟨w,gw,wx⟩ := send e o.step r.1
  obtain ⟨S,gs,bs,ss⟩ := a _ (after_guard r wx)
  have kj := _root_.trans o.lo (_root_.trans o.scale.top o.hi)
  have site : Seat δ W k q ρ w Nested.blank 0 w S V :=
    .base v (ss.mono (Finset.subset_insert ..)) (fun _ ht => W.weaken (Fits.guard.mp (gs _ ht)).2 kj)
  obtain ⟨y,gy,yx⟩ := send e o.step (C:=(D.guard j w).more S)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨r.1,wx⟩,bs⟩)
  obtain ⟨wy,sy⟩ := Fits.more.mp gy
  obtain ⟨J,gj,bj,sj⟩ := (b.succ e o.step) _ (after_guard r yx)
  have idx : Index W δ.high y J (More.mass P) := ⟨sj,fun _ ht => W.weaken (Fits.guard.mp (gj _ ht)).2 o.hi⟩
  have ih : Prior δ W k q ρ (R (V ++ body 0 1 V.length P)) :=
    fun s t b a p _ => tree_cost o.scale o.pay o.lo s t b a p
  have cost := bundle_bound o.scale o.lo ih site (.global _) ⟨valid,ne⟩ sy
    (W.weaken (Fits.guard.mp wy).2 (_root_.trans o.scale.rise o.hi)) idx p rfl
  exact ⟨_,(Finset.forall_mem_insert ..).mpr ⟨gw,Finset.forall_mem_union.mpr
    ⟨fun _ ht => (Fits.guard.mp (gs _ ht)).1,(Finset.forall_mem_insert ..).mpr
    ⟨(Fits.guard.mp wy).1,fun _ ht => (Fits.guard.mp (gj _ ht)).1⟩⟩⟩,
    (Finset.forall_mem_insert ..).mpr ⟨W.valid wx,Finset.forall_mem_union.mpr ⟨bs,
      (Finset.forall_mem_insert ..).mpr ⟨W.valid yx,bj⟩⟩⟩,cost⟩

#print axioms Pool.start
#print axioms Pool.power
#print axioms Pool.succ
#print axioms Pool.bundle
end
end OrdinalBridge.TbmsLower.Higher.Multi.Further
