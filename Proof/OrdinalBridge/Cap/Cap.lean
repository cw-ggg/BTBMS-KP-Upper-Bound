import OrdinalBridge.Cap.Reserve

/-! A single finite tower stage for all branches of the second diagram. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z : X} {I J S T : Finset X}
  {k q j : ℕ} {θ a b d : Ordinal.{0}} {C : Env X} {H : Tag W k}
variable {F : Seed}

theorem room_down (h : Room W C q x z d) (u : b ≤ d) : Room W C q x z b := by
  intro D g
  obtain ⟨S,t,b,s⟩ := h _ g
  exact ⟨S,t,b,s.down (Order.succ_le_succ u)⟩

theorem room_power (h : Room W C q x z d) (e : W.edge j x z) (u : L q j) :
    Room W C q x z (ω ^ d) := by
  intro D g
  obtain ⟨y,fy,yx⟩ := send e u g.1
  obtain ⟨S,t,b,s⟩ := h _ (g.after yx (I:=∅) (by simp [Below]))
  have a := fun v hv => Fits.guard.mp (Fits.more.mp (t v hv)).1
  have es : ∀ v ∈ S, W.edge q y v := fun _ hv => (a _ hv).2
  have p := (s.down (Order.lt_succ d).le).power es
  obtain ⟨T,t',b',s'⟩ := grow (W.trans yx (W.weaken e u)) p (opow_pos _ omega0_pos) es b
    (C:=D) ((Finset.forall_mem_insert ..).mpr ⟨fy,fun _ hv => (a _ hv).1⟩)
  exact ⟨T,t',b',s'.down (Order.lt_succ _).le⟩

/-- A depth and an index supplied in the same interval can be reused
independently. The high edge and the endpoints do not change. -/
theorem room_slope (p : Pays W k F) (l : L k q) (u : L q j) (e : W.edge j x z)
    (h : Room W C q x z d) (r : Room W C q x z a) : Room W C q x z (slope (stack d) F a) := by
  intro D g
  obtain ⟨v,y,fv,fy,vy,yx⟩ := pair e u g.1
  obtain ⟨S,t,b,s⟩ := h _ (g.after yx (I:=∅) (by simp [Below]))
  have w := fun v hv => Fits.guard.mp (Fits.more.mp (t v hv)).1
  have yz := W.trans yx (W.weaken e u)
  have vx := W.weaken (W.trans vy yx) l
  have r' : Room W D k v z a := by
    intro E g'
    exact r E ⟨g'.2 _ g.1 vx,fun t ht xt => g'.2 _ (g.2 _ ht xt) (W.trans vx (W.weaken xt l))⟩
  have fr : Frame (emptyTag W k) q v (∅ ∪ insert y S) y d :=
    ⟨∅,S,rfl,rfl,by simp [Below],vy,⟨s,fun _ ht => (w _ ht).2⟩⟩
  refine launch (hasLevels W l d) p.empty r' (W.weaken (W.trans vy yz) l) ⟨fv,fun _ h _ => h⟩ fr ?_ yz ?_
  · simp only [Finset.empty_union,All,Finset.forall_mem_insert]
    exact ⟨fv,fy,fun _ ht => (w _ ht).1⟩
  rw [Finset.empty_union];exact (Finset.forall_mem_insert ..).mpr ⟨W.valid yz,b⟩

theorem price_le_slope (a d : Ordinal.{0}) : price a d ≤ slope (stack d) epsilon (a+1) := by
  apply nfpFamily_le_fp (fun i => (((stack d).atKey i).norm _).monotone)
    (slope_strict (stack d) epsilon).le_apply
  intro i
  have f := level_fp (stack d) epsilon (a:=0) (b:=0) (Order.bot_lt_succ a) i
  rw [level_zero] at f
  exact f.le

theorem room_advance (p : Pays W k epsilon) (l : L k q) (u : L q j) (e : W.edge j x z)
    (h : Room W C q x z (R (fromLimit 0 [1])+1)) (n : ℕ) : Room W C q x z (advance^[n] 0) := by
  induction n with
  | zero => exact room_down h bot_le
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact room_down (room_slope p l u e (room_power ih e u) h) (price_le_slope ..)

#print axioms room_advance

/-- Every iterate is below one fixed endpoint in one model. -/
theorem static_second {Y : Type} {R' : Y → Y → Prop} [w : IsWellOrder Y R']
    [IsWellOrder ℕ L] (W : Static L R') (ha : ω+(R (fromLimit 0 [1])+1+1)+1 < type L) :
    R second < type R' := by
  letI o := IsWellOrder.linearOrder R'
  letI wf : WellFoundedLT Y := ⟨w.wf⟩
  let a := R (fromLimit 0 [1])+1
  obtain ⟨r,hr⟩ := typein_surj L ha
  have hi : ω+(a+1) < typein L r := (Order.lt_succ _).trans_eq hr.symm
  obtain ⟨j,hj⟩ := typein_surj L (hi.trans (typein_lt_type _ _))
  have jr := (typein_lt_typein L).mp (hj.trans_lt hi)
  have small (n : ℕ) : (n : Ordinal.{0}) < typein L j :=
    (natCast_lt_omega0 n).trans_le (le_self_add.trans_eq hj.symm)
  choose i eq using fun n => typein_surj L ((small n).trans (typein_lt_type _ _))
  let I : Beyond.Levels L := ⟨i,fun n => (typein_lt_typein L).mp (by rw [eq,eq];simp)⟩
  have qj := (typein_lt_typein L).mp ((eq 3).trans_lt (small _))
  let C : Env Y := ⟨∅,∅,by simp⟩
  obtain ⟨x,y,_,gy,xy,yp⟩ := pair (W.initial r) jr (C:=C) (by simp [Fits,C])
  have room : Room W C (i 3) x W.p a := by
    intro D g
    have s := height xy (show a+1 ≤ typein L j from le_add_self.trans_eq hj.symm)
    have fy := g.2 y gy (W.weaken xy qj)
    exact ⟨_,by simp [All,g.1,fy],by simp [Below];exact ⟨W.valid (W.trans xy yp),W.valid yp⟩,s⟩
  rw [second_rank]
  refine lt_of_le_of_lt (Ordinal.iSup_le_iff.mpr ?_) (typein_lt_type R' W.p)
  intro n
  have reserve := room_advance (W:=W) (pay_fn I 0) (I.lt 2) qj (W.trans xy yp) room (n+2)
  obtain ⟨S,t,b,s⟩ := reserve C ⟨by simp [Fits,C],fun _ h _ => h⟩
  exact (Order.lt_succ _).le.trans (s.bound t (fun y hy => (typein_lt_typein R').mpr (b y hy)))

theorem second_stage : ∃ n, R second < Tower.rank (n+1) := by
  have l : R (fromLimit 0 [1]) < type Before := by rw [from01];exact YNext.one.trans_lt strict_bounds.1
  have o := one_lt_omega0.trans Tower.omega_lt
  have h := delta_add (delta_add Tower.omega_lt (delta_add (delta_add (l.trans_eq native_delta) o) o)) o
  obtain ⟨n,hn⟩ := Tower.exists_gt h
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  exact ⟨n,static_second (Fair.witness (Tower.rel n)) hn⟩

theorem second_lt : R second < type Before := by
  obtain ⟨n,hn⟩ := second_stage
  exact (hn.trans (Tower.below (n+1))).trans_eq native_delta.symm

#print axioms static_second
#print axioms second_stage
#print axioms second_lt
end
end OrdinalBridge.TbmsLower.Higher.Multi
