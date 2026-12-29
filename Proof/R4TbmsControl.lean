import R4TbmsArm
/- Adapted from round3/tbms/GroveControl.lean for variable exit coordinates. -/

/-! Based on ReachControl. The marked blocks now carry reachable decorations and ordinal costs. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open Nested
open Forest (attach After join_eq tail_step)
open More (Bands)
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F H : Key} {d c e i : ℕ}
variable {β : Ordinal.{0}}

theorem Seat.close (s : Seat δ W k q ρ x m t y I V) (ih : Prior δ W k q ρ β)
    (e : W.edge k y v) (b : Below I v) (p : Path IBLP.D V) (lt : R V < β) :
    Strong W (insert x (I ∪ {v})) (R V) := by
  cases s with
  | base _ c _ => exact c.mono (Finset.insert_subset_insert _ Finset.subset_union_left)
  | @push m o t y z S T V B shift s w l =>
    rename_i z o
    have a : After W k z T {v} [] := by
      refine ⟨Path.ofPrefix List.nil_prefix,⟨?_,by simpa using e⟩,?_⟩
      · rw [rank_empty,zero_add];exact .one
      simp only [Finset.mem_singleton,forall_eq];exact fun _ ht => b _ (Finset.mem_union_right _ ht)
    rw [Finset.union_assoc]
    simpa only [attach,List.map_nil,List.append_nil] using ih s w l a (by simpa [attach] using p) (by simpa [attach] using lt)

theorem Seat.pay (s : Seat δ W k q ρ x m t y I V) (ih : Prior δ W k q ρ β) (l : L k q)
    (e : W.edge q y v) (g : All W C (insert x I)) (b : Below (insert x I) v)
    (p : Path IBLP.D V) (lt : R V < β) :
    ∃ J, All W C J ∧ Below J v ∧ Strong W J (R V) := by
  obtain ⟨K,d⟩ := s.support
  obtain ⟨f,c,gf,bf,t⟩ := reflect e s.mem g b (insert k K)
  have w := d f (c.restrict (Finset.subset_insert ..) le_rfl)
  rw [Finset.image_insert] at gf bf
  have pay := w.close ih (t _ (Finset.mem_insert_self ..) l) (fun _ ht => bf _ (Finset.mem_insert_of_mem ht)) p lt
  rw [←Finset.insert_union] at pay
  exact ⟨_,Finset.forall_mem_union.mpr ⟨gf,by simpa using g _ s.mem⟩,
    Finset.forall_mem_union.mpr ⟨fun _ ht => (bf _ ht).trans (W.valid e),by simpa using W.valid e⟩,pay⟩

/-- Reflect the entire open prefix at the supplier z. The lower edge
from the image of the last vertex y to z is precisely the next graft. -/
theorem Arm.cost (ih : Prior δ W k q ρ β) (l : L k q) (u : Scale L q ρ)
    (r : Arm δ W k q ρ P a V.length z m t y S B) (rh : 1 < P.h) (ha : Low P a)
    (s : Seat δ W k q ρ x m t y I (V ++ B)) (sub : S ⊆ I) (live : Live m P a (V.length+1))
    (e : W.edge (ρ (P.size+1)) y v) (g : All W C (insert x I)) (b : Below (insert x I) v)
    (n : ℕ) (p : Path IBLP.D (BranchCheck.blocks V B a t n)) (lt : R (BranchCheck.blocks V B a t n) < β) :
    ∃ J, All W C J ∧ Below J v ∧ Strong W J (R (BranchCheck.blocks V B a t n)) := by
  induction n generalizing V B a t x I m with
  | zero => exact s.pay ih l (u.floor e) g b p lt
  | succ n rec =>
    obtain ⟨K,d⟩ := s.support
    have up := u.up (Nat.lt_succ_self P.size)
    obtain ⟨f,c,gf,bf,link⟩ := reflect_source up (W.weaken e up) s.mem (r.high e)
      (Finset.mem_insert_of_mem (sub r.mem)) g b K
    have site := d f c
    rw [Finset.image_insert] at gf bf
    let F := BranchCheck.move V B a t
    obtain ⟨av,vt,tb⟩ := r.range
    have ah := ha.1
    have lf : Lift F V.length B.length := by
      constructor
      · exact if_pos (by omega)
      · exact if_pos (by omega)
      · intro i j ij;unfold F BranchCheck.move;split_ifs <;> omega
      · intro i hi;unfold F BranchCheck.move;split_ifs <;> omega
    have fa : F a = t := by unfold F BranchCheck.move;split_ifs <;> omega
    have cl (i : ℕ) (hi : i < a) : Clear F i := by intro j hj;unfold F BranchCheck.move;split_ifs <;> omega
    have safe : Safe (Clear F) P := ⟨cl _ ah,fun _ hs => cl _ (ha.2 _ hs).2.2⟩
    have key : P.move F = P := by
      apply Key.fixed (t:=a-1)
      · rwa [Nat.sub_add_cancel (by omega)]
      exact fun i hi => if_pos (by omega)
    have r' := (r.move lf safe key (fa.trans_le tb)).1
    rw [fa,lf.high _ vt,←List.length_append] at r'
    have site' := r'.put site u rfl live.tail link (fun _ ht => bf _ (Finset.mem_insert_of_mem ht))
    have live' : Live (m.move F) P t ((V++B).length+1) := by
      obtain ⟨j,lj⟩ := live
      have new := lj.move F
      rw [key,fa,lf.next,←List.length_append] at new
      exact ⟨_,new⟩
    have low : Low P t := by
      refine ⟨by omega,fun i hi => ?_⟩
      have := ha.2 i hi;omega
    have all : All W C (insert (f x) (I.image f ∪ S)) := by
      rw [←Finset.insert_union]
      exact Finset.forall_mem_union.mpr ⟨gf,fun _ ht => g _ (Finset.mem_insert_of_mem (sub ht))⟩
    have below : Below (insert (f x) (I.image f ∪ S)) v := by
      rw [←Finset.insert_union]
      exact Finset.forall_mem_union.mpr ⟨fun _ ht => (bf _ ht).trans (W.valid (r.high e)),
        fun _ ht => b _ (Finset.mem_insert_of_mem (sub ht))⟩
    rw [BranchCheck.blocks] at p lt ⊢
    exact rec r' low site' Finset.subset_union_right live' all below p lt

#print axioms Arm.cost

theorem local_bound (ih : Prior δ W k q ρ β) (l : L k q) (u : Scale L q ρ)
    (s : Seat δ W k q ρ x m t y I V) (use : Use m P a b d) (g₀ : Local P a b d t V.length o B)
    (e : W.edge (ρ (P.size+1)) y v) (o' : Below I v) (p : Path IBLP.D (V ++ B)) (hb : R (V ++ B) = β) :
    Strong W (insert x (I ∪ {v})) β := by
  obtain ⟨good₀,ha,ab,bd,dt⟩ := s.bounds.2.2.use use
  have ph : 1 < P.h := by rw [use.base];exact good₀.1
  obtain ⟨K,d₀⟩ := s.support
  have mv : v ∈ insert x (I ∪ {v}) := by simp
  have sub : insert x I ⊆ insert x (I ∪ {v}) := Finset.insert_subset_insert _ Finset.subset_union_left
  rw [Strong]
  refine ⟨insert (ρ (P.size+1)) K,fun f c C g price hb' => ?_⟩
  have s' := d₀ f (c.restrict (Finset.subset_insert ..) sub)
  have e' := c.keep (ρ (P.size+1)) (by simp) _ (sub s.mem) _ mv e
  have good : All W C ((insert x I).image f) := fun _ ht => g _ (Finset.image_mono f sub ht)
  have below : Below ((insert x I).image f) (f v) := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    apply c.inc _ (sub hj) _ mv
    rcases Finset.mem_insert.mp hj with rfl|r
    · exact W.valid (s.high (u.floor e))
    exact o' _ r
  rw [Finset.image_insert] at good below
  rw [←hb,expand_lim (sound030.ofPath p) (g₀.active_pos (by omega)),Ordinal.lt_iSup_iff] at hb'
  obtain ⟨n,hn⟩ := hb'
  have pn := p.next (n+2) ((sound030.ofPath p).always _)
  have rn := (step_lt (sound030.ofPath p) (Y:=op _ (n+2)) ⟨by cases g₀ <;> simp,_,rfl⟩).trans_eq hb
  obtain ⟨U,A,z,T,rfl,eq,r,j⟩ := s'.split u (show Live m P a b from ⟨_,use⟩)
  have ok' := (r.band ha rfl (p.trans (Path.append _ _))).2
  rw [g₀.step eq r.range.1 bd dt s'.bounds.2.1 p ok' n] at pn rn hn
  obtain ⟨J,gJ,bJ,cost⟩ := r.cost ih l u ph ha s' j (eq ▸ (show Live m P a b from ⟨_,use⟩)) e' good below (n+1) pn rn
  have fv := Finset.mem_image_of_mem f mv
  exact ⟨_,⟨_,fv,le_rfl⟩,g _ fv,J,gJ,bJ,cost.down hn.le⟩

#print axioms local_bound
end
end OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
