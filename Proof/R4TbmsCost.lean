import R4TbmsCharge
/- Adapted from round3/tbms/GroveCost.lean for variable exit coordinates. -/

/-! Based on ReachCost. The marked blocks now carry reachable decorations and ordinal costs. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open Nested
open Forest (attach After join_eq tail_step)
open More (Bands ScalePair)
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {offset : ℕ}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a h : ℕ} {ρ : ℕ → ℕ} {C : Env X} {V B Y A : Diagram} {m o d e₀ : Key}
variable {b : Ordinal.{0}} {D : Env X}
theorem tail_bound (s : Seat δ W k q ρ x m t y I V) (r : Layer δ W k q ρ m t V.length y z T B o offset)
    (iz : Below I z) (a : After W k z T J Y) (l : L k q) (ih : Prior δ W k q ρ b)
    (p : Path IBLP.D (V ++ attach V.length B Y)) (hb : R (V ++ attach V.length B Y) = b) (ny : Y ≠ []) :
    Strong W (insert x (I ∪ (T ∪ J))) b := by
  obtain ⟨K,d⟩ := combo s r iz
  obtain ⟨M,m⟩ := a.support r.mem
  rw [Strong]
  refine ⟨K ∪ M,fun f c C g u hu => ?_⟩
  have it : insert x (I ∪ T) ⊆ insert x (I ∪ (T ∪ J)) := Finset.insert_subset_insert _
    (Finset.union_subset_union le_rfl Finset.subset_union_left)
  obtain ⟨s',r',iz'⟩ := d f (c.restrict Finset.subset_union_left it)
  have a' := m f (c.restrict Finset.subset_union_right (Finset.subset_union_right.trans (Finset.subset_insert ..)))
  rw [Finset.image_insert,Finset.image_union,Finset.image_union] at g ⊢
  have gj : J.image f ⊆ insert (f x) (I.image f ∪ (T.image f ∪ J.image f)) :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_insert ..))
  have st := sound030.ofPath p
  rw [←hb,expand_lim st (tail_step r.nz a.1 ny p 0).1,Ordinal.lt_iSup_iff] at hu
  obtain ⟨n,hn⟩ := hu
  have sy := sound030.ofPath a.1
  have lt := step_lt sy (Y:=op Y (n+2)) ⟨ny,_,rfl⟩
  have good : All W ((C.guard k (f z)).more (T.image f)) (J.image f) := fun _ ht =>
    Fits.more.mpr ⟨Fits.guard.mpr ⟨g _ (gj ht),a'.2.1.2 _ ht⟩,a'.2.2 _ ht⟩
  obtain ⟨v,⟨y,hy,vy⟩,gv,U,pU,bu,sU⟩ := a'.2.1.1.step good (Order.succ_lt_succ lt)
  obtain ⟨gz,tv⟩ := Fits.more.mp gv
  obtain ⟨gc,zv⟩ := Fits.guard.mp gz
  have arg := fun t ht => Fits.more.mp (pU t ht)
  have aU : After W k (f z) (T.image f) U (op Y (n+2)) :=
    ⟨a.1.next _ (sy.always _),⟨sU,fun _ ht => (Fits.guard.mp (arg _ ht).1).2⟩,fun _ ht => (arg _ ht).2⟩
  have pn := p.next (n+2) (st.always _)
  have lt' := (step_lt st (Y:=op _ (n+2)) ⟨by simp [attach,r.nz],_,rfl⟩).trans_eq hb
  obtain ⟨j,eq⟩ := (tail_step r.nz a.1 ny p n).2
  rw [eq] at pn lt' hn
  have all : All W C (insert (f x) (I.image f ∪ (T.image f ∪ U))) := by
    simp only [All,Finset.forall_mem_insert,Finset.forall_mem_union] at g ⊢
    exact ⟨g.1,g.2.1,g.2.2.1,fun _ ht => (Fits.guard.mp (arg _ ht).1).1⟩
  obtain ⟨A,ga,ba,sa⟩ := replicate_tree s' r' iz' aU l ih all zv
    (Finset.forall_mem_union.mpr ⟨tv,bu⟩) j pn lt'
  exact ⟨v,⟨_,gj hy,vy⟩,gc,A,ga,ba,sa.down hn.le⟩

theorem child_bound (s : Seat δ W k q ρ x m t y I V) (r : Layer δ W k q ρ m t V.length y z T B o offset)
    (iz : Below I z) (l : L k q) (ih : Prior δ W k q ρ b)
    (a : Global o (V.length+1) (V ++ B).length d A) (e : W.edge q z v) (o : Below (I ∪ T) v)
    (p : Path IBLP.D (V ++ B ++ A)) (hb : R (V ++ B ++ A) = b) :
    Strong W (insert x ((I ∪ T) ∪ {v})) b := by
  obtain ⟨K,d⟩ := combo s r iz
  rw [Strong]
  refine ⟨insert q K,fun f c C g u hu => ?_⟩
  let S := insert x (I ∪ T ∪ {v})
  have i : insert x (I ∪ T) ⊆ S := Finset.insert_subset_insert _ Finset.subset_union_left
  have mv : v ∈ S := by simp [S]
  have mz := i (Finset.mem_insert_of_mem (Finset.mem_union_right _ r.mem))
  obtain ⟨s',r',iz'⟩ := d f (c.restrict (Finset.subset_insert ..) i)
  have e' := c.keep q (by simp) _ mz _ mv e
  have o' : Below (I.image f ∪ T.image f) (f v) := by
    rw [←Finset.image_union]
    intro w hw
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    exact c.inc _ (i (Finset.mem_insert_of_mem hj)) _ mv (o _ hj)
  have g' : All W C (insert (f x) (I.image f ∪ T.image f)) := by
    rw [←Finset.image_union,←Finset.image_insert]
    exact fun _ ht => g _ (Finset.image_mono f i ht)
  rw [←hb,expand_lim (sound030.ofPath p) (Forest.head_pos a.old),Ordinal.lt_iSup_iff] at hu
  obtain ⟨n,hn⟩ := hu
  rw [Forest.head_op a.old r.nz (sound030.ofPath (p.trans (Path.append _ _))).rows p] at hn
  obtain ⟨U,gu,bu,su⟩ := site_repeat s' r' iz' l ih g' a e' o' p hb (n+2) C
    ⟨g' _ (Finset.mem_insert_self ..),fun _ h _ => h⟩
  have fv := Finset.mem_image_of_mem f mv
  exact ⟨_,⟨_,fv,le_rfl⟩,g _ fv,U,gu,bu,su.down (hn.trans (Order.lt_succ _)).le⟩

#print axioms child_bound

/-- The only outstanding terminal. It must point at the third line of a
    complete packet, not at an arbitrary location in the prefix. -/
def Gate (Z : Diagram) : Prop :=
  ∃ (V B : Diagram) (a b h : ℕ), Reach.pack a b V.length <+: B ∧
    ((a = 0 ∧ b = 1 ∧ h = V.length+1) ∨ (1 < h ∧ h < a ∧ a < b ∧ b ≤ V.length)) ∧
    Z = V ++ B ++ lead h (V.length+3) (V ++ B).length

def Fence (cut α : Ordinal.{0}) : Prop :=
  ∀ Z, Path IBLP.D Z → R Z < cut → Gate Z → R Z ≤ α

theorem gate_of_exit (s : Seat δ W k q ρ x m t y I V)
    (r : Layer δ W k q ρ m t V.length y z T B o offset) (ne : offset ≠ 0)
    (a : Global o (V.length+1+offset) (V ++ B).length d A) : Gate (V ++ B ++ A) := by
  obtain ⟨rfl,i,j,ent,pre⟩ := r.exposed ne
  have h := (r.ok s.bounds.1 s.bounds.2.1 s.bounds.2.2).2
  generalize eq : V.length+1+2 = n at a
  cases a with
  | first => omega
  | pair => simp only at h;omega
  | triple =>
    subst n
    refine ⟨V,B,i,j,_,pre,?_,rfl⟩
    cases ent with
    | global => exact .inl ⟨rfl,rfl,rfl⟩
    | localAt _ use =>
      obtain ⟨g,lo,ab,_⟩ := s.bounds.2.2.use use
      exact .inr ⟨by simp only [Key.add,use.base];exact g.1,lo.1,ab,s.bounds.2.1⟩

theorem tree_cost [IsWellOrder ℕ L] {cut : Ordinal.{0}} (gate : Fence cut (typein L q)) (fund : Next.Fund Further.root W k q) (r₀ : ScalePair L q ρ δ) (pay : Pays W k epsilon) (l : L k q) (s : Seat δ W k q ρ x m t y I V)
    (r : Layer δ W k q ρ m t V.length y z T B o offset) (iz : Below I z) (a : After W k z T J Y)
    (p : Path IBLP.D (V ++ attach V.length B Y)) (bound : R (V ++ attach V.length B Y) < cut) :
    Strong W (insert x (I ∪ (T ∪ J))) (R (V ++ attach V.length B Y)) := by
  induction hb : R (V ++ attach V.length B Y) using WellFoundedLT.induction
      generalizing x m t y I V z T B J Y o offset with
  | ind b ih =>
    rw [hb] at bound
    have lr : Prior δ W k q ρ b := fun s r iz a p w => ih _ w s r iz a p (w.trans bound) rfl
    clear ih
    induction len : B.length using Nat.strong_induction_on generalizing m t y I V z T B J Y o offset with
    | h n rec =>
      by_cases ny : Y = []
      · subst Y
        rw [attach,List.map_nil,List.append_nil] at p hb
        cases r with
        | init e h =>
          generalize hz : (0:ℕ) = idx at s
          cases s with
          | push => omega
          | base v st low =>
            rw [←hb]
            exact (fund v st low e h iz p).mono (Finset.insert_subset_insert _
              (Finset.union_subset_union le_rfl Finset.subset_union_left))
        | bundle ent valid _ e h _ _ _ =>
          exact (bundle_bound r₀ l lr s ent valid iz e h p hb).mono (Finset.insert_subset_insert _
            (Finset.union_subset_union le_rfl Finset.subset_union_left))
        | tip head e =>
          cases s with
          | base v st low =>
            cases head with
            | first => rw [←hb];exact Forest.first_bound pay l e p v st low iz a
            | triple _ _ _ pos => omega
            | pair _ _ pos => omega
          | @push m o t y₀ z₀ S U V B shift s w b' =>
            by_cases zero : shift = 0
            · subst shift
              exact (child_bound s w b' l lr head e iz p hb).mono
                (Finset.insert_subset_insert _ (Finset.union_subset_union le_rfl Finset.subset_union_left))
            have price := gate _ p (hb.trans_lt bound) (gate_of_exit s w zero head)
            rw [←hb]
            apply (height e price).mono
            exact Finset.insert_subset (Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_union_right _ w.mem)))
              (Finset.singleton_subset_iff.mpr (by simp))
        | knot r head e _ =>
          exact (local_bound lr l r₀.low s r head e iz p hb).mono
            (Finset.insert_subset_insert _ (Finset.union_subset_union le_rfl Finset.subset_union_left))
        | @add _ _ _ _ _ _ _ v S U K B A Z shift shift₂ w c o a' =>
          have lv : A.length < n := by
            have := List.length_pos_iff.mpr w.nz
            simp only [attach,List.length_append,List.length_map] at len;omega
          rw [←List.length_append] at c
          have iv : Below (I ∪ S) v := Finset.forall_mem_union.mpr
            ⟨fun _ ht => (iz _ ht).trans (o _ w.mem),o⟩
          rw [←List.length_append,←List.append_assoc] at p hb
          have out := rec _ lv (s.push w iz) c iv a' p hb rfl
          rw [Finset.union_assoc] at out
          exact out.mono (Finset.insert_subset_insert _ (Finset.union_subset_union le_rfl Finset.subset_union_left))
      exact tail_bound s r iz a l lr p hb ny

#print axioms tree_cost
end
end OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
