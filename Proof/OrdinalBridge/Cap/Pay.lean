import OrdinalBridge.Cap.Tiles

/-! The high edge from the parent to its child makes the whole prefix repeatable. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Forest
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j h t u : ℕ} {C : Env X} {V B Y A : Diagram}
variable {b : Ordinal.{0}} {D : Env X}

def BelowRank (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (b : Ordinal.{0}) :=
  ∀ {x h t y z I T J V B Y}, Site W k q x h t y I V → Tree W k q h t V.length y z T B →
  Below I z → After W k z T J Y → Path IBLP.D (V ++ attach V.length B Y) →
  R (V ++ attach V.length B Y) < b → Strong W (insert x (I ∪ (T ∪ J))) (R (V ++ attach V.length B Y))

theorem earlier {U : Diagram} (p : Path IBLP.D V) (a : U <+: V) (r : R V < b) :
    Path IBLP.D U ∧ R U < b := by
  refine ⟨p.trans (Path.ofPrefix a),?_⟩
  rcases eq_or_ne U V with e|e
  · rwa [e]
  exact (proper_lt (sound030.ofPath p) a e).trans r

theorem Site.extend (s : Site W k q x h t y I V) (r : Tree W k q h t V.length y z T B)
    (iz : Below I z) (a : After W k z T J Y) (l : L k q)
    (u : Strong W (insert x (I ∪ (T ∪ J))) (R (V ++ attach V.length B Y))) :
    ∃ h', Site W k q x h' t y (I ∪ (T ∪ J)) (V ++ attach V.length B Y) ∧
      (t = 0 → h' = (V ++ attach V.length B Y).length+1) ∧ (0 < t → h' = h) := by
  cases s with
  | base v _ e =>
    refine ⟨_,.base (by rw [List.length_append];omega) u ?_,fun _ => rfl,by simp⟩
    exact Finset.forall_mem_union.mpr ⟨e,Finset.forall_mem_union.mpr ⟨r.low l,
      fun _ ht => W.trans (W.weaken r.edge l) (a.2.1.2 _ ht)⟩⟩
  | @push h t y z S T V B s w sy =>
    rw [List.length_append] at r
    rw [Finset.union_assoc,List.length_append,List.append_assoc]
    refine ⟨h,.push s (.add w r (fun _ ht => iz _ (Finset.mem_union_right _ ht)) a) ?_,by simp,fun _ => rfl⟩
    exact sy

/-- Copy the closed subtree arbitrarily many times using the cut obtained
when its trailing diagram decreases. All earlier nodes are fixed. -/
theorem replicate_tree (s : Site W k q x h t y I V) (r : Tree W k q h t V.length y z T B)
    (iz : Below I z) (a : After W k z T J Y) (l : L k q) (ih : BelowRank W k q b)
    (g : All W C (insert x (I ∪ (T ∪ J)))) (e : W.edge k z v) (bt : Below (T ∪ J) v)
    (n : ℕ) (p : Path IBLP.D (series V (attach V.length B Y) (n+1)))
    (rb : R (series V (attach V.length B Y) (n+1)) < b) :
    ∃ U, All W C U ∧ Below U v ∧ Strong W U (R (series V (attach V.length B Y) (n+1))) := by
  let M := attach V.length B Y
  obtain ⟨K,d⟩ := r.support
  obtain ⟨A,m⟩ := a.support r.mem
  have gy : Fits W C y := g _ (Finset.insert_subset_insert _ Finset.subset_union_left s.mem)
  have gt : All W C (T ∪ J) := fun _ ht => g _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ ht))
  have xt := W.valid (s.high r.edge)
  have hl : 0 < V.length := s.bounds.1
  have seed (i : ℕ) : slide (V.length+1) M.length i h =
      (if t = 0 then (series V M i).length+1 else h) := by
    cases s with
    | base => simp [slide,series_len];omega
    | push s' w _ =>
      have := List.length_pos_iff.mpr w.nz
      simp only [slide,ite_false,Nat.add_eq_zero_iff,one_ne_zero,and_false]
      have := w.nz
      have := s'.bounds
      rw [List.length_append];split <;> omega
  have aux (i : ℕ) (pi : Path IBLP.D (series V M i)) (ri : R (series V M i) < b) :
      ∃ U, All W C (insert x U) ∧ Below U z ∧
        Site W k q x (slide (V.length+1) M.length i h) t y U (series V M i) ∧
        (0 < i → Strong W (insert x U) (R (series V M i))) := by
    induction i with
    | zero =>
      rw [show slide (V.length+1) M.length 0 h = h by simp [slide]]
      exact ⟨I,fun _ ht => g _ (Finset.insert_subset_insert _ Finset.subset_union_left ht),iz,s,by simp⟩
    | succ i hi =>
      obtain ⟨pp,pr⟩ := earlier pi (show series V M i <+: series V M (i+1) from List.prefix_append ..) ri
      obtain ⟨U,gu,uz,site,_⟩ := hi pp pr
      let S := insert y (U ∪ (T ∪ J))
      have sub : T ∪ J ⊆ S := Finset.subset_union_right.trans (Finset.subset_insert ..)
      have my := Finset.mem_insert_self y (U ∪ (T ∪ J))
      have mz := sub (Finset.mem_union_left _ r.mem)
      have gs : All W C S := (Finset.forall_mem_insert ..).mpr
        ⟨gy,Finset.forall_mem_union.mpr ⟨fun _ hu => gu _ (Finset.mem_insert_of_mem hu),gt⟩⟩
      have bs : Below S v := (Finset.forall_mem_insert ..).mpr
        ⟨(W.valid r.edge).trans (W.valid e),Finset.forall_mem_union.mpr ⟨fun _ hu => (uz _ hu).trans (W.valid e),bt⟩⟩
      obtain ⟨f,c,gf,bf,_,fix⟩ := reflect_fixed e mz gs bs (K ∪ A)
      have w := d f (c.restrict Finset.subset_union_left (Finset.insert_subset my (Finset.subset_union_left.trans sub)))
      rw [fix _ my (W.valid r.edge)] at w
      have w' := w.slide_copy (c:=V.length+1) (by omega) le_rfl M.length i
      rw [show slide (V.length+1) M.length i t = t from if_pos (Nat.lt_succ_of_le s.bounds.2.1),←series_len] at w'
      have a' := m f (c.restrict Finset.subset_union_right sub)
      have uf : Below U (f z) := by
        intro v hv
        have mv : v ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)
        exact (fix _ mv (uz _ hv)).symm.trans_lt (c.inc _ mv _ mz (uz _ hv))
      have eq : series V M (i+1) = series V M i ++ attach (series V M i).length
          (B.map (pushLine (slide (V.length+1) M.length i))) Y := by
        rw [series,tile,series_len];exact congrArg (_ ++ ·) (attach_slide le_rfl _ _)
      rw [eq] at pi ri
      have b' := ih site w' uf a' pi ri
      obtain ⟨h',o,o0,o1⟩ := site.extend w' uf a' l b'
      rw [←eq] at o o0 b'
      have sub' : T.image f ∪ J.image f ⊆ S.image f := by rw [←Finset.image_union];exact Finset.image_mono f sub
      have same : h' = slide (V.length+1) M.length (i+1) h := by
        by_cases e : t = 0
        · rw [seed,if_pos e];exact o0 e
        rw [o1 (Nat.pos_of_ne_zero e),seed,seed,if_neg e,if_neg e]
      rw [same] at o
      refine ⟨_,?_,Finset.forall_mem_union.mpr ⟨uz,fun _ ht => bf _ (sub' ht)⟩,o,fun _ => b'⟩
      rw [←Finset.insert_union]
      exact Finset.forall_mem_union.mpr ⟨gu,fun _ ht => gf _ (sub' ht)⟩
  obtain ⟨U,gU,uz,_,rU⟩ := aux (n+1) p rb
  exact ⟨_,gU,(Finset.forall_mem_insert ..).mpr ⟨xt.trans (W.valid e),fun _ ht => (uz _ ht).trans (W.valid e)⟩,rU (by omega)⟩

#print axioms replicate_tree

theorem combo (s : Site W k q x h t y I V) (r : Tree W k q h t V.length y z T B) (iz : Below I z) :
    ∃ K, ∀ f, Copy W K (insert x (I ∪ T)) f →
      Site W k q (f x) h t (f y) (I.image f) V ∧ Tree W k q h t V.length (f y) (f z) (T.image f) B ∧
      Below (I.image f) (f z) := by
  obtain ⟨K,d⟩ := s.support
  obtain ⟨M,o⟩ := r.support
  refine ⟨K ∪ M,fun f c => ?_⟩
  have i : insert x I ⊆ insert x (I ∪ T) := Finset.insert_subset_insert _ Finset.subset_union_left
  have j : T ⊆ insert x (I ∪ T) := Finset.subset_union_right.trans (Finset.subset_insert ..)
  refine ⟨d f (c.restrict Finset.subset_union_left i),
    o f (c.restrict Finset.subset_union_right (Finset.insert_subset (i s.mem) j)),?_⟩
  intro w hw
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
  exact c.inc _ (i (Finset.mem_insert_of_mem hu)) _ (j r.mem) (iz _ hu)

theorem site_repeat (s : Site W k q x h t y I V) (r : Tree W k q h t V.length y z T B)
    (iz : Below I z) (l : L k q) (ih : BelowRank W k q b) (g : All W C (insert x (I ∪ T)))
    (a : Head h (V.length+1) (V ++ B).length A) (e : W.edge q z v) (o : Below (I ∪ T) v)
    (p : Path IBLP.D (V ++ B ++ A)) (hb : R (V ++ B ++ A) = b) :
    ∀ i, Room W C k x v (R ((socket V B (sound030.ofPath (p.trans (Path.append _ _))).rows r.nz).rep i)) := by
  let w := (sound030.ofPath (p.trans (Path.append _ _))).rows
  let c := socket V B w r.nz
  have step (n : ℕ) := head_op a r.nz w p n
  have path (n : ℕ) : Path IBLP.D (c.rep n) ∧ R (c.rep n) < b := by
    match n with
    | 0 =>
      refine ⟨Path.ofPrefix List.nil_prefix,?_⟩
      rw [←hb];apply proper_lt (sound030.ofPath p) List.nil_prefix
      intro u;have := congrArg List.length u;rw [List.length_append,List.length_append,List.length_nil] at this;have := s.bounds;omega
    | 1 =>
      rw [Link.rep_next,show c.rep 0 = [] from rfl,Link.join_empty]
      refine ⟨p.trans (Path.append _ _),?_⟩
      rw [←hb];apply proper_lt (sound030.ofPath p) (List.prefix_append ..)
      have nz : A ≠ [] := by cases a <;> simp [lead]
      simp [nz]
    | n+2 =>
      change Path IBLP.D ((socket V B w r.nz).rep (n+2)) ∧ _
      unfold c
      rw [←step,←hb]
      exact ⟨p.next _ ((sound030.ofPath p).always _),step_lt (sound030.ofPath p)
        ⟨by intro h;have := congrArg List.length h;rw [List.length_append,List.length_append,List.length_nil] at this;have := s.bounds;omega,_,rfl⟩⟩
  have xz := s.high r.edge
  have xv := W.trans xz e
  obtain ⟨K,d⟩ := combo s r iz
  intro i
  induction i with
  | zero => change Room W C k x v (R []);rw [rank_empty];exact .start (W.weaken xv l)
  | succ i hi =>
    intro D u
    have good : All W D (insert x (I ∪ T)) := (Finset.forall_mem_insert ..).mpr
      ⟨u.1,fun _ ht => u.2 _ (g _ (Finset.mem_insert_of_mem ht)) ((s.push r iz).low l _ ht)⟩
    obtain ⟨f,cf,gf,bf,fx⟩ := reflect_source l (W.weaken e l)
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ r.mem)) xv (Finset.mem_insert_self ..) good
      ((Finset.forall_mem_insert ..).mpr ⟨W.valid xv,o⟩) K
    obtain ⟨s',r',iz'⟩ := d f cf
    rw [Finset.image_insert] at gf bf
    have bx : Below ((I ∪ T).image f) x := fun _ ht => bf _ (Finset.mem_insert_of_mem ht)
    obtain ⟨J,gJ,bJ,sJ⟩ := hi _ (u.after fx bx)
    obtain ⟨py,ry⟩ := path (i+1)
    have eq : c.rep (i+1) = V ++ attach V.length B (c.rep i) := (c.rep_next i).trans (join_eq w r.nz _)
    rw [eq] at py ry
    have arg := fun t ht => Fits.more.mp (gJ t ht)
    have a' : After W k (f z) (T.image f) J (c.rep i) := ⟨(path i).1,
      ⟨sJ,fun _ ht => (Fits.guard.mp (arg _ ht).1).2⟩,fun _ ht _ hw =>
      (arg _ ht).2 _ (Finset.image_mono f Finset.subset_union_right hw)⟩
    have st := ih s' r' iz' a' py ry
    rw [←Finset.union_assoc,←Finset.image_union,←eq] at st
    have all : All W D (insert (f x) ((I ∪ T).image f ∪ J)) := by
      rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨gf,fun _ ht => (Fits.guard.mp (arg _ ht).1).1⟩
    have low := ((s'.push r' iz').low l)
    rw [←Finset.image_union] at low
    have x' := low _ (Finset.mem_image_of_mem f (Finset.mem_union_right _ r.mem))
    have ev := W.trans x' (W.trans fx (W.weaken xv l))
    have below : Below (insert (f x) ((I ∪ T).image f ∪ J)) v := (Finset.forall_mem_insert ..).mpr
      ⟨W.valid ev,Finset.forall_mem_union.mpr ⟨fun _ ht => (bx _ ht).trans (W.valid xv),bJ⟩⟩
    have mn : ∀ t ∈ insert (f x) ((I ∪ T).image f ∪ J), f x ≤ t := (Finset.forall_mem_insert ..).mpr
      ⟨le_rfl,Finset.forall_mem_union.mpr ⟨fun _ ht => (W.valid (low _ ht)).le,
        fun _ ht => (W.valid (W.trans x' (Fits.guard.mp (arg _ ht).1).2)).le⟩⟩
    obtain ⟨U,gu,bu,su⟩ := st.many ev (Finset.mem_insert_self ..) all below mn 1
    rw [Nat.cast_one,mul_one] at su
    exact ⟨U ∪ {f x},Finset.forall_mem_union.mpr ⟨gu,by simpa using gf _ (Finset.mem_insert_self ..)⟩,
      Finset.forall_mem_union.mpr ⟨fun _ ht => (bu _ ht).trans (W.valid ev),by simpa [Below] using W.valid ev⟩,
      su.add .one (by simpa using bu)⟩

#print axioms site_repeat
end
end OrdinalBridge.TbmsLower.Higher.Multi.Forest
