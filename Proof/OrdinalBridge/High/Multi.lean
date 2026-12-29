import OrdinalBridge.High.Rows

/-! Common fixed points of a family of rules, allowing transfinite many
period-three rows as measured by the ranks of their decorations. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open scoped Ordinal
open Beyond (Brick Valid Bounded)
noncomputable section

structure Family where
  size : Ordinal.{0}
  atKey : Set.Iio (size+1) → Rule

abbrev Keys (G : Family) := Set.Iio (G.size+1)
def first (G : Family) : Keys G := ⟨G.size,Order.lt_succ G.size⟩
variable (G : Family) (F : Seed) {a b θ : Ordinal.{0}}

def derive {ι : Type 1} [Small.{0} ι] [Nonempty ι] (f : ι → Seed) : Seed where
  fn := derivFamily fun i : ι × Keys G => (G.atKey i.2).act (f i.1)
  norm := isNormal_derivFamily _
  large a := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h := derivFamily_fp (f:=fun i : ι × Keys G => (G.atKey i.2).act (f i.1)) (i:=(i,(first G))) ((G.atKey (first G)).norm _) a
    exact ((isNormal_opow one_lt_omega0).monotone (isNormal_derivFamily _).strictMono.le_apply).trans_eq
      (base_fixed _ ((G.atKey (first G)).fixed _ _ h))

def level (θ : Ordinal.{0}) : Seed :=
  if h : θ = 0 then F else
    letI : Nonempty (Set.Iio θ) := ⟨⟨0,bot_lt_iff_ne_bot.mpr h⟩⟩
    derive G fun (⟨u,_⟩ : Set.Iio θ) => level u
termination_by θ

abbrev lower (θ : Ordinal.{0}) (i : Set.Iio θ × Keys G) := (G.atKey i.2).act (level G F i.1.val)

theorem level_zero : level G F 0 = F := by rw [level,dif_pos rfl]

theorem level_pos (p : θ ≠ 0) : (level G F θ).fn = derivFamily (lower G F θ) := by
  rw [level,dif_neg p];rfl

theorem level_fp (h : b < θ) (j : Keys G) : (G.atKey j).act (level G F b) ((level G F θ).fn a) = (level G F θ).fn a := by
  rw [level_pos G F h.ne_bot]
  exact derivFamily_fp (f:=lower G F θ) (i:=(⟨b,h⟩,j)) ((G.atKey j).norm _) _

theorem level_fix (h : b < θ) : (level G F b).fn ((level G F θ).fn a) = (level G F θ).fn a :=
  (G.atKey (first G)).fixed _ _ (level_fp G F h (first G))

abbrev slope (θ : Ordinal.{0}) := (level G F θ).fn 0

theorem positive (θ a : Ordinal.{0}) : 0 < (level G F θ).fn a :=
  (opow_pos _ omega0_pos).trans_le ((level G F θ).large a)

theorem slope_strict : StrictMono (slope G F) := by
  intro a b h
  exact ((level G F a).norm.strictMono (positive G F b 0)).trans_eq (level_fix G F h)

theorem slope_normal : Order.IsNormal (slope G F) := by
  refine ⟨slope_strict G F,?_⟩
  intro a ha b hb
  let S := fun j : Set.Iio a => slope G F j.val
  have u : (⨆ j, S j) ≤ b := Ordinal.iSup_le_iff.mpr fun j => hb ⟨j.val,j.property,rfl⟩
  rw [slope,level_pos G F ha.ne_bot,derivFamily_zero]
  refine le_trans (nfpFamily_le_fp (f:=lower G F a) (fun i => ((G.atKey i.2).norm _).monotone) bot_le ?_) u
  rintro ⟨i,k⟩
  letI : Nonempty (Set.Iio a) := ⟨i⟩
  change (G.atKey k).act (level G F i.val) _ ≤ _
  rw [((G.atKey k).norm _).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le_iff.mpr
  intro j
  let t : Set.Iio a := ⟨max (Order.succ i.val) j.val,max_lt (ha.succ_lt i.property) j.property⟩
  have p : i.val < t.val := (Order.lt_succ i.val).trans_le (le_max_left ..)
  have q : S j ≤ S t := (slope_strict G F).monotone (le_max_right ..)
  exact (((G.atKey k).norm _).monotone q).trans ((level_fp G F p k).le.trans (Ordinal.le_iSup S t))


def next (G : Family) : Rule where
  act := slope G
  norm := slope_normal G
  fixed F a h := by
    have p : 0 < a := (positive G F _ _).trans_eq h
    have e := level_fix G F (a:=0) p
    rw [level_zero] at e
    exact (congrArg F.fn h.symm).trans (e.trans h)

def stack (θ : Ordinal.{0}) : Family :=
  ⟨θ,fun i => if _h : i.val < θ then next (stack i.val) else basic⟩
termination_by θ

theorem stack_size (θ : Ordinal.{0}) : (stack θ).size = θ := by rw [stack]

theorem stack_key (h : b < θ) : ∃ i : Keys (stack θ), (stack θ).atKey i = next (stack b) := by
  rw [stack]
  exact ⟨⟨b,h.trans (Order.lt_succ θ)⟩,dif_pos h⟩

theorem stack_cases (i : Keys (stack θ)) : (stack θ).atKey i = basic ∨
    ∃ b < θ, (stack θ).atKey i = next (stack b) := by
  revert i
  rw [stack]
  intro i
  by_cases p : i.val < θ
  · exact .inr ⟨_,p,dif_pos p⟩
  exact .inl (dif_neg p)


variable {B : Brick} {V Y : Diagram} {m : List Diagram} {P : Piece} {F G}

def Controls (P : Piece) (G : Family) := ∀ {B : Brick} {F : Seed}, Bounded B F.fn →
  ∀ {V : Diagram}, 0 < V.length → Path IBLP.D (V ++ B.part V ++ P.rows (V.length+1) (V ++ B.part V).length) →
    ∀ {b}, R V < b → (∀ i, (G.atKey i).act F b = b) →
    R (V ++ B.part V ++ P.rows (V.length+1) (V ++ B.part V).length) ≤ b

theorem Controls.upper (c : Controls P G) (r : Bounded B F.fn) (g : Valid m) :
    Bounded (build P B m) (level G F (mass m)).fn := by
  induction hm : mass m using WellFoundedLT.induction generalizing m with
  | ind d ih =>
    cases m using List.reverseRecOn with
    | nil =>
      subst d
      change Bounded (build P B []) (level G F 0).fn
      rw [level_zero];exact r
    | append_singleton M Y =>
      simp only [Valid,List.forall_mem_append,List.forall_mem_singleton] at g
      have u : mass M < d := by
        rw [←hm,mass_app,mass,mass,add_zero];exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
      intro V a v p ha
      have above := ha.trans_lt ((level G F d).norm.strictMono (Order.lt_succ _))
      change Path IBLP.D (V ++ parts P B V (M++[Y])) at p
      change R (V ++ parts P B V (M++[Y])) ≤ _
      by_cases ny : Y = []
      · subst Y
        have e : V ++ parts P B V (M++[[]]) = V ++ (build P B M).part V ++
            P.rows (V.length+1) (V ++ (build P B M).part V).length := by
          rw [lastPack,pack,List.map_nil,List.append_nil];rfl
        rw [e] at p ⊢
        exact c (ih _ u g.1 rfl) v p above (level_fp G F u)
      rw [expand_lim (sound030.ofPath p) (pack_step P B v g.2 ny p 0).1]
      apply Ordinal.iSup_le_iff.mpr
      intro n
      obtain ⟨j,_,e⟩ := (pack_step P B v g.2 ny p n).2
      have q := p.next (n+2) ((sound030.ofPath p).always _)
      rw [e] at q ⊢
      have w := (mass_down M g.2 ny (n+2) j).trans_eq hm
      have g' : Valid (M ++ List.replicate j (op Y (n+2))) := by
        rw [Valid,List.forall_mem_append,List.forall_mem_replicate]
        exact ⟨g.1,.inr (g.2.next _ ((sound030.ofPath g.2).always _))⟩
      exact (ih _ w g' rfl v q (a:=R V) (level G F _).norm.strictMono.le_apply).trans
        (((level G F _).norm.monotone (Order.succ_le_iff.mpr above)).trans_eq (level_fix G F w))

theorem Controls.crown_upper (c : Controls P G) (reg : Bounded B F.fn) (v : 0 < V.length)
    (p : Path IBLP.D (crown P B V)) : R V < a → slope G F a = a → R (crown P B V) ≤ a := by
  intro base fixed
  have g : Path IBLP.D (stem P B V) := p.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  let s := link P B V r
  have e (n : ℕ) : s.rep (n+1) = V ++ parts P B V [s.rep n] := (s.rep_next n).trans (link_eq r _)
  have path (n : ℕ) : Path IBLP.D (s.rep n) := by
    match n with
    | 0 => exact Path.ofPrefix List.nil_prefix
    | 1 => rw [s.rep_next,show s.rep 0 = [] from rfl,s.join_empty];exact g
    | n+2 => rw [←crown_op p r];exact p.next _ ((sound030.ofPath p).always _)
  have reg' (n : ℕ) : Bounded (build P B [s.rep n]) (level G F (mass [s.rep n])).fn := c.upper reg (by simpa [Valid] using path n)
  have pc (n : ℕ) : Path IBLP.D (V ++ parts P B V [s.rep n]) := (e n) ▸ path (n+1)
  let A := a
  have z : 0 < A := bot_le.trans_lt base
  have fix {a} (h : a < A) : (level G F a).fn A = A :=
    (congrArg (level G F a).fn fixed.symm).trans ((level_fix G F h).trans fixed)
  have pow := base_fixed _ (fix z)
  have o : 1 < A := by
    have t := ((isNormal_opow one_lt_omega0).strictMono z).trans_eq pow
    rwa [opow_zero] at t
  have add := isPrincipal_add_omega0_opow A
  rw [pow] at add
  have bound (n : ℕ) : R (s.rep n) < A := by
    induction n with
    | zero => change R [] < _;rw [rank_empty];exact z
    | succ n ih =>
      rw [e]
      have m : mass [s.rep n] < A := by simpa [mass] using ((isNormal_opow one_lt_omega0).strictMono ih).trans_eq pow
      exact (reg' n v (pc n) (a:=R V) (level G F _).norm.strictMono.le_apply).trans_lt
        (((level G F _).norm.strictMono (add base o)).trans_eq (fix m))
  rw [expand_lim (sound030.ofPath p) (by rw [pivot];decide)]
  exact Ordinal.iSup_le_iff.mpr fun n => (congrArg IBLP.Shift.R (crown_op p r n)).trans_le (bound (n+2)).le

#print axioms Controls.crown_upper
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z : X} {I J S : Finset X}
  {k q j : ℕ}  {C : Env X} {H : Tag W k}

theorem level_approx {G : Family} (p : θ ≠ 0) (h : b < (level G F θ).fn a) :
    ∃ (c : Ordinal.{0}) (l : List (Set.Iio θ × Keys G)), b < l.foldr (lower G F θ) c ∧
      (c = 0 ∨ ∃ r < a, c = (level G F θ).fn r + 1) := by
  rw [level_pos G F p] at h ⊢
  induction a using Ordinal.limitRecOn with
  | zero =>
    rw [derivFamily_zero,lt_nfpFamily_iff] at h
    obtain ⟨l,hl⟩ := h
    exact ⟨_,l,hl,.inl rfl⟩
  | add_one a _ =>
    rw [derivFamily_add_one,lt_nfpFamily_iff] at h
    obtain ⟨l,hl⟩ := h
    exact ⟨_,l,hl,.inr ⟨a,Order.lt_succ _,rfl⟩⟩
  | limit a ha ih =>
    rw [derivFamily_limit _ ha,Ordinal.lt_iSup_iff] at h
    obtain ⟨u,hu⟩ := h
    obtain ⟨c,l,hl,hc⟩ := ih _ u.property hu
    refine ⟨c,l,hl,hc.imp_right ?_⟩
    rintro ⟨r,hr,v⟩
    exact ⟨r,hr.trans u.property,v⟩

def Realize (W : Static L ((· < ·) : X → X → Prop)) {k q : ℕ} (l : L k q) (G : Family) :=
  ∀ {H : Tag W k} {F : Seed}, Converts H F → ∀ θ, Converts (H.push l θ) (level G F θ)

theorem foldFamily {l : L k q} (act : ∀ i, ApplyRule W l (G.atKey i)) (h : Room W C k x z a) (idx : Record H q x I θ)
    (e : W.edge k x z) (b : All W C I) (prev : ∀ β < θ, Converts (H.push l β) (level G F β)) (w : List (Set.Iio θ × Keys G)) :
    Room W C k x z (w.foldr (lower G F θ) a) := by
  induction w with
  | nil => exact h
  | cons β w ih => exact act β.2 ih idx e b β.1 (prev _ β.1.property)

set_option maxHeartbeats 800000 in
theorem realize {l : L k q} (act : ∀ i, ApplyRule W l (G.atKey i)) : Realize W l G := by
  intro H F P θ
  induction θ using WellFoundedLT.induction with
  | ind θ prev =>
    intro x I S a idx s d
    change Record H q x I θ at idx
    by_cases p : θ = 0
    · rw [p,level_zero]
      obtain ⟨A,y,J,rfl,h,_,e,w⟩ := idx
      exact (P h s (fun t ht => ⟨(d _ ht).1, fun _ hr => (d _ ht).2 _ (Finset.mem_union_left _ hr)⟩)).mono
        (Finset.insert_subset_insert _ (Finset.union_subset_union Finset.subset_union_left le_rfl))
    induction a using WellFoundedLT.induction generalizing x I S with
    | ind a ih =>
      obtain ⟨A,r⟩ := idx.support
      rw [Strong] at s ⊢
      obtain ⟨B,h⟩ := s
      let D := insert x (I ∪ S)
      have iD : I ⊆ D := Finset.subset_union_left.trans (Finset.subset_insert ..)
      have sD : S ⊆ D := Finset.subset_union_right.trans (Finset.subset_insert ..)
      have mx : x ∈ D := Finset.mem_insert_self ..
      refine ⟨insert k (insert q (A ∪ B)),fun f c C g b hb => ?_⟩
      have gx := g _ (Finset.mem_image_of_mem f mx)
      have both : A ∪ B ⊆ insert k (insert q (A ∪ B)) :=
        (Finset.subset_insert ..).trans (Finset.subset_insert ..)
      have idx' := r f (c.restrict (Finset.subset_union_left.trans both)
        (Finset.insert_subset_insert _ Finset.subset_union_left))
      have good : All W ((C.guard k (f x)).more (I.image f)) (S.image f) := by
        intro t ht
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
        refine Fits.more.mpr ⟨Fits.guard.mpr ⟨g _ (Finset.mem_image_of_mem _ (sD hu)),c.keep k (by simp) _ mx _ (sD hu) (d u hu).1⟩,?_⟩
        intro v hv0
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hv0
        exact c.inc _ (iD hv) _ (sD hu) ((d u hu).2 _ hv)
      obtain ⟨a',w,hw,base⟩ := level_approx (F:=F) (G:=G) p hb
      have start : ∃ t < a + 1, a' = 0 ∨ ∃ u < a, t = u + 1 ∧ a' = (level G F θ).fn u + 1 := by
        rcases base with h|⟨u,hu,h⟩
        · exact ⟨0,bot_le.trans_lt (Order.lt_succ a),.inl h⟩
        exact ⟨u+1,Order.succ_lt_succ hu,.inr ⟨u,hu,rfl,h⟩⟩
      obtain ⟨t,ht0,start'⟩ := start
      obtain ⟨z,⟨y,hy,zy⟩,v,U,u,bz,sU⟩ :=
        h f (c.restrict (Finset.subset_union_right.trans both) sD) _ good t ht0
      obtain ⟨vz,iz⟩ := Fits.more.mp v
      have ez := (Fits.guard.mp vz).2
      have eu (y) (hy : y ∈ U) := Fits.more.mp (u y hy)
      have arg (y) (hy : y ∈ U) := And.intro ((Fits.guard.mp (eu y hy).1).2) (eu y hy).2
      have gi : All W C (I.image f) := fun y hy => g _ (Finset.image_mono f iD hy)
      have room : Room W C k (f x) z a' := by
        rcases start' with h|⟨t,ht,rfl,h⟩
        · rw [h];exact .start ez
        rw [h]
        apply Room.succ ez (ih t ht sU arg idx') (positive ..) _ (Finset.forall_mem_union.mpr ⟨iz,bz⟩)
        · exact Finset.forall_mem_union.mpr ⟨gi,fun y hy => (Fits.guard.mp (eu y hy).1).1⟩
        exact Finset.forall_mem_union.mpr ⟨fun y hy => idx'.edge l _ hy,fun y hy => (arg y hy).1⟩
      obtain ⟨T,t',bt,sT⟩ := foldFamily act room idx' ez gi prev w C ⟨gx,fun _ h _ => h⟩
      exact ⟨z,⟨y,Finset.image_mono f sD hy,zy⟩,(Fits.guard.mp vz).1,T,t',bt,sT.down (hw.trans (Order.lt_succ _)).le⟩


variable [IsWellOrder ℕ L]

theorem perform {v : X} {D : Env X} {l : L k q} (real : Realize W l G) (f : Converts H F)
    (h : Room W C k x z a) (e : W.edge k x z) (g : Extends W C D k x)
    (u : L q j) (xt : ∃ t, W.edge j x t)
    (w : H.ok v J) (p : All W D (insert v J)) (vx : W.edge q v x) (bj : Below J x) :
    ∃ A, All W D A ∧ Below A z ∧ Strong W A (slope G F a + 1) := by
  have m := _root_.trans l u
  obtain ⟨t,ht⟩ := xt
  obtain ⟨y,dy,yx⟩ := send ht m (Fits.more.mpr ⟨Fits.guard.mpr ⟨g.1,vx⟩,bj⟩)
  obtain ⟨dy',jy⟩ := Fits.more.mp dy
  obtain ⟨gy,vy⟩ := Fits.guard.mp dy'
  obtain ⟨T,d,bz,s⟩ := h _ (g.after yx (I:=∅) (by simp [Below]))
  have arg := fun t ht => Fits.guard.mp (Fits.more.mp (d t ht)).1
  have all : All W D (insert v (J ∪ insert y T)) := by
    rw [←Finset.insert_union]
    exact Finset.forall_mem_union.mpr ⟨p,(Finset.forall_mem_insert ..).mpr ⟨gy,fun _ ht => (arg _ ht).1⟩⟩
  obtain ⟨a',U,good,av,bu,idx'⟩ := twice w jy vy (J:=T) ⟨s,fun _ ht => (arg _ ht).2⟩ l all (W.trans yx e) bz
  have tail : ∀ t ∈ ({v} : Finset X), W.edge k a' t ∧ Below U t := by simpa using And.intro av bu
  have v0 : Strong W {v} (0+1) := by rw [zero_add];exact .one
  have out := real f _ idx' v0 tail
  have aU : All W D (insert a' (U ∪ {v})) := by
    rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨good,by simpa [All] using p _ (Finset.mem_insert_self ..)⟩
  have vz := W.trans (W.weaken vx l) e
  obtain ⟨A,dA,tA,sA⟩ := grow (W.trans av vz) out (positive ..)
    (Finset.forall_mem_union.mpr ⟨idx'.edge l,by simpa⟩)
    (Finset.forall_mem_union.mpr ⟨fun t ht => (bu _ ht).trans (W.valid vz),by simpa [Below] using W.valid vz⟩) aU
  exact ⟨A,dA,tA,sA.down (Order.lt_succ _).le⟩

theorem next_apply {l : L k q} (u : L q j) (a : Realize W l G) :
    ApplyRule W (_root_.trans l u) (next G) := by
  intro H F C x z I θ b h idx e w β f D g
  have r : All W D (insert x I) := (Finset.forall_mem_insert ..).mpr
    ⟨g.1,fun t ht => g.2 _ (w _ ht) (idx.edge (_root_.trans l u) _ ht)⟩
  obtain ⟨v,J,p,vx,bj,t⟩ := idx.reduce u r β
  apply perform a f h e g u _ t p vx bj
  obtain ⟨_,y,_,_,_,_,e,_⟩ := idx
  exact ⟨y,e⟩

theorem stack_realize (l : L k q) (h : typein L k + (θ+1) ≤ typein L q) : Realize W l (stack θ) := by
  induction θ using WellFoundedLT.induction generalizing q with
  | ind θ ih =>
    apply realize
    intro i
    rcases stack_cases i with e|⟨d,hd,e⟩
    · rw [e];exact basic_apply l
    rw [e]
    have u := (add_lt_add_right (Order.succ_lt_succ hd) (typein L k)).trans_le h
    obtain ⟨j,hj⟩ := typein_surj L (u.trans (typein_lt_type _ _))
    have jk : L k j := (typein_lt_typein L).mp ((lt_add_of_pos_right _ (Order.bot_lt_succ d)).trans_eq hj.symm)
    exact @next_apply (stack d) X _ L W k j q _ jk ((typein_lt_typein L).mp (hj.trans_lt u)) (ih _ hd jk hj.ge)

omit [IsWellOrder ℕ L] in
theorem slope_pos (F : Seed) (a : Ordinal.{0}) : 0 < deriv (slope G F) a :=
  (positive G F _ _).trans_eq (deriv_fp (slope_normal G F) a)

def climbSeed (G : Family) (F : Seed) : Seed where
  fn := deriv (slope G F)
  norm := isNormal_deriv _
  large a := by
    let A := deriv (slope G F) a
    have h := deriv_fp (slope_normal G F) a
    have f := level_fix G F (a:=0) (slope_pos (G:=G) F a)
    have eq : (level G F 0).fn A = A :=
      (congrArg (level G F 0).fn h.symm).trans (f.trans h)
    exact ((isNormal_opow one_lt_omega0).monotone (isNormal_deriv _).strictMono.le_apply).trans_eq
      (base_fixed _ eq)


omit [IsWellOrder ℕ L] in
theorem slope_approx (F : Seed) (h : b < deriv (slope G F) a) :
    ∃ c n, b < (slope G F)^[n] c ∧ (c = 0 ∨ ∃ u < a, c = deriv (slope G F) u + 1) := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    rw [deriv_zero_right,lt_nfp_iff] at h
    obtain ⟨n,hn⟩ := h;exact ⟨_,_,hn,.inl rfl⟩
  | add_one a _ =>
    rw [deriv_add_one,lt_nfp_iff] at h
    obtain ⟨n,hn⟩ := h;exact ⟨_,_,hn,.inr ⟨a,Order.lt_succ _,rfl⟩⟩
  | limit a ha ih =>
    rw [deriv_limit _ ha,Ordinal.lt_iSup_iff] at h
    obtain ⟨i,hi⟩ := h
    obtain ⟨c,n,hc,h'⟩ := ih _ i.property hi
    refine ⟨c,n,hc,h'.imp_right ?_⟩
    rintro ⟨u,hu,r⟩
    exact ⟨u,hu.trans i.property,r⟩

theorem pay_climb (p : Pays W k F) {l : L k q} (real : Realize W l G) (u : L q j) : Pays W j (climbSeed G F) := by
  intro x S a s e
  change Strong W (insert x S) (deriv (slope G F) a)
  induction a using WellFoundedLT.induction generalizing x S with
  | ind a ih =>
    obtain ⟨K,d⟩ := s.support
    rw [Strong]
    refine ⟨insert j K,fun f c C g b hb => ?_⟩
    rw [Finset.image_insert] at g ⊢
    have fx := g _ (Finset.mem_insert_self ..)
    have good : All W (C.guard j (f x)) (S.image f) := by
      intro y hy
      refine Fits.guard.mpr ⟨g _ (Finset.mem_insert_of_mem hy),?_⟩
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
      exact c.keep _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem ht) (e t ht)
    obtain ⟨a',n,hn,base⟩ := slope_approx F hb
    have start : ∃ r < a + 1, a' = 0 ∨ ∃ v < a, r = v + 1 ∧ a' = deriv (slope G F) v + 1 := by
      rcases base with h0|⟨r,hr,h0⟩
      · exact ⟨0,bot_le.trans_lt (Order.lt_succ a),.inl h0⟩
      exact ⟨r+1,Order.succ_lt_succ hr,.inr ⟨r,hr,rfl,h0⟩⟩
    obtain ⟨r,hr,b0⟩ := start
    obtain ⟨z,⟨y,hy,zy⟩,v,U,g',bz,sU⟩ := (d f (c.restrict (Finset.subset_insert ..)
      (Finset.subset_insert ..))).step good hr
    have ex := (Fits.guard.mp v).2
    have eu := fun t ht => (Fits.guard.mp (g' t ht)).2
    have supply : Room W C k (f x) z a' := by
      rcases b0 with h0|⟨i,hi,rfl,h0⟩
      · rw [h0];exact .start (W.weaken ex (_root_.trans l u))
      rw [h0]
      exact .succ (W.weaken ex (_root_.trans l u)) (ih i hi sU eu) (slope_pos ..) (fun t ht => W.weaken (eu _ ht) (_root_.trans l u)) bz (fun t ht => (Fits.guard.mp (g' t ht)).1)
    have it (m : ℕ) : Room W C k (f x) z ((slope G F)^[m] a') := by
      induction m with
      | zero => exact supply
      | succ m im =>
        rw [Function.iterate_succ_apply']
        intro D g
        obtain ⟨v,d,vx⟩ := send ex u g.1
        exact perform real p.empty im (W.weaken ex (_root_.trans l u)) g u ⟨_,ex⟩ (v:=v) (J:=∅)
          rfl (by simpa [All]) vx (by simp [Below])
    obtain ⟨A,o,t,w⟩ := it n C ⟨fx,fun _ h _ => h⟩
    exact ⟨z,⟨y,Finset.mem_insert_of_mem hy,zy⟩,(Fits.guard.mp v).1,A,o,t,
      w.down (hn.trans (Order.lt_succ _)).le⟩

theorem static_level {Y : Type} {R : Y → Y → Prop} [w : IsWellOrder Y R] (W : Static L R)
    (ha : (ω+(θ+1)+1)+(a+1)+1 < type L) : (climbSeed (stack θ) epsilon).fn a ≤ type R := by
  letI o := IsWellOrder.linearOrder R
  letI wf : WellFoundedLT Y := ⟨w.wf⟩
  obtain ⟨r,hr⟩ := typein_surj L ha
  have hi : (ω+(θ+1)+1)+(a+1) < typein L r := (Order.lt_succ _).trans_eq hr.symm
  obtain ⟨q,hq⟩ := typein_surj L (hi.trans (typein_lt_type _ _))
  have qr := (typein_lt_typein L).mp (hq.trans_lt hi)
  have small : (ω+(θ+1)+1) < typein L q := (lt_add_of_pos_right _ (Order.bot_lt_succ a)).trans_eq hq.symm
  obtain ⟨k,hk⟩ := typein_surj L (small.trans (typein_lt_type _ _))
  let C : Env Y := ⟨∅,∅,by simp⟩
  obtain ⟨u,v,_,_,uv,vp⟩ := pair (W.initial r) qr (C:=C) (by simp [Fits,C])
  have s := height vp (show a+1 ≤ typein L q from le_add_self.trans_eq hq.symm)
  have l := (typein_lt_typein L).mp (hk.trans_lt small)
  have gap : ω+(θ+1) < typein L k := (Order.lt_succ _).trans_eq hk.symm
  obtain ⟨i,hi'⟩ := typein_surj L (gap.trans (typein_lt_type _ _))
  have ik := (typein_lt_typein L).mp (hi'.trans_lt gap)
  have sn (n : ℕ) : (n : Ordinal.{0}) < typein L i := (natCast_lt_omega0 n).trans_le (le_self_add.trans_eq hi'.symm)
  choose d hd using fun n => typein_surj L ((sn n).trans (typein_lt_type _ _))
  let I : Beyond.Levels L := ⟨d,fun n => (typein_lt_typein L).mp (by rw [hd,hd];simp)⟩
  have di := (typein_lt_typein L).mp ((hd 2).trans_lt (sn 2))
  have space : typein L (d 2) + (θ+1) ≤ typein L i := by
    rw [hd,hi'];exact add_le_add_left (natCast_lt_omega0 _).le _
  exact (pay_climb (F:=epsilon) (pay_fn I 0) (stack_realize di space) ik (x:=u) s (by simp [W.weaken uv l,W.weaken (W.trans uv vp) l])).bound
    (C:=C) (by simp [All,Fits,C]) (fun _ _ => typein_lt_type R _)

theorem level_lt (hθ : θ < type Before) (ha : a < type Before) :
    (climbSeed (stack θ) epsilon).fn a < type Before := by
  have o := one_lt_omega0.trans Tower.omega_lt
  have l := delta_add (delta_add (delta_add (delta_add Tower.omega_lt (delta_add (hθ.trans_eq native_delta) o)) o)
    (delta_add (ha.trans_eq native_delta) o)) o
  obtain ⟨n,hn⟩ := Tower.exists_gt l
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  exact ((static_level (Fair.witness (Tower.rel n)) hn).trans_lt (Tower.below (n+1))).trans_eq native_delta.symm


#print axioms level_lt
end
end OrdinalBridge.TbmsLower.Higher.Multi
