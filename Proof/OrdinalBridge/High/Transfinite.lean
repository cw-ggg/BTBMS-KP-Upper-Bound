import OrdinalBridge.High.Address

/-! Transfinite indices for the paired rows. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher
open Ordinal TBMS.PTO
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x z : X} {I S : Finset X}
  {k q j : ℕ} {θ a : Ordinal.{0}} {C : Env X} {F : Seed}

variable {b : Ordinal.{0}}

theorem level_approx {G : Rule} (p : θ ≠ 0) (h : b < (level G F θ).fn a) :
    ∃ (c : Ordinal.{0}) (l : List (Set.Iio θ)), b < l.foldr (lower G F θ) c ∧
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

theorem pay_step (hθ : θ ≠ 0)
    (p : ∀ β < θ, ∃ k q, Pays W k (level diagonal F β) ∧ L k q ∧ L q j) :
    Pays W j (level diagonal F θ) := by
  intro x S a s e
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
    obtain ⟨a',n,hn,base⟩ := level_approx hθ hb
    have start : ∃ r < a + 1, a' = 0 ∨ ∃ v < a, r = v + 1 ∧ a' = (level diagonal F θ).fn v + 1 := by
      rcases base with h0|⟨r,hr,h0⟩
      · exact ⟨0,bot_le.trans_lt (Order.lt_succ a),.inl h0⟩
      exact ⟨r+1,Order.succ_lt_succ hr,.inr ⟨r,hr,rfl,h0⟩⟩
    obtain ⟨r,hr,b0⟩ := start
    obtain ⟨z,⟨y,hy,zy⟩,v,U,g',bz,sU⟩ := (d f (c.restrict (Finset.subset_insert ..)
      (Finset.subset_insert ..))).step good hr
    have ex := (Fits.guard.mp v).2
    have eu := fun t ht => (Fits.guard.mp (g' t ht)).2
    have supply : Room W C j (f x) z a' := by
      rcases b0 with h0|⟨i,hi,rfl,h0⟩
      · rw [h0];exact .start ex
      rw [h0]
      exact .succ ex (ih i hi sU eu) (positive ..) eu bz (fun t ht => (Fits.guard.mp (g' t ht)).1)
    have it (w : List (Set.Iio θ)) : Room W C j (f x) z (w.foldr (lower diagonal F θ) a') := by
      induction w with
      | nil => exact supply
      | cons i w iw =>
        obtain ⟨k,q,t,l,u⟩ := p _ i.property
        exact iw.diagonal ex t l u
    obtain ⟨A,o,t,w⟩ := it n C ⟨fx,fun _ h _ => h⟩
    exact ⟨z,⟨y,Finset.mem_insert_of_mem hy,zy⟩,(Fits.guard.mp v).1,A,o,t,
      w.down (hn.trans (Order.lt_succ _)).le⟩

variable [IsWellOrder ℕ L]

theorem pay_level (h : ω*(θ+1) ≤ typein L j) : Pays W j (level diagonal epsilon θ) := by
  induction θ using WellFoundedLT.induction generalizing j with
  | ind θ ih =>
    by_cases p : θ = 0
    · subst θ
      rw [level_zero]
      rw [zero_add,mul_one] at h
      choose i hi using fun n => typein_surj L (((natCast_lt_omega0 n).trans_le h).trans (typein_lt_type _ _))
      let I : Beyond.Levels L := ⟨i,fun n => (typein_lt_typein L).mp (by rw [hi,hi];simp)⟩
      intro s e
      have l : L (I.i (2*(0+1))) j := (typein_lt_typein L).mp ((hi _).trans_lt ((natCast_lt_omega0 _).trans_le h))
      exact pay_fn I 0 s (fun t ht => W.weaken (e t ht) l)
    apply pay_step p
    intro β hb
    have hβ := mul_le_mul_of_nonneg_left (Order.succ_le_iff.mpr hb) (show (0 : Ordinal.{0}) ≤ ω from bot_le)
    have r : ω*θ+1 < typein L j := (add_lt_add_right one_lt_omega0 _).trans_le (by rwa [mul_add_one] at h)
    obtain ⟨q,hq⟩ := typein_surj L (r.trans (typein_lt_type _ _))
    have v : ω*θ < typein L q := (Order.lt_succ _).trans_eq hq.symm
    obtain ⟨k,hk⟩ := typein_surj L (v.trans (typein_lt_type _ _))
    exact ⟨k,q,ih _ hb (hβ.trans_eq hk.symm),(typein_lt_typein L).mp (hk.trans_lt v),
      (typein_lt_typein L).mp (hq.trans_lt r)⟩

theorem static_level {Y : Type} {R : Y → Y → Prop} [w : IsWellOrder Y R] (W : Static L R)
    (ha : ω*(θ+1)+(a+1)+1 < type L) : (level diagonal epsilon θ).fn a ≤ type R := by
  letI o := IsWellOrder.linearOrder R
  letI wf : WellFoundedLT Y := ⟨w.wf⟩
  obtain ⟨r,hr⟩ := typein_surj L ha
  have hi : ω*(θ+1)+(a+1) < typein L r := (Order.lt_succ _).trans_eq hr.symm
  obtain ⟨q,hq⟩ := typein_surj L (hi.trans (typein_lt_type _ _))
  have qr := (typein_lt_typein L).mp (hq.trans_lt hi)
  have small : ω*(θ+1) < typein L q := (lt_add_of_pos_right _ (Order.bot_lt_succ a)).trans_eq hq.symm
  obtain ⟨k,hk⟩ := typein_surj L (small.trans (typein_lt_type _ _))
  let C : Env Y := ⟨∅,∅,by simp⟩
  obtain ⟨u,v,_,_,uv,vp⟩ := pair (W.initial r) qr (C:=C) (by simp [Fits,C])
  have s := height vp (show a+1 ≤ typein L q from le_add_self.trans_eq hq.symm)
  have l := (typein_lt_typein L).mp (hk.trans_lt small)
  exact (pay_level hk.ge (x:=u) s (by simp [W.weaken uv l,W.weaken (W.trans uv vp) l])).bound
    (C:=C) (by simp [All,Fits,C]) (fun _ _ => typein_lt_type R _)

theorem level_lt (hθ : θ < type Before) (ha : a < type Before) :
    (level diagonal epsilon θ).fn a < type Before := by
  have o := one_lt_omega0.trans Tower.omega_lt
  have m := isPrincipal_mul_omega0_opow_opow Tower.delta
  rw [Tower.fixed,Tower.fixed] at m
  have l := delta_add (delta_add (m Tower.omega_lt (delta_add (hθ.trans_eq native_delta) o))
    (delta_add (ha.trans_eq native_delta) o)) o
  obtain ⟨n,hn⟩ := Tower.exists_gt l
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  exact ((static_level (Fair.witness (Tower.rel n)) hn).trans_lt (Tower.below (n+1))).trans_eq native_delta.symm

#print axioms level_lt

open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR OneY.PairPTO
open Beyond (Brick Valid)

variable {P : Piece} {B : Brick} {G : Rule} {V Y : Diagram} {m : List Diagram}

/-- Exact rank of any nonempty list of decorated pieces. -/
theorem Controls.precise (c : Controls P G) (r : Regular B F) (g : Valid (m++[Y]))
    (v : 0 < V.length) (p : Path IBLP.D (V ++ parts P B V (m++[Y]))) :
    R (V ++ parts P B V (m++[Y])) = nfpFamily (lower G F (mass (m++[Y]))) (R V+1) := by
  let d := mass (m++[Y])
  let A := nfpFamily (lower G F d) (R V+1)
  have u : mass m < d := by
    unfold d;rw [mass_app,mass,mass,add_zero];exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  have above : R V < A := Order.succ_le_iff.mp (le_nfpFamily _ _)
  have fixed {b} (l : b < d) : G.act (level G F b) A = A :=
    nfpFamily_fp (f:=lower G F d) (i:=⟨b,l⟩) (G.norm _) _
  obtain ⟨a,ha⟩ := (c.regular r g).mem v p
  refine le_antisymm ?_ (nfpFamily_le_fp (fun i => (G.norm _).monotone)
    (Order.succ_le_iff.mpr (strict P B p)) ?_)
  · simp only [Valid,List.forall_mem_append,List.forall_mem_singleton] at g
    by_cases ny : Y = []
    · subst Y
      have e : V ++ parts P B V (m++[[]]) = V ++ (build P B m).part V ++
          P.rows (V.length+1) (V ++ (build P B m).part V).length := by
        rw [lastPack,pack,List.map_nil,List.append_nil];rfl
      rw [e] at p ⊢
      rw [c (c.regular r g.1) v p]
      exact nfp_le_fp (G.norm _).monotone (le_nfpFamily _ _) (fixed u).le
    rw [expand_lim (sound030.ofPath p) (pack_step P B v g.2 ny p 0).1]
    apply Ordinal.iSup_le_iff.mpr
    intro n
    obtain ⟨j,_,e⟩ := (pack_step P B v g.2 ny p n).2
    have q := p.next (n+2) ((sound030.ofPath p).always _)
    rw [e] at q ⊢
    have w := mass_down m g.2 ny (n+2) j
    have g' : Valid (m ++ List.replicate j (op Y (n+2))) := by
      rw [Valid,List.forall_mem_append,List.forall_mem_replicate]
      exact ⟨g.1,.inr (g.2.next _ ((sound030.ofPath g.2).always _))⟩
    exact ((c.regular r g').bound v q (a:=R V) (level G F _).norm.strictMono.le_apply).trans
      (((level G F _).norm.monotone (Order.succ_le_iff.mpr above)).trans_eq (G.fixed _ _ (fixed w)))
  intro i
  exact ((congrArg (G.act (level G F i.val)) ha.symm).trans ((level_fp G F i.property).trans ha)).le

def iterateRank (a : Ordinal.{0}) := nfpFamily (lower diagonal epsilon (ω ^ a)) (R (fromLimit 0 [1])+1)

theorem iterate_lt (h : a < type Before) : iterateRank a < type Before := by
  have l : R (fromLimit 0 [1]) < type Before := by rw [from01];exact YNext.one.trans_lt strict_bounds.1
  have b := (delta_add (l.trans_eq native_delta) (one_lt_omega0.trans Tower.omega_lt)).trans_eq native_delta.symm
  have u := ((isNormal_opow one_lt_omega0).strictMono (h.trans_eq native_delta)).trans_eq Tower.fixed
  exact lt_of_le_of_lt (nfpFamily_le_fp (fun i => (diagonal.norm _).monotone)
    (level diagonal epsilon _).norm.strictMono.le_apply (fun i => (level_fp diagonal epsilon i.property).le))
    (level_lt (u.trans_eq native_delta.symm) b)

theorem child_formula (n : ℕ) : R (op controller (n+2)) = iterateRank^[n+2] 0 := by
  have p := controller_path
  rw [controller_address] at p ⊢
  have g : Path IBLP.D (stem double base four) := p.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  let s := link double base four r
  have path (i : ℕ) : Path IBLP.D (s.rep i) := by
    match i with
    | 0 => exact Path.ofPrefix List.nil_prefix
    | 1 => rw [s.rep_next,show s.rep 0 = [] from rfl,s.join_empty];exact g
    | i+2 => rw [←crown_op p r];exact p.next _ ((sound030.ofPath p).always _)
  have form (i : ℕ) : R (s.rep i) = iterateRank^[i] 0 := by
    induction i with
    | zero => exact rank_empty
    | succ i ih =>
      have t := path (i+1)
      have e : s.rep (i+1) = four ++ parts double base four ([]++[s.rep i]) := (s.rep_next i).trans (link_eq r _)
      rw [e] at t ⊢
      rw [double_control.precise base_regular (by simpa [Valid] using path i) (by decide) t,
        Function.iterate_succ_apply',←ih,iterateRank,from01]
      exact congrArg (fun d => nfpFamily (lower diagonal epsilon d) (R four + 1)) (by simp [mass])
  rw [crown_op p r];exact form _

theorem child_lt (n : ℕ) : R (op controller (n+2)) < type Before := by
  rw [child_formula]
  have aux (i : ℕ) : iterateRank^[i] 0 < type Before := by
    induction i with
    | zero => exact bot_le.trans_lt strict_bounds.1
    | succ i ih => rw [Function.iterate_succ_apply'];exact iterate_lt ih
  exact aux _

theorem controller_le : R controller ≤ type Before := by
  have e : 0 < (active controller).pivot := by rw [controller_address,pivot];decide
  rw [expand_lim (sound030.ofPath controller_path) e]
  exact Ordinal.iSup_le_iff.mpr fun i => (child_lt i).le

#print axioms Controls.precise
#print axioms child_formula
#print axioms child_lt
#print axioms controller_le

theorem child_length (n : ℕ) : (op controller (n+2)).length = (n+2)*7 := by
  have p := controller_path
  rw [controller_address] at p ⊢
  have g : Path IBLP.D (stem double base four) := p.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  let s := link double base four r
  have aux (i : ℕ) : (s.rep i).length = i*7 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [s.rep_next,Link.join,List.length_append,List.length_map,ih,show s.first.length = 7 from rfl]
      omega
  rw [crown_op p r];exact aux _

theorem child_strict (n : ℕ) : R (op controller (n+2)) < R (op controller (n+3)) := by
  have s := sound030.ofPath controller_path
  apply proper_lt (s.next _) (s.nested (by omega))
  intro e
  have h := congrArg List.length e
  rw [child_length n,child_length (n+1)] at h
  omega

theorem limit_child : R limitPair < R (op controller 2) := by
  have s := sound030.ofPath controller_path
  change R (op controller 1) < _
  apply proper_lt (s.next _) (s.nested (by decide))
  intro e
  have h := congrArg List.length e
  change limitPair.length = _ at h
  rw [limit_address,child_length 0] at h
  exact (by decide : (loop four).length ≠ (0+2)*7) h

#print axioms child_length
#print axioms child_strict
#print axioms limit_child
end
end OrdinalBridge.TbmsLower.Higher
