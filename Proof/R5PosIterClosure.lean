import R5PosIterBound
/-! 普通全型对 ε 数枚举封闭，且自身为该枚举的不动点。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
namespace R5Pos.Iter
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
open OneY.PairPTO
variable {x b y h : Expr} {c : Column} {n v : ℕ} {f : Focus}

noncomputable def eps : Ordinal.{0} → Ordinal.{0} := Ordinal.deriv (fun x => ω ^ x)

theorem normal : Order.IsNormal eps := Ordinal.isNormal_deriv _
theorem eps_fixed (a) : ω ^ eps a = eps a := Ordinal.deriv_fp (Ordinal.isNormal_opow Ordinal.one_lt_omega0) a
theorem eps_succ (a) : eps (Order.succ a) = epsilonAbove (eps a) := Ordinal.deriv_succ _ a

theorem eps_zero {a : Ordinal.{0}} : eps 0 ≤ epsilonAbove a := by
  rw [eps,Ordinal.deriv_zero_right]
  exact Ordinal.nfp_le_fp (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.monotone bot_le
    (epsilonAbove_fixed a).le

theorem eps_pos (a) : 0 < eps a := by
  rw [←eps_fixed a];exact Ordinal.opow_pos _ Ordinal.omega0_pos

theorem solid (x : Expr) (s : Solid b) : Solid (image b x) := by
  obtain ⟨h,rfl,u⟩ := s
  refine ⟨h.append (sh (dress x)),?_,?_⟩
  · apply cols_inj
    rw [image,Expr.columns_append,Expr.columns_append,Expr.columns_append,List.append_assoc,Expr.columns_append]
  intro c m
  rw [Expr.columns_append] at m
  rcases List.mem_append.mp m with t|t
  · exact u c t
  rw [sh,raised_columns,dressed] at t
  obtain ⟨d,m0,rfl⟩ := List.mem_map.mp t
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp m0
  cases u <;> simp [dc,head,sc,raiseColumn]

theorem bottom (w : GlobalWO) (n : ℕ) (z : BTBMS.Std) (e : (source n).columns <+: (enc z.val).columns) : eps 0 ≤ rk w z := by
  letI := w
  let a := point (n+2)
  have h : enc a.val = limitChild (n+3) := enc_seed (n+3)
  have l : 0 < rk w a := bot_le.trans_lt (show rk w (point 0) < rk w a from
    (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr (seed_strict (by omega : 1<n+3)))
  obtain ⟨b,t,u⟩ := pair_bound (k:=0) w a (by rw [h];exact solid_row (n+1) 0) l (by rw [h];rfl)
    (by rw [h];exact pair_std _)
  apply eps_zero.trans (u.trans _)
  apply path_le;apply R4Prefix.columns (generated_of_std z.property)
  rw [t,h];exact (List.prefix_append ..).trans e

theorem enumerate (w : GlobalWO) {k : ℕ} (len : b.columns.length = k*2+4)
    (s0 : Solid b) (pre : (source n).columns <+: b.columns) (x z : BTBMS.Std)
    (eq : enc z.val = place k b (enc x.val)) : eps (rk w x) ≤ rk w z := by
  letI := w
  induction x using w.wf.induction generalizing z with
  | h x ih =>
    have gx := generated_of_std x.property
    have gz := generated_of_std z.property
    rw [eq] at gz
    cases e : enc x.val with
    | nil =>
      have zero : rk w x = 0 := by
        apply nonpos_iff_eq_zero.mp
        apply le_of_not_gt;intro d
        obtain ⟨y,u⟩ := Ordinal.typein_surj BTBMS.Std.lt (d.trans (Ordinal.typein_lt_type _ x))
        have l : y.val < x.val := (Ordinal.typein_lt_typein BTBMS.Std.lt).mp (u.trans_lt d)
        obtain ⟨_,_,_,_,a⟩ := cofinal_raw (generated_of_std y.property) gx ((lt_iff _ _).mpr l)
        rw [e] at a
        rename_i q t f _
        rw [e,Raw.fs,run] at f
        cases f;exact irrefl _ a
      rw [e] at eq
      rw [zero];exact bottom w n z (by rw [eq];exact pre)
    | snoc a c =>
      have nx : enc x.val ≠ .nil := by rw [e];simp
      cases c with
      | nil =>
        obtain ⟨y,hy⟩ := children x 0
        have ey : enc x.val = (enc y.val).snoc .nil := by rw [e,Raw.fs,run] at hy;rw [e,Option.some.inj hy]
        have l : y.val < x.val := (lt_iff _ _).mp (fs_lt gx nx hy)
        rw [ey,place,image,raise,ds,sh,raise,Expr.append_snoc] at gz eq
        have g : Generated (place k b (enc y.val)) := generated gz (Archive.atom gz
          (.columns (by rw [Expr.columns];exact List.prefix_append ..)))
        obtain ⟨v,h,t⟩ := (generated_iff _).mp g
        have bd := ih y l ⟨v,h⟩ t
        have u := marker w ⟨v,h⟩ z (by change Solid (enc v);rw [t];exact solid _ s0)
          ((eps_pos _).trans_le bd) (n:=n) (x:=Expr.ofColumns ((enc v).columns.drop 4)) (by
            change enc v = _
            have q : (source n).columns <+: (enc v).columns := by
              rw [t,place,image,Expr.columns_append];exact pre.trans (List.prefix_append ..)
            apply cols_inj;rw [Expr.columns_append,TBMSY.Band.list_columns,List.prefix_iff_eq_take.mp q];exact (List.take_append_drop 4 _).symm)
          (by change enc z.val = mark 3 (enc v);rw [t];exact eq)
        apply (normal.strictMono.monotone (succ_le w x y ey)).trans
        rw [eps_succ];exact (above_mono bd).trans u
      | snoc c v h =>
        choose s q using children x
        rw [limit_eq w x e s q,normal.map_iSup Ordinal.bddAbove_of_small]
        apply Ordinal.iSup_le
        intro j
        have l : (s j).val < x.val := (lt_iff _ _).mp (fs_lt gx nx (q j))
        have d := q j
        rw [e] at d gx gz eq
        have u := step len gx d
        obtain ⟨y,r,t⟩ := (generated_iff _).mp (hit gz u)
        exact (ih (s j) l ⟨y,r⟩ t).trans (path_le w _ _ (by
          change Path (enc y) _;rw [t,eq]; exact .single ⟨by rw [place,image,raise,ds,sh,raise,Expr.append_snoc];simp,j,u⟩))

theorem source_solid (n : ℕ) : Solid (source n) := by
  let h := ((pair (single (head 1 (stair 2 (n+2))))).snoc (head 3 (stair 4 1)))
  refine ⟨h,rfl,?_⟩
  intro c t
  simp [h,pair,single,Expr.columns,head] at t
  rcases t with rfl|rfl|rfl <;> simp

theorem closed (w : GlobalWO) {a : Ordinal.{0}} (ha : a < B w) : eps a < B w := by
  letI := w
  obtain ⟨n,h⟩ := large w ha
  have l : rk w (point (n+1)) < rk w (point (n+2)) :=
    (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr (seed_strict (by omega : n+2<n+3))
  obtain ⟨z,g,t⟩ := (generated_iff _).mp (initial n)
  have f := enumerate (k:=0) (n:=n) w rfl (source_solid n) (List.prefix_refl _) (point (n+2)) ⟨z,g⟩ (by rw [show enc (point (n+2)).val = limitChild (n+3) from enc_seed (n+3),place,Nat.zero_mul,fixed0];exact t)
  exact (normal.strictMono (h.trans l)).trans (f.trans_lt (Ordinal.typein_lt_type _ _))

theorem fixed (w : GlobalWO) : eps (B w) = B w := by
  letI := w
  have e : B w = ⨆ n : ℕ, rk w (point (n+1)) := by
    apply le_antisymm
    · apply le_of_forall_lt
      intro a ha
      obtain ⟨n,h⟩ := large w ha
      exact h.trans_le (Ordinal.le_iSup _ n)
    exact Ordinal.iSup_le (fun n => (Ordinal.typein_lt_type _ _).le)
  apply le_antisymm _ (normal.strictMono.le_apply)
  conv => lhs;rhs; rw [e]
  rw [normal.map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun n => (closed w (Ordinal.typein_lt_type _ _)).le

#print axioms enumerate
#print axioms closed
#print axioms fixed
end R5Pos.Iter
