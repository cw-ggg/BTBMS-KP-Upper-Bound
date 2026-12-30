import R5PosDeepRep
/-! 外层空列替换实现普通全型的指数封闭。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace R5Pos.Deep
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope
variable {x a b y h : Expr} {c d : Column} {i r n k s t j : ℕ} {A T : Stack} {f : Focus}
open R4Validity R5AdmissibleDomain Tower
open scoped Ordinal

theorem children (x : BTBMS.Std) (n : ℕ) : ∃ y : BTBMS.Std, Raw.fs (enc x.val) n = some (enc y.val) := by
  have g := generated_of_std x.property
  obtain ⟨y,h⟩ := all_indices _ g n
  obtain ⟨b,k,rfl⟩ := (generated_iff _).mp (hit g h)
  exact ⟨⟨b,k⟩,h⟩

theorem limit_eq (w : GlobalWO) (x : BTBMS.Std) {v : ℕ} (e : enc x.val = a.snoc (c.snoc v h))
    (s : ℕ → BTBMS.Std) (g : ∀ n, Raw.fs (enc x.val) n = some (enc (s n).val)) :
    rk w x = ⨆ n, rk w (s n) := by
  letI := w
  have gx := generated_of_std x.property
  have nx : enc x.val ≠ .nil := by rw [e];simp
  have live : x.val.cols.getLast? ≠ some [] := by
    intro l
    have q := congrArg List.getLast? (R4Validity.columns x.val)
    rw [e,Expr.columns,List.getLast?_concat,List.getLast?_map,l] at q
    cases q
  have il := BTBMS.Closure.std_inL x.property
  have q (n : ℕ) : BTBMS.expand x.val n = some (s n).val := by
    have t := g n
    rw [R4Validity.fs_eq il] at t
    obtain ⟨a,u,l⟩ := Option.map_eq_some_iff.mp t
    rw [u,enc_injective l]
  apply le_antisymm
  · apply le_of_forall_lt
    intro r hr
    obtain ⟨y,rfl⟩ := Ordinal.typein_surj BTBMS.Std.lt (hr.trans (Ordinal.typein_lt_type _ x))
    have l : y.val < x.val := (Ordinal.typein_lt_typein BTBMS.Std.lt).mp hr
    obtain ⟨n,b,u,j,_⟩ := cofinal_raw (generated_of_std y.property) gx ((lt_iff _ _).mpr l)
    rw [g n] at u
    obtain rfl := Option.some.inj u
    have ny : x.val ≠ BTBMS.Tree.empty := fun h => nx (h ▸ enc_empty)
    have d : y.val < (s (n+1)).val := lt_of_le_of_lt
      (j.elim (fun a => ((lt_iff _ _).mp a).le) (fun a => (enc_injective a).le))
      (BTBMS.Closure.expand_strictMono il live ny (Nat.lt_succ_self n) (q n) (q (n+1)))
    exact ((Ordinal.typein_lt_typein BTBMS.Std.lt).mpr d).trans_le (Ordinal.le_iSup _ (n+1))
  apply Ordinal.iSup_le
  intro n
  exact path_le w _ _ (.single ⟨nx,n,g n⟩)

theorem succ_le (w : GlobalWO) (x y : BTBMS.Std) (e : enc x.val = (enc y.val).snoc .nil) :
    rk w x ≤ Order.succ (rk w y) := by
  letI := w
  apply le_of_forall_lt
  intro r hr
  obtain ⟨b,rfl⟩ := Ordinal.typein_surj BTBMS.Std.lt (hr.trans (Ordinal.typein_lt_type _ x))
  have l : b.val < x.val := (Ordinal.typein_lt_typein BTBMS.Std.lt).mp hr
  obtain ⟨n,z,u,j,_⟩ := cofinal_raw (generated_of_std b.property) (generated_of_std x.property) ((lt_iff _ _).mpr l)
  rw [e,Raw.fs,run] at u
  obtain rfl := Option.some.inj u
  apply Order.lt_succ_of_le
  rcases j with h|h
  · exact ((Ordinal.typein_lt_typein BTBMS.Std.lt).mpr ((lt_iff _ _).mp h)).le
  rw [show b=y from Subtype.ext (enc_injective h)];exact le_rfl

theorem power (w : GlobalWO) (b x z : BTBMS.Std) (len : (enc b.val).columns.length = (k+1)*2)
    (p : ∃ h, enc b.val = one.append h) (eq : enc z.val = weave (enc b.val) k (enc x.val)) :
    rk w b * ω ^ rk w x ≤ rk w z := by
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
      rw [zero,Ordinal.opow_zero,mul_one,show z=b from Subtype.ext (enc_injective eq)]
    | snoc a c =>
      have nx : enc x.val ≠ .nil := by rw [e];simp
      cases c with
      | nil =>
        obtain ⟨y,hy⟩ := children x 0
        have ey : enc x.val = (enc y.val).snoc .nil := by rw [e,Raw.fs,run] at hy;rw [e,Option.some.inj hy]
        have l : y.val < x.val := (lt_iff _ _).mp (fs_lt gx nx hy)
        rw [ey,weave,raise,raiseColumn,ext_snoc,dc] at gz eq
        have g : Generated (weave (enc b.val) k (enc y.val)) := generated gz (Archive.atom gz
          (.columns (by rw [Expr.columns];exact List.prefix_append ..)))
        obtain ⟨v,h,t⟩ := (generated_iff _).mp g
        have pv : ∃ u, enc v = one.append u := by
          obtain ⟨u,r⟩ := p
          refine ⟨u.append (dress (raise 0 (k*2) (enc y.val))),?_⟩
          rw [t,weave,extend,r];apply cols_inj;simp only [Expr.columns_append,List.append_assoc]
        have f := mark_bound w ⟨v,h⟩ z pv (by rw [eq,mark];change _ = (enc v).snoc _;rw [t];rfl)
        apply le_trans (mul_le_mul_right (Ordinal.opow_le_opow_right Ordinal.omega0_pos (succ_le w x y ey)) _)
        rw [Ordinal.opow_succ,←mul_assoc]
        exact (mul_le_mul_left (ih y l ⟨v,h⟩ t) _).trans f
      | snoc c v h =>
        choose s q using children x
        rw [limit_eq w x e s q,(Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,
          Ordinal.mul_iSup]
        apply Ordinal.iSup_le
        intro n
        have l : (s n).val < x.val := (lt_iff _ _).mp (fs_lt gx nx (q n))
        have j := q n
        rw [e] at j gx gz eq
        have u := even_step len gx j
        obtain ⟨y,r,t⟩ := (generated_iff _).mp (hit gz u)
        exact (ih (s n) l ⟨y,r⟩ t).trans (path_le w _ _ (by
          change Path (enc y) _;rw [t,eq]; exact .single ⟨by rw [weave,raise,ext_snoc];simp,n,u⟩))
end R5Pos.Deep
