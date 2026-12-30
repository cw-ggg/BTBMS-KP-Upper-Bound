import R5PosForkMove
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Fork
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
open OrdinalBridge.TbmsLower.Beyond (diag diag_normal gamma gamma_eq enumerator)
variable {a b : Expr} {n j k : ℕ} {w : GlobalWO}

theorem marker (w : GlobalWO) (u z : BTBMS.Std) (pre : (handle n).columns <+: (enc u.val).columns)
    (p : Solid (enc u.val)) (e : enc z.val = mark 3 (enc u.val)) :
    Ordinal.nfp diag (Order.succ (rk w u)) ≤ rk w z := by
  have g := generated_of_std z.property
  rw [e] at g
  obtain ⟨v,i,h,s,l,r⟩ := return_cap p pre g
  obtain ⟨x,f,t⟩ := (generated_iff _).mp (generated g r)
  let y : BTBMS.Std := ⟨x,f⟩
  have ey : enc y.val = cap i v := t
  have fp := Fork.fixed w (fun m => by intro _ _;exact Fork.initial w (pre.trans h) l (Vertical.image (slot i+1) m)) s l ey
  have lt : rk w u < rk w y := by
    apply strict_prefix
    · rw [ey];exact h.trans ((List.prefix_append ..).trans (List.prefix_append ..))
    rw [ey];intro eq
    have q := congrArg (fun b : Expr => b.columns.length) eq
    simp only [cap,Diag.ctrl,Expr.columns,List.length_append,List.length_singleton] at q
    have := h.length_le;omega
  exact (Ordinal.nfp_le_fp diag_normal.monotone (Order.succ_le_iff.mpr lt) fp.le).trans
    (path_le w y z (by rw [ey,e];exact r))

theorem normal : Order.IsNormal enumerator := Ordinal.isNormal_deriv _

def Estimate (w : GlobalWO) (n : ℕ) := ∀ {k : ℕ} {b : Expr}, (handle n).columns <+: b.columns → Solid b →
  b.columns.length = k*2+(slot 0+1) → ∀ x z : BTBMS.Std,
    enc z.val = Zeta.insert 0 k b (enc x.val) → enumerator (rk w x) ≤ rk w z

theorem enumerate (w : GlobalWO) (n : ℕ) : Estimate w n := by
  intro k b pre s0 len x z eq
  letI := w
  induction x using w.wf.induction generalizing z with
  | h x ih =>
    have gx := generated_of_std x.property
    have gz := generated_of_std z.property
    rw [eq] at gz
    cases e : enc x.val with
    | nil =>
      have zero := Vertical.empty_rank w x e
      rw [e] at eq
      rw [zero]
      obtain ⟨v,h,t⟩ := (generated_iff _).mp (generated (generated_of_std z.property)
        (R4Prefix.columns (generated_of_std z.property) (show (handle n).columns <+: (enc z.val).columns by rw [eq];exact pre)))
      rw [enumerator,Ordinal.deriv_zero_right]
      apply (Ordinal.nfp_le_fp diag_normal.monotone bot_le (local_fixed w (z:=⟨v,h⟩) t).le).trans;apply path_le;apply R4Prefix.columns (generated_of_std z.property)
      change (enc v).columns <+: _;rw [t,eq];exact pre
    | snoc t0 c =>
      have nx : enc x.val ≠ .nil := by rw [e];simp
      cases c with
      | nil =>
        obtain ⟨y,hy⟩ := children x 0
        have ey : enc x.val = (enc y.val).snoc .nil := by rw [e,Raw.fs,run] at hy;rw [e,Option.some.inj hy]
        have l : y.val < x.val := (lt_iff _ _).mp (fs_lt gx nx hy)
        rw [ey,empty] at gz eq
        have g : Generated (Zeta.insert 0 k b (enc y.val)) := generated gz (Archive.atom gz
          (.columns (by rw [mark,Expr.columns];exact List.prefix_append ..)))
        obtain ⟨v,h,t⟩ := (generated_iff _).mp g
        have bd := ih y l ⟨v,h⟩ t
        have u := Fork.marker w (n:=n) ⟨v,h⟩ z (by
          change (handle n).columns <+: (enc v).columns;rw [t];apply pre.trans
          rw [Zeta.insert,Expr.columns_append];exact List.prefix_append ..)
          (by change Solid (enc v);rw [t];exact solid _ _ _ s0)
          (by change enc z.val = mark _ (enc v);rw [t];exact eq)
        apply (Fork.normal.monotone (succ_le w x y ey)).trans
        rw [enumerator,Ordinal.deriv_succ]
        apply le_trans _ u
        exact Ordinal.nfp_monotone diag_normal.monotone (Order.succ_le_succ bd)
      | snoc c v h =>
        choose s q using children x
        rw [limit_eq w x e s q,Fork.normal.map_iSup Ordinal.bddAbove_of_small]
        apply Ordinal.iSup_le
        intro j
        have l : (s j).val < x.val := (lt_iff _ _).mp (fs_lt gx nx (q j))
        have d := q j
        rw [e] at d gx gz eq
        have u := Zeta.step len gx d
        obtain ⟨y,r,t⟩ := (generated_iff _).mp (hit gz u)
        exact (ih (s j) l ⟨y,r⟩ t).trans (path_le w _ _ (by
          change Path (enc y) _;rw [t,eq]; exact .single ⟨by rw [Zeta.insert,raise,ds,raise,Expr.append_snoc];simp,j,u⟩))

theorem fixed_enum (w : GlobalWO) (prf : (handle n).columns <+: b.columns) (p : Solid b)
    (l : b.columns.length = k*2+(slot 0+1)) (z : BTBMS.Std) (e : enc z.val = Zeta.control 0 b) :
    enumerator (rk w z) = rk w z := by
  letI := w
  have g := generated_of_std z.property
  rw [e] at g
  have q := control_read (i:=0) (generated g (R4Prefix.columns g (show b.columns <+: (Zeta.control 0 b).columns from List.prefix_append ..))) p l
  have std (m : ℕ) : ∃ y : BTBMS.Std, enc y.val = Zeta.copies 0 b k m := by
    obtain ⟨x,u,t⟩ := (generated_iff _).mp (hit g (q m))
    exact ⟨⟨x,u⟩,t⟩
  choose a t using std
  have r (m : ℕ) : Raw.fs (enc z.val) m = some (enc (a m).val) := by rw [e,t,q]
  have u := limit_eq w z (show enc z.val = b.snoc ((head (slot 0) .nil).snoc 1 .nil) from e) a r
  apply le_antisymm _ Fork.normal.strictMono.le_apply
  rw [u,Fork.normal.map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun m => (enumerate w n prf p l (a m) (a (m+1)) (by rw [t,t,Zeta.copies])).trans (Ordinal.le_iSup _ (m+1))

#print axioms fixed_enum
end R5Pos.Fork
