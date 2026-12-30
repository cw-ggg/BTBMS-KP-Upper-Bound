import R5PosZetaRank
/-! 一切有限层 Veblen 枚举的统一控制。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace R5Pos.Zeta
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
variable {x b y h : Expr} {c : Column} {n v i k : ℕ}
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower phi_one)

theorem successor (w : GlobalWO) (j : Fixed w i) : Estimate w (i+1) := by
  intro n k b pre s0 len x z eq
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
      rw [zero];exact initial w j pre z eq
    | snoc a c =>
      have nx : enc x.val ≠ .nil := by rw [e];simp
      cases c with
      | nil =>
        obtain ⟨y,hy⟩ := children x 0
        have ey : enc x.val = (enc y.val).snoc .nil := by rw [e,Raw.fs,run] at hy;rw [e,Option.some.inj hy]
        have l : y.val < x.val := (lt_iff _ _).mp (fs_lt gx nx hy)
        rw [ey,empty] at gz eq
        have g : Generated (insert (i+1) k b (enc y.val)) := generated gz (Archive.atom gz
          (.columns (by rw [mark,Expr.columns];exact List.prefix_append ..)))
        obtain ⟨v,h,t⟩ := (generated_iff _).mp g
        have bd := ih y l ⟨v,h⟩ t
        have u := marker w j ⟨v,h⟩ z (n:=n) (by
          change Mask n (i+1) (enc v);rw [t];apply extend_mask pre
          rw [insert,Expr.columns_append];exact List.prefix_append ..)
          (by change Solid (enc v);rw [t];exact solid _ _ _ s0)
          (by change enc z.val = mark _ (enc v);rw [t];exact eq)
        apply ((normal _).strictMono.monotone (succ_le w x y ey)).trans
        rw [derivative,Ordinal.deriv_succ]
        apply Ordinal.nfp_le_fp (normal i).monotone _ (Ordinal.nfp_fp (normal i) _).le |>.trans u
        rw [derivative] at bd
        exact (Order.succ_le_succ bd).trans (Ordinal.le_nfp _ _)
      | snoc c v h =>
        choose s q using children x
        rw [limit_eq w x e s q,(normal _).map_iSup Ordinal.bddAbove_of_small]
        apply Ordinal.iSup_le
        intro j
        have l : (s j).val < x.val := (lt_iff _ _).mp (fs_lt gx nx (q j))
        have d := q j
        rw [e] at d gx gz eq
        have u := step len gx d
        obtain ⟨y,r,t⟩ := (generated_iff _).mp (hit gz u)
        exact (ih (s j) l ⟨y,r⟩ t).trans (path_le w _ _ (by
          change Path (enc y) _;rw [t,eq]; exact .single ⟨by rw [insert,raise,ds,raise,Expr.append_snoc];simp,j,u⟩))

theorem enumerate (w : GlobalWO) (i : ℕ) : Estimate w i := by
  induction i with
  | zero =>
    intro n k b s p l x z e
    rw [F,Nat.cast_zero,zero_add,phi_one]
    exact Iter.enumerate w (n:=n) (k:=k) l p s x z e
  | succ i ih => exact successor w (fixed_of_estimate w ih)

theorem fixed (w : GlobalWO) (i : ℕ) : Fixed w i := fixed_of_estimate w (enumerate w i)

theorem source_prefix (s : Mask n i b) : (Iter.source n).columns <+: b.columns := by
  induction i with
  | zero => exact s
  | succ i ih => exact ih (earlier s).1

theorem strict_prefix (w : GlobalWO) (x y : BTBMS.Std) (p : (enc x.val).columns <+: (enc y.val).columns)
    (u : enc x.val ≠ enc y.val) : rk w x < rk w y := by
  letI := w
  refine (path_le w x y (R4Prefix.columns (generated_of_std y.property) p)).lt_of_ne fun e => ?_
  exact u (congrArg (fun t : BTBMS.Std => enc t.val) ((Ordinal.typein BTBMS.Std.lt).injective e))

theorem common (w : GlobalWO) (n : ℕ) (z : BTBMS.Std) (e : enc z.val = base n) (i : ℕ) :
    ∃ y : BTBMS.Std, rk w (point (n+2)) < rk w y ∧ rk w y < rk w z ∧ F i (rk w y) = rk w y := by
  obtain ⟨b,s,p,l,h⟩ := supply n i 0
  have t : Path (control i b) (pad i b 2) :=
    R4Prefix.columns (generated (Iter.raised_guard n) h) (List.prefix_append ..)
  have q := t.trans h
  obtain ⟨a,g,r⟩ := (generated_iff _).mp (generated (Iter.raised_guard n) q)
  let y : BTBMS.Std := ⟨a,g⟩
  have ey : enc y.val = control i b := r
  refine ⟨y,?_,?_,fixed w i (k:=0) s p (by omega) y ey⟩
  · have h0 : enc (point (n+2)).val = limitChild (n+3) := enc_seed (n+3)
    apply strict_prefix
    · rw [h0,ey];exact (((List.prefix_append ..).trans (List.prefix_append ..)).trans
        (source_prefix s)).trans (List.prefix_append ..)
    rw [h0,ey]
    intro u
    have f := congrArg (fun t : Expr => t.columns.length) u
    change 2 = (control i b).columns.length at f
    rw [control,Expr.columns,List.length_append,List.length_singleton,l,slot] at f;omega
  obtain ⟨a',g',r'⟩ := (generated_iff _).mp (generated (Iter.raised_guard n) h)
  let d : BTBMS.Std := ⟨a',g'⟩
  have ed : enc d.val = pad i b 2 := r'
  apply lt_of_lt_of_le _ (path_le w d z (by rw [ed,e];exact h))
  apply strict_prefix
  · rw [ey,ed];exact List.prefix_append ..
  rw [ey,ed,pad];exact fun v => by simpa [Expr.columns] using congrArg (fun t : Expr => t.columns.length) v

#print axioms enumerate
#print axioms common
end R5Pos.Zeta
