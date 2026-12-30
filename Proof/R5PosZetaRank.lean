import R5PosZetaMarker
/-! 从第 i 阶的全枚举估计到第 i+1 阶的后继估计。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace R5Pos.Zeta
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
variable {x b y h : Expr} {c : Column} {n v i k : ℕ}
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower phi_one)

noncomputable def F (i : ℕ) := phi ((i : Ordinal.{0})+1)

theorem normal (i : ℕ) : Order.IsNormal (F i) := phi_normal _

theorem derivative (i : ℕ) : F (i+1) = Ordinal.deriv (F i) := by
  let a := (i : Ordinal.{0})+1
  have p : a+1 ≠ 0 := (Order.lt_succ a).ne_bot
  rw [F,F,Nat.cast_succ,phi_pos_eq p,Ordinal.derivFamily_eq_enumOrd (f:=lower (a+1))
    (fun j => phi_normal _),Ordinal.deriv_eq_enumOrd (phi_normal _)]
  congr 1
  ext x
  rw [Set.mem_iInter]
  exact ⟨fun h => h ⟨a,Order.lt_succ a⟩, fun h j => OrdinalBridge.TbmsLower.Ladder.fixed_lower h
    (Order.lt_succ_iff.mp (show j.val < a+1 from j.property))⟩

def Estimate (w : GlobalWO) (i : ℕ) := ∀ {n k : ℕ} {b : Expr}, Mask n i b → Solid b →
  b.columns.length = k*2+(slot i+1) → ∀ x z : BTBMS.Std,
  enc z.val = insert i k b (enc x.val) → F i (rk w x) ≤ rk w z

def Fixed (w : GlobalWO) (i : ℕ) := ∀ {n k : ℕ} {b : Expr}, Mask n i b → Solid b →
  b.columns.length = k*2+(slot i+1) → ∀ z : BTBMS.Std,
  enc z.val = control i b → F i (rk w z) = rk w z

theorem fixed_of_estimate (w : GlobalWO) (j : Estimate w i) : Fixed w i := by
  letI := w
  intro n k b s p l z e
  have g := generated_of_std z.property
  rw [e] at g
  have q := control_read (generated g (R4Prefix.columns g (show b.columns <+: (control i b).columns from List.prefix_append ..))) p l
  have std (m : ℕ) : ∃ y : BTBMS.Std, enc y.val = copies i b k m := by
    obtain ⟨x,u,t⟩ := (generated_iff _).mp (hit g (q m))
    exact ⟨⟨x,u⟩,t⟩
  choose a t using std
  have r (m : ℕ) : Raw.fs (enc z.val) m = some (enc (a m).val) := by rw [e,t,q]
  have u := limit_eq w z (show enc z.val = b.snoc ((head (slot i) .nil).snoc 1 .nil) from e) a r
  apply le_antisymm _ (normal i).strictMono.le_apply
  rw [u,(normal i).map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun m => (j s p l (a m) (a (m+1)) (by rw [t,t,copies])).trans (Ordinal.le_iSup _ (m+1))

theorem initial (w : GlobalWO) (j : Fixed w i) (s : Mask n (i+1) b) (z : BTBMS.Std)
    (e : enc z.val = b) : F (i+1) 0 ≤ rk w z := by
  obtain ⟨a,m,u,p,l,t⟩ := s
  have v : Path (control i a) (enc z.val) := by
    apply R4Prefix.columns (generated_of_std z.property)
    rw [e];exact (List.prefix_append ..).trans t
  obtain ⟨y,g,h⟩ := (generated_iff _).mp (generated (generated_of_std z.property) v)
  rw [derivative,Ordinal.deriv_zero_right]
  apply le_trans _ (path_le w ⟨y,g⟩ z (by change Path (enc y) _;rw [h];exact v))
  exact Ordinal.nfp_le_fp (normal i).monotone bot_le (j (k:=0) u p (by omega) _ h).le

theorem marker (w : GlobalWO) (j : Fixed w i) (a z : BTBMS.Std) (s : Mask n (i+1) (enc a.val))
    (p : Solid (enc a.val)) (e : enc z.val = mark (slot (i+1)) (enc a.val)) :
    Ordinal.nfp (F i) (Order.succ (rk w a)) ≤ rk w z := by
  letI := w
  have g := generated_of_std z.property
  have v : Path (roof i (enc a.val)) (enc z.val) := by rw [e] at g ⊢;exact read_marker s g
  obtain ⟨u,l⟩ := earlier s
  obtain ⟨m,k,pos,len⟩ : ∃ m k : ℕ, 0 < m ∧ m+(enc a.val).columns.length = k*2+(slot i+1) := by
    unfold slot at *
    refine ⟨(enc a.val).columns.length, (enc a.val).columns.length-i-2, by omega, by omega⟩
  let b := row i (enc a.val) m
  have t : Path (control i b) (enc z.val) :=
    (Relation.ReflTransGen.single (show Raw.Step (control i b) (roof i (enc a.val)) from
      ⟨by simp [roof,mark],m,read_guard _ m⟩)).trans v
  obtain ⟨y,h,r⟩ := (generated_iff _).mp (generated g t)
  let d : BTBMS.Std := ⟨y,h⟩
  have ed : enc d.val = control i b := r
  obtain ⟨pb,lb,pref⟩ := row_props (i:=i) p m
  have o : rk w a < rk w d := by
    have le : rk w a ≤ rk w d := by
      apply path_le;apply R4Prefix.columns (generated_of_std d.property)
      rw [ed];exact pref.trans (List.prefix_append ..)
    refine le.lt_of_ne fun q => ?_
    have eq : a = d := (Ordinal.typein BTBMS.Std.lt).injective q
    have f := congrArg (fun t : BTBMS.Std => (enc t.val).columns.length) eq
    rw [ed,control,Expr.columns,List.length_append,List.length_singleton,show b=_ from rfl,lb] at f;omega
  exact (Ordinal.nfp_le_fp (normal i).monotone (Order.succ_le_iff.mpr o)
    (j (extend_mask u pref) pb (lb.trans len) d ed).le).trans (path_le w d z (by rw [ed];exact t))

#print axioms marker
end R5Pos.Zeta
