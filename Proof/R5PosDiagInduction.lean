import R5PosDiagGain
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Vertical
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower)
variable {x a b y h : Expr} {c : Column} {m n v i j r q : ℕ} {k : Expr} {w : GlobalWO} {θ : Ordinal.{0}}
open Zeta (slot)
open Limit (Lift witness family reach lower_bound lift_of_marker)
open Diag (ctrl)

theorem empty_rank (w : GlobalWO) (t : BTBMS.Std) (e : enc t.val = .nil) : rk w t = 0 := by
  letI := w
  apply nonpos_iff_eq_zero.mp
  apply le_of_not_gt;intro d
  obtain ⟨y,u⟩ := Ordinal.typein_surj BTBMS.Std.lt (d.trans (Ordinal.typein_lt_type _ t))
  have l : y.val < t.val := (Ordinal.typein_lt_typein BTBMS.Std.lt).mp (u.trans_lt d)
  obtain ⟨_,_,_,_,a⟩ := cofinal_raw (generated_of_std y.property) (generated_of_std t.property) ((lt_iff _ _).mpr l)
  rw [e] at a
  rename_i q x f _
  rw [e,Raw.fs,run] at f
  cases f;exact irrefl _ a

theorem blank (w : GlobalWO) : Cover w .nil 0 := by
  intro θ i j b e s l ij z p u lo
  have len : b.columns.length = (j-i-1)*2+(slot i+1) := by unfold slot at *;omega
  obtain ⟨t,r,h,f⟩ := witness e (List.prefix_refl _) s len z
    ((R4Prefix.columns (generated (generated_of_std z.property) p) (List.prefix_append ..)).trans p)
  rw [Ordinal.opow_zero]
  exact family (fun _ d => ⟨_,lo t _ i (List.prefix_refl _) r,h,
    OrdinalBridge.TbmsLower.Ladder.fixed_lower f (Order.lt_succ_iff.mp d)⟩) (Order.lt_succ θ).ne_bot

theorem child (g : Generated (x.snoc (c.snoc v h))) (l : b.columns.length+1 = slot j)
    (u : Raw.fs (x.snoc (c.snoc v h)) n = some y) (q : ℕ) :
    Raw.fs (pack q (slot j) (x.snoc (c.snoc v h)) 1 b) n = some (pack q (slot j) y 1 b) := by
  have t := outside g u (j+1) (b:=ctrl q b) (by simp only [ctrl,Expr.columns,List.length_append,List.length_singleton,l,slot];omega) (slot j)
  rw [show (j+1)*2+2=slot j+1 by unfold slot;omega] at t
  exact t

theorem cover_all (w : GlobalWO) (a : BTBMS.Std) : Cover w (enc a.val) (rk w a) := by
  letI := w
  induction a using w.wf.induction with
  | h a ih =>
    have g := generated_of_std a.property
    cases e : enc a.val with
    | nil => rw [empty_rank w a e];intro _ _ _ _;exact blank w
    | snoc x c =>
      have ne : enc a.val ≠ .nil := by rw [e];simp
      cases c with
      | nil =>
        obtain ⟨b,t⟩ := children a 0
        have f : enc b.val = x := by rw [e,Raw.fs,run] at t;exact (Option.some.inj t).symm
        rw [←f]
        intro _ _ _ _
        exact successor (generated_of_std b.property) (gain (ih b ((lt_iff _ _).mp (fs_lt g ne t))))
          (succ_le w a b (by rw [f,e]))
      | snoc c v h =>
        choose s t using children a
        intro θ i j b l p u ij z q r lo
        apply family _ ((Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le le_add_self).ne'
        intro d hd
        rw [limit_eq w a e s t,(Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,
          Ordinal.add_iSup,Ordinal.lt_iSup_iff] at hd
        obtain ⟨n,hn⟩ := hd
        have f := ih (s n) ((lt_iff _ _).mp (fs_lt g ne (t n))) l p u ij z
        have a0 := t n
        rw [e] at g a0
        have y := child g u a0 (slot i)
        have b0 := f ((Relation.ReflTransGen.single
          (show Raw.Step _ _ from ⟨by simp [pack],_,y⟩)).trans q) lo
        exact ⟨_,Ordinal.le_nfpFamily _ _,b0,Ordinal.nfpFamily_fp
          (f:=lower (θ+ω^rk w (s n))) (i:=⟨_,hn⟩) (phi_normal _) _⟩

theorem gain_all (w : GlobalWO) (a : BTBMS.Std) : Gain w (enc a.val) (rk w a) := gain (cover_all w a)

#print axioms gain_all
end R5Pos.Vertical
