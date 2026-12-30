import R5PosClosureGain
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 15000
noncomputable section
namespace R5Pos.Closure
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
open Diag (ctrl)
open Fork (handle token)
open Vertical (image shift app col)
open Enum (Lift)
variable {x a b y h k : Expr} {c : Column} {m n v i j r q : ℕ} {w : GlobalWO} {θ α β : Ordinal.{0}}

theorem supply (gk : Generated k) (ih : Gain w k α) (e : Lift (H θ).fn w i b) (s : Solid b)
    (l : b.columns.length+1 = slot j) (ij : i < j) (g : Generated (pack (slot i) (slot j) (k.snoc .nil) 1 b)) (n m : ℕ) :
    ∃ u v h, Lift (H (θ+ω^α*n)).fn w u v ∧ Solid v ∧ b.columns <+: v.columns ∧
      v.columns.length+1 = slot h ∧ u < h ∧ Path (pack (slot u) (slot h) k (m+2) v)
        (pack (slot i) (slot j) (k.snoc .nil) 1 b) := by
  induction n using Nat.rec generalizing m with
  | zero =>
    rw [Nat.cast_zero,mul_zero,add_zero]
    exact ⟨i,b,j,e,s,List.prefix_refl _,l,ij,.single ⟨by simp [pack],m+1,
      start (by simp [frame,ctrl,Expr.columns,l]) _ _⟩⟩
  | succ n rec =>
    obtain ⟨u,v,h,y,t,p,r,f,z⟩ := rec (m+1)
    rw [Nat.cast_succ,mul_add,mul_one,←add_assoc]
    refine ⟨h,pad (slot u) (slot h) k (m+2) v,h+3,Enum.extend (ih y t r f (m+1))
      ((List.prefix_append ..).trans (List.prefix_append ..)),pad_solid t _ _ _ _,p.trans (pad_ext ..),
      pad_len _ _ _ r,by omega,?_⟩
    have a := advance_path r (by unfold slot;omega) gk (by omega) (generated g z)
    rw [show slot h+6=slot (h+3) by unfold slot;omega] at a
    exact a.trans z

theorem successor (gk : Generated k) (ih : Gain w k α) (l0 : β ≤ Order.succ α) : Cover w (k.snoc .nil) β := by
  intro θ i j b e s l ij z q u lo
  have g := generated (generated_of_std z.property) q
  apply family _ ((Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le le_add_self).ne'
  intro d hd
  have h0 := hd.trans_le (add_le_add_right (Ordinal.opow_le_opow_right Ordinal.omega0_pos l0) _)
  rw [Ordinal.opow_succ] at h0
  have eq : ω^α * ω = ⨆ n : ℕ, ω^α * n := by rw [←Ordinal.mul_iSup,Ordinal.iSup_natCast]
  rw [eq,Ordinal.add_iSup,Ordinal.lt_iSup_iff] at h0
  obtain ⟨n,hn⟩ := h0
  obtain ⟨u,v,h,y,t,pr,r,f,a⟩ := supply gk ih e s l ij g n 0
  obtain ⟨o,ey,hi,fix⟩ := witness y t r f z (a.trans q)
  exact ⟨_,lo o v u h pr ey,hi,descend fix hn.le⟩

theorem blank (w : GlobalWO) : Cover w .nil 0 := by
  intro θ i j b e s l ij z p u lo
  obtain ⟨t,r,h,f⟩ := witness e s l ij z p
  rw [Ordinal.opow_zero]
  exact family (fun _ d => ⟨_,lo t _ i j (List.prefix_refl _) r,h,
    descend f (Order.lt_succ_iff.mp d)⟩) (Order.lt_succ θ).ne_bot

theorem cover_all (w : GlobalWO) (a : BTBMS.Std) : Cover w (enc a.val) (rk w a) := by
  letI := w
  induction a using w.wf.induction with
  | h a ih =>
    have g := generated_of_std a.property
    cases e : enc a.val with
    | nil => rw [Vertical.empty_rank w a e];intro _ _ _ _;exact blank w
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
          (f:=lower (θ+ω^rk w (s n))) (i:=⟨_,hn⟩) (H _).continuous _⟩

#print axioms cover_all
end R5Pos.Closure
