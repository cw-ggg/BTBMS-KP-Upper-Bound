import R5PosEnumLift
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
noncomputable section
namespace R5Pos.Enum
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
variable {F : Base}
variable {x a b y h : Expr} {c : Column} {n v i j k : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}

open Limit (reach lower_bound)
open Vertical (pack moved bp child empty_rank)
open Diag (ctrl)
variable {k0 : Expr}
def Gain (F : Base) (w : GlobalWO) (k0 : Expr) (α : Ordinal.{0}) := ∀ {θ : Ordinal.{0}} {i j : ℕ} {b : Expr},
    Lift (F.level θ) w i b → Solid b → b.columns.length+1 = slot j → i < j → ∀ m : ℕ,
    Lift (F.level (θ+ω^α)) w j (pack (slot i) (slot j) k0 (m+1) b)

def Cover (F : Base) (w : GlobalWO) (k0 : Expr) (α : Ordinal.{0}) := ∀ {θ : Ordinal.{0}} {i j : ℕ} {b : Expr},
    Lift (F.level θ) w i b → Solid b → b.columns.length+1 = slot j → i < j → ∀ (z : BTBMS.Std),
    Path (pack (slot i) (slot j) k0 1 b) (enc z.val) → ∀ {u : Ordinal.{0}},
    (∀ (t : BTBMS.Std) (v : Expr) (r : ℕ), b.columns <+: v.columns →
      enc t.val = Zeta.control r v → u ≤ rk w t) →
    Ordinal.nfpFamily (F.lower (θ+ω^α)) u ≤ rk w z

theorem gain {α : Ordinal.{0}} (h : Cover F w k0 α) : Gain F w k0 α := by
  intro θ i j b e s l ij m
  have pos : θ+ω^α ≠ 0 := ((Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le le_add_self).ne'
  apply family_lift (F:=F) pos
  · intro z hz
    rw [F.above pos,Ordinal.derivFamily_zero]
    have g := generated_of_std z.property
    rw [hz] at g
    exact h e s l ij z (by rw [hz];exact Vertical.first g) (fun _ _ _ _ _ => bot_le)
  intro u z pre p hz
  have g := generated_of_std z.property
  rw [hz] at g
  obtain ⟨v,t,sv,r,a⟩ := reach (i:=i) p l pre g
  have hv : b.columns <+: v.columns :=
    (((List.prefix_append ..).trans (List.prefix_append ..)).trans pre).trans t
  have hv0 := hv.length_le
  let d := v.columns.length/2-1
  have lv : v.columns.length+1 = slot d := by unfold d;unfold slot at *;omega
  rw [moved,show slot j + (v.columns.length+1-slot j) = slot d by omega] at a
  exact h (extend e hv) sv lv (by unfold slot at *;omega) z
    (by rw [hz];exact (Vertical.first (generated g a)).trans a)
    (fun y _ _ f ey => lower_bound w u y (t.trans f) ey)
theorem supply {α : Ordinal.{0}} (gk : Generated k0) (ih : Gain F w k0 α) (e : Lift (F.level θ) w i b) (s : Solid b) (l : b.columns.length+1 = slot j)
    (ij : i < j) (g : Generated (pack (slot i) (slot j) (k0.snoc .nil) 1 b)) (n m : ℕ) :
    ∃ u v h, Lift (F.level (θ+ω^α*n)) w u v ∧ Solid v ∧ b.columns <+: v.columns ∧
      v.columns.length+1 = slot h ∧ u < h ∧ Path (pack (slot u) (slot h) k0 (m+2) v)
        (pack (slot i) (slot j) (k0.snoc .nil) 1 b) := by
  induction n generalizing m with
  | zero =>
    rw [Nat.cast_zero,mul_zero,add_zero]
    exact ⟨i,b,j,e,s,List.prefix_refl _,l,ij,.single ⟨by simp [pack],m+1,
      Vertical.start (by simp [ctrl,Expr.columns,l]) _ _⟩⟩
  | succ n rec =>
    obtain ⟨u,v,h,y,t,p,r,f,z⟩ := rec (m+1)
    rw [Nat.cast_succ,mul_add,mul_one,←add_assoc]
    refine ⟨h,pack (slot u) (slot h) k0 (m+2) v,h+1,ih y t r f (m+1),bp t _ _ _ _,
      (p.trans (List.prefix_append ..)).trans (List.prefix_append ..),?_,by omega,?_⟩
    · simp only [pack,ctrl,Expr.columns,List.length_append,List.length_singleton,r,slot];omega
    have a := Vertical.descend r (.inl (by omega)) gk (by omega) (generated g z)
    rw [show slot h+2=slot (h+1) by unfold slot;omega] at a
    exact a.trans z

theorem successor {α β : Ordinal.{0}} (gk : Generated k0) (ih : Gain F w k0 α) (l0 : β ≤ Order.succ α) :
    Cover F w (k0.snoc .nil) β := by
  intro θ i j b e s l ij z q u lo
  have g := generated (generated_of_std z.property) q
  apply family (F:=F) _ ((Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le le_add_self).ne'
  intro d hd
  have h0 := hd.trans_le (add_le_add_right (Ordinal.opow_le_opow_right Ordinal.omega0_pos l0) _)
  rw [Ordinal.opow_succ] at h0
  have eq : ω^α * ω = ⨆ n : ℕ, ω^α * n := by rw [←Ordinal.mul_iSup,Ordinal.iSup_natCast]
  rw [eq,Ordinal.add_iSup,Ordinal.lt_iSup_iff] at h0
  obtain ⟨n,hn⟩ := h0
  obtain ⟨u,v,h,y,t,pr,r,f,a⟩ := supply gk ih e s l ij g n 0
  have len : v.columns.length = (h-u-1)*2+(slot u+1) := by unfold slot at *;omega
  obtain ⟨o,ey,hi,fp⟩ := witness y (List.prefix_refl _) t len z
    (((R4Prefix.columns (generated g a) (List.prefix_append ..)).trans a).trans q)
  exact ⟨_,lo o v u pr ey,hi,F.descend fp hn.le⟩

theorem blank (F : Base) (w : GlobalWO) : Cover F w .nil 0 := by
  intro θ i j b e s l ij z p u lo
  have len : b.columns.length = (j-i-1)*2+(slot i+1) := by unfold slot at *;omega
  obtain ⟨t,r,h,f⟩ := witness e (List.prefix_refl _) s len z
    ((R4Prefix.columns (generated (generated_of_std z.property) p) (List.prefix_append ..)).trans p)
  rw [Ordinal.opow_zero]
  exact family (F:=F) (fun _ d => ⟨_,lo t _ i (List.prefix_refl _) r,h,
    F.descend f (Order.lt_succ_iff.mp d)⟩) (Order.lt_succ θ).ne_bot

theorem cover_all (F : Base) (w : GlobalWO) (a : BTBMS.Std) : Cover F w (enc a.val) (rk w a) := by
  letI := w
  induction a using w.wf.induction with
  | h a ih =>
    have g := generated_of_std a.property
    cases e : enc a.val with
    | nil => rw [empty_rank w a e];intro _ _ _ _;exact blank F w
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
        apply family (F:=F) _ ((Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le le_add_self).ne'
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
          (f:=F.lower (θ+ω^rk w (s n))) (i:=⟨_,hn⟩) (F.regular _) _⟩

#print axioms cover_all
end R5Pos.Enum
