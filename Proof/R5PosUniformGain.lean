import R5PosUniformScale
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000
noncomputable section
namespace R5Pos.Uniform
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R5AdmissibleDomain Deep Zeta
open R4Validity hiding frame
open scoped Ordinal
open Diag (ctrl)
open Fork (handle token)
open Vertical (image shift app col)
open Enum (Lift Base)
open Closure (pack pad frame bunch frame_solid snoc_solid start child advance_path pad_solid pad_len pad_ext first reach price)
variable {x a b y h k : Expr} {c : Column} {m n v i j r q : ℕ} {w : GlobalWO} {θ α β : Ordinal.{0}}

namespace Scale
variable (S : Scale)

def Gain (w : GlobalWO) (k : Expr) (α : Ordinal.{0}) := ∀ {θ : Ordinal.{0}} {i j : ℕ} {b : Expr},
    Lift (S.H θ).fn w i b → Solid b → b.columns.length+1 = slot j → i < j → ∀ m : ℕ,
    Lift (S.H (θ+ω^α)).fn w j (pack (slot i) (slot j) k (m+1) b)

def Cover (w : GlobalWO) (k : Expr) (α : Ordinal.{0}) := ∀ {θ : Ordinal.{0}} {i j : ℕ} {b : Expr},
    Lift (S.H θ).fn w i b → Solid b → b.columns.length+1 = slot j → i < j → ∀ (z : BTBMS.Std),
    Path (pack (slot i) (slot j) k 1 b) (enc z.val) → ∀ {u : Ordinal.{0}},
    (∀ (t : BTBMS.Std) (v : Expr) (r s : ℕ), b.columns <+: v.columns →
      enc t.val = Enum.cap r s v → u ≤ rk w t) →
    Ordinal.nfpFamily (S.lower (θ+ω^α)) u ≤ rk w z

theorem gain (h : S.Cover w k α) : S.Gain w k α := by
  intro θ i j b e s l ij m
  have pos : θ+ω^α ≠ 0 := ((Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le le_add_self).ne'
  rw [S.above pos]
  apply Enum.lift_of_marker (Ordinal.isNormal_derivFamily _) (next:=Ordinal.nfpFamily (S.lower (θ+ω^α))) _
    (Ordinal.derivFamily_succ _)
  · intro z hz
    rw [Ordinal.derivFamily_zero]
    have g := generated_of_std z.property
    rw [hz] at g
    exact h e s l ij z (by rw [hz];exact first g) (fun _ _ _ _ _ _ => bot_le)
  · intro u z pre p hz
    have g := generated_of_std z.property
    rw [hz] at g
    obtain ⟨v,d,t,sv,lv,jd,a⟩ := reach p l pre g
    have hv : b.columns <+: v.columns := by
      apply List.IsPrefix.trans _ (pre.trans t)
      simp only [pack,frame,ctrl,Expr.columns,List.append_assoc];exact List.prefix_append ..
    exact h (Enum.extend e hv) sv lv (ij.trans_le jd) z
      (by rw [hz];exact (first (generated g a)).trans a)
      (fun y _ _ _ f ey => price w u y (t.trans f) ey)
  intro u v l
  exact Ordinal.nfpFamily_le_fp (f:=S.lower (θ+ω^α)) (fun j => (S.H j.val).continuous.monotone) (l.trans (Ordinal.le_nfpFamily _ _))
    (fun j => (Ordinal.nfpFamily_fp (f:=S.lower (θ+ω^α)) (i:=j) (S.H j.val).continuous _).le)

theorem witness (e : Lift (S.H θ).fn w i b) (s : Solid b) (l : b.columns.length+1=slot j)
    (ij : i<j) (z : BTBMS.Std) (p : Path (pack (slot i) (slot j) k m b) (enc z.val)) :
    ∃ t : BTBMS.Std, enc t.val = Enum.cap i j b ∧ rk w t ≤ rk w z ∧ S.diag θ (rk w t) = rk w t := by
  have q : Path (Enum.cap i j b) (enc z.val) :=
    (R4Prefix.columns (generated (generated_of_std z.property) p) ((List.prefix_append ..).trans (List.prefix_append ..))).trans p
  obtain ⟨v,g,h⟩ := (generated_iff _).mp (generated (generated_of_std z.property) q)
  exact ⟨⟨v,g⟩,h,path_le w _ _ (by change Path (enc v) _;rw [h];exact q),Enum.local_fixed e s l ij h⟩

theorem supply (gk : Generated k) (ih : S.Gain w k α) (e : Lift (S.H θ).fn w i b) (s : Solid b)
    (l : b.columns.length+1 = slot j) (ij : i < j) (g : Generated (pack (slot i) (slot j) (k.snoc .nil) 1 b)) (n m : ℕ) :
    ∃ u v h, Lift (S.H (θ+ω^α*n)).fn w u v ∧ Solid v ∧ b.columns <+: v.columns ∧
      v.columns.length+1 = slot h ∧ u < h ∧ Path (pack (slot u) (slot h) k (m+2) v)
        (pack (slot i) (slot j) (k.snoc .nil) 1 b) := by
  induction n using Nat.rec generalizing m with
  | zero =>
    rw [Nat.cast_zero,mul_zero,add_zero]
    exact ⟨i,b,j,e,s,List.prefix_refl _,l,ij,.single ⟨by simp [pack],m+1,
      Closure.start (by simp [frame,ctrl,Expr.columns,l]) _ _⟩⟩
  | succ n rec =>
    obtain ⟨u,v,h,y,t,p,r,f,z⟩ := rec (m+1)
    rw [Nat.cast_succ,mul_add,mul_one,←add_assoc]
    refine ⟨h,pad (slot u) (slot h) k (m+2) v,h+3,Enum.extend (ih y t r f (m+1))
      ((List.prefix_append ..).trans (List.prefix_append ..)),pad_solid t _ _ _ _,p.trans (pad_ext ..),
      pad_len _ _ _ r,by omega,?_⟩
    have a := advance_path r (by unfold slot;omega) gk (by omega) (generated g z)
    rw [show slot h+6=slot (h+3) by unfold slot;omega] at a
    exact a.trans z

theorem successor (gk : Generated k) (ih : S.Gain w k α) (l0 : β ≤ Order.succ α) : S.Cover w (k.snoc .nil) β := by
  intro θ i j b e s l ij z q u lo
  have g := generated (generated_of_std z.property) q
  apply S.family _ ((Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le le_add_self).ne'
  intro d hd
  have h0 := hd.trans_le (add_le_add_right (Ordinal.opow_le_opow_right Ordinal.omega0_pos l0) _)
  rw [Ordinal.opow_succ] at h0
  have eq : ω^α * ω = ⨆ n : ℕ, ω^α * n := by rw [←Ordinal.mul_iSup,Ordinal.iSup_natCast]
  rw [eq,Ordinal.add_iSup,Ordinal.lt_iSup_iff] at h0
  obtain ⟨n,hn⟩ := h0
  obtain ⟨u,v,h,y,t,pr,r,f,a⟩ := S.supply gk ih e s l ij g n 0
  obtain ⟨o,ey,hi,fix⟩ := S.witness y t r f z (a.trans q)
  exact ⟨_,lo o v u h pr ey,hi,S.descend fix hn.le⟩

theorem blank (w : GlobalWO) : S.Cover w .nil 0 := by
  intro θ i j b e s l ij z p u lo
  obtain ⟨t,r,h,f⟩ := S.witness e s l ij z p
  rw [Ordinal.opow_zero]
  exact S.family (fun _ d => ⟨_,lo t _ i j (List.prefix_refl _) r,h,
    S.descend f (Order.lt_succ_iff.mp d)⟩) (Order.lt_succ θ).ne_bot

theorem cover_all (w : GlobalWO) (a : BTBMS.Std) : S.Cover w (enc a.val) (rk w a) := by
  letI := w
  induction a using w.wf.induction with
  | h a ih =>
    have g := generated_of_std a.property
    cases e : enc a.val with
    | nil => rw [Vertical.empty_rank w a e];intro _ _ _ _;exact S.blank w
    | snoc x c =>
      have ne : enc a.val ≠ .nil := by rw [e];simp
      cases c with
      | nil =>
        obtain ⟨b,t⟩ := children a 0
        have f : enc b.val = x := by rw [e,Raw.fs,run] at t;exact (Option.some.inj t).symm
        rw [←f]
        intro _ _ _ _
        exact S.successor (generated_of_std b.property) (S.gain (ih b ((lt_iff _ _).mp (fs_lt g ne t))))
          (succ_le w a b (by rw [f,e]))
      | snoc c v h =>
        choose s t using children a
        intro θ i j b l p u ij z q r lo
        apply S.family _ ((Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le le_add_self).ne'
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
          (f:=S.lower (θ+ω^rk w (s n))) (i:=⟨_,hn⟩) (S.H _).continuous _⟩

#print axioms cover_all
end Scale
end R5Pos.Uniform
