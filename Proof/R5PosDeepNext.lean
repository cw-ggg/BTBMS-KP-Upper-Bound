import R5PosDeepDouble
/-! 同一个双头控制式的全部子项，并由此得到下一个 ε 数的严格封闭。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace R5Pos.Deep
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope
variable {x a b y h : Expr} {c d : Column} {i r n k s t j : ℕ} {A T : Stack} {f : Focus}
open R4Validity R5AdmissibleDomain Tower
open scoped Ordinal
open OneY.PairPTO

theorem pair_bound (w : GlobalWO) (a : BTBMS.Std) (p : Solid (enc a.val)) (pos : 0 < rk w a)
    (len : (enc a.val).columns.length = (k+1)*2) (g : Generated (pair (enc a.val))) :
    ∃ z : BTBMS.Std, enc z.val = pair (enc a.val) ∧
      epsilonAbove (rk w a) ≤ rk w z := by
  letI := w
  have read := pair_read_any len (generated_of_std a.property) p
  obtain ⟨z,h,t⟩ := (generated_iff _).mp g
  refine ⟨⟨z,h⟩,t,?_⟩
  have std (m : ℕ) : ∃ y : BTBMS.Std, enc y.val = seq (enc a.val) k m := by
    obtain ⟨y,u,e⟩ := (generated_iff _).mp (hit g (read m))
    exact ⟨⟨y,u⟩,e⟩
  choose s u using std
  let A := rk w a
  have d (m : ℕ) : A * ω ^ rk w (s m) ≤ rk w (s (m+1)) := by
    apply power w a _ _ len (by obtain ⟨h,e,_⟩ := p;exact ⟨_,e⟩)
    rw [u,seq,u]
  have top (m : ℕ) : rk w (s m) ≤ rk w ⟨z,h⟩ := by
    apply path_le
    change Path _ (enc z)
    rw [t,u];exact .single ⟨by simp [pair],m,read m⟩
  let L := ⨆ m, rk w (s m)
  have all (m : ℕ) : rk w (s m) ≤ L := Ordinal.le_iSup _ m
  have l : A < L := by
    have e0 : s 0 = a := Subtype.ext (enc_injective (u 0))
    have k : (1 : Ordinal) < ω ^ rk w (s 0) := by
      rw [e0];exact Ordinal.one_lt_omega0.trans_le (Ordinal.left_le_opow _ pos)
    have b : A < A * ω ^ rk w (s 0) := by simpa only [mul_one] using mul_lt_mul_of_pos_left k pos
    exact b.trans_le ((d 0).trans (all _))
  have fixed : ω ^ L = L := by
    apply le_antisymm _ (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
    rw [show L = ⨆ m, rk w (s m) from rfl,
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
    exact Ordinal.iSup_le fun m => (Ordinal.le_mul_right _ pos).trans ((d m).trans (all _))
  exact (epsilonAbove_le l fixed).trans (Ordinal.iSup_le top)

theorem next (w : GlobalWO) {a : Ordinal.{0}} (ha : a < B w) : epsilonAbove a < B w := by
  letI := w
  obtain ⟨n,l⟩ := large w ha
  have e : enc (point (n+1)).val = limitChild (n+2) := enc_seed (n+2)
  have p : Solid (enc (point (n+1)).val) := by
    rw [e];refine ⟨stair 1 (n+2),rfl,?_⟩;simp [Full,stair,Expr.columns]
  obtain ⟨z,_,h⟩ := pair_bound (k:=0) w _ p (bot_le.trans_lt l) (by rw [e];rfl) (e.symm ▸ pair_std n)
  have q := epsilonAbove_le (l.trans (epsilonAbove_lt _)) (epsilonAbove_fixed _)
  exact (q.trans h).trans_lt (Ordinal.typein_lt_type _ z)

#print axioms next
end R5Pos.Deep
