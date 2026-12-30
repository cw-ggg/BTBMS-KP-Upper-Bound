import R5PosLimitClosure
/-! 一次复制两行，恰好达到低于 ω² 各层的下一共同不动点。 -/
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 25000000
noncomputable section
namespace R5Pos.LimitGraph
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
open IBLP.Shift.TR (latch series mass)
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal)
open OrdinalBridge.TbmsLower.Beyond (Valid seat)
open R5Pos.ZetaGraph (gate gate_eq)
variable {X A Y : Diagram} {P₀ : List Diagram}
open OrdinalBridge.TbmsLower.Beyond (block_fixed block_strict bounded seat_series)

def square (X : Diagram) := latch (after X) (seat (X.length+1) (after X).length tileRoot)

theorem square_eq (X : Diagram) : square X = gate X ++ [⟨1,[X.length+2,X.length+4],[]⟩] := by
  simp [square,latch,gate_eq,seat,tileRoot,TR.link,closedTop,after,pushLine]

theorem root_path : Path D tileRoot := Window.u_path.trans (Path.ofPrefix (by decide))

theorem root_rank : R tileRoot = 1 := by
  rw [succ_eq (sound030.ofPath root_path) (by decide) (by decide),show tileRoot.dropLast = [] from rfl,rank_empty]
  simp

theorem size (m : ℕ) : mass (List.replicate m tileRoot) = ω*m := by
  induction m with
  | zero => rw [List.replicate_zero,mass,Nat.cast_zero,mul_zero]
  | succ m ih =>
    rw [List.replicate_succ',TR.mass_app,ih,mass,mass,root_rank,Ordinal.opow_one,add_zero,Nat.cast_succ,mul_add,mul_one]

theorem small {u : Ordinal.{0}} (h : u < ω*ω) : u+1 < ω*ω :=
  (Ordinal.isSuccLimit_mul_right Ordinal.omega0_pos Ordinal.isSuccLimit_omega0).succ_lt h

theorem child (l : 0 < X.length) (m : ℕ) :
    series (after X) (seat (X.length+1) (after X).length tileRoot) m =
    X ++ TbmsLower.Beyond.block X (List.replicate m tileRoot) := seat_series l [] tileRoot m

theorem price (p : Path D (square X)) (ne : X ≠ []) : R (square X) = Limit.ceiling (R X) := by
  have l := List.length_pos_iff.mpr ne
  have valid (n : ℕ) : Valid (List.replicate n tileRoot) := by
    intro Y q
    obtain rfl := (List.mem_replicate.mp q).2
    exact root_path
  have g (n : ℕ) : Path D (X ++ TbmsLower.Beyond.block X (List.replicate (n+2) tileRoot)) := by
    have h := p.next (n+2) ((sound030.ofPath p).always _)
    rw [square,TR.full_latch p,child l] at h
    exact h
  have e : R (square X) = ⨆ n : ℕ, R (X ++ TbmsLower.Beyond.block X (List.replicate (n+2) tileRoot)) := by
    rw [square,TR.limit_latch p]
    exact iSup_congr fun n => congrArg IBLP.Shift.R (child l (n+2))
  apply le_antisymm
  · rw [e];apply Ordinal.iSup_le
    intro n
    have h := bounded _ (valid (n+2)) l (g n) (a:=R X) (phi_normal _).strictMono.le_apply
    rw [size] at h
    exact h.trans (((phi_normal _).monotone (Order.succ_le_iff.mpr (Limit.above _))).trans_eq
      (Limit.ceiling_fixed _ (small ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono
        (Ordinal.natCast_lt_omega0 _)))))
  apply Limit.family _ (mul_ne_zero Ordinal.omega0_ne_zero Ordinal.omega0_ne_zero)
  intro t ht
  have u : t < ω * (⨆ j : ℕ, (j : Ordinal.{0})) := by rw [Ordinal.iSup_natCast];exact ht
  rw [Ordinal.mul_iSup,Ordinal.lt_iSup_iff] at u
  obtain ⟨m,f⟩ := u
  have s : t < mass (List.replicate (m+2) tileRoot) := by
    rw [size];exact f.trans_le ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).monotone (Nat.cast_le.mpr (by omega)))
  rw [e]
  exact ⟨_,Order.succ_le_iff.mpr (block_strict (g m)),Ordinal.le_iSup _ m,block_fixed l (valid _) (g m) s⟩

theorem gap (p : Path D (square X)) (ne : X ≠ []) : R X < total ↔ R (square X) < total := by
  rw [price p ne]
  exact ⟨Limit.strict globalWO,fun h => (Limit.above _).trans h⟩

theorem barrier (p : Path D X) (lo : R X.dropLast < total) (hi : total ≤ R X) (ne : A ≠ []) :
    X ≠ square A := by
  rintro rfl
  have q := p
  rw [square_eq] at q lo
  rw [List.dropLast_concat] at lo
  exact hi.not_gt ((gap p ne).mp ((ZetaGraph.gap (q.trans (Path.append _ _)) ne).mpr lo))

#print axioms price
#print axioms gap
end R5Pos.LimitGraph
