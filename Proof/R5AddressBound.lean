import R5AddressCarry

/-! 尾段中的 1 保持行数与前缀。用最后一行的周期和点集作有限计数。 -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace R5Address
open IBLP IBLP.WF030 IBLP.Shift
variable {X Z : Diagram} {i : Ordinal.{0}} {n m j : ℕ}

def walk (Z : Diagram) (n : ℕ) := run op Z (List.replicate n 1)

theorem next (Z : Diagram) (n : ℕ) : walk Z (n+1) = op (walk Z n) 1 := by
  rw [walk,List.replicate_succ',run,List.foldl_append];rfl

theorem split_ones (t : trace i Z (List.replicate m 1)) (l : n ≤ m) :
    trace i (walk Z n) (List.replicate (m-n) 1) := by
  induction n with
  | zero => exact t
  | succ n ih =>
    have a := ih (by omega)
    rw [show m-n = m-(n+1)+1 by omega,List.replicate_succ] at a
    rw [next];exact a.2

theorem pivot (t : trace i Z (List.replicate m 1)) (l : n < m) :
    0 < (active (walk Z n)).pivot := by
  have a := split_ones t l.le
  rw [show m-n = m-(n+1)+1 by omega,List.replicate_succ] at a
  have u : nextAt i (walk Z n) 1 := a.1
  exact Nat.pos_of_ne_zero fun h => exclusive ⟨h,u.2 0 (by decide)⟩ u

theorem rows (p : Path D Z) (t : trace i Z (List.replicate m 1)) (l : n ≤ m) :
    (walk Z n).length = Z.length ∧ (walk Z n).dropLast = Z.dropLast := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have s : Sound (walk Z n) := sound030.ofPath (below_run p _)
    have h := one s (pivot t l)
    rw [next]
    refine ⟨h.trans a,?_⟩
    have e : (walk Z n).dropLast <+: op (walk Z n) 1 := s.nested (by decide : 0 ≤ 1)
    rw [List.dropLast_eq_take,h,← List.length_dropLast,← List.prefix_iff_eq_take.mp e,b]

theorem decrease (p : Path D Z) (t : trace i Z (List.replicate m 1)) (l : n < j) (q : j ≤ m) :
    R (walk Z j) < R (walk Z n) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have s : Sound (walk Z j) := sound030.ofPath (below_run p _)
    have r := s.ready (pivot t q)
    have a : R (walk Z (j+1)) < R (walk Z j) := by
      rw [next]
      exact step_lt s ⟨List.ne_nil_of_length_pos (by have := r.2.1;omega),1,rfl⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|b
    · exact a
    exact a.trans (ih b (by omega))

theorem key_eq (a : X ≠ []) (b : Z ≠ []) (e : X.dropLast = Z.dropLast)
    (f : (active X).period = (active Z).period) (g : (active X).pts = (active Z).pts) :
    keys X = keys Z := by
  have k : (active X).key = (active Z).key := by rw [Line.key,Line.key,f,g]
  rw [active,active,List.getLast?_eq_some_getLast a,List.getLast?_eq_some_getLast b] at k
  have both (T : Diagram) (q : T ≠ []) : keys T = keys T.dropLast ++ [(T.getLast q).key] := by
    exact (congrArg keys (List.dropLast_append_getLast q)).symm.trans (List.map_append ..)
  rw [both X a,both Z b,e,show (X.getLast a).key = (Z.getLast b).key from k]

theorem count (p : Path D Z) (ne : Z ≠ []) (t : trace i Z (List.replicate m 1)) :
    m < (Z.length+1) * 2^(Z.length+1) := by
  let N := Z.length
  let A (k : Fin (m+1)) := walk Z k.val
  have path (k) : Path D (A k) := below_run p _
  have len (k) : (A k).length = N := (rows p t (Nat.le_of_lt_succ k.isLt)).1
  have nz (k) : A k ≠ [] := List.ne_nil_of_length_pos (by rw [len]; exact List.length_pos_iff.mpr ne)
  have sh (k) : Shape (active (A k)) N := by
    rw [← len k];exact (sound030.ofPath (path k)).rows.top (List.length_pos_iff.mpr (nz k))
  have hb (k) : (active (A k)).period < N+1 := by
    have sub : (active (A k)).pts ⊆ List.range (N+1) := by
      intro x a;exact List.mem_range.mpr (Nat.lt_succ_of_le ((sh k).bounded a))
    exact (sh k).len.trans_le (by simpa using (sh k).inc.nodup.length_le_of_subset sub)
  let F (k : Fin (m+1)) : Fin (N+1) × (Fin (N+1) → Bool) :=
    (⟨_,hb k⟩, fun u => decide (u.val ∈ (active (A k)).pts))
  have inject : Function.Injective F := by
    intro u v h
    have d : (A u).dropLast = (A v).dropLast :=
      (rows p t (Nat.le_of_lt_succ u.isLt)).2.trans (rows p t (Nat.le_of_lt_succ v.isLt)).2.symm
    have e : (active (A u)).period = (active (A v)).period := congrArg (fun x => x.1.val) h
    have a : (active (A u)).pts = (active (A v)).pts := by
      apply (sh u).inc.eq_of_mem_iff (sh v).inc
      intro z
      by_cases w : z ≤ N
      · have r := congrFun (congrArg Prod.snd h) ⟨z,Nat.lt_succ_of_le w⟩
        exact ⟨fun b => of_decide_eq_true (r.symm.trans (decide_eq_true b)),
          fun b => of_decide_eq_true (r.trans (decide_eq_true b))⟩
      exact ⟨fun b => (w ((sh u).bounded b)).elim,fun b => (w ((sh v).bounded b)).elim⟩
    have f := sound030.unique (path u) (path v) (key_eq (nz _) (nz _) d e a)
    apply Fin.ext
    exact le_antisymm
      (le_of_not_gt fun l => (decrease p t l (Nat.le_of_lt_succ u.isLt)).ne (congrArg R f))
      (le_of_not_gt fun l => (decrease p t l (Nat.le_of_lt_succ v.isLt)).ne (congrArg R f.symm))
  have b := Fintype.card_le_of_injective F inject
  apply Nat.lt_of_succ_le
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool] using b

end R5Address
