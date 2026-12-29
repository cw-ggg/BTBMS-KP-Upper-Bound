import OrdinalBridge.TbmsClosed
import OrdinalBridge.Graft

/-! Normal functions on actual iBLP tails. Every use of concatenation is
restricted to inputs whose joined diagram has a path from 030. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Ladder
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal
open scoped Ordinal
noncomputable section
variable {V Y : Diagram} {m : ℕ} {a : Ordinal.{0}}

abbrev indexFn (m : ℕ) : Ordinal.{0} → Ordinal.{0} := deriv (phi m)

theorem decor_rank (v : 0 < V.length) (py : Path IBLP.D Y)
    (p : Path IBLP.D (decor V m Y)) (base : R V = indexFn m a) :
    R (decor V m Y) = indexFn m (a + ω ^ R Y) := by
  induction sy : R Y using WellFoundedLT.induction generalizing V Y a with
  | ind d ih =>
    have q : Path IBLP.D (V ++ block V m) := p.trans (Path.append _ _)
    have r := (sound030.ofPath q).rows
    by_cases ny : Y = []
    · subst Y
      rw [←sy,rank_empty,opow_zero,decor,List.map_nil,List.append_nil]
      rw [block_rank v q,base,←Order.succ_eq_add_one]
      exact (deriv_succ _ a).symm
    have s := sound030.ofPath py
    have small (i) : R (op Y i) < d := (step_lt s ⟨ny,i,rfl⟩).trans_eq sy
    have normal : Order.IsNormal (indexFn m) := isNormal_deriv _
    rw [expand_lim (sound030.ofPath p) (decor_pos r py ny),←sy]
    rw [decor_join r] at p ⊢
    by_cases cut : (active Y).pivot=0
    · let W := block V m ++ Y.dropLast.map (anchor V m r).ren
      have aux (i : ℕ) (t : Path IBLP.D (series V W i)) :
          R (series V W i) = indexFn m (a+ω ^ R Y.dropLast * i) := by
        induction i with
        | zero => simpa [series]
        | succ i hi =>
          have g : Path IBLP.D (series V W i) := t.trans (Path.append _ _)
          rw [show series V W (i+1) = decor (series V W i) m Y.dropLast from
            copies_next v r Y.dropLast i] at t ⊢
          rw [Nat.cast_succ,mul_add_one,←add_assoc]
          exact ih _ (small 0) (by rw [series_len];omega) (py.next _ (s.always 0)) t (hi g) rfl
      rw [succ_eq s ny cut,opow_succ]
      have e : (⨆ i : ℕ, ω ^ R Y.dropLast * ((i+2 : ℕ) : Ordinal.{0})) =
          ω ^ R Y.dropLast * ω := by
        rw [←(isNormal_mul_right (opow_pos _ omega0_pos)).map_iSup bddAbove_of_small,nat_limit]
      rw [←e,(isNormal_add_right _).map_iSup bddAbove_of_small,normal.map_iSup bddAbove_of_small]
      apply iSup_congr
      intro n
      have t := p.next (n+2) ((sound030.ofPath p).always _)
      have eq : op ((anchor V m r).join Y) (n+2) = series V W (n+2) :=
        flat_cases r (ne V m) py ny cut p n
      rw [eq] at t ⊢
      exact aux _ t
    rw [expand_lim s (Nat.pos_of_ne_zero cut),
      (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,
      (isNormal_add_right _).map_iSup bddAbove_of_small,normal.map_iSup bddAbove_of_small]
    apply iSup_congr
    intro n
    have t := p.next (n+2) ((sound030.ofPath p).always _)
    rw [pos_tail _ py (Nat.pos_of_ne_zero cut),←decor_join r] at t ⊢
    exact ih _ (small _) v (py.next _ (s.always _)) t base rfl

#print axioms decor_rank
end
end OrdinalBridge.TbmsLower.Ladder

namespace OrdinalBridge.Graft
open IBLP IBLP.WF030 IBLP.Shift TbmsLower TbmsLower.Ladder Ordinal
open scoped Ordinal
noncomputable section
variable {X Y Z : Diagram} {a : Ordinal.{0}}

theorem decor_zero (X Y : Diagram) : decor X 0 Y = graft X Y := by
  have e : (fun i : ℕ => if i=0 then X.length+1 else X.length+(block X 0).length+i) =
      (fun i => X.length+1+i) := by
    funext i; cases i <;> rfl
  rw [decor,e]; rfl

theorem graft_rank (nx : X ≠ []) (py : Path D Y) (p : Path D (graft X Y))
    (base : R X = eps a) : R (graft X Y) = eps (a + ω ^ R Y) := by
  have e : indexFn 0 = eps := by rw [indexFn,Nat.cast_zero,phi,if_pos rfl]
  rw [←decor_zero] at p ⊢
  rw [←e] at base ⊢
  exact decor_rank (List.length_pos_iff.mpr nx) py p base

theorem path_down (py : Path D Y) (p : Path D (graft X Y)) (d : Path Y Z) :
    Path D (graft X Z) := by
  induction d with
  | here => exact p
  | @next Z d n _ ih =>
    by_cases nz : Z = []
    · subst Z; have e : op [] n = [] := by rw [op,if_pos (Or.inr (by rfl))]; rfl
      rwa [e]
    by_cases c : (active Z).pivot = 0
    · rw [op,if_pos (Or.inr c),←graft_drop X nz]
      exact ih.trans (Path.ofPrefix (List.dropLast_prefix _))
    rw [←graft_pos_step (py.trans d) ih (Nat.pos_of_ne_zero c)]
    exact ih.next _ ((sound030.ofPath ih).always _)

#print axioms graft_rank
#print axioms path_down
end
end OrdinalBridge.Graft
