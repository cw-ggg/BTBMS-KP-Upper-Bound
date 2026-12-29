import R5TriLowerGraph

/-! 在局部槽内再展开一颗星。梯长无界，所有梯共用一个名字。 -/
set_option autoImplicit false
noncomputable section
namespace R5TriLower
open IBLP IBLP.WF030 IBLP.Shift Ordinal OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi R5KBandsIterate
open R5Tbms (Reopen crownRoot reusable_packet)
open Marked (tri ladder ladder_next)
open Nested (Key Sub)
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def T := Marked.start Z 19

theorem address : fromLimit 0 (stem ++ branch ++ [2,0]) = T := by cbv

theorem path : Path IBLP.D T := by rw [←address,List.append_assoc];exact via _

theorem original : fromLimit 0 ([3,0,2,0,1,2,0,0,0] ++ List.replicate 10 1 ++ branch ++ [2,0]) = T := by
  rw [←address];rfl

theorem expands (n : ℕ) : op T (n+2) = Z ++ ladder 19 (n+2) := by
  have e : Z.length = 19+1 := rfl
  have f : (Z ++ tri 19).length = 22+1 := rfl
  rw [expand_op (by decide),expand,T,Link.copies_tail,Marked.slide e,Marked.raw f,
    show (Marked.start Z 19).length-1 = (Z ++ tri 19).length from rfl,List.drop_left,
    show (Marked.start Z 19).dropLast = Z ++ tri 19 from List.dropLast_concat,
    ladder.eq_2 19 (n+1),←List.append_assoc]
  exact Next.dry_ladder f _ _

theorem ranks : R T = ⨆ n, R (Z ++ ladder 19 (n+2)) := by
  rw [expand_lim (sound030.ofPath path) (by decide)];simp_rw [expands]

theorem ladder_inc : StrictMono (fun n : ℕ => R (Z ++ ladder 19 (n+2))) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have p := (sound030.ofPath path).next (n+3)
  rw [expands (n+1),ladder_next 19 (n+2),←List.append_assoc] at p
  rw [show n+1+2 = n+2+1 from rfl,ladder_next 19 (n+2),←List.append_assoc]
  exact proper_lt p (List.prefix_append _ _) (by simp [tri])

variable {V : Diagram} {m : Key} {c : ℕ}
/-- Adapt the local slot transitions of `Next.build_ladder` to a reopened root. -/
theorem issue {a : O} (s : Reopen a crownRoot (m.add c (c+1) (c+1)) (c+1) V)
    (e : V.length = c+1) (i : ℕ) : ∃ k t, Reopen a crownRoot k t (V ++ ladder c i) := by
  induction i generalizing V m c with
  | zero => simp only [ladder,List.append_nil];exact ⟨_,_,s⟩
  | succ i ih =>
    have a := s.next (.inr ⟨m,c,c+1,c+1,Sub.refl _,.one _⟩)
    rw [e] at a
    have b := a.next (.inr ⟨m,c,c+1,c+2,Sub.refl _,.two _ _⟩)
    rw [List.length_append,e,List.length_singleton] at b
    have d := b.next (.inr ⟨m,c,c+1,c+2,Sub.refl _,.three _ _ (by omega)⟩)
    simp only [List.length_append,e,List.length_singleton,List.append_assoc] at d
    rw [ladder,←List.append_assoc]
    exact ih (c:=c+3) (m:=m.add c (c+1) (c+2)) d (by rw [List.length_append,e];rfl)

theorem strict : R T < A := by
  obtain ⟨_,l,h⟩ := room (YNext.Omega.J_upper.trans_lt (start ord))
  rw [ranks]
  refine lt_of_le_of_lt (Ordinal.iSup_le ?_) l
  intro i
  obtain ⟨_,_,b⟩ := issue built rfl (i+2)
  apply h b reusable_packet
  rw [←expands]; exact path.next _ ((sound030.ofPath path).always _)

theorem result :
    letI := R5TRExtraComplete.globalWO
    R J < diagonalRank (R J) ∧ diagonalRank (R J) < R Z ∧ R Z < R T ∧ R T < R U ∧
    R T < A ∧ A < typein BTBMS.Std.lt R5KLowerGap.tip ∧
    typein BTBMS.Std.lt R5KLowerGap.tip < type BTBMS.Std.lt := by
  have u : Path IBLP.D U := words.2.1 ▸ below_run (.here IBLP.D) [1,1]
  exact ⟨old.1,old.2.1,(rank_lt_iff reach path).mpr (by decide +kernel),
    (rank_lt_iff path u).mpr (by decide +kernel),strict,position.2.2.2.2⟩

#print axioms original
#print axioms ranks
#print axioms ladder_inc
#print axioms result
end R5TriLower
