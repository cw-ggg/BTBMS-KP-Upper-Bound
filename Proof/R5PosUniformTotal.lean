import R5PosUniformMix
set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section
namespace R5Pos.Translate
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open R5TRExtraComplete (globalWO)
open R5Pos.Graph (total ρ)
open R4Validity (enc)
open Uniform (index Mix laterNext)
open UniformGraph (last last_rank)
variable {V X : Diagram}

theorem generated_cut (v : 0 < V.length) (p : Path D (last V)) (X : Diagram) :
    R X < R (last V) ↔ ∃ a, Mix (R V) a ∧ R X < a := by
  rw [last_rank v p,Uniform.mix_iff]

theorem one_step (x : BTBMS.Std) (n : ℕ) (d : index (enc x.val) ≤ n+2) :
    laterNext (R (image x)) < R (image (point (n+3))) ∧
    ∀ a, Mix (R (image x)) a → a < R (image (point (n+3))) := by
  rw [rank,rank]
  have e := Uniform.later_bound globalWO n ((Uniform.decode globalWO x _).mpr d).le
  exact ⟨e,fun _ h => (h.bound (Uniform.complete_next _) (Uniform.later_gt _)).trans e⟩

theorem code_last (x : BTBMS.Std) (n : ℕ) (d : index (enc x.val) ≤ n+2)
    (v : 0 < (image x).length) (p : Path D (last (image x))) :
    ∃ y, image y = last (image x) ∧ index (enc y.val) ≤ n+3 := by
  have l := (last_rank v p).trans_lt (one_step x n d).1
  obtain ⟨y,e,_⟩ := (range p).mp (l.trans (by rw [rank];letI := globalWO;exact Ordinal.typein_lt_type BTBMS.Std.lt _))
  exact ⟨y,e,(decode y _).mp ((rank_lt_iff (path y) (path _)).mp ((congrArg R e).trans_lt l))⟩

def Bounded (X : Diagram) := ∃ n, ∀ x : BTBMS.Std,
    keys (image x) ≤ keys X → index (enc x.val) ≤ n

theorem left : total < R U ↔ ∃ n : ℕ, ¬Bounded (op U (n+2)) := by
  rw [expand_lim (sound030.ofPath Window.u_path) (by decide),Ordinal.lt_iSup_iff]
  constructor
  · rintro ⟨n,l⟩
    exact ⟨n,fun h => l.not_ge ((strict_cut (Window.u_path.next _ ((sound030.ofPath Window.u_path).always _))).mpr h).le⟩
  rintro ⟨n,h⟩
  have s := sound030.ofPath Window.u_path
  have a : total ≤ R (op U (n+2)) := not_lt.mp (fun l => h ((strict_cut (Window.u_path.next _ (s.always _))).mp l))
  have u := a.trans_lt (step_lt s ⟨by decide,n+2,rfl⟩)
  rwa [expand_lim s (by decide),Ordinal.lt_iSup_iff] at u

theorem right : R U < total ↔ Bounded U := strict_cut Window.u_path

theorem equal : R U = total ↔ ¬Bounded U ∧ ∀ n : ℕ, Bounded (op U (n+2)) := by
  rw [←right,←not_exists_not,←left]
  exact ⟨fun e => ⟨e.not_lt,e.not_gt⟩,fun h => le_antisymm (not_lt.mp h.2) (not_lt.mp h.1)⟩

#print axioms generated_cut
#print axioms one_step
#print axioms code_last
#print axioms left
#print axioms right
#print axioms equal
end R5Pos.Translate
