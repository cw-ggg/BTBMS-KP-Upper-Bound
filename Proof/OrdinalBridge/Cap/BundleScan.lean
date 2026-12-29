import OrdinalBridge.Cap.BundleCopy

/-! Compute the original scan of a complete stream of copied blocks. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Reach
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
variable {a b u i j : ℕ} {V X Y : Diagram}

def Dry (V X : Diagram) := ∀ (n : ℕ) (Y : Diagram),
  scan (X ++ Y).length V (List.replicate n []) (X ++ Y) =
    scan Y.length (V ++ X) (List.replicate (n+X.length) []) Y

theorem Dry.join (x : Dry V X) (y : Dry (V ++ X) Y) : Dry V (X ++ Y) := by
  intro n T
  rw [List.append_assoc,x,y,List.length_append,Nat.add_assoc,List.append_assoc V]

theorem Dry.finish (x : Dry V X) (n : ℕ) : scan X.length V (List.replicate n []) X = V ++ X := by
  simpa [scan] using x n []

theorem Dry.line {r : Line} (h : ∀ n, markCompletion V (List.replicate n []) r = r)
    (e : (IBLP.line V r.center).father ≤ r.pivot) : Dry V [r] := by
  intro n T
  rw [List.singleton_append];exact Next.Twin.one _ _ _ _ (h n) e

theorem Dry.duo (f : (IBLP.line X (u+1)).father ≤ b)
    (x : u+1 ≤ X.length) : Dry X (duo a b u i) := by
  unfold Reach.duo
  change Dry X ([_] ++ [_])
  refine Dry.join (Dry.line (fun _ => rfl) f) (Dry.line (fun _ => rfl) ?_)
  change (IBLP.line (X ++ _) (u+1)).father ≤ b
  rw [IBLP.line,List.getElem?_append_left (by omega)];exact f

theorem fixed {T : Diagram} (u b : ℕ) (x : u+1 ≤ T.length) (f : (IBLP.line T (u+1)).father ≤ b) :
    (IBLP.line (T ++ X) (u+1)).father ≤ b := by
  rw [IBLP.line,List.getElem?_append_left (by omega)];exact f

theorem anchor (l : V.length = u) :
    (IBLP.line (V ++ full a b u i) (u+1)).father ≤ b := by
  induction i with
  | zero =>
    rw [full_zero,IBLP.line,List.getElem?_append_right (by omega),show u+1-1-V.length=0 by omega];exact le_rfl
  | succ i ih =>
    rw [full_succ,List.append_assoc (full ..),←List.append_assoc]
    exact fixed _ _ (by rw [List.length_append,full_len];omega) ih

theorem lip_guard (l : V.length=u) : (IBLP.line (V ++ bare a b u i) (pin u i)).father ≤ u+1 := by
  cases i with
  | zero =>
    rw [IBLP.line,List.getElem?_append_right (by unfold pin;omega),show pin u 0-1-V.length=1 by unfold pin;omega];exact le_rfl
  | succ i =>
    change (IBLP.line (V ++ (full a b u i ++ duo a b u (i+1))) _).father ≤ _
    rw [←List.append_assoc,IBLP.line,List.getElem?_append_right (by rw [List.length_append,full_len];unfold pin;omega),
      show pin u (i+1)-1-(V ++ full a b u i).length=0 by rw [List.length_append,full_len];unfold pin;omega]
    exact le_rfl

theorem bare_dry (l : V.length = u) (ab : a < b) (bu : b ≤ u) (i : ℕ) : Dry V (bare a b u i) := by
  induction i with
  | zero =>
    change Dry V ([⟨1,[a,b,u+1],[]⟩] ++ duo a b u 0)
    refine Dry.join ?_ (Dry.duo ?_ (by simp [l]))
    · intro n T
      rw [List.singleton_append,List.length_cons,step_scan,List.length_singleton,List.replicate_add];rfl
    rw [IBLP.line,List.getElem?_append_right (by omega),show u+1-1-V.length=0 by omega];exact le_rfl
  | succ i ih =>
    change Dry V (full a b u i ++ duo a b u (i+1))
    refine Dry.join (ih.join (Dry.line ?_ (lip_guard l))) (Dry.duo (anchor l) (by rw [List.length_append,full_len];omega))
    intro n
    apply Next.Twin.empty_mark _ _ (m:=pin u i+1) rfl
    simp [lip,pin,List.pairwise_cons];omega

theorem runs_dry (l : V.length = u+1) (n : ℕ) : Dry V (runRows i u n) := by
  induction n generalizing V u with
  | zero => intro m X;simp [runRows]
  | succ n ih =>
    rw [runRows]
    exact (bare_dry l (Nat.lt_succ_self _) le_rfl _).join (ih (by rw [List.length_append,bare_len];unfold pin;omega))

theorem bundle_op (l : V.length=u) (ab : a < b) (bu : b ≤ u) (n : ℕ) :
    op (V ++ full a b u i) (n+2) = V ++ bare a b u i ++ runRows i (pin u i) (n+1) := by
  rw [expand_op (by rw [full,←List.append_assoc,lastLine];exact Nat.zero_lt_succ _),expand,raw l ab bu,
    show (V ++ full a b u i).length-1 = (V ++ bare a b u i).length by simp [full],List.drop_left,
    show (V ++ full a b u i).dropLast = V ++ bare a b u i by rw [full,←List.append_assoc,List.dropLast_concat]]
  exact (runs_dry (by rw [List.length_append,bare_len];unfold pin;omega) _).finish _

#print axioms bare_dry
#print axioms bundle_op
end
end OrdinalBridge.TbmsLower.Higher.Multi.Reach
