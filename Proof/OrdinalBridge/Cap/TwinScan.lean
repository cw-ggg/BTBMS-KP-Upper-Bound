import OrdinalBridge.Cap.Twin

/-! Scan the translated five-row blocks with the original blank book. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Next
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
namespace Twin
variable {V : Diagram} {c : ℕ}

theorem empty_mark {r : Line} (X : Diagram) (n : ℕ) {m : ℕ} (e : r.marks = [m])
    (h : r.pts.Pairwise (· ≤ ·)) : markCompletion X (List.replicate n []) r = r := by
  have rr : record X (List.replicate n []) r m = [] := by
    simp only [record,List.getElem?_replicate];split <;> rfl
  have o : ordered r.pts = r.pts := List.mergeSort_eq_self (· ≤ ·) h
  simp [markCompletion,e,rr,o]

  rw [show IBLP.ordered [m] = [m] by simp [IBLP.ordered],←e]

theorem one (U : Diagram) (b : ℕ) (r : Line) (t : Diagram)
    (h : markCompletion U (List.replicate b []) r = r) (e : (IBLP.line U r.center).father ≤ r.pivot) :
    scan (r::t).length U (List.replicate b []) (r::t) =
      scan t.length (U++[r]) (List.replicate (b+1) []) t := by
  rw [List.length_cons,step_scan,h,noGap e,List.replicate_add];rfl

theorem clean (l : V.length = c+3) (h : (IBLP.line V (c+3)).father ≤ c+2) (n b : ℕ) :
    scan (blocks c n).length V (List.replicate b []) (blocks c n) = V ++ blocks c n := by
  induction n generalizing c V b with
  | zero => simp [blocks,scan]
  | succ n ih =>
    rw [blocks,←List.append_assoc]
    let W := V ++ five c
    have g : (IBLP.line W (c+5+3)).father ≤ c+5+2 := by
      rw [IBLP.line,show W=V++five c by rfl,List.getElem?_append_right (by omega),l,
        show c+5+3-1-(c+3)=4 by omega];exact le_rfl
    have e (T : Diagram) : (IBLP.line (V++T) (c+3)).father ≤ c+2 := by
      rw [IBLP.line,List.getElem?_append_left (by omega)];exact h
    have f (T : Diagram) : (IBLP.line (V++(r1 c :: T)) (c+4)).father ≤ c+3 := by
      rw [IBLP.line,List.getElem?_append_right (by omega),l,show c+4-1-(c+3)=0 by omega];exact le_rfl
    have a (U : Diagram) (i : ℕ) : markCompletion U (List.replicate i []) (r3 c) = r3 c := by
      apply empty_mark _ _ (m:=c+5) rfl
      simp [r3,List.pairwise_cons]
    have d (U : Diagram) (i : ℕ) : markCompletion U (List.replicate i []) (r5 c) = r5 c := by
      apply empty_mark _ _ (m:=c+7) rfl
      simp [r5,List.pairwise_cons]
    simp only [five,List.cons_append,List.nil_append]
    rw [one V b (r1 c) _ rfl h,one _ _ (r2 c) _ rfl (e _),List.append_assoc]
    simp only [List.singleton_append]
    rw [one _ _ _ _ (a _ _) (f _),List.append_assoc,one _ _ (r4 c) _ rfl (e _),List.append_assoc]
    simp only [List.cons_append,List.nil_append]
    rw [one _ _ _ _ (d _ _) (f _),List.append_assoc]
    exact ih (by rw [List.length_append,l];rfl) g _

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem positive : 0 < (active (op top 3)).pivot := by
  rw [next_window,Marked.address];decide

theorem children (n : ℕ) : op (op top 3) (n+2) = first ++ blocks 7 (n+1) := by
  have p : (op top 3).dropLast = first := by rw [next_window,first,Marked.address];rfl
  have l : (op top 3).length-1 = first.length := by rw [next_window,first,Marked.address];rfl
  rw [expand_op positive,expand,copies_three,List.dropLast_concat,l,List.drop_left,p]
  apply clean (by rw [first,Marked.address];rfl)
  rw [first,Marked.address];exact le_rfl

theorem path_three : Path IBLP.D (op top 3) := top_path.next 3 ((sound030.ofPath top_path).always _)

theorem rank_three : R (op top 3) = ⨆ n : ℕ, R (first ++ blocks 7 (n+1)) := by
  rw [expand_lim (sound030.ofPath path_three) positive];simp_rw [children]

theorem blocks_next (c n : ℕ) : blocks c (n+1) = blocks c n ++ five (c+5*n) := by
  induction n generalizing c with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks.eq_2 c (n+1),ih,blocks.eq_2 c n,List.append_assoc,show c+5+5*n=c+5*(n+1) by omega]

theorem strict_three (n : ℕ) : R (op (op top 3) (n+2)) < R (op (op top 3) (n+3)) := by
  have p := (sound030.ofPath path_three).next (n+3)
  rw [children (n+1),blocks_next 7 (n+1),←List.append_assoc] at p ⊢
  rw [children n]
  exact proper_lt p (List.prefix_append _ _) (by simp [five])

#print axioms clean
#print axioms children
#print axioms rank_three
#print axioms strict_three
end Twin
end
end OrdinalBridge.TbmsLower.Higher.Multi.Next
