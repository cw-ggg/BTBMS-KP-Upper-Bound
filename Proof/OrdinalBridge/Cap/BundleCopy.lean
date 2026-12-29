import OrdinalBridge.Cap.Bundle

/-! Preserve every internal mark before dropping the final control. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Reach
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
variable {a b u i j : ℕ} {V X : Diagram}

theorem end_pair (l : V.length=u) (p : V ++ full a b u i <+: X) :
    (IBLP.line X (pin u i+1)).pivot = b := by
  obtain ⟨Z,rfl⟩ := p
  cases i with
  | zero =>
    rw [full_zero,List.append_assoc,IBLP.line,Nat.add_sub_cancel,List.getElem?_append_right (by unfold pin;omega),
      show pin u 0-V.length=2 by unfold pin;omega];rfl
  | succ i =>
    rw [full_succ,←List.append_assoc V,←List.append_assoc V]
    have h : (V ++ full a b u i).length+1=pin u (i+1) := by rw [List.length_append,full_len];unfold pin;omega
    rw [List.append_assoc,List.append_assoc,IBLP.line,
      Nat.add_sub_cancel,List.getElem?_append_right (by omega),show pin u (i+1)-(V ++ full a b u i).length=1 by omega];rfl

theorem kept (l : V.length=u) (ab : a < b) (bu : b ≤ u) (p : V ++ full a b u i <+: X) :
    survives X (lip a b u j) (lip a b u i) (pin u i+1) = true := by
  have v : u+1 ≤ pin u i+1 := by unfold pin;omega
  rw [survives,trace,assigned ab bu,chase,if_neg (by omega),end_pair l p,show pin u i=u+1+3*i+1 by unfold pin;omega,chase,if_pos le_rfl,
    show (lip a b u j).pivot=u+1 by rfl];simp [show ¬ u+1+3*i+1 < u by omega]

theorem dry_transfer (l : V.length=u) (ab : a < b) (bu : b ≤ u) (p : V ++ full a b u i <+: X) :
    (full a b u i).map (transfer X (lip a b u j)) =
    (full a b u i).map (pushLine ((lip a b u j).ap X.length)) := by
  induction i with
  | zero =>
    have w := kept (j:=j) l ab bu p
    rw [full,bare]
    simp only [core,List.map_append,List.map_cons,List.map_nil,transfer,
      show (lip a b u 0).marks = [pin u 0+1] by rfl,List.filter_cons,w,if_true]
    rfl
  | succ i ih =>
    have w := kept (j:=j) l ab bu p
    rw [full_succ,←List.append_assoc V,←List.append_assoc V] at p
    have r := ih ((List.prefix_append _ _).trans ((List.prefix_append _ _).trans p))
    rw [full_succ,List.map_append,List.map_append,List.map_append,List.map_append,r]
    simp only [duo,List.map_cons,List.map_nil,transfer,
      show (lip a b u (i+1)).marks = [pin u (i+1)+1] by rfl,List.filter_cons,w,if_true]
    rfl

theorem relocate {f : ℕ → ℕ} {n : ℕ} (h : ∀ x, u < x → f x=x+n) :
    (full a b u i).map (pushLine f) = full (f a) (f b) (u+n) i := by
  have w (i : ℕ) (hi : 0 < i) : f (u+i)=u+n+i := by rw [h _ (by omega)];omega
  induction i with
  | zero =>
    rw [full_zero,full_zero]
    simp only [pack,core,star,List.map_append,List.map_cons,List.map_nil,pushLine,
      w 1 (by decide),w 2 (by decide),w 3 (by decide),w 4 (by decide)]
  | succ i ih =>
    have y (s : ℕ) : f (pin u (i+1)+s)=pin (u+n) (i+1)+s := by
      unfold pin;rw [h _ (by omega)];omega
    rw [full_succ,full_succ,List.map_append,List.map_append,ih]
    simp only [duo,lip,pushLine,List.map_cons,List.map_nil,w 1 (by decide),y 1,y 2,
      show f (pin u (i+1))=_ from y 0,Nat.add_zero]

theorem bundle_copy (l : V.length=u) (ab : a < b) (bu : b ≤ u) :
    copy (V ++ full a b u i) = (V ++ bare a b u i) ++ full (pin u i) (pin u i+1) (pin u i+1) i := by
  let X := V ++ full a b u i
  let f := (lip a b u i).ap X.length
  have len : X.length = pin u i + 2 := by rw [show X=V++_ from rfl,List.length_append,full_len];unfold pin;omega
  have x : f a = pin u i := by
    unfold f; rw [Line.ap,show (lip a b u i).minPt=a by rfl,show (lip a b u i).pivot=u+1 by rfl,
      if_neg (by omega),if_neg (by omega)];simp [lip,Line.atN]
  have y : f b = pin u i+1 := by
    unfold f; rw [Line.ap,show (lip a b u i).minPt=a by rfl,show (lip a b u i).pivot=u+1 by rfl,
      if_neg (by omega),if_neg (by omega)]
    simp only [lip,List.idxOf_cons_ne _ ab.ne,List.idxOf_cons_self];rfl
  have h (m : ℕ) (hm : u < m) : f m = m+(3+3*i) := by
    unfold f;rw [Line.ap,show (lip a b u i).minPt=a by rfl,show (lip a b u i).pivot=u+1 by rfl,
      if_neg (by omega),if_pos (show u+1 ≤ m from hm),len];unfold pin;omega
  have e : active X = lip a b u i := by unfold X;rw [full,←List.append_assoc,lastLine]
  have d : X.drop ((lip a b u i).pivot-1) = full a b u i := List.drop_left' (show V.length=u+1-1 by omega)
  have prev : X.dropLast = V ++ bare a b u i := by unfold X;rw [full,←List.append_assoc,List.dropLast_concat]
  change copy X = _
  rw [copy,e,d,prev,dry_transfer l ab bu (List.prefix_refl _),relocate h,x,y,
    show u+(3+3*i)=pin u i+1 by unfold pin;omega]

def runRows (i : ℕ) : ℕ → ℕ → Diagram
  | _,0 => []
  | c,n+1 => bare c (c+1) (c+1) i ++ runRows i (pin (c+1) i) n

theorem raw (l : V.length = u) (ab : a < b) (bu : b ≤ u) (n : ℕ) :
    (copies (V ++ full a b u i) n).dropLast = (V ++ bare a b u i) ++ runRows i (pin u i) n := by
  induction n generalizing V a b u with
  | zero => rw [copies,full,←List.append_assoc,List.dropLast_concat,runRows,List.append_nil]
  | succ n ih =>
    rw [Link.copies_tail,bundle_copy l ab bu,ih (by rw [List.length_append,bare_len];unfold pin;omega)
      (Nat.lt_succ_self _) le_rfl,runRows,List.append_assoc (V ++ bare a b u i)]

#print axioms kept
#print axioms bundle_copy
#print axioms raw
end
end OrdinalBridge.TbmsLower.Higher.Multi.Reach
