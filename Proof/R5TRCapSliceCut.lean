import R5TRCapSliceTape
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000
namespace R5TRCapSlice
open TBMS.Native R5WCode Encodable R5TRTrack R5TRSplit R5TRReadback R5TRLastWord R5TRPhysicalCover
noncomputable section
variable {X H Z : Expr} {i j p h : ℕ} {C : Column} {r : Route}

theorem insideCons {a : ℕ × ℕ} (X : Expr) (r : Route) :
    inside X (a :: r) = (lookup X a).bind (fun v => inside v.2 r) := by
  simp only [inside,List.foldl_cons,Option.bind_some]
  cases lookup X a with
  | none => simp only [Option.map_none,Option.bind_none]; induction r <;> simp_all
  | some v => rfl

/-- The right continuation consists of exactly two closing tokens per outer level. -/
theorem splitRoute (Z : Expr) (tail : Route) (t : ℕ) (le : j ≤ h)
    (get : column X (r,i) = some C) (atH : C.entries[h]? = some (p,H)) :
    let Y := surround Z (r ++ (i,h) :: tail) X
    let U := (inside X r).getD Expr.nil
    ∃ D P S, column Y (r,i) = some D ∧
      tapeOf X = P ++ (tapeOf (spliceRoot C j (portion U (i+1) t))).tail ++ S ∧
      tapeOf Y = P ++ (tapeOf (spliceRoot D j .nil)).tail ++ List.replicate (2*r.length) 0 := by
  induction r generalizing X with
  | nil =>
    change X.columns[i]? = some C at get
    obtain ⟨S,left⟩ := oldRow j t get
    have look : lookup X (i,h) = some (p,H) := by simp [lookup,get,atH]
    simp only [List.nil_append,surroundCons,look,Option.getD_some,List.length_nil,Nat.mul_zero,
      List.replicate_zero,List.append_nil]
    exact ⟨_,_,S,atFresh h p _ get,left,newRow _ get le (List.getElem?_eq_some_iff.mp atH).1 p⟩
  | cons a r ih =>
    obtain ⟨v,w⟩ := a
    simp only [column,insideCons] at get
    cases g : lookup X (v,w) with
    | none => simp [g] at get
    | some e =>
      obtain ⟨q,J⟩ := e
      rw [g,Option.bind_some] at get
      obtain ⟨B,f,z⟩ := Option.bind_eq_some_iff.mp g
      obtain ⟨D,P,S,d,l,u⟩ := ih (X:=J) get
      let K := surround Z (r ++ (i,h) :: tail) J
      obtain ⟨A,T,b,c⟩ := wrap K f z
      simp only [List.cons_append,surroundCons,g,Option.getD_some,column,insideCons,Option.bind_some,
        lookupFresh _ f z]
      refine ⟨D,A ++ P,S ++ T,?_,?_,?_⟩
      · exact d
      · rw [b,l]; simp only [List.append_assoc]
      rw [c,show tapeOf K = _ from u,List.length_cons,Nat.mul_add,Nat.mul_one,List.replicate_add]
      simp [List.replicate_succ]
end
end R5TRCapSlice
