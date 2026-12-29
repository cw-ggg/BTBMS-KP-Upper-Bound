import OrdinalBridge.Cap.LocalStar

/-! Families of marked triples sharing two low points and the same first point. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Reach
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section

/-- Points of the last pair. Each additional star appends three rows. -/
def pin (u i : ℕ) := u+2+3*i
def lip (a b u i : ℕ) : Line := ⟨3,[a,b,u+1,pin u i,pin u i+1,pin u i+2],[pin u i+1]⟩
def duo (a b u i : ℕ) : Diagram :=
  [⟨2,[a,b,u+1,pin u i],[]⟩,⟨3,[a,b,u+1,pin u i,pin u i+1],[]⟩]
def bare (a b u : ℕ) : ℕ → Diagram
  | 0 => core a b u
  | i+1 => (bare a b u i ++ [lip a b u i]) ++ duo a b u (i+1)
def full (a b u i : ℕ) := bare a b u i ++ [lip a b u i]

variable {a b u i j : ℕ} {V : Diagram}
theorem full_zero : full a b u 0 = pack a b u := by simp [full,bare,pack,lip,pin,star]
theorem full_succ : full a b u (i+1) = (full a b u i ++ duo a b u (i+1)) ++ [lip a b u (i+1)] := rfl

theorem bare_len : (bare a b u i).length = 3+3*i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [bare,duo,ih];omega

theorem full_len : (full a b u i).length = 4+3*i := by simp [full,bare_len];omega

theorem assigned (ab : a < b) (bu : b ≤ u) : (lip a b u i).paired (pin u i+1) = b := by
  have l : u+1 < pin u i := by unfold pin;omega
  simp only [Line.paired,lip,List.idxOf_cons_ne _ (show a ≠ pin u i+1 by omega),
    List.idxOf_cons_ne _ (show b ≠ pin u i+1 by omega),List.idxOf_cons_ne _ (show u+1 ≠ pin u i+1 by omega),
    List.idxOf_cons_ne _ (show pin u i ≠ pin u i+1 by omega),List.idxOf_cons_self];rfl

theorem full_move {f : ℕ → ℕ} {n : ℕ} (l : Lift f u n) :
    (full a b u i).map (pushLine f) = full (f a) (f b) (u+n) i := by
  induction i with
  | zero => rw [full_zero,full_zero,pack_move l]
  | succ i ih =>
    have h (s : ℕ) : f (pin u (i+1)+s)=pin (u+n) (i+1)+s := by
      unfold pin;rw [l.high _ (by omega)];omega
    rw [full_succ,full_succ,List.map_append,List.map_append,ih]
    simp only [duo,lip,pushLine,List.map_cons,List.map_nil,l.next,h 1,h 2,show f (pin u (i+1))=_ from h 0,Nat.add_zero]

theorem full_band {s t : ℕ} (lo : t ≤ b) (hi : t ≤ u+1) (len : V.length=u)
    (path : Path IBLP.D (V ++ full a b u i)) : ∀ r ∈ full a b u i, StepUp.RowOK s t r := by
  induction i with
  | zero => rw [full_zero] at path ⊢;exact pack_band lo hi len path
  | succ i ih =>
    rw [full_succ,←List.append_assoc,←List.append_assoc] at path
    have q := (sound030.ofPath path).rows
    have shape : Shape (lip a b u (i+1)) (pin u (i+1)+2) := by
      let Z := V ++ full a b u i ++ duo a b u (i+1)
      have l : Z.length=pin u (i+1)+1 := by simp [Z,full_len,duo,pin,len];omega
      have w := q (Z.length+1) (by omega) (by change Z.length+1 ≤ (Z++[_]).length; simp)
      rw [IBLP.line,Nat.add_sub_cancel,List.getElem?_append_right (show Z.length ≤ Z.length from le_rfl),Nat.sub_self] at w
      rw [←show Z.length+1 = pin u (i+1)+2 by omega];exact w
    have inc := shape.inc
    simp only [lip,List.pairwise_cons,List.forall_mem_cons] at inc
    have prev := ih ((path.trans (Path.append _ _)).trans (Path.append _ _))
    rw [full_succ,List.append_assoc]
    refine List.forall_mem_append.mpr ⟨prev,?_⟩
    simp [duo]
    refine ⟨⟨by simp,fun _ => .inr hi⟩,⟨by simp,fun _ => .inr hi⟩,?_,fun _ => .inr ?_⟩
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨⟨1,by decide,by exact Nat.lt_succ_self 2,rfl⟩,by rw [assigned (by omega) (by omega)];exact lo⟩
    change t ≤ pin u (i+1);unfold pin;omega

#print axioms full_move
#print axioms full_band
end
end OrdinalBridge.TbmsLower.Higher.Multi.Reach
