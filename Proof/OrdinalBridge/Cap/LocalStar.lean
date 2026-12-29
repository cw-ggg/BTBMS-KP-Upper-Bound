import OrdinalBridge.Cap.NextCheck

/-! Move a four-row marked block from the global root to a local opening. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Reach
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section

def core (a b u : ℕ) : Diagram := [⟨1,[a,b,u+1],[]⟩,⟨2,[a,b,u+1,u+2],[]⟩,⟨3,[a,b,u+1,u+2,u+3],[]⟩]
def star (a b u : ℕ) : Line := ⟨3,[a,b,u+1,u+2,u+3,u+4],[u+3]⟩
def pack (a b u : ℕ) := core a b u ++ [star a b u]
def tagged (V : Diagram) (a b : ℕ) := V ++ pack a b V.length

variable {a b u : ℕ} {V : Diagram}

theorem tagged_eq : tagged V a b = V ++ core a b V.length ++ [star a b V.length] :=
  (List.append_assoc ..).symm

theorem paired (ab : a < b) (bu : b ≤ u) : (star a b u).paired (u+3) = b := by
  simp only [Line.paired,star,List.idxOf_cons_ne _ (show a ≠ u+3 by omega),
    List.idxOf_cons_ne _ (show b ≠ u+3 by omega),List.idxOf_cons_ne _ (show u+1 ≠ u+3 by omega),
    List.idxOf_cons_ne _ (show u+2 ≠ u+3 by omega),List.idxOf_cons_self];rfl

theorem traced (ab : a < b) (bu : b ≤ V.length) :
    trace (tagged V a b) (star a b V.length) (V.length+3) = [V.length+3] := by
  have h : (IBLP.line (tagged V a b) (V.length+3)).pivot = b := by
    rw [IBLP.line,tagged,List.getElem?_append_right (by omega),show V.length+3-1-V.length=2 by omega];rfl
  rw [trace,paired ab bu,chase,if_neg (by omega),h,chase,if_pos le_rfl]

theorem shift (ab : a < b) (bu : b ≤ V.length) :
    copy (tagged V a b) = Marked.start (V ++ core a b V.length) (V.length+2) := by
  let u := V.length
  let f := (star a b u).ap (u+4)
  have len : (tagged V a b).length = u+4 := by rw [tagged,List.length_append];rfl
  have ub : b ≤ u := bu
  have x : f a = u+2 := by
    unfold f; rw [Line.ap,show (star a b u).minPt=a by rfl,show (star a b u).pivot=u+1 by rfl,
      if_neg (by omega),if_neg (by omega)];simp [star,Line.atN]
  have y : f b = u+3 := by
    unfold f; rw [Line.ap,show (star a b u).minPt=a by rfl,show (star a b u).pivot=u+1 by rfl,
      if_neg (by omega),if_neg (by omega)]
    simp only [star,List.idxOf_cons_ne _ ab.ne,List.idxOf_cons_self];rfl
  have c (i : ℕ) (p : u+1 ≤ i) : f i = i+3 := by
    unfold f;rw [Line.ap,show (star a b u).minPt=a by rfl,show (star a b u).pivot=u+1 by rfl,
      if_neg (by omega),if_pos p];omega
  have g : (star a b u).marks.filter (survives (tagged V a b) (star a b u) (star a b u)) = [u+3] := by
    have t : survives (tagged V a b) (star a b u) (star a b u) (u+3) = true := by
      rw [survives,traced ab bu,show (star a b u).pivot=u+1 by rfl];simp [u]
    change [u+3].filter _ = _
    rw [List.filter_cons,t];rfl
  have e : active (tagged V a b) = star a b u := by rw [tagged_eq,lastLine]
  have d : (tagged V a b).drop ((star a b u).pivot-1) = pack a b u := List.drop_left' (show V.length=u+1-1 by rfl)
  have prev : (tagged V a b).dropLast = V ++ core a b u := by rw [tagged_eq,List.dropLast_concat]
  change copy (tagged V a b) = Marked.start (V ++ core a b u) (u+2)
  rw [copy,e,d,prev,Marked.start,List.append_assoc (V ++ core a b u)]
  apply congrArg (V ++ core a b u ++ ·)
  have last : transfer (tagged V a b) (star a b u) (star a b u) = tag (u+2) := by
    rw [transfer,len,g]
    change Line.mk 3 ([a,b,u+1,u+2,u+3,u+4].map f) ([u+3].map f) = _
    simp only [List.map_cons,List.map_nil,x,y,c _ (le_refl _),c (u+2) (by omega),
      c (u+3) (by omega),c (u+4) (by omega)]
    rfl
  simp only [pack,core,List.cons_append,List.nil_append,List.map_cons,List.map_nil,last]
  simp only [transfer,len,show (star a b u).ap (u+4)=f by rfl,List.map_cons,List.map_nil,List.filter_nil,
    x,y,c _ (le_refl _),c (u+2) (by omega),c (u+3) (by omega)]
  rfl

theorem unfold_star (ab : a < b) (bu : b ≤ V.length) (n : ℕ) :
    op (tagged V a b) (n+2) = V ++ core a b V.length ++ ladder (V.length+2) (n+1) := by
  have len : (V ++ core a b V.length).length=V.length+2+1 := by rw [List.length_append];rfl
  rw [expand_op (by rw [tagged_eq,lastLine];exact Nat.zero_lt_succ _),expand,Link.copies_tail,shift ab bu,
    Marked.raw len,show (tagged V a b).length-1 = (V ++ core a b V.length).length by simp [tagged_eq],List.drop_left,
    show (tagged V a b).dropLast=V ++ core a b V.length by rw [tagged_eq,List.dropLast_concat]]
  exact Next.dry_ladder len _ _

theorem pack_move {f : ℕ → ℕ} {n : ℕ} (l : Lift f u n) :
    (pack a b u).map (pushLine f) = pack (f a) (f b) (u+n) := by
  have h (i : ℕ) (p : 0 < i) : f (u+i) = u+n+i := by rw [l.high _ (by omega)];omega
  simp only [pack,core,star,List.map_append,List.map_cons,List.map_nil,pushLine,
    h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)]

theorem pack_band {s t : ℕ} (lo : t ≤ b) (hi : t ≤ u+1) (len : V.length=u)
    (path : Path IBLP.D (V ++ pack a b u)) : ∀ r ∈ pack a b u, StepUp.RowOK s t r := by
  have p : Shape (star a b u) (u+4) := by
    have e : (V ++ pack a b u).length=u+4 := by rw [List.length_append,len];rfl
    have q := (sound030.ofPath path).rows (u+4) (by omega) e.ge
    rw [IBLP.line,List.getElem?_append_right (by omega),len,show u+4-1-u=3 by omega] at q;exact q
  have inc := p.inc
  simp only [star,List.pairwise_cons,List.forall_mem_cons] at inc
  simp [pack,core]
  refine ⟨StepUp.row_three ..,⟨by simp,fun _ => .inr hi⟩,⟨by simp,fun _ => .inr hi⟩,?_,fun _ => .inr ?_⟩
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨⟨1,by decide,by exact Nat.lt_succ_self 2,rfl⟩,by rw [paired (by omega) (by omega)];exact lo⟩
  exact hi.trans (Nat.le_succ _)

#print axioms shift
#print axioms unfold_star
#print axioms pack_band
end
end OrdinalBridge.TbmsLower.Higher.Multi.Reach
