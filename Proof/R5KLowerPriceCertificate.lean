import R5KLowerPriceCompile
import R5KLowerRestartPrice

/-! Every constructor of the dynamic price domain, including iterated
renaming, yields an actual common-owner generating history. -/
set_option autoImplicit false
namespace R5KLowerPrice.Bridge
open BTBMS R5KLowerRestart
open R5KLowerRestart.Inner (Word Row)
variable {i u n : Nat} {k : Key}

def ladder (n : Nat) : Word := [] :: (List.range (n+1)).map fun i => [(i,4)]

theorem ladder_history (n : Nat) : Inner.History 0 (ladder n) := by
  have g := Inner.History.cut (i:=0) (W:=[[]]) (P:=[]) (c:=0) (a:=5) (B:=[]) (b:=4) (n:=n+1)
    .start (by decide) (by decide) (by simp) (by omega)
  simpa [ladder,Inner.blocks,Inner.push,QB.shift,List.map_eq_flatMap] using g

theorem ladder_key (n : Nat) : Inner.print 0 (ladder n) = R5KLowerGap.J n := by
  let s : Site 0 1 := ⟨id,strictMono_id,by simp⟩
  have e := s.wordKey (ladder n)
  change _ = rename id _ at e
  rw [unit] at e
  rw [← e]
  apply congrArg (relKey 1)
  unfold Site.word ladder R5KLowerGap.heightJ
  apply congrArg Tree.node
  apply congrArg (List.cons (Site.dummy 1))
  simp only [List.drop_succ_cons,List.drop_zero,Site.lines]
  apply List.ext_getElem (by simp)
  intro i h k
  simp only [List.getElem_map,List.getElem_zipIdx,List.getElem_range]
  change [(1+1+i,s.symbol (1+1+(1+i)) 4)] = _
  rw [s.num_map (by omega)]
  simp [repeats,R5KLowerGap.unitCol]; omega

theorem aux_history (h : 1 ≤ n) (l : n ≤ 3) :
    ∃ D, Inner.History 0 D ∧ Inner.print 0 D = relKey 1 (R5KLowerGap.price 1 n) := by
  have g := Inner.History.cut (i:=0) (W:=[[]]) (P:=[]) (c:=0) (a:=5) (B:=[]) (b:=n-1) (n:=1)
    .start (by decide) (by omega) (by simp) (by decide)
  refine ⟨_,g,?_⟩
  rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl <;> rfl

theorem liftFrom (h : Certificate i k) (s : Site i u) :
    ∃ D, Run u (single u (u+2+5)) D ∧ key u D = rename s.f k ∧ D.head? = some (Site.dummy u) := by
  induction h with
  | initial => exact ⟨_,s.fromTau .start,s.wordKey _,rfl⟩
  | rung n =>
    rw [← ladder_key]
    exact ⟨_,s.fromTau (ladder_history _),s.wordKey _,rfl⟩
  | helper _ a b =>
    obtain ⟨X,g,e⟩ := aux_history a b
    rw [← e]
    exact ⟨_,s.fromTau g,s.wordKey _,rfl⟩
  | history g _ _ => exact ⟨_,s.fromTau g,s.wordKey _,rfl⟩
  | @move i j k f _ mono low ih =>
    let t : Site i u := ⟨s.f ∘ f,s.strict.comp mono,fun x l => s.low _ (low x l)⟩
    obtain ⟨D,g,e,p⟩ := ih t
    rw [twice]
    exact ⟨D,g,e,p⟩

theorem liftAt (h : Certificate i k) (s : Site i u) :
    ∃ D, History u D ∧ key u D = rename s.f k ∧ D.head? = some (Site.dummy u) := by
  obtain ⟨D,g,e,p⟩ := liftFrom h s
  exact ⟨D,.cons Site.beginMove g,e,p⟩

theorem compiled (h : Certificate u k) :
    ∃ D : W, History u D ∧ key u D = k ∧ decode u k = .node D ∧ D.head? = some (Site.dummy u) := by
  obtain ⟨D,g,e,p⟩ := liftAt h (⟨id,strictMono_id,fun _ l => l⟩ : Site u u)
  change key u D = rename id k at e
  rw [unit] at e
  exact ⟨D,g,e,by rw [← e]; exact printing _ _,p⟩

theorem begins_price (h : Certificate u k) :
    R4Lower.Starts (R4Validity.enc (decode u k)) (u+1) := by
  obtain ⟨D,_,_,e,g⟩ := compiled h
  cases D with
  | nil => cases g
  | cons H D =>
    obtain rfl := Option.some.inj g
    rw [e]
    exact ⟨R4Validity.col (Site.dummy u),D.map R4Validity.col,_,[],
      by simp [R4Validity.columns,Tree.cols],by rw [R4Validity.entries]; rfl⟩

theorem decoded_lower {O : W} {S : Column} {p : Nat} {q : Key}
    (A : QB.History.Phys.Stable O S p) (hi : Certificate O.length k) (lo : Certificate O.length q)
    (lt : q < k)
    (std : IsStd (.node (O ++ [S ++ [(p,decode O.length k)]]))) :
    QB.History.Phys.NonemptyReach (.node (O ++ [S ++ [(p,decode O.length k)]]))
      (.node (O ++ [S ++ [(p,decode O.length q),(p,.empty)]])) := by
  obtain ⟨D,g,e,r,_⟩ := compiled hi
  obtain ⟨X,h,f,t,_⟩ := compiled lo
  rw [r] at std ⊢
  rw [t]
  exact lower A g h (by rw [f,e]; exact lt) std

end R5KLowerPrice.Bridge
