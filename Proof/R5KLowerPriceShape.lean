import R5KLowerRestartHistory
import R5KLowerPriceLower

/-! Parent conditions are consequences of the source generation rules. -/
set_option autoImplicit false
namespace R5KLowerPrice.Bridge
open R5KLowerRestart.Inner
variable {i j c n d a b : Nat} {D X : Word} {P R Q : Row}

def Desc (R : Row) := R.Pairwise (fun a b => b.1 < a.1)

def RowAt (j : Nat) (R : Row) := Desc R ∧
  ((j=0 ∧ R=[]) ∨ ∃ p a T, j=p+1 ∧ R=(p,a)::T)

def RowsAt (j : Nat) (D : Word) := ∀ i R, D[i]? = some R → RowAt (j+i) R

theorem RowAt.low (h : RowAt j P) : ∀ x ∈ P, x.1 < j := by
  obtain ⟨desc,⟨_,rfl⟩|⟨p,x,T,rfl,rfl⟩⟩ := h
  · simp
  intro y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact Nat.lt_succ_self _
  exact Nat.lt_succ_of_lt ((List.pairwise_cons.mp desc).1 y hy)

theorem rowLength (h : Desc P) (le : ∀ x ∈ P, x.1 < j) : P.length ≤ j := by
  induction P generalizing j with
  | nil => simp
  | cons x P ih =>
    obtain ⟨lt,t⟩ := List.pairwise_cons.mp h
    have := ih t (j:=x.1) lt
    exact Nat.succ_le_of_lt (this.trans_lt (le _ List.mem_cons_self))

theorem RowsAt.append (h : RowsAt j D) (g : RowsAt (j+D.length) X) : RowsAt j (D ++ X) := by
  intro i R e
  by_cases l : i < D.length
  · rw [List.getElem?_append_left l] at e; exact h _ _ e
  rw [List.getElem?_append_right (by omega)] at e
  simpa only [show j+D.length+(i-D.length)=j+i by omega] using g _ _ e

theorem RowsAt.left (h : RowsAt j (D ++ X)) : RowsAt j D :=
  fun i R e => h i R (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose,e])

theorem RowsAt.last (h : RowsAt 0 (D ++ [P])) : RowAt D.length P := by
  simpa using h D.length P (by simp)

theorem change (h : RowAt j (P ++ (c,a)::R)) : RowAt j (P ++ [(c,b)]) := by
  obtain ⟨d,g⟩ := h
  obtain ⟨p,_,l⟩ := List.pairwise_append.mp d
  refine ⟨List.pairwise_append.mpr ⟨p,by simp,?_⟩,?_⟩
  · intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    exact l x hx (c,a) List.mem_cons_self
  rcases g with ⟨_,e⟩|⟨q,z,t,rfl,e⟩
  · simp at e
  right
  cases P with
  | nil =>
    have eq := (Prod.mk.inj (List.cons.inj e).1).1
    exact ⟨q,b,[],rfl,by simp [eq]⟩
  | cons x P =>
    rw [List.cons_append,List.cons.injEq] at e
    exact ⟨q,z,_,rfl,by rw [List.cons_append,e.1]⟩

theorem RowAt.pushAt (h : RowAt j R) (lt : c < j) (d : Nat) : RowAt (j+d) (push c d R) := by
  refine ⟨List.Pairwise.map _ (fun _ _ l => BTBMS.Closure.ker_shiftVal_strictMono c d l) h.1,?_⟩
  rcases h.2 with ⟨eq,_⟩|⟨p,a,T,rfl,rfl⟩
  · omega
  exact .inr ⟨p+d,a,push c d T,by omega,by simp [push,QB.shift,show c≤p by omega]⟩

theorem scan_tail (R Q : Row) : scan R Q <:+ R := by
  induction R generalizing Q with
  | nil => simp [scan]
  | cons x R ih =>
    induction Q with
    | nil => simp [scan]
    | cons y Q sub =>
      rw [scan]; split
      · exact (ih _).trans (List.suffix_cons ..)
      split
      · exact (ih _).trans (List.suffix_cons ..)
      exact sub

noncomputable def suffix (D : Word) (c : Nat) (Q : Row) := if c=0 then [] else scan (D.getD c []) Q

theorem tail_info (h : RowsAt 0 D) (hc : c < D.length) :
    Desc (suffix D c Q) ∧ ∀ x ∈ suffix D c Q, x.1 < c := by
  unfold suffix
  split
  · simp [Desc]
  have g : RowAt c (D.getD c []) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hc,Option.getD_some]
    simpa using h c _ (List.getElem?_eq_getElem hc)
  obtain ⟨p,e⟩ := scan_tail (D.getD c []) Q
  exact ⟨(List.pairwise_append.mp (e.symm ▸ g.1 : Desc (p ++ scan (D.getD c []) Q))).2.1,
    fun x hx => g.low _ (e ▸ List.mem_append_right p hx)⟩

theorem join (h : RowsAt 0 D) (hc : c < D.length) (q : RowAt D.length (P ++ [(c,b)]))
    (m d : Nat) : RowAt (D.length+m)
      (push c m (P ++ [(c,b)]) ++ push c d (suffix D c (P ++ [(c,b)]))) := by
  obtain ⟨s,l⟩ := tail_info (Q:=P ++ [(c,b)]) h hc
  obtain ⟨p,g⟩ := q.pushAt hc m
  refine ⟨List.pairwise_append.mpr ⟨p,List.Pairwise.map _
    (fun _ _ w => BTBMS.Closure.ker_shiftVal_strictMono c d w) s,?_⟩,?_⟩
  · intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
    have lt := l _ hw
    have ge : c ≤ v.1 := by
      rcases List.mem_append.mp hv with z|z
      · exact Nat.le_of_lt ((List.pairwise_append.mp q.1).2.2 v z _ List.mem_cons_self)
      obtain rfl := List.mem_singleton.mp z; exact le_rfl
    simp [QB.shift,lt.not_ge,ge]; omega
  rcases g with ⟨e,_⟩|⟨r,a,T,e,f⟩
  · omega
  exact .inr ⟨r,a,_,e,by rw [f,List.cons_append]⟩

theorem blocks_next : blocks D c Q (n+1) = blocks D c Q n ++
    (push c (n*(D.length-c)) Q ++ push c ((n+1)*(D.length-c)) (suffix D c Q)) ::
      (D.drop (c+1)).map (push c ((n+1)*(D.length-c))) := by
  simp only [blocks,List.range_succ,List.flatMap_append,List.flatMap_singleton,suffix]

theorem block_len (hc : c < D.length) : (blocks D c Q n).length = n*(D.length-c) := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks_next,List.length_append,List.length_cons,List.length_map,List.length_drop,ih,Nat.succ_mul]
    omega

theorem stack (h : RowsAt 0 D) (hc : c < D.length) (q : RowAt D.length (P ++ [(c,b)])) :
    RowsAt 0 (D ++ blocks D c (P ++ [(c,b)]) n) := by
  induction n with
  | zero => simpa [blocks]
  | succ n ih =>
    rw [blocks_next,← List.append_assoc]
    apply ih.append
    rw [Nat.zero_add,List.length_append,block_len hc]
    intro i R e
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at e
      subst R; exact join h hc q _ _
    | succ i =>
      rw [List.getElem?_cons_succ,List.getElem?_map,List.getElem?_drop] at e
      obtain ⟨T,t,rfl⟩ := Option.map_eq_some_iff.mp e
      have g := (h _ _ t).pushAt (c:=c) (by omega) ((n+1)*(D.length-c))
      rw [Nat.succ_mul] at g
      rwa [Nat.succ_mul,show D.length+n*(D.length-c)+(i+1)=0+(c+1+i)+(n*(D.length-c)+(D.length-c)) by omega]

theorem shape (h : R5KLowerRestart.Inner.History i D) : RowsAt 0 D := by
  induction h with
  | start =>
    rintro (_|_|j) R e <;> simp at e
    · subst R; exact ⟨by simp [Desc],.inl ⟨rfl,rfl⟩⟩
    subst R; exact ⟨by simp [Desc],.inr ⟨_,_,_,rfl,rfl⟩⟩
  | drop _ _ ih => exact ih.left
  | cut _ hc _ _ _ ih => exact stack ih.left hc (change ih.last)

end R5KLowerPrice.Bridge
