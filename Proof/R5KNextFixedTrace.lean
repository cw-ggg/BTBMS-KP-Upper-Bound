import R5KNextFixedCredit
set_option autoImplicit false
noncomputable section
namespace R5KNextFixed.Trace
open R5KLowerRestart.Inner R5KVarySeed Ordinal
open R5KFairLevels (O)
open R5KFairSpan (Letters head trace times trace_blocks trace_append splitLast times_next Tall)
open R5KFairOverflow.Deep (clear)
variable {k i j d a n : ℕ} {U W T : Word} {A : Row} {x y z : Letters} {α : O}

def lit (d : ℕ) (x : Letters) := x.map fun a => d+a+1
@[simp] theorem lit_append (d : ℕ) (x y : Letters) : lit d (x ++ y) = lit d x ++ lit d y := List.map_append
@[simp] theorem lit_times (d : ℕ) (x : Letters) (n : ℕ) : lit d (times x n) = times (lit d x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [times_next,lit_append,ih,times_next]

theorem large (e : trace W = lit d x) (b : ℕ) (h : b ≤ d) : ∀ a ∈ trace W, b < a := by
  rw [e]
  intro a m
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp m; omega

def plane (k : ℕ) (x : Letters) : Family k where
  atSize d := {
    fits := fun c t W => c = t ∧ k ≤ d ∧ trace W = lit d x
    high := fun h a m => (large h.2.2 _ h.2.1 a m).le
    move := by
      rintro c t W b s ⟨rfl,l,u⟩ p
      exact ⟨by rw [QB.shift,if_pos p],l,by simpa [trace,List.map_map,Function.comp_def] using u⟩ }
  stable := by
    refine ⟨0,?_⟩
    rintro i j c t W _ l ⟨rfl,p,h⟩
    have f (A : Row) : head (row i j A) = liftAt i j (head A) := by cases A <;> simp [row,head,liftAt]
    have m : trace (widen i j W) = (trace W).map (liftAt i j) := by
      simp [trace,widen,List.map_map,Function.comp_def,f]
    refine ⟨rfl,by omega,m.trans ?_⟩
    rw [h,lit,lit,List.map_map]
    congr 1
    funext a; simp [liftAt]; omega

theorem cut (len : 2 ≤ U.length) (hi : ∀ u ∈ trace T, a < u) (la : a < head A)
    (src : History i (U ++ T ++ [A])) (n : ℕ) :
    ∃ V, History i (U ++ T ++ V) ∧ trace V = times (a :: trace T) (n+1) ∧
      print i (U ++ T ++ V) < print i (U ++ T ++ [A]) := by
  let c := U.length - 1
  have eq : U.length = c+1 := by unfold c; omega
  obtain ⟨P,B,b,low,lt,h⟩ := Strip.pivot eq (by omega) hi la src
  let Q := P ++ [(c,a)]
  let V := blocks (U ++ T) c Q (n+1)
  have e : History i (U ++ T ++ V) := History.cut (P:=P) (B:=B) (a:=b) (b:=a)
    h (by simp; omega) lt (fun x m => (low x m).le) (by omega)
  have tr : trace V = times (a :: trace T) (n+1) := by
    unfold V
    rw [trace_blocks eq (by simp [Q]),show head Q = a by
      cases P with
      | nil => rfl
      | cons p P => exact low p List.mem_cons_self]
  refine ⟨V,e,tr,?_⟩
  obtain ⟨R,L,u,m⟩ := R5KFairSpan.first (tr.trans
    (show times (a::trace T) (n+1) = a :: (trace T ++ times (a::trace T) n) by
      simp [times,List.replicate_succ]))
  rw [u] at e ⊢
  have hh : History i (U ++ T ++ [R]) := erase (T:=L) (by simpa using e) (by simp; omega)
  obtain ⟨D,g⟩ := Strip.raw src (by simp; omega)
  obtain ⟨C,v⟩ := Strip.raw hh (by simp; omega)
  rw [m] at v
  rw [g,v]
  exact Strip.less (P:=[]) (by simp; omega) la _ _ _ _

theorem move (s : R5KFairSpan.Step y x) : Move (plane k x) (plane k y) := by
  refine ⟨0,?_⟩
  rintro d _ i U W c t len pt le cl ⟨rfl,p,e⟩ g
  cases s with
  | drop x a =>
    rw [lit_append] at e
    obtain ⟨L,A,rfl,el,_⟩ := splitLast (a:=d+a+1) e
    rw [← List.append_assoc] at g ⊢
    exact ⟨L,⟨rfl,p,el⟩,.drop g (by simp; omega),prefix_le i (by simp; omega) _⟩
  | cut x t a n h =>
    simp only [lit_append] at e ⊢
    obtain ⟨K,A,rfl,ek,ea⟩ := splitLast (a:=d+(a+1)+1) e
    obtain ⟨L,T,rfl,el,et⟩ := R5KFairSpan.split ek
    rw [← List.append_assoc,← List.append_assoc] at g
    have hi : ∀ u ∈ trace T, d+a+1 < u := by
      rw [et]
      intro u m
      obtain ⟨v,vh,rfl⟩ := List.mem_map.mp m
      have := h _ vh; omega
    obtain ⟨V,v,ev,l⟩ := cut (by simp; omega) hi (by omega) g n
    refine ⟨L ++ T ++ V,⟨rfl,p,?_⟩,by simpa using v,by simpa using l.le⟩
    rw [trace_append,trace_append,ev,el,et,lit_append,lit_append,lit_times]; rfl

theorem reserve (s : R5KFairSpan.Step y x)
    (base : ∀ a, Flex (plane k (y ++ [a])) α) : Flex (plane k x) α := by
  cases s with
  | drop x a => exact base a
  | cut u t a n h =>
    have step := R5KFairSpan.Step.cut u t a (n+1) h
    rw [times_next (a::t) (n+1),← List.append_assoc] at step
    apply Flex.via (move step)
    apply Flex.via _ (base a)
    refine ⟨0,?_⟩
    rintro d _ i U W c j len pt le cl ⟨rfl,p,e⟩ g
    rw [← List.singleton_append,← List.append_assoc,lit_append] at e
    obtain ⟨L,T,rfl,m,_⟩ := R5KFairSpan.split e
    rw [← List.append_assoc] at g ⊢
    exact ⟨L,⟨rfl,p,m⟩,erase g (by simp; omega),prefix_le i (by simp; omega) _⟩

/-- 只用一列任意高度足够的余头使原段增一。 -/
theorem addOne (h : Flex (plane k x) α) : Flex (join (plane k x) (extra k)) (Order.succ α) := by
  apply Flex.up ⟨k+1,?_⟩ h
  rintro d l i U W c t len pt le cl ⟨V,T,rfl,⟨rfl,p,m⟩,A,rfl,a⟩ g
  rw [← List.append_assoc] at g ⊢
  obtain ⟨R,e⟩ := Strip.raw g (by simp; omega)
  rw [show (U ++ V).length-1 = c+V.length by simp [len]] at e
  rw [e] at g
  obtain ⟨D,r,u,b⟩ := Strip.cross (W:=[]) (P:=[]) (B:=R) len pt (large m _ l)
    (by simp [R5KFairOverflow.Low]) a
    (by simpa using g : History i (U ++ V ++ [] ++ [[] ++ (c+V.length,head A)::R]))
  refine ⟨V,D,⟨rfl,p,m⟩,r,by simpa using u,?_⟩
  rw [List.append_nil,List.nil_append,← e] at b
  exact b

#print axioms reserve
#print axioms addOne
end R5KNextFixed.Trace
