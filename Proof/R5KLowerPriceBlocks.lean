import R5KLowerPriceStatic

set_option autoImplicit false
namespace R5KLowerPrice
open BTBMS QB.History.Phys
abbrev W := List Column
variable {u c r b i j n m : Nat} {D V : W} {T U : Column}

def Leads (p : Nat) (a : Column) : Prop := ∃ H G, a = (p,H) :: G

def Heads (p : Nat) (X : W) : Prop :=
  ∀ i a, X[i]? = some a → Leads (p+i) a

theorem Heads.append {Y : W} (h : Heads u D) (k : Heads (u+D.length) Y) : Heads u (D ++ Y) := by
  intro i a e
  by_cases hi : i < D.length
  · rw [List.getElem?_append_left hi] at e; exact h _ _ e
  rw [List.getElem?_append_right (by omega)] at e
  simpa only [show u+D.length+(i-D.length)=u+i by omega] using k _ _ e

theorem Heads.left {Y : W} (h : Heads u (D ++ Y)) : Heads u D := by
  intro i a e
  exact h i a (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose,e])

theorem Heads.last {Y : W} (h : Heads u (D ++ T :: Y)) : Leads (u+D.length) T := by
  exact h D.length T (by simp)

theorem Leads.shift (h : Leads u T) (le : r ≤ u) (b : Nat) :
    Leads (u+b) (Tree.mapCol (shiftVal r b) T) := by
  obtain ⟨H,G,rfl⟩ := h
  rw [Tree.mapCol,shiftVal,if_pos le]; exact ⟨_,_,rfl⟩

theorem Heads.copy (h : Heads u D) (b : Nat) :
    Heads (u+1+c+b) ((D.drop (c+1)).map (Tree.mapCol (shiftVal (u+1+c) b))) := by
  intro i a e
  rw [List.getElem?_map,List.getElem?_drop] at e
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp e
  rw [show u+1+c+b+i=u+(c+1+i)+b by omega]
  exact (h _ _ ha).shift (by omega) _

def chunks (r b : Nat) (T U : Column) (V : W) (n : Nat) : W :=
  (iterDown (stage r b T U V) n Tree.empty).cols

theorem chunks_next : chunks r b T U V (n+1) = chunks r b T U V n ++
    (Tree.mapCol (shiftVal r (n*b)) T ++
      U.map (fun x => (x.1, Tree.map (shiftVal r ((n+1)*b)) x.2))) ::
    V.map (Tree.mapCol (shiftVal r ((n+1)*b))) := by
  have more (k : Nat) (Z : Forest) :
      (iterDown (stage r b T U V) k Z).cols = chunks r b T U V k ++ Z.cols := by
    induction k generalizing Z with
    | zero => rfl
    | succ k ih =>
      unfold chunks
      rw [iterDown,iterDown,ih,ih]; simp [stage,Tree.cols,Tree.empty]
  unfold chunks
  rw [iterDown,more]
  simp [stage,Tree.cols,Tree.empty,chunks]

theorem chunks_start : ∃ a G, chunks r b T U V (n+1) = (T ++ a) :: G := by
  induction n with
  | zero =>
    rw [chunks_next,Nat.zero_mul,Closure.mapCol_shiftVal_zero]; exact ⟨_,_,rfl⟩
  | succ n ih =>
    obtain ⟨a,G,e⟩ := ih
    rw [chunks_next,e,List.cons_append]; exact ⟨_,_,rfl⟩

theorem chunks_prefix (le : n ≤ m) : chunks r b T U V n <+: chunks r b T U V m := by
  induction m, le using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih => rw [chunks_next]; exact ih.trans (List.prefix_append ..)

def batch (u : Nat) (D : W) (c : Nat) (Q : Column) (n : Nat) :=
  chunks (u+1+c) (D.length-c) Q (rest D c (u+1+c) Q) (D.drop (c+1)) n

theorem batch_length : (batch u D c T n).length = n * (1 + (D.drop (c+1)).length) := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    unfold batch at *
    rw [chunks_next,List.length_append,ih,List.length_cons,List.length_map,Nat.succ_mul]; omega

theorem width (hc : c < D.length) : (batch u D c T n).length = n*(D.length-c) := by
  rw [batch_length,List.length_drop,show 1+(D.length-(c+1))=D.length-c by omega]

theorem batch_heads (h : Heads u D) (hc : c < D.length) (q : Leads (u+D.length) T) :
    Heads u (D ++ batch u D c T n) := by
  induction n with
  | zero => simpa [batch,chunks,iterDown,Tree.empty,Tree.cols]
  | succ n ih =>
    unfold batch
    rw [chunks_next,← List.append_assoc]
    apply ih.append
    rw [List.length_append,width hc]
    intro j a e
    cases j with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at e
      subst a
      rw [Nat.add_zero,← Nat.add_assoc]
      obtain ⟨H,G,eq⟩ := q.shift (show u+1+c ≤ u+D.length by omega) (n*(D.length-c))
      rw [eq,List.cons_append]; exact ⟨_,_,rfl⟩
    | succ j =>
      rw [List.getElem?_cons_succ] at e
      have g := h.copy (c:=c) ((n+1)*(D.length-c)) j a e
      rw [Nat.succ_mul] at g
      rwa [show u+(D.length+n*(D.length-c))+(j+1) =
        u+1+c+(n*(D.length-c)+(D.length-c))+j by omega]

end R5KLowerPrice
