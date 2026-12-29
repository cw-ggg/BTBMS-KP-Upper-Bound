import R5KFairSpanRank

/-! Realize a high-suffix cut by repeated cuts and deletions. No operation
on a word is justified merely by a comparison of printed keys. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSpan
open R5KLowerRestart R5KLowerRestart.Inner R5KLowerPrice.Bridge

def head (R : Row) := (R.headD (0,0)).2
def trace (W : Word) := W.map head
@[simp] theorem trace_append (U T : Word) : trace (U ++ T) = trace U ++ trace T := List.map_append
@[simp] theorem head_push (c d : ℕ) (R : Row) : head (push c d R) = head R := by cases R <;> rfl

theorem erase {U T : Word} (h : History 0 (U ++ T)) (l : 2 ≤ U.length) : History 0 U := by
  induction T using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton t r ih =>
    rw [← List.append_assoc] at h
    exact ih (.drop h (by simp; omega))

theorem scanHigh {a : ℕ} {R Q : Row} (hi : a < head R) (lo : ∀ x ∈ Q, x.2 ≤ a) : scan R Q = R := by
  cases R with
  | nil => rw [scan]
  | cons r t =>
    change a < r.2 at hi
    induction Q with
    | nil => simp [scan]
    | cons x Q ih =>
      have lt := (lo x List.mem_cons_self).trans_lt hi
      rw [scan,if_neg lt.asymm,if_neg lt.ne']
      exact ih fun y m => lo y (List.mem_cons_of_mem _ m)

theorem unshift {R : Row} {c : ℕ} (h : RowAt c R) (d : ℕ) : push c d R = R := by
  unfold push
  exact List.map_congr_left (g:=id) (fun r m => by simp [QB.shift,(h.low r m).not_ge]) |>.trans (List.map_id _)

variable {U T W : Word} {c a : ℕ}

def Pivot (W : Word) (c a : ℕ) := ∃ (P B : Row) (b : ℕ),
  (∀ x ∈ P, x.2 = a) ∧ a < b ∧ History 0 (W ++ [P ++ (c,b)::B])

theorem pivot (len : U.length = c+1) (pos : 0 < c)
    (hi : ∀ i ∈ trace T, a < i) {A : Row} (la : a < head A)
    (src : History 0 (U ++ T ++ [A])) : Pivot (U ++ T) c a := by
  induction T generalizing U c with
  | nil =>
    rw [List.append_nil] at src ⊢
    have m := (shape src).last
    rcases m.2 with ⟨e,_⟩|⟨p,b,B,e,rfl⟩
    · omega
    have eq : p = c := by omega
    subst p
    exact ⟨[],B,b,by simp,la,src⟩
  | cons R T ih =>
    rw [show U ++ R::T = U ++ [R] ++ T by simp] at src ⊢
    have rh : a < head R := hi _ List.mem_cons_self
    obtain ⟨P,B,b,low,lt,h⟩ := ih (U:=U ++ [R]) (c:=c+1) (by simp [len]) (by omega)
      (fun i e => hi i (List.mem_cons_of_mem _ e)) src
    let W := U ++ [R] ++ T
    let Q := P ++ [(c+1,a)]
    have cap : c+1 < W.length := by simp [W,len]
    have below : ∀ x ∈ P, x.2 ≤ a := fun x m => (low x m).le
    have cut : History 0 (W ++ blocks W (c+1) Q 1) := .cut h cap lt below (by decide)
    have rr : RowAt (c+1) R := by
      have g := ((shape src).left.left).last
      rwa [len] at g
    have get : W.getD (c+1) [] = R := by
      unfold W; rw [List.append_assoc,List.getD_append_right _ _ _ _ len.le]; simp [len]
    have same : suffix W (c+1) Q = R := by
      unfold suffix; rw [if_neg (Nat.succ_ne_zero c),get]
      apply scanHigh rh
      intro x m
      rcases List.mem_append.mp m with p|p
      · exact below x p
      obtain rfl := List.mem_singleton.mp p; exact le_rfl
    rw [blocks_next,same,unshift rr,Nat.zero_mul,show push (c+1) 0 Q = Q by simp [push,QB.shift],
      show blocks W (c+1) Q 0 = [] from rfl,List.nil_append,← List.singleton_append,
      ← List.append_assoc] at cut
    have out := erase cut (by simp; omega)
    rcases rr.2 with ⟨e,_⟩|⟨p,b',B',e,rfl⟩
    · omega
    have eq : p = c := by omega
    subst p
    refine ⟨Q,B',b',?_,rh,out⟩
    intro x m
    rcases List.mem_append.mp m with p|p
    · exact low x p
    obtain rfl := List.mem_singleton.mp p; rfl

theorem trace_blocks (len : U.length = c+1) {Q : Row} (q : Q ≠ []) (n : ℕ) :
    trace (blocks (U ++ T) c Q n) = times (head Q :: trace T) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blocks_next,trace_append,ih,times_next,← len,List.drop_left]
    cases Q with
    | nil => contradiction
    | cons r Q => simp [trace,List.map_map,Function.comp_def]; rfl

theorem produce (len : 2 ≤ U.length) (hi : ∀ i ∈ trace T, a < i)
    {A : Row} (la : a < head A) (src : History 0 (U ++ T ++ [A])) (n : ℕ) :
    ∃ V, History 0 (U ++ T ++ V) ∧ trace V = times (a :: trace T) (n+1) := by
  let c := U.length - 1
  have eq : U.length = c+1 := by unfold c; omega
  obtain ⟨P,B,b,low,lt,h⟩ := pivot eq (by omega) hi la src
  have e := History.cut (W:=U++T) (P:=P) (B:=B) (c:=c) (a:=b) (b:=a) (n:=n+1)
    h (by simp; omega) lt (fun x m => (low x m).le) (by omega)
  refine ⟨_,e,?_⟩
  rw [trace_blocks eq (by simp),show head (P ++ [(c,a)]) = a by
    cases P with
    | nil => rfl
    | cons p P => exact low p List.mem_cons_self]

theorem split {l t : Letters} (h : trace W = l ++ t) :
    ∃ L T, W = L ++ T ∧ trace L = l ∧ trace T = t := List.map_eq_append_iff.mp h

theorem splitLast {l : Letters} (h : trace W = l ++ [a]) :
    ∃ L A, W = L ++ [A] ∧ trace L = l ∧ head A = a := by
  obtain ⟨L,T,rfl,m,e⟩ := split h
  obtain ⟨A,rfl,j⟩ := List.map_eq_singleton_iff.mp e
  exact ⟨L,A,rfl,m,j⟩

theorem first {l : Letters} (h : trace W = a :: l) :
    ∃ A T, W = A :: T ∧ head A = a := by
  cases W with
  | nil => contradiction
  | cons A T => exact ⟨A,T,rfl,(List.cons.inj h).1⟩

theorem raw {A : Row} (h : History 0 (U ++ [A])) (len : 2 ≤ U.length) :
    ∃ B : Row, A = (U.length-1,head A)::B := by
  rcases (shape h).last.2 with ⟨e,_⟩|⟨p,b,B,e,rfl⟩
  · omega
  rw [e]; exact ⟨B,rfl⟩

theorem lower {l : Letters} {A : Row} {V : Word} (len : 2 ≤ U.length)
    (src : History 0 (U ++ [A])) (ea : head A = a+1)
    (new : History 0 (U ++ V)) (e : trace V = a :: l) :
    Inner.print 0 (U ++ V) < Inner.print 0 (U ++ [A]) := by
  obtain ⟨R,V,rfl,m⟩ := first e
  have hh : History 0 (U ++ [R]) := erase (T:=V) (by simpa using new) (by simp; omega)
  obtain ⟨B,b⟩ := raw src len
  obtain ⟨C,c'⟩ := raw hh len
  rw [ea] at b; rw [m] at c'
  rw [b,c']
  exact R5KFairLevels.cheaper (by omega) _ _ _ _ _

/-- An arbitrary concrete realization of the larger word admits a strictly
cheaper realization of the smaller word, preserving the entire base. -/
theorem realize {x y : Letters} (s : Step y x) (len : 2 ≤ U.length)
    (src : History 0 (U ++ W)) (e : trace W = x) :
    ∃ V, History 0 (U ++ V) ∧ trace V = y ∧
      Inner.print 0 (U ++ V) < Inner.print 0 (U ++ W) := by
  cases s with
  | drop _ a =>
    obtain ⟨L,A,rfl,el,_⟩ := splitLast e
    rw [← List.append_assoc] at src ⊢
    exact ⟨L,.drop src (by simp; omega),el,R5KFairLevels.extend (by simp; omega) _⟩
  | cut x t a n h =>
    obtain ⟨K,A,rfl,ek,ea⟩ := splitLast e
    obtain ⟨L,T,rfl,el,et⟩ := split ek
    subst x t
    rw [← List.append_assoc,← List.append_assoc] at src
    have cap : 2 ≤ (U ++ L).length := by simp; omega
    obtain ⟨V,v,ev⟩ := produce cap h (by omega) src n
    have small := lower (by simp; omega) src ea v (a:=a)
      (ev.trans (show times (a::trace T) (n+1) = a :: (trace T ++ times (a::trace T) n) by simp [times,List.replicate_succ]))
    exact ⟨L ++ T ++ V,by simpa using v,by rw [trace_append,trace_append,ev],by simpa using small⟩

#print axioms realize
end R5KFairSpan
