import R5KFullRouteInput
import R5KVarySeedPrice

/-! 以一列为单位，保留重号时同一切割的库存。 -/
set_option autoImplicit false
noncomputable section
namespace R5KLiveKeys
open R5KLowerRestart R5KLowerRestart.Inner R5KVarySeed
open R5KLowerPrice.Bridge (shape)
open R5KFairSpan (scanHigh unshift)
variable {k c a x n : ℕ} {W : Word} {T : Row} {L : List ℕ}

def stock (c a : ℕ) (T : Row) (n : ℕ) : Word :=
  (List.range n).map fun r => (c+r,a)::T

theorem stock_succ (c a : ℕ) (T : Row) (n : ℕ) :
    stock c a T (n+1) = ((c,a)::T)::stock (c+1) a T n := by
  simp [stock,List.range_succ_eq_map,List.map_map,Function.comp_def]; intros; omega

structure Ready (k : ℕ) (W : Word) (c a : ℕ) (T : Row) : Prop where
  len : W.length = c+1
  pos : 0 < c
  last : W.getD c [] = (c-1,a)::T
  copies : ∀ n, History k (W ++ stock c a T n)

def rest (c a x : ℕ) (T : Row) : Row := if x = a then T else (c-1,a)::T

theorem Ready.use (r : Ready k W c a T) (le : x ≤ a) :
    Ready k (W ++ [(c,x)::rest c a x T]) (c+1) x (rest c a x T) := by
  have len := r.len
  have pos := r.pos
  refine ⟨by simp [len],by omega,?_,?_⟩
  · rw [← len,List.getD_append_right _ _ _ _ le_rfl,len]; simp
  intro n
  rw [List.append_assoc,List.singleton_append,← stock_succ]
  rcases le.eq_or_lt with rfl|lt
  · simpa only [rest,if_true] using r.copies (n+1)
  have src : History k (W ++ [(c,a)::T]) := by simpa [stock] using r.copies 1
  have cut := History.cut (W:=W) (P:=[]) (c:=c) (a:=a) (B:=T) (b:=x) (n:=n+1)
    src (by omega) lt (by simp) (by omega)
  have row := (shape (r.copies 0)).left c ((c-1,a)::T) (by
    have e := r.last
    rw [List.getD_eq_getElem _ _ (by omega)] at e
    rw [List.getElem?_eq_getElem (by omega),e])
  rw [Nat.zero_add] at row
  have same : scan ((c-1,a)::T) [(c,x)] = (c-1,a)::T := scanHigh lt (by simp)
  have drop := List.drop_eq_nil_of_le len.le
  simp only [blocks,List.nil_append,r.last,if_neg pos.ne',same,unshift row,drop,List.map_nil,rest,
    if_neg lt.ne,len,Nat.add_sub_cancel_left,Nat.mul_one] at cut ⊢
  simpa [stock,push,QB.shift,List.map_eq_flatMap] using cut

theorem first (k i : ℕ) : Ready k (ladder k i) (i+1) (k+4) [] := by
  refine ⟨by simp [ladder],by omega,?_,?_⟩
  · rw [List.getD_eq_getElem _ _ (by simp [ladder])]; simp [ladder]
  intro n
  have eq : ladder k i ++ stock (i+1) (k+4) [] n = ladder k (i+n) := by
    induction n with
    | zero => simp [stock]
    | succ n ih =>
      rw [show stock (i+1) (k+4) [] (n+1) = stock (i+1) (k+4) [] n ++ [[(i+n+1,k+4)]] by
        rw [stock,List.range_succ,List.map_append]; simp [stock,Nat.add_right_comm],
        ← List.append_assoc,ih,← ladder_next,Nat.add_assoc]
  rw [eq]; exact ladder_history _ _

def write (c a : ℕ) (T : Row) (xs : List ℕ) : Word :=
  xs.foldr (fun x tail b y U => ((b,x)::rest b y x U)::tail (b+1) x (rest b y x U))
    (fun _ _ _ => []) c a T

theorem write_nil (c a : ℕ) (T : Row) : write c a T [] = [] := rfl

theorem write_cons (c a : ℕ) (T : Row) (x : ℕ) (xs : List ℕ) :
    write c a T (x::xs) = ((c,x)::rest c a x T)::write (c+1) x (rest c a x T) xs := rfl

def Down (a : ℕ) (xs : List ℕ) : Prop :=
  xs.foldr (fun x tail b => x ≤ b ∧ tail x) (fun _ => True) a

theorem Ready.history (r : Ready k W c a T) (ok : Down a L) : History k (W ++ write c a T L) := by
  induction L generalizing W c a T with
  | nil => exact r.copies 0
  | cons x xs ih =>
    rw [write_cons,← List.singleton_append,← List.append_assoc]
    exact ih (r.use ok.1) ok.2
end R5KLiveKeys
