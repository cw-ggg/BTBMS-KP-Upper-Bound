import OrdinalBridge.Payments.Replay

/-! An original column can be retained verbatim when the reserve pays the
change in its incoming coordinates. The duplicate side is filled locally. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Incoming
open OmegaY YNext.TreeBook
open Projection (Walk text work)
open IBLP.Shift (R)
noncomputable section
variable {E P N K n m c x y u r d v : ℕ} {F G H : Frame} {s a : Row}
  {L M : List ℕ} {z w : ℕ → List ℕ}

def pool (K E N : ℕ) := E+(K+1)^N

def mark (K E N d : ℕ) := pool K E N * (K+1) + d

def extra (K E N : ℕ) := pool K E N + 1

def paint (K E N : ℕ) (v : ℕ) := mark K E N (v % (K+1))

theorem pack_bound (f : ℕ → ℕ) (h : ∀ i, f i ≤ K) (n : ℕ) : pack K f n < (K+1)^n := by
  induction n with
  | zero => rw [pack,pow_zero]; exact Nat.zero_lt_one
  | succ n ih =>
    rw [pack,pow_succ]
    have g := Nat.mul_le_mul_right (K+1) ih
    rw [Nat.succ_mul] at g
    have := h n
    omega

theorem price_low (E : ℕ) (h : x<N) : price K E F x s ≤ pool K E N * (K+1) := by
  have l : load K F x s < (K+1)^N :=
    (pack_bound _ (digit_le K F x s) _).trans_le (Nat.pow_le_pow_right (Nat.succ_pos K) h)
  rw [price,pool,Nat.add_mul]
  exact Nat.add_le_add_left (l.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos K))) _

theorem mark_mod (E N : ℕ) (h : d≤K) : mark K E N d % (K+1) = d := by
  rw [mark,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)]

theorem paint_lt (K E N v : ℕ) : paint K E N v < extra K E N * (K+1) := by
  rw [paint,mark,extra,Nat.succ_mul]
  exact Nat.add_lt_add_left (Nat.mod_lt _ (Nat.succ_pos _)) _

theorem Column.transfer {f : ℕ → ℕ} (g : Column F K P x s L)
    (lim : G.limit=F.limit) (same : G.leaves y=F.leaves x)
    (grow : ∀ v, P*(K+1)≤v → ∀ a, price K E G y a ≤ f v)
    (rd : ∀ v, f v % (K+1)=v % (K+1)) : Column G K E y s (L.map f) := by
  induction g with
  | done => rw [←lim]; exact .done
  | @more t v d L a h b _ ih =>
    have e (u) : In G y u ↔ In F x u := by rw [In,In,same]
    have adj : Adj G y t d := ⟨⟨(e _).mpr a.leaf,fun _ w => a.stop ((e _).mp w)⟩,
      a.next.imp ((e _).mpr) (fun q => q.trans lim.symm)⟩
    exact .more adj (grow _ ((Nat.le_add_right _ _).trans h) _) ((rd v).trans b) ih

theorem Column.retain (g : Column F K (extra K E N) x s L) (h : y<N)
    (lim : G.limit=F.limit) (same : G.leaves y=F.leaves x) : Column G K E y s L := by
  have q := g.transfer (E:=E) (f:=id) lim same (fun v b a =>
    (price_low _ h).trans ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans b)) (fun _ => rfl)
  simpa using q

theorem Column.duplicate (g : Column F K P x s L) (h : y<N)
    (lim : G.limit=F.limit) (same : G.leaves y=F.leaves x) :
    Column G K E y s (L.map (paint K E N)) := by
  exact g.transfer lim same (fun _ _ _ => (price_low _ h).trans (Nat.le_add_right _ _))
    (fun _ => mark_mod _ _ (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))))

theorem Column.first (g : Column F K E x 1 L) (o : Sound F K) (h : x<F.width) :
    ∃ v M, L=v::M ∧ E*(K+1) ≤ v := by
  generalize e : (1:Row) = s at g
  cases g with
  | done => exact ((o.bounded h (o.first h)).ne e).elim
  | more a t _ _ => exact ⟨_,_,rfl,(Nat.le_add_right _ _).trans t⟩

def startWord (K E N r : ℕ) (_ : ℕ) := List.replicate (r+2) (mark K E N K)

theorem start_grid (K E N r : ℕ) : Grid («begin» K r N) K E (startWord K E N r) := by
  intro x l
  change x<N at l
  suffices ∀ n i, i+n=r+2 → Column («begin» K r N) K E x (base K i)
      (List.replicate n (mark K E N K)) from this _ 0 (Nat.zero_add _)
  intro n
  induction n with
  | zero => intro i t; rw [Nat.add_zero] at t; subst i; exact .done
  | succ n ih =>
    intro i t
    have w := Walk.start (m:=N) K r (n+1) i x t
    rw [List.replicate_succ] at w ⊢
    have first {t L} (a : Walk («begin» K r N) x t (K::L)) : Adj («begin» K r N) x t K := by
      cases a with | more q _ => exact q
    exact .more (first w) ((price_low E l).trans (Nat.le_add_right _ _))
      (mark_mod _ _ le_rfl) (ih (i+1) (by omega))

theorem start_text (K E N r : ℕ) : text (startWord K E N r) N =
    List.replicate (N*(r+2)) (mark K E N K) := by
  suffices ∀ i, text (startWord K E N r) i = List.replicate (i*(r+2)) (mark K E N K) from this N
  intro i
  induction i with
  | zero => simp [text]
  | succ i ih =>
    rw [text,List.range_succ,List.flatMap_append,List.flatMap_singleton,Nat.succ_mul,
      List.replicate_add,←ih];rfl

theorem start (K E N r : ℕ) :
    ∃ X, IBLP.Path (IBLP.Shift.F (mark K E N K)) X ∧ R X < R (IBLP.Shift.F (mark K E N K)) ∧
      Grid («begin» K r N) K E (startWord K E N r) ∧ Source X (text (startWord K E N r) N) := by
  have q : 0<mark K E N K := by
    have h : 0<pool K E N := Nat.add_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
    exact Nat.add_pos_left (Nat.mul_pos h (Nat.succ_pos _)) _
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
  rw [start_text,hd]
  obtain ⟨X,t,h,g⟩ := initial d (N*(r+2))
  exact ⟨X,t,h,start_grid _ _ _ _,g⟩

theorem horizontal (K E N r : ℕ) :
    ∃ X, IBLP.Path (IBLP.Shift.F (mark K E N K)) X ∧ R X < R (IBLP.Shift.F (mark K E N K)) ∧
      ∀ {G : Frame} {n : ℕ} (e : YNext.TreeBook.Edits K n («begin» K r N) G) (m : ℕ),
        ∃ Y Z w, IBLP.Path X Y ∧ R Y<R X ∧ Trace E e Y (startWord K E N r) Z w ∧
          Grid G K E w ∧ Board Z (text w G.width) (m+1) := by
  obtain ⟨X,l,b,g,t⟩ := start K E N r
  refine ⟨X,l,b,?_⟩
  intro G n e m
  obtain ⟨Y,p,q,f⟩ := t.fund (work e+m)
  rw [Nat.add_assoc] at f
  obtain ⟨Z,w,a,h,s,_⟩ := replay e g (t.valid.trans p) f
  exact ⟨Y,Z,w,p,q,a,h,s⟩

#print axioms Column.transfer
#print axioms Column.duplicate
#print axioms Column.retain
#print axioms start
#print axioms horizontal
end
end WeakRelay.LinkFair.Incoming
