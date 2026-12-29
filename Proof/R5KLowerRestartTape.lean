import R5KLowerRestartPrice

/- Outer construction adapted from ../collapse to literal dynamic keys. -/
/-! A sufficient condition for greedy exposure, maintained on the emitted rows. -/
set_option autoImplicit false
namespace R5KLowerRestart
open BTBMS QB QB.History QB.History.Phys Price
abbrev Head := ℕ × Price
abbrev Line := List Head
abbrev Tape := ℕ → Line

inductive Link (T : Tape) (p : Price) : ℕ → ℕ → Prop where
  | one {a b q} : (b,q) ∈ T a → b < a → p ≤ q → Link T p a b
  | more {a b c q} : (b,q) ∈ T a → b < a → p ≤ q → Link T p b c → Link T p a c

variable {T U : Tape} {a b c d i j n : ℕ} {p q : Price} {L : Line}

theorem Link.lt (h : Link T p i j) : j < i := by
  induction h with
  | one _ l => exact l
  | more _ l _ _ ih => exact ih.trans l

theorem Link.trans (h : Link T p a b) (k : Link T p b c) : Link T p a c := by
  induction h with
  | one e l m => exact .more e l m k
  | more e l m _ ih => exact .more e l m (ih k)

theorem Link.weaken (h : Link T p a b) (l : q ≤ p) : Link T q a b := by
  induction h with
  | one e i m => exact .one e i (l.trans m)
  | more e i m _ ih => exact .more e i (l.trans m) ih

theorem Link.start (h : Link T p a b) :
    ∃ v ∈ T a, p ≤ v.2 ∧ (v.1 = b ∨ Link T p v.1 b) := by
  cases h with
  | one e _ m => exact ⟨_,e,m,.inl rfl⟩
  | more e _ m h => exact ⟨_,e,m,.inr h⟩

def Left (T U : Tape) (j : ℕ) := ∀ i, i < j → U i = T i

theorem Left.link (l : Left T U n) (h : Link T p a b) (ha : a < n) : Link U p a b := by
  induction h with
  | one e k m => exact .one (by rwa [l _ ha]) k m
  | more e k m _ ih => exact .more (by rwa [l _ ha]) k m (ih (k.trans ha))

def Chain (T : Tape) (e f : Head) := e.2 ≤ f.2 ∧ Link T e.2 e.1 f.1

def First (i : ℕ) (L : Line) := i = 0 ∨ ∃ p S, L = (i-1,p) :: S

structure RowOK (T : Tape) (i : ℕ) (L : Line) : Prop where
  first : First i L
  early : ∀ e ∈ L, e.1 < i ∧ FitsAt i e.2
  chain : L.Pairwise (Chain T)

def Good (T : Tape) (j : ℕ) := ∀ i, i < j → RowOK T i (T i)

theorem RowOK.change (g : RowOK T i L) (l : Left T U i) : RowOK U i L :=
  ⟨g.first,g.early,g.chain.imp_of_mem fun hx _ e => ⟨e.1,l.link e.2 (g.early _ hx).1⟩⟩

theorem Left.good (l : Left T U n) (g : Good T n) : Good U n := by
  intro i hi
  rw [l i hi]; exact (g i hi).change fun a ha => l a (ha.trans hi)

theorem firstHit (L : Line) (p : Price) (h : ∃ v ∈ L, p ≤ v.2) :
    ∃ A v B, L = A ++ v :: B ∧ (∀ w ∈ A, w.2 < p) ∧ p ≤ v.2 := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    by_cases k : p ≤ a.2
    · exact ⟨[],a,L,rfl,by simp,k⟩
    obtain ⟨A,v,B,rfl,s,l⟩ := ih (by
      obtain ⟨v,hv,t⟩ := h
      rcases List.mem_cons.mp hv with rfl|hv
      · contradiction
      exact ⟨_,hv,t⟩)
    exact ⟨a::A,v,B,rfl,by simpa [not_le.mp k] using s,l⟩

theorem greedy {A B : Line} {v : Head} (g : RowOK T j (T j)) (e : T j = A ++ v :: B)
    (h : Link T p j a) (miss : ∀ w ∈ A, w.2 < p) (t : p ≤ v.2) : v.1 = a ∨ Link T p v.1 a := by
  obtain ⟨w,hw,l,r⟩ := h.start
  rw [e] at hw
  rcases List.mem_append.mp hw with hw|hw
  · exact (l.not_gt (miss w hw)).elim
  rcases List.mem_cons.mp hw with rfl|hw
  · exact r
  have k := (List.pairwise_cons.mp (List.pairwise_append.mp (e ▸ g.chain)).2.1).1 w hw
  have s := k.2.weaken t
  exact .inr (r.elim (fun eq => eq ▸ s) (fun h' => s.trans h'))

end R5KLowerRestart
/-! A splice certificate and the transfer of arbitrary threshold paths. -/
set_option autoImplicit false
namespace R5KLowerRestart
open BTBMS QB QB.History QB.History.Phys Price
variable {T U : Tape} {a b c d i j n k : ℕ} {p q : Price} {L A V : Line}

def moved (c d : ℕ) (e : Head) : Head := (shift c d e.1, lift c d e.2)

@[simp] theorem moved_zero (c : ℕ) (L : Line) : L.map (moved c 0) = L := by
  rw [show moved c 0 = id by funext e; simp [moved,shift],List.map_id]

theorem moved_fixed (l : a < c) (h : FitsAt c p) : moved c d (a,p) = (a,p) := by
  simp [moved,shift,not_le.mpr l,lift_fixed h]

structure Seam (T : Tape) (j c : ℕ) (p : Price) (L : Line) : Prop where
  lt : c < j
  good : Good T j
  row : RowOK T j L
  sends : (c,p) ∈ L
  keep : ∀ e ∈ T c, p < e.2 → e ∈ L

/-- Shifting all rows strictly above the cut. At the cut itself only path
inheritance is needed. -/
structure Image (T U : Tape) (j c d : ℕ) : Prop where
  good : Good T j
  left : Left T U j
  body : ∀ i, c < i → i < j → U (shift c d i) = (T i).map (moved c d)
  seam : ∀ {a q}, Link T q c a → Link U (lift c d q) (shift c d c) a

theorem Image.edge (h : Image T U j c d) (l : i < j) (e : (a,p) ∈ T i) (r : a < i)
    (w : q ≤ p) : Link U (lift c d q) (shift c d i) (shift c d a) := by
  rcases lt_trichotomy i c with t|rfl|t
  · have f := ((h.good _ l).early _ e).2.mono t.le
    have u := lift_mono c d w
    rw [lift_fixed f] at u
    simp only [shift,not_le.mpr t,not_le.mpr (r.trans t),if_false]
    exact .one (by rwa [h.left _ l]) r u
  · rw [show shift i d a = a by simp [shift,not_le.mpr r]]
    exact h.seam (.one e r w)
  · exact .one (by rw [h.body i t l]; exact List.mem_map_of_mem (f := moved c d) e)
      (shift_strict _ _ _ _ r) (lift_mono c d w)

theorem Image.send (h : Image T U j c d) (l : i < j) (r : Link T q i a) :
    Link U (lift c d q) (shift c d i) (shift c d a) := by
  induction r with
  | one e k m => exact h.edge l e k m
  | more e k m _ ih => exact (h.edge l e k m).trans (ih (k.trans l))

theorem Image.row (h : Image T U j c d) (t : c < i) (l : i ≤ j) (g : RowOK T i L) :
    RowOK U (shift c d i) (L.map (moved c d)) := by
  refine ⟨?_,?_,?_⟩
  · rcases g.first with z|⟨p,S,rfl⟩
    · omega
    refine .inr ⟨lift c d p,S.map (moved c d),?_⟩
    simp [moved,shift,t.le,show c ≤ i-1 by omega]; omega
  · intro e he
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
    obtain ⟨u,v⟩ := g.early _ hw
    exact ⟨shift_strict _ _ _ _ u,move_fits (f := shift c d) (fun _ _ => shift_strict _ _ _ _) v⟩
  · apply List.Pairwise.map (R := fun x y => Chain U (moved c d x) (moved c d y)) _ (fun _ _ r => r)
    exact g.chain.imp_of_mem fun hx _ r =>
      ⟨lift_mono c d r.1, h.send ((g.early _ hx).1.trans_le l) r.2⟩

theorem Seam.next (s : Seam T j c p L) (h : Image T U j c d)
    (t : shift c d c < i) (e : U i = L.map (moved c d))
    (z : Link T q c a) (b : ℕ) : Link U (lift c b q) i a := by
  obtain ⟨w,hw,le,r⟩ := z.start
  obtain ⟨u,v⟩ := (s.good c s.lt).early _ hw
  have le' := lift_mono c b le
  rw [lift_fixed v] at le'
  have head : Link U (lift c b q) i w.1 := by
    by_cases m : p < w.2
    · have mem : w ∈ U i := by
        rw [e]; exact List.mem_map.mpr ⟨_,s.keep _ hw m,moved_fixed u v⟩
      exact .one mem (by simp [shift] at t; omega) le'
    have b' := lift_mono c d (le_of_not_gt m)
    rw [lift_fixed v] at b'
    have mem : (shift c d c,lift c d p) ∈ U i := by
      rw [e]; exact List.mem_map_of_mem (f := moved c d) s.sends
    have step := h.seam (.one hw u le_rfl)
    rw [lift_fixed v] at step
    exact .more mem t (le'.trans b') (step.weaken le')
  rcases r with r|r
  · exact r ▸ head
  have before {x y} (r : Link T q x y) (lt : x < c) : Link U (lift c b q) x y := by
    induction r with
    | one e k m =>
      have l := lt.trans s.lt
      have o := lift_mono c b m
      rw [lift_fixed (((s.good _ l).early _ e).2.mono lt.le)] at o
      exact .one (by rwa [h.left _ l]) k o
    | more e k m _ ih =>
      have l := lt.trans s.lt
      have o := lift_mono c b m
      rw [lift_fixed (((s.good _ l).early _ e).2.mono lt.le)] at o
      exact .more (by rwa [h.left _ l]) k o (ih (k.trans lt))
  exact head.trans (before r u)

def Copies (T U : Tape) (j c n : ℕ) (L : Line) :=
  Left T U j ∧ ∀ k, k < n →
    U (j+k*(j-c)) = L.map (moved c (k*(j-c))) ∧
    ∀ i, c < i → i < j → U (i+(k+1)*(j-c)) = (T i).map (moved c ((k+1)*(j-c)))

theorem Copies.image (r : Copies T U j c n L) (s : Seam T j c p L) (le : k ≤ n) :
    Image T U j c (k*(j-c)) := by
  induction k with
  | zero =>
    simp only [Nat.zero_mul]
    exact ⟨s.good,r.1, fun i _ li => by simpa [shift] using r.1 i li,
      fun {_ _} h => by simpa [shift] using r.1.link h s.lt⟩
  | succ k ih =>
    obtain ⟨e,f⟩ := r.2 k le
    have l := s.lt
    refine ⟨s.good,r.1, fun i t u => by simpa [shift,t.le] using f i t u,?_⟩
    intro a q z
    rw [show shift c ((k+1)*(j-c)) c = j + k*(j-c) by simp [shift,Nat.succ_mul]; omega]
    exact s.next (ih (by omega)) (by simp [shift]; omega) e z _

theorem Copies.good (r : Copies T U j c n L) (s : Seam T j c p L) :
    Good U (j+n*(j-c)) := by
  have aux (k : ℕ) (le : k ≤ n) : Good U (j+k*(j-c)) := by
    induction k with
    | zero => simpa using r.1.good s.good
    | succ k ih =>
      intro i hi
      rcases lt_trichotomy i (j+k*(j-c)) with t|rfl|t
      · exact ih (by omega) i t
      · rw [(r.2 k le).1]
        simpa [shift,s.lt.le] using (r.image s (show k ≤ n by omega)).row s.lt le_rfl s.row
      · let a := i-(k+1)*(j-c)
        have l := s.lt
        have e : c < a ∧ a < j ∧ i = a+(k+1)*(j-c) := by
          dsimp [a]; rw [Nat.succ_mul] at *; omega
        rw [e.2.2,(r.2 k le).2 _ e.1 e.2.1]
        simpa [shift,e.1.le] using (r.image s le).row e.1 e.2.1.le (s.good a e.2.1)
  exact aux n le_rfl

theorem Copies.inherit (r : Copies T U j c n L) (s : Seam T j c p L) (pos : 0 < n)
    (z : Link T q c a) : Link U q j a := by
  have e := (r.2 0 pos).1
  simp at e
  have l := r.image s (Nat.zero_le n)
  simp only [Nat.zero_mul] at l
  simpa using s.next l (by simpa [shift] using s.lt) (by simpa using e) z 0

end R5KLowerRestart
/-! The raw two-cursor scan in `expand`, without normalizing the shell. -/
set_option autoImplicit false
namespace R5KLowerRestart
open BTBMS QB QB.History QB.History.Phys Price
variable {T U : Tape} {a b c d i j n k : ℕ} {p q : Price} {L A V : Line}

private theorem cursor_bounds (S Q : List Key) (m : Key) (g : S.Pairwise (· ≤ ·))
    (cap : ∀ y ∈ Q, y ≤ m) (last : Q.getLast? = some m) :
    (∀ x ∈ S.take (Scan.cursor S Q), x ≤ m) ∧
    (∀ x ∈ S.drop (Scan.cursor S Q), m ≤ x) := by
  induction S, Q using Scan.cursor.induct with
  | case1 => simp
  | case2 => contradiction
  | case3 x xs y ys h ih =>
    rw [Scan.cursor,if_pos h,List.take_succ_cons,List.drop_succ_cons]
    obtain ⟨a,b⟩ := ih (List.pairwise_cons.mp g).2 cap last
    exact ⟨by simpa using And.intro (h.le.trans (cap y List.mem_cons_self)) a,b⟩
  | case4 xs x ys _ ih =>
    rw [Scan.cursor,if_neg (lt_irrefl _),if_pos rfl,List.take_succ_cons,List.drop_succ_cons]
    have ⟨a,b⟩ := List.pairwise_cons.mp g
    cases ys with
    | nil =>
      simp at last; subst x
      simpa [Scan.cursor_nil_right] using a
    | cons y ys =>
      obtain ⟨u,v⟩ := ih b (fun z hz => cap _ (List.mem_cons_of_mem _ hz)) last
      exact ⟨by simpa using And.intro (cap x List.mem_cons_self) u,v⟩
  | case5 x xs y ys h ne ih =>
    rw [Scan.cursor,if_neg h,if_neg ne]
    cases ys with
    | nil =>
      simp at last; subst y
      rw [Scan.cursor_nil_right,List.drop_zero]
      refine ⟨by simp,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|k
      · exact le_of_not_gt h
      exact (le_of_not_gt h).trans ((List.pairwise_cons.mp g).1 z k)
    | cons y ys => exact ih g (fun z hz => cap _ (List.mem_cons_of_mem _ hz)) last

def printLine (i : ℕ) (L : Line) : Column := L.map fun h => (h.1,decode i h.2.key)

def keys (L : Line) := L.map fun e => key e.2

theorem print_keys (h : ∀ e ∈ L, FitsAt i e.2) :
    (printLine i L).map (fun x => relKey i x.2) = keys L := by
  rw [printLine,List.map_map]
  exact List.map_congr_left fun _ e => keyOf (h _ e)

def unused (L A : Line) := L.drop (Scan.cursor (keys L) (keys A))

theorem scan_eq (s : ∀ e ∈ L, FitsAt c e.2) (t : ∀ e ∈ A, FitsAt j e.2) :
    (printLine c L).drop (rootAppendingStart (printLine c L) c (control (printLine j A) c) j) =
      printLine c (unused L A) := by
  rw [rootAppendingStart,QB.History.Phys.control,List.dropLast_concat, print_keys s,print_keys t,
    Scan.cursor_eq_scanCount,unused,printLine,printLine,List.map_drop]

theorem unused_bounds (g : RowOK T c L) (cap : ∀ e ∈ A, e.2 ≤ p) :
    let V := unused L (A ++ [(c,p)])
    (∀ e ∈ L, p < e.2 → e ∈ V) ∧ ∀ e ∈ V, p ≤ e.2 := by
  let Q := A ++ [(c,p)]
  let t := Scan.cursor (keys L) (keys Q)
  have a : (keys L).Pairwise (· ≤ ·) := List.Pairwise.map _ (fun _ _ h => h.1) g.chain
  have b : ∀ x ∈ keys Q, x ≤ key p := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hv with h|h
    · exact cap _ h
    simp at h; subst v; exact le_rfl
  obtain ⟨h,k⟩ := cursor_bounds _ _ _ a b (by simp [keys,Q])
  change (∀ e ∈ L, p < e.2 → e ∈ L.drop t) ∧ ∀ e ∈ L.drop t, p ≤ e.2
  constructor
  · intro e he l
    rw [← L.take_append_drop t] at he
    rcases List.mem_append.mp he with u|u
    · exact (l.not_ge (h (key e.2) (by rw [keys,← List.map_take]; exact List.mem_map_of_mem u))).elim
    exact u
  · intro e he
    exact k (key e.2) (by rw [keys,← List.map_drop]; exact List.mem_map_of_mem he)

end R5KLowerRestart
/-! The outer, depth-zero branch of BTBMS.expand. -/
set_option autoImplicit false
namespace R5KLowerRestart
open BTBMS QB QB.History QB.History.Phys Price
variable {c j i n : ℕ} {T U : Tape} {A V : Line}
def tapeCols (T : Tape) (n : ℕ) := (List.range n).map fun i => printLine i (T i)
def forest (T : Tape) (n : ℕ) : Forest := .node (tapeCols T n)

@[simp] theorem tape_length : (tapeCols T n).length = n := by simp [tapeCols]
theorem tape_get (h : i < n) : (tapeCols T n)[i]? = some (printLine i (T i)) := by
  simp [tapeCols,List.getElem?_range h]

theorem forest_succ : forest T (j+1) = .node (tapeCols T j ++ [printLine j (T j)]) := by
  simp [forest,tapeCols,List.range_succ]

theorem shift_line (h : c ≤ i) (L : Line) (d : ℕ) :
    Tree.mapCol (shiftVal c d) (printLine i L) = printLine (i+d) (L.map (moved c d)) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [printLine,List.map_cons,Tree.mapCol,outer_shift h d] at *
    rw [ih]; rfl

theorem shift_donor (h : ∀ e ∈ V, e.1 < c ∧ FitsAt c e.2) (d b : ℕ) :
    (printLine c V).map (fun x => (x.1, Tree.map (shiftVal c d) x.2)) =
      printLine (c+d) (V.map (moved c b)) := by
  simp only [printLine,List.map_map]
  apply List.map_congr_left
  rintro ⟨i,p⟩ hi
  obtain ⟨u,v⟩ := h _ hi
  simp only [Function.comp_apply,moved_fixed u v,outer_shift le_rfl d,
    show rename (shift c d) p.key = p.key from congrArg key (lift_fixed v d)]

def blockStep (T : Tape) (j c : ℕ) (A V : Line) :=
  stage c (j-c) (printLine j A) (printLine c V) ((tapeCols T j).drop (c+1))

theorem iter_append (f : ℕ → Forest → Forest) (h : ∀ i z, (f i z).cols = (f i .empty).cols ++ z.cols)
    (n : ℕ) (z : Forest) :
    (iterDown f n z).cols = (iterDown f n .empty).cols ++ z.cols := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [iterDown,iterDown,ih,ih (f _ .empty),h,List.append_assoc]

theorem block_append (n : ℕ) :
    let f := blockStep T j c A V
    (iterDown f (n+1) .empty).cols = (iterDown f n .empty).cols ++ (f (n+1) .empty).cols := by
  exact iter_append (blockStep T j c A V) (by intros; simp [blockStep,stage,Tree.cols,Tree.empty]) n _

theorem block_first (hc : c < j) (h : ∀ e ∈ V, e.1 < c ∧ FitsAt c e.2) (n : ℕ) :
    (blockStep T j c A V (n+1) .empty).cols =
      printLine (j+n*(j-c)) ((A ++ V).map (moved c (n*(j-c)))) ::
      ((tapeCols T j).drop (c+1)).map (Tree.mapCol (shiftVal c ((n+1)*(j-c)))) := by
  simp only [blockStep,stage,Tree.cols,Tree.empty,Nat.add_sub_cancel,List.append_nil,
    shift_line hc.le,shift_donor h _ (n*(j-c)),List.map_append,
    show c+(n+1)*(j-c) = j+n*(j-c) by rw [Nat.succ_mul]; omega]
  simp [printLine]

end R5KLowerRestart
/-! Decode every complete native block, including arbitrary many helpers. -/
set_option autoImplicit false
namespace R5KLowerRestart
open BTBMS QB QB.History QB.History.Phys Price
variable {c j i n : ℕ} {T U : Tape} {A V L : Line}

theorem Left.cols (h : Left T U n) : tapeCols U n = tapeCols T n := by
  apply List.map_congr_left
  intro i hi
  rw [h _ (List.mem_range.mp hi)]

theorem tape_add (U : Tape) (j d : ℕ) : tapeCols U (j+d) = tapeCols U j ++
    (List.range d).map (fun i => printLine (j+i) (U (j+i))) := by
  simp [tapeCols,List.range_add,Function.comp_def]

theorem tape_cut (U : Tape) (h : c ≤ j) :
    (tapeCols U j).drop c = (List.range (j-c)).map (fun i => printLine (c+i) (U (c+i))) := by
  conv_lhs => rw [← Nat.add_sub_of_le h, tape_add]
  have e : (tapeCols U c).length = c := tape_length
  rw [List.drop_append_of_le_length e.ge,List.drop_eq_nil_of_le e.le,List.nil_append]

theorem extend_block (h : Copies T U j c n L) (lt : c < j) :
    ∃ W, Copies T W j c (n+1) L ∧ Left U W (j+n*(j-c)) := by
  let k := j+n*(j-c)
  let W : Tape := fun i => if i < k then U i else if i = k then L.map (moved c (n*(j-c))) else
    (T (i-(n+1)*(j-c))).map (moved c ((n+1)*(j-c)))
  have left : Left U W k := fun i hi => by simp [W,hi]
  refine ⟨W,⟨fun i hi => (left _ (show i < k by unfold k; omega)).trans (h.1 _ hi),?_⟩,left⟩
  intro m hm
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with l|rfl
  · obtain ⟨x,y⟩ := h.2 _ l
    have p := Nat.mul_lt_mul_of_pos_right l (show 0 < j-c by omega)
    have q := Nat.mul_le_mul_right (j-c) (show m+1 ≤ n from l)
    exact ⟨(left _ (by dsimp [k]; omega)).trans x,
      fun i a b => (left _ (by dsimp [k]; omega)).trans (y i a b)⟩
  · refine ⟨by simp [W,k],?_⟩
    intro i a b
    have e : k < i+(m+1)*(j-c) := by dsimp [k]; rw [Nat.succ_mul]; omega
    simp [W,not_lt.mpr e.le,e.ne']

theorem copies_print (r : Copies T U j c (n+1) (A ++ V)) (lt : c < j)
    (h : ∀ e ∈ V, e.1 < c ∧ FitsAt c e.2) :
    tapeCols U (j+(n+1)*(j-c)) = tapeCols U (j+n*(j-c)) ++
      (blockStep T j c A V (n+1) .empty).cols := by
  obtain ⟨e,w⟩ := r.2 n (Nat.lt_succ_self n)
  let k := j+n*(j-c)
  have eq : j+(n+1)*(j-c) = (k+1)+(j-(c+1)) := by dsimp [k]; rw [Nat.succ_mul]; omega
  rw [eq,tape_add,show tapeCols U (k+1) = tapeCols U k ++ [printLine k (U k)] by
    simp [tapeCols,List.range_succ],List.append_assoc,List.singleton_append,block_first lt h,
    tape_cut T (show c+1 ≤ j from lt),List.map_map]
  change _ ++ printLine k (U (j+n*(j-c))) :: _ = _
  rw [e]
  congr 2
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have eq' : k+1+i = (c+1+i)+(n+1)*(j-c) := by dsimp [k]; rw [Nat.succ_mul]; omega
  rw [eq',w _ (by omega) (by omega)]
  exact (shift_line (by omega) _ _).symm

theorem iter_copies (lt : c < j) (h : ∀ e ∈ V, e.1 < c ∧ FitsAt c e.2) (n : ℕ) :
    ∃ U, Copies T U j c n (A ++ V) ∧ tapeCols U (j+n*(j-c)) = tapeCols T j ++
      (iterDown (blockStep T j c A V) n .empty).cols := by
  induction n with
  | zero => exact ⟨T,⟨fun _ _ => rfl,by simp⟩,by simp [iterDown,Tree.empty,Tree.cols]⟩
  | succ n ih =>
    obtain ⟨S,r,t⟩ := ih
    obtain ⟨U,u,l⟩ := extend_block r lt
    exact ⟨U,u,by rw [copies_print u lt h,l.cols,t,block_append,List.append_assoc]⟩

theorem expand_copies (lt : c < j) (g : Good T j) (q : ∀ e ∈ A, FitsAt j e.2) (n : ℕ) :
    ∃ U, Copies T U j c n (A ++ unused (T c) A) ∧
      expand (.node (tapeCols T j ++ [control (printLine j A) c])) n =
        some (forest U (j+n*(j-c))) := by
  have h := (g c lt).early
  obtain ⟨U,u,k⟩ := iter_copies (T := T) (A := A) (V := unused (T c) A) lt
    (fun _ e => h _ (List.mem_of_mem_drop e)) n
  have hc : c < (tapeCols T j).length := by rwa [tape_length]
  refine ⟨_,u,?_⟩
  rw [R5KCollapse.outer_raw hc n,forest,k,tape_length,List.getD_eq_getElem?_getD,tape_get lt,
    Option.getD_some,scan_eq (fun e he => (h e he).2) q]
  rfl

end R5KLowerRestart
