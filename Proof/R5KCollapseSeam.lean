import R5KCollapsePath

/-! A splice certificate and the transfer of arbitrary threshold paths. -/
set_option autoImplicit false
namespace R5KCollapse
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

end R5KCollapse
