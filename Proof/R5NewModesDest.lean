import R5NewModesGuard

/-! 低型矩阵与四个钟变量之间的地址关系。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Low
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation R5TranslateVerified
open R5TranslateLow
open R5UpperChecker (emit put)
open GapStudy.RealClock.Syntax (clock cut edge)
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
variable {R} {b p q e i x w d : M.N} {j k : ℕ}
theorem classify (h : R5TranslateLow.Update R j w e x) (hk : k≤2) (a : i<w) :
    (k=j ∧ i=R.zero ∧ dest R k (bind R j e x) i=x) ∨
    ∃ l, l<w ∧ (if k=j then i=R.S l else i=l) ∧ dest R k (bind R j e x) i=dest R k e l := by
  have r : if j=k then (dest R k (bind R j e x) R.zero = x ∧
       ∀i, i<w → dest R k (bind R j e x) (R.S i) = dest R k e i)
      else (∀i, i<w → dest R k (bind R j e x) i = dest R k e i) := by
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
    · exact h.1
    · exact h.2.1
    exact h.2.2
  split at r
  · subst j
    rcases split_index R i with rfl|⟨l,rfl⟩
    · exact .inl ⟨rfl,rfl,r.1⟩
    have lt : l<w := (show l<R.S l by rw [R.s]; exact R.M.lt_next _).trans a
    exact .inr ⟨l,lt,by simp,r.2 _ lt⟩
  next b => exact .inr ⟨i,a,if_neg (Ne.symm b) |>.mpr rfl,r _ a⟩

theorem initial_bound (h : Addresses R d w) (k : ℕ) (hk : k≤2) (i : M.N) (hi : i<w) :
    R.S d < dest R k (init R d) i := by
  obtain ⟨e₀,e₁,e₂,m⟩ := h.2 i hi
  have lt (x : M.N) : x < R.S x := by rw [R.s]; exact R.M.lt_next _
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · exact e₀.symm ▸ m
  · exact e₁.symm ▸ m.trans (lt _)
  exact e₂.symm ▸ (m.trans (lt _)).trans (lt _)

theorem ca_dest {k : Kind} (h : CA R k b p) :
    let q := moved R false R.zero b
    let v := fresh R q
    let e := bind R (Tagged.KindIndex k) (init R (R.S (dep R q))) v
    ∀ j, j ≤ 2 → ∀ i, i < width R q → R.S (dep R q) < dest R j e i := by
  intro q v e j hj i hi
  have lt : R.S (dep R q) < v := by unfold v fresh; rw [R.s]; exact R.M.lt_next _
  rcases classify h.2.2.1 hj hi with ⟨_,_,a⟩|⟨l,m,_,a⟩
  · exact a.symm ▸ lt
  exact a.symm ▸ lt.trans (initial_bound h.2.1.1 _ hj _ m)

namespace Dest
structure Walk (R : RawModel M.pred) (e p top : M.N) (Q : ℕ → M.N → M.N → Prop) : Prop where
  call : Call R e p
  cap : R.S (dep R p) < top
  slots : ∀ k, k≤2 → ∀ i, i < width R p →
    R.S (dep R p) < dest R k e i ∧ Q k i (dest R k e i)

variable {a : M.N} {Q Q' : ℕ → M.N → M.N → Prop}

theorem step (h : Call R e p) : ∃ n l, R5TranslateLow.Step R n l e p := by
  obtain ⟨n,l,b,t,r⟩ := h.closed
  exact ⟨n,l,r _ b h.syn.1 _ t.1 t.2⟩

theorem Walk.down (h : Walk R e p a Q) (k : Call R e q)
    (d : dep R q ≤ dep R p) (w : width R q ≤ width R p) : Walk R e q a Q := by
  have le : R.S (dep R q) ≤ R.S (dep R p) := by
    rw [R.s]; exact (R.M.next _ _).mpr (R.M.lt_next_iff.mpr d)
  refine ⟨k,le.trans_lt h.cap,?_⟩
  intro j hj i hi
  obtain ⟨u,v⟩ := h.slots j hj i (hi.trans_le w)
  exact ⟨le.trans_lt u,v⟩

theorem Walk.negate (h : Walk R e (neg R p) a Q) : Walk R e p a Q := by
  obtain ⟨_,_,s⟩ := step h.call
  have t := s.2.2.2.1 (R.left_pair _ _)
  simp only [neg,R.right_pair] at t
  exact h.down h.call.neg.1 t.2.1.symm.le t.2.2.1.symm.le

omit [Zero M.N] in
theorem right_le {x y z : M.N} (h : MaxEq x y z) : y ≤ z := by
  rcases h with ⟨m,rfl⟩|⟨_,rfl⟩
  · exact le_of_not_gt m
  exact le_rfl

theorem Walk.right (h : Walk R e (Con R p q) a Q) : Walk R e q a Q := by
  obtain ⟨_,_,s⟩ := step h.call
  have t := s.2.2.2.2.1 (R.left_pair _ _)
  simp only [Con,R.right_pair,R.left_pair] at t
  exact h.down h.call.and.2.1 (right_le t.2.2.1) (right_le t.2.2.2.1)

omit [Zero M.N] in
theorem left_le {x y z : M.N} (h : MaxEq x y z) : x ≤ z := by
  rcases h with ⟨_,rfl⟩|⟨m,rfl⟩
  · exact le_rfl
  exact m.le

theorem Walk.left (h : Walk R e (Con R p q) a Q) : Walk R e p a Q := by
  obtain ⟨_,_,s⟩ := step h.call
  have t := s.2.2.2.2.1 (R.left_pair _ _)
  simp only [Con,R.right_pair,R.left_pair] at t
  exact h.down h.call.and.1 (left_le t.2.2.1) (left_le t.2.2.2.1)

theorem Walk.arr (h : Walk R e (imp R p q) a Q) : Walk R e q a Q := h.negate.right.negate

theorem Walk.push (h : Walk R e (allF R j p) a Q) (hj : j=1 ∨ j=2)
    (new : fresh R p < a → Q' j R.zero (fresh R p))
    (old : ∀ k i z, fresh R p < a → fresh R p < z → Q k i z →
      Q' k (if k=j then R.S i else i) z) :
    fresh R p < a ∧ Walk R (bind R j e (fresh R p)) p (fresh R p) Q' := by
  obtain ⟨n,l,s⟩ := step h.call
  have t := s.2.2.2.2.2.2 (R.left_pair _ _)
  simp only [allF,ex,R.left_pair,R.right_pair] at t
  have w : Quant R j n l e (allF R j p) p := by
    rcases hj with rfl|rfl
    · exact t.1 rfl
    exact t.2 (fun u => (by decide : (1:ℕ)≠0) (numeral_inj R (show num R 1=num R 0 from u)))
  have eq : R.S (dep R (allF R j p)) = fresh R p := congrArg R.S w.1
  have b := eq ▸ h.cap
  have lt : R.S (dep R p) < fresh R p := by unfold fresh; rw [R.s]; exact R.M.lt_next _
  refine ⟨b,(h.call.allF hj).1,lt,?_⟩
  intro k hk i hi
  rcases classify w.2.2.1.2 hk hi with ⟨rfl,rfl,m⟩|⟨u,hu,f,m⟩
  · erw [m]; exact ⟨lt,new b⟩
  erw [m]
  obtain ⟨r,v⟩ := h.slots _ hk u (hu.trans_le w.2.1.symm.le)
  rw [eq] at r
  have z := old k u _ b r v
  have e : i = (if k=j then R.S u else u) := by split at f <;> split <;> first | assumption | contradiction
  exact ⟨lt.trans r,e.symm ▸ z⟩

def Marked (x u : M.N) (k : ℕ) (i z : M.N) := z=x → k=2 ∧ i=u

theorem Walk.next {u : M.N} (h : Walk R e (allF R j p) a (Marked x u))
    (hj : j=1 ∨ j=2) (bound : a ≤ x) : fresh R p < a ∧
    Walk R (bind R j e (fresh R p)) p (fresh R p) (Marked x (if 2=j then R.S u else u)) := by
  refine h.push hj (fun lt eq => ((lt.trans_le bound).ne eq).elim) ?_
  intro k i z _ _ m eq
  obtain ⟨rfl,rfl⟩ := m eq
  exact ⟨rfl,rfl⟩
end Dest

open Dest in
theorem clock_dest (h : Spine R b) :
    xname R b < Hname R b ∧ Hname R b < iname R b ∧ iname R b < Fname R b ∧
    ∀ j, j ≤ 2 → ∀ i, i < width R b → ¬ (j = 2 ∧ i = R.S R.zero) →
      R.S (dep R b) < dest R j (e₄ R b) i ∧ dest R j (e₄ R b) i ≠ Fname R b := by
  have s : Walk R (e₀ R b) (ax R b) (fresh R (ax R b)) (fun _ _ _ => True) := by
    refine ⟨rootCall h.checked,?_,fun j l i m => ⟨initial_bound h.cover.1 j l i m,trivial⟩⟩
    unfold fresh; rw [R.s]; exact R.M.lt_next _
  have w := s.arr.negate.push (Q':=Marked (Fname R b) R.zero) (j:=2) (.inr rfl)
    (fun _ _ => ⟨rfl,rfl⟩) (fun _ _ _ _ lt _ eq => (lt.ne' eq).elim)
  obtain ⟨i,r⟩ := w.2.negate.next (j:=1) (.inl rfl) le_rfl
  obtain ⟨j,q⟩ := r.arr.negate.next (j:=2) (.inr rfl) i.le
  obtain ⟨k,v⟩ := q.negate.right.next (j:=1) (.inl rfl) (j.trans i).le
  refine ⟨k,j,i,?_⟩
  intro l hl u hu n
  obtain ⟨a,m⟩ := v.left.arr.slots _ hl _ hu
  exact ⟨a,fun eq => n (m eq)⟩

end R5NewClock.Proof.Low
