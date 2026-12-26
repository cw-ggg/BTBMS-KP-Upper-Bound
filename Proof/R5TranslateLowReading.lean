import R5TranslateLowSlots
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateLow
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
open R5UpperTruth (Frame MemAt EqualTruth Both memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps)
open R5TranslateRows (Decoder succ)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q x y d w n : N L} {f g v : Obj V} {σ : Env L}
variable {j : ℕ} {e i : N L} {u z : Obj V}

structure Reading (F : Frame L) (Q : Diagram R A) (e p n : N L) (σ : Env L) (v f : Obj V) : Prop where
  call : Call R e p
  image : Q.I (code R e p) n.val σ f
  bound : SoundSlots R F σ v (dep R p) (width R p) e
  row : Mem (inL V) v F.d
  length : Graph.OnDomain (inL V) v n.val

theorem Call.step (h : Call R e p) : ∃ n l, p<n ∧ Forest R l n ∧ Step R n l e p := by
  obtain ⟨n,l,b,t,r⟩ := h.closed
  exact ⟨n,l,b,r,r _ b h.syn.1 _ t.1 t.2⟩

omit [_root_.Zero (N L)] in
theorem bounds {a b c : N L} (h : MaxEq a b c) : a≤c ∧ b≤c := by
  rcases h with ⟨m,rfl⟩|⟨m,rfl⟩
  · exact ⟨le_rfl,le_of_not_gt m⟩
  exact ⟨m.le,le_rfl⟩

variable (D : Decoder R Q.d Y Q.I) (T : Tags J Q)
include D in
theorem Reading.negative (h : Reading F Q e (neg R p) n σ v f) :
    ∃g, Reading F Q e p n σ v g ∧
      (Graph.Entry (inL V) F.t f v ↔ ¬ Graph.Entry (inL V) F.t g v) := by
  obtain ⟨_,_,_,_,k⟩ := h.call.step
  have t := k.2.2.2.1 (R.left_pair _ _)
  simp only [neg,R.right_pair] at t
  have i := h.image
  rw [h.call.neg.2] at i
  obtain ⟨g,node,r⟩ := D.neg i
  exact ⟨g,⟨h.call.neg.1,r,h.bound.narrow t.2.1.symm.le t.2.2.1.symm.le,h.row,h.length⟩,
    node_iff L.H.innerCore F.row node (D.well i) h.row ((fits_iff F.row h.row).mpr h.length)⟩

include D in
theorem Reading.conjunction (h : Reading F Q e (Con R p q) n σ v f) :
    ∃g t, Reading F Q e p n σ v g ∧ Reading F Q e q n σ v t ∧
      (Graph.Entry (inL V) F.t f v ↔ Graph.Entry (inL V) F.t g v ∧ Graph.Entry (inL V) F.t t v) := by
  obtain ⟨_,_,_,_,k⟩ := h.call.step
  have t := k.2.2.2.2.1 (R.left_pair _ _)
  simp only [Con,R.right_pair,R.left_pair] at t
  obtain ⟨l,r⟩ := bounds t.2.2.1
  obtain ⟨w,z⟩ := bounds t.2.2.2.1
  have i := h.image
  rw [h.call.and.2.2] at i
  obtain ⟨_,a,b,node,pair,u,c⟩ := D.and i
  exact ⟨a,b,⟨h.call.and.1,u,h.bound.narrow l w,h.row,h.length⟩,
    ⟨h.call.and.2.1,c,h.bound.narrow r z,h.row,h.length⟩,
    (node_iff L.H.innerCore F.row node (D.well i) h.row ((fits_iff F.row h.row).mpr h.length)).trans
    (conj_iff pair)⟩

def Binder (R : RawModel (E L)) (j : ℕ) (p q : N L) :=
  (j=0 ∧ ∃x, p=ex R 5 x q) ∨ (j=1 ∧ p=ex R 6 R.zero q) ∨
    (j=2 ∧ ∃x, x≠R.zero ∧ p=ex R 6 x q)

theorem Call.quant (h : Call R e p) (u : Binder R j p q) :
    j≤2 ∧ (∃b l, Quant R j b l e p q) ∧ Call R (bind R j e (fresh R q)) q := by
  obtain ⟨b,l,a,t,r⟩ := h.closed
  have k := r _ a h.syn.1 _ t.1 t.2
  have w : j≤2 ∧ Quant R j b l e p q ∧ R5UpperTranslation.Child R p q := by
    have c := (R5TranslateRows.children h.syn).2.2
    rcases u with ⟨rfl,x,rfl⟩|⟨rfl,rfl⟩|⟨rfl,x,m,rfl⟩
    · have y := k.2.2.2.2.2.1 (R.left_pair _ _)
      have z := c (.inl (R.left_pair _ _))
      simp only [ex,R.right_pair] at y z
      exact ⟨by decide,y,z⟩
    · have y := k.2.2.2.2.2.2 (R.left_pair _ _)
      have z := c (.inr (R.left_pair _ _))
      simp only [ex,R.right_pair,R.left_pair] at y
      simp only [ex,R.right_pair] at z
      exact ⟨by decide,y.1 trivial,z⟩
    have y := k.2.2.2.2.2.2 (R.left_pair _ _)
    have z := c (.inr (R.left_pair _ _))
    simp only [ex,R.right_pair,R.left_pair] at y
    simp only [ex,R.right_pair] at z
    exact ⟨by decide,y.2 m,z⟩
  obtain ⟨m,y,c⟩ := w
  exact ⟨m,⟨b,l,y⟩,h.syn.child R c,b,l,c.1.trans a,y.2.2.2.1,r⟩

include D T in
theorem Reading.quantifier (h : Reading F Q e p n σ v f) (m : Sub (inL V) J.v v)
    (b : Binder R j p q) :
    let x := fresh R q
    ∃g, (∀ y, Mem (inL V) y (domain F j) → ∀ z, Mem (inL V) z F.d → Val.Append (inL V) v y z →
      Reading F Q (bind R j e x) q (R.S n) (push σ false x n.val) z g) ∧
      (Graph.Entry (inL V) F.t f v ↔ ∀ y, Mem (inL V) y F.c → Mem (inL V) y (domain F j) →
        ∀ z, Mem (inL V) z F.d → Val.Append (inL V) v y z → Graph.Entry (inL V) F.t g z) := by
  have i := h.image
  obtain ⟨hj,⟨_,_,k⟩,c⟩ := h.call.quant b
  rw [k.2.2.2.2] at i
  obtain ⟨g,t,s⟩ := all_read D T hj i
  refine ⟨g,?_,s _ h.row m h.length⟩
  intro y hy z mz a
  exact ⟨c,t,(h.bound.narrow k.1.symm.le k.2.1.symm.le).extend k.2.2.1.2 h.length a hy,mz,
    kp_push_length L.H.innerCore F.row mz h.length (succ R _) a⟩

/-- 原子两端的内部索引均在当前跨度中。 -/
theorem inside {a b : N L} (h : MaxEq (R.S a) (R.S b) w) : a<w ∧ b<w := by
  rw [R.s] at h
  exact ⟨(R.M.next _ _).mp (bounds h).1,(R.M.next _ _).mp (bounds h).2⟩

include T in
theorem Reading.member (h : Reading F Q e (R.pair (num R 2) (R.pair x y)) n σ v f) :
    ∃ a b, Graph.Entry (inL V) v (σ false (dest R 0 e x)) a ∧ Mem (inL V) a (domain F 0) ∧
      Graph.Entry (inL V) v (σ false (dest R 1 e y)) b ∧ Mem (inL V) b (domain F 1) ∧
      (Graph.Entry (inL V) F.t f v ↔ Mem (inL V) a b) := by
  obtain ⟨_,_,_,_,k⟩ := h.call.step
  have t := k.2.2.1 (R.left_pair _ _)
  simp only [R.left_pair,R.right_pair] at t
  have i := h.image
  rw [t.2] at i
  obtain ⟨a,ea,ma⟩ := (h.bound 0 (by decide) x (inside t.1.2).1).2
  obtain ⟨b,eb,mb⟩ := (h.bound 1 (by decide) y (inside t.1.2).2).2
  exact ⟨a,b,ea,ma,eb,mb,(memAt_iff L.H.innerCore F.row (T.bel 3 (.inl rfl) i) h.row h.length ea eb).2⟩

include T in
theorem Reading.element (h : Reading F Q e (Rel R R.zero x y) n σ v f) :
    ∃ a b, Graph.Entry (inL V) v (σ false (dest R 1 e x)) a ∧ Mem (inL V) a (domain F 1) ∧
      Graph.Entry (inL V) v (σ false (dest R 2 e y)) b ∧ Mem (inL V) b (domain F 2) ∧
      (Graph.Entry (inL V) F.t f v ↔ Mem (inL V) a b) := by
  obtain ⟨_,_,_,_,k⟩ := h.call.step
  have t := k.2.1 (R.left_pair _ _)
  simp only [R5TranslateVerified.Rel,R.left_pair,R.right_pair] at t
  have i := h.image
  unfold R5TranslateVerified.Rel at i
  rw [t.2.1 trivial] at i
  obtain ⟨a,ea,ma⟩ := (h.bound 1 (by decide) x (inside t.1.2).1).2
  obtain ⟨b,eb,mb⟩ := (h.bound 2 (by decide) y (inside t.1.2).2).2
  exact ⟨a,b,ea,ma,eb,mb,(memAt_iff L.H.innerCore F.row (T.bel 4 (.inr rfl) i) h.row h.length ea eb).2⟩

theorem Reading.equal (h : Reading F Q e (Eqn R x y) n σ v f) :
    ∃ a b, Graph.Entry (inL V) v (σ false (dest R 0 e x)) a ∧ Mem (inL V) a (domain F 0) ∧
      Graph.Entry (inL V) v (σ false (dest R 0 e y)) b ∧ Mem (inL V) b (domain F 0) ∧
      (Graph.Entry (inL V) F.t f v ↔ a=b) := by
  obtain ⟨_,_,_,_,k⟩ := h.call.step
  have t := k.1 (R.left_pair _ _)
  simp only [Eqn,R.left_pair,R.right_pair] at t
  have i := h.image
  unfold Eqn at i
  rw [t.2] at i
  obtain ⟨a,ea,ma⟩ := (h.bound 0 (by decide) x (inside t.1.2).1).2
  obtain ⟨b,eb,mb⟩ := (h.bound 0 (by decide) y (inside t.1.2).2).2
  obtain ⟨_,r,p⟩ := Q.layout.atom false i (R.left_pair _ _)
  simp only [R.left_pair,R.right_pair] at p
  exact ⟨a,b,ea,ma,eb,mb,(node_iff L.H.innerCore F.row r (Q.layout.well i) h.row
    ((fits_iff F.row h.row).mpr h.length)).trans (atom_iff false p h.length ea eb)⟩

/-- 任意内部算术号只读原图实际采用的规则，不假定等于标准号。 -/
theorem Reading.relation (h : Reading F Q e (Rel R i x y) n σ v f) (a : i≠R.zero) :
    Typed F σ v 0 (dest R 0 e x) ∧ Typed F σ v 0 (dest R 0 e y) ∧
    A.read n.val (R.S (R.S (R.S (R.S i)))).val (σ false (dest R 0 e x)) (σ false (dest R 0 e y)) f := by
  obtain ⟨_,_,_,_,k⟩ := h.call.step
  have t := k.2.1 (R.left_pair _ _)
  simp only [R5TranslateVerified.Rel,R.left_pair,R.right_pair] at t
  have r := h.image
  unfold R5TranslateVerified.Rel at r
  rw [t.2.2 a] at r
  obtain ⟨_,_,_,b,c⟩ := r
  refine ⟨(h.bound 0 (by decide) x (inside t.1.2).1).2,(h.bound 0 (by decide) y (inside t.1.2).2).2,?_⟩
  simpa only [R.left_pair,R.right_pair] using Q.rel b c (R.left_pair _ _)
end
end R5TranslateLow
