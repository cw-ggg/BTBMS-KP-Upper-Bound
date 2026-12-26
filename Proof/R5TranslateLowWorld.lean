import R5TranslateLowView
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
variable {s : Bool} {b i e : N L}
open GapStudy.ThreeSort (Low Full)
open R5UpperChecker (put emit)
local notation "World" => GapStudy.ThreeSort.Env
variable {ρ : World F.B.model} {j : ℕ} {u z : Obj V}

/-- 同一三类环境中各标准下标的实际对象。 -/
def obj (F : Frame L) (ρ : World F.B.model) (j i : ℕ) : Obj V :=
  match j with
  | 0 => (ρ.n i).val.val
  | 1 => (ρ.r i).val.val
  | _ => (ρ.f i).val.val

def ShiftAt (F : Frame L) (ρ τ : World F.B.model) (j : ℕ) (u : Obj V) :=
  obj F τ j 0 = u ∧ (∀ i, obj F τ j (i+1) = obj F ρ j i) ∧
    ∀ k, k≤2 → k≠j → ∀ i, obj F τ k i = obj F ρ k i

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem shift_num (ρ : World F.B.model) (a : F.B.model.N) :
    ShiftAt F ρ (ρ.bind .num a) 0 a.val.val := by
  refine ⟨rfl,fun _ => rfl,?_⟩
  intro k l ne i
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl <;> rfl

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem shift_real (ρ : World F.B.model) (a : F.B.model.R) :
    ShiftAt F ρ (ρ.bind .real a) 1 a.val.val := by
  refine ⟨rfl,fun _ => rfl,?_⟩
  intro k l ne i
  rcases (show k=0 ∨ k=2 by omega) with rfl|rfl <;> rfl

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem shift_family (ρ : World F.B.model) (a : F.B.model.F) :
    ShiftAt F ρ (ρ.top a) 2 a.val.val := by
  refine ⟨rfl,fun _ => rfl,?_⟩
  intro k l ne i
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> rfl

structure AtWorld (J : F.Context G) (R : RawModel (E L)) (e p n : N L) (σ : Env L)
    (v : Obj V) (ρ : World F.B.model) : Prop where
  call : Call R e p
  slots : SoundSlots R F σ v (dep R p) (width R p) e
  row : Mem (inL V) v F.d
  sub : Sub (inL V) J.v v
  len : Graph.OnDomain (inL V) v n.val
  read : ∀ k, k≤2 → ∀ i, num R i < width R p →
    Graph.Entry (inL V) v (σ false (dest R k e (num R i))) (obj F ρ k i)

theorem start_world (h : Call R e p) (s : SoundSlots R F σ v (dep R p) (width R p) e)
    (m : Mem (inL V) v F.d) (t : Sub (inL V) J.v v) (l : Graph.OnDomain (inL V) v n.val) :
    ∃ ρ, AtWorld J R e p n σ v ρ := by
  let entry := fun k i => Graph.Entry (inL V) v (σ false (dest R k e (num R i)))
  have pick (i : ℕ) : ∃ a : F.B.model.N, ∃ b : F.B.model.R, ∃ c : F.B.model.F,
      num R i < width R p → entry 0 i a.val.val ∧ entry 1 i b.val.val ∧ entry 2 i c.val.val := by
    by_cases u : num R i < width R p
    · obtain ⟨_,r,m⟩ := (s 0 (by decide) _ u).2
      obtain ⟨_,r',m'⟩ := (s 1 (by decide) _ u).2
      obtain ⟨_,r'',m''⟩ := (s 2 le_rfl _ u).2
      obtain ⟨a,rfl⟩ := (F.num_iff _).mp m
      obtain ⟨b,rfl⟩ := (F.real_iff _).mp m'
      obtain ⟨c,rfl⟩ := (F.fam_iff _).mp m''
      exact ⟨a,b,c,fun _ => ⟨r,r',r''⟩⟩
    exact ⟨Classical.choice F.B.model.num,Classical.choice F.B.model.real,F.W,fun a => (u a).elim⟩
  choose a b c hc using pick
  refine ⟨⟨a,b,c⟩,h,s,m,t,l,?_⟩
  intro k hk i hi
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · exact (hc i hi).1
  · exact (hc i hi).2.1
  exact (hc i hi).2.2

namespace AtWorld
variable (a : AtWorld J R e p n σ v ρ)
include a in
theorem reading (i : Q.I (code R e p) n.val σ f) : Reading F Q e p n σ v f :=
  ⟨a.call,i,a.slots,a.row,a.len⟩

include a in
theorem down (h : Call R e q) (d : dep R q ≤ dep R p) (w : width R q ≤ width R p) :
    AtWorld J R e q n σ v ρ :=
  ⟨h,a.slots.narrow d w,a.row,a.sub,a.len,fun k l i hi => a.read k l i (hi.trans_le w)⟩

theorem negative (h : AtWorld J R e (neg R q) n σ v ρ) : AtWorld J R e q n σ v ρ := by
  obtain ⟨_,_,_,_,k⟩ := h.call.step
  have t := k.2.2.2.1 (R.left_pair _ _)
  simp only [neg,R.right_pair] at t
  exact h.down h.call.neg.1 t.2.1.symm.le t.2.2.1.symm.le

theorem conjunction (h : AtWorld J R e (Con R p q) n σ v ρ) :
    AtWorld J R e p n σ v ρ ∧ AtWorld J R e q n σ v ρ := by
  obtain ⟨_,_,_,_,k⟩ := h.call.step
  have t := k.2.2.2.2.1 (R.left_pair _ _)
  simp only [Con,R.right_pair,R.left_pair] at t
  obtain ⟨l,r⟩ := bounds t.2.2.1
  obtain ⟨w,z⟩ := bounds t.2.2.2.1
  exact ⟨h.down h.call.and.1 l w,h.down h.call.and.2.1 r z⟩

theorem arrow (h : AtWorld J R e (imp R p q) n σ v ρ) :
    AtWorld J R e p n σ v ρ ∧ AtWorld J R e q n σ v ρ :=
  ⟨h.negative.conjunction.1,h.negative.conjunction.2.negative⟩

include a in
theorem extend {τ : World F.B.model} (h : Binder R j p q) (r : ShiftAt F ρ τ j u)
    (m : Mem (inL V) u (domain F j)) (mz : Mem (inL V) z F.d) (ap : Val.Append (inL V) v u z) :
    AtWorld J R (bind R j e (fresh R q)) q (R.S n) (push σ false (fresh R q) n.val) z τ := by
  obtain ⟨_,⟨_,_,k⟩,c⟩ := a.call.quant h
  have s := a.slots.narrow k.1.symm.le k.2.1.symm.le
  have upd := k.2.2.1.2
  refine ⟨c,s.extend upd a.len ap m,mz,fun _ h => app_sub ap _ (a.sub _ h),
    kp_push_length L.H.innerCore F.row mz a.len (succ R _) ap,?_⟩
  intro t ht i hi
  have g : if j=t then (dest R t (bind R j e (fresh R q)) R.zero = fresh R q ∧
       ∀i, i<width R q → dest R t (bind R j e (fresh R q)) (R.S i) = dest R t e i)
      else (∀i, i<width R q → dest R t (bind R j e (fresh R q)) i = dest R t e i) := by
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl
    · exact upd.1
    · exact upd.2.1
    exact upd.2.2
  have old (i) (l : num R i < width R q) :
      Graph.Entry (inL V) z (push σ false (fresh R q) n.val false (dest R t e (num R i))) (obj F ρ t i) := by
    have lt : fresh R q < dest R t e (num R i) := (s _ ht _ l).1
    simp only [push,lt.ne',and_false,↓reduceIte]
    exact (app_sub ap).move (a.read _ ht _ (l.trans_le k.2.1.symm.le))
  split at g
  · subst t
    cases i with
    | zero =>
      rw [num,g.1,r.1]
      simp only [push,and_self,↓reduceIte]
      exact (ap.kp_entry L.H.innerCore a.len).mpr (.inr ⟨rfl,rfl⟩)
    | succ i =>
      have l : num R i < width R q := (R5TranslateRows.num_lt R (Nat.lt_succ_self i)).trans hi
      rw [num,g.2 _ l,r.2.1]
      exact old i l
  next ne =>
    rw [g _ hi,r.2.2 _ ht (Ne.symm ne)]
    exact old i hi
end AtWorld
end
end R5TranslateLow
