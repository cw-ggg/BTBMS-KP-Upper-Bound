import R5TranslateLowCall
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
open Geo
variable {j k : ℕ} {i e : N L} {u z : Obj V}

/-- 即使 i 为非标准数，仍可在内部拆成零或后继。 -/
theorem split_index (R : RawModel (E L)) (i : N L) : i = R.zero ∨ ∃ x, i = R.S x := by
  rw [R.s,R.z]
  have a : Ad R.M (fun i => ∃ x, i = R.M.S x) :=
    R.M.proj (fun h t => Fn.eq (show Fn R.M _ from h) (R.M.succ t))
  have b := R.M.ind ((R.M.idFn.eq (R.M.K 0)).neg.imp a) (fun h => (h rfl).elim) (fun x _ _ => ⟨x,rfl⟩) i
  exact or_iff_not_imp_left.mpr b

/-- 每个仍可能被读到的槽都高于下一次可能写入的名字，并有正确类型。 -/
def SoundSlots (R : RawModel (E L)) (F : Frame L) (σ : Env L) (v : Obj V) (d w e : N L) :=
  ∀ k, k ≤ 2 → ∀ i, i < w → R.S d < dest R k e i ∧ Typed F σ v k (dest R k e i)

theorem initial_slots (h : Addresses R d w) (t : TypedAt R F σ v n.val d w) :
    SoundSlots R F σ v d w (init R d) := by
  intro k hk i a
  obtain ⟨e₀,e₁,e₂,m⟩ := h.2 i a
  obtain ⟨t₀,t₁,t₂⟩ := t.2 _ a
  have lt (x : N L) : x < R.S x := by rw [R.s]; exact R.M.lt_next _
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · exact ⟨e₀.symm ▸ m,t₀⟩
  · exact ⟨e₁.symm ▸ m.trans (lt _),t₁⟩
  exact ⟨e₂.symm ▸ (m.trans (lt _)).trans (lt _),t₂⟩

theorem Update.classify (h : Update R j w e x) (hk : k≤2) (a : i<w) :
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

theorem SoundSlots.narrow {D W : N L} (s : SoundSlots R F σ v d w e) (hd : D≤d) (hw : W≤w) :
    SoundSlots R F σ v D W e := by
  intro k hk i hi
  obtain ⟨u,t⟩ := s k hk i (hi.trans_le hw)
  rw [R.s] at u ⊢
  exact ⟨((R.M.next _ _).mpr (R.M.lt_next_iff.mpr hd)).trans_lt u,t⟩

theorem SoundSlots.extend (s : SoundSlots R F σ v (R.S d) w e)
    (a : Update R j w e (R.S (R.S d))) (lv : Graph.OnDomain (inL V) v n.val)
    (ap : Val.Append (inL V) v u z) (t : Mem (inL V) u (domain F j)) :
    SoundSlots R F (push σ false (R.S (R.S d)) n.val) z d w (bind R j e (R.S (R.S d))) := by
  intro k hk i hi
  have lt : R.S d<R.S (R.S d) := by rw [R.s]; exact R.M.lt_next _
  rcases a.classify hk hi with ⟨rfl,_,eq⟩|⟨l,hl,_,eq⟩
  · rw [eq]
    refine ⟨lt,u,?_,t⟩
    simp only [push,and_self,↓reduceIte]
    exact (ap.kp_entry L.H.innerCore lv).mpr (.inr ⟨rfl,rfl⟩)
  obtain ⟨b,y,read,ty⟩ := s _ hk l hl
  rw [eq]
  refine ⟨lt.trans b,y,?_,ty⟩
  simp only [push,b.ne',and_false,↓reduceIte]
  exact (app_sub ap).move read

theorem SoundSlots.shadow (s : SoundSlots R F σ v d w e) (a : x≤R.S d)
    (ap : Val.Append (inL V) v u z) : SoundSlots R F (push σ false x n.val) z d w e := by
  intro k hk i hi
  obtain ⟨b,y,read,ty⟩ := s _ hk i hi
  refine ⟨b,y,?_,ty⟩
  simp only [push,(a.trans_lt b).ne',and_false,↓reduceIte]
  exact (app_sub ap).move read

theorem ca_slots {b : N L} {k : GapStudy.ThreeSort.Kind} (h : CA R k b p)
    (t : TypedAt R F σ v n.val (R.S (dep R (moved R false R.zero b))) (width R (moved R false R.zero b)))
    (mu : Mem (inL V) u F.d) {W X : Obj V} (a : Val.Append (inL V) v W u)
    (x : Mem (inL V) X (domain F (GapStudy.ThreeSort.Tagged.KindIndex k)))
    (c : Val.Append (inL V) u X z) :
    let j := GapStudy.ThreeSort.Tagged.KindIndex k
    let q := moved R false R.zero b
    let d := R.S (dep R q)
    SoundSlots R F (push (push σ false R.zero n.val) false (R.S d) (R.S n).val) z
      (dep R q) (width R q) (bind R j (init R d) (R.S d)) := by
  have first := (initial_slots h.2.1.1 t).shadow (n:=n) (x:=R.zero) (by rw [R.z]; exact R.M.zero _) a
  exact first.extend h.2.2.1 (kp_push_length L.H.innerCore F.row mu t.1 (succ R _) a) c x
end
end R5TranslateLow
