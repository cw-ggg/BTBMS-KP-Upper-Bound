import R5TranslateLowRead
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

/-- 同一内部递归计算表中可到达的子调用。 -/
structure Call (R : RawModel (E L)) (e p : N L) : Prop where
  syn : Syntax R R.zero p
  closed : ∃ n l, p < n ∧ Fits R l e p ∧ Forest R l n

variable {e : N L}
theorem Checked.root (h : Checked R e p) : Call R e p :=
  ⟨h.1,_,_,by rw [R.s]; exact R.M.lt_next _,h.2.1,h.2.2⟩

theorem Call.neg (h : Call R e (R5UpperTranslation.neg R p)) :
    Call R e p ∧ code R e (R5UpperTranslation.neg R p) = R5UpperTranslation.neg R (code R e p) := by
  obtain ⟨n,l,b,t,r⟩ := h.closed
  have a := (r _ b h.syn.1 _ t.1 t.2).2.2.2.1 (R.left_pair _ _)
  simp only [R5UpperTranslation.neg,R.right_pair] at a
  have c := R5TranslateEnd.neg_child R h.syn
  exact ⟨⟨h.syn.child R c,n,l,c.1.trans b,a.1,r⟩,a.2.2.2⟩

theorem Call.and (h : Call R e (Con R p q)) :
    Call R e p ∧ Call R e q ∧ code R e (Con R p q) = Con R (code R e p) (code R e q) := by
  obtain ⟨n,l,b,t,r⟩ := h.closed
  have a := (r _ b h.syn.1 _ t.1 t.2).2.2.2.2.1 (R.left_pair _ _)
  simp only [Con,R.right_pair,R.left_pair] at a
  obtain ⟨c,d⟩ := R5TranslateEnd.and_child R h.syn
  exact ⟨⟨h.syn.child R c,n,l,c.1.trans b,a.1,r⟩,⟨h.syn.child R d,n,l,d.1.trans b,a.2.1,r⟩,a.2.2.2.2⟩

theorem Call.arr (h : Call R e (imp R p q)) :
    Call R e p ∧ Call R e q ∧ code R e (imp R p q) = imp R (code R e p) (code R e q) := by
  obtain ⟨k,r⟩ := h.neg
  obtain ⟨u,v,t⟩ := k.and
  exact ⟨u,v.neg.1,r.trans (congrArg (R5UpperTranslation.neg R) (t.trans (congrArg (Con R _) v.neg.2)))⟩

theorem Call.both (h : Call R e (both R p q)) :
    Call R e p ∧ Call R e q ∧ code R e (R5TranslateLow.both R p q) =
      R5TranslateLow.both R (code R e p) (code R e q) := by
  obtain ⟨u,v,t⟩ := h.and
  exact ⟨u.arr.1,u.arr.2.1,t.trans (congrArg₂ (Con R) u.arr.2.2 v.arr.2.2)⟩

def fresh (R : RawModel (E L)) (p : N L) := R.S (R.S (dep R p))

def allF (R : RawModel (E L)) (j : ℕ) (p : N L) := ex R 6 (num R (j-1)) p

theorem Call.allF {j : ℕ} (hj : j=1 ∨ j=2) (h : Call R e (R5TranslateLow.allF R j p)) :
    let v := fresh R p
    let t := bind R j e v
    Call R t p ∧ code R e (R5TranslateLow.allF R j p) = allAt R j v (code R t p) := by
  obtain ⟨n,l,b,t,r⟩ := h.closed
  have a := (r _ b h.syn.1 _ t.1 t.2).2.2.2.2.2.2 (R.left_pair _ _)
  have c := (R5TranslateRows.children h.syn).2.2 (.inr (R.left_pair _ _))
  simp only [R5TranslateLow.allF,ex,R.right_pair,R.left_pair] at c a
  have k : Quant R j n l e (R5TranslateLow.allF R j p) p := by
    rcases hj with rfl|rfl
    · exact a.1 rfl
    exact a.2 (fun u => (by decide : (1:ℕ)≠0) (R5TranslateEnd.digits R (show num R 1=num R 0 from u)))
  exact ⟨⟨h.syn.child R c,n,l,c.1.trans b,k.2.2.2.1,r⟩,k.2.2.2.2⟩

def someF (R : RawModel (E L)) (p : N L) := R5UpperTranslation.neg R (allF R 2 (R5UpperTranslation.neg R p))

theorem Call.someF (h : Call R e (R5TranslateLow.someF R p)) :
    let v := fresh R (R5UpperTranslation.neg R p)
    let t := bind R 2 e v
    Call R t p ∧ code R e (R5TranslateLow.someF R p) = R5UpperTranslation.neg R (allAt R 2 v (R5UpperTranslation.neg R (code R t p))) := by
  obtain ⟨u,w⟩ := h.neg
  obtain ⟨b,a⟩ := u.allF (j:=2) (.inr rfl)
  exact ⟨b.neg.1,w.trans (congrArg (R5UpperTranslation.neg R) (a.trans (congrArg (allAt R 2 _) b.neg.2)))⟩
end
end R5TranslateLow
