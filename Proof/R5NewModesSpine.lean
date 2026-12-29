import R5NewModesData

/-! 原内部码的子调用及四次绑定。 -/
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
variable {p q x e : M.N}
theorem children {p x : M.N} (s : Syntax R x p) :
    (R.left p = num R 3 → Child R p (R.right p)) ∧
    (R.left p = num R 4 → Child R p (R.left (R.right p)) ∧ Child R p (R.right (R.right p))) ∧
    (R.left p = num R 5 ∨ R.left p = num R 6 → Child R p (R.right (R.right p))) := by
  have e (j k : ℕ) : num R j = num R k ↔ j = k := (numeral_inj R).eq_iff
  rcases s.root R with ⟨t,_⟩|⟨t,_⟩|⟨t,_⟩|⟨t,c,_⟩|⟨t,c,b,_⟩|⟨t,c,_⟩|⟨t,c,_⟩ <;>
    simp [t,e] <;> first | assumption | exact ⟨c,b⟩


theorem neg_child (a : Syntax R x (neg R p)) : Child R (neg R p) p := by
  simpa only [neg,R.right_pair] using (children R a).1 (R.left_pair _ _)

theorem and_child (a : Syntax R x (Con R p q)) : Child R (Con R p q) p ∧ Child R (Con R p q) q := by
  simpa only [Con,R.right_pair,R.left_pair] using (children R a).2.1 (R.left_pair _ _)

variable {R}
theorem rootCall (h : Checked R e p) : Call R e p :=
  ⟨h.1,_,_,by rw [R.s]; exact R.M.lt_next _,h.2.1,h.2.2⟩

theorem Call.neg (h : Call R e (R5UpperTranslation.neg R p)) :
    Call R e p ∧ code R e (R5UpperTranslation.neg R p) = R5UpperTranslation.neg R (code R e p) := by
  obtain ⟨n,l,b,t,r⟩ := h.closed
  have a := (r _ b h.syn.1 _ t.1 t.2).2.2.2.1 (R.left_pair _ _)
  simp only [R5UpperTranslation.neg,R.right_pair] at a
  have c := neg_child R h.syn
  exact ⟨⟨h.syn.child R c,n,l,c.1.trans b,a.1,r⟩,a.2.2.2⟩

theorem Call.and (h : Call R e (Con R p q)) :
    Call R e p ∧ Call R e q ∧ code R e (Con R p q) = Con R (code R e p) (code R e q) := by
  obtain ⟨n,l,b,t,r⟩ := h.closed
  have a := (r _ b h.syn.1 _ t.1 t.2).2.2.2.2.1 (R.left_pair _ _)
  simp only [Con,R.right_pair,R.left_pair] at a
  obtain ⟨c,d⟩ := and_child R h.syn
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



theorem Call.allF {j : ℕ} (hj : j=1 ∨ j=2) (h : Call R e (Low.allF R j p)) :
    let v := fresh R p
    let t := bind R j e v
    Call R t p ∧ code R e (Low.allF R j p) = allAt R j v (code R t p) := by
  obtain ⟨n,l,b,t,r⟩ := h.closed
  have a := (r _ b h.syn.1 _ t.1 t.2).2.2.2.2.2.2 (R.left_pair _ _)
  have c := (children R h.syn).2.2 (.inr (R.left_pair _ _))
  simp only [Low.allF,ex,R.right_pair,R.left_pair] at c a
  have k : Quant R j n l e (Low.allF R j p) p := by
    rcases hj with rfl|rfl
    · exact a.1 rfl
    exact a.2 (fun u => (by decide : (1:ℕ)≠0) (numeral_inj R (show num R 1=num R 0 from u)))
  exact ⟨⟨h.syn.child R c,n,l,c.1.trans b,k.2.2.2.1,r⟩,k.2.2.2.2⟩


theorem Call.someF (h : Call R e (Low.someF R p)) :
    let v := fresh R (R5UpperTranslation.neg R p)
    let t := bind R 2 e v
    Call R t p ∧ code R e (Low.someF R p) = R5UpperTranslation.neg R (allAt R 2 v (R5UpperTranslation.neg R (code R t p))) := by
  obtain ⟨u,w⟩ := h.neg
  obtain ⟨b,a⟩ := u.allF (j:=2) (.inr rfl)
  exact ⟨b.neg.1,w.trans (congrArg (R5UpperTranslation.neg R) (a.trans (congrArg (allAt R 2 _) b.neg.2)))⟩
theorem spine (b : M.N) (c : cover R (dep R (ax R b)) (ax R b))
    (h : Checked R (e₀ R b) (ax R b)) : Spine R b := by
  obtain ⟨t₀,s₀,h₀⟩ := (rootCall h).arr
  obtain ⟨s₁,h₁⟩ := s₀.someF
  obtain ⟨s₂,h₂⟩ := s₁.allF (j:=1) (.inl rfl)
  obtain ⟨t₂,b₂,k₂⟩ := s₂.arr
  obtain ⟨s₃,h₃⟩ := b₂.someF
  obtain ⟨t₃,b₃,k₃⟩ := s₃.and
  obtain ⟨s₄,h₄⟩ := b₃.allF (j:=1) (.inl rfl)
  obtain ⟨t₄,b₄,k₄⟩ := s₄.both
  refine ⟨c,h,t₀,t₂,t₃,t₄,b₄,?_⟩
  exact h₀.trans (congrArg (imp R _) (h₁.trans (congrArg (topAt R _) (h₂.trans
    (congrArg (allAt R 1 _) (k₂.trans (congrArg (imp R _) (h₃.trans (congrArg (topAt R _)
    (k₃.trans (congrArg (Con R _) (h₄.trans (congrArg (allAt R 1 _) k₄)))))))))))))
end R5NewClock.Proof.Low
