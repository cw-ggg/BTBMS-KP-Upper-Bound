import R5TRClosedListRows
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedList
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock
open R5TRSplit (startAt total part)
open R5TRLastWord (trunk)
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
open TBMS.Native (Expr ExprLt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R)
open R5TRClosed (shape key pr_norm pool compareAt record firstPool)
open R5TRSplit (count owner leftEnd rightEnd piece readCol parentAt)
open R5TRTerminal (Body Children selected)
open R5TRAssembly (Start)
variable {f} {q : M.R} {D : M.N → M.N → M.N → M.R} {L : Axis M}
  (K : Keys f q L D) {s t a b i j : M.N} {u v : M.R}

include K in
theorem weak (d : L.Defined) (l : Linear M L.has L.lt) (y : Live f q s a j) (lt : i < j) :
    ¬ L.lt (D s a i) (D s a j) := by
  let n := len R (f.p.stateAt s) a
  have low : Simple (numCtx M) (fun k => i < k → k < n → ¬ L.lt (D s a i) (D s a k)) := by
    have z := num (numId M)
    simp only [←R.less]
    exact ((Local.Num.const _).lt z).imp ((z.lt (Local.Num.const _)).imp
      ((Real.const _).binary (K.low (Local.Num.const _) (Local.Num.const _) z) d.lt).neg)
  refine G.induction low (fun h => (G.ar.zero _ (by rw [R.less]; exact h)).elim) ?_ j lt y.2
  intro k ih g h p
  have z : k < G.succ k := by rw [Ground.succ,f.p.succ,R.s]; exact R.M.lt_next _
  have r : Live f q s a (G.succ k) := ⟨y.1,h⟩
  have w : ¬ L.lt (D s a k) (D s a (G.succ k)) := by
    rw [Ground.succ,f.p.succ] at r ⊢; exact K.weak r
  rcases Words.beforeNext G (show M.pred lessIndex i (G.succ k) by rw [R.less]; exact g) with b|rfl
  · rw [R.less] at b
    have m := K.mem (i:=k) ⟨y.1,z.trans h⟩
    rcases l.tri _ _ m (K.mem r) with e|e|e
    · exact w e
    · exact ih b (z.trans h) (by rw [e]; exact p)
    exact ih b (z.trans h) (l.trans _ _ _ (K.mem (i:=i) ⟨y.1,g.trans h⟩) (K.mem r) m p e)
  exact w p

include K in
theorem padded (d : L.Defined) (l : Linear M L.has L.lt) (h : Used f q s a)
    (r : Row f D s a u) : (words G L).has u := by
  refine ⟨?_,?_,len R (f.p.stateAt s) a,by rw [r,field,if_neg (lt_irrefl _)]⟩
  · intro i
    rw [r,field]; split
    · rename_i t; exact .inr ⟨_,K.mem ⟨h,t⟩,rfl⟩
    exact .inl ⟨_,rfl,rfl⟩
  intro i j g p
  rw [R.less] at g
  rw [r,r,field,field] at p
  by_cases y : j < len R (f.p.stateAt s) a
  · rw [if_pos (g.trans y),if_pos y] at p
    rcases p with ⟨⟨_,_,e⟩,_⟩|⟨_,_,c⟩
    · exact R5TRSplit.apart G _ _ e
    exact weak K d l ⟨h,y⟩ g ((tagLt G L _ _ _).mp c)
  rw [if_neg y] at p
  rcases p with ⟨_,⟨_,_,e⟩|⟨_,_,a,_⟩⟩|⟨_,⟨_,_,e⟩,_⟩
  · exact R5TRSplit.apart G _ _ e.symm
  · exact a.1 rfl
  exact R5TRSplit.apart G _ _ e.symm

include K in
theorem strict (facts : Facts M) (h : Used f q s a) (k : Used f q t b)
    (p : (pool f).lt (record G s a) (record G t b)) (r : Row f D s a u) (w : Row f D t b v) :
    (words G L).lt u v := by
  obtain ⟨i,pre,y,same,last⟩ := firstDiff facts h.1 k.1 p
  refine ⟨i,?_,?_⟩
  · intro j g
    rw [R.less] at g
    obtain ⟨x,z,e,a⟩ := pre j g
    rw [r,w,field,field,if_pos x,if_pos z,(K.aligned ⟨h,x⟩ ⟨k,z⟩ e).1 a]
  rw [r,w,field,field,if_pos y]
  rcases last with z|⟨x,b⟩
  · rw [if_neg (lt_irrefl _ ∘ fun g => z ▸ g)]
    exact .inl ⟨⟨_,rfl,rfl⟩,.inl ⟨_,K.mem ⟨k,y⟩,rfl⟩⟩
  rw [if_pos x]
  exact .inr ⟨⟨_,K.mem ⟨h,x⟩,rfl⟩,⟨_,K.mem ⟨k,y⟩,rfl⟩,_,_,(K.aligned ⟨h,x⟩ ⟨k,y⟩ same).2 b,rfl,rfl⟩
end
end R5TRClosedList
