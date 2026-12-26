import R5TRPropagateGuard

/-! Replacement at an arbitrary internal index, with the old tie order. -/
set_option autoImplicit false
namespace R5TRPropagate
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local R5TRClock Words
open OmegaY.PTO.Gap.SetTree (Term)
open OneY.PairPTO.ACA (lessIndex)
noncomputable section
variable {M : Model} {G : Ground M} {A B : Axis M}

theorem insertStream (G : Ground M) (u v : M.R) (n : M.N) :
    ∃ w, same G w u n ∧ G.col w n = G.col v G.zero ∧
      ∀ i, ¬ M.pred lessIndex i n → ∃ j, G.col w i = G.col v j ∧
        G.col w (G.succ i) = G.col v (G.succ j) := by
  let remainder := fun (n : M.N) (w : M.R) => ∀ i, ¬ M.pred lessIndex i n →
    ∃ j, G.col w i = G.col v j ∧ G.col w (G.succ i) = G.col v (G.succ j)
  let p := fun n => ∃ w, same G w u n ∧ G.col w n = G.col v G.zero ∧ remainder n w
  have low : Simple (numCtx M) p := by
    refine exR ?_
    intro _ _ _ r w t
    have b := num (r.num (numId M))
    refine (sameLow G (real t) (Real.const _) b).and
      (((G.col_def (real t) b).eq (Real.const _)).and (allN ?_))
    intro _ _ _ k i h
    refine ((num h).lt (b.comp k)).neg.imp (exN ?_)
    intro _ _ _ s j g
    have m := real ((k.trans s).real t)
    have l := num (s.num h)
    exact ((G.col_def m l).eq (G.col_def (Real.const _) (num g))).and
      ((G.col_def m (l.next G)).eq (G.col_def (Real.const _) ((num g).next G)))
  refine G.induction low ⟨v,fun j t => (G.ar.zero _ t).elim,rfl,fun i _ => ⟨i,rfl,rfl⟩⟩ ?_ n
  rintro k ⟨w,_,e,h⟩
  let Q (i j : M.N) := (M.pred lessIndex i (G.succ k) ∧ M.lower j (G.col u i)) ∨
    ∃ a, G.succ a = i ∧ ¬ M.pred lessIndex a k ∧ M.lower j (G.col w a)
  obtain ⟨z,f⟩ := G.of_bits (P:=Q) (by
    intro X Γ i j b c
    refine (((num b).lt (Local.Num.const _)).and
      ((num c).mem (G.col_def (Real.const _) (num b)))).or (exN ?_)
    intro _ _ _ r a t
    exact (((num t).next G).eq (num (r.num b))).and
      (((num t).lt (Local.Num.const _)).neg.and
        ((num (r.num c)).mem (G.col_def (Real.const _) (num t)))))
  have later (a) (b : ¬M.pred lessIndex a k) : ¬M.pred lessIndex (G.succ a) (G.succ k) := by
    intro t
    rcases beforeNext G t with r|r
    · exact b (G.ar.linear.trans _ _ _ (G.ar.lt_succ _) r)
    exact b (r ▸ G.ar.lt_succ a)
  have after (a) (b : ¬M.pred lessIndex a k) : G.col z (G.succ a) = G.col w a := by
    refine M.real_ext fun j => (f _ _).trans ⟨?_,fun g => .inr ⟨a,rfl,b,g⟩⟩
    rintro (⟨l,_⟩|⟨c,g,_,v'⟩)
    · exact (later _ b l).elim
    obtain rfl := G.ar.succ_inj g
    exact v'
  refine ⟨z,?_,(after k (G.ar.linear.irrefl k)).trans e,?_⟩
  · intro i r
    refine M.real_ext fun j => (f _ _).trans ⟨?_,fun g => .inl ⟨r,g⟩⟩
    rintro (⟨_,t⟩|⟨a,rfl,b,_⟩)
    · exact t
    exact (later _ b r).elim
  intro i b
  rcases G.ar.pred i with rfl | ⟨a,rfl⟩
  · exact ((G.ar.succ k _).mp b |> G.ar.zero k).elim
  have l : ¬M.pred lessIndex a k := fun t => (G.ar.succ a k).mpr t ((G.ar.succ k _).mp b)
  obtain ⟨j,s,t⟩ := h _ l
  exact ⟨j,(after a l).trans s,(after _ (fun r => l
      (G.ar.linear.trans _ _ _ (G.ar.lt_succ _) r))).trans t⟩

theorem cheaper {x u : M.R} {n : M.N} (ch : Chosen G A B u) (hx : B.has x)
    (lt : B.lt x (G.col u n)) (price : A.lt x (G.col u n))
    (trans : ∀ a b c, B.has a → B.has b → B.has c → B.lt a b → B.lt b c → B.lt a c) :
    GoodAt G B x := by
  refine ⟨hx,?_⟩
  rintro ⟨v,s,rfl⟩
  obtain ⟨w,b,e,h⟩ := insertStream G u v n
  refine ch.2 w ⟨?_,?_⟩ n ⟨b,by rwa [e]⟩
  · intro i
    by_cases t : M.pred lessIndex i n
    · rw [b i t]; exact ch.1.1 _
    obtain ⟨j,f,_⟩ := h _ t
    rw [f]; exact s.1 _
  intro i
  by_cases t : M.pred lessIndex i n
  · rw [b i t]
    by_cases r : M.pred lessIndex (G.succ i) n
    · rw [b _ r]; exact ch.1.2 _
    obtain rfl := G.ar.linear.trichotomous _ _ r ((G.ar.succ i n).mpr t)
    rw [e]; exact trans _ _ _ hx (ch.1.1 _) (ch.1.1 _) lt (ch.1.2 i)
  obtain ⟨j,f,g⟩ := h _ t
  rw [f,g]; exact s.2 _
end
end R5TRPropagate
