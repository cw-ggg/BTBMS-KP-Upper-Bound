import R5TRBooksEnds
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRBooks
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode R5TRFibres
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (facts : Facts M) {X : Type} {Γ : Ctx M X}
variable {W F f} {C H : M.F} {P : Axis M} {s x q tok b : M.R}

/-- The comparison with every inherited name follows from the one old
write in Late, irrespective of which instant is being queried. -/
theorem earlierName (c : Chart G (axis W) (Update f) F) {β α : M.R}
    (u : (axis W).has β) (z : G.edge F β (G.col x G.zero))
    (l : (axis W).lt β (stamp G α)) {i : M.N} (r : Tag f x i b) :
    (names W).lt b (stamp G α) := by
  rcases r with ⟨_,rfl⟩|⟨_,_,_,_,_,_,_,j,e,_,h,_,rfl⟩
  · exact .inl ⟨rfl,.inl (stamped W _)⟩
  rw [e] at z
  obtain ⟨v,d,_⟩ := sorted c β u _ _ _ _ z j h
  exact .inr ⟨v,stamped W _,d.elim (fun t => t.symm ▸ l)
    (fun a => (axisPaid W).order.trans _ _ _ v u (stamped W _) a l)⟩

def Family (W : Window G) (H : M.F) (s q : M.R) := ∀ i, ∃ x,
    G.col x G.zero = Register.mom G q i ∧ InUnion W H s x

theorem keepNow (w : HasW G) (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H) (t : G.edge (tokens W F) q tok)
    (hs : (old G).has s) (sel : Family W H s q) : Keep W F H s (stamp G (G.pair q tok)) := by
  have a := R5TRPropagate.paid G w
  let b := stamp G (G.pair q tok)
  have p : Unary (M:=M) (fun r => (r = s ∨ (old G).lt r s) → Keep W F H r b) :=
    fun r => ((Simple.eqR r (Term.const _)).or (a.low.lt r (Term.const _))).imp
      (keepLow W F w (Term.const _) (real r) (Real.const _))
  refine a.wf.simple G.low (p (realId M)) ?_ s hs (.inl rfl)
  intro r hr ih l
  refine ⟨⟨q,tok,rfl,t,?_⟩,?_⟩
  · intro i
    obtain ⟨x,e,d⟩ := sel i
    have g : InUnion W H r x := by
      rcases l with rfl|l
      · exact d
      exact (selectedBefore h hs ((selectedAt W H _ _).mpr d)).2 _ hr l
    obtain ⟨y,v,k⟩ := g
    obtain ⟨_,_,j,n,rfl⟩ := (read h hr v x).mp k
    obtain ⟨β,⟨u,z⟩,old'⟩ := ((tokenAt W F _ _).mp t).1 i
    rw [←show _ = Rows.mother G (G.col q i) from e] at z
    exact ⟨y,_,v,earlierName c u z old' (j.1.1 n).2,e,k⟩
  intro u hu lt
  apply (flag h hu (.inr (stamped W _))).mpr
  apply ih _ hu lt
  exact .inr (l.elim (fun e => e ▸ lt) (fun v => a.order.trans _ _ _ hu hr hs lt v))

/-- Only noninitial bad finite fibres require a check of the mothers. -/
def Needed (W : Window G) (F : M.F) (f : Frame path R) (C H : M.F) (q tok : M.R) :=
  ∀ k r, let s := event G k r
         let b := stamp G (G.pair q tok)
         Bad G (Row W F f C H s b) → ¬ FirstPool W F f C H s b → Family W H s q

include facts in
theorem admitted (w : HasW G) (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H) (t : G.edge (tokens W F) q tok)
    (r : Presentation (T f (frozen W f facts) (axisPaid W) F 0) q)
    (n : Needed W F f C H q tok) (hs : (old G).has s)
    (bad : Bad G (Row W F f C H s (stamp G (G.pair q tok)))) :
    Admits W F f C H s (stamp G (G.pair q tok)) := by
  rcases R5TRPropagate.view G hs with rfl|⟨k,v,rfl⟩
  · obtain ⟨u,j⟩ := bad
    have z := j.1 G.zero
    exact (noSameGrade (frozen W f facts) facts c r.1 tok _ C
      ((lastTag (α:=G.pair q tok) facts c z.1.1 C).mp z.2)).elim
  exact or_iff_not_imp_right.mpr fun l => keepNow w c h t hs (n k v bad l)

end
end R5TRBooks
