import R5TRHigherEnd
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRHigher
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres
noncomputable section
variable {M : Model} {G : Ground M}
open OmegaY.PTO.Gap.SetTree (Term)
namespace Join
variable {L H A U V E : Axis M} {P Q : Pools G} {i j s : M.R}

theorem coded (G : Ground M) (F K : M.F) : ∃ S : M.F,
    (∀ i x, G.edge S (left G i) x ↔ G.edge F i x) ∧
    (∀ i x, G.edge S (right G i) x ↔ G.edge K i x) := by
  obtain ⟨S,v⟩ := binary_family G (E:=fun t x => (∃ i, left G i = t ∧ G.edge F i x) ∨
      ∃ j, right G j = t ∧ G.edge K j x) (by
    intro _ _ _ _ t x
    exact (exR fun _ r _ i => (G.pair_def (Term.const _) i (r.real t)).and
      (G.edge_def (Term.const _) i (r.real x))).or (exR fun _ r _ i =>
      (G.pair_def (Term.const _) i (r.real t)).and (G.edge_def (Term.const _) i (r.real x))))
  refine ⟨S,fun i x => (v _ _).trans ⟨?_,fun e => .inl ⟨i,rfl,e⟩⟩,
    fun i x => (v _ _).trans ⟨?_,fun e => .inr ⟨i,rfl,e⟩⟩⟩
  · rintro (⟨j,a,b⟩|⟨j,a,_⟩)
    · rwa [←(G.pair_eq a).2]
    exact (apart _ _ a.symm).elim
  rintro (⟨j,a,_⟩|⟨j,a,b⟩)
  · exact (apart _ _ a).elim
  rwa [←(G.pair_eq a).2]

open Fusion

theorem chain {l r : M.R} (u : L.has l) (ul : ∀ i, L.has i → i = l ∨ L.lt i l)
    (v : H.has r) (vr : ∀ i, H.has i → r = i ∨ H.lt r i)
    (start : ∀ i, L.has i → (¬∃ k, L.has k ∧ L.lt k i) → P.row i = U)
    (bad : Bad G U) (mid : P.row l = Q.row r) (endAt : ∃ t, H.has t ∧ Q.row t = V)
    (a : Paid A) (d : Paid L) (e : Paid H)
    (p : Support A L P) (q : Support A H Q) (b : Pairs A L P) (c : Pairs A H Q) :
    Nonempty (R5TRClock.Route G U V) := by
  obtain ⟨X,x,x'⟩ := coded G P.carrier Q.carrier
  obtain ⟨Y,y,y'⟩ := coded G P.relation Q.relation
  let S : Pools G := ⟨X,Y⟩
  have lo (i) : S.row (left G i) = P.row i := axisEq (x i) (fun _ _ => y i _)
  have hi (i) : S.row (right G i) = Q.row i := axisEq (x' i) (fun _ _ => y' i _)
  have lp (i w) (g : pick A P i w) : pick A S (left G i) w := by unfold pick; rwa [lo]
  have hp (i w) (g : pick A Q i w) : pick A S (right G i) w := by unfold pick; rwa [hi]
  refine ⟨⟨sum G L H,A,S,⟨sumPaid G _ _ d e,a⟩,?_,?_,?_,?_⟩⟩
  · rintro _ (⟨i,o,rfl⟩|⟨i,o,rfl⟩)
    · rw [show G.pair _ i = left G i from rfl,lo]; exact p _ o
    rw [show G.pair _ i = right G i from rfl,hi]; exact q _ o
  · rintro _ (⟨i,o,rfl⟩|⟨i,o,rfl⟩) k x y ⟨_,z,g,t⟩
    · rw [show G.pair _ i = left G i from rfl,lo]
      rcases z with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
      · refine b i o k _ _ ⟨j,hj,unlow g,?_⟩
        intro m hm j' lt w pick'
        exact t _ (lhs H hm) (j'.imp (congrArg (left G)) (low H hj)) (low H hm lt) w (lp _ _ pick')
      exact (back g).elim
    rw [show G.pair _ i = right G i from rfl,hi]
    rcases z with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
    · rcases vr i o with rfl|lt
      · obtain ⟨w,a',_⟩ := propagate _ _ _ a d p b (fun j h m => by
          unfold Pools.bad; rwa [start j h m]) l u
        obtain ⟨rfl,rfl⟩ := t _ (lhs H u) ((ul j hj).imp (congrArg (left G)) (low H hj))
          (cross u o) w (lp _ _ a')
        rw [←mid]; exact ⟨a'.1.1 k,a'.1.2 k⟩
      exact c _ o k _ _ ⟨r,v,lt,fun m hm _ e' w pick' =>
        t _ (rhs L hm) (.inr (cross hj hm)) (high L hm o e') w (hp _ _ pick')⟩
    refine c _ o k _ _ ⟨j,hj,unhigh g,?_⟩
    intro m hm j' lt w pick'
    exact t _ (rhs L hm) (j'.imp (congrArg (right G)) (high L hj hm))
      (high L hm o lt) w (hp _ _ pick')
  · rintro _ (⟨i,o,rfl⟩|⟨i,o,rfl⟩) z
    · exact (lo i).trans (start i o (by rintro ⟨k,h,l⟩; exact z ⟨_,lhs H h,low H h l⟩))
    exact (z ⟨_,lhs H u,cross u o⟩).elim
  obtain ⟨t,ht,eq⟩ := endAt
  exact ⟨_,rhs L ht,(hi _).trans eq⟩
end Join
end
end R5TRHigher
