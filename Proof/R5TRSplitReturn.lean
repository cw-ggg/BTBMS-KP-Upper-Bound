import R5TRSplitHeader
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRSplit
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {q tok x y p t v : M.R} {n : ℕ} {i a H b J j l r k s : M.N}

include f in
theorem rawZero (facts : Facts M) (h : Key D R p a H l r y)
    (e : raw R (part R H l r) i = R.zero) : G.col y i = stop G := by
  have d : D.letter R p a (part R H l r) i = stop G := by
    unfold Frozen.letter Ground.pack Ground.zero
    dsimp only
    rw [f.p.pack,f.p.zero,if_pos e]
  have c := h i
  rw [d] at c
  exact ((changeAt D f facts l).one _ (.inl ⟨_,rfl,rfl⟩)).unique c (.inl ⟨_,rfl,rfl⟩)

include f in
theorem rawOne (facts : Facts M) (h : Key D R p a H l r y)
    (e : raw R (part R H l r) i = R.S R.zero) : G.col y i = embed G (stop G) := by
  have d : D.letter R p a (part R H l r) i = embed G (stop G) := by
    have t : program pr_token R (G.pack (part R H l r) i) = G.one := by
      unfold Ground.pack Ground.one Ground.succ Ground.zero
      rw [f.p.pack,f.p.succ,f.p.zero]; exact e
    unfold Frozen.letter
    dsimp only
    rw [t,if_neg (G.ar.succ_ne _),if_pos rfl]
  have c := h i
  rw [d] at c
  exact ((changeAt D f facts l).one _ (.inr ⟨_,.inl ⟨_,rfl,rfl⟩,rfl⟩)).unique c
    (.inr ⟨_,_,rfl,rfl,.inl ⟨_,rfl,rfl⟩⟩)

include f in
theorem rawParent (facts : Facts M) (h : Key D R p a H l r y)
    (e : raw R (part R H l r) i = R.S (R.S k)) :
    (G.col y i = embed G (embed G (embed G (stop G))) ↔ k = owner R a) ∨ owner R a < k := by
  have t : program pr_token R (G.pack (part R H l r) i) = G.succ (G.succ k) := by
    unfold Ground.pack Ground.succ
    rw [f.p.pack,f.p.succ]; exact e
  have diff (n) : program Frozen.pr_diff R (G.pack (G.succ (G.succ n)) (G.succ G.one)) = n := by
    unfold Ground.pack Ground.one Ground.succ Ground.zero
    rw [f.p.pack,f.p.succ,f.p.zero]
    exact transfer facts R (P:=fun B z => program Frozen.pr_diff B
      (B.pair (B.S (B.S z)) (B.S (B.S B.zero))) = z) (by track_pr)
      (by intro a; action_std; omega) n
  have c := h i
  have mem := D.letterMem R p a (part R H l r) i
  have ne : G.succ (G.succ k) ≠ G.one := fun h => G.ar.succ_ne _ (G.ar.succ_inj h)
  unfold Frozen.letter at c mem
  dsimp only at c mem
  rw [t,if_neg (G.ar.succ_ne _),if_neg ne,diff] at c mem
  have eq : G.succ (program pr_number R a) = owner R a := congrFun f.p.succ _
  rw [eq] at c mem
  rcases lt_trichotomy k (owner R a) with lt|same|lt
  · have le : M.pred lessIndex k (owner R a) := by rw [R.less]; exact lt
    rw [if_pos le] at c mem
    have v := ((changeAt D f facts l).one _ mem).unique c
      (.inr ⟨_,_,rfl,rfl,.inr ⟨_,_,rfl,rfl,.inl ⟨_,rfl,rfl⟩⟩⟩)
    exact .inl ⟨fun h => (apart G _ _ (G.pair_eq (G.pair_eq (v.symm.trans h)).2).2).elim,
      fun a => (lt.ne a).elim⟩
  · subst k
    have z (n) : program Frozen.pr_diff R (G.pack n n) = G.zero := by
      unfold Ground.pack Ground.zero
      rw [f.p.pack,f.p.zero]
      exact transfer facts R (P:=fun B z => program Frozen.pr_diff B (B.pair z z) = B.zero)
        (by track_pr) (by intro a; action_std; omega) n
    rw [if_neg (G.ar.linear.irrefl _),z] at c mem
    refine .inl ⟨fun _ => rfl,fun _ => ((changeAt D f facts l).one _ mem).unique c ?_⟩
    exact .inr ⟨_,_,rfl,rfl,.inr ⟨_,_,rfl,rfl,.inr ⟨_,_,rfl,rfl,_,rfl,
      by rw [shiftBy,if_neg (G.ar.zero _)]; rfl⟩⟩⟩
  exact .inr lt

def Current (G : Ground M) (c : M.R) := ∃ y, price G y = c ∧
    (G.col y (G.succ G.one) = embed G (stop G) ∨
      G.col y (G.succ (G.succ G.one)) = embed G (embed G (embed G (stop G))))

include f in
theorem isCurrent (y : M.R) : Current G (price G y) ↔
    G.col y (two R) = embed G (stop G) ∨
      G.col y (three R) = embed G (embed G (embed G (stop G))) := by
  have twoEq : G.succ G.one = two R := by
    unfold Ground.one Ground.succ Ground.zero two
    rw [f.p.succ,f.p.zero]
  have threeEq : G.succ (G.succ G.one) = three R := by
    rw [twoEq,three]; exact congrFun f.p.succ _
  unfold Current
  rw [threeEq,twoEq]
  refine ⟨?_,fun e => ⟨_,rfl,e⟩⟩
  rintro ⟨z,h,e⟩
  unfold price at h
  simp only [initial] at h
  have p := (G.pair_eq (G.pair_eq h).2).2
  have u := (G.pair_eq p).1
  have v := (G.pair_eq (G.pair_eq p).2).1
  change G.col z (G.succ G.one) = _ at u
  change G.col z (G.succ (G.succ G.one)) = _ at v
  rw [←twoEq,←threeEq] at e ⊢
  exact e.imp (fun a => u.symm.trans a) (fun b => v.symm.trans b)

include f in
theorem currentLink (facts : Facts M) (src : f.At s a j k H) (h : i < count R a H)
    (key : Key D R p a H (root R a H i) (root R a H (R.S i)) y)
    (new : Current G (price G y)) : Link R (f.p.stateAt s) (addrAt R a j H i) a := by
  obtain ⟨_,col,d,_,res,le⟩ := rootAt facts src h
  let c := body R a H i
  have e := (laws R facts _ _ _ (R.S i)).1 h
  have l := e.2.2 (by rw [R.s]; exact R.M.lt_next _)
  have t := frontAt R facts _ _ _ _ l (not_lt.mpr (bounds facts h).2) e.2.1
  apply (step_iff f facts _ _ _).mp
  refine ⟨c,R.right (answer R c),col,?_,res⟩
  by_cases empty : top R c = R.zero
  · have raw' := t.2 empty
    have a₂ := rawZero f facts key raw'.1
    have a₃ := ((isCurrent f y).mp new).resolve_left (fun p => apart G _ _ (a₂.symm.trans p))
    have ne : program pr_cut R c ≠ R.zero := fun eq =>
      apart G _ _ ((rawZero f facts key (raw'.2.1 eq)).symm.trans a₃)
    have equal := ((rawParent f facts key (raw'.2.2 ne)).resolve_right le).mp a₃
    have first := d.2.2.2.resolve_left (fun w => ne w.1)
    change R.left (answer R c) = R.S (program pr_number R a) at equal
    rw [first,←equal,R.pair_unpair]
  obtain ⟨_,z⟩ := d.2.1 empty
  have g := d.2.2.2.resolve_left (fun w => empty w.2.2)
  change answer R c = _ at z
  change program pr_first R (program pr_cut R c) = R.S (answer R c) at g
  rw [g,z,R.right_pair]

include f in
theorem currentIff (facts : Facts M) (src : f.At s a j k H) (h : i < count R a H)
    (key : Key D R p a H (root R a H i) (root R a H (R.S i)) y) :
    Current G (price G y) ↔ Link R (f.p.stateAt s) (addrAt R a j H i) a := by
  refine ⟨currentLink f facts src h key,fun link => (isCurrent f y).mpr ?_⟩
  obtain ⟨_,col,d,_,_,le⟩ := rootAt facts src h
  let c := body R a H i
  have e := (laws R facts _ _ _ (R.S i)).1 h
  have l := e.2.2 (by rw [R.s]; exact R.M.lt_next _)
  have t := frontAt R facts _ _ _ _ l (not_lt.mpr (bounds facts h).2) e.2.1
  by_cases empty : top R c = R.zero
  · obtain ⟨r,B,o,g,_⟩ := (step_iff f facts _ _ _).mpr link
    have eq := R.succ_injective (Eq.trans o.symm col)
    subst r
    have ne : program pr_cut R c ≠ R.zero := by
      intro w
      have nil : program pr_first R R.zero = R.zero :=
        transfer facts R (P:=fun A _ => program pr_first A A.zero = A.zero)
          (by track_pr) (by intro _; action_std; rfl) R.zero
      change program pr_cut R (body R a H i) = _ at w
      rw [w,nil,R.z,R.s] at g
      exact (R.M.zero _).not_gt ((R.M.lt_next _).trans_eq g.symm)
    have r := d.2.2.2.resolve_left (fun w => ne w.1)
    have u := congrArg R.left (R.succ_injective (r.symm.trans g))
    rw [R.left_pair] at u
    exact .inr (((rawParent f facts key ((t.2 empty).2.2 ne)).resolve_right le).mpr u)
  exact .inl (rawOne f facts key (t.1 empty))

variable {f}

theorem signed (facts : Facts M) (w : HasW G) (u : G.edge (tokens W F) q tok)
    (cmp : M.F) (h : Current G x) (used : (children f D W F q tok w).Used x t) :
    ((bottom W F f cmp).row q).has t ∧ ∃ p, G.edge (issued W F f) (G.pair (G.pair q tok) p) t :=
  fresh facts w u cmp x (fun _ _ _ _ _ _ _ _ _ _ src l key e =>
    (currentIff f facts src l key).mp (e.symm ▸ h)) used

end
end R5TRSplit
