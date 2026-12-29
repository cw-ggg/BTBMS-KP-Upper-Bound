import R5NewSmallLookup

/-! 不依赖截断的原子。族标签的原值直接来自参数，运行律保留内部程序号。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Low.Small
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5TranslateVerified (Eqn Rel Con)
open R5NewAtoms
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {X : Type} {τ : Input D X} {f g i z : X → Obj D}

def rawRun (p x y : Obj D) := someNumber fun k => advance A 5 k p ∧ fuel A k x y

def test (p k x l y : Obj D) :=
  (p = label R D 0 ∧ k = l ∧ x = y ∧ k = label R D 0) ∨
  (p = label R D 1 ∧ k = l ∧ x = y ∧ k = label R D 1) ∨
  (p = label R D 2 ∧ k = l ∧ x = y ∧ k = label R D 2) ∨
  (p = label R D 3 ∧ k = label R D 0 ∧ l = label R D 1 ∧ mem x y) ∨
  (p = label R D 4 ∧ k = label R D 1 ∧ l = label R D 2 ∧ mem x y) ∨
  (k = label R D 0 ∧ l = label R D 0 ∧ rawRun A p x y)

omit [LinearOrder M.N] [Zero M.N] in
theorem run_plain : LocalRow W (rawRun A) := by
  intro X τ p x y a b c
  refine some_plain A ?_
  intro Y υ π m k h
  exact (advance_plain A 5 h (m.pull a)).and (fuel_plain A h (m.pull b) (m.pull c))

theorem test_plain {p k x l y : X → Obj D} (a : Mark W τ p) (b : Mark W τ k)
    (c : Mark W τ x) (d : Mark W τ l) (e : Mark W τ y) :
    Plain W τ (fun z => test R A (p z) (k z) (x z) (l z) (y z)) := by
  have lb (i) := Mark.const (τ:=τ) (label_has R A i)
  have h (i) := (Plain.eq a (lb i)).and ((Plain.eq b d).and ((Plain.eq c e).and (Plain.eq b (lb i))))
  have t (i j r) := (Plain.eq a (lb i)).and ((Plain.eq b (lb j)).and ((Plain.eq d (lb r)).and (Plain.mem c e)))
  exact (h 0).or ((h 1).or ((h 2).or ((t 3 0 1).or ((t 4 1 2).or
    ((Plain.eq b (lb 0)).and ((Plain.eq d (lb 0)).and (run_plain A a c e)))))))

variable {k x l y t p : Obj D}

omit [LinearOrder M.N] [Zero M.N] in
theorem pair_eq {a b c d : Obj D} : pair a b = pair c d ↔ a = c ∧ b = d :=
  ⟨pair_injective,by rintro ⟨rfl,rfl⟩;rfl⟩

def ValidTag (t k x : Obj D) :=
  (k = label R D 0 → Here x) ∧ (k = label R D 1 → mem x A.set) ∧
    (k = label R D 2 → mem x (families A t))

theorem valid (m : mem (pair k x) (base R A t)) : ValidTag R A t k x := by
  simp only [base,mem_cat,mem_block,tagged,pair_eq] at m
  rcases m with ⟨_,h,rfl,rfl⟩|⟨_,h,rfl,rfl⟩|⟨_,h,rfl,rfl⟩ <;>
    simp [ValidTag,label,numeral_eq R,Here,h]

theorem run_iff (m : ValidTag R A t k x) (n : ValidTag R A t l y) :
    running R A p (pair k x) (pair l y) ↔ k = label R D 0 ∧ l = label R D 0 ∧ rawRun A p x y := by
  simp only [running,rawRun,someNumber,tagged,pair_eq]
  constructor
  · rintro ⟨a,b,i,⟨v,rfl⟩,j,⟨w,rfl⟩,h⟩
    exact ⟨v,w,a,b,h⟩
  rintro ⟨v,w,a,b,h⟩
  obtain ⟨i,rfl⟩ := (numbers _).mp (m.1 v)
  obtain ⟨j,rfl⟩ := (numbers _).mp (n.1 w)
  exact ⟨a,b,i,⟨v,rfl⟩,j,⟨w,rfl⟩,h⟩

theorem test_iff (a : mem (pair k x) (base R A t)) (b : mem (pair l y) (base R A t)) :
    test R A p k x l y ↔ V R A t p (pair k x) (pair l y) := by
  obtain m := valid R A a
  obtain n := valid R A b
  rw [V,run_iff R A m n]
  simp only [test,mem_block,belongs,tagged,pair_eq]
  refine or_congr (and_congr_right fun _ => ?_) (or_congr (and_congr_right fun _ => ?_)
    (or_congr (and_congr_right fun _ => ?_) (or_congr (and_congr_right fun _ => ?_)
      (or_congr (and_congr_right fun _ => ?_) Iff.rfl))))
  · exact ⟨fun ⟨i,j,h⟩ => ⟨⟨i,j⟩,_,m.1 h,h,rfl⟩,fun ⟨⟨i,j⟩,_,_,h,_⟩ => ⟨i,j,h⟩⟩
  · exact ⟨fun ⟨i,j,h⟩ => ⟨⟨i,j⟩,_,m.2.1 h,h,rfl⟩,fun ⟨⟨i,j⟩,_,_,h,_⟩ => ⟨i,j,h⟩⟩
  · exact ⟨fun ⟨i,j,h⟩ => ⟨⟨i,j⟩,_,m.2.2 h,h,rfl⟩,fun ⟨⟨i,j⟩,_,_,h,_⟩ => ⟨i,j,h⟩⟩
  · refine ⟨fun ⟨i,j,h⟩ => ⟨_,m.1 i,⟨i,rfl⟩,_,n.2.1 j,⟨j,rfl⟩,h⟩,?_⟩
    rintro ⟨_,_,⟨i,rfl⟩,_,_,⟨j,rfl⟩,h⟩
    exact ⟨i,j,h⟩
  refine ⟨fun ⟨i,j,h⟩ => ⟨_,m.2.1 i,⟨i,rfl⟩,_,n.2.2 j,⟨j,rfl⟩,h⟩,?_⟩
  rintro ⟨_,_,⟨i,rfl⟩,_,_,⟨j,rfl⟩,h⟩
  exact ⟨i,j,h⟩

def atom (p : Args D) (q z : Obj D) := unpack A q fun s r => unpack A r fun i j =>
  (s = label R D 0 ∧ fetch R p z i (fun k x => fetch R p z j (fun l y => k=l ∧ x=y))) ∨
  (s = label R D 1 ∧ unpack A j (fun a b => fetch R p z a (fun k x => fetch R p z b (test R A i k x))))

theorem atom_plain : Atomic W (argsInput D) (atom R A) := by
  intro X τ π m q z a b
  refine unpack_plain A a ?_
  intro Y υ σ n s r c d
  refine unpack_plain A d ?_
  intro Z κ ρ o i j e f
  have g (k) := Plain.eq (o.pull c) (Mark.const (label_has R A k))
  let l := n.trans o
  refine ((g 0).and (fetch_plain R A (m.trans l) (l.pull b) e ?_)).or
    ((g 1).and (unpack_plain A f ?_))
  · intro L ξ θ u k x h t
    refine fetch_plain R A (m.trans (l.trans u)) ((l.trans u).pull b) (u.pull f) ?_
    intro U η δ v _ _ w r
    exact (Plain.eq (v.pull h) w).and (Plain.eq (v.pull t) r)
  intro L ξ θ u _ _ h r
  refine fetch_plain R A (m.trans (l.trans u)) ((l.trans u).pull b) h ?_
  intro U η δ v k x w t
  let a := l.trans (u.trans v)
  refine fetch_plain R A (m.trans a) (a.pull b) (v.pull r) ?_
  intro _ _ _ y _ _ d j
  exact test_plain R A (((u.trans v).trans y).pull e) (y.pull w) (y.pull t) d j

theorem atom_eqn (r : Args D) (i j : M.N) (z : Obj D) :
    atom R A r (natObj D (Eqn R i j)) z ↔
      fetch R r z (natObj D i) (fun k x => fetch R r z (natObj D j) (fun l y => k=l ∧ x=y)) := by
  simp [atom,Eqn,unpack_pair R A,label_eq R]

theorem atom_relation (r : Args D) (s i j : M.N) (z : Obj D) :
    atom R A r (natObj D (Rel R s i j)) z ↔
      fetch R r z (natObj D i) (fun k x => fetch R r z (natObj D j) (test R A (natObj D s) k x)) := by
  simp [atom,R5TranslateVerified.Rel,unpack_pair R A,label_eq R]

end R5NewClock.Proof.Low.Small
