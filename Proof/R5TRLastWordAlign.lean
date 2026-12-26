import R5TRLastWordErase
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRLastWord
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback R5TRSplit
open Primrec (fst snd const)
noncomputable section
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window Table limit)
open R5TRBooks
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R) (D : Frozen G)
variable {D} {u v p : M.R} {a H i k B j : M.N} (facts : Facts M)
variable {f} {W : Window G} {F : M.F} {x b y d : M.R}
local notation "A" => frozen W f facts
local notation "K" => Table.key (G:=G)
open R5TRPropagate (entry event last)
local notation "T₀" => L f W facts
local notation "C₀" => C f W facts

def Agreement (W : Window G) (f : Frame path R) (facts : Facts M) (x y : M.R) (i j : M.N) :=
  G.edge (C f W facts) (K x i) (K y j) ↔ G.edge (L f W facts) (K x i) (K y j)

theorem both (r : Diff W f T₀ (x,i) (y,j)) (s : G.edge T₀ (K x i) (K y j)) :
    Agreement W f facts x y i j ∧ Agreement W f facts y x j i := by
  have l := (lexStep facts).mpr (.inl r)
  have t := terminal (W:=W) (f:=f) facts
  unfold Agreement C
  rw [compareAt,compareAt]
  refine ⟨iff_of_true l s,iff_of_false (fun h => lexIrr facts t (lexTrans facts t l h)) ?_⟩
  intro v
  obtain ⟨_,_,a,b,p⟩ := (edge facts _ _).mp s
  exact irr a (trans a b a p ((onReads facts b a).mp v))

theorem failure (c : Chart G (axis W) (Update f) F) (h : M.upper x (domain W F f))
    (g : M.upper y (domain W F f)) (a : head W f (x,i) b) (t : head W f (y,j) d)
    (bad : ¬Agreement W f facts x y i j) :
    bare f (x,i) ∧ ¬Agreement W f facts x y (R.S i) (R.S j) := by
  rcases (namesPaid W).order.tri _ _ a.2 t.2 with l|rfl|l
  · exact (bad (both facts ⟨_,_,a,t,.inl l⟩ (headWins facts c h g a t l)).1).elim
  case inr.inr => exact (bad (both facts ⟨_,_,t,a,.inl l⟩ (headWins facts c g h t a l)).2).elim
  by_cases p : bare f (x,i)
  · by_cases q : bare f (y,j)
    · refine ⟨p,fun next => bad ?_⟩
      unfold Agreement C at next ⊢
      rw [compareAt] at next
      rw [compareAt,erase facts a t p,cancel facts c h g ⟨⟨_,a,t⟩,p,q⟩]
      simpa only [q,not_true_eq_false,false_or,true_and] using next
    exact (bad (both facts ⟨_,_,a,t,.inr ⟨rfl,.inl ⟨p,q⟩⟩⟩ (bareWins facts c h g a t p q)).1).elim
  by_cases q : bare f (y,j)
  · exact (bad (both facts ⟨_,_,t,a,.inr ⟨rfl,.inl ⟨q,p⟩⟩⟩ (bareWins facts c g h t a q p)).2).elim
  apply False.elim (bad _)
  unfold Agreement C
  rw [compareAt,lexStep facts]
  refine ⟨?_,fun e => .inl ⟨_,_,a,t,.inr ⟨rfl,.inr ⟨p,q,e⟩⟩⟩⟩
  rintro (⟨_,_,u,v,e⟩|⟨z,_⟩)
  · obtain rfl := R5TRBooks.unique facts a u
    obtain rfl := R5TRBooks.unique facts t v
    rcases e with l|⟨_,⟨z,_⟩|⟨_,_,l⟩⟩
    · exact ((namesPaid W).order.irrefl _ a.2 l).elim
    · exact (p z).elim
    exact l
  exact (p z.2.1).elim

include facts in
theorem beyond (R : RawModel M.pred) (c i : M.N) :
    entry R c (add R i (program pr_count R c)) = R.zero := by
  have t := transfer facts R (P:=fun Z z =>
      entry Z (Z.left z) (add Z (Z.right z) (program pr_count Z (Z.left z))) = Z.zero)
    (by unfold entry; track_pr) (by
      intro z
      unfold entry add
      action_std
      rw [List.getElem?_eq_none (by omega)]) (R.pair c i)
  simp only [R.left_pair,R.right_pair] at t
  exact t

/-- Internal induction propagates any alleged disagreement to a physically
empty slot. The induction predicate only mentions the two coded relations. -/
theorem agreement (c : Chart G (axis W) (Update f) F) (h : M.upper x (domain W F f))
    (g : M.upper y (domain W F f)) (a : head W f (x,i) b) (t : head W f (y,j) d) :
    Agreement W f facts x y i j := by
  by_contra bad
  have low : Simple (numCtx M) (fun n => ¬Agreement W f facts x y (add R i n) (add R j n)) := by
    have z := num (numId M)
    have l := (Real.const x).pair G ((addLow f (Local.Num.const i) z).numeral G)
    have r := (Real.const y).pair G ((addLow f (Local.Num.const j) z).numeral G)
    have a₁ := l.edge G r (Term.const C₀)
    have a₂ := l.edge G r (Term.const T₀)
    exact Simple.neg (((a₁.imp a₂).and (a₂.imp a₁)).congr fun _ => iff_def.symm)
  have go (n : M.N) (e : ¬Agreement W f facts x y (add R i n) (add R j n)) :
      bare f (x,add R i n) ∧ ¬Agreement W f facts x y (R.S (add R i n)) (R.S (add R j n)) := by
    rcases R5TRTrack.view R n with rfl|⟨k,rfl⟩
    · simp only [(sumLaw facts R _ R.zero).1] at e ⊢
      exact failure facts c h g a t e
    simp only [addSucc facts] at e ⊢
    obtain ⟨_,l⟩ := nextHead facts c h (add R i k)
    obtain ⟨_,r⟩ := nextHead facts c g (add R j k)
    exact failure facts c h g l r e
  have all := G.induction low (by
    rw [Ground.zero,f.p.zero,(sumLaw facts R _ R.zero).1,(sumLaw facts R _ R.zero).1]; exact bad)
    (by intro n e; rw [Ground.succ,f.p.succ,addSucc facts,addSucc facts]; exact (go n e).2)
  obtain ⟨k,z⟩ := (go _ (all (program pr_count R (col f x)))).1
  change entry _ _ _ = _ at z
  rw [beyond facts,R.z,R.s] at z
  exact (R.M.zero _).not_gt ((R.M.lt_next _).trans_eq z.symm)
end
end R5TRLastWord
