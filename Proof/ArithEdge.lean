import Rank

/-! Positive computations for a fixed program and arbitrary internal numbers.
The only induction on internal numbers uses an explicit old-head formula. -/
namespace R3Logic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Reduct Formula Function
open Nat.Partrec (Code)
open BareNumbers (Naturals Arithmetic)
open BarePair (Pairing)
open BareRun

structure Data (X : Type) where
  z : X
  s : X → X
  add : X → X → X
  mul : X → X → X
  lt : X → X → Prop
  pair : X → X → X
  law : ∀ x y, (lt x y → add (mul y y) x = pair x y) ∧
    (¬lt x y → add (add (mul x x) x) y = pair x y)

namespace Data
variable {X : Type} (A : Data X)

/-- Arithmetic graph of b mod (1+(k+1)h). -/
def cell (b h k v : X) : Prop := ∃ m t l q d : X,
  m = A.s k ∧ A.mul m h = t ∧ l = A.s t ∧ A.lt v l ∧ A.mul q l = d ∧ A.add d v = b

/-- Expands to a finite arithmetic formula for each fixed code. -/
def exec : Code → X → X → Prop
  | .zero, _, y => y = A.z
  | .succ, x, y => y = A.s x
  | .left, x, y => ∃ u, x = A.pair y u
  | .right, x, y => ∃ u, x = A.pair u y
  | .pair c d, x, y => ∃ u v, exec c x u ∧ exec d x v ∧ y = A.pair u v
  | .comp c d, x, y => ∃ u, exec d x u ∧ exec c u y
  | .prec c d, x, y => ∃ a i b h, x = A.pair a i ∧
      (∃ u, A.cell b h A.z u ∧ exec c a u) ∧
      (∀ k, A.lt k i → ∀ u, A.cell b h k u →
        ∃ v, A.cell b h (A.s k) v ∧ exec d (A.pair a (A.pair k u)) v) ∧
      (∀ v, A.cell b h i v → v = y)
  | .rfind' c, x, y => ∃ a m, x = A.pair a m ∧ ¬A.lt y m ∧
      exec c (A.pair a y) A.z ∧
      ∀ k, ¬A.lt k m → A.lt k y → ∃ v, exec c (A.pair a k) v ∧ v ≠ A.z

def test (e : ℕ) (i j : X) := A.exec (Denumerable.ofNat Code e) (A.pair i j) (A.s A.z)
def edge (Q : Declared.Order) (i j : X) :=
  Descent.inside A.test Q.dom i ∧ Descent.inside A.test Q.dom j ∧ A.test Q.rel i j
end Data

variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {N : Naturals H} {B : Arithmetic H N} (P : Pairing H N B)
local notation "ι" => OldInduction.old H
local notation "ℕᴹ" => Reduct.Num V

def arith : Data ℕᴹ := ⟨N.zero,N.S,B.plus,B.times,fun i j => Mem V i.val j.val,P.pair,P.law⟩

/-- Slots 0,1,2,3,4,5,6 are k, ω, a, i, v, h, b. -/
def cellF (B : Arithmetic H N) : Formula :=
  bounded 7 1 (bounded 8 1 (bounded 9 1 (bounded 10 1 (bounded 11 1
    (.and (Check.succOf 0 7) (.and (B.mulDef.form 1 7 5 8) (.and (Check.succOf 8 9)
      (.and (bel 4 9) (.and (B.mulDef.form 1 10 9 11) (B.addDef.form 1 11 4 6))))))))))

theorem cell_small (B : Arithmetic H N) : Matrix false (cellF B) :=
  .bd _ _ (by decide) (.bd _ _ (by decide) (.bd _ _ (by decide) (.bd _ _ (by decide)
    (.bd _ _ (by decide) (.both (Pure.succ_matrix _ _) (.both (B.mulDef.small _ _ _ _)
      (.both (Pure.succ_matrix _ _) (.both (.mem _ _) (.both (B.mulDef.small _ _ _ _)
        (B.addDef.small _ _ _ _))))))))))

set_option maxHeartbeats 500000 in
theorem cell_read (σ : ℕ → Old V) (b h k v : ℕᴹ) (hw : (σ 1).val = H.omega)
    (hb : σ 6 = ι b) (hh : σ 5 = ι h) (hk : σ 0 = ι k) (hv : σ 4 = ι v) :
    (cellF B).Real (part V) (fun _ => True) σ (fun _ _ => False) ↔ (arith P).cell b h k v := by
  unfold cellF Data.cell
  rw [PairGraph.bounded_num H _ _ _ (by decide) _ hw]
  refine exists_congr fun m => ?_
  rw [PairGraph.bounded_num H _ _ _ (by decide) _ (by simp [hw])]
  refine exists_congr fun t => ?_
  rw [PairGraph.bounded_num H _ _ _ (by decide) _ (by simp [hw])]
  refine exists_congr fun l => ?_
  rw [PairGraph.bounded_num H _ _ _ (by decide) _ (by simp [hw])]
  refine exists_congr fun q => ?_
  rw [PairGraph.bounded_num H _ _ _ (by decide) _ (by simp [hw])]
  refine exists_congr fun d => ?_
  simp only [Real,Check.succ_real,bel]
  refine and_congr ?_ (and_congr (B.mulDef.spec _ _ _ _ _ m h t ?_ ?_ ?_ ?_)
    (and_congr ?_ (and_congr ?_ (and_congr (B.mulDef.spec _ _ _ _ _ q l d ?_ ?_ ?_ ?_)
      (B.addDef.spec _ _ _ _ _ d v b ?_ ?_ ?_ ?_)))))
  all_goals try simp (disch := decide) only [update_of_ne,update_self,hw,hb,hh,hk,hv]
  all_goals first | rfl | exact N.succ_spec _ _

/-- The precise old-head induction predicate for an arbitrary length i. -/
def prefixF (B : Arithmetic H N) (c d : Code) : Formula :=
  .imp (.neg (bel 3 0)) (bounded 4 1 (.and (cellF B) (call (program (.prec c d)) 1 2 0 4)))

theorem prefix_small (B : Arithmetic H N) (c d : Code) : Matrix false (prefixF B c d) :=
  Val.imp_matrix (.neg (.mem _ _)) (.bd _ _ (by decide) (.both (cell_small B) (call_small _ _ _ _ _)))

def args (H : HeadData V) (a i b h : ℕᴹ) :=
  update (update (KitInd.args H a i) 5 (OldInduction.old H h)) 6 (OldInduction.old H b)

theorem prefix_read (c d : Code) (a i b h k : ℕᴹ) :
    (prefixF B c d).Real (part V) (fun _ => True) (update (args H a i b h) 0 (ι k))
      (fun _ _ => False) ↔ (¬Mem V i.val k.val →
        ∃ v, (arith P).cell b h k v ∧ run H (.prec c d) (P.pair a k) v) := by
  rw [prefixF,real_imp,PairGraph.bounded_num H _ _ _ (by decide) _ (by simp [args,KitInd.args,NatPlus.wObj])]
  refine imp_congr ?_ (exists_congr fun v => ?_)
  · simp (disch := decide) only [Real,args,KitInd.args,bel,update_self,update_of_ne]
    rfl
  rw [Real,call_read]
  refine and_congr (cell_read P _ b h k v ?_ ?_ ?_ ?_ ?_) ?_
  all_goals simp (disch := decide) only [args,KitInd.args,update_of_ne,update_self]
  all_goals first | rfl | exact call_iff P _ _ _ _

/-- Internal primitive recursion, with no division or coding lemmas required in M. -/
theorem history (c d : Code) (a i b h y : ℕᴹ)
    (init : ∃ u, (arith P).cell b h N.zero u ∧ run H c a u)
    (step : ∀ k : ℕᴹ, Mem V k.val i.val → ∀ u, (arith P).cell b h k u →
      ∃ v, (arith P).cell b h (N.S k) v ∧ run H d (P.pair a (P.pair k u)) v)
    (last : ∀ v, (arith P).cell b h i v → v = y) : run H (.prec c d) (P.pair a i) y := by
  letI := Canonical.numOrder H
  have all : ∀ k : ℕᴹ, ¬Mem V i.val k.val → ∃ v,
      (arith P).cell b h k v ∧ run H (.prec c d) (P.pair a k) v := by
    apply BareNumbers.induction H N _ (prefix_small B c d) _ _ (prefix_read P c d a i b h)
    · intro _
      obtain ⟨u,hu,ok⟩ := init
      exact ⟨u,hu,(prec_zero P c d a _).mpr ok⟩
    intro k ih bound
    have lt : k < i := (N.cut k i).mp bound
    obtain ⟨u,hu,old⟩ := ih (not_lt_of_ge lt.le)
    obtain ⟨v,hv,tick⟩ := step k lt u hu
    exact ⟨v,hv,(prec_succ P c d a k v).mpr ⟨u,old,tick⟩⟩
  obtain ⟨v,hv,out⟩ := all i (lt_irrefl i)
  rw [← last v hv]
  exact out

theorem sound (c : Code) : ∀ x y : ℕᴹ, (arith P).exec c x y → run H c x y := by
  induction c with
  | zero => exact fun x y h => (zero_eq N x y).mpr h
  | succ => exact fun x y h => (succ_eq N x y).mpr h
  | left =>
    intro x y h
    rw [Data.exec] at h
    obtain ⟨u,rfl⟩ := h
    exact (left_eq P _ _).mpr (P.left_pair y u).symm
  | right =>
    intro x y h
    rw [Data.exec] at h
    obtain ⟨u,rfl⟩ := h
    exact (right_eq P _ _).mpr (P.right_pair u y).symm
  | pair c d ic id =>
    intro x y h
    rw [Data.exec] at h
    obtain ⟨u,v,s,t,e⟩ := h
    exact (pair_eq P _ _ _ _).mpr ⟨u,v,ic _ _ s,id _ _ t,e⟩
  | comp c d ic id =>
    intro x y h
    rw [Data.exec] at h
    obtain ⟨u,s,t⟩ := h
    exact (comp_eq _ _ _ _).mpr ⟨u,id _ _ s,ic _ _ t⟩
  | prec c d ic id =>
    intro x y h
    rw [Data.exec] at h
    obtain ⟨a,i,b,l,rfl,⟨u,r,s⟩,t,e⟩ := h
    refine history P c d a i b l y ⟨u,r,ic _ _ s⟩ ?_ e
    intro k lt v hv
    obtain ⟨w,hw,dw⟩ := t k lt v hv
    exact ⟨w,hw,id _ _ dw⟩
  | rfind' c ic =>
    intro x y h
    rw [Data.exec] at h
    obtain ⟨a,m,rfl,l,s,t⟩ := h
    refine (rfind_eq P c a m y).mpr ⟨l,ic _ _ s,?_⟩
    intro k lo hi
    obtain ⟨v,ok,ne⟩ := t k lo hi
    exact ⟨v,ic _ _ ok,ne⟩

theorem accepts (e : ℕ) (i j : ℕᴹ) (h : (arith P).test e i j) : Eliminate.relation H e i j :=
  (BareRun.correct P e i j).mpr (sound P _ _ _ h)

theorem edge_sound (Q : Declared.Order) (i j : ℕᴹ) (h : (arith P).edge Q i j) :
    Declared.padded (Eliminate.relation H) Q.dom Q.rel i j := by
  have inside (d : Option ℕ) (x : ℕᴹ) (a : Descent.inside (arith P).test d x) :
      Descent.inside (Eliminate.relation H) d x := by
    cases d with
    | none => trivial
    | some t => exact accepts P t x x a
  exact (Declared.within (inside _ _ h.1) (inside _ _ h.2.1)).mpr (accepts P _ _ _ h.2.2)

theorem fromProof [Nonempty U] (M : Schema.Models V Schema.K) (Q : Declared.Order)
    (pr : Bare.proves Schema.KNamed Q) :
    ∃ W : ℕ → U → U → Prop, Mem V = Mem W ∧ ∃ (J : HeadData W) (f : U),
      Graph.OnDomain W f J.omega ∧
      ∀ i j : Reduct.Num W, (arith (canonical J)).edge Q i j →
        ∀ y z, Graph.Entry W f i.val y → Graph.Entry W f j.val z → Mem V y z := by
  obtain ⟨W,e,J,f,g,r⟩ := QBLogic.fromProof M Q pr
  refine ⟨W,e,J,f,g,fun i j h y z s t => ?_⟩
  rw [e]
  exact r i j (edge_sound _ Q i j h) y z s t

#print axioms history
#print axioms sound
#print axioms fromProof
end R3Logic
