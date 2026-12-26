import R4LogicProof
import R4LogicStandard

/-! Semantic readback at the root. Only the predecessor search inside w
and minimization of the indicated image of a number predicate require
minimum principles. No WO on the declared domain is used for these steps. -/
namespace R4Logic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Reduct Formula Function
open R3Logic
universe u
variable {U : Type} {V : Relation U} {w A B zero f z : U} {e : ℕ → U}
  {α : Type u} [LinearOrder α] {b : U → α}

/-- A minimum under the given birth map, for one specified class. -/
def Minima (b : U → α) (P : U → Prop) :=
  (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ b y < b x

def Ext (V : Relation U) := ∀ x y, (∀ t, Mem V t x ↔ Mem V t y) → x = y

def Birth (V : Relation U) (b : U → α) := ∀ ⦃x y⦄, Mem V x y → b x < b y

def Numerals (V : Relation U) (g : ℕ → U) :=
  Index.Zero V (g 0) ∧ ∀ i, Check.Succ V (g i) (g (i+1))

theorem Numerals.unique {g : ℕ → U} (h : Numerals V e) (k : Numerals V g)
    (ext : Ext V) : e = g := by
  funext i
  induction i with
  | zero => exact ext _ _ fun t => iff_of_false (h.1 t) (k.1 t)
  | succ i ih =>
    apply ext
    intro t
    rw [h.2 i t,k.2 i t,ih]

theorem standard_numbers (ext : Ext V) (birth : Birth V b) (n : NumberSet V w)
    (m : Mem V zero w) (o : Index.Zero V zero)
    (least : ∀ h : ℕ → U, Numerals V h → Minima b (fun x => Mem V x w ∧ ¬∃ i, h i = x)) :
    ∃ h : ℕ → U, h 0 = zero ∧ Numbers V w std h := by
  let T := {x : U // Mem V x w}
  have next (i : T) : ∃ j : T, Check.Succ V i.val j.val := by
    obtain ⟨y,t,r⟩ := n.2.1 i.val i.property
    exact ⟨⟨y,t⟩,r⟩
  choose s hs using next
  let r : ℕ → T := Nat.rec ⟨zero,m⟩ (fun _ k => s k)
  let h : ℕ → U := fun i => (r i).val
  have step (i : ℕ) : Check.Succ V (h i) (h (i+1)) := hs (r i)
  have mono : StrictMono (fun i => b (h i)) :=
    strictMono_nat_of_lt_succ fun i => birth ((step i _).mpr (.inr rfl))
  have inj : Injective h := fun _ _ l => mono.injective (congrArg b l)
  have unique {x y z : U} (a : Check.Succ V x y) (c : Check.Succ V x z) : y = z :=
    ext _ _ fun t => (a t).trans (c t).symm
  refine ⟨h,rfl,inj,?_,o,?_,?_⟩
  · intro x
    constructor
    · intro hx
      by_contra bad
      obtain ⟨y,⟨hy,miss⟩,small⟩ := least h ⟨o,step⟩ ⟨x,hx,bad⟩
      rcases n.2.2 y hy with vac|⟨j,hj,g⟩
      · exact miss ⟨0,ext zero y fun t => iff_of_false (o t) (vac t)⟩
      apply small j ⟨hj,?_⟩ (birth ((g _).mpr (.inr rfl)))
      rintro ⟨k,rfl⟩
      exact miss ⟨k+1,unique (step k) g⟩
    rintro ⟨i,rfl⟩
    exact (r i).property
  · intro i j
    exact ⟨fun p => inj (unique p (step i)),fun e => e.symm ▸ step i⟩
  intro i j
  change Mem V (h i) (h j) ↔ i < j
  induction j with
  | zero => exact iff_of_false (o _) (Nat.not_lt_zero _)
  | succ j ih =>
    rw [step j,ih,inj.eq_iff,← le_iff_lt_or_eq,Nat.lt_succ_iff]

theorem read_ops (N : Numbers V w std e) (a : table V w A) (c : table V w B)
    (eqn : equations V w A B (e 0)) : Reads V e A std.add ∧ Reads V e B std.mul := by
  simp only [table,N.all_iff,N.some_iff,N.inj.eq_iff] at a c
  simp only [equations,N.all_iff,N.succ] at eqn
  have graph {F : U} {i j k : ℕ} (ok : ∃ t, op V F (e i) (e j) (e t) ∧
      ∀ v, op V F (e i) (e j) (e v) → t = v) (h : op V F (e i) (e j) (e k)) :
      ∀ v, op V F (e i) (e j) (e v) ↔ k = v := by
    obtain ⟨t,r,l⟩ := ok
    obtain rfl := l k h
    exact fun v => ⟨l v,fun q => q ▸ r⟩
  have add : Reads V e A std.add := by
    intro i j
    induction j with
    | zero => exact graph (a.2 i 0) (eqn i).1
    | succ j ih =>
      obtain ⟨v,r,_⟩ := a.2 i (j+1)
      have key := ((eqn i).2.2 j _ rfl _ v).1 ((ih _).mpr rfl) r
      subst v
      exact graph (a.2 i _) r
  refine ⟨add,?_⟩
  intro i j
  induction j with
  | zero => exact graph (c.2 i 0) (eqn i).2.1
  | succ j ih =>
    obtain ⟨v,r,_⟩ := c.2 i (j+1)
    have key := (add _ _ _).mp (((eqn i).2.2 j _ rfl _ v).2 ((ih _).mpr rfl) r)
    subst v
    exact graph (c.2 i _) r

theorem value_lt (birth : Birth V b) {i y : U} (h : Graph.Entry V f i y) : b y < b f := by
  obtain ⟨p,m,g⟩ := h
  obtain ⟨t,l,r⟩ := g.coords.mpr (.inr (rfl : y = y))
  exact lt_trans (birth r) (lt_trans (birth l) (birth m))

/-- Keep the graph, so that any subsequent minimum argument can use the
same f for every extra number predicate. -/
theorem read_matrix (Q : Declared.Order) (ext : Ext V) (birth : Birth V b)
    (σ : ℕ → U) (ζ : ℕ → U → Prop) (h : (matrix Q).Real V (fun _ => True) σ ζ)
    (least : ∀ w, Mem V w (σ 0) → NumberSet V w → ∀ g : ℕ → U, Numerals V g →
      Minima b (fun x => Mem V x w ∧ ¬∃ i, g i = x)) :
    ∃ f w, Mem V f (σ 0) ∧ Graph.OnDomain V f w ∧ ∃ h y : ℕ → U,
      Numbers V w std h ∧ (∀ i, Graph.Entry V f (h i) (y i)) ∧
      (∀ i, b (y i) < b f) ∧
      ∀ i j, Descent.restrict standard Q.dom Q.rel i j → Mem V (y i) (y j) := by
  obtain ⟨w,m,A,_,B,_,f,t,n,a,c,g,o,r,k,eqn,rank⟩ := (matrix_real Q σ ζ).mp h
  obtain ⟨e,rfl,N⟩ := standard_numbers ext birth n r k (least w m n)
  obtain ⟨add,mul⟩ := read_ops N a c eqn
  choose y hy using fun i => g.2 _ (N.mem i)
  refine ⟨f,w,t,g,e,y,N,fun i => (hy i).1,fun i => value_lt birth (hy i).1,?_⟩
  intro i j l
  have edge_ok := (N.edge_iff add mul Q i j).mpr (standard_edge Q i j l)
  obtain ⟨u,s,v,d,p⟩ := (rises_iff _ _ _ _).mp (rank _ (N.mem i) _ (N.mem j) edge_ok)
  rwa [(hy i).2 u s,(hy j).2 v d] at p

/-- One minimum query on precisely the image of the selected domain.
The complementary case uses the ordinary natural-number minimum. -/
theorem padded_minimum (Q : Declared.Order) (y : ℕ → U)
    (inc : ∀ i j, Descent.restrict standard Q.dom Q.rel i j → b (y i) < b (y j))
    (P : ℕ → Prop) (non : ∃ i, P i)
    (least : Minima b (fun x => ∃ i, P i ∧ Descent.inside standard Q.dom i ∧ y i = x)) :
    ∃ j, P j ∧ ∀ i, P i → ¬Declared.padded standard Q.dom Q.rel i j := by
  classical
  by_cases out : ∃ i, P i ∧ ¬Descent.inside standard Q.dom i
  · obtain ⟨p,n⟩ := Nat.find_spec out
    refine ⟨Nat.find out,p,fun i h t => ?_⟩
    obtain ⟨r,l⟩ := (Declared.outside n).mp t
    rw [standard_less] at l
    exact Nat.find_min out l ⟨h,r⟩
  have dom : ∀ i, P i → Descent.inside standard Q.dom i :=
    fun i t => by_contradiction fun k => out ⟨i,t,k⟩
  obtain ⟨i,t⟩ := non
  obtain ⟨_,⟨j,p,m,rfl⟩,low⟩ := least ⟨_,i,t,dom i t,rfl⟩
  refine ⟨j,p,fun k u l => ?_⟩
  exact low _ ⟨k,u,dom k u,rfl⟩ (inc k j ⟨dom k u,m,(Declared.within (dom k u) m).mp l⟩)

/-- A separate, external ordinal corollary. It does not construct the
root or its birth function. The upper bound is strict at the packet. -/
theorem rank_le (Q : Declared.Order) (r : ℕ → Ordinal.{0}) (v : Ordinal.{0})
    (bd : ∀ i, r i < v)
    (inc : ∀ i j, Descent.restrict standard Q.dom Q.rel i j → r i < r j) : Q.otp ≤ v := by
  let T := {i // Descent.inside standard Q.dom i}
  let R := fun i j : T => standard Q.rel i.val j.val
  letI : IsWellOrder T R := Q.wo
  have pos (i : T) : Ordinal.typein R i ≤ r i.val := by
    induction i using Q.wo.wf.induction with
    | h i ih =>
      by_contra! lt
      obtain ⟨j,e⟩ := Ordinal.typein_surj R (lt.trans (Ordinal.typein_lt_type R i))
      have ji : R j i := (Ordinal.typein_lt_typein R).mp (e.symm ▸ lt)
      have l := ih j ji
      rw [e] at l
      exact (inc _ _ ⟨j.property,i.property,ji⟩).not_ge l
  by_contra! lt
  obtain ⟨i,e⟩ := Ordinal.typein_surj R lt
  exact (bd i.val).not_ge (e ▸ pos i)

theorem ordinal_readback (Q : Declared.Order) (ext : Ext V) (b : U → Ordinal.{0})
    (birth : Birth V b) (σ : ℕ → U) (ζ : ℕ → U → Prop)
    (h : (matrix Q).Real V (fun _ => True) σ ζ) :
    (∃ f, Mem V f (σ 0) ∧ Q.otp ≤ b f ∧ b f < b (σ 0)) ∧
    (∀ P : ℕ → Prop, (∃ i, P i) →
      ∃ j, P j ∧ ∀ i, P i → ¬Declared.padded standard Q.dom Q.rel i j) := by
  have least (P : U → Prop) : Minima b P := by
    intro non
    have wf : WellFounded (fun x y => b x < b y) := Ordinal.lt_wf.onFun
    exact wf.has_min {x | P x} non
  obtain ⟨f,_,m,_,_,y,_,_,bd,r⟩ := read_matrix Q ext birth σ ζ h (fun _ _ _ _ _ => least _)
  have inc (i j) (l : Descent.restrict standard Q.dom Q.rel i j) : b (y i) < b (y j) :=
    birth (r i j l)
  exact ⟨⟨f,m,rank_le Q (fun i => b (y i)) _ bd inc,birth m⟩,
    fun P p => padded_minimum Q y inc P p (least _)⟩

#print axioms read_matrix
#print axioms padded_minimum
#print axioms ordinal_readback
end R4Logic
