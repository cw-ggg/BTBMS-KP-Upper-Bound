import ArithEdge

/-! Choose the arithmetic graphs in the old head and pack them in the ambient
model with the function given by the rank theorem. -/
namespace R3Logic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Reduct Formula Function
open BareNumbers (Naturals Arithmetic)
open BareRun
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
local notation "ι" => OldInduction.old H
local notation "ℕᴹ" => Reduct.Num V
variable {op : Reduct.Num V → Reduct.Num V → Reduct.Num V} (D : PairGraph.Defines H op)

def pick : Formula := bounded 6 5 (bounded 7 5 (bounded 8 5
  (.and (D.form 5 6 7 8) (.ex 9 (.and (Graph.pair 9 6 7) (Graph.pair 0 9 8))))))

theorem small_pick : Matrix false (pick D) := .bd _ _ (by decide)
  (.bd _ _ (by decide) (.bd _ _ (by decide) (.both (D.small _ _ _ _)
    (.exists' _ rfl (.both (Pure.pair_matrix _ _ _) (Pure.pair_matrix _ _ _))))))

theorem fresh_pick : ¬ (pick D).free false 2 := by
  intro h
  have a := D.slots 5 6 7 8 2
  have b := Pure.pair_slots 9 6 7 2
  have c := Pure.pair_slots 0 9 8 2
  simp only [pick,bounded,bel,free,forall_const] at h
  grind only

def Triple (V : ℕ → U → U → Prop) (p x y z : U) :=
  ∃ u, Graph.Pair V u x y ∧ Graph.Pair V p u z

theorem read_pick (w p : Old V) :
    (pick D).Real (part V) (fun _ => True)
      (update (update (fun _ => w) 5 (NatPlus.wObj H)) 0 p) (fun _ _ => False) ↔
    ∃ i j k : ℕᴹ, op i j = k ∧ Triple (part V) p (ι i) (ι j) (ι k) := by
  unfold pick
  rw [PairGraph.bounded_num H _ _ _ (by decide) _ (by simp [NatPlus.wObj])]
  refine exists_congr fun i => ?_
  rw [PairGraph.bounded_num H _ _ _ (by decide) _ (by simp [NatPlus.wObj])]
  refine exists_congr fun j => ?_
  rw [PairGraph.bounded_num H _ _ _ (by decide) _ (by simp [NatPlus.wObj])]
  refine exists_congr fun k => ?_
  rw [Real]
  refine and_congr (D.spec _ _ _ _ _ i j k ?_ ?_ ?_ ?_) ?_
  all_goals simp (disch := decide) only [Real,Graph.pair_real,update_of_ne,update_self]
  all_goals rfl

/-- No junk and every required ordered triple occurs. -/
def Tables (V : ℕ → U → U → Prop) (f : U) (op : Reduct.Num V → Reduct.Num V → Reduct.Num V) :=
  (∀ p, Mem V p f → ∃ i j : Reduct.Num V, Triple V p i.val j.val (op i j).val) ∧
  (∀ i j : Reduct.Num V, ∃ p, Mem V p f ∧ Triple V p i.val j.val (op i j).val)

theorem old_triple (H : HeadData V) (p x y z : Old V) (h : Triple (part V) p x y z) :
    Triple V p.val x.val y.val z.val := by
  obtain ⟨u,a,b⟩ := h
  exact ⟨u.val,(Image.pair_part H _ _ _).mp a,(Image.pair_part H _ _ _).mp b⟩

include D in
theorem tables : ∃ f : Old V, Tables V f.val op := by
  obtain ⟨sq,hs⟩ := TestGraphs.product H.model (NatPlus.wObj H) (NatPlus.wObj H)
  obtain ⟨cube,hc⟩ := TestGraphs.product H.model sq (NatPlus.wObj H)
  obtain ⟨f,hf⟩ := H.model.separate (pick D) (small_pick D) (fresh_pick D)
    (update (fun _ => cube) 5 (NatPlus.wObj H)) (fun _ _ => False)
  refine ⟨f,?_,?_⟩
  · intro r hr
    let p : Old V := ⟨r,H.closed f.property hr⟩
    obtain ⟨i,j,k,eq,ok⟩ := (read_pick D cube p).mp ((hf p).mp hr).2
    subst k
    exact ⟨i,j,old_triple H _ _ _ _ ok⟩
  · intro i j
    obtain ⟨u,a⟩ := Image.pair H.model (ι i) (ι j)
    obtain ⟨p,b⟩ := Image.pair H.model u (ι (op i j))
    have h : Triple (part V) p (ι i) (ι j) (ι (op i j)) := ⟨u,a,b⟩
    have m := (hs u).mpr ⟨_,NatPlus.mem H i,_,NatPlus.mem H j,a⟩
    have n := (hc p).mpr ⟨_,m,_,NatPlus.mem H (op i j),b⟩
    refine ⟨p.val,(hf p).mpr ⟨?_,(read_pick D cube p).mpr ⟨i,j,_,rfl,h⟩⟩,old_triple H _ _ _ _ h⟩
    simpa using n

theorem ambient_pair (H : HeadData V) (x y : U) : ∃ p, Graph.Double V p x y := by
  have t := H.base _ .pair (update (fun _ => x) 1 y) (fun _ _ => False) (fun _ => trivial)
  simpa (disch := decide) only [pairAx,real_all,real_iffF,real_alt,Real,bel,Mem,Graph.Double,
    update_self,update_of_ne] using t

theorem pack (H : HeadData V) (a b c f : U) :
    ∃ z, Mem V a z ∧ Mem V b z ∧ Mem V c z ∧ Mem V f z := by
  obtain ⟨r,hr⟩ := ambient_pair H a b
  obtain ⟨s,hs⟩ := ambient_pair H c f
  obtain ⟨t,ht⟩ := ambient_pair H r s
  have ax := H.base _ .union (fun _ => t) (fun _ _ => False) (fun _ => trivial)
  simp (disch := decide) only [unionAx,Real,real_all,real_iffF,bounded,bel,update_self,update_of_ne] at ax
  obtain ⟨z,hz⟩ := ax
  have lr := (ht r).mpr (.inl rfl)
  have ls := (ht s).mpr (.inr rfl)
  exact ⟨z,(hz a).mpr ⟨r,lr,(hr a).mpr (.inl rfl)⟩,(hz b).mpr ⟨r,lr,(hr b).mpr (.inr rfl)⟩,
    (hz c).mpr ⟨s,ls,(hs c).mpr (.inl rfl)⟩,(hz f).mpr ⟨s,ls,(hs f).mpr (.inr rfl)⟩⟩

theorem packed [Nonempty U] (M : Schema.Models V Schema.K) (Q : Declared.Order)
    (pr : Bare.proves Schema.KNamed Q) :
    ∃ W : ℕ → U → U → Prop, Mem V = Mem W ∧ ∃ (J : HeadData W) (z a b f : U),
      Mem W J.omega z ∧ Mem W a z ∧ Mem W b z ∧ Mem W f z ∧
      Tables W a (arith (canonical J)).add ∧ Tables W b (arith (canonical J)).mul ∧
      Graph.OnDomain W f J.omega ∧
      ∀ i j : Reduct.Num W, (arith (canonical J)).edge Q i j →
        ∀ y u, Graph.Entry W f i.val y → Graph.Entry W f j.val u → Mem V y u := by
  obtain ⟨W,e,J,f,d,g⟩ := fromProof M Q pr
  let A := BareNumbers.arithmetic J (BareNumbers.numbers J)
  obtain ⟨a,ha⟩ := tables A.addDef
  obtain ⟨b,hb⟩ := tables A.mulDef
  obtain ⟨z,l,r,s,t⟩ := pack J J.omega a.val b.val f
  exact ⟨W,e,J,z,a.val,b.val,f,l,r,s,t,ha,hb,d,g⟩

#print axioms tables
#print axioms packed
end R3Logic
