import R4TbmsPair

/-! Finite nullary models in a strict interval of the first ordinary TBMS stage. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
open IBLP IBLP.WF030 IBLP.Shift Ordinal TBMS.PTO OneY.PairPTO
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X]
local notation "ord" => ((· < ·) : X → X → Prop)
variable (W : Static (· < ·) ((· < ·) : X → X → Prop)) {r : ℕ} {x y z : X}

def piece (xy : x < y) (yz : y < z) (e : W.edge r x y) :
    OmegaY.PTO.Bands 0 (r+1) {a : X // a < z} where
  R i _ u v := i ≤ r ∧ W.edge i u.val v.val
  p := ⟨x,xy.trans yz⟩
  E := ⟨y,yz⟩
  lt := xy
  valid := by
    rintro i q a b ⟨h,v⟩
    exact ⟨Nat.lt_succ_of_le h,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,W.valid v⟩
  initial := by
    intro i h
    refine ⟨Nat.le_of_lt_succ h,?_⟩
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|l
    · exact e
    exact W.weaken e l
  weaken := fun a _ _ => a
  reflect := by
    rintro n f c i q u m b ⟨_,a⟩
    obtain ⟨g,s,h,d,k,v⟩ := W.reflect (fun j => (f j).val) c (Finset.range (r+1))
      (fun _ _ l => m l) (fun j => b j) a
    refine ⟨fun j => ⟨g j,(h j).trans (f c).property⟩,fun {_ _} => s _ _,h,
      fun _ l => Subtype.ext (d _ l),?_,?_⟩
    · exact fun j _ t w l => ⟨l.1,k j (Finset.mem_range.mpr (Nat.lt_succ_of_le l.1)) t w l.2⟩
    intro j p t l w
    have lt : j < i := l.elim id fun d => (d.2.ne (Subsingleton.elim _ _)).elim
    exact ⟨w.1,v j (Finset.mem_range.mpr (Nat.lt_succ_of_le w.1)) lt t w.2⟩

/-- Every edge into the public right point from below p supports the entire BMS
    supremum on its left. The finite model can vary with the number of bands. -/
theorem below_sender [WellFoundedLT X] [Countable X] (xp : x < W.p) (e : W.edge 0 x W.E) :
    R four ≤ typein ord x := by
  rw [YNext.one,← OmegaY.PTO.Zero.exact_scale]
  apply (OmegaY.PTO.scale_lub 0).2
  rintro _ ⟨r,rfl⟩
  obtain ⟨a,xa,ap⟩ := W.send (W.initial (r+1)) (show r < r+1 by omega) ((typein_lt_typein ord).mpr xp)
  let f : Fin 3 → X := ![x,a,W.p]
  have inc : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact (typein_lt_typein ord).mp xa
    exact W.valid ap
  have bound (i : Fin 3) : f i < W.E := (inc.monotone (show i ≤ 2 from Fin.le_last _)).trans_lt W.lt
  obtain ⟨g,_,h,_,k,_⟩ := W.reflect f 0 {r} (fun _ _ l => inc l) bound e
  have m := k r (by simp) 1 2 ap
  exact (piece W (W.valid m) (show g 2 < x from h 2) m).minimal.trans_eq (type_subrel ord x)

theorem first_gap [WellFoundedLT X] [Countable X] (T : Static (· < ·) ((· < ·) : X → X → Prop)) : R four < typein ord T.p := by
  obtain ⟨a,_,h⟩ := T.send (T.initial 1) (show 0 < 1 by decide) (T.positive (T.initial 0))
  exact (below_sender T (T.valid h) (T.trans h (T.initial 0))).trans_lt ((typein_lt_typein ord).mpr (T.valid h))

theorem model_room {Z : Type} {R' : Z → Z → Prop} [w : IsWellOrder Z R'] [Countable Z]
    (T : Static (· < ·) R') : R four+1+1 < type R' := by
  letI o := IsWellOrder.linearOrder R'
  letI wf : WellFoundedLT Z := ⟨w.wf⟩
  have h : R four < typein R' T.p := first_gap T
  exact (Order.succ_le_iff.mpr ((Order.succ_le_iff.mpr h).trans_lt
    ((typein_lt_typein _).mpr T.lt))).trans_lt (typein_lt_type _ _)

theorem first_room : R four+1+1 < Tower.rank 1 := by
  letI : IsWellOrder ℕ (Fair.Lt (· < ·)) := Tower.wo 1
  exact model_room (Fair.witness (· < ·))

#print axioms below_sender
#print axioms first_gap
#print axioms first_room
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
