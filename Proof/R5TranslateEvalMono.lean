import R5TranslateEvalStandard
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateEval
open OneY.PairPTO OneY.PairPTO.ACA R5UpperTranslation R5UpperKB.Machine
open R5TranslateVerified (twice twice_zero twice_succ pr_twice plainProg Plain)
open Raw (PR PRPred Func Pred)
open Nat.Partrec (Code)
open scoped Classical
noncomputable section
local notation "M" => RawModel.standardModel
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
open R5TranslateLeaves (T B)

/-- 两张表可有不同总长度，比较的分别是其内部第 f、g 层。 -/
def Extends (t u f g k : α) := ∀ x y, Done R t k f x y → Done R u k g x y

theorem ad_ext {f g k : α → α} (t u : α) (a : Geo.Fn R.M f) (b : Geo.Fn R.M g)
    (c : Geo.Fn R.M k) : Geo.Ad R.M (fun i => Extends R t u (f i) (g i) (k i)) := by
  unfold Extends
  apply R.M.all
  intro i x p q
  apply R.M.all
  intro j y r s
  exact (ad_done R (R.M.K _) ((c.comp p).comp r) ((a.comp p).comp r) (q.comp r) s).imp
    (ad_done R (R.M.K _) ((c.comp p).comp r) ((b.comp p).comp r) (q.comp r) s)

theorem extend_step {t u f g : α} (l : R.S f ≤ t) (m : R.S g ≤ u) (e : R.S f ≤ R.S g)
    (old : ∀ k, Extends R t u f g k) : ∀ k, Extends R t u (R.S f) (R.S g) k := by
  apply ti R (ad_ext R t u (R.M.K _) (R.M.K _) R.M.idFn)
  intro k ih x y h
  have b := (done_bound R h).trans_le e
  rcases shapes R k with rfl|rfl|rfl|rfl|⟨a,d,rfl⟩|⟨a,d,rfl⟩|⟨a,d,rfl⟩|⟨a,rfl⟩
  · exact (atom0 R m _ _).mpr ⟨b,((atom0 R l _ _).mp h).2⟩
  · exact (atom1 R m _ _).mpr ⟨b,((atom1 R l _ _).mp h).2⟩
  · exact (atom2 R m _ _).mpr ⟨b,((atom2 R l _ _).mp h).2⟩
  · exact (atom3 R m _ _).mpr ⟨b,((atom3 R l _ _).mp h).2⟩
  · obtain ⟨_,v,w,hv,hw,rfl⟩ := (pair R l _ _ _ _).mp h
    exact (pair R m _ _ _ _).mpr ⟨b,_,_,ih _ (lessJ R a d).1 _ _ hv,
      ih _ (lessJ R a d).2 _ _ hw,rfl⟩
  · obtain ⟨z,i,rfl⟩ : ∃ z i, R.pair z i = x := ⟨_,_,R.pair_unpair _⟩
    rcases prev R i with rfl|⟨j,rfl⟩
    · exact (start R m _ _ _ _).mpr ⟨b,ih _ (lessI R a d).1 _ _ ((start R l _ _ _ _).mp h).2⟩
    obtain ⟨_,v,hv,w⟩ := (step R l _ _ _ _ _).mp h
    exact (step R m _ _ _ _ _).mpr ⟨b,v,old _ _ _ hv,ih _ (lessI R a d).2 _ _ w⟩
  · obtain ⟨_,v,hv,w⟩ := (compose R l _ _ _ _).mp h
    exact (compose R m _ _ _ _).mpr ⟨b,v,ih _ (lessC R a d).2 _ _ hv,
      ih _ (lessC R a d).1 _ _ w⟩
  obtain ⟨z,i,rfl⟩ : ∃ z i, R.pair z i = x := ⟨_,_,R.pair_unpair _⟩
  obtain ⟨_,v,hv,w⟩ := (find R l _ _ _ _).mp h
  refine (find R m _ _ _ _).mpr ⟨b,v,ih _ (lessS R a) _ _ hv,?_⟩
  split at w <;> rename_i p
  · rwa [if_pos p]
  rw [if_neg p]; exact old _ _ _ w

theorem extend (t u : α) : ∀ f, f ≤ t → ∀ g, f ≤ g → g ≤ u → ∀ k, Extends R t u f g k := by
  have d : Geo.Ad R.M (fun f => f ≤ t → ∀ g, f ≤ g → g ≤ u → ∀ k, Extends R t u f g k) := by
    apply (R.M.idFn.le (R.M.K _)).imp
    apply R.M.all
    intro i g a b
    apply (a.le b).imp
    apply (b.le (R.M.K _)).imp
    apply R.M.all
    intro j c d e
    exact ad_ext R t u (a.comp d) (b.comp d) e
  refine R.M.ind d ?_ ?_
  · intro _ _ _ _ _ x y h
    rw [← R.z] at h
    exact (empty R _ _ _ _ h).elim
  intro f ih l g e m
  rw [← R.s] at l e ⊢
  obtain ⟨g,rfl⟩ := (prev R g).resolve_left (fun a => (nz R f (le_antisymm (a ▸ e) (base R _))))
  exact extend_step R l m e (ih ((ltS R _).le.trans l) g ((lt_succ R).mp ((succ_le R).mp e))
    ((ltS R _).le.trans m))

theorem raise {t f u k x y : α} (h : Done R t k f x y) (m : f ≤ t) (l : f ≤ u) :
    Done R u k u x y := extend R t u f m u l le_rfl _ _ _ h

theorem unique {k x y v : α} (p : run R k x y) (q : run R k x v) : y=v := by
  obtain ⟨t,h⟩ := p
  obtain ⟨u,j⟩ := q
  exact (ok_inj R).mp ((raise R h le_rfl (le_max_left t u)).symm.trans
    (raise R j le_rfl (le_max_right t u)))

theorem run_iff (k x y : α) : run R k x y ↔ ∃ t, Done R (R.S t) k (R.S t) x y := by
  refine ⟨?_,fun ⟨_,h⟩ => ⟨_,h⟩⟩
  rintro ⟨t,h⟩
  exact ⟨t,raise R h le_rfl (ltS R _).le⟩

theorem ad_run {k x y : α → α} (c : Geo.Fn R.M k) (a : Geo.Fn R.M x) (b : Geo.Fn R.M y) :
    Geo.Ad R.M (fun i => run R (k i) (x i) (y i)) := by
  unfold run
  apply R.M.ex
  intro i t p q
  exact ad_done R q (c.comp p) q (a.comp p) (b.comp p)

theorem higher {k x y j v w : α} (a : run R k x y) (b : run R j v w) (z : α) :
    ∃ t, z < R.S t ∧ Done R (R.S t) k t x y ∧ Done R (R.S t) j (R.S t) v w ∧
      Done R (R.S t) k (R.S t) x y := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,u⟩ := b
  let t := max z (max f g)
  have l : f ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have r : g ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
  exact ⟨t,(lt_succ R).mpr (le_max_left _ _),extend R f _ f le_rfl t l (ltS R _).le _ _ _ h,
    raise R u le_rfl (r.trans (ltS R _).le),raise R h le_rfl (l.trans (ltS R _).le)⟩
end
end R5TranslateEval
