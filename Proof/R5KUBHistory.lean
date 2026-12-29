import R5KUBTheory

/-! 普通默认基本列的一步下降。只在始点限制上界，不要求每步使用最早历史码。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace R5KUB
open OneY.PairPTO OneY.PairPTO.ACA Calibration R5KFullRoute Ordinal
open BTBMS BTBMS.Closure R5AdmissibleDomain
open R4Forest.Histories (value represented)
open R5UpperSeeds (follows next_genuine)
open R5KFairOrdinary (ρ)
open R5TRExtraComplete (globalWO)
open scoped Classical

abbrev Move (x y : ℕ) := follows y x

def localMove (p : BTBMS.Std) (x y : ℕ) := Move x y ∧ weak y (code p)

theorem move_pr : PrimrecRel Move := by
  have w := R5UpperKernel.weak_pr
  have a : PrimrecRel follows := PrimrecPred.and (w.comp Primrec.fst Primrec.fst)
    ((w.comp Primrec.snd Primrec.snd).and R5UpperSeeds.appendOne_pr)
  exact a.swap

theorem local_pr (p : BTBMS.Std) : PrimrecRel (localMove p) :=
  move_pr.and (R5UpperKernel.weak_pr.comp Primrec.snd (Primrec.const _))

def place (i : ℕ) : O := if h : ∃ x : BTBMS.Std, value i = some x.val then ρ h.choose else 0

theorem place_eq {i : ℕ} {x : BTBMS.Std} (v : value i = some x.val) : place i = ρ x := by
  have h : ∃ x : BTBMS.Std, value i = some x.val := ⟨x,v⟩
  rw [place,dif_pos h]
  exact congrArg (fun x => ρ x) (Subtype.ext (Option.some.inj (h.choose_spec.symm.trans v)))

theorem descent {i j : ℕ} (m : Move i j) : place i < place j := by
  letI := R5TRExtraComplete.globalWO
  obtain ⟨x,y,v,u,ne,n,e⟩ := next_genuine m
  have h := (represented x).mpr ⟨j,v⟩
  have t := std_inL h
  rw [place_eq (x:=⟨x,h⟩) v,place_eq (x:=⟨y,.expand n h e⟩) u]
  exact (typein_lt_typein _).mpr (expand_lt ne t.1 t.2.1 e)

theorem next_level {x : BTBMS.Std} {i : ℕ} (v : value i = some x.val) {a : O} (l : a < ρ x) :
    ∃ j, Move j i ∧ a ≤ place j := by
  letI := R5TRExtraComplete.globalWO
  obtain ⟨y,e⟩ := typein_surj BTBMS.Std.lt (l.trans (typein_lt_type _ _))
  have u := (typein_lt_typein _).mp (e.trans_lt l)
  obtain ⟨j,h,w⟩ := R5UpperSeeds.cofinal ((prior_iff (value_code y) v).mpr u)
    ((weak_iff v v).mpr le_rfl)
  obtain ⟨_,z,_,r,_⟩ := id w
  let t : BTBMS.Std := ⟨z,(represented _).mpr ⟨j,r⟩⟩
  refine ⟨j,h,?_⟩
  rw [place_eq (x:=t) r,←e]
  exact (typein_le_typein _).mpr (not_lt.mpr ((weak_iff (value_code y) r).mp w))

theorem minimal (p : BTBMS.Std) (q : ℕ → O)
    (d : ∀ i j, localMove p i j → q i < q j) : ρ p ≤ q (code p) := by
  letI := R5TRExtraComplete.globalWO
  suffices ∀ a : O, ∀ i, place i = a → weak i (code p) → a ≤ q i from
    this _ _ (place_eq (value_code p)) ((weak_iff (value_code p) (value_code p)).mpr le_rfl)
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro i e w
    obtain ⟨x,_,v,_,_⟩ := id w
    let X : BTBMS.Std := ⟨x,(represented _).mpr ⟨i,v⟩⟩
    refine le_of_forall_lt fun b l => ?_
    obtain ⟨j,m,u⟩ := next_level (x:=X) v (l.trans_eq (e.symm.trans (place_eq (x:=X) v)))
    have down := (descent m).trans_eq e
    have z : weak j (code p) := by
      obtain ⟨_,y,_,r,_⟩ := next_genuine m
      let Y : BTBMS.Std := ⟨y,(represented _).mpr ⟨j,r⟩⟩
      have s : ρ Y < ρ X := (place_eq (x:=Y) r).symm.trans_lt ((descent m).trans_eq (place_eq (x:=X) v))
      exact (weak_iff r (value_code p)).mpr (le_trans (le_of_lt (show y < x from (typein_lt_typein BTBMS.Std.lt).mp s))
        ((weak_iff v (value_code p)).mp w))
    exact (u.trans (ih _ down _ rfl z)).trans_lt (d _ _ ⟨m,w⟩)


theorem local_small (p : BTBMS.Std) : Small (localMove p) ↔ ρ p < κ := by
  letI := R5TRExtraComplete.globalWO
  constructor
  · rintro ⟨_,l,_,u,d⟩
    exact (minimal p _ d).trans_lt ((u _).trans l)
  intro l
  let f (i) := min (place i) (ρ p)
  refine ⟨epsilonAbove (ρ p),R5KClosure.jump l,f,
    fun _ => (min_le_right ..).trans_lt (epsilonAbove_lt _),?_⟩
  rintro i j ⟨m,w⟩
  obtain ⟨x,_,v,_,_⟩ := id w
  let X : BTBMS.Std := ⟨x,(represented _).mpr ⟨j,v⟩⟩
  have t : place j ≤ ρ p := (place_eq (x:=X) v).trans_le ((typein_le_typein _).mpr
    (not_lt.mpr ((weak_iff v (value_code p)).mp w)))
  exact (min_le_left _ _).trans_lt (lt_min (descent m) ((descent m).trans_le t))

theorem all_small : Small Move ↔ R5KFairOrdinary.B < κ := by
  letI := R5TRExtraComplete.globalWO
  constructor
  · rintro ⟨_,l,f,u,d⟩
    refine lt_of_le_of_lt (le_of_forall_lt fun a h => ?_) l
    obtain ⟨x,rfl⟩ := typein_surj BTBMS.Std.lt h
    exact (minimal x f (fun i j e => d i j e.1)).trans_lt (u _)
  intro h
  refine ⟨epsilonAbove R5KFairOrdinary.B,R5KClosure.jump h,place,?_,fun _ _ => descent⟩
  intro i
  unfold place
  split
  · exact (typein_lt_type _ _).trans (epsilonAbove_lt _)
  exact zero_le.trans_lt (epsilonAbove_lt _)

end R5KUB
