import R5KTruthUpperRoot
import TR.Corridor

/-! 沿原受检良序逐行删去已无孩子的图与历史码。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace R5TriDepth
open R5KTruthUpper R5AdmissibleDomain R5UpperChecker R5TRExtraComplete
open R4Forest.Histories (value represented)
open IBLP IBLP.WF030 IBLP.Shift Ordinal

abbrev tick := R5AdmissibleRoot.earlier checker
local instance clock : IsWellOrder ℕ tick := R5AdmissibleRoot.ordered ok
local instance ordinary : GlobalWO := R5TRExtraComplete.globalWO
abbrev time (i : ℕ) := typein tick i
abbrev total := R5AdmissibleDomain.B R5TRExtraComplete.globalWO
abbrev topCode := Encodable.encode ([] : List ℕ)

theorem top_time : time topCode = sizeS := root_exact

theorem earlier_time {a : Ordinal.{0}} {i : ℕ} (h : a < time i) :
    ∃ j, tick j i ∧ time j = a := by
  obtain ⟨j,rfl⟩ := typein_surj tick (h.trans (typein_lt_type _ _))
  exact ⟨j,(typein_lt_typein tick).mp h,rfl⟩

variable {A : Type} (r : A → A → Prop)

def cleared : ℕ → A → Prop := clock.wf.fix (C := fun _ => A → Prop)
  (fun _ f x => ∀ y, r y x → ∃ j h, f j h y)

theorem row (i : ℕ) (x : A) : cleared r i x ↔
    ∀ y, r y x → ∃ j, tick j i ∧ cleared r j y := by
  unfold cleared
  rw [WellFounded.fix_eq]
  simp only [exists_prop]

theorem prior_row {i : ℕ} {x : A} (a : Ordinal.{0})
    (e : ∀ j, tick j i → (cleared r j x ↔ a ≤ time j)) :
    (∃ j, tick j i ∧ cleared r j x) ↔ a < time i := by
  constructor
  · rintro ⟨j,h,u⟩
    exact ((e j h).mp u).trans_lt ((typein_lt_typein tick).mpr h)
  intro h
  obtain ⟨j,t,k⟩ := earlier_time h
  exact ⟨j,t,(e j t).mpr k.ge⟩

abbrev gone := cleared Child
abbrev past := cleared R5AdmissibleDomain.prior

theorem graph (i : ℕ) {X : Diagram} (s : Sound X) : gone i X ↔ R X ≤ time i := by
  induction i using clock.wf.induction generalizing X with
  | h i ih =>
    rw [gone,row]
    have e (Y) (p : Child Y X) := prior_row Child (i := i) (x := Y) (R Y)
      (fun j h => ih j h (s.ofPath (s.pathOfChild p)))
    constructor
    · intro u
      apply le_of_not_gt
      intro l
      obtain ⟨n,b,ne⟩ := lt_step s l
      have t : Child (op X n) X := ⟨ne,n,rfl⟩
      exact b.not_gt ((e _ t).mp (u _ t))
    exact fun h Y p => (e Y p).mpr ((step_lt s p).trans_le h)

abbrev height (x : BTBMS.Std) := typein BTBMS.Std.lt x

theorem forest (i : ℕ) {k : ℕ} {x : BTBMS.Std} (v : value k = some x.val) :
    past i k ↔ height x ≤ time i := by
  induction i using clock.wf.induction generalizing k x with
  | h i ih =>
    rw [past,row]
    constructor
    · intro u
      apply le_of_not_gt
      intro l
      obtain ⟨y,t⟩ := typein_surj BTBMS.Std.lt (l.trans (typein_lt_type _ _))
      have p : R5AdmissibleDomain.prior (code y) k := (prior_iff (value_code y) v).mpr
        ((typein_lt_typein BTBMS.Std.lt).mp (t.trans_lt l))
      exact t.not_lt ((prior_row R5AdmissibleDomain.prior (height y) (fun j h => ih j h (value_code y))).mp
        (u _ p))
    intro h z p
    obtain ⟨y,_,w,_,_⟩ := p.1
    let a : BTBMS.Std := ⟨y,(represented y).mpr ⟨z,w⟩⟩
    have l : height a < height x := (typein_lt_typein BTBMS.Std.lt).mpr ((prior_iff w v).mp p)
    exact (prior_row R5AdmissibleDomain.prior (height a) (fun j b => ih j b w)).mpr (l.trans_le h)

/-- 使用历史的成功检验，不需比较任何序数。 -/
def blank (i : ℕ) := ∀ k, weak k k → ∃ j, tick j i ∧ past j k

theorem blank_iff (i : ℕ) : blank i ↔ total ≤ time i := by
  constructor
  · intro h
    apply le_of_forall_lt
    intro a l
    obtain ⟨x,rfl⟩ := typein_surj BTBMS.Std.lt l
    exact (prior_row R5AdmissibleDomain.prior (height x) (fun j _ => forest j (value_code x))).mp
      (h _ ((weak_iff (value_code x) (value_code x)).mpr le_rfl))
  intro h k p
  obtain ⟨x,_,v,_,_⟩ := p
  let a : BTBMS.Std := ⟨x,(represented x).mpr ⟨k,v⟩⟩
  exact (prior_row R5AdmissibleDomain.prior (height a) (fun j _ => forest j v)).mpr
    ((typein_lt_type BTBMS.Std.lt a).trans_le h)

theorem top_blank : blank topCode := (blank_iff _).mpr (perSeed.bound.trans_eq top_time.symm)

def first (i : ℕ) := blank i ∧ ∀ j, tick j i → ¬blank j

theorem first_iff (i : ℕ) : first i ↔ time i = total := by
  constructor
  · rintro ⟨a,b⟩
    refine le_antisymm (le_of_not_gt ?_) ((blank_iff i).mp a)
    intro h
    obtain ⟨j,t,v⟩ := earlier_time h
    exact b j t ((blank_iff _).mpr v.ge)
  intro h
  exact ⟨(blank_iff _).mpr h.ge,fun j t e =>
    ((blank_iff _).mp e).not_gt (((typein_lt_typein tick).mpr t).trans_eq h)⟩

theorem first_unique : ∃! i, first i := by
  have b := (blank_iff _).mp top_blank
  obtain ⟨i,t⟩ := typein_surj tick (b.trans_lt (typein_lt_type _ _))
  exact ⟨i,(first_iff _).mpr t,fun j p =>
    (typein tick).toRelEmbedding.injective (((first_iff _).mp p).trans t.symm)⟩

def cutCode := Classical.choose first_unique.exists

theorem cut_time : time cutCode = total :=
  (first_iff _).mp (Classical.choose_spec first_unique.exists)

theorem root_test : cutCode = topCode ↔ total = sizeS := by
  rw [←cut_time,←top_time]
  exact (typein tick).toRelEmbedding.injective.eq_iff.symm

end R5TriDepth
