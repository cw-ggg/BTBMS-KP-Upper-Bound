import R5AdmissibleDomain

/-! A successful search in the model supplies its actual certificate. -/
set_option autoImplicit false
namespace R5UpperSeeds
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration
open OmegaY.PTO.Sentence
open Nat.Partrec (Code)

variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}

private def search (c : Code) : Code :=
  .comp (.const 1) (.comp (.rfind' (Raw.bit (Raw.neg c))) (.pair .left .zero))

private theorem search_iff (R : RawModel W) {c : Code} (nc : NoSearch c) (i j : N) :
    W (indexOf (search c)) i j ↔ ∃ b, R.run c (R.pair i b) R.one := by
  let a := Raw.bit (Raw.neg c)
  have eq (b : N) : R.run a (R.pair i b) R.zero ↔ R.run c (R.pair i b) R.one := by
    have h : R.run a (R.pair i b) R.one ↔ ¬ R.run c (R.pair i b) R.one :=
      (R.bit_iff _ (Raw.neg_noSearch nc) _).trans (R.neg_iff c nc _)
    rcases R.bit_output _ (Raw.neg_noSearch nc) (R.pair i b) with z|o
    · exact iff_of_true z (not_not.mp (fun e => R.one_ne_zero ((R.run_iff z).mp (h.mpr e))))
    · exact iff_of_false (fun e => R.one_ne_zero (R.functional _ _ _ _ o e)) (h.mp o)
  rw [R.test,search,R.comp_eq]
  have inp := R.pair_eval (R.left_eval i j) (R.zero_eval (R.pair i j))
  constructor
  · rintro ⟨b,h,_⟩
    rw [R.comp_eval inp,R.rfind_eq] at h
    exact ⟨b,(eq b).mp h.2.1⟩
  · intro ex
    have ad : Geo.Ad R.M (fun b => R.run c (R.pair i b) R.one) := by
      rw [R.p]
      exact R.run_def c ((R.M.K i).pair R.M.idFn) (R.M.K _)
    obtain ⟨b,ok,least⟩ := R.M.least ad ex
    refine ⟨b,?_,R.one_eval b⟩
    rw [R.comp_eval inp,R.rfind_eq,R.less]
    refine ⟨not_lt.mpr (by rw [R.z]; exact R.M.zero b), (eq b).mpr ok,?_⟩
    intro t _ lt
    obtain ⟨v,hv⟩ := R.total a (Raw.bit_noSearch (Raw.neg_noSearch nc)) (R.pair i t)
    exact ⟨v,hv,fun e => not_le.mpr lt (least t ((eq t).mp (e ▸ hv)))⟩

structure Codes where
  d : Code
  r : Code
  w : Code
  e : Code
  nd : NoSearch d
  nr : NoSearch r
  nw : NoSearch w
  ne : NoSearch e
  start : ℕ

namespace Codes
variable (c : Codes)

abbrev dom (W : ℕ → N → N → Prop) (i : N) := W (indexOf c.d) i i
abbrev lt (W : ℕ → N → N → Prop) := W (indexOf c.r)
abbrev cover (W : ℕ → N → N → Prop) := W (indexOf c.w)
abbrev step (W : ℕ → N → N → Prop) := W (indexOf c.e)

/-- The last argument need not be canonical. It is the evolving history. -/
def check (R : RawModel W) (b x y z : N) :=
  c.dom W x → (¬c.lt W x x) ∧ c.cover W x (num R.toRaw c.start) ∧
  (c.dom W y → (¬c.lt W x y → ¬c.lt W y x → x = y) ∧
    (c.dom W z → c.lt W x y → c.lt W y z → c.lt W x z) ∧
    (c.lt W x y → c.cover W y z → ∃ t, t < b ∧ c.step W z t ∧ c.cover W x t))

def checked (R : RawModel W) (i b : N) :=
  ∀ x, x ≤ i → ∀ y, y ≤ i → ∀ z, z ≤ i → c.check R b x y z

theorem numeral (k : ℕ) : Raw.PR (fun R _ => num R.toRaw k) := by
  induction k with
  | zero => exact Raw.PR.zero
  | succ _ ih => exact ih.succ

private theorem prefix_pr : Raw.PRPred (fun R a => c.checked R (R.left a) (R.right a)) := by
  let x := Raw.PR.id.left.left.right
  let y := Raw.PR.id.left.right
  let z := Raw.PR.id.right
  let b := Raw.PR.id.left.left.left.right
  have witness := (((z.comp Raw.PR.id.left).rel Raw.PR.id.right c.ne).and
    ((x.comp Raw.PR.id.left).rel Raw.PR.id.right c.nw)).exBound b
  have body := (x.rel x c.nd).imp ((x.rel x c.nr).neg.and
    ((x.rel (numeral c.start) c.nw).and ((y.rel y c.nd).imp
      (((x.rel y c.nr).neg.imp ((y.rel x c.nr).neg.imp (x.eq y))).and
        (((z.rel z c.nd).imp ((x.rel y c.nr).imp ((y.rel z c.nr).imp (x.rel z c.nr)))).and
          ((x.rel y c.nr).imp ((y.rel z c.nw).imp witness)))))))
  refine (((body.allBound Raw.PR.id.left.left.left.succ).allBound
    Raw.PR.id.left.left.succ).allBound Raw.PR.id.left.succ).of_iff ?_
  intro N l n W R a
  simp only [R.left_pair,R.right_pair,R.s,R.M.lt_next_iff,checked,check,dom,lt,cover,step]

/-- Search for a common witness bound and return the original domain bit. -/
theorem filterCode (d₀ : Code) {P : Raw.Pred} (p : Raw.PRPred P) : ∃ d : Code, ∀ {N : Type} [LinearOrder N] [Zero N]
    {W : ℕ → N → N → Prop} (R : RawModel W) (i : N),
    W (indexOf d) i i ↔ W (indexOf d₀) i i ∧ ∃ b, P R (R.pair i b) := by
  obtain ⟨a,ha,pa⟩ := p
  let k := Code.comp d₀ (.comp .left (.pair .id (search a)))
  refine ⟨k,?_⟩
  intro N l n W R i
  have ex : W (indexOf (search a)) i i ↔ ∃ b, P R (R.pair i b) := by
    rw [search_iff R ha]
    exact exists_congr fun _ => pa R _
  rw [←ex,R.test,R.test,R.test]
  let p := R.pair i i
  have ident : R.run .id p p := R.pair_eval (R.left_eval i i) (R.right_eval i i)
  constructor
  · rintro h
    obtain ⟨u,v,f⟩ := (R.comp_eq _ _ _ _).mp h
    obtain ⟨s,t,q⟩ := (R.comp_eq _ _ _ _).mp v
    obtain ⟨g,hg,eg,eh,rfl⟩ := (R.pair_eq _ _ _ _).mp t
    have ueq := (R.left_eq _ _).mp q
    rw [R.left_pair, R.functional _ _ _ _ eg ident] at ueq
    subst u
    obtain ⟨v',_,o⟩ := (R.comp_eq _ _ _ _).mp eh
    rw [R.functional _ _ _ _ o (R.one_eval v')] at eh
    exact ⟨f,eh⟩
  · rintro ⟨f,t⟩
    exact (R.comp_eq _ _ _ _).mpr ⟨p,(R.comp_eq _ _ _ _).mpr
      ⟨_,R.pair_eval ident t,R.left_eval _ _⟩,f⟩

/-- Search for a common witness bound and return the original domain bit. -/
theorem guard : ∃ d : Code, ∀ {N : Type} [LinearOrder N] [Zero N]
    {W : ℕ → N → N → Prop} (R : RawModel W) (i : N),
    W (indexOf d) i i ↔ c.dom W i ∧ ∃ b, c.checked R i b := by
  obtain ⟨d,h⟩ := filterCode c.d c.prefix_pr
  refine ⟨d,?_⟩
  intro N l n W R i
  simpa only [R.left_pair,R.right_pair,dom] using h R i

end Codes
end R5UpperSeeds
