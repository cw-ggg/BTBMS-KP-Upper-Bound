import R5TRPriceNative
import R5TRBooksSeed
import R5TRHigher
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000
namespace R5TRPrice
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5UpperSeeds R5WCode Encodable Denumerable
open R5TRTrack R5TRAlignment R5TRRegistration R5TRClock
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
open TBMS.Native (Expr Column)
noncomputable section

theorem physical {E : BTBMS.Forest} (v : BTBMS.Scan.InL E) {b a : Addr} {j q : ℕ} {H : Expr}
    (e : slot (enc E) (b,j) = some (q+1,H)) (r : resolve b q = some a) :
    mass (enc E) b < mass (enc E) a := by
  obtain ⟨k,d,c,l,u,_,_,t⟩ := true_parent v.1 _ e
  cases Nat.succ.inj l
  rw [r] at u
  cases u
  have s : (BTBMS.Scan.parents E (address b))[j]? = some q := by
    rw [BTBMS.Scan.parents_getElem?]
    rw [slot_enc,Option.map_eq_some_iff] at e
    obtain ⟨⟨p,y⟩,g,w⟩ := e
    change (p+1,enc y) = _ at w
    cases w
    rw [g]; rfl
  obtain ⟨a',z,h⟩ := along v s
  rw [resolve_true _ _ _ r] at z
  have eq := congrArg tuple (Option.some.inj z)
  change a = a' at eq
  subst a'
  apply smaller t h
  unfold number
  rw [BTBMS.ColAddr.resolve_num (resolve_true _ _ _ r)]
  exact BTBMS.ColAddr.resolve_lt (resolve_true _ _ _ r)

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (facts : Facts M)

abbrev size (R : RawModel M.pred) (x a : M.N) := program pr_mass R (R.pair x a)

include facts in
theorem pos {x a c : M.N} (e : program pr_column R (R.pair x a) = R.S c) :
    R.zero < size R x a := by
  have t := Raw.PR.id.left
  have u := transfer facts R ((((program_pr pr_column).comp t).eq Raw.PR.id.right.succ).imp
    (Raw.PR.zero.lt ((program_pr pr_mass).comp t))) (by
      intro z
      action_std
      rw [some_iff]
      exact positive) (R.pair (R.pair x a) c)
  simp only [R.left_pair,R.right_pair] at u
  exact u e

include facts in
theorem dropAt {x b j q H a : M.N} (v : Valid R x)
    (e : cell R x b j (R.S q) H) (r : program pr_resolve R (R.pair b q) = R.S a) :
    size R x b < size R x a := by
  obtain ⟨i,w,rfl⟩ := v
  let t := Raw.PR.id.left
  let z := Raw.PR.id.right
  let u := z.left.left
  let y := z.right.left.left
  let d := z.right.right
  let p := (program_pr state_pr).comp t
  have law := (t.rel t weak_test.1).imp ((((program_pr pr_slot).comp (p.pair z.left)).eq
    (y.succ.pair z.right.left.right).succ).imp ((((program_pr pr_resolve).comp (u.pair y)).eq d.succ).imp
      (((program_pr pr_mass).comp (p.pair u)).lt ((program_pr pr_mass).comp (p.pair d)))))
  have tr := transfer facts R law (by
    intro n
    simp only [weak_test.exact]
    action_std
    rintro ⟨E,_,g,_,_⟩
    rw [readState g,ofNat_encode,some_iff,some_iff,prod_std,ofNat_nat]
    have split (i) : ofNat Slot i = (ofNat Addr (U.left i),U.right i) := by
      rw [←ofNat_nat (U.right i),←prod_std,←pair_std,U.pair_unpair]
    rw [split]
    exact physical (BTBMS.Closure.std_inL ((R4Forest.Histories.represented _).mpr ⟨_,g⟩)))
    (R.pair i (R.pair (R.pair b j) (R.pair (R.pair q H) a)))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr w e r

variable {G : Local.Ground M} {m : ℕ} {path : R5TRClock.Path m G} {f : Frame path R}

include facts in
theorem step {s a b : M.N} (h : Step f s a b) :
    size R (f.p.stateAt s) b < size R (f.p.stateAt s) a := by
  obtain ⟨c,_,u,v,w⟩ := h
  have y := slot_of_column R facts u (program pr_skip R c)
  rw [←(firstLaw R facts c).2.2.2,v] at y
  exact dropAt facts (f.p.valid s) y w

end
end R5TRPrice
