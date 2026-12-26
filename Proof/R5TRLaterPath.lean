import R5TRLaterChart
import R5TRLaterExample
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRLater
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRAssembly.Request (allSlots)
open R5WCode Encodable Denumerable
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {facts : Facts M} {a : Start f facts} {r : Span a} {q tok d e : M.R} {s b u j : M.N}


namespace Example
local notation "N" => OmegaY.PTO.Sentence.num

theorem transferLink (facts : Facts M) (R : RawModel M.pred) {x u b : ℕ} (h : Link U x u b) :
    Link R (N R.toRaw x) (N R.toRaw u) (N R.toRaw b) := by
  obtain ⟨c,_,H,p,e,g,rfl,z⟩ := h
  let X := Codes.numeral x
  let Y := Codes.numeral u
  let B := Codes.numeral b
  let C := Codes.numeral c
  let P := Codes.numeral p
  let J := Codes.numeral H
  have t := transfer facts R ((((program_pr pr_column).comp (X.pair Y)).eq C.succ).and
    ((((program_pr pr_first).comp ((program_pr pr_cut).comp C)).eq (P.succ.pair J).succ).and
    (((program_pr pr_resolve).comp (Y.pair P)).eq B.succ))) (by
      intro i
      simp only [num_std]
      exact ⟨e,g,z⟩) R.zero
  exact ⟨_,_,_,_,t.1,t.2.1,rfl,t.2.2⟩

theorem fixedStep (facts : Facts M) {n x y : ℕ} (h : move (Nat.pair x n) y)
    (eq : f.p.stateAt s = N R.toRaw x) (index : f.p.indexAt s = N R.toRaw n) :
    f.p.stateAt (G.succ s) = N R.toRaw y := by
  let x' := Codes.numeral x
  let n' := Codes.numeral n
  have cert := transfer facts R (((x'.pair n').rel Raw.PR.id moveTest.1).imp
    (Raw.PR.id.eq (Codes.numeral y))) (by
      intro i
      simp only [moveTest.exact,num_std,pair_std]
      intro g
      have same := Option.some.inj (g.2.symm.trans h.2)
      simpa only [encode_ofNat] using congrArg encode same) (f.p.stateAt (G.succ s))
  have w := f.p.checked s
  rw [Ground.pack,f.p.pack,eq,index] at w
  exact cert w

theorem addrEq (i : ℕ) : U.left (encode (addr i)) = encode ([] : Route) :=
  U.left_pair (encode ([] : Route)) i

theorem transferBody (facts : Facts M) (R : RawModel M.pred) (X B Y : ℕ)
    (k : R5TRLastWord.trunk U X B = Y) :
    R5TRLastWord.trunk R (N R.toRaw X) (N R.toRaw B) = N R.toRaw Y := by
  exact transfer facts R (P:=fun Z _ => R5TRLastWord.trunk Z (N Z.toRaw X)
    (N Z.toRaw B) = N Z.toRaw Y) (by track_pr) (by intro i; simp only [num_std]; exact k) R.zero

variable {p : R5TRClock.Path 2 G} {g : Frame p R}

theorem inFrame (a : Start g facts)
    (first : g.p.indexAt G.zero = N R.toRaw 2)
    (second : g.p.indexAt (G.succ G.zero) = N R.toRaw 2) :
    let s := G.succ (G.succ G.zero)
    let b := N R.toRaw (encode (addr 1))
    let u := N R.toRaw (encode (addr 2))
    g.p.stateAt s = N R.toRaw (encode x) ∧
    R5TRLastWord.trunk R (g.p.stateAt s) b = N R.toRaw (encode (TBMS.Native.Expr.ofColumns [bare 2])) ∧
    (∃ d, Written G (axis a.W) a.F (mother G s b d)) ∧
    Link R (g.p.stateAt s) u b ∧
    (∀ e, ¬Written G (axis a.W) a.F (mother G s u e)) ∧
    ∀ q j e, ¬((Request.pool a).row q).has (name G s u j e) := by
  have ne (t) : N G.ar.raw t = N R.toRaw t := by
    induction t with
    | zero => exact g.p.zero
    | succ t ih => rw [OmegaY.PTO.Sentence.num,OmegaY.PTO.Sentence.num,ih,g.p.succ]
  have state := fixedStep facts history.2
    (fixedStep facts history.1 (g.p.startEq.trans (ne _)) first) second
  have h := transferLink facts R links.1
  have t := transferLink facts R links.2
  rw [←state] at h t
  let o := Codes.numeral (encode (addr 0))
  let b := Codes.numeral (encode (addr 1))
  let u := Codes.numeral (encode (addr 2))
  let X := Codes.numeral (encode x)
  have cl := transfer facts R ((((program_pr pr_column).comp (X.pair o)).eq Raw.PR.zero.succ).and
    ((((program_pr pr_cut).comp Raw.PR.zero).eq Raw.PR.zero).and
    ((o.left.eq b.left).and (b.left.eq u.left)))) (by
      intro i
      simp only [num_std,program_std,pair_std,prod_std,ofNat_encode,rootClosed.1,zero_std,col_zero,rootClosed.2]
      exact ⟨rfl,rfl,(addrEq 0).trans (addrEq 1).symm,(addrEq 1).trans (addrEq 2).symm⟩) R.zero
  obtain ⟨col,cut,s₁,s₂⟩ := cl
  rw [←state] at col
  refine ⟨state,?_,(sameLevel a h s₁).mpr ⟨_,col,cut⟩,t,
    fun _ w => notClosed facts h ((sameLevel a t s₂).mp ⟨_,w⟩),fun _ _ _ => noAlias a t s₂⟩
  rw [state]
  exact transferBody facts R _ _ _ body
end Example
end
end R5TRLater
