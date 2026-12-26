import R5TRBooksSeed
import R5TRSplitReturn
import R5TRHigher
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRLastWord
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback R5TRSplit
open Primrec (fst snd const)
noncomputable section
/-- The first subsequent column with first parent no later than the root’s first parent. -/
def exits (H : Expr) (l q : ℕ) := (List.range H.columns.length).filter fun t =>
  decide (l < t ∧ lead (R5TRSplit.source H t) ≤ q)

def boundary (H : Expr) (l q : ℕ) := (exits H l q).head?.getD H.columns.length

theorem pr_exits : Primrec (fun z : Expr × ℕ × ℕ => exits z.1 z.2.1 z.2.2) := by
  have k := Primrec.list_range.comp (R5TRTrack.pr_width.comp (fst (β:=ℕ × ℕ)))
  have h := pr_lead.comp (pr_source.comp ((fst.comp (fst (α:=Expr × ℕ × ℕ) (β:=ℕ))).pair snd))
  have b := (Primrec.nat_lt.comp (fst.comp (snd.comp (fst (α:=Expr × ℕ × ℕ) (β:=ℕ)))) snd).and
    (Primrec.nat_le.comp h (snd.comp (snd.comp fst)))
  refine (Primrec.list_flatMap (g:=fun (z : Expr × ℕ × ℕ) t =>
    if z.2.1 < t ∧ lead (R5TRSplit.source z.1 t) ≤ z.2.2 then [t] else []) k
    (.mk (Primrec.ite b (Primrec.list_cons.comp snd (const [])) (const [])))).of_eq ?_
  rintro ⟨H,l,q⟩
  unfold exits
  generalize List.range H.columns.length = u
  induction u with
  | nil => rfl
  | cons a u ih => by_cases e : l < a ∧ lead (R5TRSplit.source H a) ≤ q <;> simp [e,ih]

theorem pr_boundary : Primrec (fun z : Expr × ℕ × ℕ => boundary z.1 z.2.1 z.2.2) :=
  Primrec.option_getD.comp (Primrec.list_head?.comp pr_exits) (R5TRTrack.pr_width.comp fst)

theorem pr_level : Primrec (fun z : Expr × R5TRTrack.Addr => (inside z.1 z.2.1).getD .nil) :=
  Primrec.option_getD.comp (pr_inside.comp fst (fst.comp snd)) (const _)
theorem fence (H : Expr) (l q i : ℕ) (v : l < H.columns.length) :
    let r := boundary H l q
    l < r ∧ ¬H.columns.length < r ∧
    (r < H.columns.length → ¬q < lead (R5TRSplit.source H r)) ∧
    (l < i → i < r → q < lead (R5TRSplit.source H i)) := by
  have u (t) : t ∈ exits H l q ↔ t < H.columns.length ∧ l < t ∧
      lead (R5TRSplit.source H t) ≤ q := by simp [exits]
  have sort : (exits H l q).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  unfold boundary
  cases h : exits H l q with
  | nil =>
    refine ⟨v,lt_irrefl _,fun e => (lt_irrefl _ e).elim,fun a b => ?_⟩
    by_contra! t
    have m := (u i).mpr ⟨b,a,t⟩
    rw [h] at m; contradiction
  | cons r rs =>
    obtain ⟨b,a,c⟩ := (u r).mp (by rw [h]; simp)
    refine ⟨a,not_lt.mpr b.le,fun _ => not_lt.mpr c,fun w j => ?_⟩
    by_contra! t
    have m := (u i).mpr ⟨j.trans b,w,t⟩
    rw [h,List.mem_cons] at m
    rw [h,List.pairwise_cons] at sort
    exact j.not_ge (m.elim (fun e => e.ge) (fun e => (sort.1 i e).le))

section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (R : RawModel P)
abbrev levelAt (x a : N) := program pr_level R (R.pair x a)
abbrev untilAt (H l q : N) := program pr_boundary R (R.pair H (R.pair l q))
abbrev trunk (x a : N) := part R (levelAt R x a) (R.S (R.right a))
  (untilAt R (levelAt R x a) (R.right a) (parentAt R (levelAt R x a) (R.right a)))

def Fence (H l q i : N) :=
  let r := untilAt R H l q
  l < width R H → l < r ∧ ¬width R H < r ∧
    (r < width R H → ¬q < parentAt R H r) ∧ (l < i → i < r → q < parentAt R H i)
end
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)

theorem fenceAt (facts : Facts M) (H l q i : M.N) : Fence R H l q i := by
  have t := transfer facts R (P:=fun B z => Fence B (B.left z) (B.left (B.right z))
      (B.left (B.right (B.right z))) (B.right (B.right (B.right z))))
    (by unfold Fence; dsimp only; track_pr) (by
      intro z
      unfold Fence untilAt width parentAt readCol
      action_std
      exact fence _ _ _ _) (R.pair H (R.pair l (R.pair q i)))
  simp only [R.left_pair,R.right_pair] at t
  exact t

theorem located (facts : Facts M) {x a c : M.N}
    (h : program pr_column R (R.pair x a) = R.S c) :
    R.right a < width R (levelAt R x a) ∧ readCol R (levelAt R x a) (R.right a) = c := by
  have t := transfer facts R (P:=fun B z =>
    let x := B.left z
    let a := B.left (B.right z)
    let c := B.right (B.right z)
    program pr_column B (B.pair x a) = B.S c →
      B.right a < width B (levelAt B x a) ∧ readCol B (levelAt B x a) (B.right a) = c)
    (by dsimp only; track_pr) (by
      intro z
      dsimp only [width,levelAt,readCol]
      action_std
      rw [some_iff,unpair (α:=Route) (β:=ℕ)]
      simp only [column,ofNat_nat]
      intro g
      obtain ⟨H,e,k⟩ := Option.bind_eq_some_iff.mp g
      simp only [e,Option.getD_some]
      exact ⟨(List.getElem?_eq_some_iff.mp k).choose,by rw [k,Option.getD_some,encode_ofNat]⟩)
    (R.pair x (R.pair a c))
  simp only [R.left_pair,R.right_pair] at t
  exact t h
end
end R5TRLastWord
