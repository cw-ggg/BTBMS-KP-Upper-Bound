import R5TRSplitIntervals
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRSplit
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc col)
open R5TRPropagate (entry)

theorem pr_answer : Primrec (fun c : Column => (cut c).head?.getD (0,.nil)) :=
  Primrec.option_getD.comp (Primrec.list_head?.comp pr_cut) (const _)

theorem pr_highest : Primrec (fun c : Column => (c.entries.head?.getD (0,.nil)).2) :=
  snd.comp (Primrec.option_getD.comp (Primrec.list_head?.comp pr_entries) (const (0,Expr.nil)))

theorem lesser {E : BTBMS.Forest} (v : BTBMS.Scan.InL E) {b : R5TRTrack.Addr} {c : Column}
    (h : column (enc E) b = some c) : ¬lead c < ((cut c).head?.getD (0,.nil)).1 := by
  rw [column_enc,Option.map_eq_some_iff] at h
  obtain ⟨C,u,rfl⟩ := h
  have mem := (BTBMS.Tree.mem_colAddrs_iff _ _).mpr (by rw [u]; rfl)
  rw [cut_drop,skip,lead,R4Validity.entries]
  match C with
  | [] => simp
  | [a] => simp only [List.map_cons,List.map_nil]; split <;> simp
  | a :: d :: t =>
    have rel := v.2.2.1 _ mem 0 a d (by rw [u]; rfl) (by rw [u]; rfl)
    have le : d.1 ≤ a.1 := rel.elim (fun l => l.le) (fun e => e.1.le)
    simp only [List.map_cons]
    split
    · exact not_lt.mpr (Nat.succ_le_succ le)
    exact lt_irrefl _

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

abbrev answer (c : N) := program pr_answer R c
abbrev top (c : N) := program pr_highest R c
abbrev child (a j i : N) := R.pair (program pr_heightPath R (R.pair a j)) i

def Head (c r : N) := entry R c R.zero = R.S (R.pair r (top R c)) ∧
  (¬top R c = R.zero → program pr_skip R c = R.zero ∧ answer R c = R.pair r (top R c)) ∧
  (top R c = R.zero → program pr_skip R c = R.S R.zero) ∧
  ((program pr_cut R c = R.zero ∧ program pr_count R c = R.S R.zero ∧ top R c = R.zero) ∨
    program pr_first R (program pr_cut R c) = R.S (answer R c))
end

variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)

theorem head (facts : Facts M) {c r : M.N} (h : program pr_lead R c = R.S r) :
    Head R c (R.S r) := by
  have tr := transfer facts R (P:=fun B z => program pr_lead B (B.left z) = B.S (B.right z) →
      Head B (B.left z) (B.S (B.right z)))
    (by unfold Head; track_pr) (by
      intro z
      unfold Head entry top answer
      action_std
      simp only [lead,cut_drop,skip]
      cases (ofNat Column (U.left z)).entries with
      | nil => simp
      | cons e l =>
        obtain ⟨k,_|⟨x,d⟩⟩ := e
        · cases l <;> simp [encode_some,show encode Expr.nil = 0 from rfl]
        simp [encode_some,R5TRTrack.expr_code]) (R.pair c r)
  simp only [R.left_pair,R.right_pair] at tr
  exact tr h

theorem bounded (facts : Facts M) {x b c : M.N} (v : Valid R x)
    (hc : program pr_column R (R.pair x b) = R.S c) :
    ¬program pr_lead R c < R.left (answer R c) := by
  obtain ⟨i,w,rfl⟩ := v
  have t := Raw.PR.id.left
  have u := Raw.PR.id.right.left
  have r := Raw.PR.id.right.right
  have law := (t.rel t weak_test.1).imp ((((program_pr pr_column).comp
    (((program_pr state_pr).comp t).pair u)).eq r.succ).imp
      (((program_pr pr_lead).comp r).lt (((program_pr pr_answer).comp r).left)).neg)
  have tr := transfer facts R law (by
    intro d
    simp only [weak_test.exact]
    action_std
    rintro ⟨E,_,e,_,_⟩
    rw [readState e,ofNat_encode,some_iff]
    intro g
    have code (e : Entry) : U.left (encode e) = e.1 := lPair _ (encode e.2)
    rw [code]
    exact lesser (BTBMS.Closure.std_inL ((R4Forest.Histories.represented _).mpr ⟨_,e⟩)) g)
    (R.pair i (R.pair b c))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr w hc

theorem realCol (facts : Facts M) {x a j k H i : M.N} (h : cell R x a j k H)
    (l : i < width R H) : InHeight R (R.pair a j) (child R a j i) ∧
    program pr_column R (R.pair x (child R a j i)) = R.S (readCol R H i) := by
  let z := Raw.PR.id.left
  let s := z.right
  let u := Raw.PR.id.right.left
  let t := Raw.PR.id.right.right
  let p := (program_pr pr_heightPath).comp s
  let d := p.pair t
  have law := (((program_pr pr_slot).comp z).eq u.succ).imp
    ((t.lt ((program_pr R5TRTrack.pr_width).comp u.right)).imp
    ((p.eq ((program_pr pr_slice).comp (s.pair d))).and
      (((program_pr pr_column).comp (z.left.pair d)).eq
        (((program_pr pr_source).comp (u.right.pair t)).succ))))
  have tr := transfer facts R law (by
    intro i
    action_std
    rw [some_iff,unpair (α:=Expr) (β:=Slot),unpair (α:=ℕ) (β:=Expr)]
    intro e l
    refine ⟨by rw [List.take_length],?_⟩
    simp only [column,heightPath,deep,e,Option.map_some,Option.bind_some,
      List.getElem?_eq_getElem l,Option.getD_some,encode_some])
    (R.pair (R.pair x (R.pair a j)) (R.pair (R.pair k H) i))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr h l
end
end R5TRSplit
