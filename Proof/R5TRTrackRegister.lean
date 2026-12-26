import R5TRTrackAddress
set_option maxHeartbeats 1700000
set_option autoImplicit false
namespace R5TRTrack
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open Primrec (fst snd const)
open R5UpperKernel (weak_test weakIndex)
open TBMSY.BTBMS.NER.Raw (retain)
noncomputable section

theorem some_iff {α : Type} [Denumerable α] (o : Option α) (k : ℕ) :
    encode o = Nat.succ k ↔ o = some (ofNat α k) := by
  rw [← encode_injective.eq_iff (f := encode) (a := o) (b := some (ofNat α k)),
    encode_some, encode_ofNat]

theorem lPair (x y) : U.left (Nat.pair x y) = x := U.left_pair x y
theorem rPair (x y) : U.right (Nat.pair x y) = y := U.right_pair x y

theorem parent {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) {x a j k h : M.N} (v : Valid R x)
    (e : program pr_slot R (R.pair x (R.pair a j)) = R.S (R.pair k h)) :
    ∃ q b c, k = R.S q ∧ program pr_resolve R (R.pair a q) = R.S b ∧
      program pr_number R b = q ∧ program pr_number R b < program pr_number R a ∧
      program pr_column R (R.pair x b) = R.S c := by
  obtain ⟨i,hi,rfl⟩ := v
  let u := Raw.PR.id.left
  let w := Raw.PR.id.right
  let t := u.left
  let f := (program_pr state_pr).comp t
  let s := u.right.left
  let d := u.right.right
  let q := w.left
  let b := w.right.left
  let c := w.right.right
  have nb := (program_pr pr_number).comp b
  have law := (t.rel t weak_test.1).imp ((((program_pr pr_slot).comp (f.pair s)).eq d.succ).imp
    ((d.left.eq q.succ).and ((((program_pr pr_resolve).comp (s.left.pair q)).eq b.succ).and
      ((nb.eq q).and ((nb.lt ((program_pr pr_number).comp s.left)).and
        (((program_pr pr_column).comp (f.pair b)).eq c.succ))))))
  have tr := transferEx facts R law (by
    intro z
    by_cases l : weak (U.left z) (U.left z)
    · obtain ⟨E,_,he,_,_⟩ := l
      have vis := (BTBMS.Closure.std_inL ((R4Forest.Histories.represented _).mpr ⟨_,he⟩)).1
      let r := U.left (U.right z)
      let y := U.right (U.right z)
      have aux : ∃ q b c : ℕ, slot (R4Validity.enc E) (ofNat Slot r) = some (ofNat Entry y) →
          U.left y = q+1 ∧ resolve (ofNat Addr (U.left r)) q = some (ofNat Addr b) ∧
          number (ofNat Addr b) = q ∧ number (ofNat Addr b) < number (ofNat Addr (U.left r)) ∧
          column (R4Validity.enc E) (ofNat Addr b) = some (ofNat Column c) := by
        by_cases ok : slot (R4Validity.enc E) (ofNat Slot r) = some (ofNat Entry y)
        · have un {α β : Type} [Denumerable α] [Denumerable β] (n : ℕ) :
              ofNat (α × β) n = (ofNat α (U.left n),ofNat β (U.right n)) := by
            rw [←prod_std,←pair_std,U.pair_unpair]
          rw [un r,un y,ofNat_nat] at ok
          obtain ⟨p,o,d',h₁,h₂,h₃,h₄,h₅⟩ := true_parent vis _ ok
          refine ⟨p,encode o,encode d',fun _ => ?_⟩
          simp only [ofNat_encode]; exact ⟨h₁,h₂,h₃,h₄,h₅⟩
        exact ⟨0,0,0,fun e => (ok e).elim⟩
      obtain ⟨p,o,c',g⟩ := aux
      refine ⟨U.pair p (U.pair o c'),?_⟩
      simp only [weak_test.exact]
      track_std
      simp only [lPair,rPair,encode_nat,readState he,ofNat_encode,some_iff]
      exact fun _ => g
    refine ⟨0,?_⟩
    simp only [lPair,weak_test.exact]
    exact fun h => (l h).elim) (R.pair i (R.pair (R.pair a j) (R.pair k h)))
  obtain ⟨p,hp⟩ := tr
  simp only [R.left_pair,R.right_pair] at hp
  exact ⟨_,_,_,hp hi e⟩

/-- The one-empty-key query on the actual row, before any renaming. -/
def cut (c : Column) := retain 0 0 c.entries [(0,.nil)]

def skip (c : Column) : ℕ :=
  if c.entries.head?.map Prod.snd = some .nil then 1 else 0

theorem pr_cut : Primrec cut := R5KProgram.pr_retain.comp
  ((const (0,0)).pair (pr_entries.pair (const [(0,Expr.nil)])))

theorem pr_skip : Primrec skip := Primrec.ite (Primrec.eq.comp
  (Primrec.option_map (Primrec.list_head?.comp pr_entries) (.mk (snd.comp snd)))
  (const (some Expr.nil))) (const 1) (const 0)

theorem cut_drop (c : Column) : cut c = c.entries.drop (skip c) := by
  unfold cut skip
  cases c.entries with
  | nil => rw [retain]; rfl
  | cons a l =>
    obtain ⟨p,_|⟨b,d⟩⟩ := a
    · rw [retain]
      change retain 0 0 l [] = l
      cases l <;> rw [retain]
    · have gt : TBMS.Native.cmp (TBMSY.BTBMS.NER.Raw.raise 0 0 (b.snoc d)) .nil = .gt := by
        rw [TBMS.Native.cmp,expr_comparators,TBMSY.BTBMS.NER.Raw.raised_columns,Expr.columns,Expr.columns]
        cases b.columns <;> rfl
      rw [retain,gt]
      simp only [retain, List.head?_cons,Option.map_some,Option.some.injEq,reduceCtorEq,if_false,
        List.drop_zero]

theorem pr_drop : Primrec (fun z : ℕ × List Entry => z.2.drop z.1) :=
  Primrec.list_drop.comp fst snd

theorem pr_first : Primrec (fun z : List Entry => z.head?) := Primrec.list_head?

theorem pr_rAt : Primrec (fun z : List Entry × ℕ => z.1[z.2]?) :=
  Primrec.list_getElem?.comp fst snd

theorem pr_height : Primrec (fun c : Column => c.entries.head?.map Prod.snd) :=
  Primrec.option_map (Primrec.list_head?.comp pr_entries) (.mk (snd.comp snd))

section Internal
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def FirstLaw (c : N) :=
  let n := program pr_skip R c
  let l := program pr_entries R c
  let t := program pr_cut R c
  (program pr_height R c = R.S R.zero → n = R.S R.zero) ∧
  (¬program pr_height R c = R.S R.zero → n = R.zero) ∧
  t = program pr_drop R (R.pair n l) ∧
  program pr_first R t = program pr_rAt R (R.pair l n)

def Link (x a b : N) := ∃ c k h q,
  program pr_column R (R.pair x a) = R.S c ∧
  program pr_first R (program pr_cut R c) = R.S (R.pair k h) ∧
  k = R.S q ∧ program pr_resolve R (R.pair a q) = R.S b
end Internal

variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)

theorem firstLaw (facts : Facts M) : ∀ c, FirstLaw R c := by
  apply transfer facts R (P := fun B c => FirstLaw B c)
  · unfold FirstLaw; track_pr
  intro c
  unfold FirstLaw
  dsimp only
  track_std
  simp only [some_iff,expr_zero,encode_nat,cut_drop,List.head?_drop]
  exact ⟨fun h => if_pos h,fun h => if_neg h,trivial,trivial⟩

theorem slot_of_column (facts : Facts M) {x a c : M.N}
    (h : program pr_column R (R.pair x a) = R.S c) (j : M.N) :
    program pr_slot R (R.pair x (R.pair a j)) =
      program pr_rAt R (R.pair (program pr_entries R c) j) := by
  let i := Raw.PR.id.left
  let w := Raw.PR.id.right
  have law := (((program_pr pr_column).comp i).eq w.left.succ).imp
    (((program_pr pr_slot).comp (i.left.pair (i.right.pair w.right))).eq
      ((program_pr pr_rAt).comp (((program_pr pr_entries).comp w.left).pair w.right)))
  have t := transfer facts R law (by
    intro z
    have eq (k) : ofNat (Expr × Addr) k = (ofNat Expr (U.left k),ofNat Addr (U.right k)) := by
      rw [←prod_std,←pair_std,U.pair_unpair]
    track_std
    simp only [eq,some_iff]
    intro e
    rw [slot,e]; rfl) (R.pair (R.pair x a) (R.pair c j))
  simp only [R.left_pair,R.right_pair] at t
  exact t h

theorem register (facts : Facts M) {x a c k h : M.N} (v : Valid R x)
    (hc : program pr_column R (R.pair x a) = R.S c)
    (he : program pr_first R (program pr_cut R c) = R.S (R.pair k h)) :
    ∃ b d, Link R x a b ∧ program pr_column R (R.pair x b) = R.S d ∧
      k = R.S (program pr_number R b) ∧ program pr_number R b < program pr_number R a := by
  have hs := slot_of_column R facts hc (program pr_skip R c)
  rw [←(firstLaw R facts c).2.2.2,he] at hs
  obtain ⟨q,b,d,eq,hr,hn,l,r⟩ := parent R facts v hs
  exact ⟨b,d,⟨c,k,h,q,hc,he,eq,hr⟩,r,hn.symm ▸ eq,l⟩

end
end R5TRTrack
