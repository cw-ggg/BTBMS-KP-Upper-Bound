import R5TRSplitScan
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 3000
namespace R5TRSplit
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5UpperKernel (weakIndex weak_test)
open BTBMS.Scan (firstParent_host)
open R4Validity (enc col)

theorem native {E : BTBMS.Forest} (v : BTBMS.Scan.InL E) {a : R5TRTrack.Addr} {j k : ℕ} {H : Expr}
    (h : slot (enc E) (a,j) = some (k,H)) {i : ℕ} (l : i < H.columns.length) :
    lead (source H 0) = number a + 1 ∧ ¬lead (source H i) < number a + 1 := by
  rw [slot_enc,Option.map_eq_some_iff] at h
  obtain ⟨⟨p,F⟩,e,y⟩ := h
  change (p+1,enc F) = _ at y
  cases y
  have mem : (⟨address a,j⟩ : BTBMS.EntryAddr) ∈ E.entryAddrs :=
    (BTBMS.Tree.mem_entryAddrs_iff _ _).mpr (by rw [e]; rfl)
  have ne : F ≠ BTBMS.Tree.empty := by
    rintro rfl
    rw [R4Validity.enc_empty] at l
    exact Nat.not_lt_zero _ l
  obtain ⟨H₀,rest,eq⟩ := firstParent_host v.1 v.2.1 mem
    (show E.heightAt ⟨address a,j⟩ = some F by rw [BTBMS.Tree.heightAt,e]; rfl) ne
  rw [R4Validity.columns,List.length_map] at l
  obtain ⟨q,B,tail,d,u⟩ := v.2.1 _ mem _ _ e ne _ (List.getElem_mem l)
  rw [List.head?_eq_getElem?] at eq
  simp only [source,R4Validity.columns,List.getElem?_map,eq,List.getElem?_eq_getElem l,d,
    Option.map_some,Option.getD_some,lead,R4Validity.entries,List.map_cons,List.head?_cons,
    R4Validity.cell,number]
  exact ⟨trivial,not_lt.mpr (Nat.succ_le_succ u)⟩

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

abbrev owner (a : N) := R.S (program pr_number R a)
abbrev total (r H : N) := program pr_total R (R.pair r H)
abbrev startAt (r H i : N) := program pr_place R (R.pair (R.pair r H) i)
abbrev width (H : N) := program R5TRTrack.pr_width R H
abbrev readCol (H i : N) := program pr_source R (R.pair H i)
abbrev parentAt (H i : N) := program pr_lead R (readCol R H i)

def Laws (r H i j : N) :=
  (i < total R r H → startAt R r H i < width R H ∧
    parentAt R H (startAt R r H i) = r ∧
    (i < j → startAt R r H i < startAt R r H j)) ∧
  (¬i < total R r H → startAt R r H i = width R H) ∧
  (startAt R r H i < j → j < startAt R r H (R.S i) → ¬parentAt R H j = r)

def Inside (r H i j : N) := i < total R r H ∧ ¬j < startAt R r H i ∧ j < startAt R r H (R.S i)
end

variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)

theorem laws (facts : Facts M) (r H i j : M.N) : Laws R r H i j := by
  have tr := transfer facts R (P:=fun B z => Laws B (B.left z) (B.left (B.right z))
    (B.left (B.right (B.right z))) (B.right (B.right (B.right z))))
    (by unfold Laws; track_pr) (by
      intro z
      unfold Laws total startAt width parentAt readCol
      action_std
      exact ⟨fun h => ⟨(marked h).1,(marked h).2,increasing h⟩,fun h => out (not_lt.mp h),inner⟩)
    (R.pair r (R.pair H (R.pair i j)))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

theorem nativeAt (facts : Facts M) {x a j k H i : M.N} (v : Valid R x) (h : cell R x a j k H)
    (l : i < width R H) : parentAt R H R.zero = owner R a ∧ ¬parentAt R H i < owner R a := by
  obtain ⟨b,w,rfl⟩ := v
  let t := Raw.PR.id.left
  let u := Raw.PR.id.right
  let p := u.left.left
  let q := u.left.right
  let y := u.right.left.left
  let z := u.right.left.right
  let m := ((program_pr pr_number).comp p).succ
  let read := fun {f : Raw.Func} (i : Raw.PR f) => (program_pr pr_lead).comp
    ((program_pr pr_source).comp (z.pair i))
  have law := (t.rel t weak_test.1).imp ((((program_pr pr_slot).comp
    (((program_pr state_pr).comp t).pair (p.pair q))).eq (y.pair z).succ).imp
      ((u.right.right.lt ((program_pr R5TRTrack.pr_width).comp z)).imp
        (((read Raw.PR.zero).eq m).and (((read u.right.right).lt m).neg))))
  have tr := transfer facts R law (by
    intro d
    simp only [weak_test.exact]
    action_std
    rintro ⟨E,_,e,_,_⟩
    rw [readState e,ofNat_encode,some_iff,prod_std,ofNat_nat]
    intro is ok
    exact native (BTBMS.Closure.std_inL ((R4Forest.Histories.represented _).mpr ⟨_,e⟩)) is ok)
    (R.pair b (R.pair (R.pair a j) (R.pair (R.pair k H) i)))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr w h l

variable {R}

theorem cover (facts : Facts M) {x a j k H u : M.N} (v : Valid R x) (h : cell R x a j k H)
    (l : u < width R H) : ∃! i, Inside R (owner R a) H i u := by
  have e := (nativeAt R facts v h l).1
  generalize owner R a = r at e ⊢
  have tr := transferEx facts R (P:=fun B z =>
      let t := B.left z
      let b := B.left t
      let c := B.left (B.right t)
      let d := B.right (B.right t)
      d < width B c → parentAt B c B.zero = b → Inside B b c (B.right z) d)
    (by dsimp only; unfold Inside; track_pr) (by
      intro z
      simp only [Inside,width,parentAt,readCol,startAt,total]
      action_std
      simp only [lPair,rPair]
      by_cases t : U.right (U.right z) < (ofNat Expr (U.left (U.right z))).columns.length ∧
        lead (source (ofNat Expr (U.left (U.right z))) 0) = U.left z
      · obtain ⟨i,b⟩ := locate t.1 t.2
        exact ⟨i,fun _ _ => b⟩
      exact ⟨0,fun f g => (t ⟨f,g⟩).elim⟩) (R.pair r (R.pair H u))
  obtain ⟨i,t⟩ := tr
  simp only [R.left_pair,R.right_pair] at t
  have b := t l e
  have no {i j} (f : Inside R r H i u) (g : Inside R r H j u) (ij : i < j) : False := by
    have z : R.S i ≤ j := by rw [R.s]; exact (R.M.next _ _).mpr ij
    rcases z.eq_or_lt with rfl|w
    · exact g.2.1 f.2.2
    exact g.2.1 (f.2.2.trans (((laws R facts r H _ _).1 (w.trans g.1)).2.2 w))
  exact ⟨i,b,fun _ c => le_antisymm (not_lt.mp (no b c)) (not_lt.mp (no c b))⟩

end
end R5TRSplit
