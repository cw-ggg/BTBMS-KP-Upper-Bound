import R5TRAbsentBodyGrade
import R5TRAdvance
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 3600
namespace R5TRAbsentBody
open R5TRTrack
open R4Validity (enc col)
noncomputable section
section
open BTBMS BTBMS.Scan
open R5TRTerminal (cursor_spec)
local notation "cut" => R5TRTerminal.cursor

theorem gateStd {E : Forest} (v : IsStd E) {t a : Addr} {c d : TBMS.Native.Column}
    {k h g : ℕ} {J : TBMS.Native.Expr}
    (src : column (enc E) t = some c) (dst : column (enc E) a = some d)
    (inside : (EntryAddr.mk (address a) h).Contains (address t))
    (ret : slot (enc E) (t,k) = some (number a + 1,J)) (atCut : cut g c.entries ≤ k) :
    cut (g+1) d.entries < d.entries.length := by
  obtain ⟨C,src',rfl⟩ := Option.map_eq_some_iff.mp ((column_enc E t).symm.trans src)
  obtain ⟨D,dst',rfl⟩ := Option.map_eq_some_iff.mp ((column_enc E a).symm.trans dst)
  simp only [slot,src,Option.bind_some,R4Validity.entries,List.getElem?_map] at ret
  obtain ⟨⟨p,K⟩,get,eq⟩ := Option.map_eq_some_iff.mp ret
  have peq : p = number a := Nat.succ.inj (congrArg Prod.fst eq)
  subst p
  have parent : (parents E (address t))[k]? = some (number a) := by simp [parents,src',get]
  have mem := mem_entryAddrs_of_contains (mem_colAddrs_of_parents parent) inside
  rw [Tree.mem_entryAddrs_iff,Option.isSome_iff_exists] at mem
  obtain ⟨⟨u,H⟩,host⟩ := mem
  have atH : D[h]? = some (u,H) := by simpa [Tree.entryAt,dst'] using host
  rcases (R5TRTerminal.cursor_spec g (col C).entries).1 with done|⟨e,a₀,high⟩
  · rw [done,R4Validity.entries,List.length_map] at atCut
    exact ((List.getElem?_eq_some_iff.mp get).1.not_ge atCut).elim
  conv at a₀ => lhs; arg 1; rw [R4Validity.entries]
  rw [List.getElem?_map] at a₀
  obtain ⟨⟨b,B⟩,atB,rfl⟩ := Option.map_eq_some_iff.mp a₀
  have entry : E.entryAt ⟨address t,cut g (col C).entries⟩ = some (b,B) := by
    simpa [Tree.entryAt,src'] using atB
  have low := prefix_grade v host inside parent atCut entry
  change ¬R5TRRank.grade (enc B) < g at high
  rw [R5TRRank.grade_enc] at high
  have len : h < (col D).entries.length := by
    rw [R4Validity.entries,List.length_map]; exact (List.getElem?_eq_some_iff.mp atH).1
  by_contra! bad
  have read : (col D).entries[h]? = some (R4Validity.cell (u,H)) := by
    rw [R4Validity.entries,List.getElem?_map,atH]; rfl
  have small := (R5TRTerminal.cursor_spec (g+1) (col D).entries).2 _ _ (len.trans_le bad) read
  change R5TRRank.grade (enc H) < g+1 at small
  rw [R5TRRank.grade_enc] at small
  omega
end

open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5UpperKernel (weak_test)
open R5TRAlignment
section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Gate (x t c k a d h g J : N) :=
  program pr_column R (R.pair x t) = R.S c → program pr_column R (R.pair x a) = R.S d →
  InHeight R (R.pair a h) t → cell R x t k (R.S (program pr_number R a)) J →
  ¬k < program R5TRTerminal.pr_cursor R (R.pair c g) →
    program R5TRTerminal.pr_cursor R (R.pair d (R.S g)) < program pr_count R d
end

theorem gateU {E : BTBMS.Forest} (v : BTBMS.IsStd E) (t c k a d h g J : ℕ) :
    Gate U (encode (enc E)) t c k a d h g J := by
  unfold Gate InHeight cell
  simp only [program_std,pair_std,prod_std,succ_std,ofNat_encode,ofNat_nat,encode_nat,some_iff,contains]
  exact fun s z i r l => gateStd v s z i r (not_lt.mp l)

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

/-- 若包含于母槽的列在本级入口以后的某槽返回母址，母列到下一级入口仍未耗尽。 -/
theorem gate (facts : Facts M) {x t c k a d h g J : M.N} (valid : Valid R x)
    (src : program pr_column R (R.pair x t) = R.S c)
    (dst : program pr_column R (R.pair x a) = R.S d)
    (inside : InHeight R (R.pair a h) t) (ret : cell R x t k (R.S (program pr_number R a)) J)
    (lo : R5TRTerminal.pos R c g ≤ k) : R5TRTerminal.pos R d (R.S g) < program pr_count R d := by
  obtain ⟨b,u,rfl⟩ := valid
  let z := Raw.PR.id.left.left.left.left
  have law := (z.rel z weak_test.1).imp (show Raw.PRPred (fun B w =>
    let i := B.left (B.left (B.left w))
    let j := B.right (B.left (B.left w))
    let k := B.left (B.right (B.left w))
    let l := B.right (B.right (B.left w))
    Gate B (program state_pr B (B.left i)) (B.right i) (B.left j) (B.right j)
      (B.left k) (B.right k) (B.left l) (B.right l) (B.right w)) from by
        dsimp only; unfold Gate InHeight cell; track_pr)
  have test := transfer facts R law (by
    intro w
    simp only [weak_test.exact]
    rintro ⟨E,_,he,_,_⟩
    rw [program_std,ofNat_nat,encode_nat,readState he]
    exact gateU ((R4Forest.Histories.represented _).mpr ⟨_,he⟩) _ _ _ _ _ _ _ _)
    (R.pair (R.pair (R.pair (R.pair b t) (R.pair c k)) (R.pair (R.pair a d) (R.pair h g))) J)
  simp only [R.left_pair,R.right_pair] at test
  exact test u src dst inside ret (not_lt.mpr lo)
end
end R5TRAbsentBody
