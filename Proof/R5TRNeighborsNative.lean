import R5TRNeighborsBlock
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRNeighbors
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open R4Validity (enc)
open BTBMS.Scan (parents)
open BTBMS (IsStd)
open BTBMS.Closure (std_inL num_heightPath condI_col_D7)
open Native (atCol)

theorem oldHead {E H : BTBMS.Forest} {e : BTBMS.EntryAddr} (v : IsStd E) (hs : E.heightAt e = some H)
    {i : ℕ} (h : i < (enc H).columns.length) :
    ∃ q, (parents E (atCol e i))[0]? = some q ∧ lead (source (enc H) i) = q+1 ∧ e.col.num 0 ≤ q := by
  rw [R4Validity.columns,List.length_map] at h
  have col : E.colAt (atCol e i) = some H.cols[i] := by
    rw [BTBMS.Tree.colAt,BTBMS.Tree.forestAt_heightPath,hs]; exact List.getElem?_eq_getElem h
  obtain ⟨q,F,rest,eq,u⟩ := condI_col_D7 (std_inL v).2.1 col
  refine ⟨q,by rw [BTBMS.Scan.parents,col,eq]; rfl,?_,u⟩
  rw [source,R4Validity.columns,List.getElem?_map,List.getElem?_eq_getElem h,eq]
  simp only [lead,Option.map_some,Option.getD_some,R4Validity.entries,List.map_cons]
  rfl

theorem cutEnc (H : BTBMS.Forest) (l r : ℕ) : portion (enc H) l r = enc (Native.segment H l r) := by
  rw [portion,R4Validity.columns,Native.segment,R4Validity.enc_node,List.map_drop,List.map_take]

theorem decreasing {E : BTBMS.Forest} {a : R5TRTrack.Addr} {j k i : ℕ} {H : Expr}
    (std : IsStd E) (src : slot (enc E) (a,j) = some (k,H)) (lt : i+1 < (starts (number a+1) H).length) :
    let pos := place (number a+1) H
    ¬ ExprLt (TBMSY.BTBMS.NER.Raw.raise (number a+1+pos i+1) (pos (i+1)-pos i)
        (portion H (pos i) (pos (i+1)))) (portion H (pos (i+1)) (pos (i+1+1))) := by
  rw [slot_enc,Option.map_eq_some_iff] at src
  obtain ⟨⟨p,F⟩,he,h⟩ := src
  change (p+1,enc F) = _ at h
  cases h
  let e : BTBMS.EntryAddr := ⟨address a,j⟩
  have hs : E.heightAt e = some F := by rw [BTBMS.Tree.heightAt,he]; rfl
  let pos := place (number a + 1) (enc F)
  have head (t) (b : t < (starts (number a+1) (enc F)).length) :
      (parents E (atCol e (pos t)))[0]? = some (e.col.num 0) := by
    obtain ⟨q,z,g,_⟩ := oldHead std hs (marked b).1
    exact (congrArg some (Nat.succ.inj (g.symm.trans (marked b).2))) ▸ z
  have innerAt (t j) (u : pos t < j) (w : j < pos (t+1)) :
      ∃ q, (parents E (atCol e j))[0]? = some q ∧ e.col.num 0 < q := by
    have lim : j < (enc F).columns.length := by
      by_cases l : t+1 < (starts (number a+1) (enc F)).length
      · exact w.trans (marked l).1
      exact w.trans_eq (out (not_lt.mp l))
    obtain ⟨q,z,g,b⟩ := oldHead std hs lim
    exact ⟨q,z,lt_of_le_of_ne b fun v => inner u w (g.trans (congrArg Nat.succ v.symm))⟩
  have low := Nat.lt_of_succ_lt lt
  have high := (marked lt).1
  rw [R4Validity.columns,List.length_map] at high
  have le := Native.block std hs (increasing low (Nat.lt_succ_self _)) high (head _ low) (head _ lt)
    (innerAt i) (innerAt (i+1))
  rw [atCol,num_heightPath] at le
  dsimp only
  rw [cutEnc,cutEnc,R4Validity.raise_enc,R4Validity.lt_iff]
  exact not_lt.mpr le
end
end R5TRNeighbors
