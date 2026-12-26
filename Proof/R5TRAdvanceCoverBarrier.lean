import R5TRAdvanceCoverRoute
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 3400
namespace R5TRAdvanceCover
open BTBMS BTBMS.Scan BTBMS.Closure R5TRTrack R5TRPhysicalCover
open R5TRAdvance.Native
open R4Validity (enc col)
open R5TRNest (res)
open Encodable Denumerable
open scoped R5WCode R5KProgram
open TBMSY.BTBMS.NER.Raw (retain fs)
noncomputable section
variable {E : Forest} {t a m : Addr} {n r j h : ℕ}
local notation "Q" => cutQuery (actualKeys E (address t)) n
local notation "cur" => Scan.cursor (actualKeys E (address a)) Q
local notation "K" => litCap E (address t) n (number a)
variable {C : TBMS.Native.Column}

/-- 完整实际前缀的物理路径到达包含原列的地址时，原根和截帽根
均未消费容器。两根此前的列相同，所以扫描位置相同。 -/
theorem stable (v : IsStd E) (up : IsUpward E (address t) n (number a)) (pos : 0 < n)
    (hk : n ≤ (parents E (address t)).length)
    (vis : number a < number t) (src : column (enc E) t = some C)
    (inc : heightPath (a,h) <+: t.1)
    (way : Scan.Path E (actualKeys E) (address t) Q (cutStart E (address t) n) (number a)) :
    probe ((enc E,a),(C,n),number t) ≠ 0 ∧
    probe ((enc K,a),(C,n),number t) = probe ((enc E,a),(C,n),number t) ∧
    ∃ i Y, fs (enc K) i = some (enc Y) ∧ E < Y := by
  obtain ⟨⟨sd,rd,sdEq,root,kernel,_⟩,_,i,Y,_,lt,out⟩ := physical v up pos hk vis way
  obtain ⟨L,cellT,rfl⟩ := Option.map_eq_some_iff.mp ((column_enc E t).symm.trans src)
  obtain ⟨tail,route⟩ := inc
  change a.1 ++ [(a.2,h)] ++ tail = t.1 at route
  rw [List.append_assoc,List.singleton_append] at route
  obtain ⟨D,q,H,cellA,atH,_,capA⟩ := colAt_litCap_container cellT (π:=a.1) (a:=a.2)
    (e:=h) (rest:=tail) route.symm n (number a)
  have len : (D.take h).length = h := by
    rw [List.length_take,min_eq_left (List.getElem?_eq_some_iff.mp atH).1.le]
  have contain : (EntryAddr.mk (address a) h).Contains (address t) := by
    refine ⟨tail,?_⟩; rw [EntryAddr.heightPath,address,address]; dsimp; simp [route]
  have before : cur ≤ h := by
    have mem := mem_colAddrs_of_upward up
    have he := mem_entryAddrs_of_contains mem contain
    have hL := std_inL v
    have bar := cut_barrier hL.1 hL.2.2.2.1 hL.2.2.2.2 he mem contain hk way
    rw [boundary_eq_cutQuery] at bar
    exact cursor_le_of_lt_cutQuery (cutQuery_noninc _ _) (by rw [length_actualKeys]; exact idx_lt_of_mem_entryAddrs he) bar
  have orig : probe ((enc E,a),(col L,n),number t) = cur+1 := by
    apply readProbe (t:=t) _ vis.le
    · rw [rowEq,show address a = ⟨a.1,a.2⟩ from rfl,cellA,Option.getD_some,List.length_map]
      exact before.trans_lt (List.getElem?_eq_some_iff.mp atH).1
    rw [rowEq,cellT,Option.getD_some,R4Validity.entries]
  have stop := stopData_litCap up
  have found := (rootData_spec stop root).1
  have seen : (address t).resolve 0 (number a) = some (address a) := by
    obtain ⟨π,a₁⟩ := a
    obtain ⟨ρ,t₁⟩ := t
    dsimp only at route
    subst ρ
    exact R5TRCapStep.visible
  have eq : rd.col = address a := Option.some.inj (found.symm.trans seen)
  have own : rd.owner = true := by
    apply (rootData_owner_iff stop root).mpr
    rw [eq,show address a = ⟨a.1,a.2⟩ from rfl,capA,Option.getD_some]
    exact ⟨h,contain,by rw [List.length_append,len]; rfl⟩
  have done := kernel own
  rw [unconsumed,rootCol,eq,show address a = ⟨a.1,a.2⟩ from rfl,capA,Option.getD_some] at done
  have bound : rd.cursor ≤ h := by
    by_contra! bad
    exact done (List.drop_eq_nil_of_le (by rw [List.length_append,len,List.length_singleton]; omega))
  have same := rootCursor_litCap_G4 up root
  rw [eq] at same
  have agree : rd.cursor = cur := by
    rw [same]
    refine cursor_eq_of_take_eq (u:=h) ?_ (same ▸ bound) before
    simp only [actualKeys,show address a = ⟨a.1,a.2⟩ from rfl,capA,cellA,Option.getD_some,
      ←List.map_take,List.take_left' len]
  obtain ⟨self,sz⟩ := litCap_colAt_self up
  rw [cellT,Option.getD_some] at self sz
  have query : cutQuery (actualKeys K (address t)) n = Q := by
    simp only [cutQuery,actualKeys,self,cellT,Option.getD_some,←List.map_take,List.take_left' sz]
  rw [orig]
  refine ⟨Nat.succ_ne_zero _,?_,i,Y,out,lt⟩
  have read : (row (enc K) t).take n = (col L).entries.take n := by
    rw [rowEq,self,Option.getD_some,←List.map_take,List.take_left' sz,R4Validity.entries,List.map_take]
  rw [readProbe read vis.le,query,←same,agree]
  rw [query,←same,rowEq,show address a = ⟨a.1,a.2⟩ from rfl,capA,Option.getD_some,List.length_map,
    List.length_append,len,List.length_singleton]
  exact Nat.lt_succ_of_le bound
end
end R5TRAdvanceCover
