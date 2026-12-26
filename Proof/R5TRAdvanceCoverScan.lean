import R5TRCapStepOne
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 3600
namespace R5TRAdvanceCover
open BTBMS BTBMS.Scan BTBMS.Closure R5TRTrack R5TRSplit R5TRPhysicalCover R5TRReadback R5TRLastWord
open R4Validity (enc col)
open R5TRCapStep
open scoped R5WCode R5KProgram
open Primrec (fst snd const)
open TBMSY.BTBMS.NER.Raw (retain fs)
noncomputable section

abbrev ScanInput := (TBMS.Native.Expr × Addr) × (TBMS.Native.Column × ℕ) × ℕ

/-- 在截帽本身的根上读真实后缀。有剩余返回一基游标，耗尽返回零。 -/
def probe (w : ScanInput) :=
  let D := ((column w.1.1 w.1.2).getD .nil).entries
  let p := number w.1.2
  let L := retain (p+1) (w.2.2-p) D (w.2.1.1.entries.take w.2.1.2)
  if L = [] then 0 else D.length - L.length + 1

theorem pr_probe : Primrec probe := by
  have w := @Primrec.id ScanInput _
  have e := fst.comp w
  have d := R5WCode.pr_entries.comp (Primrec.option_getD.comp (pr_column.comp e) (const TBMS.Native.Column.nil))
  have p := pr_number.comp (snd.comp e)
  have q := fst.comp (snd.comp w)
  have l := R5KProgram.pr_retain.comp (((Primrec.succ.comp p).pair
    (Primrec.nat_sub.comp (snd.comp (snd.comp w)) p)).pair
    (d.pair (Primrec.list_take.comp (snd.comp q) (R5WCode.pr_entries.comp (fst.comp q)))))
  exact Primrec.ite (Primrec.eq.comp l (const [])) (const 0) (Primrec.succ.comp
    (Primrec.nat_sub.comp (Primrec.list_length.comp d) (Primrec.list_length.comp l)))

variable {E : Forest} {a t k h q j : ℕ} {π r : Route} {D C : Column} {H : Forest}
local notation "c₀" => (ColAddr.mk (π ++ (a,h)::r) t)
local notation "a₀" => (ColAddr.mk π a)
local notation "p₀" => (ColAddr.num 0 a₀)
local notation "K₀" => (litCap E c₀ k p₀)
local notation "hit" => probe ((enc K₀,(π,a)),(col C,k),ColAddr.num 0 c₀) = j+1

theorem rootRead (s : E.colAt c₀ = some C) (ed : E.colAt a₀ = some D)
    (e : D[h]? = some (q,H)) (ok : hit) {rd : RootData} (root : rootData K₀ = some rd) :
    rd.col = a₀ ∧ rd.idx = a ∧ rd.cursor = j ∧ j ≤ h ∧ KernelDefined K₀ rd := by
  obtain ⟨res,_,idx,_,_,_,cur,_⟩ := rootData_spec (stopData_litCap' s k p₀) root
  have eq : rd.col = a₀ := Option.some.inj (res.symm.trans visible)
  rw [eq] at idx
  obtain ⟨D',q',H',ed',e',_,cap⟩ := colAt_litCap_container s
    (π:=π) (a:=a) (e:=h) (rest:=r) rfl k p₀
  cases ed.symm.trans ed'
  cases e.symm.trans e'
  let Y := D.take h ++ [(q,litCapAux k p₀ r t H)]
  have get : column (enc K₀) (π,a) = some (col Y) := by
    rw [column_enc]; exact congrArg (Option.map col) cap
  have dist := (ColAddr.resolve_lt (visible (π:=π) (a:=a) (h:=h) (t:=t) (r:=r))).le
  have same : retain (p₀ + 1) (ColAddr.num 0 c₀ - p₀) (col Y).entries ((col C).entries.take k) =
      (Y.drop rd.cursor).map R4Validity.cell := by
    rw [R4Validity.entries,R4Validity.entries,←List.map_take,R4Validity.retain_eq dist,
      cursor_eq_scanCount,cur,rootKeys,queryKeys,eq,cap,Option.getD_some]
    rfl
  unfold probe at ok
  dsimp only at ok
  rw [get,Option.getD_some] at ok
  simp only [number,address,same] at ok
  simp only [List.map_eq_nil_iff,R4Validity.entries,List.length_map,List.length_drop] at ok
  split at ok
  · contradiction
  rename_i ne
  have len : Y.length = h+1 := by simp [Y,min_eq_left (List.getElem?_eq_some_iff.mp e).1.le]
  have lt : rd.cursor < Y.length := lt_of_not_ge (fun l => ne (List.drop_eq_nil_of_le l))
  refine ⟨eq,idx,by omega,by omega,?_⟩
  intro _ emp
  rw [unconsumed,rootCol,eq,cap,Option.getD_some] at emp
  exact ne emp
end
end R5TRAdvanceCover
