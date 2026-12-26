import R5TRCapStepTape
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
namespace R5TRCapStep
open BTBMS BTBMS.Scan BTBMS.Closure R5TRTrack R5TRSplit R5TRPhysicalCover R5TRReadback R5TRLastWord
open R4Validity (enc col)
open Encodable Denumerable
open TBMS.Native (Expr)
noncomputable section
open R5TRNest (consumed cursor_query)
open R5TRPropagate (zeros)

abbrev naked (C : Column) := zeros (col C).entries

theorem nakedCons (q : ℕ) (H : Forest) (C : Column) : naked ((q,H)::C) =
    if H = Tree.empty then naked C + 1 else 0 := by
  simp [naked,zeros,R4Validity.entries,R4Validity.cell,←R4Validity.enc_empty,R4Validity.enc_injective.eq_iff]

theorem nakedEnd {C : Column} {q h : ℕ} {H : Forest} (e : C[h]? = some (q,H))
    (ne : H ≠ Tree.empty) : naked C = naked (C.take h) := by
  induction C generalizing h with
  | nil => simp at e
  | cons x C ih =>
    obtain ⟨p,G⟩ := x
    cases h with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      rw [nakedCons,if_neg ne]; rfl
    | succ h => rw [List.take_succ_cons,nakedCons,nakedCons,ih e]

theorem nonempty {H : Forest} {c : ColAddr} {C : Column} (s : H.colAt c = some C) : H ≠ Tree.empty := by
  intro eq
  subst H
  obtain ⟨_ | ⟨a,r⟩,b⟩ := c
  · simp [Tree.empty,colAt_node_nil] at s
  obtain ⟨i,j⟩ := a
  simp [Tree.empty,colAt_node_cons] at s

variable {E : Forest} {a t k h q : ℕ} {π r : Route} {D C : Column} {H : Forest}
local notation "c₀" => (ColAddr.mk (π ++ (a,h)::r) t)
local notation "a₀" => (ColAddr.mk π a)
local notation "p₀" => (ColAddr.num 0 a₀)
local notation "K₀" => (litCap E c₀ k p₀)

theorem visible : (c₀).resolve 0 p₀ = some a₀ := by
  refine (ColAddr.resolve_spec ..).mpr ⟨.inl ⟨π.length,a,h,?_,?_,le_rfl⟩,rfl⟩
  · simp
  simp

theorem capCursor (s : E.colAt c₀ = some C) (ed : E.colAt a₀ = some D)
    (e : D[h]? = some (q,H)) (z : k ≤ naked C) {rd : RootData} (root : rootData K₀ = some rd) :
    rd.col = a₀ ∧ rd.idx = a ∧ rd.cursor = min k (naked D) ∧ KernelDefined K₀ rd := by
  obtain ⟨res,_,idx,_,_,_,cur,_⟩ := rootData_spec (stopData_litCap' s k p₀) root
  have eq : rd.col = a₀ := Option.some.inj (res.symm.trans visible)
  rw [eq] at idx
  obtain ⟨D',q',H',ed',e',hs,cap⟩ := colAt_litCap_container s
    (π:=π) (a:=a) (e:=h) (rest:=r) rfl k p₀
  cases ed.symm.trans ed'
  cases e.symm.trans e'
  let T := litCapAux k p₀ r t H
  have ne : T ≠ Tree.empty := by
    obtain ⟨u,v,g,_⟩ := ker_litCapAux_ne k p₀ r t H (by rw [hs]; rfl)
    unfold T
    rw [g]; simp [Tree.empty]
  have len : (D.take h).length = h := by
    rw [List.length_take,min_eq_left (List.getElem?_eq_some_iff.mp e).choose.le]
  have same : naked (D.take h ++ [(q,T)]) = naked D := by
    have g := nakedEnd (C:=D.take h ++ [(q,T)]) (h:=h) (q:=q)
      (by rw [List.getElem?_append_right len.le,←len]; simp [len]) ne
    rw [List.take_left' len] at g
    exact g.trans (nakedEnd e (nonempty hs)).symm
  have atD : rd.cursor = min k (naked D) := by
    rw [cur,rootKeys,queryKeys,eq,cap,Option.getD_some,List.map_take]
    have b := consumed ((c₀).num 0) k C z
    have c := cursor_query p₀ k (D.take h ++ [(q,T)])
    unfold R5TRNest.key at b c
    rw [←cursor_map WithTop.coe_strictMono,List.map_take,List.map_map,List.map_map]
    change Scan.cursor ((D.take h ++ [(q,T)]).map (fun x => R5TRNest.key p₀ x.2))
      ((C.map (fun x => R5TRNest.key ((c₀).num 0) x.2)).take k) = _
    unfold R5TRNest.key
    rw [b,c]
    exact congrArg (min k) same
  refine ⟨eq,idx,atD,?_⟩
  intro _ emp
  rw [unconsumed,rootCol,atD,eq,cap,Option.getD_some] at emp
  replace emp := congrArg List.length emp
  have small : naked D ≤ h := by
    rw [nakedEnd e (nonempty hs)]
    have v := (R5TRPropagate.profile (col (D.take h)).entries).2.2
    rw [R4Validity.entries,List.length_map,len] at v
    unfold naked; rw [R4Validity.entries]; exact v
  simp only [List.length_drop,List.length_nil,List.length_append,List.length_singleton,len] at emp
  omega
end
end R5TRCapStep
