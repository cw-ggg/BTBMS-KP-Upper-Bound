import R5TRCapStepRoot
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
namespace R5TRCapStep
open BTBMS BTBMS.Scan BTBMS.Closure R5TRTrack R5TRSplit R5TRPhysicalCover R5TRReadback R5TRLastWord
open R4Validity (enc col)
open Encodable Denumerable
open TBMS.Native (Expr)
noncomputable section
variable {E : Forest} {a t k h q : ℕ} {π r : Route} {D C : Column} {H : Forest}
local notation "c₀" => (ColAddr.mk (π ++ (a,h)::r) t)
local notation "a₀" => (ColAddr.mk π a)
local notation "p₀" => (ColAddr.num 0 a₀)
local notation "K₀" => (litCap E c₀ k p₀)
local notation "S₀" => (StopData.mk (List.length (π ++ (a,h)::r)) c₀ (ColAddr.num 0 c₀) p₀ (List.take k C))
local notation "rowX" => fun X => D.take h ++ [(q,fill k p₀ t r H X)]

theorem atSender (s : E.colAt c₀ = some C) (ed : E.colAt a₀ = some D)
    (e : D[h]? = some (q,H)) (X : Forest) :
    (context K₀ S₀ X).colAt a₀ = some (rowX X) ∧
    (((context K₀ S₀ X).forestAt π).getD Tree.empty).cols.drop (a+1) = [] := by
  obtain ⟨⟨L⟩,g,b⟩ := Option.bind_eq_some_iff.mp ed
  change E.forestAt π = some (.node L) at g
  change L[a]? = some D at b
  have pre : π <+: (c₀).path := ⟨(a,h)::r,rfl⟩
  have keep := forestAt_litCapAux_prefix k p₀ t (c₀).path π E pre ⟨C,s⟩
  rw [g,Option.map_some] at keep
  have eq : (c₀).path.drop π.length = (a,h)::r := List.drop_left
  rw [eq,←litCap_eq_aux s] at keep
  have take : (c₀).path.take π.length = π := List.take_left
  have lev := ker_context_forestAt (stopData_litCap' s k p₀) X π.length pre.length_le _
    (by rw [take]; exact keep : (K₀).forestAt ((c₀).path.take π.length) = some (litCapAux k p₀ ((a,h)::r) t (.node L)))
  change (context K₀ S₀ X).forestAt ((c₀).path.take π.length) = _ at lev
  have dep : (S₀).depth - π.length = ((a,h)::r).length := by simp
  rw [take,dep] at lev
  change _ = some (fill k p₀ t ((a,h)::r) (.node L) X) at lev
  rw [fillCons k p₀ t a h r L b e] at lev
  have len : (L.take a).length = a := by rw [List.length_take,min_eq_left (List.getElem?_eq_some_iff.mp b).choose.le]
  simp only [Tree.colAt,lev,Option.bind_some,Tree.cols,Option.getD_some]
  rw [List.getElem?_append_right len.le,len,Nat.sub_self]
  exact ⟨rfl,List.drop_eq_nil_of_le (by simp [len])⟩

local notation "j₀" => (min k (naked D))
local notation "d₀" => (ColAddr.num 0 c₀ - p₀)
open TBMSY.BTBMS.NER.Raw (fs)

theorem routeExec (v : IsStd E) (s : E.colAt c₀ = some C) (ed : E.colAt a₀ = some D)
    (e : D[h]? = some (q,H)) (pos : 0 < k) (z : k ≤ naked C) :
    ∃ Z : ℕ → Forest, Z 0 = Tree.empty ∧
      (∀ m, (fs (enc K₀) m).bind (fun x => column x (π,a)) = some (col (rowX (Z m)))) ∧
      ∀ m, Z (m+1) = diamond (C.take k) (Scan.shift p₀ d₀ (.node [((rowX (Z m))).drop j₀])) := by
  have len : k ≤ C.length := by
    have b := z.trans (R5TRPropagate.profile (col C).entries).2.2
    rwa [R4Validity.entries,List.length_map] at b
  have sd := stopData_litCap' s k p₀
  have ord : stepKind K₀ = some .ordinary := by
    refine (stepKind_ordinary_iff _).mpr ⟨_,a₀,sd,?_,visible⟩
    have b : (C.take k).isEmpty = false := by
      cases bad : C.take k with
      | nil =>
        have b := congrArg List.length bad
        rw [List.length_take,min_eq_left len,List.length_nil] at b; omega
      | cons => rfl
    simp [specialStop,b]
  obtain ⟨rd,root⟩ := Option.isSome_iff_exists.mp (rootData_of_ordinary ord)
  obtain ⟨eq,idx,cur,defn⟩ := capCursor s ed e z root
  have hc := (Tree.mem_colAddrs_iff _ _).mpr (show (E.colAt c₀).isSome by rw [s]; rfl)
  have b : k ≤ (parents E c₀).length := by simpa only [parents,s,Option.getD_some,List.length_map] using len
  have hv := condV_litCap_D7 (std_inL v).1 hc b (ColAddr.resolve_lt (visible (h:=h) (r:=r) (π:=π) (a:=a) (t:=t)))
  have hi := condI_litCap_D7 (p:=p₀) (std_inL v).2.1 hc b (fun h => (pos.ne' h).elim)
  have ne : K₀ ≠ Tree.empty := by intro bad; rw [bad,stopData_eq_none_of_lastCol (Or.inl rfl)] at sd; contradiction
  let Z m := (kernel K₀ S₀ rd)^[m] Tree.empty
  refine ⟨Z,rfl,?_,?_⟩
  · intro m
    have ex := expand_eq_iterate ne hv hi ord sd root defn m
    rw [expand_eq_paperOp ne hv hi] at ex
    rw [R4Validity.ordinary ord m (by rw [ex]; simp),ex,Option.map_some,Option.bind_some,column_enc]
    exact congrArg (Option.map col) (atSender (k:=k) s ed e (Z m)).1
  intro m
  change (kernel K₀ S₀ rd)^[m+1] Tree.empty = _
  rw [Function.iterate_succ_apply',filling_identity hv sd root]
  obtain ⟨a1,a2⟩ := atSender (k:=k) s ed e (Z m)
  change diamond _ (Scan.shift _ _ (rootTail (context K₀ S₀ (Z m)) rd rd.cursor)) = _
  simp only [rootTail,eq,idx,cur,a1,Option.getD_some,a2]; rfl
end
end R5TRCapStep
