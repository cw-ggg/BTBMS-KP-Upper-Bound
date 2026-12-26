import R5TRAdvanceCoverScan
/- 依 R5TRCapStepExec、Trace 的实际展开整理，将裸槽界换成根的原生扫描式。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
namespace R5TRAdvanceCover
open R5TRCapStep
open BTBMS BTBMS.Scan BTBMS.Closure R5TRTrack R5TRSplit R5TRPhysicalCover R5TRReadback R5TRLastWord
open R4Validity (enc col)
open Encodable Denumerable
open TBMS.Native (Expr)
noncomputable section
variable {E : Forest} {a t k h q j : ℕ} {π r : Route} {D C : Column} {H : Forest}
local notation "c₀" => (ColAddr.mk (π ++ (a,h)::r) t)
local notation "a₀" => (ColAddr.mk π a)
local notation "p₀" => (ColAddr.num 0 a₀)
local notation "K₀" => (litCap E c₀ k p₀)
local notation "S₀" => (StopData.mk (List.length (π ++ (a,h)::r)) c₀ (ColAddr.num 0 c₀) p₀ (List.take k C))
local notation "rowX" => fun X => D.take h ++ [(q,fill k p₀ t r H X)]

local notation "hit" => probe ((enc K₀,(π,a)),(col C,k),ColAddr.num 0 c₀) = j+1
local notation "d₀" => (ColAddr.num 0 c₀ - p₀)
open TBMSY.BTBMS.NER.Raw (fs)
open TBMS.Native (Expr)

theorem highExec (v : IsStd E) (s : E.colAt c₀ = some C) (ed : E.colAt a₀ = some D)
    (e : D[h]? = some (q,H)) (pos : 0 < k) (len : k ≤ C.length) (ok : hit) :
    j ≤ h ∧
    ∃ Z : ℕ → Forest, Z 0 = Tree.empty ∧
      (∀ m, (fs (enc K₀) m).bind (fun x => column x (π,a)) = some (col (rowX (Z m)))) ∧
      ∀ m, Z (m+1) = diamond (C.take k) (Scan.shift p₀ d₀ (.node [((rowX (Z m))).drop j])) := by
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
  obtain ⟨eq,idx,cur,le,defn⟩ := rootRead s ed e ok root
  have hc := (Tree.mem_colAddrs_iff _ _).mpr (show (E.colAt c₀).isSome by rw [s]; rfl)
  have b : k ≤ (parents E c₀).length := by simpa only [parents,s,Option.getD_some,List.length_map] using len
  have hv := condV_litCap_D7 (std_inL v).1 hc b (ColAddr.resolve_lt (visible (h:=h) (r:=r) (π:=π) (a:=a) (t:=t)))
  have hi := condI_litCap_D7 (p:=p₀) (std_inL v).2.1 hc b (fun h => (pos.ne' h).elim)
  have ne : K₀ ≠ Tree.empty := by intro bad; rw [bad,stopData_eq_none_of_lastCol (Or.inl rfl)] at sd; contradiction
  let Z m := (kernel K₀ S₀ rd)^[m] Tree.empty
  refine ⟨le,Z,rfl,?_,?_⟩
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

theorem highAt (v : IsStd E) (s : E.colAt c₀ = some C) (ed : E.colAt a₀ = some D)
    (e : D[h]? = some (q,H)) (pos : 0 < k) (lenC : k ≤ C.length) (ok : hit) (l : ℕ) (B : Expr) :
    j ≤ h ∧ Trace (tapeOf (spliceRoot (col C) k (portion ((inside (enc E) (π ++ (a,h)::r)).getD .nil) (t+1) l)))
      (tapeOf (spliceRoot (col D) j B)) (phaseWord (enc K₀) (π,a) j) p₀ d₀ (r.length+1) := by
  obtain ⟨le,Z,start,exec,step⟩ := highExec v s ed e pos lenC ok
  obtain ⟨D',q',H',ed',e',hs,_⟩ := colAt_litCap_container s
    (π:=π) (a:=a) (e:=h) (rest:=r) rfl k p₀
  cases ed.symm.trans ed'
  cases e.symm.trans e'
  have same : inside (enc E) (π ++ (a,h)::r) = inside (enc H) r := by
    rw [inside_enc,inside_enc,Tree.forestAt_append]
    obtain ⟨G,f,u⟩ := Option.bind_eq_some_iff.mp ed
    change E.forestAt π = some G at f
    change G.cols[a]? = some D at u
    simp only [f,Option.bind_some,Tree.forestAt,u,e]
  rw [same]
  obtain ⟨u,v',original,iterate⟩ := along k p₀ t r H hs l
  let pre := 1 :: (rowOf ((D.take h).drop j) ++ (q+3) :: u)
  have len : j ≤ (D.take h).length := by rw [List.length_take,min_eq_left (List.getElem?_eq_some_iff.mp e).choose.le]; exact le
  have phase (m) : phaseWord (enc K₀) (π,a) j m = pre ++ wordOf (Z m) ++ List.replicate (2*(r.length+1)) 0 := by
    rw [phaseWord,exec,Option.getD_some,rowTape,nilTape,lastRow _ _ _ _ len,iterate,Nat.mul_succ,List.replicate_add]
    simp [pre,List.replicate_succ]
  refine ⟨le,pre,1 :: rowOf (C.take k),v' ++ 0 :: (rowOf (D.drop (h+1)) ++ 0 :: tapeOf B),?_,?_,?_⟩
  · rw [rowTape,splitRow e le,original]; simp [pre]
  · rw [phase,start,wordOf,R4Validity.enc_empty,nilTape,List.append_nil]
  intro m
  rw [phase (m+1),step,diamondTape,phaseWord,exec,Option.getD_some,single]
  simp [List.append_assoc]

theorem highStd {x y : Addr} {c d : TBMS.Native.Column} (v : IsStd E)
    (s : column (enc E) x = some c) (ed : column (enc E) y = some d)
    (inc : heightPath (y,h) = x.1.take (heightPath (y,h)).length)
    (pos : 0 < k) (len : k ≤ c.entries.length)
    (ok : probe ((literal (enc E,x,k,number y),y),(c,k),number x) = j+1) (l : ℕ) (B : Expr) :
    j ≤ h ∧ Trace (tapeOf (spliceRoot c k (tipBody E x l)))
      (tapeOf (spliceRoot d j B)) (phaseWord (literal (enc E,x,k,number y)) y j)
      (number y) (number x - number y) (x.1.length - y.1.length) := by
  obtain ⟨π,a⟩ := y
  obtain ⟨ρ,t⟩ := x
  obtain ⟨r,eq⟩ := List.prefix_iff_eq_take.mpr inc
  change π ++ [(a,h)] ++ r = ρ at eq
  rw [List.append_assoc,List.singleton_append] at eq
  subst ρ
  rw [column_enc,Option.map_eq_some_iff] at s ed
  obtain ⟨C,s,rfl⟩ := s
  obtain ⟨D,ed,rfl⟩ := ed
  obtain ⟨D',q,H,ed',e,_⟩ := colAt_litCap_container s (π:=π) (a:=a) (e:=h) (rest:=r) rfl k 0
  cases ed.symm.trans ed'
  have capEq : literal (enc E,(π ++ (a,h)::r,t),k,number (π,a)) =
      enc (litCap E (address (π ++ (a,h)::r,t)) k (number (π,a))) := by
    rw [litCap_eq_aux s]
    exact cap_enc _ _ _ _ E (by rw [show ColAddr.mk (π ++ (a,h)::r) t = address (π ++ (a,h)::r,t) from rfl,s]; rfl)
  rw [capEq] at ok ⊢
  rw [R4Validity.entries,List.length_map] at len
  simp only [List.length_append,List.length_cons,Nat.add_sub_cancel_left]
  exact highAt (π:=π) (a:=a) (h:=h) (r:=r) (t:=t) v s ed e pos len ok l B
end
end R5TRAdvanceCover
