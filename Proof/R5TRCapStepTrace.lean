import R5TRCapStepExec
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
namespace R5TRCapStep
open BTBMS BTBMS.Scan BTBMS.Closure R5TRTrack R5TRSplit R5TRPhysicalCover R5TRReadback R5TRLastWord
open R4Validity (enc col)
open Encodable Denumerable
open TBMS.Native (Expr)
noncomputable section
open scoped R5WCode
open R5TRNeighbors (raised mapped)
open TBMSY.BTBMS.NER.Raw (fs)

theorem diamondTape (Q D : Column) (p d : ℕ) :
    wordOf (diamond Q (Scan.shift p d (.node [D]))) =
      (1 :: rowOf Q) ++ (wordOf (.node [D])).tail.map (raised (p+1) d) := by
  have b := (mapped (p+1) d (encode (enc (.node [D])))).1
  rw [ofNat_encode,R4Validity.raise_enc] at b
  change wordOf (Scan.shift p d (.node [D])) = (wordOf (.node [D])).map _ at b
  rw [List.map_tail,←b,ker_shift_node,List.map_cons,List.map_nil,diamond,nodeTape,nodeTape]
  erw [flatLast [] _,flatLast [] _]
  simp [flatOf,flat,rowOf,spool]

abbrev phaseWord (K : Expr) (a : Addr) (j m : ℕ) := tapeOf
  (spliceRoot (((fs K m).bind fun x => column x a).getD .nil) j .nil)

/-- `u` is the material up to the replaced column. `w` includes its opening
and the consumed entries. The same offset works simultaneously at every stage. -/
def Trace (X V : List ℕ) (P : ℕ → List ℕ) (p d dep : ℕ) : Prop :=
  ∃ u w v : List ℕ, V = u ++ w ++ X.tail ++ v ∧ P 0 = u ++ List.replicate (2*dep) 0 ∧
    ∀ m, P (m+1) = u ++ w ++ (P m).tail.map (raised (p+1) d) ++ List.replicate (2*dep) 0

theorem nilTape : tapeOf .nil = [] := by rw [tapeOf,flatten]; rfl

theorem single (D : Column) (j : ℕ) :
    tapeOf (spliceRoot (col D) j .nil) = wordOf (.node [D.drop j]) := by
  rw [rowTape,nilTape,nodeTape]; erw [flatLast [] _]; rfl
variable {E : Forest} {a t k h q : ℕ} {π r : Route} {D C : Column} {H : Forest}
local notation "c₀" => (ColAddr.mk (π ++ (a,h)::r) t)
local notation "a₀" => (ColAddr.mk π a)
local notation "p₀" => (ColAddr.num 0 a₀)
local notation "K₀" => (litCap E c₀ k p₀)
local notation "S₀" => (StopData.mk (List.length (π ++ (a,h)::r)) c₀ (ColAddr.num 0 c₀) p₀ (List.take k C))
local notation "rowX" => fun X => D.take h ++ [(q,fill k p₀ t r H X)]
local notation "j₀" => (min k (naked D))
local notation "d₀" => (ColAddr.num 0 c₀ - p₀)

theorem traceAt (v : IsStd E) (s : E.colAt c₀ = some C) (ed : E.colAt a₀ = some D)
    (e : D[h]? = some (q,H)) (pos : 0 < k) (z : k ≤ naked C) (le : j₀ ≤ h) (l : ℕ) (B : Expr) :
    Trace (tapeOf (spliceRoot (col C) k (portion ((inside (enc E) (π ++ (a,h)::r)).getD .nil) (t+1) l)))
      (tapeOf (spliceRoot (col D) j₀ B)) (phaseWord (enc K₀) (π,a) j₀) p₀ d₀ (r.length+1) := by
  obtain ⟨Z,start,exec,step⟩ := routeExec v s ed e pos z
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
  let pre := 1 :: (rowOf ((D.take h).drop j₀) ++ (q+3) :: u)
  have len : j₀ ≤ (D.take h).length := by rw [List.length_take,min_eq_left (List.getElem?_eq_some_iff.mp e).choose.le]; exact le
  have phase (m) : phaseWord (enc K₀) (π,a) j₀ m = pre ++ wordOf (Z m) ++ List.replicate (2*(r.length+1)) 0 := by
    rw [phaseWord,exec,Option.getD_some,rowTape,nilTape,lastRow _ _ _ _ len,iterate,Nat.mul_succ,List.replicate_add]
    simp [pre,List.replicate_succ]
  refine ⟨pre,1 :: rowOf (C.take k),v' ++ 0 :: (rowOf (D.drop (h+1)) ++ 0 :: tapeOf B),?_,?_,?_⟩
  · rw [rowTape,splitRow e le,original]; simp [pre]
  · rw [phase,start,wordOf,R4Validity.enc_empty,nilTape,List.append_nil]
  intro m
  rw [phase (m+1),step,diamondTape,phaseWord,exec,Option.getD_some,single]
  simp [List.append_assoc]

abbrev tipBody (E : Forest) (c : Addr) (l : ℕ) := portion ((inside (enc E) c.1).getD .nil) (c.2+1) l

theorem traceStd {x y : Addr} {c d : TBMS.Native.Column} (v : IsStd E)
    (s : column (enc E) x = some c) (ed : column (enc E) y = some d)
    (inc : heightPath (y,h) = x.1.take (heightPath (y,h)).length)
    (pos : 0 < k) (z : k ≤ R5TRPropagate.zeros c.entries)
    (le : min k (R5TRPropagate.zeros d.entries) ≤ h) (l : ℕ) (B : Expr) :
    let j := min k (R5TRPropagate.zeros d.entries)
    Trace (tapeOf (spliceRoot c k (tipBody E x l)))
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
  rw [capEq]
  simp only [List.length_append,List.length_cons,Nat.add_sub_cancel_left]
  exact traceAt (π:=π) (a:=a) (h:=h) (r:=r) (t:=t) v s ed e pos z le l B
end
end R5TRCapStep
