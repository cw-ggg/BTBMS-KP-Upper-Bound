import R5TRClosedDirect
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5TRClosed.Range
open BTBMS BTBMS.Scan BTBMS.Closure R5TRTrack
open R5TRSplit (source lead portion starts place)
open R5TRLastWord (boundary fence)
open R4Validity (enc)
open TBMS.Native (Expr)

abbrev atLevel (a : Addr) (i : ℕ) : ColAddr := ⟨a.1,i⟩
abbrev height (x : Expr) (a : Addr) := (inside x a.1).getD Expr.nil
abbrev endOf (H : Expr) (i : ℕ) := boundary H i (lead (source H i))
abbrev trunk (x : Expr) (a : Addr) := portion (height x a) (a.2+1) (endOf (height x a) a.2)

variable {E : Forest} {a : Addr} {i j r : ℕ} {F : Forest}

theorem resolve (a : Addr) (h : i < j) :
    (atLevel a j).resolve 0 ((atLevel a i).num 0) = some (atLevel a i) :=
  (ColAddr.resolve_spec ..).mpr ⟨.inr ⟨rfl,h⟩,rfl⟩

theorem parent (slot : E.forestAt a.1 = some F) (h : i < (enc F).columns.length) :
    ((parents E (atLevel a i))[0]?.map Nat.succ).getD 0 = lead (source (enc F) i) := by
  rw [width] at h
  rw [parents,Tree.colAt,atLevel,slot,Option.bind_some,List.getElem?_eq_getElem h,Option.getD_some,
    source,R4Validity.columns,List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some,
    lead,R4Validity.entries]
  cases F.cols[i] <;> rfl

/-- Every interior first-parent chain reaches the host before its first parent. -/
theorem reaches (v : InL E) (slot : E.forestAt a.1 = some F) (u : a.2 < (enc F).columns.length)
    (low : a.2 ≤ i) (high : i < r) (inside : r ≤ endOf (enc F) a.2) :
    Scan.Path E (actualKeys E) (atLevel a r) [] ((atLevel a i).num 0) (number a) := by
  induction i,low using Nat.le_induction with
  | base => exact .refl
  | succ i low ih =>
    have l := high.trans_le inside
    have b := fence _ _ (lead (source (enc F) a.2)) (i+1) u
    have gt := b.2.2.2 (by omega) l
    rw [←parent slot (l.trans_le (not_lt.mp b.2.1)),←parent slot u] at gt
    cases g : (parents E (atLevel a (i+1)))[0]? with
    | none => rw [g] at gt; exact (Nat.not_lt_zero _ gt).elim
    | some p =>
      rw [g,Option.map_some,Option.getD_some] at gt
      have edge := v.2.2.2.1 _ (mem_colAddrs_of_parents g) _ _ g
      have step : (atLevel a (i+1)).num 0 - 1 = (atLevel a i).num 0 := by simp [ColAddr.num]
      rw [cutQuery_zero,if_pos rfl,step] at edge
      have route := (path_congr_stack v.1 (fun _ h => ColAddr.resolve_of_resolve_lt (resolve a high) h)
        (show (atLevel a i).num 0 < (atLevel a (i+1)).num 0 by simp [ColAddr.num])).mp edge
      have prev := ih (by omega)
      refine Relation.ReflTransGen.head ⟨_,resolve a high,by rw [Scan.resp_eq_parents,cursor_nil_right]; exact g⟩ ?_
      apply path_functional v.1 route prev
      by_contra! bad
      have back := path_functional v.1 prev route bad.le
      rcases back.cases_head with e|⟨q,⟨o,t,w⟩,tail⟩
      · exact bad.ne' e
      rw [show number a = (atLevel a a.2).num 0 from rfl,resolve a (by omega)] at t
      cases t
      rw [Scan.resp_eq_parents,cursor_nil_right] at w
      rw [w,Option.map_some,Option.getD_some] at gt
      exact (Nat.lt_of_succ_lt_succ gt).not_ge (path_le v.1 tail)

theorem inBody (v : InL E) (slot : E.forestAt a.1 = some F) (u : a.2 < (enc F).columns.length)
    (lo : a.2 < i) (hi : i < endOf (enc F) a.2) :
    number a + 1 ≤ lead (source (enc F) i) ∧ (i = a.2 + 1 → lead (source (enc F) i) = number a + 1) := by
  have b := fence _ _ (lead (source (enc F) a.2)) i u
  have h := reaches v slot u lo.le (Nat.lt_succ_self i) hi
  have pos : number a < (atLevel a i).num 0 := ColAddr.resolve_lt (resolve a lo)
  rcases h.cases_head with e|⟨p,⟨o,d,w⟩,tail⟩
  · exact (pos.ne' e).elim
  rw [resolve a (Nat.lt_succ_self _)] at d
  cases d
  rw [Scan.resp_eq_parents,cursor_nil_right] at w
  rw [←parent slot (hi.trans_le (not_lt.mp b.2.1)),w,Option.map_some,Option.getD_some]
  have bound := path_le v.1 tail
  refine ⟨Nat.succ_le_succ bound,fun e => ?_⟩
  have t := parent_lt_num v.1 w
  rw [e] at t
  change p < number a + 1 at t
  omega

theorem cols {H : Expr} (i l r : ℕ) (h : l+i < r) :
    source (portion H l r) i = source H (l+i) := by
  rw [source,source,portion,TBMSY.Band.list_columns,List.getElem?_drop,List.getElem?_take_of_lt h]

variable {H : Expr} {l p : ℕ}

theorem bound (h : l < H.columns.length) : (portion H (l+1) (endOf H l)).columns.length = endOf H l - (l+1) := by
  have u := (fence H l (lead (source H l)) 0 h).2.1
  rw [portion,TBMSY.Band.list_columns,List.length_drop,List.length_take,min_eq_left (not_lt.mp u)]

theorem cuts (h : l < H.columns.length) (q : lead (source H l) < p)
    (floor : ∀ t, l < t → t < endOf H l → p ≤ lead (source H t))
    (rank : i < (starts p (portion H (l+1) (endOf H l))).length) :
    let B := portion H (l+1) (endOf H l)
    endOf H (l+1+place p B i) = l+1+place p B (i+1) := by
  let B := portion H (l+1) (endOf H l)
  let j := place p B i
  let k := place p B (i+1)
  have ln : B.columns.length = endOf H l - (l+1) := bound h
  have b := fence H l (lead (source H l)) 0 h
  have e : endOf H l ≤ H.columns.length := not_lt.mp b.2.1
  have jk : j < k := R5TRSplit.increasing rank (Nat.lt_succ_self _)
  have stop : k ≤ B.columns.length ∧ (k = B.columns.length ∨ lead (source B k) = p) := by
    by_cases t : i+1 < (starts p B).length
    · exact ⟨(R5TRSplit.marked t).1.le,.inr (R5TRSplit.marked t).2⟩
    have eq := R5TRSplit.out (not_lt.mp t)
    exact ⟨eq.le,.inl eq⟩
  have hi : l+1+k ≤ endOf H l := by omega
  have eq : lead (source H (l+1+j)) = p := by
    rw [←cols j (l+1) (endOf H l) (by omega)]
    exact (R5TRSplit.marked rank).2
  change endOf H (l+1+j) = l+1+k
  have f := fence H (l+1+j) p (l+1+k) (by omega)
  rw [endOf,eq]
  let r := boundary H (l+1+j) p
  apply le_antisymm
  · by_contra! g
    have lt := f.2.2.2 (by omega) g
    have strict : l+1+k < endOf H l := by
      apply lt_of_le_of_ne hi
      intro d
      rw [d] at lt g
      exact b.2.2.1 (g.trans_le (not_lt.mp f.2.1)) (q.trans lt)
    have w := stop.2.resolve_left (by omega)
    rw [show source H (l+1+k) = source B k from (cols _ _ _ strict).symm,w] at lt
    exact lt_irrefl _ lt
  by_contra! g
  change r < _ at g
  have low : l+1+j < r := f.1
  have lt := g.trans_le hi
  have eq' := le_antisymm (not_lt.mp (f.2.2.1 (lt.trans_le e))) (floor r (by omega) lt)
  apply R5TRSplit.inner (i:=i) (r:=p) (H:=B) (j:=r-(l+1)) (show j < _ by omega) (show _ < k by omega)
  rw [show source B (r-(l+1)) = source H (l+1+(r-(l+1))) from cols _ _ _ (by omega),
    Nat.add_sub_of_le (by omega)]
  exact eq'

theorem slice {L R j k : ℕ} (h : L+k ≤ R) :
    portion (portion H L R) (j+1) k = portion H (L+j+1) (L+k) := by
  rw [portion,portion,portion,TBMSY.Band.list_columns,List.take_drop,List.take_take,min_eq_left h,
    List.drop_drop,Nat.add_assoc]

theorem leadLow (v : InL E) (slot : E.forestAt a.1 = some F) (h : a.2 < (enc F).columns.length) :
    lead (source (enc F) a.2) < number a + 1 := by
  rw [←parent slot h]
  cases g : (parents E (atLevel a a.2))[0]? with
  | none => exact Nat.zero_lt_succ _
  | some p => exact Nat.succ_lt_succ (parent_lt_num v.1 g)

abbrev child (x : Expr) (a : Addr) (i : ℕ) := (a.1,a.2+1+place (number a+1) (trunk x a) i)

theorem rangeStd (v : InL E) (h : (column (enc E) a).isSome) (i : ℕ) :
    let B := trunk (enc E) a
    (i < B.columns.length → lead (source B 0) = number a+1 ∧ ¬lead (source B i) < number a+1) ∧
    (i < (starts (number a+1) B).length → trunk (enc E) (child (enc E) a i) =
      portion B (place (number a+1) B i + 1) (place (number a+1) B (i+1))) := by
  rw [column_enc,Option.isSome_map,Tree.colAt] at h
  obtain ⟨C,t⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨F,slot,u⟩ := Option.bind_eq_some_iff.mp t
  change E.forestAt a.1 = some F at slot
  have le : a.2 < (enc F).columns.length := by rw [width]; exact (List.getElem?_eq_some_iff.mp u).choose
  have z : height (enc E) a = enc F := by rw [height,inside_enc,slot]; rfl
  let H := enc F
  let B := portion H (a.2+1) (endOf H a.2)
  have eq : trunk (enc E) a = B := by rw [trunk,z]
  have ln : B.columns.length = endOf H a.2 - (a.2+1) := bound le
  dsimp only
  rw [eq]
  constructor
  · intro g
    have w : a.2+1+i < endOf H a.2 := by omega
    rw [show source B 0 = source H (a.2+1) from cols 0 _ _ (by omega),
      show source B i = source H (a.2+1+i) from cols _ _ _ w]
    exact ⟨(inBody v slot le (Nat.lt_succ_self _) (show a.2+1 < endOf H a.2 by omega)).2 rfl,
      not_lt.mpr (inBody v slot le (by omega) w).1⟩
  intro g
  let j := place (number a+1) B i
  let k := place (number a+1) B (i+1)
  have ck : endOf H (a.2+1+j) = a.2+1+k := cuts le (leadLow v slot le)
    (fun _ l m => (inBody v slot le l m).1) g
  have b : k ≤ B.columns.length := by
    by_cases h : i+1 < (starts (number a+1) B).length
    · exact (R5TRSplit.marked h).1.le
    exact (R5TRSplit.out (not_lt.mp h)).le
  have c : child (enc E) a i = (a.1,a.2+1+j) := by rw [child,eq]
  rw [c]
  change portion (height (enc E) a) (a.2+1+j+1) (endOf (height (enc E) a) (a.2+1+j)) = _
  rw [z,ck]
  have q : j < k := R5TRSplit.increasing g (Nat.lt_succ_self _)
  exact (slice (H:=H) (L:=a.2+1) (j:=j) (k:=k) (R:=endOf H a.2) (by omega)).symm
end R5TRClosed.Range
