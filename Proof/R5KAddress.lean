import OrdinalBridge.Fork.Fork
import OrdinalBridge.CellRanks
import KPLevels.Location

/-! Physical prefixes and comparison with the actual spectrum of K. -/
set_option autoImplicit false
namespace R5KAddress
open IBLP IBLP.Shift IBLP.WF030 OrdinalBridge
open GapStudy.Separation.Schema OmegaY.PTO.Gap.Thin
open IBLP.Shift.TR.Cross

variable {X : Diagram}

/-- Scan the next staircase, anchored at the last physical row. -/
def grow (Y : Diagram) := extend (tail 0) Y Y.length

theorem grow_prefix (Y : Diagram) : Y <+: grow Y :=
  (List.prefix_append _ _).trans (List.prefix_append _ _)

theorem grow_count (Y : Diagram) : (grow Y).length = Y.length+1+rise Y Y.length+2 :=
  extend_len ..

private theorem iterate (Y : Diagram) (n : ℕ) :
    crossed (tail 0) 2 Y Y.length n = grow^[n] Y := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    rw [crossed,Function.iterate_succ_apply,←ih,grow_count]; rfl

private theorem P_path : IBLP.Path D P := reachable 19 (by decide)

theorem P_expand (n : ℕ) : op P (n+2) = grow^[n+1] B := by
  have q := (kp_law n).1
  rw [show op D 1=P by cbv] at q
  rw [q,←iterate]; rfl

theorem P_limit : R P = ⨆ n : ℕ, R (grow^[n+1] B) := by
  rw [expand_lim (sound030.ofPath P_path) (by decide)]
  simp_rw [P_expand]

theorem U_cone (p : IBLP.Path D X) : U <+: X ↔ R U ≤ R X ∧ R X < R P := by
  have q := TR.exact_interval P_path p (by rw [addresses.2.2.2.2];rfl) (by decide)
  rwa [addresses.2.2.2.2] at q

private theorem grow_path (n : ℕ) : IBLP.Path D (grow^[n+1] B) := by
  rw [←P_expand]
  exact P_path.next _ ((sound030.ofPath P_path).always _)

private theorem grow_U (n : ℕ) : U <+: grow^[n+1] B := by
  rw [←P_expand,←addresses.2.2.2.2]
  exact (sound030.ofPath P_path).nested (by omega)

/-- The path of each output is required explicitly. -/
def Closed (a : Ordinal.{0}) : Prop :=
  R (grow B) < a ∧ ∀ X, IBLP.Path D X → U <+: X → R X < a →
    IBLP.Path D (grow X) → R (grow X) < a

theorem first_closed : IsLeast {a | Closed a} (R P) := by
  constructor
  · exact ⟨((U_cone (grow_path 0)).mp (grow_U 0)).2,
      fun X _ u _ p => ((U_cone p).mp (u.trans (grow_prefix X))).2⟩
  intro a h
  rw [P_limit]
  apply Ordinal.iSup_le
  intro n
  suffices R (grow^[n+1] B) < a from this.le
  induction n with
  | zero => exact h.1
  | succ n ih =>
    have p := grow_path (n+1)
    rw [Function.iterate_succ_apply' grow (n+1)] at p ⊢
    exact h.2 _ (grow_path n) (grow_U n) ih p

/-- The length 6+n prefix on the lower side of P. -/
def edge (n : ℕ) : Diagram := (op P (n+2)).take (6+n)

private theorem long (n : ℕ) : 6+n ≤ (op P (n+2)).length := by
  have h := (kp_law n).2
  rw [show op D 1=P by cbv] at h
  omega

theorem edge_len (n : ℕ) : (edge n).length = 6+n := List.length_take_of_le (long n)

theorem edge_path (n : ℕ) : IBLP.Path D (edge n) :=
  (P_path.next (n+2) ((sound030.ofPath P_path).always _)).trans (.ofPrefix (List.take_prefix _ _))

private theorem delete (X : Diagram) (k : ℕ) :
    run op X (List.replicate k 0) = X.take (X.length-k) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [List.replicate_succ',run,List.foldl_append]
    change op (run op X (List.replicate k 0)) 0 = _
    rw [ih,op,if_pos (.inl rfl),List.dropLast_eq_take,List.length_take,List.take_take]
    congr 1
    omega

theorem edge_route (n : ℕ) : fromLimit 0 ([3,0,1,n+2] ++
    List.replicate ((op P (n+2)).length-(6+n)) 0) = edge n := by
  unfold fromLimit run
  rw [List.foldl_append]
  change run op (op (fromLimit 0 [3,0,1]) (n+2)) _ = _
  rw [addresses.2.1,delete,Nat.sub_sub_self (long n)]; rfl

theorem edge_nested {m n : ℕ} (h : m ≤ n) : edge m <+: edge n := by
  have t : edge m <+: op P (n+2) := (List.take_prefix _ _).trans
    ((sound030.ofPath P_path).nested (by omega))
  exact List.prefix_of_prefix_length_le t (List.take_prefix _ _) (by
    rw [edge_len,edge_len];omega)

theorem edge_inc : StrictMono (fun n => R (edge n)) := by
  intro i j h
  apply proper_lt (sound030.ofPath (edge_path j)) (edge_nested h.le)
  intro e
  have k := congrArg List.length e
  rw [edge_len,edge_len] at k
  omega

theorem edge_start : edge 0 = U ∧ edge 1 = cut 20 := by
  have b : U <+: op P 2 := by
    rw [←addresses.2.2.2.2]; exact (sound030.ofPath P_path).nested (by decide)
  have c : cut 20 <+: op P 3 := (show cut 20 <+: op P 2 from hop (i:=19) (by decide)).trans
    ((sound030.ofPath P_path).nested (by decide))
  exact ⟨(List.prefix_iff_eq_take.mp b).symm,(List.prefix_iff_eq_take.mp c).symm⟩

theorem edge_interval (n : ℕ) (p : IBLP.Path D X) :
    edge n <+: X ↔ R (edge n) ≤ R X ∧ R X < R P := by
  constructor
  · intro e
    have u := (edge_nested (Nat.zero_le n)).trans e
    rw [edge_start.1] at u
    exact ⟨Star.down p (.ofPrefix e),((U_cone p).mp u).2⟩
  rintro ⟨l,h⟩
  exact cell P_path p (k:=n+2) (List.take_prefix _ _)
    (fun d => l.not_gt ((rank_lt_iff p (edge_path n)).mpr d)) ((rank_lt_iff p P_path).mp h)

theorem edge_limit : R P = ⨆ n : ℕ, R (edge n) := by
  apply le_antisymm
  · rw [expand_lim (sound030.ofPath P_path) (by decide)]
    apply Ordinal.iSup_le
    intro n
    let m := n+(op P (n+2)).length
    have a : op P (n+2) <+: op P (m+2) := (sound030.ofPath P_path).nested (by unfold m; omega)
    have e : op P (n+2) <+: edge m := List.prefix_of_prefix_length_le a (List.take_prefix _ _)
      (by rw [edge_len];unfold m;omega)
    exact (Star.down (edge_path m) (.ofPrefix e)).trans
      (Ordinal.le_iSup (fun i => R (edge i)) m)
  exact Ordinal.iSup_le fun n => ((edge_interval n (edge_path n)).mp (List.prefix_refl _)).2.le

open OneY.PairPTO.ACA (standard)

noncomputable abbrev κ := Bare.pto KNamed

abbrev earlier (Q : OmegaY.PTO.Gap.Declared.Order)
    (x y : {x // OmegaY.PTO.Gap.Descent.inside standard Q.dom x}) := standard Q.rel x.val y.val

/-- An external principal segment in one actual K-provable presentation. -/
def Covered (X : Diagram) : Prop :=
  ∃ Q, Bare.proves KNamed Q ∧ Nonempty (PrincipalSeg (priorTo X) (earlier Q))

/-- Every K-provable order embeds into the same strict initial segment. -/
def Bounds (X : Diagram) : Prop :=
  ∀ Q, Bare.proves KNamed Q → Nonempty (earlier Q ↪r priorTo X)

theorem covered_iff (p : IBLP.Path D X) : Covered X ↔ R X < κ := by
  letI := order_below p
  rw [←strict_rank p]
  constructor
  · rintro ⟨Q,h,e⟩
    letI : IsWellOrder _ (earlier Q) := Q.wo
    exact (Ordinal.type_lt_iff.mpr e).trans_le (Bare.otp_le h)
  intro l
  obtain ⟨_,⟨Q,h,rfl⟩,g⟩ := (lt_csSup_iff' (Bare.bounded KNamed)).mp l
  letI : IsWellOrder _ (earlier Q) := Q.wo
  exact ⟨Q,h,Ordinal.type_lt_iff.mp g⟩

theorem bounds_iff (p : IBLP.Path D X) : Bounds X ↔ κ ≤ R X := by
  letI := order_below p
  rw [←strict_rank p]
  constructor
  · intro h
    apply Bare.pto_le
    intro Q q
    letI : IsWellOrder _ (earlier Q) := Q.wo
    exact Ordinal.type_le_iff'.mpr (h Q q)
  intro h Q q
  letI : IsWellOrder _ (earlier Q) := Q.wo
  exact Ordinal.type_le_iff'.mp ((Bare.otp_le q).trans h)

theorem K_below : κ < R P ↔ ∃ n, Bounds (edge n) := by
  rw [edge_limit,Ordinal.lt_iSup_iff]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,(bounds_iff (edge_path n)).mpr h.le⟩
  rintro ⟨n,h⟩
  exact ⟨n+1,((bounds_iff (edge_path n)).mp h).trans_lt (edge_inc (Nat.lt_succ_self n))⟩

theorem K_above : R P < κ ↔ Covered P := (covered_iff P_path).symm

theorem K_closure : R P ≤ κ ↔ Closed κ := by
  refine ⟨fun l => ⟨first_closed.1.1.trans_le l,?_⟩,fun h => first_closed.2 h⟩
  intro Y _ u _ p
  exact ((U_cone p).mp (u.trans (grow_prefix Y))).2.trans_le l

theorem K_equal : κ = R P ↔ (∀ n, Covered (edge n)) ∧ Bounds P := by
  rw [bounds_iff P_path]
  constructor
  · intro e
    refine ⟨fun n => (covered_iff (edge_path n)).mpr ?_,e.le⟩
    rw [e]
    exact ((edge_interval n (edge_path n)).mp (List.prefix_refl _)).2
  rintro ⟨c,h⟩
  refine le_antisymm h ?_
  rw [edge_limit]
  exact Ordinal.iSup_le fun n => ((covered_iff (edge_path n)).mp (c n)).le

/-- The complete rank test uses the actual immediate children only. -/
theorem exact_test (p : IBLP.Path D X) (ne : X ≠ []) :
    R X = κ ↔ Bounds X ∧ ∀ n, Covered (op X n) := by
  have s := sound030.ofPath p
  rw [bounds_iff p]
  constructor
  · intro e
    exact ⟨e.ge,fun n => (covered_iff (p.next n (s.always n))).mpr
      ((step_lt s (Y:=op X n) ⟨ne,n,rfl⟩).trans_eq e)⟩
  rintro ⟨l,h⟩
  apply le_antisymm _ l
  by_contra! v
  obtain ⟨n,g,_⟩ := lt_step s v
  exact g.not_gt ((covered_iff (p.next n (s.always n))).mp (h n))

/-- At a prescribed row the boundary may coincide with the prefix itself. -/
theorem edge_test (n : ℕ) (p : IBLP.Path D X) (e : R X = κ) :
    edge n <+: X ↔ (∀ j, Covered (op (edge n) j)) ∧ ∃ k, Bounds (edge k) := by
  rw [edge_interval n p,e,←K_below]
  apply and_congr_left'
  have s := sound030.ofPath (edge_path n)
  have u (j : ℕ) := covered_iff ((edge_path n).next j (s.always j))
  constructor
  · intro h j
    have ne := List.ne_nil_of_length_pos (show 0 < (edge n).length by rw [edge_len];omega)
    exact (u j).mpr ((step_lt s ⟨ne,j,rfl⟩).trans_le h)
  intro a
  by_contra! v
  obtain ⟨j,g,_⟩ := lt_step s v
  exact g.not_gt ((u j).mp (a j))

open BranchCheck StepUp
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def js := op adj 2
def head13 := (op adj 3).take 13
def slot (i : ℕ) := run op head13 (List.replicate i 1)
def stem := [3,0,1,2,0,0,0,0] ++ List.replicate 11 1 ++ [2,0,0,2,2,0,0,0,0]

theorem adj_route : fromLimit 0 stem = adj := by
  have e : fromLimit 0 ([3,0,1,2,0,0,0,0] ++ List.replicate 11 1) = cut 31 := by
    change fromLimit 0 ([3,0,1] ++ ([2,0,0,0,0] ++ List.replicate 11 1)) = _
    unfold fromLimit run
    rw [List.foldl_append]
    change run op (fromLimit 0 [3,0,1]) _ = _
    rw [addresses.2.1];exact V 11 (by decide)
  unfold stem fromLimit run
  rw [List.foldl_append]
  change run op (fromLimit 0 ([3,0,1,2,0,0,0,0] ++ List.replicate 11 1)) _ = _
  rw [e];cbv

theorem js_route : fromLimit 0 (stem ++ [2]) = js := by
  unfold fromLimit run
  rw [List.foldl_append]
  exact congrArg (fun X => op X 2) adj_route

theorem slot_route (i : ℕ) :
    fromLimit 0 (stem ++ [3,0,0] ++ List.replicate i 1) = slot i := by
  unfold fromLimit run
  rw [List.foldl_append,List.foldl_append]
  have t : run op (fromLimit 0 stem) [3,0,0] = head13 := by rw [adj_route];cbv
  exact congrArg (fun X => run op X (List.replicate i 1)) t

theorem js_eq : js = cut 32 ++ [⟨3,[0,1,2,7,8],[]⟩,⟨1,[7,8,9],[]⟩,
    ⟨2,[7,8,9,10],[]⟩,⟨3,[7,8,9,10,11],[]⟩,⟨3,[7,8,9,10,11,12],[11]⟩] := by cbv

private theorem adj_D : IBLP.Path D adj := (IBLP.Path.single _ _ (sound030.always 1)).trans adj_path

theorem js_path : IBLP.Path D js := adj_D.next 2 (adj_sound.always 2)

theorem slot_path (i : ℕ) : IBLP.Path D (slot i) := by
  have q : IBLP.Path D head13 := (adj_D.next 3 (adj_sound.always 3)).trans
    (.ofPrefix (List.take_prefix _ _))
  exact q.trans ((sound030.ofPath q).paths.mp ⟨_,rfl⟩)

theorem slot_next (i : ℕ) : slot (i+1) = op (slot i) 1 := by
  rw [slot,List.replicate_succ',run,List.foldl_append];rfl

theorem slot_table : slot 6 = js ++ [⟨2,[7,8,9,13],[]⟩] ∧
    slot 12 = js ++ [⟨3,[0,1,2,7,13],[]⟩] ∧
    slot 18 = js ++ [⟨1,[0,13],[]⟩] ∧ slot 19 = js := by
  have t : head13 = js ++ [⟨3,[7,8,9,11,13],[]⟩] := by cbv
  unfold slot
  rw [t,js_eq]
  decide +kernel

/-- Remaining literal thirteenth rows above the four-point threshold. -/
def rows13 : List Line :=
  [⟨3,[7,8,9,11,13],[]⟩, ⟨3,[0,1,2,11,13],[]⟩, ⟨1,[11,13],[]⟩,
   ⟨3,[7,8,9,10,13],[]⟩, ⟨3,[0,1,2,10,13],[]⟩, ⟨1,[10,13],[]⟩, ⟨2,[7,8,9,13],[]⟩]

theorem rows13_eq : ∀ i : Fin 7, slot i = js ++ [rows13[i.val]'i.isLt] := by
  have t : head13 = js ++ [⟨3,[7,8,9,11,13],[]⟩] := by cbv
  simp_rw [slot,t,js_eq]
  decide +kernel

theorem slot_shape : ∀ i : Fin 19, (slot i).length=13 ∧ js <+: slot i := by
  have t : head13 = js ++ [⟨3,[7,8,9,11,13],[]⟩] := by cbv
  simp_rw [slot,t,js_eq,List.prefix_iff_eq_take]
  decide +kernel

private theorem slot_len {i : ℕ} (h : i<19) : (slot i).length=13 := (slot_shape ⟨i,h⟩).1

private theorem slot_lt {i : ℕ} (h : i<19) : R (slot (i+1)) < R (slot i) := by
  rw [slot_next]
  exact step_lt (sound030.ofPath (slot_path i))
    ⟨List.ne_nil_of_length_pos (by rw [slot_len h];decide),1,rfl⟩

theorem slot_order {i j : ℕ} (h : i<j) (b : j≤19) : R (slot j) < R (slot i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|rfl
    · exact (slot_lt b).trans (ih h (by omega))
    exact slot_lt b

theorem js_bounds : R (cut 32) < R js ∧ R js < R (slot 12) ∧ R (slot 12) < R (slot 6) ∧
    R (slot 6) < R head13 ∧ R head13 < R adj ∧ R adj < R (cut 31) := by
  have a := slot_order (i:=12) (j:=19) (by decide) (by decide)
  rw [slot_table.2.2.2] at a
  have b := adj_D.next 3 (adj_sound.always 3)
  refine ⟨?_,a,slot_order (by decide) (by decide),slot_order (i:=0) (by decide) (by decide),
    (Star.down b (.ofPrefix (List.take_prefix _ _))).trans_lt
      (step_lt adj_sound ⟨by rw [adj_eq];decide,3,rfl⟩),place.2.2.trans A_location.2.2.1⟩
  apply proper_lt (sound030.ofPath js_path)
  · rw [js_eq];exact List.prefix_append _ _
  rw [js_eq];decide

def jsLink : Link := ⟨js,7,by rw [js_eq];decide,(sound030.ofPath js_path).rows⟩

theorem slot12_repeats : Repeats (slot 12) jsLink := by
  have e : slot 12 = TR.anchor jsLink.first jsLink.base := by
    change slot 12 = TR.anchor js 7
    rw [slot_table.2.1,js_eq];rfl
  have q := slot_path 12
  rw [e] at q ⊢
  have a := children_cofinal q (by simp)
  simp_rw [TR.anchor_full jsLink q] at a
  exact ⟨TR.anchor_full jsLink q,a⟩

theorem slot12_least : IsLeast {a | JoinClosed jsLink a} (R (slot 12)) :=
  repeat_least (slot_path 12) slot12_repeats

private theorem row_cell {A Y : Diagram} {k : ℕ} (p : IBLP.Path D X) (q : IBLP.Path D Y)
    (pre : A <+: op Y k) (l : R A ≤ R X) (h : R X < R Y) : A <+: X := by
  have a := (q.next k ((sound030.ofPath q).always k)).trans (.ofPrefix pre)
  exact cell q p pre (fun d => l.not_gt ((rank_lt_iff p a).mpr d)) ((rank_lt_iff p q).mp h)

theorem slot_cone {i : ℕ} (b : i < 19) (p : IBLP.Path D X) (h : R X < R adj) :
    slot i <+: X ↔ R (slot i) ≤ R X ∧ R X < R (if i=0 then adj else slot (i-1)) := by
  cases i with
  | zero =>
    exact ⟨fun u => ⟨Star.down p (.ofPrefix u),h⟩,
      fun w => row_cell (k:=3) p adj_D (List.take_prefix _ _) w.1 h⟩
  | succ i =>
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [slot_next]
    apply TR.exact_interval (slot_path i) p
    · rw [←slot_next,slot_len b,slot_len (by omega)]
    exact List.ne_nil_of_length_pos (by rw [slot_len (by omega)];decide)

theorem slot_exact (p : IBLP.Path D X) (l : R js < R X) (h : R X < R adj) :
    ∃! i : ℕ, i < 19 ∧ slot i <+: X := by
  classical
  have z : R (slot 18) = Order.succ (R js) := by
    have s := sound030.ofPath (slot_path 18)
    rw [slot_table.2.2.1] at s ⊢
    rw [succ_eq s (by simp) (by rw [lastLine];rfl),List.dropLast_concat]
  have a : ∃ i : ℕ, R (slot i) ≤ R X := ⟨18,z.le.trans (Order.succ_le_iff.mpr l)⟩
  let k := Nat.find a
  have b : k < 19 := Nat.lt_succ_of_le (Nat.find_min' a (m:=18) (z.le.trans (Order.succ_le_iff.mpr l)))
  have u : slot k <+: X := by
    apply (slot_cone b p h).mpr
    refine ⟨Nat.find_spec a,?_⟩
    split
    · exact h
    exact lt_of_not_ge (Nat.find_min a (show k-1 < k by omega))
  refine ⟨k,⟨b,u⟩,?_⟩
  rintro i ⟨t,v⟩
  have eq := (List.prefix_of_prefix_length_le v u (by rw [slot_len b,slot_len t])).eq_of_length
    (by rw [slot_len b,slot_len t])
  rcases lt_trichotomy i k with m|m|m
  · exact ((slot_order m b.le).ne (congrArg R eq.symm)).elim
  · exact m
  exact ((slot_order m t.le).ne (congrArg R eq)).elim

theorem slot_bound (p : IBLP.Path D X) (h : R X < R adj) {k : ℕ} (b : k<19)
    (l : R (slot k) ≤ R X) : ∃! i : ℕ, i ≤ k ∧ slot i <+: X := by
  have a : R js < R (slot k) := by
    rw [←slot_table.2.2.2]
    exact slot_order b le_rfl
  obtain ⟨i,⟨t,u⟩,w⟩ := slot_exact p (a.trans_le l) h
  refine ⟨i,⟨?_,u⟩,fun j v => w j ⟨v.1.trans_lt b,v.2⟩⟩
  by_contra! g
  have c := ((slot_cone t p h).mp u).2
  rw [if_neg (by omega)] at c
  rcases (show k ≤ i-1 by omega).eq_or_lt with d|d
  · rw [←d] at c
    exact l.not_gt c
  exact (slot_order d (by omega)).not_ge (l.trans c.le)

/-- Once the candidate is in the last seven-row interval, this separates
    the remaining cones by actual row prefixes. -/
theorem last_cell (p : IBLP.Path D X) (l : R js < R X) (h : R X < R (cut 31)) :
    (E <+: X ∧ R E ≤ R X) ∨
    (op E 2 <+: X ∧ R (op E 2) ≤ R X ∧ R X < R E) ∨
    (adj <+: X ∧ R adj ≤ R X ∧ R X < R (op E 2)) ∨
    ((∃! i : ℕ, i < 19 ∧ slot i <+: X) ∧ R X < R adj) := by
  rcases lt_or_ge (R X) (R E) with a|a
  · rcases lt_or_ge (R X) (R (op E 2)) with b|b
    · rcases lt_or_ge (R X) (R adj) with c|c
      · exact .inr (.inr (.inr ⟨slot_exact p l c,c⟩))
      have q := E_path.next 2 ((sound030.ofPath E_path).always _)
      exact .inr (.inr (.inl ⟨row_cell (k:=2) p q (List.take_prefix _ _) c b,c,b⟩))
    exact .inr (.inl ⟨row_cell (k:=2) p E_path (List.prefix_refl _) b a,b,a⟩)
  exact .inl ⟨row_cell (k:=2) p (reachable 31 (by decide)) (List.take_prefix _ _) a h,a⟩

/-- All 32 candidates occur above the old starred lower bound as graph
    prefixes. This says nothing about which one the theory selects. -/
theorem plausible (i : ℕ) (a : 1 ≤ i) (b : i ≤ 32) :
    ∃ X, Standard X ∧ R js < R X ∧ R X < R (op D 2) ∧ X.take 7 = cut i := by
  have f := (realized a (b.trans (by decide))).1
  rcases b.eq_or_lt with rfl|c
  · have t := js_bounds.2.1.trans js_bounds.2.2.1
    have v := js_bounds.2.2.2.1.trans (js_bounds.2.2.2.2.1.trans js_bounds.2.2.2.2.2)
    have g := (realized (i:=31) (by decide) (by decide)).1
    have k : IBLP.Path D (op D 2) := .single _ _ (sound030.always _)
    refine ⟨slot 6,(fromD (slot_path 6)).1,t,
      v.trans ((rank_lt_iff g.path k).mpr g.2.2),?_⟩
    rw [slot_table.1,js_eq];rfl
  have r : R (cut 31) ≤ R (cut i) := Star.down f.path
    ((path_exact (by omega) (by decide)).mpr (by omega))
  refine ⟨cut i,f.1,?_,(rank_lt_iff f.path (.single _ _ (sound030.always _))).mpr f.2.2,
    prefix7 f.path (realized a (by omega)).2⟩
  exact (js_bounds.2.1.trans (js_bounds.2.2.1.trans (js_bounds.2.2.2.1.trans
    (js_bounds.2.2.2.2.1.trans js_bounds.2.2.2.2.2)))).trans_le r

/-- Hypotheses are confined to the two paper bounds. The suffix is a
    genuine run on the unshifted diagram, with no claim of computability. -/
theorem K_window32 (lo : R js < κ) (hi : κ < R (op D 2)) :
    ∃! X, Standard X ∧ StrictType X κ ∧ R X = κ ∧
      (∃ w, fromLimit 0 ([3,0,2] ++ w) = X) ∧
      ∃! i : ℕ, 1 ≤ i ∧ i ≤ 32 ∧ X.take 7 = cut i := by
  have low := (HiddenPair.location.1.trans js_bounds.1).trans lo
  obtain ⟨X,⟨s,e,t,⟨i,⟨a,b,u⟩,w⟩⟩,_⟩ := rank_cells low hi
  have p := inside_of_rank s (e.symm ▸ low) (e.symm ▸ hi)
  have c : i ≤ 32 := by
    have v := ((exact_cells p).2.1 i).mpr ⟨a,b,u⟩
    have g := (realized (i:=32) (by decide) (by decide)).2
    exact index_contra g v (List.le_of_lt ((rank_lt_iff (reachable 32 (by decide)) p.path).mp
      ((js_bounds.1.trans lo).trans_eq e.symm)))
  refine ⟨X,⟨s,t,e,?_,i,⟨a,c,u⟩,fun k f => w k ⟨f.1,by have := f.2.1;omega,f.2.2⟩⟩,?_⟩
  · have q := TR.order_path (IBLP.Path.single D 2 (sound030.always 2)) p.path (e.trans_lt hi).le
    obtain ⟨v,r⟩ := (sound030.next 2).paths.mpr q
    refine ⟨v,?_⟩
    unfold fromLimit run
    rw [List.foldl_append]
    change run op (fromLimit 0 [3,0,2]) v = X
    rw [addresses.1,endpoints.2.2];exact r
  intro Y g
  exact (unique_standard_rank low hi).unique ⟨g.1,g.2.2.1⟩ ⟨s,e⟩

open OneY.PairPTO (epsilonAbove epsilonAbove_fixed epsilonAbove_le)

/-- Closure of the proof spectrum under building finite Cantor words,
    iterating the construction over the natural numbers, and adding a top.
    The model-theoretic justification is separate. -/
def WordClosure : Prop :=
  ∀ Q, Bare.proves KNamed Q → ∃ T, Bare.proves KNamed T ∧ epsilonAbove Q.otp < T.otp

theorem jump (c : WordClosure) (p : IBLP.Path D X) (h : R X < κ) :
    epsilonAbove (R X) < κ := by
  obtain ⟨Q,q,e⟩ := (covered_iff p).mpr h
  obtain ⟨T,t,l⟩ := c Q q
  letI : IsWellOrder _ (earlier Q) := Q.wo
  letI := order_below p
  have a : R X < Q.otp := (strict_rank p).symm.trans_lt (Ordinal.type_lt_iff.mpr e)
  exact (epsilonAbove_le (a.trans (OneY.PairPTO.epsilonAbove_lt _))
    (epsilonAbove_fixed _)).trans_lt (l.trans_le (Bare.otp_le t))

theorem upper_side (c : WordClosure) : R P < κ ↔ R (cut 16) < κ := by
  rw [cut16_eq]
  exact ⟨jump c P_path,fun h => (OneY.PairPTO.epsilonAbove_lt _).trans h⟩

theorem K_rows (c : WordClosure) (p : Inside X) (e : R X = κ)
    (i : ℕ) (a : 1 ≤ i) (b : i ≤ 32) (t : X.take 7 = cut i) :
    (i ≤ 16 ∧ R (cut 16) < κ) ∨ (i = 19 ∧ X = P) ∨ (20 ≤ i ∧ κ < R P) := by
  have u := ((exact_cells p).2.1 i).mpr ⟨a,by omega,t⟩
  rcases lt_trichotomy (R P) κ with l|l|l
  · have f := (upper_side c).mp l
    have m := (rank_lt_iff (reachable 16 (by decide)) p.path).mp (f.trans_eq e.symm)
    exact .inl ⟨index_contra (realized (by decide) (by decide : 16 ≤ 36)).2 u (List.le_of_lt m),f⟩
  · have f := TR.same_rank p.path P_path (e.trans l.symm)
    rw [f] at t
    exact .inr (.inl ⟨cut_inj (by omega) (by decide : 19 ≤ 37) t.symm,f⟩)
  have m := (rank_lt_iff p.path P_path).mp (e.trans_lt l)
  refine .inr (.inr ⟨?_,l⟩)
  have z := index_contra u (realized (by decide) (by decide : 19 ≤ 36)).2 (List.le_of_lt m)
  exact lt_of_le_of_ne z (by rintro rfl; exact u.2.2.1 m)

theorem longest (p : IBLP.Path D X) (u : U <+: X) :
    ∃! m : ℕ, ∀ i : ℕ, edge i <+: X ↔ i ≤ m := by
  classical
  have v := ((U_cone p).mp u).2
  have e : ∃ i : ℕ, R X < R (edge i) := Ordinal.lt_iSup_iff.mp (v.trans_eq edge_limit)
  let m := Nat.find e
  have g : R X < R (edge m) := Nat.find_spec e
  have pos : 0<m := by
    by_contra! h
    rw [show m=0 by omega,edge_start.1] at g
    exact g.not_ge ((U_cone p).mp u).1
  have t (i : ℕ) : edge i <+: X ↔ i ≤ m-1 := by
    rw [edge_interval i p,and_iff_left v]
    constructor
    · intro a
      by_contra! b
      exact g.not_ge ((edge_inc.monotone (show m ≤ i by omega)).trans a)
    intro a
    exact le_of_not_gt (Nat.find_min e (show i<m by omega))
  refine ⟨m-1,t,?_⟩
  intro i h
  exact Nat.le_antisymm ((t i).mp ((h i).mpr le_rfl)) ((h _).mp ((t _).mpr le_rfl))

#print axioms grow_prefix
#print axioms grow_count
#print axioms P_expand
#print axioms P_limit
#print axioms U_cone
#print axioms first_closed
#print axioms edge_len
#print axioms edge_path
#print axioms edge_route
#print axioms edge_nested
#print axioms edge_inc
#print axioms edge_start
#print axioms edge_interval
#print axioms edge_limit
#print axioms covered_iff
#print axioms bounds_iff
#print axioms K_below
#print axioms K_above
#print axioms K_closure
#print axioms K_equal
#print axioms exact_test
#print axioms edge_test
#print axioms adj_route
#print axioms js_route
#print axioms slot_route
#print axioms js_eq
#print axioms js_path
#print axioms slot_path
#print axioms slot_next
#print axioms slot_table
#print axioms rows13_eq
#print axioms slot_shape
#print axioms slot_order
#print axioms js_bounds
#print axioms slot12_repeats
#print axioms slot12_least
#print axioms slot_cone
#print axioms slot_exact
#print axioms slot_bound
#print axioms last_cell
#print axioms plausible
#print axioms K_window32
#print axioms jump
#print axioms upper_side
#print axioms K_rows
#print axioms longest
end R5KAddress
