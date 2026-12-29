import OrdinalBridge.RankCells
import IBLPShift.Peak
import TR.Latch
import TR.Anchor
import TR.Corridor

/-! Exact ranks of the first three extensions on both sides of 0301,
    and a hierarchy of native limits strictly below the next extension. -/
set_option autoImplicit false
namespace OrdinalBridge
open IBLP IBLP.WF030 IBLP.Shift OneY.PairPTO Ordinal
open IBLP.Shift.TR (latch link series tile slide series_len limit_latch full_latch)
open OmegaY.PTO.Gap.Original (nextLimit)
open scoped Ordinal
noncomputable section
variable {X Y : Diagram}

private theorem times (ne : X ≠ []) (p : Path D (IBLP.Shift.extra X 0)) :
    R (IBLP.Shift.extra X 0) = R X * ω := by
  have q := p.trans (Path.append X _)
  let s : Link := ⟨X,0,Nat.zero_le _,(sound030.ofPath q).rows⟩
  exact s.times_omega rfl ne (clean q) (sound030.ofPath p)

theorem cut36_eq : R (cut 36) = Order.succ (R U) :=
  succ_eq (sound030.ofPath (reachable 36 (by decide))) (by decide) rfl

theorem cut35_eq : R (cut 35) = R U * ω :=
  times (X := U) (by decide) (reachable 35 (by decide))

theorem cut18_eq : R (cut 18) = Order.succ (R P) :=
  succ_eq (sound030.ofPath (reachable 18 (by decide))) (by decide) rfl

theorem cut17_eq : R (cut 17) = R P * ω :=
  times (X := P) (by decide) (reachable 17 (by decide))

theorem cut16_eq : R (cut 16) = epsilonAbove (R P) :=
  after_eq (X := P) (by decide) (reachable 16 (by decide))

/-- Starting with an epsilon step, append links back to the first new row. -/
def links (a : ℕ) : ℕ → Diagram
  | 0 => [⟨1,[0,1,a+1],[]⟩]
  | k+1 => links a k ++ [link (a+1) (a+k+2)]

def tower (k : ℕ) (X : Diagram) := X ++ links X.length k

def level : ℕ → Ordinal.{0} → Ordinal.{0}
  | 0 => epsilonAbove
  | k+1 => fun x => ⨆ j : ℕ, (level k)^[j+2] x

private theorem links_len (a k : ℕ) : (links a k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [links,ih]

private theorem tower_len (k : ℕ) (X : Diagram) :
    (tower k X).length = X.length+(k+1) := by rw [tower,List.length_append,links_len]

private theorem tower_latch (k : ℕ) (X : Diagram) :
    tower (k+1) X = latch X (links X.length k) := by
  rw [tower,links,latch,List.append_assoc,List.length_append,links_len]
  simp [Nat.add_assoc]

private theorem move_links (a k d : ℕ) (h : 0 < a) :
    (links a k).map (pushLine (fun x => if x < a+1 then x else x+d)) = links (a+d) k := by
  induction k with
  | zero => simp [links,pushLine,show a+1+d=a+d+1 by omega]; omega
  | succ k ih =>
    rw [links,List.map_append,ih,links]
    simp [pushLine,link,
      show a+1+d=a+d+1 by omega,show a+k+2+d=a+d+k+2 by omega]; omega

private theorem series_next (l : 0 < X.length) (k j : ℕ) :
    series X (links X.length k) (j+1) = tower k (series X (links X.length k) j) := by
  rw [series,tower,series_len,tile]
  exact congrArg (_ ++ ·) (move_links _ _ _ l)

private theorem series_path {W : Diagram} (p : Path D (latch X W)) (j : ℕ) :
    Path D (series X W j) := by
  match j with
  | 0 => exact (p.trans (Path.append _ _)).trans (Path.append _ _)
  | 1 => rw [IBLP.Shift.TR.series_one]; exact p.trans (Path.append _ _)
  | n+2 => rw [←full_latch p]; exact p.next _ ((sound030.ofPath p).always _)

theorem tower_rank (k : ℕ) (l : 0 < X.length) (p : Path D (tower k X)) :
    R (tower k X) = level k (R X) := by
  induction k generalizing X with
  | zero => exact after_eq (List.ne_nil_of_length_pos l) p
  | succ k ih =>
    rw [tower_latch] at p ⊢
    have h (j : ℕ) : R (series X (links X.length k) j) = (level k)^[j] (R X) := by
      induction j with
      | zero => rfl
      | succ j prev =>
        have q := series_path p (j+1)
        rw [series_next l] at q ⊢
        rw [ih (by rw [series_len];omega) q,prev,Function.iterate_succ_apply']
    rw [limit_latch p,level]
    exact iSup_congr fun n => h (n+2)

/-- The next two-point control has all finite towers as children. -/
def diagonal (X : Diagram) := latch (after X) [link (X.length+1) (X.length+2)]

def diagonalRank (x : Ordinal.{0}) := ⨆ j : ℕ, level (j+2) x

private theorem diagonal_series (X : Diagram) (j : ℕ) :
    series (after X) [link (X.length+1) (X.length+2)] j = tower j X := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [series,ih,tower,tower,links,←List.append_assoc]
    simp [tile,after,slide,pushLine,link,show X.length+2+j=X.length+j+2 by omega]

theorem diagonal_child (p : Path D (diagonal X)) (j : ℕ) :
    op (diagonal X) (j+2) = tower (j+2) X := by
  unfold diagonal at *
  rw [full_latch p,diagonal_series]

theorem tower_path (p : Path D (diagonal X)) (j : ℕ) : Path D (tower j X) := by
  rw [←diagonal_series]; exact series_path p _

theorem diagonal_rank (l : 0 < X.length) (p : Path D (diagonal X)) :
    R (diagonal X) = diagonalRank (R X) := by
  unfold diagonal at p ⊢
  rw [limit_latch p,diagonalRank]
  apply iSup_congr
  intro j
  rw [diagonal_series,tower_rank _ l (tower_path p _)]

private theorem tower_inc (p : Path D (diagonal X)) :
    StrictMono (fun j => R (tower j X)) := by
  apply strictMono_nat_of_lt_succ
  intro j
  apply proper_lt (sound030.ofPath (tower_path p (j+1)))
  · rw [tower,tower,links,←List.append_assoc]; exact List.prefix_append _ _
  intro e
  have h := congrArg List.length e
  rw [tower_len,tower_len] at h
  omega

private theorem tower_lt (p : Path D (diagonal X)) (k : ℕ) :
    R (tower k X) < R (diagonal X) := by
  have u := step_lt (sound030.ofPath p) (Y := op (diagonal X) (k+2))
    ⟨by simp [diagonal,latch],_,rfl⟩
  rw [diagonal_child p] at u
  exact (tower_inc p (show k<k+2 by omega)).trans u

private theorem peak_eq (l : 0 < X.length) (p : Path D (diagonal X)) :
    R (tower 1 X) = nextLimit (R X) := by
  have e : tower 1 X = peak X := by simp [tower,links,link,peak,after]
  rw [e]
  exact peak_type (e ▸ tower_path p 1) l

def toPeak := [2,0,0,0,1]
def toDiagonal := [2,0,0,0,2,0,0,0,0,0,1]

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem u_native : run op (cut 33) toPeak = tower 1 U ∧
    run op (cut 33) toDiagonal = diagonal U := by cbv

theorem p_native : run op (cut 15) toPeak = tower 1 P ∧
    run op (cut 15) toDiagonal = diagonal P := by cbv

theorem u_diagonal : Path D (diagonal U) :=
  u_native.2 ▸ below_run (reachable 33 (by decide)) toDiagonal

theorem p_diagonal : Path D (diagonal P) :=
  p_native.2 ▸ below_run (reachable 15 (by decide)) toDiagonal

theorem u_exact : R (run op (cut 33) toPeak) = nextLimit (R U) ∧
    R (run op (cut 33) toDiagonal) = diagonalRank (R U) ∧
    ∀ k, Path D (tower k U) ∧ R (tower k U) = level k (R U) := by
  rw [u_native.1,u_native.2]
  exact ⟨peak_eq (by decide) u_diagonal,diagonal_rank (by decide) u_diagonal,
    fun k => ⟨tower_path u_diagonal k,tower_rank k (by decide) (tower_path u_diagonal k)⟩⟩

theorem p_exact : R (run op (cut 15) toPeak) = nextLimit (R P) ∧
    R (run op (cut 15) toDiagonal) = diagonalRank (R P) ∧
    ∀ k, Path D (tower k P) ∧ R (tower k P) = level k (R P) := by
  rw [p_native.1,p_native.2]
  exact ⟨peak_eq (by decide) p_diagonal,diagonal_rank (by decide) p_diagonal,
    fun k => ⟨tower_path p_diagonal k,tower_rank k (by decide) (tower_path p_diagonal k)⟩⟩

private theorem gaps (l : 0 < X.length) (p : Path D (diagonal X)) :
    epsilonAbove (R X) < nextLimit (R X) ∧ nextLimit (R X) < diagonalRank (R X) ∧
    StrictMono (fun j => level j (R X)) ∧ ∀ j, level j (R X) < diagonalRank (R X) := by
  have e : R (tower 0 X) = epsilonAbove (R X) := tower_rank 0 l (tower_path p _)
  rw [←e,←peak_eq l p,←diagonal_rank l p]
  refine ⟨tower_inc p (show 0 < 1 by decide),tower_lt p 1,?_,?_⟩
  · intro i j h
    change level i (R X) < level j (R X)
    rw [←tower_rank i l (tower_path p _),←tower_rank j l (tower_path p _)]
    exact tower_inc p h
  intro j
  rw [←tower_rank j l (tower_path p _)]
  exact tower_lt p _

theorem u_gaps : epsilonAbove (R U) < nextLimit (R U) ∧
    nextLimit (R U) < diagonalRank (R U) ∧ diagonalRank (R U) < R (cut 33) ∧
    StrictMono (fun j => level j (R U)) ∧ ∀ j, level j (R U) < diagonalRank (R U) := by
  obtain ⟨a,b,c,d⟩ := gaps (by decide) u_diagonal
  refine ⟨a,b,?_,c,d⟩
  rw [←diagonal_rank (by decide) u_diagonal]
  exact (rank_lt_iff u_diagonal (reachable 33 (by decide))).mpr (by decide)

theorem p_gaps : epsilonAbove (R P) < nextLimit (R P) ∧
    nextLimit (R P) < diagonalRank (R P) ∧ diagonalRank (R P) < R (cut 15) ∧
    StrictMono (fun j => level j (R P)) ∧ ∀ j, level j (R P) < diagonalRank (R P) := by
  obtain ⟨a,b,c,d⟩ := gaps (by decide) p_diagonal
  refine ⟨a,b,?_,c,d⟩
  rw [←diagonal_rank (by decide) p_diagonal]
  exact (rank_lt_iff p_diagonal (reachable 15 (by decide))).mpr (by decide)

/-- Strictly increasing, cofinal native ranks from branch 2 onwards. -/
theorem children_cofinal (p : Path D X) (v : 0 < (active X).pivot) :
    StrictMono (fun n => R (op X (n+2))) ∧ R X = ⨆ n : ℕ, R (op X (n+2)) := by
  have s := sound030.ofPath p
  refine ⟨strictMono_nat_of_lt_succ fun n => ?_,expand_lim s v⟩
  apply proper_lt (s.next _) (s.nested (by omega))
  intro e
  rw [expand_op v,expand_op v] at e
  exact (expand_grows (bare_of s v).toFrame (n+1)).ne (congrArg List.length e)

theorem all_limit_cuts (i : ℕ) (b : i ≤ 37) (n : i ≠ 18) (m : i ≠ 36) :
    StrictMono (fun j => R (op (cut i) (j+2))) ∧
    R (cut i) = ⨆ j : ℕ, R (op (cut i) (j+2)) := by
  have t : ∀ j : Fin 38, j.val ≠ 18 → j.val ≠ 36 → 0 < (active (cut j)).pivot := by decide
  exact children_cofinal (reachable i b) (t ⟨i,by omega⟩ n m)

/-- The literal five-row tiles in the two expansions at point 2. -/
def tileU : Diagram := U.drop 1
def tileP : Diagram := P.drop 1
def tileRoot : Diagram := [⟨1,[0,1],[]⟩]

private theorem tile_prefix (W : Diagram)
    (head : four <+: tileRoot ++ W) (j : ℕ) :
    four <+: series tileRoot W (j+1) := by
  induction j with
  | zero => rw [IBLP.Shift.TR.series_one];exact head
  | succ j ih => exact ih.trans (List.prefix_append _ _)

private theorem tile_gap (W : Diagram) (p : Path D (latch tileRoot W))
    (start : ∃ t, W=⟨1,[0,1,2],[]⟩::⟨2,[0,1,2,3],[]⟩::⟨1,[2,3,4],[]⟩::t)
    (j : ℕ) :
    R (series tileRoot W (j+1)) < nextLimit (R (series tileRoot W (j+1))) ∧
    nextLimit (R (series tileRoot W (j+1))) < R (series tileRoot W (j+2)) := by
  let T := series tileRoot W (j+1)
  have a : four <+: tileRoot ++ W := by obtain ⟨t,e⟩ := start; rw [e];exact ⟨t,rfl⟩
  have f : four <+: T := tile_prefix W a j
  have lt : 0 < T.length := Nat.lt_of_lt_of_le (by decide) f.length_le
  have c : closedTop T <+: series tileRoot W (j+2) := by
    rw [series]
    change closedTop T <+: T ++ tile tileRoot W (j+1)
    obtain ⟨t,e⟩ := start
    have m : T.length = 1+(j+1)*W.length := series_len ..
    rw [closedTop,after,List.append_assoc,m,tile]
    have v : tileRoot.length=1 := rfl
    rw [v,show slide (1+1) W.length (j+1) = fun x =>
         if x<2 then x else x+((j+1)*W.length) by rfl]
    generalize (j+1)*W.length = d
    simp only [e,List.map_cons,
      pushLine,List.map_nil,List.singleton_append]
    simp [List.IsPrefix]; omega
  have q := series_path p (j+2)
  have u := q.trans (Path.ofPrefix c)
  have k := u.next 1 ((sound030.ofPath u).always 1)
  have e := closed_hop f (sound030.ofPath u)
  have g := step_lt (sound030.ofPath u) (Y:=peak T) ⟨by simp [closedTop],1,e.symm⟩
  rw [e] at k
  change R T < nextLimit (R T) ∧ nextLimit (R T) < _
  rw [←peak_type k lt]
  refine ⟨proper_lt (sound030.ofPath k)
    ((List.prefix_append _ _).trans (List.prefix_append _ _)) ?_,g.trans_le ?_⟩
  · intro eq
    have h := congrArg List.length eq
    simp [peak,after] at h
  by_cases eq : closedTop T = series tileRoot W (j+2)
  · exact (congrArg Shift.R eq).le
  exact (proper_lt (sound030.ofPath q) c eq).le

private theorem interleave {a : Ordinal.{0}} {f g : ℕ → Ordinal.{0}}
    (eq : a = ⨆ n, f n) (gap : ∀ n, f n < g n ∧ g n < f (n+1)) :
    StrictMono g ∧ a = ⨆ n, g n := by
  refine ⟨strictMono_nat_of_lt_succ (fun n => (gap n).2.trans (gap (n+1)).1),?_⟩
  rw [eq]
  exact le_antisymm (Ordinal.iSup_le_iff.mpr fun n => (gap n).1.le.trans
    (le_ciSup bddAbove_of_small n)) (Ordinal.iSup_le_iff.mpr fun n =>
      (gap n).2.le.trans (le_ciSup bddAbove_of_small (n+1)))

private theorem fixed_of_sup {a : Ordinal.{0}} {f : ℕ → Ordinal.{0}}
    (eq : a = ⨆ n, f n) (h : ∀ n, ω ^ f n = f n) : ω ^ a = a := by
  rw [eq,(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
  exact iSup_congr h

private theorem limit_fixed (a : Ordinal.{0}) : ω ^ nextLimit a = nextLimit a := by
  refine le_antisymm ?_ (isNormal_opow one_lt_omega0).strictMono.le_apply
  rw [nextLimit,(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le_iff.mpr
  intro n
  refine le_trans ?_ (le_ciSup bddAbove_of_small (n+1))
  rw [Function.iterate_succ_apply']
  exact (opow_le_opow_right omega0_pos (epsilonAbove_lt _).le).trans
    ((epsilonAbove_fixed _).le)

/-- Each stage is followed by a strictly intermediate epsilon-iteration limit. -/
def PeakSequence (X W : Diagram) : Prop :=
  let f := fun n => R (series tileRoot W (n+2))
  let g := fun n => nextLimit (f n)
  (∀ n, op X (n+2) = series tileRoot W (n+2)) ∧
  (∀ n, f n < g n ∧ g n < f (n+1)) ∧
  StrictMono g ∧ R X = ⨆ n, g n

private theorem peak_sequence (W : Diagram) (p : Path D (latch tileRoot W))
    (start : ∃ t, W=⟨1,[0,1,2],[]⟩::⟨2,[0,1,2,3],[]⟩::⟨1,[2,3,4],[]⟩::t) :
    PeakSequence (latch tileRoot W) W := by
  have h := fun n => tile_gap W p start (n+1)
  exact ⟨full_latch p,h,interleave (g:=fun n => nextLimit (R (series tileRoot W (n+2))))
    (limit_latch p) h⟩

theorem cut33_eq : PeakSequence (cut 33) tileU :=
  peak_sequence tileU (reachable 33 (by decide)) ⟨U.drop 4,rfl⟩

theorem cut15_eq : PeakSequence (cut 15) tileP :=
  peak_sequence tileP (reachable 15 (by decide)) ⟨P.drop 4,rfl⟩

theorem cut33_fixed : ω ^ R (cut 33) = R (cut 33) :=
  fixed_of_sup cut33_eq.2.2.2 (fun _ => limit_fixed _)

theorem cut15_fixed : ω ^ R (cut 15) = R (cut 15) :=
  fixed_of_sup cut15_eq.2.2.2 (fun _ => limit_fixed _)

/-- A period-two line moves 0 to 2 and translates every positive point. -/
def gateTwo (X : Diagram) := X ++ [⟨2,[0,1,2,X.length+1],[]⟩]

private theorem gate_pivot (X : Diagram) : (active (gateTwo X)).pivot = 1 := by
  simp [active,gateTwo,Line.pivot,Line.atN,Line.count]

private theorem gate_len (X : Diagram) : (gateTwo X).length = X.length+1 := by
  simp [gateTwo]

private theorem gate_drop (X : Diagram) : (gateTwo X).dropLast = X := List.dropLast_concat

private theorem gate_map (s : Link) (b : s.base = 2) :
    (active (gateTwo s.first)).ap (gateTwo s.first).length = s.addr := by
  funext x
  rw [gate_len,show active (gateTwo s.first) = ⟨2,[0,1,2,s.first.length+1],[]⟩ by
    simp [active,gateTwo]]
  cases x with
  | zero => rw [s.zero,b]; rfl
  | succ x =>
    change (if x+1<0 then _ else if 1≤x+1 then x+1+(s.first.length+1-1) else _) = _
    rw [if_neg (by omega),if_pos (by omega),s.succ];omega

private theorem gate_copy (s : Link) (b : s.base = 2) :
    copy (gateTwo s.first) = s.join (gateTwo s.first) := by
  rw [copy,gate_drop,gate_pivot,Nat.sub_self,List.drop_zero,Link.join]
  apply congrArg (s.first ++ ·)
  apply List.map_congr_left
  intro r _
  have ok (v : ℕ) : survives (gateTwo s.first) (active (gateTwo s.first)) r v = true := by
    rw [survives,gate_pivot,List.find?_eq_none.mpr (by
      intro x m
      have : 0<x := Nat.lt_of_le_of_lt (Nat.zero_le _) (chase_pos m)
      simp;omega)]
  rw [transfer,List.filter_eq_self.mpr (fun _ _ => ok _),gate_map s b]
  rfl

private theorem gate_step (s : Link) (b : s.base = 2) (p : Path D (gateTwo s.first)) (n : ℕ) :
    op (gateTwo s.first) (n+2) = s.rep (n+2) := by
  have v : 0 < (active (gateTwo s.first)).pivot := by rw [gate_pivot];decide
  have f := bare_of (sound030.ofPath p) v
  have cp (j : ℕ) : (copies (gateTwo s.first) j).dropLast = s.rep (j+1) := by
    induction j with
    | zero => simp [copies,gate_drop,Link.rep,repeatFrom]
    | succ j ih =>
      have ne := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (f.all j).room)
      rw [Link.copies_tail,gate_copy s b,s.copies_eq f,s.drop ne,ih,s.rep_next (j+1)]
  have q : Path D s.first := p.trans (Path.ofPrefix (List.prefix_append _ _))
  have h := s.rep_rows (clean q) (n+2)
  have d : s.first ++ (s.rep (n+2)).drop s.first.length = s.rep (n+2) :=
    List.prefix_iff_eq_append.mp (List.prefix_append _ _)
  rw [expand_op v,expand,cp,gate_len,Nat.add_sub_cancel,gate_drop]
  rw [dry (by rw [d];exact h.2) (by rw [d];exact h.1),d]

/-- A positive initial segment closed under attachment of a fixed prefix.
    Standardness of every resulting word is part of the closure condition. -/
def JoinClosed (s : Link) (a : Ordinal.{0}) : Prop :=
  0 < a ∧ ∀ Y, Path D Y → R Y < a → Path D (s.join Y) ∧ R (s.join Y) < a

private theorem join_path (s : Link) (p : Path D X) (q : Path D (s.join X))
    (h : Path X Y) : Path (s.join X) (s.join Y) := by
  induction h with
  | here => exact .here _
  | @next Z prev n _ ih =>
    have r := p.trans prev
    have t := sound030.ofPath (q.trans ih)
    by_cases e : Z = []
    · subst Z
      have f : op [] n = [] := by rw [op,if_pos (.inr rfl)];rfl
      rw [f];exact ih
    by_cases v : (active Z).pivot=0
    · rw [op,if_pos (.inr v),←s.drop e]
      exact ih.trans (Path.ofPrefix (List.dropLast_prefix _))
    rw [←s.op_eq (sound030.ofPath r) (clean r).kinds (by omega)]
    exact ih.next _ (t.always _)

private theorem join_le (s : Link) (p : Path D X) (q : Path D (s.join X))
    (r : Path D Y) (le : R Y ≤ R X) : Path D (s.join Y) ∧ R (s.join Y) ≤ R (s.join X) := by
  have h := join_path s p q (TR.order_path p r le)
  refine ⟨q.trans h,?_⟩
  rcases pathCases h with e|d
  · exact (congrArg Shift.R e.symm).le
  exact (des_lt (sound030.ofPath q) d).le

def Repeats (X : Diagram) (s : Link) : Prop :=
  (∀ n, op X (n+2) = s.rep (n+2)) ∧
  StrictMono (fun n => R (s.rep (n+2))) ∧ R X = ⨆ n : ℕ, R (s.rep (n+2))

private theorem repeats (s : Link) (p : Path D X) (v : 0 < (active X).pivot)
    (e : ∀ n, op X (n+2) = s.rep (n+2)) : Repeats X s := by
  have c := children_cofinal p v
  simp_rw [e] at c
  exact ⟨e,c⟩

theorem repeat_least {s : Link} (p : Path D X) (h : Repeats X s) :
    IsLeast {a | JoinClosed s a} (R X) := by
  have r (n : ℕ) : Path D (s.rep (n+2)) := by
    rw [←h.1]; exact p.next _ ((sound030.ofPath p).always _)
  have lt (n : ℕ) : R (s.rep (n+2)) < R X := by
    rw [h.2.2]
    exact Ordinal.lt_iSup_iff.mpr ⟨n+1,h.2.1 (Nat.lt_succ_self n)⟩
  constructor
  · refine ⟨bot_le.trans_lt (lt 0),?_⟩
    intro Y q lo
    rw [h.2.2,Ordinal.lt_iSup_iff] at lo
    obtain ⟨n,hn⟩ := lo
    obtain ⟨w,le⟩ := join_le s (r n) (r (n+1)) q hn.le
    exact ⟨w,le.trans_lt (lt (n+1))⟩
  intro a ha
  have all (j : ℕ) : Path D (s.rep j) ∧ R (s.rep j) < a := by
    induction j with
    | zero =>
      exact ⟨Path.ofPrefix List.nil_prefix,by change R [] < a;rw [rank_empty];exact ha.1⟩
    | succ j ih => exact ha.2 _ ih.1 ih.2
  rw [h.2.2]
  exact Ordinal.iSup_le_iff.mpr fun n => (all (n+2)).2.le

def uLink (a : ℕ) (h : a ≤ 6) : Link :=
  ⟨U,a,h,(sound030.ofPath (reachable 37 (by decide))).rows⟩
def pLink (a : ℕ) (h : a ≤ 6) : Link :=
  ⟨P,a,h,(sound030.ofPath (reachable 19 (by decide))).rows⟩

theorem cut32_eq : Repeats (cut 32) (uLink 2 (by decide)) :=
  repeats _ (reachable 32 (by decide)) (by decide)
    (gate_step (uLink 2 (by decide)) rfl (reachable 32 (by decide)))

theorem cut14_eq : Repeats (cut 14) (pLink 2 (by decide)) :=
  repeats _ (reachable 14 (by decide)) (by decide)
    (gate_step (pLink 2 (by decide)) rfl (reachable 14 (by decide)))

theorem cut32_least : IsLeast {a | JoinClosed (uLink 2 (by decide)) a} (R (cut 32)) :=
  repeat_least (reachable 32 (by decide)) cut32_eq

theorem cut14_least : IsLeast {a | JoinClosed (pLink 2 (by decide)) a} (R (cut 14)) :=
  repeat_least (reachable 14 (by decide)) cut14_eq

private theorem anchor_repeats (s : Link) (p : Path D (TR.anchor s.first s.base)) :
    Repeats (TR.anchor s.first s.base) s :=
  repeats s p (by simp) (TR.anchor_full s p)

theorem cut30_closure : Repeats (cut 30) (uLink 3 (by decide)) ∧
    IsLeast {a | JoinClosed (uLink 3 (by decide)) a} (R (cut 30)) := by
  have h := anchor_repeats (uLink 3 (by decide)) (reachable 30 (by decide))
  exact ⟨h,repeat_least (reachable 30 (by decide)) h⟩

theorem cut27_closure : Repeats (cut 27) (uLink 4 (by decide)) ∧
    IsLeast {a | JoinClosed (uLink 4 (by decide)) a} (R (cut 27)) := by
  have h := anchor_repeats (uLink 4 (by decide)) (reachable 27 (by decide))
  exact ⟨h,repeat_least (reachable 27 (by decide)) h⟩

theorem cut24_closure : Repeats (cut 24) (uLink 5 (by decide)) ∧
    IsLeast {a | JoinClosed (uLink 5 (by decide)) a} (R (cut 24)) := by
  have h := anchor_repeats (uLink 5 (by decide)) (reachable 24 (by decide))
  exact ⟨h,repeat_least (reachable 24 (by decide)) h⟩

theorem cut22_closure : Repeats (cut 22) (uLink 6 (by decide)) ∧
    IsLeast {a | JoinClosed (uLink 6 (by decide)) a} (R (cut 22)) := by
  have h := anchor_repeats (uLink 6 (by decide)) (reachable 22 (by decide))
  exact ⟨h,repeat_least (reachable 22 (by decide)) h⟩

theorem cut12_closure : Repeats (cut 12) (pLink 3 (by decide)) ∧
    IsLeast {a | JoinClosed (pLink 3 (by decide)) a} (R (cut 12)) := by
  have h := anchor_repeats (pLink 3 (by decide)) (reachable 12 (by decide))
  exact ⟨h,repeat_least (reachable 12 (by decide)) h⟩

theorem cut9_closure : Repeats (cut 9) (pLink 4 (by decide)) ∧
    IsLeast {a | JoinClosed (pLink 4 (by decide)) a} (R (cut 9)) := by
  have h := anchor_repeats (pLink 4 (by decide)) (reachable 9 (by decide))
  exact ⟨h,repeat_least (reachable 9 (by decide)) h⟩

theorem cut6_closure : Repeats (cut 6) (pLink 5 (by decide)) ∧
    IsLeast {a | JoinClosed (pLink 5 (by decide)) a} (R (cut 6)) := by
  have h := anchor_repeats (pLink 5 (by decide)) (reachable 6 (by decide))
  exact ⟨h,repeat_least (reachable 6 (by decide)) h⟩

theorem cut3_closure : Repeats (cut 3) (pLink 6 (by decide)) ∧
    IsLeast {a | JoinClosed (pLink 6 (by decide)) a} (R (cut 3)) := by
  have h := anchor_repeats (pLink 6 (by decide)) (reachable 3 (by decide))
  exact ⟨h,repeat_least (reachable 3 (by decide)) h⟩

/-- Insert one copy of W after V, translating every address in the old suffix
    above the boundary. No reference to any cut or to its children is needed. -/
def insertBlock (V W Y : Diagram) :=
  V ++ W ++ (Y.drop V.length).map (pushLine (slide (V.length+1) W.length 1))

/-- Closure is restricted to insertions which are themselves standard. -/
def BlockClosed (V W : Diagram) (a : Ordinal.{0}) : Prop :=
  R V < a ∧ ∀ Y, Path D Y → V <+: Y → R Y < a → Standard (insertBlock V W Y) →
    Path D (insertBlock V W Y) ∧ R (insertBlock V W Y) < a

private theorem lex_map {α β : Type} [LT α] [LT β] (f : α → β)
    (h : ∀ a b, a < b → f a < f b) {u v : List α} (l : u < v) : u.map f < v.map f := by
  change List.Lex (· < ·) u v at l
  change List.Lex (· < ·) (u.map f) (v.map f)
  induction l with
  | nil => exact .nil
  | rel t => exact .rel (h _ _ t)
  | cons _ ih => exact .cons ih

private theorem move_keys (f : ℕ → ℕ) (Z : Diagram) :
    keys (Z.map (pushLine f)) = (keys Z).map (List.map f) := by
  simp only [keys,List.map_map]
  refine List.map_congr_left (fun r _ => ?_)
  simp [Line.key,pushLine]

private theorem insert_increasing {V : Diagram} (W : Diagram) (u : V <+: X)
    (v : V <+: Y) (l : keys X < keys Y) : keys (insertBlock V W X) < keys (insertBlock V W Y) := by
  obtain ⟨A,rfl⟩ := u
  obtain ⟨B,rfl⟩ := v
  have t : keys A < keys B := by
    simp only [keys,List.map_append] at l ⊢
    induction V with
    | nil => exact l
    | cons _ _ ih => exact ih (List.lex_cons_iff.mp l)
  have m (Z : Diagram) : keys (insertBlock V W (V++Z)) =
      keys (V++W) ++ (keys Z).map (List.map (slide (V.length+1) W.length 1)) := by
    rw [insertBlock,List.drop_left,←move_keys,keys,List.map_append];rfl
  rw [m,m]
  apply List.Lex.append_left
  apply lex_map _ _ t
  intro a b h
  exact lex_map _ (by intros; unfold slide; split <;> split <;> omega) h

private theorem insert_series (V W : Diagram) (n : ℕ) :
    insertBlock V W (series V W n) = series V W (n+1) := by
  induction n with
  | zero => rw [TR.series_one,insertBlock,series,List.drop_length];simp
  | succ n ih =>
    have t : (tile V W n).map (pushLine (slide (V.length+1) W.length 1)) = tile V W (n+1) := by
      have e : slide (V.length+1) W.length 1 ∘ slide (V.length+1) W.length n =
          slide (V.length+1) W.length (n+1) := by
        funext x
        simp only [Function.comp_apply,slide,Nat.succ_mul]
        split_ifs <;> omega
      rw [tile,tile,List.map_map]
      refine List.map_congr_left (fun r _ => ?_)
      simp [pushLine,List.map_map,e]
    unfold insertBlock at ih
    rw [insertBlock,series,List.drop_append_of_le_length (by rw [series_len];omega),
      List.map_append,t,←List.append_assoc,
      ih,series.eq_2 V W (n+1)]

theorem block_least {V W : Diagram} (p : Path D (latch V W)) :
    IsLeast {a | BlockClosed V W a} (R (latch V W)) := by
  have i (n : ℕ) : V <+: series V W n := by
    induction n with
    | zero => exact List.prefix_refl _
    | succ n ih => exact ih.trans (List.prefix_append _ _)
  have l (n : ℕ) : R (series V W (n+2)) < R (latch V W) := by
    rw [←full_latch p]
    exact step_lt (sound030.ofPath p) ⟨by simp [latch],_,rfl⟩
  constructor
  · refine ⟨proper_lt (sound030.ofPath p)
      ((List.prefix_append _ _).trans (List.prefix_append _ _)) ?_,?_⟩
    · intro e
      have h := congrArg List.length e
      simp [latch] at h
    intro Y q v lo std
    rw [limit_latch p,Ordinal.lt_iSup_iff] at lo
    obtain ⟨n,h⟩ := lo
    have d := insert_increasing W v (i (n+2)) ((rank_lt_iff q (series_path p _)).mp h)
    rw [insert_series] at d
    have r := series_path p (n+3)
    have t := (initial030 _).mp ⟨std,List.le_trans (List.le_of_lt d) (path_le r)⟩
    exact ⟨t,((rank_lt_iff t r).mpr d).trans (l (n+1))⟩
  intro a ha
  have h (n : ℕ) : R (series V W n) < a := by
    induction n with
    | zero => exact ha.1
    | succ n ih =>
      have w := (fromD (series_path p (n+1))).1
      rw [←insert_series] at w ⊢
      exact (ha.2 _ (series_path p n) (i n) ih w).2
  rw [limit_latch p]
  exact Ordinal.iSup_le_iff.mpr fun n => (h (n+2)).le

theorem cut33_least : IsLeast {a | BlockClosed tileRoot tileU a} (R (cut 33)) :=
  block_least (V:=tileRoot) (W:=tileU) (reachable 33 (by decide))

theorem cut15_least : IsLeast {a | BlockClosed tileRoot tileP a} (R (cut 15)) :=
  block_least (V:=tileRoot) (W:=tileP) (reachable 15 (by decide))

theorem cut31_least : IsLeast {a | BlockClosed (U.take 2) (U.drop 2) a} (R (cut 31)) :=
  block_least (V:=U.take 2) (W:=U.drop 2) (reachable 31 (by decide))

theorem cut28_least : IsLeast {a | BlockClosed (U.take 3) (U.drop 3) a} (R (cut 28)) :=
  block_least (V:=U.take 3) (W:=U.drop 3) (reachable 28 (by decide))

theorem cut25_least : IsLeast {a | BlockClosed (U.take 4) (U.drop 4) a} (R (cut 25)) :=
  block_least (V:=U.take 4) (W:=U.drop 4) (reachable 25 (by decide))

theorem cut23_least : IsLeast {a | BlockClosed (U.take 5) (U.drop 5) a} (R (cut 23)) :=
  block_least (V:=U.take 5) (W:=U.drop 5) (reachable 23 (by decide))

theorem cut13_least : IsLeast {a | BlockClosed (P.take 2) (P.drop 2) a} (R (cut 13)) :=
  block_least (V:=P.take 2) (W:=P.drop 2) (reachable 13 (by decide))

theorem cut10_least : IsLeast {a | BlockClosed (P.take 3) (P.drop 3) a} (R (cut 10)) :=
  block_least (V:=P.take 3) (W:=P.drop 3) (reachable 10 (by decide))

theorem cut7_least : IsLeast {a | BlockClosed (P.take 4) (P.drop 4) a} (R (cut 7)) :=
  block_least (V:=P.take 4) (W:=P.drop 4) (reachable 7 (by decide))

theorem cut4_least : IsLeast {a | BlockClosed (P.take 5) (P.drop 5) a} (R (cut 4)) :=
  block_least (V:=P.take 5) (W:=P.drop 5) (reachable 4 (by decide))

/-- Any actual point with a strictly larger rank available admits its
    literal successor in the same tree. -/
private theorem successor_path (p : Path D X) (q : Path D Y) (h : R X < R Y) :
    Path D (X ++ [link 0 (X.length+1)]) ∧ R (X ++ [link 0 (X.length+1)]) ≤ R Y := by
  obtain ⟨Z,t,e⟩ := realizes q (Order.succ_le_iff.mpr h)
  have r := q.trans t
  have ne : Z ≠ [] := by
    intro z
    rw [z,rank_empty] at e
    exact (Order.lt_succ (R X)).not_ge (e.symm.le.trans bot_le)
  have v : (active Z).pivot = 0 := by
    by_contra v
    have a : R X < R Z := e.symm ▸ Order.lt_succ _
    rw [(children_cofinal r (by omega)).2,Ordinal.lt_iSup_iff] at a
    obtain ⟨i,l⟩ := a
    have m := step_lt (sound030.ofPath r) (Y:=op Z (i+2)) ⟨ne,i+2,rfl⟩
    rw [e] at m
    exact l.not_ge (Order.lt_succ_iff.mp m)
  have z := succ_eq (sound030.ofPath r) ne v
  have d := TR.same_rank (r.trans (Path.ofPrefix (List.dropLast_prefix _))) p
    (Order.succ_injective (z.symm.trans e))
  have b := last_line (sound030.ofPath r) (clean r) (List.length_pos_iff.mpr ne) v
  rw [active,List.getLast?_eq_some_getLast ne,Option.getD_some] at b
  have c := List.dropLast_append_getLast ne
  rw [b,d] at c
  have len := congrArg List.length c
  rw [List.length_append,List.length_singleton] at len
  rw [←len] at c
  change Path D (X++[⟨1,[0,X.length+1],[]⟩]) ∧ Shift.R (X++[⟨1,[0,X.length+1],[]⟩]) ≤ R Y
  rw [c,e]
  exact ⟨r,Order.succ_le_iff.mpr h⟩

private theorem peak_gap (p : Path D (beforePeak X)) (f : four <+: X) :
    R X < nextLimit (R X) ∧ nextLimit (R X) < R (beforePeak X) := by
  have t := p.next 2 ((sound030.ofPath p).always 2)
  have u := t.trans (Path.ofPrefix (closed_prefix f))
  have q := u.next 1 ((sound030.ofPath u).always 1)
  have e := closed_hop f (sound030.ofPath u)
  rw [e] at q
  have l := step_lt (sound030.ofPath p) (Y:=op (beforePeak X) 2) ⟨by simp [beforePeak],2,rfl⟩
  have a := step_lt (sound030.ofPath u) (Y:=peak X) ⟨by simp [closedTop],1,e.symm⟩
  rw [←peak_type q (Nat.lt_of_lt_of_le (by decide) f.length_le)]
  refine ⟨proper_lt (sound030.ofPath q)
      ((List.prefix_append _ _).trans (List.prefix_append _ _)) ?_,a.trans ?_⟩
  · intro eq
    have h := congrArg List.length eq
    simp [peak,after] at h
  by_cases eq : closedTop X = op (beforePeak X) 2
  · rw [eq];exact l
  exact (proper_lt (sound030.ofPath t) (closed_prefix f) eq).trans l

/-- Every strict pair of arguments, including adjacent ones, gives a gap
    larger than a full iteration limit after attachment at 2. -/
theorem join_two_gap (s : Link) (b : s.base = 2) (f : four <+: s.first)
    (p : Path D X) (q : Path D Y) (h : R X < R Y) (t : Path D (s.join Y)) :
    R (s.join X) < nextLimit (R (s.join X)) ∧ nextLimit (R (s.join X)) < R (s.join Y) := by
  obtain ⟨r,l⟩ := successor_path p q h
  obtain ⟨u,v⟩ := join_le s q t r l
  have e : s.join (X ++ [link 0 (X.length+1)]) = beforePeak (s.join X) := by
    rw [s.join_app,beforePeak,s.size]
    simp [Link.ren,pushLine,link,b,Nat.add_assoc]
  rw [e] at u v
  have g := peak_gap u (f.trans (List.prefix_append _ _))
  exact ⟨g.1,g.2.trans_le v⟩

private theorem repeat_gap {s : Link} (p : Path D X) (h : Repeats X s)
    (b : s.base=2) (f : four <+: s.first) (n : ℕ) :
    R (s.rep (n+2)) < nextLimit (R (s.rep (n+2))) ∧
      nextLimit (R (s.rep (n+2))) < R (s.rep (n+3)) := by
  have q (j : ℕ) : Path D (s.rep (j+2)) := by
    rw [←h.1]; exact p.next _ ((sound030.ofPath p).always _)
  have r : s.rep (n+1) <+: s.rep (n+2) := by
    cases n with
    | zero =>
      rw [s.rep_next 0,s.rep_next 1,show s.rep 0=[] by rfl,s.join_empty]
      exact List.prefix_append _ _
    | succ n =>
      rw [←h.1,←h.1]
      exact (sound030.ofPath p).nested (by omega)
  have d : s.rep (n+1) ≠ s.rep (n+2) := by
    intro e
    have a := congrArg List.length e
    have z : 4 ≤ s.first.length := f.length_le
    unfold Link.rep at a
    rw [TR.rep_len,TR.rep_len,Nat.succ_mul (n+1)] at a
    omega
  exact join_two_gap s b f ((q n).trans (Path.ofPrefix r)) (q n)
    (proper_lt (sound030.ofPath (q n)) r d) (q (n+1))

def RepeatPeaks (X : Diagram) (s : Link) : Prop :=
  let g := fun n => nextLimit (R (s.rep (n+2)))
  (∀ n, R (s.rep (n+2)) < g n ∧ g n < R (s.rep (n+3))) ∧
  StrictMono g ∧ R X = ⨆ n, g n

theorem cut32_peaks : RepeatPeaks (cut 32) (uLink 2 (by decide)) := by
  have h := repeat_gap (reachable 32 (by decide)) cut32_eq rfl
    (show four <+: U from ⟨U.drop 4,rfl⟩)
  exact ⟨h,interleave cut32_eq.2.2 h⟩

theorem cut14_peaks : RepeatPeaks (cut 14) (pLink 2 (by decide)) := by
  have h := repeat_gap (reachable 14 (by decide)) cut14_eq rfl
    (show four <+: P from ⟨P.drop 4,rfl⟩)
  exact ⟨h,interleave cut14_eq.2.2 h⟩

theorem cut32_fixed : ω ^ R (cut 32) = R (cut 32) :=
  fixed_of_sup cut32_peaks.2.2 (fun _ => limit_fixed _)

theorem cut14_fixed : ω ^ R (cut 14) = R (cut 14) :=
  fixed_of_sup cut14_peaks.2.2 (fun _ => limit_fixed _)

/-- The first diagonal on the far side of the period-one cut. The zero
    counts change after the prefix has grown from six to seven rows. -/
def secondDiagonal := [2,0,0,0,0,1,1,2,0,0,0,0,2,0,0,0,0,0,0,1]

theorem second_native : run op (cut 32) secondDiagonal = diagonal (cut 33) ∧
    run op (cut 14) secondDiagonal = diagonal (cut 15) := by cbv

theorem between_33_32 :
    R (run op (cut 32) secondDiagonal) = diagonalRank (R (cut 33)) ∧
    epsilonAbove (R (cut 33)) < nextLimit (R (cut 33)) ∧
    nextLimit (R (cut 33)) < diagonalRank (R (cut 33)) ∧
    diagonalRank (R (cut 33)) < R (cut 32) := by
  have p : Path D (diagonal (cut 33)) :=
    second_native.1 ▸ below_run (reachable 32 (by decide)) secondDiagonal
  have e := diagonal_rank (by decide) p
  have g := gaps (by decide) p
  rw [second_native.1]
  refine ⟨e,g.1,g.2.1,?_⟩
  rw [←e]
  exact (rank_lt_iff p (reachable 32 (by decide))).mpr (by decide)

theorem between_15_14 :
    R (run op (cut 14) secondDiagonal) = diagonalRank (R (cut 15)) ∧
    epsilonAbove (R (cut 15)) < nextLimit (R (cut 15)) ∧
    nextLimit (R (cut 15)) < diagonalRank (R (cut 15)) ∧
    diagonalRank (R (cut 15)) < R (cut 14) := by
  have p : Path D (diagonal (cut 15)) :=
    second_native.2 ▸ below_run (reachable 14 (by decide)) secondDiagonal
  have e := diagonal_rank (by decide) p
  have g := gaps (by decide) p
  rw [second_native.2]
  refine ⟨e,g.1,g.2.1,?_⟩
  rw [←e]
  exact (rank_lt_iff p (reachable 14 (by decide))).mpr (by decide)

/-- Below the least closed cut, attachment is total and strictly raises
    each rank. In particular there is no earlier fixed point. -/
theorem repeat_above {s : Link} (p : Path D X) (h : Repeats X s) (q : Path D Y)
    (l : R Y < R X) : Path D (s.join Y) ∧ R Y < R (s.join Y) ∧ R (s.join Y) < R X := by
  obtain ⟨t,u⟩ := (repeat_least p h).1.2 Y q l
  refine ⟨t,?_,u⟩
  by_contra! v
  have stages (n : ℕ) : Path D (s.rep n) ∧ R (s.rep n) ≤ R Y := by
    induction n with
    | zero => exact ⟨Path.ofPrefix List.nil_prefix,by change R [] ≤ R Y;rw [rank_empty];exact bot_le⟩
    | succ n ih =>
      obtain ⟨r,a⟩ := join_le s q t ih.1 ih.2
      exact ⟨r,a.trans v⟩
  apply l.not_ge
  rw [h.2.2]
  exact Ordinal.iSup_le_iff.mpr fun n => (stages (n+2)).2

/-- Attachment preserves the full cofinal supremum at every limit argument. -/
theorem join_continuous (s : Link) (p : Path D Y) (t : Path D (s.join Y))
    (v : 0 < (active Y).pivot) :
    R (s.join Y) = ⨆ n : ℕ, R (s.join (op Y (n+2))) := by
  have h := sound030.ofPath p
  have ne := List.ne_nil_of_length_pos (v.trans (bare_of h v).room)
  have u : 0 < (active (s.join Y)).pivot := by
    rw [s.pivot_join h ne];exact v.trans_le (s.up _)
  rw [expand_lim (sound030.ofPath t) u]
  simp_rw [s.op_eq h (clean p).kinds v]

/-- Four unconditional closure ordinals. Neither closure predicate uses
    the target cut, its children, or its rank in its definition. -/
theorem closure_ranks :
    R (cut 33) = sInf {a | BlockClosed tileRoot tileU a} ∧
    R (cut 32) = sInf {a | JoinClosed (uLink 2 (by decide)) a} ∧
    R (cut 15) = sInf {a | BlockClosed tileRoot tileP a} ∧
    R (cut 14) = sInf {a | JoinClosed (pLink 2 (by decide)) a} :=
  ⟨cut33_least.csInf_eq.symm,cut32_least.csInf_eq.symm,
   cut15_least.csInf_eq.symm,cut14_least.csInf_eq.symm⟩

/-- Dropping the initial two terms matches the native branches while
    preserving the usual unshifted iteration limit. -/
private theorem skip_two (f : ℕ → Ordinal.{0}) (h : StrictMono f) :
    (⨆ j, f (j+2)) = ⨆ j, f j := by
  apply le_antisymm
  · exact Ordinal.iSup_le_iff.mpr fun j => le_ciSup bddAbove_of_small (j+2)
  exact Ordinal.iSup_le_iff.mpr fun j => (h (show j < j+2 by omega)).le.trans
    (le_ciSup bddAbove_of_small j)

theorem level_increases (k : ℕ) (a : Ordinal.{0}) : a < level k a := by
  induction k generalizing a with
  | zero => exact epsilonAbove_lt _
  | succ k ih =>
    rw [level]
    exact Ordinal.lt_iSup_iff.mpr ⟨0,(ih a).trans (ih _)⟩

theorem level_succ (k : ℕ) (a : Ordinal.{0}) :
    level (k+1) a = ⨆ j : ℕ, (level k)^[j] a := by
  apply skip_two (fun j => (level k)^[j] a)
  apply strictMono_nat_of_lt_succ
  intro j
  rw [Function.iterate_succ_apply']
  exact level_increases _ _

theorem level_one (a : Ordinal.{0}) : level 1 a = nextLimit a := level_succ 0 a

theorem diagonal_sup (a : Ordinal.{0}) : diagonalRank a = ⨆ j : ℕ, level j a := by
  apply skip_two (fun j => level j a)
  apply strictMono_nat_of_lt_succ
  intro j
  rw [level_succ]
  exact Ordinal.lt_iSup_iff.mpr ⟨2,level_increases j (level j a)⟩

end

#print axioms cut36_eq
#print axioms cut35_eq
#print axioms cut18_eq
#print axioms cut17_eq
#print axioms cut16_eq
#print axioms tower_rank
#print axioms diagonal_child
#print axioms tower_path
#print axioms diagonal_rank
#print axioms u_native
#print axioms p_native
#print axioms u_diagonal
#print axioms p_diagonal
#print axioms u_exact
#print axioms p_exact
#print axioms u_gaps
#print axioms p_gaps
#print axioms children_cofinal
#print axioms all_limit_cuts
#print axioms cut33_eq
#print axioms cut15_eq
#print axioms cut33_fixed
#print axioms cut15_fixed
#print axioms repeat_least
#print axioms cut32_eq
#print axioms cut14_eq
#print axioms cut32_least
#print axioms cut14_least
#print axioms cut30_closure
#print axioms cut27_closure
#print axioms cut24_closure
#print axioms cut22_closure
#print axioms cut12_closure
#print axioms cut9_closure
#print axioms cut6_closure
#print axioms cut3_closure
#print axioms block_least
#print axioms cut33_least
#print axioms cut15_least
#print axioms cut31_least
#print axioms cut28_least
#print axioms cut25_least
#print axioms cut23_least
#print axioms cut13_least
#print axioms cut10_least
#print axioms cut7_least
#print axioms cut4_least
#print axioms join_two_gap
#print axioms cut32_peaks
#print axioms cut14_peaks
#print axioms cut32_fixed
#print axioms cut14_fixed
#print axioms second_native
#print axioms between_33_32
#print axioms between_15_14
#print axioms repeat_above
#print axioms join_continuous
#print axioms closure_ranks
#print axioms level_increases
#print axioms level_succ
#print axioms level_one
#print axioms diagonal_sup
end OrdinalBridge
