import OrdinalBridge.TbmsVeblen
import TR.Tail

/-! The successive period-two rows at a fixed pivot are bounded by the
finite Veblen functions. A two-point control then reaches their limit. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Ladder
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open scoped Ordinal
noncomputable section

/-- The leading row and `m` period-two rows with the same third point. -/
def block (V : Diagram) : ℕ → Diagram
  | 0 => [⟨1,[0,1,V.length+1],[]⟩]
  | m+1 => block V m ++ [⟨2,[0,1,V.length+1,V.length+m+2],[]⟩]

theorem len (V : Diagram) (m : ℕ) : (block V m).length = m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [block,ih]

theorem ne (V : Diagram) (m : ℕ) : block V m ≠ [] :=
  List.ne_nil_of_length_pos (by rw [len];omega)

variable {V X Y : Diagram} {m : ℕ} {a : Ordinal.{0}}

def anchor (V : Diagram) (m : ℕ) (r : Rows (V ++ block V m)) :=
  socket V (block V m) r (ne V m)

theorem move (v : 0 < V.length) (L i : ℕ) (eq : X.length = V.length+i*L) :
    (block V m).map (pushLine (slide (V.length+1) L i)) = block X m := by
  induction m with
  | zero =>
    simp [block,pushLine,slide,eq,show 1 < V.length+1 by omega]; omega
  | succ m ih =>
    rw [block,List.map_append,ih,block]
    simp [pushLine,slide,eq,show 1 < V.length+1 by omega,
      show ¬ V.length+m+2 < V.length+1 by omega]
    omega

def decor (V : Diagram) (m : ℕ) (Y : Diagram) := V ++ block V m ++
  Y.map (pushLine fun x => if x = 0 then V.length+1 else V.length+(block V m).length+x)

theorem decor_join (r : Rows (V ++ block V m)) (Y : Diagram) :
    decor V m Y = (anchor V m r).join Y := by
  have e : (anchor V m r).addr = fun x => if x = 0 then V.length+1
      else V.length+(block V m).length+x := by
    funext x
    by_cases z : x = 0
    · subst x; rfl
    rw [Link.pos _ (Nat.pos_of_ne_zero z),if_neg z]
    simp [anchor,socket]
  rw [Link.join,Link.ren,e];rfl

theorem decor_pos (r : Rows (V ++ block V m)) (p : Path IBLP.D Y) (ny : Y ≠ []) :
    0 < (active (decor V m Y)).pivot := by
  rw [decor_join r,Link.pivot_join _ (sound030.ofPath p) ny]
  cases (active Y).pivot with
  | zero => exact Nat.zero_lt_succ _
  | succ n => rw [Link.succ];omega

/-- A copy attached to a finished block starts another block after all
the preceding copies, with the same relative labels. -/
theorem copies_next (v : 0 < V.length) (r : Rows (V ++ block V m)) (Y : Diagram) (i : ℕ) :
    let W := block V m ++ Y.map (anchor V m r).ren
    series V W (i+1) = decor (series V W i) m Y := by
  dsimp only
  rw [series,anchor,lifted_tile r (ne V m) Y i]
  let W := block V m ++ Y.map (anchor V m r).ren
  have e : (series V W i).length = V.length + i*((block V m).length+Y.length) := by
    rw [series_len]; simp [W]
  rw [move (m:=m) v _ _ e,←List.append_assoc,decor]
  have aux : ((fun x => if x = 0 then V.length+1+i*((block V m).length+Y.length)
      else V.length+(block V m).length+i*((block V m).length+Y.length)+x) : ℕ → ℕ) =
      (fun x => if x = 0 then (series V W i).length+1
      else (series V W i).length+(block (series V W i) m).length+x) := by
    funext x
    rw [e,len,len]
    split <;> omega
  rw [aux]
  rfl

def Bounded (m : ℕ) (F : Ordinal.{0} → Ordinal.{0}) :=
  ∀ {V : Diagram} {a : Ordinal.{0}}, 0 < V.length → Path IBLP.D (V ++ block V m) →
    R V ≤ F a → R (V ++ block V m) ≤ F (a+1)

/-- The rank contributed by a tail of rank `d` is at most `ω ^ d`
additional indices in the normal function for this block. -/
theorem bound_decor {F : Ordinal.{0} → Ordinal.{0}} (f : Order.IsNormal F)
    (b : Bounded m F) (v : 0 < V.length) (p : Path IBLP.D Y)
    (u : Path IBLP.D (decor V m Y)) (h : R V ≤ F a) : R (decor V m Y) ≤ F (a+ω ^ R Y) := by
  induction sy : R Y using WellFoundedLT.induction generalizing V Y a with
  | ind d ih =>
    have q : Path IBLP.D (V ++ block V m) := u.trans (Path.append _ _)
    have r := (sound030.ofPath q).rows
    by_cases ny : Y = []
    · subst Y
      rw [←sy,rank_empty,opow_zero,decor,List.map_nil,List.append_nil]
      exact b v q h
    have sound := sound030.ofPath p
    have small (i) := (step_lt sound (Y:=op Y i) ⟨ny,i,rfl⟩).trans_eq sy
    rw [expand_lim (sound030.ofPath u) (decor_pos r p ny)]
    apply Ordinal.iSup_le_iff.mpr
    intro n
    have pn := u.next (n+2) ((sound030.ofPath u).always _)
    rw [decor_join r] at u pn ⊢
    by_cases cut : (active Y).pivot = 0
    · let W := block V m ++ Y.dropLast.map (anchor V m r).ren
      have e : op ((anchor V m r).join Y) (n+2) = series V W (n+2) :=
        flat_cases r (ne V m) p ny cut u n
      rw [e] at pn ⊢
      have aux (i : ℕ) (t : Path IBLP.D (series V W i)) :
          R (series V W i) ≤ F (a+ω ^ R Y.dropLast * i) := by
        induction i with
        | zero => simpa [series]
        | succ i hi =>
          have g : Path IBLP.D (series V W i) := t.trans (Path.append _ _)
          rw [show series V W (i+1) = decor (series V W i) m Y.dropLast from
            copies_next v r Y.dropLast i] at t ⊢
          rw [Nat.cast_succ,mul_add_one,←add_assoc]
          exact ih _ (small 0) (by rw [series_len];omega) (p.next _ (sound.always 0)) t (hi g) rfl
      exact (aux _ pn).trans (f.strictMono ((add_lt_add_iff_left a).mpr
        (opow_mul_lt_opow (natCast_lt_omega0 _) (small 0)))).le
    rw [pos_tail _ p (Nat.pos_of_ne_zero cut),←decor_join r] at pn ⊢
    exact (ih _ (small _) v (p.next _ (sound.always _)) pn h rfl).trans
      (f.strictMono ((add_lt_add_iff_left a).mpr ((isNormal_opow one_lt_omega0).strictMono (small _)))).le

theorem block_next (V : Diagram) (m : ℕ) : V ++ block V (m+1) =
    (V ++ block V m) ++ [⟨2,[0,1,V.length+1,(V ++ block V m).length+1],[]⟩] := by
  rw [block,List.append_assoc,List.length_append,len];simp [Nat.add_assoc]

theorem pivot (V : Diagram) (m : ℕ) : (active (V ++ block V (m+1))).pivot = 1 := by
  rw [block_next,lastLine];rfl

theorem block_copy (r : Rows (V ++ block V m)) :
    copy (V ++ block V (m+1)) = (anchor V m r).join (V ++ block V (m+1)) := by
  let T := V ++ block V (m+1)
  have drop : T.dropLast = V ++ block V m := by rw [show T = _ from block_next V m];exact List.dropLast_concat
  have ctrl : (active T).ap T.length = (anchor V m r).addr := by
    funext i
    rw [show T = _ from block_next V m,lastLine]
    cases i with
    | zero => rfl
    | succ i =>
      rw [Link.succ]
      change _ = (V ++ block V m).length+(i+1)
      simp [Line.ap,Line.minPt,Line.pivot,Line.atN,Line.count]; omega
  rw [copy,pivot,Nat.sub_self,List.drop_zero,drop,Link.join]
  apply congrArg ((V ++ block V m) ++ ·)
  apply List.map_congr_left
  intro t _
  have ok (b : ℕ) : survives T (active T) t b = true := by
    rw [survives,show (active T).pivot=1 from pivot V m,List.find?_eq_none.mpr (by
      intro x h
      have : 0 < x := Nat.lt_of_le_of_lt (Nat.zero_le _) (chase_pos h)
      simp;omega)]
  change transfer T (active T) t = _
  rw [transfer,List.filter_eq_self.mpr (fun _ _ => ok _),ctrl];rfl

theorem block_op (p : Path IBLP.D (V ++ block V (m+1))) (r : Rows (V ++ block V m)) (i : ℕ) :
    op (V ++ block V (m+1)) (i+2) = (anchor V m r).rep (i+2) := by
  let s := anchor V m r
  let T := V ++ block V (m+1)
  have b := bare_of (sound030.ofPath p) (by rw [pivot];decide)
  have drop : T.dropLast = V ++ block V m := by rw [show T = _ from block_next V m];exact List.dropLast_concat
  have rep (n) : (copies T n).dropLast = s.rep (n+1) := by
    induction n with
    | zero =>
      change T.dropLast = s.join []
      rw [s.join_empty]; exact drop
    | succ n ih =>
      have nz := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (b.all n).room)
      rw [Link.copies_tail,show copy T = s.join T from block_copy r,
        s.copies_eq b,s.drop nz,ih,s.rep_next (n+1)]
  have d : s.first ++ (s.rep (i+2)).drop s.first.length = s.rep (i+2) :=
    List.prefix_iff_eq_append.mp (List.prefix_append _ _)
  have q := p
  rw [block_next] at q
  have c := s.rep_rows (clean (q.trans (Path.append _ _))) (i+2)
  have l : T.length-1 = s.first.length := by rw [←List.length_dropLast,drop];rfl
  change op T (i+2) = _
  rw [expand_op (by rw [show (active T).pivot = 1 from pivot V m];decide),expand,rep,l,show T.dropLast = s.first from drop]
  rw [dry (by rw [d];exact c.2) (by rw [d];exact c.1),d]

/-- One more period-two row is bounded by any common fixed point above the
base for the preceding bound and for exponentiation. -/
theorem bound_next {F : Ordinal.{0} → Ordinal.{0}} (f : Order.IsNormal F)
    (b : Bounded m F) (v : 0 < V.length) (p : Path IBLP.D (V ++ block V (m+1)))
    (h : R V < a) (fix : F a = a) (pow : ω ^ a = a) : R (V ++ block V (m+1)) ≤ a := by
  have add := isPrincipal_add_omega0_opow a
  rw [pow] at add
  have q := p
  rw [block_next] at q
  have g : Path IBLP.D (V ++ block V m) := q.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  let s := anchor V m r
  have path (n : ℕ) : Path IBLP.D (s.rep n) := by
    match n with
    | 0 => exact Path.ofPrefix List.nil_prefix
    | 1 => rw [s.rep_next,show s.rep 0 = [] from rfl,s.join_empty];exact g
    | n+2 =>
      rw [←block_op p r]
      exact p.next _ ((sound030.ofPath p).always _)
  have bound (n : ℕ) : R (s.rep n) < a := by
    induction n with
    | zero => change R [] < a; simp; exact bot_le.trans_lt h
    | succ n ih =>
      have e : s.rep (n+1) = decor V m (s.rep n) := (decor_join r _).symm
      rw [e]
      have u : Path IBLP.D (decor V m (s.rep n)) := e ▸ path (n+1)
      have l := ((isNormal_opow one_lt_omega0).strictMono ih).trans_eq pow
      exact (bound_decor f b v (path n) u (a:=R V) f.strictMono.le_apply).trans_lt
        ((f.strictMono (add h l)).trans_eq fix)
  rw [expand_lim (sound030.ofPath p) (by rw [pivot];decide)]
  exact Ordinal.iSup_le_iff.mpr fun n => (congrArg IBLP.Shift.R (block_op p r n)).trans_le (bound (n+2)).le

theorem bounded (m : ℕ) : Bounded m (phi ((m : Ordinal) + 1)) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero,zero_add,phi_one]
    intro V a v p h
    change Path IBLP.D (after V) at p
    change R (after V) ≤ _
    rw [after_eq (List.ne_nil_of_length_pos v) p]
    exact epsilonAbove_le (h.trans_lt ((isNormal_deriv _).strictMono (Order.lt_succ _)))
      (deriv_fp (isNormal_opow one_lt_omega0) _)
  | succ m ih =>
    rw [Nat.cast_succ]
    intro V a v p h
    have j : (m : Ordinal.{0})+1 < m+1+1 := Order.lt_succ _
    have u : (0 : Ordinal.{0}) < m+1+1 := bot_le.trans_lt j
    have e := phi_fp (a:=a+1) u
    rw [phi,if_pos rfl] at e
    exact bound_next (phi_normal _) ih v p (h.trans_lt ((phi_normal _).strictMono (Order.lt_succ _)))
      (phi_fp j) e

def cell (V : Diagram) : Diagram := [⟨2,[0,1,V.length+1,V.length+2],[]⟩]

theorem cell_series (v : 0 < V.length) (n : ℕ) :
    series (after V) (cell V) n = V ++ block V n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [series,ih,block,←List.append_assoc]
    congr 1
    simp [tile,cell,pushLine,slide,after,show 1 < V.length+1+1 by omega]
    omega

theorem cell_bound (v : 0 < V.length) (p : Path IBLP.D (latch (after V) (cell V))) :
    R (latch (after V) (cell V)) ≤ phi ω (R V + 1) := by
  rw [limit_latch p]
  apply Ordinal.iSup_le_iff.mpr
  intro i
  have q := p.next (i+2) ((sound030.ofPath p).always _)
  rw [full_latch p] at q
  rw [cell_series v] at q ⊢
  have h : ((i+2 : ℕ) : Ordinal.{0}) + 1 < ω := by simpa using natCast_lt_omega0 (i+2+1)
  have norm := phi_normal (((i+2 : ℕ) : Ordinal.{0}) + 1)
  have lim := phi_normal ω
  exact (bounded _ v q (a:=R V) norm.strictMono.le_apply).trans
    ((norm.monotone (show R V+1 ≤ phi ω (R V+1) from lim.strictMono.le_apply)).trans_eq (phi_fp h))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem address : fromLimit 0 [2,1,1,1,1,1,1,1,2,1,1] = latch (after four) (cell four) := by
  change run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,1,1]) = _
  rw [from02]
  cbv

theorem path : Path IBLP.D (latch (after four) (cell four)) := by
  rw [←address]
  change Path IBLP.D (run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,1,1]))
  rw [from02]
  exact below_run Path.belowB _

theorem tbms_ladder_lt : R (fromLimit 0 [2,1,1,1,1,1,1,1,2,1,1]) < type Before := by
  rw [address]
  refine (cell_bound (by decide) path).trans_lt ?_
  have o := Tower.omega_lt
  have v := YNext.one.trans_lt Tower.bms_lt
  exact (phi_lt_delta o (delta_add v (one_lt_omega0.trans o))).trans_eq native_delta.symm

theorem peak_lt_ladder : R (fromLimit 0 [2,1,1,1,1,1,1,1,2,0,1]) <
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,1,1]) := by
  rw [address,Upstream.tbms_peak,from01,←peak_type (X:=four) (peak_path 0) (by decide)]
  have sub : closedTop four <+: latch (after four) (cell four) := List.prefix_append _ _
  have u := path.trans (Path.ofPrefix sub)
  have e := closed_hop (List.prefix_refl four) (sound030.ofPath u)
  have a := step_lt (sound030.ofPath u) (Y:=peak four) ⟨by decide,1,e.symm⟩
  exact a.trans (proper_lt (sound030.ofPath path) sub (by decide))

#print axioms tbms_ladder_lt
#print axioms peak_lt_ladder
end
end OrdinalBridge.TbmsLower.Ladder
