import OrdinalBridge.High.Multi

/-! Free tails on the rows of period three with a fixed fourth point. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open scoped Ordinal
open Beyond (Brick Valid Bounded)
noncomputable section
variable {B : Brick} {V Y : Diagram} {m : List Diagram} {F : Seed}

def lead (h t u : ℕ) : Diagram := [⟨3,[0,1,h,t,u+1],[]⟩]
def unit (h t u : ℕ) (Y : Diagram) := lead h t u ++ Y.map (pushLine fun x => u+1+x)

theorem move_unit {c u : ℕ} (l : 1 < c) (j : c ≤ u+1) (h t L i : ℕ) (Y : Diagram) :
    (unit h t u Y).map (pushLine (slide c L i)) = unit (slide c L i h) (slide c L i t) (u+i*L) Y := by
  have lo : slide c L i 0 = 0 := if_pos (by omega)
  have one : slide c L i 1 = 1 := if_pos l
  have endp : slide c L i (u+1) = u+i*L+1 := by rw [slide,if_neg (by omega)];omega
  have f : slide c L i ∘ (fun t => u+1+t) = fun t => u+i*L+1+t := by
    funext t; rw [Function.comp_apply,slide,if_neg (by omega)];omega
  simp only [unit,lead,List.map_append,List.map_cons,List.map_nil,List.map_map]
  congr 1
  · simp [pushLine,lo,one,endp]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply,pushLine,List.map_map,f]

def augment (P : Piece) (Y : Diagram) : Piece where
  rows h u := P.rows h u ++ unit h (u+1) (u+P.width) Y
  width := P.width+(1+Y.length)
  pos := by omega
  size := by simp [unit,lead,P.size];omega
  move := by
    intro c u l j h L i
    rw [List.map_append,P.move l j,move_unit l (by omega),show slide c L i (u+1) = u+i*L+1 by rw [slide,if_neg (by omega)];omega]
    rw [show u+P.width+i*L = u+i*L+P.width by omega]

def bundle (m : List Diagram) := m.foldl augment single

def table (V : Diagram) (B : Brick) (m : List Diagram) :=
  root B V ++ (bundle m).rows (V.length+1) (root B V).length

theorem tail_eq (V : Diagram) (B : Brick) (m : List Diagram) (Y : Diagram) :
    table V B (m++[Y]) = table V B m ++ unit (V.length+1) ((root B V).length+1) (table V B m).length Y := by
  simp only [table,bundle,List.foldl_append,List.foldl_cons,List.foldl_nil,augment,List.append_assoc,List.length_append,Piece.size]

theorem head_eq (V : Diagram) (B : Brick) (m : List Diagram) :
    table V B (m++[[]]) = crown (bundle m) B V := by
  rw [tail_eq,unit,List.map_nil,List.append_nil];rfl

theorem name {U : Diagram} {h t : ℕ} (r : Rows (U ++ lead h t U.length)) :
    (socket U (lead h t U.length) r (by simp [lead])).ren = pushLine (fun t => U.length+1+t) := by
  let s := socket U (lead h t U.length) r (by simp [lead])
  have e : s.addr = fun t => U.length+1+t := by
    funext t
    cases t with
    | zero => rfl
    | succ t => rw [Link.succ];simp [s,socket,lead]
  change pushLine s.addr = _
  rw [e]

theorem join {U : Diagram} {h t : ℕ} (r : Rows (U ++ lead h t U.length)) (Y : Diagram) :
    U ++ unit h t U.length Y = (socket U (lead h t U.length) r (by simp [lead])).join Y := by
  rw [Link.join,name,unit,←List.append_assoc];rfl

theorem seq_eq (_v : 0 < V.length) (B : Brick) (m : List Diagram) (Y : Diagram) (n : ℕ) :
    let U := table V B m
    series U (unit (V.length+1) ((root B V).length+1) U.length Y) n = table V B (m ++ List.replicate n Y) := by
  intro U
  have p := List.length_pos_iff.mpr ((bundle m).nz (V.length+1) (root B V).length)
  have l : (root B V).length < U.length := by simp only [U,table,List.length_append];omega
  have q : V.length ≤ (root B V).length := by simp [root]
  induction n with
  | zero => simp [series,U]
  | succ n ih =>
    rw [List.replicate_succ',←List.append_assoc,tail_eq,←ih,series,tile,
      move_unit (by omega) le_rfl,series_len,show slide (U.length+1) _ n (V.length+1) = V.length+1 by exact if_pos (by omega)]
    rw [slide,if_pos (by omega)]

theorem step (v : 0 < V.length) (py : Path IBLP.D Y) (ny : Y ≠ [])
    (p : Path IBLP.D (table V B (m++[Y]))) (n : ℕ) :
    0 < (active (table V B (m++[Y]))).pivot ∧
    ∃ d : ℕ, d = (if (active Y).pivot = 0 then n+2 else 1) ∧ op (table V B (m++[Y])) (n+2) = table V B (m ++ List.replicate d (op Y (n+2))) := by
  let U := table V B m
  rw [tail_eq] at p ⊢
  have sub : U ++ lead (V.length+1) ((root B V).length+1) U.length <+:
      U ++ unit (V.length+1) ((root B V).length+1) U.length Y := by
    rw [unit,←List.append_assoc];exact List.prefix_append _ _
  have r := (sound030.ofPath (p.trans (Path.ofPrefix sub))).rows
  rw [join r] at p ⊢
  constructor
  · rw [Link.pivot_join _ (sound030.ofPath py) ny]
    cases (active Y).pivot with
    | zero => exact Nat.zero_lt_succ _
    | succ j => rw [Link.succ];omega
  by_cases cut : (active Y).pivot = 0
  · refine ⟨n+2,(if_pos cut).symm,?_⟩
    rw [flat_cases r (by simp [lead]) py ny cut p n,name,show op Y (n+2) = Y.dropLast by simp [op,cut]]
    exact seq_eq v B m _ _
  refine ⟨1,(if_neg cut).symm,?_⟩
  rw [pos_tail _ py (Nat.pos_of_ne_zero cut),←join r,List.replicate_one,tail_eq]

theorem stack_base (a : Ordinal.{0}) : ∃ i : Keys (stack a), (stack a).atKey i = basic := by
  rw [stack]
  exact ⟨⟨a,Order.lt_succ a⟩,dif_neg (lt_irrefl a)⟩

theorem bundle_control (g : Valid m) : Controls (bundle m) (stack (mass m)) := by
  induction hm : mass m using WellFoundedLT.induction generalizing m with
  | ind d ih =>
    intro B F r V v p b l f
    change Path IBLP.D (table V B m) at p
    change R (table V B m) ≤ b
    cases m using List.reverseRecOn with
    | nil =>
      obtain ⟨i,e⟩ := stack_base d
      have fp := f i
      rw [e] at fp
      exact Beyond.bound_next F.norm r v p l fp (base_fixed F fp)
    | append_singleton M Y =>
      simp only [Valid,List.forall_mem_append,List.forall_mem_singleton] at g
      have u : mass M < d := by
        rw [←hm,mass_app,mass,mass,add_zero];exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
      by_cases ny : Y = []
      · subst Y
        rw [head_eq] at p ⊢
        obtain ⟨i,e⟩ := stack_key u
        have fp := f i
        rw [e] at fp
        exact Controls.crown_upper (ih _ u g.1 rfl) r v p l fp
      rw [expand_lim (sound030.ofPath p) (step v g.2 ny p 0).1]
      apply Ordinal.iSup_le_iff.mpr
      intro n
      obtain ⟨j,_,e⟩ := (step v g.2 ny p n).2
      have q := p.next (n+2) ((sound030.ofPath p).always _)
      rw [e] at q ⊢
      have w := (mass_down M g.2 ny (n+2) j).trans_eq hm
      have g' : Valid (M ++ List.replicate j (op Y (n+2))) := by
        rw [Valid,List.forall_mem_append,List.forall_mem_replicate]
        exact ⟨g.1,.inr (g.2.next _ ((sound030.ofPath g.2).always _))⟩
      apply ih _ w g' rfl r v q l
      intro i
      rcases stack_cases i with e|⟨a,ha,e⟩
      · obtain ⟨i',e'⟩ := stack_base d
        rw [e,←e'];exact f _
      obtain ⟨i',e'⟩ := stack_key (ha.trans w)
      rw [e,←e'];exact f _

#print axioms bundle_control

theorem table_lt (g : Valid m) (p : Path IBLP.D (table four base m)) (h : mass m < type Before) :
    R (table four base m) < type Before := by
  have l : R four < type Before := YNext.one.trans_lt strict_bounds.1
  have u := (delta_add (l.trans_eq native_delta) (one_lt_omega0.trans Tower.omega_lt)).trans_eq native_delta.symm
  let G := stack (mass m)
  let A := (climbSeed G epsilon).fn (R four+1)
  have above : R four < A := Order.succ_le_iff.mp (climbSeed G epsilon).norm.strictMono.le_apply
  have s : (level G epsilon A).fn 0 = A := deriv_fp (slope_normal G epsilon) _
  refine lt_of_le_of_lt (bundle_control g base_regular.bound (by decide) p above ?_) (level_lt h u)
  intro i
  have f := level_fp G epsilon (a:=0) (show 0 < A from bot_le.trans_lt above) i
  rw [level_zero] at f
  exact (congrArg ((G.atKey i).act epsilon) s.symm).trans (f.trans s)

#print axioms table_lt

open Beyond (top trunk)

def second := fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1]

def secondDiagram := top four ++ [⟨3,[0,1,5,7,8],[]⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem second_address : second = secondDiagram := by
  change run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,2,1,1]) = _
  rw [from02];cbv

theorem second_path : Path IBLP.D secondDiagram := by
  rw [←second_address]
  change Path IBLP.D (run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,2,1,1]))
  rw [from02];exact below_run Path.belowB _

def pivotLink := socket (trunk four) (lead 5 6 6)
  (show Rows (top four) from (sound030.ofPath (second_path.trans (Path.append _ _))).rows) (by simp [lead])

theorem pivotJoin (Y : Diagram) : pivotLink.join Y = table four base [Y] := by
  rw [show [Y] = [] ++ [Y] from rfl,tail_eq]
  exact (join (h:=5) (t:=6) (U:=trunk four) (Y:=Y)
    (show Rows (top four) from (sound030.ofPath (second_path.trans (Path.append _ _))).rows)).symm

theorem second_op (n : ℕ) : op secondDiagram (n+2) = pivotLink.rep (n+2) := by
  apply Beyond.repeat_op _ second_path
  · exact List.dropLast_concat
  · rfl
  funext i
  rw [secondDiagram,lastLine]
  cases i with
  | zero => rfl
  | succ i =>
    rw [Link.succ]
    change Line.ap ⟨3,[0,1,5,7,8],[]⟩ 8 (i+1) = 7+(i+1)
    simp [Line.ap,Line.minPt,Line.pivot,Line.atN,Line.count];omega

theorem reps_path (n : ℕ) : Path IBLP.D (pivotLink.rep n) := by
  match n with
  | 0 => exact Path.ofPrefix List.nil_prefix
  | 1 => rw [Link.rep_next,show pivotLink.rep 0 = [] from rfl,Link.join_empty];exact second_path.trans (Path.append _ _)
  | n+2 => rw [←second_op];exact second_path.next _ ((sound030.ofPath second_path).always _)

theorem literal_tail_lt (py : Path IBLP.D Y) (p : Path IBLP.D (pivotLink.join Y)) (h : R Y < type Before) :
    R (pivotLink.join Y) < type Before := by
  rw [pivotJoin] at p ⊢
  apply table_lt (by simpa [Valid] using py) p
  have l := ((isNormal_opow one_lt_omega0).strictMono (h.trans_eq native_delta)).trans_eq Tower.fixed
  rw [mass,mass,add_zero];exact l.trans_eq native_delta.symm

theorem reps_lt (n : ℕ) : R (pivotLink.rep n) < type Before := by
  induction n with
  | zero => change R [] < _;rw [rank_empty];exact bot_le.trans_lt strict_bounds.1
  | succ n ih => exact literal_tail_lt (reps_path n) (reps_path (n+1)) ih

theorem branch_lt (n : ℕ) : R (op second (n+2)) < type Before := by
  rw [second_address,second_op];exact reps_lt _

theorem second_le : R second ≤ type Before := by
  rw [second_address,expand_lim (sound030.ofPath second_path) (by decide)]
  exact Ordinal.iSup_le_iff.mpr fun n => (congrArg IBLP.Shift.R (second_op n)).trans_le (reps_lt _).le

theorem second_length (n : ℕ) : (op second (n+2)).length = (n+2)*7 := by
  have len (i : ℕ) : (pivotLink.rep i).length = i*7 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Link.rep_next,Link.join,List.length_append,List.length_map,ih,show pivotLink.first.length = 7 from rfl]
      omega
  rw [second_address,second_op];exact len _

theorem branch_strict (n : ℕ) : R (op second (n+2)) < R (op second (n+3)) := by
  have s := sound030.ofPath (show Path IBLP.D second by rw [second_address];exact second_path)
  apply proper_lt (s.next _) (s.nested (by omega))
  intro e
  have h := congrArg List.length e
  rw [second_length n,second_length (n+1)] at h
  omega

#print axioms second_op
#print axioms branch_strict
#print axioms branch_lt
#print axioms second_le

def with01 := fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,2,0,0,0]

theorem with01_eq : with01 = pivotLink.join (fromLimit 0 [1]) := by
  change run op (op second 2) [0,0,0] = _
  rw [from01,second_address,second_op 0]
  rfl

theorem joined_window : R upperLoop < R with01 ∧ R with01 < R (op second 2) ∧
    R (op second 2) < R (op second 3) ∧ R (op second 3) < type Before ∧ R second ≤ type Before := by
  refine ⟨?_,?_,branch_strict 0,branch_lt 1,second_le⟩
  · rw [upper_address,with01_eq,from01]
    have p : Path IBLP.D (pivotLink.join four) :=
      (reps_path 2).trans (Path.ofPrefix (show pivotLink.join four <+: pivotLink.rep 2 by
        exact ⟨(pivotLink.rep 2).drop 11,by rfl⟩))
    exact proper_lt (sound030.ofPath p) ⟨(pivotLink.join four).drop 8,by rfl⟩ (by decide)
  rw [with01_eq,from01,second_address,second_op 0]
  exact proper_lt (sound030.ofPath (reps_path 2)) ⟨(pivotLink.rep 2).drop 11,by rfl⟩ (by decide)

#print axioms with01_eq
#print axioms joined_window
end
end OrdinalBridge.TbmsLower.Higher.Multi
