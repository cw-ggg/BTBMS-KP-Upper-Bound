import OrdinalBridge.Cap.Interpret

/-! The parent of the second diagram literally unfolds to a chain. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Forest
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j h t u : ℕ} {C : Env X} {V B Y A : Diagram}

def parent := fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1]

def row (n : ℕ) : Line := ⟨3,[0,1,5,6+n,7+n],[]⟩
def chain : ℕ → Diagram
  | 0 => Beyond.trunk four
  | n+1 => chain n ++ [row n]

def arm (n : ℕ) : Line := ⟨1,[6+n,7+n,8+n],[]⟩
def state (n : ℕ) := chain (n+1) ++ [arm n]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem parent_address : parent = state 0 := by
  change run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,2,1]) = _
  rw [from02];cbv

theorem parent_path : Path IBLP.D parent := by
  change Path IBLP.D (run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,2,1]))
  rw [from02];exact below_run Path.belowB _

theorem chain_len (n : ℕ) : (chain n).length = 6+n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain,List.length_append,ih];rfl

theorem shift (n : ℕ) : copy (state n) = state (n+1) := by
  have a : active (state n) = arm n := lastLine _ _
  have l : (state n).length = 8+n := by
    rw [state,List.length_append,chain_len,List.length_singleton];omega
  have d : (state n).drop ((arm n).pivot-1) = [row n,arm n] := by
    rw [state,chain,List.append_assoc]
    exact List.drop_left' (by rw [chain_len];change 6+n=7+n-1;omega)
  rw [copy,a,d,show (state n).dropLast=chain (n+1) from List.dropLast_concat,show state (n+1) = (chain (n+1) ++ [row (n+1)]) ++ [arm (n+1)] from rfl]
  have l0 : (arm n).ap (8+n) 0 = 0 := if_pos (by change 0 < 6+n;omega)
  have l1 : (arm n).ap (8+n) 1 = 1 := if_pos (by change 1 < 6+n;omega)
  have l5 : (arm n).ap (8+n) 5 = 5 := if_pos (by change 5 < 6+n;omega)
  have p : (arm n).ap (8+n) (6+n) = 6+(n+1) := by
    simp [Line.ap,Line.minPt,Line.pivot,Line.atN,Line.count,arm];omega
  have q : (arm n).ap (8+n) (7+n) = 7+(n+1) := by
    simp [Line.ap,Line.minPt,Line.pivot,Line.atN,Line.count,arm];omega
  have t : (arm n).ap (8+n) (8+n) = 8+(n+1) := by
    simp [Line.ap,Line.minPt,Line.pivot,Line.atN,Line.count,arm];omega
  have e1 : transfer (state n) (arm n) (row n) = row (n+1) := by
    simp only [transfer,row,l,List.map_cons,List.map_nil,List.filter_nil,l0,l1,l5,p,q]
  have e2 : transfer (state n) (arm n) (arm n) = arm (n+1) := by
    rw [transfer,l]
    change Line.mk 1 ([6+n,7+n,8+n].map ((arm n).ap (8+n))) [] = _
    rw [List.map_cons,List.map_cons,List.map_cons,p,q,t];rfl
  simp only [List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,e1,e2]

theorem chain_raw (n : ℕ) : copies (state 0) n = state n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,ih,shift]

theorem starts (n : ℕ) : Beyond.trunk four <+: chain n := by
  induction n with
  | zero => exact List.prefix_refl _
  | succ n ih => exact ih.trans (List.prefix_append ..)

theorem dry_chain (n : ℕ) (bk : Book) (Y : Diagram) :
    scan ((chain (n+1)).drop 7 ++ Y).length (chain 1) bk ((chain (n+1)).drop 7 ++ Y) =
      scan Y.length (chain (n+1)) (bk ++ List.replicate n []) Y := by
  induction n generalizing Y with
  | zero =>
    rw [show (chain (0+1)).drop 7 = [] by rfl,List.nil_append,List.replicate_zero,List.append_nil]
  | succ n ih =>
    have g : gap (chain (n+1)) (row (n+1)) = [] := by
      apply noGap
      change (IBLP.line (chain (n+1)) 5).father ≤ 1
      rw [lineInitial (starts (n+1)) (by decide) (by decide)];decide
    have ds : (chain (n+2)).drop 7 = (chain (n+1)).drop 7 ++ [row (n+1)] := by
      rw [chain,List.drop_append_of_le_length (by rw [chain_len];omega)]
    rw [ds,List.append_assoc,ih,List.singleton_append,List.length_cons,Tiles.dry_step _ _ _ _ _ rfl g,
      List.replicate_succ',←List.append_assoc];rfl

theorem parent_op (n : ℕ) : op parent (n+2) = chain (n+2) := by
  rw [parent_address,expand_op (by decide),expand,chain_raw,show state (n+1) = chain (n+2) ++ [arm (n+1)] from rfl,List.dropLast_concat]
  change scan ((chain (n+2)).drop 7).length (chain 1) (List.replicate 7 []) ((chain (n+2)).drop 7) = _
  simpa [scan] using dry_chain (n+1) (List.replicate 7 []) []

#print axioms parent_op

theorem parent_rank : R parent = ⨆ n : ℕ, R (chain (n+2)) := by
  rw [expand_lim (sound030.ofPath parent_path) (by rw [parent_address];decide)]
  exact iSup_congr fun n => congrArg IBLP.Shift.R (parent_op n)

theorem parent_strict (n : ℕ) : R (op parent (n+2)) < R (op parent (n+3)) := by
  rw [parent_op n,parent_op (n+1)]
  have p := parent_path.next (n+1+2) ((sound030.ofPath parent_path).always _)
  rw [parent_op] at p
  apply proper_lt (sound030.ofPath p) (List.prefix_append ..)
  intro e
  have := congrArg List.length e
  rw [chain_len,chain_len] at this;omega

/-- Extend the open branch by one control before the endpoint. -/
theorem grow_site (s : Site W k q x h t y I V) (a : Head h t V.length B)
    (b : Below I W.p) (e : W.edge q y W.p) (l : L q j) :
    ∃ T z, Site W k q x h (V.length+1) z T (V ++ B) ∧ Below T W.p ∧ W.edge q z W.p := by
  let C : Env X := ⟨∅,∅,by simp⟩
  obtain ⟨z,g,zp⟩ := send (W.initial j) l (C:=(C.guard q y).more I)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨by simp [Fits,C],e⟩,b⟩)
  obtain ⟨r,iz⟩ := Fits.more.mp g
  exact ⟨_,_,s.push (.tip a (Fits.guard.mp r).2) iz,
    Finset.forall_mem_union.mpr ⟨b,by simpa using W.valid zp⟩,zp⟩

theorem chain_site [IsWellOrder ℕ L] (l : L k q) (u : L q j) {m : ℕ} (w : L j m)
    (ha : R four ≤ typein L j) (W : Static L ((· < ·) : X → X → Prop)) (n : ℕ) :
    ∃ x T z, Site W k q x 5 (6+n) z T (chain n) ∧ Below T W.p ∧ W.edge q z W.p := by
  induction n with
  | zero =>
    let C : Env X := ⟨∅,∅,by simp⟩
    obtain ⟨x,_,xp⟩ := send (W.initial m) w (C:=C) (by simp [Fits,C])
    obtain ⟨y,z,gy,gz,yz,zp⟩ := pair (W.initial m) w (C:=C.guard j x)
      (Fits.guard.mpr ⟨by simp [Fits,C],xp⟩)
    have xy := W.weaken (Fits.guard.mp gy).2 (_root_.trans l u)
    have xz := W.weaken (Fits.guard.mp gz).2 (_root_.trans l u)
    have s : Site W k q x 5 0 x {y,z} four := .base (by decide)
      ((height yz ha).mono (Finset.subset_insert ..)) (by simp [xy,xz])
    obtain ⟨A,r,t,b,e⟩ := grow_site s (.first _) (by simp [Below,W.valid zp,W.valid (W.trans yz zp)])
      (W.weaken xp u) u
    exact ⟨x,grow_site t (.pair ..) b e u⟩
  | succ n ih =>
    obtain ⟨x,T,z,s,b,e⟩ := ih
    have hd : Head 5 (6+n) (chain n).length [row n] := by
      rw [chain_len,row,show 7+n = 6+n+1 by omega]; exact .triple 5 (6+n) (6+n) (by omega)
    obtain ⟨U,v,g,r,o⟩ := grow_site s hd b e u
    rw [chain_len] at g
    exact ⟨_,_,_,g,r,o⟩

theorem static_parent {Y : Type} {R' : Y → Y → Prop} [w : IsWellOrder Y R']
    [IsWellOrder ℕ L] (W : Static L R') (ha : ω+(R four+1)+1 < type L) :
    R parent < type R' := by
  letI o := IsWellOrder.linearOrder R'
  letI wf : WellFoundedLT Y := ⟨w.wf⟩
  obtain ⟨m,hm⟩ := typein_surj L ha
  have hi : ω+(R four+1) < typein L m := (Order.lt_succ _).trans_eq hm.symm
  obtain ⟨j,hj⟩ := typein_surj L (hi.trans (typein_lt_type _ _))
  have jm := (typein_lt_typein L).mp (hj.trans_lt hi)
  have small (n : ℕ) : (n : Ordinal.{0}) < typein L j :=
    (natCast_lt_omega0 n).trans_le (le_self_add.trans_eq hj.symm)
  choose i eq using fun n => typein_surj L ((small n).trans (typein_lt_type _ _))
  let I : Beyond.Levels L := ⟨i,fun n => (typein_lt_typein L).mp (by rw [eq,eq];simp)⟩
  have qj := (typein_lt_typein L).mp ((eq 3).trans_lt (small _))
  have l := I.lt 2
  have u : R four ≤ typein L j := (Order.lt_succ _).le.trans (le_add_self.trans_eq hj.symm)
  rw [parent_rank]
  refine lt_of_le_of_lt (Ordinal.iSup_le_iff.mpr ?_) (typein_lt_type R' W.E)
  intro n
  obtain ⟨x,T,y,s,b,e⟩ := chain_site l qj jm u W (n+1)
  let C : Env Y := ⟨∅,∅,by simp⟩
  obtain ⟨z,g,zp⟩ := send (W.initial j) qj (C:=(C.guard (i 3) y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨by simp [Fits,C],e⟩,b⟩)
  obtain ⟨r,iz⟩ := Fits.more.mp g
  have hd : Head 5 (6+(n+1)) (chain (n+1)).length [row (n+1)] := by
    rw [chain_len,row,show 7+(n+1) = 6+(n+1)+1 by omega];exact .triple 5 (6+(n+1)) (6+(n+1)) (by omega)
  have a : After W (i 2) z {z} {W.p} [] := by
    refine ⟨Path.ofPrefix List.nil_prefix,⟨?_,by simpa using W.weaken zp l⟩,?_⟩
    · rw [rank_empty,zero_add];exact .one
    simp [Below];exact W.valid zp
  have p := parent_path.next (n+2) ((sound030.ofPath parent_path).always _)
  rw [parent_op] at p
  have cost := tree_cost (W:=W) (pay_fn I 0) l s (.tip hd (Fits.guard.mp r).2) iz a p
  have xe := W.valid (s.high e)
  apply cost.bound (C:=C) (by simp [All,Fits,C])
  intro v hv
  apply (typein_lt_typein R').mpr
  have below : Below (insert x (T ∪ ({z} ∪ {W.p}))) W.E := by
    simp only [Below,Finset.forall_mem_insert,Finset.forall_mem_union,Finset.mem_singleton,forall_eq]
    exact ⟨_root_.trans xe W.lt,fun _ ht => _root_.trans (show R' _ _ from b _ ht) W.lt,
      _root_.trans (W.valid zp) W.lt,W.lt⟩
  exact below v hv

theorem parent_stage : ∃ n, R parent < Tower.rank (n+1) := by
  have l : R four < type Before := YNext.one.trans_lt strict_bounds.1
  have o := one_lt_omega0.trans Tower.omega_lt
  have h := delta_add (delta_add Tower.omega_lt (delta_add (l.trans_eq native_delta) o)) o
  obtain ⟨n,hn⟩ := Tower.exists_gt h
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  exact ⟨n,static_parent (Fair.witness (Tower.rel n)) hn⟩

theorem parent_lt : R parent < type Before := by
  obtain ⟨n,h⟩ := parent_stage
  exact (h.trans (Tower.below (n+1))).trans_eq native_delta.symm

#print axioms parent_rank
#print axioms parent_strict
#print axioms static_parent
#print axioms parent_lt
end
end OrdinalBridge.TbmsLower.Higher.Multi.Forest
