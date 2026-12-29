import OrdinalBridge.Cuts
import TR.Anchor
import TR.Tail
import TR.CrossDry

/-! A pivot-one control with a movable centre.  The outer copy uses an
arbitrary lower endpoint, whereas every copy *inside* the repeated suffix
translates zero along with the positive addresses. -/
namespace HiddenPair
open IBLP IBLP.WF030 IBLP.Shift
set_option autoImplicit false
variable {X : Diagram}

theorem repeat_of_map (s : Link) (p : Path D X) (d : X.dropLast = s.first)
    (v : (active X).pivot = 1) (e : (active X).ap X.length = s.addr) (n : ℕ) :
    op X (n+2) = s.rep (n+2) := by
  have cp : copy X = s.join X := by
    rw [copy,d,v,Nat.sub_self,List.drop_zero,Link.join]
    apply congrArg (s.first ++ ·)
    apply List.map_congr_left
    intro r _
    have ok (b : ℕ) : survives X (active X) r b = true := by
      rw [survives,v,List.find?_eq_none.mpr (by
        intro x m
        have : 0 < x := Nat.lt_of_le_of_lt (Nat.zero_le _) (chase_pos m)
        simp;omega)]
    rw [transfer,List.filter_eq_self.mpr (fun _ _ => ok _),e]
    rfl
  have pos : 0 < (active X).pivot := by omega
  have b := bare_of (sound030.ofPath p) pos
  have t (j : ℕ) : (copies X j).dropLast = s.rep (j+1) := by
    induction j with
    | zero => simp [copies,d,Link.rep,repeatFrom]
    | succ j ih =>
      have ne := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (b.all j).room)
      rw [Link.copies_tail,cp,s.copies_eq b,s.drop ne,ih,s.rep_next (j+1)]
  have q : Path D s.first := d ▸ p.trans (Path.ofPrefix (List.dropLast_prefix _))
  have u := s.rep_rows (clean q) (n+2)
  have len : X.length-1 = s.first.length := by rw [←d,List.length_dropLast]
  have a : s.first ++ (s.rep (n+2)).drop s.first.length = s.rep (n+2) :=
    List.prefix_iff_eq_append.mp (List.prefix_append _ _)
  rw [expand_op pos,expand,t,d,len,dry (by rw [a];exact u.2) (by rw [a];exact u.1),a]

def hatchAt (X : Diagram) (h : ℕ) := X ++ [⟨3,[0,1,h,X.length,X.length+1],[]⟩]
def translate (i : ℕ) (Y : Diagram) := Y.map (pushLine (i+·))

theorem hatch_step (h : ℕ) (p : Path D (hatchAt X h)) (n : ℕ) :
    op (hatchAt X h) (n+2) = repeatFrom X X.length (n+2) := by
  let s : Link := ⟨X,X.length,le_rfl,((sound030.ofPath p).prefix (List.prefix_append _ _)).rows⟩
  have a : active (hatchAt X h) = ⟨3,[0,1,h,X.length,X.length+1],[]⟩ := by
    simp [hatchAt,active]
  apply repeat_of_map s p List.dropLast_concat (by rw [a];rfl)
  rw [a,show (hatchAt X h).length = X.length+1 by simp [hatchAt]]
  funext x
  cases x with
  | zero => rfl
  | succ x =>
    change (if x+1<0 then _ else if 1≤x+1 then x+1+(X.length+1-1) else _) = _
    rw [if_neg (by omega),if_pos (by omega),Link.succ]
    change _ = X.length+(x+1)
    omega

theorem carry (s : Link) (l : 0 < X.length) (Y : Diagram) :
    s.join (X ++ translate X.length Y) = s.join X ++ translate (s.join X).length Y := by
  rw [s.join_app,s.size,translate,translate,List.map_map]
  have e : s.addr ∘ (X.length+·) = (s.first.length+X.length+·) := by
    funext x
    rw [Function.comp_apply,s.pos (by omega),Nat.add_assoc]
  apply congrArg (s.join X ++ ·)
  apply List.map_congr_left
  intro r _
  simp [Link.ren,pushLine,List.map_map,e]

theorem outer_step (s : Link) (h : ℕ) (p : Path D (hatchAt X h)) (l : 0 < X.length) (n : ℕ) :
    op (s.join (hatchAt X h)) (n+2) =
      s.join X ++ translate (s.join X).length (repeatFrom X X.length (n+1)) := by
  have v : 0 < (active (hatchAt X h)).pivot := by
    rw [show active (hatchAt X h) = ⟨3,[0,1,h,X.length,X.length+1],[]⟩ by simp [hatchAt,active]]
    exact Nat.zero_lt_succ _
  rw [TR.pos_tail s p v,hatch_step h p,repeatFrom]
  have e : (fun x => if x=0 then X.length else X.length+x) = (X.length+·) := by
    funext x;split <;> omega
  rw [e]
  exact carry s l _

theorem cut32_step (n : ℕ) :
    op (OrdinalBridge.cut 32) (n+2) = repeatFrom OrdinalBridge.U 2 (n+2) := by
  let s : Link := ⟨OrdinalBridge.U,2,by decide,(sound030.ofPath TR.U_path).rows⟩
  apply repeat_of_map s (OrdinalBridge.reachable 32 (by decide)) (by rfl) (by rfl)
  funext x
  cases x with
  | zero => rfl
  | succ x =>
    change (if x+1<0 then _ else if 1≤x+1 then x+1+(7-1) else _) = _
    rw [if_neg (by omega),if_pos (by omega),Link.succ]
    change _ = 6+(x+1)
    omega

open OrdinalBridge

theorem all_outer_steps (s : Link) (h : ℕ) (p : Path D (hatchAt X h))
    (l : 0 < X.length) (i : ℕ) :
    op (s.join (hatchAt X h)) i <+:
      s.join X ++ translate (s.join X).length (repeatFrom X X.length (i+1)) := by
  rw [←outer_step s h p l]
  have v : 0 < (active (hatchAt X h)).pivot := by
    rw [show active (hatchAt X h) = ⟨3,[0,1,h,X.length,X.length+1],[]⟩ by simp [hatchAt,active]]
    exact Nat.zero_lt_succ _
  rw [TR.pos_tail s p v,TR.pos_tail s p v]
  obtain ⟨z,e⟩ := (sound030.ofPath p).nested (show i ≤ i+2 by omega)
  exact ⟨z.map s.ren, by rw [←e,s.join_app]⟩

theorem location :
    R U < R (cut 32) ∧ R (cut 32) < R (op P 2) ∧ R (op P 2) < R P := by
  have f : Sound P := sound030.ofPath (reachable 19 (by decide))
  have a := sound030.ofPath (reachable 32 (by decide))
  have b : cut 20 <+: op P 2 := hop (i:=19) (by decide)
  have q : Path (op P 2) (cut 32) := (Path.ofPrefix b).trans
    ((path_exact (i:=20) (j:=32) (by decide) (by decide)).mpr (by decide))
  refine ⟨proper_lt a (List.prefix_append _ _) (by decide),?_,step_lt f ⟨by decide,2,rfl⟩⟩
  rcases pathCases q with e|d
  · rw [e] at b
    exact False.elim (prefix_le b (lower (i:=20) (j:=32) (by decide) (by decide)))
  exact des_lt (f.next 2) d

open TR.Cross (Blank blank_add quiet_row)

private theorem paired_above (s : Link) {r : Line} {i : ℕ} (h : Source r i) :
    ∀ x ∈ (s.ren r).marks, s.base ≤ (s.ren r).paired x := by
  intro x m
  obtain ⟨y,u,rfl⟩ := List.mem_map.mp m
  rw [s.paired_eq ((h.window y u).data h.sh).1,←s.zero]
  exact s.le.mpr (Nat.zero_le _)

/-- The block's socket may be strictly earlier than its last row. -/
theorem raw_stars (s : Link) {r C : Line} {i : ℕ} (h : Source r i)
    (u : C.pivot ≤ s.base) (A : Diagram) :
    transfer A C (s.ren r) = pushLine (C.ap A.length) (s.ren r) := by
  have ok (x : ℕ) (m : x ∈ (s.ren r).marks) : survives A C (s.ren r) x = true := by
    rw [survives,List.find?_eq_none.mpr (by
      intro y v
      have z := (u.trans (paired_above s h x m)).trans_lt (chase_pos v)
      exact fun e => (Nat.not_lt_of_ge z.le) (of_decide_eq_true e))]
  rw [transfer,List.filter_eq_self.mpr ok]
  rfl

private theorem mapped_source (s : Link) {r : Line} {i : ℕ} (h : Source r i) (p : 0 < i) :
    Source (s.ren r) (s.first.length+i) := by
  have sh := s.shape h.sh p
  have same : Mapped s.addr r (s.ren r) := ⟨rfl,rfl⟩
  refine ⟨sh,?_,by simpa only [Kind,s.per,s.count] using h.kind⟩
  intro z a
  obtain ⟨b,c,rfl⟩ := List.mem_map.mp a
  exact (same.star h.sh sh (h.window b c)).1

/-- A nonempty earlier journal is harmless, even with stars.  This covers an
arbitrary suffix of the decoration after its first `V.length` rows were written. -/
theorem dry_suffix (s : Link) (V W : Diagram) (p : Path D (V++W))
    (bk : Book) (ok : Blank s.base bk) :
    scan W.length (s.join V) bk (W.map s.ren) = s.join (V++W) := by
  induction W generalizing V bk with
  | nil => simp [scan]
  | cons r W ih =>
    have pos : 0 < V.length+1 := Nat.zero_lt_succ _
    have hi : V.length+1 ≤ (V++r::W).length := by simp
    have eq : line (V++r::W) (V.length+1) = r := lineApp V _ rfl 0
    have g := sound030.ofPath p
    have src : Source r (V.length+1) := by
      rw [←eq]
      exact ⟨g.rows _ pos hi,(g.indexed _ pos hi).window,(clean p).kinds _ (get_mem pos hi)⟩
    have settled := clean p _ pos hi
    rw [eq] at settled
    have mark := quiet_row ok (mapped_source s src pos)
      (settled.2.1.map s.addr (fun _ _ h => s.le.mpr h)) (paired_above s src) (s.join V)
    have gap0 : gap (s.join V) (s.ren r) = [] := by
      by_cases e : r.period = 1
      · simp [IBLP.gap,e]
      have large : 1 < r.period := by have := src.sh.pos;omega
      have low := settled.2.2 large
      have cent := Nat.lt_of_le_of_lt (Nat.zero_le _) src.sh.pivotCenter
      have le : r.center ≤ V.length := Nat.le_of_lt_succ (src.sh.beforeEnd
        (j:=r.count) (by have := src.sh.sum;omega))
      rw [lineInitial (List.prefix_append V (r::W)) le cent] at low
      apply noGap
      rw [s.center_eq src.sh,s.pivot_eq src.sh,s.line_eq V cent le,
        s.father_eq ((g.prefix (List.prefix_append V (r::W))).rows _ cent le)]
      exact s.le.mpr low
    rw [List.length_cons,List.map_cons,step_scan,mark,gap0]
    have eq' : s.join V ++ [s.ren r] = s.join (V++[r]) := by rw [s.join_app];rfl
    change scan W.length (s.join V ++ [s.ren r]) (bk ++ [[]]) (W.map s.ren) = _
    rw [eq',show V++r::W = V++[r]++W by simp]
    exact ih _ (by simpa using p) _ (blank_add ok)

#print axioms raw_stars
#print axioms dry_suffix
#print axioms all_outer_steps
#print axioms location
#print axioms repeat_of_map
#print axioms hatch_step
#print axioms carry
#print axioms outer_step
#print axioms cut32_step
end HiddenPair
