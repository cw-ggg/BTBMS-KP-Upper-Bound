import OrdinalBridge.StepUp

/-! An arbitrary copied band whose last control is a four- or five-point row.
The first middle point of the five-point control is carried between rounds.
Only the initial band has to pass the star and centre tests. -/
set_option autoImplicit false
namespace BranchCheck
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge StepUp

def ctrl (c u t n : ℕ) : Option ℕ → Line
  | none => ⟨2,[c,u,t,n],[]⟩
  | some b => ⟨3,[c,u,b,t,n],[]⟩

def panel (V W : Diagram) (c t : ℕ) (k : Option ℕ) :=
  (V ++ W) ++ [ctrl c (V.length+1) t ((V++W).length+1) k]

def move (V W : Diagram) (c t x : ℕ) :=
  if x < c then x else if V.length < x then x + W.length else t

def blocks (V W : Diagram) (c t : ℕ) : ℕ → Diagram
  | 0 => V ++ W
  | n+1 => blocks (V++W) (W.map (pushLine (move V W c t))) t (t+W.length) n

variable {V W : Diagram} {c t : ℕ} {k : Option ℕ}

theorem pv (V W : Diagram) (c t : ℕ) (k : Option ℕ) :
    (active (panel V W c t k)).pivot = V.length+1 := by
  rw [panel,lastLine]; cases k <;> rfl

theorem low (V W : Diagram) (c t : ℕ) (k : Option ℕ) :
    (active (panel V W c t k)).minPt = c := by
  rw [panel,lastLine]; cases k <;> rfl

theorem band (lt : V.length < t) (lk : ∀ b ∈ k, V.length < b)
    (ok : ∀ r ∈ W, RowOK c (V.length+1) r) : Band (panel V W c t k) := by
  intro i l u
  rw [pv] at l ⊢
  rw [low]
  let C := ctrl c (V.length+1) t ((V++W).length+1) k
  have e : panel V W c t k = V ++ (W++[C]) := List.append_assoc ..
  rw [e,List.length_append] at u
  rw [e]
  have a : line (V ++ (W++[C])) i ∈ W++[C] := by
    rw [line,List.getElem?_append_right (by omega),List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  rcases List.mem_append.mp a with m|m
  · exact ok _ m
  rw [List.mem_singleton.mp m]
  change RowOK c (V.length+1) C
  subst C
  cases k with
  | none => exact ⟨by simp [ctrl],fun _ => .inr lt⟩
  | some b => exact ⟨by simp [ctrl],fun _ => .inr (lk b rfl)⟩

theorem one (q : Band (panel V W c t k)) (f : Frame (panel V W c t k))
    (lc : c ≤ V.length) (lt : V.length < t) (lk : ∀ b ∈ k, V.length < b) :
    copy (panel V W c t k) = panel (V++W) (W.map (pushLine (move V W c t)))
      t (t+W.length) (k.map (· + W.length)) := by
  let X := panel V W c t k
  let C := ctrl c (V.length+1) t ((V++W).length+1) k
  have a : (active X).pivot = V.length+1 := pv ..
  have e : active X = C := lastLine ..
  have d : X.drop V.length = W ++ [C] := by rw [show X=(V++W)++[C] from rfl,List.append_assoc,List.drop_left]
  change Band X at q
  change Frame X at f
  have mv (r : Line) (h : r ∈ W++[C]) : pushLine (shiftPt X) r = pushLine (move V W c t) r := by
    rw [←d,←show (active X).pivot-1=V.length by rw [a];rfl] at h
    have eq (x : ℕ) (m : x ∈ r.pts) : shiftPt X x = move V W c t x := by
      have lx : X.length = V.length+W.length+1 := by simp [X,panel,Nat.add_assoc]
      have lo : (active X).minPt = c := low ..
      rw [shiftPt,Line.ap,lx,lo,a,move,show V.length+W.length+1-(V.length+1)=W.length by omega]
      split
      · rfl
      rename_i hc
      by_cases xp : V.length < x
      · rw [if_pos xp,if_pos (by omega)]
      rw [if_neg xp,if_neg (by omega)]
      have v := f.ready.2.2 r h x m (by rw [lo];omega) (by rw [a];omega)
      rw [e] at v ⊢
      have g : x = c := by
        have w : x ∈ [c,V.length+1] := by
          unfold C at v
          cases k <;> exact v
        simp at w;omega
      subst x
      unfold C
      cases k <;> simp [ctrl,Line.atN]
    refine congrArg₂ (Line.mk r.period) (List.map_congr_left eq) (List.map_congr_left ?_)
    intro x m
    obtain ⟨i,le,rfl⟩ := List.mem_drop_iff_getElem.mp h
    have y : X[(active X).pivot-1+i] = line X ((active X).pivot+i) := by
      rw [line,show (active X).pivot+i-1=(active X).pivot-1+i by omega,List.getElem?_eq_getElem (by omega)];rfl
    rw [y] at m eq
    apply eq
    exact (((q _ (Nat.le_add_right _ _) (by omega)).1 x m).1.data (f.rows _ (by omega) (by omega))).1
  rw [q.one_copy (by rw [a];omega),a,Nat.add_sub_cancel,d,List.map_congr_left mv,
    show X.dropLast=V++W from List.dropLast_concat,List.map_append,List.map_singleton,←List.append_assoc]
  have ac : move V W c t c=t := by unfold move;split_ifs <;> omega
  have au : move V W c t (V.length+1)=(V++W).length+1 := by rw [List.length_append];unfold move;split_ifs <;> omega
  have at₀ : move V W c t t=t+W.length := by unfold move;split_ifs <;> omega
  have an : move V W c t ((V++W).length+1)=((V++W)++W.map (pushLine (move V W c t))).length+1 := by
    simp only [List.length_append,List.length_map];unfold move;split_ifs <;> omega
  unfold C panel
  cases k with
  | none => simp only [ctrl,pushLine,List.map_cons,List.map_nil,Option.map_none,ac,au,at₀,an]
  | some b =>
    have ab : move V W c t b=b+W.length := by have := lk b rfl;unfold move;split_ifs <;> omega
    simp only [ctrl,pushLine,List.map_cons,List.map_nil,Option.map_some,ac,au,at₀,an,ab]


theorem raw (q : Band (panel V W c t k)) (f : Frame (panel V W c t k))
    (lc : c ≤ V.length) (lt : V.length < t) (ht : t ≤ (V++W).length)
    (lk : ∀ b ∈ k, V.length < b) (n : ℕ) :
    (copies (panel V W c t k) n).dropLast = blocks V W c t n := by
  induction n generalizing V W c t k with
  | zero => exact List.dropLast_concat
  | succ n ih =>
    have g := q.next f
    have h := f.next
    have e := one q f lc lt lk
    rw [Link.copies_tail,e,blocks]
    rw [e] at g h
    refine ih g h ht ?_ ?_ ?_
    · rw [List.length_append];omega
    · rw [List.length_append,List.length_map];omega
    · cases k with
      | none => simp
      | some b =>
        have := lk b rfl
        simp;omega

theorem step (p : Path D (panel V W c t k))
    (lc : c ≤ V.length) (lt : V.length < t) (ht : t ≤ (V++W).length)
    (lk : ∀ b ∈ k, V.length < b) (ok : ∀ r ∈ W, RowOK c (V.length+1) r) (n : ℕ) :
    op (panel V W c t k) (n+2) = blocks V W c t (n+1) := by
  have v : 0 < (active (panel V W c t k)).pivot := by rw [pv];omega
  have q := band lt lk ok
  rw [q.raw p v]
  exact raw q ⟨(sound030.ofPath p).ready v,(sound030.ofPath p).rows⟩ lc lt ht lk _

def adj := (op (op E 2) 2).take 11
def mid := op adj 1
def group : Diagram := [spoke 0,beam 0,arch 0]
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem adj_eq : adj = A ++ [⟨1,[9,10,11],[]⟩] := by cbv
theorem mid_eq : mid = panel (cut 32) group 7 10 (some 9) := by cbv

theorem adj_path : Path (op D 1) adj := by
  rw [show op D 1=P by cbv]
  have h := sound030.ofPath (reachable 19 (by decide))
  have b : Path P (cut 31) := h.paths.mp ⟨_,OrdinalBridge.V 11 (by decide)⟩
  have t : Path P E := (b.next 2 ((h.ofPath b).always _)).trans (Path.ofPrefix (List.take_prefix _ _))
  have g := t.next 2 ((h.ofPath t).always _)
  exact (g.next 2 ((h.ofPath g).always _)).trans (Path.ofPrefix (List.take_prefix _ _))

theorem adj_sound : Sound adj := (sound030.next 1).ofPath adj_path

theorem mid_path : Path (op D 1) mid := adj_path.next 1 (adj_sound.always _)

theorem mid_step (n : ℕ) : op mid (n+2) = blocks (cut 32) group 7 10 (n+1) := by
  have m : Path D mid := (Path.single D 1 (sound030.always 1)).trans mid_path
  rw [mid_eq] at m ⊢
  refine step m (by decide) (by decide) (by decide) ?_ ?_ n
  · simp;decide
  intro r e
  simp only [group,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl
  · exact row_five _ _ _ _ _ _ _ (by decide)
  · exact row_three ..
  · exact ⟨by simp [arch],fun _ => .inr (by decide)⟩

def triple (c : ℕ) : Diagram :=
  [⟨3,[0,1,2,c,c+1],[]⟩,⟨1,[c,c+1,c+2],[]⟩,⟨2,[c,c+1,c+2,c+3],[]⟩]

def chain3 (V : Diagram) (c : ℕ) : ℕ → Diagram
  | 0 => V
  | n+1 => chain3 (V++triple c) (c+3) n

theorem blocks_eq (h : 2<c) (e : V.length=c) (n : ℕ) :
    blocks V (triple c) c (c+3) n = chain3 V c (n+1) := by
  induction n generalizing V c with
  | zero => rfl
  | succ n ih =>
    have a : (triple c).map (pushLine (move V (triple c) c (c+3))) = triple (c+3) := by
      simp only [triple,List.map_cons,List.map_nil,pushLine,move,e,List.length_cons,List.length_nil,
        if_pos (show 0<c by omega),if_pos (show 1<c by omega),if_pos h,
        if_neg (Nat.lt_irrefl c),if_neg (show ¬ c+1<c by omega),if_neg (show ¬ c+2<c by omega),
        if_neg (show ¬ c+3<c by omega),if_pos (show c<c+1 by omega),if_pos (show c<c+2 by omega),
        if_pos (show c<c+3 by omega)]
    rw [blocks,chain3,a]
    exact ih (by omega) (by rw [List.length_append,e];rfl)

theorem mid_groups (n : ℕ) : op mid (n+2) = chain3 (cut 32) 7 (n+2) := by
  rw [mid_step]
  exact blocks_eq (by decide : 2<7) (by decide : (cut 32).length=7) (n+1)

theorem mid_lim : R mid = ⨆ n : ℕ, R (blocks (cut 32) group 7 10 (n+1)) := by
  have m : Sound mid := adj_sound.next 1
  rw [expand_lim m (by rw [mid_eq,pv];omega)]
  simp_rw [mid_step]

theorem place : R A < R mid ∧ R mid < R adj ∧ R adj < R (op E 2) := by
  have m : Sound mid := adj_sound.next 1
  have mm : mid = A ++ [⟨3,[7,8,9,10,11],[]⟩] := by cbv
  have q : R A < R mid := by
    rw [mm] at m ⊢
    exact proper_lt m (List.prefix_append _ _) (by decide)
  have u : Sound (op E 2) := (sound030.ofPath E_path).next 2
  refine ⟨q,step_lt adj_sound ⟨by rw [adj_eq];decide,1,rfl⟩,?_⟩
  have ne : adj ≠ op (op E 2) 2 := by
    intro e
    have a := congrArg List.length e
    rw [show adj.length=11 by cbv,show (op (op E 2) 2).length=15 by cbv] at a
    omega
  exact (proper_lt (u.next 2) (List.take_prefix _ _) ne).trans
    (step_lt u ⟨by rw [first_star];decide,2,rfl⟩)

#print axioms one
#print axioms step
#print axioms mid_path
#print axioms mid_step
#print axioms mid_groups
#print axioms mid_lim
#print axioms place
end BranchCheck
