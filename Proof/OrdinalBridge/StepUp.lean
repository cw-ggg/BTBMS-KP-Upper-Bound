import OrdinalBridge.HiddenPair
import OrdinalBridge.CellRanks

/-! A socket at the parent of a pivot-one control. The rightmost
    five-point rows can form arbitrarily long parent chains. -/
set_option autoImplicit false
namespace StepUp
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
variable {X V W Y : Diagram} {b : ℕ}

/-- `none` for a child of the original five-row block, `some h` below it. -/
def bud (root : Option ℕ) (parent i : ℕ) : Line :=
  match root with
  | none => ⟨2,[0,1,parent,i],[]⟩
  | some a => ⟨3,[0,1,a,parent,i],[]⟩

def cap (X : Diagram) (root : Option ℕ) (b : ℕ) := X ++ [bud root b (X.length+1)]

def attach (X : Diagram) (b : ℕ) (Y : Diagram) :=
  X ++ Y.map (pushLine (fun x => if x=0 then b else X.length+x))

theorem cap_step (root : Option ℕ) (p : Path D (cap X root b)) (l : b ≤ X.length) (n : ℕ) :
    op (cap X root b) (n+2) = repeatFrom X b (n+2) := by
  let s : Link := ⟨X,b,l,((sound030.ofPath p).prefix (List.prefix_append _ _)).rows⟩
  have e : active (cap X root b) = bud root b (X.length+1) := lastLine ..
  apply HiddenPair.repeat_of_map s p List.dropLast_concat (by rw [e];cases root <;> rfl)
  rw [e,show (cap X root b).length=X.length+1 by simp [cap]]
  funext x
  cases x with
  | zero => cases root <;> rfl
  | succ x =>
    have v : (bud root b (X.length+1)).minPt=0 := by cases root <;> rfl
    have a : (bud root b (X.length+1)).pivot=1 := by cases root <;> rfl
    rw [Line.ap,v,a,if_neg (by omega),if_pos (by omega),s.pos (by omega)]
    change _=X.length+(x+1)
    omega

theorem carry (s : Link) (X Y : Diagram) :
    s.join (attach X b Y) = attach (s.join X) (s.addr b) Y := by
  rw [attach,s.join_app,attach,s.size,List.map_map]
  apply congrArg (s.join X ++ ·)
  have e : s.addr ∘ (fun x => if x=0 then b else X.length+x) =
      (fun x => if x=0 then s.addr b else s.first.length+X.length+x) := by
    funext x
    simp only [Function.comp_apply]
    split
    · rfl
    rw [s.pos (by omega),Nat.add_assoc]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,Link.ren,pushLine,List.map_map,e]

theorem outer (s : Link) (root : Option ℕ) (p : Path D (cap X root b))
    (l : b ≤ X.length) (n : ℕ) :
    op (s.join (cap X root b)) (n+2) =
      attach (s.join X) (s.addr b) (repeatFrom X b (n+1)) := by
  have pos : 0 < (active (cap X root b)).pivot := by
    rw [cap,lastLine];cases root <;> exact Nat.zero_lt_succ _
  rw [TR.pos_tail s p pos,cap_step root p l,repeatFrom]
  exact carry s X _

theorem repeats_path (root : Option ℕ) (p : Path D (cap X root b)) (l : b ≤ X.length) :
    ∀ n, Path D (repeatFrom X b n)
  | 0 => p.trans (Path.ofPrefix List.nil_prefix)
  | 1 => by simpa [repeatFrom] using p.trans (Path.append _ _)
  | n+2 => by rw [← cap_step root p l];exact p.next _ ((sound030.ofPath p).always _)

/-- Effect on all nested decorations of moving the entire subtree by `d`. -/
theorem move_attachment (i d : ℕ) (a : i ≤ b) (z : b ≤ X.length)
    (e : V.length = X.length+d) (Y : Diagram) :
    (Y.map (pushLine (fun x => if x=0 then b else X.length+x))).map
      (pushLine (fun x => if x < i then x else x+d)) =
      Y.map (pushLine (fun x => if x=0 then b+d else V.length+x)) := by
  have q : (fun x => if x < i then x else x+d) ∘ (fun x => if x=0 then b else X.length+x) =
      (fun x => if x=0 then b+d else V.length+x) := by
    funext x
    simp only [Function.comp_apply]
    split_ifs <;> omega
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,pushLine,List.map_map,q]

/-- A flat decoration copies the whole current node, including its children. -/
theorem flat_node (w : W ≠ []) (p : Path D Y) (ny : Y ≠ [])
    (c : (active Y).pivot=0) (q : Path D (attach (V++W) (V.length+1) Y)) (n : ℕ) :
    op (attach (V++W) (V.length+1) Y) (n+2) =
      TR.series V (W++Y.dropLast.map (pushLine
        (fun x => if x=0 then V.length+1 else (V++W).length+x))) (n+2) := by
  have r := ((sound030.ofPath q).prefix (List.prefix_append _ _)).rows
  exact TR.flat_cases r w p ny c q n

/-- A replicated node's start is calculated afresh. -/
theorem tile_node (w : W ≠ []) (r : Rows (V++W)) (Y : Diagram) (j : ℕ) :
    let L := W.length+Y.length
    let F := TR.series V (W++Y.map (pushLine
      (fun x => if x=0 then V.length+1 else (V++W).length+x))) j
    let W' := W.map (pushLine (TR.slide (V.length+1) L j))
    TR.series V (W++Y.map (pushLine
      (fun x => if x=0 then V.length+1 else (V++W).length+x))) (j+1) =
      attach (F++W') (F.length+1) Y := by
  dsimp only
  change TR.series V (W++Y.map (TR.socket V W r w).ren) (j+1) = _
  rw [TR.series,TR.lifted_tile r w,attach,List.append_assoc]
  simp only [TR.series_len,List.length_append,List.length_map]
  have m : (TR.socket V W r w).ren = pushLine (fun x => if x=0 then V.length+1 else V.length+W.length+x) := by
    unfold Link.ren Link.addr; simp only [TR.socket,List.length_append]
  rw [m]
  congr 4
  funext x
  split <;> omega

/-- An arbitrary chain of hidden five-point rows below the extra leaf at 7. -/
def spoke (j : ℕ) := bud (some 2) (7+j) (8+j)
def beam (j : ℕ) : Line := ⟨1,[7+j,8+j,9+j],[]⟩
def chain : ℕ → Diagram
  | 0 => cut 32
  | j+1 => chain j ++ [spoke j]

def trial (j : ℕ) := chain (j+1) ++ [beam j]
def S := trial 0
def E := (op (cut 31) 2).take 8

theorem chain_length (j : ℕ) : (chain j).length = 7+j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [chain,List.length_append,List.length_singleton,ih];omega

private theorem trial_len (j : ℕ) : (trial j).length=9+j := by
  rw [trial,List.length_append,chain_length,List.length_singleton];omega

private theorem slide_beam (j : ℕ) :
    let f := (beam j).ap (9+j)
    f 0=0 ∧ f 1=1 ∧ f 2=2 ∧ f (7+j)=7+(j+1) ∧
    f (8+j)=8+(j+1) ∧ f (9+j)=9+(j+1) := by
  have p : (beam j).pivot=8+j := rfl
  have m : (beam j).minPt=7+j := rfl
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals rw [Line.ap,m]
  all_goals first | exact if_pos (by omega) | rw [if_neg (by omega),p]
  · rw [if_neg (by omega)]
    have t : (beam j).pts.idxOf (7+j) = 0 := by simp [beam]
    rw [t];change 8+j=7+(j+1);omega
  all_goals rw [if_pos (by omega)];omega

private theorem advance (j : ℕ) : copy (trial j) = trial (j+1) := by
  have l : (active (trial j)).pivot-1=(chain j).length := by
    rw [trial,lastLine,chain_length];change 8+j-1=7+j;omega
  have d : (trial j).drop (chain j).length=[spoke j,beam j] := by
    rw [trial,chain,List.append_assoc,List.drop_left];rfl
  obtain ⟨a,b,c,e,f,g⟩ := slide_beam j
  rw [copy,l,d]
  have q : active (trial j) = beam j := lastLine ..
  rw [q,show (trial j).dropLast = chain (j+1) from List.dropLast_concat]
  change _ ++ [transfer (trial j) (beam j) (spoke j),transfer (trial j) (beam j) (beam j)] = _
  rw [transfer,transfer,trial_len,show trial (j+1)=chain (j+1+1) ++ [beam (j+1)] from rfl,chain.eq_2 (j+1),List.append_assoc]
  simp only [show (spoke j).pts=[0,1,2,7+j,8+j] by rfl,
    show (beam j).pts=[7+j,8+j,9+j] by rfl,List.map_cons,List.map_nil,a,b,c,e,f,g]
  rfl

private theorem copies_s (n : ℕ) : copies S n = trial n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,ih,advance]

private theorem gap_spoke (j : ℕ) : gap (chain j) (spoke j) = [] := by
  have h : cut 32 <+: chain j := by
    induction j with
    | zero => exact List.prefix_refl _
    | succ j ih => exact ih.trans (List.prefix_append _ _)
  apply noGap
  change (line (chain j) 2).father ≤ 1
  rw [lineInitial h (by decide) (by decide)]
  decide

private theorem clean_chain (j n : ℕ) (bk : Book) :
    let tail := (chain (j+n)).drop (chain j).length
    scan tail.length (chain j) bk tail = chain (j+n) := by
  induction n generalizing j bk with
  | zero => simp [scan]
  | succ n ih =>
    have h : chain (j+1) <+: chain (j+(n+1)) := by
      rw [show j+(n+1) = j+1+n by omega]
      clear ih
      induction n with
      | zero => exact List.prefix_refl _
      | succ n a => exact a.trans (List.prefix_append _ _)
    obtain ⟨t,ht⟩ := h
    have g := ih (j+1) (bk++[[]])
    rw [show j+1+n=j+(n+1) by omega,←ht,List.drop_left] at g
    dsimp only
    rw [←ht,chain.eq_2 j,List.append_assoc,List.drop_left]
    change scan (t.length+1) (chain j) bk (spoke j::t) = _
    rw [step_scan,show markCompletion (chain j) bk (spoke j)=spoke j by rfl,gap_spoke]
    rw [←List.append_assoc]
    exact g

theorem S_step (n : ℕ) : op S (n+2) = chain (n+2) := by
  rw [expand_op (by decide : 0 < (active S).pivot),expand,copies_s,
    show (trial (n+1)).dropLast=chain (n+2) from List.dropLast_concat]
  have h := clean_chain 1 (n+1) (List.replicate 8 [])
  rw [show 1+(n+1)=n+2 by omega] at h
  exact h

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem path_eq : op (op E 2) 1 = S := by cbv

theorem E_path : Path D E :=
  let p := reachable 31 (by decide)
  (p.next 2 ((sound030.ofPath p).always 2)).trans (Path.ofPrefix (List.take_prefix _ _))

theorem S_path : Path D S := by
  rw [←path_eq]
  have p := E_path.next 2 ((sound030.ofPath E_path).always _)
  exact p.next 1 ((sound030.ofPath p).always _)

theorem S_small : op S 0=chain 1 ∧ op S 1=chain 2 := by decide +kernel

theorem location :
    R (cut 32) < R (chain 1) ∧ R (chain 1) < R S ∧ R S < R (op E 2) ∧
    R (op E 2) < R E ∧ R E < R (cut 31) ∧ R (cut 31) < R (cut 30) := by
  have s := sound030.ofPath E_path
  have c := sound030.ofPath (reachable 31 (by decide))
  have h : Path D (chain 1) := S_path.trans (Path.append _ _)
  refine ⟨proper_lt (sound030.ofPath h) (List.prefix_append _ _) (by decide),
    proper_lt (sound030.ofPath S_path) (List.prefix_append _ _) (by decide),
    step_lt (s.next 2) ⟨by decide,1,path_eq.symm⟩,
    step_lt s ⟨by decide,2,rfl⟩,?_,
    (rank_lt_iff (reachable 31 (by decide)) (reachable 30 (by decide))).mpr
      (OrdinalBridge.lower (by decide) (by decide))⟩
  exact (Star.down ((reachable 31 (by decide)).next 2 (c.always _))
    (Path.ofPrefix (List.take_prefix _ _))).trans_lt (step_lt c ⟨by decide,2,rfl⟩)

theorem chain_lt (j : ℕ) : R (chain j) < R (chain (j+1)) := by
  have r := sound030.ofPath S_path
  have p : Path D (chain (j+2)) := S_step j ▸ S_path.next _ (r.always _)
  have q := p.trans (Path.append (chain (j+1)) [spoke (j+1)])
  apply proper_lt (sound030.ofPath q) (List.prefix_append _ _)
  intro e
  have m := congrArg List.length e
  rw [chain_length,chain_length] at m
  omega

theorem S_sup : R S = ⨆ n : ℕ, R (chain (n+2)) := by
  rw [expand_lim (sound030.ofPath S_path) (by decide)]
  simp_rw [S_step]

/-- Flat steps in the proposed cut-30 socket really do copy the suffix
    beginning at row 3. The next two rows are the leaf and a three-point row. -/
theorem shifted (n : ℕ) : op (cut 31) (n+2) =
    TR.series (U.take 2) (U.drop 2) (n+2) :=
  TR.full_latch (V := U.take 2) (W := U.drop 2) (reachable 31 (by decide)) n

theorem mismatch :
    (op (cut 31) 2).take 7 = cut 32 ∧
    E=cut 32 ++ [⟨1,[2,7,8],[]⟩] ∧ E ≠ chain 1 := by decide +kernel

/-- A sufficient test for a whole copy process to preserve all stars and
    never insert a row. Only the copied band needs to satisfy the test. -/
def Band (X : Diagram) : Prop :=
  ∀ i, (active X).pivot ≤ i → i ≤ X.length →
    (∀ x ∈ (line X i).marks, Interior (line X i) x ∧ (active X).pivot ≤ (line X i).paired x) ∧
    (1 < (line X i).period → (line X i).center < (active X).minPt ∨
      (active X).pivot ≤ (line X i).center)

namespace Band
variable {i x y : ℕ} (q : Band X) (f : Frame X)

include q in
theorem row (l : (active X).pivot ≤ i) (u : i ≤ X.length) :
    transfer X (active X) (line X i) = pushLine (shiftPt X) (line X i) := by
  have g (x) (e : x ∈ (line X i).marks) : survives X (active X) (line X i) x = true := by
    rw [survives,List.find?_eq_none.mpr (by
      intro z t
      have h := (q i l u |>.1 x e).2.trans_lt (chase_pos t)
      exact fun w => h.not_gt (of_decide_eq_true w))]
  rw [transfer,List.filter_eq_self.mpr g];rfl

include q f in
theorem next : Band (copy X) := by
  intro j a b
  rw [f.ready.nextPivot f.ctrl] at a
  rw [f.ready.size] at b
  let i := j-(X.length-(active X).pivot)
  have l : (active X).pivot ≤ i := by have := f.room;unfold i;omega
  have u : i ≤ X.length := by unfold i;omega
  have sh := f.rows i (f.pos.trans_le l) u
  have h := q i l u
  have m : Mapped (shiftPt X) (line X i) (transfer X (active X) (line X i)) := ⟨rfl,rfl⟩
  rw [show j=shiftPt X i by rw [f.strip l];unfold i;omega, f.here l u,f.ready.nextPivot f.ctrl]
  constructor
  · intro z t
    obtain ⟨y,w,rfl⟩ := List.mem_map.mp t
    have p := h.1 _ (List.mem_filter.mp w).1
    obtain ⟨v,g,_⟩ := m.star sh (f.transferred l u) p.1
    refine ⟨v,?_⟩
    change X.length ≤ (transfer X (active X) (line X i)).paired (shiftPt X y)
    rw [g,f.strip p.2];omega
  intro t
  rw [m.center sh]
  rcases h.2 t with e|e
  · left
    have u₀ : Mapped (shiftPt X) (active X) (active (copy X)) := by
      rw [f.ready.control];exact ⟨rfl,rfl⟩
    rw [Line.minPt,u₀.val (by have := f.ctrl.longer;omega)]
    exact f.order (f.dom l u ((line X i).idxMem sh.within))
      (f.ctrl.domain f.ctrl.minMem) e
  right;rw [f.strip e];omega

include f in
private theorem monotone_on (a : CanSend (active X) x) (b : CanSend (active X) y) (t : x ≤ y) :
    shiftPt X x ≤ shiftPt X y := by
  rcases t.eq_or_lt with rfl|h
  · exact le_rfl
  exact (f.order a b h).le

include q f in
theorem clean_next (h : Clean X) : Clean (copy X) := by
  intro i p l
  by_cases w : i<X.length
  · rw [f.kept p w]
    exact settled_move (f.rows i p w.le) (h i p w.le) (fun _ a t => f.kept a (by omega))
  let j := i-(X.length-(active X).pivot)
  rw [f.ready.size] at l
  have lo : (active X).pivot ≤ j := by unfold j;have:=f.room;omega
  have hi : j ≤ X.length := by unfold j;omega
  have pj := f.pos.trans_le lo
  rw [show i=shiftPt X j by rw [f.strip lo];unfold j;omega, f.here lo hi]
  have a := f.rows j pj hi
  have m : Mapped (shiftPt X) (line X j) (transfer X (active X) (line X j)) := ⟨rfl,rfl⟩
  obtain ⟨d,sorted,c⟩ := h j pj hi
  refine ⟨by simpa only [Kind,transferCount,transferPeriod],?_,?_⟩
  · rw [q.row lo hi]
    apply List.pairwise_map.mpr
    apply sorted.imp_of_mem
    intro x y xv yv t
    exact monotone_on f (f.dom lo hi (((q _ lo hi).1 x xv).1.data a).1)
      (f.dom lo hi (((q _ lo hi).1 y yv).1.data a).1) t
  intro d₀
  have cp := Nat.lt_of_le_of_lt (Nat.zero_le _) a.pivotCenter
  have cl := (a.bounded ((line X j).idxMem a.within)).trans hi
  rw [m.center a,m.pivot a]
  have prev := c d₀
  rcases (q _ lo hi).2 d₀ with e|e
  · have low (v : ℕ) (t : v < (active X).minPt) : shiftPt X v=v := by
      rw [shiftPt,Line.ap,if_pos t]
    rw [low _ e,low _ (a.pivotCenter.trans e),f.kept cp (e.trans_le (f.ctrl.minimum.trans f.room.le))]
    exact prev
  have s := f.rows _ cp cl
  have u : Mapped (shiftPt X) (line X (line X j).center)
      (transfer X (active X) (line X (line X j).center)) := ⟨rfl,rfl⟩
  rw [f.here e cl,u.father s]
  apply monotone_on f _ _ prev
  · apply f.dom e cl
    exact Line.idxMem _ (by have := s.longer;omega)
  apply f.dom lo hi
  exact Line.idxMem _ (by have := a.within;omega)

include q f in
theorem stages (h : Clean X) (n : ℕ) : Band (copies X n) ∧ Clean (copies X n) := by
  induction n with
  | zero => exact ⟨q,h⟩
  | succ n ih => exact ⟨ih.1.next (f.each n),ih.1.clean_next (f.each n) ih.2⟩

include q in
theorem raw (p : Path D X) (v : 0 < (active X).pivot) (n : ℕ) :
    op X (n+2) = (copies X (n+1)).dropLast := by
  have f : Frame X := ⟨(sound030.ofPath p).ready v,(sound030.ofPath p).rows⟩
  have keep (j : ℕ) : X.dropLast <+: (copies X j).dropLast := by
    induction j with
    | zero => exact List.prefix_refl _
    | succ j ih =>
      obtain ⟨_,t⟩ := (f.each j).ready.start
      rw [copies,t]
      exact ih.trans (List.prefix_append _ _)
  have e := List.prefix_iff_eq_append.mp (keep (n+1))
  rw [List.length_dropLast] at e
  have r := (f.each (n+1)).rows
  have c := (q.stages f (clean p) (n+1)).2.initial r (List.dropLast_prefix _)
  rw [expand_op v,expand,dry (by rw [e];exact c) (by rw [e];exact r.dropLast),e]

include q in
theorem one_copy (v : 0 < (active X).pivot) :
    copy X = X.dropLast ++ (X.drop ((active X).pivot-1)).map (pushLine (shiftPt X)) := by
  rw [copy]
  apply congrArg (X.dropLast ++ ·)
  apply List.map_congr_left
  intro r a
  obtain ⟨j,t,rfl⟩ := List.mem_drop_iff_getElem.mp a
  have e := q.row (i:=(active X).pivot+j) (by omega) (by omega)
  rwa [line,show (active X).pivot+j-1=(active X).pivot-1+j by omega,
    List.getElem?_eq_getElem (by omega),Option.getD_some] at e
end Band

/-- A pair consists of the five-point row and its own three-point control. -/
def pairs : ℕ → Diagram
  | 0 => cut 32
  | j+1 => pairs j ++ [spoke (2*j),beam (2*j)]

def arch (i : ℕ) : Line := ⟨2,[7+i,8+i,9+i,10+i],[]⟩
def tower (j : ℕ) := pairs (j+1) ++ [arch (2*j)]
def A := tower 0

theorem pairs_length (j : ℕ) : (pairs j).length = 7+2*j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pairs,List.length_append,ih];simp;omega

private theorem slide_arch (j : ℕ) :
    let f := (arch j).ap (10+j)
    f 0=0 ∧ f 1=1 ∧ f 2=2 ∧ f (7+j)=7+(j+2) ∧
    f (8+j)=8+(j+2) ∧ f (9+j)=9+(j+2) ∧ f (10+j)=10+(j+2) := by
  have p : (arch j).pivot=8+j := rfl
  have m : (arch j).minPt=7+j := rfl
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [Line.ap,m]
  all_goals first | exact if_pos (by omega) | rw [if_neg (by omega),p]
  · rw [if_neg (by omega)]
    have t : (arch j).pts.idxOf (7+j) = 0 := by simp [arch]
    rw [t];change 9+j=7+(j+2);omega
  all_goals rw [if_pos (by omega)];omega

private theorem tower_step (j : ℕ) (q : Band (tower j)) : copy (tower j)=tower (j+1) := by
  have l : (active (tower j)).pivot-1=(pairs j).length := by
    rw [tower,lastLine,pairs_length];change 8+2*j-1=7+2*j;omega
  have d : (tower j).drop (pairs j).length=[spoke (2*j),beam (2*j),arch (2*j)] := by
    rw [tower,pairs,List.append_assoc,List.drop_left];rfl
  have len : (tower j).length=10+2*j := by
    rw [tower,List.length_append,pairs_length,List.length_singleton];omega
  have p : 0 < (active (tower j)).pivot := by rw [tower,lastLine];change 0<8+2*j;omega
  obtain ⟨a,b,c,e,f,g,k⟩ := slide_arch (2*j)
  rw [q.one_copy p,l,d,shiftPt,len,show active (tower j)=arch (2*j) from lastLine ..,
    show (tower j).dropLast = pairs (j+1) from List.dropLast_concat, tower,
    pairs.eq_2 (j+1),List.append_assoc,show 2*(j+1)=2*j+2 by omega]
  simp only [List.map_cons,List.map_nil,pushLine,
    show (spoke (2*j)).pts=[0,1,2,7+2*j,8+2*j] by rfl,
    show (beam (2*j)).pts=[7+2*j,8+2*j,9+2*j] by rfl,
    show (arch (2*j)).pts=[7+2*j,8+2*j,9+2*j,10+2*j] by rfl,a,b,c,e,f,g,k]
  rfl

theorem A_eq : (op (op E 2) 2).take 10 = A := by cbv

theorem A_path : Path D A := by
  have p := E_path.next 2 ((sound030.ofPath E_path).always _)
  rw [←A_eq]
  exact (p.next 2 ((sound030.ofPath p).always _)).trans (Path.ofPrefix (List.take_prefix _ _))

theorem A_band : Band A := by
  intro i l u
  change 8 ≤ i at l
  change i ≤ 10 at u
  have q : i=8 ∨ i=9 ∨ i=10 := by omega
  rcases q with rfl|rfl|rfl <;> constructor
  all_goals first | (intro x v;change x ∈ ([] : List ℕ) at v;cases v) | decide

theorem A_step (n : ℕ) : op A (n+2) = pairs (n+2) := by
  have p : 0 < (active A).pivot := by decide
  have f : Frame A := ⟨(sound030.ofPath A_path).ready p,(sound030.ofPath A_path).rows⟩
  have c (j : ℕ) : copies A j = tower j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have z := (A_band.stages f (clean A_path) j).1
      rw [ih] at z
      rw [copies,ih,tower_step j z]
  rw [A_band.raw A_path p,c,tower,List.dropLast_concat]

theorem A_small : op A 0=S ∧ op A 1=S ++ [spoke 2] := by decide +kernel

theorem A_sup : R A = ⨆ n : ℕ, R (pairs (n+2)) := by
  rw [expand_lim (sound030.ofPath A_path) (by decide)]
  simp_rw [A_step]

theorem A_location : R S < R A ∧ R A < R (op E 2) ∧ R (op E 2) < R (cut 31) ∧
    R (cut 31) < R (op P 2) ∧ R (op P 2) < R P := by
  have y := (sound030.ofPath E_path).next 2
  have p := E_path.next 2 ((sound030.ofPath E_path).always _)
  have z : R A ≤ R (op (op E 2) 2) := by
    rw [←A_eq]
    exact Star.down (p.next 2 (y.always _)) (Path.ofPrefix (List.take_prefix _ _))
  have f : Sound P := sound030.ofPath (reachable 19 (by decide))
  have b : cut 20 <+: op P 2 := hop (i:=19) (by decide)
  have q : Path (op P 2) (cut 31) := (Path.ofPrefix b).trans
    ((path_exact (i:=20) (j:=31) (by decide) (by decide)).mpr (by decide))
  refine ⟨step_lt (sound030.ofPath A_path) ⟨by decide,0,A_small.1.symm⟩,
    z.trans_lt (step_lt y ⟨by decide,2,rfl⟩),
    location.2.2.2.1.trans location.2.2.2.2.1,?_,HiddenPair.location.2.2⟩
  rcases pathCases q with e|d
  · rw [e] at b
    exact False.elim (prefix_le b (OrdinalBridge.lower (i:=20) (j:=31) (by decide) (by decide)))
  exact des_lt (f.next 2) d

/-- `U` is the frozen prefix before the current five-point row. `B` is
    that row and all the subtrees before the final three-point control. -/
def runBeam (U B : Diagram) (c : ℕ) :=
  (U++B) ++ [⟨1,[c,U.length+1,(U++B).length+1],[]⟩]

def nextAddr (U B : Diagram) (c : ℕ) (x : ℕ) :=
  if x < c then x else if U.length+1 ≤ x then x+B.length else U.length+1

def beamSeries (U B : Diagram) (c : ℕ) : ℕ → Diagram
  | 0 => U++B
  | n+1 => beamSeries (U++B) (B.map (pushLine (nextAddr U B c))) (U.length+1) n

theorem beam_pivot (U B : Diagram) (c : ℕ) : (active (runBeam U B c)).pivot=U.length+1 := by
  rw [runBeam,lastLine];rfl

theorem beam_addr (U B : Diagram) (c x : ℕ)
    (m : x ≤ c ∨ U.length+1 ≤ x) :
    shiftPt (runBeam U B c) x = nextAddr U B c x := by
  have l : (runBeam U B c).length=U.length+B.length+1 := by simp [runBeam,Nat.add_assoc]
  rw [shiftPt,Line.ap,l,beam_pivot,runBeam,lastLine,nextAddr]
  change (if x < c then x else if _ then _ else _) = _
  rw [show U.length+B.length+1-(U.length+1)=B.length by omega]
  split
  · rfl
  split
  · rfl
  have e : x=c := by omega
  subst x
  have z : [c,U.length+1,(U++B).length+1].idxOf c=0 := by simp
  change (⟨1,[c,U.length+1,(U++B).length+1],[]⟩ : Line).atN
    ([c,U.length+1,(U++B).length+1].idxOf c+1) = _
  rw [z];rfl

theorem copy_beam (U B : Diagram) (c : ℕ)
    (q : Band (runBeam U B c)) (f : Frame (runBeam U B c)) :
    copy (runBeam U B c) = runBeam (U++B) (B.map (pushLine (nextAddr U B c))) (U.length+1) := by
  let C : Line := ⟨1,[c,U.length+1,(U++B).length+1],[]⟩
  let X := runBeam U B c
  change Frame X at f
  change Band X at q
  have d : X.drop U.length = B ++ [C] := by
    rw [show X = (U++B)++[C] from rfl,List.append_assoc,List.drop_left]
  have ctrl : active X=C := lastLine ..
  have h (r) (v : r ∈ B++[C]) : transfer X (active X) r =
      pushLine (nextAddr U B c) r := by
    rw [←d,←show (active X).pivot-1=U.length by rw [beam_pivot];rfl] at v
    have w (x : ℕ) (t : x ∈ r.pts) : shiftPt X x = nextAddr U B c x := by
      apply beam_addr U B c x
      rcases Nat.lt_or_ge x (U.length+1) with lo|lo
      · left
        by_contra! lt
        have a := f.ready.2.2 r v x t (by rw [ctrl];exact lt.le) (by rw [beam_pivot];exact lo)
        rw [ctrl] at a
        change x ∈ [c,U.length+1] at a
        simp only [List.mem_cons,List.not_mem_nil,or_false] at a
        omega
      exact .inr lo
    have pos := f.pos
    obtain ⟨j,t,rfl⟩ := List.mem_drop_iff_getElem.mp v
    have e : X[(active X).pivot-1+j] = line X ((active X).pivot+j) := by
      rw [line,show (active X).pivot+j-1=(active X).pivot-1+j by omega,
        List.getElem?_eq_getElem (by omega)];rfl
    rw [e] at w ⊢
    have y := f.rows ((active X).pivot+j) (by omega) (by omega)
    have a := (q _ (Nat.le_add_right (active X).pivot j) (by omega)).1
    rw [q.row (by omega) (by omega),pushLine,pushLine,List.map_congr_left w]
    let ii := (active X).pivot+j
    rw [List.map_congr_left (show ∀ x ∈ (line X ii).marks, shiftPt X x = nextAddr U B c x
      from fun x b => w x ((a _ b).1.data y).1)]
  change copy X = _
  rw [copy,show (active X).pivot-1=U.length by rw [beam_pivot];rfl,d,List.map_congr_left h,
    show X.dropLast=U++B from List.dropLast_concat,List.map_append,List.map_singleton]
  rw [runBeam,List.length_append,List.length_append,List.length_map,←List.append_assoc]
  have hc : c ≤ U.length := by
    have t := f.ctrl.strictly (j:=0) (k:=1) (by decide) (by have := f.ctrl.longer;omega)
    rw [ctrl] at t
    exact Nat.le_of_lt_succ t
  have a : nextAddr U B c c=U.length+1 := by unfold nextAddr;split_ifs <;> omega
  have y : nextAddr U B c (U.length+1)=(U++B).length+1 := by
    rw [List.length_append];unfold nextAddr;split_ifs <;> omega
  have z : nextAddr U B c ((U++B).length+1)=(U++B).length+B.length+1 := by
    rw [List.length_append];unfold nextAddr;split_ifs <;> omega
  rw [List.length_append] at z y
  simp only [C,pushLine,List.map_cons,List.map_nil,a,y,z,List.length_append]

private theorem bare_beam (U B : Diagram) (c : ℕ) (q : Band (runBeam U B c))
    (f : Frame (runBeam U B c)) (n : ℕ) :
    (copies (runBeam U B c) n).dropLast = beamSeries U B c n := by
  induction n generalizing U B c with
  | zero => exact List.dropLast_concat
  | succ n ih =>
    have x := q.next f
    have y := f.next
    rw [Link.copies_tail,copy_beam U B c q f,beamSeries]
    rw [copy_beam U B c q f] at x y
    exact ih _ _ _ x y

theorem beam_step (U B : Diagram) (c : ℕ) (q : Band (runBeam U B c))
    (p : Path D (runBeam U B c)) (n : ℕ) :
    op (runBeam U B c) (n+2) = beamSeries U B c (n+1) := by
  have v : 0 < (active (runBeam U B c)).pivot := by rw [beam_pivot];omega
  rw [q.raw p v]
  exact bare_beam _ _ _ q ⟨(sound030.ofPath p).ready v,(sound030.ofPath p).rows⟩ _

/-- The first shifted layer at the future cut-30 socket. -/
theorem cut30_step (n : ℕ) : op (cut 30) (n+2) = repeatFrom U 3 (n+2) :=
  cap_step (X:=U) (b:=3) (some 2) (reachable 30 (by decide)) (by decide) n

/-- Local test for a row in the band copied by a three-point control. -/
def RowOK (c v : ℕ) (r : Line) :=
  (∀ x ∈ r.marks, Interior r x ∧ v ≤ r.paired x) ∧
  (1 < r.period → r.center < c ∨ v ≤ r.center)

theorem row_five (a p h c v i j : ℕ) (l : h < c) :
    RowOK c v ⟨3,[a,p,h,i,j],[]⟩ :=
  ⟨by simp,fun _ => .inl l⟩

theorem row_three (c v i j k : ℕ) : RowOK c v ⟨1,[i,j,k],[]⟩ :=
  ⟨by simp,fun h => False.elim ((Nat.lt_irrefl _) h)⟩

theorem row_decoration (s : Link) (c v : ℕ) (u : v ≤ s.base) {i : ℕ} {r : Line}
    (p : 0 < i) (h : Source r i) : RowOK c v (s.ren r) := by
  have sh := s.shape h.sh p
  have same : Mapped s.addr r (s.ren r) := ⟨rfl,rfl⟩
  constructor
  · intro x w
    obtain ⟨y,b,rfl⟩ := List.mem_map.mp w
    obtain ⟨a,e,_⟩ := same.star h.sh sh (h.window y b)
    refine ⟨a,?_⟩
    rw [e]
    exact u.trans (by rw [←s.zero];exact s.le.mpr (Nat.zero_le _))
  intro _
  right
  rw [s.center_eq h.sh]
  exact u.trans (by rw [←s.zero];exact s.le.mpr (Nat.zero_le _))

theorem beam_band (U B : Diagram) (c : ℕ)
    (ok : ∀ r ∈ B, RowOK c (U.length+1) r) : Band (runBeam U B c) := by
  intro i l u
  rw [beam_pivot] at l ⊢
  let C : Line := ⟨1,[c,U.length+1,(U++B).length+1],[]⟩
  have e : runBeam U B c = U ++ (B++[C]) := List.append_assoc ..
  rw [e,List.length_append] at u
  rw [e]
  have m : line (U ++ (B++[C])) i ∈ B++[C] := by
    rw [line,List.getElem?_append_right (by omega),List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  rw [show (active (U ++ (B++[C]))).minPt=c by rw [←e,runBeam,lastLine];rfl]
  rcases List.mem_append.mp m with t|t
  · exact ok _ t
  rw [List.mem_singleton.mp t]
  exact row_three ..

/-- The five-point copy retains the outer centre, even with skipped rows
    between the old parent and its successor. -/
theorem beam_spoke (U B : Diagram) (a p h c : ℕ) (l : c ≤ U.length)
    (la : a < c) (lp : p < c) (lh : h < c) :
    pushLine (nextAddr U B c) ⟨3,[a,p,h,c,U.length+1],[]⟩ =
      ⟨3,[a,p,h,U.length+1,(U++B).length+1],[]⟩ := by
  simp [pushLine,nextAddr,la,lp,lh,show ¬ U.length+1 ≤ c by omega,
    show ¬ U.length+1 < c by omega]
  omega

theorem beam_child (U B : Diagram) (c i : ℕ) (l : c ≤ U.length) (t : U.length < i) :
    pushLine (nextAddr U B c) ⟨1,[c,U.length+1,i],[]⟩ =
      ⟨1,[U.length+1,(U++B).length+1,i+B.length],[]⟩ := by
  simp [pushLine,nextAddr,show ¬ U.length+1 ≤ c by omega, show ¬ U.length+1 < c by omega,
    show ¬ i < c by omega,show U.length+1 ≤ i by omega]
  omega

/-- The proper path starts below D. -/
theorem proper_A : Path (op D 1) A := by
  have h : op D 1=P := by cbv
  rw [h]
  have a : Sound P := sound030.ofPath (reachable 19 (by decide))
  have b : Path P (cut 31) := a.paths.mp ⟨_,OrdinalBridge.V 11 (by decide)⟩
  have t : Path P E := (b.next 2 ((a.ofPath b).always _)).trans (Path.ofPrefix (List.take_prefix _ _))
  have j := t.next 2 ((a.ofPath t).always _)
  rw [←A_eq]
  exact (j.next 2 ((a.ofPath j).always _)).trans (Path.ofPrefix (List.take_prefix _ _))

theorem pairs_proper (j : ℕ) : Path (op D 1) (pairs j) := by
  have t : Path (op D 1) S := proper_A.trans (Path.append S [arch 0])
  match j with
  | 0 => exact t.trans (Path.append (cut 32) [spoke 0,beam 0])
  | 1 => exact t
  | n+2 => rw [←A_step];exact proper_A.next _ ((sound030.ofPath A_path).always _)

theorem pairs_lt (j : ℕ) : R (pairs j)<R (pairs (j+1)) := by
  have t : Path D (pairs (j+1)) := (Path.single D 1 (sound030.always 1)).trans (pairs_proper _)
  refine proper_lt (sound030.ofPath t) (List.prefix_append _ _) ?_
  intro e
  have h := congrArg List.length e
  rw [pairs_length,pairs_length] at h
  omega

/-- At the next star, the paired point is 1 and the pivot is 2. -/
theorem first_star : op E 2 = chain 1 ++ [⟨3,[0,1,2,7,8,9],[8]⟩] := by cbv

theorem fails_band : ¬ Band (op E 2) := by
  rw [first_star]
  intro h
  have e := (h 9 (by decide) (by decide)).1 8 (by decide)
  exact (by decide : ¬ (2:ℕ) ≤ 1) e.2

#print axioms proper_A
#print axioms pairs_proper
#print axioms pairs_lt
#print axioms first_star
#print axioms fails_band
#print axioms row_five
#print axioms row_three
#print axioms row_decoration
#print axioms beam_band
#print axioms beam_spoke
#print axioms beam_child
#print axioms cap_step
#print axioms carry
#print axioms outer
#print axioms repeats_path
#print axioms move_attachment
#print axioms flat_node
#print axioms tile_node
#print axioms S_step
#print axioms S_small
#print axioms S_sup
#print axioms location
#print axioms chain_lt
#print axioms shifted
#print axioms mismatch
#print axioms Band.raw
#print axioms Band.one_copy
#print axioms A_eq
#print axioms A_path
#print axioms A_band
#print axioms A_step
#print axioms A_small
#print axioms A_sup
#print axioms A_location
#print axioms copy_beam
#print axioms beam_step
#print axioms cut30_step
end StepUp
