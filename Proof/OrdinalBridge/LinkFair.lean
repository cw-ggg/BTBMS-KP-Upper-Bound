import OrdinalBridge.Relay

/-! Horizontal edits on the actual parent chain below a fixed child of F.
The last unused band can generate an arbitrary finite stock of active rows. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock YNext

variable {X Y Z : Diagram} {C : Line} {a b c d h i j n p q t u v z : ℕ}
  {L M N : List ℕ} {k : Block}

/-- The two edges of a leaf. Its jump is zero or one plus its hidden sibling count. -/
structure Pair (X : Diagram) (b a p h d : ℕ) : Prop where
  left : Qedge X a p
  thin : (line X p).count ≤ 2
  right : Qedge X p h
  stop : h + (d-1) ≤ b
  level : ∀ i, d=i+1 → Cluster X a p h i
  plain : (line X h).count ≤ 2

inductive Strip (X : Diagram) (b : ℕ) : ℕ → List ℕ → ℕ → Prop where
  | nil {a : ℕ} : Strip X b a [] a
  | cons {a p h z d : ℕ} {L : List ℕ} : Pair X b a p h d → Strip X b h L z → Strip X b a (d::L) z

/-- Work rows need not be consecutive. Each can independently see the last endpoint. -/
inductive Stock (X : Diagram) (b z : ℕ) : ℕ → ℕ → Prop where
  | nil : Stock X b z 0 b
  | snoc {n t u : ℕ} : Stock X b z n t → t<u → u≤X.length → Under X z u → Stock X b z (n+1) u

def Board (X : Diagram) (L : List ℕ) (n : ℕ) :=
  ∃ b z t, z≤b ∧ b≤X.length ∧ Strip X b 2 L z ∧ Stock X b z n t

theorem Pair.le (g : Pair X b a p h d) : h≤b := Nat.le_trans (Nat.le_add_right ..) g.stop

theorem Pair.change (g : Pair X b a p h d) (e : ∀ i, 0< i → i≤b → line Y i=line X i)
    (r : b≤c) (s : c≤Y.length) : Pair Y c a p h d := by
  have ha := g.left.lt
  have hp := g.right.lt
  have l := g.le
  have ep := e p (by omega) (by omega)
  have eh := e h (by omega) l
  refine ⟨⟨ha,by omega,by rw [ep,g.left.father]⟩,by rw [ep];exact g.thin,
    ⟨hp,by omega,by rw [eh,g.right.father]⟩,g.stop.trans r,?_,by rw [eh];exact g.plain⟩
  rintro i rfl
  have f := g.level i rfl
  have t : h+i≤b := g.stop
  refine ⟨f.pos,by omega,eh.trans f.main,?_⟩
  intro j u
  exact (e _ (by omega) (by omega)).trans (f.leaves j u)

theorem Strip.change (g : Strip X b a L z) (e : ∀ i, 0< i → i≤b → line Y i=line X i)
    (r : b≤c) (s : c≤Y.length) : Strip Y c a L z := by
  induction g with
  | nil => exact .nil
  | cons f _ ih => exact .cons (f.change e r s) ih

theorem Strip.along (g : Strip X b a L z) : Under X a z := by
  induction g with
  | nil => exact .refl
  | cons f _ ih => exact ((Under.one f.left).step f.right).trans ih

theorem Strip.append (g : Strip X b a L h) (f : Strip X b h M z) : Strip X b a (L++M) z := by
  induction g with
  | nil => exact f
  | cons e _ ih => exact .cons e (ih f)

theorem Strip.atLeaf (g : Strip X b a (L++d::M) z) :
    ∃ x p h, Strip X b a L x ∧ Pair X b x p h d ∧ Strip X b h M z := by
  induction L generalizing a with
  | nil => cases g with | cons e f => exact ⟨_,_,_,.nil,e,f⟩
  | cons _ _ ih =>
    cases g with
    | cons e f =>
      obtain ⟨x,p,h,l,r,t⟩ := ih f
      exact ⟨x,p,h,.cons e l,r,t⟩

theorem Stock.low (g : Stock X b z n t) : b≤t := by
  induction g with
  | nil => exact le_rfl
  | snoc _ l _ _ ih => exact ih.trans l.le

theorem Stock.trim (g : Stock X b z n t) (e : Y <+: X) (l : t≤Y.length) : Stock Y b z n t := by
  induction g with
  | nil => exact .nil
  | snoc _ h _ w ih => exact .snoc (ih (h.le.trans l)) h l (w.trim e l)

theorem strict (w : AtBlock k) (l : k.P≤a) (r : a<b) : k.φ a<k.φ b :=
  w.toSetUp.strict (fun _ e => (l.not_gt e).elim)
    (fun _ e => ((l.trans r.le).not_gt e).elim) r

theorem stretch (w : AtBlock k) (l : k.P≤a) (r : a+i≤b) : k.φ a+i≤k.φ b := by
  induction i generalizing b with
  | zero =>
    rcases Nat.eq_or_lt_of_le r with rfl|t
    · exact le_rfl
    exact (strict w l t).le
  | succ i ih =>
    have m := ih (b:=a+i) le_rfl
    have u := strict w (l.trans (Nat.le_add_right a i)) (show a+i<b by omega)
    omega

theorem inside (s : AtBlock k) (w : X <+: k.X.dropLast) (l : a≤X.length) : a<k.X.length := by
  have m := w.length_le
  rw [List.length_dropLast] at m
  have := s.ne
  omega

theorem Stock.copy (g : Stock X b z n t) (w : AtBlock k) (m : X <+: k.X.dropLast)
    (l : k.P≤b) : Stock (out k) (k.φ b) (k.φ z) n (k.φ t) := by
  induction g with
  | nil => exact .nil
  | snoc f p q e ih =>
    have lo := l.trans (f.low.trans p.le)
    have hi := inside w m q
    exact .snoc ih (strict w (l.trans f.low) p) (w.in_φ lo hi)
      (Exact.high w (e.extend (m.trans (List.dropLast_prefix _))) hi lo)

theorem copy_edge (w : AtBlock k) (m : X <+: k.X.dropLast) (e : Qedge X a p)
    (l : k.P≤p) (t : (line X p).count≤2) :
    Qedge (out k) (k.φ a) (k.φ p) ∧ (line (out k) (k.φ p)).count≤2 := by
  have pre := m.trans (List.dropLast_prefix _)
  have hi := inside w m e.bound
  have u : (k.row p).count ≤ 2 := by
    rw [Block.row,lineInitial pre e.bound (Nat.zero_lt_of_lt e.lt)];exact t
  have v := (Exact.same_iff w l hi).mp (Exact.thin_width w l hi u)
  rw [Block.row,(e.lift pre).father] at v
  exact ⟨v,Exact.forward_thin w l hi u⟩

theorem Pair.copy (g : Pair X b a p h d) (w : AtBlock k) (m : X <+: k.X.dropLast)
    (l : k.P≤p) : Pair (out k) (k.φ b) (k.φ a) (k.φ p) (k.φ h) d := by
  have lo := l.trans g.right.lt.le
  obtain ⟨e,t⟩ := copy_edge w m g.left l g.thin
  obtain ⟨f,u⟩ := copy_edge w m g.right lo g.plain
  refine ⟨e,t,f,stretch w lo g.stop,?_,u⟩
  rintro i rfl
  have v := g.level i rfl
  have c := v.lift (m.trans (List.dropLast_prefix _))
  have hi := inside w m v.endAt
  have r := copy_fan w lo hi c.main c.leaves
  have sub := w.front_out (show k.P≤h+i+1 by omega) hi
  change k.done (h+i) <+: _ at sub
  rw [r] at sub
  exact (append_fan _ _ _ _ _ (w.frontLength lo)).lift sub

theorem Strip.copy (g : Strip X b a L z) (w : AtBlock k) (m : X <+: k.X.dropLast)
    (l : k.P≤a) : Strip (out k) (k.φ b) (k.φ a) L (k.φ z) := by
  induction g with
  | nil => exact .nil
  | cons e _ ih =>
    have q := l.trans e.left.lt.le
    exact .cons (e.copy w m q) (ih (q.trans e.right.lt.le))

/-- In the zero case the new endpoint is the first copy of the pivot.
The old thinness condition is what lets another cut cross this new endpoint. -/
theorem Pair.choose (g : Pair X b a p h (d+1)) (s : OK X C) (v : Under X h C.father)
    (l : j≤d) : ∃ k, Path (X++[C]) k.X ∧ Split X a p j k ∧ (line (out k) (k.φ a)).count≤2 := by
  have r := Relay.base (g.level d rfl)
  cases j with
  | succ i =>
    obtain ⟨k,q,w⟩ := r.split s v g.left l
    exact ⟨k,q,w,by rw [(w.budget i rfl).main];exact le_rfl⟩
  | zero =>
    have z := r.expose s v l
    let Y := X++[three a p (X.length+1)]
    have run : ThreeRun Y a p := ⟨Path.trans s z,by unfold Y;rw [lastLine,List.length_append,
      List.length_singleton],g.left.lift (List.prefix_append _ _)⟩
    have loc : site Y 2 a=X.length+1 := (run.before 1).trans (run.first.trans (by simp [Y]))
    have link : Qedge (expand Y 2) p (site Y 2 a) := by
      rw [run.before 1];exact run.run (by decide : 0<2)
    have pre : X <+: Y.dropLast := by unfold Y;rw [List.dropLast_concat]
    refine ⟨⟨Y,1⟩,z,⟨run.atBlock 1,pre,by change (active Y).minPt=a;rw [run.row];rfl,
      run.pivot,loc,link,by intros;omega⟩,?_⟩
    have eq := (copy_edge (run.atBlock 0) pre g.left run.pivot.le g.thin).2
    change (line (expand Y 2) (site Y 2 a)).count≤2
    rw [run.before 1,lineInitial (run.frame.ready.more run.frame.ctrl (by decide : 1≤2))
      (run.edge_next 0).bound (Nat.zero_lt_of_lt (run.edge_next 0).lt)]
    exact eq

theorem Board.openRow (g : Board X L (n+1)) (s : Path D X) :
    ∃ Y C b z t, Y++[C] <+: X ∧ z≤b ∧ b≤Y.length ∧ Strip Y b 2 L z ∧
      Stock Y b z n t ∧ Under Y z C.father := by
  obtain ⟨b,z,u,lo,_,w,r⟩ := g
  cases r with
  | @snoc n t u e ht hu m =>
    have l := e.low
    cases u with
    | zero => omega
    | succ u =>
      let Y := X.take u
      let C := X[u]'hu
      have pre : Y++[C] <+: X := by
        rw [show Y++[C]=X.take (u+1) from List.take_concat_get' X u hu];exact List.take_prefix _ _
      have sub : Y <+: X := List.take_prefix _ _
      have len : Y.length=u := by rw [show Y=X.take u from rfl,List.length_take];omega
      have row : line X (u+1)=C := (lineInitial pre (by simp [len]) (by omega)).trans
        (last_new _ _ (by omega))
      have edge : Qedge X C.father (u+1) := by
        have h := ((sound030.ofPath s).rows _ (by omega : 0<u+1) hu).left
        rw [row] at h
        exact ⟨h,hu,by rw [row]⟩
      refine ⟨Y,C,b,z,t,pre,lo,by omega,w.change ?_ le_rfl (by omega),e.trim sub (by omega),
        (m.pop edge (by omega)).trim sub (by have := edge.lt;omega)⟩
      intro i h q
      exact (lineInitial sub (by omega) h).symm

/-- A single edit leaves the prefix intact and carries every subsequent leaf,
including zero jumps and all unused work rows, to its physical image. -/
theorem Board.insert (g : Board X (L++(d+1)::M) (n+1)) (s : Path D X) (l : j≤d) :
    ∃ Y, Path X Y ∧ R Y<R X ∧ Board Y (L++j::(d+1)::M) n := by
  obtain ⟨Y,C,b,z,t,sub,lo,hi,r,stock,reach⟩ := g.openRow s
  obtain ⟨a,p,h,left,w,right⟩ := r.atLeaf
  have valid : OK Y C := s.trans (Path.ofPrefix sub)
  obtain ⟨k,path,f,thin⟩ := w.choose valid (right.along.trans reach) l
  have v := f.block
  have x := f.pivot.le.trans w.right.lt.le
  have y := x.trans right.along.le
  have bound := y.trans lo
  have room := v.in_φ bound (inside v f.kept hi)
  have old := w.copy v f.kept f.pivot.le
  have tail := right.copy v f.kept x
  have le : k.φ z≤k.φ b := stretch v y (i:=0) lo
  have m := (f.copied w.left).lt.trans old.right.lt
  have bnd : k.φ a+(j-1)≤k.φ b := by
    have p' := old.stop
    omega
  have after : b≤k.φ b := by have := f.site;omega
  have first := left.change (fun _ i u => lineInitial f.prior (u.trans hi) i) after room
  have new : Pair (out k) (k.φ b) a p (k.φ a) j :=
    ⟨w.left.lift f.prior,by rw [lineInitial f.prior w.left.bound (Nat.zero_lt_of_lt w.left.lt)];exact w.thin,
      f.added,bnd,f.budget,thin⟩
  refine ⟨out k,(Path.ofPrefix sub).trans (path.trans v.reaches),?_,k.φ b,k.φ z,k.φ t,le,
    room,first.append (.cons new (.cons old tail)),stock.copy v f.kept bound⟩
  have below := f.rank valid path
  rcases pathCases (Path.ofPrefix sub) with e|p'
  · rw [e];exact below
  exact below.trans (des_lt (sound030.ofPath s) p')

/-- The final band may be spent to choose a fresh, unbounded finite number of work rows. -/
theorem refill (s : OK X C) (strip : Strip X X.length 2 L a) (e : Qedge X a p)
    (r : Cluster X a p h d) (v : Under X h C.father) (n : ℕ) :
    ∃ Y, Path (X++[C]) Y ∧ R Y<R (X++[C]) ∧ Board Y L (n+1) := by
  have z := (Relay.base r).expose s v (Nat.zero_le d)
  let W := X++[three a p (X.length+1)]
  have run : ThreeRun W a p := ⟨Path.trans s z,by unfold W;rw [lastLine,List.length_append,
    List.length_singleton],e.lift (List.prefix_append _ _)⟩
  have pre : X <+: W.dropLast := by unfold W;rw [List.dropLast_concat]
  have stock (i : ℕ) : Stock (expand W (i+1)) X.length a (i+1) (site W (i+1) p) := by
    have sub := pre.trans (run.atBlock i).retained
    induction i with
    | zero =>
      have start : X.length<site W 1 p := by rw [run.first];simp [W]
      exact .snoc .nil start (run.edge_next 0).bound ((Under.one (e.lift sub)).step (run.edge_next 0))
    | succ i ih =>
      have older : X <+: expand W (i+1) := pre.trans (run.atBlock i).retained
      have keep : expand W (i+1) <+: expand W (i+2) := Exact.prior (run.atBlock (i+1))
      have move {m t} (g : Stock (expand W (i+1)) X.length a m t) :
          Stock (expand W (i+2)) X.length a m t := by
        induction g with
        | nil => exact .nil
        | snoc _ lt hi reach ih => exact .snoc ih lt (hi.trans keep.length_le) (reach.extend keep)
      have old := move (ih older)
      have reach : Under (expand W (i+2)) a (site W (i+1) p) := by
        cases old with | snoc _ _ _ u => exact u
      have next := run.edge_next (i+1)
      exact .snoc old next.lt next.bound (reach.step next)
  have w := run.atBlock n
  have sub := pre.trans w.retained
  have lower : R (expand W (n+1))<R W := by
    rw [←expand_op run.positive]
    exact step_lt (sound030.ofPath run.std) ⟨by simp [W],_,rfl⟩
  refine ⟨expand W (n+1),z.trans w.reaches,?_,X.length,a,site W (n+1) p,
    e.lt.le.trans e.bound,sub.length_le,strip.change (fun _ h u => lineInitial sub u h)
      le_rfl sub.length_le,stock n⟩
  rcases pathCases (show Path (X++[C]) W from z) with f|g
  · rw [f];exact lower
  exact lower.trans (des_lt s.sound g)

/-- A fixed physical source. Every future finite stock is chosen strictly below it. -/
structure Source (X : Diagram) (L : List ℕ) : Prop where
  valid : Path D X
  fund : ∀ n, ∃ Y, Path X Y ∧ R Y<R X ∧ Board Y L (n+1)

open Init (layer mid head tile)

theorem mid_thin (d n i : ℕ) (l : i≤n) : (line (layer d n) (mid d i)).count≤2 := by
  cases i with
  | zero =>
    have start : four <+: layer d 0 := by
      rw [layer,expand_zero,F_succ,List.dropLast_concat];exact leaf_prior _
    have more : layer d 0 <+: layer d n :=
      (Init.block d 0).ready.more (Init.block d 0).ctrl (Nat.zero_le n)
    have e : mid d 0=3 := rfl
    rw [e,lineInitial (start.trans more) (by decide) (by decide)];exact le_rfl
  | succ i =>
    let k := tile d i
    have w : AtBlock k := Init.block d i
    have e : k.P=3 := Init.pivot_F d i
    have lo := e.le
    have hi : 3<k.X.length := e ▸ w.src_room
    have g := Exact.forward_thin w lo hi (by
      change (line (F (d+1)) 3).count≤2
      rw [lineInitial (leaf_prior _) (by decide) (by decide)];exact le_rfl)
    have more : out k <+: layer d n := w.ready.more w.ctrl l
    rw [show mid d (i+1)=k.φ 3 from rfl,lineInitial more (w.in_φ lo hi) (w.pos_φ lo)]
    exact g

theorem initial_strip (d n i : ℕ) (l : i≤n) :
    Strip (layer d n) (layer d n).length 2 (List.replicate i (d+1)) (head d i) := by
  induction i with
  | zero => exact .nil
  | succ i ih =>
    have v := Nat.le_of_succ_le l
    have g := Init.bands d n
    have r := g.group i v
    have e : Pair (layer d n) (layer d n).length (head d i) (mid d i) (head d (i+1)) (d+1) :=
      ⟨g.pair i v,mid_thin _ _ _ v,Init.link d n i v,r.endAt,
        fun j u => Nat.succ.inj u ▸ r,by rw [r.main];exact le_rfl⟩
    rw [List.replicate_succ']
    exact (ih v).append (.cons e .nil)

theorem initial (d n : ℕ) :
    ∃ X, Path (F (d+1)) X ∧ R X<R (F (d+1)) ∧ Source X (List.replicate n (d+1)) := by
  obtain ⟨C,path,tip,lt⟩ := Init.ready d n
  have s : OK (layer d n) C := (F_path _).trans path
  have g := Init.bands d n
  exact ⟨_,path,lt,s,refill s (initial_strip d n n le_rfl) (g.pair _ le_rfl)
    (g.group _ le_rfl) (by rw [tip];exact .refl)⟩

/-- Scripts remember every insertion and may choose a freshly inserted leaf later. -/
inductive Edits : List ℕ → List ℕ → ℕ → Prop where
  | nil {L : List ℕ} : Edits L L 0
  | one {L M : List ℕ} {d j : ℕ} : j≤d → Edits (L++(d+1)::M) (L++j::(d+1)::M) 1
  | join {L M N : List ℕ} {m n : ℕ} : Edits L M m → Edits M N n → Edits L N (m+n)

/-- A chain of exactly `n` strict physical descents. -/
inductive Runs : Diagram → Diagram → ℕ → Prop where
  | nil {X : Diagram} : Runs X X 0
  | one {X Y : Diagram} : Path X Y → R Y<R X → Runs X Y 1
  | join {X Y Z : Diagram} {m n : ℕ} : Runs X Y m → Runs Y Z n → Runs X Z (m+n)

theorem Runs.path (g : Runs X Y n) : Path X Y := by
  induction g with
  | nil => exact .here _
  | one p _ => exact p
  | join _ _ a b => exact a.trans b

theorem Runs.le (g : Runs X Y n) : R Y≤R X := by
  induction g with
  | nil => exact le_rfl
  | one _ e => exact e.le
  | join _ _ a b => exact b.trans a

theorem Edits.play (e : Edits L M n) (s : Path D X) (g : Board X L (n+i)) :
    ∃ Y, Runs X Y n ∧ Board Y M i := by
  induction e generalizing X i with
  | nil => exact ⟨X,.nil,by simpa using g⟩
  | one v =>
    rw [Nat.add_comm 1 i] at g
    obtain ⟨Y,p,q,f⟩ := g.insert s v
    exact ⟨Y,.one p q,f⟩
  | join _ _ a b =>
    rw [Nat.add_assoc] at g
    obtain ⟨Y,p,f⟩ := a s g
    obtain ⟨Z,q,h⟩ := b (s.trans p.path) f
    exact ⟨Z,.join p q,h⟩

theorem Source.play (s : Source X L) (e : Edits L M n) (i : ℕ) :
    ∃ Y, Runs X Y (1+n) ∧ R Y<R X ∧ Board Y M (i+1) := by
  obtain ⟨Y,p,q,g⟩ := s.fund (n+i)
  rw [Nat.add_assoc] at g
  obtain ⟨Z,r,h⟩ := e.play (s.valid.trans p) g
  exact ⟨Z,.join (.one p q) r,r.le.trans_lt q,h⟩


/-- A positive jump in reserve makes a loaded board into a source. The
prefix itself still lives on the current physical path. -/
theorem Board.reserve (g : Board X (M++(d+1)::N) (n+1)) (s : Path D X) :
    Board X M (n+1) ∧ Source X M := by
  constructor
  · obtain ⟨b,z,t,lo,hi,w,stock⟩ := g
    obtain ⟨a,p,h,left,e,right⟩ := w.atLeaf
    have old := ((Under.one e.left).step e.right).trans right.along
    refine ⟨b,a,t,old.le.trans lo,hi,left,?_⟩
    suffices ∀ m u, Stock X b z m u → Stock X b a m u from this _ _ stock
    intro m u st
    induction st with
    | nil => exact .nil
    | snoc _ h q r ih => exact .snoc ih h q (old.trans r)
  obtain ⟨Y,C,b,z,t,sub,_,hi,r,_,reach⟩ := g.openRow s
  obtain ⟨a,p,h,left,w,right⟩ := r.atLeaf
  have valid : OK Y C := s.trans (Path.ofPrefix sub)
  have f := left.change (Y:=Y) (fun _ _ _ => rfl) hi le_rfl
  refine ⟨s,?_⟩
  intro i
  obtain ⟨Z,u,v,q⟩ := refill valid f w.left (w.level d rfl) (right.along.trans reach) i
  refine ⟨Z,(Path.ofPrefix sub).trans u,?_,q⟩
  rcases pathCases (Path.ofPrefix sub) with eq|dsc
  · rw [eq];exact v
  exact v.trans (des_lt (sound030.ofPath s) dsc)

theorem Edits.suffix (e : Edits L M n) (N : List ℕ) : Edits (L++N) (M++N) n := by
  induction e with
  | nil => exact .nil
  | one h => simp only [List.append_assoc,List.cons_append];exact .one h
  | join _ _ a b => exact .join a b

/-- A cut at a positive jump discards that leaf and the suffix. Its endpoint
can now supply the entire next finite script, independently of the old stock. -/
theorem Source.cut (s : Source X L) (e : Edits L (M++(d+1)::N) n) :
    ∃ Y, Path X Y ∧ R Y<R X ∧ Source Y M := by
  obtain ⟨Z,p,q,g⟩ := s.play e 0
  exact ⟨Z,p.path,q,(g.reserve (s.valid.trans p.path)).2⟩

#print axioms Board.reserve
#print axioms Edits.suffix
#print axioms Pair.choose
#print axioms Board.insert
#print axioms refill
#print axioms initial
#print axioms Edits.play
#print axioms Source.play
#print axioms Source.cut
end WeakRelay.LinkFair
