import YNext.Seek
import YNext.Quiet
import YNext.LeafPlain

/-! Reading hidden same-parent leaves through arbitrarily many vertical rows. -/
set_option autoImplicit false
namespace WeakRelay
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock YNext
open GapStudy.ThreeSort.Local.Arith.Moves.Siblings (copy_leaf)

variable {X : Diagram} {C r : Line} {a p h d i v u b x y z t j : ℕ}

def fan (a p h : ℕ) : ℕ → Diagram
  | 0 => [three a p h]
  | j+1 => fan a p h j ++ [quad a p h (h+j+1)]

theorem fan_len (a p h j : ℕ) : (fan a p h j).length=j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [fan,List.length_append,ih];rfl

theorem fan_head (a p h j : ℕ) : [three a p h] <+: fan a p h j := by
  induction j with
  | zero => exact List.prefix_refl _
  | succ j ih => exact ih.trans (List.prefix_append _ _)

structure Cluster (X : Diagram) (a p h d : ℕ) : Prop where
  pos : 0<h
  endAt : h+d≤X.length
  main : line X h=three a p h
  leaves : ∀ j, j<d → line X (h+j+1)=quad a p h (h+j+1)

variable {k : Block}

/-- Any complete block containing the cluster keeps its members consecutive. -/
theorem copy_fan (w : AtBlock k) (l : k.P≤h) (q : h+d<k.X.length)
    (e : k.row h=three a p h) (f : ∀ j, j<d → k.row (h+j+1)=quad a p h (h+j+1)) :
    k.done (h+d)=k.front h ++ fan (k.φ a) (k.φ p) (k.φ h) d := by
  induction d with
  | zero =>
    have m := w.mapped l q
    have n : (k.row h).marks=[] := by rw [e]
    have s : k.pad h=[] := by rw [w.pad_eq l q,e,if_pos rfl]
    have u : k.basic h=⟨(k.row h).period,(k.row h).pts.map k.φ,[]⟩ := by
      rw [←m.per,←m.pts,←w.noMarks l q n]
    rw [Nat.add_zero,w.split l,Block.groupNil s,w.blank l q n,u,e];rfl
  | succ d ih =>
    have g := ih (by omega) (fun j t => f j (by omega))
    have u : k.front (h+d+1)=k.front h ++ fan (k.φ a) (k.φ p) (k.φ h) d := g
    have len := w.frontLength l
    have new := w.frontLength (show k.P≤h+d+1 by omega)
    rw [u,List.length_append,fan_len] at new
    have addr : k.φ (h+d+1)=k.φ h+d+1 := by omega
    have top : (line (k.front (h+d+1)) (k.φ h)).father=k.φ p := by
      have pre : k.front h ++ [three (k.φ a) (k.φ p) (k.φ h)] <+: k.front (h+d+1) := by
        obtain ⟨L,m⟩ := fan_head (k.φ a) (k.φ p) (k.φ h) d
        exact ⟨L,by rw [List.append_assoc,m,u]⟩
      rw [lineInitial pre (by simp;omega) (by omega),last_new _ _ len];rfl
    rw [←Nat.add_assoc,copy_leaf (i:=h+d+1) w (by omega) (by omega) (f d (Nat.lt_succ_self d)) top,
      u,addr,fan,List.append_assoc];rfl

/-- The input suffix is untouched except for its active row. -/
theorem read_cluster (g : Cluster X a p h d) (s : OK X C) (v : C.pivot=h) (l : j≤d) :
    Path (X++[C]) (X++fan (Shift.move X C a) (Shift.move X C p) (X.length+1) j) := by
  let k : Block := ⟨X++[C],0⟩
  have top : k.C=C := lastLine _ _
  have piv : k.P=h := (congrArg Line.pivot top).trans v
  have w : AtBlock k := AtBlock.first s (show 0<k.P by rw [piv];exact g.pos)
  have bound := g.endAt
  have pos := g.pos
  have endAt : h+j<k.X.length := by change _<(X++[C]).length;simp;omega
  have head : k.row h=three a p h :=
    (lineInitial (List.prefix_append X [C]) (by omega) pos).trans g.main
  have leaves : ∀ t, t<j → k.row (h+t+1)=quad a p h (h+t+1) := by
    intro t u
    exact (lineInitial (List.prefix_append X [C]) (by omega) (by omega)).trans (g.leaves t (by omega))
  have e := copy_fan w piv.le endAt head leaves
  have front : k.front h=X := by
    rw [←piv,w.before];change expand (X++[C]) 0=X;rw [expand_zero,List.dropLast_concat]
  have tip : k.φ h=X.length+1 := by rw [←w.frontLength piv.le,front]
  have act (i) (lt : i<h) (m : i∈(k.row h).pts) : k.φ i=Shift.move X C i := by
    by_cases small : i<k.A
    · rw [w.old _ small,move_low X (by rw [←top];exact small)]
    have r := w.dom piv.le (show h≤k.X.length by omega) m
    have t := w.middle (le_of_not_gt small) (lt.trans_eq piv.symm) (List.mem_of_mem_take (r (le_of_not_gt small) (lt.trans_eq piv.symm)))
    rw [t];change (active (X++[C])).ap (X++[C]).length i=_
    rw [lastLine,List.length_append,List.length_singleton];rfl
  have shp := (w.source piv.le (by omega)).sh
  rw [head] at shp
  have ma := act a (shp.beforeEnd (j:=0) (by simp)) (by rw [head];simp)
  have mp := act p shp.left (by rw [head];simp)
  have sub := w.front_out (show k.P≤h+j+1 by omega) endAt
  change k.done (h+j) <+: _ at sub
  rw [e,front,ma,mp,tip] at sub
  exact w.reaches.trans (Path.ofPrefix sub)

/-- `b` bounds how far left the surrounding control can reach. Each
vertical link has two consecutive cells and fixes its preceding pivot. -/
inductive Relay (X : Diagram) (d : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | base {a p h : ℕ} : Cluster X a p h d → Relay X d 0 a p h
  | link {b a p h x y z : ℕ} : Relay X d b a p h → 0<z → b≤(line X z).minPt →
      (line X z).pivot=h → Cell (line X z) a p x → Cell (line X z) p h y →
      Relay X d (h+1) x y z

/-- Collapse any number of matched links, then read exactly the requested
number of siblings. Every work row before the last one stays fixed. -/
theorem Relay.read (g : Relay X d b a p h) (s : OK X C) (v : C.pivot=h)
    (bound : b≤C.minPt) (l : j≤d) :
    Path (X++[C]) (X++fan (Shift.move X C a) (Shift.move X C p) (X.length+1) j) := by
  induction g generalizing C with
  | base w => exact read_cluster w s v l
  | @link b a p h x y z _ _ low piv e f ih =>
    have pos : 0<C.pivot := by have := s.form.minimum;omega
    obtain ⟨r,q⟩ := s.rewind pos
    have sh := q.src.sh
    rw [v] at sh
    have ph := f.lt sh
    have ap := e.lt sh
    have hb : h<C.minPt := bound
    have min : (line X z).minPt≤h := sh.minimum.trans_eq piv
    have u : r.pivot=h := by rw [q.pivot,v,piv,move_low X hb]
    have t : b≤r.minPt := by rw [q.min,v,move_low X (min.trans_lt hb)];exact low
    have m := q.cell (by rw [v];exact e : Cell (line X C.pivot) a p x)
    have n := q.cell (by rw [v];exact f : Cell (line X C.pivot) p h y)
    rw [move_low X (ap.trans (ph.trans hb)),move_low X (ph.trans hb)] at m
    rw [move_low X (ph.trans hb),move_low X hb] at n
    have r0 := ih q.out u t
    rw [q.out.active_point m,q.out.active_point n] at r0
    exact q.reads.trans r0

/-- Begin with an arbitrary active row whose father has the specified
ancestor. No direct access to any of the off-path leaves is required. -/
theorem Relay.expose (g : Relay X d b a p h) (s : OK X C) (v : Under X h C.father)
    (l : j≤d) : Path (X++[C]) (X++fan a p (X.length+1) j) := by
  have w := Seek.ancestor s v
  have t := s.read w.reads
  have hw : b≤h ∧ a<h ∧ p<h := by
    cases g with
    | base c =>
      have pos := c.pos
      have sh := (t.origin pos).sh
      change Shape (line X h) h at sh
      rw [c.main] at sh
      exact ⟨Nat.zero_le _,sh.beforeEnd (j:=0) (by simp),sh.left⟩
    | @link u m n z a p h _ pos _ piv e f =>
      have sh : Shape (line X h) h := (t.origin pos).sh
      exact ⟨piv ▸ sh.pivotLt,e.old sh,f.old sh⟩
  have r := g.read t rfl hw.1 l
  rw [move_pair _ _ _ hw.2.1,move_pair _ _ _ hw.2.2] at r
  exact w.reads.trans r

variable {Y : Diagram}

theorem Cluster.lift (q : Cluster X a p h d) (m : X <+: Y) : Cluster Y a p h d := by
  have u := q.endAt
  exact ⟨q.pos,u.trans m.length_le,(lineInitial m (by omega) q.pos).trans q.main,
    fun i r => (lineInitial m (by omega) (by omega)).trans (q.leaves i r)⟩

theorem append_fan (X : Diagram) (a p h d : ℕ) (l : X.length+1=h) :
    Cluster (X++fan a p h d) a p h d := by
  induction d with
  | zero => exact ⟨by omega,by rw [List.length_append,fan_len];omega,last_new _ _ l,by intros;omega⟩
  | succ d ih =>
    rw [fan,←List.append_assoc]
    have m := ih.lift (List.prefix_append _ [quad a p h (h+d+1)])
    refine ⟨m.pos,by rw [List.length_append,List.length_append,fan_len,List.length_singleton];omega,
      m.main,?_⟩
    intro i r
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r) with rfl|v
    · exact last_new _ _ (by rw [List.length_append,fan_len];omega)
    exact m.leaves i v

/-- One cut. Positive levels leave a new physical cluster of the lower
capacity. The same two vertices are inserted into the parent chain at
all levels, including zero. -/
structure Split (X : Diagram) (a p j : ℕ) (k : Block) : Prop where
  block : AtBlock k
  kept : X <+: k.X.dropLast
  left : k.A=a
  pivot : k.P=p
  site : k.φ a=X.length+1
  added : Qedge (out k) p (k.φ a)
  budget : ∀ i, j=i+1 → Cluster (out k) a p (k.φ a) i

theorem Relay.split (g : Relay X d b a p h) (s : OK X C) (v : Under X h C.father)
    (e : Qedge X a p) (l : j≤d) :
    ∃ k, Path (X++[C]) k.X ∧ Split X a p j k := by
  have r := g.expose s v l
  have a0 := e.lt
  cases j with
  | zero =>
    let Y := X++[three a p (X.length+1)]
    have t : ThreeRun Y a p := ⟨Path.trans s r,by unfold Y;rw [lastLine,List.length_append,List.length_singleton],e.lift (List.prefix_append _ _)⟩
    have u : site Y 2 a=X.length+1 := (t.before 1).trans (t.first.trans (by simp [Y]))
    have f : Qedge (expand Y 2) p (site Y 2 a) := by
      rw [t.before 1];exact t.run (by decide : 0<2)
    exact ⟨⟨Y,1⟩,r,t.atBlock 1,by change X <+: (X++[_]).dropLast;rw [List.dropLast_concat],
      by change (active Y).minPt=a;rw [t.row];rfl,t.pivot,u,f,by intros;omega⟩
  | succ i =>
    let z := X.length+1
    let Y := X++fan a p z (i+1)
    let k : Block := ⟨Y,0⟩
    have top : k.C=quad a p z (z+i+1) := by
      change active (X++fan a p z (i+1))=_
      rw [fan,←List.append_assoc,lastLine]
    have L : k.A=a := by rw [Block.A,top];rfl
    have P : k.P=p := by rw [Block.P,top];rfl
    have u : k.X.dropLast=X++fan a p z i := by
      change (X++fan a p z (i+1)).dropLast=_
      rw [fan,←List.append_assoc,List.dropLast_concat]
    have w : AtBlock k := AtBlock.first (Path.trans s r) (show 0<k.P by omega)
    have b : k.φ a=z := by
      rw [w.middle L.le (by omega) (by rw [top];simp [quad])]
      change k.C.ap k.X.length a=z
      rw [top,Line.ap,show (quad a p z (z+i+1)).minPt=a from rfl,
        show (quad a p z (z+i+1)).pivot=p from rfl,if_neg (lt_irrefl _),if_neg a0.not_ge]
      simp [quad,Line.atN]
    have q := w.retained
    rw [u] at q
    have f := (append_fan X a p z i rfl).lift q
    refine ⟨k,r,w,by rw [u];exact List.prefix_append _ _,L,P,b,?_,?_⟩
    · rw [b];exact ⟨Nat.lt_succ_of_le e.bound,(Nat.le_add_right _ _).trans f.endAt,by rw [f.main];rfl⟩
    intro n eq
    rw [b,←Nat.succ.inj eq];exact f

namespace Split
variable (w : Split X a p j k)
include w

theorem prior : X <+: out k := w.kept.trans w.block.retained

theorem copied (e : Qedge X a p) : Qedge (out k) (k.φ a) (k.φ p) := by
  have m := e.lift (w.kept.trans (List.dropLast_prefix _))
  have u := w.block.root_edge
  rw [w.pivot,show (k.row p).father=a from m.father] at u
  have l : p<k.X.length := w.pivot ▸ w.block.src_room
  have f := w.block.in_φ w.pivot.le l
  have b := (w.block.out_rows _ (w.block.pos_φ w.pivot.le) f).left
  rw [u] at b
  exact ⟨b,f,u⟩

theorem exact_width (q : Qedge X x a) (e : Qedge X a p) :
    width k a=2 ∧ width k p=0 ∧ ∀ i, i<a → width k i=0 := by
  have m := w.kept.trans (List.dropLast_prefix _)
  have f : Road (out k) x [a,p] (k.φ a) :=
    ((Road.last (q.lift w.prior)).more (e.lift w.prior)).more w.added
  refine ⟨?_,?_,fun _ l => Exact.fixed_width w.block (l.trans_eq w.left.symm)⟩
  · rw [Exact.width_eq (q.lift m),w.block.old _ (q.lt.trans_eq w.left.symm),inner,
        f.inside_eq le_rfl];rfl
  rw [Exact.width_eq (e.lift m),(w.copied e).inner];rfl

theorem copied_width (q : Qedge X x a) (e : Qedge X a p) (lo : p≤ i)
    (hi : i<k.X.length) (pivot : (k.row i).pivot=a) (large : 1<(k.row i).count) :
    width k i=2 := by
  rw [Exact.propagate w.block (w.pivot.trans_le lo) hi large,pivot]
  exact (w.exact_width q e).1
end Split


theorem Relay.lift (g : Relay X d b a p h) (m : X <+: Y) (s : Path IBLP.D X)
    (t : h≤X.length) : Relay Y d b a p h := by
  induction g with
  | base f => exact .base (f.lift m)
  | @link u a p h x y z _ pos low piv e f ih =>
    have lt := ((sound030.ofPath s).rows z pos t).pivotLt
    rw [piv] at lt
    have r := lineInitial m t pos
    exact .link (ih (lt.le.trans t)) pos (by rw [r];exact low) (by rw [r];exact piv)
      (by rw [r];exact e) (by rw [r];exact f)

theorem Split.resume_base (w : Split X a p j k) (g : Cluster X a p h d) (lo : p≤h) :
    Cluster (out k) (k.φ a) (k.φ p) (k.φ h) d := by
  have l := w.pivot.trans_le lo
  have m := g.lift (w.kept.trans (List.dropLast_prefix _))
  have b := g.endAt.trans w.kept.length_le
  rw [List.length_dropLast] at b
  have q : h+d<k.X.length := by have := w.block.src_room;omega
  have eq := copy_fan w.block l q m.main m.leaves
  have sub := w.block.front_out (show k.P≤h+d+1 by omega) q
  change k.done (h+d) <+: _ at sub
  rw [eq] at sub
  exact (append_fan _ _ _ _ _ (w.block.frontLength l)).lift sub

theorem fixed_cell (w : AtBlock k) (scan : k.InScan h (k.row h))
    (c : Cell (k.row h) x y a) (l : y<k.A) :
    Cell (line (out k) (k.φ h)) x y (k.φ a) := by
  have e := Exact.image w scan c (Nat.zero_le _)
  have v := Exact.fill_width w scan c
  rw [Exact.fixed_width w l] at v
  rw [List.eq_nil_of_length_eq_zero v,w.old _ l,w.old _ ((c.lt scan.shape.toShape).trans l)] at e
  exact e

/-- Splitting does not spend the old capacity in the shifted copy. -/
theorem Split.resume (w : Split X a p j k) (g : Relay X d b a p h)
    (lo : p<h) (hi : h≤X.length) (bound : b≤a) :
    Relay (out k) d b (k.φ a) (k.φ p) (k.φ h) := by
  cases g with
  | base f => exact .base (w.resume_base f lo.le)
  | @link u x y z a p h t pos low piv e f =>
    have l := w.pivot.trans_le lo.le
    have m := w.kept.trans (List.dropLast_prefix _)
    have hi' := hi.trans w.kept.length_le
    rw [List.length_dropLast] at hi'
    have r : h<k.X.length := by omega
    have lt : z<k.A := bound.trans_eq w.left.symm
    have eq : k.row h=line X h := lineInitial m hi pos
    rw [←eq] at low piv e f
    have v := Exact.original w.block l r
    have large : 1<(k.row h).period := by
      rcases Nat.eq_or_lt_of_le v.sh.pos with one|q
      · have n := v.kind.1 one.symm
        have xy := e.lt v.sh
        obtain ⟨i,m₁,t₁,_,j₁⟩ := e
        obtain ⟨j,m₂,t₂,_,j₂⟩ := f
        rw [show j=i by omega] at j₂ t₂
        omega
      exact q
    have scan := w.block.complex l r large
    have min := (w.block.family_growth scan (Nat.zero_le _)).2.2.1
    have right := v.sh.pivotLt
    rw [piv] at right
    have old : Path IBLP.D X := w.block.std.trans (Path.ofPrefix m)
    refine .link (t.lift w.prior old (right.le.trans hi)) (w.block.pos_φ l) ?_ ?_
      (fixed_cell w.block scan e ((f.lt v.sh).trans lt)) (fixed_cell w.block scan f lt)
    · rw [Nat.add_zero,w.block.old _ (v.sh.minimum.trans_lt (piv.trans_lt lt))] at min
      exact low.trans_eq min.symm
    rw [Exact.forward_pivot w.block l r,piv,w.block.old _ lt]

theorem Split.rank (w : Split X a p j k) (s : OK X C) (r : Path (X++[C]) k.X) :
    R (out k)<R (X++[C]) := by
  have lower : R (out k)<R k.X := by
    rw [out,←expand_op w.block.pos]
    exact step_lt (sound030.ofPath w.block.std) ⟨List.ne_nil_of_length_pos w.block.ne,_,rfl⟩
  rcases pathCases r with eq|e
  · rw [eq];exact lower
  exact lower.trans (des_lt s.sound e)

theorem seed_cluster (d : ℕ) : Cluster (F d) 2 3 4 d := by
  have e : F d=base++fan 2 3 4 d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [F_succ,ih,fan,←List.append_assoc,show 4+d+1=5+d by omega];rfl
  rw [e];exact append_fan _ _ _ _ _ rfl

theorem seed (d j : ℕ) (l : j≤d) :
    ∃ k, Path (F (d+1)) (out k) ∧ R (out k)<R (F (d+1)) ∧
      Split (F d) 2 3 j k ∧ width k 2=2 ∧ width k 3=0 ∧
      Cluster (out k) (k.φ 2) (k.φ 3) (k.φ 4) d := by
  have s : OK (F d) (leaf d) := by unfold OK;rw [←F_succ];exact F_path _
  have q : Qedge (F d) 1 2 := (show Qedge four 1 2 from ⟨by decide,by decide,rfl⟩).lift (leaf_prior _)
  have e : Qedge (F d) 2 3 := (show Qedge four 2 3 from ⟨by decide,by decide,rfl⟩).lift (leaf_prior _)
  obtain ⟨k,r,w⟩ := (Relay.base (seed_cluster d)).split s (.refl) e l
  rw [F_succ]
  exact ⟨k,r.trans w.block.reaches,w.rank s r,w,(w.exact_width q e).1,
    (w.exact_width q e).2.1,w.resume_base (seed_cluster _) (by decide)⟩


/-- The extra pair is accompanied by a new, possibly indirect, control
of level j. For j = 0 the parent path alone suffices. -/
structure Growth (k : Block) (j b x a p : ℕ) : Prop where
  road : Road (out k) (k.φ (k.row x).father) [a,p] (k.φ x)
  relay : ∀ i, j=i+1 → Relay (out k) i b a p (k.φ x)

theorem Split.growth (w : Split X a p j k) (q : Qedge X x a) (e : Qedge X a p) :
    Growth k j 0 a a p := by
  have m := q.lift (w.kept.trans (List.dropLast_prefix _))
  refine ⟨?_,fun i r => .base (w.budget i r)⟩
  rw [show (k.row a).father=x from m.father,w.block.old _ (q.lt.trans_eq w.left.symm)]
  exact ((Road.last (q.lift w.prior)).more (e.lift w.prior)).more w.added

theorem Growth.width_eq (g : Growth k j b x a p) : width k x=2 := by
  rw [width,inner,g.road.inside_eq le_rfl];rfl

/-- A copied row with a growing pivot transmits the level and the two
new slots. The only separation check concerns the minimum source point. -/
theorem Growth.step (g : Growth k j b (k.row h).pivot a p) (w : AtBlock k)
    (scan : k.InScan h (k.row h)) (sep : b≤k.φ (k.row h).minPt) :
    Growth k j (k.φ (k.row h).pivot+1) h (k.φ (k.row h).father+1) (k.φ (k.row h).father+2) := by
  have t := Exact.inherit w scan
  rw [g.width_eq] at t
  refine ⟨t.road,?_⟩
  intro i eq
  have c := scan.shape.stop
  have u := (Exact.original w scan.lo scan.hi).cell c
  have f := Exact.fill w scan c
  rw [←u.father,inner,g.road.inside_eq le_rfl] at f
  have m := Exact.image w scan c (j:=1) (by rw [f];simp)
  have n := Exact.image w scan c (j:=2) (by rw [f];simp)
  rw [f] at m n
  have l := (w.family_growth scan (Nat.zero_le _)).2.2.1
  exact .link (g.relay i eq) (w.pos_φ scan.lo) (sep.trans_eq l.symm)
    (Exact.forward_pivot w scan.lo scan.hi) m n

/-! A vertical payment can follow a non-adjacent arrow. The relation T
records each pair of consecutive source slots and the image of the first.
It need not enumerate all cells of a physical row. -/

abbrev Links := ℕ → ℕ → ℕ → Prop

def compose (T : Links) (r : Line) : Links := fun x y z =>
  ∃ v w, T x y v ∧ Cell r v w z

inductive Chain (X : Diagram) (a p : ℕ) : ℕ → Links → Prop where
  | one {h : ℕ} : 0<h → (line X h).minPt=a → (line X h).pivot=p →
      Chain X a p h (Cell (line X h))
  | next {v h : ℕ} {T : Links} : Chain X a p v T → 0<h → (line X h).pivot=v →
      (line X v).pivot<(line X h).minPt → Chain X a p h (compose T (line X h))

variable {T : Links}

theorem Chain.positive (c : Chain X a p h T) : 0<h := by cases c <;> assumption

theorem Chain.rewind (c : Chain X a p h T) (s : OK X C) (q : C.pivot=h)
    (l : (line X h).pivot<C.minPt) :
    ∃ r, Seek X C r ∧ r.minPt=a ∧ r.pivot=p ∧
      ∀ x y z, T x y z → Cell r x y (Shift.move X C z) := by
  induction c generalizing C with
  | @one h pos left piv =>
    obtain ⟨r,w⟩ := s.rewind (by omega)
    have sh : Shape (line X h) h := by have t := w.src.sh;rw [q] at t;exact t
    refine ⟨r,.one w,?_,?_,?_⟩
    · rw [w.min,q,move_low X (sh.minimum.trans_lt l),left]
    · rw [w.pivot,q,move_low X l,piv]
    intro x y z e
    have v := w.cell (by rw [q];exact e : Cell (line X C.pivot) x y z)
    have t := (e.le sh).trans_lt l
    rw [move_low X t,move_low X ((e.lt sh).trans t)] at v
    exact v
  | @next u h T _ pos piv low ih =>
    obtain ⟨r,w⟩ := s.rewind (by omega)
    have sh : Shape (line X h) h := by have t := w.src.sh;rw [q] at t;exact t
    have m : r.minPt=(line X h).minPt := by rw [w.min,q,move_low X (sh.minimum.trans_lt l)]
    have b : r.pivot=u := by rw [w.pivot,q,move_low X l,piv]
    obtain ⟨D,d,i,j,f⟩ := ih w.out b (low.trans_eq m.symm)
    refine ⟨D,.step w d,i,j,?_⟩
    rintro x y z ⟨v,t,e,g⟩
    have n := w.cell (by rw [q];exact g : Cell (line X C.pivot) v t z)
    have l' := (g.le sh).trans_lt l
    rw [move_low X l',move_low X ((g.lt sh).trans l')] at n
    have o := f x y v e
    rwa [w.out.active_point n] at o

theorem Chain.control (c : Chain X a p h T) (s : OK X C) (v : Under X h C.father) :
    ∃ r, Seek X C r ∧ r.minPt=a ∧ r.pivot=p ∧ ∀ x y z, T x y z → Cell r x y z := by
  have base := Seek.ancestor s v
  have w := s.read base.reads
  have sh : Shape (line X h) h := (w.origin c.positive).sh
  obtain ⟨r,q,i,j,f⟩ := c.rewind w rfl sh.pivotLt
  refine ⟨r,base.trans q,i,j,?_⟩
  intro x y z e
  have t := f x y z e
  have l : z<h := by
    cases c with
    | one => exact e.old sh
    | next => obtain ⟨_,_,_,m⟩ := e;exact m.old sh
  rwa [move_pair _ _ _ l] at t

theorem Chain.pay (c : Chain X a p h T) (s : OK X C) (v : Under X h C.father) (pos : 0<p) :
    ∃ k : Block, AtBlock k ∧ Path (X++[C]) (out k) ∧ R (out k)<R (X++[C]) ∧
      k.X.dropLast=X ∧ k.A=a ∧ k.P=p ∧ k.φ p=X.length+1 ∧
      ∀ x y z, T x y z → k.φ x=z := by
  obtain ⟨r,q,i,j,f⟩ := c.control s v
  have ok := s.read q.reads
  let k : Block := ⟨X++[r],0⟩
  have top : k.C=r := lastLine _ _
  have piv : k.P=p := (congrArg Line.pivot top).trans j
  have w : AtBlock k := AtBlock.first ok (show 0<k.P by omega)
  have pre : k.X.dropLast=X := List.dropLast_concat
  refine ⟨k,w,q.reads.trans w.reaches,?_,pre,(congrArg Line.minPt top).trans i,piv,?_,?_⟩
  · have below : R (out k)<R k.X := by
      rw [out,←expand_op w.pos]
      exact step_lt ok.sound ⟨List.ne_nil_of_length_pos w.ne,_,rfl⟩
    rcases pathCases q.reads with l|l
    · rw [l];exact below
    exact below.trans (des_lt s.sound l)
  · rw [←piv,w.main_φ,show k.Q=X from (expand_zero k.X).trans pre]
  intro x y z e
  have m := f x y z e
  have l := m.below ok.form
  have b := ok.active_point m
  obtain ⟨n,t,u,_,_⟩ := m
  have h₀ := ok.form.within
  have lo : k.A≤x := by rw [Block.A,top,←u];exact ok.form.mono (Nat.zero_le _) (by omega)
  rw [w.middle lo (by rw [Block.P,top];exact l) (by rw [top,←u];exact r.idxMem (by omega))]
  change (active (X++[r])).ap (X++[r]).length x=_
  rw [lastLine,List.length_append,List.length_singleton];exact b


/-- In a vertical cut several consecutive extra pairs can be inserted
at once. Each interior pair acquires its own control, even when the
pairs have different capacities. The relevant row is a native member
of the preceding family. -/
theorem transmit_inner (w : AtBlock k) (scan : k.InScan h (k.row h))
    (fit : i+2≤(k.pad h).length) (sep : b≤k.φ (k.row h).minPt)
    (g : Relay (out k) d b (k.side h i) (k.side h (i+1)) (k.side h (i+2))) :
    Relay (out k) d (k.side h (i+2)+1) (k.φ h+i) (k.φ h+(i+1)) (k.φ h+(i+2)) := by
  obtain ⟨piv,_,left,_,_,fresh⟩ := w.family_growth scan fit
  have s := w.pos_φ scan.lo
  exact .link g (by omega) (sep.trans_eq left.symm) piv (fresh i (by omega))
    (fresh (i+1) (by omega))

/-- At the very end of the gap the old successor supplies the final
cell. Here `t` is the old father of the copied successor. -/
theorem transmit_end (w : AtBlock k) (scan : k.InScan h (k.row h))
    (sep : b≤k.φ (k.row h).minPt)
    (cell : Cell (k.row h) x (k.row h).pivot t)
    (fit : (k.fill h t).length=i+1)
    (g : Relay (out k) d b (pathAt (k.φ x) (k.fill h t) (k.φ (k.row h).pivot) i)
      (pathAt (k.φ x) (k.fill h t) (k.φ (k.row h).pivot) (i+1)) (k.φ (k.row h).pivot)) :
    Relay (out k) d (k.φ (k.row h).pivot+1) (k.φ t+i) (k.φ t+(i+1)) (k.φ h) := by
  have l := (w.family_growth scan (Nat.zero_le _)).2.2.1
  have m := Exact.image w scan cell (j:=i) (by omega)
  have n := Exact.image w scan cell (j:=i+1) fit.ge
  have e : pathAt (k.φ x) (k.fill h t) (k.φ (k.row h).pivot) (i+1+1)=k.φ (k.row h).pivot := by
    rw [←fit,pathEnd]
  rw [e] at n
  exact .link g (w.pos_φ scan.lo) (sep.trans_eq l.symm)
    (Exact.forward_pivot w scan.lo scan.hi) m n

/-- A single chain simultaneously carrying arbitrarily many independently
selectable positions. `a i` and `p i` are physical addresses. -/
structure Bands (X : Diagram) (d n : ℕ) (a p : ℕ → ℕ) : Prop where
  first : Qedge X 1 (a 0)
  pair : ∀ i, i≤n → Qedge X (a i) (p i)
  group : ∀ i, i≤n → Cluster X (a i) (p i) (a (i+1)) d

namespace Init

def head (d : ℕ) : ℕ → ℕ
  | 0 => 2
  | i+1 => site (F (d+1)) i 4

def mid (d i : ℕ) := site (F (d+1)) i 3

def layer (d n : ℕ) := expand (F (d+1)) n

def tile (d n : ℕ) : Block := ⟨F (d+1),n⟩

variable (d n : ℕ)

theorem active_F : (tile d n).C=leaf d := by
  change active (F (d+1))=_;rw [F_succ,lastLine]

theorem pivot_F : (tile d n).P=3 := by rw [Block.P,active_F];rfl

theorem block : AtBlock (tile d n) :=
  AtBlock.all (F_path _) (show 0<(tile d n).P by rw [pivot_F];decide) _

theorem front : (tile d n).φ 2=head d (n+1) := by
  let k := tile d n
  have w : AtBlock k := block d n
  have e : k.C=leaf d := active_F _ _
  have m := w.middle (i:=2) (by rw [Block.A,e];exact le_rfl)
    (by rw [Block.P,e];exact Nat.lt_succ_self _) (by rw [e];simp [leaf])
  have t : shiftPt k.X 2=4 := by
    change k.C.ap k.X.length 2=_
    rw [e];rfl
  rw [t] at m
  exact m

theorem first_pair : Qedge (layer d (n+1)) (head d (n+1)) (mid d (n+1)) := by
  let k := tile d n
  have w : AtBlock k := block d n
  have e := (show Qedge four 2 3 from ⟨by decide,by decide,rfl⟩).lift (leaf_prior (d+1))
  have p : k.P=3 := pivot_F d n
  have h := w.root_edge
  rw [p,show (k.row 3).father=2 from e.father,show k.φ 2=head d (n+1) from front d n] at h
  have l : 3<k.X.length := p ▸ w.src_room
  have b := w.in_φ p.le l
  have u := (w.out_rows _ (w.pos_φ p.le) b).left
  rw [h] at u
  exact ⟨u,b,h⟩

theorem copied : Cluster (layer d (n+1)) (head d (n+1)) (mid d (n+1)) (head d (n+2)) d := by
  let k := tile d n
  have w : AtBlock k := block d n
  have l : k.P≤4 := (pivot_F d n).trans_le (by decide)
  have q : 4+d<k.X.length := by change _<(F (d+1)).length;rw [F_len];omega
  have m : Cluster k.X 2 3 4 d := by
    change Cluster (F (d+1)) 2 3 4 d
    rw [F_succ];exact (seed_cluster d).lift (List.prefix_append _ _)
  have e := copy_fan w l q m.main m.leaves
  have sub := w.front_out (show k.P≤4+d+1 by omega) q
  change k.done (4+d) <+: _ at sub
  rw [e] at sub
  have r := (append_fan _ _ _ _ _ (w.frontLength l)).lift sub
  rw [show k.φ 2=head d (n+1) from front d n] at r
  exact r

theorem bands : Bands (layer d n) d n (head d) (mid d) := by
  induction n with
  | zero =>
    rw [layer,expand_zero,F_succ,List.dropLast_concat]
    exact ⟨(show Qedge four 1 2 from ⟨by decide,by decide,rfl⟩).lift (leaf_prior _),
      fun i l => by rw [Nat.eq_zero_of_le_zero l];exact
        (show Qedge four 2 3 from ⟨by decide,by decide,rfl⟩).lift (leaf_prior _),
      fun i l => by rw [Nat.eq_zero_of_le_zero l];exact seed_cluster d⟩
  | succ n ih =>
    have m : layer d n <+: layer d (n+1) := Exact.prior (block d n)
    refine ⟨ih.first.lift m,?_,?_⟩
    · intro i l
      rcases Nat.eq_or_lt_of_le l with rfl|u
      · exact first_pair _ _
      exact (ih.pair i (Nat.le_of_lt_succ u)).lift m
    intro i l
    rcases Nat.eq_or_lt_of_le l with rfl|u
    · exact copied _ _
    exact (ih.group i (Nat.le_of_lt_succ u)).lift m

theorem ready : ∃ C, Path (F (d+1)) (layer d n++[C]) ∧ C.father=head d (n+1) ∧
    R (layer d n++[C])<R (F (d+1)) := by
  let k := tile d n
  have w : AtBlock k := block d n
  have m : layer d n <+: layer d (n+1) := Exact.prior w
  have e := first_pair d n
  have pos := e.lt
  have h : mid d (n+1)=(layer d n).length+1 := by
    have b := w.main_φ
    rw [show k.P=3 from pivot_F d n] at b
    exact b
  obtain ⟨L,t⟩ := m
  cases L with
  | nil => have u := e.bound;rw [←t,List.append_nil] at u;omega
  | cons C L =>
    have pre : layer d n++[C] <+: layer d (n+1) := ⟨L,by rw [List.append_assoc];exact t⟩
    have u := e.initial pre (by rw [List.length_append,List.length_singleton,h])
    have l := u.father
    rw [last_new _ _ h.symm] at l
    have y : R (out k)<R k.X := by
      rw [out,←expand_op w.pos]
      exact step_lt (sound030.ofPath w.std) ⟨List.ne_nil_of_length_pos w.ne,_,rfl⟩
    refine ⟨C,w.reaches.trans (Path.ofPrefix pre),l,?_⟩
    rcases pathCases (Path.ofPrefix pre) with eq|u
    · rw [←eq];exact y
    exact (des_lt (sound030.ofPath w.out_std) u).trans y

theorem link (i : ℕ) (l : i≤n) : Qedge (layer d n) (mid d i) (head d (i+1)) := by
  have t := (bands d n).group i l
  have r := (block d n).std
  have s : Path IBLP.D (layer d n) := r.trans ((block d n).reaches.trans
    (Path.ofPrefix (Exact.prior (block d n))))
  have q := (Nat.le_add_right _ _).trans t.endAt
  have f := ((sound030.ofPath s).rows _ t.pos q).left
  rw [t.main] at f
  exact ⟨f,q,by rw [t.main];rfl⟩

theorem along (i : ℕ) (l : i≤n) : Under (layer d n) (head d (i+1)) (head d (n+1)) := by
  suffices ∀ t, i≤t → t≤n → Under (layer d n) (head d (i+1)) (head d (t+1)) from
    this n l le_rfl
  intro t b q
  induction t with
  | zero => rw [Nat.eq_zero_of_le_zero b];exact .refl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le b with rfl|f
    · exact .refl
    exact ((ih (by omega) (by omega)).step ((bands d n).pair _ q)).step (link d n _ q)

/-- From a *single* physical state below F(d+1) one may choose either
index independently. The level j selects the new capacity while i
selects the band. Both upper bounds are inclusive. -/
theorem all_bands : ∃ C, Path (F (d+1)) (layer d n++[C]) ∧
    R (layer d n++[C])<R (F (d+1)) ∧
    ∀ i j, i≤n → j≤d → ∃ k,
      Path (layer d n++[C]) (out k) ∧ R (out k)<R (layer d n++[C]) ∧
      Split (layer d n) (head d i) (mid d i) j k ∧
      Growth k j 0 (head d i) (head d i) (mid d i) ∧
      Cluster (out k) (k.φ (head d i)) (k.φ (mid d i)) (k.φ (head d (i+1))) d := by
  obtain ⟨C,r,f,below⟩ := ready d n
  refine ⟨C,r,below,?_⟩
  intro i j u l
  have B := bands d n
  have e := B.pair i u
  have g := B.group i u
  have s : OK (layer d n) C := (F_path _).trans r
  obtain ⟨k,q,w⟩ := (Relay.base g).split s (by rw [f];exact along d n i u) e l
  have prev : ∃ x, Qedge (layer d n) x (head d i) := by
    cases i with
    | zero => exact ⟨_,B.first⟩
    | succ i => exact ⟨_,link d n i (by omega)⟩
  obtain ⟨x,z⟩ := prev
  exact ⟨k,q.trans w.block.reaches,w.rank s q,w,w.growth z e,w.resume_base g (link d n i u).lt.le⟩
end Init

#print axioms copy_fan
#print axioms Relay.expose
#print axioms Relay.split
#print axioms Split.exact_width
#print axioms Split.resume
#print axioms Split.rank
#print axioms seed
#print axioms Growth.step
#print axioms Chain.control
#print axioms Chain.pay
#print axioms transmit_inner
#print axioms transmit_end
#print axioms Init.all_bands
end WeakRelay
