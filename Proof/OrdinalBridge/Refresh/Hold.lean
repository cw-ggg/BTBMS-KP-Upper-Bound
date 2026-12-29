import OrdinalBridge.Refresh.Refresh

/-! Strengthen the original LinkFair board proofs to keep the restart prefix
below the first work row, including during refills. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Refresh
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock YNext
variable {V X Y Z : Diagram} {C : Line} {a b c d h i j n p q t u v z : ℕ}
  {L M N : List ℕ} {k : Block}

def Held (V X : Diagram) (L : List ℕ) (n : ℕ) :=
  ∃ b z t, V <+: X ∧ V.length ≤ b ∧ z≤b ∧ b≤X.length ∧ Strip X b 2 L z ∧ Stock X b z n t

theorem Held.board (g : Held V X L n) : Board X L n := by
  obtain ⟨b,z,t,_,_,a,r,w,s⟩ := g
  exact ⟨b,z,t,a,r,w,s⟩

theorem Held.kept (g : Held V X L n) : V <+: X := by
  obtain ⟨_,_,_,q,_⟩ := g
  exact q

theorem Held.openRow (g : Held V X L (n+1)) (s : Path D X) :
    ∃ Y C b z t, Y++[C] <+: X ∧ V <+: Y ∧ V.length ≤ b ∧ z≤b ∧ b≤Y.length ∧ Strip Y b 2 L z ∧
      Stock Y b z n t ∧ Under Y z C.father := by
  obtain ⟨b,z,u,prior,base,lo,_,w,r⟩ := g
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
      have vp : V <+: Y := by
        rcases List.prefix_or_prefix_of_prefix prior sub with h|h
        · exact h
        have := h.length_le
        rw [h.eq_of_length (by omega)]
      refine ⟨Y,C,b,z,t,pre,vp,base,lo,by omega,w.change ?_ le_rfl (by omega),e.trim sub (by omega),
        (m.pop edge (by omega)).trim sub (by have := edge.lt;omega)⟩
      intro i h q
      exact (lineInitial sub (by omega) h).symm

/-- A single edit leaves the prefix intact and carries every subsequent leaf,
including zero jumps and all unused work rows, to its physical image. -/
theorem Held.insert (g : Held V X (L++(d+1)::M) (n+1)) (s : Path D X) (l : j≤d) :
    ∃ Y, Path X Y ∧ R Y<R X ∧ Held V Y (L++j::(d+1)::M) n := by
  obtain ⟨Y,C,b,z,t,sub,vp,base,lo,hi,r,stock,reach⟩ := g.openRow s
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
  refine ⟨out k,(Path.ofPrefix sub).trans (path.trans v.reaches),?_,k.φ b,k.φ z,k.φ t,vp.trans f.prior,base.trans after,le,
    room,first.append (.cons new (.cons old tail)),stock.copy v f.kept bound⟩
  have below := f.rank valid path
  rcases pathCases (Path.ofPrefix sub) with e|p'
  · rw [e];exact below
  exact below.trans (des_lt (sound030.ofPath s) p')

theorem refillHeld (vp : V <+: X) (s : OK X C) (strip : Strip X X.length 2 L a) (e : Qedge X a p)
    (r : Cluster X a p h d) (v : Under X h C.father) (n : ℕ) :
    ∃ Y, Path (X++[C]) Y ∧ R Y<R (X++[C]) ∧ Held V Y L (n+1) := by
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
    vp.trans sub,vp.length_le,
    e.lt.le.trans e.bound,sub.length_le,strip.change (fun _ h u => lineInitial sub u h)
      le_rfl sub.length_le,stock n⟩
  rcases pathCases (show Path (X++[C]) W from z) with f|g
  · rw [f];exact lower
  exact lower.trans (des_lt s.sound g)

structure Ready (V X : Diagram) (L : List ℕ) : Prop where
  valid : Path D X
  fund : ∀ n, ∃ Y, Path X Y ∧ R Y<R X ∧ Held V Y L (n+1)

theorem Ready.source (s : Ready V X L) : Source X L := by
  refine ⟨s.valid,fun n => ?_⟩
  obtain ⟨Y,q,t,w⟩ := s.fund n
  exact ⟨Y,q,t,w.board⟩

theorem playHeld (e : Edits L M n) (s : Path D X) (g : Held V X L (n+i)) :
    ∃ Y, Runs X Y n ∧ Held V Y M i := by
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

theorem Held.reserve (g : Held V X (M++(d+1)::N) (n+1)) (s : Path D X) :
    Held V X M (n+1) ∧ Ready V X M := by
  constructor
  · obtain ⟨b,z,t,vp,base,lo,hi,w,stock⟩ := g
    obtain ⟨a,p,h,left,e,right⟩ := w.atLeaf
    have old := ((Under.one e.left).step e.right).trans right.along
    refine ⟨b,a,t,vp,base,old.le.trans lo,hi,left,?_⟩
    suffices ∀ m u, Stock X b z m u → Stock X b a m u from this _ _ stock
    intro m u st
    induction st with
    | nil => exact .nil
    | snoc _ h q r ih => exact .snoc ih h q (old.trans r)
  obtain ⟨Y,C,b,z,t,sub,vp,_,_,hi,r,_,reach⟩ := g.openRow s
  obtain ⟨a,p,h,left,w,right⟩ := r.atLeaf
  have valid : OK Y C := s.trans (Path.ofPrefix sub)
  have f := left.change (Y:=Y) (fun _ _ _ => rfl) hi le_rfl
  refine ⟨s,?_⟩
  intro i
  obtain ⟨Z,u,v,q⟩ := refillHeld vp valid f w.left (w.level d rfl) (right.along.trans reach) i
  refine ⟨Z,(Path.ofPrefix sub).trans u,?_,q⟩
  rcases pathCases (Path.ofPrefix sub) with eq|dsc
  · rw [eq];exact v
  exact v.trans (des_lt (sound030.ofPath s) dsc)

theorem Ready.play (s : Ready V X L) (e : Edits L M n) (i : ℕ) :
    ∃ Y, Runs X Y (1+n) ∧ R Y<R X ∧ Held V Y M (i+1) := by
  obtain ⟨Y,p,q,g⟩ := s.fund (n+i)
  rw [Nat.add_assoc] at g
  obtain ⟨Z,r,h⟩ := playHeld e (s.valid.trans p) g
  exact ⟨Z,.join (.one p q) r,r.le.trans_lt q,h⟩

#print axioms Held.insert
#print axioms refillHeld
#print axioms Held.reserve
#print axioms Ready.play
end WeakRelay.LinkFair.Refresh
