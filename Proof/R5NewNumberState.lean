import R5NewNumberTags

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewNumber
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5NewClock.Proof R5NewClock.Proof.Pool R5TranslateVerified
open R5TranslateEnd (mark)
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {L : Obj D → Obj D → Prop}
    {g : Obj D} {p q x y k : M.N}

variable (R)

theorem grow (i : M.N) : i < R.S i := by rw [R.s]; exact R.M.lt_next _

theorem above {d b : M.N} (a : Address R d b) : ∀ i, i < b → R.S d < first R d i := by
  have fn : Geo.Fn R.M (first R d) := R5TranslateRows.fn_arith R
    (fun e i => dst R false e i) (destP false).code
    (fun _ _ => (R.total _ (destP false).ns _).choose_spec) _
  have k := (R.M.idFn.lt (R.M.K b)).imp ((R.M.K (R.S d)).lt fn)
  apply R.M.ind k
  · intro _; rw [← R.z,a.1]; exact grow R _
  intro i ih h
  rw [← R.s] at h ⊢
  have u := (grow R i).trans h
  rw [(a.2 _ u).1]
  exact (((ih u).trans (grow R _)).trans (grow R _)).trans (grow R _)

structure Call (b l e p : M.N) : Prop where
  tree : Syntax R R.zero p
  bound : p < b
  span : Fits R l e p
  forest : Forest R l b

def Room (b e p : M.N) := ∀ s i, i < b → R.S (dep R p) < dst R s e i

abbrev Env (M : Model) (D : Basis M) := Bool → M.N → Obj D

def push (ρ : Env M D) (s : Bool) (x : M.N) (v : Obj D) : Env M D := by
  classical
  exact fun t i => if t=s ∧ i=x then v else ρ t i

def fresh (R : RawModel M.pred) (q : M.N) := R.S (R.S (dep R q))

structure State (B F : Bool → Obj D) (b l e p : M.N) (ρ : Env M D) (v : Obj D) : Prop extends Call R b l e p where
  room : Room R b e p
  track : ∀ s i, i < b → mem (ρ s i) (B false) ∧ look F false v (natObj D (dst R s e i)) (ρ s i)
  mv : mem v (domain F)

variable {R} {b l e u : M.N} {ρ : Env M D} {v : Obj D}

theorem Call.node (a : Call R b l e p) : Node R b l e p :=
  a.forest _ a.bound a.tree.1 _ a.span.1 a.span.2

theorem Call.child (a : Call R b l e p) (h : Child R p q) (s : Fits R l u q) : Call R b l u q :=
  ⟨a.tree.child R h,h.1.trans a.bound,s,a.forest⟩

theorem State.down (a : State R B F b l e p ρ v) (h : Child R p q)
    (s : Fits R l e q) (d : dep R q ≤ dep R p) : State R B F b l e q ρ v := by
  refine ⟨a.toCall.child h s,fun t i m => lt_of_le_of_lt ?_ (a.room t i m),a.track,a.mv⟩
  rw [R.s,R.M.next,R.M.lt_next_iff]; exact d

theorem State.bind (a : State R B F b l e p ρ v) {s : Bool} (h : Child R p q)
    (d : Quant R s b l e p x q) {w z : Obj D} (m : mem w (domain F))
    (ap : updates (change B F) false (fresh R q) v w) (mz : mem z (B false))
    (lk : look F false w (natObj D (fresh R q)) z) :
    State R B F b l (ext R s e x (fresh R q)) q (push ρ s x z) w := by
  have stay (t i) (hi : i < b) (ne : ¬(t = s ∧ i = x)) :
      dst R t (ext R s e x (fresh R q)) i = dst R t e i := by
    by_cases ht : t = s
    · subst t; exact ((d.2.1 i hi).2.1 (fun a => ne ⟨rfl,a⟩)).2
    obtain rfl : t = !s := by cases t <;> cases s <;> simp_all
    exact (d.2.1 i hi).2.2.2
  have diff (t i) (hi : i < b) : fresh R q < dst R t e i := by
    have j := a.room t i hi
    rw [d.1] at j; exact j
  have hit (hi : x < b) : dst R s (ext R s e x (fresh R q)) x = fresh R q :=
    ((d.2.1 x hi).1 rfl).2
  refine ⟨a.toCall.child h d.2.2.1,?_,?_,m⟩
  · intro t i hi
    by_cases c : t=s ∧ i=x
    · obtain ⟨rfl,rfl⟩ := c
      rw [hit hi]; exact grow R _
    rw [stay t i hi c]; exact (grow R _).trans (diff t i hi)
  intro t i hi
  by_cases c : t=s ∧ i=x
  · obtain ⟨rfl,rfl⟩ := c
    rw [hit hi]; simp only [push,and_self,↓reduceIte]
    exact ⟨mz,lk⟩
  rw [stay t i hi c]
  simp only [push,if_neg c]
  obtain ⟨r,k⟩ := a.track t i hi
  exact ⟨r,(ap false _ (nat_mem D _) (fun a => (diff t i hi).ne (nat_inj D a.2)) _ r).mp k⟩

omit [Zero M.N] in
theorem max_bounds (a : MaxEq x y u) : x ≤ u ∧ y ≤ u := by
  rcases a with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact ⟨le_rfl,le_of_not_gt h⟩
  exact ⟨h.le,le_rfl⟩

theorem children {p x : M.N} (s : Syntax R x p) :
    (R.left p = num R 3 → Child R p (R.right p)) ∧
    (R.left p = num R 4 → Child R p (R.left (R.right p)) ∧ Child R p (R.right (R.right p))) ∧
    (R.left p = num R 5 ∨ R.left p = num R 6 → Child R p (R.right (R.right p))) := by
  have e (j k : ℕ) : num R j = num R k ↔ j = k := (numeral_inj R).eq_iff
  rcases s.root R with ⟨t,_⟩|⟨t,_⟩|⟨t,_⟩|⟨t,c,_⟩|⟨t,c,b,_⟩|⟨t,c,_⟩|⟨t,c,_⟩ <;>
    simp [t,e] <;> first | assumption | exact ⟨c,b⟩

theorem quant_data {s : Bool} {b l e : M.N}
    (z : Call R b l e (ex R (tag s) x p)) :
    Child R (ex R (tag s) x p) p ∧ Quant R s b l e (ex R (tag s) x p) x p := by
  constructor
  · have j := (children z.tree).2.2 (by cases s; exact .inl (R.left_pair _ _); exact .inr (R.left_pair _ _))
    simpa only [ex,R.right_pair] using j
  have h := z.node
  cases s <;> simp [Node,tag,ex,R.left_pair,R.right_pair,(numeral_inj R).eq_iff] at h
  · exact h.2.2
  exact h.2.2

end R5NewNumber
