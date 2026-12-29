import R5KLowerRestartTape

/- Outer construction adapted from ../collapse to literal dynamic keys. -/
/-! Lower the selected outer head via an actual nonempty address. -/
set_option autoImplicit false
namespace R5KLowerRestart
open BTBMS QB QB.History QB.History.Phys Price
variable {c j i n : ℕ} {T U : Tape} {A B : Line} {q p : Price} {E F : Forest}

theorem pos_trans (h : NonemptyReach E F) {G : Forest} (k : Reach F G) : NonemptyReach E G := by
  obtain ⟨u,ne,a⟩ := h
  obtain ⟨v,b⟩ := k
  exact ⟨u ++ v,by simp [ne],by rw [follow_append,a]; exact b⟩

theorem trim (le : i ≤ j) (s : IsStd (forest T j)) : Reach (forest T j) (forest T i) := by
  apply reach_atom s
  apply R4Prefix.AtomPrefix.columns
  rw [R4Validity.columns,R4Validity.columns,forest,forest,Tree.cols,Tree.cols]
  have e : tapeCols T i <+: tapeCols T j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [tape_add]; exact List.prefix_append ..
  exact e.map _

/-- Exactly the local use of 甲 (4). The later ordinary cut supplies strict
progress, so only reachability is required here. -/
class Lower : Prop where
  spare : ∀ {T : Tape} {j c : ℕ} {A B : Line} {p q : Price}, Good T (j+1) →
    T j = A ++ (c,p)::B → q < p → FitsAt j q → (∀ v ∈ A, v.2 ≤ q) →
    let D := tapeCols T j
    let E : Forest := .node (D ++ [printLine j (A ++ [(c,p)])])
    IsStd E → Reach E (.node (D ++ [control (printLine j (A ++ [(c,q)])) c]))

theorem lower_line [Lower] (s : IsStd (forest T (j+1))) (g : Good T (j+1))
    (l : T j = A ++ (c,p) :: B) (h : q < p) (b : FitsAt j q) (w : ∀ v ∈ A, v.2 ≤ q) :
    Reach (forest T (j+1))
      (.node (tapeCols T j ++ [control (printLine j (A ++ [(c,q)])) c])) := by
  have r : Reach (forest T (j+1))
      (.node (tapeCols T j ++ [printLine j (A ++ [(c,p)])])) := by
    apply reach_atom s
    rw [forest_succ,l,R4Validity.enc_snoc,R4Validity.enc_snoc]
    apply R4Prefix.AtomPrefix.heads
    · simp [R4Validity.col_nil,printLine]
    · rw [R4Validity.entries,R4Validity.entries]
      exact ⟨(printLine j B).map R4Validity.cell,by simp [printLine,List.append_assoc]⟩
  exact r.trans (Lower.spare g l h b w (r.std s))

end R5KLowerRestart
/-! Pay for a whole lower interval of requirements at once. -/
set_option autoImplicit false
namespace R5KLowerRestart
open BTBMS QB QB.History QB.History.Phys Price
variable {a b c j i n : ℕ} {T U : Tape} {A B L : Line} {q p δ β : Price}

theorem budget (A : Line) (fit : ∀ e ∈ A, FitsAt j e.2) (cap : ∀ e ∈ A, e.2 < β)
    (f : FitsAt j q) (l : q < β) :
    ∃ δ, FitsAt j δ ∧ δ < β ∧ q ≤ δ ∧ ∀ e ∈ A, e.2 ≤ δ := by
  induction A generalizing q with
  | nil => exact ⟨q,f,l,le_rfl,by simp⟩
  | cons e A ih =>
    simp only [List.forall_mem_cons] at fit cap
    have m : FitsAt j (max e.2 q) := by rcases max_choice e.2 q with h|h <;> rw [h]; exact fit.1; exact f
    obtain ⟨δ,b,k,x,y⟩ := ih fit.2 cap.2 m (max_lt cap.1 l)
    exact ⟨δ,b,k,(le_max_right ..).trans x,List.forall_mem_cons.mpr ⟨(le_max_left ..).trans x,y⟩⟩

def join (T : Tape) (A : Line) (c : ℕ) (δ : Price) :=
  (A ++ [(c,δ)]) ++ unused (T c) (A ++ [(c,δ)])

theorem stitch (g : Good T (j+1)) (e : T j = A ++ (c,p) :: B)
    (f : FitsAt j δ) (cap : ∀ e ∈ A, e.2 ≤ δ) : Seam T j c δ (join T A c δ) := by
  have u := g j (Nat.lt_succ_self _)
  rw [e] at u
  have lt : c < j := (u.early _ (List.mem_append.mpr (.inr List.mem_cons_self))).1
  have t := g c (by omega)
  obtain ⟨k,l⟩ := unused_bounds t cap
  let V := unused (T c) (A ++ [(c,δ)])
  have aux : ∀ v ∈ V, Link T δ c v.1 := fun v hv => .one (List.mem_of_mem_drop hv)
    (t.early _ (List.mem_of_mem_drop hv)).1 (l v hv)
  refine ⟨lt,fun _ h => g _ (by omega),?_,by simp [join],fun v h m =>
    List.mem_append.mpr (.inr (k v h m))⟩
  unfold join
  rw [List.append_assoc,List.singleton_append]
  constructor
  · rcases u.first with z|⟨r,S,h⟩
    · exact .inl z
    cases A with
    | nil =>
      have he := (Prod.mk.inj (List.cons.inj h).1).1
      exact .inr ⟨δ,V,by rw [← he]; rfl⟩
    | cons a A => rw [List.cons_append,(List.cons.inj h).1]; exact .inr ⟨_,_,rfl⟩
  · intro v hv
    rcases List.mem_append.mp hv with h|h
    · exact u.early _ (List.mem_append.mpr (.inl h))
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨lt,f⟩
    obtain ⟨x,y⟩ := t.early _ (List.mem_of_mem_drop h)
    exact ⟨x.trans lt,y.mono lt.le⟩
  · obtain ⟨w,_,h⟩ := List.pairwise_append.mp u.chain
    refine List.pairwise_append.mpr ⟨w,List.pairwise_cons.mpr
      ⟨fun v hv => ⟨l _ hv,aux v hv⟩,t.chain.drop⟩,?_⟩
    intro a ha v hv
    have r := (h a ha (c,p) List.mem_cons_self).2
    rcases List.mem_cons.mp hv with rfl|b
    · exact ⟨cap a ha,r⟩
    exact ⟨(cap a ha).trans (l v b),r.trans ((aux v b).weaken (cap a ha))⟩

def Preserve (T U : Tape) (j : ℕ) (q : Price) :=
  ∀ {a r}, r ≤ q → Link T r j a → Link U r j a

theorem protect (g : Good T (j+1)) (e : T j = A ++ (c,p) :: B) (l : Left T U j)
    (eq : U j = join T A c δ) (hδ : δ ≤ p) : Preserve T U j δ := by
  intro a r le h
  obtain ⟨w,m,k,t⟩ := h.start
  have u := g _ (Nat.lt_succ_self j)
  have lt := (u.early _ m).1
  rw [e] at u m
  have first : Link U r j w.1 := by
    rcases List.mem_append.mp m with z|z
    · exact .one (by rw [eq,join]; simp [z]) lt k
    have lc : c < j := (u.early _ (List.mem_append.mpr (.inr List.mem_cons_self))).1
    have step := Link.one (T := U) (a := j) (b := c) (by rw [eq]; simp [join]) lc le
    rcases List.mem_cons.mp z with rfl|z
    · exact step
    have r' := (List.pairwise_cons.mp (List.pairwise_append.mp u.chain).2.1).1 w z
    have v := r'.2
    exact step.trans (l.link (v.weaken (le.trans hδ)) lc)
  exact t.elim (fun h => h ▸ first) fun h => first.trans (l.link h lt)

structure Cut (T U : Tape) (j c n : ℕ) (q : Price) : Prop where
  positive : 0 < n
  data : ∃ δ L, q ≤ δ ∧ Seam T j c δ L ∧ Copies T U j c n L
  saved : Preserve T U j q
  path : NonemptyReach (forest T (j+1)) (forest U (j+n*(j-c)))

theorem Cut.left (h : Cut T U j c n q) : Left T U j := by
  obtain ⟨_,_,_,_,r⟩ := h.data; exact r.1

theorem Cut.good (h : Cut T U j c n q) : Good U (j+n*(j-c)) := by
  obtain ⟨_,_,_,s,r⟩ := h.data; exact r.good s

theorem Cut.inherit (h : Cut T U j c n q) (z : Link T p c a) : Link U p j a := by
  obtain ⟨_,_,_,s,r⟩ := h.data; exact r.inherit s h.positive z

theorem Cut.image (h : Cut T U j c n q) : Image T U j c (j-c) := by
  obtain ⟨_,_,_,s,r⟩ := h.data; simpa using r.image s (show 1 ≤ n from h.positive)

theorem sweep [Lower] (std : IsStd (forest T (j+1))) (g : Good T (j+1)) (e : T j = A ++ (c,p) :: B)
    (paid : β ≤ p) (miss : ∀ v ∈ A, v.2 < β) (f : FitsAt j q) (l : q < β) (pos : 0 < n) :
    ∃ U, Cut T U j c n q ∧ ∃ δ, δ < β ∧ U j = join T A c δ := by
  have u := g _ (Nat.lt_succ_self j)
  rw [e] at u
  obtain ⟨δ,s,b,k,t⟩ := budget A (fun v hv =>
    (u.early v (List.mem_append.mpr (.inl hv))).2) miss f l
  have r := stitch g e s t
  have here : ∀ v ∈ A ++ [(c,δ)], FitsAt j v.2 := by
    intro v hv
    exact (r.row.early _ (List.mem_append.mpr (.inl hv))).2
  obtain ⟨U,copies,x⟩ := expand_copies r.lt r.good here n
  have path := (lower_line std g e (b.trans_le paid) s t).then_pos (.single x)
  have eq : U j = join T A c δ := by simpa only [join,Nat.zero_mul,Nat.add_zero,moved_zero] using (copies.2 0 pos).1
  exact ⟨U,⟨pos,⟨δ,_,k,r,copies⟩,fun m h => protect g e copies.1 eq (b.le.trans paid)
    (m.trans k) h,path⟩,δ,b,eq⟩

theorem Cut.before {W : Tape} (h : Cut U W j c n q) (left : Left T U j)
    (keep : Preserve T U j q) (path : Reach (forest T (j+1)) (forest U (j+1))) :
    Cut T W j c n q := by
  obtain ⟨d,L,l,s,r⟩ := h.data
  have back : Left U T j := fun i u => (left i u).symm
  refine ⟨h.positive,⟨d,L,l,⟨s.lt,back.good s.good,s.row.change back,s.sends,?_⟩,
    ⟨fun i u => (r.1 i u).trans (left i u),?_⟩⟩,fun m e => h.saved m (keep m e),
    path.then_pos h.path⟩
  · rw [← left _ s.lt]; exact s.keep
  · intro k hk
    exact ⟨(r.2 _ hk).1,fun i x y => by rw [← left _ y]; exact (r.2 _ hk).2 _ x y⟩

/-- Expose any paid target. The new seam preserves every old path at any
threshold at most `q`. Only this common ceiling must fit at `j`. -/
theorem expose [Lower] (std : IsStd (forest T (j+1))) (g : Good T (j+1)) (pay : Link T β j c)
    (f : FitsAt j q) (l : q < β) (pos : 0 < n) : ∃ U, Cut T U j c n q := by
  obtain ⟨v,hv,k,tail⟩ := pay.start
  obtain ⟨A,⟨y,p⟩,B,e,m,t⟩ := firstHit _ β ⟨_,hv,k⟩
  clear hv k tail v
  induction y using Nat.strong_induction_on generalizing T p A B with
  | h y ih =>
    rcases greedy (g j (Nat.lt_succ_self _)) e pay m t with eq|next
    · change y = c at eq
      subst y
      obtain ⟨U,h,_⟩ := sweep std g e t m f l pos
      exact ⟨U,h⟩
    change Link T β y c at next
    obtain ⟨U,h,δ,b,a⟩ := sweep std g e t m f l (Nat.zero_lt_succ 0)
    have lt : y < j := (g j (Nat.lt_succ_self _)).early (y,p) (by rw [e]; simp) |>.1
    have le : j+1 ≤ j+1*(j-y) := by omega
    have path := h.path.reach.trans (trim le (h.path.reach.std std))
    have gu : Good U (j+1) := fun i hi => h.good i (hi.trans_le le)
    have new := h.inherit next
    obtain ⟨w,hw,r,_⟩ := new.start
    obtain ⟨D,⟨z,u⟩,F,e',m',t'⟩ := firstHit _ β ⟨_,hw,r⟩
    have mem : (z,u) ∈ U j := by rw [e']; simp
    rw [a,join] at mem
    have less : z < y := by
      rcases List.mem_append.mp mem with w|w
      · rcases List.mem_append.mp w with w|w
        · exact (t'.not_gt (m _ w)).elim
        simp at w
        exact (t'.not_gt (show u < β by rw [w.2]; exact b)).elim
      exact ((g y (by omega)).early _ (List.mem_of_mem_drop w)).1
    obtain ⟨W,d⟩ := ih z less (path.std std) gu new D u F e' m' t'
    exact ⟨W,d.before h.left h.saved path⟩

end R5KLowerRestart
/-! Reading consumes the helper's own path. A stack of k helpers only
needs the link from each helper to its immediate predecessor. -/
set_option autoImplicit false
namespace R5KLowerRestart
open BTBMS QB QB.History QB.History.Phys Price
variable {a b c j i n t : ℕ} {T U : Tape} {p q : Price}

structure Read (T U : Tape) (j c : ℕ) : Prop where
  path : NonemptyReach (forest T (j+1)) (forest U (j+1))
  good : Good U (j+1)
  left : Left T U j
  inherit : ∀ {a q}, Link T q c a → Link U q j a

theorem read [Lower] (std : IsStd (forest T (j+1))) (g : Good T (j+1)) (path : Link T help j c) :
    ∃ U, Read T U j c := by
  obtain ⟨U,h⟩ := expose std g path (low_fits j) low_help (Nat.zero_lt_succ 0)
  have le : j+1 ≤ j+1*(j-c) := by have := path.lt; omega
  exact ⟨U,pos_trans h.path (trim le (h.path.reach.std std)),fun i hi => h.good i (hi.trans_le le),
    h.left,fun z => h.inherit z⟩

inductive Crew (T : Tape) (t : ℕ) : ℕ → ℕ → Prop where
  | zero : Crew T t 0 t
  | add {n i j : ℕ} : Crew T t n i → Link T help j i → Crew T t (n+1) j

theorem Crew.le (h : Crew T t n i) : t ≤ i := by
  induction h with
  | zero => exact le_rfl
  | add _ l ih => exact ih.trans l.lt.le

theorem Crew.pop (h : Crew T t (n+1) j) :
    Link T help j t ∧ ∃ i, i < j ∧ Crew T t n i := by
  cases h with
  | @add _ i _ h p =>
    refine ⟨?_,i,p.lt,h⟩
    induction h generalizing j with
    | zero => exact p
    | add _ e ih => exact ih (p.trans e)

theorem Crew.left (h : Crew T t n i) (l : Left T U j) (u : i < j) : Crew U t n i := by
  induction h with
  | zero => exact .zero
  | add _ z ih => exact .add (ih (z.lt.trans u)) (l.link z u)

theorem Crew.send {d : ℕ} (h : Crew T t n i) (r : Image T U j c d) (u : i < j) :
    Crew U (shift c d t) n (shift c d i) := by
  induction h with
  | zero => exact .zero
  | add _ z ih =>
    have e := r.send u z
    rw [lift_fixed (help_fits c)] at e
    exact .add (ih (z.lt.trans u)) e

theorem refill [Lower] (std : IsStd (forest T (j+1))) (g : Good T (j+1)) (path : Link T mark j t)
    (n : ℕ) : ∃ U i, Left T U j ∧ Crew U t (n+1) i ∧ Good U (i+1) ∧
      NonemptyReach (forest T (j+1)) (forest U (i+1)) := by
  obtain ⟨U,h⟩ := expose std g path (help_fits j) help_mark (Nat.zero_lt_succ n)
  obtain ⟨δ,L,k,s,r⟩ := h.data
  have edges (m : ℕ) (le : m ≤ n) : Link U help (j+m*(j-t)) (t+m*(j-t)) := by
    have a := lift_mono t (m*(j-t)) k
    rw [lift_fixed (help_fits t)] at a
    have e := List.mem_map_of_mem (f := moved t (m*(j-t))) s.sends
    rw [← (r.2 m (Nat.lt_succ_of_le le)).1] at e
    simp only [moved,shift,le_refl,if_true] at e
    exact .one e (Nat.add_lt_add_right path.lt _) a
  have l := path.lt
  have crew (m : ℕ) (le : m ≤ n) : Crew U t (m+1) (j+m*(j-t)) := by
    induction m with
    | zero => simpa using Crew.add Crew.zero (show Link U help j t by simpa using edges 0 le)
    | succ m ih =>
      have e := edges (m+1) le
      rw [show t+(m+1)*(j-t) = j+m*(j-t) by rw [Nat.succ_mul]; omega] at e
      exact .add (ih (by omega)) e
  have le : j+n*(j-t)+1 ≤ j+(n+1)*(j-t) := by rw [Nat.succ_mul]; omega
  exact ⟨U,_,h.left,crew n le_rfl,fun _ v => h.good _ (v.trans_le le),
    pos_trans h.path (trim le (h.path.reach.std std))⟩

end R5KLowerRestart
