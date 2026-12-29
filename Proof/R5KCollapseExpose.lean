import R5KCollapseLower

/-! Pay for a whole lower interval of requirements at once. -/
set_option autoImplicit false
namespace R5KCollapse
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

theorem sweep (std : IsStd (forest T (j+1))) (g : Good T (j+1)) (e : T j = A ++ (c,p) :: B)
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
  have path := (lower_line std g e (b.trans_le paid) s).reach.then_pos (.single x)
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
theorem expose (std : IsStd (forest T (j+1))) (g : Good T (j+1)) (pay : Link T β j c)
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

end R5KCollapse
