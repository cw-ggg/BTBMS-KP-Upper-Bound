import R5NewNumberState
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

variable (P : Pool W B F) (E : Table R A B F g V L)
    {a c : Env M D → Prop} {v : Obj D}

def Read (R : RawModel M.pred) (B F : Bool → Obj D) (g : Obj D) (p : M.N) (a : Env M D → Prop) :=
  ∀ {b l e ρ v}, State R B F b l e p ρ v → (Sat D g (out R e p) v ↔ a ρ)

include E in
theorem read_imp (m : mem v (domain F)) (i j : M.N) :
    Sat D g (imp R i j) v ↔ (Sat D g i v → Sat D g j v) := by
  rw [imp,E.negation _ _ m,E.conjunction _ _ _ m,E.negation _ _ m,not_and,not_not]

include E in
theorem read_con (m : mem v (domain F)) (i j : M.N) :
    Sat D g (Con R i j) v ↔ Sat D g i v ∧ Sat D g j v := E.conjunction _ _ _ m

include E in
theorem read_ex (m : mem v (domain F)) (s : Bool) (i j : M.N) :
    Sat D g (neg R (gen R 5 i (imp R (Rel R (num R (if s then 1 else 0)) i i) (neg R j)))) v ↔
      ∃ w, mem w (domain F) ∧ updates (change B F) false i v w ∧
        Sat D g (Rel R (num R (if s then 1 else 0)) i i) w ∧ Sat D g j w := by
  erw [gen,E.negation _ _ m,E.negation _ _ m,not_not,E.quantifier false _ _ _ m]
  refine exists_congr fun w => and_congr_right fun h => and_congr_right fun _ => ?_
  rw [E.negation _ _ h,read_imp E h,E.negation _ _ h,Classical.not_imp,not_not]

include P E

theorem read_rel (m : mem v (domain F)) {i j : M.N} {z w : Obj D}
    (a : mem z (B false) ∧ look F false v (natObj D i) z)
    (b : mem w (B false) ∧ look F false v (natObj D j) w) (k : M.N) :
    Sat D g (Rel R k i j) v ↔ V (natObj D k) z w := by
  rw [R5TranslateVerified.Rel,E.atomic 1 (by decide) _ _ m,atom_rel R A]
  exact apply_iff P m a.1 b.1 a.2 b.2

theorem eqn : Read R B F g (Eqn R x y) (fun ρ => ρ false x = ρ false y) := by
  intro b l e ρ v z
  have h := z.toCall.node
  simp [Node,Eqn,R5TranslateVerified.Rel,Con,neg,R.left_pair,R.right_pair,(numeral_inj R).eq_iff] at h
  obtain ⟨_,_,m,r,_,o⟩ := h
  have j := z.track false x m
  have k := z.track false y r
  erw [o,E.atomic 0 (by decide) _ _ z.mv,atom_eq R A]
  exact apply_iff P z.mv j.1 k.1 j.2 k.2

theorem rel : Read R B F g (Rel R k x y) (fun ρ => V (natObj D (mark R k)) (ρ false x) (ρ false y)) := by
  intro b l e ρ v z
  have h := z.toCall.node
  simp [Node,Eqn,R5TranslateVerified.Rel,Con,neg,R.left_pair,R.right_pair,(numeral_inj R).eq_iff] at h
  obtain ⟨_,_,m,r,_,o⟩ := h
  erw [o]
  exact read_rel P E z.mv (z.track false x m) (z.track false y r) _

theorem member : Read R B F g (memCode R x y) (fun ρ => V (natObj D (num R 3)) (ρ false x) (ρ true y)) := by
  intro b l e ρ v z
  have h := z.toCall.node
  simp [Node,Eqn,R5TranslateVerified.Rel,Con,neg,memCode,R.left_pair,R.right_pair,(numeral_inj R).eq_iff] at h
  obtain ⟨_,_,m,r,_,o⟩ := h
  erw [o]
  exact read_rel P E z.mv (z.track false x m) (z.track true y r) _

omit P in
theorem nt (r : Read R B F g p a) : Read R B F g (neg R p) (fun ρ => ¬a ρ) := by
  intro b l e ρ v z
  have h := z.toCall.node
  simp [Node,Eqn,R5TranslateVerified.Rel,Con,neg,R.left_pair,R.right_pair,(numeral_inj R).eq_iff] at h
  obtain ⟨_,s,d,_,o⟩ := h
  have u := (children z.tree).1 (R.left_pair _ _)
  rw [neg,R.right_pair] at u
  erw [o,E.negation _ _ z.mv]
  exact not_congr (r (z.down u s d.ge))

omit P in
theorem both (r : Read R B F g p a) (u : Read R B F g q c) :
    Read R B F g (Con R p q) (fun ρ => a ρ ∧ c ρ) := by
  intro b l e ρ v z
  have h := z.toCall.node
  simp [Node,Eqn,R5TranslateVerified.Rel,Con,neg,R.left_pair,R.right_pair,(numeral_inj R).eq_iff] at h
  obtain ⟨_,s,t,d,_,o⟩ := h
  have j := (children z.tree).2.1 (R.left_pair _ _)
  simp only [Con,R.left_pair,R.right_pair] at j
  erw [o,read_con E z.mv]
  exact and_congr (r (z.down j.1 s (max_bounds d).1)) (u (z.down j.2 t (max_bounds d).2))

def Gate (R : RawModel M.pred) (B : Bool → Obj D) (V : Obj D → Obj D → Obj D → Prop)
    (s : Bool) (z : Obj D) := mem z (B false) ∧ V (natObj D (num R (if s then 1 else 0))) z z

theorem bind (s : Bool) (r : Read R B F g p a) :
    Read R B F g (ex R (tag s) x p) (fun ρ => ∃ y, Gate R B V s y ∧ a (push ρ s x y)) := by
  intro b l e ρ v z
  obtain ⟨child,d⟩ := quant_data z.toCall
  rw [d.2.2.2.2,read_ex E z.mv]
  constructor
  · rintro ⟨w,m,j,t,k⟩
    obtain ⟨y,h,c⟩ := P.total m false (nat_mem D (fresh R p))
    exact ⟨y,⟨h,(read_rel P E m ⟨h,c⟩ ⟨h,c⟩ _).mp t⟩,(r (z.bind child d m j h c)).mp k⟩
  rintro ⟨y,⟨h,t⟩,k⟩
  obtain ⟨w,m,j,c⟩ := P.write z.mv (nat_mem D (fresh R p)) h
  exact ⟨w,m,j,(read_rel P E m ⟨h,c⟩ ⟨h,c⟩ _).mpr t,(r (z.bind child d m j h c)).mpr k⟩

theorem closed (r : Read R B F g p a) (all : ∀ ρ, a ρ) (link : Linked R p q) :
    Valid D (domain F) g q := by
  intro v mv
  obtain ⟨_,tree,span,forest,addr,_,_,rfl⟩ := link
  choose ρ val using fun s j => P.total mv false (nat_mem D (dst R s (startAt R (dep R p)) j))
  apply (read_imp E mv _ _).mpr
  intro _
  refine (r ⟨⟨tree,grow R _,span,forest⟩,?_,fun s j _ => val s j,mv⟩).mpr (all ρ)
  intro s j l
  cases s
  · exact above R addr j l
  rw [(addr.2 j l).2.1]; exact (above R addr j l).trans (grow R _)

end R5NewNumber
