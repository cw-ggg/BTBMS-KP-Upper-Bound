import R5NewSmallAtoms

/-! 小赋值的更新、有效查值和单值性。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Low.Small
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5TranslateVerified (Eqn Rel Con)
open R5NewAtoms
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {X : Type} {τ : Input D X} {f g i z : X → Obj D}

def low := cat (block R 0 (omegaObj D)) (block R 1 A.set)
def vals := adj (low R A) (blank R D)

theorem low_has : W.has (low R A) :=
  Scope.union (Scope.dbl (block_has R A 0 A.nums.omega) (block_has R A 1 A.power.1))

theorem vals_has : W.has (vals R A) := Scope.adj (low_has R A) (blank_has R A)

theorem low_iff (x : Obj D) : mem x (low R A) ↔ (∃ i, x=N R D i) ∨ (∃ r, x=R5NewAtoms.X R A r) := by
  rw [low,mem_cat,blockN,blockX]

def shift (i y z : Obj D) := (∃ v, mem v (low R A) ∧ At z i v) ∧
  ∀ j, Here j → i ≠ j → ∀ v, mem v (vals R A) → At y j v → At z j v

theorem shift_plain : LocalRow W (shift R A) := by
  intro X τ i y z p q r
  refine Plain.and (Plain.existsPart false (Mark.const (low_has R A)) ?_)
    (Plain.forallPart false (Mark.const A.nums.omega) ?_)
  · intro Y υ π m v k
    exact Plain.entry (m.pull r) (m.pull p) k
  intro Y υ π m j h
  refine (Plain.eq (m.pull p) h).neg.imp (Plain.forallPart false (Mark.const (vals_has R A)) ?_)
  intro Z κ σ n v l
  exact (Plain.entry ((m.trans n).pull q) (n.pull h) l).imp
    (Plain.entry ((m.trans n).pull r) (n.pull h) l)

variable {R A} {a y u v w j b : Obj D}
structure SpaceOf (R : RawModel M.pred) (A : Frame W) (a b : Obj D) : Prop where
  maps : Functions W (omegaObj D) (vals R A) a
  start : mem b a
  empty : ∀ i, Here i → At b i (blank R D)

variable {K : Space D}
theorem space (R : RawModel M.pred) (A : Frame W) (s : Prepared W 1 K) :
    ∃ a b, SpaceOf R A a b := by
  obtain ⟨a,k⟩ := functions s (vals_has R A)
  have e : LocalRelation W (fun _ v => v=blank R D) :=
    fun _ _ _ _ _ h => Plain.eq h (Mark.const (blank_has R A))
  have m : mem (blank R D) (vals R A) := (mem_adj _ _ _).mpr (.inr rfl)
  obtain ⟨b,f,g,r⟩ := map_of_relation e A.nums.omega (vals_has R A)
    (fun _ _ => ⟨_,⟨m,rfl⟩,fun _ h => h.2⟩)
  exact ⟨_,_,k,(k.2 _).mpr ⟨f,g⟩,fun i h => (r i _).mpr ⟨h,m,rfl⟩⟩

omit [LinearOrder M.N] [Zero M.N] in
theorem single {a' : Obj D} (h : MapOn (omegaObj D) a' y) (m : At y j u) (n : At y j v) : u=v :=
  h.2.1 _ (h.1.read m).1 _ (h.1.read m).2 _ (h.1.read n).2 m n

variable (S : SpaceOf R A a b) {p : Args D} {i : M.N}

def origin (p : Args D) := p.1.1.1.1.1.1.1

theorem static_unique (h : MapOn (omegaObj D) w (origin p))
    (m : override R p j u) (n : override R p j v) : u=v := by
  unfold override at m n
  split_ifs at m n <;> first | exact m.trans n.symm | exact single h m n

include S in
theorem unique (h : MapOn (omegaObj D) w (origin p)) (l : mem y a)
    (m : look R p y j u) (n : look R p y j v) : u=v := by
  have f := ((S.maps.2 _).mp l).2
  rw [look,fetch_eq] at m n
  obtain ⟨k,x,r,rfl⟩ := m
  obtain ⟨l,z,s,rfl⟩ := n
  rcases r with ⟨r,b⟩|⟨r,b⟩ <;> rcases s with ⟨s,c⟩|⟨s,c⟩
  · exact single f r s
  · exact (b (pair_injective (single f r s)).1).elim
  · exact (c (pair_injective (single f s r)).1).elim
  exact static_unique h b c

include S in
theorem fetch_at (h : MapOn (omegaObj D) w (origin p)) (l : mem y a) {k x : Obj D}
    (m : look R p y j (pair k x)) (Q : Obj D → Obj D → Prop) :
    fetch R p y j Q ↔ Q k x := by
  rw [fetch_iff]
  refine ⟨?_,fun q => ⟨_,_,m,q⟩⟩
  rintro ⟨d,e,n,v⟩
  obtain ⟨rfl,rfl⟩ := pair_injective (unique S h l n m)
  exact v

theorem read_shift (p : Args D) (h : mem v (low R A)) (r : At y j v) : look R p y j v := by
  rw [low_iff] at h
  rcases h with ⟨k,rfl⟩|⟨x,rfl⟩
  · exact (look_iff R _ _ _ _ _).mpr (.inl ⟨r,fun e => (by decide : 0≠(3:ℕ)) ((label_eq R).mp e)⟩)
  exact (look_iff R _ _ _ _ _).mpr (.inl ⟨r,fun e => (by decide : 1≠(3:ℕ)) ((label_eq R).mp e)⟩)

def WriteAt (R : RawModel M.pred) (A : Frame W) (a y : Obj D) (i : M.N) (v z : Obj D) :=
  mem y a ∧ mem z a ∧ shift R A (natObj D i) y z ∧ At z (natObj D i) v

include S in
theorem write (l : mem y a) (i : M.N) (h : mem v (low R A)) :
    ∃ z, WriteAt R A a y i v z := by
  obtain ⟨u,f⟩ := (S.maps.2 _).mp l
  have k : mem v (vals R A) := (mem_adj _ _ _).mpr (.inl h)
  obtain ⟨z,m,n,r,d⟩ := patch A.nums.omega (vals_has R A) (nat_mem D i) k u f
  exact ⟨z,l,(S.maps.2 _).mpr ⟨m,n⟩,⟨⟨_,h,r⟩,fun j _ e t _ => (d j t (Ne.symm e)).mpr⟩,r⟩

include S in
theorem keep (p : Args D) {z : Obj D} (h : WriteAt R A a y i v z) :
    mem z a ∧ look R p z (natObj D i) v ∧ ∀ j, i ≠ j → ∀ u,
    look R p y (natObj D j) u → look R p z (natObj D j) u := by
  obtain ⟨m,n,⟨⟨w,l,t⟩,r⟩,s⟩ := h
  obtain rfl := single ((S.maps.2 _).mp n).2 t s
  refine ⟨n,read_shift p l t,?_⟩
  intro j d u x
  have k {v} (p : At y (natObj D j) v) := r _ (nat_mem D j) (fun e => d (nat_inj D e)) _
    (((S.maps.2 _).mp m).2.1.read p).2 p
  rw [look,fetch_eq] at x ⊢
  obtain ⟨a,b,l,rfl⟩ := x
  exact ⟨_,_,l.imp (fun h => ⟨k h.1,h.2⟩) (fun h => ⟨k h.1,h.2⟩),rfl⟩

end R5NewClock.Proof.Low.Small
