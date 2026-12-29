import R5NewNumberStable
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

variable (P : Pool W B F) (w : W.has g) (t : Tags R A B V)
    {v : Obj D} {i j r : M.N}

include P w in
theorem separate (mv : mem v (domain F)) (i r : M.N) :
    ∃ Z : A.view.R, ∀ x, mem (natObj D x) Z.val ↔
      ∃ a, mem a (domain F) ∧ updates (change B F) false i v a ∧
        look F false a (natObj D i) (t.N x) ∧ Sat D g r a := by
  let Q := fun x => ∃ a, mem a (domain F) ∧ updates (change B F) false i v a ∧
    (∃ b, mem b (B false) ∧ (∃ k, x = natObj D k ∧ b = t.N k) ∧ look F false a (natObj D i) b) ∧ Sat D g r a
  have h : Obj.Plain W (OneArg D) Q := by
    refine Obj.Plain.existsPart false (Mark.const P.has) ?_
    intro Y υ π m a k
    have f (n) := Mark.const (τ:=υ) (Scope.down A.nums.omega (nat_mem D n))
    refine (P.change_plain false (f i) (Mark.const (Scope.down P.has mv)) k).and
      (Obj.Plain.and (Obj.Plain.existsPart false (Mark.const (P.base false)) ?_)
        (R5NewClock.bit_plain (Mark.const w) (f r) k))
    intro Z κ σ l b u
    exact (t.localN ((m.trans l).pull (Mark.id W)) u).and (P.plain false (l.pull k) (l.pull (f i)) u)
  obtain ⟨Z,u,d⟩ := h.fast.sep A.nums.omega
  refine ⟨A.real u (fun _ m => ((d _).mp m).1),fun x => ?_⟩
  refine (d _).trans ((and_iff_right (nat_mem D x)).trans ?_)
  constructor
  · rintro ⟨a,m,k,⟨_,_,⟨n,e,rfl⟩,l⟩,b⟩
    obtain rfl := nat_inj D e
    exact ⟨a,m,k,l,b⟩
  rintro ⟨a,m,k,l,b⟩
  exact ⟨a,m,k,⟨_,t.num_in x,⟨_,rfl,rfl⟩,l⟩,b⟩

include P w in
theorem realize (mv : mem v (domain F)) (ne : j ≠ i)
    (h : Independent D (domain F) g (change B F) false j r) :
    ∃ Z : A.view.R, ∀ b, mem b (domain F) → updates (change B F) false j v b →
      ∀ a, mem a (domain F) → updates (change B F) false i b a →
        ∀ x, look F false a (natObj D i) (t.N x) → (mem (natObj D x) Z.val ↔ Sat D g r a) := by
  obtain ⟨Z,q⟩ := separate P w t mv i r
  refine ⟨Z,?_⟩
  intro b mb f a ma k x l
  rw [q]
  constructor
  · rintro ⟨c,mc,u,d,s⟩
    refine (h _ mc _ ma ?_).mp s
    intro e z hz y t' m
    by_cases eq : false = e ∧ natObj D i = z
    · obtain ⟨rfl,rfl⟩ := eq
      exact ⟨fun p => (P.unique mc d p) ▸ l,fun p => (P.unique ma l p) ▸ d⟩
    exact (u _ _ hz eq _ m).symm.trans ((f _ _ hz y _ m).trans (k _ _ hz eq _ m))
  intro s
  obtain ⟨c,mc,u,d⟩ := (P.slots.commute false j false i (fun e => ne e.2) v b mv mb f).2 _ ma k
  exact ⟨c,mc,u,(d false _ (nat_mem D i) (fun a => ne (nat_inj D a.2)) _ (t.num_in x)).mpr l,
    (h c mc a ma d).mpr s⟩

end R5NewNumber
