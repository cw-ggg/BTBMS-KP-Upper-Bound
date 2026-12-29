import R5NewRenameStep

/-! 内部公式的同时改名与单槽替换。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation R5TranslateLogic Pool Renaming
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {B F : Bool → Obj D} {g z w : Obj D}
    {V : Obj D → Obj D → Obj D → Prop} {L : Obj D → Obj D → Prop}
    {b : Bool} {e p q t x y l : M.N}
    (P : Pool W B F) (wg : W.has g)
    (d : Equations R (domain F) g (atoms R A B F V L) (change B F))
include P wg d

theorem forest_sat (s : Syntax R t p) (f : Forest R l (R.S p)) (v : Live R l e p)
    (m : mem z (domain F)) (n : mem w (domain F)) (a : Renaming.Agree R B F e p z w) :
    Sat D g p z ↔ Sat D g (target R e) w := by
  have h := (well_mem A.nums.omega).induct A.nums.omega (good_slice R A P wg l (R.S p))
  have r := h (by
    intro y u ih
    obtain ⟨i,rfl⟩ := (numbers _).mp u
    refine ⟨i,rfl,Renaming.step P d f s.2 ?_⟩
    intro j k
    have c := (nat_lt D j i).mpr (by rw [R.less]; exact k)
    obtain ⟨_,r,e⟩ := ih _ (nat_mem D j) c
    obtain rfl := nat_inj D r
    exact e) _ (nat_mem D p)
  obtain ⟨_,r,h⟩ := r
  obtain rfl := nat_inj D r
  exact h (by rw [R.s]; exact R.M.lt_next _) s.1 e v _ m _ n a

theorem rename_sat (s : Syntax R t p) (r : Rename R b x y p q)
    (m : mem z (domain F)) (n : mem w (domain F)) (u : updates (change B F) b x z w)
    (h : ∀ v, mem v (B b) → (look F b w (natObj D x) v ↔ look F b z (natObj D y) v)) :
    Sat D g p w ↔ Sat D g q z := by
  obtain ⟨live,forest,root⟩ := r
  have j : target R (init R b x y q) = q := by cases b <;> simp [R5TranslateLogic.target,init,R.right_pair]
  refine (forest_sat R A P wg d s forest live n m ?_).trans (by rw [j])
  rintro c i _ ⟨l,_,rfl⟩
  have old (k : ¬(b=c ∧ x=i)) : Same B F w z c i i := fun _ a => (patch_same u k _ a).symm
  by_cases eq : b=c
  · subst c
    rcases (root _ l).1 with ⟨a,k⟩|⟨a,k⟩
    · rw [k,a]; exact h
    rw [k]; exact old (fun e => a e.2.symm)
  have ne : c = !b := by cases b <;> cases c <;> first | rfl | exact (eq rfl).elim
  subst c
  rw [(root _ l).2]
  exact old (fun e => eq e.1)

theorem rename_write (s : Syntax R t p) (r : Rename R b x y p q) (m : mem z (domain F)) :
    ∃ w, mem w (domain F) ∧ updates (change B F) b x z w ∧ (Sat D g p w ↔ Sat D g q z) := by
  obtain ⟨_,v,k⟩ := P.total m b (nat_mem D y)
  obtain ⟨w,n,u,h⟩ := P.write m (nat_mem D x) v
  exact ⟨w,n,u,rename_sat R A P wg d s r m n u (same_value P n m h k)⟩

end R5NewClock.Proof
