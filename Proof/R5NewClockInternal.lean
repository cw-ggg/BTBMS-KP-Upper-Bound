import R5NewClockTruth

/-! 一次截断保留所有内部行号的真表、两种截面和任意好钟递归。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace R5NewClock.Truth
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj Cut
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {X : Type} {τ : Input D X} {a u z : Obj D}
    (A : Frame W) (B : Ground A.view)

def Stored (a : Obj D) (τ : Input D X) (T : Body D X) (t : Obj D) :=
  ∀ x, WithinSet t τ x → ∃ g, mem g t ∧ Sheet a T x g

theorem store {T : Body D X} (s : Prepared W 1 K) (n : Numerical W) (l : W.has a)
    (k : Packs τ) (d : Rule W τ T) : Require W K 1 (Stored a τ T) := by
  have p := sheet_plain n l d (Subst.fst W τ) (Mark.snd W τ)
  refine (k.existential (P:=Sheet a T) s (p.grade _ _)).weaken ?_
  intro t h e x i
  exact e _ i ((equations n l d (i.active h.has)).solve s.schemas)

abbrev Inputs (D : Basis M) (X : Type) := ((X × Obj D) × Obj D) × Obj D
variable {T : Body D (Inputs D X)}

def readAt (W : Scope D) (a z : Obj D) (T : Body D (Inputs D X))
    (p : X × Obj D) (b i y : Obj D) := Value W a T (((p.1,b),i),y) p.2 z

theorem read_uniform (s : Schemas W 1) (n : Numerical W) (l : W.has a) (r : W.has z)
    (d : Rule W (extra (extra (extra τ))) T) : Uniform W (extra τ) (readAt W a z T) := by
  intro Y υ π m f g h p q j b
  exact delta s n l d (((((Subst.fst W τ).trans m).bind p).bind q).bind j)
    (m.pull (Mark.snd W τ)) (Mark.const r) b

def Comprehends (τ : Input D X) (P : (X × Obj D) → Obj D → Prop) (t : Obj D) :=
  Outputs (extra τ) P (omegaObj D) t ∧ Outputs (extra τ) P A.set t

theorem internal (s : Prepared W 1 K) (l : W.has a) (r : W.has z) (e : W.has u)
    (k : Packs τ) (d : Rule W (extra (extra (extra τ))) T) :
    ∃ t, Hull A B K u t ∧ Stored a (extra (extra (extra τ))) T t ∧
      Comprehends A τ (fun p => readAt W a z T p z z) t ∧
      Solves A B (extra τ) (readAt W a z T) t := by
  have h := read_uniform s.schemas A.nums l r d
  have q : Test W (extra τ) (fun p => readAt W a z T p z z) := by
    intro Y υ π m f p b
    exact h m (Mark.const r) (Mark.const r) p b
  have b := store s A.nums l k.up.up.up d
  have v := outputs s k.up q A.nums.omega
  have w := outputs s k.up q A.power.1
  have p := (solves A B s k.up h).weaken (Q:=Solves A B (extra τ) (readAt W a z T))
    fun _ _ i => i.2.2
  exact realize A B s e (b.and s.toWorking ((v.and s.toWorking w).and s.toWorking p))

/-- 对所有内部数码、所有真实族参数栈，时钟和见证在同一截断中。 -/
theorem codes (s : Prepared W 1 K) (l : W.has a) (r : W.has z) (e : W.has u)
    (k : Packs τ) (d : Rule W (extra (extra (extra τ))) T) :
    ∃ t, Hull A B K u t ∧ Stored a (extra (extra (extra τ))) T t ∧
      ∀ x, WithinSet t τ x → ∀ c : M.N,
      (∀ J, J = omegaObj D ∨ J = A.set → ∃ o, mem o t ∧ Sub o J ∧
        ∀ y, mem y J → (mem y o ↔ readAt W a z T (x,natObj D c) z z y)) ∧
      ∀ I E, Clock A B t I E → ∃ F, A.region t F ∧ ∀ i, A.view.upper i I →
        ∃ G, A.region t G ∧ RealClock.Restricts B I E F i G ∧ ∀ y,
          B.edge F i y ↔ readAt W a z T (x,natObj D c) G.val i.val y.val := by
  obtain ⟨t,h,v,⟨p,q⟩,b⟩ := internal A B s l r e k d
  refine ⟨t,h,v,?_⟩
  intro x u c
  have j := u.bind (h.base.1 _ (nat_mem D c))
  refine ⟨?_,b _ j⟩
  rintro _ (rfl|rfl)
  · exact p _ j
  exact q _ j

end R5NewClock.Truth
