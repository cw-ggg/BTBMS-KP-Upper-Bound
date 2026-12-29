import R5KWideSeedBlock

/-! 不同区段容许不同的实际运行。较大的活动落点可换到任意较早区段。 -/
set_option autoImplicit false
noncomputable section
namespace R5KWideSeed.Frozen
open BTBMS QB.History.Phys R5KLowerRestart Route R5KFullRoute
open R5TRExtraComplete (globalWO)
open R5KLowerPrice.Bridge (ready)

variable {d n m s : ℕ} {P Q : Route} {a b : P.Name} {E : Forest}

theorem descend (h : active d P s a E) (std : IsStd E) (l : b < a) {t : ℕ}
    (u : s ≤ t) (v : b.born ≤ t) : ∃ F, F < E ∧ IsStd F ∧ NonemptyReach E F ∧ active d P t b F := by
  letI := R5KLowerPrice.Bridge.native
  obtain ⟨F,g,a⟩ := change_name h std l u v
  have ne : E ≠ Tree.empty := fun e => ((bottom h).trans_eq e).not_ge (Closure.empty_le_forest _)
  exact ⟨F,R5KUpper.reach_lt std ne g,g.reach.std std,g,a⟩

structure Block (d : ℕ) (P : Route) where
  spot : old P → BTBMS.Std
  seated : ∀ x, ∃ s, active d P s x.val (spot x).val
  least : ∀ x s (Z : BTBMS.Std), active d P s x.val Z.val → (spot x).val ≤ Z.val

def block (d : ℕ) (P : Route) : Block d P := by
  let pool (x : old P) : Set BTBMS.Std := {Z | ∃ s, active d P s x.val Z.val}
  have non (x : old P) : (pool x).Nonempty := by
    obtain ⟨F,_,g,_,k⟩ := descend (launch d P) (cap_std _) x.property (Nat.zero_le _) le_rfl
    exact ⟨⟨F,g⟩,_,k⟩
  choose f a b using fun x => globalWO.wf.has_min _ (non x)
  exact ⟨f,a,fun x s Z v => not_lt.mp (b x Z ⟨s,v⟩)⟩

abbrev markAt (n : ℕ) (x : old P) := (block (3*n) P).spot x

theorem interval (n : ℕ) (x : old P) :
    cap (3*n) < (markAt n x).val ∧ (markAt n x).val < cap (3*(n+1)) := by
  let w := block (3*n) P
  obtain ⟨_,h⟩ := w.seated x
  obtain ⟨F,l,g,_,k⟩ := descend (launch (3*n) P) (cap_std _) x.property (Nat.zero_le _) le_rfl
  rw [Nat.mul_succ]
  exact ⟨bottom h,(w.least _ _ ⟨F,g⟩ k).trans_lt l⟩

theorem jump (l : m < n) (x : old P) (y : old Q) :
    (markAt m y).val < (markAt n x).val :=
  ((interval m y).2.trans_le (caps.monotone (by omega))).trans (interval n x).1

theorem same (n : ℕ) {x y : old P} (l : y < x) : (markAt n y).val < (markAt n x).val := by
  let w := block (3*n) P
  obtain ⟨s,h⟩ := w.seated x
  obtain ⟨F,u,g,_,k⟩ := descend h (w.spot x).property (show y.val < x.val from l)
    (le_max_left s y.val.born) (le_max_right ..)
  exact (w.least _ _ ⟨F,g⟩ k).trans_lt u

theorem high (n : ℕ) (x : old P) : (markAt n x).val < ready :=
  (interval n x).2.trans (R5KUpper.reach_lt ready_std (by decide +kernel) (.single (cap_step _)))

def sector (n : ℕ) (x : old P) : Below ⟨ready,ready_std⟩ := ⟨markAt n x,high n x⟩

/-- 此次可以跨区，也可以在同一区内严格换名。 -/
def Can (E : Forest) (m : ℕ) (y : old Q) :=
  cap (3*m+3) ≤ E ∨ ∃ x : old Q, y < x ∧ E = (markAt m x).val

theorem within {x y : old P} (l : y < x) (n : ℕ) : Can (markAt n x).val n y :=
  .inr ⟨x,l,rfl⟩

theorem across (l : m < n) (x : old P) (y : old Q) : Can (markAt n x).val m y :=
  .inl ((caps.monotone (show 3*m+3 ≤ 3*n by omega)).trans (interval n x).1.le)

theorem arrive {y : old Q} (s : IsStd E) (h : Can E m y) :
    ∃ k, ∀ t ≥ k, ∃ F, F < E ∧ IsStd F ∧ NonemptyReach E F ∧ active (3*m) Q t y.val F := by
  rcases h with step|⟨x,l,rfl⟩
  · obtain ⟨p,e⟩ := locate ⟨E,s⟩ ⟨_,cap_std _⟩ step
    refine ⟨y.val.born,fun t v => ?_⟩
    obtain ⟨F,b,g,r,k⟩ := descend (launch (3*m) Q) (cap_std _) y.property (Nat.zero_le _) v
    exact ⟨F,b.trans_le step,g,(show Reach _ _ from ⟨p,e.read.1⟩).then_pos r,k⟩
  obtain ⟨i,a⟩ := (block (3*m) Q).seated x
  exact ⟨max i y.val.born,fun _ t => descend a s (show y.val < x.val from l)
    ((le_max_left ..).trans t) ((le_max_right ..).trans t)⟩

theorem reflect {y : old Q} (s : IsStd E) (h : Can E m y) (fair : Q.Fair)
    {c u : Q.Name} {β : Cost Q.Name} (ctrl : Q.Edge c u β)
    (L : List Q.Name) (lt : ∀ a ∈ L, a < u)
    (A : List Q.Triple) (inside : ∀ e ∈ A, Q.Edge e.1 e.2.1 e.2.2 ∧ e.2.1 < u)
    (D : List Q.Pair) (ends : ∀ e ∈ D, Q.Edge e.1 u e.2 ∧ Q.Cheaper e.2 β) :
    ∃ f, Q.Reflected c u L A D f ∧ ∃ t₀, ∀ t ≥ t₀, ∃ F p q,
      p ≠ [] ∧ follow E p = some F ∧ IsStd F ∧ F < E ∧ active (3*m) Q t y.val F ∧
      Q.Display t F ((c,u,β) :: (A ++ (D.map fun e => (e.1,u,e.2)) ++ Q.reflected c f A D)) ∧
      Path F (markAt m y).val q ∧ follow E (p ++ q) = some (markAt m y).val := by
  obtain ⟨f,r⟩ := batch fair ctrl L lt A inside D ends
  let M := (c,u,β) :: (A ++ (D.map fun e => (e.1,u,e.2)) ++ Q.reflected c f A D)
  have paid : ∀ a ∈ M, Q.Edge a.1 a.2.1 a.2.2 := by
    intro a b
    simp only [M,reflected,List.mem_cons,List.mem_append,List.mem_map] at b
    rcases b with rfl | ((v | ⟨a,v,rfl⟩) | ⟨a,v,rfl⟩ | ⟨a,v,rfl⟩)
    · exact ctrl
    · exact (inside _ v).1
    · exact (ends _ v).1
    · exact r.edges _ v
    · exact r.terminal _ v
  obtain ⟨k,a⟩ := arrive s h
  obtain ⟨b,w⟩ := eventually_all (R := fun d t => Q.At t d.1 d.2.1 d.2.2) M
    (fun d hd => (paid _ hd).eventually fair)
  refine ⟨f,r,max k b,fun t v => ?_⟩
  obtain ⟨F,l,g,⟨p,n,e⟩,z⟩ := a t ((le_max_left ..).trans v)
  obtain ⟨q,j⟩ := locate ⟨F,g⟩ (markAt m y) ((block (3*m) Q).least y t ⟨F,g⟩ z)
  exact ⟨F,p,q,n,e,g,l,z,display (real z) _ (w _ ((le_max_right ..).trans v)),j,
    by rw [follow_append,e]; exact j.read.1⟩

#print axioms reflect
#print axioms jump
end R5KWideSeed.Frozen
