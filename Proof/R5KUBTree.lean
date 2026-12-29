import R5KUBHeight

/-! 与宿主同步。每个请求可在新边上另取计算证书，不要求可计算的逐点排名。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace R5KUB
open OneY.PairPTO OneY.PairPTO.ACA Calibration Ordinal R5KFullRoute
open R5KClosure (tree valid len digit lab cert right_pr left_pr)
open R5KUniformSource (host)
open Nat.Partrec (Code)
open scoped Classical

variable {r s : ACA.Rel} {k : ℕ}

theorem Tall.lift (t : Tall r) (f : ℕ → ℕ) (u : Function.Surjective f)
    (p : ∀ i a, r a (f i) → ∃ j, f j = a ∧ s j i) : Tall s := by
  obtain ⟨C,all,step⟩ := t
  refine ⟨fun i b => C (f i) b,?_,?_⟩
  · intro b l
    obtain ⟨x,h⟩ := all _ l
    obtain ⟨i,rfl⟩ := u x
    exact ⟨_,h⟩
  intro i b h a l
  obtain ⟨x,e,d⟩ := step _ _ h a l
  obtain ⟨j,rfl,w⟩ := p _ _ e
  exact ⟨j,w,d⟩

def timed (k : ℕ) (i j : ℕ) := Code.evaln i.unpair.2 (Denumerable.ofNat Code k)
  (Nat.pair (lab i) (lab j)) = some 1

theorem timed_pr (k : ℕ) : PrimrecRel (timed k) := standard_test.comp
  (((Primrec.const k).pair ((left_pr Primrec.fst).pair (left_pr Primrec.snd))).pair
    (right_pr Primrec.fst))

theorem Tall.timed (h : Tall (standard k)) : Tall (R5KUB.timed k) := by
  apply h.lift lab (fun i => ⟨Nat.pair i 0,by simp [lab]⟩)
  rintro i a ⟨m,e⟩
  exact ⟨Nat.pair a m,by simp [lab],by simpa [R5KUB.timed,lab] using e⟩

def together (r : ACA.Rel) (i j : ℕ) := cert host.full i j ∧
  r i.unpair.2.unpair.2 j.unpair.2.unpair.2

theorem together_pr (d : PrimrecRel r) : PrimrecRel (together r) :=
  (R5KClosure.cert_pr host.full).and (d.comp (right_pr (right_pr Primrec.fst))
    (right_pr (right_pr Primrec.snd)))

theorem host_tall : Tall host.full.lt := by
  by_contra e
  exact ((small_order host.full.wo).mp (small_of_not_tall e)).not_ge
    (R5KUniformSource.height.ge.trans host.bound)

theorem Tall.together (h : Tall r) : Tall (R5KUB.together r) := by
  let f (i : ℕ) := Nat.pair (lab i) i.unpair.2.unpair.2
  apply (host_tall.tensor h).lift f
  · exact fun i => ⟨Nat.pair (lab i) (Nat.pair 0 i.unpair.2),by simp [f,lab]⟩
  intro i a e
  simp only [R5KUB.tensor,f,Nat.unpair_pair] at e
  have l : standard (indexOf host.full.index) (lab a) (lab i) := by
    rw [standard_order]; exact e.1
  rw [standard_index] at l
  obtain ⟨m,u⟩ := l
  refine ⟨Nat.pair (lab a) (Nat.pair m a.unpair.2),by simp [f,lab],?_⟩
  simpa [R5KUB.together,cert,lab] using And.intro u e.2

theorem Tall.tree (h : Tall r) : Tall (R5KClosure.tree r) := by
  obtain ⟨C,all,step⟩ := h
  refine ⟨fun x b => valid r x ∧ ∃ i, len x = i+1 ∧ C (digit x i) b,?_,?_⟩
  · intro b l
    obtain ⟨a,h⟩ := all b l
    have z : len 0 = 0 := rfl
    obtain ⟨y,_,e,u,d⟩ := R5KClosure.append (E:=r) (x:=0) (a:=a)
      (by intro i k; omega) (by intro i k; omega)
    exact ⟨y,d,_,e,u.symm ▸ h⟩
  rintro x b ⟨d,i,e,v⟩ a k
  obtain ⟨j,l,w⟩ := step _ _ v a k
  obtain ⟨y,s,t,u,q⟩ := R5KClosure.append d (a:=j) (fun n m => by rwa [show n = i by omega])
  exact ⟨y,.inr ⟨q,d,.inr ⟨s.2,.inl (by omega)⟩⟩,q,_,t,u.symm ▸ w⟩

end R5KUB
