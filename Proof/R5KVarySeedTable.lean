import R5KVarySeedTicket
set_option autoImplicit false
noncomputable section
namespace R5KVarySeed.Game
open R5KLowerRestart R5KLowerRestart.FairRun R5KLowerGap BTBMS
variable {u v : X} {q : Key} {a : Ticket}

/-- The internal witnesses may have mutually different supports. An endpoint
request additionally needs a comparison with the chosen control witness. -/
theorem table (e : a.Live q u v) (S : Finset X) (l : ∀ x ∈ S, x < v) (I : Finset Key)
    (req : X → Key → Prop)
    (ends : ∀ x p, req x p → ∃ d : Ticket, d.Live p x v ∧
       route.Cheaper (cost d.label p) (cost a.label q)) :
    ∃ f : X → X, StrictMonoOn f S ∧ (∀ x ∈ S, f x < u) ∧ (∀ x ∈ S, x < u → f x = x) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ i ∈ I, Paid i x y → Paid i (f x) (f y)) ∧
      (∀ x ∈ S, ∀ i ∈ I, req x i → Paid i (f x) u) := by
  classical
  letI : Nonempty Ticket := ⟨⟨0,fun _ => u⟩⟩
  choose! w hw using (show ∀ x y p, Paid p x y → ∃ d : Ticket, d.Live p x y from fun _ _ _ k => k)
  choose! d hd using ends
  let A := (S ×ˢ S ×ˢ I).filter fun k => Paid k.2.2 k.1 k.2.1
  let B := (S ×ˢ I).filter fun k => req k.1 k.2
  let L := fun k : X × X × Key => (w k.1 k.2.1 k.2.2).names
  let R := fun k : X × Key => (d k.1 k.2).names
  let T := S ∪ (A.biUnion L ∪ B.biUnion R)
  have sub : S ⊆ T := Finset.subset_union_left
  have low : ∀ x ∈ T.toList, x < v := by
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_toList.mp hx) with m | m
    · exact l _ m
    rcases Finset.mem_union.mp m with m | m
    · obtain ⟨k,m,n⟩ := Finset.mem_biUnion.mp m
      obtain ⟨p,r⟩ := Finset.mem_filter.mp m
      exact ((hw _ _ _ r).early x n).trans (l _ (Finset.mem_product.mp p).1)
    obtain ⟨k,m,n⟩ := Finset.mem_biUnion.mp m
    obtain ⟨p,r⟩ := Finset.mem_filter.mp m
    exact ((hd _ _ r).1.early x n).trans (l _ (Finset.mem_product.mp p).1)
  let left := fun k : X × X × Key => (k.1,k.2.1,cost (w k.1 k.2.1 k.2.2).label k.2.2)
  let last := fun k : X × Key => (k.1,cost (d k.1 k.2).label k.2)
  have iok : ∀ t ∈ A.toList.map left, route.Edge t.1 t.2.1 t.2.2 ∧ t.2.1 < v := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    simp only [A,Finset.mem_toList,Finset.mem_filter,Finset.mem_product] at hk
    exact ⟨(hw _ _ _ hk.2).2.2,l _ hk.1.2.1⟩
  have eok : ∀ t ∈ B.toList.map last, route.Edge t.1 v t.2 ∧ route.Cheaper t.2 (cost a.label q) := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    have h := hd _ _ (Finset.mem_filter.mp (Finset.mem_toList.mp hk)).2
    exact ⟨h.1.2.2,h.2⟩
  obtain ⟨f,r⟩ := Route.batch fair e.2.2 T.toList low _ iok _ eok
  have m : StrictMonoOn f T := fun _ hx _ hy =>
    r.mono _ (Finset.mem_toList.mpr hx) _ (Finset.mem_toList.mpr hy)
  refine ⟨f,fun _ hx _ hy => m (sub hx) (sub hy),
    fun x hx => r.below x (Finset.mem_toList.mpr (sub hx)),
    fun x hx => r.fixed x (Finset.mem_toList.mpr (sub hx)),?_,?_⟩
  · intro x hx y hy i hi h
    have z : (x,y,i) ∈ A := by simp [A,hx,hy,hi,h]
    exact (hw _ _ _ h).copy m (sub hx)
      (fun _ k => Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨_,z,k⟩)))
      (r.edges (left (x,y,i)) (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr z,rfl⟩))
  intro x hx i hi h
  have z : (x,i) ∈ B := by simp [B,hx,hi,h]
  exact (hd _ _ h).1.copy m (sub hx)
    (fun _ k => Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨_,z,k⟩)))
    (r.terminal (last (x,i)) (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr z,rfl⟩))

theorem closedTable {n : ℕ} (e : Paid q u v) (h : J n ≤ q) (S : Finset X)
    (l : ∀ x ∈ S, x < v) (I : Finset Key) :
    ∃ f : X → X, StrictMonoOn f S ∧ (∀ x ∈ S, f x < u) ∧ (∀ x ∈ S, x < u → f x = x) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ i ∈ I, Paid i x y → Paid i (f x) (f y)) ∧
      (∀ x ∈ S, ∀ i ∈ I, i < J n → Paid i x v → Paid i (f x) u) := by
  obtain ⟨a,g⟩ := rungPay e h
  have endOk : ∀ x i, i < J n ∧ Paid i x v → ∃ d : Ticket, d.Live i x v ∧
      route.Cheaper (cost d.label i) (cost a.label (J n)) := by
    rintro x i ⟨lo,d,b,s,p⟩
    refine ⟨d,⟨b,s,p⟩,?_⟩
    rw [cost_J,← cost_J d.label]
    exact b.cheap s ((closed_J _).mono (Nat.zero_le _)) lo
  obtain ⟨f,m,w,r,t,k⟩ := table g S l I (fun x i => i < J n ∧ Paid i x v) endOk
  exact ⟨f,m,w,r,t,fun x hx i hi lo b => k x hx i hi ⟨lo,b⟩⟩

#print axioms closedTable
end R5KVarySeed.Game
