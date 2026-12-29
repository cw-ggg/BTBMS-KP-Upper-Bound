import OrdinalBridge.Cap.FruitBudget

set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.More
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F H : Key} {d c : ℕ}
variable {β i : Ordinal.{0}} {D : Trail}

theorem mass_repeat (D : Trail) (Y : Diagram) (n : ℕ) :
    mass (List.replicate n Y ++ D) = mass D + ω ^ R Y * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.cons_append,mass,ih,Nat.cast_succ,mul_add_one,add_assoc]

theorem decorated_step (l : V.length=u) (ab : a<b) (bu : b≤u) (py : Path IBLP.D Y) (ny : Y ≠ [])
    (p : Path IBLP.D (V ++ body a b u (Y::D))) (n : ℕ) :
    0 < (active (V ++ body a b u (Y::D))).pivot ∧
    ∃ N, op (V ++ body a b u (Y::D)) (n+2) = V ++ body a b u (List.replicate (N+1) (op Y (n+2)) ++ D) := by
  have len : (V ++ body a b u D).length=u+span D := by rw [List.length_append,l,body_len]
  rw [body,←List.append_assoc,←len] at p ⊢
  obtain ⟨pos,N,en⟩ := Forest.tail_step (by simp [spike]) py ny p n
  rw [len,body_series _ _ _ _ l ab bu] at en
  exact ⟨pos,N,by rw [len];exact en⟩

theorem active_pos (l : V.length=u) (ab : a<b) (bu : b≤u) (v : ValidTail D) (ne : D ≠ [])
    (p : Path IBLP.D (V ++ body a b u D)) : 0 < (active (V ++ body a b u D)).pivot := by
  cases D with
  | nil => contradiction
  | cons Y D =>
    by_cases ny : Y = []
    · subst Y;rw [body_empty,←List.append_assoc,lastLine];exact Nat.zero_lt_succ _
    exact (decorated_step l ab bu (v _ (List.mem_cons_self ..)) ny p 0).1

theorem Carry.child (r : ScalePair L q ρ δ) (idx : Index W δ.high z J (mass D)) (gz : All W C (Insert.insert z J))
    (s : Carry δ W k q ρ C x z m t V) (ent : Entry m t a b V.length o)
    (ab : a<b) (bu : b≤V.length) (val : ValidTail D ∧ D ≠ [])
    (p : Path IBLP.D (V ++ body a b V.length D)) (n : ℕ) :
    ∃ o t, Carry δ W k q ρ C x z o t (op (V ++ body a b V.length D) (n+2)) := by
  obtain ⟨valid,ne⟩ := val
  cases D with
  | nil => contradiction
  | cons Y D =>
    have vd : ValidTail D := fun _ h => valid _ (List.mem_cons_of_mem _ h)
    by_cases ny : Y = []
    · subst Y
      have lt : mass D < mass ([]::D) := by rw [mass,rank_empty,opow_zero];exact Order.lt_succ _
      rw [bundle_op rfl ab bu vd p]
      obtain ⟨_,d⟩ := s.bare r idx gz rfl ent vd lt
      exact d.runs r idx gz (by rw [List.length_append,bare_len];unfold pin;omega) vd lt (n+1)
    have py := valid _ (List.mem_cons_self ..)
    obtain ⟨_,N,en⟩ := decorated_step rfl ab bu py ny p n
    rw [en]
    refine ⟨_,_,s.start r idx gz ent ?_ ?_⟩
    · intro T h
      rcases List.mem_append.mp h with h|h
      · obtain rfl := (List.mem_replicate.mp h).2
        exact py.next _ ((sound030.ofPath py).always _)
      exact vd _ h
    rw [mass_repeat,mass]
    exact (add_lt_add_iff_left _).mpr (opow_mul_lt_opow (natCast_lt_omega0 _) (step_lt (sound030.ofPath py) ⟨ny,_,rfl⟩))

#print axioms decorated_step
#print axioms Carry.child
end
end OrdinalBridge.TbmsLower.Higher.Multi.More
