import R5NewPositionForest
import R5TriLowerLimit

/-! 反复使用同一首点，每轮开启新的局部星行并在新星行的第二点回接。 -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open Further (Pool)
open scoped Ordinal
noncomputable section
variable {G : Next.Root} {V : Diagram}

def sector (h u : ℕ) : Diagram := [
  ⟨2,[0,1,h,u+1],[]⟩,⟨3,[0,1,h,u+1,u+2],[]⟩,
  ⟨1,[u+1,u+2,u+3],[]⟩,⟨2,[u+1,u+2,u+3,u+4],[]⟩,
  ⟨3,[u+1,u+2,u+3,u+4,u+5],[]⟩,⟨3,[u+1,u+2,u+3,u+4,u+5,u+6],[u+5]⟩,
  ⟨3,[0,1,h,u+4,u+7],[]⟩]

theorem sector_move {f : ℕ → ℕ} {u n h : ℕ} (z : f 0 = 0) (o : f 1 = 1)
    (l : ∀ i, u < i → f i = i+n) :
    (sector h u).map (pushLine f) = sector (f h) (u+n) := by
  have m (i : ℕ) (p : 0 < i) : f (u+i) = u+n+i := by rw [l _ (by omega)];omega
  simp only [sector,List.map_cons,List.map_nil,pushLine,z,o,m 1 (by decide),m 2 (by decide),
    m 3 (by decide),m 4 (by decide),m 5 (by decide),m 6 (by decide),m 7 (by decide)]

def grow (G : Next.Root) : Next.Root where
  body u := G.body u ++ sector (u+1) (u+(G.body u).length)
  nz := by simp [sector]
  move := by
    intro u n f l
    have sz : (G.body (u+n)).length = (G.body u).length := by rw [←G.move l,List.length_map]
    rw [List.map_append,G.move l,sector_move (n:=n) l.zero l.one (fun _ h => l.high _ (by omega)),
      l.next,sz,show u+(G.body u).length+n=u+n+(G.body u).length by omega]

def front (G : Next.Root) (V : Diagram) := V ++ G.body V.length
def prim (G : Next.Root) (V : Diagram) := front G V ++
  [⟨2,[0,1,V.length+1,(front G V).length+1],[]⟩,⟨3,[0,1,V.length+1,(front G V).length+1,(front G V).length+2],[]⟩]

theorem as_crown (G : Next.Root) (V : Diagram) :
    V ++ (grow G).body V.length = Grove.crownAt (prim G V) ((front G V).length+1)
      ((front G V).length+2) (V.length+1) [] := by
  simp only [Grove.crownAt,Grove.budAt,Grove.sprig,Grove.trunk,More.body,prim,front,
    List.length_append,grow,List.append_assoc];rfl

variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {w x : X} {k q j n : ℕ} {C : Env X}
  {ρ : ℕ → ℕ} {δ : More.Bands} [IsWellOrder ℕ L]

theorem joint_pool (s : More.Setup W k q ρ δ j n) (fund : Next.Fund G W k q)
    (e : W.edge n w x) (v : 0 < V.length) (b : Pool W C j w (R V))
    (p : Path IBLP.D (Grove.crownAt (prim G V) ((front G V).length+1) ((front G V).length+2) (V.length+1) []))
    (i : ℕ) : Pool W C j w (R ((Grove.joint p).rep i)) := by
  induction i with
  | zero => rw [show (Grove.joint p).rep 0 = [] from rfl,rank_empty];exact R5Tbms.pool_zero
  | succ i ih =>
    have a := Grove.joint_reach p (i+1)
    rw [Link.rep_next,Grove.join_eq] at a ⊢
    intro D g
    have u := ((Board.pool_seed s e b v g).init s e fund g.1).more s e g.1
      (.inl (.pair _ _ (Nat.zero_lt_succ _)))
    have len : V.length+1 < (front G V).length+1 := by
      have := List.length_pos_iff.mpr (G.nz V.length)
      rw [front,List.length_append];omega
    have r := u.more s e g.1 (.inl (.triple _ _ _ len))
    have z : Board w δ W k q ρ j D ((⟨V.length+1,[]⟩ : Key).add ((front G V).length+1)
        ((front G V).length+2) ((front G V).length+2)) ((front G V).length+2) (prim G V) := by
      simp only [List.length_append,List.length_singleton,List.append_assoc] at r
      simp only [prim,front,List.length_append,List.append_assoc]
      exact r
    have good : More.ValidTail [(Grove.joint p).rep i] := by
      simpa only [More.ValidTail,List.forall_mem_singleton] using Grove.joint_reach p i
    have pay : Pool W C j w (More.mass [(Grove.joint p).rep i]) := by
      rw [More.mass,More.mass,zero_add];exact ih.power e s.step
    exact (z.pool_bundle s e g (.localAt _ (Sub.refl _)) good (by simp) pay).close s e g.1 a

theorem fund_grow (s : More.Setup W k q ρ δ j n) (fund : Next.Fund G W k q) :
    Next.Fund (grow G) W j n := by
  intro x z y S V v st low e _ b p
  rw [as_crown] at p ⊢
  rw [expand_lim (sound030.ofPath p) (by rw [Grove.crownAt,lead,lastLine];exact Nat.zero_lt_succ _)]
  refine (Further.pool_limit st low b e _ ?_).mono (Finset.insert_subset_insert _
    (Finset.insert_subset (by simp) Finset.subset_union_left))
  intro a y C ay paid i
  rw [Grove.crown_op p]
  exact joint_pool s fund ay v paid p (i+2)

#print axioms fund_grow
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
