import Pool

/-! A translated five-row block, with the starred spike still visible to its last row. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Further
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked More
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j n : ℕ} {C D : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}

def slab (u : ℕ) := Next.resetRows u ++ lead (u+1) (u+2) (u+4)
def front (V : Diagram) := V ++ [⟨1,[0,1,V.length+1],[]⟩]
def stem (u : ℕ) := spike 0 1 u (u+2)
def sprout (V : Diagram) := V ++ slab V.length

theorem open_slab (V : Diagram) : sprout V = front V ++ stem V.length ++ lead (V.length+1) (V.length+2) (V.length+4) := by
  rw [sprout,slab,front,List.append_assoc,List.append_assoc];rfl

theorem stem_ne (u : ℕ) : stem u ≠ [] := by simp [stem,spike]

def joint (p : Path IBLP.D (sprout V)) := socket (front V) (stem V.length)
  (by rw [open_slab] at p;exact (sound030.ofPath (p.trans (Path.append _ _))).rows) (stem_ne _)

theorem joint_eq (p : Path IBLP.D (sprout V)) (Y : Diagram) :
    (joint p).join Y = V ++ body 0 1 V.length [Y] := by
  rw [joint,Forest.join_eq,body,←List.append_assoc]
  simp only [front,List.length_append,List.length_singleton,body,span,stem,More.pin]

theorem sprout_op (p : Path IBLP.D (sprout V)) (i : ℕ) : op (sprout V) (i+2) = (joint p).rep (i+2) := by
  have h : Forest.Head (V.length+1) ((front V).length+1) (front V ++ stem V.length).length
      (lead (V.length+1) (V.length+2) (V.length+4)) := by
    rw [List.length_append,show (stem V.length).length=3 by rfl,
      show (front V).length=V.length+1 by simp [front]]
    exact .triple _ _ _ (by omega)
  rw [open_slab]
  exact Forest.head_op h (stem_ne _) _ ((open_slab V) ▸ p) i

theorem sprout_rank (p : Path IBLP.D (sprout V)) : R (sprout V) = ⨆ i, R ((joint p).rep (i+2)) := by
  rw [expand_lim (sound030.ofPath p) (by rw [open_slab,lead,lastLine];exact Nat.zero_lt_succ _)]
  exact iSup_congr fun i => congrArg IBLP.Shift.R (sprout_op p i)

theorem joint_path (p : Path IBLP.D (sprout V)) (i : ℕ) : Path IBLP.D ((joint p).rep i) := by
  match i with
  | 0 => exact Path.ofPrefix List.nil_prefix
  | 1 =>
    rw [Link.rep_next,show (joint p).rep 0 = [] by rfl,Link.join_empty]
    change Path IBLP.D (front V ++ stem V.length)
    rw [open_slab] at p;exact p.trans (Path.append _ _)
  | i+2 => rw [←sprout_op];exact p.next _ ((sound030.ofPath p).always _)

theorem Pool.joint_rep [IsWellOrder ℕ L] (o : Inner W k q ρ δ j n) (e : W.edge n x z)
    (v : 0 < V.length) (a : Pool W C j x (R V)) (p : Path IBLP.D (sprout V)) (i : ℕ) :
    Pool W C j x (R ((joint p).rep i)) := by
  induction i with
  | zero =>
    rw [show (joint p).rep 0=[] by rfl,rank_empty]
    exact fun _ _ => ⟨∅,by simp [All],by simp [Below],.zero⟩
  | succ i ih =>
    have r := joint_path p (i+1)
    rw [Link.rep_next,joint_eq] at r ⊢
    refine a.bundle o e v ?_ ?_ (by simp) r
    · rw [More.mass,More.mass,zero_add];exact ih.power e o.step
    simp only [ValidTail,List.forall_mem_singleton];exact joint_path p i

#print axioms open_slab
#print axioms joint_eq
#print axioms sprout_op
#print axioms sprout_rank
#print axioms joint_path
#print axioms Pool.joint_rep
end
end OrdinalBridge.TbmsLower.Higher.Multi.Further
