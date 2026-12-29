import GrovePoint

/-! Uniform bound when the last global control points into a packet, even after earlier decorations. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Grove
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open More (Trail Entry ValidTail body spike)
open scoped Ordinal
noncomputable section
variable {α : Ordinal.{0}} {V : Diagram} {m o : Key} {t a b h : ℕ} {P : Trail}

def trunk (V : Diagram) (a b : ℕ) (P : Trail) := V ++ body a b V.length P
def sprig (V : Diagram) (a b : ℕ) (P : Trail) := spike a b V.length (More.pin V.length P)
def budAt (V : Diagram) (a b : ℕ) (P : Trail) := trunk V a b P ++ sprig V a b P
def crownAt (V : Diagram) (a b h : ℕ) (P : Trail) := budAt V a b P ++
  lead h ((trunk V a b P).length+1) (budAt V a b P).length

theorem bud_reach (p : Path IBLP.D (crownAt V a b h P)) : Path IBLP.D (trunk V a b P ++ sprig V a b P) :=
  p.trans (Path.append ..)

theorem sprig_ne : sprig V a b P ≠ [] := by simp [sprig,spike]

def joint (p : Path IBLP.D (crownAt V a b h P)) := socket (trunk V a b P) (sprig V a b P)
  (sound030.ofPath (bud_reach p)).rows sprig_ne

theorem join_eq (p : Path IBLP.D (crownAt V a b h P)) (Y : Diagram) :
    (joint p).join Y = V ++ body a b V.length (Y::P) := by
  rw [joint,Forest.join_eq,body,←List.append_assoc,trunk,List.length_append,More.body_len];rfl

theorem crown_op (p : Path IBLP.D (crownAt V a b h P)) (i : ℕ) :
    op (crownAt V a b h P) (i+2) = (joint p).rep (i+2) :=
  Forest.head_op (.triple h _ _ (Nat.zero_lt_succ _)) sprig_ne
    (sound030.ofPath (bud_reach p)).rows p i

theorem joint_reach (p : Path IBLP.D (crownAt V a b h P)) (i : ℕ) : Path IBLP.D ((joint p).rep i) := by
  match i with
  | 0 => exact Path.ofPrefix List.nil_prefix
  | 1 => rw [Link.rep_next,show (joint p).rep 0=[] by rfl,Link.join_empty];exact bud_reach p
  | i+2 => rw [←crown_op];exact p.next _ ((sound030.ofPath p).always _)

theorem joint_built (p : Path IBLP.D (crownAt V a b h P)) (r : Run α m t V)
    (e : Entry m t a b V.length o) (v : ValidTail P) (g : ∀ Y ∈ P, Y ≠ [] → Built α Y) (i : ℕ) :
    Built α ((joint p).rep (i+1)) := by
  have step (j : ℕ) (w : (joint p).rep j ≠ [] → Built α ((joint p).rep j)) :
      Built α ((joint p).rep (j+1)) := by
    refine ⟨joint_reach p _,?_⟩
    rw [Link.rep_next,join_eq]
    refine ⟨_,_,r.bundle e (List.forall_mem_cons.mpr ⟨joint_reach p _,v⟩) (by simp) ?_⟩
    intro Y hy ny
    have q : Built α Y := by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact w ny
      exact g _ hy ny
    obtain ⟨u,_,_,s⟩ := q
    exact s.restart u u (List.length_pos_iff.mpr ny) le_rfl
  induction i with
  | zero => exact step 0 fun h => (h rfl).elim
  | succ i ih => exact step _ fun _ => ih

inductive Crowned (α : Ordinal.{0}) : Diagram → Prop
  | close {V : Diagram} {m o : Key} {t a b h : ℕ} {P : Trail} : Run α m t V → Entry m t a b V.length o →
      ValidTail P → (∀ Y ∈ P, Y ≠ [] → Built α Y) → Path IBLP.D (crownAt V a b h P) →
      Crowned α (crownAt V a b h P)

theorem crown_uniform (ha : α < type Before) : ∃ n, ∃ β < Tower.rank (n+1),
    (∀ Y, Built α Y → R Y ≤ β) ∧ (∀ Y, Crowned α Y → R Y ≤ β) := by
  obtain ⟨n,β,l,h⟩ := uniform ha
  refine ⟨n,β,l,h,?_⟩
  intro Y c
  cases c with
  | close r e v g p =>
    rw [expand_lim (sound030.ofPath p) (by rw [crownAt,lead,lastLine];exact Nat.zero_lt_succ _)]
    refine Ordinal.iSup_le_iff.mpr fun i => ?_
    rw [crown_op p]
    exact h _ (joint_built p r e v g (i+1))

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem point_crowned : Crowned (R four) point := by
  have eq : point = crownAt pre 10 11 5 [] := by
    rw [point_eq,crownAt,budAt,trunk,sprig,More.body,pre_len,bud,front,piece]
    simp only [List.length_append,pre_len];rfl
  rw [eq];exact .close pre_run (.localAt _ (Sub.refl _)) (by simp [ValidTail]) (by simp) (eq ▸ point_path)

#print axioms join_eq
#print axioms crown_op
#print axioms joint_reach
#print axioms joint_built
#print axioms crown_uniform
#print axioms point_crowned
end
end OrdinalBridge.TbmsLower.Higher.Multi.Grove
