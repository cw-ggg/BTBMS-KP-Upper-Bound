import R5TbmsIterate

/-! A literal return below F copying the twelve rows of Grove.point above four.
    Each copy closes a new local crown over the entire previous diagram. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def packet (u : ℕ) : Diagram := [
  ⟨1,[0,1,u+1],[]⟩,
  ⟨2,[0,1,u+1,u+2],[]⟩,
  ⟨3,[0,1,u+1,u+2,u+3],[]⟩,
  ⟨3,[0,1,u+1,u+2,u+3,u+4],[u+3]⟩,
  ⟨3,[0,1,u+1,u+2,u+5],[]⟩,
  ⟨2,[0,1,u+1,u+6],[]⟩,
  ⟨3,[0,1,u+1,u+6,u+7],[]⟩,
  ⟨1,[u+6,u+7,u+8],[]⟩,
  ⟨2,[u+6,u+7,u+8,u+9],[]⟩,
  ⟨3,[u+6,u+7,u+8,u+9,u+10],[]⟩,
  ⟨3,[u+6,u+7,u+8,u+9,u+10,u+11],[u+10]⟩,
  ⟨3,[0,1,u+1,u+9,u+12],[]⟩]

def start (V : Diagram) := Further.sprout V ++ [⟨2,[0,1,V.length+1,V.length+6],[]⟩]
def topRows (V : Diagram) := start V ++ lead (V.length+1) (V.length+6) (V.length+6)

theorem top_len (V : Diagram) : (start V).length = V.length+6 := by
  rw [start,Further.sprout,List.length_append,List.length_append];rfl

theorem new_crown (V : Diagram) : V ++ packet V.length =
    Grove.crownAt (topRows V) (V.length+6) (V.length+7) (V.length+1) [] := by
  simp only [Grove.crownAt,Grove.budAt,Grove.trunk,Grove.sprig,More.body,topRows,start,
    Further.sprout,List.length_append,List.append_assoc];rfl
theorem step_crown {V : Diagram} (ne : 0 < V.length) (p : Path IBLP.D (V ++ packet V.length)) :
    Grove.Crowned (R V) (V ++ packet V.length) := by
  have a : Grove.Run (R V) Nested.blank 0 V :=
    .seed (p.trans (Path.append ..)) ne le_rfl
  have b : Grove.Run (R V) ⟨V.length+1,[]⟩ (V.length+6) (start V) := by
    have r := a.init.next (.inl (.pair _ _ (Nat.zero_lt_succ _)))
    rw [show (Further.sprout V).length = V.length+5 by rw [Further.sprout,List.length_append];rfl] at r
    exact r
  have c := b.next (.inl (.triple _ _ _ (by simp)))
  rw [top_len] at c
  rw [new_crown] at p ⊢
  exact .close c (.localAt _ (Sub.refl _)) (by simp [More.ValidTail]) (by simp) p

def block := packet 4
def seq (i : ℕ) := series four block i
def cap := latch four block

theorem seq_succ (i : ℕ) : seq (i+1) = seq i ++ packet (seq i).length := by
  rw [seq,series,seq,tile,series_len]
  apply congrArg (_ ++ ·)
  change List.map (pushLine (TR.slide 5 12 i)) (packet 4) = packet (4+i*12)
  have high (j : ℕ) (h : 0 < j) : TR.slide 5 12 i (4+j) = 4+i*12+j := by
    rw [TR.slide,if_neg (by omega)];omega
  simp only [packet,pushLine,List.map_cons,List.map_nil,show TR.slide 5 12 i 0 = 0 by rfl,
    show TR.slide 5 12 i 1 = 1 by rfl,high 1 (by decide),high 2 (by decide),high 3 (by decide),
    high 4 (by decide),high 5 (by decide),high 6 (by decide),high 7 (by decide),high 8 (by decide),
    high 9 (by decide),high 10 (by decide),high 11 (by decide),high 12 (by decide)]

theorem one_point : seq 1 = Grove.point := by
  rw [seq_succ,Grove.point_eq,Grove.bud,Grove.front,Grove.pre,Further.middle_eq];rfl

def suffix := [2,0,2,0,0,2,0,0,0] ++ List.replicate 14 1

theorem literal_cap : run op Further.upper suffix = cap := by
  rw [Further.upper_eq];cbv

theorem cap_path : Path IBLP.D cap := by
  rw [←literal_cap];exact below_run Further.upper_path _

theorem seq_op (i : ℕ) : op cap (i+2) = seq (i+2) := full_latch cap_path i

theorem seq_path (i : ℕ) : Path IBLP.D (seq i) := by
  match i with
  | 0 => exact Further.four_path
  | 1 => rw [one_point];exact Grove.point_path
  | i+2 => rw [←seq_op];exact cap_path.next _ ((sound030.ofPath cap_path).always _)

theorem seq_depth (i : ℕ) : Depth i (R (seq i)) := by
  induction i with
  | zero => exact .seed
  | succ i ih =>
    have p := seq_path (i+1)
    rw [seq_succ] at p ⊢
    exact ih.crown (step_crown (by rw [seq,series_len];exact Nat.add_pos_left (by decide) _) p)

theorem seq_strict : StrictMono (fun i => R (seq i)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h := sound030.ofPath (seq_path (i+1))
  rw [seq_succ] at h ⊢
  exact proper_lt h (List.prefix_append ..) (by simp [packet])

theorem cap_rank : R cap = ⨆ i, R (seq (i+2)) := by
  rw [expand_lim (sound030.ofPath cap_path) (latch_pos _ _)]
  simp_rw [seq_op]

theorem cap_bound : R cap ≤ endpoint 1 := by
  rw [cap_rank]
  exact Ordinal.iSup_le_iff.mpr fun i => (seq_depth (i+2)).bound.le

theorem cap_upper : R cap < R Further.upper := by
  have w := sound030.ofPath Further.upper_path
  have p : Path Further.upper cap := w.paths.mp ⟨suffix,literal_cap⟩
  exact des_lt w ((pathCases p).resolve_left (by rw [Further.upper_eq];decide))

theorem point_cap : R Grove.point < R cap := by
  rw [←one_point,cap_rank]
  exact (seq_strict (show 1 < 0+2 by decide)).trans_le (Ordinal.le_iSup _ 0)

theorem chain : R Grove.point < R cap ∧ R cap < R Further.upper ∧ R Further.upper < R Next.Twin.first ∧
    R cap ≤ endpoint 1 ∧ endpoint 1 < Tower.rank 2 ∧ Tower.rank 2 < type Before :=
  ⟨point_cap,cap_upper,Further.upper_first,cap_bound,endpoint_lt 1,(Tower.below _).trans_eq native_delta.symm⟩

theorem literal : let F := fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0]
                  let C := run op F ([0,1,2,1,2,1,2,1,2,0,2,0,0,2,0,0,0] ++ List.replicate 14 1)
                  R Grove.point < R C ∧ R C < R F ∧ R C ≤ endpoint 1 ∧ endpoint 1 < Tower.rank 2 ∧
                  Tower.rank 2 < type Before ∧ (∀ i, op C (i+2) = seq (i+2)) ∧
                  R C = ⨆ i, R (seq (i+2)) := by
  change R Grove.point < R (run op Further.upper suffix) ∧ _
  have b := point_cap
  have c := cap_upper.trans Further.upper_first
  have d := cap_bound
  have e := seq_op
  have f := cap_rank
  rw [←literal_cap] at b c d e f
  rw [←Further.Ferry.first_address] at c
  exact ⟨b,c,d,endpoint_lt 1,chain.2.2.2.2.2,e,f⟩

#print axioms step_crown
#print axioms seq_depth
#print axioms seq_strict
#print axioms cap_rank
#print axioms literal_cap
#print axioms chain
#print axioms literal
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
