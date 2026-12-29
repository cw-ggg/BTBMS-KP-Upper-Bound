import R5TbmsReopen

/-! A literal two-period row after the crown. Its children are genuine nested
    socket iterations rather than shifted copies of the twelve rows. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open scoped Ordinal
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def aboveCap := Grove.point ++ [⟨2,[0,1,5,17],[]⟩]
def word := [2,0,2,0,0,2,0,0,0] ++ List.replicate 13 1

theorem above_word : run op Further.upper word = aboveCap := by
  rw [Further.upper_eq,aboveCap,Grove.point_eq,Grove.bud,Grove.front,Grove.pre,Further.middle_eq];cbv

theorem above_path : Path IBLP.D aboveCap := by
  rw [←above_word];exact below_run Further.upper_path _

theorem above_run : Reopen (R four) crownRoot ⟨5,[]⟩ 17 aboveCap := by
  have a : Reopen (R four) crownRoot blank 0 four := .seed Further.four_path (by decide) le_rfl
  have b : Reopen (R four) crownRoot ⟨5,[]⟩ 5 Grove.point := by
    rw [←one_point,seq_succ];exact a.init
  have c := b.next (.inl (.pair _ _ (by decide)))
  rw [show Grove.point.length = 16 by rw [←one_point,seq,series_len];rfl] at c
  exact c

theorem above_bound : R aboveCap < endpoint 1 :=
  above_run.bound (n:=1) le_rfl ((YNext.one.trans_le Tower.bms_bound).trans_lt (stage_lt le_rfl))
    reusable_packet above_path

theorem point_eq : Grove.point = four ++ block := by rw [←one_point,seq,series_one]

def port := socket four block (point_eq ▸ (sound030.ofPath Grove.point_path).rows) (by decide)

theorem above_op (i : ℕ) : op aboveCap (i+2) = port.rep (i+2) := by
  have p := above_path
  rw [aboveCap,point_eq] at p ⊢
  exact Forest.head_op (.pair 5 16) (by decide) (point_eq ▸ (sound030.ofPath Grove.point_path).rows) p i

theorem above_rank : R aboveCap = ⨆ i, R (port.rep (i+2)) := by
  rw [expand_lim (sound030.ofPath above_path) (by rw [aboveCap,lastLine];decide)]
  simp_rw [above_op]

theorem cap_one : op aboveCap 1 = cap := by
  rw [aboveCap,point_eq];cbv

theorem cap_above : R cap < R aboveCap := by
  rw [←cap_one];exact step_lt (sound030.ofPath above_path) ⟨by simp [aboveCap],1,rfl⟩

theorem above_upper : R aboveCap < R Further.upper := by
  have w := sound030.ofPath Further.upper_path
  have p : Path Further.upper aboveCap := w.paths.mp ⟨word,above_word⟩
  exact des_lt w ((pathCases p).resolve_left (by rw [Further.upper_eq,aboveCap,point_eq];decide))

theorem socket_chain : R Grove.point < R cap ∧ R cap < R aboveCap ∧ R aboveCap < R Further.upper ∧
    R Further.upper < R Next.Twin.first ∧ R aboveCap < endpoint 1 ∧ endpoint 1 < Tower.rank 2 ∧
    Tower.rank 2 < type Before :=
  ⟨point_cap,cap_above,above_upper,Further.upper_first,above_bound,endpoint_lt 1,
    (Tower.below _).trans_eq native_delta.symm⟩

theorem literal_socket : let F := fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0]
    let A := run op F ([0,1,2,1,2,1,2,1,2,0,2,0,0,2,0,0,0] ++ List.replicate 13 1)
    R cap < R A ∧ R A < R F ∧ R A < endpoint 1 ∧ endpoint 1 < Tower.rank 2 ∧
    Tower.rank 2 < type Before ∧ (∀ i, op A (i+2) = port.rep (i+2)) ∧
    R A = ⨆ i, R (port.rep (i+2)) := by
  have a := cap_above
  have b := above_upper.trans Further.upper_first
  have c := above_bound
  have d := above_op
  have e := above_rank
  rw [←above_word] at a b c d e
  rw [←Further.Ferry.first_address] at b
  exact ⟨a,b,c,endpoint_lt 1,chain.2.2.2.2.2,d,e⟩

#print axioms above_bound
#print axioms socket_chain
#print axioms literal_socket
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
