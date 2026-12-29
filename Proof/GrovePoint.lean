import GroveRun

/-! Reopen the global three-period row at the inner pair of a local starred packet. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Grove
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open Further (upper middle upper_eq middle_eq four_path)
open scoped Ordinal
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def point := run op upper [2,0,2,0,0,1]
def pre := middle ++ lead 5 10 10
def front := pre ++ [⟨1,[10,11,12],[]⟩]
def piece := More.spike 10 11 11 13
def bud := front ++ piece

theorem point_eq : point = bud ++ lead 5 13 15 := by
  rw [point,upper_eq,bud,front,pre,middle_eq];cbv

theorem point_path : Path IBLP.D point := below_run Further.upper_path _
theorem pre_len : pre.length=11 := by rw [pre,middle_eq];rfl
theorem bud_path : Path IBLP.D bud := by
  have p := point_path
  rw [point_eq] at p;exact p.trans (Path.append ..)

def port := socket front piece (show Rows (front ++ piece) from (sound030.ofPath bud_path).rows) (by decide)

theorem port_join (Y : Diagram) : port.join Y = pre ++ More.body 10 11 pre.length [Y] := by
  rw [port,Forest.join_eq,More.body,←List.append_assoc,pre_len,front,List.length_append,pre_len];rfl

theorem port_one : port.rep 1 = bud := by
  rw [Link.rep_next,show port.rep 0=[] by rfl,Link.join_empty];rfl

theorem point_op (n : ℕ) : op point (n+2) = port.rep (n+2) := by
  have p := point_path
  rw [point_eq,bud] at p ⊢
  have h : Forest.Head 5 (front.length+1) (front ++ piece).length (lead 5 13 15) := by
    rw [List.length_append,front,List.length_append,pre_len];exact .triple _ _ _ (by decide)
  exact Forest.head_op h (by decide) (sound030.ofPath bud_path).rows p n

theorem port_path (n : ℕ) : Path IBLP.D (port.rep n) := by
  match n with
  | 0 => exact Path.ofPrefix List.nil_prefix
  | 1 => rw [port_one];exact bud_path
  | i+2 => rw [←point_op];exact point_path.next _ ((sound030.ofPath point_path).always _)

def src : Key := ⟨5,[]⟩

theorem pre_run : Run (R four) (src.add 10 11 11) 11 pre := by
  have s : Run (R four) src 10 middle := by
    rw [middle_eq]
    exact Run.next (.init (.seed four_path (by decide) le_rfl)) (.inl (.pair _ _ (by decide)))
  have t := s.next (.inl (.triple _ _ _ (by decide)))
  have l : middle.length=10 := by rw [middle_eq];rfl
  rw [l] at t;exact t

theorem port_built (n : ℕ) : Built (R four) (port.rep (n+1)) := by
  have step (i : ℕ) (w : port.rep i ≠ [] → Run (R four) Nested.blank 0 (port.rep i)) :
      Built (R four) (port.rep (i+1)) := by
    refine ⟨port_path _,?_⟩
    rw [Link.rep_next,port_join]
    exact ⟨_,_,pre_run.bundle (.localAt _ (Sub.refl _)) (by simpa [More.ValidTail] using port_path i)
      (by simp) (by simpa using w)⟩
  induction n with
  | zero => exact step 0 (fun h => (h rfl).elim)
  | succ n ih =>
    obtain ⟨p,_,_,r⟩ := ih
    exact step (n+1) fun h => r.restart p p (List.length_pos_iff.mpr h) le_rfl

theorem point_rank : R point = ⨆ i, R (port.rep (i+2)) := by
  rw [expand_lim (sound030.ofPath point_path) (by rw [point_eq,lead,lastLine];exact Nat.zero_lt_succ _)]
  simp_rw [point_op]

theorem point_stage : ∃ n, ∃ β < Tower.rank (n+1), R point ≤ β ∧ ∀ Y, Built (R four) Y → R Y ≤ β := by
  obtain ⟨n,β,l,h⟩ := uniform (YNext.one.trans_lt strict_bounds.1)
  rw [point_rank]
  exact ⟨n,β,l,Ordinal.iSup_le_iff.mpr fun i => h _ (port_built (i+1)),h⟩

theorem point_lt : R point < type Before := by
  obtain ⟨n,β,l,h,_⟩ := point_stage
  exact ((h.trans_lt l).trans (Tower.below _)).trans_eq native_delta.symm

theorem middle_bud : R middle < R bud := by
  have p := sound030.ofPath bud_path
  rw [bud,front,pre,List.append_assoc,List.append_assoc] at p ⊢
  exact proper_lt p (List.prefix_append ..) (by simp)

theorem bud_point : R bud < R point := by
  have p := sound030.ofPath point_path
  rw [point_eq] at p ⊢
  exact proper_lt p (List.prefix_append ..) (by simp [lead])

theorem point_upper : R point < R upper := by
  have q := sound030.ofPath Further.upper_path
  have p : Path upper point := q.paths.mp ⟨[2,0,2,0,0,1],rfl⟩
  exact des_lt q ((pathCases p).resolve_left (by rw [point_eq,bud,front,pre,middle_eq,upper_eq];decide))

theorem strict_port (n : ℕ) : R (port.rep n) < R (port.rep (n+1)) := by
  have ext (i : ℕ) : port.rep i <+: port.rep (i+1) ∧ (port.rep i).length < (port.rep (i+1)).length := by
    induction i with
    | zero => rw [port_one,bud,front,pre,middle_eq];exact ⟨List.nil_prefix,by decide⟩
    | succ i ih =>
      rw [Link.rep_next port (i+1),Link.rep_next port i]
      constructor
      · suffices ∀ A B, A <+: B → port.join A <+: port.join B from this _ _ ih.1
        rintro A B ⟨U,rfl⟩
        simp only [Link.join,List.map_append,←List.append_assoc];exact List.prefix_append ..
      rw [Link.size,Link.size port (port.join (port.rep i))]
      rw [←Link.rep_next];exact Nat.add_lt_add_left ih.2 _
  exact proper_lt (sound030.ofPath (port_path _)) (ext n).1 (fun h => (ext n).2.ne (congrArg List.length h))

theorem chain : R middle < R bud ∧ R bud < R point ∧ R point < type Before ∧
    R point < R upper ∧ R upper < R Next.Twin.first :=
  ⟨middle_bud,bud_point,point_lt,point_upper,Further.upper_first⟩

theorem literal :
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,1,2,1,2,1,1]) <
      R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,1,2,1,2,1,2,0,2,0,0,0]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,1,2,1,2,1,2,0,2,0,0,0]) <
      R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,1,2,1,2,1,2,0,2,0,0,1]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,1,2,1,2,1,2,0,2,0,0,1]) < type Before := by
  have h : run op upper [2,0,2,0,0,0] = bud := by rw [upper_eq,bud,front,pre,middle_eq];cbv
  have a := middle_bud
  have b := bud_point
  rw [←h] at a b
  exact ⟨a,b,point_lt⟩

#print axioms point_eq
#print axioms port_join
#print axioms point_op
#print axioms port_built
#print axioms point_rank
#print axioms point_stage
#print axioms strict_port
#print axioms chain
#print axioms literal
end
end OrdinalBridge.TbmsLower.Higher.Multi.Grove
