import R5TRRegistrationUpdate
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRRegistration
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5WCode Encodable Denumerable
open OmegaY.PTO.Gap.SetTree (Term pair_inj)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)

open BTBMS.Closure (spxSeedH)
open R4Validity (enc col)
open OmegaY.PTO.Sentence

def root : Addr := ([],0)

variable {n : ℕ} {seedPath : R5TRClock.Path ((n+1)+2) G} (a : Frame seedPath R)

theorem initialSteps (facts : Facts M) :
    let o := num R.toRaw (encode root)
    let u := num R.toRaw (encode outer)
    let v := num R.toRaw (encode inner)
    Closed a G.zero o ∧ Step a G.zero o u ∧ Step a G.zero u v := by
  let o := Codes.numeral (encode root)
  let u := Codes.numeral (encode outer)
  let v := Codes.numeral (encode inner)
  let x := Codes.numeral (start ((n+1)+2))
  let H := Codes.numeral (encode (enc (spxSeedH 0 ((n+1)+1))))
  let J := Codes.numeral (encode (enc (spxSeedH 1 (n+1))))
  let c := Codes.numeral (encode (col (BTBMS.branch 0 ((n+1)+1))))
  let d := Codes.numeral (encode (col (BTBMS.branch 1 (n+1))))
  let z := Raw.PR.zero
  let i := (program_pr pr_number).comp o
  let j := (program_pr pr_number).comp u
  have cl := (((program_pr pr_column).comp (x.pair o)).eq z.succ).and
    (((program_pr pr_cut).comp z).eq z)
  have first := (((program_pr pr_column).comp (x.pair u)).eq c.succ).and
    ((((program_pr pr_first).comp ((program_pr pr_cut).comp c)).eq (i.succ.pair H).succ).and
    (((program_pr pr_resolve).comp (u.pair i)).eq o.succ))
  have second := (((program_pr pr_column).comp (x.pair v)).eq d.succ).and
    ((((program_pr pr_first).comp ((program_pr pr_cut).comp d)).eq (j.succ.pair J).succ).and
    (((program_pr pr_resolve).comp (v.pair j)).eq u.succ))
  have proof := transfer facts R (cl.and (first.and second)) (by
    intro y
    simp only [program_std,num_std,pair_std,zero_std,succ_std,R5UpperSeeds.start,
      ←R4Validity.enc_seed,prod_std,ofNat_encode,col_zero,cut_drop]
    refine ⟨⟨?_,rfl⟩,⟨?_,?_,rfl⟩,?_,?_,rfl⟩
    case refine_1 => rw [column_enc]; rfl
    case refine_2 => rw [column_enc]; rfl
    case refine_4 => rw [column_enc]; rfl
    all_goals
      simp only [skip,R4Validity.entries,BTBMS.branch,List.map_cons,List.map_nil,List.head?_cons,
        Option.map_some,R4Validity.cell,Option.some.injEq,R4Validity.enc_nil,
        BTBMS.Tree.cols,List.cons_ne_nil,if_false]
      rfl) R.zero
  have ne (t) : num G.ar.raw t = num R.toRaw t := by
    induction t with
    | zero => exact a.p.zero
    | succ t ih => rw [OmegaY.PTO.Sentence.num,OmegaY.PTO.Sentence.num,ih,a.p.succ]
  dsimp only [Closed,Step]
  rw [a.p.startEq,ne]
  obtain ⟨⟨k,l⟩,⟨r,s,t⟩,e,f',g⟩ := proof
  exact ⟨⟨_,k,l⟩,⟨_,_,r,s,t⟩,_,_,e,f',g⟩

/- One initial sign followed by all range signatures. No claim of fairness. -/
omit [LinearOrder M.N] [Zero M.N] in
theorem signs (w : HasW G) : ∃ N : Axis M, Paid N ∧ N.has (free G (G.numeral G.zero)) ∧
    ∀ α, N.has (stamp G α) ∧ N.lt (free G (G.numeral G.zero)) (stamp G α) := by
  obtain ⟨E,I,h,k⟩ := w
  let W : Axis M := ⟨fun x => M.upper x I,G.edge E⟩
  have p : Paid W := ⟨⟨fun x => Simple.elem x (Term.const _),fun x y =>
    G.edge_def (Term.const _) x y⟩,⟨k.1,k.2.1,k.2.2.1⟩,k.2.2.2⟩
  have z : (tagged G (point G) (G.numeral G.zero)).has (free G (G.numeral G.zero)) :=
    ⟨_,rfl,rfl⟩
  refine ⟨_,sumPaid G _ _ (pointPaid G) p,.inl z,fun α => ?_⟩
  exact ⟨.inr ⟨α,h _,rfl⟩,.inl ⟨z,.inl ⟨α,h _,rfl⟩⟩⟩

theorem twoUpdates (facts : Facts M) (sch : RealClock.Scheme G) (w : HasW G)
    (token : M.R) (cmp : M.F) :
    let s := G.zero
    let u := num R.toRaw (encode outer)
    let v := num R.toRaw (encode inner)
    let H := num R.toRaw (encode (enc (spxSeedH 0 ((n+1)+1))))
    let first := free G (G.numeral G.zero)
    ∃ N F q d e, Paid N ∧ Chart G N (Update a) F ∧
      N.has first ∧ N.has (stamp G (G.pair q token)) ∧
      G.edge F first (mother G s u d) ∧ (rows a (n+1)).At (mother G s u d) s (G.numeral H) ∧
      G.col q s = G.pair (G.numeral H) (name G s u s d) ∧
      N.lt first (stamp G (G.pair q token)) ∧
      G.edge F (stamp G (G.pair q token)) (mother G s v e) ∧
      ((target a (grade G n) cmp).row (G.pair q token)).has (name G s v s e) := by
  let s := G.zero
  let u := num R.toRaw (encode outer)
  let v := num R.toRaw (encode inner)
  let H := num R.toRaw (encode (enc (spxSeedH 0 ((n+1)+1))))
  let J := num R.toRaw (encode (enc (spxSeedH 1 (n+1))))
  let first := free G (G.numeral G.zero)
  obtain ⟨N,paid,z,t⟩ := signs w
  obtain ⟨F,c⟩ := build a sch paid
  obtain ⟨base,e,h⟩ := initialSteps a facts
  obtain ⟨D,A,p,eq⟩ := beginLog a base
  have zero : (0 : M.N) = G.zero := R.z.symm.trans a.p.zero.symm
  rw [←eq] at e
  obtain ⟨E,B,r,i,_,_,b⟩ := addChild facts c z p e (.inl ⟨_,rfl⟩) (.inl ⟨zero,_,rfl⟩)
  let L := R.M.S 0
  let d := data G L E B
  obtain ⟨src,gradeH,inside,dst,gradeJ,_⟩ := a.seed facts
  have offer := offered a (chartRegistered c z b) src gradeH
  obtain ⟨q,slot,_⟩ := G.change (G.numeral s) s (G.pair (G.numeral H) (name G s u s d))
  obtain ⟨name',before⟩ := t (G.pair q token)
  have sent : Sent a s u v d (G.pair q token) := ⟨q,token,s,s,_,_,_,rfl,slot,src,inside⟩
  unfold u at sent
  rw [←i] at h sent b
  obtain ⟨K,C,log,j,pre,tag,written⟩ := addChild facts c name' r h
    (.inr ⟨_,rfl,sent⟩) (.inr ⟨first,b,z,before⟩)
  rw [i] at b
  refine ⟨N,F,q,d,_,paid,c,z,name',b,offer,slot,before,written,(target_iff a _ _ _ _).mpr ?_⟩
  have n' : program pr_number R u = G.one := by
    have r' := transfer facts R (((program_pr pr_number).comp (Codes.numeral (encode outer))).eq
      Raw.PR.zero.succ) (by intro y; track_std; rfl) R.zero
    unfold Ground.one Ground.succ Ground.zero
    rw [a.p.succ,a.p.zero]
    exact r'
  refine ⟨s,R.M.S L,K,C,s,(table_iff a _).mpr ⟨s,_,K,C,log,rfl⟩,?_,?_,?_⟩
  · rw [j]
    exact ⟨⟨_,_,dst,by rw [gradeJ]; exact G.ar.linear.irrefl _⟩,fun _ l => (G.ar.zero _ l).elim⟩
  · refine ⟨L,J,R.M.lt_next _,tag,?_⟩
    rw [j,←pre.1 L le_rfl,show R.M.atIndex E L = u from i]
    change a.At s v s (R.S (program pr_number R u)) J
    rw [n']
    exact dst
  rw [j]

end
end R5TRRegistration
