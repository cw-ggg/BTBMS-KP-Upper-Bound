import R5TRClosedFirst
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosed
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock
open R5TRSplit (startAt total part)
open R5TRLastWord (trunk)
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
open TBMS.Native (Expr ExprLt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
open R5TRSplit (lead owner pr_lead)
open R5TRNest (answer ans answer_eq res adjacent)

/-- No one-key path leaving a closed parent can reach an older parent. -/
theorem directStd {E : BTBMS.Forest} (v : BTBMS.Scan.InL E) {a b : Addr} {c : TBMS.Native.Column}
    (z : answer (enc E) a = none) (h : column (enc E) b = some c)
    (head : lead c = number a + 1) (r : resolve b (number a) = some a) :
    answer (enc E) b = none ∨ answer (enc E) b = some (number a + 1) := by
  simp only [R5TRNest.answer,h,Option.bind_some,cut_drop]
  rw [column_enc,Option.map_eq_some_iff] at h
  obtain ⟨C,w,rfl⟩ := h
  cases C with
  | nil => left; simp [R4Validity.entries]
  | cons t C =>
    obtain ⟨p,H⟩ := t
    simp only [lead,R4Validity.entries,List.map_cons,List.head?_cons,Option.getD_some,R4Validity.cell,
      Nat.succ.injEq] at head
    subst p
    rw [skip,R4Validity.entries,List.map_cons]
    split
    · cases C with
      | nil => left; rfl
      | cons u C =>
        obtain ⟨q,K⟩ := u
        have path := adjacent v w (j:=0) rfl rfl
        rcases path.cases_head with eq|⟨_,⟨o,g,e⟩,_⟩
        · subst q; right; rfl
        rw [res.mp r] at g
        cases g
        rw [answer_eq,e] at z
        contradiction
    right; rfl

section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (B : RawModel P)

def Probe (x a b c : N) := ans B x a = B.zero → program pr_column B (B.pair x b) = B.S c →
    program pr_lead B c = owner B a → program pr_resolve B (B.pair b (program pr_number B a)) = B.S a →
    ans B x b = B.zero ∨ ans B x b = B.S (owner B a)
end

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {x : M.N}

theorem probe (facts : Facts M) (v : Valid R x) (a b c : M.N) : Probe R x a b c := by
  obtain ⟨i,u,rfl⟩ := v
  have t := transfer facts R (P:=fun {_} [_] [_] {P} B z =>
    P weakIndex (B.left z) (B.left z) → Probe B (program state_pr B (B.left z))
      (B.left (B.right z)) (B.left (B.right (B.right z))) (B.right (B.right (B.right z)))) (by
      refine (Raw.PR.id.left.rel Raw.PR.id.left weak_test.1).imp ?_
      unfold Probe ans owner
      track_pr) (by
      intro z
      simp only [weakIndex,weak_test.exact]
      rintro ⟨E,_,g,_,_⟩
      rw [program_std,ofNat_nat,encode_nat,readState g]
      unfold Probe ans owner
      action_std
      simp only [some_iff]
      exact directStd (BTBMS.Closure.std_inL ((R4Forest.Histories.represented _).mpr ⟨_,g⟩)))
    (R.pair i (R.pair a (R.pair b c)))
  simp only [R.left_pair,R.right_pair] at t
  exact t u

variable {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G} {f : Frame path R}
  {facts : Facts M} {s a b c : M.N}

theorem dichotomy (facts : Facts M) (cl : Closed f s a)
    (read : program pr_column R (R.pair (f.p.stateAt s) b) = R.S c)
    (head : program pr_lead R c = owner R a)
    (r : program pr_resolve R (R.pair b (program pr_number R a)) = R.S a) :
    (program pr_cut R c = R.zero ∧ program pr_count R c = R.S R.zero ∧ R5TRSplit.top R c = R.zero) ∨
    Step f s a b := by
  obtain ⟨d,u,e⟩ := cl
  have test := probe facts (f.p.valid s) a b c ((R5TRNest.readAns facts u).1 e) read head r
  rcases (R5TRSplit.head R facts head).2.2.2 with z|g
  · exact .inl z
  have w : program pr_first R (program pr_cut R c) =
      R.S (R.pair (R.left (R5TRSplit.answer R c)) (R.right (R5TRSplit.answer R c))) := by
    rw [R.pair_unpair]; exact g
  have k := (R5TRNest.readAns facts read).2 _ _ w
  have lt (p : M.N) : R.S p ≠ R.zero := by
    rw [R.s,R.z]; exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne'
  have eq := R.succ_injective (k.symm.trans (test.resolve_left (fun h => lt _ (k.symm.trans h))))
  rw [eq] at w
  exact .inr ⟨_,_,read,w,r⟩

/-- Index inside the body, translated to the original same-level address. -/
abbrev physicalAddr (R : RawModel M.pred) (a i : M.N) := R.pair (R.left a) (add R (R.S (R.right a)) i)

section
open R5TRLastWord (boundary)
open R5TRSplit (portion source)

theorem physicalStd (x : Expr) (a : Addr) (i : ℕ) :
    let H := (inside x a.1).getD Expr.nil
    let B := portion H (a.2+1) (boundary H a.2 (lead (source H a.2)))
    let b := (a.1,a.2+1+i)
    i < B.columns.length → column x b = some (source B i) ∧ resolve b (number a) = some a := by
  dsimp only
  generalize boundary _ _ _ = r
  cases e : inside x a.1 with
  | none => simp [portion,TBMSY.Band.list_columns,Expr.columns]
  | some H =>
    simp only [Option.getD_some,portion,TBMSY.Band.list_columns,List.length_drop,List.length_take]
    intro l
    constructor
    · rw [column,e,Option.bind_some,source,TBMSY.Band.list_columns,List.getElem?_drop,
        List.getElem?_take_of_lt (show a.2+1+i < r by omega),
        List.getElem?_eq_getElem (show a.2+1+i < H.columns.length by omega)]; rfl
    exact res.mpr ((BTBMS.ColAddr.resolve_spec ..).mpr ⟨.inr ⟨rfl,show a.2 < a.2+1+i by omega⟩,rfl⟩)
end

theorem physicalRead (facts : Facts M) (x a i : M.N)
    (lt : i < R5TRSplit.width R (trunk R x a)) :
    program pr_column R (R.pair x (physicalAddr R a i)) = R.S (R5TRSplit.readCol R (trunk R x a) i) ∧
    program pr_resolve R (R.pair (physicalAddr R a i) (program pr_number R a)) = R.S a := by
  have h := transfer facts R (P:=fun B z =>
    let x := B.left z
    let a := B.left (B.right z)
    let i := B.right (B.right z)
    let d := B.pair (B.left a) (add B (B.S (B.right a)) i)
    i < R5TRSplit.width B (trunk B x a) →
    program pr_column B (B.pair x d) = B.S (R5TRSplit.readCol B (trunk B x a) i) ∧
    program pr_resolve B (B.pair d (program pr_number B a)) = B.S a)
    (by dsimp only; track_pr) (by
      intro z
      dsimp only [R5TRSplit.width,R5TRLastWord.trunk,R5TRLastWord.levelAt,R5TRLastWord.untilAt,
        R5TRSplit.parentAt,R5TRSplit.readCol,add,part]
      action_std
      rw [some_iff,some_iff,unpair (α:=Route) (β:=ℕ)]
      simp only [ofNat_nat,ofNat_encode]
      exact physicalStd _ (_,_) _) (R.pair x (R.pair a i))
  simp only [R.left_pair,R.right_pair] at h
  exact h lt

open R5TRAssembly (Start)
open R5TRPropagate (Table)

variable (A : Start f facts)

theorem noFirst (cl : Closed f s b) (j : M.N) (d : M.R) :
    ¬(firstPool A).has (name G s b j d) := by
  intro h
  obtain ⟨_,_,_,_,_,_,⟨c,_,hc,cut,_⟩,_,e,_⟩ := fromRoot A h
  obtain ⟨rfl,rfl,_,_⟩ := nameInj e
  obtain ⟨_,g,z⟩ := cl
  obtain rfl := R.succ_injective (hc.symm.trans g)
  have nil : program pr_first R R.zero = R.zero :=
    transfer facts R (P:=fun B _ => program pr_first B B.zero = B.zero)
      (by track_pr) (by intro _; action_std; rfl) R.zero
  rw [z,nil,R.z,R.s] at cut
  exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne cut

end
end R5TRClosed
