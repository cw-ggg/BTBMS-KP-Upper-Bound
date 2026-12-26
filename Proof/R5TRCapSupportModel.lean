import R5TRCapSupportTape
import R5TRNestTrace
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 3000
namespace R5TRCapSupport
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRRegistration R5TRNest
open R4Validity (enc)
open TBMS.Native (Expr)
noncomputable section
open R5UpperKernel (weakIndex weak_test)
open R5TRSplit (raw owner)
open R5TRReadback (tapes)

open R5TRLastWord (cutRoot trunk levelAt untilAt)
open R5TRSplit (part parentAt readCol)
section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (B : RawModel W)

def Probe (x D L c j t n w : N) :=
  let i := B.left w
  let b := B.right w
  let a := node B D L
  ans B x (node B D B.zero) = B.zero → B.zero < L →
    program pr_column B (B.pair x a) = B.S c → ¬j < program pr_skip B c →
    raw B (cutRoot B c j (trunk B x a)) t = B.S (B.S n) → n < owner B a →
    (i < L → LinkAt B x D i) →
    (i < L ∧ n = B.S (idAt B D i) ∧ seekAt B D L i) ∨
    (cell B x a (B.left (B.left b)) (B.right (B.left b)) (B.left (B.right b)) ∧
      raw B (B.left (B.right b)) (B.right (B.right b)) = B.S (B.S n))
end

theorem probeStd {E : BTBMS.Forest} (v : BTBMS.Scan.InL E) (D L c j t n : ℕ) :
    ∃ w, Probe U (encode (enc E)) D L c j t n w := by
  let d (i : ℕ) := ofNat Addr (node U D i)
  let C := ofNat TBMS.Native.Column c
  let T := (tapes (encode (actualBlock (enc E) (d L) C j))).1
  unfold Probe
  dsimp only
  unfold cell raw owner LinkAt seekAt idAt ans cutRoot R5TRLastWord.trunk part levelAt untilAt parentAt readCol
  track_std
  simp only [some_iff,prod_std,ofNat_nat,encode_nat]
  have none (o : Option ℕ) : encode o = 0 ↔ o = none := @encode_injective _ _ |>.eq_iff (a:=o) (b:=none)
  rw [none]
  have b : (d L).2 = U.right (node U D L) := by unfold d; rw [unpair (α:=Route) (β:=ℕ),ofNat_nat]
  rw [←b]
  by_contra! bad
  obtain ⟨z,pos,src,sk,read,old,_⟩ := bad 0
  have link (i : ℕ) : i < L → Good E d i := by
    have h := (bad (Nat.pair i 0)).2.2.2.2.2.2.1
    rw [lPair] at h
    exact h
  change T[t]?.getD 0 = n+2 at read
  have mem : n+2 ∈ T := by
    cases e : T[t]? with
    | none => rw [e] at read; cases read
    | some r => rw [e] at read; rw [←read]; exact List.mem_of_getElem? e
  rcases readBlock (D:=d) (n:=n) (c:=C) (j:=j) v z link pos src sk mem old with ⟨i,h,eq,r⟩ | ⟨a,k,H,u,e,g⟩
  · have q := (bad (Nat.pair i 0)).2.2.2.2.2.2.2.1
    rw [lPair] at q
    exact q h eq r
  have q := (bad (Nat.pair 0 (Nat.pair (Nat.pair a k) (Nat.pair (encode H) u)))).2.2.2.2.2.2.2.2
  simp only [lPair,rPair,ofNat_encode] at q
  exact q e g

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

theorem inspectBlock (facts : Facts M) {x : M.N} (valid : Valid R x) (D L c j t n : M.N) :
    ∃ i, Probe R x D L c j t n i := by
  obtain ⟨a,u,rfl⟩ := valid
  let root := Raw.PR.id.left.left
  let law := (root.rel root weak_test.1).imp (show Raw.PRPred (fun B z =>
    let d := B.right (B.left z)
    let h := B.left d
    let e := B.right d
    Probe B (program state_pr B (B.left (B.left z))) (B.left (B.left h)) (B.right (B.left h))
      (B.left (B.right h)) (B.right (B.right h)) (B.left e)
      (B.right e) (B.right z)) from by
        dsimp only
        unfold Probe
        dsimp only
        unfold cell raw owner LinkAt seekAt idAt ans node cutRoot R5TRLastWord.trunk part levelAt untilAt parentAt readCol
        repeat' first
          | apply Raw.PR.lookup | apply Raw.PRPred.or | apply Raw.PRPred.neg | apply Raw.PRPred.and | apply Raw.PRPred.imp
          | apply Raw.PR.eq | apply Raw.PR.lt | apply program_app
          | apply Raw.PR.pair | apply Raw.PR.succ | apply Raw.PR.left | apply Raw.PR.right
          | exact Raw.PR.zero | exact Raw.PR.id)
  have g := transferEx facts R law (by
    intro y
    simp only [lPair,rPair,weak_test.exact]
    by_cases ok : weak (U.left y) (U.left y)
    · obtain ⟨E,_,he,_,_⟩ := ok
      rw [program_std,ofNat_nat,encode_nat,readState he]
      let b := U.left (U.right y)
      let c := U.right (U.right y)
      obtain ⟨i,r⟩ := probeStd (BTBMS.Closure.std_inL ((R4Forest.Histories.represented _).mpr ⟨_,he⟩))
        (U.left (U.left b)) (U.right (U.left b)) (U.left (U.right b)) (U.right (U.right b))
        (U.left c) (U.right c)
      exact ⟨i,fun _ => r⟩
    exact ⟨0,fun e => (ok e).elim⟩) (R.pair a (R.pair (R.pair (R.pair D L) (R.pair c j))
      (R.pair t n)))
  obtain ⟨i,v⟩ := g
  simp only [R.left_pair,R.right_pair] at v
  exact ⟨i,v u⟩

variable {G : Local.Ground M} {m : ℕ} {path : R5TRClock.Path m G} {f : Frame path R}

theorem blockIndex (facts : Facts M) {s L D c j t n : M.N} {A : M.R} (l : Log f s L D A)
    (pos : R.zero < L) (src : program pr_column R (R.pair (f.p.stateAt s) (R.M.atIndex D L)) = R.S c)
    (sk : program pr_skip R c ≤ j)
    (read : raw R (R5TRLastWord.block f s (R.M.atIndex D L) c j) t = R.S (R.S n))
    (old : n < owner R (R.M.atIndex D L)) :
    ∃ i, i < L ∧ n = owner R (R.M.atIndex D i) ∧
      program pr_resolve R (R.pair (R.M.atIndex D L) (idNum R D i)) = R.S (R.M.atIndex D i) := by
  obtain ⟨w,u⟩ := inspectBlock facts (f.p.valid s) D L c j t n
  unfold Probe LinkAt seekAt idAt node at u
  simp only [R.get] at u
  obtain ⟨C,a,r⟩ := l.1
  have h := u (by rw [R.z]; exact ((readAns facts a).1 r).trans R.z) pos src (not_lt.mpr sk) read old
  have link : R.left w < L → LinkAt R (f.p.stateAt s) D (R.left w) := by
    intro lt
    obtain ⟨d,B,b,e,g⟩ := (l.2 _ lt).1
    unfold LinkAt seekAt idAt node
    simp only [R.get,congrFun R.s (R.left w)]
    exact ⟨(readAns facts b).2 _ _ e,g⟩
  unfold LinkAt seekAt idAt node at link
  simp only [R.get] at link
  rcases h link with direct | ⟨atH,hit⟩
  · exact ⟨_,direct⟩
  exact R5TRNeighbors.oldIndex facts l atH hit old
end
end R5TRCapSupport
