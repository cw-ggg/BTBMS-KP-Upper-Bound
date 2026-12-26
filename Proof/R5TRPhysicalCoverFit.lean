import R5TRPhysicalCoverTape
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 3600
namespace R5TRPhysicalCover
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRNest R5TRAlignment
open R5UpperKernel (weak_test)
open R5TRPropagate (limit)
open R4Validity (enc)
open TBMS.Native (Expr)
noncomputable section
open R5TRLastWord R5TRSplit R5TRReadback
section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Fits (u v z : N) := program pr_join R (R.pair z u) = program pr_tape R v

def EmbedTest (x a h b c C i j p H l B z : N) :=
  let t := under R a h b
  cell R x a h p H → ¬h < j →
  program pr_column R (R.pair x t) = R.S c → program pr_column R (R.pair x a) = R.S C →
  Fits R (cutRoot R c i (part R (levelAt R x t) (R.S (R.right b)) l)) (cutRoot R C j B) z
end

open TBMS.Native (Column)

theorem fitStd (x a h b c C i j p H l B : ℕ) : ∃ z, EmbedTest U x a h b c C i j p H l B z := by
  unfold EmbedTest under cell Fits cutRoot part levelAt
  dsimp only
  simp only [program_std,pair_std,prod_std,succ_std,ofNat_encode,ofNat_nat,some_iff,encode_injective.eq_iff]
  by_contra! bad
  obtain ⟨e,le,s,t,_⟩ := bad 0
  obtain ⟨pre,post,eq⟩ := embedded (b:=ofNat Addr b) i l (ofNat Expr B) e le s t
  have v := (bad (encode (pre,post))).2.2.2.2
  rw [ofNat_encode] at v
  apply v
  have b' : (ofNat Addr b).2 = U.right b := by rw [unpair (α:=Route) (β:=ℕ),ofNat_nat]
  rw [←b']
  exact eq

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

theorem fitUnder (facts : Facts M) {x a h b c C j p H : M.N} (i l B : M.N)
    (e : cell R x a h p H) (le : j ≤ h)
    (s : program pr_column R (R.pair x (under R a h b)) = R.S c)
    (t : program pr_column R (R.pair x a) = R.S C) :
    ∃ z, Fits R (cutRoot R c i (part R (levelAt R x (under R a h b)) (R.S (R.right b)) l))
      (cutRoot R C j B) z := by
  let test : Raw.Pred := fun A y =>
    let d := A.left (A.left (A.left y))
    let r := A.right (A.left (A.left y))
    let v := A.right (A.left y)
    EmbedTest A (A.left (A.left d)) (A.right (A.left d)) (A.left (A.right d)) (A.right (A.right d))
      (A.left (A.left r)) (A.right (A.left r)) (A.left (A.right r)) (A.right (A.right r))
      (A.left (A.left v)) (A.right (A.left v)) (A.left (A.right v)) (A.right (A.right v)) (A.right y)
  have law : Raw.PRPred test := by
    unfold test EmbedTest
    dsimp only
    unfold cell under Fits cutRoot part levelAt
    track_pr
  obtain ⟨z,u⟩ := transferEx facts R law (by
    intro y
    unfold test
    simp only [lPair,rPair]
    exact fitStd _ _ _ _ _ _ _ _ _ _ _ _)
    (R.pair (R.pair (R.pair (R.pair x a) (R.pair h b)) (R.pair (R.pair c C) (R.pair i j)))
      (R.pair (R.pair p H) (R.pair l B)))
  simp only [test,R.left_pair,R.right_pair] at u
  exact ⟨_,u e (not_lt.mpr le) s t⟩

theorem fitBlock (facts : Facts M) {x a h r c C j p H : M.N} (i B : M.N)
    (e : cell R x a h p H) (le : j ≤ h) (inside : InHeight R (R.pair a h) r)
    (s : program pr_column R (R.pair x r) = R.S c)
    (t : program pr_column R (R.pair x a) = R.S C) :
    ∃ z, Fits R (cutRoot R c i (trunk R x r)) (cutRoot R C j B) z := by
  let b := program pr_relative R (R.pair (R.pair a h) r)
  have eq : under R a h b = r := relative facts inside
  have last : R.right b = R.right r := by
    rw [←eq]
    exact (transfer facts R (P:=fun A y => A.right (program pr_nest A y) = A.right (A.right y))
      (by track_pr) (by
        intro y
        rw [program_std,unpair (α:=Slot) (β:=Addr),unpair (α:=Route) (β:=ℕ),ofNat_nat]
        exact rPair _ _) (R.pair (R.pair a h) b)).trans (by rw [R.right_pair]) |>.symm
  have u := fitUnder facts (b:=b) (c:=c) i (untilAt R (levelAt R x r) (R.right r)
    (parentAt R (levelAt R x r) (R.right r))) B e le (by rwa [eq]) t
  rw [eq,last] at u
  exact u

theorem pr_size : Primrec (fun z : List ℕ × List ℕ => z.1.length) :=
  Primrec.list_length.comp Primrec.fst

theorem aligns {u v z : M.N} (facts : Facts M) (e : Fits R u v z) (i : M.N)
    (ne : raw R u (R.S i) ≠ R.zero) :
    raw R v (add R (program pr_size R z) i) = raw R u (R.S i) := by
  have t := transfer facts R (P:=fun A y =>
    let a := A.left (A.left y)
    let b := A.right (A.left y)
    let w := A.left (A.right y)
    let k := A.right (A.right y)
    Fits A a b w → ¬raw A a (A.S k) = A.zero →
      raw A b (add A (program pr_size A w) k) = raw A a (A.S k))
    (by dsimp only; unfold Fits raw add; track_pr) (by
      intro y
      dsimp only
      unfold Fits raw add
      simp only [program_std,pair_std,prod_std,succ_std,zero_std,ofNat_nat,encode_nat,
        encode_injective.eq_iff]
      intro seq g
      rw [←seq,List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left,List.getElem?_tail]
      rw [List.length_tail]
      by_contra! l
      rw [List.getElem?_eq_none (by omega)] at g
      exact g rfl)
    (R.pair (R.pair u v) (R.pair z i))
  simp only [R.left_pair,R.right_pair] at t
  exact t e ne
end
end R5TRPhysicalCover
