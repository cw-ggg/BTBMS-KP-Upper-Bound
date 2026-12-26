import R5TRDictionaryHeads
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace R5TRDictionary
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback R5TRSplit
noncomputable section
open R4Validity (enc)
namespace Native
open BTBMS (Tree Forest EntryAddr)
open BTBMS.Scan (InL firstParent_host)
open R5TRNeighbors.Native (atCol)
variable {E : Forest}

def Spine (T : List ℕ) (a g i : ℕ) :=
  (i < g → T[i+i]?.getD 0 = 1 ∧ T[i+i+1]?.getD 0 = a+i+2) ∧
  (i = g → T[i+i]?.getD 0 = 0)

theorem spine {e : EntryAddr} (v : InL E) (H : Forest) (u : E.heightAt e = some H) (i : ℕ) (r : List ℕ) :
    Spine ((tapes (encode (enc H))).1 ++ 0 :: r) (e.col.num 0 + 1) (R5TRRank.g H) i := by
  by_cases z : H = Tree.empty
  · subst H
    simp [R4Validity.enc_empty,show encode Expr.nil = 0 from rfl,tapes_zero,R5TRRank.empty,Spine]
    rintro rfl; rfl
  have mem : e ∈ E.entryAddrs := (Tree.mem_entryAddrs_iff _ _).mpr (by
    unfold Tree.heightAt at u
    cases h : E.entryAt e <;> simp_all)
  obtain ⟨K,rest,h⟩ := firstParent_host v.1 v.2.1 mem u z
  obtain ⟨cs,eq⟩ : ∃ cs, H = .node (((e.col.num 0,K)::rest)::cs) := by
    cases H with
    | node cs =>
      cases cs <;> simp [Tree.cols] at h
      exact ⟨_,by rw [h]⟩
  have w : E.heightAt ⟨atCol e 0,0⟩ = some K := by
    rw [Tree.heightAt,Tree.entryAt,Tree.colAt,Tree.forestAt_heightPath,u,eq]; rfl
  obtain ⟨t,d⟩ : ∃ t, (tapes (encode (enc H))).1 ++ 0 :: r =
      1 :: (e.col.num 0 + 1 + 2) :: ((tapes (encode (enc K))).1 ++ 0 :: t) := by
    rw [eq,flatten,R4Validity.columns]
    simp [Tree.cols,flat,spooled,R4Validity.entries,spool,R4Validity.cell]
  rw [d,eq,R5TRRank.first]
  cases i with
  | zero => simp [Spine]
  | succ i =>
    have ih := spine v K w i t
    simp only [Spine,atCol,BTBMS.Closure.num_heightPath] at ih
    simp only [Spine,Nat.succ_lt_succ_iff,Nat.succ.injEq,Nat.succ_add,Nat.add_succ,List.getElem?_cons_succ]
    simpa only [Nat.add_zero,Nat.succ_add,Nat.add_succ] using ih
termination_by sizeOf H
decreasing_by rw [eq]; simp; omega

theorem rawSpine (v : InL E) {a : R5TRTrack.Addr} {j k : ℕ} {H : Expr}
    (h : slot (enc E) (a,j) = some (k,H)) (i : ℕ) :
    Spine (tapes (encode H)).1 (number a + 1) (R5TRRank.rank (encode H)) i := by
  rw [slot_enc,Option.map_eq_some_iff] at h
  obtain ⟨⟨p,F⟩,u,g⟩ := h
  change (p+1,enc F) = _ at g
  cases g
  have w : E.heightAt ⟨address a,j⟩ = some F := by rw [Tree.heightAt,u]; rfl
  have read (l : List ℕ) (n : ℕ) : (l ++ [0])[n]?.getD 0 = l[n]?.getD 0 := by
    rcases lt_trichotomy n l.length with t|rfl|t
    · rw [List.getElem?_append_left t]
    · rw [List.getElem?_concat_length,List.getElem?_eq_none le_rfl]; rfl
    rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none t.le]
  rw [R5TRRank.read_rank]
  simpa only [Spine,read,number] using spine v F w i []
end Native

open R5UpperKernel (weakIndex weak_test)
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRNeighbors
section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (B : RawModel P)
abbrev double (i : N) := add B i i
abbrev rankAt (H : N) := program R5TRRank.rank_pr B H
def Pattern (a H i : N) :=
  (i < rankAt B H → raw B H (double B i) = B.S B.zero ∧
    raw B H (B.S (double B i)) = B.S (B.S (add B (owner B a) i))) ∧
  (i = rankAt B H → raw B H (double B i) = B.zero)
end
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} (facts : Facts M)
  {D : Frozen G} {p q x y : M.R} {a b H J i s j k : M.N}
include facts

theorem rankAtEq (R : RawModel M.pred) (H : M.N) :
    rankAt R H = R5TRRank.level.get R.toRaw H := by
  exact transfer facts R ((program_pr R5TRRank.rank_pr).eq R5TRRank.level.pr) (by
    intro t
    rw [R5TRRank.Reader.exact,program_std,ofNat_nat,encode_nat]) H

theorem pattern (src : f.At s a j k H) (i : M.N) : Pattern R a H i := by
  obtain ⟨b,w,e⟩ := f.p.valid s
  unfold At at src
  rw [←e] at src
  have tr := transfer facts R (P:=fun {_} [_] [_] {P} B z =>
    let t := B.left z
    let u := B.right z
    let a := B.left (B.left u)
    let j := B.right (B.left u)
    let k := B.left (B.left (B.right u))
    let H := B.right (B.left (B.right u))
    let i := B.right (B.right u)
    P weakIndex t t → cell B (program state_pr B t) a j k H → Pattern B a H i) (by
      dsimp only
      refine (Raw.PR.id.left.rel Raw.PR.id.left weak_test.1).imp ?_
      unfold cell Pattern
      track_pr) (by
      intro z
      simp only [weakIndex,weak_test.exact]
      unfold cell Pattern rankAt raw double add owner
      action_std
      rintro ⟨E,_,g,_,_⟩
      rw [readState g,ofNat_encode,some_iff,prod_std,ofNat_nat]
      intro h
      simpa only [Native.Spine,encode_ofNat] using Native.rawSpine
        (BTBMS.Closure.std_inL ((R4Forest.Histories.represented _).mpr ⟨_,g⟩)) h
        (U.right (U.right (U.right z))) ) (R.pair b (R.pair (R.pair a j) (R.pair (R.pair k H) i)))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr w src

theorem halves (R : RawModel M.pred) (i n : M.N) (l : i < double R n) :
    ∃ t, t < n ∧ (i = double R t ∨ i = R.S (double R t)) := by
  have tr := transferEx facts R (P:=fun B z =>
    let i := B.left (B.left z)
    let n := B.right (B.left z)
    let t := B.right z
    i < double B n → t < n ∧ (i = double B t ∨ i = B.S (double B t)))
    (by dsimp only; track_pr) (by
      intro z
      unfold double add
      action_std
      simp only [lPair,rPair]
      exact ⟨RawModel.standardModel.left z / 2,by omega⟩) (R.pair i n)
  obtain ⟨t,v⟩ := tr
  simp only [R.left_pair,R.right_pair] at v
  exact ⟨t,v l⟩

theorem pairRead (src : f.At s a j k H) (h : D.Whole R p a H x) (l : i < rankAt R H) :
    G.col x (double R i) = embed G (stop G) ∧
    G.col x (R.S (double R i)) = embed G (embed G (embed G (G.numeral i))) := by
  obtain ⟨u,v⟩ := (pattern facts src i).1 l
  refine ⟨(exactRead f facts h).1 u,?_⟩
  rw [(exactRead f facts h).2 _ v]
  have tr := transfer facts R (P:=fun B z =>
    let a := B.left z
    let i := B.right z
    ¬add B a i < a ∧ program Frozen.pr_diff B (B.pair (add B a i) a) = i)
    (by dsimp only; track_pr) (by intro z; unfold add; action_std; omega) (R.pair (owner R a) i)
  simp only [R.left_pair,R.right_pair] at tr
  rw [R5TRNeighbors.label,if_neg tr.1,field,tr.2]

theorem tower {t l u : M.N} (src : f.At s a j k H) (dst : f.At t b l u J)
    (h : D.Whole R p a H x) (g : D.Whole R q b J y)
    (e : R5TRRank.level.get R.toRaw H < R5TRRank.level.get R.toRaw J) : D.Lt x y := by
  rw [←rankAtEq facts,←rankAtEq facts] at e
  refine ⟨double R (rankAt R H),?_,?_⟩
  · intro n z
    rw [R.less] at z
    obtain ⟨i,r,d⟩ := halves facts _ _ _ z
    have a := pairRead facts src h r
    have b := pairRead facts dst g (r.trans e)
    rcases d with rfl|rfl
    · exact a.1.trans b.1.symm
    exact a.2.trans b.2.symm
  rw [R5TRLastWord.close f h ((pattern facts src _).2 rfl),(pairRead facts dst g e).1]
  exact .inl ⟨⟨_,rfl,rfl⟩,.inl ⟨_,.inl ⟨_,rfl,rfl⟩,rfl⟩⟩
end
end R5TRDictionary
