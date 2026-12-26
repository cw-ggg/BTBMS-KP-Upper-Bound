import R5TRLastWordRoot
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRLastWord
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback R5TRSplit
open Primrec (fst snd const)
noncomputable section
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window Table limit)
open R5TRBooks
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R) (D : Frozen G)
variable {D} {u v p : M.R} {a H i k B j : M.N} (facts : Facts M)
variable {f} {W : Window G} {F : M.F} {x b y d : M.R}
local notation "A" => frozen W f facts
local notation "K" => Table.key (G:=G)
open R5TRPropagate (entry event last)

theorem slotNat (c : Column) (j : ℕ) (B : Expr) (k : ℕ) (H : Expr) (i : ℕ)
    (h : c.entries[j]? = some (k,H)) :
    let T := (tapes (encode (spliceRoot c j B))).1
    let U := (tapes (encode H)).1
    (i < U.length → T[i+2]?.getD 0 = U[i]?.getD 0) ∧
      T[U.length+2]?.getD 0 = 0 ∧
      T[U.length+i+3]?.getD 0 = (tapes (encode (spliceRoot c (j+1) B))).1[i+1]?.getD 0 := by
  obtain ⟨e,g⟩ := List.getElem?_eq_some_iff.mp h
  rw [tape,tape,List.drop_eq_getElem_cons e,g]
  simp only [spool,List.flatMap_cons,List.cons_append,List.append_assoc,List.nil_append,
    List.getElem?_cons_succ]
  refine ⟨fun l => by rw [List.getElem?_append_left l],?_,?_⟩
  · rw [List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  rw [List.getElem?_append_right (by omega),Nat.add_assoc,Nat.add_sub_cancel_left]; rfl

section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (Z : RawModel P)
def Payload (c j B k H i : N) :=
  let T := cutRoot Z c j B
  let n := len Z H
  entry Z c j = Z.S (Z.pair k H) →
    (i < n → raw Z T (Z.S (Z.S i)) = raw Z H i) ∧
      raw Z T (Z.S (Z.S n)) = Z.zero ∧
      raw Z T (Z.S (Z.S (Z.S (add Z n i)))) = raw Z (cutRoot Z c (Z.S j) B) (Z.S i)
end
theorem slotAt (R : RawModel M.pred) (facts : Facts M) (c j B k H i : M.N) : Payload R c j B k H i := by
  have t := transfer facts R (P:=fun Z z =>
      let x := Z.left z
      let y := Z.right z
      Payload Z (Z.left x) (Z.left (Z.right x)) (Z.right (Z.right x))
        (Z.left (Z.left y)) (Z.right (Z.left y)) (Z.right y))
    (by unfold Payload entry; dsimp only; track_pr) (by
      intro z
      unfold Payload cutRoot raw len add entry
      dsimp only
      rw [U.pair_unpair]
      action_std
      rw [some_iff,unpair (α:=ℕ) (β:=Expr),ofNat_nat]
      intro h
      simpa only [encode_ofNat] using slotNat _ _ (ofNat Expr (U.right (U.right (U.left z)))) _ _
        (U.right (U.right z)) h)
    (R.pair (R.pair c (R.pair j B)) (R.pair (R.pair k H) i))
  simp only [R.left_pair,R.right_pair] at t
  exact t

/-- The complete frozen height of the offered slot occurs literally between
its name and its separator. The suffix is the next cursor on this alias. -/
theorem slotWord (h : M.upper x (domain W F f)) (r : Reads f A (K x j) u)
    (e : entry R (col f x) j = R.S (R.pair k H)) :
    ∃ s a d v w, x = name G s a (limit R (col f x)) d ∧ f.At s a j k H ∧
      (A).Whole R (G.col x G.zero) a H v ∧
      (∀ n, (readings path).level H = grade G n → (T f A (axisPaid W) F n).At (G.col x G.zero) j v) ∧
      Reads f A (K x (R.S j)) w ∧
      (∀ i, i < len R H → G.col u (R.S (R.S i)) = G.col v i) ∧
      G.col u (R.S (R.S (len R H))) = stop G ∧
      ∀ i, G.col u (R.S (R.S (R.S (add R (len R H) i)))) = G.col w (R.S i) := by
  obtain ⟨z,y⟩ := (domainAt W F f _).mp h
  obtain ⟨s,a,d,b,t⟩ := R5TRBooks.source f z
  have loc : f.At s a j k H := (slot_of_column R facts t j).trans e
  obtain ⟨v,p,_⟩ := (A).existsWhole R (G.col x G.zero) a H
  obtain ⟨w,u'⟩ := readExists A h (R.S j)
  refine ⟨s,a,d,v,w,b,loc,p,fun n l => (R5TRFibres.read ..).mpr
    ⟨y,s,a,d,k,H,by rw [b,aliasMother],loc,l,p⟩,u',?_⟩
  have m (i) := slotAt R facts _ _ (trunk R (f.p.stateAt s) a) _ _ i e
  have g := (onSource b t).mp r
  rw [b,aliasMother] at p
  exact ⟨fun i l => rawEq f g p ((m i).1 l),close f g (m R.zero).2.1,
    fun i => rawEq f g ((onSource b t).mp u') (m i).2.2⟩
end
end R5TRLastWord
