import R5TRNeighborsReissue
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRNeighbors
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

variable {f} {A tag : M.R} {L U : M.N}
open R5TRPropagate (event limit)
open R5TRBooks (writtenTag domainAt firstBefore)
open R5TRPrice (cost costAt history dropAt)

abbrev firstPool (W : Window G) (F : M.F) (f : Frame path R) (C S : M.F) (γ : M.R) :=
  R5TRBooks.Row W F f C S (event G G.zero false) γ

theorem inPool (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (w : HasW G) (C S : M.F) (mem : (axis W).has tag)
    (write : G.edge F tag (mother G s b p))
    (col : program pr_column R (R.pair (f.p.stateAt s) b) = R.S t) :
    (firstPool W F f C S tag).has (name G s b (limit R t) p) := by
  have st : Static f (name G s b (limit R t) p) := ⟨t,_,_,_,rfl,col⟩
  rw [←aliasMother G s b (limit R t) p] at write
  exact ⟨(firstBefore w).mpr ((domainAt ..).mpr ⟨st,_,mem,write⟩),writtenTag facts chart st mem write⟩

/-- Both occurrences belong to the same original full first row. Its
comparison graph can be specified afterwards. The price uses the whole
physical block and is independent of both encodings of the log. -/
theorem poolPair (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (w : HasW G) (mem : (axis W).has tag)
    (e : G.edge F tag (mother G s (R.M.atIndex U L) (data G L U A)))
    (lt : i < L) (step : Step f s (R.M.atIndex U i) b)
    (entry : f.At s b R.zero (owner R (R.M.atIndex U L)) J)
    (res : program pr_resolve R (R.pair b (program pr_number R (R.M.atIndex U L))) =
      R.S (R.M.atIndex U L)) :
    ∃ x y E B C V, Prefix R G (R.M.S i) U C A V ∧ Prefix R G i U E A B ∧
      R.M.atIndex E (R.M.S i) = b ∧ G.col B i = G.col A i ∧
      G.col x G.zero = mother G s b (data G (R.M.S i) E B) ∧
      G.col y G.zero = mother G s (R.M.atIndex U (R.M.S i)) (data G (R.M.S i) C V) ∧
      (∀ T S, (firstPool W F f T S (G.col A i)).has x ∧ (firstPool W F f T S (G.col A i)).has y) ∧
      cost f x < cost f y ∧ (R5TRPrice.price f W F w).lt x y := by
  obtain ⟨C,V,E,B,pref,h,v,pre,last',sig,_,write⟩ := reissue facts chart mem e lt step res
  have log := unpack f ((table_iff f _).mpr (chartRegistered chart mem e))
  obtain ⟨c,_,col,_⟩ := step
  obtain ⟨d,_,old,_⟩ := (log.2 _ lt).1
  let x := name G s b (limit R c) (data G (R.M.S i) E B)
  let y := name G s (R.M.atIndex U (R.M.S i)) (limit R d) (data G (R.M.S i) C V)
  refine ⟨x,y,E,B,C,V,pref,pre,last',sig,aliasMother ..,aliasMother ..,
    fun T S => ⟨inPool facts chart w T S h write col,inPool facts chart w T S h v old⟩,?_⟩
  have l : cost f x < cost f y := by
    rw [costAt f (x:=x) (aliasMother ..),costAt f (x:=y) (aliasMother ..)]
    have down := dropAt facts (f.p.valid s) entry res
    rcases ((R.M.next _ _).mpr lt).eq_or_lt with a|a
    · rw [a]; exact down
    exact down.trans (history f facts log a le_rfl)
  exact ⟨l,.inl l⟩
end
end R5TRNeighbors
