import R5TRRestoreSites
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRRestore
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

open R5TRNeighbors
open R5TRPropagate (event limit Table)
variable {f} {tok u v γ α β : M.R}
open R5TRBooks (domain domainAt pos compareAt Lex)
open R5TRLastWord (Reads)
variable (facts : Facts M)
local notation "A" => frozen W f facts
local notation "tag₁" => stamp G (G.pair q tok)
local notation "start₀" => event G G.zero false
local notation "C₁" => R5TRLastWord.C f W facts
local notation "L₁" => R5TRLastWord.L f W facts

/-- The original offer and rank recover the physical subblock and the
full source, including log, without any uniqueness of physical mothers. -/
theorem oldSource (token : G.edge (tokens W F) q tok) (past : ¬Current G (price G x))
    (site : Site f A W F q tok x u) (loc : Located f q u v) :
    ∃ s a j p k H i, f.At s a j k H ∧ i < count R a H ∧
      Key A R (mother G s a p) a H (root R a H i) (root R a H (R.S i)) x ∧
      (∃ β, Past W F (mother G s a p) β ∧ (axis W).lt β tag₁) ∧
      Names f tag₁ (mother G s a p) (G.col v G.zero) a ∧
      ∃ d, G.col v G.zero = mother G s (addrAt R a j H i) d := by
  obtain ⟨z,s,a,j,p,k,H,i,eq,src,l,key,target⟩ := site
  have no := fun link => past ((currentIff f facts src l key).mpr link)
  obtain rfl := (target.resolve_right (fun g => no g.1)).2
  obtain ⟨z',_,_,_,_,_,_,_,d,e,b,_,r,g,inc⟩ := loc
  obtain ⟨same,rank⟩ := G.pair_eq r
  obtain rfl := G.numeral_inj rank
  obtain ⟨rfl,rfl,rfl,rfl⟩ := nameInj (G.pair_eq (eq.symm.trans (same.trans e))).2
  have m := congrArg R.right (R.succ_injective (Eq.trans (Eq.symm b) src))
  rw [R.right_pair,R.right_pair] at m
  obtain rfl := m
  obtain ⟨β,⟨hb,w⟩,lt⟩ := ((tokenAt W F _ _).mp token).1 z
  rw [eq,name,(Rows.fields _ _ _).2] at w
  exact ⟨_,_,_,_,_,_,_,src,l,key,⟨β,⟨hb,w⟩,lt⟩,
    fun k b r => .inl ⟨oldLow facts (inc k b r),inc k b r⟩,d,g⟩

theorem oldRead (c : Chart G (axis W) (Update f) F) (token : G.edge (tokens W F) q tok)
    (past : ¬Current G (price G x)) (site : Site f A W F q tok x u) (loc : Located f q u v)
    (dom : M.upper v (domain W F f)) : Reading f W F A tag₁ x v := by
  obtain ⟨_,_,_,_,_,_,_,src,l,key,prev,e,eq⟩ := oldSource facts token past site loc
  exact firstRead facts c prev (stamped W _) e src l key dom eq

theorem restores (c : Chart G (axis W) (Update f) F) (token : G.edge (tokens W F) q tok)
    (past : ¬Current G v) (S : M.F) (γ : M.R) :
    Restores f A W F q tok v (firstPool W F f C₁ S γ) := by
  intro a b t u x y eq eq' l r loc loc' hx hy i win
  have left := oldRead facts c token (eq.symm ▸ past) l loc hx.1.1
  have right := oldRead facts c token (eq'.symm ▸ past) r loc' hy.1.1
  exact (compareAt W f L₁ _ _ _ _).mpr (firstLex facts c (hasColors facts l) (eq.trans eq'.symm)
    win (stamped W (G.pair q tok)) left right)
end
end R5TRRestore
