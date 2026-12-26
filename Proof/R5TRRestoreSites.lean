import R5TRRestoreFresh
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
include facts
local notation "tag₁" => stamp G (G.pair q tok)
local notation "start₀" => event G G.zero false
local notation "C₁" => R5TRLastWord.C f W facts
local notation "L₁" => R5TRLastWord.L f W facts

/-- The very same offered coordinate, with all of its log, supplies
an issued edge. No membership in a selection graph is involved. -/
theorem send (c : Chart G (axis W) (Update f) F)
    (u : G.edge (tokens W F) q tok) {i s a j b r : M.N} {d x : M.R}
    (eq : G.col q i = G.pair x (name G s a j d)) (h : f.At s a j k H)
    (inside : InHeight R (R.pair a j) b) (link : Link R (f.p.stateAt s) b a)
    (col : program pr_column R (R.pair (f.p.stateAt s) b) = R.S r) :
    ∃ e, G.edge (issued W F f) (G.pair (G.pair q tok) (mother G s a d))
      (name G s b (limit R r) e) := by
  obtain ⟨β,⟨hb,prev⟩,lt⟩ := ((tokenAt W F q tok).mp u).1 i
  rw [eq,name,(Rows.fields _ _ _).2] at prev
  obtain ⟨t,L,U,A,log,z⟩ := chartRegistered c hb prev
  obtain ⟨ts,rfl,rfl⟩ := motherInj z
  subst t
  let α := G.pair q tok
  have sent : Sent f s (R.M.atIndex U L) b (data G L U A) α :=
    ⟨q,tok,i,j,x,k,H,rfl,eq,h,inside⟩
  have step := (step_iff f facts _ _ _).mpr link
  obtain ⟨V,B,_,last',pre,tag,w⟩ := addChild facts c (stamped W α) log step
    (.inr ⟨α,rfl,sent⟩) (.inr ⟨β,prev,hb,lt⟩)
  let e := data G (R.M.S L) V B
  refine ⟨e,?_⟩
  · apply (released W F f _ _).mpr
    rw [Release,aliasMother]
    refine ⟨α,_,rfl,⟨β,⟨hb,prev⟩,lt⟩,w,⟨s,L,U,A,V,B,rfl,?_,pre,tag,?_,?_⟩,_,_,_,_,rfl,col⟩
    · rw [last']
    · rwa [last']
    rw [last']; exact .inr ⟨α,rfl,sent⟩

theorem atAddress (c : Chart G (axis W) (Update f) F) (token : G.edge (tokens W F) q tok)
    (eq : G.col q z = G.pair (Rows.key G (G.col q z)) (name G s a j p)) (src : f.At s a j k H)
    (l : i < count R a H) (key : Key D R (mother G s a p) a H (root R a H i) (root R a H (R.S i)) x) :
    ∃ u, ExactSite f D W F q tok x u ∧
      (Link R (f.p.stateAt s) (addrAt R a j H i) a →
        G.edge (issued W F f) (G.pair (G.pair q tok) (mother G s a p)) u) ∧
      (¬Link R (f.p.stateAt s) (addrAt R a j H i) a → u = G.pair (G.col q z) (G.numeral i)) := by
  by_cases link : Link R (f.p.stateAt s) (addrAt R a j H i) a
  · obtain ⟨inside,col,_⟩ := rootAt facts src l
    obtain ⟨e,edge⟩ := send facts c token eq src inside link col
    exact ⟨_,⟨z,s,a,j,p,k,H,i,eq,src,l,key,.inr ⟨link,⟨z,s,a,j,p,_,_,_,e,eq,edge,rfl,inside,link⟩,
      _,_,rfl⟩,fun _ => edge⟩,fun _ => edge,fun no => (no link).elim⟩
  exact ⟨_,⟨z,s,a,j,p,k,H,i,eq,src,l,key,.inl ⟨link,rfl⟩,fun b => (link b).elim⟩,
    fun b => (link b).elim,fun _ => rfl⟩

theorem alphabetEq (c : Chart G (axis W) (Update f) F) (token : G.edge (tokens W F) q tok)
    (w : HasW G) : (preciseChildren f D W F q tok w).alphabet = (children f D W F q tok w).alphabet := by
  refine axisEq ?_ (fun _ _ => Iff.rfl)
  intro x
  constructor
  · rintro ⟨h,t,e⟩
    exact ⟨h,t,site.mpr (forget (preciseAt.mp e))⟩
  rintro ⟨h,t,e⟩
  obtain ⟨_,_,_,_,_,_,_,_,eq,src,l,key,_⟩ := site.mp e
  obtain ⟨u,a,_⟩ := atAddress facts c token eq src l key
  exact ⟨h,u,preciseAt.mpr a⟩

local notation "A" => frozen W f facts

def lists (c : Chart G (axis W) (Update f) F) (w : HasW G)
    (r : Presentation (T f A (axisPaid W) F n) q) (token : G.edge (tokens W F) q tok) :
    (preciseChildren f A W F q tok w).Lists (T f A (axisPaid W) F n) q where
  graph := (actualLists facts c w r token).graph
  total := (actualLists facts c w r token).total
  valid := by rw [alphabetEq facts c token]; exact (actualLists facts c w r token).valid
  first := by rw [alphabetEq facts c token]; exact (actualLists facts c w r token).first

variable {w : HasW G}
omit facts in
theorem oldRep (h : (preciseChildren f D W F q tok w).Rep x v u) :
    (children f D W F q tok w).Rep x v u := by
  obtain ⟨hx,e,t⟩ := (rep ..).mp h
  exact (rep ..).mpr ⟨hx,e,site.mpr (forget (preciseAt.mp t))⟩

omit facts in
theorem earlier (h : (children f D W F q tok w).Earlier v) :
    (preciseChildren f D W F q tok w).Earlier v := by
  obtain ⟨P,d,p,g⟩ := h
  exact ⟨P,d,fun _ _ _ _ a b => p _ _ _ _ (oldRep a) (oldRep b),
    fun u ⟨x,h⟩ => g u ⟨x,oldRep h⟩⟩

theorem firstComparison (c : Chart G (axis W) (Update f) F) (h : Current G v) :
    (preciseChildren f A W F q tok w).Preserves v
      ((bottom W F f (R5TRBooks.relation f C₁ start₀)).row q) := by
  rintro x y t u a b ⟨i,l⟩
  obtain ⟨_,e,g⟩ := (rep ..).mp a
  obtain ⟨_,z,j⟩ := (rep ..).mp b
  exact (R5TRBooks.relationAt f C₁ start₀ q t u).mpr ((compareAt W f L₁ _ _ _ _).mpr
    (comparison facts c (e.symm ▸ h) (e.trans z.symm) (preciseAt.mp g) (preciseAt.mp j) l))
end
end R5TRRestore
