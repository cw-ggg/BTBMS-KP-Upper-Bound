import R5TRRestoreExact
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

theorem freshRead (c : Chart G (axis W) (Update f) F)
    (h : Current G (price G x)) (site : ExactSite f A W F q tok x u) : Reading f W F A tag₁ x u := by
  obtain ⟨z,s,a,j,d,k,H,i,_,src,l,key,target,issued⟩ := site
  have link := currentLink f facts src l key h
  obtain ⟨_,_,_,b,eq⟩ := target.resolve_left (fun g => g.1 link)
  obtain ⟨names,dom,prev⟩ := freshNames facts c (issued link)
  exact firstRead facts c prev (stamped W _) names src l key dom ⟨b,by rw [eq,aliasMother]⟩

theorem comparison (c : Chart G (axis W) (Update f) F)
    (h : Current G (price G x)) (same : price G x = price G y)
    (l : ExactSite f A W F q tok x u) (r : ExactSite f A W F q tok y v)
    (win : Words.wins G (colors A) x y i) : Lex W f L₁ (u,pos f start₀ u) (v,pos f start₀ v) :=
  firstLex facts c (hasColors facts (forget l)) same win (stamped W (G.pair q tok))
    (freshRead facts c h l) (freshRead facts c (same ▸ h) r)

/-- This is an extra restriction on q. Presentation alone does not supply it. -/
def UniqueMother (G : Ground M) (q : M.R) := ∀ z z' s a j j' d d' t t',
  G.col q z = G.pair t (name G s a j d) → G.col q z' = G.pair t' (name G s a j' d') → d = d'

theorem sameParent {w : M.N} (l : Link R w b a) (r : Link R w b j) : a = j := by
  obtain ⟨c,_,H,p,col,g,rfl,e⟩ := l
  obtain ⟨d,_,J,q,col',g',rfl,e'⟩ := r
  obtain rfl := R.succ_injective (col.symm.trans col')
  have h := congrArg R.left (R.succ_injective (g.symm.trans g'))
  rw [R.left_pair,R.left_pair] at h
  obtain rfl := R.succ_injective h
  exact R.succ_injective (e.symm.trans e')

theorem exactOfUnique (h : UniqueMother G q) (site : Site f D W F q tok x u) :
    ExactSite f D W F q tok x u := by
  obtain ⟨z,s,a,j,d,k,H,i,eq,src,l,key,target⟩ := site
  refine ⟨z,s,a,j,d,k,H,i,eq,src,l,key,target,?_⟩
  intro link
  obtain ⟨_,o,g,e,ex⟩ := target.resolve_left (fun w => w.1 link)
  obtain ⟨z',s',a',j',d',t',b',g',e',eq',send,ex',_,link'⟩ := o
  obtain ⟨rfl,rfl,_,_⟩ := nameInj (ex'.symm.trans ex)
  obtain rfl := sameParent link link'
  rw [h _ _ _ _ _ _ _ _ _ _ eq eq']
  exact send

theorem originalFreshRead (c : Chart G (axis W) (Update f) F) (h : UniqueMother G q) :
    FreshRead W F f A L₁ q tok := by
  intro x y u v now same l r i win
  exact comparison facts c now same (exactOfUnique h l) (exactOfUnique h r) win
end
end R5TRRestore
