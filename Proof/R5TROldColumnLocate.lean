import R5TROldColumnPrefix
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TROldColumn
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres R5TRNeighbors
open R5TRPropagate (Window event Register)
open R5TRBooks (Picked InUnion Rule cells names namesPaid read domainAt memHead writtenTag)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F C S : M.F} {P : Axis M} {x y A tag : M.R} {s L U i : M.N}
local notation "start₀" => event G G.zero false
local notation "row₁" => firstPool W F f C S
open R5TRPrice (cost costAt)
open R5TRSplit
variable {w : HasW G} {q tok v u γ : M.R}
local notation "P₀" => R5TRPrice.price f W F w

/-- The coordinate belongs to the given original price-minimal sequence.
It does not require choosing a particular encoding of an unused tail. -/
theorem coordinate (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (table : Chart G (cells W) (Rule W F f C P₀) S)
    (sel : InUnion W S start₀ x)
    (source : G.col x G.zero = mother G s (R.M.atIndex U L) (data G L U A)) (lt : i < L)
    (chosen : Chosen G P₀ (row₁ (G.col A i)) v) :
    ∃ j E B, Prefix R G (R.M.S i) U E A B ∧
      G.col (G.col v j) G.zero = mother G s (R.M.atIndex U (R.M.S i)) (data G (R.M.S i) E B) := by
  obtain ⟨E,B,z,p,e,h,hit⟩ := selectedPrefix facts chart table sel source lt ⟨v,chosen.1⟩
  obtain ⟨_,u,claim,j,rfl⟩ := (read table (R5TRPropagate.here G _ _) h z).mp hit
  have uniq := chooseBad G _ _ (R5TRPrice.paid f W F w) (poolDefined w S C (G.col A i))
    (fun _ a => a.1.1) ⟨v,chosen.1⟩
  obtain rfl := uniq.unique claim chosen
  exact ⟨j,E,B,p,e⟩

/-- For an actual old letter keep the two original endpoints, and replace
only the unused tail of the upper one when reading a least bad sequence. -/
theorem recoverColumn (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (table : Chart G (cells W) (Rule W F f C P₀) S)
    (token : G.edge (tokens W F) q tok) (past : ¬ Current G v)
    (symbol : fourth G v = oldSymbol G γ)
    (moms : Bad G (row₁ γ) → R5TRBooks.Family W S start₀ q)
    (used : (children f (frozen W f facts) W F q tok w).Used v u) :
    ∃ x y, Located f q u x ∧ (row₁ γ).has x ∧ (row₁ γ).has y ∧ OldPair f γ x y ∧
      cost f x < cost f y ∧ ∀ h, Chosen G P₀ (row₁ γ) h → ∃ t,
        SameColumn G y (G.col h t) ∧ OldPair f γ x (G.col h t) ∧
        cost f x < cost f (G.col h t) ∧ (P₀).lt x (G.col h t) := by
  obtain ⟨word,h⟩ := used
  obtain ⟨rfl,z,s,a,j,d,k,H,i,eq,src,lt,key,target⟩ := (represents facts w).mp h
  have no := fun l => past ((currentIff f facts src lt key).mpr l)
  obtain rfl := (target.resolve_right (fun h => no h.1)).2
  obtain ⟨tag,⟨mem,e⟩,_⟩ := ((tokenAt W F _ _).mp token).1 z
  rw [eq,name,(Rows.fields _ _ _).2] at e
  obtain ⟨_,L,U,A,log,g⟩ := chartRegistered chart mem e
  obtain ⟨rfl,rfl,rfl⟩ := motherInj g
  rw [fourthAt (f:=f)] at symbol
  have nonend : G.col word (three R) ≠ stop G := by
    rw [symbol]
    exact fun u => apart G _ _ u.symm
  obtain ⟨r,J,l,raw',slot,step⟩ := rootResponse facts chart mem e src lt key past nonend
  obtain rfl := (G.pair_eq (G.pair_eq (G.pair_eq (raw'.symm.trans symbol)).2).2).2
  obtain ⟨_,_,_,entry,res,_⟩ := rootAt facts src lt
  obtain ⟨x,y,E,B,D,V,pref,pre,last',sig,ex,ey,pool,less,_⟩ :=
    poolPair facts chart w mem e l step entry res
  have pair : ∀ y' D' V', Prefix R G (R.M.S r) U D' A V' →
      G.col y' G.zero = mother G s (R.M.atIndex U (R.M.S r)) (data G (R.M.S r) D' V') →
      OldPair f (G.col A r) x y' := fun _ _ _ p t =>
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,log,src,lt,l,rfl,slot,step,p,pre,last',sig,ex,t⟩
  refine ⟨x,y,⟨_,_,_,_,_,_,_,_,_,eq,src,lt,rfl,ex,inherited log l pre sig ex⟩,
    (pool C S).1,(pool C S).2,pair y D V pref ey,less,?_⟩
  intro h chosen
  obtain ⟨a,mom,sel⟩ := moms ⟨h,chosen.1⟩ z
  rw [Register.mom,eq,name,(Rows.fields _ _ _).2] at mom
  obtain ⟨t,E',B',pre',eq'⟩ := coordinate facts chart table sel mom l chosen
  have drop : cost f x < cost f (G.col h t) := by
    rw [costAt f eq',←costAt f ey]
    exact less
  exact ⟨t,⟨_,_,_,_,ey,eq'⟩,pair _ E' B' pre' eq',drop,.inl drop⟩
end
end R5TROldColumn
