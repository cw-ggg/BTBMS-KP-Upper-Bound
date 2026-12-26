import R5TROldColumnLocate
import R5TROldColumnLog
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
variable {D E r a b j k H J t n l : M.N} {B V : M.R}

theorem sameMother (facts : Facts M) (src : f.At s a j k H) (lt : i < count R a H)
    (src' : f.At s b t n J) (lt' : l < count R b J)
    (eq : addrAt R a j H i = addrAt R b t J l) : a = b := by
  obtain ⟨_,_,_,u,v,_⟩ := rootAt facts src lt
  obtain ⟨_,_,_,h,g,_⟩ := rootAt facts src' lt'
  rw [eq] at u v
  have e := congrArg R.left (R.succ_injective (Eq.trans (Eq.symm u) h))
  rw [R.left_pair,R.left_pair] at e
  rw [R.succ_injective e] at v
  exact R.succ_injective (v.symm.trans g)

theorem actualLog (chart : Chart G (axis W) (Update f) F)
    (dom : M.upper x (R5TRBooks.domain W F f))
    (eq : G.col x G.zero = mother G s b (data G L U A)) :
    Log f s L U A ∧ b = R.M.atIndex U L := by
  obtain ⟨_,d,hd,write⟩ := (domainAt W F f _).mp dom
  rw [eq] at write
  obtain ⟨_,_,_,_,log,m⟩ := chartRegistered chart hd write
  obtain ⟨rfl,h,u⟩ := motherInj m
  obtain ⟨rfl,rfl,rfl⟩ := dataInj u
  exact ⟨log,h⟩

theorem inheritPrefix (facts : Facts M) (old : Log f s L D V)
    (child : Log f s (R.M.S r) E B) (lt : r < L)
    (ex : G.col x G.zero = mother G s (R.M.atIndex E (R.M.S r)) (data G (R.M.S r) E B))
    (inh : Inherit f (mother G s (R.M.atIndex D L) (data G L D V)) x)
    (agree : ∀ i, i ≤ r → R.M.atIndex E i = R.M.atIndex D i) :
    ∀ i, i ≤ r → G.col B i = G.col V i := by
  intro i hi
  have ref : Ref f (G.col x G.zero) (owner R (R.M.atIndex D i)) (G.col B i) :=
    ⟨s,_,E,B,i,ex,child,R.M.lt_next_iff.mpr hi,by rw [agree _ hi],rfl⟩
  obtain ⟨_,_,_,_,m,h,_,hm,eq,e⟩ := inh _ _ ref
  obtain ⟨rfl,_,d⟩ := motherInj h
  obtain ⟨rfl,rfl,rfl⟩ := dataInj d
  have same := R.succ_injective eq
  rcases lt_trichotomy i m with l|rfl|l
  · exact ((old.record facts).increasing facts _ _ l hm.le).ne same |>.elim
  · exact e.symm
  exact ((old.record facts).increasing facts _ _ l (hi.trans lt.le)).ne same.symm |>.elim

/-- Same time, physical address, length and all used log fields. -/
def SameLog (R : RawModel M.pred) (G : Ground M) (y z : M.R) := ∃ s k U A D B,
  G.col y G.zero = mother G s (R.M.atIndex U k) (data G k U A) ∧
  G.col z G.zero = mother G s (R.M.atIndex D k) (data G k D B) ∧
  Prefix R G k U D A B

/-- Every pair in the original bound interface, even one recovered via
another witness for `Located`, has its physical upper endpoint in the
original chosen sequence. The selected endpoint satisfies `OldPair` too. -/
theorem matchColumn (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (table : Chart G (cells W) (Rule W F f C P₀) S)
    (moms : R5TRBooks.Family W S start₀ q)
    (loc : Located f q u x) (pair : OldPair f γ x y) (hx : (row₁ γ).has x)
    (chosen : Chosen G P₀ (row₁ γ) v) :
    ∃ t, SameColumn G y (G.col v t) ∧ SameLog R G y (G.col v t) ∧ OldPair f γ x (G.col v t) := by
  obtain ⟨s,L,U,A,j,k,H,i,r,J,E,B,Y,Z,log,src,lt,link,rfl,slot,step,orig,pre,last',sig,ex,ey⟩ := pair
  obtain ⟨z,_,a,_,d,_,_,_,_,off,src',lt',_,ex',inh⟩ := loc
  obtain ⟨rfl,addr,rfl⟩ := motherInj (ex'.symm.trans ex)
  obtain rfl := sameMother facts src' lt' src lt addr
  obtain ⟨p,mom,sel⟩ := moms z
  rw [Register.mom,off,name,(Rows.fields _ _ _).2] at mom
  have mem := R5TRBooks.selectedBefore table (R5TRPropagate.here G _ _)
    ((R5TRBooks.selectedAt W S _ _).mpr sel)
  obtain ⟨_,tag,ht,write⟩ := (domainAt W F f _).mp mem.1
  rw [mom] at write
  obtain ⟨_,K,D,V,old,g⟩ := chartRegistered chart ht write
  obtain ⟨rfl,tip,rfl⟩ := motherInj g
  obtain ⟨rfl,pathEq⟩ := samePath facts log old tip
  rw [tip] at mom inh
  rw [←last'] at ex
  have child := (actualLog chart hx.1.1 ex).1
  have agree := inheritPrefix facts old child link ex inh
    (fun m h => (pre.1 m h).trans (pathEq _ (h.trans link.le)))
  have label : ∀ i, i < R.M.S r → G.col V i = G.col A i := by
    intro m h
    rw [←agree _ (R.M.lt_next_iff.mp h)]
    rcases R.M.cleave h with l|rfl
    · exact pre.2 _ l
    exact sig
  rw [←label r (R.M.lt_next _)] at chosen
  obtain ⟨t,N,T,pr,eq⟩ := coordinate facts chart table sel mom link chosen
  have bound := (R.M.next _ _).mpr link
  rw [←pathEq _ bound] at eq
  rw [last'] at ex
  have same : Prefix R G (R.M.S r) U N A T :=
    ⟨fun m h => (pr.1 _ h).trans (pathEq _ (h.trans bound)).symm,
     fun m h => (pr.2 _ h).trans (label m h)⟩
  have twin : SameLog R G y (G.col v t) :=
    ⟨_,_,Y,Z,N,T,by rw [orig.1 _ le_rfl]; exact ey,by rw [same.1 _ le_rfl]; exact eq,
      ⟨fun m h => (same.1 _ h).trans (orig.1 _ h).symm,
       fun m h => (same.2 _ h).trans (orig.2 _ h).symm⟩⟩
  exact ⟨t,⟨_,_,_,_,ey,eq⟩,twin,_,_,_,_,_,_,_,_,_,_,_,_,_,_,log,src,lt,link,rfl,slot,step,
    same,pre,last',sig,ex,eq⟩
end
end R5TROldColumn
