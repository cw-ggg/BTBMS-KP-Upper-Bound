import R5TROldColumnMatch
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
local notation "α" => stamp G (G.pair q tok)
open R5TRBooks (Admits Family)

theorem oldBefore (chart : Chart G (axis W) (Update f) F)
    (token : G.edge (tokens W F) q tok) (loc : Located f q u x) (hx : (row₁ γ).has x) :
    (names W).lt γ α := by
  obtain ⟨z,_,_,_,_,_,_,_,_,off,_,_,_,_,inh⟩ := loc
  obtain ⟨tag,⟨ht,e⟩,late⟩ := ((tokenAt W F _ _).mp token).1 z
  rw [off,name,(Rows.fields _ _ _).2] at e
  rcases hx.2 with ⟨_,rfl⟩|⟨_,_,_,ref⟩
  · exact .inl ⟨rfl,.inl (stamped W _)⟩
  obtain ⟨_,_,_,_,j,eq,_,lt,_,rfl⟩ := inh _ _ ref
  rw [eq] at e
  obtain ⟨h,d,_⟩ := R5TRBooks.sorted chart tag ht _ _ _ _ e j lt
  exact .inr ⟨h,stamped W _,d.elim (fun a => a.symm ▸ late)
    (fun a => (axisPaid W).order.trans _ _ _ h ht (stamped W _) a late)⟩

/-- In the presence of a bad older row, admission of this request forces
actual first-cut selection of its mothers. -/
theorem familyOfBad (chart : Chart G (axis W) (Update f) F)
    (token : G.edge (tokens W F) q tok) (adm : Admits W F f C S start₀ α)
    (loc : Located f q u x) (hx : (row₁ γ).has x) (bad : Bad G (row₁ γ)) :
    Family W S start₀ q := by
  have earlier := oldBefore chart token loc hx
  have nameMem := (memHead W F f chart hx.1.1 hx.2).2
  obtain ⟨⟨_,_,e,_,moms⟩,_⟩ := adm.resolve_right (fun first => first _ nameMem earlier bad)
  obtain ⟨rfl,rfl⟩ := G.pair_eq (G.pair_eq e).2
  intro j
  obtain ⟨d,z,h,_,eq,pick⟩ := moms j
  exact ⟨z,eq,d,h,pick⟩

/-- A local comparison on physical pairs is enough. It is tested only
when the old pool is bad, without any assumption about selected aliases. -/
theorem below (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (table : Chart G (cells W) (Rule W F f C P₀) S)
    (token : G.edge (tokens W F) q tok) (adm : Admits W F f C S start₀ α)
    (loc : Located f q u x) (pair : OldPair f γ x y) (hx : (row₁ γ).has x)
    (cmp : Bad G (row₁ γ) → ∀ z, OldPair f γ x z → (row₁ γ).has z → (row₁ γ).lt x z) :
    Below G P₀ (row₁ γ) x y := by
  intro v chosen
  have bad : Bad G (row₁ γ) := ⟨v,chosen.1⟩
  have moms := familyOfBad chart token adm loc hx bad
  obtain ⟨j,col,_,p⟩ := matchColumn facts chart table moms loc pair hx chosen
  exact ⟨j,col,cmp bad _ p (chosen.1.1 j)⟩
end
end R5TROldColumn
