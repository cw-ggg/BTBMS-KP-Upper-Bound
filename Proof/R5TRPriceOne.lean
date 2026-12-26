import R5TRPriceCover
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRPrice
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open scoped R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {X : Type} {Γ : Ctx M X}
  {W : Window G} {F H C : M.F} {P : Axis M} {x y z q tok t : M.R}
variable {v b u : M.R} {L : M.F} {w : HasW G}
variable {k i : M.N} (facts : Facts M)
local notation "P₀" => price f W F w
local notation "α" => stamp G (G.pair q tok)
local notation "s₀" => event G k true
local notation "t₀" => event G (R.S k) false
local notation "cursor" => R5TRBooks.pos f
local notation "D₀" => frozen W f facts
local notation "C₀" => R5TRLastWord.C f W facts
local notation "L₀" => R5TRLastWord.L f W facts
open R5TRLastWord (Reads readExists)

/-- A physical certificate only on nonempty exits that are not decided
by a bare head against a positive head. No bad sequence or price occurs here. -/
def Caps (W : Window G) (F : M.F) (f : Frame path R) (facts : Facts M) (q tok : M.R) :=
  ∀ k x b y, let t := event G (R.S k) false
             let j := R5TRBooks.pos f t x
             let l := R5TRBooks.pos f t y
             R5TRNest.SenderPath f k q tok x b y →
             M.upper x (domain W F f) → M.upper y (domain W F f) →
             Tag f x j b → Tag f y l b → b ≠ absent G →
             ¬(bare f (x,j) ∧ ¬bare f (y,l)) →
             ∀ s a e r g, G.col x G.zero = mother G s r e → G.col y G.zero = mother G s a g →
             ∀ u v, Reads f (frozen W f facts) (Table.key (G:=G) x j) u →
               Reads f (frozen W f facts) (Table.key (G:=G) y l) v →
               Cover (frozen W f facts) R (sub R (program pr_number R r) (program pr_number R a)) u v

theorem comparePath (c : Chart G (axis W) (Update f) F) (caps : Caps W F f facts q tok)
    (p : R5TRNest.SenderPath f k q tok x b y)
    (dx : M.upper x (domain W F f)) (dy : M.upper y (domain W F f))
    (tx : Tag f x (cursor t₀ x) b) (ty : Tag f y (cursor t₀ y) b) :
    Lex W f L₀ (x,cursor t₀ x) (y,cursor t₀ y) := by
  have a := memHead W F f c dx tx
  have g := memHead W F f c dy ty
  by_cases h : bare f (x,cursor t₀ x) ∧ ¬bare f (y,cursor t₀ y)
  · exact (lexStep facts).mpr (.inl ⟨_,_,a,g,.inr ⟨rfl,.inl h⟩⟩)
  have nz : b ≠ absent G := fun e => liveAncestor facts c dx dy p.earlier (e ▸ ty)
  obtain ⟨u,ux⟩ := readExists D₀ dx (cursor t₀ x)
  obtain ⟨v,vy⟩ := readExists D₀ dy (cursor t₀ y)
  obtain ⟨_,_,_,_,_,_,_,ex,_,_,_,ey⟩ := p.earlier
  have test := caps _ _ _ _ p dx dy tx ty nz h _ _ _ _ _ ex ey _ _ ux vy
  have lt := test.strict facts f (R5TRLastWord.mem ux) (R5TRLastWord.mem vy)
  apply (compareAt W f L₀ x _ y _).mp
  exact (R5TRLastWord.onDomain facts c dx dy t₀).mpr ((R5TRLastWord.onReads facts ux vy).mpr lt)

theorem oneOfCaps (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C₀ P₀) H)
    (req : Presentation ((D₀).rows f 0 (mothers W H)) q)
    (caps : Caps W F f facts q tok) : One W F f L₀ H P₀ (G.pair q tok) := by
  intro k u b v
  dsimp only
  intro oldPick small lt pick
  obtain ⟨i,j,tx,_,ty,_,p,_,pay⟩ := minimumPrice facts c h req oldPick small lt pick
  exact ⟨i,j,tx,pay,comparePath facts c caps p (oldPick.1.1 i).1.1 (pick.1.1 j).1.1 tx ty⟩

end
end R5TRPrice
