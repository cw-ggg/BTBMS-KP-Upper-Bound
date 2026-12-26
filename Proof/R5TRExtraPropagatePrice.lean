import R5TRExtraBodyLift
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRExtraPropagate
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open R5TRSibling (AtName Chain dictionary)
open R5TRExtraOrder (Back)
open R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {W : Window G} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {F H C : M.F} {q tok p b d t y x s : M.R} {i j k : M.N}
  {X : Type} {Γ : Ctx M X}

open R5TRExtraStart

/-- 换标只需要请求中确有该母号及同切的选择。 -/
theorem fromFamily {s L D i j : M.N} {A b : M.R} {k : M.N} {H : M.F}
    (l : R5TRExtraLog.Log f s L D A) (hi : i < L) {q tok : M.R}
    (z : G.col A i = stamp G (G.pair q tok)) (sel : Family W H (event G (R.S k) false) q)
    (aim : R5TRNest.Aim f s D k b j i) : R5TRNest.Retained W H f s D k A b j i := by
  obtain ⟨_,E,B,p,u⟩ := l.2 i hi
  rw [z] at u
  obtain ⟨r,e⟩ := dispatched u
  obtain ⟨y,w,v⟩ := sel r
  exact ⟨aim,E,B,y,p,w.trans e,v⟩

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 12000 in
run_elab do
  liftDecls [`R5TRReselectStart.Port.R5TRNest.senderPath,`R5TRReselectStart.Port.R5TRPrice.senderAt,
    `R5TRNest.SenderPath.earlier]
    [(`R5TRNest.fromFamily,`R5TRExtraPropagate.fromFamily)]

variable {facts : Facts M} {a : Port.R5TRAssembly.Start f facts} {u v : M.R}
local notation "α" => stamp G (G.pair q tok)
local notation "pre" => event G k true
local notation "post" => event G (R.S k) false
local notation "tag" => Core.R5TRBooks.Tag f
local notation "cur" => R5TRBooks.pos f
local notation "row" => Core.R5TRBooks.Row a.W a.F f a.cmp a.H

/-- 每个实际换标坐标均有本行的实选发送者和严格价差，包括缺父标签。 -/
theorem senderPrice (price : a.P = R5TRPrice.price f a.W a.F a.w) (fam : a.FamilyAt q)
    (oldPick : Chosen G a.P (row pre α) u) (lt : (names a.W).lt b α)
    (pick : Chosen G a.P (row post b) v) (hit : tag (G.col u i) (cur post (G.col u i)) b) :
    ∃ j, let x := G.col u i
         let y := G.col v j
         InUnion a.W a.H post y ∧ tag y (cur post y) b ∧ Core.R5TRNest.SenderPath f k q tok x b y ∧
         R5TRPrice.cost f x < R5TRPrice.cost f y ∧ a.P.lt x y := by
  have h := oldPick.1.1 i
  obtain ⟨y,m,g,p⟩ := Port.R5TRNest.senderPath facts a.writes a.chart h.1.1 h.2 hit lt
    (a.back fam (here G _ _)) ⟨v,pick.1⟩
  have c := a.chart
  rw [price] at c pick ⊢
  obtain ⟨j,rfl,d,r⟩ := Port.R5TRPrice.senderAt facts a.writes c (here G _ _) m g pick p.earlier
  exact ⟨j,m,g,p,d,r⟩
end
end R5TRExtraPropagate
