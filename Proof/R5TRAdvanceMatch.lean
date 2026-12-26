import R5TRAdvanceGoal
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace R5TRAdvance
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRAssembly R5TRHigher R5TRHigher.Join R5TRBooks R5TRRegistration R5TRPropagate
open R5TRFibres R5TRPrice
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s} {J : Program a}
  {n : ℕ} {p d : Page G} {r t b x y v q tok : M.R}
open scoped R5WCode
open R5TRTrack
open R5TRNest (Logged idNum seesEarlier atPrefix)
variable {z e A : M.R} {l D L i j k c h : M.N}
local notation "adr" => R.M.atIndex D
local notation "pg" => u.r.p
local notation "j₀" => u.r.p.cursor.atCut t x
local notation "j₁" => u.r.p.cursor.atCut r x

/-- Agreement is required only at a selected prefix of this same log,
while the native path to the target has a further step. -/
def Matching (u : Program.State a s) (n : ℕ) (q tok : M.R) :=
  ∀ t r x b, Drop u n q tok t r x b → b ≠ absent G → ¬u.r.p.First a r b →
    ∀ z, Used f x (u.r.p.cursor.atCut t x) q z → G.edge u.r.p.marks r z →
    ∀ l L D A j, Logged f x l L D A → j < L → G.col A j = b →
    let Q := R.pair (R.M.atIndex D L) (u.r.p.cursor.atCut r x)
    ∀ y e, Along a u.r.p r b x z y e → Aim f l Q (R.M.atIndex D j) y →
      Respond f l Q y (u.r.p.cursor.atCut r y)

theorem candidates (a : Start f facts) (p : Page G) (r b x z : M.R) (l Q B : M.N) :
    Unary (M:=M) (fun e => ∃ y, Along a p r b x z y e ∧ Aim f l Q B y) := by
  intro _ _ _ e
  refine exR ?_
  intro _ _ _ h _ y
  exact ((walkLow a p r b z y).and ((ancestorLow f x y).and
    (((Real.const r).edge G (real y) (OmegaY.PTO.Gap.SetTree.Term.const _)).and
      (tagLow f (real y) (p.cursor.low (Real.const r) (real y)) (real (h.real e)))))).and
    (aimLow f l Q B y)

theorem locateOfMatch (tr : J.Trace n s u) (h : Drop u n q tok t r x b)
    (fit : Matching u n q tok) (src : Used f x j₀ q z) (sel : G.edge (pg).marks r z)
    (pick : Chosen G a.P ((pg).row a r b) v) :
    ∃ i, Along a (pg) r b x z (G.col v i) b := by
  have anc := src.choose_spec.2.2
  have hr := h.adj.2.1
  by_cases init : (pg).First a r b
  · exact first tr hr init anc sel pick
  have ne : b ≠ absent G := fun e => init (e.symm ▸ absentFirst a _ _)
  obtain ⟨l,L,D,A,j,m,hj,lab,start⟩ := goal h ne src
  let Q := R.pair (R.M.atIndex D L) j₁
  let B := R.M.atIndex D j
  obtain ⟨Y,eq⟩ := unary_family G.low (P:=fun e => ∃ y, Along a (pg) r b x z y e ∧ Aim f l Q B y)
    (candidates a (pg) r b x z l Q B)
  obtain ⟨dz,e,tg⟩ := u.r.sound.prev _ hr _ sel
  have he := (memHead a.W a.F f a.writes (u.r.sound.source _ dz.1) tg).2
  obtain ⟨d,_,k,least⟩ := (namesPaid a.W).wf Y
    ⟨e,he,(eq _).mpr ⟨z,⟨refl _ _ _ _ _,anc,sel,tg⟩,start⟩⟩
  obtain ⟨y,along,aim⟩ := (eq _).mp k
  have dx := u.r.sound.source _ h.hit.1.1
  have hb := (memHead a.W a.F f a.writes dx h.hit.2).2
  have dy := u.r.sound.source _ (u.r.sound.prev _ hr _ along.2.2.1).1.1
  have ok := fit _ _ _ _ h ne init _ src sel _ _ _ _ _ m hj lab y d along aim
  rcases forward (a:=a) dx dy m hj lab along.2.1 aim along.2.2.2 ok with rfl|⟨gt,next⟩
  · obtain ⟨i,rfl⟩ := coordinate tr hr along.2.2.1 along.2.2.2 pick
    exact ⟨i,along⟩
  obtain ⟨q',tok',rfl,token,moms⟩ := (project tr hr along.2.2.1 along.2.2.2).1.resolve_left
    (fun first => first _ hb gt h.bad)
  obtain ⟨w,d',⟨i,ew,⟨l',u₀,v₀,_,d₀,g₀,hx,eq₀,_,pt⟩,an⟩,mw,tw,hd,lt⟩ :=
    used u.r.sound hr token (fun i _ => moms i) dy along.2.2.2
  have par : Parent f y ((pg).cursor.atCut r y) w := ⟨l',v₀,u₀,d₀,g₀,hx,ew.trans eq₀,pt⟩
  have step := along.1.next ⟨mw,par,q',tok',i,token,along.2.2.2,gt,ew⟩
  exact (least _ hd lt ((eq _).mpr ⟨w,⟨step,along.2.1.trans an,mw,tw⟩,next w par⟩)).elim
end
end R5TRAdvance
