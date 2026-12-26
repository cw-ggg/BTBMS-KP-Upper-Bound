import R5TRAdvanceCoverSlots
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace R5TRAdvanceCover
open R5TRAdvance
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


variable {B Q C : M.N}

def RouteGoal (f : Frame path R) (l Q B C : M.N) (b y : M.R) :=
  PathAt f l Q B y ∧ (b = absent G ∨ Aim f l Q C y)

theorem canReach (a : Start f facts) (p : Page G) (r b x z : M.R) (l Q B C : M.N) :
    Unary (M:=M) (fun e => ∃ y, Along a p r b x z y e ∧ RouteGoal f l Q B C b y) := by
  intro _ _ _ e
  refine exR ?_
  intro _ _ _ h _ y
  exact ((walkLow a p r b z y).and ((ancestorLow f x y).and
    (((Real.const r).edge G (real y) (OmegaY.PTO.Gap.SetTree.Term.const _)).and
      (tagLow f (real y) (p.cursor.low (Real.const r) (real y)) (real (h.real e)))))).and
    ((pathAtLow f l Q B y).and (((Real.const b).eq (Real.const (absent G))).or (aimLow f l Q C y)))

variable {J' : Program a}

/-- 由原生首段和余段同步控制同一次实选。首坏行同样适用。 -/
theorem findReach (tr : J'.Trace n s u) (h : Drop u n q tok t r x b)
    (src : Used f x j₀ q z) (sel : G.edge (pg).marks r z)
    (pick : Chosen G a.P ((pg).row a r b) v)
    (m : Logged f x l L D A)
    (init : b = absent G ∨ j < L ∧ G.col A j = b ∧ Aim f l (R.pair ((adr) L) j₁) ((adr) j) z)
    (start : PathAt f l (R.pair ((adr) L) j₁) B z) :
    ∃ i, Along a (pg) r b x z (G.col v i) b ∧ PathAt f l (R.pair ((adr) L) j₁) B (G.col v i) := by
  have hr := h.adj.2.1
  let Q := R.pair (R.M.atIndex D L) j₁
  let C := R.M.atIndex D j
  obtain ⟨Y,eq⟩ := unary_family G.low
    (P:=fun e => ∃ y, Along a (pg) r b x z y e ∧ RouteGoal f l Q B C b y)
    (canReach a (pg) r b x z l Q B C)
  obtain ⟨dz,e,tg⟩ := u.r.sound.prev _ hr _ sel
  have he := (memHead a.W a.F f a.writes (u.r.sound.source _ dz.1) tg).2
  obtain ⟨d,hname,k,least⟩ := (namesPaid a.W).wf Y
    ⟨e,he,(eq _).mpr ⟨z,⟨R5TRAdvance.refl _ _ _ _ _,src.choose_spec.2.2,sel,tg⟩,start,
      init.imp_right (fun h => h.2.2)⟩⟩
  obtain ⟨y,along,way,aim⟩ := (eq _).mp k
  have dx := u.r.sound.source _ h.hit.1.1
  have hb := (memHead a.W a.F f a.writes dx h.hit.2).2
  have dy := u.r.sound.source _ (u.r.sound.prev _ hr _ along.2.2.1).1.1
  have ok := readMother h along.2.2.1 along.2.1 m.2.1
  by_cases done : d = b
  · subst d
    obtain ⟨i,rfl⟩ := coordinate tr hr along.2.2.1 along.2.2.2 pick
    exact ⟨i,along,way⟩
  have prog : (names a.W).lt b d ∧ ∀ w, Parent f y ((pg).cursor.atCut r y) w →
      b = absent G ∨ Aim f l Q C w := by
    by_cases no : b = absent G
    · refine ⟨?_,fun _ _ => .inl no⟩
      rcases (namesPaid a.W).order.tri _ _ hb hname with lt|eq|lt
      · exact lt
      · exact (done eq.symm).elim
      obtain ⟨_,v',vLt,_⟩ := R5TRAdvance.project tr hr along.2.2.1 along.2.2.2
      exact (absentFirst a (pg) r _ hname (no ▸ lt) ⟨v',vLt.1⟩).elim
    obtain ⟨hj,lab,_⟩ := init.resolve_left no
    obtain ⟨gt,next⟩ := (forward (a:=a) dx dy m hj lab along.2.1 (aim.resolve_left no)
      along.2.2.2 ok).resolve_left done
    exact ⟨gt,fun w v => .inr (next w v)⟩
  obtain ⟨q',tok',rfl,token,moms⟩ := (R5TRAdvance.project tr hr along.2.2.1 along.2.2.2).1.resolve_left
    (fun first => first _ hb prog.1 h.bad)
  obtain ⟨w,d',⟨i,ew,⟨l',u₀,v₀,_,d₀,g₀,hx,eq₀,_,pt⟩,an⟩,mw,tw,hd,lt⟩ :=
    used u.r.sound hr token (fun i _ => moms i) dy along.2.2.2
  have par : Parent f y ((pg).cursor.atCut r y) w := ⟨l',v₀,u₀,d₀,g₀,hx,ew.trans eq₀,pt⟩
  have step := along.1.next ⟨mw,par,q',tok',i,token,along.2.2.2,prog.1,ew⟩
  exact (least _ hd lt ((eq _).mpr ⟨w,⟨step,along.2.1.trans an,mw,tw⟩,
    followed (a:=a) (u:=u) (r:=r) way ok par dy,prog.2 w par⟩)).elim
end
end R5TRAdvanceCover
