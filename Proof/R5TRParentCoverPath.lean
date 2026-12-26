import R5TRAdvanceCoverEnds
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace R5TRParentCover
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRAssembly R5TRHigher R5TRHigher.Join R5TRBooks R5TRRegistration R5TRPropagate
open R5TRFibres R5TRPrice
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s} {J : Program a}
  {n : ℕ} {p : Page G} {r t b x y v q tok : M.R}
open scoped R5WCode
open R5TRTrack
variable {z : M.R}
local notation "pg" => u.r.p
local notation "j₀" => u.r.p.cursor.atCut t x
local notation "atR" => u.r.p.cursor.atCut r
variable {l j : M.N}
open R5TRAdvanceCover
open R5TRNest (Logged)
open R5TRAdvance
local notation "hx" => Drop u n q tok t r x b
variable {N B D L : M.N} {A : M.R}

/-- 合格路径从同一原母出发，且其末端仍有到新父址的原生余路。 -/
def Good (a : Start f facts) (p : Page G) (r b x z y e : M.R) (l N B : M.N) :=
  Along a p r b x z y e ∧ Aim f l N B y ∧ Following a p r b z y l N

theorem respondLow (f : Frame path R) (l N : M.N) {X : Type} {Γ : Ctx M X}
    {y : X → M.R} {k : X → M.N} (hy : Real Γ y) (hk : Local.Num Γ k) :
    Simple Γ (fun w => Respond f l N (y w) (k w)) := by
  refine allN ?_
  intro _ _ _ a _ c
  refine allR ?_
  intro _ _ _ b _ d
  have z := num (b.num c)
  have m := (Local.Num.const (R.pair (f.p.stateAt l) N)).pair G z
  have cur := appLow (R:=R) (program_pr Native.pr_residual) m
  unfold Ground.pack at cur
  rw [f.p.pack] at cur
  exact ((G.col_def (hy.comp (a.trans b)) (Local.Num.const _)).eq
    (motherLow G (Local.Num.const _) z (real d))).imp
    (cur.eq ((entryLow f hy hk).comp (a.trans b)))

theorem followingLow (a : Start f facts) (p : Page G) (r b z : M.R) (l N : M.N) :
    Unary (M:=M) (fun y => Following a p r b z y l N) := by
  intro _ _ _ y
  refine exR ?_
  intro _ _ _ h _ w
  refine exN ?_
  intro _ _ _ k _ t
  have v := real (k.real w)
  refine ((G.col_def v (Local.Num.const _)).eq (Real.const _)).and
    (((G.col_def v (num t)).eq (real ((h.trans k).real y))).and (allN ?_))
  intro _ _ _ o _ i
  have c := G.col_def (v.comp o) (num i)
  exact ((num i).lt (num (o.num t))).imp ((hopLow a p r b c
    (G.col_def (v.comp o) ((num i).next G))).and (respondLow f l N c (p.cursor.low (Real.const _) c)))

theorem goodLow (a : Start f facts) (p : Page G) (r b x z : M.R) (l N B : M.N) :
    Unary (M:=M) (fun e => ∃ y, Good a p r b x z y e l N B) := by
  intro _ _ _ e
  refine exR ?_
  intro _ _ _ h _ y
  exact ((walkLow a p r b z y).and ((ancestorLow f x y).and
    (((Real.const r).edge G (real y) (OmegaY.PTO.Gap.SetTree.Term.const _)).and
      (tagLow f (real y) (p.cursor.low (Real.const r) (real y)) (real (h.real e)))))).and
    ((aimLow f l N B y).and (followingLow a p r b z l N y))

theorem beginPath (a : Start f facts) (p : Page G) (r b z : M.R) (l N : M.N) :
    Following a p r b z z l N := by
  obtain ⟨w,h⟩ := R5TRCursor.tabulate G (fun _ => z) (fun _ => Real.const _)
  exact ⟨w,G.zero,h _,h _,fun i t => (G.ar.zero _ t).elim⟩

theorem append (way : Following a p r b z x l N) (edge : Hop a p r b x y)
    (ok : Respond f l N x (p.cursor.atCut r x)) : Following a p r b z y l N := by
  obtain ⟨w,t,hz,hx',step⟩ := way
  obtain ⟨w',eq,old⟩ := R5TRCursor.update G w t y
  refine ⟨w',G.succ t,(old _ (G.ar.zero _)).trans hz,eq,?_⟩
  intro i hi
  rcases Words.beforeNext G hi with j|rfl
  · rw [old _ (fun k => G.ar.linear.irrefl _ (G.ar.linear.trans _ _ _ j k)),
      old _ ((G.ar.succ _ _).mpr j)]
    exact step i j
  rw [eq,old _ (G.ar.linear.irrefl _),hx']
  exact ⟨edge,ok⟩

/-- 只在最小候选标签尚未命中时读回该槽。由此得到原路径上的实选坐标。 -/
theorem locate (tr : J.Trace n s u) (h : hx)
    (use : Used f x j₀ q z) (sel : G.edge (pg).marks r z)
    (pick : Chosen G a.P ((pg).row a r b) v)
    (m : Logged f x l L D A) (hj : j < L) (lab : G.col A j = b)
    (start : Aim f l (R.pair (R.M.atIndex D L) ((atR) x)) (R.M.atIndex D j) z)
    (read : ∀ y d, Good a (pg) r b x z y d l (R.pair (R.M.atIndex D L) ((atR) x)) (R.M.atIndex D j) →
      d ≠ b → Respond f l (R.pair (R.M.atIndex D L) ((atR) x)) y ((atR) y)) :
    ∃ i, Good a (pg) r b x z (G.col v i) b l (R.pair (R.M.atIndex D L) ((atR) x)) (R.M.atIndex D j) := by
  let query := R.pair (R.M.atIndex D L) ((atR) x)
  let target := R.M.atIndex D j
  have hr := h.adj.2.1
  obtain ⟨Y,eq⟩ := unary_family G.low (P:=fun e => ∃ y, Good a (pg) r b x z y e l query target)
    (goodLow a (pg) r b x z l query target)
  obtain ⟨dz,e,tg⟩ := u.r.sound.prev _ hr _ sel
  have he := (memHead a.W a.F f a.writes (u.r.sound.source _ dz.1) tg).2
  obtain ⟨d,_,k,least⟩ := (namesPaid a.W).wf Y
    ⟨e,he,(eq _).mpr ⟨z,⟨R5TRAdvance.refl _ _ _ _ _,use.choose_spec.2.2,sel,tg⟩,start,beginPath ..⟩⟩
  obtain ⟨y,good⟩ := (eq _).mp k
  have along := good.1
  by_cases labEq : d = b
  · subst d
    obtain ⟨i,rfl⟩ := coordinate tr hr along.2.2.1 along.2.2.2 pick
    exact ⟨i,good⟩
  have dx := u.r.sound.source _ h.hit.1.1
  have hb := (memHead a.W a.F f a.writes dx h.hit.2).2
  have dy := u.r.sound.source _ (u.r.sound.prev _ hr _ along.2.2.1).1.1
  have ok := read _ _ good labEq
  obtain ⟨gt,next⟩ := (forward (a:=a) dx dy m hj lab along.2.1 good.2.1 along.2.2.2 ok).resolve_left labEq
  obtain ⟨q',tok',rfl,token,moms⟩ := (project tr hr along.2.2.1 along.2.2.2).1.resolve_left
    (fun first => first _ hb gt h.bad)
  obtain ⟨w,d',⟨i,ew,⟨l',u₀,v₀,_,d₀,g₀,hx',eq₀,_,pt⟩,an⟩,mw,tw,hd,lt⟩ :=
    used u.r.sound hr token (fun i _ => moms i) dy along.2.2.2
  have par : Parent f y ((atR) y) w := ⟨l',v₀,u₀,d₀,g₀,hx',ew.trans eq₀,pt⟩
  have edge : Hop a (pg) r b y w := ⟨mw,par,q',tok',i,token,along.2.2.2,gt,ew⟩
  exact (least _ hd lt ((eq _).mpr ⟨w,⟨along.1.next edge,along.2.1.trans an,mw,tw⟩,
    next w par,append good.2.2 edge ok⟩)).elim
end
end R5TRParentCover
