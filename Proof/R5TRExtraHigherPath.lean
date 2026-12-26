import R5TRExtraHigherScan
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 6500
namespace R5TRExtraHigher
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRHigher R5TRHigher.Join R5TRRegistration R5TRPropagate R5TRFibres R5TRTrack
open R5TRBooks (domain domainAt names namesPaid col notAbsent absent)
open R5TRExtraStart
open Port.R5TRAssembly (Start Program)
open Port.R5TRAdvance
open Port.R5TRBooks (memHead earlierName refMem)
open Core.R5TRPrice (Ancestor)
open Core.R5TRNest (Logged seesEarlier)
open Core.R5TRBooks (Tag)
open R5TRAdvance (Parent Aim pointed)
open R5TRAdvanceCover (RouteGoal PathAt Reached)
open Core.R5TRAdvanceCover (canReach readMother followed conserved)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s}
  {n : ℕ} {r t b x y v q tok z e A : M.R} {l D L i j k : M.N}
local notation "pg" => u.r.p
local notation "j₀" => u.r.p.cursor.atCut t x
local notation "j₁" => u.r.p.cursor.atCut r x
local notation "atR" => u.r.p.cursor.atCut r
local notation "K" => Table.key (G:=G)

/-- 实选别名必须由本页的母族给出。旧槽只需实际回母，不要求容纳关系。 -/
def Used (f : Frame path R) (x : M.R) (j : M.N) (q y : M.R) := ∃ i,
  G.col y G.zero = Register.mom G q i ∧ Parent f x j y ∧ Ancestor f x y

theorem used {p : R5TRAssembly.Page G} (sound : Port.R5TRAssembly.Page.Sound p a) (hr : p.axis.has r)
    (token : G.edge (tokens a.W a.F) q tok) (fam : p.Family r q)
    (src : M.upper x (domain a.W a.F f)) (old : Tag f x j (stamp G (G.pair q tok))) :
    ∃ y e, Used f x j q y ∧ G.edge p.marks r y ∧ Tag f y (p.cursor.atCut r y) e ∧
      (names a.W).has e ∧ (names a.W).lt e (stamp G (G.pair q tok)) := by
  obtain ⟨i,s,u,v,_,d,g,hx,eq,_,_,pt,anc⟩ := R5TRExtraColors.originAt facts a.writes src old
  obtain ⟨y,h,m⟩ := fam i
  obtain ⟨dx,e,tg⟩ := sound.prev _ hr _ m
  obtain ⟨β,⟨hb,w⟩,lt⟩ := ((tokenAt _ _ _ _).mp token).1 i
  rw [←show _ = Rows.mother G (G.col q i) from h] at w
  exact ⟨y,e,⟨i,h,⟨s,v,u,d,g,hx,h.trans eq,pt⟩,anc y h⟩,m,tg,
    (memHead a.W a.F f a.writes (sound.source _ dx.1) tg).2,earlierName a.writes hb w lt tg⟩

theorem goal (h : Drop u n q tok t r x b) (ne : b ≠ absent G)
    (use : Used f x j₀ q z) :
    ∃ l L D A j, Logged f x l L D A ∧ j < L ∧ G.col A j = b ∧
      Aim f l (R.pair (R.M.atIndex D L) j₁) (R.M.atIndex D j) z := by
  have dx := u.r.sound.source _ h.old.1.1
  obtain ⟨l,L,D,A,m⟩ := Port.R5TRNest.logged a.writes dx
  obtain ⟨i,H,hi,sig,old⟩ := m.tag h.old.2 (notAbsent a.W (stamped a.W _))
  obtain ⟨j,J,hj,lab,hit⟩ := m.tag h.hit.2 ne
  have lt : j < i := (Port.R5TRNest.Logged.below m a.writes dx hi hj).mp (by rw [lab,sig]; exact h.lt)
  have s₀ := (slot_of_column R facts m.2.2 _).trans old
  have s₁ := (slot_of_column R facts m.2.2 _).trans hit
  rw [h.step] at s₁
  have p₀ := seesEarlier facts m.1 hi le_rfl
  obtain ⟨k,path⟩ := R5TRAdvance.Native.route facts (f.p.valid l) m.2.2 s₀ s₁ p₀ (seesEarlier facts m.1 hj le_rfl)
  obtain ⟨_,_,⟨_,_,_,_,_,ex,eg,pt⟩,_⟩ := use
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans m.2.1)
  rw [pointed pt s₀ p₀] at eg
  refine ⟨_,_,_,_,_,m,hj,lab,_,_,k,eg,(m.1.record facts).increasing facts _ _ lt hi.le,?_⟩
  rw [h.step]; exact path
variable {B : M.N}
local notation "adr" => R.M.atIndex D
theorem findReach (tr : (Port.R5TRCursor.program a).Trace n s u) (h : Drop u n q tok t r x b)
    (src : Used f x j₀ q z) (sel : G.edge (pg).marks r z)
    (pick : Chosen G a.P (Port.R5TRAssembly.Page.row (pg) a r b) v)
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
    ⟨e,he,(eq _).mpr ⟨z,⟨Port.R5TRAdvance.refl _ _ _ _ _,src.choose_spec.2.2,sel,tg⟩,start,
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
      obtain ⟨_,v',vLt,_⟩ := Port.R5TRAdvance.project tr hr along.2.2.1 along.2.2.2
      exact (absentFirst a (pg) r _ hname (no ▸ lt) ⟨v',vLt.1⟩).elim
    obtain ⟨hj,lab,_⟩ := init.resolve_left no
    obtain ⟨gt,next⟩ := (forward (a:=a) dx dy m hj lab along.2.1 (aim.resolve_left no)
      along.2.2.2 ok).resolve_left done
    exact ⟨gt,fun w v => .inr (next w v)⟩
  obtain ⟨q',tok',rfl,token,moms⟩ := (Port.R5TRAdvance.project tr hr along.2.2.1 along.2.2.2).1.resolve_left
    (fun first => first _ hb prog.1 h.bad)
  obtain ⟨w,d',⟨i,ew,par,an⟩,mw,tw,hd,lt⟩ :=
    used u.r.sound hr token moms dy along.2.2.2
  have step := along.1.next ⟨mw,par,q',tok',i,token,along.2.2.2,prog.1,ew⟩
  exact (least _ hd lt ((eq _).mpr ⟨w,⟨step,along.2.1.trans an,mw,tw⟩,
    followed (a:=a) (u:=u) (r:=r) way ok par dy,prog.2 w par⟩)).elim
end
end R5TRExtraHigher
