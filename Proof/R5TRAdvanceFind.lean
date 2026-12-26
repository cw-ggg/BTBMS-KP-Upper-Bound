import R5TRAdvancePath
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
variable {z e : M.R} {j : M.N}
open OmegaY.PTO.Gap.SetTree (Term)

def Origin (f : Frame path R) (x : M.R) (j : M.N) (m : M.R) := ∃ s u v k d g,
  G.col x G.zero = mother G s v d ∧ m = mother G s u g ∧
  R5TRTrack.InHeight R (R.pair u k) v ∧ f.Points s v j u

def Support (f : Frame path R) (p : Page G) (r x : M.R) (j : M.N) (q : M.R) :=
  ∀ i, Origin f x j (Register.mom G q i) →
    ∃ y, G.col y G.zero = Register.mom G q i ∧ G.edge p.marks r y

/-- Only the alias for a used mother is read here. -/
def Used (f : Frame path R) (x : M.R) (j : M.N) (q y : M.R) := ∃ i,
  G.col y G.zero = Register.mom G q i ∧ Origin f x j (Register.mom G q i) ∧ Ancestor f x y

theorem used (sound : p.Sound a) (hr : p.axis.has r)
    (token : G.edge (tokens a.W a.F) q tok) (fam : Support f p r x j q)
    (src : M.upper x (domain a.W a.F f)) (old : Tag f x j (stamp G (G.pair q tok))) :
    ∃ y e, Used f x j q y ∧ G.edge p.marks r y ∧ Tag f y (p.cursor.atCut r y) e ∧
      (names a.W).has e ∧ (names a.W).lt e (stamp G (G.pair q tok)) := by
  obtain ⟨i,s,u,v,k,d,g,hx,eq,_,inside,pt,anc⟩ := originAt facts a.writes src old
  have o : Origin f x j (Register.mom G q i) := ⟨s,u,v,k,d,g,hx,eq,inside,pt⟩
  obtain ⟨y,h,m⟩ := fam i o
  obtain ⟨dx,e,tg⟩ := sound.prev _ hr _ m
  obtain ⟨β,⟨hb,w⟩,lt⟩ := ((tokenAt _ _ _ _).mp token).1 i
  rw [←show _ = Rows.mother G (G.col q i) from h] at w
  exact ⟨y,e,⟨i,h,o,anc y h⟩,m,tg,
    (memHead a.W a.F f a.writes (sound.source _ dx.1) tg).2,earlierName a.writes hb w lt tg⟩

def Along (a : Start f facts) (p : Page G) (r b x z y e : M.R) :=
  Walk a p r b z y ∧ Ancestor f x y ∧ G.edge p.marks r y ∧ Tag f y (p.cursor.atCut r y) e

theorem alongLow (a : Start f facts) (p : Page G) (r b x z : M.R) :
    Unary (M:=M) (fun e => ∃ y, Along a p r b x z y e) := by
  intro _ _ _ e
  refine exR ?_
  intro _ _ _ h _ y
  exact (walkLow a p r b z y).and ((ancestorLow f x y).and
    (((Real.const r).edge G (real y) (Term.const _)).and
      (tagLow f (real y) (p.cursor.low (Real.const r) (real y)) (real (h.real e)))))

/-- Stop upon reaching or passing the requested label. The walk is internal,
so the minimum need not be reached after a standard number of edges. -/
theorem find (tr : J.Trace n s u) (hr : u.r.p.axis.has r)
    (hb : (names a.W).has b) (bad : Bad G (u.r.p.row a r b))
    (anc : Ancestor f x z) (sel : G.edge u.r.p.marks r z) :
    ∃ y e, Along a u.r.p r b x z y e ∧ (e = b ∨ (names a.W).lt e b) := by
  obtain ⟨D,eq⟩ := unary_family G.low (P:=fun e => ∃ y, Along a u.r.p r b x z y e)
    (alongLow a u.r.p r b x z)
  obtain ⟨src,e,tg⟩ := u.r.sound.prev _ hr _ sel
  have h := (memHead a.W a.F f a.writes (u.r.sound.source _ src.1) tg).2
  obtain ⟨d,hd,k,least⟩ := (namesPaid a.W).wf D
    ⟨e,h,(eq _).mpr ⟨z,refl _ _ _ _ _,anc,sel,tg⟩⟩
  obtain ⟨y,walk,earlier,mark,tag⟩ := (eq _).mp k
  refine ⟨y,d,⟨walk,earlier,mark,tag⟩,?_⟩
  rcases (namesPaid a.W).order.tri _ _ hd hb with l|e|l
  · exact .inr l
  · exact .inl e
  obtain ⟨q,tok,rfl,token,moms⟩ := (project tr hr mark tag).1.resolve_left
    (fun first => first _ hb l bad)
  have dy := u.r.sound.source _ (u.r.sound.prev _ hr _ mark).1.1
  obtain ⟨v,g,⟨i,ev,⟨s,u₀,v₀,_,d₀,g₀,hx,eq₀,_,pt⟩,an⟩,mv,tv,hg,lt⟩ := used u.r.sound hr token (fun i _ => moms i) dy tag
  exact (least _ hg lt ((eq _).mpr ⟨v,walk.next ⟨mv,⟨s,v₀,u₀,d₀,g₀,hx,ev.trans eq₀,pt⟩,q,tok,i,token,tag,l,ev⟩,
    earlier.trans an,mv,tv⟩)).elim

/-- A first bad row, in particular the absent row, cannot be skipped. -/
theorem first (tr : J.Trace n s u) (hr : u.r.p.axis.has r)
    (init : u.r.p.First a r b) (anc : Ancestor f x z) (sel : G.edge u.r.p.marks r z)
    (pick : Chosen G a.P (u.r.p.row a r b) v) :
    ∃ i, Along a u.r.p r b x z (G.col v i) b := by
  have h := pick.1.1 G.zero
  have hb := (memHead a.W a.F f a.writes (u.r.sound.source _ h.1.1) h.2).2
  obtain ⟨y,e,g,l⟩ := find tr hr hb ⟨v,pick.1⟩ anc sel
  rcases l with rfl|l
  · obtain ⟨i,rfl⟩ := coordinate tr hr g.2.2.1 g.2.2.2 pick
    exact ⟨i,g⟩
  obtain ⟨_,w',s,_⟩ := project tr hr g.2.2.1 g.2.2.2
  have he := (memHead a.W a.F f a.writes
    (u.r.sound.source _ (u.r.sound.prev _ hr _ g.2.2.1).1.1) g.2.2.2).2
  exact (init _ he l ⟨w',s.1⟩).elim

theorem absentFirst (a : Start f facts) (p : Page G) (r : M.R) : p.First a r (absent G) := by
  rintro d _ (⟨_,h|h⟩|⟨_,h,_⟩)
  · exact (notAbsent a.W h rfl).elim
  · exact (h.1 rfl).elim
  exact (notAbsent a.W h rfl).elim

/-- A noninitial bad row can be missed only by a physical response
strictly below the destination, along this particular selected walk. -/
theorem locate (tr : J.Trace n s u) (hr : u.r.p.axis.has r)
    (anc : Ancestor f x z) (sel : G.edge u.r.p.marks r z)
    (pick : Chosen G a.P (u.r.p.row a r b) v)
    (guard : b ≠ absent G → ¬u.r.p.First a r b → ∀ y e,
      Along a u.r.p r b x z y e → ¬(names a.W).lt e b) :
    ∃ i, Along a u.r.p r b x z (G.col v i) b := by
  by_cases init : u.r.p.First a r b
  · exact first tr hr init anc sel pick
  have ne : b ≠ absent G := fun eq => init (eq.symm ▸ absentFirst a _ _)
  have h := pick.1.1 G.zero
  have hb := (memHead a.W a.F f a.writes (u.r.sound.source _ h.1.1) h.2).2
  obtain ⟨y,e,g,l⟩ := find tr hr hb ⟨v,pick.1⟩ anc sel
  obtain rfl := l.resolve_right (guard ne init _ _ g)
  obtain ⟨i,rfl⟩ := coordinate tr hr g.2.2.1 g.2.2.2 pick
  exact ⟨i,g⟩
end
end R5TRAdvance
