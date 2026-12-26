import R5TRAssembly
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

/-- Read a bit backwards, retaining the preselection row and its admission reason. -/
def ReadAt (a : Start f facts) (p : Page G) (r : M.R) := ∀ x, G.edge p.marks r x →
  ∃ b, (names a.W).has b ∧ (p.First a r b ∨ p.Keep a r b) ∧
    ∃ v, Chosen G a.P (p.row a r b) v ∧ ∃ i, G.col v i = x

theorem start (a : Start f facts) (r : M.R) : ReadAt a (Page.start a) r := by
  intro x mark
  obtain ⟨b,hb,pick⟩ := (selectedAt _ _ _ _).mp ((Page.startAt a _ _).mp mark)
  obtain ⟨adm,h⟩ := (R5TRBooks.read a.chart (endHere G) hb x).mp pick
  refine ⟨b,hb,?_,by rwa [Page.startRow]⟩
  rcases adm with ⟨⟨q,tok,e,v,k⟩,_⟩|first
  · refine .inr ⟨q,tok,e,v,?_⟩
    intro i
    obtain ⟨d,y,hd,_,u,z⟩ := k i
    exact ⟨y,u,(Page.startAt a _ _).mpr ((selectedAt _ _ _ _).mpr ⟨d,hd,z⟩)⟩
  exact .inl (fun d hd l => by rw [Page.startRow]; exact first d hd l)

theorem slice {D : Slice G} {K : M.F} (h : Chart G (D.schedule a) (D.rule a) K)
    (hr : D.A.has r) : ReadAt a (D.page a K) r := by
  intro x mark
  obtain ⟨b,hb,v⟩ := (Slice.marksAt _ _ _ _).mp mark
  obtain ⟨adm,w⟩ := (Slice.read h hr hb x).mp v
  refine ⟨b,hb,?_,by rwa [←Slice.poolEq]⟩
  rcases adm with first|⟨q,tok,e,g,k⟩
  · exact .inl (fun d hd l => by rw [←Slice.poolEq]; exact first d hd l)
  refine .inr ⟨q,tok,e,g,?_⟩
  intro i
  obtain ⟨d,y,hd,_,u,z⟩ := k i
  exact ⟨y,u,(Slice.marksAt _ _ _ _).mpr ⟨d,hd,z⟩⟩

theorem carry (h : ReadAt a p t) (mark : ∀ x, G.edge d.marks r x ↔ G.edge p.marks t x)
    (cut : ∀ x, d.cursor.atCut r x = p.cursor.atCut t x)
    (dom : ∀ x, d.XAt r x ↔ p.XAt t x) : ReadAt a d r := by
  have eq (b) : d.row a r b = p.row a t b := by
    refine axisEq ?_ ?_
    · intro x; simp only [Page.row,dom,cut]
    intro x y; simp only [Page.row,Page.cmp,cut]
  simp only [ReadAt,mark,Page.First,Page.Keep,Page.Family,eq] at h ⊢
  exact h

theorem read (tr : J.Trace n s u) (hr : u.r.p.axis.has r) : ReadAt a u.r.p r := by
  induction tr generalizing r with
  | origin => exact start a r
  | @push n s u v K pay h ih =>
    let D := J.slice n s (cutsPaid G _ _ a.w u.paid pay)
    let p := D.page a K
    change ReadAt a (u.r.p.join p) r
    rcases hr with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩
    · exact carry (ih hr) (u.r.p.markL p r) (u.r.p.cutL p r) (u.r.p.xLeft p r)
    exact carry (slice (D:=D) (a:=a) h hr) (u.r.p.markR p r) (u.r.p.cutR p r)
      (u.r.p.xRight p u.r.sound u.r.lastAt (funext fun x => propext (u.out x)) r hr)

theorem choose (sound : p.Sound a) (bad : Bad G (p.row a r b)) :
    ∃! v, Chosen G a.P (p.row a r b) v := by
  have low : (p.row a r b).Defined := by
    rw [←Page.rowAt sound]; exact R5TRTerminal.Initial.defined _ _ _
  exact chooseBad G a.P _ a.price.paid low (fun _ h => a.price.support _ (sound.source _ h.1.1)) bad

theorem project (tr : J.Trace n s u) (hr : u.r.p.axis.has r) (mark : G.edge u.r.p.marks r x)
    (tag : Tag f x (u.r.p.cursor.atCut r x) b) :
    (u.r.p.First a r b ∨ u.r.p.Keep a r b) ∧
      ∃ v, Chosen G a.P (u.r.p.row a r b) v ∧ ∃ i, G.col v i = x := by
  obtain ⟨d,_,adm,v,k,i,rfl⟩ := read tr hr _ mark
  have src := u.r.sound.source _ (k.1.1 i).1.1
  obtain rfl := R5TRBooks.unique facts (memHead a.W a.F f a.writes src (k.1.1 i).2)
    (memHead a.W a.F f a.writes src tag)
  exact ⟨adm,v,k,i,rfl⟩

theorem coordinate (tr : J.Trace n s u) (hr : u.r.p.axis.has r) (mark : G.edge u.r.p.marks r x)
    (tag : Tag f x (u.r.p.cursor.atCut r x) b) (pick : Chosen G a.P (u.r.p.row a r b) v) :
    ∃ i, G.col v i = x := by
  obtain ⟨_,w,k,i,rfl⟩ := project tr hr mark tag
  exact ⟨i,congrArg (fun z => G.col z i) ((choose u.r.sound ⟨w,k.1⟩).unique pick k)⟩

theorem family (hr : u.r.p.axis.has r)
    (moms : ∀ i, M.upper (Register.mom G q i) (a.mothersOf s)) : u.r.p.Family r q := by
  intro i
  obtain ⟨j,h⟩ := (u.projects _).mp (moms i)
  refine ⟨_,(R5TRBooks.sides G _ (G.numeral j)).1,?_⟩
  rcases u.r.lastAt.max _ hr with rfl|l
  · exact h
  exact (u.r.sound.prev _ u.r.lastAt.mem _ h).1.2 _ hr l

theorem offered (h : a.Offers n (a.mothersOf s) q) (i : M.N) :
    M.upper (Register.mom G q i) (a.mothersOf s) := by
  obtain ⟨p,j,x,h,e⟩ := h.1 i
  rw [Register.mom,e,(Rows.fields _ _ _).2]; exact h.1

theorem final (h : Chosen G a.P u.r.mothers q) (i : M.N) :
    M.upper (Register.mom G (Request.allSlots G q) i) (a.mothersOf s) :=
  (u.projects _).mpr (u.r.picked h i)

end
end R5TRAdvance
