import R5TRAdvanceAbsent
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
open R5TRCursor (Made fromTrace)
local notation "pg" => u.r.p
local notation "tag" => stamp G (G.pair q tok)
local notation "j₀" => u.r.p.cursor.atCut t x
local notation "j₁" => u.r.p.cursor.atCut r x

structure Drop (u : Program.State a s) (n : ℕ) (q tok t r x b : M.R) : Prop where
  adj : Adj u.r.p.axis t r
  old : (u.r.p.row a t (stamp G (G.pair q tok))).has x
  hit : (u.r.p.row a r b).has x
  lt : (names a.W).lt b (stamp G (G.pair q tok))
  before : ∃ w i, Chosen G a.P (u.r.p.row a t (stamp G (G.pair q tok))) w ∧ G.col w i = x
  bad : Bad G (u.r.p.row a r b)
  step : u.r.p.cursor.atCut r x = R.S (u.r.p.cursor.atCut t x)
  event : ∃ c, Made a n s u c ∧ c.right (c.boundary r) = r ∧
    c.word x (u.r.p.cursor.atCut t x) = c.boundary r ∧
    R5TRDictionary.decode a n (c.colour x (u.r.p.cursor.atCut t x)) = Span.key a x (u.r.p.cursor.atCut t x) ∧
    (u.r.run c (G.pair q tok)).AppendAt (sum G (point G) s.colors) x (u.r.p.cursor.atCut t x) (c.boundary r)

theorem drop (tr : (R5TRCursor.program a).Trace n s u)
    (e : Adj (pg).axis t r) (old : ((pg).row a t tag).has x)
    (hit : ((pg).row a r b).has x) (lt : (names a.W).lt b tag)
    (bad : Bad G ((pg).row a r b)) : Drop u n q tok t r x b := by
  obtain ⟨c,v,h⟩ := fromTrace tr
  let α := G.pair q tok
  have cl := u.r.clock c α (h α)
  have d := (u.r.dom c α _ _).mpr hit.1
  have prev := (u.r.dom c α _ _).mpr old.1
  have src := u.r.sound.source _ old.1.1
  have ne : j₁ ≠ j₀ := by
    intro same
    have z : Tag f x j₀ b := by rw [←same]; exact hit.2
    have eq := R5TRBooks.unique facts (memHead a.W a.F f a.writes src z)
      (memHead a.W a.F f a.writes src old.2)
    rw [eq] at lt
    exact (namesPaid a.W).order.irrefl _ (.inr (stamped a.W _)) lt
  obtain ⟨step,bound⟩ := (Run.advance cl e.2.1 ⟨e.1,e.2.2⟩ d prev).resolve_left ne
  have member := (project tr e.1 (hit.1.2 _ e.1 e.2.2.1) old.2).2
  obtain ⟨k,H,slot,_⟩ := old.2.resolve_left (fun z => notAbsent a.W (stamped a.W _) z.2)
  have active : j₀ < j₁ := by
    change j₁ = R.S j₀ at step
    rw [step,R.s]; exact R.M.lt_next _
  obtain ⟨right,key,app⟩ := Run.pushes cl (R5TRDictionary.ink v α) e.2.1 ⟨e.1,e.2.2⟩ d prev
    (k:=k) (H:=H) slot active
  exact ⟨e,old,hit,lt,by obtain ⟨w,g,i,e⟩ := member; exact ⟨w,i,g,e⟩,
    bad,step,c,v,right,bound,key,app⟩

end
end R5TRAdvance
