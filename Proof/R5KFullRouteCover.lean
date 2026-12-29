import R5KFullRouteBatch

/-! A Turn may arbitrarily weaken or discard facts. Its next register need
not be finite. Keep a finite upper cover obtained by issuing the full Job. -/
set_option autoImplicit false
noncomputable section
namespace R5KFullRoute
open R5KLowerRestart R5KLowerRestart.Route Price
variable {P : Route} {G H F : Stage} {z : ℕ → P.Name} {p : Price} {i j : ℕ}

structure Cover (F G : Stage) : Prop where
  width : F.width = G.width
  reg : ∀ {i j p}, G.reg i j p → ∃ q, F.reg i j q ∧ p ≤ q

theorem Cover.paid (s : Cover F G) (h : Paid G i j p) : Paid F i j p := by
  obtain ⟨a,q,r,l,b⟩ := h
  obtain ⟨u,v,w⟩ := s.reg r
  exact ⟨a,u,v,l.trans w,b⟩

theorem Cover.valid (s : Cover F G) (r : Turn G H) : r.job.Valid F :=
  ⟨r.above,s.paid r.control,fun e he => ⟨s.paid (r.legal e he).1,(r.legal e he).2⟩⟩

theorem Cover.next (s : Cover F G) (r : Turn G H) : Cover (Job.issue (s.valid r)) H := by
  refine ⟨by change F.width + (r.u-r.c) = _; rw [s.width,r.width],?_⟩
  intro i j p h
  rcases r.source h with ⟨x,y,q,k,rfl,rfl,l⟩|⟨q,k,b,l⟩|⟨q,k,rfl,l⟩
  · obtain ⟨u,v,w⟩ := s.reg k
    exact ⟨_,Job.Issued.right v,l.trans ((tag_lt r.job.old).monotone w)⟩
  · obtain ⟨u,v,w⟩ := s.reg k
    exact ⟨_,Job.Issued.left v b,l.trans w⟩
  exact ⟨_,Job.Issued.ends k,l⟩

structure Realized (G : Stage) (z : ℕ → P.Name) : Prop where
  witness : ∃ F, FiniteGraph F ∧ Cover F G ∧ Model F z

theorem Realized.model (d : Realized G z) (fair : P.Fair) : Model G z := by
  obtain ⟨F,_,s,h⟩ := d.witness
  exact ⟨fun _ _ l k => h.inc _ _ l (k.trans_eq s.width.symm),
    fun a b => h.paid fair (s.paid ⟨(G.valid a).2.2,_,a,le_rfl,b⟩)⟩

theorem Realized.next (fair : P.Fair) (d : Realized G z) (r : Turn G H) :
    ∃ w : ℕ → P.Name, Realized H w ∧ ∀ i, w (r.old i) = z i := by
  obtain ⟨F,fin,s,h⟩ := d.witness
  obtain ⟨w,m,a⟩ := advance fair fin h (Job.turn (s.valid r))
  exact ⟨w,⟨_,issued_finite (s.valid r) fin,s.next r,m⟩,a⟩

def seed (q : Price) (fit : FitsAt 1 q) : Stage where
  width := 2
  reg i j p := i = 0 ∧ j = 1 ∧ p = q
  valid := by rintro _ _ _ ⟨rfl,rfl,rfl⟩; exact ⟨by decide,by decide,fit⟩

theorem start {x y : P.Name} (f : FitsAt 0 p) (e : P.Edge x y (fun _ => p.key)) :
    Realized (seed p (f.mono (by decide))) (fun i => if i = 0 then x else y) := by
  have l := e.lt
  refine ⟨_,?_,⟨rfl,fun a => ⟨_,a,le_rfl⟩⟩,⟨?_,?_⟩⟩
  · apply (Set.finite_singleton (0,1,p)).subset
    rintro ⟨i,j,q⟩ ⟨rfl,rfl,rfl⟩; rfl
  · intro i j a b
    change j < 2 at b
    simp only [if_pos (show i = 0 by omega),if_neg (show j ≠ 0 by omega)]
    exact l
  rintro i j q ⟨rfl,rfl,rfl⟩ _
  rw [roll_const f]; exact e

theorem root (g : Initial G) {x y : P.Name} (e : P.Edge x y (fun _ => Price.top.key)) :
    Realized G (fun i => if i = 0 then x else y) := by
  obtain ⟨F,fin,s,d⟩ := (start (top_fits 0) e).witness
  refine ⟨F,fin,⟨s.width.trans g.width.symm,?_⟩,d⟩
  intro i j p r
  have h := G.valid r
  have := g.width
  exact s.reg (by exact ⟨by omega,by omega,rfl⟩) |>.imp fun _ a => ⟨a.1,(g.first r).trans a.2⟩
end R5KFullRoute
