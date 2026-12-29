import R5KFullRouteInput
import R5KFullRouteSpace

/-! Convert adaptive, branch-dependent responses to one simultaneous
order embedding, and realize the converse on the original schedule. -/
set_option autoImplicit false
noncomputable section
namespace R5KFullRoute
open R5KLowerRestart R5KLowerRestart.Route R5KLowerRestart.FairRun
open Ordinal OmegaY.PTO.Gap
variable {P : Route} {G H : Stage} {z : ℕ → P.Name} {i j : ℕ}

theorem Drop.sound (d : Drop G i H j) (f : P.Fair) (m : Realized G z) (l : i < G.width) :
    j < H.width ∧ ∃ w : ℕ → P.Name, Realized H w ∧ w j < z i := by
  induction d generalizing z with
  | stop k => exact ⟨k.trans l,z,m,(m.model f).inc _ _ k l⟩
  | wait h _ ih =>
    obtain ⟨w,a,t⟩ := m.next f (Job.turn h)
    obtain ⟨u,v,c,s⟩ := ih a ((Job.turn h).range l)
    exact ⟨u,v,c,s.trans_eq (t _)⟩

abbrev D := Set.Iio b
abbrev OrderD := IsWellOrder D (· < ·)
abbrev mass (o : OrderD) := OT route o

theorem launch : Realized initial (fun i => if i = 0 then a else b) :=
  root route.start graph.initial

variable {Q : Declared.Order} {R : Row Q → Stage → ℕ → Prop}

def admits (R : Row Q → Stage → ℕ → Prop) (x : Row Q) (y : D) :=
  ∃ G i, ∃ z : ℕ → X, Realized G z ∧ i < G.width ∧ R x G i ∧ z i = y.val

theorem Replies.embedding (d : Replies Q R) (o : OrderD) :
    ∃ e : Prior Q ↪r ((· < ·) : D → D → Prop), ∀ x, admits R x (e x) := by
  letI := Q.wo
  letI := o
  have use (x : Row Q) : {y | admits R x y}.Nonempty := by
    obtain ⟨G,i,h,t⟩ := d.start x
    obtain ⟨l,z,m,k⟩ := h.sound fair launch (by decide)
    exact ⟨⟨_,k⟩,G,i,z,m,l,t,rfl⟩
  choose e he least using fun x => o.wf.has_min {y | admits R x y} (use x)
  have inc (x y) (l : Prior Q x y) : e x < e y := by
    obtain ⟨G,i,z,m,v,t,w⟩ := he y
    obtain ⟨H,j,h,s⟩ := d.step t v x l
    obtain ⟨u,f,p,k⟩ := h.sound fair m v
    have sub := k.trans_eq w
    let b' : D := ⟨f j,sub.trans (e y).property⟩
    exact lt_of_le_of_lt (not_lt.mp (least x b' ⟨H,j,f,p,u,s,rfl⟩)) sub
  exact ⟨RelEmbedding.ofMonotone e inc,he⟩

theorem delay (x : X) {s t : ℕ} (h : s ≤ t) (b : x.born ≤ s) (l : j < route.pos x t) :
    Drop (route.graph s) (route.pos x s) (route.graph t) j := by
  induction h using Nat.decreasingInduction with
  | self => exact .stop l
  | of_succ s _ ih =>
    have z := ih (b.trans (Nat.le_succ _))
    rw [next b] at z
    exact .wait (eligible (run s) s) z

theorem reply {s : ℕ} {x y : X} (h : x.born ≤ s) (l : y < x) :
    ∃ t, y.born ≤ t ∧ Drop (route.graph s) (route.pos x s) (route.graph t) (route.pos y t) :=
  ⟨max s y.born,le_max_right ..,delay x (le_max_left ..) h
    ((lt_at (le_max_right ..) (h.trans (le_max_left ..))).mp l)⟩

theorem plays (e : Prior Q ↪r ((· < ·) : D → D → Prop)) : Handles Q := by
  let A (x : Row Q) (G : Stage) (i : ℕ) := ∃ t, (e x).val.born ≤ t ∧
    G = route.graph t ∧ i = route.pos (e x).val t
  refine ⟨A,?_,?_⟩
  · intro x
    obtain ⟨t,k,h⟩ := reply (x := b) (s := 0) le_rfl (e x).property
    exact ⟨_,_,h,t,k,rfl,rfl⟩
  rintro x G i ⟨s,m,rfl,rfl⟩ _ y l
  obtain ⟨t,k,h⟩ := reply m (y := (e y).val) (e.map_rel_iff.mpr l)
  exact ⟨_,_,h,t,k,rfl,rfl⟩

theorem exact (o : OrderD) : Handles Q ↔ Q.otp ≤ mass o := by
  letI := o
  letI := Q.wo
  constructor
  · rintro ⟨R,d⟩
    obtain ⟨e,_⟩ := d.embedding o
    exact e.ordinal_type_le
  intro h
  obtain ⟨e⟩ := type_le_iff'.mp h
  exact plays e

#print axioms Replies.embedding
#print axioms exact
end R5KFullRoute
