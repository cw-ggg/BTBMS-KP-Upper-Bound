import R5KCollapseRestart

/-! All three kinds of registration, with independent legality checks
for the requested and witnessing prices. -/
set_option autoImplicit false
namespace R5KCollapse
open QB QB.History QB.History.Phys Price
variable {G H : Stage} {z w : Site} {a b c j i n t x : ℕ} {p q : Price}

def unitSite : Site := ⟨⟨id,Function.injective_id⟩,Iff.rfl⟩

def compose (z w : Site) : Site := ⟨⟨z ∘ w,z.injective.comp w.injective⟩,by
  intro a b; exact z.le_iff_le.trans w.le_iff_le⟩

theorem tag_unit (p : Price) : tag unitSite p = p := by
  apply Price.ext
  change rename id p.word = p.word
  rw [rename,show moveRow (X := ℕ) id id = id from ?_,List.map_id]
  funext ⟨a,b⟩; cases b <;> simp [moveRow,moveSecond]

theorem tag_compose (z w : Site) (p : Price) : tag (compose z w) p = tag z (tag w p) := by
  apply Price.ext
  change rename (z ∘ w) p.word = rename z (rename w p.word)
  simp only [rename,List.map_map]
  apply List.map_congr_left
  rintro ⟨u,v⟩ _; cases v <;> simp [moveRow,moveSecond]

theorem site_fits (z : Site) (h : FitsAt (a+1) p) : FitsAt (z a+1) (tag z p) :=
  tag_fits h (Nat.lt_succ_self _)

@[ext] structure Job where
  c : ℕ
  u : ℕ
  β : Price
  req : Line

structure Job.Valid (G : Stage) (J : Job) : Prop where
  above : mark < J.β
  control : Paid G J.c J.u J.β
  legal : ∀ e ∈ J.req, Paid G e.1 J.u e.2 ∧ e.2 < J.β

def Job.map (J : Job) (z : Site) : Job :=
  ⟨z J.c,z J.u,tag z J.β,J.req.map fun e => (z e.1,tag z e.2)⟩

def Job.old (J : Job) : Site :=
  let f := shift J.c (J.u-J.c)
  have h : StrictMono f := fun _ _ => shift_strict _ _ _ _
  ⟨⟨f,h.injective⟩,h.le_iff_le⟩

def Turn.job (r : Turn G H) : Job := ⟨r.c,r.u,r.β,r.requests⟩

structure Full (r : Turn G H) : Prop where
  right : ∀ {a b q}, G.reg a b q → H.reg (r.old a) (r.old b) (tag r.job.old q)
  left : ∀ {a b q}, G.reg a b q → b < r.u → H.reg a b q
  ends : ∀ {a q}, (a,q) ∈ r.requests → H.reg a r.u q

namespace Job
variable {J : Job}

inductive Issued (G : Stage) (J : Job) : ℕ → ℕ → Price → Prop where
  | right {a b : ℕ} {p : Price} : G.reg a b p → Issued G J (J.old a) (J.old b) (tag J.old p)
  | left {a b : ℕ} {p : Price} : G.reg a b p → b < J.u → Issued G J a b p
  | ends {a : ℕ} {p : Price} : (a,p) ∈ J.req → Issued G J a J.u p

def issue (h : Valid G J) : Stage where
  width := G.width + (J.u - J.c)
  reg := Issued G J
  valid := by
    intro a b q v
    cases v with
    | @right x y p e =>
      obtain ⟨u,w,k⟩ := G.valid e
      refine ⟨J.old.strictMono u,?_,site_fits _ k⟩
      change shift J.c (J.u-J.c) y < _
      unfold shift; split <;> omega
    | left e _ =>
      obtain ⟨u,w,k⟩ := G.valid e
      exact ⟨u,by omega,k⟩
    | ends e =>
      have v := (h.legal _ e).1
      exact ⟨v.bounds.1,v.bounds.2.trans_le (Nat.le_add_right _ _),v.1⟩

def turn (h : Valid G J) : Turn G (issue h) where
  c := J.c
  u := J.u
  β := J.β
  above := h.above
  control := h.control
  requests := J.req
  legal := h.legal
  width := rfl
  source := by
    intro a b q v
    cases v with
    | right e => exact .inl ⟨_,_,_,e,rfl,rfl,le_rfl⟩
    | left e l => exact .inr (.inl ⟨_,e,l,le_rfl⟩)
    | ends e => exact .inr (.inr ⟨_,e,rfl,le_rfl⟩)

theorem full (h : Valid G J) : Full (turn h) :=
  ⟨fun e => Issued.right e,fun e l => Issued.left e l,fun e => Issued.ends e⟩

end Job
end R5KCollapse
