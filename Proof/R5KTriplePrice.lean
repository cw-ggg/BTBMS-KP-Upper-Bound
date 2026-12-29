import R5KTripleBase

/-! Strict relabellings on exactly the support suffice for the whole history. -/
set_option autoImplicit false
namespace R5KTriple
open QB QB.History R5KCollapse R5KCollapse.Route R5KCollapse.Price
variable {X Y : Type} [LinearOrder X] [LinearOrder Y] {U V : Word X}

theorem linear (X : Type) [LinearOrder X] : Linear ((· < ·) : X → X → Prop) :=
  ⟨lt_irrefl,lt_trans,lt_trichotomy⟩

private theorem restrict (A : X → Prop) (h : Run (· < ·) A U V) (k : Supported A U) :
    Run (fun x y => A x ∧ A y ∧ x < y) A U V := by
  induction h with
  | nil => exact .nil
  | cons e _ ih =>
    refine .cons ?_ (ih (run_supported e.run k))
    cases e with
    | act a =>
      apply Step.act
      cases a with
      | erase => exact .erase _
      | first q n hd => exact .first q n hd
      | second p n hd => exact .second p n hd
      | @write x q p hx lt =>
        apply Action.write p hx
        cases q with
        | label y => exact ⟨hx,k y ⟨_,List.mem_append_right _ List.mem_cons_self,rfl⟩,lt⟩
        | star => trivial
        | pos => contradiction

theorem Legal.rename {f : X → Y} (h : Legal U)
    (m : ∀ x y, Visible U x → Visible U y → x < y → f x < f y) : Legal (rename f U) := by
  obtain ⟨k,g⟩ := h
  have r := normalize (linear X) g (B := Visible U) (fun _ e => e)
  exact ⟨k,Generated.rename_map (fun x y e => m x y e.1 e.2.1 e.2.2)
    (run_mono (restrict _ r (fun x hx => (invisible_Z _ x hx).elim)) (fun _ _ => trivial))⟩

theorem left_price {f : X → X} (h : ∀ x, Visible U x → f x ≤ x) :
    rename f U = U ∨ Cheaper (rename f U) U := by
  induction U with
  | nil => exact .inl rfl
  | cons a U ih =>
    have claim : moveRow f id a = a ∨ rowLT (· < ·) (moveRow f id a) a := by
      rcases a with ⟨p,s⟩
      cases s with
      | label x =>
        rcases (h x ⟨_,List.mem_cons_self,rfl⟩).lt_or_eq with l|l
        · exact .inr (.inr ⟨by simp [moveRow],l⟩)
        exact .inl (by simp [moveRow,moveSecond,l])
      | _ => exact .inl (by simp [moveRow,moveSecond])
    change moveRow f id a :: rename f U = _ ∨ Cheaper (moveRow f id a :: rename f U) _
    rcases claim with e|e
    · rw [e]
      exact (ih fun x ⟨b,hb,he⟩ => h x ⟨_,List.mem_cons_of_mem _ hb,he⟩).imp
        (congrArg (List.cons a)) List.Lex.cons
    exact .inr (.rel e)

theorem left_lt {f : X → X} (l : Cheaper U V) (h : ∀ x, Visible U x → f x ≤ x) :
    Cheaper (rename f U) V := by
  rcases left_price h with e|e
  · rwa [e]
  exact List.lex_trans (linear X).row_trans e l

variable {n : ℕ} {P : Route n} {q r : Word P.Name} {a b c : P.Name}

theorem edge_lt (h : P.Edge a b q) : a < b := by
  obtain ⟨_,_,_,_,e,rfl,rfl,_⟩ := h
  exact P.node_strict e.bounds.1 e.bounds.2

theorem edge_fit (h : P.Edge a b q) : Supported (· ≤ a) q := by
  obtain ⟨s,i,j,p,e,rfl,rfl,rfl⟩ := h
  intro x hx
  obtain ⟨y,hy,rfl⟩ := rename_visible.mp hx
  rcases (Nat.le_of_lt_succ (e.1 _ hy)).lt_or_eq with l|l
  · exact (P.node_strict l (e.bounds.1.trans e.bounds.2)).le
  rw [l]

theorem edge_legal (h : P.Edge a b q) : Legal q := by
  obtain ⟨s,i,j,p,e,rfl,rfl,rfl⟩ := h
  exact Legal.rename (U := p.word) p.gen fun _ y _ hy l => P.node_strict l
    ((Nat.le_of_lt_succ (e.1 y hy)).trans_lt (e.bounds.1.trans e.bounds.2))

theorem edge_lower (fair : P.Fair) (e : P.Edge a b q) (leg : Legal r) (l : Cheaper r q)
    (fit : Supported (· ≤ a) r) : P.Edge a b r := by
  obtain ⟨u,w⟩ := e.eventually fair
  obtain ⟨v,k⟩ := eventually_all (R := fun x t => x.born ≤ t) (inventory r)
    (fun x _ => ⟨x.born,fun _ t => t⟩)
  let s := max u v
  obtain ⟨ha,hb,p,paid,eq⟩ := w s (le_max_left ..)
  have born : ∀ x, Visible r x → x.born ≤ s := fun x hx => k s (le_max_right ..) x (mem_inventory.mpr hx)
  let f (x : P.Name) := P.pos x s
  let t : Price := ⟨rename f r,leg.rename (fun x y hx hy m => (lt_at (born x hx) (born y hy)).mp m)⟩
  have ft : FitsAt (P.pos a s + 1) t := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := rename_visible.mp hi
    exact Nat.lt_succ_of_le (not_lt.mp fun g => (fit _ hx).not_gt ((lt_at ha (born _ hx)).mpr g))
  have rt : r = rename (P.node s) t.word := by
    change r = rename _ (rename _ r)
    rw [rename_twice]; exact (rename_same (fun x hx => node_pos (born x hx))).symm
  have vt : P.VisibleAt s r t := ⟨rt,ft.mono (width ha)⟩
  have less := vt.lt (visible_at paid eq) l
  obtain ⟨_,u',reg,le⟩ := paid
  exact ⟨s,_,_,t,⟨ft,u',reg,less.le.trans le⟩,(node_pos ha).symm,(node_pos hb).symm,rt⟩

theorem E.lt (e : E P q a b) : a < b := by
  induction e with
  | single h => exact edge_lt h
  | tail _ h ih => exact ih.trans (edge_lt h)

theorem E.legal (e : E P q a b) : Legal q := by
  cases e with
  | single h | tail _ h => exact edge_legal h

theorem E.fit (e : E P q a b) : Supported (· ≤ a) q := by
  induction e with
  | single h => exact edge_fit h
  | tail _ _ ih => exact ih

theorem E.trans (e : E P q a b) (h : E P q b c) : E P q a c := Relation.TransGen.trans e h

theorem E.lower (e : E P q a b) (fair : P.Fair) (leg : Legal r) (l : Cheaper r q)
    (fit : Supported (· ≤ a) r) : E P r a b := by
  induction e with
  | single h => exact .single (edge_lower fair h leg l fit)
  | tail t h ih => exact Relation.TransGen.tail ih (edge_lower fair h leg l fun x hx =>
      (fit x hx).trans (E.lt t).le)

end R5KTriple
