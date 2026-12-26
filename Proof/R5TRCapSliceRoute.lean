import R5TRPhysicalCoverBridge
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRCapSlice
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5TRTrack R5TRPhysicalCover
noncomputable section

/-- The truncated outer path, with an arbitrary terminal forest. -/
def surround (Z : Expr) (r : Route) : Expr → Expr :=
  r.foldr (fun a next X =>
    let h := (lookup X a).getD (0,.nil)
    closeAt X a.1 a.2 h.1 (next h.2)) (fun _ => Z)

theorem surroundCons (Z : Expr) (r : Route) (a : ℕ × ℕ) (X : Expr) :
    surround Z (a :: r) X =
      let h := (lookup X a).getD (0,.nil)
      closeAt X a.1 a.2 h.1 (surround Z r h.2) := rfl

variable {X Y H : Expr} {k p t u n : ℕ} {r : Route}

theorem substitute (fresh : List Column) (X : Expr) (k p t : ℕ) (r : Route) :
    ∃ Z, replace 0 0 fresh r.length (cap k p t r X) = surround Z r X := by
  induction r generalizing X with
  | nil => exact ⟨_,rfl⟩
  | cons a r ih =>
    obtain ⟨Z,e⟩ := ih ((lookup X a).getD (0,.nil)).2
    refine ⟨Z,?_⟩
    rw [cap_cons,surroundCons,List.length_cons]
    simp only [closeAt,replace,fixed0,fixedCol,bump,ite_self,Nat.add_zero,e]

theorem spliceSurround {g : Focus} (b : ℕ) (l : g.level = r.length)
    (e : splice b (cap k p t r X) g n = some Y) : ∃ Z, Y = surround Z r X := by
  unfold splice at e
  split at e
  · contradiction
  dsimp only at e
  split at e
  · contradiction
  rw [Option.some.injEq,l] at e
  rw [←e]
  exact substitute ..

theorem descendSlot {a : ℕ × ℕ} (e : slot X ((a :: r,t),k) = some (u,H)) :
    slot ((lookup X a).getD (0,.nil)).2 ((r,t),k) = some (u,H) := by
  simp only [slot,column,R5TRTrack.inside,List.foldl_cons,Option.bind_some] at e ⊢
  cases g : lookup X a with
  | none =>
    rw [g,Option.map_none] at e
    have h : ∀ l : Route, l.foldl (fun (o : Option Expr) z =>
        o.bind fun b => (lookup b z).map Prod.snd) none = none := by
      intro l; induction l <;> simp_all
    simp [h] at e
  | some v => simpa only [g,Option.map_some,Option.getD_some] using e

/-- A positive cut with an actual cell past it cannot become a special step. -/
theorem trace (p b : ℕ) (pos : 0 < k) (e : slot X ((r,t),k) = some (u,H)) :
    ∃ g, locate b (cap k p t r X) = some g ∧ g.special = false ∧ g.level = r.length := by
  induction r generalizing X b with
  | nil =>
    obtain ⟨c,get,atK⟩ := Option.bind_eq_some_iff.mp e
    change X.columns[t]? = some c at get
    have len := (List.getElem?_eq_some_iff.mp atK).1
    have ne : Column.ofEntries (c.entries.take k) ≠ .nil := by
      intro w
      have q := congrArg (fun d => d.entries.length) w
      rw [R5TRLastWord.entries,List.length_take,Column.entries,List.length_nil] at q
      omega
    simp [cap,closeAt,get,locate,ne]
  | cons a r ih =>
    obtain ⟨g,found,h,l⟩ := ih (b + (Expr.ofColumns (X.columns.take a.1)).columns.length + 1)
      (descendSlot e)
    rw [cap_cons]
    exact ⟨above g,by simp only [closeAt,locate,found],h,congrArg Nat.succ l⟩

theorem runSurround (b : ℕ) (pos : 0 < k) (e : slot X ((r,t),k) = some (u,H))
    (out : run b (cap k p t r X) n = some Y) : ∃ Z, Y = surround Z r X := by
  induction r generalizing X Y b with
  | nil => exact ⟨Y,rfl⟩
  | cons a r ih =>
    have step := descendSlot e
    obtain ⟨g,found,h,l⟩ := trace p (b + (Expr.ofColumns (X.columns.take a.1)).columns.length + 1)
      pos step
    rw [cap_cons] at out
    simp only [closeAt,run,found,h,Bool.false_eq_true,false_and,if_false,false_or] at out
    split at out
    · obtain ⟨D,recOut,rfl⟩ := Option.map_eq_some_iff.mp out
      obtain ⟨Z,rfl⟩ := ih _ step recOut
      exact ⟨Z,rfl⟩
    exact spliceSurround (r:=a :: r) (X:=X) (p:=p) (t:=t) (k:=k) (g:=above g) b
      (congrArg Nat.succ l) out
end
end R5TRCapSlice
