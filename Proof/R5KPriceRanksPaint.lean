import R5KPriceRanksStep
set_option autoImplicit false
noncomputable section
namespace R5KPriceRanks
open R5KLowerRestart R5KLowerRestart.Inner R5KLiveKeys BTBMS
variable {k m c : ℕ} {D : Word} {P R Q : Row} {z : Site} {f : ℕ → ℕ}

theorem paint_scan (s : StrictMono f) (P Q : Row) :
    scan (paint f P) (paint f Q) = paint f (scan P Q) := by
  induction P generalizing Q with
  | nil => simp [paint,scan]
  | cons x P ih =>
    induction Q with
    | nil => simp [paint,scan]
    | cons y Q sub =>
      have cons (a : ℕ × ℕ) (R) : paint f (a::R) = (a.1,f a.2)::paint f R := rfl
      rw [cons,cons,scan,scan]
      simp only [s.lt_iff_lt,s.injective.eq_iff,← cons]
      split
      · exact ih _
      split
      · exact ih _
      exact sub

theorem paint_push (f : ℕ → ℕ) (c d : ℕ) (R : Row) : paint f (push c d R) = push c d (paint f R) := by
  simp [paint,push,List.map_map,Function.comp_def]

theorem paint_block (s : StrictMono f) (D : Word) (c n : ℕ) (Q : Row) :
    (blocks D c Q n).map (paint f) = blocks (D.map (paint f)) c (paint f Q) n := by
  have eq : (D.map (paint f)).getD c [] = paint f (D.getD c []) := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]; cases D[c]? <;> rfl
  simp only [blocks,List.length_map,List.map_flatMap,Function.comp_def,List.map_cons,eq,
    paint_scan s,List.map_map,← List.map_drop]
  congr 1
  funext i
  split <;> simp [paint,push,List.map_map,Function.comp_def]
theorem transport (s : InRange k m z) (g : History k D) :
    History m (D.map (paint (changeLetter k m z))) := by
  let t := changeLetter k m z
  have l := change_strict s
  induction g with
  | start =>
    have e : changeLetter k m z (k+5) = m+5 := by simp [changeLetter]
    simpa [paint,e] using (History.start (i:=m))
  | drop _ h ih =>
    rw [List.map_append,List.map_singleton] at ih
    exact .drop ih (by simpa)
  | @cut W P c a B b n _ h j shell pos ih =>
    rw [List.map_append,List.map_singleton] at ih
    simp only [paint,List.map_append,List.map_cons] at ih
    change History m (W.map (paint t) ++ [paint t P ++ (c,t a)::paint t B]) at ih
    rw [List.map_append,paint_block l]
    have e : paint t (P ++ [(c,b)]) = paint t P ++ [(c,t b)] := by simp [paint]
    rw [show changeLetter k m z = t from rfl,e]
    refine .cut ih (by simpa) (l j) ?_ pos
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact l.monotone (shell _ hy)

theorem normalize {u : Key} (g : Certificate k u) : ∃ D, History k D ∧ Inner.print k D = u := by
  induction g with
  | initial => exact ⟨_,.start,rfl⟩
  | rung n => exact ⟨_,R5KVarySeed.ladder_history _ _,R5KVarySeed.ladder_key _ _⟩
  | helper _ a b => exact R5KLowerPrice.Bridge.aux_history a b
  | history s _ _ => exact ⟨_,s,rfl⟩
  | @move k m u f _ inc small ih =>
    obtain ⟨D,h,rfl⟩ := ih
    let z : Site := ⟨⟨f,inc.injective⟩,inc.le_iff_le⟩
    have h' : InRange k m z := small
    exact ⟨_,transport h' h,(rename_print h' _).symm⟩
namespace Axis
variable {X : Type} [LinearOrder X] {A : Axis X} {p q : Price} {v : ℕ → X}

theorem widen (h : A.Reads k D v) (le : k ≤ m) :
    A.Reads m (D.map (paint (changeLetter k m unitSite))) v := by
  refine ⟨by rw [List.length_map]; exact h.good,?_⟩
  intro i T e x hx
  rw [List.getElem?_map] at e
  obtain ⟨P,hp,rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,l⟩ := h.edge _ _ hp _ hy
  refine ⟨?_,?_⟩
  · simp only [changeLetter,show (⇑unitSite) = id by rfl,id_eq]
    split_ifs <;> omega
  change A.W.R 0 (OmegaY.PTO.axis 0 (A.label m (changeLetter k m unitSite y.2))) (v y.1) (v i)
  rw [A.stable k m le]; exact l

def At (A : Axis X) (p : Price) (x : X) := ∃ k D f, History k D ∧ Inner.print k D = p.key ∧
    A.Reads k D f ∧ f (D.length-1) = x

theorem existsAt (A : Axis X) (p : Price) : ∃ x, A.At p x := by
  obtain ⟨k,g⟩ := p.gen
  obtain ⟨D,h,e⟩ := normalize g
  obtain ⟨f,i⟩ := Reads.start A k
  obtain ⟨_,v,b,_⟩ := travel (route h) .start i
  exact ⟨_,_,_,_,h,e,b,rfl⟩

theorem lower [WellFoundedLT X] {x : X} (t : A.At p x) (l : q < p) : ∃ y, A.At q y ∧ y < x := by
  obtain ⟨k,D,v,h,e,r,rfl⟩ := t
  obtain ⟨m,g⟩ := q.gen
  have s : InRange k (k+m) unitSite := fun _ l => l.trans_le (Nat.le_add_right ..)
  have w := transport s h
  have read : Inner.print (k+m) (D.map (paint (changeLetter k (k+m) unitSite))) = p.key :=
    (rename_print s _).symm.trans ((unit _).trans e)
  obtain ⟨V,w',read'⟩ := normalize (g.mono (Nat.le_add_left m k))
  obtain ⟨v',h',low⟩ := descent w w' (widen r (Nat.le_add_right ..)) (by rw [read,read']; exact l)
  rw [List.length_map] at low
  exact ⟨_,⟨_,_,_,w',read',h',rfl⟩,low⟩

theorem into [WellFoundedLT X] (A : Axis X) : ∃ f : Price → X, StrictMono f ∧ ∀ p, A.At p (f p) := by
  choose f good least using fun p => (wellFounded_lt (α:=X)).has_min {x | A.At p x} (A.existsAt p)
  refine ⟨f,?_,good⟩
  intro p q l
  obtain ⟨y,e,h⟩ := lower (good q) l
  exact (not_lt.mp (least _ _ e)).trans_lt h
end Axis

open Ordinal OmegaY.PTO

theorem full : IsWellOrder Price (· < ·) ∧
    ∀ o : IsWellOrder Price (· < ·), @type _ _ o ≤ mu 1 1 := by
  obtain ⟨X,inst,w,_,⟨W⟩,e⟩ := (minimum 1 1).1
  obtain ⟨A⟩ := axisExists W
  obtain ⟨f,h,_⟩ := A.into
  let E := RelEmbedding.ofMonotone (r:=(· < ·)) (s:=(· < ·)) f (fun _ _ l => h l)
  exact ⟨E.isWellOrder,fun _ => E.ordinal_type_le.trans_eq e⟩
end R5KPriceRanks
