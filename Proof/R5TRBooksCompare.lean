import R5TRBooksLex
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRBooks
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode R5TRFibres
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (facts : Facts M) {X : Type} {Γ : Ctx M X}
variable (L : M.F) {x y : X → M.R} {i j : X → M.N}

theorem bareLow (u : Real Γ x) (a : Local.Num Γ i) :
    Simple Γ (fun w => bare f (x w,i w)) := by
  refine exN ?_
  intro _ _ _ r _ k
  rw [←f.p.succ,←f.p.pack]
  exact ((entryLow f u a).comp r).eq (((num k).pair G (Local.Num.const _)).next G)

theorem headLow {b : X → M.R} (u : Real Γ x) (a : Local.Num Γ i) (t : Real Γ b) :
    Simple Γ (fun w => head W f (x w,i w) (b w)) :=
  (tagLow f u a t).and (t.unary (namesPaid W).low.has)

theorem sameLow (u : Real Γ x) (a : Local.Num Γ i) (v : Real Γ y) (b : Local.Num Γ j) :
    Simple Γ (fun w => Same W f (x w,i w) (y w,j w)) := by
  refine Simple.and (exR ?_) ((bareLow f u a).and (bareLow f v b))
  exact fun _ r _ t => (headLow W f (u.comp r) (a.comp r) (real t)).and
    (headLow W f (v.comp r) (b.comp r) (real t))

theorem diffLow (u : Real Γ x) (a : Local.Num Γ i) (v : Real Γ y) (b : Local.Num Γ j) :
    Simple Γ (fun w => Diff W f L (x w,i w) (y w,j w)) := by
  refine exR ?_
  intro _ _ _ r _ t
  refine exR ?_
  intro _ _ _ k _ d
  have z := r.trans k
  have p := bareLow f (u.comp z) (a.comp z)
  have q := bareLow f (v.comp z) (b.comp z)
  have e := (u.pair G (a.numeral G)).edge G (v.pair G (b.numeral G)) (Term.const L)
  exact (headLow W f (u.comp z) (a.comp z) (real (k.real t))).and
    ((headLow W f (v.comp z) (b.comp z) (real d)).and
      (((namesPaid W).low.lt (k.real t) d).or ((Simple.eqR (k.real t) d).and
        ((p.and q.neg).or (p.neg.and (q.neg.and (e.comp z)))))))

include f in
theorem addLow (a : Local.Num Γ i) (b : Local.Num Γ j) :
    Local.Num Γ (fun w => R5TRTrack.add R (i w) (j w)) := by
  unfold R5TRTrack.add
  rw [←f.p.pack]; exact appLow (R:=R) (program_pr pr_add) (a.pair G b)

theorem lexLow (u : Real Γ x) (a : Local.Num Γ i) (v : Real Γ y) (b : Local.Num Γ j) :
    Simple Γ (fun w => Lex W f L (x w,i w) (y w,j w)) := by
  unfold Lex
  simp only [←R.less]
  refine exN ?_
  intro _ _ _ r _ n
  refine Simple.and (allN ?_) (diffLow W f L (u.comp r) (addLow f (a.comp r) (num n))
    (v.comp r) (addLow f (b.comp r) (num n)))
  intro _ _ _ k _ t
  have z := r.trans k
  exact ((num t).lt (num (k.num n))).imp (sameLow W f (u.comp z)
    (addLow f (a.comp z) (num t)) (v.comp z) (addLow f (b.comp z) (num t)))

def Comparison (a b : M.R) := ∃ x i y j, a = Table.key (G:=G) x i ∧ b = Table.key (G:=G) y j ∧
  Lex W f L (x,i) (y,j)

theorem compLow : Binary (M:=M) (Comparison W f L) := by
  intro _ _ _ _ a b
  refine exR ?_
  intro _ _ _ r _ x
  refine exN ?_
  intro _ _ _ k _ i
  refine exR ?_
  intro _ _ _ q _ y
  refine exN ?_
  intro _ _ _ t _ j
  have m := q.trans t
  have p := k.trans m
  have c := r.trans p
  have u := real (p.real x)
  have v := real (t.real y)
  have l := num (m.num i)
  exact ((real (c.real a)).eq (u.pair G (l.numeral G))).and
    (((real (c.real b)).eq (v.pair G ((num j).numeral G))).and (lexLow W f L u l v (num j)))

def compare := (binary_family G (compLow W f L)).choose

theorem compareAt (x : M.R) (i : M.N) (y : M.R) (j : M.N) :
    G.edge (compare W f L) (Table.key (G:=G) x i) (Table.key (G:=G) y j) ↔
    Lex W f L (x,i) (y,j) := by
  rw [compare,(binary_family G (compLow W f L)).choose_spec]
  refine ⟨?_,fun h => ⟨_,_,_,_,rfl,rfl,h⟩⟩
  rintro ⟨_,_,_,_,a,b,h⟩
  obtain ⟨rfl,t⟩ := G.pair_eq a
  obtain ⟨rfl,u⟩ := G.pair_eq b
  obtain rfl := G.numeral_inj t
  obtain rfl := G.numeral_inj u
  exact h

end
end R5TRBooks
