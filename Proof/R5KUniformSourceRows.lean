import R5KUniformSourceLeaf

/-! 行表与完备性改写自 R5UpperCheckerRows。去掉算术底和三类叶，替换为 named。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace R5KUniformSource.Derivation
open OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R5UpperChecker
open scoped Classical

def Step (R : Formula → Prop) (a : Aux) (p : Formula) :=
  let (x,_,b,c) := a
  leaf b p ∨ logic a p ∨
  (R b ∧ R (b.imp p)) ∨
  (R b ∧ (p = Formula.all x b ∨ p = Formula.allSet x b)) ∨
  (R (b.imp c) ∧ ((¬c.free false x ∧ p = Formula.imp (.ex x b) c) ∨
    (¬c.free true x ∧ p = Formula.imp (.exSet x b) c)))

noncomputable def Checked : Rows → Prop
  | [] => True
  | (p,a)::l => Step (seen l) a p ∧ Checked l

theorem pr_step : PrimrecRel (fun r : Line => fun l => Step (seen l) r.2 r.1) := by
  change PrimrecPred (fun z : Line × Rows => Step (seen z.2) z.1.2 z.1.1)
  simp only [Step,Formula.all,Formula.allSet]
  repeat' first
    | with_reducible apply pr_leaf.comp
    | with_reducible apply pr_logic.comp
    | with_reducible apply pr_seen.comp
    | leaf_pr

theorem pr_checked : PrimrecPred Checked := by
  let t := fun (_ : Rows) (z : Line × Rows × Bool) =>
    decide (Step (seen z.2.1) z.1.2 z.1.1) && z.2.2
  have g : Primrec₂ t := .mk (Primrec.and.comp
    (pr_step.decide.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  refine ⟨fun _ => Classical.propDecidable _,(Primrec.list_rec Primrec.id (Primrec.const true) g).of_eq ?_⟩
  intro l
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  induction l with
  | nil => exact iff_true_intro rfl
  | cons r l ih =>
    change (decide (Step (seen l) r.2 r.1) && _) = true ↔ _
    rw [Bool.and_eq_true,decide_eq_true_eq]
    exact and_congr Iff.rfl ih

def T : Theory := ⟨∅,fun c => Reduct.tr (Descent.paperWO c),R5KOmegaOneRule.named⟩

theorem step_sound {R : Formula → Prop} {a : Aux} {p : Formula}
    (u : ∀ q, R q → T.proves q) (h : Step R a p) : T.proves p := by
  rcases a with ⟨x,y,b,c⟩
  rcases h with h|h|⟨m,n⟩|⟨m,rfl|rfl⟩|⟨m,⟨k,rfl⟩|⟨k,rfl⟩⟩
  · exact .hyp ((leaf_iff _).mp ⟨_,h⟩)
  · exact Theory.logic ((logic_iff _).mp ⟨_,h⟩)
  · exact Theory.mp (u _ m) (u _ n)
  · exact Theory.gen (u _ m) x
  · exact Theory.genSet (u _ m) x
  · exact Theory.elim (u _ m) k
  exact Theory.elimSet (u _ m) k

theorem sound {l : Rows} (h : Checked l) : ∀ p, seen l p → T.proves p := by
  induction l with
  | nil => simp [seen]
  | cons r l ih =>
    have u := ih h.2
    intro p m
    rcases List.mem_cons.mp m with e|m
    · exact e.symm ▸ step_sound u h.1
    exact u _ m

theorem step_mono {R Q : Formula → Prop} (u : ∀ p, R p → Q p) (a : Aux) (p : Formula)
    (h : Step R a p) : Step Q a p := by
  rcases a with ⟨x,y,b,c⟩
  simp only [Step] at *
  exact h.imp_right fun h => h.imp_right fun h =>
    h.imp (And.imp (u _) (u _)) (Or.imp (And.imp_left (u _)) (And.imp_left (u _)))

theorem seen_append (l k : Rows) (p : Formula) : seen (l ++ k) p ↔ seen l p ∨ seen k p := by
  simp only [seen,List.map_append,List.mem_append]

theorem append {l k : Rows} (a : Checked l) (b : Checked k) : Checked (l ++ k) := by
  induction l with
  | nil => exact b
  | cons r l ih => exact ⟨step_mono (fun q h => (seen_append l k q).mpr (.inl h)) _ _ a.1,ih a.2⟩

def Has (p : Formula) := ∃ a l, Checked ((p,a)::l)

theorem Has.seen {p : Formula} (h : Has p) : ∃ l, Checked l ∧ seen l p := by
  obtain ⟨a,l,u⟩ := h
  exact ⟨_,u,List.mem_cons_self⟩

theorem complete {p : Formula} (h : T.proves p) : Has p := by
  induction h with
  | @base p h => exact (Set.notMem_empty _ h).elim
  | @hyp p h =>
    obtain ⟨b,u⟩ := (leaf_iff p).mpr h
    exact ⟨(0,0,b,b),[],.inl u,trivial⟩
  | @rule n q p r _ ih =>
    change Rule n q p at r
    cases r with
    | logical h =>
      obtain ⟨a,u⟩ := (logic_iff _).mpr h
      exact ⟨a,[],.inr (.inl u),trivial⟩
    | @mp q p e =>
      obtain ⟨l,u,m⟩ := (ih 0).seen
      obtain ⟨k,v,t⟩ := (ih 1).seen
      rw [e] at t
      exact ⟨(0,0,q 0,p),l++k,.inr (.inr (.inl
        ⟨(seen_append _ _ _).mpr (.inl m),(seen_append _ _ _).mpr (.inr t)⟩)),append u v⟩
    | @gen q x =>
      obtain ⟨l,u,m⟩ := (ih 0).seen
      exact ⟨(x,0,q 0,q 0),l,.inr (.inr (.inr (.inl ⟨m,.inl rfl⟩))),u⟩
    | @genSet q x =>
      obtain ⟨l,u,m⟩ := (ih 0).seen
      exact ⟨(x,0,q 0,q 0),l,.inr (.inr (.inr (.inl ⟨m,.inr rfl⟩))),u⟩
    | @elim _ b c x e h =>
      obtain ⟨l,u,m⟩ := (ih 0).seen
      rw [e] at m
      exact ⟨(x,0,b,c),l,.inr (.inr (.inr (.inr ⟨m,.inl ⟨h,rfl⟩⟩))),u⟩
    | @elimSet _ b c x e h =>
      obtain ⟨l,u,m⟩ := (ih 0).seen
      rw [e] at m
      exact ⟨(x,0,b,c),l,.inr (.inr (.inr (.inr ⟨m,.inr ⟨h,rfl⟩⟩))),u⟩

theorem has_iff (p : Formula) : Has p ↔ T.proves p := by
  refine ⟨?_,complete⟩
  rintro ⟨a,l,h⟩
  exact sound h p List.mem_cons_self

def accepts (n : ℕ) (p : Formula) := Checked ((p,(payload n).1)::(payload n).2)

theorem pr_accepts : PrimrecRel accepts := by
  have a := pr_payload.comp (Primrec.fst (α:=ℕ) (β:=Formula))
  exact pr_checked.comp (Primrec.list_cons.comp (Primrec.snd.pair (Primrec.fst.comp a))
    (Primrec.snd.comp a))

theorem accepts_iff (p : Formula) : (∃ n, accepts n p) ↔
    Derives (Readback.thin ∅) R5KOmegaOneRule.named p := by
  change _ ↔ T.proves p
  rw [← has_iff]
  constructor
  · rintro ⟨n,h⟩; exact ⟨(payload n).1,(payload n).2,h⟩
  rintro ⟨a,l,h⟩
  exact ⟨Encodable.encode (a,l),by simpa [accepts,payload]⟩

theorem original (Q : Declared.Order) : (∃ n, accepts n (Original.wo Q)) ↔
    Thin.Bare.proves GapStudy.Separation.Schema.KNamed Q :=
  (accepts_iff _).trans (R5KOmegaOneRule.sameWO _).symm
end R5KUniformSource.Derivation
