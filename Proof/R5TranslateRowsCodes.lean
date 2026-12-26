import R5TranslateRowsOrder

/-! 由同一受检行码计算可用阶段。打包键的第二分量为原公式与元数的数值对。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateRows
open OneY.PairPTO.ACA R5UpperTranslation
open Raw (PR PRPred Func)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)

def trial (s : Bool) (t : ℕ) (h i a p : α) :=
  let u := R.right (slot R h i)
  let x := R.left u
  let b := R.left (R.right (R.right u))
  let c := R.right (R.right (R.right u))
  let q := imp R b c
  let g := gen R t x q
  Prior R h i q ∧ ¬Free R s x c ∧ stmt R h i = imp R (ex R t x b) c ∧
    ((a = num R 0 ∧ p = g) ∨ (a = num R 1 ∧ p = imp R g (stmt R h i)))

def live (h i a p : α) := i < R.S (top R h) ∧
  ((a = num R 2 ∧ p = stmt R h i) ∨ trial R false 5 h i a p ∨ trial R true 6 h i a p)

theorem live_iff {h i a p : α} : live R h i a p ↔ ∃ b, a = num R b ∧ Occurs R h i b p := by
  constructor
  · rintro ⟨u,⟨rfl,rfl⟩|⟨e,l,t,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨e,l,t,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩⟩
    · exact ⟨2,rfl,u,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨0,rfl,u,.inr ⟨_,_,⟨e,rfl,.inl ⟨l,rfl,t⟩⟩,.inl ⟨rfl,rfl⟩⟩⟩
    · exact ⟨1,rfl,u,.inr ⟨_,_,⟨e,rfl,.inl ⟨l,rfl,t⟩⟩,.inr ⟨rfl,rfl⟩⟩⟩
    · exact ⟨0,rfl,u,.inr ⟨_,_,⟨e,rfl,.inr ⟨l,rfl,t⟩⟩,.inl ⟨rfl,rfl⟩⟩⟩
    exact ⟨1,rfl,u,.inr ⟨_,_,⟨e,rfl,.inr ⟨l,rfl,t⟩⟩,.inr ⟨rfl,rfl⟩⟩⟩
  rintro ⟨b,rfl,u,⟨rfl,rfl⟩|⟨q,g,e,k⟩⟩
  · exact ⟨u,.inl ⟨rfl,rfl⟩⟩
  rcases e with ⟨v,rfl,⟨l,rfl,t⟩|⟨l,rfl,t⟩⟩
  · exact ⟨u,.inr (.inl ⟨v,l,t,k.imp (fun z => ⟨congrArg (num R) z.1,z.2⟩)
      (fun z => ⟨congrArg (num R) z.1,z.2⟩)⟩)⟩
  exact ⟨u,.inr (.inr ⟨v,l,t,k.imp (fun z => ⟨congrArg (num R) z.1,z.2⟩)
    (fun z => ⟨congrArg (num R) z.1,z.2⟩)⟩)⟩

theorem pr_live {h i a p : Func} (H : PR h) (I : PR i) (A : PR a) (P : PR p) :
    PRPred (fun r z => live r (h r z) (i r z) (a r z) (p r z)) := by
  have w := pr_slot H I
  have x := w.right.left
  have b := w.right.right.right.left
  have c := w.right.right.right.right
  have q := pr_imp b c
  have step (s t) : PRPred (fun r z => trial r s t (h r z) (i r z) (a r z) (p r z)) := by
    have g := pr_neg (pr_ex t x (pr_neg q))
    exact (pr_prior H I q).and ((pr_freeTest s x c).neg.and
      ((w.left.eq (pr_imp (pr_ex t x b) c)).and (((A.eq (pr_num 0)).and (P.eq g)).or
        ((A.eq (pr_num 1)).and (P.eq (pr_imp g w.left))))))
  exact (I.lt (countProg.pr.comp H).succ).and (((A.eq (pr_num 2)).and (P.eq w.left)).or
    ((step false 5).or (step true 6)))

def tick (z : α) := index R (R.left (R.left z)) (R.right (R.left z))

def gate (h C z : α) := live R h (R.left (R.left z)) (R.right (R.left z)) (R.left (R.right z)) ∧
  budget R C (tick R z) (R.right (R.right z))

def dest (C z : α) := addr R C (tick R z) (R.right (R.right z))

theorem pr_tick {f : Func} (u : PR f) : PR (fun r z => tick r (f r z)) :=
  pr_add (pr_mul (pr_num 3) u.left.left) u.left.right

theorem pr_gate : PRPred (fun r x => gate r (r.left (r.left x)) (r.right (r.left x)) (r.right x)) := by
  have t := PR.id.left
  have z := PR.id.right
  refine (pr_live t.left z.left.left z.left.right z.right.left).and ?_
  exact (t.right.lt (pr_add z.right.right (pr_tick z))).neg.of_iff (fun _ _ => not_lt)

theorem pr_dest : PR (fun r x => dest r (r.left x) (r.right x)) :=
  pr_add (pr_mul PR.id.left.succ (pr_tick PR.id.right)) PR.id.right.right.right

def pack (i : α) (a : ℕ) (p n : α) := R.pair (R.pair i (num R a)) (R.pair p n)

theorem pack_spec {h C i p n : α} {a : ℕ} (o : Occurs R h i a p)
    (b : budget R C (rank R i a) n) : gate R h C (pack R i a p n) ∧
      dest R C (pack R i a p n) = addr R C (rank R i a) n ∧
      R.right (pack R i a p n) = R.pair p n ∧ R.right (R.right (pack R i a p n)) = n := by
  simp only [pack,gate,dest,tick,R.left_pair,R.right_pair]
  exact ⟨⟨(live_iff R).mpr ⟨_,rfl,o⟩,b⟩,rfl,trivial,trivial⟩

end
end R5TranslateRows
