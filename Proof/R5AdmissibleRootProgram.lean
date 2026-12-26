import R5AdmissibleRootTree

/-! 为唯一的全数域比较选定一个无搜索程序，选择与良序证明分离。 -/
set_option autoImplicit false
namespace R5AdmissibleRoot
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OmegaY.PTO.Gap
open Primrec
open scoped Classical

variable {A : Type} [Primcodable A] {e h x y t : A → ℕ}

theorem pr_yes (pe : Primrec e) (px : Primrec x) (py : Primrec y) (pt : Primrec t) :
    PrimrecPred (fun a => yes (e a) (x a) (y a) (t a)) :=
  standard_test.comp ((pe.pair (px.pair py)).pair pt)

theorem pr_tag : Primrec tag := fst.comp (unpair.comp (snd.comp unpair))

theorem pr_rel : Primrec rel := snd.comp (unpair.comp (snd.comp unpair))

theorem pr_member (ph : Primrec h) (px : Primrec x) (pt : Primrec t) :
    PrimrecPred (fun a => member (h a) (x a) (t a)) :=
  (Primrec.eq.comp (pr_tag.comp ph) (const 0)).or
    (pr_yes (nat_sub.comp (pr_tag.comp ph) (const 1)) px px pt)

theorem pr_cert (ph : Primrec h) (px : Primrec x) (py : Primrec y) (pt : Primrec t) :
    PrimrecPred (fun a => cert (h a) (x a) (y a) (t a)) := by
  have u := unpair.comp pt
  have v := unpair.comp (snd.comp u)
  exact (pr_member ph px (fst.comp u)).and ((pr_member ph py (fst.comp v)).and
    (pr_yes (pr_rel.comp ph) px py (snd.comp v)))

theorem pr_advance : Primrec₂ advance := by
  have a : Primrec (fun z : State × ℕ => z.1.1) := fst.comp fst
  have b : Primrec (fun z : State × ℕ => z.1.2.1) := fst.comp (snd.comp fst)
  exact .mk (Primrec.ite (Primrec.eq.comp a (const 0)) ((const 1).pair (snd.pair (const 0)))
    (Primrec.ite (Primrec.eq.comp a (const 1)) ((const 2).pair (b.pair snd))
      ((const 2).pair (b.pair (fst.comp (unpair.comp snd))))))

variable (c : Checker)

theorem pr_enabled : PrimrecRel (enabled c) := by
  have a : Primrec (fun z : State × ℕ => z.1.1) := fst.comp fst
  have b : Primrec (fun z : State × ℕ => z.1.2) := snd.comp fst
  have u : Primrec (fun z : State × ℕ => z.2.unpair) := unpair.comp snd
  exact ((Primrec.eq.comp a (const 0)).and (c.pr.comp (fst.comp u) (snd.comp u))).or
    ((Primrec.eq.comp a (const 1)).or ((Primrec.eq.comp a (const 2)).and
      (pr_cert (fst.comp b) (fst.comp u) (snd.comp b) (snd.comp u))))

abbrev Scan := State × Bool

noncomputable def tick (s : Scan) (i : ℕ) : Scan :=
  (advance s.1 i, s.2 && decide (enabled c s.1 i))

theorem pr_tick : Primrec₂ (tick c) := .mk ((pr_advance.comp (fst.comp fst) snd).pair
  (Primrec.and.comp (snd.comp fst) ((pr_enabled c).decide.comp (fst.comp fst) snd)))

theorem scan_iff (l : List ℕ) (s : State) (b : Bool) :
    (l.foldl (tick c) (s,b)).2 = true ↔ b = true ∧ (tree c).valid s l := by
  induction l generalizing s b with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons,tick,ih,KB.Branching.valid_cons]
    simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc]
    rfl

theorem pr_valid : PrimrecPred (valid c) := by
  have f : Primrec (fun l : List ℕ => l.foldl (tick c) (root,true)) :=
    Primrec.list_foldl (h := fun _ p => tick c p.1 p.2) Primrec.id (const (root,true))
      (.mk ((pr_tick c).comp (fst.comp snd) (snd.comp snd)))
  exact (Primrec.eq.comp (snd.comp f) (const true)).of_eq
    fun l => (scan_iff c l root true).trans ⟨And.right,fun t => ⟨rfl,t⟩⟩

theorem pr_earlier : PrimrecRel (earlier c) := by
  have u := (Primrec.ofNat (List ℕ)).comp (Primrec.fst : Primrec (fun z : ℕ × ℕ => z.1))
  have v := (Primrec.ofNat (List ℕ)).comp (Primrec.snd : Primrec (fun z : ℕ × ℕ => z.2))
  have a := (pr_valid c).comp u
  have b := (pr_valid c).comp v
  exact (a.not.and (b.or (Primrec.nat_lt.comp fst snd))).or
    (a.and (b.and (KB.primrec_Before.comp u v)))

noncomputable section

theorem compile : ∃ k : Nat.Partrec.Code, NoSearch k ∧ ∀ i j,
    k.eval (Nat.pair i j) = Part.some (if earlier c i j then 1 else 0) := by
  obtain ⟨k,n,e⟩ := compile_test ((pr_earlier c).comp (fst.comp unpair) (snd.comp unpair))
  exact ⟨k,n,fun i j => by rw [e]; simp⟩

/-- 语义上相同的不同程序可以有不同的内部行为。模型侧总是指定 k。 -/
structure Implementation where
  index : Nat.Partrec.Code
  primitive : NoSearch index
  computes : ∀ i j, index.eval (Nat.pair i j) = Part.some (if earlier c i j then 1 else 0)

def canonical : Implementation c :=
  ⟨(compile c).choose,(compile c).choose_spec.1,(compile c).choose_spec.2⟩

variable {c} (k : Implementation c) (s : Sound c)

def H : Presentation := ⟨k.index,earlier c,k.computes,ordered s⟩

def declared : Declared.Order := Declared.ofFull (H k s)

theorem named : (declared k s).dom = none ∧ (declared k s).rel = indexOf k.index ∧
    standard (declared k s).rel = earlier c := ⟨rfl,rfl,standard_order (H k s)⟩

end
end R5AdmissibleRoot
