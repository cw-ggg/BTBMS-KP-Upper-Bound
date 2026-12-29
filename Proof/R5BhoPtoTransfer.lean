import R5BhoPtoSentence

/-! 用同一份有 W 排名的关系和同一个可枚举表，把全部内部参数的矩阵
在分离模型中同时实现。 -/
set_option autoImplicit false
namespace R5BhoPto
open OneY.PairPTO.ACA Second Transfer Raw OmegaY.PTO Sentence R5KZero
variable {N : Type} {W : ℕ → N → N → Prop} {P : N → Prop}

def keyOf (z : ℕ) := z.unpair.1.unpair.1
def countOf (z : ℕ) := z.unpair.1.unpair.2+1

theorem projections (t : Transfer standard W P) (R : Raw W) {i j : ℕ}
    (a : standard i = fun z y => keyOf z = y) (b : standard j = fun z y => countOf z = y)
    (z y : N) : (W i z y ↔ R.left (R.left z) = y) ∧ (W j z y ↔ R.S (R.right (R.left z)) = y) := by
  let f := Fml.and (iff' (.rel i 0 1) (.ex 2 (.and (.rel fstIndex 0 2) (.rel fstIndex 2 1))))
    (iff' (.rel j 0 1) (.ex 2 (.ex 3 (.and (.rel fstIndex 0 2)
      (.and (.rel sndIndex 2 3) (.rel succIndex 3 1))))))
  have read {U : Type} {V : ℕ → U → U → Prop} (A : Raw V) (Q : U → Prop) (ρ : ℕ → U) :
      f.Real V Q ρ ↔ (V i (ρ 0) (ρ 1) ↔ A.left (A.left (ρ 0)) = ρ 1) ∧
        (V j (ρ 0) (ρ 1) ↔ A.S (A.right (A.left (ρ 0))) = ρ 1) := by
    simp only [f,Fml.Real,real_iff,A.fst_graph,A.snd_graph,A.succ_graph]
    simp [eq_comm]
  apply (read R P (fun n => if n = 0 then z else y)).mp
  apply t.truth _ (by simp [f,iff',arr,Fml.Pure])
  intro ρ
  apply (read Raw.standardModel _ ρ).mpr
  rw [a,b]
  exact ⟨Iff.rfl,Iff.rfl⟩

def slots (l e a b : ℕ) : ℕ → Symbol
  | 0 => .both l
  | 1 => .first e
  | 6 => .first b
  | 7 => .first a
  | i => .fixed (Sentence.symbols 0 1 0 0 i)

def graph (R : Raw W) (F : N → N → Prop) (x : N) := F (R.left x) (R.right x)

theorem graph_read (R : Raw W) (F : N → N → Prop) : decode W (graph R F) = F := by
  funext x y
  exact propext ((decode_eq R _ x y).trans (by simp [graph,R.left_pair,R.right_pair]))

theorem standard_matrix {l e a b : ℕ} (hl : standard l = rows) (he : standard e = atoms)
    (ha : standard a = fun z y => keyOf z = y) (hb : standard b = fun z y => countOf z = y)
    (u : ℕ) (ρ : ℕ → ℕ) : body.Real (interpret Raw.standardModel u ∘ slots l e a b)
      (fun _ => False) ρ := by
  let k := u.unpair.1
  let n := u.unpair.2
  let O := IsWellOrder.linearOrder (Fair.Lt k n)
  let d : @Fair.Naming k n ℕ O := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  let L := @Sentence.orderSet ℕ O (Equiv.refl ℕ)
  let E := Sentence.atomSet (Equiv.refl ℕ) d.witness
  have voc : interpret Raw.standardModel u ∘ slots l e a b = language standard k (n+1) L E := by
    funext i x y
    match i with
    | 0 =>
      change standard l (Nat.pair u x) (Nat.pair u y) = decode standard L x y
      rw [hl,propext (decode_eq Raw.standardModel _ x y)]
      change rows (Nat.pair u x) (Nat.pair u y) = L (Nat.pair x y)
      simp [rows,L,Sentence.orderSet]
      rfl
    | 1 =>
      change standard e (Nat.pair u x) y = decode standard E x y
      rw [he,propext (decode_eq Raw.standardModel _ x y)]
      change atoms (Nat.pair u x) y = E (Nat.pair x y)
      simp only [atoms,seen,E,Sentence.atomSet,Nat.unpair_pair]
      change _ = (∃ t, (Fair.atTime k n t).Held x.unpair.1
        (mapKey (Equiv.refl ℕ) (Sentence.key (Equiv.refl ℕ) k x.unpair.2)) y.unpair.1 y.unpair.2)
      rw [numericKey_eq]
      rfl
    | 6 =>
      change standard b (Nat.pair u x) y = standard (runIndex (.const (n+1))) x y
      rw [hb,graph_const Raw.standardModel,num_nat]
      simp [countOf,n]
    | 7 =>
      change standard a (Nat.pair u x) y = standard (runIndex (.const k)) x y
      rw [ha,graph_const Raw.standardModel,num_nat]
      simp [keyOf,k]
    | 2 | 3 | 4 | 5 | 8 | 9 | _+10 => rfl
  rw [voc]
  exact ((std k (n+1) L E).real_body _).mpr
    (laws_of_bands (@Sentence.names_order ℕ O (Equiv.refl ℕ)) d.witness (Sentence.names_table (Equiv.refl ℕ) d.witness))

variable [Nonempty N]

theorem coordinates (R : Raw W) (P : N → Prop) :
    DefFn W P R.left ∧ DefFn W P R.right ∧ DefFn₂ W P R.pair := by
  let G : PairGraph W fstIndex sndIndex := ⟨R.pair,R.left,R.right,R.left_pair,R.right_pair,
    R.pair_unpair,funext fun x => funext fun y => propext ((R.fst_graph x y).trans eq_comm),
    funext fun x => funext fun y => propext ((R.snd_graph x y).trans eq_comm)⟩
  have l := Definable₂.rel W P fstIndex
  have r := Definable₂.rel W P sndIndex
  rw [G.L] at l
  rw [G.R] at r
  exact ⟨l,r,G.def_pair⟩

theorem restrict_induction (R : Raw W) {i : ℕ} (u : N)
    (h : Induct (Definable W P) (W i)) :
    Induct (Definable W P) (fun x y => W i (R.pair u x) (R.pair u y)) := by
  intro X hx prog x
  obtain ⟨l,r,_⟩ := coordinates R P
  have b := (DefFn.id W P).pre l (DefFn.const W P u)
  have d := (b.and (hx.neg.subst r)).neg
  have all : ∀ z, ¬ (R.left z = u ∧ ¬ X (R.right z)) := by
    apply h _ d
    rintro z ih ⟨e,no⟩
    apply no
    apply prog
    intro j p
    by_contra bad
    rw [← e,R.pair_unpair] at p
    apply ih _ p
    exact ⟨(R.left_pair _ _).trans e,by rwa [R.right_pair]⟩
  simpa [R.left_pair,R.right_pair] using all (R.pair u x)

theorem in_model (t : Transfer standard W P) (R : Raw W) {l : ℕ} (hl : standard l = rows)
    (ti : Induct (Definable W P) (W l)) (k r : N) : Has W (Definable W P) k r := by
  obtain ⟨e,he⟩ := t.names _ atoms_re
  obtain ⟨a,ha⟩ := t.name (f:=keyOf) (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
  obtain ⟨b,hb⟩ := t.name (f:=countOf) (Primrec.succ.comp
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))))
  let u := R.pair k r
  let L := graph R (fun x y => W l (R.pair u x) (R.pair u y))
  let E := graph R (fun x y => W e (R.pair u x) y)
  obtain ⟨dl,dr,p⟩ := coordinates R P
  have c {g : N → N} (d : DefFn W P g) := p.comp (DefFn.const W P u) d
  refine ⟨L,(Definable₂.rel W P l).pre (c dl) (c dr),E,(Definable₂.rel W P e).pre (c dl) dr,?_,?_⟩
  · have voc : interpret R u ∘ slots l e a b = lang W k r L E := by
      funext i x y
      match i with
      | 0 => exact (congrFun (congrFun (graph_read R _) x) y).symm
      | 1 => exact (congrFun (congrFun (graph_read R _) x) y).symm
      | 6 =>
        change W b (R.pair u x) y = W succIndex r y
        rw [propext (projections t R ha hb _ _).2,R.left_pair,show R.right u = r from R.right_pair _ _]
        exact propext (eq_comm.trans (R.succ_graph _ _).symm)
      | 7 =>
        change W a (R.pair u x) y = (k = y)
        rw [propext (projections t R ha hb _ _).1,R.left_pair,show R.left u = k from R.left_pair _ _]
      | 2 | 3 | 4 | 5 | 8 | 9 | _+10 => rfl
    have f := parameters t R _ _ Sentence.pure (standard_matrix hl he ha hb) u
    rw [voc] at f
    exact ((data R k r L E).real_body _).mpr (((data R k r L E).real_body _).mp f)
  unfold L
  rw [graph_read]
  exact restrict_induction R u ti

open OneY.PairPTO in
theorem realized {j : ℕ} (M : Separation omegaType j) :
    Valid M.W (Definable M.W M.P) allBands := by
  letI := M.inhabited
  have h : ModelOf numberTruth M.W (Definable M.W M.P) :=
    ⟨⟨M.P,Definable.predicate _ _⟩,base_valid truth_correct M
      (R5KZero.exact_type ▸ omega_otp whole)⟩
  obtain ⟨R,_⟩ := (raw_of_truth h).raw
  obtain ⟨l,hl⟩ := M.sound.pr rows_pr
  intro ρ η _
  exact (read_all R ρ η).mpr (in_model M.sound R hl (M.small l (hl.symm ▸ rows_ranked)))
end R5BhoPto
