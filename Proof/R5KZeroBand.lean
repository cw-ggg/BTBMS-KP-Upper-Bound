import R5KZeroPlan

/-! A single band at an arbitrary internal key length. No uniform
choice of reflection tables is needed. -/
set_option autoImplicit false
namespace R5KZero
open OneY.PairPTO.ACA Geo Second Raw OmegaY.PTO Sentence
variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
  {L E : N → Prop}

def languageAt (W : ℕ → N → N → Prop) (k : N) (L E : N → Prop) :=
  fun i => if i = 7 then fun _ y => k = y else language W 0 1 L E i

def Single (W : ℕ → N → N → Prop) (D : (N → Prop) → Prop) (k : N) : Prop :=
  ∃ L, D L ∧ ∃ E, D E ∧ body.Real (languageAt W k L E) (fun _ => False) (fun _ => k) ∧
    Induct D (decode W L)

def dataAt (A : Raw W) (k : N) (L E : N → Prop) : Data (languageAt W k L E) where
  G := ⟨A.pair,A.left,A.right,A.left_pair,A.right_pair,A.pair_unpair,
    funext fun x => funext fun y => propext ((A.fst_graph x y).trans eq_comm),
    funext fun x => funext fun y => propext ((A.snd_graph x y).trans eq_comm)⟩
  lookup := A.lookup
  get := funext fun x => funext fun y => propext ((A.lookup_graph x y).trans eq_comm)
  layers := num A 1
  arity := k
  z := A.zero
  S := A.S
  r_eq := graph_const A 1
  k_eq := rfl
  z_eq := funext fun x => funext fun y => propext ((A.zero_graph x y).trans eq_comm)
  s_eq := funext fun x => funext fun y => propext ((A.succ_graph x y).trans eq_comm)

theorem frameAt [LinearOrder N] [Zero N] (R : RawModel W) (k : N)
    (hl : Ad R.M L) (he : Ad R.M E) : Local.Frame R.M (dataAt R.toRaw k L E) := by
  have h := frame R 0 1 hl he
  exact ⟨R.less,R.z,R.s,funext fun _ => funext fun _ => R.get _ _,h.order_def,h.atom_def⟩

theorem languageAt_num (R : Raw W) (k : ℕ) (L E : N → Prop) :
    languageAt W (num R k) L E = language W k 1 L E := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 8 | 9 | _+10 => rfl
  | 7 => exact (graph_const R k).symm

theorem single_of_scheme (R : Raw W) (k : ℕ) (m : ∃ A, D A)
    (h : Valid W D (scheme k 0)) : Single W D (num R k) := by
  obtain ⟨A,a⟩ := m
  unfold Single
  simp_rw [languageAt_num R]
  exact (real_reflection _ k 1).mp (h (fun _ => num R k) (fun _ => A) (fun _ => a))

theorem single_standard (k : ℕ) : Single standard (fun _ => True) k := by
  rw [← num_nat k]
  apply single_of_scheme _ _ ⟨fun _ => False,trivial⟩
  intro ρ η _
  apply (scheme_audit k 0 ρ η).mpr
  obtain ⟨X,o,w,c,m,_⟩ := (minimum k 1).1
  exact ⟨X,o,c,w,m⟩

theorem pair_unique (A B : Raw W) : A.pair = B.pair := by
  funext x y
  have p := (B.fst_graph (A.pair x y) x).mp ((A.fst_graph _ _).mpr (A.left_pair x y).symm)
  have q := (B.snd_graph (A.pair x y) y).mp ((A.snd_graph _ _).mpr (A.right_pair x y).symm)
  exact (B.pair_unpair (A.pair x y)).symm.trans (congrArg₂ B.pair p.symm q.symm)

theorem slice_induction [Nonempty N] (m : ModelOf numberTruth W D) (A : Raw W) (k : N)
    (h : Single W D k) : Induct D (slice A k) := by
  intro X hx
  obtain ⟨L,l,E,e,b,t⟩ := h
  obtain ⟨P,p,dL,dE,dX⟩ := join (m.transfer (fun _ => False)) m.base l e hx
  obtain ⟨S,ord,z,s,pred⟩ := (raw_of_truth m).raw
  obtain ⟨o,zero,R,eq⟩ := RawModel.of_raw S ord z s pred (m.ti_with p)
  let Q := dataAt R.toRaw k L E
  have a : Q.Laws := (Q.real_body _).mp b
  have w : TI R.M (decode W L) := fun _ h => t _ (m.closed p (eq ▸ h))
  obtain ⟨B,internal,cert⟩ := Uniform.transfer (m.transfer P) R k
  have lift {Y : N → Prop} (d : Definable W P Y) : Ad R.M Y := by
    unfold Ad
    rwa [eq]
  have f : Local.Frame R.M Q := frameAt R k (lift dL) (lift dE)
  have eqs : slice A k = slice R.toRaw k := by unfold slice;rw [pair_unique A R.toRaw]
  rw [eqs]
  exact f.induction a internal cert w X (lift dX)

#print axioms single_standard
#print axioms slice_induction
end R5KZero
