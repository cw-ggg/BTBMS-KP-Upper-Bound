import OrdinalBridge.High.Pieces

/-! A common recursion for repetitions of a single row and of a pair. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open scoped Ordinal
open Beyond (Brick Valid Bounded Starts)
noncomputable section

structure Rule where
  act : Seed → Ordinal.{0} → Ordinal.{0}
  norm : ∀ F, Order.IsNormal (act F)
  fixed : ∀ F a, act F a = a → F.fn a = a

def basic : Rule := ⟨Seed.fn,Seed.norm,fun _ _ h => h⟩

def diagonal : Rule where
  act := diag
  norm := diag_normal
  fixed F a h := by
    have p : 0 < a := (psi_positive F _ _).trans_eq h
    have e := psi_fp F (a:=0) p
    rw [psi_zero] at e
    exact (congrArg F.fn h.symm).trans (e.trans h)

variable (G : Rule) (F : Seed) {a b θ : Ordinal.{0}}

def derived {ι : Type 1} [Small.{0} ι] [Nonempty ι] (f : ι → Seed) : Seed where
  fn := derivFamily fun i => G.act (f i)
  norm := isNormal_derivFamily _
  large a := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h := derivFamily_fp (f:=fun i => G.act (f i)) (i:=i) (G.norm _) a
    exact ((isNormal_opow one_lt_omega0).monotone (isNormal_derivFamily _).strictMono.le_apply).trans_eq
      (base_fixed _ (G.fixed _ _ h))

def level (θ : Ordinal.{0}) : Seed :=
  if h : θ = 0 then F else
    letI : Nonempty (Set.Iio θ) := ⟨⟨0,bot_lt_iff_ne_bot.mpr h⟩⟩
    derived G fun (⟨u,_⟩ : Set.Iio θ) => level u
termination_by θ

abbrev lower (θ : Ordinal.{0}) (i : Set.Iio θ) := G.act (level G F i.val)

theorem level_zero : level G F 0 = F := by rw [level,dif_pos rfl]

theorem level_pos (p : θ ≠ 0) : (level G F θ).fn = derivFamily (lower G F θ) := by
  rw [level,dif_neg p];rfl

theorem level_fp (h : b < θ) : G.act (level G F b) ((level G F θ).fn a) = (level G F θ).fn a := by
  rw [level_pos G F h.ne_bot]
  exact derivFamily_fp (f:=lower G F θ) (i:=⟨b,h⟩) (G.norm _) _

theorem level_fix (h : b < θ) : (level G F b).fn ((level G F θ).fn a) = (level G F θ).fn a :=
  G.fixed _ _ (level_fp G F h)

theorem basic_eq (θ : Ordinal.{0}) : (level basic F θ).fn = psi F θ := by
  induction θ using WellFoundedLT.induction with
  | ind θ ih =>
    by_cases p : θ = 0
    · subst θ;rw [level_zero,psi_zero]
    rw [level_pos _ _ p,psi_pos_eq _ p]
    exact congrArg derivFamily (funext fun i => ih _ i.property)

abbrev slope (θ : Ordinal.{0}) := (level G F θ).fn 0

theorem positive (θ a : Ordinal.{0}) : 0 < (level G F θ).fn a :=
  (opow_pos _ omega0_pos).trans_le ((level G F θ).large a)

theorem slope_strict : StrictMono (slope G F) := by
  intro a b h
  exact ((level G F a).norm.strictMono (positive G F b 0)).trans_eq (level_fix G F h)

theorem slope_normal : Order.IsNormal (slope G F) := by
  refine ⟨slope_strict G F,?_⟩
  intro a ha b hb
  let S := fun j : Set.Iio a => slope G F j.val
  have u : (⨆ j, S j) ≤ b := Ordinal.iSup_le_iff.mpr fun j => hb ⟨j.val,j.property,rfl⟩
  rw [slope,level_pos G F ha.ne_bot,derivFamily_zero]
  refine le_trans (nfpFamily_le_fp (fun i => (G.norm _).monotone) bot_le ?_) u
  intro i
  letI : Nonempty (Set.Iio a) := ⟨i⟩
  change G.act (level G F i.val) _ ≤ _
  rw [(G.norm _).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le_iff.mpr
  intro j
  let t : Set.Iio a := ⟨max (Order.succ i.val) j.val,max_lt (ha.succ_lt i.property) j.property⟩
  have p : i.val < t.val := (Order.lt_succ i.val).trans_le (le_max_left ..)
  have q : S j ≤ S t := (slope_strict G F).monotone (le_max_right ..)
  exact ((G.norm _).monotone q).trans ((level_fp G F p).le.trans (Ordinal.le_iSup S t))

structure Regular (B : Brick) (F : Seed) : Prop where
  bound : Bounded B F.fn
  mem : ∀ {V : Diagram}, 0 < V.length → Path IBLP.D (V ++ B.part V) → R (V ++ B.part V) ∈ Set.range F.fn

variable {P : Piece} {B : Brick} {V Y : Diagram} {m : List Diagram}

def Controls (P : Piece) (G : Rule) := ∀ {B : Brick} {F : Seed}, Regular B F →
  ∀ {V : Diagram}, 0 < V.length → Path IBLP.D (V ++ B.part V ++ P.rows (V.length+1) (V ++ B.part V).length) →
  R (V ++ B.part V ++ P.rows (V.length+1) (V ++ B.part V).length) = nfp (G.act F) (R V+1)

variable {G F}

theorem single_control : Controls single basic := by
  intro B F r V v p
  change Path IBLP.D (Beyond.cap V B) at p
  change R (Beyond.cap V B) = nfp F.fn (R V+1)
  have base : R V < R (Beyond.cap V B) := by
    apply proper_lt (sound030.ofPath p) ((List.prefix_append ..).trans (List.prefix_append ..))
    intro e
    have := congrArg List.length e
    simp [Beyond.cap] at this
  have start : Starts B F.fn := by
    intro X x t
    obtain ⟨a,ha⟩ := r.mem x t
    have l : R X < R (X ++ B.part X) := strict single B (m:=[]) t
    exact ⟨a,l.trans_eq ha.symm,ha.le⟩
  have fixed := Beyond.block_fp F.norm start v p
  have k := nfp_fp F.norm (R V+1)
  exact le_antisymm (Beyond.bound_next F.norm r.bound v p (Order.succ_le_iff.mp (le_nfp _ _)) k (base_fixed F k))
    (nfp_le_fp F.norm.monotone (Order.succ_le_iff.mpr base) fixed.le)

open Beyond (mass_reach op_le)

theorem Controls.regular (c : Controls P G) (r : Regular B F) (g : Valid m) :
    Regular (build P B m) (level G F (mass m)) := by
  induction hm : mass m using WellFoundedLT.induction generalizing m with
  | ind d ih =>
    cases m using List.reverseRecOn with
    | nil =>
      subst d
      change Regular (build P B []) (level G F 0)
      rw [level_zero];exact r
    | append_singleton M Y =>
      simp only [Valid,List.forall_mem_append,List.forall_mem_singleton] at g
      have u : mass M < d := by
        rw [←hm,mass_app,mass,mass,add_zero];exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
      have step (V : Diagram) (v : 0 < V.length) (p : Path IBLP.D (V ++ parts P B V (M++[Y]))) :
          (∀ a, R V ≤ (level G F d).fn a → R (V ++ parts P B V (M++[Y])) ≤ (level G F d).fn (a+1)) ∧
          R (V ++ parts P B V (M++[Y])) ∈ Set.range (level G F d).fn := by
        conv => rhs; rw [level_pos G F u.ne_bot,mem_range_derivFamily (f:=lower G F d) (fun i => G.norm _)]
        by_cases ny : Y = []
        · subst Y
          have prev := ih _ u g.1 rfl
          have e : V ++ parts P B V (M++[[]]) = V ++ (build P B M).part V ++
              P.rows (V.length+1) (V ++ (build P B M).part V).length := by
            rw [lastPack,pack,List.map_nil,List.append_nil];rfl
          rw [e] at p ⊢
          rw [c prev v p]
          constructor
          · intro a ha
            exact nfp_le_fp (G.norm _).monotone
              (Order.succ_le_iff.mpr (ha.trans_lt ((level G F d).norm.strictMono (Order.lt_succ _))))
              (level_fp G F u).le
          intro i
          have hi := i.property.trans_eq hm.symm
          rw [mass_app,mass,rank_empty,opow_zero,mass,add_zero] at hi
          have f := nfp_fp (G.norm (level G F (mass M))) (R V+1)
          rcases (Order.lt_succ_iff.mp hi).eq_or_lt with h|h
          · unfold lower;rw [h];exact f
          have z := G.fixed _ _ f
          exact (congrArg (G.act (level G F i.val)) z.symm).trans ((level_fp G F h).trans z)
        let T := V ++ parts P B V (M++[Y])
        have s := sound030.ofPath p
        have lim := expand_lim s (pack_step P B v g.2 ny p 0).1
        have sub (n : ℕ) := (pack_step P B v g.2 ny p n).2
        have smaller (n j : ℕ) := (mass_down M g.2 ny (n+2) j).trans_eq hm
        have valid (n j : ℕ) : Valid (M ++ List.replicate j (op Y (n+2))) := by
          rw [Valid,List.forall_mem_append,List.forall_mem_replicate]
          exact ⟨g.1,.inr (g.2.next _ ((sound030.ofPath g.2).always _))⟩
        constructor
        · intro a ha
          rw [lim]
          apply Ordinal.iSup_le_iff.mpr
          intro n
          obtain ⟨j,_,e⟩ := sub n
          have q := p.next (n+2) (s.always _)
          rw [e] at q ⊢
          have w := smaller n j
          have b := ih _ w (valid n j) rfl
          have l := ha.trans_lt ((level G F d).norm.strictMono (Order.lt_succ _))
          exact (b.bound v q (a:=R V) (level G F _).norm.strictMono.le_apply).trans
            (((level G F _).norm.monotone (Order.succ_le_iff.mpr l)).trans_eq (level_fix G F w))
        intro i
        change G.act (level G F i.val) (R T) = R T
        refine le_antisymm ?_ (G.norm _).strictMono.le_apply
        conv => lhs; rw [show R T = _ from lim,(G.norm _).map_iSup bddAbove_of_small]
        apply Ordinal.iSup_le_iff.mpr
        intro n
        obtain ⟨j,l,w⟩ := mass_reach g.2 ny (i.property.trans_eq hm.symm) n
        have q := p.next (j+2) (s.always _)
        have o := op_le p (Nat.add_le_add_right l 2)
        have b := step_lt s (Y:=op _ (j+2)) ⟨List.ne_nil_of_length_pos (by rw [List.length_append];omega),_,rfl⟩
        obtain ⟨k,rfl,e⟩ := sub j
        rw [e] at q o b
        obtain ⟨a,ha⟩ := (ih _ (smaller j _) (valid j _) rfl).mem v q
        refine ((G.norm _).monotone o).trans (le_trans ?_ b.le)
        exact ((congrArg (G.act (level G F i.val)) ha.symm).trans ((level_fp G F w).trans ha)).le
      exact ⟨fun v p h => (step _ v p).1 _ h,fun v p => (step _ v p).2⟩

#print axioms Controls.regular

variable (P B V)

def root := V ++ B.part V

def stem := root B V ++ P.rows (V.length+1) (root B V).length

def crown := stem P B V ++ [⟨3,[0,1,V.length+1,(root B V).length+1,(stem P B V).length+1],[]⟩]

def link (r : Rows (stem P B V)) :=
  socket (root B V) (P.rows (V.length+1) (root B V).length) r (P.nz _ _)

theorem pivot : (active (crown P B V)).pivot = 1 := by rw [crown,lastLine];rfl

variable {P B V}

theorem crown_op (p : Path IBLP.D (crown P B V)) (r : Rows (stem P B V)) (i : ℕ) :
    op (crown P B V) (i+2) = (link P B V r).rep (i+2) := by
  apply Beyond.repeat_op _ p _ (pivot P B V)
  · funext i
    rw [crown,lastLine]
    cases i with
    | zero => rfl
    | succ i =>
      rw [Link.succ]
      change _ = (stem P B V).length+(i+1)
      simp [Line.ap,Line.minPt,Line.pivot,Line.atN,Line.count];omega
  exact List.dropLast_concat

theorem link_eq (r : Rows (stem P B V)) (Y : Diagram) : (link P B V r).join Y = V ++ parts P B V [Y] := by
  rw [show [Y] = [] ++ [Y] from rfl,lastPack]
  exact (pack_join P r Y).symm

theorem Controls.crown_rank (c : Controls P G) (reg : Regular B F) (v : 0 < V.length)
    (p : Path IBLP.D (crown P B V)) : R (crown P B V) = nfp (slope G F) (R V+1) := by
  have g : Path IBLP.D (stem P B V) := p.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  let s := link P B V r
  have e (n : ℕ) : s.rep (n+1) = V ++ parts P B V [s.rep n] := (s.rep_next n).trans (link_eq r _)
  have path (n : ℕ) : Path IBLP.D (s.rep n) := by
    match n with
    | 0 => exact Path.ofPrefix List.nil_prefix
    | 1 => rw [s.rep_next,show s.rep 0 = [] from rfl,s.join_empty];exact g
    | n+2 => rw [←crown_op p r];exact p.next _ ((sound030.ofPath p).always _)
  have reg' (n : ℕ) := c.regular reg (m:=[s.rep n]) (by simpa [Valid] using path n)
  have pc (n : ℕ) : Path IBLP.D (V ++ parts P B V [s.rep n]) := (e n) ▸ path (n+1)
  let A := nfp (slope G F) (R V+1)
  have base : R V < A := Order.succ_le_iff.mp (le_nfp _ _)
  have z : 0 < A := bot_le.trans_lt base
  have fixed : (level G F A).fn 0 = A := nfp_fp (slope_normal G F) _
  have fix {a} (h : a < A) : (level G F a).fn A = A :=
    (congrArg (level G F a).fn fixed.symm).trans ((level_fix G F h).trans fixed)
  have pow := base_fixed _ (fix z)
  have o : 1 < A := by
    have t := ((isNormal_opow one_lt_omega0).strictMono z).trans_eq pow
    rwa [opow_zero] at t
  have add := isPrincipal_add_omega0_opow A
  rw [pow] at add
  have bound (n : ℕ) : R (s.rep n) < A := by
    induction n with
    | zero => change R [] < _;rw [rank_empty];exact z
    | succ n ih =>
      rw [e]
      have m : mass [s.rep n] < A := by simpa [mass] using ((isNormal_opow one_lt_omega0).strictMono ih).trans_eq pow
      exact ((reg' n).bound v (pc n) (a:=R V) (level G F _).norm.strictMono.le_apply).trans_lt
        (((level G F _).norm.strictMono (add base o)).trans_eq (fix m))
  have advance (n : ℕ) : slope G F (R (s.rep n)) ≤ R (s.rep (n+1)) := by
    rw [e]
    obtain ⟨a,ha⟩ := (reg' n).mem v (pc n)
    have l : R (s.rep n) ≤ mass [s.rep n] := by
      simpa [mass] using (show R (s.rep n) ≤ ω ^ R (s.rep n) from (isNormal_opow one_lt_omega0).strictMono.le_apply)
    exact ((slope_strict G F).monotone l).trans (((level G F _).norm.monotone bot_le).trans_eq ha)
  have lim := expand_lim (sound030.ofPath p) (by rw [pivot];decide)
  have base' : R V < R (crown P B V) := by
    have q := strict P B (pc 1)
    rw [←e] at q
    have w := step_lt (sound030.ofPath p) (Y:=op _ 2) ⟨by simp [crown],_,rfl⟩
    rw [crown_op p r 0] at w
    exact q.trans w
  refine le_antisymm ?_ (nfp_le_fp (slope_normal G F).monotone (Order.succ_le_iff.mpr base') ?_)
  · rw [lim];exact Ordinal.iSup_le_iff.mpr fun n => (congrArg IBLP.Shift.R (crown_op p r n)).trans_le (bound (n+2)).le
  conv => lhs; rw [lim,(slope_normal G F).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le_iff.mpr
  intro n
  have w := step_lt (sound030.ofPath p) (Y:=op _ (n+1+2)) ⟨by simp [crown],_,rfl⟩
  rw [crown_op p r (n+1)] at w
  rw [crown_op p r n]
  exact (advance (n+2)).trans w.le

theorem double_control : Controls double diagonal := by
  intro B F r V v p
  have e : V ++ B.part V ++ double.rows (V.length+1) (V ++ B.part V).length = crown single B V := by
    simp [crown,stem,root,single,Beyond.row,double,duo,Nat.add_assoc]
  rw [e] at p ⊢
  rw [single_control.crown_rank r v p]
  exact congrArg (fun f => nfp f (R V+1)) (funext fun a => congrFun (basic_eq F a) 0)

#print axioms double_control
end
end OrdinalBridge.TbmsLower.Higher
