import OrdinalBridge.Payments.Stroke

/-! A fixed width bound controls the whole history, including repeated
releases. The first address is needed for tables not yet carrying Two. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Incoming
open OmegaY YNext.TreeBook
open YNext.TreeBook.Table.Ledger (Travel)
open OmegaY.PTO (old_cut)
noncomputable section
open scoped Classical
variable {K M N i j n x y c u S : ℕ} {F G H : Frame} {a : Row}

def firstCode (K : ℕ) (F : Frame) := pack K (fun x => digit K F x 1 x) (F.width-1)

def lastMark (F : Frame) :=
  ((Finset.range F.width).filter (fun i => F.arrow 2 i (F.width-1))).sup (· + 1)

theorem mark_le (F : Frame) : lastMark F ≤ F.width := by
  apply Finset.sup_le
  intro i hi
  exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1

theorem mark_ge (e : F.arrow 2 i (F.width-1)) (l : i<F.width) : i+1 ≤ lastMark F :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,e⟩)

theorem first_bound (K : ℕ) (F : Frame) : firstCode K F < (K+1)^(F.width-1) :=
  pack_bound _ (fun i => digit_le K F i 1 i) _

local notation "G₀" => extend F c a j

theorem push_first (p : Push F K c a j) :
    firstCode K G₀ < firstCode K F ∨
      firstCode K G₀ = firstCode K F ∧ lastMark G₀ ≤ lastMark F := by
  have atOne := p.base.positive p.source p.room.leaf
  have fixed (i : ℕ) (l : i<F.width-1) (g : i<c ∨ 1<a) :
      digit K G₀ i 1 i=digit K F i 1 i := by
    have b : i<F.width := by omega
    obtain ⟨d,_,q⟩ := p.base.follow b (p.base.first b)
    have f := p.adjacent q
    have e : move F c a j i 1=1 := g.elim (fun t => Push.keep (p.out t)) Push.before
    rw [e] at f
    exact (digit_eq p.sound b f (.inl rfl)).trans (digit_eq p.base b q (.inl rfl)).symm
  by_cases q : 1=a ∧ c<F.width-1
  · left
    obtain ⟨rfl,l⟩ := q
    apply pack_lt (fun i => digit_le K _ i 1 i) l
    · exact fun i t => (fixed _ (t.trans l) (.inl t)).le
    obtain ⟨d,_,f⟩ := p.base.follow p.source p.room.leaf
    rw [digit_eq p.sound p.source (p.fresh (.inl rfl)) (.inl rfl),
      digit_eq p.base p.source f (.inl rfl)]
    exact f.maximal p.room p.cap
  have free (i) (l : i<F.width-1) : i<c ∨ 1<a := by
    rcases atOne.eq_or_lt with t|t
    · exact .inl (l.trans_le (le_of_not_gt (fun h => q ⟨t,h⟩)))
    exact .inr t
  right
  refine ⟨le_antisymm (pack_mono fun i l => (fixed i l (free _ l)).le)
    (pack_mono fun i l => (fixed i l (free _ l)).ge),?_⟩
  apply Finset.sup_le
  intro i t
  obtain ⟨v,e⟩ := Finset.mem_filter.mp t
  have w : i<F.width-1 := (p.sound.shape e).1
  apply mark_ge (F:=F) _ (Finset.mem_range.mp v)
  rcases free i w with l|l
  · exact (p.frozen l).mp e
  rcases Push.prior e with ⟨s,b,d,h,_⟩
  rcases d.eq_or_lt with rfl|d
  · exact b
  rw [Push.before (d.trans_le (two_le_of_one_lt l))] at h
  exact (d.not_ge h).elim

theorem edits_first (p : YNext.TreeBook.Edits K n F G) :
    firstCode K G < firstCode K F ∨ firstCode K G = firstCode K F ∧ lastMark G ≤ lastMark F := by
  induction p with
  | refl => exact .inr ⟨rfl,le_rfl⟩
  | step _ p => exact push_first p
  | thenDo _ _ f g => rcases f with f|⟨f,a⟩ <;> rcases g with g|⟨g,b⟩ <;> omega

/-- At the final cut no second-address arrow from c or later can survive.
The repair script only has masters at or after the old sentinel. -/
theorem released_drop (p : Released F G K) :
    G.width=F.width ∧ firstCode K G=firstCode K F ∧ lastMark G<lastMark F := by
  obtain ⟨H,c,S,h,⟨v⟩,rfl⟩ := p
  have eq : F.width-1=S := by omega
  have m (i) (l : i<F.width-1) :
      digit K (shorten H F.width) i 1 i = digit K F i 1 i := by
    have b : i<F.width := by omega
    have t := v.align.orig
    obtain ⟨d,_,q⟩ := t.follow b (t.first b)
    have old (s) : In (shorten H F.width) i s ↔ In F i s := by
      change s ∈ H.leaves i ↔ s ∈ F.leaves i
      rw [v.left_leaf i (by omega)]
    have f : Adj (shorten H F.width) i 1 d :=
      ⟨⟨(old _).mpr q.leaf,fun _ w => q.stop ((old _).mp w)⟩,
        q.next.imp ((old _).mpr) (fun e => e.trans v.limit.symm)⟩
    exact (digit_eq (short_strict v.target v.width).toSound b f (.inl rfl)).trans
      (digit_eq t.toSound b q (.inl rfl)).symm
  refine ⟨rfl,le_antisymm (pack_mono fun i l => (m i l).le) (pack_mono fun i l => (m i l).ge),?_⟩
  have r : c+1 ≤ lastMark F := mark_ge (by rw [eq];exact v.align.edge) (v.cu.trans v.uw)
  apply lt_of_le_of_lt _ (show c < lastMark F from r)
  apply Finset.sup_le
  intro i q
  have e := (short_iff.mp (Finset.mem_filter.mp q).2).1
  change H.arrow 2 i (F.width-1) at e
  rw [eq] at e
  have l := (v.target.shape e).1
  by_contra! b
  have g := (v.edit.earlier l).mp e
  have r := v.align.cross (s:=2) (show c ≤ i by omega) l le_rfl
  rw [old_cut v.cu] at r
  exact (lt_irrefl _) (r.mp g).2.1

theorem travel_eq (t : Travel K F G) (l : G.width=F.width) : G=F := by
  induction t with
  | refl => rfl
  | step p => exact ((wider p).ne l.symm).elim
  | thenDo p q a b =>
    have := travel_le p
    have := travel_le q
    exact (b (by omega)).trans (a (by omega))

def chunk (K M : ℕ) := (K+1)^M*(M+1)

def pen (K M : ℕ) (F : Frame) := firstCode K F*(M+1)+lastMark F

def clock (K M : ℕ) (F : Frame) := (M-F.width)*chunk K M + pen K M F

theorem pen_bound (K : ℕ) (h : F.width≤M) : pen K M F < chunk K M := by
  have q := (first_bound K F).trans_le (Nat.pow_le_pow_right (Nat.succ_pos _) (show F.width-1≤M by omega))
  have e := Nat.mul_le_mul_right (M+1) q
  rw [Nat.succ_mul] at e
  exact (Nat.add_lt_add_left (show lastMark F < M+1 by have := mark_le F; omega) _).trans_le e

theorem down_drop (d : Down K G F) (h : G.width≤M) :
    F.width≤G.width ∧ clock K M G < clock K M F := by
  obtain ⟨W,Z,⟨e⟩,t,p⟩ := d
  obtain ⟨a,b,q⟩ := released_drop p
  have w := e.width
  have r := travel_le t
  have l : F.width≤G.width := by omega
  refine ⟨l,?_⟩
  rcases l.eq_or_lt with u|u
  · obtain rfl := travel_eq t (by omega)
    rw [clock,clock,u]
    apply Nat.add_lt_add_left
    unfold pen
    rcases edits_first e with y|⟨y,v⟩
    · have m := Nat.mul_le_mul_right (M+1) (b.trans_lt y)
      rw [Nat.succ_mul] at m
      have := mark_le G
      omega
    rw [b,y];omega
  have m := Nat.mul_le_mul_right (chunk K M) (show M-G.width+1≤M-F.width by omega)
  rw [Nat.succ_mul] at m
  have := pen_bound K h
  unfold clock;omega

#print axioms push_first
#print axioms released_drop
#print axioms down_drop
end
end WeakRelay.LinkFair.Incoming
