import R5TranslateEndCode

/-! 保留原头检查，另逐构造核准 lastProg 的输出。燃料与其余四项中的非头项均不变。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateEnd
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5UpperKB.Machine
open R5UpperChecker (checker last last_pair tag val)
open R5AdmissibleRoot (accepts)
open Raw (PR PRPred)
open scoped Classical
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel

def Matches (p : α) :=
  (R.left p = R.zero ∧ lastProg.val R p = source R false R.zero (R.right p)) ∨
  ∃ d, d < R.left p ∧ R.left p = R.S d ∧ lastProg.val R p = source R true d (R.right p)

theorem pr_matches : PRPred Matches := by
  have t := lastProg.pr
  have z := (PR.id.left.eq PR.zero).and (t.eq (pr_source false PR.zero PR.id.right))
  have s := ((PR.id.left.left.eq PR.id.right.succ).and
    ((t.comp PR.id.left).eq (pr_source true PR.id.right PR.id.left.right))).exBound PR.id.left
  refine (z.or s).of_iff ?_
  intro N l u T r x
  simp only [Matches,r.left_pair,r.right_pair]

theorem standard_pair (b : Bool) (d e : ℕ) :
    lastProg.val M (Nat.pair ((dom b d).elim 0 Nat.succ) e) = source M b d e := by
  rw [lastProg.std,last_pair,source_std]

theorem matches_std (p : ℕ) : Matches M p := by
  have a : Nat.pair (tag p) (val p) = p := Nat.pair_unpair _
  rw [← a,Matches,proj₁,proj₂]
  generalize tag p = i
  rw [show tag (Nat.pair i (val p)) = i by simp [tag],
    show val (Nat.pair i (val p)) = val p by simp [val]]
  cases i with
  | zero => exact .inl ⟨rfl,standard_pair false 0 _⟩
  | succ d => exact .inr ⟨d,Nat.lt_succ_self _,rfl,standard_pair true d _⟩

def Strict (h : α) := Check R h ∧ Matches R (R.right h)

theorem pr_strict : PRPred Strict := pr_check.and (pr_matches.pre PR.id.right)

theorem strict_std (h : ℕ) : Strict M h ↔ accepts checker h :=
  (and_iff_left (matches_std _)).trans (check_std h)

theorem compile_head : ∃ a : Test (accepts checker),
    ∀ {β : Type} [LinearOrder β] [Zero β] {T : ℕ → β → β → Prop}
      (r : RawModel T) (h : β), Run r a h ↔ Strict r h := by
  obtain ⟨c,n,e⟩ := pr_strict
  have v {β : Type} [LinearOrder β] [Zero β] {T : ℕ → β → β → Prop}
      (r : RawModel T) (h : β) : r.run (Raw.bit c) h r.one ↔ Strict r h :=
    (r.bit_iff c n h).trans (e r h)
  refine ⟨⟨_,Raw.bit_noSearch n,?_⟩,v⟩
  intro h
  apply Part.eq_some_iff.mpr
  split
  · next p => exact (v M _).mpr ((strict_std _).mpr p)
  · next p => exact ((M).bit_output c n h).resolve_right (mt ((v M _).trans (strict_std _)).mp p)

def B : Parts checker := {D with head := compile_head.choose}

theorem fuel_eq : B.fuel = D.fuel := rfl

theorem pass_checked (h : α) : Pass R B h ↔ Strict R h := by
  rw [Pass,R.test,R.pair_unpair]
  exact compile_head.choose_spec R h

theorem pass_iff (h : α) : Pass R B h ↔ Pass R D h ∧ Matches R (R.right h) := by
  rw [pass_checked,pass]; rfl

theorem standard_head (h : ℕ) : Pass M B h ↔ checker.verify (tag h) (val h) :=
  (pass_checked M _).trans (strict_std h)

theorem common_index :
    (∀ x y, (implementation B).index.eval (Nat.pair x y) =
      Part.some (if R5AdmissibleRoot.earlier checker x y then 1 else 0)) ∧
    W (indexOf (implementation B).index) = Cmp R B := by
  exact ⟨fun x y => by rw [← cmp_std B]; exact (uniform B).choose_spec.2.1 x y,same B R⟩

def Tag (b : Bool) (d : α) := if b then R.S d else R.zero

theorem split_head {h : α} (a : Strict R h) : ∃ b d,
    R.left (R.right h) = Tag R b d ∧
    lastProg.val R (R.right h) = source R b d (R.right (R.right h)) := by
  rcases a.2 with ⟨z,p⟩|⟨d,_,s,p⟩
  · exact ⟨false,R.zero,z,p⟩
  exact ⟨true,d,s,p⟩

end
end R5TranslateEnd
