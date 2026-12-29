import R5NewRenameSubst
import R5NewTable

/-! 对原受检行的七种逻辑分支给出同一张真表上的全赋值有效性。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation Pool
open R5TranslateLogic (Rename Logic eqn)
open R5UpperKB.Machine (Pass)
open R5TranslateCombined.Eval (checked)
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {B F : Bool → Obj D} {g z : Obj D}
    {V : Obj D → Obj D → Obj D → Prop} {L : Obj D → Obj D → Prop}
    {b : Bool} {p q t x y h i u : M.N}
    (P : Pool W B F) (wg : W.has g)
    (d : Equations R (domain F) g (atoms R A B F V L) (change B F))

include P d in
theorem eqn_same (m : mem z (domain F)) :
    Sat D g (eqn R x y) z ↔ Renaming.Same B F z z false x y := by
  obtain ⟨a,v,k⟩ := P.total m false (nat_mem D x)
  obtain ⟨c,w,l⟩ := P.total m false (nat_mem D y)
  rw [eqn,d.atomic _ (by decide) _ _ m,atom_eq R A,apply_iff P m v w k l]
  exact ⟨fun e => Renaming.same_value P m m k (e.symm ▸ l),
    fun j => P.unique m ((j _ v).mp k) l⟩

include P wg d

theorem rename_replace (s : Syntax R t p) (r : Rename R false x y p q) :
    Valid D (domain F) g (imp R (eqn R x y) (imp R p q)) := by
  have a := reads A P.has wg P.change_plain d P.slots (atom_agree R A)
  intro z m
  apply (a.implication _ _ m).mpr
  intro e
  apply (a.implication _ _ m).mpr
  have h := (eqn_same R A P d m).mp e
  exact (rename_sat R A P wg d s r m m (fun _ _ _ _ _ _ => Iff.rfl) h).mp

theorem rename_intro (s : Syntax R t p) (r : Rename R b x y p q) :
    Valid D (domain F) g (imp R q (ex R (tag b) x p)) := by
  have a := reads A P.has wg P.change_plain d P.slots (atom_agree R A)
  intro z m
  apply (a.implication _ _ m).mpr
  intro e
  obtain ⟨w,n,u,j⟩ := rename_write R A P wg d s r m
  exact (d.quantifier _ _ _ _ m).mpr ⟨w,n,u,j.mpr e⟩

theorem rename_spec (s : Syntax R t p) (r : Rename R b x y p q) :
    Valid D (domain F) g (imp R (gen R (tag b) x p) q) := by
  have a := reads A P.has wg P.change_plain d P.slots (atom_agree R A)
  intro z m
  apply (a.implication _ _ m).mpr
  intro e
  obtain ⟨w,n,u,j⟩ := rename_write R A P wg d s r m
  apply j.mp
  by_contra f
  exact (d.negation _ _ m).mp e ((d.quantifier b x _ _ m).mpr
    ⟨w,n,u,(d.negation _ _ n).mpr f⟩)

theorem logic (row : Row R h i u) (hit : Logic R u) : Valid D (domain F) g (R.left u) := by
  rcases hit with a|e|⟨r,e|e|e⟩|⟨r,e|e⟩
  · exact table R A P wg d row.1 a
  · rw [e]
    intro z m
    exact (eqn_same R A P d m).mpr (fun _ _ => Iff.rfl)
  · rw [e]; exact rename_replace R A P wg d row.2.1 r
  · rw [e]; exact rename_intro (b:=false) R A P wg d row.2.1 r
  · rw [e]; exact rename_spec (b:=false) R A P wg d row.2.1 r
  · rw [e]; exact rename_intro (b:=true) R A P wg d row.2.1 r
  rw [e]; exact rename_spec (b:=true) R A P wg d row.2.1 r

theorem logic_rows (pass : Pass R checked h) (i : M.N) (hi : i < R.S (top R h)) :
    Logic R (slot R h i) → Valid D (domain F) g (stmt R h i) :=
  logic R A P wg d ((checks R pass).1.1.step R hi)

end R5NewClock.Proof
