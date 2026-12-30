import R5PosEnumNext
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
noncomputable section
namespace R5Pos.Enum
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
variable {F : Base}
variable {x a b y h : Expr} {c : Column} {n v i j k : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}

open Fork (handle token)
open Diag (ctrl)

def seed (n : ℕ) := (handle n).snoc ((head 3 .nil).snoc 3 .nil)

theorem seed_std (n : ℕ) : Generated (seed n) := by
  have r : Raw.fs (mark 4 (handle n)) 1 = some ((handle n).snoc (head 3 (token 5))) := by
    simp [Raw.fs,handle,Iter.base,token,single,head,pair,mark,run,one,locate,splice,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries]
  have a := hit (Fork.token_mark n) r
  have g : Generated ((handle n).snoc (head 3 (stair 5 1))) := generated a (Archive.atom a
    (.inside (.heads (by simp) (by simp [Column.entries,head,stair]))))
  have t : Raw.fs ((handle n).snoc (head 3 (stair 5 1))) 1 =
      some ((handle n).snoc ((head 3 .nil).snoc 3 .nil)) := rfl
  exact hit g t

noncomputable def stage : ℕ → Base
  | 0 => gammaBase
  | j+1 => (stage j).next

abbrev familyD (j : ℕ) := (stage j).diagonal
abbrev joint := Ordinal.derivFamily familyD

theorem down {F : Base} {α : Ordinal.{0}} (h : F.diagonal α = α) : F.fn α = α := by
  have pos := (F.positive α 0).trans_eq h
  rw [←F.zero]
  exact (congrArg (F.level 0) h.symm).trans ((F.fp pos).trans h)

#print axioms seed_std
end R5Pos.Enum
