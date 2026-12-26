import R5TruthSchemeBuild

/-! 内层查询 [G,i,x] 和原解式 [i,G,x] 同时嵌到 [i,G,i,x]。
参数列在两个未读的槽可以不同，分别用于族域与待求的整张表。 -/
set_option autoImplicit false
namespace R5TruthScheme
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth R5AdmissibleSemantics R5UpperTruth
open R5AdmissibleModel
variable {U : Type} {V : Relation U} {a d t h n m k l f g r b v w x y z i j : U}
variable (H : Core V) (R : RowTest V a d t)
include H

theorem not_below (s : Check.Succ V n m) : ¬ Mem V m n :=
  H.kp.asymmetric ((s _).mpr (.inr rfl))

omit H in
theorem self_slot (s : Check.Succ V n m) : Mem V n m := (s _).mpr (.inr rfl)

theorem next_slot (s : Check.Succ V n m) (u : Check.Succ V m k) : Slot V n m k :=
  .inr ⟨not_below H s,u⟩

def Swap (V : Relation U) (n k l f g : U) := ∃m b r,
  Check.Succ V n m ∧ Check.Succ V m k ∧ Check.Succ V k l ∧ Check.Succ V l b ∧
  Well V f l ∧ Well V g l ∧ Well V r b ∧ Shift V n f r ∧ Shift V k g r

include R
variable [Nonempty U]

theorem swap_iff {u v' w' z' : U} (s : Swap V n k l f g)
    (lv : Graph.OnDomain V v n)
    (mu : Mem V u d) (au : Val.Append V v j u) (mw : Mem V w d) (aw : Val.Append V u i w)
    (mz : Mem V z d) (az : Val.Append V w x z)
    (mb : Mem V v' d) (ab : Val.Append V v i v') (mc : Mem V w' d) (ac : Val.Append V v' j w')
    (me : Mem V z' d) (ae : Val.Append V w' x z') :
    Graph.Entry V t f z ↔ Graph.Entry V t g z' := by
  obtain ⟨m,b,r,s,c,e,o,wf,wg,wr,p,q⟩ := s
  have lu := kp_push_length H R mu lv s au
  have lw := kp_push_length H R mw lu c aw
  have lz := kp_push_length H R mz lw e az
  have lb := kp_push_length H R mb lv s ab
  have lc := kp_push_length H R mc lb c ac
  have le := kp_push_length H R me lc e ae
  have mi := ((fits_iff R mb).mpr lb).1 n (self_slot s)
  obtain ⟨_,mi,ei⟩ := mi
  obtain rfl := lb.single ei ((ab.kp_entry H lv).mpr (.inr ⟨rfl,rfl⟩))
  obtain ⟨_,mx,ex⟩ := ((fits_iff R mz).mpr lz).1 k (self_slot e)
  obtain rfl := lz.single ex ((az.kp_entry H lw).mpr (.inr ⟨rfl,rfl⟩))
  obtain ⟨y,my,ay⟩ := R.1.2.2 _ mc _ mi
  obtain ⟨Y,mY,aY⟩ := R.1.2.2 _ my _ mx
  have ly := kp_push_length H R my lc e ay
  have lY := kp_push_length H R mY ly o aY
  have sl : Slot V n k l := .inr ⟨H.kp.asymmetric ((c _).mpr (.inl (self_slot s))),e⟩
  exact (shift_iff H R p wf wr mz mY lz lY (Mapped.push H
    (Mapped.push H (Mapped.insert H lv lb au ab ac) (next_slot H s c) lu lc aw ay)
     sl lw ly az aY)).trans
    (shift_iff H R q wg wr me mY le lY (Mapped.insert H lc ly ae ay aY)).symm


omit H R in
theorem same_order {u v' w' z' : U} (K : Core V) (T : RowTest V a d t)
    (s : Swap V n k l f g) (tr : Tree V b) (root : Mem V f b) (fr : Fresh V b h y)
    (lv : Graph.OnDomain V v n) (lp : Graph.OnDomain V v' n) (eq : Agree V K.omega a h y v v')
    (mu : Mem V u d) (au : Val.Append V v j u) (mw : Mem V w d) (aw : Val.Append V u i w)
    (mz : Mem V z d) (az : Val.Append V w x z)
    {u' : U} (mb : Mem V u' d) (ab : Val.Append V v' j u') (mc : Mem V w' d) (ac : Val.Append V u' i w')
    (me : Mem V z' d) (ae : Val.Append V w' x z') :
    Graph.Entry V t f z ↔ Graph.Entry V t f z' := by
  obtain ⟨_,_,_,s,c,e,_,wf,_⟩ := s
  have lu := kp_push_length K T mu lv s au
  have lw := kp_push_length K T mw lu c aw
  have lz := kp_push_length K T mz lw e az
  have lb := kp_push_length K T mb lp s ab
  have lc := kp_push_length K T mc lb c ac
  have le := kp_push_length K T me lc e ae
  have nu := Agree.append K eq lv lp au ab (.inl rfl)
  have nw := Agree.append K nu lu lb aw ac (.inl rfl)
  exact stable K T fr tr root z mz z' me l (wf.root.1 _ K.least.1) ((fits_iff T mz).mpr lz)
    ((fits_iff T me).mpr le) (Agree.append K nw lw lc az ae (.inl rfl))

end R5TruthScheme
namespace R5TruthScheme
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth R5AdmissibleSemantics R5UpperTruth
open R5AdmissibleModel
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} (A : Frame L)
variable {p h y b v n k l f g i j x u w z : Obj V}

theorem eval_iff (s : Swap (inL V) n k l f g) (tr : Tree (inL V) b) (root : Mem (inL V) f b)
    (fr : Fresh (inL V) b h y) (mp : Mem (inL V) p A.d) (lp : Graph.OnDomain (inL V) p n)
    (mv : Mem (inL V) v A.d) (lv : Graph.OnDomain (inL V) v n)
    (eq : Agree (inL V) L.H.natural A.c h y p v)
    (mi : Mem (inL V) i A.c) (mj : Mem (inL V) j A.c) (mx : Mem (inL V) x A.c)
    (mu : Mem (inL V) u A.d) (au : Val.Append (inL V) v i u)
    (mw : Mem (inL V) w A.d) (aw : Val.Append (inL V) u j w)
    (mz : Mem (inL V) z A.d) (az : Val.Append (inL V) w x z) :
    A.eval f p j i x ↔ Graph.Entry (inL V) A.t g z := by
  letI : Nonempty (Obj V) := ⟨v⟩
  let H := L.H.innerCore
  obtain ⟨u',mb,ab⟩ := A.row.1.2.2 _ mv _ mj
  obtain ⟨w',mc,ac⟩ := A.row.1.2.2 _ mb _ mi
  obtain ⟨z',me,ae⟩ := A.row.1.2.2 _ mc _ mx
  rw [←swap_iff H A.row s lv mb ab mc ac me ae mu au mw aw mz az]
  have a {u w z : Obj V} (a : Mem (inL V) u A.d) (b : Val.Append (inL V) p j u)
      (c : Mem (inL V) w A.d) (d : Val.Append (inL V) u i w)
      (e : Mem (inL V) z A.d) (o : Val.Append (inL V) w x z) :=
    same_order H A.row s tr root fr lp lv eq a b c d e o mb ab mc ac me ae
  constructor
  · rintro ⟨_,_,_,_,_,a₁,b₁,_,c,d,_,e,o,t⟩
    exact (a a₁ b₁ c d e o).mp t
  intro t
  obtain ⟨u,a₁,b₁⟩ := A.row.1.2.2 _ mp _ mj
  obtain ⟨w,c,d⟩ := A.row.1.2.2 _ a₁ _ mi
  obtain ⟨z,e,o⟩ := A.row.1.2.2 _ c _ mx
  exact ⟨mp,mi,mx,mj,u,a₁,b₁,w,c,d,z,e,o,(a a₁ b₁ c d e o).mpr t⟩
end R5TruthScheme
