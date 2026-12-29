import R5KPointsCompress
namespace R5KPoints
open GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : X → U}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z : U}
open R5KVector
variable [Nonempty U] {D : Stage V a k}

omit [Nonempty U] in
theorem Place.widen (w : Place V n p f) (s : Sub V p a) : Place V n a f :=
  ⟨⟨w.1.1,fun _ _ e => s _ (w.1.2 _ _ e)⟩,fun _ i _ j ij _ _ _ _ e v =>
    w.2 _ i _ j ij _ (w.1.2 _ _ e) _ (w.1.2 _ _ v) e v⟩

omit [Nonempty U] in
theorem Atom.retarget (u : Atom D g n f b t i j q)
    (w : Place V n p f) (el : Mem V e D.labels)
    (lift : j=n → ∀ x, Mem V x p → Edge V D.d g q x b → Edge V D.d g q x e) :
    Atom D g n f e t i j q := by
  obtain ⟨ev,x,xl,v,y,yl,m,r⟩ := u
  refine ⟨ev,x,xl,v,?_⟩
  rcases m with h|⟨eq,rfl⟩
  · exact ⟨y,yl,.inl h,r⟩
  exact ⟨_,el,.inr ⟨eq,rfl⟩,lift eq _ (w.1.2 _ _ v) r⟩

/- 低于截点的坐标被冻结，其余坐标压入截点以下。 -/
omit [Nonempty U] in
theorem Eval.no_rise (pa : Mem V p a) (tt : Template V D.C.omega k n t)
    (old : Place V n a f) (new : Place V n p h) (pin : Freeze V n p f h)
    (rk : Mem V r D.keys) (sk : Mem V s D.keys)
    (v : Eval V k n D.labels t f r) (u : Eval V k n D.labels t h s) :
    ¬R5KVector.Earlier V D.alphabet k r s := by
  rintro ⟨i,m,_,x,_,w,y,_,l,z⟩
  have r0 := ((D.key _).mp rk).1
  have s0 := ((D.key _).mp sk).1
  obtain ⟨j,jw,e⟩ := tt.1.read m
  rcases tt.2 i m j jw e with jm|rfl
  · obtain ⟨b,ba,o⟩ := old.1.read jm
    obtain ⟨c,cp,q⟩ := new.1.read jm
    obtain rfl := r0.single w ((v i m).2 _ jm e _ ((D.label _).mpr (.inl ba)) o)
    obtain rfl := s0.single l ((u i m).2 _ jm e _ ((D.label _).mpr (.inl (D.ord.1 _ pa _ cp))) q)
    obtain rfl := new.1.1.single q (pin _ jm _ (D.ord.2 _ pa _ cp _ z) o)
    exact D.C.kp.no_self _ z
  obtain rfl := r0.single w ((v i m).1 e)
  obtain rfl := s0.single l ((u i m).1 e)
  exact D.C.kp.no_self _ z

theorem Eval.below (pa : Mem V p a) (tt : Template V D.C.omega k n t)
    (old : Place V n a f) (new : Place V n p h) (pin : Freeze V n p f h)
    (rk : Mem V r D.keys) (sk : Mem V s D.keys)
    (v : Eval V k n D.labels t f r) (u : Eval V k n D.labels t h s)
    (lt : R5KVector.Earlier V D.alphabet k r q) : R5KVector.Earlier V D.alphabet k s q := by
  have r0 := (D.key _).mp rk
  rcases (compare_vec D.C.kp D.alpha_ord D.len_ord r0 ((D.key _).mp sk)).resolve_left
      (v.no_rise pa tt old new pin rk sk u) with rfl|e
  · exact lt
  exact e.trans D.C.kp D.alpha_ord D.len_ord r0 lt

def Same (D : Stage V a k) (g p q : U) :=
  ∀ x, Mem V x p → (Edge V D.d g q x p ↔ Edge V D.d g q x a)

namespace Positive
variable (pos : Positive D g p) (rows : Rows D g) (pa : Mem V p a)
include pos rows pa

theorem step (qk : Mem V q D.keys)
    (ih : ∀ r, Mem V r D.keys → R5KVector.Earlier V D.alphabet k r q → Same D g p r) :
    Same D g p q := by
  intro x xp
  have pl := (D.label _).mpr (.inl pa)
  have xa := D.ord.1 _ pa _ xp
  have xl := (D.label _).mpr (.inl xa)
  rw [rows _ pl _ qk _ xl,rows _ D.endpoint _ qk _ xl]
  constructor
  · rintro ⟨_,req⟩
    refine ⟨xa,?_⟩
    intro n nw f w
    obtain ⟨h,l,pin,yes⟩ := pos _ nw _ w
    obtain ⟨y,v,fix,copy⟩ := req _ nw _ l
    refine ⟨y,v,?_,?_⟩
    · exact fun i m z e t => fix i m z e (pin i m z (D.ord.2 _ pa _ xp _ e) t)
    intro t tt i im j jm r rk u e
    obtain ⟨s,sk,z⟩ := yes _ tt _ im _ jm ⟨_,rk,u⟩
    have earlier := fun eq => Eval.below pa tt w l pin rk sk u.1 z.1 (e eq)
    have a0 := z.retarget l pl (fun eq _ m => (ih _ sk (earlier eq) _ m).mpr)
    exact copy _ tt _ im _ jm _ sk a0 earlier
  rintro ⟨_,req⟩
  refine ⟨xp,?_⟩
  intro n nw f w
  obtain ⟨y,v,fix,copy⟩ := req _ nw _ (w.widen (D.ord.1 _ pa))
  refine ⟨y,v,fix,?_⟩
  intro t tt i im j jm r rk u e
  have a0 := u.retarget w D.endpoint (fun eq _ m => (ih _ rk (e eq) _ m).mp)
  exact copy _ tt _ im _ jm _ rk a0 e

theorem agreement (qk : Mem V q D.keys) : Same D g p q := by
  have test : Def V {id} (Same D g p) := by unfold Same Edge; kp_form
  refine vec_induction D.C D.len (.small test) ?_ q ((D.key _).mp qk)
  intro r rv ih
  exact pos.step rows pa ((D.key _).mpr rv) fun _ rk => ih _ ((D.key _).mp rk)

theorem initial (qk : Mem V q D.keys) : Edge V D.d g q p a := by
  have pl := (D.label _).mpr (.inl pa)
  apply (rows _ D.endpoint _ qk _ pl).mpr
  refine ⟨pa,?_⟩
  intro n nw f w
  obtain ⟨h,l,pin,yes⟩ := pos _ nw _ w
  refine ⟨h,l,pin,?_⟩
  intro t tt i im j jm r rk u _
  obtain ⟨s,sk,z⟩ := yes _ tt _ im _ jm ⟨_,rk,u⟩
  exact ⟨s,sk,z.retarget l pl (fun _ _ m => (pos.agreement rows pa sk _ m).mpr)⟩

end Positive
end
end R5KPoints
