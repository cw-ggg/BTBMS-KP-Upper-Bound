import R5NewNumberFixed

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewNumber
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5NewClock.Proof R5NewClock.Proof.Pool R5TranslateVerified
open R5TranslateEnd (mark)
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {L : Obj D → Obj D → Prop}
    {g : Obj D} {p q x y k : M.N}

open OneY.PairPTO.ACA.Second R5TranslateEval
open R5TranslateNumber.Form (base test combine recursion minimum sentence sentence_code
  fixed atPair call run triple lt eq)
namespace Eval
variable (t : Tags R A B V) (z : M.N) (ρ : Env M D)

theorem graph (a : T) (x y : M.N) : V (natObj D (mark R ((T.graph a).eval R z))) (t.N x) (t.N y) ↔
    R5TranslateEval.run R (a.eval R z) x y := by
  rw [t.run,show (T.graph a).eval R z = (T.graph T.arg).eval R (a.eval R z) from rfl]
  exact (show _ from by rw [toName]; exact exposed R (pairLaw R A) _ _ _)

theorem less (x y : M.N) : V (natObj D (mark R (num R lessIndex))) (t.N x) (t.N y) ↔ x < y := by
  rw [std t,R.less]

theorem projections (x y z : M.N) :
    (V (natObj D (mark R (num R Raw.fstIndex))) (t.N z) (t.N x) ∧
     V (natObj D (mark R (num R Raw.sndIndex))) (t.N z) (t.N y)) ↔ z = R.pair x y := by
  rw [std t,std t,R.fst_graph,R.snd_graph]
  constructor
  · rintro ⟨rfl,rfl⟩; exact (R.pair_unpair _).symm
  rintro rfl; rw [R.left_pair,R.right_pair]; exact ⟨rfl,rfl⟩

variable (c d : T)
include t

theorem base_true (l : R5TranslateVerified.Plain R (c.eval R z)) : eval R B V z (base c) ρ := by
  simp (disch:=decide) only [R5TranslateNumber.Form.base,R5TranslateNumber.Form.eq,R5TranslateNumber.Form.run,atPair,RawSyntax.pair,RawSyntax.run,liftF,R5TranslateNumber.Form.fixed,eval,all_iff _ _ t,some_iff _ _ t,arr_iff,
    T.eval,push,(numeral_inj R).eq_iff,graph t,true_and,if_neg,↓reduceIte,t.inj.eq_iff,←show Raw.fstIndex = Raw.runIndex .left from rfl,←show Raw.sndIndex = Raw.runIndex .right from rfl,projections t]
  exact ⟨fun _ _ _ => unique R,total R l,fun x y t w h g => ((run0 R x y).mp h).trans ((run0 R t w).mp g).symm,
    fun _ _ => ⟨_,rfl⟩,fun _ _ _ _ h g => h.trans g.symm⟩

theorem test_true : eval R B V z (test c) ρ := by
  simp (disch:=decide) only [R5TranslateNumber.Form.test,call,R5TranslateNumber.Form.run,atPair,RawSyntax.pair,RawSyntax.run,liftF,R5TranslateNumber.Form.fixed,eval,
    all_iff _ _ t,some_iff _ _ t,both_iff,T.eval,push,(numeral_inj R).eq_iff,graph t,true_and,if_neg,↓reduceIte,
    ←show Raw.fstIndex = Raw.runIndex .left from rfl,←show Raw.sndIndex = Raw.runIndex .right from rfl,
    projections t,run0,run1,exists_eq_left]
  exact fun _ _ => (t.run _ _ _).trans (exists_congr (yes R _ _ _))

theorem combine_true : eval R B V z (combine c d) ρ := by
  simp (disch:=decide) only [R5TranslateNumber.Form.combine,R5TranslateNumber.Form.run,atPair,RawSyntax.pair,RawSyntax.run,liftF,R5TranslateNumber.Form.fixed,eval,
    all_iff _ _ t,some_iff _ _ t,both_iff,T.eval,push,(numeral_inj R).eq_iff,graph t,true_and,if_neg,↓reduceIte,
    ←show Raw.fstIndex = Raw.runIndex .left from rfl,←show Raw.sndIndex = Raw.runIndex .right from rfl,
    projections t,toJ,toC]
  exact ⟨runJ R _ _,runC R _ _⟩

theorem recursion_true : eval R B V z (recursion c d) ρ := by
  simp (disch:=decide) only [R5TranslateNumber.Form.recursion,triple,call,R5TranslateNumber.Form.run,atPair,RawSyntax.pair,RawSyntax.run,liftF,R5TranslateNumber.Form.fixed,eval,
    all_iff _ _ t,some_iff _ _ t,both_iff,T.eval,push,(numeral_inj R).eq_iff,graph t,true_and,if_neg,↓reduceIte,
    ←show Raw.fstIndex = Raw.runIndex .left from rfl,←show Raw.sndIndex = Raw.runIndex .right from rfl,
    projections t,run0,run1,exists_eq_left,toI]
  exact ⟨runI0 R _ _,runIS R _ _⟩

theorem minimum_true : eval R B V z (minimum c) ρ := by
  simp (disch:=decide) only [R5TranslateNumber.Form.minimum,R5TranslateNumber.Form.lt,R5TranslateNumber.Form.eq,call,R5TranslateNumber.Form.run,atPair,RawSyntax.pair,RawSyntax.run,RawSyntax.lt,
    liftF,R5TranslateNumber.Form.fixed,eval,all_iff _ _ t,some_iff _ _ t,both_iff,arr_iff,T.eval,push,(numeral_inj R).eq_iff,graph t,
    true_and,if_neg,↓reduceIte,t.inj.eq_iff,
    ←show Raw.fstIndex = Raw.runIndex .left from rfl,←show Raw.sndIndex = Raw.runIndex .right from rfl,
    projections t,run0,exists_eq_left,toS,less t]
  exact runS R _

theorem sentence_true (l : R5TranslateVerified.Plain R (R.left z)) : eval R B V z sentence ρ := by
  have h := A.numeric.base _ (.number (pa_extends (raw_sentence .zero .zero)))
  unfold R5TranslateNumber.Form.sentence
  exact ⟨(every_iff R B V z ρ _ _ _).mpr (fun _ _ => rfl),
    base_true t z ρ T.arg.fst l,
    fixed_true t z R5TranslateNumber.order_closed (fun a b u => (h a b u).2.2.1) ρ,
    fixed_true t z R5TranslateNumber.coding_closed (fun a b u => (h a b u).2.2.2.1) ρ,
    test_true t z ρ T.arg.fst,combine_true t z ρ T.arg.fst T.arg.snd,
    recursion_true t z ρ T.arg.fst T.arg.snd,minimum_true t z ρ T.arg.fst⟩

theorem pa (P : Pool W B F) (E : Table R A B F g V L) (h : R5TranslateVerified.PA R x)
    (link : Linked R (paProg.val R x) q) : R5NewClock.Proof.Valid D (domain F) g q := by
  rcases h with ⟨_,a⟩|⟨n,_,_,a,l,_⟩
  · rw [a] at link
    exact pair t x P E link
  rw [a,← sentence_code] at link
  exact closed P E (read P E _) (fun σ => sentence_true t n σ l) link

end Eval
end R5NewNumber
