import R5TRExtraTerminal
import R5TRExtraStrict
import R5TRExtraPropagate
import R5TRExtraHigher
import R5TRPortAudit
import R5TranslateCombinedComplete

/-! 普通 BTBMS 全部标准有限式的良序与严格上界。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500
namespace R5TRExtraComplete
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRAlignment
open OmegaY.PTO.Gap.Thin

/-- 任取原模型中的反轨迹。框架由其状态与图构成，末级两项检验使用同一条实迹。 -/
theorem stopsAll : R5TRPortAudit.StopsAll := by
  rintro m hm M G sch w facts ⟨x,u,r,a,b⟩
  let path : R5TRClock.Path m G := ⟨x,u,r,a,b⟩
  obtain ⟨_,_,R,⟨f⟩⟩ := frame facts path
  exact R5TRExtraTerminal.stop f facts w sch hm
    (R5TRExtraStrict.oldCheck f facts w sch)
    (R5TRExtraPropagate.bareCheck f facts w sch)
    (R5TRExtraHigher.pageCheck f facts w sch)
    (fun _ v _ _ h _ _ => R5TRExtraPropagate.actualExit f facts w sch (v.r.family h))
    (fun _ _ tr _ h _ t _ => R5TRExtraHigher.finalExit tr h t)

/-- 包含两个小种子，逐个外部自然数取得实际程序及其理论内证明。 -/
theorem perSeed : PerSeed := R5UpperSeeds.fromNative stopsAll

theorem globalWO : IsWellOrder BTBMS.Std BTBMS.Std.lt := perSeed.globalWO

/-- 全域严格界。U 采用原稿中程序具名的枚举图理论。 -/
theorem upper_checked : R5AdmissibleDomain.B globalWO < Bare.pto R5UpperEnumeration.UNamed :=
  R5TranslateCombined.Eval.upper_checked perSeed

open R5TranslateCombined.Eval R5UpperKB.Machine

/-- 严格号来自同一棵受检树的空根，保留两理论对同一呈示的证明。 -/
theorem checked_chain :
    let s := R5UpperChecker.proofs.sound standard_valid
    let root := R5AdmissibleRoot.position s []
    let order := R5AdmissibleRoot.declared (implementation checked) s
    R5AdmissibleDomain.B globalWO ≤ sizeS ∧ sizeS ≤ root ∧ root < order.otp ∧
    order.otp = root + 1 ∧ order.otp ≤ Bare.pto R5AdmissibleModel.Syntax.D₁Named ∧
    Bare.pto R5AdmissibleModel.Syntax.D₁Named ≤ Bare.pto R5UpperEnumeration.UNamed ∧
    Bare.proves R5AdmissibleModel.Syntax.D₁Named order ∧
    Bare.proves R5UpperEnumeration.UNamed order := by
  obtain ⟨b,c,d,e,g,k⟩ := R5TranslateCombined.Eval.checked_chain perSeed
  exact ⟨b,c,d,g,e,R5UpperEnumeration.monotone,k,R5UpperEnumeration.transfer k⟩

/-- 展开普通域序型与 U 的新增公理，良序证明一并给出。 -/
theorem upper : ∃ w : IsWellOrder BTBMS.Std BTBMS.Std.lt,
    @Ordinal.type BTBMS.Std BTBMS.Std.lt w <
      Bare.pto (insert R5UpperEnumeration.Sentence.existsGraph GapStudy.Separation.Schema.KNamed) :=
  ⟨globalWO,upper_checked⟩
end R5TRExtraComplete
