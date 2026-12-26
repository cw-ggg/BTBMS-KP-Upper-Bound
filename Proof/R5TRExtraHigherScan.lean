import R5TRExtraHigherBase
import R5TRExtraHigherModel
set_option autoImplicit false
set_option maxHeartbeats 125000000
set_option maxRecDepth 12000
namespace R5TRExtraHigher
open R5TRExtraStart
run_elab liftDecls [`R5TRReselectStart.Port.R5TRAdvance.Drop.hit,`R5TRReselectStart.Port.R5TRAdvance.Drop.lt,
  `R5TRReselectStart.Port.R5TRAdvance.Drop.bad,`R5TRPhysicalCover.whole]

/- 原扫描引理直接依赖的接口按同名对应到扩表页。各个新证明项由内核复核。 -/
open Lean in
run_elab do
  let env ← getEnv
  let mut bridge := []
  for n in [`R5TRAdvanceCover.readMother,`R5TRAdvanceCover.followed,`R5TRAdvanceCover.canReach,
            `R5TRAdvanceCover.conserved,`R5TRAdvanceCover.actualAdjacent] do
    for d in (env.find? n).get!.getUsedConstantsAsSet do
      let target := `R5TRExtraStart.Port ++ d
      if env.contains target then bridge := (d,target)::bridge
  liftDecls [`R5TRAdvanceCover.readMother,`R5TRAdvanceCover.followed,`R5TRAdvanceCover.canReach] bridge
end R5TRExtraHigher
