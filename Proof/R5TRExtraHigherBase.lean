import R5TRExtraStartJoin
import R5TRExtraPropagateScene
import R5TRExtraColorsOrigin
import R5TRAdvanceCoverFind
set_option autoImplicit false
set_option maxHeartbeats 125000000
set_option maxRecDepth 12000
namespace R5TRExtraHigher
open R5TRExtraStart
/- 复用扩表的声明变换，仅取扫描、实选、旧名和整词判读所需的证明。 -/
run_elab liftDecls [`R5TRReselectStart.Port.R5TRAdvance.drop,
  `R5TRReselectStart.Port.R5TRAdvance.family,`R5TRReselectStart.Port.R5TRAdvance.final,
  `R5TRReselectStart.Port.R5TRAdvance.offered,`R5TRReselectStart.Port.R5TRAdvance.choose,
  `R5TRReselectStart.Port.R5TRAdvance.same,`R5TRReselectStart.Port.R5TRAdvance.coordinate,
  `R5TRReselectStart.Port.R5TRAdvance.forward,`R5TRReselectStart.Port.R5TRAdvance.absentFirst,
  `R5TRReselectStart.Port.R5TRAdvance.Walk.next,`R5TRReselectStart.Port.R5TRAdvance.refl,
  `R5TRReselectStart.Port.R5TRAdvance.alongLow,`R5TRReselectStart.Port.R5TRAdvanceCover.bounds,
  `R5TRReselectStart.Port.R5TRBoundary.adjScan,`R5TRReselectStart.Port.R5TRBoundary.atLimit,
  `R5TRReselectStart.Port.R5TRBoundary.badLow,`R5TRReselectStart.Port.R5TRBoundary.past,
  `R5TRReselectStart.Port.R5TRBoundary.mono,`R5TRReselectStart.Port.R5TRPhysicalCover.ending,
  `R5TRCapSupport.blockIndex,`R5TRReselectStart.Port.R5TRBooks.earlierName,`R5TRPrice.Ancestor.trans,
  `R5TRPrice.Ancestor.priceLt]
end R5TRExtraHigher
