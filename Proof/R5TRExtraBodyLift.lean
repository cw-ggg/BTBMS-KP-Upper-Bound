import R5TRExtraBodyBase
import R5TRExtraStartBounds
set_option autoImplicit false
set_option maxHeartbeats 120000000
set_option maxRecDepth 12000
namespace R5TRExtraBody

/- 仅重检母列、旧名、闭子和共同的对齐证明。重发用筛后表，前缀用新表的
   实际选择。没有移植混合池及其补发分支。 -/
run_elab do
  R5TRExtraStart.liftDecls
    [`R5TRReselectStart.Port.R5TRMixed.oldRead, `R5TRReselectStart.Port.R5TRMixed.cleared,
     `R5TRReselectStart.Port.R5TRMixed.rows, `R5TRReselectStart.Port.R5TRMixed.restore,
     `R5TRReselectStart.Port.R5TRMixed.paidOfRoots, `R5TRMixed.priorStrict,
     `R5TRReselectStart.Port.R5TRJoined.actual, `R5TRJoined.actual]
    [(`R5TRReselectStart.Port.R5TROldColumn.selectedPrefix, `R5TRExtraStart.selectedPrefix)]
end R5TRExtraBody
