import R5TRExtraStartBase
set_option autoImplicit false
set_option maxHeartbeats 120000000
set_option maxRecDepth 12000
namespace R5TRExtraStart
run_elab liftDecls [`R5TRReselectStart.Port.R5TRPage.chosen,`R5TRReselectStart.Port.R5TRPage.badAt,
  `R5TRReselectStart.Port.R5TRAssembly.Program.history,`R5TRReselectStart.Port.R5TRAssembly.Span.token,
  `R5TRReselectStart.Port.R5TRAssembly.Span.family,`R5TRReselectStart.ordinary,
  `R5TRReselectStart.terminalRoots,`R5TRReselectStart.Port.R5TRAssembly.Slice.lower,
  `R5TRReselectStart.Port.R5TRAssembly.Program.slice]
end R5TRExtraStart
