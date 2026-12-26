import R5TRExtraStartRead
set_option autoImplicit false
set_option maxHeartbeats 120000000
set_option maxRecDepth 12000
namespace R5TRExtraStart
run_elab do
  liftDecls [`R5TRReselectStart.Port.R5TRRestore.parts,`R5TRReselectStart.Port.R5TRAssembly.Start.fields,
    `R5TRReselectStart.Port.R5TRAssembly.Span.book,`R5TRReselectStart.Port.R5TRAssembly.Span.roster,
    `R5TRReselectStart.Port.R5TRHigher.eligible,`R5TRReselectStart.Port.R5TRHigher.Run.endSlot,
    `R5TRReselectStart.Port.R5TRFibres.Fields.lastTag,`R5TRReselectStart.Port.R5TRFibres.Fields.firstTag,
    `R5TRReselectStart.Port.R5TRClosedStrict.bound_iff,`R5TRHigher.Parts.layout]
    [(`R5TRFibres.issued,`R5TRFibres.issued),(`R5TRFibres.released,`R5TRFibres.released),
     (`R5TRFibres.releaseOrigin,`R5TRFibres.releaseOrigin),(`R5TRFibres.Release,`R5TRFibres.Release)]
end R5TRExtraStart
