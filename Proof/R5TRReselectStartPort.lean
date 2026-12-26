import Lean
import R5TRReselectStartBase
import R5TRFinalAssemblyMixed
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 12000

/- 按依赖次序，在独立命名空间重新检查原证明项。只有依赖实际写表的声明
需要变更。读表只取正向，续写只能取已有父号分支。同源重发与首池坏性
各自使用另证的定理。新声明逐一经 addDecl 送入内核。 -/
open Lean in
run_elab do
  let env ← getEnv
  let dest := `R5TRReselectStart.Port
  let mut todo := [ `R5TRFinalAssembly.construction, `R5TRFinalAssembly.Ordinary,
    `R5TRFinalAssembly.TerminalAt, `R5TRFinalAssembly.step, `R5TRFinalAssembly.reached,
    `R5TRPage.chosen, `R5TRAssembly.Program.history, `R5TRAssembly.Page.nakedRow,
    `R5TRAssembly.Start.family, `R5TRAssembly.Program.State.projects,
    `R5TRAssembly.Span.sub, `R5TRJoined.chosen, `R5TRPage.badAt,
    `R5TRAssembly.Start.written, `R5TRAssembly.Span.token, `R5TRAssembly.Span.family,
    `R5TRAssembly.Program.State.zero, `R5TRFinalAssembly.ofSeededMixed,
    `R5TRFinalAssembly.terminalRoots, `R5TRSiblingBound.oldGood,
    `R5TRSiblingBound.obstruction, `R5TRSiblingBound.separates_iff ].map fun n => (n,false)
  let mut names : Std.HashMap Name Name := {}
  names := names.insert `R5TRNeighbors.reissue `R5TRReselectStart.reissue
  names := names.insert `R5TRClosedKeys.badFirst `R5TRReselectStart.Port.badFirst
  let mut seen : NameSet := {}
  let mut order : Array Name := #[]
  for _ in [:1000000] do
    let (n,done)::t := todo | break
    todo := t
    if done then
      order := order.push n
      continue
    if seen.contains n || names.contains n then continue
    seen := seen.insert n
    if n == `R5TRRegistration.chartAt || n == `R5TRRegistration.addChild ||
        n == `R5TRRegistration.Update then continue
    let some ci := env.find? n | throwError "missing original {n}"
    let some idx := env.getModuleIdxFor? n | continue
    if !env.header.moduleNames[idx.toNat]!.toString.startsWith "R5TR" then continue
    if env.contains (dest ++ n) then
      names := names.insert n (dest ++ n)
      continue
    todo := (n,true)::todo
    let mut deps := ci.getUsedConstantsAsSet
    if let .inductInfo i := ci then
      for c in i.ctors do
        for d in (env.find? c).get!.getUsedConstantsAsSet do deps := deps.insert d
    for dep in deps do todo := (dep,false)::todo
  unless todo.isEmpty do throwError "dependency traversal incomplete"
  let adapt (e : Expr) : Expr := e.replace fun x => Id.run do
    if x.isAppOfArity `Iff.mp 3 then
      let p := x.appArg!
      if p.isAppOf `R5TRRegistration.chartAt then
        return some (mkAppN (mkConst `R5TRReselectStart.read) p.getAppArgs)
    if x.isAppOfArity `R5TRRegistration.addChild 23 then
      let a := x.getAppArgs
      if a.back!.isAppOf `Or.inr then
        return some (mkApp (mkAppN (mkConst `R5TRReselectStart.extend) a.pop) a.back!.appArg!)
    if x.isAppOfArity `R5TRClock.Chart 5 then
      let a := x.getAppArgs
      let u := a[3]!
      if u.isAppOf `R5TRRegistration.Update then
        return some (mkApp2 (mkAppN (mkConst `R5TRReselectStart.Gate) u.getAppArgs) a[2]! a[4]!)
    return none
  for n in order do
    let ci := (env.find? n).get!
    let mut deps := ci.getUsedConstantsAsSet
    if let .inductInfo i := ci then
      for c in i.ctors do
        for d in (env.find? c).get!.getUsedConstantsAsSet do deps := deps.insert d
    let mut use := false
    for dep in deps do
      if names.contains dep || [`R5TRRegistration.Update,`R5TRRegistration.chartAt,
          `R5TRRegistration.addChild].contains dep then use := true
    if !use then continue
    let target := dest ++ n
    names := names.insert n target
    let tr (e : Expr) := (adapt e).replace fun x => match x with
      | .const k ls => (names[k]?).map fun j => mkConst j ls
      | .proj k i v => (names[k]?).map fun j => Expr.proj j i ((adapt v).replace fun z =>
          match z with
          | .const y ls => (names[y]?).map fun q => mkConst q ls
          | _ => none)
      | _ => none
    let rename (l : List Name) := l.map fun j => names[j]?.getD j
    try
      match ci with
      | .thmInfo i =>
        addDecl (.thmDecl {i with name := target, type := tr i.type, value := tr i.value, all := rename i.all})
      | .defnInfo i =>
        addDecl (.defnDecl {i with name := target, type := tr i.type, value := tr i.value, all := rename i.all})
      | .inductInfo i =>
        unless i.all == [n] do throwError "mutual inductives {i.all}"
        let ctors := i.ctors.map fun c =>
          { name := dest ++ c, type := tr (env.find? c).get!.type : Constructor }
        addDecl (.inductDecl i.levelParams i.numParams [⟨target,tr i.type,ctors⟩] false)
        for c in i.ctors do names := names.insert c (dest ++ c)
        names := names.insert (n ++ `rec) (target ++ `rec)
      | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "unsupported declaration {n}"
    catch e => throwError "{n} at {names.size}: {e.toMessageData}"
  IO.println s!"Checked {names.size} substitutions"
