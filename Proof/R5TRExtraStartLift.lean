import Lean
import R5TRReselectStart
import R5TRExtraOrder
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 12000
open Lean
namespace R5TRExtraStart

/-- 依赖重选表的声明保留 Port 子空间，原版公共部分另置 Core。 -/
def liftDecls (roots : List Name) (bridges : List (Name × Name) := []) : CoreM Unit := do
  let env ← getEnv
  let dst (n : Name) := if (`R5TRReselectStart).isPrefixOf n then
    n.replacePrefix `R5TRReselectStart `R5TRExtraStart else `R5TRExtraStart.Core ++ n
  let mut todo := roots.map fun n => (n,false)
  let mut names : Std.HashMap Name Name := {}
  names := names.insert `R5TRRegistration.Sent `R5TRExtraLog.Dispatch
  for n in [`Log,`Log.record,`Log.live,`Log.prefix,`Log.extend,`Log.push,`beginLog,`Issued,
    `Registered,`table,`table_iff,`unpack,`Grow,`Update,`logLow,`growLow,`growCorrect,`build,
    `chartAt,`chartRegistered,`addChild] do
    names := names.insert (`R5TRRegistration ++ n) (`R5TRExtraLog ++ n)
  for (s,t) in bridges do names := names.insert s t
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
    let some ci := env.find? n | throwError "missing original {n}"
    let some idx := env.getModuleIdxFor? n | continue
    if !env.header.moduleNames[idx.toNat]!.toString.startsWith "R5TR" then continue
    if env.contains (dst n) then
      names := names.insert n (dst n)
      continue
    todo := (n,true)::todo
    let mut deps := ci.getUsedConstantsAsSet
    if let .inductInfo i := ci then
      for c in i.ctors do
        for d in (env.find? c).get!.getUsedConstantsAsSet do deps := deps.insert d
    for dep in deps do todo := (dep,false)::todo
  unless todo.isEmpty do throwError "dependency traversal incomplete"
  for n in order do
    let ci := (env.find? n).get!
    let mut deps := ci.getUsedConstantsAsSet
    if let .inductInfo i := ci then
      for c in i.ctors do
        for d in (env.find? c).get!.getUsedConstantsAsSet do deps := deps.insert d
    unless deps.toList.any names.contains do continue
    let target := dst n
    names := names.insert n target
    let tr (e : Expr) := e.replace fun x => match x with
      | .const k ls => (names[k]?).map fun j => mkConst j ls
      | .proj k i v => (names[k]?).map fun j => Expr.proj j i (v.replace fun z =>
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
          { name := dst c, type := tr (env.find? c).get!.type : Constructor }
        addDecl (.inductDecl i.levelParams i.numParams [⟨target,tr i.type,ctors⟩] false)
        for c in i.ctors do names := names.insert c (dst c)
        names := names.insert (n ++ `rec) (target ++ `rec)
      | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "unsupported declaration {n}"
    catch e => throwError "{n} at {names.size}: {e.toMessageData}"
  for (s,t) in names.toList do IO.println s!"MAP {s} {t}"
end R5TRExtraStart
#print axioms R5TRExtraStart.liftDecls
