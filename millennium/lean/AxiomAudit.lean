import OneMillennium

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[idx.toNat]!
      if (`OneMillennium).isPrefixOf modName then
        match ci with
        | .thmInfo _ => names := names.push n
        | _ => pure ()
  for n in names.qsort (fun a b => a.toString < b.toString) do
    let axs ← Lean.collectAxioms n
    logInfo m!"{n}: {axs.toList}"
