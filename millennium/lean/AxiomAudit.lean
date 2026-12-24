import OneMillennium

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    if (`OneMillennium).isPrefixOf modName then
      let mdata := env.header.moduleData[idx]!
      for i in [:mdata.constNames.size] do
        let n := mdata.constNames[i]!
        match mdata.constants[i]! with
        | .thmInfo _ => names := names.push n
        | _ => pure ()
  for n in names.qsort (fun a b => a.toString < b.toString) do
    let axs ← Lean.collectAxioms n
    logInfo m!"{n}: {axs.toList}"
