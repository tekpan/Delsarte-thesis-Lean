import Delsarte
import Lean.Util.CollectAxioms

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if (`Delsarte).isPrefixOf name then
      match info with
      | .axiomInfo _ => throwError "Project-defined axiom: {name}"
      | .thmInfo _ =>
        let axioms ← collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Forbidden dependency {ax} in {name}"
        checked := checked + 1
      | _ => pure ()
  unless checked > 0 do
    throwError "No mathematical theorems were audited"
  IO.println s!"Audited {checked} Delsarte theorems; only propext, Classical.choice, and Quot.sound are permitted."

open Lean in
#eval show CoreM Unit from do
  let raw ← IO.FS.readFile "coverage.json"
  let .ok json := Json.parse raw
    | throwError "Cannot parse coverage.json"
  let .ok entries := json.getArr?
    | throwError "Coverage must be a JSON array"
  let env ← getEnv
  for entry in entries do
    let .ok names := entry.getObjValAs? (Array String) "declarations"
      | throwError "Missing declaration references in coverage entry"
    for name in names do
      unless env.contains name.toName do
        throwError "Coverage references a missing declaration: {name}"
  IO.println "Every coverage declaration reference resolves in the checked environment."
