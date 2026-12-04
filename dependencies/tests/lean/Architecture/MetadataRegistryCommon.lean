import powerlib

set_option pp.all true
set_option pp.maxSteps 1000000

namespace PowerLibRegistryExport

open Lean Elab Command

def exportChunk (chunkIndex chunkCount : Nat) : CommandElabM Unit := do
  unless chunkIndex < chunkCount do
    throwError "Invalid theorem registry chunk {chunkIndex}/{chunkCount}"
  let env ← getEnv
  let names := powerlib.Registry.theoremNames env
  if names.isEmpty then throwError "The public theorem registry is empty"
  IO.println s!"POWERLIB_REGISTRY_CHUNK_BEGIN {chunkIndex} {chunkCount}"
  IO.print ("{\"schema\":\"powerlib.theorem-registry-chunk/v1\",\"index\":" ++
    toString chunkIndex ++ ",\"count\":" ++ toString chunkCount ++ ",\"theorems\":[")
  let mut first := true
  let mut selected := 0
  let mut index := 0
  for name in names do
    if index % chunkCount == chunkIndex then
      let some entry := powerlib.Search.describe env name |
        throwError "Registered declaration is not a theorem: {name}"
      let some kind := entry.kind |
        throwError "Registered theorem lost its classification: {name}"
      unless entry.axioms.all powerlib.Search.allowedAxiom do
        throwError "Registered theorem has an unapproved axiom: {name}"
      let type ← liftTermElabM <| PrettyPrinter.ppExpr entry.type
      let json := Json.mkObj [
        ("name", Json.str entry.name.toString),
        ("kind", Json.str kind.label),
        ("module", Json.str entry.moduleName.toString),
        ("universes", toJson (entry.levelParams.map toString)),
        ("type", Json.str type.pretty),
        ("axioms", toJson (entry.axioms.map toString))]
      unless first do IO.print ","
      first := false
      selected := selected + 1
      IO.print json.compress
    index := index + 1
  if selected == 0 then throwError "The theorem registry chunk is empty"
  IO.println "]}"
  IO.println s!"POWERLIB_REGISTRY_CHUNK_END {chunkIndex} {chunkCount}"

end PowerLibRegistryExport
