import dependencies.tests.lean.Architecture.MetadataRegistryCommon

open Lean Elab Command in
run_cmd PowerLibRegistryExport.exportChunk 2 4
