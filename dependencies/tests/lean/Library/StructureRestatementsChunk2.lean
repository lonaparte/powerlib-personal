import dependencies.tests.lean.Library.StructureRestatementsCommon

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd LibraryStructure.auditRestatements 2 4
