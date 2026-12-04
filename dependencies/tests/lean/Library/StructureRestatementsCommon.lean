import dependencies.tests.lean.Library.Structure

namespace LibraryStructure

open Lean Meta Elab Command

def auditRestatements (chunkIndex chunkCount : Nat) : CommandElabM Unit :=
  liftTermElabM do
    unless chunkIndex < chunkCount do
      throwError "Invalid restatement audit chunk {chunkIndex}/{chunkCount}"
    let env ← getEnv
    -- Control: an instance proved again without the general statement is a restatement.
    unless ← instanceOf ``fixtureRestatedGeneral ``fixtureRestatedInstance do
      throwError "The restatement detector missed an instance of a theorem"
    let clos := importClosure env
    let mut decls : Array (Name × Name) := #[]
    for (i, m) in libraryModules env do
      for c in env.header.moduleData[i]!.constNames do
        let some (.thmInfo _) := env.find? c | continue
        unless (declRangeExt.find? env c).isSome do continue
        decls := decls.push (c, m)
    let modOf : NameMap Name := decls.foldl (fun acc (c, m) => acc.insert c m) {}
    let mut tree : DiscrTree Name := {}
    for (c, _) in decls do
      let info ← getConstInfo c
      let keys ← withNewMCtxDepth do
        let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
        let (_, _, concl) ← forallMetaTelescopeReducing
          (info.type.instantiateLevelParams info.levelParams lvls)
        DiscrTree.mkPath concl
      if keys.size ≤ 1 then continue
      tree := tree.insertKeyValue keys c
    let uses (x y : Name) : Bool := match env.find? x with
      | some (.thmInfo v) => v.value.getUsedConstants.contains y
      | _ => false
    let bounded (k : MetaM Bool) : MetaM Bool :=
      tryCatchRuntimeEx (withNewMCtxDepth (withTheReader Core.Context
        (fun ctx => { ctx with maxHeartbeats := 20000000 }) (withCurrHeartbeats k)))
        fun _ => pure false
    let mut violations : Array String := #[]
    let mut exempted : Array (String × String) := #[]
    let mut seen : Std.HashSet (Name × Name) := {}
    let mut selected : Nat := 0
    let mut index : Nat := 0
    for (b, mb) in decls do
      let belongs := index % chunkCount == chunkIndex
      index := index + 1
      unless belongs do continue
      selected := selected + 1
      let info ← getConstInfo b
      let cands ← withNewMCtxDepth <| forallTelescopeReducing info.type fun _ concl =>
        tree.getMatch concl
      for a in cands do
        if a == b then continue
        let some ma := modOf.find? a | continue
        -- B already uses A, or A is out of B's reach: private elsewhere, or above B.
        if uses b a || uses a b then continue
        if isPrivateName a && ma != mb then continue
        if ma != mb && ((clos.find? ma).getD {}).contains mb then continue
        unless ← bounded (instanceOf a b) do continue
        -- Derived through intermediate theorems, either way.
        if usesTransitively env b a || usesTransitively env a b then continue
        -- B uses a theorem at least as general as A.
        let mut general := false
        if let some (.thmInfo v) := env.find? b then
          for c in v.value.getUsedConstants do
            unless modOf.contains c do continue
            if c == a then continue
            if ← bounded (instanceOf c a) then
              general := true
              break
        if general then continue
        let key := if Name.quickLt a b then (a, b) else (b, a)
        if seen.contains key then continue
        seen := seen.insert key
        if restatementExemptions.any (fun (x, y, _) =>
            x == b.toString && y == a.toString) then
          exempted := exempted.push (b.toString, a.toString)
          continue
        violations := violations.push s!"{b} ({mb}) restates {a} ({ma}) without using it"
    for (x, y, _) in restatementExemptions do
      match decls.findIdx? (fun (name, _) => name.toString == x) with
      | none =>
        if chunkIndex == 0 then violations := violations.push s!"stale exemption: {x} restating {y}"
      | some exemptionIndex =>
        if exemptionIndex % chunkCount == chunkIndex && !exempted.contains (x, y) then
          violations := violations.push s!"stale exemption: {x} restating {y}"
    unless violations.isEmpty do
      throwError "Theorems restating another theorem they could use ({violations.size}):\n\
        {"\n".intercalate violations.toList}"
    logInfo m!"POWERLIB_LIBRARY_RESTATEMENTS_CHUNK_OK: {chunkIndex}/{chunkCount}; \
      {selected} of {decls.size} theorems; none restates (an instance of) another theorem it \
      could use without using it; {exempted.size} documented exemptions"

end LibraryStructure
