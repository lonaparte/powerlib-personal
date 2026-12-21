import theorem.GridTiedConverter.GFM.Line.VSMLPFFastLine

/-! # The VSM with a power filter on a dynamic line: quintic family, filter, fast-line limit

Public entry point of the five-state VSM with a power filter on a dynamic line: it imports the
complete proof chain and declares nothing of its own. The model boundary, the literature, the
complete results and the family conclusions are stated in the header of
`theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.

Source: the header of `theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial` (this module only
collects its proof split). Agda scaffold of the reading of the line models through the reduced
models: `theorem/GridTiedConverter/GFM/Line/LineReduction.agda`.

Results
* Everything of the proof chain `VSMLPFPolynomial` → `VSMLPFModel` → `VSMLPFFamily` →
  `VSMLPFBoundary` → `VSMLPFWitness` → `VSMLPFCore` → `VSMLPFFilter` → `VSMLPFFastLine*`; the main
  results are the family `Line.VSMLPF.family` with `VSMLPF.chain_le_semantics`,
  `VSMLPF.mem_den_locallyExponentiallyStable_iff` and
  `VSMLPF.lossy_stable_full_unstable_of_violation`.

Scope.
* As stated in `theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`; this module adds no
  declaration.
-/
