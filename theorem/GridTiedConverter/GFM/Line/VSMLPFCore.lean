import theorem.GridTiedConverter.GFM.Line.VSMLPFWitness

/-! # The VSM with a power filter on a dynamic line: the quintic family and its witnesses

Import layer of the proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`: it collects the
chain `VSMLPFPolynomial` → `VSMLPFModel` → `VSMLPFFamily` → `VSMLPFBoundary` → `VSMLPFWitness` (the
quintic family, its exact boundary and the boundary witnesses), on which the filter and fast-line
parts are built. It declares nothing.

Source: proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.

Results
* None of its own: re-exports `theorem.GridTiedConverter.GFM.Line.VSMLPFWitness` and through it
  `Line.VSMLPF.family`, `VSMLPF.mem_den_locallyExponentiallyStable_iff`, `VSMLPF.lowDamping`,
  `VSMLPF.highDamping`.

Scope.
* One import layer of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.
-/
