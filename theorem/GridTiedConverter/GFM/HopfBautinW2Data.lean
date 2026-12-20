import theorem.GridTiedConverter.GFM.HopfBautinW2DataRootCertificates

/-! # The line `w = 2` of the zero-current Hopf boundary: exact centre-manifold and Lyapunov data

Public entry point of the exact Bautin data of the line `Line.VSM.bautinSurf s 2`: it imports the
complete proof chain and declares nothing of its own. The model boundary, the literature, the
complete results and the family conclusions are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Source: the header of `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold` (this module only
collects its proof split).

Results
* Everything of the proof chain that starts at `HopfBautinW2DataManifold` and ends at
  `HopfBautinW2DataRootCertificates`; the main results are `L1V_eq` (`l₁(J)` is a multiple of the
  path polynomial) and the signs `L2V_upper`, `L2V_lower` of `l₂(J)` on the isolating intervals of
  its roots.

Scope.
* As stated in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`; this module adds no
  declaration.
-/
