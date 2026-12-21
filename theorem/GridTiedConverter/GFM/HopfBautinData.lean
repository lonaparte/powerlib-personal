import theorem.GridTiedConverter.GFM.HopfBautinDataLyapunovCertificates

/-! # The Bautin path of the four-state VSM: exact centre-manifold and Lyapunov data

Public entry point of the exact Bautin data of the path `Line.VSM.bautinPath s`: it imports the
complete proof chain and declares nothing of its own. The model boundary, the literature, the
complete results and the family conclusions are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinDataDefinitions`.

Source: the header of `theorem.GridTiedConverter.GFM.HopfBautinDataDefinitions` (this module only
collects its proof split).

Results
* Everything of the proof chain `HopfBautinDataDefinitions` → `…ChartCertificates` →
  `…TruncationCertificates` → `…HomologicalCertificates` → `…LyapunovCertificates`; the main results
  are `L1V_eq` (the first Lyapunov coefficient of the path) and `L2V_pos` (`l₂(J) > 0` wherever
  `N(s) = 0` in `(2, 21/10)`).

Scope.
* As stated in `theorem.GridTiedConverter.GFM.HopfBautinDataDefinitions`; this module adds no
  declaration.
-/
