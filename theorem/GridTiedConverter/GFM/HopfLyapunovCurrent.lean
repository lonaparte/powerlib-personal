import theorem.GridTiedConverter.GFM.HopfLyapunovCurrentConclusions

/-! # The boundary between sub- and supercritical Hopf points of the VSM on a line, every angle

Public entry point of the first Lyapunov coefficient of the four-state VSM on a dynamic line at
every angle: it imports the complete proof chain and declares nothing of its own. The model
boundary, the literature, the complete results and the family conclusions are stated in the header
of `theorem.GridTiedConverter.GFM.HopfLyapunovCurrentModel`.

Source: the header of `theorem.GridTiedConverter.GFM.HopfLyapunovCurrentModel` (this module only
collects its proof split).

Results
* Everything of the proof chain `HopfLyapunovCurrentModel` → `…AlgebraBase` → `…AlgebraConstant` →
  `…AlgebraHigher` → `…AlgebraCoefficient` → `…Rotated` → `…Conclusions`; the main results are
  `Line.VSM.Model.firstLyapunov_crit` (`ℓ₁` in closed form) and
  `Line.VSM.Model.sign_firstLyapunov_crit` (its sign at every angle).

Scope.
* As stated in `theorem.GridTiedConverter.GFM.HopfLyapunovCurrentModel`; this module adds no
  declaration.
-/
