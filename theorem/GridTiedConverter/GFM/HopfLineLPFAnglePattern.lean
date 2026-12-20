import theorem.GridTiedConverter.GFM.HopfLineLPFAnglePatternLoss

/-! # The rotated pattern of the VSM with a power filter on a dynamic line

Public entry point of the rotated pattern of the five-state VSM with a power filter: it imports the
complete proof chain and declares nothing of its own. The model boundary, the literature, the
complete results and the family conclusions are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLineLPFAnglePatternCore`.

Source: the header of `theorem.GridTiedConverter.GFM.HopfLineLPFAnglePatternCore` (this module only
collects its proof split).

Results
* Everything of the proof chain `HopfLineLPFAnglePatternCore` → `…Trilin` → `…Bilin` → `…Shift` →
  `…Pairing` → `…Loss`; the main results are `AnglePattern.pairing_eq`, `AnglePattern.det_eq`
  (`σ > 0`) and `AnglePattern.loss_pairing_eq`, `AnglePattern.loss_det_eq` (lossless).

Scope.
* Static algebra of patterns, as stated in
  `theorem.GridTiedConverter.GFM.HopfLineLPFAnglePatternCore`; this module adds no declaration.
-/
