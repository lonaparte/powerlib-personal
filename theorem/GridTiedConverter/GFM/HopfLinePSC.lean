import theorem.GridTiedConverter.GFM.HopfLinePSCMembership

/-! # Hopf and fold points of power synchronization on a dynamic R–L line

Public entry point of the Hopf and fold points of the three-state power-synchronization law on a
dynamic line: it imports the complete proof chain and declares nothing of its own. The model
boundary, the literature, the complete results and the family conclusions are stated in the header
of `theorem.GridTiedConverter.GFM.HopfLinePSCCore`.

Source: the header of `theorem.GridTiedConverter.GFM.HopfLinePSCCore` (this module only collects its
proof split).

Results
* Everything of the proof chain `HopfLinePSCCore` → `HopfLinePSCBautin*` → `…UnitLine` → `…Fold` →
  `…Membership`; the main results are `Line.PSC.Model.sign_firstLyapunov_crit` (the sign of `ℓ₁` at
  every angle) and `Line.PSC.mem_den_locallyAsymptoticallyStable_iff`.

Scope.
* As stated in `theorem.GridTiedConverter.GFM.HopfLinePSCCore`; this module adds no declaration.
-/
