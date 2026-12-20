import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT1Row1BData

/-! # The line `w = 3` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row1BCheck`

Part `TruncationCertificatesT1Row1BCheck` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `cT1_14_val_zero` — `PExpr.val bases cT1_14_val s = 0`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_foundation] theorem cT1_14_val_zero {s : ℝ} (hs : 0 < s) :
    PExpr.val bases cT1_14_val s = 0 :=
  PExpr.val_eq_zero (bases_ne_zero hs) cT1_14_val (by decide +kernel)

end BautinW3
end VSM
end powerlib.GFM.Line
