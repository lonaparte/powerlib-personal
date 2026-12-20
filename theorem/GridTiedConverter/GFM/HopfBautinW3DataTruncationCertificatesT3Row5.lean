import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT3Row4

/-! # The line `w = 3` of the zero-current Hopf boundary, part `TruncationCertificatesT3Row5`

Part `TruncationCertificatesT3Row5` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `cT3_50_val` — The certificate expression of `T3_50_val`.
* `T3_50_val` — `T3_50 s = TV3_50 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `T3_50_val`. -/
def cT3_50_val : PExpr := (.add (.add (.add (.atom [1073741824, 0, 1677721600, 0, 1132462080, 0,
    432537600, 0, 102973440, 0, 15897600, 0, 1608960, 0, 105600, 0, 4320, 0, 100, 0, 1] []) (.mul
    (.atom [-120] []) (.atom nTV3_50 eTV3_50))) (.mul (.atom [-245760, 0, -153600, 0, -31680, 0,
    -2400, 0, -60] []) (.atom nCA_30 eCA_30))) (.mul (.atom [-3840, 0, -1200, 0, -60] []) (.pow
    (.atom nCA_20 eCA_20) 2)))

@[tmio M, powerlib_domain] theorem T3_50_val {s : ℝ} (hs : 0 < s) :
    T3_50 s = TV3_50 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_50_val (by decide +kernel)
  simp only [cT3_50_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CA_30, Sa2_a2_l0_50, Sa3_l0_l0_50, Sl0_l0_l0_l0_l0_50, T3_50, TV3_50]
  linear_combination (1 / 120 : ℝ) * h



end BautinW3
end VSM
end powerlib.GFM.Line
