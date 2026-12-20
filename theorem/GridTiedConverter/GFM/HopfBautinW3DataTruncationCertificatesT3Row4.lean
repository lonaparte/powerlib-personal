import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT3Row3

/-! # The line `w = 3` of the zero-current Hopf boundary, part `TruncationCertificatesT3Row4`

Part `TruncationCertificatesT3Row4` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `cT3_40_val` — The certificate expression of `T3_40_val`.
* `T3_40_val` — `T3_40 s = TV3_40 s`
* `cT3_41_val` — The certificate expression of `T3_41_val`.
* `T3_41_val` — `T3_41 s = TV3_41 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `T3_40_val`. -/
def cT3_40_val : PExpr := (.add (.mul (.atom [-2] []) (.atom nTV3_40 eTV3_40)) (.mul (.atom [-4096,
    0, -2560, 0, -528, 0, -40, 0, -1] []) (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem T3_40_val {s : ℝ} (hs : 0 < s) :
    T3_40 s = TV3_40 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_40_val (by decide +kernel)
  simp only [cT3_40_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, Sa2_l0_l0_40, T3_40, TV3_40]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_41_val`. -/
def cT3_41_val : PExpr := (.add (.add (.add (.add (.add (.atom [1073741824, 0, 1677721600, 0,
    1132462080, 0, 432537600, 0, 102973440, 0, 15897600, 0, 1608960, 0, 105600, 0, 4320, 0, 100, 0,
    1] []) (.mul (.atom [-24] []) (.atom nTV3_41 eTV3_41))) (.mul (.atom [-98304, 0, -61440, 0,
    -12672, 0, -960, 0, -24] []) (.atom nCA_30 eCA_30))) (.mul (.atom [-49152, 0, -30720, 0, -6336,
    0, -480, 0, -12] []) (.atom nCA_21 eCA_21))) (.mul (.atom [-768, 0, -240, 0, -12] []) (.pow
    (.atom nCA_20 eCA_20) 2))) (.mul (.mul (.atom [-1536, 0, -480, 0, -24] []) (.atom nCA_11
    eCA_11)) (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem T3_41_val {s : ℝ} (hs : 0 < s) :
    T3_41 s = TV3_41 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_41_val (by decide +kernel)
  simp only [cT3_41_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, CA_21, CA_30, Sa2_a2_l0_41, Sa3_l0_l0_41, Sl0_l0_l0_l0_l0_41, T3_41,
    TV3_41]
  linear_combination (1 / 24 : ℝ) * h

end BautinW3
end VSM
end powerlib.GFM.Line
