import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT3Row0

/-! # The line `w = 3` of the zero-current Hopf boundary, part `TruncationCertificatesT3Row1`

Part `TruncationCertificatesT3Row1` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `cT3_12_val` — The certificate expression of `T3_12_val`.
* `T3_12_val` — `T3_12 s = TV3_12 s`
* `cT3_13_val` — The certificate expression of `T3_13_val`.
* `T3_13_val` — `T3_13 s = TV3_13 s`
* `cT3_14_val` — The certificate expression of `T3_14_val`.
* `T3_14_val` — `T3_14 s = TV3_14 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `T3_12_val`. -/
def cT3_12_val : PExpr := (.add (.atom [-262144, 0, -245760, 0, -89088, 0, -15680, 0, -1392, 0, -60,
    0, -1] []) (.mul (.atom [-2] []) (.atom nTV3_12 eTV3_12)))

@[tmio M, powerlib_domain] theorem T3_12_val {s : ℝ} (hs : 0 < s) :
    T3_12 s = TV3_12 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_12_val (by decide +kernel)
  simp only [cT3_12_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_l0_12, T3_12, TV3_12]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_13_val`. -/
def cT3_13_val : PExpr := (.add (.add (.mul (.atom [-2] []) (.atom nTV3_13 eTV3_13)) (.mul (.atom
    [-4096, 0, -2560, 0, -528, 0, -40, 0, -1] []) (.atom nCA_11 eCA_11))) (.mul (.atom [-8192, 0,
    -5120, 0, -1056, 0, -80, 0, -2] []) (.atom nCA_02 eCA_02)))

@[tmio M, powerlib_domain] theorem T3_13_val {s : ℝ} (hs : 0 < s) :
    T3_13 s = TV3_13 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_13_val (by decide +kernel)
  simp only [cT3_13_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, Sa2_l0_l0_13, T3_13, TV3_13]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_14_val`. -/
def cT3_14_val : PExpr := (.add (.add (.add (.add (.add (.atom [1073741824, 0, 1677721600, 0,
    1132462080, 0, 432537600, 0, 102973440, 0, 15897600, 0, 1608960, 0, 105600, 0, 4320, 0, 100, 0,
    1] []) (.mul (.atom [-24] []) (.atom nTV3_14 eTV3_14))) (.mul (.atom [-49152, 0, -30720, 0,
    -6336, 0, -480, 0, -12] []) (.atom nCA_12 eCA_12))) (.mul (.atom [-98304, 0, -61440, 0, -12672,
    0, -960, 0, -24] []) (.atom nCA_03 eCA_03))) (.mul (.mul (.atom [-1536, 0, -480, 0, -24] [])
    (.atom nCA_02 eCA_02)) (.atom nCA_11 eCA_11))) (.mul (.atom [-768, 0, -240, 0, -12] []) (.pow
    (.atom nCA_02 eCA_02) 2)))

@[tmio M, powerlib_domain] theorem T3_14_val {s : ℝ} (hs : 0 < s) :
    T3_14 s = TV3_14 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_14_val (by decide +kernel)
  simp only [cT3_14_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_11, CA_12, Sa2_a2_l0_14, Sa3_l0_l0_14, Sl0_l0_l0_l0_l0_14, T3_14,
    TV3_14]
  linear_combination (1 / 24 : ℝ) * h

end BautinW3
end VSM
end powerlib.GFM.Line
