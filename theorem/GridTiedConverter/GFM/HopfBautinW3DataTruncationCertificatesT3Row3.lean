import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT3Row2

/-! # The line `w = 3` of the zero-current Hopf boundary, part `TruncationCertificatesT3Row3`

Part `TruncationCertificatesT3Row3` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `cT3_30_val` — The certificate expression of `T3_30_val`.
* `T3_30_val` — `T3_30 s = TV3_30 s`
* `cT3_31_val` — The certificate expression of `T3_31_val`.
* `T3_31_val` — `T3_31 s = TV3_31 s`
* `cT3_32_val` — The certificate expression of `T3_32_val`.
* `T3_32_val` — `T3_32 s = TV3_32 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `T3_30_val`. -/
def cT3_30_val : PExpr := (.add (.atom [-262144, 0, -245760, 0, -89088, 0, -15680, 0, -1392, 0, -60,
    0, -1] []) (.mul (.atom [-6] []) (.atom nTV3_30 eTV3_30)))

@[tmio M, powerlib_domain] theorem T3_30_val {s : ℝ} (hs : 0 < s) :
    T3_30 s = TV3_30 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_30_val (by decide +kernel)
  simp only [cT3_30_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_l0_30, T3_30, TV3_30]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T3_31_val`. -/
def cT3_31_val : PExpr := (.add (.add (.mul (.atom [-2] []) (.atom nTV3_31 eTV3_31)) (.mul (.atom
    [-8192, 0, -5120, 0, -1056, 0, -80, 0, -2] []) (.atom nCA_20 eCA_20))) (.mul (.atom [-4096, 0,
    -2560, 0, -528, 0, -40, 0, -1] []) (.atom nCA_11 eCA_11)))

@[tmio M, powerlib_domain] theorem T3_31_val {s : ℝ} (hs : 0 < s) :
    T3_31 s = TV3_31 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_31_val (by decide +kernel)
  simp only [cT3_31_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, Sa2_l0_l0_31, T3_31, TV3_31]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_32_val`. -/
def cT3_32_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.atom [1073741824, 0,
    1677721600, 0, 1132462080, 0, 432537600, 0, 102973440, 0, 15897600, 0, 1608960, 0, 105600, 0,
    4320, 0, 100, 0, 1] []) (.mul (.atom [-12] []) (.atom nTV3_32 eTV3_32))) (.mul (.atom [-24576,
    0, -15360, 0, -3168, 0, -240, 0, -6] []) (.atom nCA_30 eCA_30))) (.mul (.atom [-49152, 0,
    -30720, 0, -6336, 0, -480, 0, -12] []) (.atom nCA_21 eCA_21))) (.mul (.atom [-24576, 0, -15360,
    0, -3168, 0, -240, 0, -6] []) (.atom nCA_12 eCA_12))) (.mul (.mul (.atom [-768, 0, -240, 0, -12]
    []) (.atom nCA_11 eCA_11)) (.atom nCA_20 eCA_20))) (.mul (.atom [-384, 0, -120, 0, -6] []) (.pow
    (.atom nCA_11 eCA_11) 2))) (.mul (.mul (.atom [-768, 0, -240, 0, -12] []) (.atom nCA_02 eCA_02))
    (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem T3_32_val {s : ℝ} (hs : 0 < s) :
    T3_32 s = TV3_32 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_32_val (by decide +kernel)
  simp only [cT3_32_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, CA_12, CA_20, CA_21, CA_30, Sa2_a2_l0_32, Sa3_l0_l0_32,
    Sl0_l0_l0_l0_l0_32, T3_32, TV3_32]
  linear_combination (1 / 12 : ℝ) * h

end BautinW3
end VSM
end powerlib.GFM.Line
