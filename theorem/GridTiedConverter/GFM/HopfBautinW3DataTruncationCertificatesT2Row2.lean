import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT2Row1

/-! # The line `w = 3` of the zero-current Hopf boundary, part `TruncationCertificatesT2Row2`

Part `TruncationCertificatesT2Row2` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `cT2_20_val` — The certificate expression of `T2_20_val`.
* `T2_20_val` — `T2_20 s = TV2_20 s`
* `cT2_21_val` — The certificate expression of `T2_21_val`.
* `T2_21_val` — `T2_21 s = TV2_21 s`
* `cT2_22_val` — The certificate expression of `T2_22_val`.
* `T2_22_val` — `T2_22 s = TV2_22 s`
* `cT2_23_val` — The certificate expression of `T2_23_val`.
* `T2_23_val` — `T2_23 s = TV2_23 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `T2_20_val`. -/
def cT2_20_val : PExpr := (.add (.atom [-4096, 0, -2560, 0, -528, 0, -40, 0, -1] []) (.mul (.atom
    [-2] []) (.atom nTV2_20 eTV2_20)))

@[tmio M, powerlib_domain] theorem T2_20_val {s : ℝ} (hs : 0 < s) :
    T2_20 s = TV2_20 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_20_val (by decide +kernel)
  simp only [cT2_20_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_20, T2_20, TV2_20]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T2_21_val`. -/
def cT2_21_val : PExpr := (.add (.add (.mul (.atom [-1] []) (.atom nTV2_21 eTV2_21)) (.mul (.atom
    [-64, 0, -20, 0, -1] []) (.atom nCA_20 eCA_20))) (.mul (.atom [-64, 0, -20, 0, -1] []) (.atom
    nCA_11 eCA_11)))

@[tmio M, powerlib_domain] theorem T2_21_val {s : ℝ} (hs : 0 < s) :
    T2_21 s = TV2_21 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_21_val (by decide +kernel)
  simp only [cT2_21_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, Sa2_l0_21, T2_21, TV2_21]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T2_22_val`. -/
def cT2_22_val : PExpr := (.add (.add (.add (.add (.add (.atom [16777216, 0, 20971520, 0, 10878976,
    0, 3031040, 0, 491776, 0, 47360, 0, 2656, 0, 80, 0, 1] []) (.mul (.atom [-4] []) (.atom nTV2_22
    eTV2_22))) (.mul (.atom [-256, 0, -80, 0, -4] []) (.atom nCA_21 eCA_21))) (.mul (.atom [-256, 0,
    -80, 0, -4] []) (.atom nCA_12 eCA_12))) (.mul (.atom [-2] []) (.pow (.atom nCA_11 eCA_11) 2)))
    (.mul (.mul (.atom [-4] []) (.atom nCA_02 eCA_02)) (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem T2_22_val {s : ℝ} (hs : 0 < s) :
    T2_22 s = TV2_22 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_22_val (by decide +kernel)
  simp only [cT2_22_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, CA_12, CA_20, CA_21, Sa2_a2_22, Sa3_l0_22, Sl0_l0_l0_l0_22, T2_22,
    TV2_22]
  linear_combination (1 / 4 : ℝ) * h

/-- The certificate expression of `T2_23_val`. -/
def cT2_23_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-6] [])
    (.atom nTV2_23 eTV2_23)) (.mul (.atom [-384, 0, -120, 0, -6] []) (.atom nCA_22 eCA_22))) (.mul
    (.atom [262144, 0, 245760, 0, 89088, 0, 15680, 0, 1392, 0, 60, 0, 1] []) (.atom nCA_20 eCA_20)))
    (.mul (.atom [-384, 0, -120, 0, -6] []) (.atom nCA_13 eCA_13))) (.mul (.atom [786432, 0, 737280,
    0, 267264, 0, 47040, 0, 4176, 0, 180, 0, 3] []) (.atom nCA_11 eCA_11))) (.mul (.mul (.atom [-6]
    []) (.atom nCA_11 eCA_11)) (.atom nCA_12 eCA_12))) (.mul (.mul (.atom [-6] []) (.atom nCA_03
    eCA_03)) (.atom nCA_20 eCA_20))) (.mul (.atom [786432, 0, 737280, 0, 267264, 0, 47040, 0, 4176,
    0, 180, 0, 3] []) (.atom nCA_02 eCA_02))) (.mul (.mul (.atom [-6] []) (.atom nCA_02 eCA_02))
    (.atom nCA_21 eCA_21)))

@[tmio M, powerlib_domain] theorem T2_23_val {s : ℝ} (hs : 0 < s) :
    T2_23 s = TV2_23 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_23_val (by decide +kernel)
  simp only [cT2_23_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_11, CA_12, CA_13, CA_20, CA_21, CA_22, Sa2_a3_23, Sa2_l0_l0_l0_23,
    Sa4_l0_23, T2_23, TV2_23]
  linear_combination (1 / 6 : ℝ) * h

end BautinW3
end VSM
end powerlib.GFM.Line
