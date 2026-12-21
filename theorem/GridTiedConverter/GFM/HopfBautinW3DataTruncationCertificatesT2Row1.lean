import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT2Row0

/-! # The line `w = 3` of the zero-current Hopf boundary, part `TruncationCertificatesT2Row1`

Part `TruncationCertificatesT2Row1` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `cT2_11_val` — The certificate expression of `T2_11_val`.
* `T2_11_val` — `T2_11 s = TV2_11 s`
* `cT2_12_val` — The certificate expression of `T2_12_val`.
* `T2_12_val` — `T2_12 s = TV2_12 s`
* `cT2_13_val` — The certificate expression of `T2_13_val`.
* `T2_13_val` — `T2_13 s = TV2_13 s`
* `cT2_14_val` — The certificate expression of `T2_14_val`.
* `T2_14_val` — `T2_14 s = TV2_14 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `T2_11_val`. -/
def cT2_11_val : PExpr := (.add (.atom [-4096, 0, -2560, 0, -528, 0, -40, 0, -1] []) (.mul (.atom
    [-1] []) (.atom nTV2_11 eTV2_11)))

@[tmio M, powerlib_domain] theorem T2_11_val {s : ℝ} (hs : 0 < s) :
    T2_11 s = TV2_11 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_11_val (by decide +kernel)
  simp only [cT2_11_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_11, T2_11, TV2_11]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T2_12_val`. -/
def cT2_12_val : PExpr := (.add (.add (.mul (.atom [-1] []) (.atom nTV2_12 eTV2_12)) (.mul (.atom
    [-64, 0, -20, 0, -1] []) (.atom nCA_11 eCA_11))) (.mul (.atom [-64, 0, -20, 0, -1] []) (.atom
    nCA_02 eCA_02)))

@[tmio M, powerlib_domain] theorem T2_12_val {s : ℝ} (hs : 0 < s) :
    T2_12 s = TV2_12 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_12_val (by decide +kernel)
  simp only [cT2_12_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, Sa2_l0_12, T2_12, TV2_12]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T2_13_val`. -/
def cT2_13_val : PExpr := (.add (.add (.add (.add (.atom [16777216, 0, 20971520, 0, 10878976, 0,
    3031040, 0, 491776, 0, 47360, 0, 2656, 0, 80, 0, 1] []) (.mul (.atom [-6] []) (.atom nTV2_13
    eTV2_13))) (.mul (.atom [-384, 0, -120, 0, -6] []) (.atom nCA_12 eCA_12))) (.mul (.atom [-384,
    0, -120, 0, -6] []) (.atom nCA_03 eCA_03))) (.mul (.mul (.atom [-6] []) (.atom nCA_02 eCA_02))
    (.atom nCA_11 eCA_11)))

@[tmio M, powerlib_domain] theorem T2_13_val {s : ℝ} (hs : 0 < s) :
    T2_13 s = TV2_13 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_13_val (by decide +kernel)
  simp only [cT2_13_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_11, CA_12, Sa2_a2_13, Sa3_l0_13, Sl0_l0_l0_l0_13, T2_13, TV2_13]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T2_14_val`. -/
def cT2_14_val : PExpr := (.add (.add (.add (.add (.add (.add (.mul (.atom [-6] []) (.atom nTV2_14
    eTV2_14)) (.mul (.atom [-384, 0, -120, 0, -6] []) (.atom nCA_13 eCA_13))) (.mul (.atom [262144,
    0, 245760, 0, 89088, 0, 15680, 0, 1392, 0, 60, 0, 1] []) (.atom nCA_11 eCA_11))) (.mul (.atom
    [-384, 0, -120, 0, -6] []) (.atom nCA_04 eCA_04))) (.mul (.mul (.atom [-6] []) (.atom nCA_03
    eCA_03)) (.atom nCA_11 eCA_11))) (.mul (.atom [786432, 0, 737280, 0, 267264, 0, 47040, 0, 4176,
    0, 180, 0, 3] []) (.atom nCA_02 eCA_02))) (.mul (.mul (.atom [-6] []) (.atom nCA_02 eCA_02))
    (.atom nCA_12 eCA_12)))

@[tmio M, powerlib_domain] theorem T2_14_val {s : ℝ} (hs : 0 < s) :
    T2_14 s = TV2_14 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_14_val (by decide +kernel)
  simp only [cT2_14_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_04, CA_11, CA_12, CA_13, Sa2_a3_14, Sa2_l0_l0_l0_14, Sa4_l0_14, T2_14,
    TV2_14]
  linear_combination (1 / 6 : ℝ) * h

end BautinW3
end VSM
end powerlib.GFM.Line
