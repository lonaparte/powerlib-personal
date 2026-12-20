import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT2Row2

/-! # The line `w = 3` of the zero-current Hopf boundary, part `TruncationCertificatesT2Row3`

Part `TruncationCertificatesT2Row3` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `cT2_30_val` — The certificate expression of `T2_30_val`.
* `T2_30_val` — `T2_30 s = TV2_30 s`
* `cT2_31_val` — The certificate expression of `T2_31_val`.
* `T2_31_val` — `T2_31 s = TV2_31 s`
* `cT2_32_val` — The certificate expression of `T2_32_val`.
* `T2_32_val` — `T2_32 s = TV2_32 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `T2_30_val`. -/
def cT2_30_val : PExpr := (.add (.mul (.atom [-1] []) (.atom nTV2_30 eTV2_30)) (.mul (.atom [-64, 0,
    -20, 0, -1] []) (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem T2_30_val {s : ℝ} (hs : 0 < s) :
    T2_30 s = TV2_30 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_30_val (by decide +kernel)
  simp only [cT2_30_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, Sa2_l0_30, T2_30, TV2_30]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T2_31_val`. -/
def cT2_31_val : PExpr := (.add (.add (.add (.add (.atom [16777216, 0, 20971520, 0, 10878976, 0,
    3031040, 0, 491776, 0, 47360, 0, 2656, 0, 80, 0, 1] []) (.mul (.atom [-6] []) (.atom nTV2_31
    eTV2_31))) (.mul (.atom [-384, 0, -120, 0, -6] []) (.atom nCA_30 eCA_30))) (.mul (.atom [-384,
    0, -120, 0, -6] []) (.atom nCA_21 eCA_21))) (.mul (.mul (.atom [-6] []) (.atom nCA_11 eCA_11))
    (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem T2_31_val {s : ℝ} (hs : 0 < s) :
    T2_31 s = TV2_31 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_31_val (by decide +kernel)
  simp only [cT2_31_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, CA_21, CA_30, Sa2_a2_31, Sa3_l0_31, Sl0_l0_l0_l0_31, T2_31, TV2_31]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T2_32_val`. -/
def cT2_32_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-6] [])
    (.atom nTV2_32 eTV2_32)) (.mul (.atom [-384, 0, -120, 0, -6] []) (.atom nCA_31 eCA_31))) (.mul
    (.atom [-384, 0, -120, 0, -6] []) (.atom nCA_22 eCA_22))) (.mul (.atom [786432, 0, 737280, 0,
    267264, 0, 47040, 0, 4176, 0, 180, 0, 3] []) (.atom nCA_20 eCA_20))) (.mul (.mul (.atom [-6] [])
    (.atom nCA_12 eCA_12)) (.atom nCA_20 eCA_20))) (.mul (.atom [786432, 0, 737280, 0, 267264, 0,
    47040, 0, 4176, 0, 180, 0, 3] []) (.atom nCA_11 eCA_11))) (.mul (.mul (.atom [-6] []) (.atom
    nCA_11 eCA_11)) (.atom nCA_21 eCA_21))) (.mul (.atom [262144, 0, 245760, 0, 89088, 0, 15680, 0,
    1392, 0, 60, 0, 1] []) (.atom nCA_02 eCA_02))) (.mul (.mul (.atom [-6] []) (.atom nCA_02
    eCA_02)) (.atom nCA_30 eCA_30)))

@[tmio M, powerlib_domain] theorem T2_32_val {s : ℝ} (hs : 0 < s) :
    T2_32 s = TV2_32 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_32_val (by decide +kernel)
  simp only [cT2_32_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, CA_12, CA_20, CA_21, CA_22, CA_30, CA_31, Sa2_a3_32, Sa2_l0_l0_l0_32,
    Sa4_l0_32, T2_32, TV2_32]
  linear_combination (1 / 6 : ℝ) * h

end BautinW3
end VSM
end powerlib.GFM.Line
