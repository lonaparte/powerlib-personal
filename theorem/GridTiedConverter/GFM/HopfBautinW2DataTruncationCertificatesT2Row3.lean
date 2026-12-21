import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT2Row2

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT2Row3`

Part `TruncationCertificatesT2Row3` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T2_30_val` — `T2_30 s = TV2_30 s`
* `cT2_31_val` — The certificate expression of `T2_31_val`.
* `T2_31_val` — `T2_31 s = TV2_31 s`
* `cT2_32_val` — The certificate expression of `T2_32_val`.
* `T2_32_val` — `T2_32 s = TV2_32 s`
* `cT2_40_val` — The certificate expression of `T2_40_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T2_30_val {s : ℝ} (hs : 0 < s) :
    T2_30 s = TV2_30 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_30_val (by decide +kernel)
  simp only [cT2_30_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, Sa2_l0_30, T2_30, TV2_30]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T2_31_val`. -/
def cT2_31_val : PExpr := (.add (.add (.add (.add (.atom [6561, 0, 29160, 0, 51516, 0, 45720, 0,
    21286, 0, 5080, 0, 636, 0, 40, 0, 1] []) (.mul (.atom [-6] []) (.atom nTV2_31 eTV2_31))) (.mul
    (.atom [-54, 0, -60, 0, -6] []) (.atom nCA_30 eCA_30))) (.mul (.atom [-54, 0, -60, 0, -6] [])
    (.atom nCA_21 eCA_21))) (.mul (.mul (.atom [-6] []) (.atom nCA_11 eCA_11)) (.atom nCA_20
    eCA_20)))

@[tmio M, powerlib_domain] theorem T2_31_val {s : ℝ} (hs : 0 < s) :
    T2_31 s = TV2_31 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_31_val (by decide +kernel)
  simp only [cT2_31_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, CA_21, CA_30, Sa2_a2_31, Sa3_l0_31, Sl0_l0_l0_l0_31, T2_31, TV2_31]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T2_32_val`. -/
def cT2_32_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-6] [])
    (.atom nTV2_32 eTV2_32)) (.mul (.atom [-54, 0, -60, 0, -6] []) (.atom nCA_31 eCA_31))) (.mul
    (.atom [-54, 0, -60, 0, -6] []) (.atom nCA_22 eCA_22))) (.mul (.atom [2187, 0, 7290, 0, 8829, 0,
    4620, 0, 981, 0, 90, 0, 3] []) (.atom nCA_20 eCA_20))) (.mul (.mul (.atom [-6] []) (.atom nCA_12
    eCA_12)) (.atom nCA_20 eCA_20))) (.mul (.atom [2187, 0, 7290, 0, 8829, 0, 4620, 0, 981, 0, 90,
    0, 3] []) (.atom nCA_11 eCA_11))) (.mul (.mul (.atom [-6] []) (.atom nCA_11 eCA_11)) (.atom
    nCA_21 eCA_21))) (.mul (.atom [729, 0, 2430, 0, 2943, 0, 1540, 0, 327, 0, 30, 0, 1] []) (.atom
    nCA_02 eCA_02))) (.mul (.mul (.atom [-6] []) (.atom nCA_02 eCA_02)) (.atom nCA_30 eCA_30)))

@[tmio M, powerlib_domain] theorem T2_32_val {s : ℝ} (hs : 0 < s) :
    T2_32 s = TV2_32 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_32_val (by decide +kernel)
  simp only [cT2_32_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, CA_12, CA_20, CA_21, CA_22, CA_30, CA_31, Sa2_a3_32, Sa2_l0_l0_l0_32,
    Sa4_l0_32, T2_32, TV2_32]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T2_40_val`. -/
def cT2_40_val : PExpr := (.add (.add (.add (.atom [6561, 0, 29160, 0, 51516, 0, 45720, 0, 21286, 0,
    5080, 0, 636, 0, 40, 0, 1] []) (.mul (.atom [-24] []) (.atom nTV2_40 eTV2_40))) (.mul (.atom
    [-216, 0, -240, 0, -24] []) (.atom nCA_30 eCA_30))) (.mul (.atom [-12] []) (.pow (.atom nCA_20
    eCA_20) 2)))


end BautinW2
end VSM
end powerlib.GFM.Line
