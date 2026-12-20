import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT1Row1

/-! # The line `w = 3` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row2A`

Part `TruncationCertificatesT1Row2A` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `cT1_20_val` — The certificate expression of `T1_20_val`.
* `T1_20_val` — `T1_20 s = TV1_20 s`
* `cT1_21_val` — The certificate expression of `T1_21_val`.
* `T1_21_val` — `T1_21 s = TV1_21 s`
* `cT1_22_val` — The certificate expression of `T1_22_val`.
* `T1_22_val` — `T1_22 s = TV1_22 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `T1_20_val`. -/
def cT1_20_val : PExpr := (.add (.mul (.atom [-1] []) (.atom nTV1_20 eTV1_20)) (.mul (.atom [512,
    640, 96, 264, -12, 30, -1, 1] []) (.atom nKA eKA)))

@[tmio M, powerlib_domain] theorem T1_20_val {s : ℝ} (hs : 0 < s) :
    T1_20 s = TV1_20 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_20_val (by decide +kernel)
  simp only [cT1_20_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [KA, Sl0_l3_20, T1_20, TV1_20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T1_21_val`. -/
def cT1_21_val : PExpr := (.add (.add (.add (.add (.add (.mul (.atom [-2] []) (.atom nTV1_21
    eTV1_21)) (.mul (.atom [-294912, 24576, -221184, 15360, -61056, 3168, -7632, 240, -432, 6, -9]
    []) (.atom nKA eKA))) (.mul (.mul (.atom [128, 0, 40, 0, 2] []) (.atom nCM2_20 eCM2_20)) (.atom
    nKA eKA))) (.mul (.mul (.atom [128, 0, 40, 0, 2] []) (.atom nCM2_11 eCM2_11)) (.atom nKA eKA)))
    (.mul (.mul (.atom [-16, 20, 2, 2] []) (.atom nCA_20 eCA_20)) (.atom nKA eKA))) (.mul (.mul
    (.atom [16, 20, -2, 2] []) (.atom nCA_11 eCA_11)) (.atom nKA eKA)))

@[tmio M, powerlib_domain] theorem T1_21_val {s : ℝ} (hs : 0 < s) :
    T1_21 s = TV1_21 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_21_val (by decide +kernel)
  simp only [cT1_21_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, CM2_11, CM2_20, KA, Sa2_l3_21, Sc2_l0_21, Sl0_l0_l2_21, T1_21, TV1_21]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T1_22_val`. -/
def cT1_22_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.mul (.atom [-2] []) (.atom nTV1_22 eTV1_22)) (.mul (.atom [0, -5242880, 0,
    -5439488, 0, -2273280, 0, -491776, 0, -59200, 0, -3984, 0, -140, 0, -2] []) (.atom nKA eKA)))
    (.mul (.mul (.atom [128, 0, 40, 0, 2] []) (.atom nCM2_21 eCM2_21)) (.atom nKA eKA))) (.mul (.mul
    (.atom [128, 0, 40, 0, 2] []) (.atom nCM2_12 eCM2_12)) (.atom nKA eKA))) (.mul (.mul (.atom
    [-4096, 0, -2560, 0, -528, 0, -40, 0, -1] []) (.atom nCM1_20 eCM1_20)) (.atom nKA eKA))) (.mul
    (.mul (.atom [-8192, 0, -5120, 0, -1056, 0, -80, 0, -2] []) (.atom nCM1_11 eCM1_11)) (.atom nKA
    eKA))) (.mul (.mul (.atom [-4096, 0, -2560, 0, -528, 0, -40, 0, -1] []) (.atom nCM1_02 eCM1_02))
    (.atom nKA eKA))) (.mul (.mul (.atom [-16, 20, 2, 2] []) (.atom nCA_21 eCA_21)) (.atom nKA
    eKA))) (.mul (.mul (.atom [-3072, -768, -1344, -240, -168, -12, -6] []) (.atom nCA_20 eCA_20))
    (.atom nKA eKA))) (.mul (.mul (.mul (.atom [2] []) (.atom nCA_20 eCA_20)) (.atom nCM2_02
    eCM2_02)) (.atom nKA eKA))) (.mul (.mul (.atom [16, 20, -2, 2] []) (.atom nCA_12 eCA_12)) (.atom
    nKA eKA))) (.mul (.mul (.atom [-6144, 0, -2688, 0, -336, 0, -12] []) (.atom nCA_11 eCA_11))
    (.atom nKA eKA))) (.mul (.mul (.mul (.atom [2] []) (.atom nCA_11 eCA_11)) (.atom nCM2_11
    eCM2_11)) (.atom nKA eKA))) (.mul (.mul (.atom [-3072, 768, -1344, 240, -168, 12, -6] []) (.atom
    nCA_02 eCA_02)) (.atom nKA eKA))) (.mul (.mul (.mul (.atom [2] []) (.atom nCA_02 eCA_02)) (.atom
    nCM2_20 eCM2_20)) (.atom nKA eKA)))

@[tmio M, powerlib_domain] theorem T1_22_val {s : ℝ} (hs : 0 < s) :
    T1_22 s = TV1_22 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_22_val (by decide +kernel)
  simp only [cT1_22_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, CA_12, CA_20, CA_21, CM1_02, CM1_11, CM1_20, CM2_02, CM2_11, CM2_12,
    CM2_20, CM2_21, KA, Sa2_c2_22, Sa2_l0_l2_22, Sa3_l3_22, Sb2_l0_l0_22, Sc3_l0_22,
    Sl0_l0_l0_l3_22, T1_22, TV1_22]
  linear_combination (1 / 2 : ℝ) * h


end BautinW3
end VSM
end powerlib.GFM.Line
