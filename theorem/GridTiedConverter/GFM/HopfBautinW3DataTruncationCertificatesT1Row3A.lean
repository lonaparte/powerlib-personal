import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT1Row2

/-! # The line `w = 3` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row3A`

Part `TruncationCertificatesT1Row3A` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `cT1_30_val` — The certificate expression of `T1_30_val`.
* `T1_30_val` — `T1_30 s = TV1_30 s`
* `cT1_31_val` — The certificate expression of `T1_31_val`.
* `T1_31_val` — `T1_31 s = TV1_31 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `T1_30_val`. -/
def cT1_30_val : PExpr := (.add (.add (.add (.mul (.atom [-2] []) (.atom nTV1_30 eTV1_30)) (.mul
    (.atom [-98304, 24576, -73728, 15360, -20352, 3168, -2544, 240, -144, 6, -3] []) (.atom nKA
    eKA))) (.mul (.mul (.atom [128, 0, 40, 0, 2] []) (.atom nCM2_20 eCM2_20)) (.atom nKA eKA)))
    (.mul (.mul (.atom [16, 20, -2, 2] []) (.atom nCA_20 eCA_20)) (.atom nKA eKA)))

@[tmio M, powerlib_domain] theorem T1_30_val {s : ℝ} (hs : 0 < s) :
    T1_30 s = TV1_30 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_30_val (by decide +kernel)
  simp only [cT1_30_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CM2_20, KA, Sa2_l3_30, Sc2_l0_30, Sl0_l0_l2_30, T1_30, TV1_30]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T1_31_val`. -/
def cT1_31_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul
    (.atom [-6] []) (.atom nTV1_31 eTV1_31)) (.mul (.atom [-4194304, -10485760, -3407872, -10878976,
    -933888, -4546560, -72704, -983552, 9088, -118400, 1824, -7968, 104, -280, 2, -4] []) (.atom nKA
    eKA))) (.mul (.mul (.atom [384, 0, 120, 0, 6] []) (.atom nCM2_30 eCM2_30)) (.atom nKA eKA)))
    (.mul (.mul (.atom [384, 0, 120, 0, 6] []) (.atom nCM2_21 eCM2_21)) (.atom nKA eKA))) (.mul
    (.mul (.atom [-24576, 0, -15360, 0, -3168, 0, -240, 0, -6] []) (.atom nCM1_20 eCM1_20)) (.atom
    nKA eKA))) (.mul (.mul (.atom [-12288, 0, -7680, 0, -1584, 0, -120, 0, -3] []) (.atom nCM1_11
    eCM1_11)) (.atom nKA eKA))) (.mul (.mul (.atom [-48, 60, 6, 6] []) (.atom nCA_30 eCA_30)) (.atom
    nKA eKA))) (.mul (.mul (.atom [48, 60, -6, 6] []) (.atom nCA_21 eCA_21)) (.atom nKA eKA))) (.mul
    (.mul (.atom [-18432, 0, -8064, 0, -1008, 0, -36] []) (.atom nCA_20 eCA_20)) (.atom nKA eKA)))
    (.mul (.mul (.mul (.atom [6] []) (.atom nCA_20 eCA_20)) (.atom nCM2_11 eCM2_11)) (.atom nKA
    eKA))) (.mul (.mul (.atom [-9216, 2304, -4032, 720, -504, 36, -18] []) (.atom nCA_11 eCA_11))
    (.atom nKA eKA))) (.mul (.mul (.mul (.atom [6] []) (.atom nCA_11 eCA_11)) (.atom nCM2_20
    eCM2_20)) (.atom nKA eKA)))

@[tmio M, powerlib_domain] theorem T1_31_val {s : ℝ} (hs : 0 < s) :
    T1_31 s = TV1_31 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_31_val (by decide +kernel)
  simp only [cT1_31_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, CA_21, CA_30, CM1_11, CM1_20, CM2_11, CM2_20, CM2_21, CM2_30, KA,
    Sa2_c2_31, Sa2_l0_l2_31, Sa3_l3_31, Sb2_l0_l0_31, Sc3_l0_31, Sl0_l0_l0_l3_31, T1_31, TV1_31]
  linear_combination (1 / 6 : ℝ) * h


end BautinW3
end VSM
end powerlib.GFM.Line
