import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT1Row2Check
import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT1Row2A

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row2Proof`

Part `TruncationCertificatesT1Row2Proof` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T1_23_val` — `T1_23 s = TV1_23 s`
* `cT1_30_val` — The certificate expression of `T1_30_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T1_23_val {s : ℝ} (hs : 0 < s) :
    T1_23 s = TV1_23 s := by
  have h := cT1_23_val_zero hs
  simp only [cT1_23_val, cT1_23_inner, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_11, CA_12, CA_13, CA_20, CA_21, CA_22, CM1_02, CM1_03, CM1_11, CM1_12,
    CM1_20, CM1_21, CM2_02, CM2_03, CM2_11, CM2_12, CM2_13, CM2_20, CM2_21, CM2_22, KA,
    Sa2_a2_l2_23, Sa2_b2_l0_23, Sa2_c3_23, Sa2_l0_l0_l3_23, Sa3_c2_23, Sa3_l0_l2_23, Sa4_l3_23,
    Sb3_l0_l0_23, Sc2_l0_l0_l0_23, Sc4_l0_23, Sl0_l0_l0_l0_l2_23, T1_23, TV1_23]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T1_30_val`. -/
def cT1_30_val : PExpr := (.add (.add (.add (.mul (.atom [-1] []) (.atom nTV1_30 eTV1_30)) (.mul
    (.atom [-243, 162, -621, 360, -534, 236, -178, 40, -23, 2, -1] []) (.atom nKA eKA))) (.mul (.mul
    (.atom [9, 0, 10, 0, 1] []) (.atom nCM2_20 eCM2_20)) (.atom nKA eKA))) (.mul (.mul (.atom [3, 5,
    -1, 1] []) (.atom nCA_20 eCA_20)) (.atom nKA eKA)))
end BautinW2
end VSM
end powerlib.GFM.Line
