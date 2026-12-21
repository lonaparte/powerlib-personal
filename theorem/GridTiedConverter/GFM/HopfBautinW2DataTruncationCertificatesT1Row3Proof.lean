import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT1Row3Check
import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT1Row3A

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row3Proof`

Part `TruncationCertificatesT1Row3Proof` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T1_32_val` — `T1_32 s = TV1_32 s`
* `cT1_40_val` — The certificate expression of `T1_40_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T1_32_val {s : ℝ} (hs : 0 < s) :
    T1_32 s = TV1_32 s := by
  have h := cT1_32_val_zero hs
  simp only [cT1_32_val, cT1_32_inner, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, CA_12, CA_20, CA_21, CA_22, CA_30, CA_31, CM1_02, CM1_11, CM1_12, CM1_20,
    CM1_21, CM1_30, CM2_02, CM2_11, CM2_12, CM2_20, CM2_21, CM2_22, CM2_30, CM2_31, KA,
    Sa2_a2_l2_32, Sa2_b2_l0_32, Sa2_c3_32, Sa2_l0_l0_l3_32, Sa3_c2_32, Sa3_l0_l2_32, Sa4_l3_32,
    Sb3_l0_l0_32, Sc2_l0_l0_l0_32, Sc4_l0_32, Sl0_l0_l0_l0_l2_32, T1_32, TV1_32]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T1_40_val`. -/
def cT1_40_val : PExpr := (.add (.add (.add (.add (.add (.add (.mul (.atom [-6] []) (.atom nTV1_40
    eTV1_40)) (.mul (.atom [-2187, -3645, -6561, -12879, -6399, -17145, -1677, -10643, 559, -3175,
    237, -477, 27, -35, 1, -1] []) (.atom nKA eKA))) (.mul (.mul (.atom [54, 0, 60, 0, 6] []) (.atom
    nCM2_30 eCM2_30)) (.atom nKA eKA))) (.mul (.mul (.atom [-243, 0, -540, 0, -354, 0, -60, 0, -3]
    []) (.atom nCM1_20 eCM1_20)) (.atom nKA eKA))) (.mul (.mul (.atom [18, 30, -6, 6] []) (.atom
    nCA_30 eCA_30)) (.atom nKA eKA))) (.mul (.mul (.atom [-324, 216, -468, 240, -156, 24, -12] [])
    (.atom nCA_20 eCA_20)) (.atom nKA eKA))) (.mul (.mul (.mul (.atom [6] []) (.atom nCA_20 eCA_20))
    (.atom nCM2_20 eCM2_20)) (.atom nKA eKA)))
end BautinW2
end VSM
end powerlib.GFM.Line
