import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT1Row4Check
import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT1Row4A

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row4Proof`

Part `TruncationCertificatesT1Row4Proof` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T1_41_val` — `T1_41 s = TV1_41 s`
* `cT1_50_val` — The certificate expression of `T1_50_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T1_41_val {s : ℝ} (hs : 0 < s) :
    T1_41 s = TV1_41 s := by
  have h := cT1_41_val_zero hs
  simp only [cT1_41_val, cT1_41_inner, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, CA_21, CA_30, CA_31, CA_40, CM1_11, CM1_20, CM1_21, CM1_30, CM2_11,
    CM2_20, CM2_21, CM2_30, CM2_31, CM2_40, KA, Sa2_a2_l2_41, Sa2_b2_l0_41, Sa2_c3_41,
    Sa2_l0_l0_l3_41, Sa3_c2_41, Sa3_l0_l2_41, Sa4_l3_41, Sb3_l0_l0_41, Sc2_l0_l0_l0_41, Sc4_l0_41,
    Sl0_l0_l0_l0_l2_41, T1_41, TV1_41]
  linear_combination (1 / 12 : ℝ) * h

/-- The certificate expression of `T1_50_val`. -/
def cT1_50_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul
    (.atom [-12] []) (.atom nTV1_50 eTV1_50)) (.mul (.atom [19683, -13122, 94041, -58320, 183708,
    -103032, 188676, -91440, 109578, -42572, 36526, -10160, 6988, -1272, 756, -80, 43, -2, 1] [])
    (.atom nKA eKA))) (.mul (.mul (.atom [108, 0, 120, 0, 12] []) (.atom nCM2_40 eCM2_40)) (.atom
    nKA eKA))) (.mul (.mul (.atom [-1458, 0, -4860, 0, -5886, 0, -3080, 0, -654, 0, -60, 0, -2] [])
    (.atom nCM2_20 eCM2_20)) (.atom nKA eKA))) (.mul (.mul (.atom [-486, 0, -1080, 0, -708, 0, -120,
    0, -6] []) (.atom nCM1_30 eCM1_30)) (.atom nKA eKA))) (.mul (.mul (.atom [36, 60, -12, 12] [])
    (.atom nCA_40 eCA_40)) (.atom nKA eKA))) (.mul (.mul (.atom [-648, 432, -936, 480, -312, 48,
    -24] []) (.atom nCA_30 eCA_30)) (.atom nKA eKA))) (.mul (.mul (.mul (.atom [12] []) (.atom
    nCA_30 eCA_30)) (.atom nCM2_20 eCM2_20)) (.atom nKA eKA))) (.mul (.mul (.atom [-1458, -2430,
    -2754, -5886, -1044, -4620, 348, -1308, 102, -150, 6, -6] []) (.atom nCA_20 eCA_20)) (.atom nKA
    eKA))) (.mul (.mul (.mul (.atom [12] []) (.atom nCA_20 eCA_20)) (.atom nCM2_30 eCM2_30)) (.atom
    nKA eKA))) (.mul (.mul (.mul (.atom [-108, 0, -120, 0, -12] []) (.atom nCA_20 eCA_20)) (.atom
    nCM1_20 eCM1_20)) (.atom nKA eKA))) (.mul (.mul (.atom [-36, 24, -12] []) (.pow (.atom nCA_20
    eCA_20) 2)) (.atom nKA eKA)))
end BautinW2
end VSM
end powerlib.GFM.Line
