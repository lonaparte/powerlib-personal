import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT1Row4

/-! # The line `w = 3` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row5`

Part `TruncationCertificatesT1Row5` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `cT1_50_val` — The certificate expression of `T1_50_val`.
* `T1_50_val` — `T1_50 s = TV1_50 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `T1_50_val`. -/
def cT1_50_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul
    (.atom [-24] []) (.atom nTV1_50 eTV1_50)) (.mul (.atom [402653184, -100663296, 553648128,
    -125829120, 324009984, -65273856, 105381888, -18186240, 20895744, -2950656, 2611968, -284160,
    205824, -15936, 9888, -480, 264, -6, 3] []) (.atom nKA eKA))) (.mul (.mul (.atom [1536, 0, 480,
    0, 24] []) (.atom nCM2_40 eCM2_40)) (.atom nKA eKA))) (.mul (.mul (.atom [-1048576, 0, -983040,
    0, -356352, 0, -62720, 0, -5568, 0, -240, 0, -4] []) (.atom nCM2_20 eCM2_20)) (.atom nKA eKA)))
    (.mul (.mul (.atom [-49152, 0, -30720, 0, -6336, 0, -480, 0, -12] []) (.atom nCM1_30 eCM1_30))
    (.atom nKA eKA))) (.mul (.mul (.atom [192, 240, -24, 24] []) (.atom nCA_40 eCA_40)) (.atom nKA
    eKA))) (.mul (.mul (.atom [-36864, 9216, -16128, 2880, -2016, 144, -72] []) (.atom nCA_30
    eCA_30)) (.atom nKA eKA))) (.mul (.mul (.mul (.atom [24] []) (.atom nCA_30 eCA_30)) (.atom
    nCM2_20 eCM2_20)) (.atom nKA eKA))) (.mul (.mul (.atom [-393216, -491520, -196608, -356352,
    -19968, -94080, 2496, -11136, 384, -600, 12, -12] []) (.atom nCA_20 eCA_20)) (.atom nKA eKA)))
    (.mul (.mul (.mul (.atom [24] []) (.atom nCA_20 eCA_20)) (.atom nCM2_30 eCM2_30)) (.atom nKA
    eKA))) (.mul (.mul (.mul (.atom [-1536, 0, -480, 0, -24] []) (.atom nCA_20 eCA_20)) (.atom
    nCM1_20 eCM1_20)) (.atom nKA eKA))) (.mul (.mul (.atom [-288, 72, -36] []) (.pow (.atom nCA_20
    eCA_20) 2)) (.atom nKA eKA)))

@[tmio M, powerlib_domain] theorem T1_50_val {s : ℝ} (hs : 0 < s) :
    T1_50 s = TV1_50 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_50_val (by decide +kernel)
  simp only [cT1_50_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CA_30, CA_40, CM1_20, CM1_30, CM2_20, CM2_30, CM2_40, KA, Sa2_a2_l2_50,
    Sa2_b2_l0_50, Sa2_c3_50, Sa2_l0_l0_l3_50, Sa3_c2_50, Sa3_l0_l2_50, Sa4_l3_50, Sb3_l0_l0_50,
    Sc2_l0_l0_l0_50, Sc4_l0_50, Sl0_l0_l0_l0_l2_50, T1_50, TV1_50]
  linear_combination (1 / 24 : ℝ) * h

end BautinW3
end VSM
end powerlib.GFM.Line
