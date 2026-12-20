import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT1Row4

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row5`

Part `TruncationCertificatesT1Row5` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T1_50_val` — `T1_50 s = TV1_50 s`
* `cT2_02_val` — The certificate expression of `T2_02_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T1_50_val {s : ℝ} (hs : 0 < s) :
    T1_50 s = TV1_50 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_50_val (by decide +kernel)
  simp only [cT1_50_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CA_30, CA_40, CM1_20, CM1_30, CM2_20, CM2_30, CM2_40, KA, Sa2_a2_l2_50,
    Sa2_b2_l0_50, Sa2_c3_50, Sa2_l0_l0_l3_50, Sa3_c2_50, Sa3_l0_l2_50, Sa4_l3_50, Sb3_l0_l0_50,
    Sc2_l0_l0_l0_50, Sc4_l0_50, Sl0_l0_l0_l0_l2_50, T1_50, TV1_50]
  linear_combination (1 / 12 : ℝ) * h

/-- The certificate expression of `T2_02_val`. -/
def cT2_02_val : PExpr := (.add (.atom [-81, 0, -180, 0, -118, 0, -20, 0, -1] []) (.mul (.atom [-2]
    []) (.atom nTV2_02 eTV2_02)))


end BautinW2
end VSM
end powerlib.GFM.Line
