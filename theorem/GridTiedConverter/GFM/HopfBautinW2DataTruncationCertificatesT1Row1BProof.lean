import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT1Row1BCheck
import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT1Row1A

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row1BProof`

Part `TruncationCertificatesT1Row1BProof` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T1_14_val` — `T1_14 s = TV1_14 s`
* `cT1_20_val` — The certificate expression of `T1_20_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T1_14_val {s : ℝ} (hs : 0 < s) :
    T1_14 s = TV1_14 s := by
  have h := cT1_14_val_zero hs
  simp only [cT1_14_val, cT1_14_inner, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_04, CA_11, CA_12, CA_13, CM1_02, CM1_03, CM1_11, CM1_12, CM2_02,
    CM2_03, CM2_04, CM2_11, CM2_12, CM2_13, KA, Sa2_a2_l2_14, Sa2_b2_l0_14, Sa2_c3_14,
    Sa2_l0_l0_l3_14, Sa3_c2_14, Sa3_l0_l2_14, Sa4_l3_14, Sb3_l0_l0_14, Sc2_l0_l0_l0_14, Sc4_l0_14,
    Sl0_l0_l0_l0_l2_14, T1_14, TV1_14]
  linear_combination (1 / 12 : ℝ) * h

/-- The certificate expression of `T1_20_val`. -/
def cT1_20_val : PExpr :=
  (.add (.mul (.atom [-1] []) (.atom nTV1_20 eTV1_20))
    (.mul (.atom [27, 45, 21, 59, -7, 15, -1, 1] []) (.atom nKA eKA)))

end BautinW2
end VSM
end powerlib.GFM.Line
