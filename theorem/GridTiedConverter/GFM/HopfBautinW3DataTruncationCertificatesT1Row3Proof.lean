import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT1Row3Check
import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT1Row3A

/-! # The line `w = 3` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row3Proof`

Part `TruncationCertificatesT1Row3Proof` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `T1_32_val` — `T1_32 s = TV1_32 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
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
  linear_combination (1 / 12 : ℝ) * h

end BautinW3
end VSM
end powerlib.GFM.Line
