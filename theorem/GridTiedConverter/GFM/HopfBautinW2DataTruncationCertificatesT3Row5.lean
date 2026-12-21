import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT3Row4

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT3Row5`

Part `TruncationCertificatesT3Row5` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T3_50_val` — `T3_50 s = TV3_50 s`
* `cJA_20_eq` — The certificate expression of `JA_20_eq`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T3_50_val {s : ℝ} (hs : 0 < s) :
    T3_50 s = TV3_50 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_50_val (by decide +kernel)
  simp only [cT3_50_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CA_30, Sa2_a2_l0_50, Sa3_l0_l0_50, Sl0_l0_l0_l0_l0_50, T3_50, TV3_50]
  linear_combination (1 / 120 : ℝ) * h

/-- The certificate expression of `JA_20_eq`. -/
def cJA_20_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom
    nTV2_20 eTV2_20)) (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_20 eTV1_20)))
    (.mul (.atom [1] []) (.atom nJA_20 eJA_20)))


end BautinW2
end VSM
end powerlib.GFM.Line
