import theorem.GridTiedConverter.GFM.HopfBautinW2DataLyapunovCertificatesSexticCoefficientR24

/-! # The Hopf boundary line `w = 2`, part `LyapunovCertificatesSexticCoefficientR06`

Part `LyapunovCertificatesSexticCoefficientR06` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `cjet_r06` — The certificate expression of `jet_r06`.
* `jet_r06` — `(jet s).r06 1 = LY_r06 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `jet_r06`. -/
def cjet_r06 : PExpr := (.add (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nLY_r06
    eLY_r06)) (.mul (.atom [2] []) (.atom nJB_05 eJB_05))) (.mul (.mul (.atom [3] []) (.atom nJB_04
    eJB_04)) (.atom nLY_c03 eLY_c03))) (.mul (.mul (.atom [5] []) (.atom nJB_02 eJB_02)) (.atom
    nLY_e05 eLY_e05))) (.mul (.mul (.atom [1] []) (.atom nJA_04 eJA_04)) (.atom nLY_c12 eLY_c12)))
    (.mul (.mul (.atom [1] []) (.atom nJA_03 eJA_03)) (.atom nLY_d13 eLY_d13))) (.mul (.mul (.atom
    [1] []) (.atom nJA_02 eJA_02)) (.atom nLY_e14 eLY_e14)))

@[tmio M, powerlib_domain] theorem jet_r06 {s : ℝ} (hs : 0 < s) :
    (jet s).r06 1 = LY_r06 s := by
  rw [Jet5.r06, jet_c12 hs, jet_c03 hs, jet_d13 hs, jet_e14 hs, jet_e05 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r06 (by decide +kernel)
  simp only [cjet_r06, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_03, JA_04, JB_02, JB_04, JB_05, LY_c03, LY_c12, LY_d13, LY_e05, LY_e14,
    LY_r06]
  linear_combination (1 / 1 : ℝ) * h

end BautinW2
end VSM
end powerlib.GFM.Line
