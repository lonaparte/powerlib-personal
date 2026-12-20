import theorem.GridTiedConverter.GFM.HopfBautinW2DataLyapunovCertificatesSexticCoefficientR42

/-! # The Hopf boundary line `w = 2`, part `LyapunovCertificatesSexticCoefficientR24`

Part `LyapunovCertificatesSexticCoefficientR24` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `cjet_r24` — The certificate expression of `jet_r24`.
* `jet_r24` — `(jet s).r24 1 = LY_r24 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `jet_r24`. -/
def cjet_r24 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nLY_r24 eLY_r24)) (.mul
    (.atom [2] []) (.atom nJB_23 eJB_23))) (.mul (.mul (.atom [3] []) (.atom nJB_22 eJB_22)) (.atom
    nLY_c03 eLY_c03))) (.mul (.mul (.atom [5] []) (.atom nJB_20 eJB_20)) (.atom nLY_e05 eLY_e05)))
    (.mul (.mul (.atom [2] []) (.atom nJB_13 eJB_13)) (.atom nLY_c12 eLY_c12))) (.mul (.mul (.atom
    [3] []) (.atom nJB_12 eJB_12)) (.atom nLY_d13 eLY_d13))) (.mul (.mul (.atom [4] []) (.atom
    nJB_11 eJB_11)) (.atom nLY_e14 eLY_e14))) (.mul (.mul (.atom [1] []) (.atom nJB_04 eJB_04))
    (.atom nLY_c21 eLY_c21))) (.mul (.mul (.atom [2] []) (.atom nJB_03 eJB_03)) (.atom nLY_d22
    eLY_d22))) (.mul (.mul (.atom [3] []) (.atom nJB_02 eJB_02)) (.atom nLY_e23 eLY_e23))) (.mul
    (.mul (.atom [1] []) (.atom nJA_22 eJA_22)) (.atom nLY_c12 eLY_c12))) (.mul (.mul (.atom [1] [])
    (.atom nJA_21 eJA_21)) (.atom nLY_d13 eLY_d13))) (.mul (.mul (.atom [1] []) (.atom nJA_20
    eJA_20)) (.atom nLY_e14 eLY_e14))) (.mul (.atom [2] []) (.atom nJA_14 eJA_14))) (.mul (.mul
    (.atom [2] []) (.atom nJA_13 eJA_13)) (.atom nLY_c21 eLY_c21))) (.mul (.mul (.atom [2] [])
    (.atom nJA_12 eJA_12)) (.atom nLY_d22 eLY_d22))) (.mul (.mul (.atom [2] []) (.atom nJA_11
    eJA_11)) (.atom nLY_e23 eLY_e23))) (.mul (.mul (.atom [3] []) (.atom nJA_04 eJA_04)) (.atom
    nLY_c30 eLY_c30))) (.mul (.mul (.atom [3] []) (.atom nJA_03 eJA_03)) (.atom nLY_d31 eLY_d31)))
    (.mul (.mul (.atom [3] []) (.atom nJA_02 eJA_02)) (.atom nLY_e32 eLY_e32)))

@[tmio M, powerlib_domain] theorem jet_r24 {s : ℝ} (hs : 0 < s) :
    (jet s).r24 1 = LY_r24 s := by
  rw [Jet5.r24, jet_c30 hs, jet_c21 hs, jet_c12 hs, jet_c03 hs, jet_d31 hs, jet_d22 hs, jet_d13 hs,
    jet_e32 hs, jet_e23 hs, jet_e14 hs, jet_e05 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r24 (by decide +kernel)
  simp only [cjet_r24, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_03, JA_04, JA_11, JA_12, JA_13, JA_14, JA_20, JA_21, JA_22, JB_02, JB_03,
    JB_04, JB_11, JB_12, JB_13, JB_20, JB_22, JB_23, LY_c03, LY_c12, LY_c21, LY_c30, LY_d13, LY_d22,
    LY_d31, LY_e05, LY_e14, LY_e23, LY_e32, LY_r24]
  linear_combination (1 / 1 : ℝ) * h

end BautinW2
end VSM
end powerlib.GFM.Line
