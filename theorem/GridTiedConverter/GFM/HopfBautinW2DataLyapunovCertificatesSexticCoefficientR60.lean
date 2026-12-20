import theorem.GridTiedConverter.GFM.HopfBautinW2DataLyapunovCertificatesQuinticCombinations

/-! # The Hopf boundary line `w = 2`, part `LyapunovCertificatesSexticCoefficientR60`

Part `LyapunovCertificatesSexticCoefficientR60` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `cjet_r60` — The certificate expression of `jet_r60`.
* `jet_r60` — `(jet s).r60 1 = LY_r60 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `jet_r60`. -/
def cjet_r60 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom
    nLY_r60 eLY_r60)) (.mul (.mul (.atom [1] []) (.atom nJB_40 eJB_40)) (.atom nLY_c21 eLY_c21)))
    (.mul (.mul (.atom [1] []) (.atom nJB_30 eJB_30)) (.atom nLY_d31 eLY_d31))) (.mul (.mul (.atom
    [1] []) (.atom nJB_20 eJB_20)) (.atom nLY_e41 eLY_e41))) (.mul (.atom [2] []) (.atom nJA_50
    eJA_50))) (.mul (.mul (.atom [3] []) (.atom nJA_40 eJA_40)) (.atom nLY_c30 eLY_c30))) (.mul
    (.mul (.atom [4] []) (.atom nJA_30 eJA_30)) (.atom nLY_d40 eLY_d40))) (.mul (.mul (.atom [5] [])
    (.atom nJA_20 eJA_20)) (.atom nLY_e50 eLY_e50)))

@[tmio M, powerlib_domain] theorem jet_r60 {s : ℝ} (hs : 0 < s) :
    (jet s).r60 1 = LY_r60 s := by
  rw [Jet5.r60, jet_c30 hs, jet_c21 hs, jet_d40 hs, jet_d31 hs, jet_e50 hs, jet_e41 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r60 (by decide +kernel)
  simp only [cjet_r60, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_20, JA_30, JA_40, JA_50, JB_20, JB_30, JB_40, LY_c21, LY_c30, LY_d31, LY_d40,
    LY_e41, LY_e50, LY_r60]
  linear_combination (1 / 1 : ℝ) * h

end BautinW2
end VSM
end powerlib.GFM.Line
