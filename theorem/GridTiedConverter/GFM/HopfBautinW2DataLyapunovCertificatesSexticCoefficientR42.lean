import theorem.GridTiedConverter.GFM.HopfBautinW2DataLyapunovCertificatesSexticCoefficientR60

/-! # The Hopf boundary line `w = 2`, part `LyapunovCertificatesSexticCoefficientR42`

Part `LyapunovCertificatesSexticCoefficientR42` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `cjet_r42` — The certificate expression of `jet_r42`.
* `jet_r42` — `(jet s).r42 1 = LY_r42 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `jet_r42`. -/
def cjet_r42 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nLY_r42 eLY_r42))
    (.mul (.atom [2] []) (.atom nJB_41 eJB_41))) (.mul (.mul (.atom [3] []) (.atom nJB_40 eJB_40))
    (.atom nLY_c03 eLY_c03))) (.mul (.mul (.atom [2] []) (.atom nJB_31 eJB_31)) (.atom nLY_c12
    eLY_c12))) (.mul (.mul (.atom [3] []) (.atom nJB_30 eJB_30)) (.atom nLY_d13 eLY_d13))) (.mul
    (.mul (.atom [1] []) (.atom nJB_22 eJB_22)) (.atom nLY_c21 eLY_c21))) (.mul (.mul (.atom [2] [])
    (.atom nJB_21 eJB_21)) (.atom nLY_d22 eLY_d22))) (.mul (.mul (.atom [3] []) (.atom nJB_20
    eJB_20)) (.atom nLY_e23 eLY_e23))) (.mul (.mul (.atom [1] []) (.atom nJB_12 eJB_12)) (.atom
    nLY_d31 eLY_d31))) (.mul (.mul (.atom [2] []) (.atom nJB_11 eJB_11)) (.atom nLY_e32 eLY_e32)))
    (.mul (.mul (.atom [1] []) (.atom nJB_02 eJB_02)) (.atom nLY_e41 eLY_e41))) (.mul (.mul (.atom
    [1] []) (.atom nJA_40 eJA_40)) (.atom nLY_c12 eLY_c12))) (.mul (.atom [2] []) (.atom nJA_32
    eJA_32))) (.mul (.mul (.atom [2] []) (.atom nJA_31 eJA_31)) (.atom nLY_c21 eLY_c21))) (.mul
    (.mul (.atom [2] []) (.atom nJA_30 eJA_30)) (.atom nLY_d22 eLY_d22))) (.mul (.mul (.atom [3] [])
    (.atom nJA_22 eJA_22)) (.atom nLY_c30 eLY_c30))) (.mul (.mul (.atom [3] []) (.atom nJA_21
    eJA_21)) (.atom nLY_d31 eLY_d31))) (.mul (.mul (.atom [3] []) (.atom nJA_20 eJA_20)) (.atom
    nLY_e32 eLY_e32))) (.mul (.mul (.atom [4] []) (.atom nJA_12 eJA_12)) (.atom nLY_d40 eLY_d40)))
    (.mul (.mul (.atom [4] []) (.atom nJA_11 eJA_11)) (.atom nLY_e41 eLY_e41))) (.mul (.mul (.atom
    [5] []) (.atom nJA_02 eJA_02)) (.atom nLY_e50 eLY_e50)))

@[tmio M, powerlib_domain] theorem jet_r42 {s : ℝ} (hs : 0 < s) :
    (jet s).r42 1 = LY_r42 s := by
  rw [Jet5.r42, jet_c30 hs, jet_c21 hs, jet_c12 hs, jet_c03 hs, jet_d40 hs, jet_d31 hs, jet_d22 hs,
    jet_d13 hs, jet_e50 hs, jet_e41 hs, jet_e32 hs, jet_e23 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r42 (by decide +kernel)
  simp only [cjet_r42, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_11, JA_12, JA_20, JA_21, JA_22, JA_30, JA_31, JA_32, JA_40, JB_02, JB_11,
    JB_12, JB_20, JB_21, JB_22, JB_30, JB_31, JB_40, JB_41, LY_c03, LY_c12, LY_c21, LY_c30, LY_d13,
    LY_d22, LY_d31, LY_d40, LY_e23, LY_e32, LY_e41, LY_e50, LY_r42]
  linear_combination (1 / 1 : ℝ) * h

end BautinW2
end VSM
end powerlib.GFM.Line
