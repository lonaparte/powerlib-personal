import theorem.GridTiedConverter.GFM.HopfBautinW2DataLyapunovCertificatesSexticCoefficients

/-! # The Hopf boundary line `w = 2`, part `LyapunovCertificatesSexticInvariants`

Part `LyapunovCertificatesSexticInvariants` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `cjet_k6` — The certificate expression of `jet_k6`.
* `jet_k6` — `(jet s).k6 1 = LY_k6 s`
* `cjet_l1` — The certificate expression of `jet_l1`.
* `jet_l1` — `(jet s).l1 1 = L1V s`
* `cjet_l2` — The certificate expression of `jet_l2`.
* `jet_l2` — `(jet s).l2 1 = L2V s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `jet_k6`. -/
def cjet_k6 : PExpr := (.add (.add (.add (.add (.mul (.atom [5] []) (.atom nLY_r60 eLY_r60)) (.mul
    (.atom [1] []) (.atom nLY_r42 eLY_r42))) (.mul (.atom [1] []) (.atom nLY_r24 eLY_r24))) (.mul
    (.atom [5] []) (.atom nLY_r06 eLY_r06))) (.mul (.atom [-16] []) (.atom nLY_k6 eLY_k6)))

@[tmio M, powerlib_domain] theorem jet_k6 {s : ℝ} (hs : 0 < s) :
    (jet s).k6 1 = LY_k6 s := by
  rw [Jet5.k6, jet_r60 hs, jet_r42 hs, jet_r24 hs, jet_r06 hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_k6 (by decide +kernel)
  simp only [cjet_k6, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [LY_k6, LY_r06, LY_r24, LY_r42, LY_r60]
  linear_combination (1 / 16 : ℝ) * h

/-- The certificate expression of `jet_l1`. -/
def cjet_l1 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-4]
    []) (.atom nL1V eL1V)) (.mul (.atom [1] []) (.atom nJB_21 eJB_21))) (.mul (.mul (.atom [-1] [])
    (.atom nJB_11 eJB_11)) (.atom nJB_20 eJB_20))) (.mul (.atom [3] []) (.atom nJB_03 eJB_03)))
    (.mul (.mul (.atom [-1] []) (.atom nJB_02 eJB_02)) (.atom nJB_11 eJB_11))) (.mul (.atom [3] [])
    (.atom nJA_30 eJA_30))) (.mul (.mul (.atom [-2] []) (.atom nJA_20 eJA_20)) (.atom nJB_20
    eJB_20))) (.mul (.atom [1] []) (.atom nJA_12 eJA_12))) (.mul (.mul (.atom [1] []) (.atom nJA_11
    eJA_11)) (.atom nJA_20 eJA_20))) (.mul (.mul (.atom [2] []) (.atom nJA_02 eJA_02)) (.atom nJB_02
    eJB_02))) (.mul (.mul (.atom [1] []) (.atom nJA_02 eJA_02)) (.atom nJA_11 eJA_11)))

@[tmio M, powerlib_domain] theorem jet_l1 {s : ℝ} (hs : 0 < s) :
    (jet s).l1 1 = L1V s := by
  rw [Jet.l1]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_l1 (by decide +kernel)
  simp only [cjet_l1, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_11, JA_12, JA_20, JA_30, JB_02, JB_03, JB_11, JB_20, JB_21, L1V]
  linear_combination (1 / 4 : ℝ) * h

/-- The certificate expression of `jet_l2`. -/
def cjet_l2 : PExpr := (.add (.mul (.atom [2] []) (.atom nLY_k6 eLY_k6)) (.mul (.atom [-1] [])
    (.atom nL2V eL2V)))

@[tmio M, powerlib_domain] theorem jet_l2 {s : ℝ} (hs : 0 < s) :
    (jet s).l2 1 = L2V s := by
  rw [Jet5.l2, jet_k6 hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_l2 (by decide +kernel)
  simp only [cjet_l2, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [L2V, LY_k6]
  linear_combination (1 / 1 : ℝ) * h

end BautinW2
end VSM
end powerlib.GFM.Line
