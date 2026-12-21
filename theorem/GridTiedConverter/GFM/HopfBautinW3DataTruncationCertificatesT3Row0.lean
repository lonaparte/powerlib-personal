import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT2

/-! # The line `w = 3` of the zero-current Hopf boundary, part `TruncationCertificatesT3Row0`

Part `TruncationCertificatesT3Row0` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `cT3_03_val` — The certificate expression of `T3_03_val`.
* `T3_03_val` — `T3_03 s = TV3_03 s`
* `cT3_04_val` — The certificate expression of `T3_04_val`.
* `T3_04_val` — `T3_04 s = TV3_04 s`
* `cT3_05_val` — The certificate expression of `T3_05_val`.
* `T3_05_val` — `T3_05 s = TV3_05 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `T3_03_val`. -/
def cT3_03_val : PExpr := (.add (.atom [-262144, 0, -245760, 0, -89088, 0, -15680, 0, -1392, 0, -60,
    0, -1] []) (.mul (.atom [-6] []) (.atom nTV3_03 eTV3_03)))

@[tmio M, powerlib_domain] theorem T3_03_val {s : ℝ} (hs : 0 < s) :
    T3_03 s = TV3_03 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_03_val (by decide +kernel)
  simp only [cT3_03_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_l0_03, T3_03, TV3_03]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T3_04_val`. -/
def cT3_04_val : PExpr := (.add (.mul (.atom [-2] []) (.atom nTV3_04 eTV3_04)) (.mul (.atom [-4096,
    0, -2560, 0, -528, 0, -40, 0, -1] []) (.atom nCA_02 eCA_02)))

@[tmio M, powerlib_domain] theorem T3_04_val {s : ℝ} (hs : 0 < s) :
    T3_04 s = TV3_04 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_04_val (by decide +kernel)
  simp only [cT3_04_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, Sa2_l0_l0_04, T3_04, TV3_04]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_05_val`. -/
def cT3_05_val : PExpr := (.add (.add (.add (.atom [1073741824, 0, 1677721600, 0, 1132462080, 0,
    432537600, 0, 102973440, 0, 15897600, 0, 1608960, 0, 105600, 0, 4320, 0, 100, 0, 1] []) (.mul
    (.atom [-120] []) (.atom nTV3_05 eTV3_05))) (.mul (.atom [-245760, 0, -153600, 0, -31680, 0,
    -2400, 0, -60] []) (.atom nCA_03 eCA_03))) (.mul (.atom [-3840, 0, -1200, 0, -60] []) (.pow
    (.atom nCA_02 eCA_02) 2)))

@[tmio M, powerlib_domain] theorem T3_05_val {s : ℝ} (hs : 0 < s) :
    T3_05 s = TV3_05 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_05_val (by decide +kernel)
  simp only [cT3_05_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, Sa2_a2_l0_05, Sa3_l0_l0_05, Sl0_l0_l0_l0_l0_05, T3_05, TV3_05]
  linear_combination (1 / 120 : ℝ) * h

end BautinW3
end VSM
end powerlib.GFM.Line
