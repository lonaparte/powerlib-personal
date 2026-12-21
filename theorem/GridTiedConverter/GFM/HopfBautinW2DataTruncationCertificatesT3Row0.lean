import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT2

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT3Row0`

Part `TruncationCertificatesT3Row0` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T3_03_val` — `T3_03 s = TV3_03 s`
* `cT3_04_val` — The certificate expression of `T3_04_val`.
* `T3_04_val` — `T3_04 s = TV3_04 s`
* `cT3_05_val` — The certificate expression of `T3_05_val`.
* `T3_05_val` — `T3_05 s = TV3_05 s`
* `cT3_12_val` — The certificate expression of `T3_12_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T3_03_val {s : ℝ} (hs : 0 < s) :
    T3_03 s = TV3_03 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_03_val (by decide +kernel)
  simp only [cT3_03_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_l0_03, T3_03, TV3_03]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T3_04_val`. -/
def cT3_04_val : PExpr := (.add (.mul (.atom [-2] []) (.atom nTV3_04 eTV3_04)) (.mul (.atom [-81, 0,
    -180, 0, -118, 0, -20, 0, -1] []) (.atom nCA_02 eCA_02)))

@[tmio M, powerlib_domain] theorem T3_04_val {s : ℝ} (hs : 0 < s) :
    T3_04 s = TV3_04 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_04_val (by decide +kernel)
  simp only [cT3_04_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, Sa2_l0_l0_04, T3_04, TV3_04]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_05_val`. -/
def cT3_05_val : PExpr := (.add (.add (.add (.atom [59049, 0, 328050, 0, 761805, 0, 955800, 0,
    700290, 0, 304300, 0, 77810, 0, 11800, 0, 1045, 0, 50, 0, 1] []) (.mul (.atom [-120] []) (.atom
    nTV3_05 eTV3_05))) (.mul (.atom [-4860, 0, -10800, 0, -7080, 0, -1200, 0, -60] []) (.atom nCA_03
    eCA_03))) (.mul (.atom [-540, 0, -600, 0, -60] []) (.pow (.atom nCA_02 eCA_02) 2)))

@[tmio M, powerlib_domain] theorem T3_05_val {s : ℝ} (hs : 0 < s) :
    T3_05 s = TV3_05 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_05_val (by decide +kernel)
  simp only [cT3_05_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, Sa2_a2_l0_05, Sa3_l0_l0_05, Sl0_l0_l0_l0_l0_05, T3_05, TV3_05]
  linear_combination (1 / 120 : ℝ) * h

/-- The certificate expression of `T3_12_val`. -/
def cT3_12_val : PExpr := (.add (.atom [-729, 0, -2430, 0, -2943, 0, -1540, 0, -327, 0, -30, 0, -1]
    []) (.mul (.atom [-2] []) (.atom nTV3_12 eTV3_12)))


end BautinW2
end VSM
end powerlib.GFM.Line
