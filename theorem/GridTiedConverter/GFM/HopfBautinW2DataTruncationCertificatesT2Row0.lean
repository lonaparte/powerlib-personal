import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT1

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT2Row0`

Part `TruncationCertificatesT2Row0` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T2_02_val` — `T2_02 s = TV2_02 s`
* `cT2_03_val` — The certificate expression of `T2_03_val`.
* `T2_03_val` — `T2_03 s = TV2_03 s`
* `cT2_04_val` — The certificate expression of `T2_04_val`.
* `T2_04_val` — `T2_04 s = TV2_04 s`
* `cT2_05_val` — The certificate expression of `T2_05_val`.
* `T2_05_val` — `T2_05 s = TV2_05 s`
* `cT2_11_val` — The certificate expression of `T2_11_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T2_02_val {s : ℝ} (hs : 0 < s) :
    T2_02 s = TV2_02 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_02_val (by decide +kernel)
  simp only [cT2_02_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_02, T2_02, TV2_02]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T2_03_val`. -/
def cT2_03_val : PExpr := (.add (.mul (.atom [-1] []) (.atom nTV2_03 eTV2_03)) (.mul (.atom [-9, 0,
    -10, 0, -1] []) (.atom nCA_02 eCA_02)))

@[tmio M, powerlib_domain] theorem T2_03_val {s : ℝ} (hs : 0 < s) :
    T2_03 s = TV2_03 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_03_val (by decide +kernel)
  simp only [cT2_03_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, Sa2_l0_03, T2_03, TV2_03]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T2_04_val`. -/
def cT2_04_val : PExpr := (.add (.add (.add (.atom [6561, 0, 29160, 0, 51516, 0, 45720, 0, 21286, 0,
    5080, 0, 636, 0, 40, 0, 1] []) (.mul (.atom [-24] []) (.atom nTV2_04 eTV2_04))) (.mul (.atom
    [-216, 0, -240, 0, -24] []) (.atom nCA_03 eCA_03))) (.mul (.atom [-12] []) (.pow (.atom nCA_02
    eCA_02) 2)))

@[tmio M, powerlib_domain] theorem T2_04_val {s : ℝ} (hs : 0 < s) :
    T2_04 s = TV2_04 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_04_val (by decide +kernel)
  simp only [cT2_04_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, Sa2_a2_04, Sa3_l0_04, Sl0_l0_l0_l0_04, T2_04, TV2_04]
  linear_combination (1 / 24 : ℝ) * h

/-- The certificate expression of `T2_05_val`. -/
def cT2_05_val : PExpr := (.add (.add (.add (.mul (.atom [-6] []) (.atom nTV2_05 eTV2_05)) (.mul
    (.atom [-54, 0, -60, 0, -6] []) (.atom nCA_04 eCA_04))) (.mul (.atom [729, 0, 2430, 0, 2943, 0,
    1540, 0, 327, 0, 30, 0, 1] []) (.atom nCA_02 eCA_02))) (.mul (.mul (.atom [-6] []) (.atom nCA_02
    eCA_02)) (.atom nCA_03 eCA_03)))

@[tmio M, powerlib_domain] theorem T2_05_val {s : ℝ} (hs : 0 < s) :
    T2_05 s = TV2_05 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_05_val (by decide +kernel)
  simp only [cT2_05_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_04, Sa2_a3_05, Sa2_l0_l0_l0_05, Sa4_l0_05, T2_05, TV2_05]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T2_11_val`. -/
def cT2_11_val : PExpr := (.add (.atom [-81, 0, -180, 0, -118, 0, -20, 0, -1] []) (.mul (.atom [-1]
    []) (.atom nTV2_11 eTV2_11)))


end BautinW2
end VSM
end powerlib.GFM.Line
