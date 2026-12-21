import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT1

/-! # The line `w = 3` of the zero-current Hopf boundary, part `TruncationCertificatesT2Row0`

Part `TruncationCertificatesT2Row0` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `cT2_02_val` — The certificate expression of `T2_02_val`.
* `T2_02_val` — `T2_02 s = TV2_02 s`
* `cT2_03_val` — The certificate expression of `T2_03_val`.
* `T2_03_val` — `T2_03 s = TV2_03 s`
* `cT2_04_val` — The certificate expression of `T2_04_val`.
* `T2_04_val` — `T2_04 s = TV2_04 s`
* `cT2_05_val` — The certificate expression of `T2_05_val`.
* `T2_05_val` — `T2_05 s = TV2_05 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `T2_02_val`. -/
def cT2_02_val : PExpr := (.add (.atom [-4096, 0, -2560, 0, -528, 0, -40, 0, -1] []) (.mul (.atom
    [-2] []) (.atom nTV2_02 eTV2_02)))

@[tmio M, powerlib_domain] theorem T2_02_val {s : ℝ} (hs : 0 < s) :
    T2_02 s = TV2_02 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_02_val (by decide +kernel)
  simp only [cT2_02_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_02, T2_02, TV2_02]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T2_03_val`. -/
def cT2_03_val : PExpr := (.add (.mul (.atom [-1] []) (.atom nTV2_03 eTV2_03)) (.mul (.atom [-64, 0,
    -20, 0, -1] []) (.atom nCA_02 eCA_02)))

@[tmio M, powerlib_domain] theorem T2_03_val {s : ℝ} (hs : 0 < s) :
    T2_03 s = TV2_03 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_03_val (by decide +kernel)
  simp only [cT2_03_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, Sa2_l0_03, T2_03, TV2_03]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T2_04_val`. -/
def cT2_04_val : PExpr := (.add (.add (.add (.atom [16777216, 0, 20971520, 0, 10878976, 0, 3031040,
    0, 491776, 0, 47360, 0, 2656, 0, 80, 0, 1] []) (.mul (.atom [-24] []) (.atom nTV2_04 eTV2_04)))
    (.mul (.atom [-1536, 0, -480, 0, -24] []) (.atom nCA_03 eCA_03))) (.mul (.atom [-12] []) (.pow
    (.atom nCA_02 eCA_02) 2)))

@[tmio M, powerlib_domain] theorem T2_04_val {s : ℝ} (hs : 0 < s) :
    T2_04 s = TV2_04 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_04_val (by decide +kernel)
  simp only [cT2_04_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, Sa2_a2_04, Sa3_l0_04, Sl0_l0_l0_l0_04, T2_04, TV2_04]
  linear_combination (1 / 24 : ℝ) * h

/-- The certificate expression of `T2_05_val`. -/
def cT2_05_val : PExpr := (.add (.add (.add (.mul (.atom [-6] []) (.atom nTV2_05 eTV2_05)) (.mul
    (.atom [-384, 0, -120, 0, -6] []) (.atom nCA_04 eCA_04))) (.mul (.atom [262144, 0, 245760, 0,
    89088, 0, 15680, 0, 1392, 0, 60, 0, 1] []) (.atom nCA_02 eCA_02))) (.mul (.mul (.atom [-6] [])
    (.atom nCA_02 eCA_02)) (.atom nCA_03 eCA_03)))

@[tmio M, powerlib_domain] theorem T2_05_val {s : ℝ} (hs : 0 < s) :
    T2_05 s = TV2_05 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_05_val (by decide +kernel)
  simp only [cT2_05_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_04, Sa2_a3_05, Sa2_l0_l0_l0_05, Sa4_l0_05, T2_05, TV2_05]
  linear_combination (1 / 6 : ℝ) * h

end BautinW3
end VSM
end powerlib.GFM.Line
