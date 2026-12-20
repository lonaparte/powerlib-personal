import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT3Row3

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT3Row4`

Part `TruncationCertificatesT3Row4` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T3_40_val` — `T3_40 s = TV3_40 s`
* `cT3_41_val` — The certificate expression of `T3_41_val`.
* `T3_41_val` — `T3_41 s = TV3_41 s`
* `cT3_50_val` — The certificate expression of `T3_50_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T3_40_val {s : ℝ} (hs : 0 < s) :
    T3_40 s = TV3_40 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_40_val (by decide +kernel)
  simp only [cT3_40_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, Sa2_l0_l0_40, T3_40, TV3_40]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_41_val`. -/
def cT3_41_val : PExpr := (.add (.add (.add (.add (.add (.atom [59049, 0, 328050, 0, 761805, 0,
    955800, 0, 700290, 0, 304300, 0, 77810, 0, 11800, 0, 1045, 0, 50, 0, 1] []) (.mul (.atom [-24]
    []) (.atom nTV3_41 eTV3_41))) (.mul (.atom [-1944, 0, -4320, 0, -2832, 0, -480, 0, -24] [])
    (.atom nCA_30 eCA_30))) (.mul (.atom [-972, 0, -2160, 0, -1416, 0, -240, 0, -12] []) (.atom
    nCA_21 eCA_21))) (.mul (.atom [-108, 0, -120, 0, -12] []) (.pow (.atom nCA_20 eCA_20) 2))) (.mul
    (.mul (.atom [-216, 0, -240, 0, -24] []) (.atom nCA_11 eCA_11)) (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem T3_41_val {s : ℝ} (hs : 0 < s) :
    T3_41 s = TV3_41 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_41_val (by decide +kernel)
  simp only [cT3_41_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, CA_21, CA_30, Sa2_a2_l0_41, Sa3_l0_l0_41, Sl0_l0_l0_l0_l0_41, T3_41,
    TV3_41]
  linear_combination (1 / 24 : ℝ) * h

/-- The certificate expression of `T3_50_val`. -/
def cT3_50_val : PExpr := (.add (.add (.add (.atom [59049, 0, 328050, 0, 761805, 0, 955800, 0,
    700290, 0, 304300, 0, 77810, 0, 11800, 0, 1045, 0, 50, 0, 1] []) (.mul (.atom [-120] []) (.atom
    nTV3_50 eTV3_50))) (.mul (.atom [-4860, 0, -10800, 0, -7080, 0, -1200, 0, -60] []) (.atom nCA_30
    eCA_30))) (.mul (.atom [-540, 0, -600, 0, -60] []) (.pow (.atom nCA_20 eCA_20) 2)))


end BautinW2
end VSM
end powerlib.GFM.Line
