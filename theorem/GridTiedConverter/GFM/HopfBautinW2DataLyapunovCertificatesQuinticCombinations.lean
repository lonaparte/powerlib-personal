import theorem.GridTiedConverter.GFM.HopfBautinW2DataLyapunovCertificatesQuintic

/-! # The Hopf boundary line `w = 2`, part `LyapunovCertificatesQuinticCombinations`

Part `LyapunovCertificatesQuinticCombinations` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `cjet_e50` — The certificate expression of `jet_e50`.
* `jet_e50` — `(jet s).e50 1 = LY_e50 s`
* `cjet_e41` — The certificate expression of `jet_e41`.
* `jet_e41` — `(jet s).e41 1 = LY_e41 s`
* `cjet_e32` — The certificate expression of `jet_e32`.
* `jet_e32` — `(jet s).e32 1 = LY_e32 s`
* `cjet_e23` — The certificate expression of `jet_e23`.
* `jet_e23` — `(jet s).e23 1 = LY_e23 s`
* `cjet_e14` — The certificate expression of `jet_e14`.
* `jet_e14` — `(jet s).e14 1 = LY_e14 s`
* `cjet_e05` — The certificate expression of `jet_e05`.
* `jet_e05` — `(jet s).e05 1 = LY_e05 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `jet_e50`. -/
def cjet_e50 : PExpr := (.add (.add (.add (.mul (.atom [3] []) (.atom nLY_r41 eLY_r41)) (.mul (.atom
    [2] []) (.atom nLY_r23 eLY_r23))) (.mul (.atom [8] []) (.atom nLY_r05 eLY_r05))) (.mul (.atom
    [-15] []) (.atom nLY_e50 eLY_e50)))

@[tmio M, powerlib_domain] theorem jet_e50 {s : ℝ} (hs : 0 < s) :
    (jet s).e50 1 = LY_e50 s := by
  rw [Jet5.e50, jet_r41 hs, jet_r23 hs, jet_r05 hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_e50 (by decide +kernel)
  simp only [cjet_e50, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [LY_e50, LY_r05, LY_r23, LY_r41]
  linear_combination (1 / 15 : ℝ) * h

/-- The certificate expression of `jet_e41`. -/
def cjet_e41 : PExpr := (.add (.mul (.atom [-1] []) (.atom nLY_r50 eLY_r50)) (.mul (.atom [-1] [])
    (.atom nLY_e41 eLY_e41)))

@[tmio M, powerlib_domain] theorem jet_e41 {s : ℝ} (hs : 0 < s) :
    (jet s).e41 1 = LY_e41 s := by
  rw [Jet5.e41, jet_r50 hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_e41 (by decide +kernel)
  simp only [cjet_e41, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [LY_e41, LY_r50]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_e32`. -/
def cjet_e32 : PExpr := (.add (.add (.mul (.atom [1] []) (.atom nLY_r23 eLY_r23)) (.mul (.atom [4]
    []) (.atom nLY_r05 eLY_r05))) (.mul (.atom [-3] []) (.atom nLY_e32 eLY_e32)))

@[tmio M, powerlib_domain] theorem jet_e32 {s : ℝ} (hs : 0 < s) :
    (jet s).e32 1 = LY_e32 s := by
  rw [Jet5.e32, jet_r23 hs, jet_r05 hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_e32 (by decide +kernel)
  simp only [cjet_e32, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [LY_e32, LY_r05, LY_r23]
  linear_combination (1 / 3 : ℝ) * h

/-- The certificate expression of `jet_e23`. -/
def cjet_e23 : PExpr := (.add (.add (.mul (.atom [-4] []) (.atom nLY_r50 eLY_r50)) (.mul (.atom [-1]
    []) (.atom nLY_r32 eLY_r32))) (.mul (.atom [-3] []) (.atom nLY_e23 eLY_e23)))

@[tmio M, powerlib_domain] theorem jet_e23 {s : ℝ} (hs : 0 < s) :
    (jet s).e23 1 = LY_e23 s := by
  rw [Jet5.e23, jet_r50 hs, jet_r32 hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_e23 (by decide +kernel)
  simp only [cjet_e23, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [LY_e23, LY_r32, LY_r50]
  linear_combination (1 / 3 : ℝ) * h

/-- The certificate expression of `jet_e14`. -/
def cjet_e14 : PExpr := (.add (.mul (.atom [1] []) (.atom nLY_r05 eLY_r05)) (.mul (.atom [-1] [])
    (.atom nLY_e14 eLY_e14)))

@[tmio M, powerlib_domain] theorem jet_e14 {s : ℝ} (hs : 0 < s) :
    (jet s).e14 1 = LY_e14 s := by
  rw [Jet5.e14, jet_r05 hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_e14 (by decide +kernel)
  simp only [cjet_e14, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [LY_e14, LY_r05]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_e05`. -/
def cjet_e05 : PExpr := (.add (.add (.add (.mul (.atom [-8] []) (.atom nLY_r50 eLY_r50)) (.mul
    (.atom [-2] []) (.atom nLY_r32 eLY_r32))) (.mul (.atom [-3] []) (.atom nLY_r14 eLY_r14))) (.mul
    (.atom [-15] []) (.atom nLY_e05 eLY_e05)))

@[tmio M, powerlib_domain] theorem jet_e05 {s : ℝ} (hs : 0 < s) :
    (jet s).e05 1 = LY_e05 s := by
  rw [Jet5.e05, jet_r50 hs, jet_r32 hs, jet_r14 hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_e05 (by decide +kernel)
  simp only [cjet_e05, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [LY_e05, LY_r14, LY_r32, LY_r50]
  linear_combination (1 / 15 : ℝ) * h

end BautinW2
end VSM
end powerlib.GFM.Line
