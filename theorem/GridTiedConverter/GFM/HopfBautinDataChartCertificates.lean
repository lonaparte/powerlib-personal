import theorem.GridTiedConverter.GFM.HopfBautinDataDefinitions

/-! # The Bautin path of the four-state VSM: certificates `ChartCertificates`

Part `ChartCertificates` of the proof split of `theorem.GridTiedConverter.GFM.HopfBautinData`.
Sections: certificates. The data are exact rational functions of `s` (integer numerators over
products of powers of `bases`); the certificate modules prove the identities between them from
`Dynamics.PolyCertificate.PExpr` certificate expressions whose value the kernel evaluates
(`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinData`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinDataDefinitions`.

Results
* `PV0_0_eq` … `PV1_3_eq` (8 theorems; e.g. `PV0_0_eq`: `PV0_0` is `Re p_0 + Im p_0`.)
* `cDETV_eq` — The certificate expression of `DETV_eq`.
* `DETV_eq` — `PV0_0 s * PV1_1 s - PV0_1 s * PV1_0 s = DETV s`
* `cpiw1_0` … `cpiw2_1` (4 definitions; e.g. `cpiw1_0`: The certificate expression of `piw1_0`.)
* `piw1_0` … `piw2_1` (4 theorems; e.g. `piw1_0`:
  `PV0_2 s - PV0_0 s + PV0_1 s * s + (4 * PV0_1 s) / (s) = 0`)
* `cCA_20_eq` … `cCA_04_eq` (12 definitions; e.g. `cCA_20_eq`: The certificate expression of
  `CA_20_eq`.)
* `CA_20_eq` … `CA_04_eq` (12 theorems; e.g. `CA_20_eq`: `CA_20 s = -CM1_20 s - 2 / s * CM2_20 s`)

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinData`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.HopfBautinDataDefinitions`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace Bautin
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-! ## Certificates -/

/-- `PV0_0` is `Re p_0 + Im p_0`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem PV0_0_eq {s : ℝ} (hs : 0 < s) :
    PV0_0 s = (bautinPathP s 0).re + (bautinPathP s 0).im := by
  have h1 : bautinDen1 s ≠ 0 := by unfold bautinDen1; positivity
  have h4 : s ^ 2 + 4 ≠ 0 := by positivity
  simp only [PV0_0, nPV0_0, ePV0_0, zeval, bval, bases]
  simp only [bautinPathP, bautinDen1] at h1 ⊢
  simp [-Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_neg,
    -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  field_simp
  ring

/-- `PV1_0` is `Re p_0 − Im p_0`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem PV1_0_eq {s : ℝ} (hs : 0 < s) :
    PV1_0 s = (bautinPathP s 0).re - (bautinPathP s 0).im := by
  have h1 : bautinDen1 s ≠ 0 := by unfold bautinDen1; positivity
  have h4 : s ^ 2 + 4 ≠ 0 := by positivity
  simp only [PV1_0, nPV1_0, ePV1_0, zeval, bval, bases]
  simp only [bautinPathP, bautinDen1] at h1 ⊢
  simp [-Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_neg,
    -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  field_simp
  ring

/-- `PV0_1` is `Re p_1 + Im p_1`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem PV0_1_eq {s : ℝ} (hs : 0 < s) :
    PV0_1 s = (bautinPathP s 1).re + (bautinPathP s 1).im := by
  have h1 : bautinDen1 s ≠ 0 := by unfold bautinDen1; positivity
  have h4 : s ^ 2 + 4 ≠ 0 := by positivity
  simp only [PV0_1, nPV0_1, ePV0_1, zeval, bval, bases]
  simp only [bautinPathP, bautinDen1] at h1 ⊢
  simp [-Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_neg,
    -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  field_simp
  ring

/-- `PV1_1` is `Re p_1 − Im p_1`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem PV1_1_eq {s : ℝ} (hs : 0 < s) :
    PV1_1 s = (bautinPathP s 1).re - (bautinPathP s 1).im := by
  have h1 : bautinDen1 s ≠ 0 := by unfold bautinDen1; positivity
  have h4 : s ^ 2 + 4 ≠ 0 := by positivity
  simp only [PV1_1, nPV1_1, ePV1_1, zeval, bval, bases]
  simp only [bautinPathP, bautinDen1] at h1 ⊢
  simp [-Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_neg,
    -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  field_simp
  ring

/-- `PV0_2` is `Re p_2 + Im p_2`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem PV0_2_eq {s : ℝ} (hs : 0 < s) :
    PV0_2 s = (bautinPathP s 2).re + (bautinPathP s 2).im := by
  have h1 : bautinDen1 s ≠ 0 := by unfold bautinDen1; positivity
  have h4 : s ^ 2 + 4 ≠ 0 := by positivity
  simp only [PV0_2, nPV0_2, ePV0_2, zeval, bval, bases]
  simp only [bautinPathP, bautinDen1] at h1 ⊢
  simp [-Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_neg,
    -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  field_simp
  ring

/-- `PV1_2` is `Re p_2 − Im p_2`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem PV1_2_eq {s : ℝ} (hs : 0 < s) :
    PV1_2 s = (bautinPathP s 2).re - (bautinPathP s 2).im := by
  have h1 : bautinDen1 s ≠ 0 := by unfold bautinDen1; positivity
  have h4 : s ^ 2 + 4 ≠ 0 := by positivity
  simp only [PV1_2, nPV1_2, ePV1_2, zeval, bval, bases]
  simp only [bautinPathP, bautinDen1] at h1 ⊢
  simp [-Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_neg,
    -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  field_simp
  ring

/-- `PV0_3` is `Re p_3 + Im p_3`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem PV0_3_eq {s : ℝ} (hs : 0 < s) :
    PV0_3 s = (bautinPathP s 3).re + (bautinPathP s 3).im := by
  have h1 : bautinDen1 s ≠ 0 := by unfold bautinDen1; positivity
  have h4 : s ^ 2 + 4 ≠ 0 := by positivity
  simp only [PV0_3, nPV0_3, ePV0_3, zeval, bval, bases]
  simp only [bautinPathP, bautinDen1] at h1 ⊢
  simp [-Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_neg,
    -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  field_simp
  ring

/-- `PV1_3` is `Re p_3 − Im p_3`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem PV1_3_eq {s : ℝ} (hs : 0 < s) :
    PV1_3 s = (bautinPathP s 3).re - (bautinPathP s 3).im := by
  have h1 : bautinDen1 s ≠ 0 := by unfold bautinDen1; positivity
  have h4 : s ^ 2 + 4 ≠ 0 := by positivity
  simp only [PV1_3, nPV1_3, ePV1_3, zeval, bval, bases]
  simp only [bautinPathP, bautinDen1] at h1 ⊢
  simp [-Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow, -Complex.ofReal_neg,
    -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  field_simp
  ring

/-- The certificate expression of `DETV_eq`. -/
def cDETV_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nPV1_0
    ePV1_0)) (.mul (.mul (.atom [1] []) (.atom nPV0_0 ePV0_0)) (.atom nPV1_1 ePV1_1))) (.mul (.atom
    [-1] []) (.atom nDETV eDETV)))

@[tmio M, powerlib_domain] theorem DETV_eq {s : ℝ} (hs : 0 < s) :
    PV0_0 s * PV1_1 s - PV0_1 s * PV1_0 s = DETV s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cDETV_eq (by decide +kernel)
  simp only [cDETV_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [DETV, PV0_0, PV0_1, PV1_0, PV1_1]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `piw1_0`. -/
def cpiw1_0 : PExpr := (.add (.add (.add (.mul (.atom [1] []) (.atom nPV0_2 ePV0_2)) (.mul (.atom
    [0, 1] []) (.atom nPV0_1 ePV0_1))) (.mul (.atom [4] [0, 0, 0, 1]) (.atom nPV0_1 ePV0_1))) (.mul
    (.atom [-1] []) (.atom nPV0_0 ePV0_0)))

@[tmio M, powerlib_domain] theorem piw1_0 {s : ℝ} (hs : 0 < s) :
    PV0_2 s - PV0_0 s + PV0_1 s * s + (4 * PV0_1 s) / (s) = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cpiw1_0 (by decide +kernel)
  simp only [cpiw1_0, PExpr.val, zeval, bval_nil_right, div_one, bval_s] at h
  push_cast at h
  simp only [PV0_0, PV0_1, PV0_2]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `piw1_1`. -/
def cpiw1_1 : PExpr := (.add (.add (.add (.mul (.atom [1] []) (.atom nPV1_2 ePV1_2)) (.mul (.atom
    [0, 1] []) (.atom nPV1_1 ePV1_1))) (.mul (.atom [4] [0, 0, 0, 1]) (.atom nPV1_1 ePV1_1))) (.mul
    (.atom [-1] []) (.atom nPV1_0 ePV1_0)))

@[tmio M, powerlib_domain] theorem piw1_1 {s : ℝ} (hs : 0 < s) :
    PV1_2 s - PV1_0 s + PV1_1 s * s + (4 * PV1_1 s) / (s) = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cpiw1_1 (by decide +kernel)
  simp only [cpiw1_1, PExpr.val, zeval, bval_nil_right, div_one, bval_s] at h
  push_cast at h
  simp only [PV1_0, PV1_1, PV1_2]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `piw2_0`. -/
def cpiw2_0 : PExpr := (.add (.add (.add (.mul (.atom [1] []) (.atom nPV0_3 ePV0_3)) (.mul (.atom
    [1] []) (.atom nPV0_1 ePV0_1))) (.mul (.atom [4] [0, 0, 0, 2]) (.atom nPV0_1 ePV0_1))) (.mul
    (.atom [-2] [0, 0, 0, 1]) (.atom nPV0_0 ePV0_0)))

@[tmio M, powerlib_domain] theorem piw2_0 {s : ℝ} (hs : 0 < s) :
    PV0_1 s + PV0_3 s + (-2 * PV0_0 s) / (s) + (4 * PV0_1 s) / (s ^ 2) = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cpiw2_0 (by decide +kernel)
  simp only [cpiw2_0, PExpr.val, zeval, bval_nil_right, div_one, bval_s] at h
  push_cast at h
  simp only [PV0_0, PV0_1, PV0_3]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `piw2_1`. -/
def cpiw2_1 : PExpr := (.add (.add (.add (.mul (.atom [1] []) (.atom nPV1_3 ePV1_3)) (.mul (.atom
    [1] []) (.atom nPV1_1 ePV1_1))) (.mul (.atom [4] [0, 0, 0, 2]) (.atom nPV1_1 ePV1_1))) (.mul
    (.atom [-2] [0, 0, 0, 1]) (.atom nPV1_0 ePV1_0)))

@[tmio M, powerlib_domain] theorem piw2_1 {s : ℝ} (hs : 0 < s) :
    PV1_1 s + PV1_3 s + (-2 * PV1_0 s) / (s) + (4 * PV1_1 s) / (s ^ 2) = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cpiw2_1 (by decide +kernel)
  simp only [cpiw2_1, PExpr.val, zeval, bval_nil_right, div_one, bval_s] at h
  push_cast at h
  simp only [PV1_0, PV1_1, PV1_3]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_20_eq`. -/
def cCA_20_eq : PExpr := (.add (.add (.mul (.atom [2] [0, 0, 0, 1]) (.atom nCM2_20 eCM2_20)) (.mul
    (.atom [1] []) (.atom nCM1_20 eCM1_20))) (.mul (.atom [1] []) (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem CA_20_eq {s : ℝ} (hs : 0 < s) :
    CA_20 s = -CM1_20 s - 2 / s * CM2_20 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_20_eq (by decide +kernel)
  simp only [cCA_20_eq, PExpr.val, zeval, bval_nil_right, div_one, bval_s] at h
  push_cast at h
  simp only [CA_20, CM1_20, CM2_20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_11_eq`. -/
def cCA_11_eq : PExpr := (.add (.add (.mul (.atom [2] [0, 0, 0, 1]) (.atom nCM2_11 eCM2_11)) (.mul
    (.atom [1] []) (.atom nCM1_11 eCM1_11))) (.mul (.atom [1] []) (.atom nCA_11 eCA_11)))

@[tmio M, powerlib_domain] theorem CA_11_eq {s : ℝ} (hs : 0 < s) :
    CA_11 s = -CM1_11 s - 2 / s * CM2_11 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_11_eq (by decide +kernel)
  simp only [cCA_11_eq, PExpr.val, zeval, bval_nil_right, div_one, bval_s] at h
  push_cast at h
  simp only [CA_11, CM1_11, CM2_11]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_02_eq`. -/
def cCA_02_eq : PExpr := (.add (.add (.mul (.atom [2] [0, 0, 0, 1]) (.atom nCM2_02 eCM2_02)) (.mul
    (.atom [1] []) (.atom nCM1_02 eCM1_02))) (.mul (.atom [1] []) (.atom nCA_02 eCA_02)))

@[tmio M, powerlib_domain] theorem CA_02_eq {s : ℝ} (hs : 0 < s) :
    CA_02 s = -CM1_02 s - 2 / s * CM2_02 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_02_eq (by decide +kernel)
  simp only [cCA_02_eq, PExpr.val, zeval, bval_nil_right, div_one, bval_s] at h
  push_cast at h
  simp only [CA_02, CM1_02, CM2_02]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_30_eq`. -/
def cCA_30_eq : PExpr := (.add (.add (.mul (.atom [2] [0, 0, 0, 1]) (.atom nCM2_30 eCM2_30)) (.mul
    (.atom [1] []) (.atom nCM1_30 eCM1_30))) (.mul (.atom [1] []) (.atom nCA_30 eCA_30)))

@[tmio M, powerlib_domain] theorem CA_30_eq {s : ℝ} (hs : 0 < s) :
    CA_30 s = -CM1_30 s - 2 / s * CM2_30 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_30_eq (by decide +kernel)
  simp only [cCA_30_eq, PExpr.val, zeval, bval_nil_right, div_one, bval_s] at h
  push_cast at h
  simp only [CA_30, CM1_30, CM2_30]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_21_eq`. -/
def cCA_21_eq : PExpr := (.add (.add (.mul (.atom [2] [0, 0, 0, 1]) (.atom nCM2_21 eCM2_21)) (.mul
    (.atom [1] []) (.atom nCM1_21 eCM1_21))) (.mul (.atom [1] []) (.atom nCA_21 eCA_21)))

@[tmio M, powerlib_domain] theorem CA_21_eq {s : ℝ} (hs : 0 < s) :
    CA_21 s = -CM1_21 s - 2 / s * CM2_21 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_21_eq (by decide +kernel)
  simp only [cCA_21_eq, PExpr.val, zeval, bval_nil_right, div_one, bval_s] at h
  push_cast at h
  simp only [CA_21, CM1_21, CM2_21]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_12_eq`. -/
def cCA_12_eq : PExpr := (.add (.add (.mul (.atom [2] [0, 0, 0, 1]) (.atom nCM2_12 eCM2_12)) (.mul
    (.atom [1] []) (.atom nCM1_12 eCM1_12))) (.mul (.atom [1] []) (.atom nCA_12 eCA_12)))

@[tmio M, powerlib_domain] theorem CA_12_eq {s : ℝ} (hs : 0 < s) :
    CA_12 s = -CM1_12 s - 2 / s * CM2_12 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_12_eq (by decide +kernel)
  simp only [cCA_12_eq, PExpr.val, zeval, bval_nil_right, div_one, bval_s] at h
  push_cast at h
  simp only [CA_12, CM1_12, CM2_12]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_03_eq`. -/
def cCA_03_eq : PExpr := (.add (.add (.mul (.atom [2] [0, 0, 0, 1]) (.atom nCM2_03 eCM2_03)) (.mul
    (.atom [1] []) (.atom nCM1_03 eCM1_03))) (.mul (.atom [1] []) (.atom nCA_03 eCA_03)))

@[tmio M, powerlib_domain] theorem CA_03_eq {s : ℝ} (hs : 0 < s) :
    CA_03 s = -CM1_03 s - 2 / s * CM2_03 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_03_eq (by decide +kernel)
  simp only [cCA_03_eq, PExpr.val, zeval, bval_nil_right, div_one, bval_s] at h
  push_cast at h
  simp only [CA_03, CM1_03, CM2_03]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_40_eq`. -/
def cCA_40_eq : PExpr := (.add (.add (.mul (.atom [2] [0, 0, 0, 1]) (.atom nCM2_40 eCM2_40)) (.mul
    (.atom [1] []) (.atom nCM1_40 eCM1_40))) (.mul (.atom [1] []) (.atom nCA_40 eCA_40)))

@[tmio M, powerlib_domain] theorem CA_40_eq {s : ℝ} (hs : 0 < s) :
    CA_40 s = -CM1_40 s - 2 / s * CM2_40 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_40_eq (by decide +kernel)
  simp only [cCA_40_eq, PExpr.val, zeval, bval_nil_right, div_one, bval_s] at h
  push_cast at h
  simp only [CA_40, CM1_40, CM2_40]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_31_eq`. -/
def cCA_31_eq : PExpr := (.add (.add (.mul (.atom [2] [0, 0, 0, 1]) (.atom nCM2_31 eCM2_31)) (.mul
    (.atom [1] []) (.atom nCM1_31 eCM1_31))) (.mul (.atom [1] []) (.atom nCA_31 eCA_31)))

@[tmio M, powerlib_domain] theorem CA_31_eq {s : ℝ} (hs : 0 < s) :
    CA_31 s = -CM1_31 s - 2 / s * CM2_31 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_31_eq (by decide +kernel)
  simp only [cCA_31_eq, PExpr.val, zeval, bval_nil_right, div_one, bval_s] at h
  push_cast at h
  simp only [CA_31, CM1_31, CM2_31]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_22_eq`. -/
def cCA_22_eq : PExpr := (.add (.add (.mul (.atom [2] [0, 0, 0, 1]) (.atom nCM2_22 eCM2_22)) (.mul
    (.atom [1] []) (.atom nCM1_22 eCM1_22))) (.mul (.atom [1] []) (.atom nCA_22 eCA_22)))

@[tmio M, powerlib_domain] theorem CA_22_eq {s : ℝ} (hs : 0 < s) :
    CA_22 s = -CM1_22 s - 2 / s * CM2_22 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_22_eq (by decide +kernel)
  simp only [cCA_22_eq, PExpr.val, zeval, bval_nil_right, div_one, bval_s] at h
  push_cast at h
  simp only [CA_22, CM1_22, CM2_22]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_13_eq`. -/
def cCA_13_eq : PExpr := (.add (.add (.mul (.atom [2] [0, 0, 0, 1]) (.atom nCM2_13 eCM2_13)) (.mul
    (.atom [1] []) (.atom nCM1_13 eCM1_13))) (.mul (.atom [1] []) (.atom nCA_13 eCA_13)))

@[tmio M, powerlib_domain] theorem CA_13_eq {s : ℝ} (hs : 0 < s) :
    CA_13 s = -CM1_13 s - 2 / s * CM2_13 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_13_eq (by decide +kernel)
  simp only [cCA_13_eq, PExpr.val, zeval, bval_nil_right, div_one, bval_s] at h
  push_cast at h
  simp only [CA_13, CM1_13, CM2_13]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_04_eq`. -/
def cCA_04_eq : PExpr := (.add (.add (.mul (.atom [2] [0, 0, 0, 1]) (.atom nCM2_04 eCM2_04)) (.mul
    (.atom [1] []) (.atom nCM1_04 eCM1_04))) (.mul (.atom [1] []) (.atom nCA_04 eCA_04)))

@[tmio M, powerlib_domain] theorem CA_04_eq {s : ℝ} (hs : 0 < s) :
    CA_04 s = -CM1_04 s - 2 / s * CM2_04 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_04_eq (by decide +kernel)
  simp only [cCA_04_eq, PExpr.val, zeval, bval_nil_right, div_one, bval_s] at h
  push_cast at h
  simp only [CA_04, CM1_04, CM2_04]
  linear_combination (1 / 1 : ℝ) * h


end Bautin
end VSM
end powerlib.GFM.Line
