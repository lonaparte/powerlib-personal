import theorem.GridTiedConverter.GFM.HopfBautinW2DataHomological

/-! # The line `w = 2` of the zero-current Hopf boundary: certificates `ChartCertificates`

Part `ChartCertificates` of the proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`.
Sections: certificates. The data are exact rational functions of `s` (integer numerators over
products of powers of `bases`); the certificate modules prove the identities between them from
`Dynamics.PolyCertificate.PExpr` certificate expressions whose value the kernel evaluates
(`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `PV0_0_eq` … `PV1_3_eq` (8 theorems; e.g. `PV0_0_eq`: `PV0_0` is `Re p_0 + Im p_0`.)
* `cDETV_eq` — The certificate expression of `DETV_eq`.
* `DETV_eq` — `PV0_0 s * PV1_1 s - PV0_1 s * PV1_0 s = DETV s`
* `cpiw1_0` … `cpiw2_1` (4 definitions; e.g. `cpiw1_0`: The certificate expression of `piw1_0`.)
* `piw1_0` … `piw2_1` (4 theorems; e.g. `piw1_0`: `PV0_2 s + PV0_0 s * W10 s + PV0_1 s * W11 s = 0`)
* `cCA_20_eq` … `cCA_04_eq` (12 definitions; e.g. `cCA_20_eq`: The certificate expression of
  `CA_20_eq`.)
* `CA_20_eq` … `CA_04_eq` (12 theorems; e.g. `CA_20_eq`:
  `CA_20 s = W10 s * CM1_20 s + W20 s * CM2_20 s`)
* `KA_eq` — The closed form of `KA`.
* `W10_eq` … `W21_eq` (4 theorems; e.g. `W10_eq`: The closed form of `W10`.)
* `A10_eq` — The closed form of `A10`.
* `A11_eq` — The closed form of `A11`.
* `cT1_02_val` — The certificate expression of `T1_02_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-! ## Certificates -/

/-- `PV0_0` is `Re p_0 + Im p_0`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem PV0_0_eq {s : ℝ} (hs : 0 < s) :
    PV0_0 s = (bautinSurfP s 2 0).re + (bautinSurfP s 2 0).im := by
  have hD : bautinSurfDen s 2 ≠ 0 := by unfold bautinSurfDen; positivity
  rw [PV0_0, div_eq_iff (bval_ne_zero (bases_ne_zero hs) _)]
  simp only [nPV0_0, ePV0_0, zeval, bval, bases]
  simp [bautinSurfP, -Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow,
    -Complex.ofReal_neg, -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  field_simp
  unfold bautinSurfDen
  ring

/-- `PV1_0` is `Re p_0 − Im p_0`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem PV1_0_eq {s : ℝ} (hs : 0 < s) :
    PV1_0 s = (bautinSurfP s 2 0).re - (bautinSurfP s 2 0).im := by
  have hD : bautinSurfDen s 2 ≠ 0 := by unfold bautinSurfDen; positivity
  rw [PV1_0, div_eq_iff (bval_ne_zero (bases_ne_zero hs) _)]
  simp only [nPV1_0, ePV1_0, zeval, bval, bases]
  simp [bautinSurfP, -Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow,
    -Complex.ofReal_neg, -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  field_simp
  unfold bautinSurfDen
  ring

/-- `PV0_1` is `Re p_1 + Im p_1`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem PV0_1_eq {s : ℝ} (hs : 0 < s) :
    PV0_1 s = (bautinSurfP s 2 1).re + (bautinSurfP s 2 1).im := by
  have hD : bautinSurfDen s 2 ≠ 0 := by unfold bautinSurfDen; positivity
  rw [PV0_1, div_eq_iff (bval_ne_zero (bases_ne_zero hs) _)]
  simp only [nPV0_1, ePV0_1, zeval, bval, bases]
  simp [bautinSurfP, -Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow,
    -Complex.ofReal_neg, -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  field_simp
  unfold bautinSurfDen
  ring

/-- `PV1_1` is `Re p_1 − Im p_1`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem PV1_1_eq {s : ℝ} (hs : 0 < s) :
    PV1_1 s = (bautinSurfP s 2 1).re - (bautinSurfP s 2 1).im := by
  have hD : bautinSurfDen s 2 ≠ 0 := by unfold bautinSurfDen; positivity
  rw [PV1_1, div_eq_iff (bval_ne_zero (bases_ne_zero hs) _)]
  simp only [nPV1_1, ePV1_1, zeval, bval, bases]
  simp [bautinSurfP, -Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow,
    -Complex.ofReal_neg, -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  field_simp
  unfold bautinSurfDen
  ring

/-- `PV0_2` is `Re p_2 + Im p_2`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem PV0_2_eq {s : ℝ} (hs : 0 < s) :
    PV0_2 s = (bautinSurfP s 2 2).re + (bautinSurfP s 2 2).im := by
  have hD : bautinSurfDen s 2 ≠ 0 := by unfold bautinSurfDen; positivity
  rw [PV0_2, div_eq_iff (bval_ne_zero (bases_ne_zero hs) _)]
  simp only [nPV0_2, ePV0_2, zeval, bval, bases]
  simp [bautinSurfP, -Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow,
    -Complex.ofReal_neg, -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  field_simp
  unfold bautinSurfDen
  ring

/-- `PV1_2` is `Re p_2 − Im p_2`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem PV1_2_eq {s : ℝ} (hs : 0 < s) :
    PV1_2 s = (bautinSurfP s 2 2).re - (bautinSurfP s 2 2).im := by
  have hD : bautinSurfDen s 2 ≠ 0 := by unfold bautinSurfDen; positivity
  rw [PV1_2, div_eq_iff (bval_ne_zero (bases_ne_zero hs) _)]
  simp only [nPV1_2, ePV1_2, zeval, bval, bases]
  simp [bautinSurfP, -Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow,
    -Complex.ofReal_neg, -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  field_simp
  unfold bautinSurfDen
  ring

/-- `PV0_3` is `Re p_3 + Im p_3`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem PV0_3_eq {s : ℝ} (hs : 0 < s) :
    PV0_3 s = (bautinSurfP s 2 3).re + (bautinSurfP s 2 3).im := by
  have hD : bautinSurfDen s 2 ≠ 0 := by unfold bautinSurfDen; positivity
  rw [PV0_3, div_eq_iff (bval_ne_zero (bases_ne_zero hs) _)]
  simp only [nPV0_3, ePV0_3, zeval, bval, bases]
  simp [bautinSurfP, -Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow,
    -Complex.ofReal_neg, -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  field_simp
  unfold bautinSurfDen
  ring

/-- `PV1_3` is `Re p_3 − Im p_3`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem PV1_3_eq {s : ℝ} (hs : 0 < s) :
    PV1_3 s = (bautinSurfP s 2 3).re - (bautinSurfP s 2 3).im := by
  have hD : bautinSurfDen s 2 ≠ 0 := by unfold bautinSurfDen; positivity
  rw [PV1_3, div_eq_iff (bval_ne_zero (bases_ne_zero hs) _)]
  simp only [nPV1_3, ePV1_3, zeval, bval, bases]
  simp [bautinSurfP, -Complex.ofReal_mul, -Complex.ofReal_div, -Complex.ofReal_pow,
    -Complex.ofReal_neg, -Complex.ofReal_sub, -Complex.ofReal_add, -Complex.ofReal_inv]
  field_simp
  unfold bautinSurfDen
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
def cpiw1_0 : PExpr := (.add (.add (.mul (.atom [1] []) (.atom nPV0_2 ePV0_2)) (.mul (.mul (.atom
    [1] []) (.atom nPV0_1 ePV0_1)) (.atom nW11 eW11))) (.mul (.mul (.atom [1] []) (.atom nPV0_0
    ePV0_0)) (.atom nW10 eW10)))

@[tmio M, powerlib_domain] theorem piw1_0 {s : ℝ} (hs : 0 < s) :
    PV0_2 s + PV0_0 s * W10 s + PV0_1 s * W11 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cpiw1_0 (by decide +kernel)
  simp only [cpiw1_0, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [PV0_0, PV0_1, PV0_2, W10, W11]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `piw1_1`. -/
def cpiw1_1 : PExpr := (.add (.add (.mul (.atom [1] []) (.atom nPV1_2 ePV1_2)) (.mul (.mul (.atom
    [1] []) (.atom nPV1_1 ePV1_1)) (.atom nW11 eW11))) (.mul (.mul (.atom [1] []) (.atom nPV1_0
    ePV1_0)) (.atom nW10 eW10)))

@[tmio M, powerlib_domain] theorem piw1_1 {s : ℝ} (hs : 0 < s) :
    PV1_2 s + PV1_0 s * W10 s + PV1_1 s * W11 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cpiw1_1 (by decide +kernel)
  simp only [cpiw1_1, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [PV1_0, PV1_1, PV1_2, W10, W11]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `piw2_0`. -/
def cpiw2_0 : PExpr := (.add (.add (.mul (.atom [1] []) (.atom nPV0_3 ePV0_3)) (.mul (.mul (.atom
    [1] []) (.atom nPV0_1 ePV0_1)) (.atom nW21 eW21))) (.mul (.mul (.atom [1] []) (.atom nPV0_0
    ePV0_0)) (.atom nW20 eW20)))

@[tmio M, powerlib_domain] theorem piw2_0 {s : ℝ} (hs : 0 < s) :
    PV0_3 s + PV0_0 s * W20 s + PV0_1 s * W21 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cpiw2_0 (by decide +kernel)
  simp only [cpiw2_0, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [PV0_0, PV0_1, PV0_3, W20, W21]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `piw2_1`. -/
def cpiw2_1 : PExpr := (.add (.add (.mul (.atom [1] []) (.atom nPV1_3 ePV1_3)) (.mul (.mul (.atom
    [1] []) (.atom nPV1_1 ePV1_1)) (.atom nW21 eW21))) (.mul (.mul (.atom [1] []) (.atom nPV1_0
    ePV1_0)) (.atom nW20 eW20)))

@[tmio M, powerlib_domain] theorem piw2_1 {s : ℝ} (hs : 0 < s) :
    PV1_3 s + PV1_0 s * W20 s + PV1_1 s * W21 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cpiw2_1 (by decide +kernel)
  simp only [cpiw2_1, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [PV1_0, PV1_1, PV1_3, W20, W21]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_20_eq`. -/
def cCA_20_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nCM2_20 eCM2_20)) (.atom
    nW20 eW20)) (.mul (.mul (.atom [-1] []) (.atom nCM1_20 eCM1_20)) (.atom nW10 eW10))) (.mul
    (.atom [1] []) (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem CA_20_eq {s : ℝ} (hs : 0 < s) :
    CA_20 s = W10 s * CM1_20 s + W20 s * CM2_20 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_20_eq (by decide +kernel)
  simp only [cCA_20_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CM1_20, CM2_20, W10, W20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_11_eq`. -/
def cCA_11_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nCM2_11 eCM2_11)) (.atom
    nW20 eW20)) (.mul (.mul (.atom [-1] []) (.atom nCM1_11 eCM1_11)) (.atom nW10 eW10))) (.mul
    (.atom [1] []) (.atom nCA_11 eCA_11)))

@[tmio M, powerlib_domain] theorem CA_11_eq {s : ℝ} (hs : 0 < s) :
    CA_11 s = W10 s * CM1_11 s + W20 s * CM2_11 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_11_eq (by decide +kernel)
  simp only [cCA_11_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CM1_11, CM2_11, W10, W20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_02_eq`. -/
def cCA_02_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nCM2_02 eCM2_02)) (.atom
    nW20 eW20)) (.mul (.mul (.atom [-1] []) (.atom nCM1_02 eCM1_02)) (.atom nW10 eW10))) (.mul
    (.atom [1] []) (.atom nCA_02 eCA_02)))

@[tmio M, powerlib_domain] theorem CA_02_eq {s : ℝ} (hs : 0 < s) :
    CA_02 s = W10 s * CM1_02 s + W20 s * CM2_02 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_02_eq (by decide +kernel)
  simp only [cCA_02_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CM1_02, CM2_02, W10, W20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_30_eq`. -/
def cCA_30_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nCM2_30 eCM2_30)) (.atom
    nW20 eW20)) (.mul (.mul (.atom [-1] []) (.atom nCM1_30 eCM1_30)) (.atom nW10 eW10))) (.mul
    (.atom [1] []) (.atom nCA_30 eCA_30)))

@[tmio M, powerlib_domain] theorem CA_30_eq {s : ℝ} (hs : 0 < s) :
    CA_30 s = W10 s * CM1_30 s + W20 s * CM2_30 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_30_eq (by decide +kernel)
  simp only [cCA_30_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_30, CM1_30, CM2_30, W10, W20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_21_eq`. -/
def cCA_21_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nCM2_21 eCM2_21)) (.atom
    nW20 eW20)) (.mul (.mul (.atom [-1] []) (.atom nCM1_21 eCM1_21)) (.atom nW10 eW10))) (.mul
    (.atom [1] []) (.atom nCA_21 eCA_21)))

@[tmio M, powerlib_domain] theorem CA_21_eq {s : ℝ} (hs : 0 < s) :
    CA_21 s = W10 s * CM1_21 s + W20 s * CM2_21 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_21_eq (by decide +kernel)
  simp only [cCA_21_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_21, CM1_21, CM2_21, W10, W20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_12_eq`. -/
def cCA_12_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nCM2_12 eCM2_12)) (.atom
    nW20 eW20)) (.mul (.mul (.atom [-1] []) (.atom nCM1_12 eCM1_12)) (.atom nW10 eW10))) (.mul
    (.atom [1] []) (.atom nCA_12 eCA_12)))

@[tmio M, powerlib_domain] theorem CA_12_eq {s : ℝ} (hs : 0 < s) :
    CA_12 s = W10 s * CM1_12 s + W20 s * CM2_12 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_12_eq (by decide +kernel)
  simp only [cCA_12_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_12, CM1_12, CM2_12, W10, W20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_03_eq`. -/
def cCA_03_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nCM2_03 eCM2_03)) (.atom
    nW20 eW20)) (.mul (.mul (.atom [-1] []) (.atom nCM1_03 eCM1_03)) (.atom nW10 eW10))) (.mul
    (.atom [1] []) (.atom nCA_03 eCA_03)))

@[tmio M, powerlib_domain] theorem CA_03_eq {s : ℝ} (hs : 0 < s) :
    CA_03 s = W10 s * CM1_03 s + W20 s * CM2_03 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_03_eq (by decide +kernel)
  simp only [cCA_03_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_03, CM1_03, CM2_03, W10, W20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_40_eq`. -/
def cCA_40_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nCM2_40 eCM2_40)) (.atom
    nW20 eW20)) (.mul (.mul (.atom [-1] []) (.atom nCM1_40 eCM1_40)) (.atom nW10 eW10))) (.mul
    (.atom [1] []) (.atom nCA_40 eCA_40)))

@[tmio M, powerlib_domain] theorem CA_40_eq {s : ℝ} (hs : 0 < s) :
    CA_40 s = W10 s * CM1_40 s + W20 s * CM2_40 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_40_eq (by decide +kernel)
  simp only [cCA_40_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_40, CM1_40, CM2_40, W10, W20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_31_eq`. -/
def cCA_31_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nCM2_31 eCM2_31)) (.atom
    nW20 eW20)) (.mul (.mul (.atom [-1] []) (.atom nCM1_31 eCM1_31)) (.atom nW10 eW10))) (.mul
    (.atom [1] []) (.atom nCA_31 eCA_31)))

@[tmio M, powerlib_domain] theorem CA_31_eq {s : ℝ} (hs : 0 < s) :
    CA_31 s = W10 s * CM1_31 s + W20 s * CM2_31 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_31_eq (by decide +kernel)
  simp only [cCA_31_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_31, CM1_31, CM2_31, W10, W20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_22_eq`. -/
def cCA_22_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nCM2_22 eCM2_22)) (.atom
    nW20 eW20)) (.mul (.mul (.atom [-1] []) (.atom nCM1_22 eCM1_22)) (.atom nW10 eW10))) (.mul
    (.atom [1] []) (.atom nCA_22 eCA_22)))

@[tmio M, powerlib_domain] theorem CA_22_eq {s : ℝ} (hs : 0 < s) :
    CA_22 s = W10 s * CM1_22 s + W20 s * CM2_22 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_22_eq (by decide +kernel)
  simp only [cCA_22_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_22, CM1_22, CM2_22, W10, W20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_13_eq`. -/
def cCA_13_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nCM2_13 eCM2_13)) (.atom
    nW20 eW20)) (.mul (.mul (.atom [-1] []) (.atom nCM1_13 eCM1_13)) (.atom nW10 eW10))) (.mul
    (.atom [1] []) (.atom nCA_13 eCA_13)))

@[tmio M, powerlib_domain] theorem CA_13_eq {s : ℝ} (hs : 0 < s) :
    CA_13 s = W10 s * CM1_13 s + W20 s * CM2_13 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_13_eq (by decide +kernel)
  simp only [cCA_13_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_13, CM1_13, CM2_13, W10, W20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `CA_04_eq`. -/
def cCA_04_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nCM2_04 eCM2_04)) (.atom
    nW20 eW20)) (.mul (.mul (.atom [-1] []) (.atom nCM1_04 eCM1_04)) (.atom nW10 eW10))) (.mul
    (.atom [1] []) (.atom nCA_04 eCA_04)))

@[tmio M, powerlib_domain] theorem CA_04_eq {s : ℝ} (hs : 0 < s) :
    CA_04 s = W10 s * CM1_04 s + W20 s * CM2_04 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cCA_04_eq (by decide +kernel)
  simp only [cCA_04_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_04, CM1_04, CM2_04, W10, W20]
  linear_combination (1 / 1 : ℝ) * h

/-- The closed form of `KA`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem KA_eq {s : ℝ} (hs : 0 < s) :
    KA s = (-(1 + s ^ 2) * (9 + s ^ 2)) / (6 + 2 * s ^ 2) := by
  rw [KA, div_eq_iff (bval_ne_zero (bases_ne_zero hs) _)]
  simp only [nKA, eKA, zeval, bval, bases]
  field_simp
  ring

/-- The closed form of `W10`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem W10_eq {s : ℝ} (hs : 0 < s) :
    W10 s = (3 - s ^ 2) / (6 + 2 * s ^ 2) := by
  rw [W10, div_eq_iff (bval_ne_zero (bases_ne_zero hs) _)]
  simp only [nW10, eW10, zeval, bval, bases]
  field_simp
  ring

/-- The closed form of `W11`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem W11_eq {s : ℝ} (hs : 0 < s) :
    W11 s = (s * (1 + s ^ 2) * (9 + s ^ 2)) / (2 * (3 + s ^ 2) ^ 2) := by
  rw [W11, div_eq_iff (bval_ne_zero (bases_ne_zero hs) _)]
  simp only [nW11, eW11, zeval, bval, bases]
  field_simp
  ring

/-- The closed form of `W20`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem W20_eq {s : ℝ} (hs : 0 < s) :
    W20 s = (-2 * s) / (3 + s ^ 2) := by
  rw [W20, div_eq_iff (bval_ne_zero (bases_ne_zero hs) _)]
  simp only [nW20, eW20, zeval, bval, bases]
  field_simp
  ring

/-- The closed form of `W21`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem W21_eq {s : ℝ} (hs : 0 < s) :
    W21 s = ((1 + s ^ 2) * (9 + s ^ 2)) / ((3 + s ^ 2) ^ 2) := by
  rw [W21, div_eq_iff (bval_ne_zero (bases_ne_zero hs) _)]
  simp only [nW21, eW21, zeval, bval, bases]
  field_simp
  ring

/-- The closed form of `A10`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem A10_eq {s : ℝ} (hs : 0 < s) :
    A10 s = (-9 - 5 * s ^ 2) / (6 + 2 * s ^ 2) := by
  rw [A10, div_eq_iff (bval_ne_zero (bases_ne_zero hs) _)]
  simp only [nA10, eA10, zeval, bval, bases]
  field_simp
  ring

/-- The closed form of `A11`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem A11_eq {s : ℝ} (hs : 0 < s) :
    A11 s = (-s * (5 + s ^ 2)) / (3 + s ^ 2) := by
  rw [A11, div_eq_iff (bval_ne_zero (bases_ne_zero hs) _)]
  simp only [nA11, eA11, zeval, bval, bases]
  field_simp
  ring

/-- The certificate expression of `T1_02_val`. -/
def cT1_02_val : PExpr := (.add (.mul (.atom [-1] []) (.atom nTV1_02 eTV1_02)) (.mul (.atom [-27,
    45, -21, 59, 7, 15, 1, 1] []) (.atom nKA eKA)))


end BautinW2
end VSM
end powerlib.GFM.Line
