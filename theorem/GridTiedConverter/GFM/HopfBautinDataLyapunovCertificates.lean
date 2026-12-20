import theorem.GridTiedConverter.GFM.HopfBautinDataHomologicalCertificates

/-! # The Bautin path of the four-state VSM, part `LyapunovCertificates`

Part `LyapunovCertificates` of the proof split of `theorem.GridTiedConverter.GFM.HopfBautinData`.
The data are exact rational functions of `s` (integer numerators over products of powers of
`bases`); the certificate modules prove the identities between them from
`Dynamics.PolyCertificate.PExpr` certificate expressions whose value the kernel evaluates
(`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinData`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinDataDefinitions`.

Results
* `cjet_c30` … `cjet_c03` (4 definitions; e.g. `cjet_c30`: The certificate expression of `jet_c30`.)
* `jet_c30` … `jet_c03` (4 theorems; e.g. `jet_c30`: `(jet s).c30 1 = LY_c30 s`)
* `cjet_d40` … `cjet_d13` (4 definitions; e.g. `cjet_d40`: The certificate expression of `jet_d40`.)
* `jet_d40` … `jet_d13` (4 theorems; e.g. `jet_d40`: `(jet s).d40 1 = LY_d40 s`)
* `cjet_r50` … `cjet_r06` (10 definitions; e.g. `cjet_r50`: The certificate expression of
  `jet_r50`.)
* `jet_r50` … `jet_r06` (10 theorems; e.g. `jet_r50`: `(jet s).r50 1 = LY_r50 s`)
* `cjet_e50` … `cjet_e05` (6 definitions; e.g. `cjet_e50`: The certificate expression of `jet_e50`.)
* `jet_e50` … `jet_e05` (6 theorems; e.g. `jet_e50`: `(jet s).e50 1 = LY_e50 s`)
* `cjet_k6` — The certificate expression of `jet_k6`.
* `jet_k6` — `(jet s).k6 1 = LY_k6 s`
* `cjet_l1` — The certificate expression of `jet_l1`.
* `cjet_l2` — The certificate expression of `jet_l2`.
* `jet_l1` — `(jet s).l1 1 = L1V s`
* `jet_l2` — `(jet s).l2 1 = L2V s`
* `cL2num` — The certificate expression of `nL2V_eq`.
* `zeval_nNN` — `nNN` is `bautinNum`.
* `nL2V_eq` — **The numerator of `l₂(J)` modulo `bautinNum`**: `n(s) = Q(s) N(s) + ρ(s)` (exact
  division, `deg ρ ≤ 9`).
* `zeval_nNR` — The remainder `ρ(s) = −512 s P(s²)`.
* `nNR_pos` — **The remainder is positive on `(2, 21/10)`**: `P(t) < 0` for `4 < t < 441/100`
  (`t = s²`; `t³(at − b) ≤ (441/100)³ (441a/100 − b)` and `ct² + dt + e > 16c + 4d + e`).
* `L1V_eq` — `l₁(J)` is the first Lyapunov coefficient of the path:
  `L1V = s³(s² + 4)² N(s)/(D₁ D₂)`.
* `L2V_pos` — **`l₂(J) > 0` at a zero of `bautinNum` in `(2, 21/10)`**: there
  `l₂(J) = ρ(s)/(12 E D₁³ D₂³)` with `ρ > 0`.
* `jet_l1_eq` — **The first coefficient of the jet along the path**:
  `l₁(J) = s³(s² + 4)² N(s)/(D₁ D₂)`, the first Lyapunov coefficient of `bautinPath_firstLyapunov`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinData`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.HopfBautinDataDefinitions`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace Bautin
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `jet_c30`. -/
def cjet_c30 : PExpr := (.add (.add (.add (.mul (.atom [-3] []) (.atom nLY_c30 eLY_c30)) (.mul
    (.atom [2] []) (.atom nJB_20 eJB_20))) (.mul (.atom [4] []) (.atom nJB_02 eJB_02))) (.mul (.atom
    [2] []) (.atom nJA_11 eJA_11)))

@[tmio M, powerlib_domain] theorem jet_c30 {s : ℝ} (hs : 0 < s) :
    (jet s).c30 1 = LY_c30 s := by
  rw [Jet.c30]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_c30 (by decide +kernel)
  simp only [cjet_c30, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_11, JB_02, JB_20, LY_c30]
  linear_combination (1 / 3 : ℝ) * h

/-- The certificate expression of `jet_c21`. -/
def cjet_c21 : PExpr := (.add (.mul (.atom [-1] []) (.atom nLY_c21 eLY_c21)) (.mul (.atom [-2] [])
    (.atom nJA_20 eJA_20)))

@[tmio M, powerlib_domain] theorem jet_c21 {s : ℝ} (hs : 0 < s) :
    (jet s).c21 1 = LY_c21 s := by
  rw [Jet.c21]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_c21 (by decide +kernel)
  simp only [cjet_c21, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_20, LY_c21]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_c12`. -/
def cjet_c12 : PExpr := (.add (.mul (.atom [-1] []) (.atom nLY_c12 eLY_c12)) (.mul (.atom [2] [])
    (.atom nJB_02 eJB_02)))

@[tmio M, powerlib_domain] theorem jet_c12 {s : ℝ} (hs : 0 < s) :
    (jet s).c12 1 = LY_c12 s := by
  rw [Jet.c12]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_c12 (by decide +kernel)
  simp only [cjet_c12, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_02, LY_c12]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_c03`. -/
def cjet_c03 : PExpr := (.add (.add (.add (.mul (.atom [-3] []) (.atom nLY_c03 eLY_c03)) (.mul
    (.atom [-2] []) (.atom nJB_11 eJB_11))) (.mul (.atom [-4] []) (.atom nJA_20 eJA_20))) (.mul
    (.atom [-2] []) (.atom nJA_02 eJA_02)))

@[tmio M, powerlib_domain] theorem jet_c03 {s : ℝ} (hs : 0 < s) :
    (jet s).c03 1 = LY_c03 s := by
  rw [Jet.c03]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_c03 (by decide +kernel)
  simp only [cjet_c03, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_20, JB_11, LY_c03]
  linear_combination (1 / 3 : ℝ) * h

/-- The certificate expression of `jet_d40`. -/
def cjet_d40 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.mul (.atom [-2] []) (.atom nLY_d40 eLY_d40)) (.mul (.atom [1] []) (.atom nJB_30
    eJB_30))) (.mul (.atom [1] []) (.atom nJB_12 eJB_12))) (.mul (.atom [-1] []) (.pow (.atom nJB_11
    eJB_11) 2))) (.mul (.mul (.atom [2] []) (.atom nJB_02 eJB_02)) (.atom nJB_20 eJB_20))) (.mul
    (.atom [2] []) (.pow (.atom nJB_02 eJB_02) 2))) (.mul (.atom [1] []) (.atom nJA_21 eJA_21)))
    (.mul (.mul (.atom [-3] []) (.atom nJA_20 eJA_20)) (.atom nJB_11 eJB_11))) (.mul (.atom [-2] [])
    (.pow (.atom nJA_20 eJA_20) 2))) (.mul (.mul (.atom [1] []) (.atom nJA_11 eJA_11)) (.atom nJB_20
    eJB_20))) (.mul (.mul (.atom [3] []) (.atom nJA_11 eJA_11)) (.atom nJB_02 eJB_02))) (.mul (.atom
    [1] []) (.pow (.atom nJA_11 eJA_11) 2))) (.mul (.atom [1] []) (.atom nJA_03 eJA_03))) (.mul
    (.mul (.atom [-1] []) (.atom nJA_02 eJA_02)) (.atom nJB_11 eJB_11))) (.mul (.mul (.atom [-2] [])
    (.atom nJA_02 eJA_02)) (.atom nJA_20 eJA_20)))

@[tmio M, powerlib_domain] theorem jet_d40 {s : ℝ} (hs : 0 < s) :
    (jet s).d40 1 = LY_d40 s := by
  rw [Jet.d40]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_d40 (by decide +kernel)
  simp only [cjet_d40, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_03, JA_11, JA_20, JA_21, JB_02, JB_11, JB_12, JB_20, JB_30, LY_d40]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `jet_d31`. -/
def cjet_d31 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul
    (.atom [-4] []) (.atom nLY_d31 eLY_d31)) (.mul (.atom [1] []) (.atom nJB_21 eJB_21))) (.mul
    (.mul (.atom [-1] []) (.atom nJB_11 eJB_11)) (.atom nJB_20 eJB_20))) (.mul (.atom [3] []) (.atom
    nJB_03 eJB_03))) (.mul (.mul (.atom [-1] []) (.atom nJB_02 eJB_02)) (.atom nJB_11 eJB_11)))
    (.mul (.atom [-5] []) (.atom nJA_30 eJA_30))) (.mul (.mul (.atom [-2] []) (.atom nJA_20 eJA_20))
    (.atom nJB_20 eJB_20))) (.mul (.mul (.atom [-16] []) (.atom nJA_20 eJA_20)) (.atom nJB_02
    eJB_02))) (.mul (.atom [1] []) (.atom nJA_12 eJA_12))) (.mul (.mul (.atom [-7] []) (.atom nJA_11
    eJA_11)) (.atom nJA_20 eJA_20))) (.mul (.mul (.atom [2] []) (.atom nJA_02 eJA_02)) (.atom nJB_02
    eJB_02))) (.mul (.mul (.atom [1] []) (.atom nJA_02 eJA_02)) (.atom nJA_11 eJA_11)))

@[tmio M, powerlib_domain] theorem jet_d31 {s : ℝ} (hs : 0 < s) :
    (jet s).d31 1 = LY_d31 s := by
  rw [Jet.d31]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_d31 (by decide +kernel)
  simp only [cjet_d31, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_11, JA_12, JA_20, JA_30, JB_02, JB_03, JB_11, JB_20, JB_21, LY_d31]
  linear_combination (1 / 4 : ℝ) * h

/-- The certificate expression of `jet_d22`. -/
def cjet_d22 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom
    nLY_d22 eLY_d22)) (.mul (.atom [1] []) (.atom nJB_12 eJB_12))) (.mul (.atom [-1] []) (.pow
    (.atom nJB_11 eJB_11) 2))) (.mul (.atom [2] []) (.pow (.atom nJB_02 eJB_02) 2))) (.mul (.mul
    (.atom [-2] []) (.atom nJA_20 eJA_20)) (.atom nJB_11 eJB_11))) (.mul (.mul (.atom [1] []) (.atom
    nJA_11 eJA_11)) (.atom nJB_02 eJB_02))) (.mul (.atom [1] []) (.atom nJA_03 eJA_03))) (.mul (.mul
    (.atom [-1] []) (.atom nJA_02 eJA_02)) (.atom nJB_11 eJB_11))) (.mul (.mul (.atom [-2] [])
    (.atom nJA_02 eJA_02)) (.atom nJA_20 eJA_20)))

@[tmio M, powerlib_domain] theorem jet_d22 {s : ℝ} (hs : 0 < s) :
    (jet s).d22 1 = LY_d22 s := by
  rw [Jet.d22]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_d22 (by decide +kernel)
  simp only [cjet_d22, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_03, JA_11, JA_20, JB_02, JB_11, JB_12, LY_d22]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_d13`. -/
def cjet_d13 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul
    (.atom [-4] []) (.atom nLY_d13 eLY_d13)) (.mul (.atom [-1] []) (.atom nJB_21 eJB_21))) (.mul
    (.mul (.atom [1] []) (.atom nJB_11 eJB_11)) (.atom nJB_20 eJB_20))) (.mul (.atom [5] []) (.atom
    nJB_03 eJB_03))) (.mul (.mul (.atom [-7] []) (.atom nJB_02 eJB_02)) (.atom nJB_11 eJB_11)))
    (.mul (.atom [-3] []) (.atom nJA_30 eJA_30))) (.mul (.mul (.atom [2] []) (.atom nJA_20 eJA_20))
    (.atom nJB_20 eJB_20))) (.mul (.mul (.atom [-16] []) (.atom nJA_20 eJA_20)) (.atom nJB_02
    eJB_02))) (.mul (.atom [-1] []) (.atom nJA_12 eJA_12))) (.mul (.mul (.atom [-1] []) (.atom
    nJA_11 eJA_11)) (.atom nJA_20 eJA_20))) (.mul (.mul (.atom [-2] []) (.atom nJA_02 eJA_02))
    (.atom nJB_02 eJB_02))) (.mul (.mul (.atom [-1] []) (.atom nJA_02 eJA_02)) (.atom nJA_11
    eJA_11)))

@[tmio M, powerlib_domain] theorem jet_d13 {s : ℝ} (hs : 0 < s) :
    (jet s).d13 1 = LY_d13 s := by
  rw [Jet.d13]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_d13 (by decide +kernel)
  simp only [cjet_d13, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_11, JA_12, JA_20, JA_30, JB_02, JB_03, JB_11, JB_20, JB_21, LY_d13]
  linear_combination (1 / 4 : ℝ) * h

/-- The certificate expression of `jet_r50`. -/
def cjet_r50 : PExpr := (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nLY_r50 eLY_r50))
    (.mul (.mul (.atom [1] []) (.atom nJB_30 eJB_30)) (.atom nLY_c21 eLY_c21))) (.mul (.mul (.atom
    [1] []) (.atom nJB_20 eJB_20)) (.atom nLY_d31 eLY_d31))) (.mul (.atom [2] []) (.atom nJA_40
    eJA_40))) (.mul (.mul (.atom [3] []) (.atom nJA_30 eJA_30)) (.atom nLY_c30 eLY_c30))) (.mul
    (.mul (.atom [4] []) (.atom nJA_20 eJA_20)) (.atom nLY_d40 eLY_d40)))

@[tmio M, powerlib_domain] theorem jet_r50 {s : ℝ} (hs : 0 < s) :
    (jet s).r50 1 = LY_r50 s := by
  rw [Jet5.r50, jet_c30 hs, jet_c21 hs, jet_d40 hs, jet_d31 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r50 (by decide +kernel)
  simp only [cjet_r50, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_20, JA_30, JA_40, JB_20, JB_30, LY_c21, LY_c30, LY_d31, LY_d40, LY_r50]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_r41`. -/
def cjet_r41 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom
    [-1] []) (.atom nLY_r41 eLY_r41)) (.mul (.atom [2] []) (.atom nJB_40 eJB_40))) (.mul (.mul
    (.atom [2] []) (.atom nJB_30 eJB_30)) (.atom nLY_c12 eLY_c12))) (.mul (.mul (.atom [1] [])
    (.atom nJB_21 eJB_21)) (.atom nLY_c21 eLY_c21))) (.mul (.mul (.atom [2] []) (.atom nJB_20
    eJB_20)) (.atom nLY_d22 eLY_d22))) (.mul (.mul (.atom [1] []) (.atom nJB_11 eJB_11)) (.atom
    nLY_d31 eLY_d31))) (.mul (.atom [2] []) (.atom nJA_31 eJA_31))) (.mul (.mul (.atom [2] [])
    (.atom nJA_30 eJA_30)) (.atom nLY_c21 eLY_c21))) (.mul (.mul (.atom [3] []) (.atom nJA_21
    eJA_21)) (.atom nLY_c30 eLY_c30))) (.mul (.mul (.atom [3] []) (.atom nJA_20 eJA_20)) (.atom
    nLY_d31 eLY_d31))) (.mul (.mul (.atom [4] []) (.atom nJA_11 eJA_11)) (.atom nLY_d40 eLY_d40)))

@[tmio M, powerlib_domain] theorem jet_r41 {s : ℝ} (hs : 0 < s) :
    (jet s).r41 1 = LY_r41 s := by
  rw [Jet5.r41, jet_c30 hs, jet_c21 hs, jet_c12 hs, jet_d40 hs, jet_d31 hs, jet_d22 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r41 (by decide +kernel)
  simp only [cjet_r41, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_11, JA_20, JA_21, JA_30, JA_31, JB_11, JB_20, JB_21, JB_30, JB_40, LY_c12, LY_c21,
    LY_c30, LY_d22, LY_d31, LY_d40, LY_r41]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_r32`. -/
def cjet_r32 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.mul (.atom [-1] []) (.atom nLY_r32 eLY_r32)) (.mul (.atom [2] []) (.atom nJB_31
    eJB_31))) (.mul (.mul (.atom [3] []) (.atom nJB_30 eJB_30)) (.atom nLY_c03 eLY_c03))) (.mul
    (.mul (.atom [2] []) (.atom nJB_21 eJB_21)) (.atom nLY_c12 eLY_c12))) (.mul (.mul (.atom [3] [])
    (.atom nJB_20 eJB_20)) (.atom nLY_d13 eLY_d13))) (.mul (.mul (.atom [1] []) (.atom nJB_12
    eJB_12)) (.atom nLY_c21 eLY_c21))) (.mul (.mul (.atom [2] []) (.atom nJB_11 eJB_11)) (.atom
    nLY_d22 eLY_d22))) (.mul (.mul (.atom [1] []) (.atom nJB_02 eJB_02)) (.atom nLY_d31 eLY_d31)))
    (.mul (.mul (.atom [1] []) (.atom nJA_30 eJA_30)) (.atom nLY_c12 eLY_c12))) (.mul (.atom [2] [])
    (.atom nJA_22 eJA_22))) (.mul (.mul (.atom [2] []) (.atom nJA_21 eJA_21)) (.atom nLY_c21
    eLY_c21))) (.mul (.mul (.atom [2] []) (.atom nJA_20 eJA_20)) (.atom nLY_d22 eLY_d22))) (.mul
    (.mul (.atom [3] []) (.atom nJA_12 eJA_12)) (.atom nLY_c30 eLY_c30))) (.mul (.mul (.atom [3] [])
    (.atom nJA_11 eJA_11)) (.atom nLY_d31 eLY_d31))) (.mul (.mul (.atom [4] []) (.atom nJA_02
    eJA_02)) (.atom nLY_d40 eLY_d40)))

@[tmio M, powerlib_domain] theorem jet_r32 {s : ℝ} (hs : 0 < s) :
    (jet s).r32 1 = LY_r32 s := by
  rw [Jet5.r32, jet_c30 hs, jet_c21 hs, jet_c12 hs, jet_c03 hs, jet_d40 hs, jet_d31 hs, jet_d22 hs,
    jet_d13 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r32 (by decide +kernel)
  simp only [cjet_r32, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_11, JA_12, JA_20, JA_21, JA_22, JA_30, JB_02, JB_11, JB_12, JB_20, JB_21,
    JB_30, JB_31, LY_c03, LY_c12, LY_c21, LY_c30, LY_d13, LY_d22, LY_d31, LY_d40, LY_r32]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_r23`. -/
def cjet_r23 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.mul (.atom [-1] []) (.atom nLY_r23 eLY_r23)) (.mul (.atom [2] []) (.atom nJB_22
    eJB_22))) (.mul (.mul (.atom [3] []) (.atom nJB_21 eJB_21)) (.atom nLY_c03 eLY_c03))) (.mul
    (.mul (.atom [2] []) (.atom nJB_12 eJB_12)) (.atom nLY_c12 eLY_c12))) (.mul (.mul (.atom [3] [])
    (.atom nJB_11 eJB_11)) (.atom nLY_d13 eLY_d13))) (.mul (.mul (.atom [1] []) (.atom nJB_03
    eJB_03)) (.atom nLY_c21 eLY_c21))) (.mul (.mul (.atom [2] []) (.atom nJB_02 eJB_02)) (.atom
    nLY_d22 eLY_d22))) (.mul (.mul (.atom [1] []) (.atom nJA_21 eJA_21)) (.atom nLY_c12 eLY_c12)))
    (.mul (.mul (.atom [1] []) (.atom nJA_20 eJA_20)) (.atom nLY_d13 eLY_d13))) (.mul (.atom [2] [])
    (.atom nJA_13 eJA_13))) (.mul (.mul (.atom [2] []) (.atom nJA_12 eJA_12)) (.atom nLY_c21
    eLY_c21))) (.mul (.mul (.atom [2] []) (.atom nJA_11 eJA_11)) (.atom nLY_d22 eLY_d22))) (.mul
    (.mul (.atom [3] []) (.atom nJA_03 eJA_03)) (.atom nLY_c30 eLY_c30))) (.mul (.mul (.atom [3] [])
    (.atom nJA_02 eJA_02)) (.atom nLY_d31 eLY_d31)))

@[tmio M, powerlib_domain] theorem jet_r23 {s : ℝ} (hs : 0 < s) :
    (jet s).r23 1 = LY_r23 s := by
  rw [Jet5.r23, jet_c30 hs, jet_c21 hs, jet_c12 hs, jet_c03 hs, jet_d31 hs, jet_d22 hs, jet_d13 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r23 (by decide +kernel)
  simp only [cjet_r23, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_03, JA_11, JA_12, JA_13, JA_20, JA_21, JB_02, JB_03, JB_11, JB_12, JB_21,
    JB_22, LY_c03, LY_c12, LY_c21, LY_c30, LY_d13, LY_d22, LY_d31, LY_r23]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_r14`. -/
def cjet_r14 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1] [])
    (.atom nLY_r14 eLY_r14)) (.mul (.atom [2] []) (.atom nJB_13 eJB_13))) (.mul (.mul (.atom [3] [])
    (.atom nJB_12 eJB_12)) (.atom nLY_c03 eLY_c03))) (.mul (.mul (.atom [2] []) (.atom nJB_03
    eJB_03)) (.atom nLY_c12 eLY_c12))) (.mul (.mul (.atom [3] []) (.atom nJB_02 eJB_02)) (.atom
    nLY_d13 eLY_d13))) (.mul (.mul (.atom [1] []) (.atom nJA_12 eJA_12)) (.atom nLY_c12 eLY_c12)))
    (.mul (.mul (.atom [1] []) (.atom nJA_11 eJA_11)) (.atom nLY_d13 eLY_d13))) (.mul (.atom [2] [])
    (.atom nJA_04 eJA_04))) (.mul (.mul (.atom [2] []) (.atom nJA_03 eJA_03)) (.atom nLY_c21
    eLY_c21))) (.mul (.mul (.atom [2] []) (.atom nJA_02 eJA_02)) (.atom nLY_d22 eLY_d22)))

@[tmio M, powerlib_domain] theorem jet_r14 {s : ℝ} (hs : 0 < s) :
    (jet s).r14 1 = LY_r14 s := by
  rw [Jet5.r14, jet_c21 hs, jet_c12 hs, jet_c03 hs, jet_d22 hs, jet_d13 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r14 (by decide +kernel)
  simp only [cjet_r14, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_03, JA_04, JA_11, JA_12, JB_02, JB_03, JB_12, JB_13, LY_c03, LY_c12, LY_c21,
    LY_d13, LY_d22, LY_r14]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_r05`. -/
def cjet_r05 : PExpr := (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nLY_r05 eLY_r05)) (.mul
    (.atom [2] []) (.atom nJB_04 eJB_04))) (.mul (.mul (.atom [3] []) (.atom nJB_03 eJB_03)) (.atom
    nLY_c03 eLY_c03))) (.mul (.mul (.atom [1] []) (.atom nJA_03 eJA_03)) (.atom nLY_c12 eLY_c12)))
    (.mul (.mul (.atom [1] []) (.atom nJA_02 eJA_02)) (.atom nLY_d13 eLY_d13)))

@[tmio M, powerlib_domain] theorem jet_r05 {s : ℝ} (hs : 0 < s) :
    (jet s).r05 1 = LY_r05 s := by
  rw [Jet5.r05, jet_c12 hs, jet_c03 hs, jet_d13 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r05 (by decide +kernel)
  simp only [cjet_r05, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_03, JB_03, JB_04, LY_c03, LY_c12, LY_d13, LY_r05]
  linear_combination (1 / 1 : ℝ) * h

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

/-- The certificate expression of `jet_r60`. -/
def cjet_r60 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom
    nLY_r60 eLY_r60)) (.mul (.mul (.atom [1] []) (.atom nJB_40 eJB_40)) (.atom nLY_c21 eLY_c21)))
    (.mul (.mul (.atom [1] []) (.atom nJB_30 eJB_30)) (.atom nLY_d31 eLY_d31))) (.mul (.mul (.atom
    [1] []) (.atom nJB_20 eJB_20)) (.atom nLY_e41 eLY_e41))) (.mul (.atom [2] []) (.atom nJA_50
    eJA_50))) (.mul (.mul (.atom [3] []) (.atom nJA_40 eJA_40)) (.atom nLY_c30 eLY_c30))) (.mul
    (.mul (.atom [4] []) (.atom nJA_30 eJA_30)) (.atom nLY_d40 eLY_d40))) (.mul (.mul (.atom [5] [])
    (.atom nJA_20 eJA_20)) (.atom nLY_e50 eLY_e50)))

@[tmio M, powerlib_domain] theorem jet_r60 {s : ℝ} (hs : 0 < s) :
    (jet s).r60 1 = LY_r60 s := by
  rw [Jet5.r60, jet_c30 hs, jet_c21 hs, jet_d40 hs, jet_d31 hs, jet_e50 hs, jet_e41 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r60 (by decide +kernel)
  simp only [cjet_r60, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_20, JA_30, JA_40, JA_50, JB_20, JB_30, JB_40, LY_c21, LY_c30, LY_d31, LY_d40,
    LY_e41, LY_e50, LY_r60]
  linear_combination (1 / 1 : ℝ) * h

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

/-- The certificate expression of `jet_r24`. -/
def cjet_r24 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nLY_r24 eLY_r24)) (.mul
    (.atom [2] []) (.atom nJB_23 eJB_23))) (.mul (.mul (.atom [3] []) (.atom nJB_22 eJB_22)) (.atom
    nLY_c03 eLY_c03))) (.mul (.mul (.atom [5] []) (.atom nJB_20 eJB_20)) (.atom nLY_e05 eLY_e05)))
    (.mul (.mul (.atom [2] []) (.atom nJB_13 eJB_13)) (.atom nLY_c12 eLY_c12))) (.mul (.mul (.atom
    [3] []) (.atom nJB_12 eJB_12)) (.atom nLY_d13 eLY_d13))) (.mul (.mul (.atom [4] []) (.atom
    nJB_11 eJB_11)) (.atom nLY_e14 eLY_e14))) (.mul (.mul (.atom [1] []) (.atom nJB_04 eJB_04))
    (.atom nLY_c21 eLY_c21))) (.mul (.mul (.atom [2] []) (.atom nJB_03 eJB_03)) (.atom nLY_d22
    eLY_d22))) (.mul (.mul (.atom [3] []) (.atom nJB_02 eJB_02)) (.atom nLY_e23 eLY_e23))) (.mul
    (.mul (.atom [1] []) (.atom nJA_22 eJA_22)) (.atom nLY_c12 eLY_c12))) (.mul (.mul (.atom [1] [])
    (.atom nJA_21 eJA_21)) (.atom nLY_d13 eLY_d13))) (.mul (.mul (.atom [1] []) (.atom nJA_20
    eJA_20)) (.atom nLY_e14 eLY_e14))) (.mul (.atom [2] []) (.atom nJA_14 eJA_14))) (.mul (.mul
    (.atom [2] []) (.atom nJA_13 eJA_13)) (.atom nLY_c21 eLY_c21))) (.mul (.mul (.atom [2] [])
    (.atom nJA_12 eJA_12)) (.atom nLY_d22 eLY_d22))) (.mul (.mul (.atom [2] []) (.atom nJA_11
    eJA_11)) (.atom nLY_e23 eLY_e23))) (.mul (.mul (.atom [3] []) (.atom nJA_04 eJA_04)) (.atom
    nLY_c30 eLY_c30))) (.mul (.mul (.atom [3] []) (.atom nJA_03 eJA_03)) (.atom nLY_d31 eLY_d31)))
    (.mul (.mul (.atom [3] []) (.atom nJA_02 eJA_02)) (.atom nLY_e32 eLY_e32)))

@[tmio M, powerlib_domain] theorem jet_r24 {s : ℝ} (hs : 0 < s) :
    (jet s).r24 1 = LY_r24 s := by
  rw [Jet5.r24, jet_c30 hs, jet_c21 hs, jet_c12 hs, jet_c03 hs, jet_d31 hs, jet_d22 hs, jet_d13 hs,
    jet_e32 hs, jet_e23 hs, jet_e14 hs, jet_e05 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r24 (by decide +kernel)
  simp only [cjet_r24, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_03, JA_04, JA_11, JA_12, JA_13, JA_14, JA_20, JA_21, JA_22, JB_02, JB_03,
    JB_04, JB_11, JB_12, JB_13, JB_20, JB_22, JB_23, LY_c03, LY_c12, LY_c21, LY_c30, LY_d13, LY_d22,
    LY_d31, LY_e05, LY_e14, LY_e23, LY_e32, LY_r24]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_r06`. -/
def cjet_r06 : PExpr := (.add (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nLY_r06
    eLY_r06)) (.mul (.atom [2] []) (.atom nJB_05 eJB_05))) (.mul (.mul (.atom [3] []) (.atom nJB_04
    eJB_04)) (.atom nLY_c03 eLY_c03))) (.mul (.mul (.atom [5] []) (.atom nJB_02 eJB_02)) (.atom
    nLY_e05 eLY_e05))) (.mul (.mul (.atom [1] []) (.atom nJA_04 eJA_04)) (.atom nLY_c12 eLY_c12)))
    (.mul (.mul (.atom [1] []) (.atom nJA_03 eJA_03)) (.atom nLY_d13 eLY_d13))) (.mul (.mul (.atom
    [1] []) (.atom nJA_02 eJA_02)) (.atom nLY_e14 eLY_e14)))

@[tmio M, powerlib_domain] theorem jet_r06 {s : ℝ} (hs : 0 < s) :
    (jet s).r06 1 = LY_r06 s := by
  rw [Jet5.r06, jet_c12 hs, jet_c03 hs, jet_d13 hs, jet_e14 hs, jet_e05 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r06 (by decide +kernel)
  simp only [cjet_r06, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_03, JA_04, JB_02, JB_04, JB_05, LY_c03, LY_c12, LY_d13, LY_e05, LY_e14,
    LY_r06]
  linear_combination (1 / 1 : ℝ) * h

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

/-- The certificate expression of `nL2V_eq`. -/
def cL2num : PExpr := (.add (.add (.atom nL2V []) (.mul (.int (-1)) (.atom nNR []))) (.mul (.mul
    (.int (-1)) (.atom nNN [])) (.atom nNQ [])))

/-- `nNN` is `bautinNum`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem zeval_nNN (s : ℝ) : zeval nNN s = bautinNum s := by
  simp only [nNN, zeval, bautinNum]; push_cast; ring

/-- **The numerator of `l₂(J)` modulo `bautinNum`**: `n(s) = Q(s) N(s) + ρ(s)` (exact division,
`deg ρ ≤ 9`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem nL2V_eq {s : ℝ} (hs : 0 < s) :
    zeval nL2V s = zeval nNQ s * bautinNum s + zeval nNR s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cL2num (by decide +kernel)
  simp only [cL2num, PExpr.val, bval_nil_right, div_one] at h
  rw [← zeval_nNN]
  linear_combination h

/-- The remainder `ρ(s) = −512 s P(s²)`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem zeval_nNR (s : ℝ) :
    zeval nNR s = -512 * s * (457969858420594106 * (s ^ 2) ^ 4 -
      1546514418666033249 * (s ^ 2) ^ 3 - 7609390009086145426 * (s ^ 2) ^ 2 -
      9025541755155023664 * s ^ 2 - 3589569381305680672) := by
  simp only [nNR, zeval]; push_cast; ring

/-- **The remainder is positive on `(2, 21/10)`**: `P(t) < 0` for `4 < t < 441/100` (`t = s²`;
`t³(at − b) ≤ (441/100)³ (441a/100 − b)` and `ct² + dt + e > 16c + 4d + e`). Static evidence on
the model. -/
@[tmio M, powerlib_domain] theorem nNR_pos {s : ℝ} (h2 : 2 < s) (h21 : s < 21 / 10) :
    0 < zeval nNR s := by
  rw [zeval_nNR]
  have hs : 0 < s := by linarith
  have ht : 4 < s ^ 2 := by nlinarith
  have htU : s ^ 2 < 441 / 100 := by nlinarith
  set t := s ^ 2 with htd
  have ht0 : 0 < t := by linarith
  have h3 : t ^ 3 < (441 / 100) ^ 3 := by
    have := pow_lt_pow_left₀ htU ht0.le (by norm_num : (3 : ℕ) ≠ 0); linarith
  have hlin : 457969858420594106 * t - 1546514418666033249 <
      457969858420594106 * (441 / 100) - 1546514418666033249 := by linarith
  have hpos : (0 : ℝ) < 457969858420594106 * (441 / 100) - 1546514418666033249 := by norm_num
  have hA : t ^ 3 * (457969858420594106 * t - 1546514418666033249) <
      (441 / 100) ^ 3 * (457969858420594106 * (441 / 100) - 1546514418666033249) := by
    calc t ^ 3 * (457969858420594106 * t - 1546514418666033249)
        ≤ t ^ 3 * (457969858420594106 * (441 / 100) - 1546514418666033249) := by
          gcongr
      _ < (441 / 100) ^ 3 * (457969858420594106 * (441 / 100) - 1546514418666033249) := by
          gcongr
  have hB : 16 < t ^ 2 := by nlinarith
  have hP : 457969858420594106 * t ^ 4 - 1546514418666033249 * t ^ 3 -
      7609390009086145426 * t ^ 2 - 9025541755155023664 * t - 3589569381305680672 < 0 := by
    nlinarith
  nlinarith

/-- `l₁(J)` is the first Lyapunov coefficient of the path:
`L1V = s³(s² + 4)² N(s)/(D₁ D₂)`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem L1V_eq (s : ℝ) :
    L1V s = s ^ 3 * (s ^ 2 + 4) ^ 2 * bautinNum s / (bautinDen1 s * bautinDen2 s) := by
  have hn : zeval nL1V s = s ^ 3 * (s ^ 2 + 4) ^ 2 * bautinNum s := by
    simp only [nL1V, zeval, bautinNum]; push_cast; ring
  have hd : bval bases eL1V s = bautinDen1 s * bautinDen2 s := by
    simp only [eL1V, bval, bases, zeval, bautinDen1, bautinDen2]; push_cast; ring
  rw [L1V, hn, hd]

/-- **`l₂(J) > 0` at a zero of `bautinNum` in `(2, 21/10)`**: there `l₂(J) = ρ(s)/(12 E D₁³ D₂³)`
with `ρ > 0`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem L2V_pos {s : ℝ} (hN : bautinNum s = 0) (h2 : 2 < s)
    (h21 : s < 21 / 10) : 0 < L2V s := by
  have hs : 0 < s := by linarith
  rw [L2V, nL2V_eq hs, hN, mul_zero, zero_add]
  exact div_pos (nNR_pos h2 h21) (bval_pos (zeval_bases_pos hs) _)

/-- **The first coefficient of the jet along the path**:
`l₁(J) = s³(s² + 4)² N(s)/(D₁ D₂)`, the first Lyapunov coefficient of
`bautinPath_firstLyapunov`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem jet_l1_eq {s : ℝ} (hs : 0 < s) :
    (jet s).l1 1 = s ^ 3 * (s ^ 2 + 4) ^ 2 * bautinNum s / (bautinDen1 s * bautinDen2 s) :=
  (jet_l1 hs).trans (L1V_eq s)


end Bautin
end VSM
end powerlib.GFM.Line
