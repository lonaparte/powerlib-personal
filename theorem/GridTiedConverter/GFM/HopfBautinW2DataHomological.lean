import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncations

/-! # The line `w = 2` of the zero-current Hopf boundary, part `Homological`

Part `Homological` of the proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`. Sections:
the homological equations of orders two to four. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `Hom2_02` … `Hom3_40` (24 definitions; e.g. `Hom2_02`: Coefficient of `y₀^0 y₁^2` in the
  polynomial part of the invariance defect, component `2`.)
* `highD2` — The monomials of degree five and six of the polynomial part of the defect, component
  `2`.
* `highD3` — The monomials of degree five and six of the polynomial part of the defect, component
  `3`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-! ## The homological equations of orders two to four -/

/-- Coefficient of `y₀^0 y₁^2` in the polynomial part of the invariance defect, component `2`. -/
def Hom2_02 (s : ℝ) : ℝ := -CM1_11 s - T2_02 s - 2 * CM2_02 s + 6 * JA_02 s + 6 * JB_02 s + CM1_02 s
    * s - 4 * JA_02 s * s + 2 * JA_02 s * s ^ 2 + 2 * JB_02 s * s ^ 2 + 4 * JB_02 s * s

/-- Coefficient of `y₀^0 y₁^3` in the polynomial part of the invariance defect, component `2`. -/
def Hom2_03 (s : ℝ) : ℝ := -CM1_12 s - T2_03 s - 2 * CM2_03 s + 6 * JA_03 s + 6 * JB_03 s + CM1_03 s
    * s + CM1_11 s * JA_02 s - 4 * JA_03 s * s + 2 * CM1_02 s * JB_02 s + 2 * JA_03 s * s ^ 2 + 2 *
    JB_03 s * s ^ 2 + 4 * JB_03 s * s

/-- Coefficient of `y₀^0 y₁^4` in the polynomial part of the invariance defect, component `2`. -/
def Hom2_04 (s : ℝ) : ℝ := -CM1_13 s - T2_04 s - 2 * CM2_04 s + 6 * JA_04 s + 6 * JB_04 s + CM1_04 s
    * s + CM1_11 s * JA_03 s + CM1_12 s * JA_02 s - 4 * JA_04 s * s + 2 * CM1_02 s * JB_03 s + 2 *
    JA_04 s * s ^ 2 + 2 * JB_04 s * s ^ 2 + 3 * CM1_03 s * JB_02 s + 4 * JB_04 s * s

/-- Coefficient of `y₀^1 y₁^1` in the polynomial part of the invariance defect, component `2`. -/
def Hom2_11 (s : ℝ) : ℝ := -T2_11 s - 2 * CM1_20 s - 2 * CM2_11 s + 2 * CM1_02 s + 6 * JA_11 s + 6 *
    JB_11 s + CM1_11 s * s - 4 * JA_11 s * s + 2 * JA_11 s * s ^ 2 + 2 * JB_11 s * s ^ 2 + 4 * JB_11
    s * s

/-- Coefficient of `y₀^1 y₁^2` in the polynomial part of the invariance defect, component `2`. -/
def Hom2_12 (s : ℝ) : ℝ := -T2_12 s - 2 * CM1_21 s - 2 * CM2_12 s + 3 * CM1_03 s + 6 * JA_12 s + 6 *
    JB_12 s + CM1_11 s * JA_11 s + CM1_11 s * JB_02 s + CM1_12 s * s - 4 * JA_12 s * s + 2 * CM1_02
    s * JB_11 s + 2 * CM1_20 s * JA_02 s + 2 * JA_12 s * s ^ 2 + 2 * JB_12 s * s ^ 2 + 4 * JB_12 s *
    s

/-- Coefficient of `y₀^1 y₁^3` in the polynomial part of the invariance defect, component `2`. -/
def Hom2_13 (s : ℝ) : ℝ := -T2_13 s - 2 * CM1_22 s - 2 * CM2_13 s + 4 * CM1_04 s + 6 * JA_13 s + 6 *
    JB_13 s + CM1_11 s * JA_12 s + CM1_11 s * JB_03 s + CM1_12 s * JA_11 s + CM1_13 s * s - 4 *
    JA_13 s * s + 2 * CM1_02 s * JB_12 s + 2 * CM1_12 s * JB_02 s + 2 * CM1_20 s * JA_03 s + 2 *
    CM1_21 s * JA_02 s + 2 * JA_13 s * s ^ 2 + 2 * JB_13 s * s ^ 2 + 3 * CM1_03 s * JB_11 s + 4 *
    JB_13 s * s

/-- Coefficient of `y₀^2 y₁^0` in the polynomial part of the invariance defect, component `2`. -/
def Hom2_20 (s : ℝ) : ℝ := CM1_11 s - T2_20 s - 2 * CM2_20 s + 6 * JA_20 s + 6 * JB_20 s + CM1_20 s
    * s - 4 * JA_20 s * s + 2 * JA_20 s * s ^ 2 + 2 * JB_20 s * s ^ 2 + 4 * JB_20 s * s

/-- Coefficient of `y₀^2 y₁^1` in the polynomial part of the invariance defect, component `2`. -/
def Hom2_21 (s : ℝ) : ℝ := -T2_21 s - 3 * CM1_30 s - 2 * CM2_21 s + 2 * CM1_12 s + 6 * JA_21 s + 6 *
    JB_21 s + CM1_11 s * JA_20 s + CM1_11 s * JB_11 s + CM1_21 s * s - 4 * JA_21 s * s + 2 * CM1_02
    s * JB_20 s + 2 * CM1_20 s * JA_11 s + 2 * JA_21 s * s ^ 2 + 2 * JB_21 s * s ^ 2 + 4 * JB_21 s *
    s

/-- Coefficient of `y₀^2 y₁^2` in the polynomial part of the invariance defect, component `2`. -/
def Hom2_22 (s : ℝ) : ℝ := -T2_22 s - 3 * CM1_31 s - 2 * CM2_22 s + 3 * CM1_13 s + 6 * JA_22 s + 6 *
    JB_22 s + CM1_11 s * JA_21 s + CM1_11 s * JB_12 s + CM1_12 s * JA_20 s + CM1_21 s * JB_02 s +
    CM1_22 s * s - 4 * JA_22 s * s + 2 * CM1_02 s * JB_21 s + 2 * CM1_12 s * JB_11 s + 2 * CM1_20 s
    * JA_12 s + 2 * CM1_21 s * JA_11 s + 2 * JA_22 s * s ^ 2 + 2 * JB_22 s * s ^ 2 + 3 * CM1_03 s *
    JB_20 s + 3 * CM1_30 s * JA_02 s + 4 * JB_22 s * s

/-- Coefficient of `y₀^3 y₁^0` in the polynomial part of the invariance defect, component `2`. -/
def Hom2_30 (s : ℝ) : ℝ := CM1_21 s - T2_30 s - 2 * CM2_30 s + 6 * JA_30 s + 6 * JB_30 s + CM1_11 s
    * JB_20 s + CM1_30 s * s - 4 * JA_30 s * s + 2 * CM1_20 s * JA_20 s + 2 * JA_30 s * s ^ 2 + 2 *
    JB_30 s * s ^ 2 + 4 * JB_30 s * s

/-- Coefficient of `y₀^3 y₁^1` in the polynomial part of the invariance defect, component `2`. -/
def Hom2_31 (s : ℝ) : ℝ := -T2_31 s - 4 * CM1_40 s - 2 * CM2_31 s + 2 * CM1_22 s + 6 * JA_31 s + 6 *
    JB_31 s + CM1_11 s * JA_30 s + CM1_11 s * JB_21 s + CM1_21 s * JB_11 s + CM1_31 s * s - 4 *
    JA_31 s * s + 2 * CM1_02 s * JB_30 s + 2 * CM1_12 s * JB_20 s + 2 * CM1_20 s * JA_21 s + 2 *
    CM1_21 s * JA_20 s + 2 * JA_31 s * s ^ 2 + 2 * JB_31 s * s ^ 2 + 3 * CM1_30 s * JA_11 s + 4 *
    JB_31 s * s

/-- Coefficient of `y₀^4 y₁^0` in the polynomial part of the invariance defect, component `2`. -/
def Hom2_40 (s : ℝ) : ℝ := CM1_31 s - T2_40 s - 2 * CM2_40 s + 6 * JA_40 s + 6 * JB_40 s + CM1_11 s
    * JB_30 s + CM1_21 s * JB_20 s + CM1_40 s * s - 4 * JA_40 s * s + 2 * CM1_20 s * JA_30 s + 2 *
    JA_40 s * s ^ 2 + 2 * JB_40 s * s ^ 2 + 3 * CM1_30 s * JA_20 s + 4 * JB_40 s * s

/-- Coefficient of `y₀^0 y₁^2` in the polynomial part of the invariance defect, component `3`. -/
def Hom3_02 (s : ℝ) : ℝ := -CM2_11 s - T3_02 s - 3 * JB_02 s + 3 * JA_02 s + JA_02 s * s ^ 3 + JB_02
    s * s ^ 2 + JB_02 s * s ^ 3 - A10 s * CM1_02 s - A11 s * CM2_02 s - JA_02 s * s ^ 2 + 5 * JA_02
    s * s + 5 * JB_02 s * s

/-- Coefficient of `y₀^0 y₁^3` in the polynomial part of the invariance defect, component `3`. -/
def Hom3_03 (s : ℝ) : ℝ := -CM2_12 s - T3_03 s - 3 * JB_03 s + 3 * JA_03 s + CM2_11 s * JA_02 s +
    JA_03 s * s ^ 3 + JB_03 s * s ^ 2 + JB_03 s * s ^ 3 - A10 s * CM1_03 s - A11 s * CM2_03 s -
    JA_03 s * s ^ 2 + 2 * CM2_02 s * JB_02 s + 5 * JA_03 s * s + 5 * JB_03 s * s

/-- Coefficient of `y₀^0 y₁^4` in the polynomial part of the invariance defect, component `3`. -/
def Hom3_04 (s : ℝ) : ℝ := -CM2_13 s - T3_04 s - 3 * JB_04 s + 3 * JA_04 s + CM2_11 s * JA_03 s +
    CM2_12 s * JA_02 s + JA_04 s * s ^ 3 + JB_04 s * s ^ 2 + JB_04 s * s ^ 3 - A10 s * CM1_04 s -
    A11 s * CM2_04 s - JA_04 s * s ^ 2 + 2 * CM2_02 s * JB_03 s + 3 * CM2_03 s * JB_02 s + 5 * JA_04
    s * s + 5 * JB_04 s * s

/-- Coefficient of `y₀^1 y₁^1` in the polynomial part of the invariance defect, component `3`. -/
def Hom3_11 (s : ℝ) : ℝ := -T3_11 s - 3 * JB_11 s - 2 * CM2_20 s + 2 * CM2_02 s + 3 * JA_11 s +
    JA_11 s * s ^ 3 + JB_11 s * s ^ 2 + JB_11 s * s ^ 3 - A10 s * CM1_11 s - A11 s * CM2_11 s -
    JA_11 s * s ^ 2 + 5 * JA_11 s * s + 5 * JB_11 s * s

/-- Coefficient of `y₀^1 y₁^2` in the polynomial part of the invariance defect, component `3`. -/
def Hom3_12 (s : ℝ) : ℝ := -T3_12 s - 3 * JB_12 s - 2 * CM2_21 s + 3 * CM2_03 s + 3 * JA_12 s +
    CM2_11 s * JA_11 s + CM2_11 s * JB_02 s + JA_12 s * s ^ 3 + JB_12 s * s ^ 2 + JB_12 s * s ^ 3 -
    A10 s * CM1_12 s - A11 s * CM2_12 s - JA_12 s * s ^ 2 + 2 * CM2_02 s * JB_11 s + 2 * CM2_20 s *
    JA_02 s + 5 * JA_12 s * s + 5 * JB_12 s * s

/-- Coefficient of `y₀^1 y₁^3` in the polynomial part of the invariance defect, component `3`. -/
def Hom3_13 (s : ℝ) : ℝ := -T3_13 s - 3 * JB_13 s - 2 * CM2_22 s + 3 * JA_13 s + 4 * CM2_04 s +
    CM2_11 s * JA_12 s + CM2_11 s * JB_03 s + CM2_12 s * JA_11 s + JA_13 s * s ^ 3 + JB_13 s * s ^ 2
    + JB_13 s * s ^ 3 - A10 s * CM1_13 s - A11 s * CM2_13 s - JA_13 s * s ^ 2 + 2 * CM2_02 s * JB_12
    s + 2 * CM2_12 s * JB_02 s + 2 * CM2_20 s * JA_03 s + 2 * CM2_21 s * JA_02 s + 3 * CM2_03 s *
    JB_11 s + 5 * JA_13 s * s + 5 * JB_13 s * s

/-- Coefficient of `y₀^2 y₁^0` in the polynomial part of the invariance defect, component `3`. -/
def Hom3_20 (s : ℝ) : ℝ := CM2_11 s - T3_20 s - 3 * JB_20 s + 3 * JA_20 s + JA_20 s * s ^ 3 + JB_20
    s * s ^ 2 + JB_20 s * s ^ 3 - A10 s * CM1_20 s - A11 s * CM2_20 s - JA_20 s * s ^ 2 + 5 * JA_20
    s * s + 5 * JB_20 s * s

/-- Coefficient of `y₀^2 y₁^1` in the polynomial part of the invariance defect, component `3`. -/
def Hom3_21 (s : ℝ) : ℝ := -T3_21 s - 3 * CM2_30 s - 3 * JB_21 s + 2 * CM2_12 s + 3 * JA_21 s +
    CM2_11 s * JA_20 s + CM2_11 s * JB_11 s + JA_21 s * s ^ 3 + JB_21 s * s ^ 2 + JB_21 s * s ^ 3 -
    A10 s * CM1_21 s - A11 s * CM2_21 s - JA_21 s * s ^ 2 + 2 * CM2_02 s * JB_20 s + 2 * CM2_20 s *
    JA_11 s + 5 * JA_21 s * s + 5 * JB_21 s * s

/-- Coefficient of `y₀^2 y₁^2` in the polynomial part of the invariance defect, component `3`. -/
def Hom3_22 (s : ℝ) : ℝ := -T3_22 s - 3 * CM2_31 s - 3 * JB_22 s + 3 * CM2_13 s + 3 * JA_22 s +
    CM2_11 s * JA_21 s + CM2_11 s * JB_12 s + CM2_12 s * JA_20 s + CM2_21 s * JB_02 s + JA_22 s * s
    ^ 3 + JB_22 s * s ^ 2 + JB_22 s * s ^ 3 - A10 s * CM1_22 s - A11 s * CM2_22 s - JA_22 s * s ^ 2
    + 2 * CM2_02 s * JB_21 s + 2 * CM2_12 s * JB_11 s + 2 * CM2_20 s * JA_12 s + 2 * CM2_21 s *
    JA_11 s + 3 * CM2_03 s * JB_20 s + 3 * CM2_30 s * JA_02 s + 5 * JA_22 s * s + 5 * JB_22 s * s

/-- Coefficient of `y₀^3 y₁^0` in the polynomial part of the invariance defect, component `3`. -/
def Hom3_30 (s : ℝ) : ℝ := CM2_21 s - T3_30 s - 3 * JB_30 s + 3 * JA_30 s + CM2_11 s * JB_20 s +
    JA_30 s * s ^ 3 + JB_30 s * s ^ 2 + JB_30 s * s ^ 3 - A10 s * CM1_30 s - A11 s * CM2_30 s -
    JA_30 s * s ^ 2 + 2 * CM2_20 s * JA_20 s + 5 * JA_30 s * s + 5 * JB_30 s * s

/-- Coefficient of `y₀^3 y₁^1` in the polynomial part of the invariance defect, component `3`. -/
def Hom3_31 (s : ℝ) : ℝ := -T3_31 s - 4 * CM2_40 s - 3 * JB_31 s + 2 * CM2_22 s + 3 * JA_31 s +
    CM2_11 s * JA_30 s + CM2_11 s * JB_21 s + CM2_21 s * JB_11 s + JA_31 s * s ^ 3 + JB_31 s * s ^ 2
    + JB_31 s * s ^ 3 - A10 s * CM1_31 s - A11 s * CM2_31 s - JA_31 s * s ^ 2 + 2 * CM2_02 s * JB_30
    s + 2 * CM2_12 s * JB_20 s + 2 * CM2_20 s * JA_21 s + 2 * CM2_21 s * JA_20 s + 3 * CM2_30 s *
    JA_11 s + 5 * JA_31 s * s + 5 * JB_31 s * s

/-- Coefficient of `y₀^4 y₁^0` in the polynomial part of the invariance defect, component `3`. -/
def Hom3_40 (s : ℝ) : ℝ := CM2_31 s - T3_40 s - 3 * JB_40 s + 3 * JA_40 s + CM2_11 s * JB_30 s +
    CM2_21 s * JB_20 s + JA_40 s * s ^ 3 + JB_40 s * s ^ 2 + JB_40 s * s ^ 3 - A10 s * CM1_40 s -
    A11 s * CM2_40 s - JA_40 s * s ^ 2 + 2 * CM2_20 s * JA_30 s + 3 * CM2_30 s * JA_20 s + 5 * JA_40
    s * s + 5 * JB_40 s * s

/-- The monomials of degree five and six of the polynomial part of the defect, component `2`. -/
def highD2 (s : ℝ) : List (ℝ × ℕ × ℕ × ℕ) := [(CM1_21 s * JB_30 s + CM1_31 s * JB_20 s + 3 * CM1_30
    s * JA_30 s + 4 * CM1_40 s * JA_20 s, 5, 0, 0), (CM1_21 s * JB_21 s + CM1_31 s * JB_11 s + 2 *
    CM1_12 s * JB_30 s + 2 * CM1_21 s * JA_30 s + 2 * CM1_22 s * JB_20 s + 3 * CM1_30 s * JA_21 s +
    3 * CM1_31 s * JA_20 s + 4 * CM1_40 s * JA_11 s, 4, 1, 0), (CM1_12 s * JA_30 s + CM1_21 s *
    JB_12 s + CM1_31 s * JB_02 s + 2 * CM1_12 s * JB_21 s + 2 * CM1_21 s * JA_21 s + 2 * CM1_22 s *
    JA_20 s + 2 * CM1_22 s * JB_11 s + 3 * CM1_03 s * JB_30 s + 3 * CM1_13 s * JB_20 s + 3 * CM1_30
    s * JA_12 s + 3 * CM1_31 s * JA_11 s + 4 * CM1_40 s * JA_02 s, 3, 2, 0), (CM1_12 s * JA_21 s +
    CM1_13 s * JA_20 s + CM1_21 s * JB_03 s + 2 * CM1_12 s * JB_12 s + 2 * CM1_21 s * JA_12 s + 2 *
    CM1_22 s * JA_11 s + 2 * CM1_22 s * JB_02 s + 3 * CM1_03 s * JB_21 s + 3 * CM1_13 s * JB_11 s +
    3 * CM1_30 s * JA_03 s + 3 * CM1_31 s * JA_02 s + 4 * CM1_04 s * JB_20 s, 2, 3, 0), (CM1_12 s *
    JA_12 s + CM1_13 s * JA_11 s + 2 * CM1_12 s * JB_03 s + 2 * CM1_21 s * JA_03 s + 2 * CM1_22 s *
    JA_02 s + 3 * CM1_03 s * JB_12 s + 3 * CM1_13 s * JB_02 s + 4 * CM1_04 s * JB_11 s, 1, 4, 0),
    (CM1_12 s * JA_03 s + CM1_13 s * JA_02 s + 3 * CM1_03 s * JB_03 s + 4 * CM1_04 s * JB_02 s, 0,
    5, 0), (CM1_31 s * JB_30 s + 4 * CM1_40 s * JA_30 s, 6, 0, 0), (CM1_31 s * JB_21 s + 2 * CM1_22
    s * JB_30 s + 3 * CM1_31 s * JA_30 s + 4 * CM1_40 s * JA_21 s, 5, 1, 0), (CM1_31 s * JB_12 s + 2
    * CM1_22 s * JA_30 s + 2 * CM1_22 s * JB_21 s + 3 * CM1_13 s * JB_30 s + 3 * CM1_31 s * JA_21 s
    + 4 * CM1_40 s * JA_12 s, 4, 2, 0), (CM1_13 s * JA_30 s + CM1_31 s * JB_03 s + 2 * CM1_22 s *
    JA_21 s + 2 * CM1_22 s * JB_12 s + 3 * CM1_13 s * JB_21 s + 3 * CM1_31 s * JA_12 s + 4 * CM1_04
    s * JB_30 s + 4 * CM1_40 s * JA_03 s, 3, 3, 0), (CM1_13 s * JA_21 s + 2 * CM1_22 s * JA_12 s + 2
    * CM1_22 s * JB_03 s + 3 * CM1_13 s * JB_12 s + 3 * CM1_31 s * JA_03 s + 4 * CM1_04 s * JB_21 s,
    2, 4, 0), (CM1_13 s * JA_12 s + 2 * CM1_22 s * JA_03 s + 3 * CM1_13 s * JB_03 s + 4 * CM1_04 s *
    JB_12 s, 1, 5, 0), (CM1_13 s * JA_03 s + 4 * CM1_04 s * JB_03 s, 0, 6, 0)]

/-- The monomials of degree five and six of the polynomial part of the defect, component `3`. -/
def highD3 (s : ℝ) : List (ℝ × ℕ × ℕ × ℕ) := [(CM2_21 s * JB_30 s + CM2_31 s * JB_20 s + 3 * CM2_30
    s * JA_30 s + 4 * CM2_40 s * JA_20 s, 5, 0, 0), (CM2_21 s * JB_21 s + CM2_31 s * JB_11 s + 2 *
    CM2_12 s * JB_30 s + 2 * CM2_21 s * JA_30 s + 2 * CM2_22 s * JB_20 s + 3 * CM2_30 s * JA_21 s +
    3 * CM2_31 s * JA_20 s + 4 * CM2_40 s * JA_11 s, 4, 1, 0), (CM2_12 s * JA_30 s + CM2_21 s *
    JB_12 s + CM2_31 s * JB_02 s + 2 * CM2_12 s * JB_21 s + 2 * CM2_21 s * JA_21 s + 2 * CM2_22 s *
    JA_20 s + 2 * CM2_22 s * JB_11 s + 3 * CM2_03 s * JB_30 s + 3 * CM2_13 s * JB_20 s + 3 * CM2_30
    s * JA_12 s + 3 * CM2_31 s * JA_11 s + 4 * CM2_40 s * JA_02 s, 3, 2, 0), (CM2_12 s * JA_21 s +
    CM2_13 s * JA_20 s + CM2_21 s * JB_03 s + 2 * CM2_12 s * JB_12 s + 2 * CM2_21 s * JA_12 s + 2 *
    CM2_22 s * JA_11 s + 2 * CM2_22 s * JB_02 s + 3 * CM2_03 s * JB_21 s + 3 * CM2_13 s * JB_11 s +
    3 * CM2_30 s * JA_03 s + 3 * CM2_31 s * JA_02 s + 4 * CM2_04 s * JB_20 s, 2, 3, 0), (CM2_12 s *
    JA_12 s + CM2_13 s * JA_11 s + 2 * CM2_12 s * JB_03 s + 2 * CM2_21 s * JA_03 s + 2 * CM2_22 s *
    JA_02 s + 3 * CM2_03 s * JB_12 s + 3 * CM2_13 s * JB_02 s + 4 * CM2_04 s * JB_11 s, 1, 4, 0),
    (CM2_12 s * JA_03 s + CM2_13 s * JA_02 s + 3 * CM2_03 s * JB_03 s + 4 * CM2_04 s * JB_02 s, 0,
    5, 0), (CM2_31 s * JB_30 s + 4 * CM2_40 s * JA_30 s, 6, 0, 0), (CM2_31 s * JB_21 s + 2 * CM2_22
    s * JB_30 s + 3 * CM2_31 s * JA_30 s + 4 * CM2_40 s * JA_21 s, 5, 1, 0), (CM2_31 s * JB_12 s + 2
    * CM2_22 s * JA_30 s + 2 * CM2_22 s * JB_21 s + 3 * CM2_13 s * JB_30 s + 3 * CM2_31 s * JA_21 s
    + 4 * CM2_40 s * JA_12 s, 4, 2, 0), (CM2_13 s * JA_30 s + CM2_31 s * JB_03 s + 2 * CM2_22 s *
    JA_21 s + 2 * CM2_22 s * JB_12 s + 3 * CM2_13 s * JB_21 s + 3 * CM2_31 s * JA_12 s + 4 * CM2_04
    s * JB_30 s + 4 * CM2_40 s * JA_03 s, 3, 3, 0), (CM2_13 s * JA_21 s + 2 * CM2_22 s * JA_12 s + 2
    * CM2_22 s * JB_03 s + 3 * CM2_13 s * JB_12 s + 3 * CM2_31 s * JA_03 s + 4 * CM2_04 s * JB_21 s,
    2, 4, 0), (CM2_13 s * JA_12 s + 2 * CM2_22 s * JA_03 s + 3 * CM2_13 s * JB_03 s + 4 * CM2_04 s *
    JB_12 s, 1, 5, 0), (CM2_13 s * JA_03 s + 4 * CM2_04 s * JB_03 s, 0, 6, 0)]


end BautinW2
end VSM
end powerlib.GFM.Line
