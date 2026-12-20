import theorem.GridTiedConverter.GFM.HopfBautinW2DataValues

/-! # The line `w = 2` of the zero-current Hopf boundary, part `Truncations`

Part `Truncations` of the proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`. Sections:
the weight-five truncations of the nonlinearities in the chart. The data are exact rational
functions of `s` (integer numerators over products of powers of `bases`); the certificate modules
prove the identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions
whose value the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and
`ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `Sa2_a2_04` … `Sa2_a3_50` (11 definitions; e.g. `Sa2_a2_04`: Coefficient of `y₀^0 y₁^4` in the
  product `a2 · a2` of pieces.)
* `Sa2_a2_l0_05` … `Sa2_a2_l2_50` (12 definitions; e.g. `Sa2_a2_l0_05`: Coefficient of `y₀^0 y₁^5`
  in the product `a2 · a2 · l0` of pieces.)
* `Sa2_b2_l0_05` … `Sa2_b2_l0_50` (6 definitions; e.g. `Sa2_b2_l0_05`: Coefficient of `y₀^0 y₁^5` in
  the product `a2 · b2 · l0` of pieces.)
* `Sa2_c2_04` … `Sa3_c2_50` (17 definitions; e.g. `Sa2_c2_04`: Coefficient of `y₀^0 y₁^4` in the
  product `a2 · c2` of pieces.)
* `Sa2_l0_03` … `Sa4_l3_50` (30 definitions; e.g. `Sa2_l0_03`: Coefficient of `y₀^0 y₁^3` in the
  product `a2 · l0` of pieces.)
* `Sa2_l0_l0_04` … `Sa3_l0_l2_50` (22 definitions; e.g. `Sa2_l0_l0_04`: Coefficient of `y₀^0 y₁^4`
  in the product `a2 · l0 · l0` of pieces.)
* `Sa2_l0_l0_l0_05` … `Sa2_l0_l0_l3_50` (12 definitions; e.g. `Sa2_l0_l0_l0_05`: Coefficient of
  `y₀^0 y₁^5` in the product `a2 · l0 · l0 · l0` of pieces.)
* `Sb2_l0_l0_04` … `Sb3_l0_l0_50` (11 definitions; e.g. `Sb2_l0_l0_04`: Coefficient of `y₀^0 y₁^4`
  in the product `b2 · l0 · l0` of pieces.)
* `Sc2_l0_03` … `Sc4_l0_50` (15 definitions; e.g. `Sc2_l0_03`: Coefficient of `y₀^0 y₁^3` in the
  product `c2 · l0` of pieces.)
* `Sc2_l0_l0_l0_05` … `Sc2_l0_l0_l0_50` (6 definitions; e.g. `Sc2_l0_l0_l0_05`: Coefficient of
  `y₀^0 y₁^5` in the product `c2 · l0 · l0 · l0` of pieces.)
* `Sl0_l0_02` … `Sl0_l3_20` (6 definitions; e.g. `Sl0_l0_02`: Coefficient of `y₀^0 y₁^2` in the
  product `l0 · l0` of pieces.)
* `Sl0_l0_l0_03` … `Sl0_l0_l2_30` (8 definitions; e.g. `Sl0_l0_l0_03`: Coefficient of `y₀^0 y₁^3` in
  the product `l0 · l0 · l0` of pieces.)
* `Sl0_l0_l0_l0_04` … `Sl0_l0_l0_l3_40` (10 definitions; e.g. `Sl0_l0_l0_l0_04`: Coefficient of
  `y₀^0 y₁^4` in the product `l0 · l0 · l0 · l0` of pieces.)
* `Sl0_l0_l0_l0_l0_05` … `Sl0_l0_l0_l0_l2_50` (12 definitions; e.g. `Sl0_l0_l0_l0_l0_05`:
  Coefficient of `y₀^0 y₁^5` in the product `l0 · l0 · l0 · l0 · l0` of pieces.)
* `T1_02` … `T3_50` (54 definitions; e.g. `T1_02`: Coefficient of `y₀^0 y₁^2` in the weight-five
  part of the nonlinearity `f_1`.)
* `jet` — **The quintic jet** of the chart field of the approximate centre manifold in the critical
  chart (rotation coordinates of `rotL 1`).

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-! ## The weight-five truncations of the nonlinearities in the chart -/

/-- Coefficient of `y₀^0 y₁^4` in the product `a2 · a2` of pieces. -/
def Sa2_a2_04 (s : ℝ) : ℝ := CA_02 s ^ 2

/-- Coefficient of `y₀^1 y₁^3` in the product `a2 · a2` of pieces. -/
def Sa2_a2_13 (s : ℝ) : ℝ := 2 * CA_02 s * CA_11 s

/-- Coefficient of `y₀^2 y₁^2` in the product `a2 · a2` of pieces. -/
def Sa2_a2_22 (s : ℝ) : ℝ := CA_11 s ^ 2 + 2 * CA_02 s * CA_20 s

/-- Coefficient of `y₀^3 y₁^1` in the product `a2 · a2` of pieces. -/
def Sa2_a2_31 (s : ℝ) : ℝ := 2 * CA_11 s * CA_20 s

/-- Coefficient of `y₀^4 y₁^0` in the product `a2 · a2` of pieces. -/
def Sa2_a2_40 (s : ℝ) : ℝ := CA_20 s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `a2 · a2 · l0` of pieces. -/
def Sa2_a2_l0_05 (s : ℝ) : ℝ := 9 * CA_02 s ^ 2 + CA_02 s ^ 2 * s ^ 4 + 10 * CA_02 s ^ 2 * s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `a2 · a2 · l0` of pieces. -/
def Sa2_a2_l0_14 (s : ℝ) : ℝ := 9 * CA_02 s ^ 2 + CA_02 s ^ 2 * s ^ 4 + 10 * CA_02 s ^ 2 * s ^ 2 +
    18 * CA_02 s * CA_11 s + 2 * CA_02 s * CA_11 s * s ^ 4 + 20 * CA_02 s * CA_11 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `a2 · a2 · l0` of pieces. -/
def Sa2_a2_l0_23 (s : ℝ) : ℝ := 9 * CA_11 s ^ 2 + CA_11 s ^ 2 * s ^ 4 + 10 * CA_11 s ^ 2 * s ^ 2 +
    18 * CA_02 s * CA_11 s + 18 * CA_02 s * CA_20 s + 2 * CA_02 s * CA_11 s * s ^ 4 + 2 * CA_02 s *
    CA_20 s * s ^ 4 + 20 * CA_02 s * CA_11 s * s ^ 2 + 20 * CA_02 s * CA_20 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `a2 · a2 · l0` of pieces. -/
def Sa2_a2_l0_32 (s : ℝ) : ℝ := 9 * CA_11 s ^ 2 + CA_11 s ^ 2 * s ^ 4 + 10 * CA_11 s ^ 2 * s ^ 2 +
    18 * CA_02 s * CA_20 s + 18 * CA_11 s * CA_20 s + 2 * CA_02 s * CA_20 s * s ^ 4 + 2 * CA_11 s *
    CA_20 s * s ^ 4 + 20 * CA_02 s * CA_20 s * s ^ 2 + 20 * CA_11 s * CA_20 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `a2 · a2 · l0` of pieces. -/
def Sa2_a2_l0_41 (s : ℝ) : ℝ := 9 * CA_20 s ^ 2 + CA_20 s ^ 2 * s ^ 4 + 10 * CA_20 s ^ 2 * s ^ 2 +
    18 * CA_11 s * CA_20 s + 2 * CA_11 s * CA_20 s * s ^ 4 + 20 * CA_11 s * CA_20 s * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `a2 · a2 · l0` of pieces. -/
def Sa2_a2_l0_50 (s : ℝ) : ℝ := 9 * CA_20 s ^ 2 + CA_20 s ^ 2 * s ^ 4 + 10 * CA_20 s ^ 2 * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `a2 · a2 · l2` of pieces. -/
def Sa2_a2_l2_05 (s : ℝ) : ℝ := 6 * CA_02 s ^ 2 + 2 * CA_02 s ^ 2 * s ^ 2 + 4 * s * CA_02 s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `a2 · a2 · l2` of pieces. -/
def Sa2_a2_l2_14 (s : ℝ) : ℝ := 6 * CA_02 s ^ 2 - 4 * s * CA_02 s ^ 2 + 2 * CA_02 s ^ 2 * s ^ 2 + 12
    * CA_02 s * CA_11 s + 4 * CA_02 s * CA_11 s * s ^ 2 + 8 * CA_02 s * CA_11 s * s

/-- Coefficient of `y₀^2 y₁^3` in the product `a2 · a2 · l2` of pieces. -/
def Sa2_a2_l2_23 (s : ℝ) : ℝ := 6 * CA_11 s ^ 2 + 2 * CA_11 s ^ 2 * s ^ 2 + 4 * s * CA_11 s ^ 2 + 12
    * CA_02 s * CA_11 s + 12 * CA_02 s * CA_20 s - 8 * CA_02 s * CA_11 s * s + 4 * CA_02 s * CA_11 s
    * s ^ 2 + 4 * CA_02 s * CA_20 s * s ^ 2 + 8 * CA_02 s * CA_20 s * s

/-- Coefficient of `y₀^3 y₁^2` in the product `a2 · a2 · l2` of pieces. -/
def Sa2_a2_l2_32 (s : ℝ) : ℝ := 6 * CA_11 s ^ 2 - 4 * s * CA_11 s ^ 2 + 2 * CA_11 s ^ 2 * s ^ 2 + 12
    * CA_02 s * CA_20 s + 12 * CA_11 s * CA_20 s - 8 * CA_02 s * CA_20 s * s + 4 * CA_02 s * CA_20 s
    * s ^ 2 + 4 * CA_11 s * CA_20 s * s ^ 2 + 8 * CA_11 s * CA_20 s * s

/-- Coefficient of `y₀^4 y₁^1` in the product `a2 · a2 · l2` of pieces. -/
def Sa2_a2_l2_41 (s : ℝ) : ℝ := 6 * CA_20 s ^ 2 + 2 * CA_20 s ^ 2 * s ^ 2 + 4 * s * CA_20 s ^ 2 + 12
    * CA_11 s * CA_20 s - 8 * CA_11 s * CA_20 s * s + 4 * CA_11 s * CA_20 s * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `a2 · a2 · l2` of pieces. -/
def Sa2_a2_l2_50 (s : ℝ) : ℝ := 6 * CA_20 s ^ 2 - 4 * s * CA_20 s ^ 2 + 2 * CA_20 s ^ 2 * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `a2 · a3` of pieces. -/
def Sa2_a3_05 (s : ℝ) : ℝ := CA_02 s * CA_03 s

/-- Coefficient of `y₀^1 y₁^4` in the product `a2 · a3` of pieces. -/
def Sa2_a3_14 (s : ℝ) : ℝ := CA_02 s * CA_12 s + CA_03 s * CA_11 s

/-- Coefficient of `y₀^2 y₁^3` in the product `a2 · a3` of pieces. -/
def Sa2_a3_23 (s : ℝ) : ℝ := CA_02 s * CA_21 s + CA_03 s * CA_20 s + CA_11 s * CA_12 s

/-- Coefficient of `y₀^3 y₁^2` in the product `a2 · a3` of pieces. -/
def Sa2_a3_32 (s : ℝ) : ℝ := CA_02 s * CA_30 s + CA_11 s * CA_21 s + CA_12 s * CA_20 s

/-- Coefficient of `y₀^4 y₁^1` in the product `a2 · a3` of pieces. -/
def Sa2_a3_41 (s : ℝ) : ℝ := CA_11 s * CA_30 s + CA_20 s * CA_21 s

/-- Coefficient of `y₀^5 y₁^0` in the product `a2 · a3` of pieces. -/
def Sa2_a3_50 (s : ℝ) : ℝ := CA_20 s * CA_30 s

/-- Coefficient of `y₀^0 y₁^5` in the product `a2 · b2 · l0` of pieces. -/
def Sa2_b2_l0_05 (s : ℝ) : ℝ := 9 * CA_02 s * CM1_02 s + CA_02 s * CM1_02 s * s ^ 4 + 10 * CA_02 s *
    CM1_02 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `a2 · b2 · l0` of pieces. -/
def Sa2_b2_l0_14 (s : ℝ) : ℝ := 9 * CA_02 s * CM1_02 s + 9 * CA_02 s * CM1_11 s + 9 * CA_11 s *
    CM1_02 s + CA_02 s * CM1_02 s * s ^ 4 + CA_02 s * CM1_11 s * s ^ 4 + CA_11 s * CM1_02 s * s ^ 4
    + 10 * CA_02 s * CM1_02 s * s ^ 2 + 10 * CA_02 s * CM1_11 s * s ^ 2 + 10 * CA_11 s * CM1_02 s *
    s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `a2 · b2 · l0` of pieces. -/
def Sa2_b2_l0_23 (s : ℝ) : ℝ := 9 * CA_02 s * CM1_11 s + 9 * CA_02 s * CM1_20 s + 9 * CA_11 s *
    CM1_02 s + 9 * CA_11 s * CM1_11 s + 9 * CA_20 s * CM1_02 s + CA_02 s * CM1_11 s * s ^ 4 + CA_02
    s * CM1_20 s * s ^ 4 + CA_11 s * CM1_02 s * s ^ 4 + CA_11 s * CM1_11 s * s ^ 4 + CA_20 s *
    CM1_02 s * s ^ 4 + 10 * CA_02 s * CM1_11 s * s ^ 2 + 10 * CA_02 s * CM1_20 s * s ^ 2 + 10 *
    CA_11 s * CM1_02 s * s ^ 2 + 10 * CA_11 s * CM1_11 s * s ^ 2 + 10 * CA_20 s * CM1_02 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `a2 · b2 · l0` of pieces. -/
def Sa2_b2_l0_32 (s : ℝ) : ℝ := 9 * CA_02 s * CM1_20 s + 9 * CA_11 s * CM1_11 s + 9 * CA_11 s *
    CM1_20 s + 9 * CA_20 s * CM1_02 s + 9 * CA_20 s * CM1_11 s + CA_02 s * CM1_20 s * s ^ 4 + CA_11
    s * CM1_11 s * s ^ 4 + CA_11 s * CM1_20 s * s ^ 4 + CA_20 s * CM1_02 s * s ^ 4 + CA_20 s *
    CM1_11 s * s ^ 4 + 10 * CA_02 s * CM1_20 s * s ^ 2 + 10 * CA_11 s * CM1_11 s * s ^ 2 + 10 *
    CA_11 s * CM1_20 s * s ^ 2 + 10 * CA_20 s * CM1_02 s * s ^ 2 + 10 * CA_20 s * CM1_11 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `a2 · b2 · l0` of pieces. -/
def Sa2_b2_l0_41 (s : ℝ) : ℝ := 9 * CA_11 s * CM1_20 s + 9 * CA_20 s * CM1_11 s + 9 * CA_20 s *
    CM1_20 s + CA_11 s * CM1_20 s * s ^ 4 + CA_20 s * CM1_11 s * s ^ 4 + CA_20 s * CM1_20 s * s ^ 4
    + 10 * CA_11 s * CM1_20 s * s ^ 2 + 10 * CA_20 s * CM1_11 s * s ^ 2 + 10 * CA_20 s * CM1_20 s *
    s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `a2 · b2 · l0` of pieces. -/
def Sa2_b2_l0_50 (s : ℝ) : ℝ := 9 * CA_20 s * CM1_20 s + CA_20 s * CM1_20 s * s ^ 4 + 10 * CA_20 s *
    CM1_20 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^4` in the product `a2 · c2` of pieces. -/
def Sa2_c2_04 (s : ℝ) : ℝ := CA_02 s * CM2_02 s

/-- Coefficient of `y₀^1 y₁^3` in the product `a2 · c2` of pieces. -/
def Sa2_c2_13 (s : ℝ) : ℝ := CA_02 s * CM2_11 s + CA_11 s * CM2_02 s

/-- Coefficient of `y₀^2 y₁^2` in the product `a2 · c2` of pieces. -/
def Sa2_c2_22 (s : ℝ) : ℝ := CA_02 s * CM2_20 s + CA_11 s * CM2_11 s + CA_20 s * CM2_02 s

/-- Coefficient of `y₀^3 y₁^1` in the product `a2 · c2` of pieces. -/
def Sa2_c2_31 (s : ℝ) : ℝ := CA_11 s * CM2_20 s + CA_20 s * CM2_11 s

/-- Coefficient of `y₀^4 y₁^0` in the product `a2 · c2` of pieces. -/
def Sa2_c2_40 (s : ℝ) : ℝ := CA_20 s * CM2_20 s

/-- Coefficient of `y₀^0 y₁^5` in the product `a2 · c3` of pieces. -/
def Sa2_c3_05 (s : ℝ) : ℝ := CA_02 s * CM2_03 s

/-- Coefficient of `y₀^1 y₁^4` in the product `a2 · c3` of pieces. -/
def Sa2_c3_14 (s : ℝ) : ℝ := CA_02 s * CM2_12 s + CA_11 s * CM2_03 s

/-- Coefficient of `y₀^2 y₁^3` in the product `a2 · c3` of pieces. -/
def Sa2_c3_23 (s : ℝ) : ℝ := CA_02 s * CM2_21 s + CA_11 s * CM2_12 s + CA_20 s * CM2_03 s

/-- Coefficient of `y₀^3 y₁^2` in the product `a2 · c3` of pieces. -/
def Sa2_c3_32 (s : ℝ) : ℝ := CA_02 s * CM2_30 s + CA_11 s * CM2_21 s + CA_20 s * CM2_12 s

/-- Coefficient of `y₀^4 y₁^1` in the product `a2 · c3` of pieces. -/
def Sa2_c3_41 (s : ℝ) : ℝ := CA_11 s * CM2_30 s + CA_20 s * CM2_21 s

/-- Coefficient of `y₀^5 y₁^0` in the product `a2 · c3` of pieces. -/
def Sa2_c3_50 (s : ℝ) : ℝ := CA_20 s * CM2_30 s

/-- Coefficient of `y₀^0 y₁^3` in the product `a2 · l0` of pieces. -/
def Sa2_l0_03 (s : ℝ) : ℝ := 9 * CA_02 s + CA_02 s * s ^ 4 + 10 * CA_02 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^2` in the product `a2 · l0` of pieces. -/
def Sa2_l0_12 (s : ℝ) : ℝ := 9 * CA_02 s + 9 * CA_11 s + CA_02 s * s ^ 4 + CA_11 s * s ^ 4 + 10 *
    CA_02 s * s ^ 2 + 10 * CA_11 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^1` in the product `a2 · l0` of pieces. -/
def Sa2_l0_21 (s : ℝ) : ℝ := 9 * CA_11 s + 9 * CA_20 s + CA_11 s * s ^ 4 + CA_20 s * s ^ 4 + 10 *
    CA_11 s * s ^ 2 + 10 * CA_20 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^0` in the product `a2 · l0` of pieces. -/
def Sa2_l0_30 (s : ℝ) : ℝ := 9 * CA_20 s + CA_20 s * s ^ 4 + 10 * CA_20 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^4` in the product `a2 · l0 · l0` of pieces. -/
def Sa2_l0_l0_04 (s : ℝ) : ℝ := 81 * CA_02 s + CA_02 s * s ^ 8 + 20 * CA_02 s * s ^ 6 + 118 * CA_02
    s * s ^ 4 + 180 * CA_02 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^3` in the product `a2 · l0 · l0` of pieces. -/
def Sa2_l0_l0_13 (s : ℝ) : ℝ := 81 * CA_11 s + 162 * CA_02 s + CA_11 s * s ^ 8 + 2 * CA_02 s * s ^ 8
    + 20 * CA_11 s * s ^ 6 + 40 * CA_02 s * s ^ 6 + 118 * CA_11 s * s ^ 4 + 180 * CA_11 s * s ^ 2 +
    236 * CA_02 s * s ^ 4 + 360 * CA_02 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^2` in the product `a2 · l0 · l0` of pieces. -/
def Sa2_l0_l0_22 (s : ℝ) : ℝ := 81 * CA_02 s + 81 * CA_20 s + 162 * CA_11 s + CA_02 s * s ^ 8 +
    CA_20 s * s ^ 8 + 2 * CA_11 s * s ^ 8 + 20 * CA_02 s * s ^ 6 + 20 * CA_20 s * s ^ 6 + 40 * CA_11
    s * s ^ 6 + 118 * CA_02 s * s ^ 4 + 118 * CA_20 s * s ^ 4 + 180 * CA_02 s * s ^ 2 + 180 * CA_20
    s * s ^ 2 + 236 * CA_11 s * s ^ 4 + 360 * CA_11 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^1` in the product `a2 · l0 · l0` of pieces. -/
def Sa2_l0_l0_31 (s : ℝ) : ℝ := 81 * CA_11 s + 162 * CA_20 s + CA_11 s * s ^ 8 + 2 * CA_20 s * s ^ 8
    + 20 * CA_11 s * s ^ 6 + 40 * CA_20 s * s ^ 6 + 118 * CA_11 s * s ^ 4 + 180 * CA_11 s * s ^ 2 +
    236 * CA_20 s * s ^ 4 + 360 * CA_20 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^0` in the product `a2 · l0 · l0` of pieces. -/
def Sa2_l0_l0_40 (s : ℝ) : ℝ := 81 * CA_20 s + CA_20 s * s ^ 8 + 20 * CA_20 s * s ^ 6 + 118 * CA_20
    s * s ^ 4 + 180 * CA_20 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `a2 · l0 · l0 · l0` of pieces. -/
def Sa2_l0_l0_l0_05 (s : ℝ) : ℝ := 729 * CA_02 s + CA_02 s * s ^ 12 + 30 * CA_02 s * s ^ 10 + 327 *
    CA_02 s * s ^ 8 + 1540 * CA_02 s * s ^ 6 + 2430 * CA_02 s * s ^ 2 + 2943 * CA_02 s * s ^ 4

/-- Coefficient of `y₀^1 y₁^4` in the product `a2 · l0 · l0 · l0` of pieces. -/
def Sa2_l0_l0_l0_14 (s : ℝ) : ℝ := 729 * CA_11 s + 2187 * CA_02 s + CA_11 s * s ^ 12 + 3 * CA_02 s *
    s ^ 12 + 30 * CA_11 s * s ^ 10 + 90 * CA_02 s * s ^ 10 + 327 * CA_11 s * s ^ 8 + 981 * CA_02 s *
    s ^ 8 + 1540 * CA_11 s * s ^ 6 + 2430 * CA_11 s * s ^ 2 + 2943 * CA_11 s * s ^ 4 + 4620 * CA_02
    s * s ^ 6 + 7290 * CA_02 s * s ^ 2 + 8829 * CA_02 s * s ^ 4

/-- Coefficient of `y₀^2 y₁^3` in the product `a2 · l0 · l0 · l0` of pieces. -/
def Sa2_l0_l0_l0_23 (s : ℝ) : ℝ := 729 * CA_20 s + 2187 * CA_02 s + 2187 * CA_11 s + CA_20 s * s ^
    12 + 3 * CA_02 s * s ^ 12 + 3 * CA_11 s * s ^ 12 + 30 * CA_20 s * s ^ 10 + 90 * CA_02 s * s ^ 10
    + 90 * CA_11 s * s ^ 10 + 327 * CA_20 s * s ^ 8 + 981 * CA_02 s * s ^ 8 + 981 * CA_11 s * s ^ 8
    + 1540 * CA_20 s * s ^ 6 + 2430 * CA_20 s * s ^ 2 + 2943 * CA_20 s * s ^ 4 + 4620 * CA_02 s * s
    ^ 6 + 4620 * CA_11 s * s ^ 6 + 7290 * CA_02 s * s ^ 2 + 7290 * CA_11 s * s ^ 2 + 8829 * CA_02 s
    * s ^ 4 + 8829 * CA_11 s * s ^ 4

/-- Coefficient of `y₀^3 y₁^2` in the product `a2 · l0 · l0 · l0` of pieces. -/
def Sa2_l0_l0_l0_32 (s : ℝ) : ℝ := 729 * CA_02 s + 2187 * CA_11 s + 2187 * CA_20 s + CA_02 s * s ^
    12 + 3 * CA_11 s * s ^ 12 + 3 * CA_20 s * s ^ 12 + 30 * CA_02 s * s ^ 10 + 90 * CA_11 s * s ^ 10
    + 90 * CA_20 s * s ^ 10 + 327 * CA_02 s * s ^ 8 + 981 * CA_11 s * s ^ 8 + 981 * CA_20 s * s ^ 8
    + 1540 * CA_02 s * s ^ 6 + 2430 * CA_02 s * s ^ 2 + 2943 * CA_02 s * s ^ 4 + 4620 * CA_11 s * s
    ^ 6 + 4620 * CA_20 s * s ^ 6 + 7290 * CA_11 s * s ^ 2 + 7290 * CA_20 s * s ^ 2 + 8829 * CA_11 s
    * s ^ 4 + 8829 * CA_20 s * s ^ 4

/-- Coefficient of `y₀^4 y₁^1` in the product `a2 · l0 · l0 · l0` of pieces. -/
def Sa2_l0_l0_l0_41 (s : ℝ) : ℝ := 729 * CA_11 s + 2187 * CA_20 s + CA_11 s * s ^ 12 + 3 * CA_20 s *
    s ^ 12 + 30 * CA_11 s * s ^ 10 + 90 * CA_20 s * s ^ 10 + 327 * CA_11 s * s ^ 8 + 981 * CA_20 s *
    s ^ 8 + 1540 * CA_11 s * s ^ 6 + 2430 * CA_11 s * s ^ 2 + 2943 * CA_11 s * s ^ 4 + 4620 * CA_20
    s * s ^ 6 + 7290 * CA_20 s * s ^ 2 + 8829 * CA_20 s * s ^ 4

/-- Coefficient of `y₀^5 y₁^0` in the product `a2 · l0 · l0 · l0` of pieces. -/
def Sa2_l0_l0_l0_50 (s : ℝ) : ℝ := 729 * CA_20 s + CA_20 s * s ^ 12 + 30 * CA_20 s * s ^ 10 + 327 *
    CA_20 s * s ^ 8 + 1540 * CA_20 s * s ^ 6 + 2430 * CA_20 s * s ^ 2 + 2943 * CA_20 s * s ^ 4

/-- Coefficient of `y₀^0 y₁^5` in the product `a2 · l0 · l0 · l3` of pieces. -/
def Sa2_l0_l0_l3_05 (s : ℝ) : ℝ := -243 * CA_02 s + CA_02 s * s ^ 10 + CA_02 s * s ^ 11 - 459 *
    CA_02 s * s ^ 2 - 174 * CA_02 s * s ^ 4 + 17 * CA_02 s * s ^ 8 + 25 * CA_02 s * s ^ 9 + 58 *
    CA_02 s * s ^ 6 + 218 * CA_02 s * s ^ 7 + 405 * CA_02 s * s + 770 * CA_02 s * s ^ 5 + 981 *
    CA_02 s * s ^ 3

/-- Coefficient of `y₀^1 y₁^4` in the product `a2 · l0 · l0 · l3` of pieces. -/
def Sa2_l0_l0_l3_14 (s : ℝ) : ℝ := -243 * CA_02 s - 243 * CA_11 s + CA_02 s * s ^ 10 + CA_11 s * s ^
    10 + CA_11 s * s ^ 11 - 459 * CA_02 s * s ^ 2 - 459 * CA_11 s * s ^ 2 - 174 * CA_02 s * s ^ 4 -
    174 * CA_11 s * s ^ 4 + 3 * CA_02 s * s ^ 11 + 17 * CA_02 s * s ^ 8 + 17 * CA_11 s * s ^ 8 + 25
    * CA_11 s * s ^ 9 + 58 * CA_02 s * s ^ 6 + 58 * CA_11 s * s ^ 6 + 75 * CA_02 s * s ^ 9 + 218 *
    CA_11 s * s ^ 7 + 405 * CA_11 s * s + 654 * CA_02 s * s ^ 7 + 770 * CA_11 s * s ^ 5 + 981 *
    CA_11 s * s ^ 3 + 1215 * CA_02 s * s + 2310 * CA_02 s * s ^ 5 + 2943 * CA_02 s * s ^ 3

/-- Coefficient of `y₀^2 y₁^3` in the product `a2 · l0 · l0 · l3` of pieces. -/
def Sa2_l0_l0_l3_23 (s : ℝ) : ℝ := -243 * CA_11 s - 243 * CA_20 s + 243 * CA_02 s + CA_11 s * s ^ 10
    + CA_20 s * s ^ 10 + CA_20 s * s ^ 11 - CA_02 s * s ^ 10 - 459 * CA_11 s * s ^ 2 - 459 * CA_20 s
    * s ^ 2 - 174 * CA_11 s * s ^ 4 - 174 * CA_20 s * s ^ 4 - 58 * CA_02 s * s ^ 6 - 17 * CA_02 s *
    s ^ 8 + 3 * CA_02 s * s ^ 11 + 3 * CA_11 s * s ^ 11 + 17 * CA_11 s * s ^ 8 + 17 * CA_20 s * s ^
    8 + 25 * CA_20 s * s ^ 9 + 58 * CA_11 s * s ^ 6 + 58 * CA_20 s * s ^ 6 + 75 * CA_02 s * s ^ 9 +
    75 * CA_11 s * s ^ 9 + 174 * CA_02 s * s ^ 4 + 218 * CA_20 s * s ^ 7 + 405 * CA_20 s * s + 459 *
    CA_02 s * s ^ 2 + 654 * CA_02 s * s ^ 7 + 654 * CA_11 s * s ^ 7 + 770 * CA_20 s * s ^ 5 + 981 *
    CA_20 s * s ^ 3 + 1215 * CA_02 s * s + 1215 * CA_11 s * s + 2310 * CA_02 s * s ^ 5 + 2310 *
    CA_11 s * s ^ 5 + 2943 * CA_02 s * s ^ 3 + 2943 * CA_11 s * s ^ 3

/-- Coefficient of `y₀^3 y₁^2` in the product `a2 · l0 · l0 · l3` of pieces. -/
def Sa2_l0_l0_l3_32 (s : ℝ) : ℝ := -243 * CA_20 s + 243 * CA_02 s + 243 * CA_11 s + CA_02 s * s ^ 11
    + CA_20 s * s ^ 10 - CA_02 s * s ^ 10 - CA_11 s * s ^ 10 - 459 * CA_20 s * s ^ 2 - 174 * CA_20 s
    * s ^ 4 - 58 * CA_02 s * s ^ 6 - 58 * CA_11 s * s ^ 6 - 17 * CA_02 s * s ^ 8 - 17 * CA_11 s * s
    ^ 8 + 3 * CA_11 s * s ^ 11 + 3 * CA_20 s * s ^ 11 + 17 * CA_20 s * s ^ 8 + 25 * CA_02 s * s ^ 9
    + 58 * CA_20 s * s ^ 6 + 75 * CA_11 s * s ^ 9 + 75 * CA_20 s * s ^ 9 + 174 * CA_02 s * s ^ 4 +
    174 * CA_11 s * s ^ 4 + 218 * CA_02 s * s ^ 7 + 405 * CA_02 s * s + 459 * CA_02 s * s ^ 2 + 459
    * CA_11 s * s ^ 2 + 654 * CA_11 s * s ^ 7 + 654 * CA_20 s * s ^ 7 + 770 * CA_02 s * s ^ 5 + 981
    * CA_02 s * s ^ 3 + 1215 * CA_11 s * s + 1215 * CA_20 s * s + 2310 * CA_11 s * s ^ 5 + 2310 *
    CA_20 s * s ^ 5 + 2943 * CA_11 s * s ^ 3 + 2943 * CA_20 s * s ^ 3

/-- Coefficient of `y₀^4 y₁^1` in the product `a2 · l0 · l0 · l3` of pieces. -/
def Sa2_l0_l0_l3_41 (s : ℝ) : ℝ := 243 * CA_11 s + 243 * CA_20 s + CA_11 s * s ^ 11 - CA_11 s * s ^
    10 - CA_20 s * s ^ 10 - 58 * CA_11 s * s ^ 6 - 58 * CA_20 s * s ^ 6 - 17 * CA_11 s * s ^ 8 - 17
    * CA_20 s * s ^ 8 + 3 * CA_20 s * s ^ 11 + 25 * CA_11 s * s ^ 9 + 75 * CA_20 s * s ^ 9 + 174 *
    CA_11 s * s ^ 4 + 174 * CA_20 s * s ^ 4 + 218 * CA_11 s * s ^ 7 + 405 * CA_11 s * s + 459 *
    CA_11 s * s ^ 2 + 459 * CA_20 s * s ^ 2 + 654 * CA_20 s * s ^ 7 + 770 * CA_11 s * s ^ 5 + 981 *
    CA_11 s * s ^ 3 + 1215 * CA_20 s * s + 2310 * CA_20 s * s ^ 5 + 2943 * CA_20 s * s ^ 3

/-- Coefficient of `y₀^5 y₁^0` in the product `a2 · l0 · l0 · l3` of pieces. -/
def Sa2_l0_l0_l3_50 (s : ℝ) : ℝ := 243 * CA_20 s + CA_20 s * s ^ 11 - CA_20 s * s ^ 10 - 58 * CA_20
    s * s ^ 6 - 17 * CA_20 s * s ^ 8 + 25 * CA_20 s * s ^ 9 + 174 * CA_20 s * s ^ 4 + 218 * CA_20 s
    * s ^ 7 + 405 * CA_20 s * s + 459 * CA_20 s * s ^ 2 + 770 * CA_20 s * s ^ 5 + 981 * CA_20 s * s
    ^ 3

/-- Coefficient of `y₀^0 y₁^4` in the product `a2 · l0 · l2` of pieces. -/
def Sa2_l0_l2_04 (s : ℝ) : ℝ := 54 * CA_02 s + 2 * CA_02 s * s ^ 6 + 4 * CA_02 s * s ^ 5 + 26 *
    CA_02 s * s ^ 4 + 36 * CA_02 s * s + 40 * CA_02 s * s ^ 3 + 78 * CA_02 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^3` in the product `a2 · l0 · l2` of pieces. -/
def Sa2_l0_l2_13 (s : ℝ) : ℝ := 54 * CA_11 s + 108 * CA_02 s + 2 * CA_11 s * s ^ 6 + 4 * CA_02 s * s
    ^ 6 + 4 * CA_11 s * s ^ 5 + 26 * CA_11 s * s ^ 4 + 36 * CA_11 s * s + 40 * CA_11 s * s ^ 3 + 52
    * CA_02 s * s ^ 4 + 78 * CA_11 s * s ^ 2 + 156 * CA_02 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^2` in the product `a2 · l0 · l2` of pieces. -/
def Sa2_l0_l2_22 (s : ℝ) : ℝ := 54 * CA_02 s + 54 * CA_20 s + 108 * CA_11 s - 40 * CA_02 s * s ^ 3 -
    36 * CA_02 s * s - 4 * CA_02 s * s ^ 5 + 2 * CA_02 s * s ^ 6 + 2 * CA_20 s * s ^ 6 + 4 * CA_11 s
    * s ^ 6 + 4 * CA_20 s * s ^ 5 + 26 * CA_02 s * s ^ 4 + 26 * CA_20 s * s ^ 4 + 36 * CA_20 s * s +
    40 * CA_20 s * s ^ 3 + 52 * CA_11 s * s ^ 4 + 78 * CA_02 s * s ^ 2 + 78 * CA_20 s * s ^ 2 + 156
    * CA_11 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^1` in the product `a2 · l0 · l2` of pieces. -/
def Sa2_l0_l2_31 (s : ℝ) : ℝ := 54 * CA_11 s + 108 * CA_20 s - 40 * CA_11 s * s ^ 3 - 36 * CA_11 s *
    s - 4 * CA_11 s * s ^ 5 + 2 * CA_11 s * s ^ 6 + 4 * CA_20 s * s ^ 6 + 26 * CA_11 s * s ^ 4 + 52
    * CA_20 s * s ^ 4 + 78 * CA_11 s * s ^ 2 + 156 * CA_20 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^0` in the product `a2 · l0 · l2` of pieces. -/
def Sa2_l0_l2_40 (s : ℝ) : ℝ := 54 * CA_20 s - 40 * CA_20 s * s ^ 3 - 36 * CA_20 s * s - 4 * CA_20 s
    * s ^ 5 + 2 * CA_20 s * s ^ 6 + 26 * CA_20 s * s ^ 4 + 78 * CA_20 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^3` in the product `a2 · l3` of pieces. -/
def Sa2_l3_03 (s : ℝ) : ℝ := -3 * CA_02 s + CA_02 s * s ^ 2 + CA_02 s * s ^ 3 + 5 * CA_02 s * s

/-- Coefficient of `y₀^1 y₁^2` in the product `a2 · l3` of pieces. -/
def Sa2_l3_12 (s : ℝ) : ℝ := -3 * CA_11 s + 3 * CA_02 s + CA_02 s * s ^ 3 + CA_11 s * s ^ 2 + CA_11
    s * s ^ 3 - CA_02 s * s ^ 2 + 5 * CA_02 s * s + 5 * CA_11 s * s

/-- Coefficient of `y₀^2 y₁^1` in the product `a2 · l3` of pieces. -/
def Sa2_l3_21 (s : ℝ) : ℝ := -3 * CA_20 s + 3 * CA_11 s + CA_11 s * s ^ 3 + CA_20 s * s ^ 2 + CA_20
    s * s ^ 3 - CA_11 s * s ^ 2 + 5 * CA_11 s * s + 5 * CA_20 s * s

/-- Coefficient of `y₀^3 y₁^0` in the product `a2 · l3` of pieces. -/
def Sa2_l3_30 (s : ℝ) : ℝ := 3 * CA_20 s + CA_20 s * s ^ 3 - CA_20 s * s ^ 2 + 5 * CA_20 s * s

/-- Coefficient of `y₀^0 y₁^5` in the product `a3 · c2` of pieces. -/
def Sa3_c2_05 (s : ℝ) : ℝ := CA_03 s * CM2_02 s

/-- Coefficient of `y₀^1 y₁^4` in the product `a3 · c2` of pieces. -/
def Sa3_c2_14 (s : ℝ) : ℝ := CA_03 s * CM2_11 s + CA_12 s * CM2_02 s

/-- Coefficient of `y₀^2 y₁^3` in the product `a3 · c2` of pieces. -/
def Sa3_c2_23 (s : ℝ) : ℝ := CA_03 s * CM2_20 s + CA_12 s * CM2_11 s + CA_21 s * CM2_02 s

/-- Coefficient of `y₀^3 y₁^2` in the product `a3 · c2` of pieces. -/
def Sa3_c2_32 (s : ℝ) : ℝ := CA_12 s * CM2_20 s + CA_21 s * CM2_11 s + CA_30 s * CM2_02 s

/-- Coefficient of `y₀^4 y₁^1` in the product `a3 · c2` of pieces. -/
def Sa3_c2_41 (s : ℝ) : ℝ := CA_21 s * CM2_20 s + CA_30 s * CM2_11 s

/-- Coefficient of `y₀^5 y₁^0` in the product `a3 · c2` of pieces. -/
def Sa3_c2_50 (s : ℝ) : ℝ := CA_30 s * CM2_20 s

/-- Coefficient of `y₀^0 y₁^4` in the product `a3 · l0` of pieces. -/
def Sa3_l0_04 (s : ℝ) : ℝ := 9 * CA_03 s + CA_03 s * s ^ 4 + 10 * CA_03 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^3` in the product `a3 · l0` of pieces. -/
def Sa3_l0_13 (s : ℝ) : ℝ := 9 * CA_03 s + 9 * CA_12 s + CA_03 s * s ^ 4 + CA_12 s * s ^ 4 + 10 *
    CA_03 s * s ^ 2 + 10 * CA_12 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^2` in the product `a3 · l0` of pieces. -/
def Sa3_l0_22 (s : ℝ) : ℝ := 9 * CA_12 s + 9 * CA_21 s + CA_12 s * s ^ 4 + CA_21 s * s ^ 4 + 10 *
    CA_12 s * s ^ 2 + 10 * CA_21 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^1` in the product `a3 · l0` of pieces. -/
def Sa3_l0_31 (s : ℝ) : ℝ := 9 * CA_21 s + 9 * CA_30 s + CA_21 s * s ^ 4 + CA_30 s * s ^ 4 + 10 *
    CA_21 s * s ^ 2 + 10 * CA_30 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^0` in the product `a3 · l0` of pieces. -/
def Sa3_l0_40 (s : ℝ) : ℝ := 9 * CA_30 s + CA_30 s * s ^ 4 + 10 * CA_30 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `a3 · l0 · l0` of pieces. -/
def Sa3_l0_l0_05 (s : ℝ) : ℝ := 81 * CA_03 s + CA_03 s * s ^ 8 + 20 * CA_03 s * s ^ 6 + 118 * CA_03
    s * s ^ 4 + 180 * CA_03 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `a3 · l0 · l0` of pieces. -/
def Sa3_l0_l0_14 (s : ℝ) : ℝ := 81 * CA_12 s + 162 * CA_03 s + CA_12 s * s ^ 8 + 2 * CA_03 s * s ^ 8
    + 20 * CA_12 s * s ^ 6 + 40 * CA_03 s * s ^ 6 + 118 * CA_12 s * s ^ 4 + 180 * CA_12 s * s ^ 2 +
    236 * CA_03 s * s ^ 4 + 360 * CA_03 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `a3 · l0 · l0` of pieces. -/
def Sa3_l0_l0_23 (s : ℝ) : ℝ := 81 * CA_03 s + 81 * CA_21 s + 162 * CA_12 s + CA_03 s * s ^ 8 +
    CA_21 s * s ^ 8 + 2 * CA_12 s * s ^ 8 + 20 * CA_03 s * s ^ 6 + 20 * CA_21 s * s ^ 6 + 40 * CA_12
    s * s ^ 6 + 118 * CA_03 s * s ^ 4 + 118 * CA_21 s * s ^ 4 + 180 * CA_03 s * s ^ 2 + 180 * CA_21
    s * s ^ 2 + 236 * CA_12 s * s ^ 4 + 360 * CA_12 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `a3 · l0 · l0` of pieces. -/
def Sa3_l0_l0_32 (s : ℝ) : ℝ := 81 * CA_12 s + 81 * CA_30 s + 162 * CA_21 s + CA_12 s * s ^ 8 +
    CA_30 s * s ^ 8 + 2 * CA_21 s * s ^ 8 + 20 * CA_12 s * s ^ 6 + 20 * CA_30 s * s ^ 6 + 40 * CA_21
    s * s ^ 6 + 118 * CA_12 s * s ^ 4 + 118 * CA_30 s * s ^ 4 + 180 * CA_12 s * s ^ 2 + 180 * CA_30
    s * s ^ 2 + 236 * CA_21 s * s ^ 4 + 360 * CA_21 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `a3 · l0 · l0` of pieces. -/
def Sa3_l0_l0_41 (s : ℝ) : ℝ := 81 * CA_21 s + 162 * CA_30 s + CA_21 s * s ^ 8 + 2 * CA_30 s * s ^ 8
    + 20 * CA_21 s * s ^ 6 + 40 * CA_30 s * s ^ 6 + 118 * CA_21 s * s ^ 4 + 180 * CA_21 s * s ^ 2 +
    236 * CA_30 s * s ^ 4 + 360 * CA_30 s * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `a3 · l0 · l0` of pieces. -/
def Sa3_l0_l0_50 (s : ℝ) : ℝ := 81 * CA_30 s + CA_30 s * s ^ 8 + 20 * CA_30 s * s ^ 6 + 118 * CA_30
    s * s ^ 4 + 180 * CA_30 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `a3 · l0 · l2` of pieces. -/
def Sa3_l0_l2_05 (s : ℝ) : ℝ := 54 * CA_03 s + 2 * CA_03 s * s ^ 6 + 4 * CA_03 s * s ^ 5 + 26 *
    CA_03 s * s ^ 4 + 36 * CA_03 s * s + 40 * CA_03 s * s ^ 3 + 78 * CA_03 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `a3 · l0 · l2` of pieces. -/
def Sa3_l0_l2_14 (s : ℝ) : ℝ := 54 * CA_12 s + 108 * CA_03 s + 2 * CA_12 s * s ^ 6 + 4 * CA_03 s * s
    ^ 6 + 4 * CA_12 s * s ^ 5 + 26 * CA_12 s * s ^ 4 + 36 * CA_12 s * s + 40 * CA_12 s * s ^ 3 + 52
    * CA_03 s * s ^ 4 + 78 * CA_12 s * s ^ 2 + 156 * CA_03 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `a3 · l0 · l2` of pieces. -/
def Sa3_l0_l2_23 (s : ℝ) : ℝ := 54 * CA_03 s + 54 * CA_21 s + 108 * CA_12 s - 40 * CA_03 s * s ^ 3 -
    36 * CA_03 s * s - 4 * CA_03 s * s ^ 5 + 2 * CA_03 s * s ^ 6 + 2 * CA_21 s * s ^ 6 + 4 * CA_12 s
    * s ^ 6 + 4 * CA_21 s * s ^ 5 + 26 * CA_03 s * s ^ 4 + 26 * CA_21 s * s ^ 4 + 36 * CA_21 s * s +
    40 * CA_21 s * s ^ 3 + 52 * CA_12 s * s ^ 4 + 78 * CA_03 s * s ^ 2 + 78 * CA_21 s * s ^ 2 + 156
    * CA_12 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `a3 · l0 · l2` of pieces. -/
def Sa3_l0_l2_32 (s : ℝ) : ℝ := 54 * CA_12 s + 54 * CA_30 s + 108 * CA_21 s - 40 * CA_12 s * s ^ 3 -
    36 * CA_12 s * s - 4 * CA_12 s * s ^ 5 + 2 * CA_12 s * s ^ 6 + 2 * CA_30 s * s ^ 6 + 4 * CA_21 s
    * s ^ 6 + 4 * CA_30 s * s ^ 5 + 26 * CA_12 s * s ^ 4 + 26 * CA_30 s * s ^ 4 + 36 * CA_30 s * s +
    40 * CA_30 s * s ^ 3 + 52 * CA_21 s * s ^ 4 + 78 * CA_12 s * s ^ 2 + 78 * CA_30 s * s ^ 2 + 156
    * CA_21 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `a3 · l0 · l2` of pieces. -/
def Sa3_l0_l2_41 (s : ℝ) : ℝ := 54 * CA_21 s + 108 * CA_30 s - 40 * CA_21 s * s ^ 3 - 36 * CA_21 s *
    s - 4 * CA_21 s * s ^ 5 + 2 * CA_21 s * s ^ 6 + 4 * CA_30 s * s ^ 6 + 26 * CA_21 s * s ^ 4 + 52
    * CA_30 s * s ^ 4 + 78 * CA_21 s * s ^ 2 + 156 * CA_30 s * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `a3 · l0 · l2` of pieces. -/
def Sa3_l0_l2_50 (s : ℝ) : ℝ := 54 * CA_30 s - 40 * CA_30 s * s ^ 3 - 36 * CA_30 s * s - 4 * CA_30 s
    * s ^ 5 + 2 * CA_30 s * s ^ 6 + 26 * CA_30 s * s ^ 4 + 78 * CA_30 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^4` in the product `a3 · l3` of pieces. -/
def Sa3_l3_04 (s : ℝ) : ℝ := -3 * CA_03 s + CA_03 s * s ^ 2 + CA_03 s * s ^ 3 + 5 * CA_03 s * s

/-- Coefficient of `y₀^1 y₁^3` in the product `a3 · l3` of pieces. -/
def Sa3_l3_13 (s : ℝ) : ℝ := -3 * CA_12 s + 3 * CA_03 s + CA_03 s * s ^ 3 + CA_12 s * s ^ 2 + CA_12
    s * s ^ 3 - CA_03 s * s ^ 2 + 5 * CA_03 s * s + 5 * CA_12 s * s

/-- Coefficient of `y₀^2 y₁^2` in the product `a3 · l3` of pieces. -/
def Sa3_l3_22 (s : ℝ) : ℝ := -3 * CA_21 s + 3 * CA_12 s + CA_12 s * s ^ 3 + CA_21 s * s ^ 2 + CA_21
    s * s ^ 3 - CA_12 s * s ^ 2 + 5 * CA_12 s * s + 5 * CA_21 s * s

/-- Coefficient of `y₀^3 y₁^1` in the product `a3 · l3` of pieces. -/
def Sa3_l3_31 (s : ℝ) : ℝ := -3 * CA_30 s + 3 * CA_21 s + CA_21 s * s ^ 3 + CA_30 s * s ^ 2 + CA_30
    s * s ^ 3 - CA_21 s * s ^ 2 + 5 * CA_21 s * s + 5 * CA_30 s * s

/-- Coefficient of `y₀^4 y₁^0` in the product `a3 · l3` of pieces. -/
def Sa3_l3_40 (s : ℝ) : ℝ := 3 * CA_30 s + CA_30 s * s ^ 3 - CA_30 s * s ^ 2 + 5 * CA_30 s * s

/-- Coefficient of `y₀^0 y₁^5` in the product `a4 · l0` of pieces. -/
def Sa4_l0_05 (s : ℝ) : ℝ := 9 * CA_04 s + CA_04 s * s ^ 4 + 10 * CA_04 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `a4 · l0` of pieces. -/
def Sa4_l0_14 (s : ℝ) : ℝ := 9 * CA_04 s + 9 * CA_13 s + CA_04 s * s ^ 4 + CA_13 s * s ^ 4 + 10 *
    CA_04 s * s ^ 2 + 10 * CA_13 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `a4 · l0` of pieces. -/
def Sa4_l0_23 (s : ℝ) : ℝ := 9 * CA_13 s + 9 * CA_22 s + CA_13 s * s ^ 4 + CA_22 s * s ^ 4 + 10 *
    CA_13 s * s ^ 2 + 10 * CA_22 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `a4 · l0` of pieces. -/
def Sa4_l0_32 (s : ℝ) : ℝ := 9 * CA_22 s + 9 * CA_31 s + CA_22 s * s ^ 4 + CA_31 s * s ^ 4 + 10 *
    CA_22 s * s ^ 2 + 10 * CA_31 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `a4 · l0` of pieces. -/
def Sa4_l0_41 (s : ℝ) : ℝ := 9 * CA_31 s + 9 * CA_40 s + CA_31 s * s ^ 4 + CA_40 s * s ^ 4 + 10 *
    CA_31 s * s ^ 2 + 10 * CA_40 s * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `a4 · l0` of pieces. -/
def Sa4_l0_50 (s : ℝ) : ℝ := 9 * CA_40 s + CA_40 s * s ^ 4 + 10 * CA_40 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `a4 · l3` of pieces. -/
def Sa4_l3_05 (s : ℝ) : ℝ := -3 * CA_04 s + CA_04 s * s ^ 2 + CA_04 s * s ^ 3 + 5 * CA_04 s * s

/-- Coefficient of `y₀^1 y₁^4` in the product `a4 · l3` of pieces. -/
def Sa4_l3_14 (s : ℝ) : ℝ := -3 * CA_13 s + 3 * CA_04 s + CA_04 s * s ^ 3 + CA_13 s * s ^ 2 + CA_13
    s * s ^ 3 - CA_04 s * s ^ 2 + 5 * CA_04 s * s + 5 * CA_13 s * s

/-- Coefficient of `y₀^2 y₁^3` in the product `a4 · l3` of pieces. -/
def Sa4_l3_23 (s : ℝ) : ℝ := -3 * CA_22 s + 3 * CA_13 s + CA_13 s * s ^ 3 + CA_22 s * s ^ 2 + CA_22
    s * s ^ 3 - CA_13 s * s ^ 2 + 5 * CA_13 s * s + 5 * CA_22 s * s

/-- Coefficient of `y₀^3 y₁^2` in the product `a4 · l3` of pieces. -/
def Sa4_l3_32 (s : ℝ) : ℝ := -3 * CA_31 s + 3 * CA_22 s + CA_22 s * s ^ 3 + CA_31 s * s ^ 2 + CA_31
    s * s ^ 3 - CA_22 s * s ^ 2 + 5 * CA_22 s * s + 5 * CA_31 s * s

/-- Coefficient of `y₀^4 y₁^1` in the product `a4 · l3` of pieces. -/
def Sa4_l3_41 (s : ℝ) : ℝ := -3 * CA_40 s + 3 * CA_31 s + CA_31 s * s ^ 3 + CA_40 s * s ^ 2 + CA_40
    s * s ^ 3 - CA_31 s * s ^ 2 + 5 * CA_31 s * s + 5 * CA_40 s * s

/-- Coefficient of `y₀^5 y₁^0` in the product `a4 · l3` of pieces. -/
def Sa4_l3_50 (s : ℝ) : ℝ := 3 * CA_40 s + CA_40 s * s ^ 3 - CA_40 s * s ^ 2 + 5 * CA_40 s * s

/-- Coefficient of `y₀^0 y₁^4` in the product `b2 · l0 · l0` of pieces. -/
def Sb2_l0_l0_04 (s : ℝ) : ℝ := 81 * CM1_02 s + CM1_02 s * s ^ 8 + 20 * CM1_02 s * s ^ 6 + 118 *
    CM1_02 s * s ^ 4 + 180 * CM1_02 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^3` in the product `b2 · l0 · l0` of pieces. -/
def Sb2_l0_l0_13 (s : ℝ) : ℝ := 81 * CM1_11 s + 162 * CM1_02 s + CM1_11 s * s ^ 8 + 2 * CM1_02 s * s
    ^ 8 + 20 * CM1_11 s * s ^ 6 + 40 * CM1_02 s * s ^ 6 + 118 * CM1_11 s * s ^ 4 + 180 * CM1_11 s *
    s ^ 2 + 236 * CM1_02 s * s ^ 4 + 360 * CM1_02 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^2` in the product `b2 · l0 · l0` of pieces. -/
def Sb2_l0_l0_22 (s : ℝ) : ℝ := 81 * CM1_02 s + 81 * CM1_20 s + 162 * CM1_11 s + CM1_02 s * s ^ 8 +
    CM1_20 s * s ^ 8 + 2 * CM1_11 s * s ^ 8 + 20 * CM1_02 s * s ^ 6 + 20 * CM1_20 s * s ^ 6 + 40 *
    CM1_11 s * s ^ 6 + 118 * CM1_02 s * s ^ 4 + 118 * CM1_20 s * s ^ 4 + 180 * CM1_02 s * s ^ 2 +
    180 * CM1_20 s * s ^ 2 + 236 * CM1_11 s * s ^ 4 + 360 * CM1_11 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^1` in the product `b2 · l0 · l0` of pieces. -/
def Sb2_l0_l0_31 (s : ℝ) : ℝ := 81 * CM1_11 s + 162 * CM1_20 s + CM1_11 s * s ^ 8 + 2 * CM1_20 s * s
    ^ 8 + 20 * CM1_11 s * s ^ 6 + 40 * CM1_20 s * s ^ 6 + 118 * CM1_11 s * s ^ 4 + 180 * CM1_11 s *
    s ^ 2 + 236 * CM1_20 s * s ^ 4 + 360 * CM1_20 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^0` in the product `b2 · l0 · l0` of pieces. -/
def Sb2_l0_l0_40 (s : ℝ) : ℝ := 81 * CM1_20 s + CM1_20 s * s ^ 8 + 20 * CM1_20 s * s ^ 6 + 118 *
    CM1_20 s * s ^ 4 + 180 * CM1_20 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `b3 · l0 · l0` of pieces. -/
def Sb3_l0_l0_05 (s : ℝ) : ℝ := 81 * CM1_03 s + CM1_03 s * s ^ 8 + 20 * CM1_03 s * s ^ 6 + 118 *
    CM1_03 s * s ^ 4 + 180 * CM1_03 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `b3 · l0 · l0` of pieces. -/
def Sb3_l0_l0_14 (s : ℝ) : ℝ := 81 * CM1_12 s + 162 * CM1_03 s + CM1_12 s * s ^ 8 + 2 * CM1_03 s * s
    ^ 8 + 20 * CM1_12 s * s ^ 6 + 40 * CM1_03 s * s ^ 6 + 118 * CM1_12 s * s ^ 4 + 180 * CM1_12 s *
    s ^ 2 + 236 * CM1_03 s * s ^ 4 + 360 * CM1_03 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `b3 · l0 · l0` of pieces. -/
def Sb3_l0_l0_23 (s : ℝ) : ℝ := 81 * CM1_03 s + 81 * CM1_21 s + 162 * CM1_12 s + CM1_03 s * s ^ 8 +
    CM1_21 s * s ^ 8 + 2 * CM1_12 s * s ^ 8 + 20 * CM1_03 s * s ^ 6 + 20 * CM1_21 s * s ^ 6 + 40 *
    CM1_12 s * s ^ 6 + 118 * CM1_03 s * s ^ 4 + 118 * CM1_21 s * s ^ 4 + 180 * CM1_03 s * s ^ 2 +
    180 * CM1_21 s * s ^ 2 + 236 * CM1_12 s * s ^ 4 + 360 * CM1_12 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `b3 · l0 · l0` of pieces. -/
def Sb3_l0_l0_32 (s : ℝ) : ℝ := 81 * CM1_12 s + 81 * CM1_30 s + 162 * CM1_21 s + CM1_12 s * s ^ 8 +
    CM1_30 s * s ^ 8 + 2 * CM1_21 s * s ^ 8 + 20 * CM1_12 s * s ^ 6 + 20 * CM1_30 s * s ^ 6 + 40 *
    CM1_21 s * s ^ 6 + 118 * CM1_12 s * s ^ 4 + 118 * CM1_30 s * s ^ 4 + 180 * CM1_12 s * s ^ 2 +
    180 * CM1_30 s * s ^ 2 + 236 * CM1_21 s * s ^ 4 + 360 * CM1_21 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `b3 · l0 · l0` of pieces. -/
def Sb3_l0_l0_41 (s : ℝ) : ℝ := 81 * CM1_21 s + 162 * CM1_30 s + CM1_21 s * s ^ 8 + 2 * CM1_30 s * s
    ^ 8 + 20 * CM1_21 s * s ^ 6 + 40 * CM1_30 s * s ^ 6 + 118 * CM1_21 s * s ^ 4 + 180 * CM1_21 s *
    s ^ 2 + 236 * CM1_30 s * s ^ 4 + 360 * CM1_30 s * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `b3 · l0 · l0` of pieces. -/
def Sb3_l0_l0_50 (s : ℝ) : ℝ := 81 * CM1_30 s + CM1_30 s * s ^ 8 + 20 * CM1_30 s * s ^ 6 + 118 *
    CM1_30 s * s ^ 4 + 180 * CM1_30 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^3` in the product `c2 · l0` of pieces. -/
def Sc2_l0_03 (s : ℝ) : ℝ := 9 * CM2_02 s + CM2_02 s * s ^ 4 + 10 * CM2_02 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^2` in the product `c2 · l0` of pieces. -/
def Sc2_l0_12 (s : ℝ) : ℝ := 9 * CM2_02 s + 9 * CM2_11 s + CM2_02 s * s ^ 4 + CM2_11 s * s ^ 4 + 10
    * CM2_02 s * s ^ 2 + 10 * CM2_11 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^1` in the product `c2 · l0` of pieces. -/
def Sc2_l0_21 (s : ℝ) : ℝ := 9 * CM2_11 s + 9 * CM2_20 s + CM2_11 s * s ^ 4 + CM2_20 s * s ^ 4 + 10
    * CM2_11 s * s ^ 2 + 10 * CM2_20 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^0` in the product `c2 · l0` of pieces. -/
def Sc2_l0_30 (s : ℝ) : ℝ := 9 * CM2_20 s + CM2_20 s * s ^ 4 + 10 * CM2_20 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `c2 · l0 · l0 · l0` of pieces. -/
def Sc2_l0_l0_l0_05 (s : ℝ) : ℝ := 729 * CM2_02 s + CM2_02 s * s ^ 12 + 30 * CM2_02 s * s ^ 10 + 327
    * CM2_02 s * s ^ 8 + 1540 * CM2_02 s * s ^ 6 + 2430 * CM2_02 s * s ^ 2 + 2943 * CM2_02 s * s ^ 4

/-- Coefficient of `y₀^1 y₁^4` in the product `c2 · l0 · l0 · l0` of pieces. -/
def Sc2_l0_l0_l0_14 (s : ℝ) : ℝ := 729 * CM2_11 s + 2187 * CM2_02 s + CM2_11 s * s ^ 12 + 3 * CM2_02
    s * s ^ 12 + 30 * CM2_11 s * s ^ 10 + 90 * CM2_02 s * s ^ 10 + 327 * CM2_11 s * s ^ 8 + 981 *
    CM2_02 s * s ^ 8 + 1540 * CM2_11 s * s ^ 6 + 2430 * CM2_11 s * s ^ 2 + 2943 * CM2_11 s * s ^ 4 +
    4620 * CM2_02 s * s ^ 6 + 7290 * CM2_02 s * s ^ 2 + 8829 * CM2_02 s * s ^ 4

/-- Coefficient of `y₀^2 y₁^3` in the product `c2 · l0 · l0 · l0` of pieces. -/
def Sc2_l0_l0_l0_23 (s : ℝ) : ℝ := 729 * CM2_20 s + 2187 * CM2_02 s + 2187 * CM2_11 s + CM2_20 s * s
    ^ 12 + 3 * CM2_02 s * s ^ 12 + 3 * CM2_11 s * s ^ 12 + 30 * CM2_20 s * s ^ 10 + 90 * CM2_02 s *
    s ^ 10 + 90 * CM2_11 s * s ^ 10 + 327 * CM2_20 s * s ^ 8 + 981 * CM2_02 s * s ^ 8 + 981 * CM2_11
    s * s ^ 8 + 1540 * CM2_20 s * s ^ 6 + 2430 * CM2_20 s * s ^ 2 + 2943 * CM2_20 s * s ^ 4 + 4620 *
    CM2_02 s * s ^ 6 + 4620 * CM2_11 s * s ^ 6 + 7290 * CM2_02 s * s ^ 2 + 7290 * CM2_11 s * s ^ 2 +
    8829 * CM2_02 s * s ^ 4 + 8829 * CM2_11 s * s ^ 4

/-- Coefficient of `y₀^3 y₁^2` in the product `c2 · l0 · l0 · l0` of pieces. -/
def Sc2_l0_l0_l0_32 (s : ℝ) : ℝ := 729 * CM2_02 s + 2187 * CM2_11 s + 2187 * CM2_20 s + CM2_02 s * s
    ^ 12 + 3 * CM2_11 s * s ^ 12 + 3 * CM2_20 s * s ^ 12 + 30 * CM2_02 s * s ^ 10 + 90 * CM2_11 s *
    s ^ 10 + 90 * CM2_20 s * s ^ 10 + 327 * CM2_02 s * s ^ 8 + 981 * CM2_11 s * s ^ 8 + 981 * CM2_20
    s * s ^ 8 + 1540 * CM2_02 s * s ^ 6 + 2430 * CM2_02 s * s ^ 2 + 2943 * CM2_02 s * s ^ 4 + 4620 *
    CM2_11 s * s ^ 6 + 4620 * CM2_20 s * s ^ 6 + 7290 * CM2_11 s * s ^ 2 + 7290 * CM2_20 s * s ^ 2 +
    8829 * CM2_11 s * s ^ 4 + 8829 * CM2_20 s * s ^ 4

/-- Coefficient of `y₀^4 y₁^1` in the product `c2 · l0 · l0 · l0` of pieces. -/
def Sc2_l0_l0_l0_41 (s : ℝ) : ℝ := 729 * CM2_11 s + 2187 * CM2_20 s + CM2_11 s * s ^ 12 + 3 * CM2_20
    s * s ^ 12 + 30 * CM2_11 s * s ^ 10 + 90 * CM2_20 s * s ^ 10 + 327 * CM2_11 s * s ^ 8 + 981 *
    CM2_20 s * s ^ 8 + 1540 * CM2_11 s * s ^ 6 + 2430 * CM2_11 s * s ^ 2 + 2943 * CM2_11 s * s ^ 4 +
    4620 * CM2_20 s * s ^ 6 + 7290 * CM2_20 s * s ^ 2 + 8829 * CM2_20 s * s ^ 4

/-- Coefficient of `y₀^5 y₁^0` in the product `c2 · l0 · l0 · l0` of pieces. -/
def Sc2_l0_l0_l0_50 (s : ℝ) : ℝ := 729 * CM2_20 s + CM2_20 s * s ^ 12 + 30 * CM2_20 s * s ^ 10 + 327
    * CM2_20 s * s ^ 8 + 1540 * CM2_20 s * s ^ 6 + 2430 * CM2_20 s * s ^ 2 + 2943 * CM2_20 s * s ^ 4

/-- Coefficient of `y₀^0 y₁^4` in the product `c3 · l0` of pieces. -/
def Sc3_l0_04 (s : ℝ) : ℝ := 9 * CM2_03 s + CM2_03 s * s ^ 4 + 10 * CM2_03 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^3` in the product `c3 · l0` of pieces. -/
def Sc3_l0_13 (s : ℝ) : ℝ := 9 * CM2_03 s + 9 * CM2_12 s + CM2_03 s * s ^ 4 + CM2_12 s * s ^ 4 + 10
    * CM2_03 s * s ^ 2 + 10 * CM2_12 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^2` in the product `c3 · l0` of pieces. -/
def Sc3_l0_22 (s : ℝ) : ℝ := 9 * CM2_12 s + 9 * CM2_21 s + CM2_12 s * s ^ 4 + CM2_21 s * s ^ 4 + 10
    * CM2_12 s * s ^ 2 + 10 * CM2_21 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^1` in the product `c3 · l0` of pieces. -/
def Sc3_l0_31 (s : ℝ) : ℝ := 9 * CM2_21 s + 9 * CM2_30 s + CM2_21 s * s ^ 4 + CM2_30 s * s ^ 4 + 10
    * CM2_21 s * s ^ 2 + 10 * CM2_30 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^0` in the product `c3 · l0` of pieces. -/
def Sc3_l0_40 (s : ℝ) : ℝ := 9 * CM2_30 s + CM2_30 s * s ^ 4 + 10 * CM2_30 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `c4 · l0` of pieces. -/
def Sc4_l0_05 (s : ℝ) : ℝ := 9 * CM2_04 s + CM2_04 s * s ^ 4 + 10 * CM2_04 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `c4 · l0` of pieces. -/
def Sc4_l0_14 (s : ℝ) : ℝ := 9 * CM2_04 s + 9 * CM2_13 s + CM2_04 s * s ^ 4 + CM2_13 s * s ^ 4 + 10
    * CM2_04 s * s ^ 2 + 10 * CM2_13 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `c4 · l0` of pieces. -/
def Sc4_l0_23 (s : ℝ) : ℝ := 9 * CM2_13 s + 9 * CM2_22 s + CM2_13 s * s ^ 4 + CM2_22 s * s ^ 4 + 10
    * CM2_13 s * s ^ 2 + 10 * CM2_22 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `c4 · l0` of pieces. -/
def Sc4_l0_32 (s : ℝ) : ℝ := 9 * CM2_22 s + 9 * CM2_31 s + CM2_22 s * s ^ 4 + CM2_31 s * s ^ 4 + 10
    * CM2_22 s * s ^ 2 + 10 * CM2_31 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `c4 · l0` of pieces. -/
def Sc4_l0_41 (s : ℝ) : ℝ := 9 * CM2_31 s + 9 * CM2_40 s + CM2_31 s * s ^ 4 + CM2_40 s * s ^ 4 + 10
    * CM2_31 s * s ^ 2 + 10 * CM2_40 s * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `c4 · l0` of pieces. -/
def Sc4_l0_50 (s : ℝ) : ℝ := 9 * CM2_40 s + CM2_40 s * s ^ 4 + 10 * CM2_40 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^2` in the product `l0 · l0` of pieces. -/
def Sl0_l0_02 (s : ℝ) : ℝ := 81 + s ^ 8 + 20 * s ^ 6 + 118 * s ^ 4 + 180 * s ^ 2

/-- Coefficient of `y₀^1 y₁^1` in the product `l0 · l0` of pieces. -/
def Sl0_l0_11 (s : ℝ) : ℝ := 162 + 2 * s ^ 8 + 40 * s ^ 6 + 236 * s ^ 4 + 360 * s ^ 2

/-- Coefficient of `y₀^2 y₁^0` in the product `l0 · l0` of pieces. -/
def Sl0_l0_20 (s : ℝ) : ℝ := 81 + s ^ 8 + 20 * s ^ 6 + 118 * s ^ 4 + 180 * s ^ 2

/-- Coefficient of `y₀^0 y₁^3` in the product `l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_03 (s : ℝ) : ℝ := 729 + s ^ 12 + 30 * s ^ 10 + 327 * s ^ 8 + 1540 * s ^ 6 + 2430 * s ^
    2 + 2943 * s ^ 4

/-- Coefficient of `y₀^1 y₁^2` in the product `l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_12 (s : ℝ) : ℝ := 2187 + 3 * s ^ 12 + 90 * s ^ 10 + 981 * s ^ 8 + 4620 * s ^ 6 + 7290
    * s ^ 2 + 8829 * s ^ 4

/-- Coefficient of `y₀^2 y₁^1` in the product `l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_21 (s : ℝ) : ℝ := 2187 + 3 * s ^ 12 + 90 * s ^ 10 + 981 * s ^ 8 + 4620 * s ^ 6 + 7290
    * s ^ 2 + 8829 * s ^ 4

/-- Coefficient of `y₀^3 y₁^0` in the product `l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_30 (s : ℝ) : ℝ := 729 + s ^ 12 + 30 * s ^ 10 + 327 * s ^ 8 + 1540 * s ^ 6 + 2430 * s ^
    2 + 2943 * s ^ 4

/-- Coefficient of `y₀^0 y₁^4` in the product `l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_04 (s : ℝ) : ℝ := 6561 + s ^ 16 + 40 * s ^ 14 + 636 * s ^ 12 + 5080 * s ^ 10 +
    21286 * s ^ 8 + 29160 * s ^ 2 + 45720 * s ^ 6 + 51516 * s ^ 4

/-- Coefficient of `y₀^1 y₁^3` in the product `l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_13 (s : ℝ) : ℝ := 26244 + 4 * s ^ 16 + 160 * s ^ 14 + 2544 * s ^ 12 + 20320 * s ^
    10 + 85144 * s ^ 8 + 116640 * s ^ 2 + 182880 * s ^ 6 + 206064 * s ^ 4

/-- Coefficient of `y₀^2 y₁^2` in the product `l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_22 (s : ℝ) : ℝ := 39366 + 6 * s ^ 16 + 240 * s ^ 14 + 3816 * s ^ 12 + 30480 * s ^
    10 + 127716 * s ^ 8 + 174960 * s ^ 2 + 274320 * s ^ 6 + 309096 * s ^ 4

/-- Coefficient of `y₀^3 y₁^1` in the product `l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_31 (s : ℝ) : ℝ := 26244 + 4 * s ^ 16 + 160 * s ^ 14 + 2544 * s ^ 12 + 20320 * s ^
    10 + 85144 * s ^ 8 + 116640 * s ^ 2 + 182880 * s ^ 6 + 206064 * s ^ 4

/-- Coefficient of `y₀^4 y₁^0` in the product `l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_40 (s : ℝ) : ℝ := 6561 + s ^ 16 + 40 * s ^ 14 + 636 * s ^ 12 + 5080 * s ^ 10 +
    21286 * s ^ 8 + 29160 * s ^ 2 + 45720 * s ^ 6 + 51516 * s ^ 4

/-- Coefficient of `y₀^0 y₁^5` in the product `l0 · l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_l0_05 (s : ℝ) : ℝ := 59049 + s ^ 20 + 50 * s ^ 18 + 1045 * s ^ 16 + 11800 * s ^ 14
    + 77810 * s ^ 12 + 304300 * s ^ 10 + 328050 * s ^ 2 + 700290 * s ^ 8 + 761805 * s ^ 4 + 955800 *
    s ^ 6

/-- Coefficient of `y₀^1 y₁^4` in the product `l0 · l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_l0_14 (s : ℝ) : ℝ := 295245 + 5 * s ^ 20 + 250 * s ^ 18 + 5225 * s ^ 16 + 59000 * s
    ^ 14 + 389050 * s ^ 12 + 1521500 * s ^ 10 + 1640250 * s ^ 2 + 3501450 * s ^ 8 + 3809025 * s ^ 4
    + 4779000 * s ^ 6

/-- Coefficient of `y₀^2 y₁^3` in the product `l0 · l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_l0_23 (s : ℝ) : ℝ := 590490 + 10 * s ^ 20 + 500 * s ^ 18 + 10450 * s ^ 16 + 118000
    * s ^ 14 + 778100 * s ^ 12 + 3043000 * s ^ 10 + 3280500 * s ^ 2 + 7002900 * s ^ 8 + 7618050 * s
    ^ 4 + 9558000 * s ^ 6

/-- Coefficient of `y₀^3 y₁^2` in the product `l0 · l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_l0_32 (s : ℝ) : ℝ := 590490 + 10 * s ^ 20 + 500 * s ^ 18 + 10450 * s ^ 16 + 118000
    * s ^ 14 + 778100 * s ^ 12 + 3043000 * s ^ 10 + 3280500 * s ^ 2 + 7002900 * s ^ 8 + 7618050 * s
    ^ 4 + 9558000 * s ^ 6

/-- Coefficient of `y₀^4 y₁^1` in the product `l0 · l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_l0_41 (s : ℝ) : ℝ := 295245 + 5 * s ^ 20 + 250 * s ^ 18 + 5225 * s ^ 16 + 59000 * s
    ^ 14 + 389050 * s ^ 12 + 1521500 * s ^ 10 + 1640250 * s ^ 2 + 3501450 * s ^ 8 + 3809025 * s ^ 4
    + 4779000 * s ^ 6

/-- Coefficient of `y₀^5 y₁^0` in the product `l0 · l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_l0_50 (s : ℝ) : ℝ := 59049 + s ^ 20 + 50 * s ^ 18 + 1045 * s ^ 16 + 11800 * s ^ 14
    + 77810 * s ^ 12 + 304300 * s ^ 10 + 328050 * s ^ 2 + 700290 * s ^ 8 + 761805 * s ^ 4 + 955800 *
    s ^ 6

/-- Coefficient of `y₀^0 y₁^5` in the product `l0 · l0 · l0 · l0 · l2` of pieces. -/
def Sl0_l0_l0_l0_l2_05 (s : ℝ) : ℝ := 39366 + 2 * s ^ 18 + 4 * s ^ 17 + 86 * s ^ 16 + 160 * s ^ 15 +
    1512 * s ^ 14 + 2544 * s ^ 13 + 13976 * s ^ 12 + 20320 * s ^ 11 + 26244 * s + 73052 * s ^ 10 +
    85144 * s ^ 9 + 116640 * s ^ 3 + 182880 * s ^ 7 + 188082 * s ^ 2 + 206064 * s ^ 5 + 219156 * s ^
    8 + 367416 * s ^ 4 + 377352 * s ^ 6

/-- Coefficient of `y₀^1 y₁^4` in the product `l0 · l0 · l0 · l0 · l2` of pieces. -/
def Sl0_l0_l0_l0_l2_14 (s : ℝ) : ℝ := 196830 + 10 * s ^ 18 + 12 * s ^ 17 + 430 * s ^ 16 + 480 * s ^
    15 + 7560 * s ^ 14 + 7632 * s ^ 13 + 60960 * s ^ 11 + 69880 * s ^ 12 + 78732 * s + 255432 * s ^
    9 + 349920 * s ^ 3 + 365260 * s ^ 10 + 548640 * s ^ 7 + 618192 * s ^ 5 + 940410 * s ^ 2 +
    1095780 * s ^ 8 + 1837080 * s ^ 4 + 1886760 * s ^ 6

/-- Coefficient of `y₀^2 y₁^3` in the product `l0 · l0 · l0 · l0 · l2` of pieces. -/
def Sl0_l0_l0_l0_l2_23 (s : ℝ) : ℝ := 393660 + 8 * s ^ 17 + 20 * s ^ 18 + 320 * s ^ 15 + 860 * s ^
    16 + 5088 * s ^ 13 + 15120 * s ^ 14 + 40640 * s ^ 11 + 52488 * s + 139760 * s ^ 12 + 170288 * s
    ^ 9 + 233280 * s ^ 3 + 365760 * s ^ 7 + 412128 * s ^ 5 + 730520 * s ^ 10 + 1880820 * s ^ 2 +
    2191560 * s ^ 8 + 3674160 * s ^ 4 + 3773520 * s ^ 6

/-- Coefficient of `y₀^3 y₁^2` in the product `l0 · l0 · l0 · l0 · l2` of pieces. -/
def Sl0_l0_l0_l0_l2_32 (s : ℝ) : ℝ := 393660 - 412128 * s ^ 5 - 365760 * s ^ 7 - 233280 * s ^ 3 -
    170288 * s ^ 9 - 52488 * s - 40640 * s ^ 11 - 5088 * s ^ 13 - 320 * s ^ 15 - 8 * s ^ 17 + 20 * s
    ^ 18 + 860 * s ^ 16 + 15120 * s ^ 14 + 139760 * s ^ 12 + 730520 * s ^ 10 + 1880820 * s ^ 2 +
    2191560 * s ^ 8 + 3674160 * s ^ 4 + 3773520 * s ^ 6

/-- Coefficient of `y₀^4 y₁^1` in the product `l0 · l0 · l0 · l0 · l2` of pieces. -/
def Sl0_l0_l0_l0_l2_41 (s : ℝ) : ℝ := 196830 - 618192 * s ^ 5 - 548640 * s ^ 7 - 349920 * s ^ 3 -
    255432 * s ^ 9 - 78732 * s - 60960 * s ^ 11 - 7632 * s ^ 13 - 480 * s ^ 15 - 12 * s ^ 17 + 10 *
    s ^ 18 + 430 * s ^ 16 + 7560 * s ^ 14 + 69880 * s ^ 12 + 365260 * s ^ 10 + 940410 * s ^ 2 +
    1095780 * s ^ 8 + 1837080 * s ^ 4 + 1886760 * s ^ 6

/-- Coefficient of `y₀^5 y₁^0` in the product `l0 · l0 · l0 · l0 · l2` of pieces. -/
def Sl0_l0_l0_l0_l2_50 (s : ℝ) : ℝ := 39366 - 206064 * s ^ 5 - 182880 * s ^ 7 - 116640 * s ^ 3 -
    85144 * s ^ 9 - 26244 * s - 20320 * s ^ 11 - 2544 * s ^ 13 - 160 * s ^ 15 - 4 * s ^ 17 + 2 * s ^
    18 + 86 * s ^ 16 + 1512 * s ^ 14 + 13976 * s ^ 12 + 73052 * s ^ 10 + 188082 * s ^ 2 + 219156 * s
    ^ 8 + 367416 * s ^ 4 + 377352 * s ^ 6

/-- Coefficient of `y₀^0 y₁^4` in the product `l0 · l0 · l0 · l3` of pieces. -/
def Sl0_l0_l0_l3_04 (s : ℝ) : ℝ := -2187 + s ^ 14 + s ^ 15 - 6561 * s ^ 2 - 6399 * s ^ 4 - 1677 * s
    ^ 6 + 27 * s ^ 12 + 35 * s ^ 13 + 237 * s ^ 10 + 477 * s ^ 11 + 559 * s ^ 8 + 3175 * s ^ 9 +
    3645 * s + 10643 * s ^ 7 + 12879 * s ^ 3 + 17145 * s ^ 5

/-- Coefficient of `y₀^1 y₁^3` in the product `l0 · l0 · l0 · l3` of pieces. -/
def Sl0_l0_l0_l3_13 (s : ℝ) : ℝ := -4374 - 13122 * s ^ 2 - 12798 * s ^ 4 - 3354 * s ^ 6 + 2 * s ^ 14
    + 4 * s ^ 15 + 54 * s ^ 12 + 140 * s ^ 13 + 474 * s ^ 10 + 1118 * s ^ 8 + 1908 * s ^ 11 + 12700
    * s ^ 9 + 14580 * s + 42572 * s ^ 7 + 51516 * s ^ 3 + 68580 * s ^ 5

/-- Coefficient of `y₀^2 y₁^2` in the product `l0 · l0 · l0 · l3` of pieces. -/
def Sl0_l0_l0_l3_22 (s : ℝ) : ℝ := 6 * s ^ 15 + 210 * s ^ 13 + 2862 * s ^ 11 + 19050 * s ^ 9 + 21870
    * s + 63858 * s ^ 7 + 77274 * s ^ 3 + 102870 * s ^ 5

/-- Coefficient of `y₀^3 y₁^1` in the product `l0 · l0 · l0 · l3` of pieces. -/
def Sl0_l0_l0_l3_31 (s : ℝ) : ℝ := 4374 - 1118 * s ^ 8 - 474 * s ^ 10 - 54 * s ^ 12 - 2 * s ^ 14 + 4
    * s ^ 15 + 140 * s ^ 13 + 1908 * s ^ 11 + 3354 * s ^ 6 + 12700 * s ^ 9 + 12798 * s ^ 4 + 13122 *
    s ^ 2 + 14580 * s + 42572 * s ^ 7 + 51516 * s ^ 3 + 68580 * s ^ 5

/-- Coefficient of `y₀^4 y₁^0` in the product `l0 · l0 · l0 · l3` of pieces. -/
def Sl0_l0_l0_l3_40 (s : ℝ) : ℝ := 2187 + s ^ 15 - s ^ 14 - 559 * s ^ 8 - 237 * s ^ 10 - 27 * s ^ 12
    + 35 * s ^ 13 + 477 * s ^ 11 + 1677 * s ^ 6 + 3175 * s ^ 9 + 3645 * s + 6399 * s ^ 4 + 6561 * s
    ^ 2 + 10643 * s ^ 7 + 12879 * s ^ 3 + 17145 * s ^ 5

/-- Coefficient of `y₀^0 y₁^3` in the product `l0 · l0 · l2` of pieces. -/
def Sl0_l0_l2_03 (s : ℝ) : ℝ := 486 + 2 * s ^ 10 + 4 * s ^ 9 + 46 * s ^ 8 + 80 * s ^ 7 + 324 * s +
    356 * s ^ 6 + 472 * s ^ 5 + 720 * s ^ 3 + 1068 * s ^ 4 + 1242 * s ^ 2

/-- Coefficient of `y₀^1 y₁^2` in the product `l0 · l0 · l2` of pieces. -/
def Sl0_l0_l2_12 (s : ℝ) : ℝ := 1458 + 4 * s ^ 9 + 6 * s ^ 10 + 80 * s ^ 7 + 138 * s ^ 8 + 324 * s +
    472 * s ^ 5 + 720 * s ^ 3 + 1068 * s ^ 6 + 3204 * s ^ 4 + 3726 * s ^ 2

/-- Coefficient of `y₀^2 y₁^1` in the product `l0 · l0 · l2` of pieces. -/
def Sl0_l0_l2_21 (s : ℝ) : ℝ := 1458 - 720 * s ^ 3 - 472 * s ^ 5 - 324 * s - 80 * s ^ 7 - 4 * s ^ 9
    + 6 * s ^ 10 + 138 * s ^ 8 + 1068 * s ^ 6 + 3204 * s ^ 4 + 3726 * s ^ 2

/-- Coefficient of `y₀^3 y₁^0` in the product `l0 · l0 · l2` of pieces. -/
def Sl0_l0_l2_30 (s : ℝ) : ℝ := 486 - 720 * s ^ 3 - 472 * s ^ 5 - 324 * s - 80 * s ^ 7 - 4 * s ^ 9 +
    2 * s ^ 10 + 46 * s ^ 8 + 356 * s ^ 6 + 1068 * s ^ 4 + 1242 * s ^ 2

/-- Coefficient of `y₀^0 y₁^2` in the product `l0 · l3` of pieces. -/
def Sl0_l3_02 (s : ℝ) : ℝ := -27 + s ^ 6 + s ^ 7 - 21 * s ^ 2 + 7 * s ^ 4 + 15 * s ^ 5 + 45 * s + 59
    * s ^ 3

/-- Coefficient of `y₀^1 y₁^1` in the product `l0 · l3` of pieces. -/
def Sl0_l3_11 (s : ℝ) : ℝ := 2 * s ^ 7 + 30 * s ^ 5 + 90 * s + 118 * s ^ 3

/-- Coefficient of `y₀^2 y₁^0` in the product `l0 · l3` of pieces. -/
def Sl0_l3_20 (s : ℝ) : ℝ := 27 + s ^ 7 - s ^ 6 - 7 * s ^ 4 + 15 * s ^ 5 + 21 * s ^ 2 + 45 * s + 59
    * s ^ 3

/-- Coefficient of `y₀^0 y₁^2` in the weight-five part of the nonlinearity `f_1`. -/
def T1_02 (s : ℝ) : ℝ := KA s * Sl0_l3_02 s

/-- Coefficient of `y₀^0 y₁^3` in the weight-five part of the nonlinearity `f_1`. -/
def T1_03 (s : ℝ) : ℝ := KA s * Sa2_l3_03 s + KA s * Sc2_l0_03 s + (-KA s * Sl0_l0_l2_03 s) / (2)

/-- Coefficient of `y₀^0 y₁^4` in the weight-five part of the nonlinearity `f_1`. -/
def T1_04 (s : ℝ) : ℝ := KA s * Sa2_c2_04 s + KA s * Sa3_l3_04 s + KA s * Sc3_l0_04 s - KA s *
    Sa2_l0_l2_04 s + (-KA s * Sb2_l0_l0_04 s) / (2) + (-KA s * Sl0_l0_l0_l3_04 s) / (6)

/-- Coefficient of `y₀^0 y₁^5` in the weight-five part of the nonlinearity `f_1`. -/
def T1_05 (s : ℝ) : ℝ := KA s * Sa2_c3_05 s + KA s * Sa3_c2_05 s + KA s * Sa4_l3_05 s + KA s *
    Sc4_l0_05 s - KA s * Sa2_b2_l0_05 s - KA s * Sa3_l0_l2_05 s + (-KA s * Sa2_a2_l2_05 s) / (2) +
    (-KA s * Sa2_l0_l0_l3_05 s) / (2) + (-KA s * Sb3_l0_l0_05 s) / (2) + (-KA s * Sc2_l0_l0_l0_05 s)
    / (6) + (KA s * Sl0_l0_l0_l0_l2_05 s) / (24)

/-- Coefficient of `y₀^1 y₁^1` in the weight-five part of the nonlinearity `f_1`. -/
def T1_11 (s : ℝ) : ℝ := KA s * Sl0_l3_11 s

/-- Coefficient of `y₀^1 y₁^2` in the weight-five part of the nonlinearity `f_1`. -/
def T1_12 (s : ℝ) : ℝ := KA s * Sa2_l3_12 s + KA s * Sc2_l0_12 s + (-KA s * Sl0_l0_l2_12 s) / (2)

/-- Coefficient of `y₀^1 y₁^3` in the weight-five part of the nonlinearity `f_1`. -/
def T1_13 (s : ℝ) : ℝ := KA s * Sa2_c2_13 s + KA s * Sa3_l3_13 s + KA s * Sc3_l0_13 s - KA s *
    Sa2_l0_l2_13 s + (-KA s * Sb2_l0_l0_13 s) / (2) + (-KA s * Sl0_l0_l0_l3_13 s) / (6)

/-- Coefficient of `y₀^1 y₁^4` in the weight-five part of the nonlinearity `f_1`. -/
def T1_14 (s : ℝ) : ℝ := KA s * Sa2_c3_14 s + KA s * Sa3_c2_14 s + KA s * Sa4_l3_14 s + KA s *
    Sc4_l0_14 s - KA s * Sa2_b2_l0_14 s - KA s * Sa3_l0_l2_14 s + (-KA s * Sa2_a2_l2_14 s) / (2) +
    (-KA s * Sa2_l0_l0_l3_14 s) / (2) + (-KA s * Sb3_l0_l0_14 s) / (2) + (-KA s * Sc2_l0_l0_l0_14 s)
    / (6) + (KA s * Sl0_l0_l0_l0_l2_14 s) / (24)

/-- Coefficient of `y₀^2 y₁^0` in the weight-five part of the nonlinearity `f_1`. -/
def T1_20 (s : ℝ) : ℝ := KA s * Sl0_l3_20 s

/-- Coefficient of `y₀^2 y₁^1` in the weight-five part of the nonlinearity `f_1`. -/
def T1_21 (s : ℝ) : ℝ := KA s * Sa2_l3_21 s + KA s * Sc2_l0_21 s + (-KA s * Sl0_l0_l2_21 s) / (2)

/-- Coefficient of `y₀^2 y₁^2` in the weight-five part of the nonlinearity `f_1`. -/
def T1_22 (s : ℝ) : ℝ := KA s * Sa2_c2_22 s + KA s * Sa3_l3_22 s + KA s * Sc3_l0_22 s - KA s *
    Sa2_l0_l2_22 s + (-KA s * Sb2_l0_l0_22 s) / (2) + (-KA s * Sl0_l0_l0_l3_22 s) / (6)

/-- Coefficient of `y₀^2 y₁^3` in the weight-five part of the nonlinearity `f_1`. -/
def T1_23 (s : ℝ) : ℝ := KA s * Sa2_c3_23 s + KA s * Sa3_c2_23 s + KA s * Sa4_l3_23 s + KA s *
    Sc4_l0_23 s - KA s * Sa2_b2_l0_23 s - KA s * Sa3_l0_l2_23 s + (-KA s * Sa2_a2_l2_23 s) / (2) +
    (-KA s * Sa2_l0_l0_l3_23 s) / (2) + (-KA s * Sb3_l0_l0_23 s) / (2) + (-KA s * Sc2_l0_l0_l0_23 s)
    / (6) + (KA s * Sl0_l0_l0_l0_l2_23 s) / (24)

/-- Coefficient of `y₀^3 y₁^0` in the weight-five part of the nonlinearity `f_1`. -/
def T1_30 (s : ℝ) : ℝ := KA s * Sa2_l3_30 s + KA s * Sc2_l0_30 s + (-KA s * Sl0_l0_l2_30 s) / (2)

/-- Coefficient of `y₀^3 y₁^1` in the weight-five part of the nonlinearity `f_1`. -/
def T1_31 (s : ℝ) : ℝ := KA s * Sa2_c2_31 s + KA s * Sa3_l3_31 s + KA s * Sc3_l0_31 s - KA s *
    Sa2_l0_l2_31 s + (-KA s * Sb2_l0_l0_31 s) / (2) + (-KA s * Sl0_l0_l0_l3_31 s) / (6)

/-- Coefficient of `y₀^3 y₁^2` in the weight-five part of the nonlinearity `f_1`. -/
def T1_32 (s : ℝ) : ℝ := KA s * Sa2_c3_32 s + KA s * Sa3_c2_32 s + KA s * Sa4_l3_32 s + KA s *
    Sc4_l0_32 s - KA s * Sa2_b2_l0_32 s - KA s * Sa3_l0_l2_32 s + (-KA s * Sa2_a2_l2_32 s) / (2) +
    (-KA s * Sa2_l0_l0_l3_32 s) / (2) + (-KA s * Sb3_l0_l0_32 s) / (2) + (-KA s * Sc2_l0_l0_l0_32 s)
    / (6) + (KA s * Sl0_l0_l0_l0_l2_32 s) / (24)

/-- Coefficient of `y₀^4 y₁^0` in the weight-five part of the nonlinearity `f_1`. -/
def T1_40 (s : ℝ) : ℝ := KA s * Sa2_c2_40 s + KA s * Sa3_l3_40 s + KA s * Sc3_l0_40 s - KA s *
    Sa2_l0_l2_40 s + (-KA s * Sb2_l0_l0_40 s) / (2) + (-KA s * Sl0_l0_l0_l3_40 s) / (6)

/-- Coefficient of `y₀^4 y₁^1` in the weight-five part of the nonlinearity `f_1`. -/
def T1_41 (s : ℝ) : ℝ := KA s * Sa2_c3_41 s + KA s * Sa3_c2_41 s + KA s * Sa4_l3_41 s + KA s *
    Sc4_l0_41 s - KA s * Sa2_b2_l0_41 s - KA s * Sa3_l0_l2_41 s + (-KA s * Sa2_a2_l2_41 s) / (2) +
    (-KA s * Sa2_l0_l0_l3_41 s) / (2) + (-KA s * Sb3_l0_l0_41 s) / (2) + (-KA s * Sc2_l0_l0_l0_41 s)
    / (6) + (KA s * Sl0_l0_l0_l0_l2_41 s) / (24)

/-- Coefficient of `y₀^5 y₁^0` in the weight-five part of the nonlinearity `f_1`. -/
def T1_50 (s : ℝ) : ℝ := KA s * Sa2_c3_50 s + KA s * Sa3_c2_50 s + KA s * Sa4_l3_50 s + KA s *
    Sc4_l0_50 s - KA s * Sa2_b2_l0_50 s - KA s * Sa3_l0_l2_50 s + (-KA s * Sa2_a2_l2_50 s) / (2) +
    (-KA s * Sa2_l0_l0_l3_50 s) / (2) + (-KA s * Sb3_l0_l0_50 s) / (2) + (-KA s * Sc2_l0_l0_l0_50 s)
    / (6) + (KA s * Sl0_l0_l0_l0_l2_50 s) / (24)

/-- Coefficient of `y₀^0 y₁^2` in the weight-five part of the nonlinearity `f_2`. -/
def T2_02 (s : ℝ) : ℝ := (-Sl0_l0_02 s) / (2)

/-- Coefficient of `y₀^0 y₁^3` in the weight-five part of the nonlinearity `f_2`. -/
def T2_03 (s : ℝ) : ℝ := -Sa2_l0_03 s

/-- Coefficient of `y₀^0 y₁^4` in the weight-five part of the nonlinearity `f_2`. -/
def T2_04 (s : ℝ) : ℝ := -Sa3_l0_04 s + (-Sa2_a2_04 s) / (2) + (Sl0_l0_l0_l0_04 s) / (24)

/-- Coefficient of `y₀^0 y₁^5` in the weight-five part of the nonlinearity `f_2`. -/
def T2_05 (s : ℝ) : ℝ := -Sa2_a3_05 s - Sa4_l0_05 s + (Sa2_l0_l0_l0_05 s) / (6)

/-- Coefficient of `y₀^1 y₁^1` in the weight-five part of the nonlinearity `f_2`. -/
def T2_11 (s : ℝ) : ℝ := (-Sl0_l0_11 s) / (2)

/-- Coefficient of `y₀^1 y₁^2` in the weight-five part of the nonlinearity `f_2`. -/
def T2_12 (s : ℝ) : ℝ := -Sa2_l0_12 s

/-- Coefficient of `y₀^1 y₁^3` in the weight-five part of the nonlinearity `f_2`. -/
def T2_13 (s : ℝ) : ℝ := -Sa3_l0_13 s + (-Sa2_a2_13 s) / (2) + (Sl0_l0_l0_l0_13 s) / (24)

/-- Coefficient of `y₀^1 y₁^4` in the weight-five part of the nonlinearity `f_2`. -/
def T2_14 (s : ℝ) : ℝ := -Sa2_a3_14 s - Sa4_l0_14 s + (Sa2_l0_l0_l0_14 s) / (6)

/-- Coefficient of `y₀^2 y₁^0` in the weight-five part of the nonlinearity `f_2`. -/
def T2_20 (s : ℝ) : ℝ := (-Sl0_l0_20 s) / (2)

/-- Coefficient of `y₀^2 y₁^1` in the weight-five part of the nonlinearity `f_2`. -/
def T2_21 (s : ℝ) : ℝ := -Sa2_l0_21 s

/-- Coefficient of `y₀^2 y₁^2` in the weight-five part of the nonlinearity `f_2`. -/
def T2_22 (s : ℝ) : ℝ := -Sa3_l0_22 s + (-Sa2_a2_22 s) / (2) + (Sl0_l0_l0_l0_22 s) / (24)

/-- Coefficient of `y₀^2 y₁^3` in the weight-five part of the nonlinearity `f_2`. -/
def T2_23 (s : ℝ) : ℝ := -Sa2_a3_23 s - Sa4_l0_23 s + (Sa2_l0_l0_l0_23 s) / (6)

/-- Coefficient of `y₀^3 y₁^0` in the weight-five part of the nonlinearity `f_2`. -/
def T2_30 (s : ℝ) : ℝ := -Sa2_l0_30 s

/-- Coefficient of `y₀^3 y₁^1` in the weight-five part of the nonlinearity `f_2`. -/
def T2_31 (s : ℝ) : ℝ := -Sa3_l0_31 s + (-Sa2_a2_31 s) / (2) + (Sl0_l0_l0_l0_31 s) / (24)

/-- Coefficient of `y₀^3 y₁^2` in the weight-five part of the nonlinearity `f_2`. -/
def T2_32 (s : ℝ) : ℝ := -Sa2_a3_32 s - Sa4_l0_32 s + (Sa2_l0_l0_l0_32 s) / (6)

/-- Coefficient of `y₀^4 y₁^0` in the weight-five part of the nonlinearity `f_2`. -/
def T2_40 (s : ℝ) : ℝ := -Sa3_l0_40 s + (-Sa2_a2_40 s) / (2) + (Sl0_l0_l0_l0_40 s) / (24)

/-- Coefficient of `y₀^4 y₁^1` in the weight-five part of the nonlinearity `f_2`. -/
def T2_41 (s : ℝ) : ℝ := -Sa2_a3_41 s - Sa4_l0_41 s + (Sa2_l0_l0_l0_41 s) / (6)

/-- Coefficient of `y₀^5 y₁^0` in the weight-five part of the nonlinearity `f_2`. -/
def T2_50 (s : ℝ) : ℝ := -Sa2_a3_50 s - Sa4_l0_50 s + (Sa2_l0_l0_l0_50 s) / (6)

/-- Coefficient of `y₀^0 y₁^2` in the weight-five part of the nonlinearity `f_3`. -/
def T3_02 (_s : ℝ) : ℝ := 0

/-- Coefficient of `y₀^0 y₁^3` in the weight-five part of the nonlinearity `f_3`. -/
def T3_03 (s : ℝ) : ℝ := (-Sl0_l0_l0_03 s) / (6)

/-- Coefficient of `y₀^0 y₁^4` in the weight-five part of the nonlinearity `f_3`. -/
def T3_04 (s : ℝ) : ℝ := (-Sa2_l0_l0_04 s) / (2)

/-- Coefficient of `y₀^0 y₁^5` in the weight-five part of the nonlinearity `f_3`. -/
def T3_05 (s : ℝ) : ℝ := (-Sa2_a2_l0_05 s) / (2) + (-Sa3_l0_l0_05 s) / (2) + (Sl0_l0_l0_l0_l0_05 s)
    / (120)

/-- Coefficient of `y₀^1 y₁^1` in the weight-five part of the nonlinearity `f_3`. -/
def T3_11 (_s : ℝ) : ℝ := 0

/-- Coefficient of `y₀^1 y₁^2` in the weight-five part of the nonlinearity `f_3`. -/
def T3_12 (s : ℝ) : ℝ := (-Sl0_l0_l0_12 s) / (6)

/-- Coefficient of `y₀^1 y₁^3` in the weight-five part of the nonlinearity `f_3`. -/
def T3_13 (s : ℝ) : ℝ := (-Sa2_l0_l0_13 s) / (2)

/-- Coefficient of `y₀^1 y₁^4` in the weight-five part of the nonlinearity `f_3`. -/
def T3_14 (s : ℝ) : ℝ := (-Sa2_a2_l0_14 s) / (2) + (-Sa3_l0_l0_14 s) / (2) + (Sl0_l0_l0_l0_l0_14 s)
    / (120)

/-- Coefficient of `y₀^2 y₁^0` in the weight-five part of the nonlinearity `f_3`. -/
def T3_20 (_s : ℝ) : ℝ := 0

/-- Coefficient of `y₀^2 y₁^1` in the weight-five part of the nonlinearity `f_3`. -/
def T3_21 (s : ℝ) : ℝ := (-Sl0_l0_l0_21 s) / (6)

/-- Coefficient of `y₀^2 y₁^2` in the weight-five part of the nonlinearity `f_3`. -/
def T3_22 (s : ℝ) : ℝ := (-Sa2_l0_l0_22 s) / (2)

/-- Coefficient of `y₀^2 y₁^3` in the weight-five part of the nonlinearity `f_3`. -/
def T3_23 (s : ℝ) : ℝ := (-Sa2_a2_l0_23 s) / (2) + (-Sa3_l0_l0_23 s) / (2) + (Sl0_l0_l0_l0_l0_23 s)
    / (120)

/-- Coefficient of `y₀^3 y₁^0` in the weight-five part of the nonlinearity `f_3`. -/
def T3_30 (s : ℝ) : ℝ := (-Sl0_l0_l0_30 s) / (6)

/-- Coefficient of `y₀^3 y₁^1` in the weight-five part of the nonlinearity `f_3`. -/
def T3_31 (s : ℝ) : ℝ := (-Sa2_l0_l0_31 s) / (2)

/-- Coefficient of `y₀^3 y₁^2` in the weight-five part of the nonlinearity `f_3`. -/
def T3_32 (s : ℝ) : ℝ := (-Sa2_a2_l0_32 s) / (2) + (-Sa3_l0_l0_32 s) / (2) + (Sl0_l0_l0_l0_l0_32 s)
    / (120)

/-- Coefficient of `y₀^4 y₁^0` in the weight-five part of the nonlinearity `f_3`. -/
def T3_40 (s : ℝ) : ℝ := (-Sa2_l0_l0_40 s) / (2)

/-- Coefficient of `y₀^4 y₁^1` in the weight-five part of the nonlinearity `f_3`. -/
def T3_41 (s : ℝ) : ℝ := (-Sa2_a2_l0_41 s) / (2) + (-Sa3_l0_l0_41 s) / (2) + (Sl0_l0_l0_l0_l0_41 s)
    / (120)

/-- Coefficient of `y₀^5 y₁^0` in the weight-five part of the nonlinearity `f_3`. -/
def T3_50 (s : ℝ) : ℝ := (-Sa2_a2_l0_50 s) / (2) + (-Sa3_l0_l0_50 s) / (2) + (Sl0_l0_l0_l0_l0_50 s)
    / (120)

/-- **The quintic jet** of the chart field of the approximate centre manifold in the
critical chart (rotation coordinates of `rotL 1`). -/
def jet (s : ℝ) : Jet5 where
  a20 := JA_20 s
  a11 := JA_11 s
  a02 := JA_02 s
  a30 := JA_30 s
  a21 := JA_21 s
  a12 := JA_12 s
  a03 := JA_03 s
  a40 := JA_40 s
  a31 := JA_31 s
  a22 := JA_22 s
  a13 := JA_13 s
  a04 := JA_04 s
  a50 := JA_50 s
  a41 := JA_41 s
  a32 := JA_32 s
  a23 := JA_23 s
  a14 := JA_14 s
  a05 := JA_05 s
  b20 := JB_20 s
  b11 := JB_11 s
  b02 := JB_02 s
  b30 := JB_30 s
  b21 := JB_21 s
  b12 := JB_12 s
  b03 := JB_03 s
  b40 := JB_40 s
  b31 := JB_31 s
  b22 := JB_22 s
  b13 := JB_13 s
  b04 := JB_04 s
  b50 := JB_50 s
  b41 := JB_41 s
  b32 := JB_32 s
  b23 := JB_23 s
  b14 := JB_14 s
  b05 := JB_05 s


end BautinW2
end VSM
end powerlib.GFM.Line
