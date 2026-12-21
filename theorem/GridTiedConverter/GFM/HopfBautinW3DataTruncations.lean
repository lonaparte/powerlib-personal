import theorem.GridTiedConverter.GFM.HopfBautinW3DataValues

/-! # The line `w = 3` of the zero-current Hopf boundary, part `Truncations`

Part `Truncations` of the proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`. Sections:
the weight-five truncations of the nonlinearities in the chart. The data are exact rational
functions of `s` (integer numerators over products of powers of `bases`); the certificate modules
prove the identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions
whose value the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and
`ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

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
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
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
def Sa2_a2_l0_05 (s : ℝ) : ℝ := 64 * CA_02 s ^ 2 + CA_02 s ^ 2 * s ^ 4 + 20 * CA_02 s ^ 2 * s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `a2 · a2 · l0` of pieces. -/
def Sa2_a2_l0_14 (s : ℝ) : ℝ := 64 * CA_02 s ^ 2 + CA_02 s ^ 2 * s ^ 4 + 20 * CA_02 s ^ 2 * s ^ 2 +
    128 * CA_02 s * CA_11 s + 2 * CA_02 s * CA_11 s * s ^ 4 + 40 * CA_02 s * CA_11 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `a2 · a2 · l0` of pieces. -/
def Sa2_a2_l0_23 (s : ℝ) : ℝ := 64 * CA_11 s ^ 2 + CA_11 s ^ 2 * s ^ 4 + 20 * CA_11 s ^ 2 * s ^ 2 +
    128 * CA_02 s * CA_11 s + 128 * CA_02 s * CA_20 s + 2 * CA_02 s * CA_11 s * s ^ 4 + 2 * CA_02 s
    * CA_20 s * s ^ 4 + 40 * CA_02 s * CA_11 s * s ^ 2 + 40 * CA_02 s * CA_20 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `a2 · a2 · l0` of pieces. -/
def Sa2_a2_l0_32 (s : ℝ) : ℝ := 64 * CA_11 s ^ 2 + CA_11 s ^ 2 * s ^ 4 + 20 * CA_11 s ^ 2 * s ^ 2 +
    128 * CA_02 s * CA_20 s + 128 * CA_11 s * CA_20 s + 2 * CA_02 s * CA_20 s * s ^ 4 + 2 * CA_11 s
    * CA_20 s * s ^ 4 + 40 * CA_02 s * CA_20 s * s ^ 2 + 40 * CA_11 s * CA_20 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `a2 · a2 · l0` of pieces. -/
def Sa2_a2_l0_41 (s : ℝ) : ℝ := 64 * CA_20 s ^ 2 + CA_20 s ^ 2 * s ^ 4 + 20 * CA_20 s ^ 2 * s ^ 2 +
    128 * CA_11 s * CA_20 s + 2 * CA_11 s * CA_20 s * s ^ 4 + 40 * CA_11 s * CA_20 s * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `a2 · a2 · l0` of pieces. -/
def Sa2_a2_l0_50 (s : ℝ) : ℝ := 64 * CA_20 s ^ 2 + CA_20 s ^ 2 * s ^ 4 + 20 * CA_20 s ^ 2 * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `a2 · a2 · l2` of pieces. -/
def Sa2_a2_l2_05 (s : ℝ) : ℝ := 24 * CA_02 s ^ 2 + 3 * CA_02 s ^ 2 * s ^ 2 + 6 * s * CA_02 s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `a2 · a2 · l2` of pieces. -/
def Sa2_a2_l2_14 (s : ℝ) : ℝ := 24 * CA_02 s ^ 2 - 6 * s * CA_02 s ^ 2 + 3 * CA_02 s ^ 2 * s ^ 2 +
    48 * CA_02 s * CA_11 s + 6 * CA_02 s * CA_11 s * s ^ 2 + 12 * CA_02 s * CA_11 s * s

/-- Coefficient of `y₀^2 y₁^3` in the product `a2 · a2 · l2` of pieces. -/
def Sa2_a2_l2_23 (s : ℝ) : ℝ := 24 * CA_11 s ^ 2 + 3 * CA_11 s ^ 2 * s ^ 2 + 6 * s * CA_11 s ^ 2 +
    48 * CA_02 s * CA_11 s + 48 * CA_02 s * CA_20 s - 12 * CA_02 s * CA_11 s * s + 6 * CA_02 s *
    CA_11 s * s ^ 2 + 6 * CA_02 s * CA_20 s * s ^ 2 + 12 * CA_02 s * CA_20 s * s

/-- Coefficient of `y₀^3 y₁^2` in the product `a2 · a2 · l2` of pieces. -/
def Sa2_a2_l2_32 (s : ℝ) : ℝ := 24 * CA_11 s ^ 2 - 6 * s * CA_11 s ^ 2 + 3 * CA_11 s ^ 2 * s ^ 2 +
    48 * CA_02 s * CA_20 s + 48 * CA_11 s * CA_20 s - 12 * CA_02 s * CA_20 s * s + 6 * CA_02 s *
    CA_20 s * s ^ 2 + 6 * CA_11 s * CA_20 s * s ^ 2 + 12 * CA_11 s * CA_20 s * s

/-- Coefficient of `y₀^4 y₁^1` in the product `a2 · a2 · l2` of pieces. -/
def Sa2_a2_l2_41 (s : ℝ) : ℝ := 24 * CA_20 s ^ 2 + 3 * CA_20 s ^ 2 * s ^ 2 + 6 * s * CA_20 s ^ 2 +
    48 * CA_11 s * CA_20 s - 12 * CA_11 s * CA_20 s * s + 6 * CA_11 s * CA_20 s * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `a2 · a2 · l2` of pieces. -/
def Sa2_a2_l2_50 (s : ℝ) : ℝ := 24 * CA_20 s ^ 2 - 6 * s * CA_20 s ^ 2 + 3 * CA_20 s ^ 2 * s ^ 2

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
def Sa2_b2_l0_05 (s : ℝ) : ℝ := 64 * CA_02 s * CM1_02 s + CA_02 s * CM1_02 s * s ^ 4 + 20 * CA_02 s
    * CM1_02 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `a2 · b2 · l0` of pieces. -/
def Sa2_b2_l0_14 (s : ℝ) : ℝ := 64 * CA_02 s * CM1_02 s + 64 * CA_02 s * CM1_11 s + 64 * CA_11 s *
    CM1_02 s + CA_02 s * CM1_02 s * s ^ 4 + CA_02 s * CM1_11 s * s ^ 4 + CA_11 s * CM1_02 s * s ^ 4
    + 20 * CA_02 s * CM1_02 s * s ^ 2 + 20 * CA_02 s * CM1_11 s * s ^ 2 + 20 * CA_11 s * CM1_02 s *
    s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `a2 · b2 · l0` of pieces. -/
def Sa2_b2_l0_23 (s : ℝ) : ℝ := 64 * CA_02 s * CM1_11 s + 64 * CA_02 s * CM1_20 s + 64 * CA_11 s *
    CM1_02 s + 64 * CA_11 s * CM1_11 s + 64 * CA_20 s * CM1_02 s + CA_02 s * CM1_11 s * s ^ 4 +
    CA_02 s * CM1_20 s * s ^ 4 + CA_11 s * CM1_02 s * s ^ 4 + CA_11 s * CM1_11 s * s ^ 4 + CA_20 s *
    CM1_02 s * s ^ 4 + 20 * CA_02 s * CM1_11 s * s ^ 2 + 20 * CA_02 s * CM1_20 s * s ^ 2 + 20 *
    CA_11 s * CM1_02 s * s ^ 2 + 20 * CA_11 s * CM1_11 s * s ^ 2 + 20 * CA_20 s * CM1_02 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `a2 · b2 · l0` of pieces. -/
def Sa2_b2_l0_32 (s : ℝ) : ℝ := 64 * CA_02 s * CM1_20 s + 64 * CA_11 s * CM1_11 s + 64 * CA_11 s *
    CM1_20 s + 64 * CA_20 s * CM1_02 s + 64 * CA_20 s * CM1_11 s + CA_02 s * CM1_20 s * s ^ 4 +
    CA_11 s * CM1_11 s * s ^ 4 + CA_11 s * CM1_20 s * s ^ 4 + CA_20 s * CM1_02 s * s ^ 4 + CA_20 s *
    CM1_11 s * s ^ 4 + 20 * CA_02 s * CM1_20 s * s ^ 2 + 20 * CA_11 s * CM1_11 s * s ^ 2 + 20 *
    CA_11 s * CM1_20 s * s ^ 2 + 20 * CA_20 s * CM1_02 s * s ^ 2 + 20 * CA_20 s * CM1_11 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `a2 · b2 · l0` of pieces. -/
def Sa2_b2_l0_41 (s : ℝ) : ℝ := 64 * CA_11 s * CM1_20 s + 64 * CA_20 s * CM1_11 s + 64 * CA_20 s *
    CM1_20 s + CA_11 s * CM1_20 s * s ^ 4 + CA_20 s * CM1_11 s * s ^ 4 + CA_20 s * CM1_20 s * s ^ 4
    + 20 * CA_11 s * CM1_20 s * s ^ 2 + 20 * CA_20 s * CM1_11 s * s ^ 2 + 20 * CA_20 s * CM1_20 s *
    s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `a2 · b2 · l0` of pieces. -/
def Sa2_b2_l0_50 (s : ℝ) : ℝ := 64 * CA_20 s * CM1_20 s + CA_20 s * CM1_20 s * s ^ 4 + 20 * CA_20 s
    * CM1_20 s * s ^ 2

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
def Sa2_l0_03 (s : ℝ) : ℝ := 64 * CA_02 s + CA_02 s * s ^ 4 + 20 * CA_02 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^2` in the product `a2 · l0` of pieces. -/
def Sa2_l0_12 (s : ℝ) : ℝ := 64 * CA_02 s + 64 * CA_11 s + CA_02 s * s ^ 4 + CA_11 s * s ^ 4 + 20 *
    CA_02 s * s ^ 2 + 20 * CA_11 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^1` in the product `a2 · l0` of pieces. -/
def Sa2_l0_21 (s : ℝ) : ℝ := 64 * CA_11 s + 64 * CA_20 s + CA_11 s * s ^ 4 + CA_20 s * s ^ 4 + 20 *
    CA_11 s * s ^ 2 + 20 * CA_20 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^0` in the product `a2 · l0` of pieces. -/
def Sa2_l0_30 (s : ℝ) : ℝ := 64 * CA_20 s + CA_20 s * s ^ 4 + 20 * CA_20 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^4` in the product `a2 · l0 · l0` of pieces. -/
def Sa2_l0_l0_04 (s : ℝ) : ℝ := 4096 * CA_02 s + CA_02 s * s ^ 8 + 40 * CA_02 s * s ^ 6 + 528 *
    CA_02 s * s ^ 4 + 2560 * CA_02 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^3` in the product `a2 · l0 · l0` of pieces. -/
def Sa2_l0_l0_13 (s : ℝ) : ℝ := 4096 * CA_11 s + 8192 * CA_02 s + CA_11 s * s ^ 8 + 2 * CA_02 s * s
    ^ 8 + 40 * CA_11 s * s ^ 6 + 80 * CA_02 s * s ^ 6 + 528 * CA_11 s * s ^ 4 + 1056 * CA_02 s * s ^
    4 + 2560 * CA_11 s * s ^ 2 + 5120 * CA_02 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^2` in the product `a2 · l0 · l0` of pieces. -/
def Sa2_l0_l0_22 (s : ℝ) : ℝ := 4096 * CA_02 s + 4096 * CA_20 s + 8192 * CA_11 s + CA_02 s * s ^ 8 +
    CA_20 s * s ^ 8 + 2 * CA_11 s * s ^ 8 + 40 * CA_02 s * s ^ 6 + 40 * CA_20 s * s ^ 6 + 80 * CA_11
    s * s ^ 6 + 528 * CA_02 s * s ^ 4 + 528 * CA_20 s * s ^ 4 + 1056 * CA_11 s * s ^ 4 + 2560 *
    CA_02 s * s ^ 2 + 2560 * CA_20 s * s ^ 2 + 5120 * CA_11 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^1` in the product `a2 · l0 · l0` of pieces. -/
def Sa2_l0_l0_31 (s : ℝ) : ℝ := 4096 * CA_11 s + 8192 * CA_20 s + CA_11 s * s ^ 8 + 2 * CA_20 s * s
    ^ 8 + 40 * CA_11 s * s ^ 6 + 80 * CA_20 s * s ^ 6 + 528 * CA_11 s * s ^ 4 + 1056 * CA_20 s * s ^
    4 + 2560 * CA_11 s * s ^ 2 + 5120 * CA_20 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^0` in the product `a2 · l0 · l0` of pieces. -/
def Sa2_l0_l0_40 (s : ℝ) : ℝ := 4096 * CA_20 s + CA_20 s * s ^ 8 + 40 * CA_20 s * s ^ 6 + 528 *
    CA_20 s * s ^ 4 + 2560 * CA_20 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `a2 · l0 · l0 · l0` of pieces. -/
def Sa2_l0_l0_l0_05 (s : ℝ) : ℝ := 262144 * CA_02 s + CA_02 s * s ^ 12 + 60 * CA_02 s * s ^ 10 +
    1392 * CA_02 s * s ^ 8 + 15680 * CA_02 s * s ^ 6 + 89088 * CA_02 s * s ^ 4 + 245760 * CA_02 s *
    s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `a2 · l0 · l0 · l0` of pieces. -/
def Sa2_l0_l0_l0_14 (s : ℝ) : ℝ := 262144 * CA_11 s + 786432 * CA_02 s + CA_11 s * s ^ 12 + 3 *
    CA_02 s * s ^ 12 + 60 * CA_11 s * s ^ 10 + 180 * CA_02 s * s ^ 10 + 1392 * CA_11 s * s ^ 8 +
    4176 * CA_02 s * s ^ 8 + 15680 * CA_11 s * s ^ 6 + 47040 * CA_02 s * s ^ 6 + 89088 * CA_11 s * s
    ^ 4 + 245760 * CA_11 s * s ^ 2 + 267264 * CA_02 s * s ^ 4 + 737280 * CA_02 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `a2 · l0 · l0 · l0` of pieces. -/
def Sa2_l0_l0_l0_23 (s : ℝ) : ℝ := 262144 * CA_20 s + 786432 * CA_02 s + 786432 * CA_11 s + CA_20 s
    * s ^ 12 + 3 * CA_02 s * s ^ 12 + 3 * CA_11 s * s ^ 12 + 60 * CA_20 s * s ^ 10 + 180 * CA_02 s *
    s ^ 10 + 180 * CA_11 s * s ^ 10 + 1392 * CA_20 s * s ^ 8 + 4176 * CA_02 s * s ^ 8 + 4176 * CA_11
    s * s ^ 8 + 15680 * CA_20 s * s ^ 6 + 47040 * CA_02 s * s ^ 6 + 47040 * CA_11 s * s ^ 6 + 89088
    * CA_20 s * s ^ 4 + 245760 * CA_20 s * s ^ 2 + 267264 * CA_02 s * s ^ 4 + 267264 * CA_11 s * s ^
    4 + 737280 * CA_02 s * s ^ 2 + 737280 * CA_11 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `a2 · l0 · l0 · l0` of pieces. -/
def Sa2_l0_l0_l0_32 (s : ℝ) : ℝ := 262144 * CA_02 s + 786432 * CA_11 s + 786432 * CA_20 s + CA_02 s
    * s ^ 12 + 3 * CA_11 s * s ^ 12 + 3 * CA_20 s * s ^ 12 + 60 * CA_02 s * s ^ 10 + 180 * CA_11 s *
    s ^ 10 + 180 * CA_20 s * s ^ 10 + 1392 * CA_02 s * s ^ 8 + 4176 * CA_11 s * s ^ 8 + 4176 * CA_20
    s * s ^ 8 + 15680 * CA_02 s * s ^ 6 + 47040 * CA_11 s * s ^ 6 + 47040 * CA_20 s * s ^ 6 + 89088
    * CA_02 s * s ^ 4 + 245760 * CA_02 s * s ^ 2 + 267264 * CA_11 s * s ^ 4 + 267264 * CA_20 s * s ^
    4 + 737280 * CA_11 s * s ^ 2 + 737280 * CA_20 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `a2 · l0 · l0 · l0` of pieces. -/
def Sa2_l0_l0_l0_41 (s : ℝ) : ℝ := 262144 * CA_11 s + 786432 * CA_20 s + CA_11 s * s ^ 12 + 3 *
    CA_20 s * s ^ 12 + 60 * CA_11 s * s ^ 10 + 180 * CA_20 s * s ^ 10 + 1392 * CA_11 s * s ^ 8 +
    4176 * CA_20 s * s ^ 8 + 15680 * CA_11 s * s ^ 6 + 47040 * CA_20 s * s ^ 6 + 89088 * CA_11 s * s
    ^ 4 + 245760 * CA_11 s * s ^ 2 + 267264 * CA_20 s * s ^ 4 + 737280 * CA_20 s * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `a2 · l0 · l0 · l0` of pieces. -/
def Sa2_l0_l0_l0_50 (s : ℝ) : ℝ := 262144 * CA_20 s + CA_20 s * s ^ 12 + 60 * CA_20 s * s ^ 10 +
    1392 * CA_20 s * s ^ 8 + 15680 * CA_20 s * s ^ 6 + 89088 * CA_20 s * s ^ 4 + 245760 * CA_20 s *
    s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `a2 · l0 · l0 · l3` of pieces. -/
def Sa2_l0_l0_l3_05 (s : ℝ) : ℝ := -32768 * CA_02 s + CA_02 s * s ^ 10 + CA_02 s * s ^ 11 - 16384 *
    CA_02 s * s ^ 2 - 1664 * CA_02 s * s ^ 4 + 32 * CA_02 s * s ^ 8 + 50 * CA_02 s * s ^ 9 + 208 *
    CA_02 s * s ^ 6 + 928 * CA_02 s * s ^ 7 + 7840 * CA_02 s * s ^ 5 + 29696 * CA_02 s * s ^ 3 +
    40960 * CA_02 s * s

/-- Coefficient of `y₀^1 y₁^4` in the product `a2 · l0 · l0 · l3` of pieces. -/
def Sa2_l0_l0_l3_14 (s : ℝ) : ℝ := -32768 * CA_02 s - 32768 * CA_11 s + CA_02 s * s ^ 10 + CA_11 s *
    s ^ 10 + CA_11 s * s ^ 11 - 16384 * CA_02 s * s ^ 2 - 16384 * CA_11 s * s ^ 2 - 1664 * CA_02 s *
    s ^ 4 - 1664 * CA_11 s * s ^ 4 + 3 * CA_02 s * s ^ 11 + 32 * CA_02 s * s ^ 8 + 32 * CA_11 s * s
    ^ 8 + 50 * CA_11 s * s ^ 9 + 150 * CA_02 s * s ^ 9 + 208 * CA_02 s * s ^ 6 + 208 * CA_11 s * s ^
    6 + 928 * CA_11 s * s ^ 7 + 2784 * CA_02 s * s ^ 7 + 7840 * CA_11 s * s ^ 5 + 23520 * CA_02 s *
    s ^ 5 + 29696 * CA_11 s * s ^ 3 + 40960 * CA_11 s * s + 89088 * CA_02 s * s ^ 3 + 122880 * CA_02
    s * s

/-- Coefficient of `y₀^2 y₁^3` in the product `a2 · l0 · l0 · l3` of pieces. -/
def Sa2_l0_l0_l3_23 (s : ℝ) : ℝ := -32768 * CA_11 s - 32768 * CA_20 s + 32768 * CA_02 s + CA_11 s *
    s ^ 10 + CA_20 s * s ^ 10 + CA_20 s * s ^ 11 - CA_02 s * s ^ 10 - 16384 * CA_11 s * s ^ 2 -
    16384 * CA_20 s * s ^ 2 - 1664 * CA_11 s * s ^ 4 - 1664 * CA_20 s * s ^ 4 - 208 * CA_02 s * s ^
    6 - 32 * CA_02 s * s ^ 8 + 3 * CA_02 s * s ^ 11 + 3 * CA_11 s * s ^ 11 + 32 * CA_11 s * s ^ 8 +
    32 * CA_20 s * s ^ 8 + 50 * CA_20 s * s ^ 9 + 150 * CA_02 s * s ^ 9 + 150 * CA_11 s * s ^ 9 +
    208 * CA_11 s * s ^ 6 + 208 * CA_20 s * s ^ 6 + 928 * CA_20 s * s ^ 7 + 1664 * CA_02 s * s ^ 4 +
    2784 * CA_02 s * s ^ 7 + 2784 * CA_11 s * s ^ 7 + 7840 * CA_20 s * s ^ 5 + 16384 * CA_02 s * s ^
    2 + 23520 * CA_02 s * s ^ 5 + 23520 * CA_11 s * s ^ 5 + 29696 * CA_20 s * s ^ 3 + 40960 * CA_20
    s * s + 89088 * CA_02 s * s ^ 3 + 89088 * CA_11 s * s ^ 3 + 122880 * CA_02 s * s + 122880 *
    CA_11 s * s

/-- Coefficient of `y₀^3 y₁^2` in the product `a2 · l0 · l0 · l3` of pieces. -/
def Sa2_l0_l0_l3_32 (s : ℝ) : ℝ := -32768 * CA_20 s + 32768 * CA_02 s + 32768 * CA_11 s + CA_02 s *
    s ^ 11 + CA_20 s * s ^ 10 - CA_02 s * s ^ 10 - CA_11 s * s ^ 10 - 16384 * CA_20 s * s ^ 2 - 1664
    * CA_20 s * s ^ 4 - 208 * CA_02 s * s ^ 6 - 208 * CA_11 s * s ^ 6 - 32 * CA_02 s * s ^ 8 - 32 *
    CA_11 s * s ^ 8 + 3 * CA_11 s * s ^ 11 + 3 * CA_20 s * s ^ 11 + 32 * CA_20 s * s ^ 8 + 50 *
    CA_02 s * s ^ 9 + 150 * CA_11 s * s ^ 9 + 150 * CA_20 s * s ^ 9 + 208 * CA_20 s * s ^ 6 + 928 *
    CA_02 s * s ^ 7 + 1664 * CA_02 s * s ^ 4 + 1664 * CA_11 s * s ^ 4 + 2784 * CA_11 s * s ^ 7 +
    2784 * CA_20 s * s ^ 7 + 7840 * CA_02 s * s ^ 5 + 16384 * CA_02 s * s ^ 2 + 16384 * CA_11 s * s
    ^ 2 + 23520 * CA_11 s * s ^ 5 + 23520 * CA_20 s * s ^ 5 + 29696 * CA_02 s * s ^ 3 + 40960 *
    CA_02 s * s + 89088 * CA_11 s * s ^ 3 + 89088 * CA_20 s * s ^ 3 + 122880 * CA_11 s * s + 122880
    * CA_20 s * s

/-- Coefficient of `y₀^4 y₁^1` in the product `a2 · l0 · l0 · l3` of pieces. -/
def Sa2_l0_l0_l3_41 (s : ℝ) : ℝ := 32768 * CA_11 s + 32768 * CA_20 s + CA_11 s * s ^ 11 - CA_11 s *
    s ^ 10 - CA_20 s * s ^ 10 - 208 * CA_11 s * s ^ 6 - 208 * CA_20 s * s ^ 6 - 32 * CA_11 s * s ^ 8
    - 32 * CA_20 s * s ^ 8 + 3 * CA_20 s * s ^ 11 + 50 * CA_11 s * s ^ 9 + 150 * CA_20 s * s ^ 9 +
    928 * CA_11 s * s ^ 7 + 1664 * CA_11 s * s ^ 4 + 1664 * CA_20 s * s ^ 4 + 2784 * CA_20 s * s ^ 7
    + 7840 * CA_11 s * s ^ 5 + 16384 * CA_11 s * s ^ 2 + 16384 * CA_20 s * s ^ 2 + 23520 * CA_20 s *
    s ^ 5 + 29696 * CA_11 s * s ^ 3 + 40960 * CA_11 s * s + 89088 * CA_20 s * s ^ 3 + 122880 * CA_20
    s * s

/-- Coefficient of `y₀^5 y₁^0` in the product `a2 · l0 · l0 · l3` of pieces. -/
def Sa2_l0_l0_l3_50 (s : ℝ) : ℝ := 32768 * CA_20 s + CA_20 s * s ^ 11 - CA_20 s * s ^ 10 - 208 *
    CA_20 s * s ^ 6 - 32 * CA_20 s * s ^ 8 + 50 * CA_20 s * s ^ 9 + 928 * CA_20 s * s ^ 7 + 1664 *
    CA_20 s * s ^ 4 + 7840 * CA_20 s * s ^ 5 + 16384 * CA_20 s * s ^ 2 + 29696 * CA_20 s * s ^ 3 +
    40960 * CA_20 s * s

/-- Coefficient of `y₀^0 y₁^4` in the product `a2 · l0 · l2` of pieces. -/
def Sa2_l0_l2_04 (s : ℝ) : ℝ := 1536 * CA_02 s + 3 * CA_02 s * s ^ 6 + 6 * CA_02 s * s ^ 5 + 84 *
    CA_02 s * s ^ 4 + 120 * CA_02 s * s ^ 3 + 384 * CA_02 s * s + 672 * CA_02 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^3` in the product `a2 · l0 · l2` of pieces. -/
def Sa2_l0_l2_13 (s : ℝ) : ℝ := 1536 * CA_11 s + 3072 * CA_02 s + 3 * CA_11 s * s ^ 6 + 6 * CA_02 s
    * s ^ 6 + 6 * CA_11 s * s ^ 5 + 84 * CA_11 s * s ^ 4 + 120 * CA_11 s * s ^ 3 + 168 * CA_02 s * s
    ^ 4 + 384 * CA_11 s * s + 672 * CA_11 s * s ^ 2 + 1344 * CA_02 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^2` in the product `a2 · l0 · l2` of pieces. -/
def Sa2_l0_l2_22 (s : ℝ) : ℝ := 1536 * CA_02 s + 1536 * CA_20 s + 3072 * CA_11 s - 384 * CA_02 s * s
    - 120 * CA_02 s * s ^ 3 - 6 * CA_02 s * s ^ 5 + 3 * CA_02 s * s ^ 6 + 3 * CA_20 s * s ^ 6 + 6 *
    CA_11 s * s ^ 6 + 6 * CA_20 s * s ^ 5 + 84 * CA_02 s * s ^ 4 + 84 * CA_20 s * s ^ 4 + 120 *
    CA_20 s * s ^ 3 + 168 * CA_11 s * s ^ 4 + 384 * CA_20 s * s + 672 * CA_02 s * s ^ 2 + 672 *
    CA_20 s * s ^ 2 + 1344 * CA_11 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^1` in the product `a2 · l0 · l2` of pieces. -/
def Sa2_l0_l2_31 (s : ℝ) : ℝ := 1536 * CA_11 s + 3072 * CA_20 s - 384 * CA_11 s * s - 120 * CA_11 s
    * s ^ 3 - 6 * CA_11 s * s ^ 5 + 3 * CA_11 s * s ^ 6 + 6 * CA_20 s * s ^ 6 + 84 * CA_11 s * s ^ 4
    + 168 * CA_20 s * s ^ 4 + 672 * CA_11 s * s ^ 2 + 1344 * CA_20 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^0` in the product `a2 · l0 · l2` of pieces. -/
def Sa2_l0_l2_40 (s : ℝ) : ℝ := 1536 * CA_20 s - 384 * CA_20 s * s - 120 * CA_20 s * s ^ 3 - 6 *
    CA_20 s * s ^ 5 + 3 * CA_20 s * s ^ 6 + 84 * CA_20 s * s ^ 4 + 672 * CA_20 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^3` in the product `a2 · l3` of pieces. -/
def Sa2_l3_03 (s : ℝ) : ℝ := -8 * CA_02 s + CA_02 s * s ^ 2 + CA_02 s * s ^ 3 + 10 * CA_02 s * s

/-- Coefficient of `y₀^1 y₁^2` in the product `a2 · l3` of pieces. -/
def Sa2_l3_12 (s : ℝ) : ℝ := -8 * CA_11 s + 8 * CA_02 s + CA_02 s * s ^ 3 + CA_11 s * s ^ 2 + CA_11
    s * s ^ 3 - CA_02 s * s ^ 2 + 10 * CA_02 s * s + 10 * CA_11 s * s

/-- Coefficient of `y₀^2 y₁^1` in the product `a2 · l3` of pieces. -/
def Sa2_l3_21 (s : ℝ) : ℝ := -8 * CA_20 s + 8 * CA_11 s + CA_11 s * s ^ 3 + CA_20 s * s ^ 2 + CA_20
    s * s ^ 3 - CA_11 s * s ^ 2 + 10 * CA_11 s * s + 10 * CA_20 s * s

/-- Coefficient of `y₀^3 y₁^0` in the product `a2 · l3` of pieces. -/
def Sa2_l3_30 (s : ℝ) : ℝ := 8 * CA_20 s + CA_20 s * s ^ 3 - CA_20 s * s ^ 2 + 10 * CA_20 s * s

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
def Sa3_l0_04 (s : ℝ) : ℝ := 64 * CA_03 s + CA_03 s * s ^ 4 + 20 * CA_03 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^3` in the product `a3 · l0` of pieces. -/
def Sa3_l0_13 (s : ℝ) : ℝ := 64 * CA_03 s + 64 * CA_12 s + CA_03 s * s ^ 4 + CA_12 s * s ^ 4 + 20 *
    CA_03 s * s ^ 2 + 20 * CA_12 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^2` in the product `a3 · l0` of pieces. -/
def Sa3_l0_22 (s : ℝ) : ℝ := 64 * CA_12 s + 64 * CA_21 s + CA_12 s * s ^ 4 + CA_21 s * s ^ 4 + 20 *
    CA_12 s * s ^ 2 + 20 * CA_21 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^1` in the product `a3 · l0` of pieces. -/
def Sa3_l0_31 (s : ℝ) : ℝ := 64 * CA_21 s + 64 * CA_30 s + CA_21 s * s ^ 4 + CA_30 s * s ^ 4 + 20 *
    CA_21 s * s ^ 2 + 20 * CA_30 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^0` in the product `a3 · l0` of pieces. -/
def Sa3_l0_40 (s : ℝ) : ℝ := 64 * CA_30 s + CA_30 s * s ^ 4 + 20 * CA_30 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `a3 · l0 · l0` of pieces. -/
def Sa3_l0_l0_05 (s : ℝ) : ℝ := 4096 * CA_03 s + CA_03 s * s ^ 8 + 40 * CA_03 s * s ^ 6 + 528 *
    CA_03 s * s ^ 4 + 2560 * CA_03 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `a3 · l0 · l0` of pieces. -/
def Sa3_l0_l0_14 (s : ℝ) : ℝ := 4096 * CA_12 s + 8192 * CA_03 s + CA_12 s * s ^ 8 + 2 * CA_03 s * s
    ^ 8 + 40 * CA_12 s * s ^ 6 + 80 * CA_03 s * s ^ 6 + 528 * CA_12 s * s ^ 4 + 1056 * CA_03 s * s ^
    4 + 2560 * CA_12 s * s ^ 2 + 5120 * CA_03 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `a3 · l0 · l0` of pieces. -/
def Sa3_l0_l0_23 (s : ℝ) : ℝ := 4096 * CA_03 s + 4096 * CA_21 s + 8192 * CA_12 s + CA_03 s * s ^ 8 +
    CA_21 s * s ^ 8 + 2 * CA_12 s * s ^ 8 + 40 * CA_03 s * s ^ 6 + 40 * CA_21 s * s ^ 6 + 80 * CA_12
    s * s ^ 6 + 528 * CA_03 s * s ^ 4 + 528 * CA_21 s * s ^ 4 + 1056 * CA_12 s * s ^ 4 + 2560 *
    CA_03 s * s ^ 2 + 2560 * CA_21 s * s ^ 2 + 5120 * CA_12 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `a3 · l0 · l0` of pieces. -/
def Sa3_l0_l0_32 (s : ℝ) : ℝ := 4096 * CA_12 s + 4096 * CA_30 s + 8192 * CA_21 s + CA_12 s * s ^ 8 +
    CA_30 s * s ^ 8 + 2 * CA_21 s * s ^ 8 + 40 * CA_12 s * s ^ 6 + 40 * CA_30 s * s ^ 6 + 80 * CA_21
    s * s ^ 6 + 528 * CA_12 s * s ^ 4 + 528 * CA_30 s * s ^ 4 + 1056 * CA_21 s * s ^ 4 + 2560 *
    CA_12 s * s ^ 2 + 2560 * CA_30 s * s ^ 2 + 5120 * CA_21 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `a3 · l0 · l0` of pieces. -/
def Sa3_l0_l0_41 (s : ℝ) : ℝ := 4096 * CA_21 s + 8192 * CA_30 s + CA_21 s * s ^ 8 + 2 * CA_30 s * s
    ^ 8 + 40 * CA_21 s * s ^ 6 + 80 * CA_30 s * s ^ 6 + 528 * CA_21 s * s ^ 4 + 1056 * CA_30 s * s ^
    4 + 2560 * CA_21 s * s ^ 2 + 5120 * CA_30 s * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `a3 · l0 · l0` of pieces. -/
def Sa3_l0_l0_50 (s : ℝ) : ℝ := 4096 * CA_30 s + CA_30 s * s ^ 8 + 40 * CA_30 s * s ^ 6 + 528 *
    CA_30 s * s ^ 4 + 2560 * CA_30 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `a3 · l0 · l2` of pieces. -/
def Sa3_l0_l2_05 (s : ℝ) : ℝ := 1536 * CA_03 s + 3 * CA_03 s * s ^ 6 + 6 * CA_03 s * s ^ 5 + 84 *
    CA_03 s * s ^ 4 + 120 * CA_03 s * s ^ 3 + 384 * CA_03 s * s + 672 * CA_03 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `a3 · l0 · l2` of pieces. -/
def Sa3_l0_l2_14 (s : ℝ) : ℝ := 1536 * CA_12 s + 3072 * CA_03 s + 3 * CA_12 s * s ^ 6 + 6 * CA_03 s
    * s ^ 6 + 6 * CA_12 s * s ^ 5 + 84 * CA_12 s * s ^ 4 + 120 * CA_12 s * s ^ 3 + 168 * CA_03 s * s
    ^ 4 + 384 * CA_12 s * s + 672 * CA_12 s * s ^ 2 + 1344 * CA_03 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `a3 · l0 · l2` of pieces. -/
def Sa3_l0_l2_23 (s : ℝ) : ℝ := 1536 * CA_03 s + 1536 * CA_21 s + 3072 * CA_12 s - 384 * CA_03 s * s
    - 120 * CA_03 s * s ^ 3 - 6 * CA_03 s * s ^ 5 + 3 * CA_03 s * s ^ 6 + 3 * CA_21 s * s ^ 6 + 6 *
    CA_12 s * s ^ 6 + 6 * CA_21 s * s ^ 5 + 84 * CA_03 s * s ^ 4 + 84 * CA_21 s * s ^ 4 + 120 *
    CA_21 s * s ^ 3 + 168 * CA_12 s * s ^ 4 + 384 * CA_21 s * s + 672 * CA_03 s * s ^ 2 + 672 *
    CA_21 s * s ^ 2 + 1344 * CA_12 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `a3 · l0 · l2` of pieces. -/
def Sa3_l0_l2_32 (s : ℝ) : ℝ := 1536 * CA_12 s + 1536 * CA_30 s + 3072 * CA_21 s - 384 * CA_12 s * s
    - 120 * CA_12 s * s ^ 3 - 6 * CA_12 s * s ^ 5 + 3 * CA_12 s * s ^ 6 + 3 * CA_30 s * s ^ 6 + 6 *
    CA_21 s * s ^ 6 + 6 * CA_30 s * s ^ 5 + 84 * CA_12 s * s ^ 4 + 84 * CA_30 s * s ^ 4 + 120 *
    CA_30 s * s ^ 3 + 168 * CA_21 s * s ^ 4 + 384 * CA_30 s * s + 672 * CA_12 s * s ^ 2 + 672 *
    CA_30 s * s ^ 2 + 1344 * CA_21 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `a3 · l0 · l2` of pieces. -/
def Sa3_l0_l2_41 (s : ℝ) : ℝ := 1536 * CA_21 s + 3072 * CA_30 s - 384 * CA_21 s * s - 120 * CA_21 s
    * s ^ 3 - 6 * CA_21 s * s ^ 5 + 3 * CA_21 s * s ^ 6 + 6 * CA_30 s * s ^ 6 + 84 * CA_21 s * s ^ 4
    + 168 * CA_30 s * s ^ 4 + 672 * CA_21 s * s ^ 2 + 1344 * CA_30 s * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `a3 · l0 · l2` of pieces. -/
def Sa3_l0_l2_50 (s : ℝ) : ℝ := 1536 * CA_30 s - 384 * CA_30 s * s - 120 * CA_30 s * s ^ 3 - 6 *
    CA_30 s * s ^ 5 + 3 * CA_30 s * s ^ 6 + 84 * CA_30 s * s ^ 4 + 672 * CA_30 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^4` in the product `a3 · l3` of pieces. -/
def Sa3_l3_04 (s : ℝ) : ℝ := -8 * CA_03 s + CA_03 s * s ^ 2 + CA_03 s * s ^ 3 + 10 * CA_03 s * s

/-- Coefficient of `y₀^1 y₁^3` in the product `a3 · l3` of pieces. -/
def Sa3_l3_13 (s : ℝ) : ℝ := -8 * CA_12 s + 8 * CA_03 s + CA_03 s * s ^ 3 + CA_12 s * s ^ 2 + CA_12
    s * s ^ 3 - CA_03 s * s ^ 2 + 10 * CA_03 s * s + 10 * CA_12 s * s

/-- Coefficient of `y₀^2 y₁^2` in the product `a3 · l3` of pieces. -/
def Sa3_l3_22 (s : ℝ) : ℝ := -8 * CA_21 s + 8 * CA_12 s + CA_12 s * s ^ 3 + CA_21 s * s ^ 2 + CA_21
    s * s ^ 3 - CA_12 s * s ^ 2 + 10 * CA_12 s * s + 10 * CA_21 s * s

/-- Coefficient of `y₀^3 y₁^1` in the product `a3 · l3` of pieces. -/
def Sa3_l3_31 (s : ℝ) : ℝ := -8 * CA_30 s + 8 * CA_21 s + CA_21 s * s ^ 3 + CA_30 s * s ^ 2 + CA_30
    s * s ^ 3 - CA_21 s * s ^ 2 + 10 * CA_21 s * s + 10 * CA_30 s * s

/-- Coefficient of `y₀^4 y₁^0` in the product `a3 · l3` of pieces. -/
def Sa3_l3_40 (s : ℝ) : ℝ := 8 * CA_30 s + CA_30 s * s ^ 3 - CA_30 s * s ^ 2 + 10 * CA_30 s * s

/-- Coefficient of `y₀^0 y₁^5` in the product `a4 · l0` of pieces. -/
def Sa4_l0_05 (s : ℝ) : ℝ := 64 * CA_04 s + CA_04 s * s ^ 4 + 20 * CA_04 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `a4 · l0` of pieces. -/
def Sa4_l0_14 (s : ℝ) : ℝ := 64 * CA_04 s + 64 * CA_13 s + CA_04 s * s ^ 4 + CA_13 s * s ^ 4 + 20 *
    CA_04 s * s ^ 2 + 20 * CA_13 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `a4 · l0` of pieces. -/
def Sa4_l0_23 (s : ℝ) : ℝ := 64 * CA_13 s + 64 * CA_22 s + CA_13 s * s ^ 4 + CA_22 s * s ^ 4 + 20 *
    CA_13 s * s ^ 2 + 20 * CA_22 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `a4 · l0` of pieces. -/
def Sa4_l0_32 (s : ℝ) : ℝ := 64 * CA_22 s + 64 * CA_31 s + CA_22 s * s ^ 4 + CA_31 s * s ^ 4 + 20 *
    CA_22 s * s ^ 2 + 20 * CA_31 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `a4 · l0` of pieces. -/
def Sa4_l0_41 (s : ℝ) : ℝ := 64 * CA_31 s + 64 * CA_40 s + CA_31 s * s ^ 4 + CA_40 s * s ^ 4 + 20 *
    CA_31 s * s ^ 2 + 20 * CA_40 s * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `a4 · l0` of pieces. -/
def Sa4_l0_50 (s : ℝ) : ℝ := 64 * CA_40 s + CA_40 s * s ^ 4 + 20 * CA_40 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `a4 · l3` of pieces. -/
def Sa4_l3_05 (s : ℝ) : ℝ := -8 * CA_04 s + CA_04 s * s ^ 2 + CA_04 s * s ^ 3 + 10 * CA_04 s * s

/-- Coefficient of `y₀^1 y₁^4` in the product `a4 · l3` of pieces. -/
def Sa4_l3_14 (s : ℝ) : ℝ := -8 * CA_13 s + 8 * CA_04 s + CA_04 s * s ^ 3 + CA_13 s * s ^ 2 + CA_13
    s * s ^ 3 - CA_04 s * s ^ 2 + 10 * CA_04 s * s + 10 * CA_13 s * s

/-- Coefficient of `y₀^2 y₁^3` in the product `a4 · l3` of pieces. -/
def Sa4_l3_23 (s : ℝ) : ℝ := -8 * CA_22 s + 8 * CA_13 s + CA_13 s * s ^ 3 + CA_22 s * s ^ 2 + CA_22
    s * s ^ 3 - CA_13 s * s ^ 2 + 10 * CA_13 s * s + 10 * CA_22 s * s

/-- Coefficient of `y₀^3 y₁^2` in the product `a4 · l3` of pieces. -/
def Sa4_l3_32 (s : ℝ) : ℝ := -8 * CA_31 s + 8 * CA_22 s + CA_22 s * s ^ 3 + CA_31 s * s ^ 2 + CA_31
    s * s ^ 3 - CA_22 s * s ^ 2 + 10 * CA_22 s * s + 10 * CA_31 s * s

/-- Coefficient of `y₀^4 y₁^1` in the product `a4 · l3` of pieces. -/
def Sa4_l3_41 (s : ℝ) : ℝ := -8 * CA_40 s + 8 * CA_31 s + CA_31 s * s ^ 3 + CA_40 s * s ^ 2 + CA_40
    s * s ^ 3 - CA_31 s * s ^ 2 + 10 * CA_31 s * s + 10 * CA_40 s * s

/-- Coefficient of `y₀^5 y₁^0` in the product `a4 · l3` of pieces. -/
def Sa4_l3_50 (s : ℝ) : ℝ := 8 * CA_40 s + CA_40 s * s ^ 3 - CA_40 s * s ^ 2 + 10 * CA_40 s * s

/-- Coefficient of `y₀^0 y₁^4` in the product `b2 · l0 · l0` of pieces. -/
def Sb2_l0_l0_04 (s : ℝ) : ℝ := 4096 * CM1_02 s + CM1_02 s * s ^ 8 + 40 * CM1_02 s * s ^ 6 + 528 *
    CM1_02 s * s ^ 4 + 2560 * CM1_02 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^3` in the product `b2 · l0 · l0` of pieces. -/
def Sb2_l0_l0_13 (s : ℝ) : ℝ := 4096 * CM1_11 s + 8192 * CM1_02 s + CM1_11 s * s ^ 8 + 2 * CM1_02 s
    * s ^ 8 + 40 * CM1_11 s * s ^ 6 + 80 * CM1_02 s * s ^ 6 + 528 * CM1_11 s * s ^ 4 + 1056 * CM1_02
    s * s ^ 4 + 2560 * CM1_11 s * s ^ 2 + 5120 * CM1_02 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^2` in the product `b2 · l0 · l0` of pieces. -/
def Sb2_l0_l0_22 (s : ℝ) : ℝ := 4096 * CM1_02 s + 4096 * CM1_20 s + 8192 * CM1_11 s + CM1_02 s * s ^
    8 + CM1_20 s * s ^ 8 + 2 * CM1_11 s * s ^ 8 + 40 * CM1_02 s * s ^ 6 + 40 * CM1_20 s * s ^ 6 + 80
    * CM1_11 s * s ^ 6 + 528 * CM1_02 s * s ^ 4 + 528 * CM1_20 s * s ^ 4 + 1056 * CM1_11 s * s ^ 4 +
    2560 * CM1_02 s * s ^ 2 + 2560 * CM1_20 s * s ^ 2 + 5120 * CM1_11 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^1` in the product `b2 · l0 · l0` of pieces. -/
def Sb2_l0_l0_31 (s : ℝ) : ℝ := 4096 * CM1_11 s + 8192 * CM1_20 s + CM1_11 s * s ^ 8 + 2 * CM1_20 s
    * s ^ 8 + 40 * CM1_11 s * s ^ 6 + 80 * CM1_20 s * s ^ 6 + 528 * CM1_11 s * s ^ 4 + 1056 * CM1_20
    s * s ^ 4 + 2560 * CM1_11 s * s ^ 2 + 5120 * CM1_20 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^0` in the product `b2 · l0 · l0` of pieces. -/
def Sb2_l0_l0_40 (s : ℝ) : ℝ := 4096 * CM1_20 s + CM1_20 s * s ^ 8 + 40 * CM1_20 s * s ^ 6 + 528 *
    CM1_20 s * s ^ 4 + 2560 * CM1_20 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `b3 · l0 · l0` of pieces. -/
def Sb3_l0_l0_05 (s : ℝ) : ℝ := 4096 * CM1_03 s + CM1_03 s * s ^ 8 + 40 * CM1_03 s * s ^ 6 + 528 *
    CM1_03 s * s ^ 4 + 2560 * CM1_03 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `b3 · l0 · l0` of pieces. -/
def Sb3_l0_l0_14 (s : ℝ) : ℝ := 4096 * CM1_12 s + 8192 * CM1_03 s + CM1_12 s * s ^ 8 + 2 * CM1_03 s
    * s ^ 8 + 40 * CM1_12 s * s ^ 6 + 80 * CM1_03 s * s ^ 6 + 528 * CM1_12 s * s ^ 4 + 1056 * CM1_03
    s * s ^ 4 + 2560 * CM1_12 s * s ^ 2 + 5120 * CM1_03 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `b3 · l0 · l0` of pieces. -/
def Sb3_l0_l0_23 (s : ℝ) : ℝ := 4096 * CM1_03 s + 4096 * CM1_21 s + 8192 * CM1_12 s + CM1_03 s * s ^
    8 + CM1_21 s * s ^ 8 + 2 * CM1_12 s * s ^ 8 + 40 * CM1_03 s * s ^ 6 + 40 * CM1_21 s * s ^ 6 + 80
    * CM1_12 s * s ^ 6 + 528 * CM1_03 s * s ^ 4 + 528 * CM1_21 s * s ^ 4 + 1056 * CM1_12 s * s ^ 4 +
    2560 * CM1_03 s * s ^ 2 + 2560 * CM1_21 s * s ^ 2 + 5120 * CM1_12 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `b3 · l0 · l0` of pieces. -/
def Sb3_l0_l0_32 (s : ℝ) : ℝ := 4096 * CM1_12 s + 4096 * CM1_30 s + 8192 * CM1_21 s + CM1_12 s * s ^
    8 + CM1_30 s * s ^ 8 + 2 * CM1_21 s * s ^ 8 + 40 * CM1_12 s * s ^ 6 + 40 * CM1_30 s * s ^ 6 + 80
    * CM1_21 s * s ^ 6 + 528 * CM1_12 s * s ^ 4 + 528 * CM1_30 s * s ^ 4 + 1056 * CM1_21 s * s ^ 4 +
    2560 * CM1_12 s * s ^ 2 + 2560 * CM1_30 s * s ^ 2 + 5120 * CM1_21 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `b3 · l0 · l0` of pieces. -/
def Sb3_l0_l0_41 (s : ℝ) : ℝ := 4096 * CM1_21 s + 8192 * CM1_30 s + CM1_21 s * s ^ 8 + 2 * CM1_30 s
    * s ^ 8 + 40 * CM1_21 s * s ^ 6 + 80 * CM1_30 s * s ^ 6 + 528 * CM1_21 s * s ^ 4 + 1056 * CM1_30
    s * s ^ 4 + 2560 * CM1_21 s * s ^ 2 + 5120 * CM1_30 s * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `b3 · l0 · l0` of pieces. -/
def Sb3_l0_l0_50 (s : ℝ) : ℝ := 4096 * CM1_30 s + CM1_30 s * s ^ 8 + 40 * CM1_30 s * s ^ 6 + 528 *
    CM1_30 s * s ^ 4 + 2560 * CM1_30 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^3` in the product `c2 · l0` of pieces. -/
def Sc2_l0_03 (s : ℝ) : ℝ := 64 * CM2_02 s + CM2_02 s * s ^ 4 + 20 * CM2_02 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^2` in the product `c2 · l0` of pieces. -/
def Sc2_l0_12 (s : ℝ) : ℝ := 64 * CM2_02 s + 64 * CM2_11 s + CM2_02 s * s ^ 4 + CM2_11 s * s ^ 4 +
    20 * CM2_02 s * s ^ 2 + 20 * CM2_11 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^1` in the product `c2 · l0` of pieces. -/
def Sc2_l0_21 (s : ℝ) : ℝ := 64 * CM2_11 s + 64 * CM2_20 s + CM2_11 s * s ^ 4 + CM2_20 s * s ^ 4 +
    20 * CM2_11 s * s ^ 2 + 20 * CM2_20 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^0` in the product `c2 · l0` of pieces. -/
def Sc2_l0_30 (s : ℝ) : ℝ := 64 * CM2_20 s + CM2_20 s * s ^ 4 + 20 * CM2_20 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `c2 · l0 · l0 · l0` of pieces. -/
def Sc2_l0_l0_l0_05 (s : ℝ) : ℝ := 262144 * CM2_02 s + CM2_02 s * s ^ 12 + 60 * CM2_02 s * s ^ 10 +
    1392 * CM2_02 s * s ^ 8 + 15680 * CM2_02 s * s ^ 6 + 89088 * CM2_02 s * s ^ 4 + 245760 * CM2_02
    s * s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `c2 · l0 · l0 · l0` of pieces. -/
def Sc2_l0_l0_l0_14 (s : ℝ) : ℝ := 262144 * CM2_11 s + 786432 * CM2_02 s + CM2_11 s * s ^ 12 + 3 *
    CM2_02 s * s ^ 12 + 60 * CM2_11 s * s ^ 10 + 180 * CM2_02 s * s ^ 10 + 1392 * CM2_11 s * s ^ 8 +
    4176 * CM2_02 s * s ^ 8 + 15680 * CM2_11 s * s ^ 6 + 47040 * CM2_02 s * s ^ 6 + 89088 * CM2_11 s
    * s ^ 4 + 245760 * CM2_11 s * s ^ 2 + 267264 * CM2_02 s * s ^ 4 + 737280 * CM2_02 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `c2 · l0 · l0 · l0` of pieces. -/
def Sc2_l0_l0_l0_23 (s : ℝ) : ℝ := 262144 * CM2_20 s + 786432 * CM2_02 s + 786432 * CM2_11 s +
    CM2_20 s * s ^ 12 + 3 * CM2_02 s * s ^ 12 + 3 * CM2_11 s * s ^ 12 + 60 * CM2_20 s * s ^ 10 + 180
    * CM2_02 s * s ^ 10 + 180 * CM2_11 s * s ^ 10 + 1392 * CM2_20 s * s ^ 8 + 4176 * CM2_02 s * s ^
    8 + 4176 * CM2_11 s * s ^ 8 + 15680 * CM2_20 s * s ^ 6 + 47040 * CM2_02 s * s ^ 6 + 47040 *
    CM2_11 s * s ^ 6 + 89088 * CM2_20 s * s ^ 4 + 245760 * CM2_20 s * s ^ 2 + 267264 * CM2_02 s * s
    ^ 4 + 267264 * CM2_11 s * s ^ 4 + 737280 * CM2_02 s * s ^ 2 + 737280 * CM2_11 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `c2 · l0 · l0 · l0` of pieces. -/
def Sc2_l0_l0_l0_32 (s : ℝ) : ℝ := 262144 * CM2_02 s + 786432 * CM2_11 s + 786432 * CM2_20 s +
    CM2_02 s * s ^ 12 + 3 * CM2_11 s * s ^ 12 + 3 * CM2_20 s * s ^ 12 + 60 * CM2_02 s * s ^ 10 + 180
    * CM2_11 s * s ^ 10 + 180 * CM2_20 s * s ^ 10 + 1392 * CM2_02 s * s ^ 8 + 4176 * CM2_11 s * s ^
    8 + 4176 * CM2_20 s * s ^ 8 + 15680 * CM2_02 s * s ^ 6 + 47040 * CM2_11 s * s ^ 6 + 47040 *
    CM2_20 s * s ^ 6 + 89088 * CM2_02 s * s ^ 4 + 245760 * CM2_02 s * s ^ 2 + 267264 * CM2_11 s * s
    ^ 4 + 267264 * CM2_20 s * s ^ 4 + 737280 * CM2_11 s * s ^ 2 + 737280 * CM2_20 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `c2 · l0 · l0 · l0` of pieces. -/
def Sc2_l0_l0_l0_41 (s : ℝ) : ℝ := 262144 * CM2_11 s + 786432 * CM2_20 s + CM2_11 s * s ^ 12 + 3 *
    CM2_20 s * s ^ 12 + 60 * CM2_11 s * s ^ 10 + 180 * CM2_20 s * s ^ 10 + 1392 * CM2_11 s * s ^ 8 +
    4176 * CM2_20 s * s ^ 8 + 15680 * CM2_11 s * s ^ 6 + 47040 * CM2_20 s * s ^ 6 + 89088 * CM2_11 s
    * s ^ 4 + 245760 * CM2_11 s * s ^ 2 + 267264 * CM2_20 s * s ^ 4 + 737280 * CM2_20 s * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `c2 · l0 · l0 · l0` of pieces. -/
def Sc2_l0_l0_l0_50 (s : ℝ) : ℝ := 262144 * CM2_20 s + CM2_20 s * s ^ 12 + 60 * CM2_20 s * s ^ 10 +
    1392 * CM2_20 s * s ^ 8 + 15680 * CM2_20 s * s ^ 6 + 89088 * CM2_20 s * s ^ 4 + 245760 * CM2_20
    s * s ^ 2

/-- Coefficient of `y₀^0 y₁^4` in the product `c3 · l0` of pieces. -/
def Sc3_l0_04 (s : ℝ) : ℝ := 64 * CM2_03 s + CM2_03 s * s ^ 4 + 20 * CM2_03 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^3` in the product `c3 · l0` of pieces. -/
def Sc3_l0_13 (s : ℝ) : ℝ := 64 * CM2_03 s + 64 * CM2_12 s + CM2_03 s * s ^ 4 + CM2_12 s * s ^ 4 +
    20 * CM2_03 s * s ^ 2 + 20 * CM2_12 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^2` in the product `c3 · l0` of pieces. -/
def Sc3_l0_22 (s : ℝ) : ℝ := 64 * CM2_12 s + 64 * CM2_21 s + CM2_12 s * s ^ 4 + CM2_21 s * s ^ 4 +
    20 * CM2_12 s * s ^ 2 + 20 * CM2_21 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^1` in the product `c3 · l0` of pieces. -/
def Sc3_l0_31 (s : ℝ) : ℝ := 64 * CM2_21 s + 64 * CM2_30 s + CM2_21 s * s ^ 4 + CM2_30 s * s ^ 4 +
    20 * CM2_21 s * s ^ 2 + 20 * CM2_30 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^0` in the product `c3 · l0` of pieces. -/
def Sc3_l0_40 (s : ℝ) : ℝ := 64 * CM2_30 s + CM2_30 s * s ^ 4 + 20 * CM2_30 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `c4 · l0` of pieces. -/
def Sc4_l0_05 (s : ℝ) : ℝ := 64 * CM2_04 s + CM2_04 s * s ^ 4 + 20 * CM2_04 s * s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `c4 · l0` of pieces. -/
def Sc4_l0_14 (s : ℝ) : ℝ := 64 * CM2_04 s + 64 * CM2_13 s + CM2_04 s * s ^ 4 + CM2_13 s * s ^ 4 +
    20 * CM2_04 s * s ^ 2 + 20 * CM2_13 s * s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `c4 · l0` of pieces. -/
def Sc4_l0_23 (s : ℝ) : ℝ := 64 * CM2_13 s + 64 * CM2_22 s + CM2_13 s * s ^ 4 + CM2_22 s * s ^ 4 +
    20 * CM2_13 s * s ^ 2 + 20 * CM2_22 s * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `c4 · l0` of pieces. -/
def Sc4_l0_32 (s : ℝ) : ℝ := 64 * CM2_22 s + 64 * CM2_31 s + CM2_22 s * s ^ 4 + CM2_31 s * s ^ 4 +
    20 * CM2_22 s * s ^ 2 + 20 * CM2_31 s * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `c4 · l0` of pieces. -/
def Sc4_l0_41 (s : ℝ) : ℝ := 64 * CM2_31 s + 64 * CM2_40 s + CM2_31 s * s ^ 4 + CM2_40 s * s ^ 4 +
    20 * CM2_31 s * s ^ 2 + 20 * CM2_40 s * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `c4 · l0` of pieces. -/
def Sc4_l0_50 (s : ℝ) : ℝ := 64 * CM2_40 s + CM2_40 s * s ^ 4 + 20 * CM2_40 s * s ^ 2

/-- Coefficient of `y₀^0 y₁^2` in the product `l0 · l0` of pieces. -/
def Sl0_l0_02 (s : ℝ) : ℝ := 4096 + s ^ 8 + 40 * s ^ 6 + 528 * s ^ 4 + 2560 * s ^ 2

/-- Coefficient of `y₀^1 y₁^1` in the product `l0 · l0` of pieces. -/
def Sl0_l0_11 (s : ℝ) : ℝ := 8192 + 2 * s ^ 8 + 80 * s ^ 6 + 1056 * s ^ 4 + 5120 * s ^ 2

/-- Coefficient of `y₀^2 y₁^0` in the product `l0 · l0` of pieces. -/
def Sl0_l0_20 (s : ℝ) : ℝ := 4096 + s ^ 8 + 40 * s ^ 6 + 528 * s ^ 4 + 2560 * s ^ 2

/-- Coefficient of `y₀^0 y₁^3` in the product `l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_03 (s : ℝ) : ℝ := 262144 + s ^ 12 + 60 * s ^ 10 + 1392 * s ^ 8 + 15680 * s ^ 6 + 89088
    * s ^ 4 + 245760 * s ^ 2

/-- Coefficient of `y₀^1 y₁^2` in the product `l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_12 (s : ℝ) : ℝ := 786432 + 3 * s ^ 12 + 180 * s ^ 10 + 4176 * s ^ 8 + 47040 * s ^ 6 +
    267264 * s ^ 4 + 737280 * s ^ 2

/-- Coefficient of `y₀^2 y₁^1` in the product `l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_21 (s : ℝ) : ℝ := 786432 + 3 * s ^ 12 + 180 * s ^ 10 + 4176 * s ^ 8 + 47040 * s ^ 6 +
    267264 * s ^ 4 + 737280 * s ^ 2

/-- Coefficient of `y₀^3 y₁^0` in the product `l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_30 (s : ℝ) : ℝ := 262144 + s ^ 12 + 60 * s ^ 10 + 1392 * s ^ 8 + 15680 * s ^ 6 + 89088
    * s ^ 4 + 245760 * s ^ 2

/-- Coefficient of `y₀^0 y₁^4` in the product `l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_04 (s : ℝ) : ℝ := 16777216 + s ^ 16 + 80 * s ^ 14 + 2656 * s ^ 12 + 47360 * s ^ 10
    + 491776 * s ^ 8 + 3031040 * s ^ 6 + 10878976 * s ^ 4 + 20971520 * s ^ 2

/-- Coefficient of `y₀^1 y₁^3` in the product `l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_13 (s : ℝ) : ℝ := 67108864 + 4 * s ^ 16 + 320 * s ^ 14 + 10624 * s ^ 12 + 189440 *
    s ^ 10 + 1967104 * s ^ 8 + 12124160 * s ^ 6 + 43515904 * s ^ 4 + 83886080 * s ^ 2

/-- Coefficient of `y₀^2 y₁^2` in the product `l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_22 (s : ℝ) : ℝ := 100663296 + 6 * s ^ 16 + 480 * s ^ 14 + 15936 * s ^ 12 + 284160 *
    s ^ 10 + 2950656 * s ^ 8 + 18186240 * s ^ 6 + 65273856 * s ^ 4 + 125829120 * s ^ 2

/-- Coefficient of `y₀^3 y₁^1` in the product `l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_31 (s : ℝ) : ℝ := 67108864 + 4 * s ^ 16 + 320 * s ^ 14 + 10624 * s ^ 12 + 189440 *
    s ^ 10 + 1967104 * s ^ 8 + 12124160 * s ^ 6 + 43515904 * s ^ 4 + 83886080 * s ^ 2

/-- Coefficient of `y₀^4 y₁^0` in the product `l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_40 (s : ℝ) : ℝ := 16777216 + s ^ 16 + 80 * s ^ 14 + 2656 * s ^ 12 + 47360 * s ^ 10
    + 491776 * s ^ 8 + 3031040 * s ^ 6 + 10878976 * s ^ 4 + 20971520 * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `l0 · l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_l0_05 (s : ℝ) : ℝ := 1073741824 + s ^ 20 + 100 * s ^ 18 + 4320 * s ^ 16 + 105600 *
    s ^ 14 + 1608960 * s ^ 12 + 15897600 * s ^ 10 + 102973440 * s ^ 8 + 432537600 * s ^ 6 +
    1132462080 * s ^ 4 + 1677721600 * s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `l0 · l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_l0_14 (s : ℝ) : ℝ := 5368709120 + 5 * s ^ 20 + 500 * s ^ 18 + 21600 * s ^ 16 +
    528000 * s ^ 14 + 8044800 * s ^ 12 + 79488000 * s ^ 10 + 514867200 * s ^ 8 + 2162688000 * s ^ 6
    + 5662310400 * s ^ 4 + 8388608000 * s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `l0 · l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_l0_23 (s : ℝ) : ℝ := 10737418240 + 10 * s ^ 20 + 1000 * s ^ 18 + 43200 * s ^ 16 +
    1056000 * s ^ 14 + 16089600 * s ^ 12 + 158976000 * s ^ 10 + 1029734400 * s ^ 8 + 4325376000 * s
    ^ 6 + 11324620800 * s ^ 4 + 16777216000 * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `l0 · l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_l0_32 (s : ℝ) : ℝ := 10737418240 + 10 * s ^ 20 + 1000 * s ^ 18 + 43200 * s ^ 16 +
    1056000 * s ^ 14 + 16089600 * s ^ 12 + 158976000 * s ^ 10 + 1029734400 * s ^ 8 + 4325376000 * s
    ^ 6 + 11324620800 * s ^ 4 + 16777216000 * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `l0 · l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_l0_41 (s : ℝ) : ℝ := 5368709120 + 5 * s ^ 20 + 500 * s ^ 18 + 21600 * s ^ 16 +
    528000 * s ^ 14 + 8044800 * s ^ 12 + 79488000 * s ^ 10 + 514867200 * s ^ 8 + 2162688000 * s ^ 6
    + 5662310400 * s ^ 4 + 8388608000 * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `l0 · l0 · l0 · l0 · l0` of pieces. -/
def Sl0_l0_l0_l0_l0_50 (s : ℝ) : ℝ := 1073741824 + s ^ 20 + 100 * s ^ 18 + 4320 * s ^ 16 + 105600 *
    s ^ 14 + 1608960 * s ^ 12 + 15897600 * s ^ 10 + 102973440 * s ^ 8 + 432537600 * s ^ 6 +
    1132462080 * s ^ 4 + 1677721600 * s ^ 2

/-- Coefficient of `y₀^0 y₁^5` in the product `l0 · l0 · l0 · l0 · l2` of pieces. -/
def Sl0_l0_l0_l0_l2_05 (s : ℝ) : ℝ := 402653184 + 3 * s ^ 18 + 6 * s ^ 17 + 264 * s ^ 16 + 480 * s ^
    15 + 9888 * s ^ 14 + 15936 * s ^ 13 + 205824 * s ^ 12 + 284160 * s ^ 11 + 2611968 * s ^ 10 +
    2950656 * s ^ 9 + 18186240 * s ^ 7 + 20895744 * s ^ 8 + 65273856 * s ^ 5 + 100663296 * s +
    105381888 * s ^ 6 + 125829120 * s ^ 3 + 324009984 * s ^ 4 + 553648128 * s ^ 2

/-- Coefficient of `y₀^1 y₁^4` in the product `l0 · l0 · l0 · l0 · l2` of pieces. -/
def Sl0_l0_l0_l0_l2_14 (s : ℝ) : ℝ := 2013265920 + 15 * s ^ 18 + 18 * s ^ 17 + 1320 * s ^ 16 + 1440
    * s ^ 15 + 47808 * s ^ 13 + 49440 * s ^ 14 + 852480 * s ^ 11 + 1029120 * s ^ 12 + 8851968 * s ^
    9 + 13059840 * s ^ 10 + 54558720 * s ^ 7 + 104478720 * s ^ 8 + 195821568 * s ^ 5 + 301989888 * s
    + 377487360 * s ^ 3 + 526909440 * s ^ 6 + 1620049920 * s ^ 4 + 2768240640 * s ^ 2

/-- Coefficient of `y₀^2 y₁^3` in the product `l0 · l0 · l0 · l0 · l2` of pieces. -/
def Sl0_l0_l0_l0_l2_23 (s : ℝ) : ℝ := 4026531840 + 12 * s ^ 17 + 30 * s ^ 18 + 960 * s ^ 15 + 2640 *
    s ^ 16 + 31872 * s ^ 13 + 98880 * s ^ 14 + 568320 * s ^ 11 + 2058240 * s ^ 12 + 5901312 * s ^ 9
    + 26119680 * s ^ 10 + 36372480 * s ^ 7 + 130547712 * s ^ 5 + 201326592 * s + 208957440 * s ^ 8 +
    251658240 * s ^ 3 + 1053818880 * s ^ 6 + 3240099840 * s ^ 4 + 5536481280 * s ^ 2

/-- Coefficient of `y₀^3 y₁^2` in the product `l0 · l0 · l0 · l0 · l2` of pieces. -/
def Sl0_l0_l0_l0_l2_32 (s : ℝ) : ℝ := 4026531840 - 251658240 * s ^ 3 - 201326592 * s - 130547712 * s
    ^ 5 - 36372480 * s ^ 7 - 5901312 * s ^ 9 - 568320 * s ^ 11 - 31872 * s ^ 13 - 960 * s ^ 15 - 12
    * s ^ 17 + 30 * s ^ 18 + 2640 * s ^ 16 + 98880 * s ^ 14 + 2058240 * s ^ 12 + 26119680 * s ^ 10 +
    208957440 * s ^ 8 + 1053818880 * s ^ 6 + 3240099840 * s ^ 4 + 5536481280 * s ^ 2

/-- Coefficient of `y₀^4 y₁^1` in the product `l0 · l0 · l0 · l0 · l2` of pieces. -/
def Sl0_l0_l0_l0_l2_41 (s : ℝ) : ℝ := 2013265920 - 377487360 * s ^ 3 - 301989888 * s - 195821568 * s
    ^ 5 - 54558720 * s ^ 7 - 8851968 * s ^ 9 - 852480 * s ^ 11 - 47808 * s ^ 13 - 1440 * s ^ 15 - 18
    * s ^ 17 + 15 * s ^ 18 + 1320 * s ^ 16 + 49440 * s ^ 14 + 1029120 * s ^ 12 + 13059840 * s ^ 10 +
    104478720 * s ^ 8 + 526909440 * s ^ 6 + 1620049920 * s ^ 4 + 2768240640 * s ^ 2

/-- Coefficient of `y₀^5 y₁^0` in the product `l0 · l0 · l0 · l0 · l2` of pieces. -/
def Sl0_l0_l0_l0_l2_50 (s : ℝ) : ℝ := 402653184 - 125829120 * s ^ 3 - 100663296 * s - 65273856 * s ^
    5 - 18186240 * s ^ 7 - 2950656 * s ^ 9 - 284160 * s ^ 11 - 15936 * s ^ 13 - 480 * s ^ 15 - 6 * s
    ^ 17 + 3 * s ^ 18 + 264 * s ^ 16 + 9888 * s ^ 14 + 205824 * s ^ 12 + 2611968 * s ^ 10 + 20895744
    * s ^ 8 + 105381888 * s ^ 6 + 324009984 * s ^ 4 + 553648128 * s ^ 2

/-- Coefficient of `y₀^0 y₁^4` in the product `l0 · l0 · l0 · l3` of pieces. -/
def Sl0_l0_l0_l3_04 (s : ℝ) : ℝ := -2097152 + s ^ 14 + s ^ 15 - 1703936 * s ^ 2 - 466944 * s ^ 4 -
    36352 * s ^ 6 + 52 * s ^ 12 + 70 * s ^ 13 + 912 * s ^ 10 + 1992 * s ^ 11 + 4544 * s ^ 8 + 29600
    * s ^ 9 + 245888 * s ^ 7 + 1136640 * s ^ 5 + 2621440 * s + 2719744 * s ^ 3

/-- Coefficient of `y₀^1 y₁^3` in the product `l0 · l0 · l0 · l3` of pieces. -/
def Sl0_l0_l0_l3_13 (s : ℝ) : ℝ := -4194304 - 3407872 * s ^ 2 - 933888 * s ^ 4 - 72704 * s ^ 6 + 2 *
    s ^ 14 + 4 * s ^ 15 + 104 * s ^ 12 + 280 * s ^ 13 + 1824 * s ^ 10 + 7968 * s ^ 11 + 9088 * s ^ 8
    + 118400 * s ^ 9 + 983552 * s ^ 7 + 4546560 * s ^ 5 + 10485760 * s + 10878976 * s ^ 3

/-- Coefficient of `y₀^2 y₁^2` in the product `l0 · l0 · l0 · l3` of pieces. -/
def Sl0_l0_l0_l3_22 (s : ℝ) : ℝ := 6 * s ^ 15 + 420 * s ^ 13 + 11952 * s ^ 11 + 177600 * s ^ 9 +
    1475328 * s ^ 7 + 6819840 * s ^ 5 + 15728640 * s + 16318464 * s ^ 3

/-- Coefficient of `y₀^3 y₁^1` in the product `l0 · l0 · l0 · l3` of pieces. -/
def Sl0_l0_l0_l3_31 (s : ℝ) : ℝ := 4194304 - 9088 * s ^ 8 - 1824 * s ^ 10 - 104 * s ^ 12 - 2 * s ^
    14 + 4 * s ^ 15 + 280 * s ^ 13 + 7968 * s ^ 11 + 72704 * s ^ 6 + 118400 * s ^ 9 + 933888 * s ^ 4
    + 983552 * s ^ 7 + 3407872 * s ^ 2 + 4546560 * s ^ 5 + 10485760 * s + 10878976 * s ^ 3

/-- Coefficient of `y₀^4 y₁^0` in the product `l0 · l0 · l0 · l3` of pieces. -/
def Sl0_l0_l0_l3_40 (s : ℝ) : ℝ := 2097152 + s ^ 15 - s ^ 14 - 4544 * s ^ 8 - 912 * s ^ 10 - 52 * s
    ^ 12 + 70 * s ^ 13 + 1992 * s ^ 11 + 29600 * s ^ 9 + 36352 * s ^ 6 + 245888 * s ^ 7 + 466944 * s
    ^ 4 + 1136640 * s ^ 5 + 1703936 * s ^ 2 + 2621440 * s + 2719744 * s ^ 3

/-- Coefficient of `y₀^0 y₁^3` in the product `l0 · l0 · l2` of pieces. -/
def Sl0_l0_l2_03 (s : ℝ) : ℝ := 98304 + 3 * s ^ 10 + 6 * s ^ 9 + 144 * s ^ 8 + 240 * s ^ 7 + 2544 *
    s ^ 6 + 3168 * s ^ 5 + 15360 * s ^ 3 + 20352 * s ^ 4 + 24576 * s + 73728 * s ^ 2

/-- Coefficient of `y₀^1 y₁^2` in the product `l0 · l0 · l2` of pieces. -/
def Sl0_l0_l2_12 (s : ℝ) : ℝ := 294912 + 6 * s ^ 9 + 9 * s ^ 10 + 240 * s ^ 7 + 432 * s ^ 8 + 3168 *
    s ^ 5 + 7632 * s ^ 6 + 15360 * s ^ 3 + 24576 * s + 61056 * s ^ 4 + 221184 * s ^ 2

/-- Coefficient of `y₀^2 y₁^1` in the product `l0 · l0 · l2` of pieces. -/
def Sl0_l0_l2_21 (s : ℝ) : ℝ := 294912 - 24576 * s - 15360 * s ^ 3 - 3168 * s ^ 5 - 240 * s ^ 7 - 6
    * s ^ 9 + 9 * s ^ 10 + 432 * s ^ 8 + 7632 * s ^ 6 + 61056 * s ^ 4 + 221184 * s ^ 2

/-- Coefficient of `y₀^3 y₁^0` in the product `l0 · l0 · l2` of pieces. -/
def Sl0_l0_l2_30 (s : ℝ) : ℝ := 98304 - 24576 * s - 15360 * s ^ 3 - 3168 * s ^ 5 - 240 * s ^ 7 - 6 *
    s ^ 9 + 3 * s ^ 10 + 144 * s ^ 8 + 2544 * s ^ 6 + 20352 * s ^ 4 + 73728 * s ^ 2

/-- Coefficient of `y₀^0 y₁^2` in the product `l0 · l3` of pieces. -/
def Sl0_l3_02 (s : ℝ) : ℝ := -512 + s ^ 6 + s ^ 7 - 96 * s ^ 2 + 12 * s ^ 4 + 30 * s ^ 5 + 264 * s ^
    3 + 640 * s

/-- Coefficient of `y₀^1 y₁^1` in the product `l0 · l3` of pieces. -/
def Sl0_l3_11 (s : ℝ) : ℝ := 2 * s ^ 7 + 60 * s ^ 5 + 528 * s ^ 3 + 1280 * s

/-- Coefficient of `y₀^2 y₁^0` in the product `l0 · l3` of pieces. -/
def Sl0_l3_20 (s : ℝ) : ℝ := 512 + s ^ 7 - s ^ 6 - 12 * s ^ 4 + 30 * s ^ 5 + 96 * s ^ 2 + 264 * s ^
    3 + 640 * s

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


end BautinW3
end VSM
end powerlib.GFM.Line
