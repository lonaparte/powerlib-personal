import theorem.GridTiedConverter.GFM.HopfLineLPFSliceCoefficients

/-! # The VSM with a power filter on the zero-current slice, part `Key`

Part `Key` of the proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.

Results
* `Internal.sl_key0` — theorem
* `Internal.sl_key1` — theorem
* `Internal.sl_key2` — theorem
* `Internal.sl_key3` — theorem
* `Internal.sl_key4` — theorem
* `Internal.sl_key5` — theorem
* `Internal.sl_key6` — theorem
* `Internal.sl_key7` — theorem
* `Internal.sl_key8` — theorem
* `Internal.sl_key` — **The key identity of the slice**:
  `Re(N̂ conj D̂) = −18 (ω² + d²) w² ω⁸ |L_q|² 𝔅` (certificate split along the powers of `d`).

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLineLPFSlice`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfLineLPFSliceCore`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex Matrix Polynomial
open powerlib.Dynamics (State coord)
open powerlib.NormalForm.LyapunovCoefficient
namespace Internal
end Internal
open Internal

@[tmio M, powerlib_domain] theorem Internal.sl_key0 (σ w O : ℝ) :
    slNr0 σ w O * slDr0 σ w O + slNi0 σ w O * slDi0 σ w O =
      -18 * w ^ 2 * O ^ 8 * ((σ ^ 2 + w ^ 2 - O ^ 2) ^ 2 + 4 * σ ^ 2 * O ^ 2) * (O ^ 2 *
          sliceBautinCoeff 0 σ w O) := by
  simp only [slDi0, slDr0, slNi0, slNr0, sliceBautinCoeff]
  poly_rfl

@[tmio M, powerlib_domain] theorem Internal.sl_key1 (σ w O : ℝ) :
    slNr0 σ w O * slDr1 σ w O + slNi0 σ w O * slDi1 σ w O +
      slNr1 σ w O * slDr0 σ w O + slNi1 σ w O * slDi0 σ w O =
      -18 * w ^ 2 * O ^ 8 * ((σ ^ 2 + w ^ 2 - O ^ 2) ^ 2 + 4 * σ ^ 2 * O ^ 2) * (O ^ 2 *
          sliceBautinCoeff 1 σ w O) := by
  simp only [slDi0, slDi1, slDr0, slDr1, slNi0, slNi1, slNr0, slNr1, sliceBautinCoeff]
  poly_rfl

@[tmio M, powerlib_domain] theorem Internal.sl_key2 (σ w O : ℝ) :
    slNr0 σ w O * slDr2 σ w O + slNi0 σ w O * slDi2 σ w O +
      slNr1 σ w O * slDr1 σ w O + slNi1 σ w O * slDi1 σ w O +
      slNr2 σ w O * slDr0 σ w O + slNi2 σ w O * slDi0 σ w O =
      -18 * w ^ 2 * O ^ 8 * ((σ ^ 2 + w ^ 2 - O ^ 2) ^ 2 + 4 * σ ^ 2 * O ^ 2) * (O ^ 2 *
          sliceBautinCoeff 2 σ w O + sliceBautinCoeff 0 σ w O) := by
  simp only [slDi0, slDi1, slDi2, slDr0, slDr1, slDr2, slNi0, slNi1, slNi2, slNr0, slNr1, slNr2,
      sliceBautinCoeff]
  poly_rfl

@[tmio M, powerlib_domain] theorem Internal.sl_key3 (σ w O : ℝ) :
    slNr0 σ w O * slDr3 σ w O + slNi0 σ w O * slDi3 σ w O +
      slNr1 σ w O * slDr2 σ w O + slNi1 σ w O * slDi2 σ w O +
      slNr2 σ w O * slDr1 σ w O + slNi2 σ w O * slDi1 σ w O +
      slNr3 σ w O * slDr0 σ w O + slNi3 σ w O * slDi0 σ w O =
      -18 * w ^ 2 * O ^ 8 * ((σ ^ 2 + w ^ 2 - O ^ 2) ^ 2 + 4 * σ ^ 2 * O ^ 2) * (O ^ 2 *
          sliceBautinCoeff 3 σ w O + sliceBautinCoeff 1 σ w O) := by
  simp only [slDi0, slDi1, slDi2, slDi3, slDr0, slDr1, slDr2, slDr3, slNi0, slNi1, slNi2, slNi3,
      slNr0, slNr1, slNr2, slNr3, sliceBautinCoeff]
  poly_rfl

@[tmio M, powerlib_domain] theorem Internal.sl_key4 (σ w O : ℝ) :
    slNr0 σ w O * slDr4 σ w O + slNi0 σ w O * slDi4 σ w O +
      slNr1 σ w O * slDr3 σ w O + slNi1 σ w O * slDi3 σ w O +
      slNr2 σ w O * slDr2 σ w O + slNi2 σ w O * slDi2 σ w O +
      slNr3 σ w O * slDr1 σ w O + slNi3 σ w O * slDi1 σ w O +
      slNr4 σ w O * slDr0 σ w O + slNi4 σ w O * slDi0 σ w O =
      -18 * w ^ 2 * O ^ 8 * ((σ ^ 2 + w ^ 2 - O ^ 2) ^ 2 + 4 * σ ^ 2 * O ^ 2) * (O ^ 2 *
          sliceBautinCoeff 4 σ w O + sliceBautinCoeff 2 σ w O) := by
  simp only [slDi0, slDi1, slDi2, slDi3, slDi4, slDr0, slDr1, slDr2, slDr3, slDr4, slNi0, slNi1,
      slNi2, slNi3, slNi4, slNr0, slNr1, slNr2, slNr3, slNr4, sliceBautinCoeff]
  poly_rfl

@[tmio M, powerlib_domain] theorem Internal.sl_key5 (σ w O : ℝ) :
    slNr1 σ w O * slDr4 σ w O + slNi1 σ w O * slDi4 σ w O +
      slNr2 σ w O * slDr3 σ w O + slNi2 σ w O * slDi3 σ w O +
      slNr3 σ w O * slDr2 σ w O + slNi3 σ w O * slDi2 σ w O +
      slNr4 σ w O * slDr1 σ w O + slNi4 σ w O * slDi1 σ w O =
      -18 * w ^ 2 * O ^ 8 * ((σ ^ 2 + w ^ 2 - O ^ 2) ^ 2 + 4 * σ ^ 2 * O ^ 2) * (O ^ 2 *
          sliceBautinCoeff 5 σ w O + sliceBautinCoeff 3 σ w O) := by
  simp only [slDi1, slDi2, slDi3, slDi4, slDr1, slDr2, slDr3, slDr4, slNi1, slNi2, slNi3, slNi4,
      slNr1, slNr2, slNr3, slNr4, sliceBautinCoeff]
  poly_rfl

@[tmio M, powerlib_domain] theorem Internal.sl_key6 (σ w O : ℝ) :
    slNr2 σ w O * slDr4 σ w O + slNi2 σ w O * slDi4 σ w O +
      slNr3 σ w O * slDr3 σ w O + slNi3 σ w O * slDi3 σ w O +
      slNr4 σ w O * slDr2 σ w O + slNi4 σ w O * slDi2 σ w O =
      -18 * w ^ 2 * O ^ 8 * ((σ ^ 2 + w ^ 2 - O ^ 2) ^ 2 + 4 * σ ^ 2 * O ^ 2) * (O ^ 2 *
          sliceBautinCoeff 6 σ w O + sliceBautinCoeff 4 σ w O) := by
  simp only [slDi2, slDi3, slDi4, slDr2, slDr3, slDr4, slNi2, slNi3, slNi4, slNr2, slNr3, slNr4,
      sliceBautinCoeff]
  poly_rfl

@[tmio M, powerlib_domain] theorem Internal.sl_key7 (σ w O : ℝ) :
    slNr3 σ w O * slDr4 σ w O + slNi3 σ w O * slDi4 σ w O +
      slNr4 σ w O * slDr3 σ w O + slNi4 σ w O * slDi3 σ w O =
      -18 * w ^ 2 * O ^ 8 * ((σ ^ 2 + w ^ 2 - O ^ 2) ^ 2 + 4 * σ ^ 2 * O ^ 2) * (0 +
          sliceBautinCoeff 5 σ w O) := by
  simp only [slDi3, slDi4, slDr3, slDr4, slNi3, slNi4, slNr3, slNr4, sliceBautinCoeff]
  poly_rfl

@[tmio M, powerlib_domain] theorem Internal.sl_key8 (σ w O : ℝ) :
    slNr4 σ w O * slDr4 σ w O + slNi4 σ w O * slDi4 σ w O =
      -18 * w ^ 2 * O ^ 8 * ((σ ^ 2 + w ^ 2 - O ^ 2) ^ 2 + 4 * σ ^ 2 * O ^ 2) * (0 +
          sliceBautinCoeff 6 σ w O) := by
  simp only [slDi4, slDr4, slNi4, slNr4, sliceBautinCoeff]
  poly_rfl

/-- **The key identity of the slice**: `Re(N̂ conj D̂) = −18 (ω² + d²) w² ω⁸ |L_q|² 𝔅`
(certificate split along the powers of `d`). -/
@[tmio M, powerlib_domain] theorem Internal.sl_key (d σ w O : ℝ) :
    slNr d σ w O * slDr d σ w O + slNi d σ w O * slDi d σ w O =
      -18 * (O ^ 2 + d ^ 2) * w ^ 2 * O ^ 8 * ((σ ^ 2 + w ^ 2 - O ^ 2) ^ 2 + 4 * σ ^ 2 * O ^ 2) *
          sliceBautin d σ w O := by
  rw [sl_Nr_coeffs, sl_Ni_coeffs, sl_Dr_coeffs, sl_Di_coeffs, sliceBautin]
  linear_combination (norm := poly_rfl)
      sl_key0 σ w O + d * sl_key1 σ w O + d ^ 2 * sl_key2 σ w O + d ^ 3 *
      sl_key3 σ w O + d ^ 4 * sl_key4 σ w O + d ^ 5 * sl_key5 σ w O + d ^ 6 * sl_key6 σ w O +
      d ^ 7 * sl_key7 σ w O + d ^ 8 * sl_key8 σ w O


end VSMLPF
end powerlib.GFM.Line
