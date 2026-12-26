import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoChain07
import theorem.Dynamics.PolyIdentityField

/-! # The loaded one-axis machine: the chain of `harmG G 2` (8)

Continuation of `OneAxisFieldLoadedHarmonicTwoChain07` (the closed-form chain of
`harmG_two_loaded`, files `…Chain01` to `…Chain18`, in order): the steps from `mb32` on.

Every intermediate quantity `X` of the composition `harmG_two_loaded` is carried in the form
`X · qXD = qXR + qXI j` with a denominator `qXD` (an integer times powers of `w, c, ν, s` and of
the factors `fS1 = s² + ν²`, `fS4 = s² + 4ν²`, `fS9 = s² + 9ν²`, `fS16 = s² + 16ν²`,
`fEN = e² + ν²`, `fES = e + s`) and numerators `qXR`, `qXI` that are sums of monomials in the
outer variables `w, c, α, β, γ, α₂, β₂, γ₂, α₃, k, V` with coefficient polynomials `p…` in
`e, s, ν` only. Each step of the composition (a linear combination of products, a division by
`jκν` or by `jκν + s`) is one theorem `g…`: from the forms of its inputs it gives the form of
its output. Its proof splits into one `ring` identity per outer monomial between the
coefficient polynomials (`i…`, each a few thousand products at most), their assembly over the
outer monomials (`a…`, `linear_combination` over opaque coefficients) and the complex glue.

The reduced variables are those of `OneAxisFieldLoadedResponse.Loaded.response_closed`:
`w = ω₀`, `c = −K₂/(2H)`, `e = −1/τ`, `s = σ`, `ν`, `α = K₁δ/(2H)`, `β = K₁E/(2H)`,
`γ = K₄δ/T'_{d0}`, `α₂ = K₁δδ/(2H)`, `β₂ = K₁δE/(2H)`, `γ₂ = K₄δδ/T'_{d0}`,
`α₃ = K₁δδδ/(2H)`, `k = D̂/(2H)`, `V = V̂/T'_{d0}`.

Scope.
* Pure algebra in the reduced variables (no machine hypotheses); the nonvanishing hypotheses of
  a step (`ν ≠ 0`, and `s ≠ 0`, `c ≠ 0`, `w ≠ 0`, `e + s ≠ 0` where a common factor is
  cancelled) are stated on that step.
* Not covered: the identification of the inputs of the chain (the base vectors `u, l, r, p`,
  the first-order response `z`, `w₀, w₁, w₂, v₀, v₁`, the amplitudes `kyC`, `kyF`, `cube1`) with
  the machine through `response_closed`, `v1_closed`, `kyC_closed`, `r3_pieces_closed`, and the
  matching of the steps with the `let`s of `harmG_two_loaded`; with them,
  `harmG harmData 2 = qHR / qHD` follows. Not covered either: the sign of `qHR`.

Source: the item "Not covered: the expansion of the composition into one rational function" of
`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwo.lean`; `Loaded.harmG_two_loaded`,
`Loaded.harmData_solve`.

Results.
* `HarmTwoChain.gmb32`, `HarmTwoChain.gb3` — the closed forms of these steps of the composition
  (one theorem `g…` per step, 4 steps in this file, from `mb32` to `b3`).

Corrections.
None: an extension (closed forms of the steps of `harmG_two_loaded`).

Family and connection conclusions.
None: algebra of the response amplitudes of the machine; no family membership is stated.
-/

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

open Complex

set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c1 (e s ν : ℝ) :
    (pmb32i1 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb32u0i0 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb32u1i1 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb32u2i0 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb32u4i0 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb32u5i1 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb32i1, pmb32u0i0, pmb32u1i1, pmb32u2i0, pmb32u4i0, pmb32u5i1];
      poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c2 (e s ν : ℝ) :
    (pmb32i2 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0i5 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3i7 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb32u5i2 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31u0i5, pmb31u3i7, pmb32i2, pmb32u5i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c3 (e s ν : ℝ) :
    (pmb32i3 e s ν =
      720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5i3 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9i3 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb32u5i3 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31u5i3, pmb31u9i3, pmb32i3, pmb32u5i3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c4 (e s ν : ℝ) :
    (-(pmb31i10 e s ν) =
      -(32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i9 e s ν)) := by
  simp only [fS1, fS9, pmb31i10, pmb31u11i9]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c5 (e s ν : ℝ) :
    (pmb32i5 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb32u0i2 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb32u1i3 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb32u2i2 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb32u4i2 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb32u5i5 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb32i5, pmb32u0i2, pmb32u1i3, pmb32u2i2, pmb32u4i2, pmb32u5i5];
      poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c6 (e s ν : ℝ) :
    (pmb32i6 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0i8 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3i10 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb32u5i6 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31u0i8, pmb31u3i10, pmb32i6, pmb32u5i6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c7 (e s ν : ℝ) :
    (pmb32i7 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb32u0i4 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb32u1i5 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb32u2i3 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb32u4i3 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb32u5i7 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb32i7, pmb32u0i4, pmb32u1i5, pmb32u2i3, pmb32u4i3, pmb32u5i7];
      poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c8 (e s ν : ℝ) :
    (pmb32i8 e s ν =
      720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5i8 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9i8 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb32u5i8 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31u5i8, pmb31u9i8, pmb32i8, pmb32u5i8]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c9 (e s ν : ℝ) :
    (pmb32i9 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0i11 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3i13 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5i10 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9i10 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb32u5i9 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31u0i11, pmb31u3i13, pmb31u5i10, pmb31u9i10, pmb32i9,
      pmb32u5i9]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c13 (e s ν : ℝ) :
    (pmb32r0 e s ν =
      90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r1 e s ν
      + 17280 * ν ^ (6:ℕ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * pmb31u7r1 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r1 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31u11r1, pmb31u3r1, pmb31u7r1, pmb32r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c14 (e s ν : ℝ) :
    (pmb32r1 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb32u0r0 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb32u1r1 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb32u2r0 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb32u4r0 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb32u5r1 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb32r1, pmb32u0r0, pmb32u1r1, pmb32u2r0, pmb32u4r0, pmb32u5r1];
      poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c15 (e s ν : ℝ) :
    (pmb32r2 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r5 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r7 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb32u5r2 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31u0r5, pmb31u3r7, pmb32r2, pmb32u5r2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c16 (e s ν : ℝ) :
    (pmb32r3 e s ν =
      720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5r3 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r3 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb32u5r3 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31u5r3, pmb31u9r3, pmb32r3, pmb32u5r3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c17 (e s ν : ℝ) :
    (-(pmb31r10 e s ν) =
      -(32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r9 e s ν)) := by
  simp only [fS1, fS9, pmb31r10, pmb31u11r9]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c18 (e s ν : ℝ) :
    (pmb32r5 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb32u0r2 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb32u1r3 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb32u2r2 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb32u4r2 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb32u5r5 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb32r5, pmb32u0r2, pmb32u1r3, pmb32u2r2, pmb32u4r2, pmb32u5r5];
      poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c19 (e s ν : ℝ) :
    (pmb32r6 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r8 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r10 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb32u5r6 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31u0r8, pmb31u3r10, pmb32r6, pmb32u5r6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c20 (e s ν : ℝ) :
    (pmb32r7 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb32u0r4 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb32u1r5 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb32u2r3 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb32u4r3 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb32u5r7 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb32r7, pmb32u0r4, pmb32u1r5, pmb32u2r3, pmb32u4r3, pmb32u5r7];
      poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c21 (e s ν : ℝ) :
    (pmb32r8 e s ν =
      720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5r8 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r8 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb32u5r8 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31u5r8, pmb31u9r8, pmb32r8, pmb32u5r8]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem imb32c22 (e s ν : ℝ) :
    (pmb32r9 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r11 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r13 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5r10 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r10 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb32u5r9 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31u0r11, pmb31u3r13, pmb31u5r10, pmb31u9r10, pmb32r9,
      pmb32u5r9]; poly_rfl
/-- The real part of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem amb32r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmb32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * qmb32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * qmb32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * qmb32_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 17280 * ν ^ (6:ℕ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * qmb32_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν)
      * qmb32_4R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * qmb32_5R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himb32c13_0 := imb32c13 e s ν
  have himb32c14_0 := imb32c14 e s ν
  have himb32c15_0 := imb32c15 e s ν
  have himb32c16_0 := imb32c16 e s ν
  have himb32c17_0 := imb32c17 e s ν
  have himb32c18_0 := imb32c18 e s ν
  have himb32c19_0 := imb32c19 e s ν
  have himb32c20_0 := imb32c20 e s ν
  have himb32c21_0 := imb32c21 e s ν
  have himb32c22_0 := imb32c22 e s ν
  have himb32c23_0 := imb31c41 e s ν
  have himb32c24_0 := imb31c42 e s ν
  have himb32c25_0 := imb31c43 e s ν
  simp only [qmb32R, qmb32_0R, qmb32_1R, qmb32_2R, qmb32_3R, qmb32_4R, qmb32_5R]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * c * γ * k ^ (2:ℕ) * V * himb32c13_0
    + w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32c14_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * γ * β₂ * V ^ (3:ℕ) * himb32c15_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ₂ * V ^ (3:ℕ) * himb32c16_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ * V ^ (3:ℕ) * himb32c17_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ) * himb32c18_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * γ * α₂ * V ^ (3:ℕ) * himb32c19_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32c20_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ₂ * V ^ (3:ℕ) * himb32c21_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ) * himb32c22_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32c23_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32c24_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ) * himb32c25_0
/-- The imaginary part of the step `mb32`. -/
@[tmio M, powerlib_domain] private theorem amb32i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmb32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * qmb32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * qmb32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * qmb32_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 17280 * ν ^ (6:ℕ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * qmb32_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν)
      * qmb32_4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * qmb32_5I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himb32c0_0 := imb32c0 e s ν
  have himb32c1_0 := imb32c1 e s ν
  have himb32c2_0 := imb32c2 e s ν
  have himb32c3_0 := imb32c3 e s ν
  have himb32c4_0 := imb32c4 e s ν
  have himb32c5_0 := imb32c5 e s ν
  have himb32c6_0 := imb32c6 e s ν
  have himb32c7_0 := imb32c7 e s ν
  have himb32c8_0 := imb32c8 e s ν
  have himb32c9_0 := imb32c9 e s ν
  have himb32c10_0 := imb31c19 e s ν
  have himb32c11_0 := imb31c20 e s ν
  have himb32c12_0 := imb31c21 e s ν
  simp only [qmb32I, qmb32_0I, qmb32_1I, qmb32_2I, qmb32_3I, qmb32_4I, qmb32_5I]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * c * γ * k ^ (2:ℕ) * V * himb32c0_0
    + w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32c1_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * γ * β₂ * V ^ (3:ℕ) * himb32c2_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ₂ * V ^ (3:ℕ) * himb32c3_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ * V ^ (3:ℕ) * himb32c4_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ) * himb32c5_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * γ * α₂ * V ^ (3:ℕ) * himb32c6_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32c7_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ₂ * V ^ (3:ℕ) * himb32c8_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ) * himb32c9_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32c10_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32c11_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ) * himb32c12_0
/-- The closed form of the step `mb32` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gmb32 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_mb32_0
    x_mb32_1 x_mb32_2 x_mb32_3 x_mb32_4 x_mb32_5 : ℂ) (hX : X = (1:ℂ) * x_mb32_0 + (1:ℂ) * x_mb32_1
    + (1:ℂ) * x_mb32_2 + (1:ℂ) * x_mb32_3 + (1:ℂ) * x_mb32_4 + (1:ℂ) * x_mb32_5) (h_mb32_0 :
    x_mb32_0 * ((qmb32_0D w c e s ν : ℝ) : ℂ) = ((qmb32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    ℂ) + ((qmb32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_mb32_1 : x_mb32_1 *
    ((qmb32_1D w c e s ν : ℝ) : ℂ) = ((qmb32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qmb32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_mb32_2 : x_mb32_2 * ((qmb32_2D w c
    e s ν : ℝ) : ℂ) = ((qmb32_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmb32_2I w c e s ν α
    β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_mb32_3 : x_mb32_3 * ((qmb32_3D w c e s ν : ℝ) : ℂ) =
    ((qmb32_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmb32_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) (h_mb32_4 : x_mb32_4 * ((qmb32_4D w c e s ν : ℝ) : ℂ) = ((qmb32_4R w c e s ν α
    β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmb32_4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_mb32_5 : x_mb32_5 * ((qmb32_5D w c e s ν : ℝ) : ℂ) = ((qmb32_5R w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qmb32_5I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qmb32D w c e s ν : ℝ) : ℂ) = ((qmb32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qmb32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (amb32r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (amb32i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qmb32D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((3:ℝ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) *
      qmb32_0D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb32D, qmb32_0D]; poly_rfl)
  push_cast at hD0
  have hD1 : ((qmb32D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((90:ℝ) * (fS4 s ν) * (fS9 s ν) * (fS16 s ν)
      * qmb32_1D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb32D, qmb32_1D]; poly_rfl)
  push_cast at hD1
  have hD2 : ((qmb32D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((720:ℝ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) *
      (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * qmb32_2D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb32D, qmb32_2D]; poly_rfl)
  push_cast at hD2
  have hD3 : ((qmb32D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((17280:ℝ) * ν ^ (6:ℕ) * s * (fS1 s ν) ^
      (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * qmb32_3D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb32D, qmb32_3D]; poly_rfl)
  push_cast at hD3
  have hD4 : ((qmb32D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((12:ℝ) * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν)
      * (fS9 s ν) * qmb32_4D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb32D, qmb32_4D]; poly_rfl)
  push_cast at hD4
  have hD5 : ((qmb32D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((32:ℝ) * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^
      (2:ℕ) * qmb32_5D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb32D, qmb32_5D]; poly_rfl)
  push_cast at hD5
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_mb32_0) * hD0 + ((3:ℂ) * ((s : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ) ^
      (2:ℕ) * ((fS4 s ν : ℝ) : ℂ)) * h_mb32_0 + ((1:ℂ) * x_mb32_1) * hD1 + ((90:ℂ) * ((fS4 s ν :
      ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ) * ((fS16 s ν : ℝ) : ℂ)) * h_mb32_1 + ((1:ℂ) * x_mb32_2) * hD2 +
      ((720:ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (2:ℕ) * ((fS4 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ) ^ (2:ℕ) *
      ((fS16 s ν : ℝ) : ℂ)) * h_mb32_2 + ((1:ℂ) * x_mb32_3) * hD3 + ((17280:ℂ) * ((ν : ℝ) : ℂ) ^
      (6:ℕ) * ((s : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (2:ℕ) * ((fS4 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) :
      ℂ) ^ (2:ℕ) * ((fS16 s ν : ℝ) : ℂ)) * h_mb32_3 + ((1:ℂ) * x_mb32_4) * hD4 + ((12:ℂ) * ((s :
      ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (4:ℕ) * ((fS4 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ)) * h_mb32_4
      + ((1:ℂ) * x_mb32_5) * hD5 + ((32:ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (4:ℕ) * ((fS9 s ν : ℝ) : ℂ) ^
      (2:ℕ)) * h_mb32_5 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i0 (e s ν : ℝ) : ℝ :=
  161280 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ) + 2396160 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 62398080 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 1517760000 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 10619470080 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 25348446720 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 5846405760 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 28237501440 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 19482716160 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) + 5613649920 * e ^ (5:ℕ) * s * ν ^ (24:ℕ)
  + 161280 * e ^ (4:ℕ) * s ^ (20:ℕ) * ν ^ (6:ℕ) - 910080 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ)
  - 184248000 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ)
  - 3041406720 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  - 17724447360 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  - 28570821120 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  + 46491474240 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 147646010880 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  + 58366448640 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  + 35413770240 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ)
  - 3081600 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (8:ℕ) - 113123520 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (10:ℕ)
  - 1402496640 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (12:ℕ)
  - 6361142400 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (14:ℕ)
  - 1029352320 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (16:ℕ)
  + 58089787200 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (18:ℕ)
  + 140680759680 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (20:ℕ)
  + 111366696960 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (22:ℕ)
  + 16495073280 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (24:ℕ) - 29740400640 * e ^ (3:ℕ) * s * ν ^ (26:ℕ)
  + 224640 * e ^ (2:ℕ) * s ^ (20:ℕ) * ν ^ (8:ℕ) + 5886720 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (10:ℕ)
  + 20450880 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (12:ℕ)
  - 409985280 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (14:ℕ)
  - 1742457600 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (16:ℕ)
  + 16114982400 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (18:ℕ)
  + 96859126080 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (20:ℕ)
  + 137371553280 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (22:ℕ)
  - 27991526400 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (24:ℕ)
  - 64437534720 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (26:ℕ) - 2776320 * e * s ^ (19:ℕ) * ν ^ (10:ℕ)
  - 95146560 * e * s ^ (17:ℕ) * ν ^ (12:ℕ) - 1006352640 * e * s ^ (15:ℕ) * ν ^ (14:ℕ)
  - 2329246080 * e * s ^ (13:ℕ) * ν ^ (16:ℕ) + 17170629120 * e * s ^ (11:ℕ) * ν ^ (18:ℕ)
  + 77206080960 * e * s ^ (9:ℕ) * ν ^ (20:ℕ) + 56674552320 * e * s ^ (7:ℕ) * ν ^ (22:ℕ)
  - 84063513600 * e * s ^ (5:ℕ) * ν ^ (24:ℕ) - 14276321280 * e * s ^ (3:ℕ) * ν ^ (26:ℕ)
  + 3344302080 * e * s * ν ^ (28:ℕ) + 63360 * s ^ (20:ℕ) * ν ^ (10:ℕ)
  + 5552640 * s ^ (18:ℕ) * ν ^ (12:ℕ) + 147467520 * s ^ (16:ℕ) * ν ^ (14:ℕ)
  + 1606233600 * s ^ (14:ℕ) * ν ^ (16:ℕ) + 6807553920 * s ^ (12:ℕ) * ν ^ (18:ℕ)
  + 1619205120 * s ^ (10:ℕ) * ν ^ (20:ℕ) - 47179468800 * s ^ (8:ℕ) * ν ^ (22:ℕ)
  - 69377034240 * s ^ (6:ℕ) * ν ^ (24:ℕ) + 20420812800 * s ^ (4:ℕ) * ν ^ (26:ℕ)
  + 3344302080 * s ^ (2:ℕ) * ν ^ (28:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i1 (e s ν : ℝ) : ℝ :=
  80640 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ) + 1198080 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 31199040 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 758880000 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 5309735040 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 12674223360 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 2923202880 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 14118750720 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 9741358080 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) + 2806824960 * e ^ (3:ℕ) * s * ν ^ (24:ℕ)
  - 2108160 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ) - 78045120 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ)
  - 985685760 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  - 4747213440 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  - 3730199040 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  + 25739104320 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 54067115520 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  + 19656483840 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  + 12720291840 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ) - 794880 * e * s ^ (17:ℕ) * ν ^ (10:ℕ)
  - 30507840 * e * s ^ (15:ℕ) * ν ^ (12:ℕ) - 406114560 * e * s ^ (13:ℕ) * ν ^ (14:ℕ)
  - 2100435840 * e * s ^ (11:ℕ) * ν ^ (16:ℕ) - 1620933120 * e * s ^ (9:ℕ) * ν ^ (18:ℕ)
  + 16011276480 * e * s ^ (7:ℕ) * ν ^ (20:ℕ) + 28007631360 * e * s ^ (5:ℕ) * ν ^ (22:ℕ)
  - 15670195200 * e * s ^ (3:ℕ) * ν ^ (24:ℕ) - 6270566400 * e * s * ν ^ (26:ℕ)
  - 2413440 * s ^ (18:ℕ) * ν ^ (10:ℕ) - 87635520 * s ^ (16:ℕ) * ν ^ (12:ℕ)
  - 1063065600 * s ^ (14:ℕ) * ν ^ (14:ℕ) - 4552214400 * s ^ (12:ℕ) * ν ^ (16:ℕ)
  + 830010240 * s ^ (10:ℕ) * ν ^ (18:ℕ) + 41196565440 * s ^ (8:ℕ) * ν ^ (20:ℕ)
  + 68949158400 * s ^ (6:ℕ) * ν ^ (22:ℕ) + 12748078080 * s ^ (4:ℕ) * ν ^ (24:ℕ)
  + 2090188800 * s ^ (2:ℕ) * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i2 (e s ν : ℝ) : ℝ :=
  -(17280 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ)) + 224640 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ)
  + 25401600 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  + 415514880 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 2452636800 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 3410605440 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 12282831360 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 26197171200 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 8216432640 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) - 716636160 * e ^ (2:ℕ) * s * ν ^ (24:ℕ)
  + 306720 * e * s ^ (18:ℕ) * ν ^ (8:ℕ) + 11780640 * e * s ^ (16:ℕ) * ν ^ (10:ℕ)
  + 158345280 * e * s ^ (14:ℕ) * ν ^ (12:ℕ) + 863853120 * e * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 1281290400 * e * s ^ (10:ℕ) * ν ^ (16:ℕ) - 2882187360 * e * s ^ (8:ℕ) * ν ^ (18:ℕ)
  - 5890648320 * e * s ^ (6:ℕ) * ν ^ (20:ℕ) + 3915993600 * e * s ^ (4:ℕ) * ν ^ (22:ℕ)
  + 6360145920 * e * s ^ (2:ℕ) * ν ^ (24:ℕ) - 73440 * s ^ (19:ℕ) * ν ^ (8:ℕ)
  - 1429920 * s ^ (17:ℕ) * ν ^ (10:ℕ) + 16329600 * s ^ (15:ℕ) * ν ^ (12:ℕ)
  + 541529280 * s ^ (13:ℕ) * ν ^ (14:ℕ) + 3989844000 * s ^ (11:ℕ) * ν ^ (16:ℕ)
  + 8297652960 * s ^ (9:ℕ) * ν ^ (18:ℕ) - 10140016320 * s ^ (7:ℕ) * ν ^ (20:ℕ)
  - 34501248000 * s ^ (5:ℕ) * ν ^ (22:ℕ) + 3223618560 * s ^ (3:ℕ) * ν ^ (24:ℕ)
  + 1254113280 * s * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i3 (e s ν : ℝ) : ℝ :=
  -(1768 * e ^ (9:ℕ) * s ^ (17:ℕ)) - 203160 * e ^ (9:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 6476256 * e ^ (9:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 81766256 * e ^ (9:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 428998440 * e ^ (9:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) - 796688568 * e ^ (9:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 34852240 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) + 975749184 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 567419904 * e ^ (9:ℕ) * s * ν ^ (16:ℕ) - 5304 * e ^ (8:ℕ) * s ^ (18:ℕ)
  - 654588 * e ^ (8:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) - 21787092 * e ^ (8:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 289994856 * e ^ (8:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 1685979360 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 4189186764 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 4110280788 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 1152753552 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 105836544 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 79626240 * e ^ (8:ℕ) * ν ^ (18:ℕ)
  - 5304 * e ^ (7:ℕ) * s ^ (19:ℕ) - 729678 * e ^ (7:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)
  - 25607682 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) - 359268576 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  - 2281041420 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 6934974894 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 11344073898 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 11897816772 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 8080251696 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 2538190080 * e ^ (7:ℕ) * s * ν ^ (18:ℕ)
  - 1768 * e ^ (6:ℕ) * s ^ (20:ℕ) - 301062 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)
  - 11597355 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) - 176040257 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 1235355258 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 4342241448 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 8233205887 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 8621874945 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 4574428452 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 774785088 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 139345920 * e ^ (6:ℕ) * ν ^ (20:ℕ)
  - 15642 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) - 1212825 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 29302875 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 288692262 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 1042321776 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 346185243 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 8458911765 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 13940550420 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 7564120128 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 954561024 * e ^ (5:ℕ) * s * ν ^ (20:ℕ)
  + 7170 * e ^ (4:ℕ) * s ^ (20:ℕ) * ν ^ (2:ℕ) + 28152 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ)
  - 7326225 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ) - 119274171 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 407849796 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 1500929010 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 9150563967 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 13323053025 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 6851870244 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 1161221184 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 278691840 * e ^ (4:ℕ) * ν ^ (22:ℕ)
  - 47277 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) - 2624701 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  - 37155810 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 130435974 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 519158767 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 4192524303 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 10637051904 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 14656506020 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 11033062416 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 3436100352 * e ^ (3:ℕ) * s * ν ^ (22:ℕ)
  + 12255 * e ^ (2:ℕ) * s ^ (20:ℕ) * ν ^ (4:ℕ) + 386619 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ)
  + 3681927 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ) + 20018559 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 296165865 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 2604644145 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 8825241309 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 12615684117 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 7850431764 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 1794519360 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) + 59719680 * e ^ (2:ℕ) * ν ^ (24:ℕ)
  - 20739 * e * s ^ (19:ℕ) * ν ^ (6:ℕ) - 1345986 * e * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 17608257 * e * s ^ (15:ℕ) * ν ^ (10:ℕ) - 31985232 * e * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 337785579 * e * s ^ (11:ℕ) * ν ^ (14:ℕ) + 827072406 * e * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 1011917991 * e * s ^ (7:ℕ) * ν ^ (18:ℕ) - 2370756132 * e * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 165631392 * e * s ^ (3:ℕ) * ν ^ (22:ℕ) + 719622144 * e * s * ν ^ (24:ℕ)
  + 77 * s ^ (20:ℕ) * ν ^ (6:ℕ) + 7629 * s ^ (18:ℕ) * ν ^ (8:ℕ)
  + 1082745 * s ^ (16:ℕ) * ν ^ (10:ℕ) + 15359485 * s ^ (14:ℕ) * ν ^ (12:ℕ)
  + 38393619 * s ^ (12:ℕ) * ν ^ (14:ℕ) - 279865233 * s ^ (10:ℕ) * ν ^ (16:ℕ)
  - 1256077621 * s ^ (8:ℕ) * ν ^ (18:ℕ) - 1149885945 * s ^ (6:ℕ) * ν ^ (20:ℕ)
  + 241669980 * s ^ (4:ℕ) * ν ^ (22:ℕ) + 439452864 * s ^ (2:ℕ) * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i4 (e s ν : ℝ) : ℝ :=
  -(20304 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)) - 902448 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 14807232 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 110945376 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 361694160 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 254654064 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 978232032 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 1924846848 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 1135793664 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 179159040 * e ^ (6:ℕ) * ν ^ (20:ℕ)
  - 40608 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) - 1936584 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 35101800 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 308390256 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 1383434352 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 3101957928 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 3317510664 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 1582014240 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 321912576 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 63700992 * e ^ (5:ℕ) * s * ν ^ (20:ℕ)
  - 20304 * e ^ (4:ℕ) * s ^ (20:ℕ) * ν ^ (2:ℕ) - 1078416 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ)
  - 22208688 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ) - 230664240 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 1331306352 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 4561071984 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 9980471376 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 14178832848 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 11957613120 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 5036608512 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 716636160 * e ^ (4:ℕ) * ν ^ (22:ℕ)
  - 37728 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) - 1388592 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  - 16964496 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ) - 71344800 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 80159616 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 1393556112 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 3921299568 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 5055130944 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 3199703040 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 808206336 * e ^ (3:ℕ) * s * ν ^ (22:ℕ)
  + 6552 * e ^ (2:ℕ) * s ^ (20:ℕ) * ν ^ (4:ℕ) + 381456 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ)
  + 11086920 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 173110464 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 1459735848 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 6642716112 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 16226382456 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 21185278560 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 14465119104 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 4698321408 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) + 537477120 * e ^ (2:ℕ) * ν ^ (24:ℕ)
  - 74016 * e * s ^ (19:ℕ) * ν ^ (6:ℕ) - 2660904 * e * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 35343432 * e * s ^ (15:ℕ) * ν ^ (10:ℕ) - 230140080 * e * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 891945648 * e * s ^ (11:ℕ) * ν ^ (14:ℕ) - 2601895176 * e * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 5539152744 * e * s ^ (7:ℕ) * ν ^ (18:ℕ) - 6695916192 * e * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 3876284160 * e * s ^ (3:ℕ) * ν ^ (22:ℕ) - 812187648 * e * s * ν ^ (24:ℕ)
  + 504 * s ^ (20:ℕ) * ν ^ (6:ℕ) - 66384 * s ^ (18:ℕ) * ν ^ (8:ℕ)
  - 1739592 * s ^ (16:ℕ) * ν ^ (10:ℕ) - 14812560 * s ^ (14:ℕ) * ν ^ (12:ℕ)
  - 62364888 * s ^ (12:ℕ) * ν ^ (14:ℕ) - 211492656 * s ^ (10:ℕ) * ν ^ (16:ℕ)
  - 428269464 * s ^ (8:ℕ) * ν ^ (18:ℕ) + 45696528 * s ^ (6:ℕ) * ν ^ (20:ℕ)
  + 764821440 * s ^ (4:ℕ) * ν ^ (22:ℕ) + 453123072 * s ^ (2:ℕ) * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i5 (e s ν : ℝ) : ℝ :=
  5760 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) + 230400 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 3335040 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ) + 21300480 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 54184320 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ) + 2972160 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 208252800 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 356463360 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 240952320 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) - 59719680 * e ^ (3:ℕ) * s * ν ^ (22:ℕ)
  + 5760 * e ^ (2:ℕ) * s ^ (20:ℕ) * ν ^ (4:ℕ) + 252000 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ)
  + 4242240 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ) + 35621280 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 162702720 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 423200160 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 643348800 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 565791840 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 266820480 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ) + 52254720 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ)
  + 7200 * e * s ^ (19:ℕ) * ν ^ (6:ℕ) + 331200 * e * s ^ (17:ℕ) * ν ^ (8:ℕ)
  + 5983200 * e * s ^ (15:ℕ) * ν ^ (10:ℕ) + 55267200 * e * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 284767200 * e * s ^ (11:ℕ) * ν ^ (14:ℕ) + 844171200 * e * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 1442887200 * e * s ^ (7:ℕ) * ν ^ (18:ℕ) + 1398931200 * e * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 714355200 * e * s ^ (3:ℕ) * ν ^ (22:ℕ) + 149299200 * e * s * ν ^ (24:ℕ)
  - 1440 * s ^ (20:ℕ) * ν ^ (6:ℕ) - 96480 * s ^ (18:ℕ) * ν ^ (8:ℕ)
  - 2466720 * s ^ (16:ℕ) * ν ^ (10:ℕ) - 31102560 * s ^ (14:ℕ) * ν ^ (12:ℕ)
  - 208879200 * s ^ (12:ℕ) * ν ^ (14:ℕ) - 757153440 * s ^ (10:ℕ) * ν ^ (16:ℕ)
  - 1480819680 * s ^ (8:ℕ) * ν ^ (18:ℕ) - 1570943520 * s ^ (6:ℕ) * ν ^ (20:ℕ)
  - 853752960 * s ^ (4:ℕ) * ν ^ (22:ℕ) - 186624000 * s ^ (2:ℕ) * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i6 (e s ν : ℝ) : ℝ :=
  -(2652 * e ^ (7:ℕ) * s ^ (17:ℕ)) - 304740 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 9714384 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 122649384 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 643497660 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 1195032852 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 52278360 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 1463623776 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 851129856 * e ^ (7:ℕ) * s * ν ^ (16:ℕ)
  - 5304 * e ^ (6:ℕ) * s ^ (18:ℕ) - 713208 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  - 24447312 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) - 331307376 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 1963728600 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 5058168984 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 5435967648 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 2156979072 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 242459136 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 119439360 * e ^ (6:ℕ) * ν ^ (18:ℕ)
  - 2652 * e ^ (5:ℕ) * s ^ (19:ℕ) - 481437 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)
  - 18438831 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) - 273845244 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  - 1851662466 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 6198486597 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 11515462827 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 13169861586 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 8846796024 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 2589687936 * e ^ (5:ℕ) * s * ν ^ (18:ℕ)
  - 50166 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) - 2934435 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 57302577 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 504478242 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 2209667640 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 4774647591 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 4552668945 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 1192424772 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 574129728 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 228925440 * e ^ (4:ℕ) * ν ^ (20:ℕ)
  + 22803 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) + 696171 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  + 4585014 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 12042438 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 52148895 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 2262082743 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 9218905656 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 12679421844 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 6390727632 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 736231680 * e ^ (3:ℕ) * s * ν ^ (20:ℕ)
  - 64035 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) - 3015081 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 37598688 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) - 91986426 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 672220845 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 3259983915 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 4240786374 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 1516045032 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 323709696 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 129392640 * e ^ (2:ℕ) * ν ^ (22:ℕ)
  + 10119 * e * s ^ (19:ℕ) * ν ^ (4:ℕ) + 240324 * e * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 294417 * e * s ^ (15:ℕ) * ν ^ (8:ℕ) - 30097002 * e * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 249288783 * e * s ^ (11:ℕ) * ν ^ (12:ℕ) - 667151496 * e * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 691892241 * e * s ^ (7:ℕ) * ν ^ (16:ℕ) - 508366578 * e * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 544029912 * e * s ^ (3:ℕ) * ν ^ (20:ℕ) - 279531648 * e * s * ν ^ (22:ℕ)
  - 1965 * s ^ (18:ℕ) * ν ^ (6:ℕ) - 584838 * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 9691119 * s ^ (14:ℕ) * ν ^ (10:ℕ) - 23027928 * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 229059045 * s ^ (10:ℕ) * ν ^ (14:ℕ) + 1009444050 * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 1104794007 * s ^ (6:ℕ) * ν ^ (18:ℕ) + 158563116 * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 179765568 * s ^ (2:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i7 (e s ν : ℝ) : ℝ :=
  -(6768 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)) - 300816 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 4935744 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 36981792 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 120564720 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 84884688 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ) + 326077344 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 641615616 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 378597888 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 59719680 * e ^ (4:ℕ) * ν ^ (20:ℕ)
  - 6768 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) - 349560 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 6912072 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 67056624 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 340246656 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 905058648 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 1264653000 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 945600192 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 372933504 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 66686976 * e ^ (3:ℕ) * s * ν ^ (20:ℕ)
  - 23400 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) - 1021680 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 17263800 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 148847040 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 717324120 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 1970345520 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 3036564360 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 2562930720 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 1091128320 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 179159040 * e ^ (2:ℕ) * ν ^ (22:ℕ)
  + 5400 * e * s ^ (19:ℕ) * ν ^ (4:ℕ) + 218808 * e * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 3873456 * e * s ^ (15:ℕ) * ν ^ (8:ℕ) + 39434544 * e * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 248906232 * e * s ^ (11:ℕ) * ν ^ (12:ℕ) + 954895320 * e * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 2066770368 * e * s ^ (7:ℕ) * ν ^ (16:ℕ) + 2394127296 * e * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 1374188544 * e * s ^ (3:ℕ) * ν ^ (20:ℕ) + 305068032 * e * s * ν ^ (22:ℕ)
  + 2088 * s ^ (18:ℕ) * ν ^ (6:ℕ) + 97056 * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 2683944 * s ^ (14:ℕ) * ν ^ (10:ℕ) + 33073632 * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 180770040 * s ^ (10:ℕ) * ν ^ (14:ℕ) + 436107168 * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 416625336 * s ^ (6:ℕ) * ν ^ (18:ℕ) + 98082144 * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 32721408 * s ^ (2:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i8 (e s ν : ℝ) : ℝ :=
  1768 * e ^ (6:ℕ) * s ^ (17:ℕ) + 203160 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 6476256 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 81766256 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 428998440 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) + 796688568 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 34852240 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) - 975749184 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 567419904 * e ^ (6:ℕ) * s * ν ^ (16:ℕ) + 3536 * e ^ (5:ℕ) * s ^ (18:ℕ)
  + 412980 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 13657572 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 184639672 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 1124672280 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 3143327076 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 4133818100 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 2621621232 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 807242112 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 129392640 * e ^ (5:ℕ) * ν ^ (18:ℕ)
  + 1768 * e ^ (4:ℕ) * s ^ (19:ℕ) + 225768 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)
  + 7996104 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) + 118336136 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 843046104 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 3157919928 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 6664489048 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 7883762904 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 4846342176 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 1201630464 * e ^ (4:ℕ) * s * ν ^ (18:ℕ)
  + 11412 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 746868 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 17615448 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 187963272 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 917060100 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 1629985572 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 380074032 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 3249115872 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 2413024128 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 427991040 * e ^ (3:ℕ) * ν ^ (20:ℕ)
  - 4536 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) - 119782 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  + 514914 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) + 26390412 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 117761932 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 234718446 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 1633199382 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 1511494936 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 502745472 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 707761152 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  + 2446 * e * s ^ (18:ℕ) * ν ^ (4:ℕ) + 162498 * e * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 2590776 * e * s ^ (14:ℕ) * ν ^ (8:ℕ) + 11748980 * e * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 45247710 * e * s ^ (10:ℕ) * ν ^ (12:ℕ) + 239625306 * e * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 766166908 * e * s ^ (6:ℕ) * ν ^ (16:ℕ) + 1587140496 * e * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 1661679360 * e * s ^ (2:ℕ) * ν ^ (20:ℕ) + 637009920 * e * ν ^ (22:ℕ)
  + 1982 * s ^ (19:ℕ) * ν ^ (4:ℕ) + 77064 * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 1817766 * s ^ (15:ℕ) * ν ^ (8:ℕ) + 23236288 * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 106053450 * s ^ (11:ℕ) * ν ^ (12:ℕ) + 65952792 * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 463320526 * s ^ (7:ℕ) * ν ^ (16:ℕ) - 510907104 * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 228983328 * s ^ (3:ℕ) * ν ^ (20:ℕ) + 295176960 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i9 (e s ν : ℝ) : ℝ :=
  -(10152 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)) - 451224 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 7403616 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 55472688 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 180847080 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 127327032 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 489116016 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 962423424 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 567896832 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 89579520 * e ^ (4:ℕ) * ν ^ (20:ℕ)
  - 10152 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) - 515520 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 9955368 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 93776256 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 458427384 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 1161021312 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 1522017720 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 1072081728 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 427061376 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 90077184 * e ^ (3:ℕ) * s * ν ^ (20:ℕ)
  - 52464 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) - 2099088 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 32308992 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 246533856 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 1015703280 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 2385460944 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 3274591008 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 2492102592 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 893120256 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 89579520 * e ^ (2:ℕ) * ν ^ (22:ℕ)
  + 1320 * e * s ^ (19:ℕ) * ν ^ (4:ℕ) + 55776 * e * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 1131912 * e * s ^ (15:ℕ) * ν ^ (8:ℕ) + 15091968 * e * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 125172024 * e * s ^ (11:ℕ) * ν ^ (12:ℕ) + 570921120 * e * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 1323741336 * e * s ^ (7:ℕ) * ν ^ (16:ℕ) + 1493761152 * e * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 757185408 * e * s ^ (3:ℕ) * ν ^ (20:ℕ) + 127401984 * e * s * ν ^ (22:ℕ)
  - 7944 * s ^ (18:ℕ) * ν ^ (6:ℕ) - 100728 * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 2010528 * s ^ (14:ℕ) * ν ^ (10:ℕ) + 47630544 * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 337139640 * s ^ (10:ℕ) * ν ^ (14:ℕ) + 940427496 * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 993867312 * s ^ (6:ℕ) * ν ^ (18:ℕ) + 289562688 * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 55489536 * s ^ (2:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i10 (e s ν : ℝ) : ℝ :=
  -(1440 * e * s ^ (19:ℕ) * ν ^ (4:ℕ)) - 57600 * e * s ^ (17:ℕ) * ν ^ (6:ℕ)
  - 833760 * e * s ^ (15:ℕ) * ν ^ (8:ℕ) - 5325120 * e * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 13546080 * e * s ^ (11:ℕ) * ν ^ (12:ℕ) - 743040 * e * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 52063200 * e * s ^ (7:ℕ) * ν ^ (16:ℕ) + 89115840 * e * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 60238080 * e * s ^ (3:ℕ) * ν ^ (20:ℕ) + 14929920 * e * s * ν ^ (22:ℕ)
  - 4320 * s ^ (18:ℕ) * ν ^ (6:ℕ) - 181440 * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 2864160 * s ^ (14:ℕ) * ν ^ (10:ℕ) - 21703680 * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 84045600 * s ^ (10:ℕ) * ν ^ (14:ℕ) - 170320320 * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 184451040 * s ^ (6:ℕ) * ν ^ (18:ℕ) - 101554560 * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 22394880 * s ^ (2:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i11 (e s ν : ℝ) : ℝ :=
  9972 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 419904 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 6448356 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 44472528 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 126183420 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 13096512 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ) - 600150996 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 1010969424 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 575050752 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 89579520 * e ^ (3:ℕ) * ν ^ (20:ℕ)
  + 9972 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) + 451776 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  + 7883460 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) + 68833584 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 327380028 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 875740032 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 1305435276 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 1006657680 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 324411264 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 13436928 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  + 27036 * e * s ^ (18:ℕ) * ν ^ (4:ℕ) + 1143072 * e * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 18511308 * e * s ^ (14:ℕ) * ν ^ (8:ℕ) + 149041584 * e * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 654926580 * e * s ^ (10:ℕ) * ν ^ (12:ℕ) + 1672530336 * e * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 2562903972 * e * s ^ (6:ℕ) * ν ^ (16:ℕ) + 2175577488 * e * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 851503104 * e * s ^ (2:ℕ) * ν ^ (20:ℕ) + 89579520 * e * ν ^ (22:ℕ)
  - 1884 * s ^ (19:ℕ) * ν ^ (4:ℕ) - 90432 * s ^ (17:ℕ) * ν ^ (6:ℕ)
  - 1924380 * s ^ (15:ℕ) * ν ^ (8:ℕ) - 22822368 * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 158932116 * s ^ (11:ℕ) * ν ^ (12:ℕ) - 638597664 * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 1363216692 * s ^ (7:ℕ) * ν ^ (16:ℕ) - 1294165440 * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 382580928 * s ^ (3:ℕ) * ν ^ (20:ℕ) + 49019904 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i12 (e s ν : ℝ) : ℝ :=
  120 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 20880 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 636840 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 7333440 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 36442440 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ) + 76153680 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 74023320 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ) + 32364000 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 4769280 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 120 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ)
  + 21960 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) + 753480 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 10609080 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) + 74073960 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 275222520 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 567915960 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 649228680 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 383784480 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 91445760 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  + 3720 * e * s ^ (18:ℕ) * ν ^ (4:ℕ) + 167040 * e * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 2961000 * e * s ^ (14:ℕ) * ν ^ (8:ℕ) + 26892960 * e * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 132390360 * e * s ^ (10:ℕ) * ν ^ (12:ℕ) + 343244160 * e * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 463308600 * e * s ^ (6:ℕ) * ν ^ (16:ℕ) + 308607840 * e * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 80248320 * e * s ^ (2:ℕ) * ν ^ (20:ℕ) - 1500 * s ^ (19:ℕ) * ν ^ (4:ℕ)
  - 54720 * s ^ (17:ℕ) * ν ^ (6:ℕ) - 750420 * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 5571480 * s ^ (13:ℕ) * ν ^ (10:ℕ) - 28675620 * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 107208720 * s ^ (9:ℕ) * ν ^ (14:ℕ) - 246770700 * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 314524440 * s ^ (5:ℕ) * ν ^ (18:ℕ) - 202793760 * s ^ (3:ℕ) * ν ^ (20:ℕ)
  - 51632640 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i13 (e s ν : ℝ) : ℝ :=
  -(1326 * e ^ (5:ℕ) * s ^ (17:ℕ)) - 152370 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 4857192 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 61324692 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 321748830 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) - 597516426 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 26139180 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) + 731811888 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 425564928 * e ^ (5:ℕ) * s * ν ^ (16:ℕ) - 1326 * e ^ (4:ℕ) * s ^ (18:ℕ)
  - 222267 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) - 8106993 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 113811234 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 699244080 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 1916278911 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 2353257057 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 1292413908 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 321836544 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 59719680 * e ^ (4:ℕ) * ν ^ (18:ℕ)
  - 53173 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) - 2724141 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 48154734 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 388228922 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 1604873505 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 3601425033 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 4395904396 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 2736167904 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 679560192 * e ^ (3:ℕ) * s * ν ^ (18:ℕ)
  + 14735 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 443943 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 2909034 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 19455842 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 248167725 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 682509285 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 406470172 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 433286544 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 463105728 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 79626240 * e ^ (2:ℕ) * ν ^ (20:ℕ)
  - 5983 * e * s ^ (17:ℕ) * ν ^ (4:ℕ) - 453459 * e * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 4487958 * e * s ^ (13:ℕ) * ν ^ (8:ℕ) + 31737130 * e * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 493370565 * e * s ^ (9:ℕ) * ν ^ (12:ℕ) + 1708610697 * e * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 2156291456 * e * s ^ (5:ℕ) * ν ^ (16:ℕ) + 977746032 * e * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 72472320 * e * s * ν ^ (20:ℕ) + 2141 * s ^ (18:ℕ) * ν ^ (4:ℕ) + 68298 * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 835011 * s ^ (14:ℕ) * ν ^ (8:ℕ) + 5061520 * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 16634355 * s ^ (10:ℕ) * ν ^ (12:ℕ) + 50569506 * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 112102733 * s ^ (6:ℕ) * ν ^ (16:ℕ) + 118275876 * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 44400960 * s ^ (2:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i14 (e s ν : ℝ) : ℝ :=
  -(3384 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)) - 150408 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 2467872 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 18490896 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 60282360 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ) - 42442344 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 163038672 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 320807808 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 189298944 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 29859840 * e ^ (2:ℕ) * ν ^ (20:ℕ)
  - 23856 * e * s ^ (17:ℕ) * ν ^ (4:ℕ) - 924192 * e * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 13388688 * e * s ^ (13:ℕ) * ν ^ (8:ℕ) - 92360064 * e * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 322543440 * e * s ^ (9:ℕ) * ν ^ (12:ℕ) - 586747296 * e * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 566491632 * e * s ^ (5:ℕ) * ν ^ (16:ℕ) - 275168448 * e * s ^ (3:ℕ) * ν ^ (18:ℕ)
  - 52752384 * e * s * ν ^ (20:ℕ) + 1344 * s ^ (18:ℕ) * ν ^ (4:ℕ) + 10728 * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 681048 * s ^ (14:ℕ) * ν ^ (8:ℕ) - 12907344 * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 84340080 * s ^ (10:ℕ) * ν ^ (12:ℕ) - 227184696 * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 244417272 * s ^ (6:ℕ) * ν ^ (16:ℕ) - 84254688 * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 5101056 * s ^ (2:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i15 (e s ν : ℝ) : ℝ :=
  1768 * e ^ (4:ℕ) * s ^ (17:ℕ) + 203160 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 6476256 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 81766256 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 428998440 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) + 796688568 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 34852240 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) - 975749184 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 567419904 * e ^ (4:ℕ) * s * ν ^ (16:ℕ) + 1768 * e ^ (3:ℕ) * s ^ (18:ℕ)
  + 232422 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 8083422 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 113821988 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 731519460 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 2238689358 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 3399761782 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 2581867272 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 889800768 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 94556160 * e ^ (3:ℕ) * ν ^ (18:ℕ)
  + 26946 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 1437210 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 28254132 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 267883092 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 1330827210 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 3429972306 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 4388260320 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 2630176992 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 582100992 * e ^ (2:ℕ) * s * ν ^ (18:ℕ)
  - 9228 * e * s ^ (18:ℕ) * ν ^ (2:ℕ) - 309606 * e * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 2206674 * e * s ^ (14:ℕ) * ν ^ (6:ℕ) + 12374508 * e * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 140623440 * e * s ^ (10:ℕ) * ν ^ (10:ℕ) + 125154162 * e * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 909481746 * e * s ^ (6:ℕ) * ν ^ (14:ℕ) - 1859227224 * e * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 1105209792 * e * s ^ (2:ℕ) * ν ^ (18:ℕ) - 154275840 * e * ν ^ (20:ℕ)
  - 8034 * s ^ (17:ℕ) * ν ^ (4:ℕ) - 383706 * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 7248276 * s ^ (13:ℕ) * ν ^ (8:ℕ) - 66735444 * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 292914090 * s ^ (9:ℕ) * ν ^ (12:ℕ) - 631984914 * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 677976576 * s ^ (5:ℕ) * ν ^ (16:ℕ) - 338845536 * s ^ (3:ℕ) * ν ^ (18:ℕ)
  - 59802624 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i16 (e s ν : ℝ) : ℝ :=
  3324 * e * s ^ (18:ℕ) * ν ^ (2:ℕ) + 139968 * e * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 2149452 * e * s ^ (14:ℕ) * ν ^ (6:ℕ) + 14824176 * e * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 42061140 * e * s ^ (10:ℕ) * ν ^ (10:ℕ) + 4365504 * e * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 200050332 * e * s ^ (6:ℕ) * ν ^ (14:ℕ) - 336989808 * e * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 191683584 * e * s ^ (2:ℕ) * ν ^ (18:ℕ) - 29859840 * e * ν ^ (20:ℕ)
  + 9408 * s ^ (17:ℕ) * ν ^ (4:ℕ) + 417096 * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 6956424 * s ^ (13:ℕ) * ν ^ (8:ℕ) + 56190192 * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 234167760 * s ^ (9:ℕ) * ν ^ (12:ℕ) + 500655528 * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 513244776 * s ^ (5:ℕ) * ν ^ (16:ℕ) + 219137184 * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 22021632 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i17 (e s ν : ℝ) : ℝ :=
  -(442 * e ^ (3:ℕ) * s ^ (17:ℕ)) - 50790 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 1619064 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 20441564 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 107249610 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) - 199172142 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 8713060 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) + 243937296 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 141854976 * e ^ (3:ℕ) * s * ν ^ (16:ℕ) - 442 * e ^ (2:ℕ) * s ^ (18:ℕ)
  - 42843 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) - 1382013 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 19821122 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 140841300 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 524366847 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 1039338853 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 1022622228 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 430080192 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 44789760 * e ^ (2:ℕ) * ν ^ (18:ℕ)
  - 553 * e * s ^ (17:ℕ) * ν ^ (2:ℕ) - 65217 * e * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 2102022 * e * s ^ (13:ℕ) * ν ^ (6:ℕ) - 27991778 * e * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 173656965 * e * s ^ (9:ℕ) * ν ^ (10:ℕ) - 462197133 * e * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 446128732 * e * s ^ (5:ℕ) * ν ^ (14:ℕ) - 72495072 * e * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 59139072 * e * s * ν ^ (18:ℕ) + 221 * s ^ (18:ℕ) * ν ^ (2:ℕ) + 6048 * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 26919 * s ^ (14:ℕ) * ν ^ (6:ℕ) - 1131260 * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 557025 * s ^ (10:ℕ) * ν ^ (10:ℕ) + 34837056 * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 128998763 * s ^ (6:ℕ) * ν ^ (14:ℕ) + 261221916 * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 271028160 * s ^ (2:ℕ) * ν ^ (18:ℕ) + 104509440 * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i18 (e s ν : ℝ) : ℝ :=
  60 * e * s ^ (18:ℕ) * ν ^ (2:ℕ) + 10440 * e * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 318420 * e * s ^ (14:ℕ) * ν ^ (6:ℕ) + 3666720 * e * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 18221220 * e * s ^ (10:ℕ) * ν ^ (10:ℕ) + 38076840 * e * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 37011660 * e * s ^ (6:ℕ) * ν ^ (14:ℕ) + 16182000 * e * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 2384640 * e * s ^ (2:ℕ) * ν ^ (18:ℕ) - 600 * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 1440 * s ^ (15:ℕ) * ν ^ (6:ℕ) + 455400 * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 7720800 * s ^ (11:ℕ) * ν ^ (10:ℕ) + 47679480 * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 126781920 * s ^ (7:ℕ) * ν ^ (14:ℕ) + 164632440 * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 103770720 * s ^ (3:ℕ) * ν ^ (18:ℕ) + 25505280 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i19 (e s ν : ℝ) : ℝ :=
  -(221 * e ^ (3:ℕ) * s ^ (17:ℕ)) - 25395 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 809532 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 10220782 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 53624805 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) - 99586071 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 4356530 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) + 121968648 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 70927488 * e ^ (3:ℕ) * s * ν ^ (16:ℕ) - 14655 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  - 665055 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) - 10328130 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 69437310 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ) - 217245555 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 331421715 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 251056380 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 87073920 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  - 9953280 * e ^ (2:ℕ) * ν ^ (18:ℕ) + 2563 * e * s ^ (17:ℕ) * ν ^ (2:ℕ)
  + 46677 * e * s ^ (15:ℕ) * ν ^ (4:ℕ) - 524628 * e * s ^ (13:ℕ) * ν ^ (6:ℕ)
  - 16329022 * e * s ^ (11:ℕ) * ν ^ (8:ℕ) - 119686965 * e * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 339856047 * e * s ^ (7:ℕ) * ν ^ (12:ℕ) - 392713898 * e * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 166416408 * e * s ^ (3:ℕ) * ν ^ (16:ℕ) - 9631872 * e * s * ν ^ (18:ℕ)
  + 2313 * s ^ (16:ℕ) * ν ^ (4:ℕ) - 39591 * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 1768482 * s ^ (12:ℕ) * ν ^ (8:ℕ) - 14812110 * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 46920555 * s ^ (8:ℕ) * ν ^ (12:ℕ) - 61673787 * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 33245676 * s ^ (4:ℕ) * ν ^ (16:ℕ) - 5406912 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i20 (e s ν : ℝ) : ℝ :=
  442 * e ^ (2:ℕ) * s ^ (17:ℕ) + 50790 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 1619064 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 20441564 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 107249610 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) + 199172142 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 8713060 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) - 243937296 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 141854976 * e ^ (2:ℕ) * s * ν ^ (16:ℕ) + 12966 * e * s ^ (16:ℕ) * ν ^ (2:ℕ)
  + 627318 * e * s ^ (14:ℕ) * ν ^ (4:ℕ) + 10751076 * e * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 84591660 * e * s ^ (10:ℕ) * ν ^ (8:ℕ) + 333512910 * e * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 666426366 * e * s ^ (6:ℕ) * ν ^ (12:ℕ) + 635528328 * e * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 243089856 * e * s ^ (2:ℕ) * ν ^ (16:ℕ) + 14929920 * e * ν ^ (18:ℕ)
  - 2352 * s ^ (17:ℕ) * ν ^ (2:ℕ) - 67896 * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 22968 * s ^ (13:ℕ) * ν ^ (6:ℕ) + 13591920 * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 118180800 * s ^ (9:ℕ) * ν ^ (10:ℕ) + 355785768 * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 417837624 * s ^ (5:ℕ) * ν ^ (14:ℕ) + 173675808 * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 6946560 * s * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0i21 (e s ν : ℝ) : ℝ :=
  -(221 * e * s ^ (17:ℕ)) - 25395 * e * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 809532 * e * s ^ (13:ℕ) * ν ^ (4:ℕ) - 10220782 * e * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 53624805 * e * s ^ (9:ℕ) * ν ^ (8:ℕ) - 99586071 * e * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 4356530 * e * s ^ (5:ℕ) * ν ^ (12:ℕ) + 121968648 * e * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 70927488 * e * s * ν ^ (16:ℕ) + 1689 * s ^ (16:ℕ) * ν ^ (2:ℕ) + 37737 * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 422946 * s ^ (12:ℕ) * ν ^ (6:ℕ) - 15154350 * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 116267355 * s ^ (8:ℕ) * ν ^ (10:ℕ) - 335004651 * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 384471948 * s ^ (4:ℕ) * ν ^ (14:ℕ) - 156015936 * s ^ (2:ℕ) * ν ^ (16:ℕ) - 4976640 * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r0 (e s ν : ℝ) : ℝ :=
  -(1310400 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (7:ℕ)) - 46474560 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (9:ℕ)
  - 533347200 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (11:ℕ)
  - 1859495040 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (13:ℕ)
  + 3884604480 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (15:ℕ)
  + 26164278720 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (17:ℕ)
  + 10252961280 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (19:ℕ)
  - 58251985920 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (21:ℕ)
  - 4598415360 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (23:ℕ) - 1847520 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (7:ℕ)
  - 60504480 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (9:ℕ)
  - 561228480 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (11:ℕ)
  - 74733120 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (13:ℕ)
  + 19781304480 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (15:ℕ)
  + 66504192480 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (17:ℕ)
  + 19741489920 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (19:ℕ)
  - 122068247040 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (21:ℕ)
  - 13918003200 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (23:ℕ) + 16243752960 * e ^ (4:ℕ) * s * ν ^ (25:ℕ)
  - 537120 * e ^ (3:ℕ) * s ^ (20:ℕ) * ν ^ (7:ℕ) - 15265440 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (9:ℕ)
  - 80110080 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (11:ℕ)
  + 956928960 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (13:ℕ)
  + 9688877280 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (15:ℕ)
  + 17952058080 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (17:ℕ)
  - 22663753920 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (19:ℕ)
  - 54901094400 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (21:ℕ)
  + 52593546240 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (23:ℕ)
  + 54046310400 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (25:ℕ)
  - 1772640 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (9:ℕ) - 65481120 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (11:ℕ)
  - 819633600 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (13:ℕ)
  - 3767699520 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (15:ℕ)
  - 486217440 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (17:ℕ)
  + 37668780000 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (19:ℕ)
  + 92701820160 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (21:ℕ)
  + 72753937920 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (23:ℕ)
  + 14239825920 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (25:ℕ) - 22454599680 * e ^ (2:ℕ) * s * ν ^ (27:ℕ)
  - 537120 * e * s ^ (20:ℕ) * ν ^ (9:ℕ) - 12710880 * e * s ^ (18:ℕ) * ν ^ (11:ℕ)
  + 23595840 * e * s ^ (16:ℕ) * ν ^ (13:ℕ) + 2515464000 * e * s ^ (14:ℕ) * ν ^ (15:ℕ)
  + 20722808160 * e * s ^ (12:ℕ) * ν ^ (17:ℕ) + 57134052000 * e * s ^ (10:ℕ) * ν ^ (19:ℕ)
  + 48719088000 * e * s ^ (8:ℕ) * ν ^ (21:ℕ) - 6051479040 * e * s ^ (6:ℕ) * ν ^ (23:ℕ)
  + 4066744320 * e * s ^ (4:ℕ) * ν ^ (25:ℕ) - 44550881280 * e * s ^ (2:ℕ) * ν ^ (27:ℕ)
  + 541440 * s ^ (19:ℕ) * ν ^ (11:ℕ) + 15396480 * s ^ (17:ℕ) * ν ^ (13:ℕ)
  + 75340800 * s ^ (15:ℕ) * ν ^ (15:ℕ) - 1178830080 * s ^ (13:ℕ) * ν ^ (17:ℕ)
  - 12687010560 * s ^ (11:ℕ) * ν ^ (19:ℕ) - 35067565440 * s ^ (9:ℕ) * ν ^ (21:ℕ)
  - 16892282880 * s ^ (7:ℕ) * ν ^ (23:ℕ) + 27629475840 * s ^ (5:ℕ) * ν ^ (25:ℕ)
  - 22096281600 * s ^ (3:ℕ) * ν ^ (27:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r1 (e s ν : ℝ) : ℝ :=
  -(655200 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (7:ℕ)) - 23237280 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (9:ℕ)
  - 266673600 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (11:ℕ)
  - 929747520 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (13:ℕ)
  + 1942302240 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (15:ℕ)
  + 13082139360 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (17:ℕ)
  + 5126480640 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (19:ℕ)
  - 29125992960 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (21:ℕ)
  - 2299207680 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (23:ℕ) - 332640 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (7:ℕ)
  - 8497440 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (9:ℕ) - 9201600 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (11:ℕ)
  + 1231416000 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (13:ℕ)
  + 10752959520 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (15:ℕ)
  + 27942058080 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (17:ℕ)
  + 9487722240 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (19:ℕ)
  - 36952312320 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (21:ℕ)
  - 786309120 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (23:ℕ) + 5733089280 * e ^ (2:ℕ) * s * ν ^ (25:ℕ)
  - 349920 * e * s ^ (18:ℕ) * ν ^ (9:ℕ) - 13646880 * e * s ^ (16:ℕ) * ν ^ (11:ℕ)
  - 189293760 * e * s ^ (14:ℕ) * ν ^ (13:ℕ) - 1124746560 * e * s ^ (12:ℕ) * ν ^ (15:ℕ)
  - 2617907040 * e * s ^ (10:ℕ) * ν ^ (17:ℕ) - 2375321760 * e * s ^ (8:ℕ) * ν ^ (19:ℕ)
  - 9755562240 * e * s ^ (6:ℕ) * ν ^ (21:ℕ) - 22217587200 * e * s ^ (4:ℕ) * ν ^ (23:ℕ)
  + 8330895360 * e * s ^ (2:ℕ) * ν ^ (25:ℕ) - 413280 * s ^ (19:ℕ) * ν ^ (9:ℕ)
  - 10490400 * s ^ (17:ℕ) * ν ^ (11:ℕ) - 8510400 * s ^ (15:ℕ) * ν ^ (13:ℕ)
  + 1584181440 * s ^ (13:ℕ) * ν ^ (15:ℕ) + 13962258720 * s ^ (11:ℕ) * ν ^ (17:ℕ)
  + 38995348320 * s ^ (9:ℕ) * ν ^ (19:ℕ) + 28422201600 * s ^ (7:ℕ) * ν ^ (21:ℕ)
  - 23063431680 * s ^ (5:ℕ) * ν ^ (23:ℕ) - 6715146240 * s ^ (3:ℕ) * ν ^ (25:ℕ)
  - 3344302080 * s * ν ^ (27:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r2 (e s ν : ℝ) : ℝ :=
  216000 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (7:ℕ) + 6920640 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (9:ℕ)
  + 55728000 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (11:ℕ)
  - 215844480 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (13:ℕ)
  - 4537684800 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (15:ℕ)
  - 16988408640 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (17:ℕ)
  - 12328657920 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (19:ℕ)
  + 18840314880 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (21:ℕ)
  - 3045703680 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (23:ℕ) + 56160 * e * s ^ (19:ℕ) * ν ^ (7:ℕ)
  + 1654560 * e * s ^ (17:ℕ) * ν ^ (9:ℕ) + 9072000 * e * s ^ (15:ℕ) * ν ^ (11:ℕ)
  - 126014400 * e * s ^ (13:ℕ) * ν ^ (13:ℕ) - 1537207200 * e * s ^ (11:ℕ) * ν ^ (15:ℕ)
  - 4887047520 * e * s ^ (9:ℕ) * ν ^ (17:ℕ) - 2142815040 * e * s ^ (7:ℕ) * ν ^ (19:ℕ)
  + 8304076800 * e * s ^ (5:ℕ) * ν ^ (21:ℕ) + 4992814080 * e * s ^ (3:ℕ) * ν ^ (23:ℕ)
  - 1970749440 * e * s * ν ^ (25:ℕ) + 522720 * s ^ (18:ℕ) * ν ^ (9:ℕ)
  + 18701280 * s ^ (16:ℕ) * ν ^ (11:ℕ) + 214073280 * s ^ (14:ℕ) * ν ^ (13:ℕ)
  + 648008640 * s ^ (12:ℕ) * ν ^ (15:ℕ) - 3256394400 * s ^ (10:ℕ) * ν ^ (17:ℕ)
  - 19870596000 * s ^ (8:ℕ) * ν ^ (19:ℕ) - 18219306240 * s ^ (6:ℕ) * ν ^ (21:ℕ)
  + 22756308480 * s ^ (4:ℕ) * ν ^ (23:ℕ) + 3314442240 * s ^ (2:ℕ) * ν ^ (25:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r3 (e s ν : ℝ) : ℝ :=
  -(13512 * e ^ (9:ℕ) * s ^ (16:ℕ) * ν) - 301896 * e ^ (9:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 3383568 * e ^ (9:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) + 121234800 * e ^ (9:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 930138840 * e ^ (9:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  + 2680037208 * e ^ (9:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 3075775584 * e ^ (9:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 1248127488 * e ^ (9:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 39813120 * e ^ (9:ℕ) * ν ^ (17:ℕ)
  - 52596 * e ^ (8:ℕ) * s ^ (17:ℕ) * ν - 1482012 * e ^ (8:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  + 528192 * e ^ (8:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) + 295422696 * e ^ (8:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 2619642060 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 8268221844 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 10846398888 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 5902709472 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 998355456 * e ^ (8:ℕ) * s * ν ^ (17:ℕ)
  - 76716 * e ^ (7:ℕ) * s ^ (18:ℕ) * ν - 2669622 * e ^ (7:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ)
  - 21062898 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ) + 98919036 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ)
  + 1572598320 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 4806463554 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  + 4195842318 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 469604328 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 1443585024 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) - 129392640 * e ^ (7:ℕ) * ν ^ (19:ℕ)
  - 49692 * e ^ (6:ℕ) * s ^ (19:ℕ) * ν - 2161497 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ)
  - 32430879 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ) - 228999768 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ)
  - 1075361874 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 4431514617 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  - 12265550427 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 17438293254 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 11593011528 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) - 2865435264 * e ^ (6:ℕ) * s * ν ^ (19:ℕ)
  - 12060 * e ^ (5:ℕ) * s ^ (20:ℕ) * ν - 749427 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ)
  - 17213205 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ) - 186938784 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ)
  - 1028687214 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  - 3131706435 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  - 6921644697 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  - 11977559610 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 11510928984 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 4111858944 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) + 69672960 * e ^ (5:ℕ) * ν ^ (21:ℕ)
  - 94167 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (3:ℕ) - 3755967 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (5:ℕ)
  - 42702804 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ) - 104228568 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ)
  + 435116121 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ)
  + 689253273 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ)
  - 4232023542 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 8766433554 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ)
  - 4611016008 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ) - 265555584 * e ^ (4:ℕ) * s * ν ^ (21:ℕ)
  - 16731 * e ^ (3:ℕ) * s ^ (20:ℕ) * ν ^ (3:ℕ) - 840531 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (5:ℕ)
  - 12176856 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (7:ℕ) - 67086396 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (9:ℕ)
  - 226050531 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (11:ℕ)
  - 1032366051 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (13:ℕ)
  - 2720130786 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 1578445086 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (17:ℕ)
  + 1650576744 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (19:ℕ)
  + 1341080064 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (21:ℕ) - 29859840 * e ^ (3:ℕ) * ν ^ (23:ℕ)
  - 75843 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (5:ℕ) - 2813520 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (7:ℕ)
  - 32764365 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (9:ℕ) - 90787698 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (11:ℕ)
  + 559836651 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (13:ℕ)
  + 3820545252 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (15:ℕ)
  + 9255330045 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (17:ℕ)
  + 11638794750 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (19:ℕ)
  + 7657395912 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (21:ℕ) + 2073983616 * e ^ (2:ℕ) * s * ν ^ (23:ℕ)
  - 1431 * e * s ^ (20:ℕ) * ν ^ (5:ℕ) - 112740 * e * s ^ (18:ℕ) * ν ^ (7:ℕ)
  + 1362879 * e * s ^ (16:ℕ) * ν ^ (9:ℕ) + 68771466 * e * s ^ (14:ℕ) * ν ^ (11:ℕ)
  + 618433791 * e * s ^ (12:ℕ) * ν ^ (13:ℕ) + 2278022184 * e * s ^ (10:ℕ) * ν ^ (15:ℕ)
  + 4964574465 * e * s ^ (8:ℕ) * ν ^ (17:ℕ) + 7845842514 * e * s ^ (6:ℕ) * ν ^ (19:ℕ)
  + 6951342456 * e * s ^ (4:ℕ) * ν ^ (21:ℕ) + 2074450176 * e * s ^ (2:ℕ) * ν ^ (23:ℕ)
  - 268738560 * e * ν ^ (25:ℕ) - 15168 * s ^ (19:ℕ) * ν ^ (7:ℕ) - 372654 * s ^ (17:ℕ) * ν ^ (9:ℕ)
  - 5361228 * s ^ (15:ℕ) * ν ^ (11:ℕ) - 53536290 * s ^ (13:ℕ) * ν ^ (13:ℕ)
  - 270483840 * s ^ (11:ℕ) * ν ^ (15:ℕ) - 433154898 * s ^ (9:ℕ) * ν ^ (17:ℕ)
  + 310908516 * s ^ (7:ℕ) * ν ^ (19:ℕ) + 896788962 * s ^ (5:ℕ) * ν ^ (21:ℕ)
  + 194118120 * s ^ (3:ℕ) * ν ^ (23:ℕ) - 180558720 * s * ν ^ (25:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r4 (e s ν : ℝ) : ℝ :=
  52848 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) + 2493936 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 44470944 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) + 383465952 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 1691083440 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 3764624688 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 4067263296 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 1937447424 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) + 285161472 * e ^ (6:ℕ) * s * ν ^ (19:ℕ)
  + 70872 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) + 3620664 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  + 69704496 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) + 651781488 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 3160887480 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 7969384152 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 10379638464 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 6868094976 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 2121458688 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) + 238878720 * e ^ (5:ℕ) * ν ^ (21:ℕ)
  - 16800 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (3:ℕ) - 531456 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (5:ℕ)
  - 6524352 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ) - 51963168 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ)
  - 383811744 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 2039664960 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ)
  - 5518121856 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 6900584352 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ)
  - 3756613248 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ) - 672344064 * e ^ (4:ℕ) * s * ν ^ (21:ℕ)
  - 34824 * e ^ (3:ℕ) * s ^ (20:ℕ) * ν ^ (3:ℕ) - 1610016 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (5:ℕ)
  - 29643048 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (7:ℕ) - 289685760 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (9:ℕ)
  - 1692103512 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (11:ℕ)
  - 6243742944 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (13:ℕ)
  - 14390372856 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 19599629568 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (17:ℕ)
  - 14921850240 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (19:ℕ)
  - 5735411712 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (21:ℕ) - 836075520 * e ^ (3:ℕ) * ν ^ (23:ℕ)
  + 39696 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (5:ℕ) + 2238528 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (7:ℕ)
  + 43393680 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (9:ℕ)
  + 385580352 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (11:ℕ)
  + 1689920304 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (13:ℕ)
  + 3701100096 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (15:ℕ)
  + 4180235568 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (17:ℕ)
  + 2697752640 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (19:ℕ)
  + 1236874752 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (21:ℕ) + 363792384 * e ^ (2:ℕ) * s * ν ^ (23:ℕ)
  - 8472 * e * s ^ (20:ℕ) * ν ^ (5:ℕ) - 174936 * e * s ^ (18:ℕ) * ν ^ (7:ℕ)
  + 869040 * e * s ^ (16:ℕ) * ν ^ (9:ℕ) + 44389776 * e * s ^ (14:ℕ) * ν ^ (11:ℕ)
  + 398576712 * e * s ^ (12:ℕ) * ν ^ (13:ℕ) + 1648956168 * e * s ^ (10:ℕ) * ν ^ (15:ℕ)
  + 4020712224 * e * s ^ (8:ℕ) * ν ^ (17:ℕ) + 6317378880 * e * s ^ (6:ℕ) * ν ^ (19:ℕ)
  + 5792812416 * e * s ^ (4:ℕ) * ν ^ (21:ℕ) + 2560730112 * e * s ^ (2:ℕ) * ν ^ (23:ℕ)
  + 358318080 * e * ν ^ (25:ℕ) - 20400 * s ^ (19:ℕ) * ν ^ (7:ℕ) - 386064 * s ^ (17:ℕ) * ν ^ (9:ℕ)
  - 1068768 * s ^ (15:ℕ) * ν ^ (11:ℕ) + 14828928 * s ^ (13:ℕ) * ν ^ (13:ℕ)
  + 101658384 * s ^ (11:ℕ) * ν ^ (15:ℕ) + 334439280 * s ^ (9:ℕ) * ν ^ (17:ℕ)
  + 685019136 * s ^ (7:ℕ) * ν ^ (19:ℕ) + 332538912 * s ^ (5:ℕ) * ν ^ (21:ℕ)
  - 466964352 * s ^ (3:ℕ) * ν ^ (23:ℕ) - 362797056 * s * ν ^ (25:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r5 (e s ν : ℝ) : ℝ :=
  -(17280 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (5:ℕ)) - 725760 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (7:ℕ)
  - 11456640 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (9:ℕ) - 86814720 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (11:ℕ)
  - 336182400 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (13:ℕ)
  - 681281280 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 737804160 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (17:ℕ)
  - 406218240 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (19:ℕ) - 89579520 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (21:ℕ)
  - 10080 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (5:ℕ) - 437760 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (7:ℕ)
  - 7287840 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (9:ℕ) - 60189120 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (11:ℕ)
  - 268452000 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (13:ℕ)
  - 677566080 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (15:ℕ)
  - 998120160 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (17:ℕ)
  - 851797440 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (19:ℕ)
  - 390769920 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (21:ℕ) - 74649600 * e ^ (2:ℕ) * s * ν ^ (23:ℕ)
  + 7200 * e * s ^ (20:ℕ) * ν ^ (5:ℕ) + 331200 * e * s ^ (18:ℕ) * ν ^ (7:ℕ)
  + 5983200 * e * s ^ (16:ℕ) * ν ^ (9:ℕ) + 55267200 * e * s ^ (14:ℕ) * ν ^ (11:ℕ)
  + 284767200 * e * s ^ (12:ℕ) * ν ^ (13:ℕ) + 844171200 * e * s ^ (10:ℕ) * ν ^ (15:ℕ)
  + 1442887200 * e * s ^ (8:ℕ) * ν ^ (17:ℕ) + 1398931200 * e * s ^ (6:ℕ) * ν ^ (19:ℕ)
  + 714355200 * e * s ^ (4:ℕ) * ν ^ (21:ℕ) + 149299200 * e * s ^ (2:ℕ) * ν ^ (23:ℕ)
  - 8640 * s ^ (19:ℕ) * ν ^ (7:ℕ) - 336960 * s ^ (17:ℕ) * ν ^ (9:ℕ)
  - 4639680 * s ^ (15:ℕ) * ν ^ (11:ℕ) - 26222400 * s ^ (13:ℕ) * ν ^ (13:ℕ)
  - 37869120 * s ^ (11:ℕ) * ν ^ (15:ℕ) + 163632960 * s ^ (9:ℕ) * ν ^ (17:ℕ)
  + 653019840 * s ^ (7:ℕ) * ν ^ (19:ℕ) + 903597120 * s ^ (5:ℕ) * ν ^ (21:ℕ)
  + 564537600 * s ^ (3:ℕ) * ν ^ (23:ℕ) + 134369280 * s * ν ^ (25:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r6 (e s ν : ℝ) : ℝ :=
  -(20268 * e ^ (7:ℕ) * s ^ (16:ℕ) * ν) - 452844 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 5075352 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) + 181852200 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 1395208260 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  + 4020055812 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 4613663376 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 1872191232 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 59719680 * e ^ (7:ℕ) * ν ^ (17:ℕ)
  - 62888 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν - 1855176 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  - 2618064 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) + 308907248 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 2877866040 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 9293020632 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 12500323264 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 7085287296 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 1309851648 * e ^ (6:ℕ) * s * ν ^ (17:ℕ)
  - 64972 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν - 2482281 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ)
  - 26495397 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ) - 36646910 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ)
  + 599875050 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 2086463403 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  + 1130590199 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 1741726932 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 1582433280 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) - 184135680 * e ^ (5:ℕ) * ν ^ (19:ℕ)
  - 22352 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν - 1206193 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ)
  - 23969883 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ) - 239004472 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ)
  - 1380325310 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 4918747377 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  - 10903814783 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 14172664918 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 9682934472 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) - 2659443840 * e ^ (4:ℕ) * s * ν ^ (19:ℕ)
  - 133433 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) - 5339811 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  - 70910424 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) - 371077822 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  - 817594425 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  - 1802190663 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  - 5251123046 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 6680841864 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 2500716672 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) + 218972160 * e ^ (3:ℕ) * ν ^ (21:ℕ)
  - 7189 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (3:ℕ) - 261977 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (5:ℕ)
  + 1168842 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ) + 82750498 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ)
  + 631102751 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ)
  + 1431690051 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ)
  + 560429708 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 570556508 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ)
  + 235134288 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ) + 484206336 * e ^ (2:ℕ) * s * ν ^ (21:ℕ)
  - 85669 * e * s ^ (18:ℕ) * ν ^ (5:ℕ) - 3086814 * e * s ^ (16:ℕ) * ν ^ (7:ℕ)
  - 39920175 * e * s ^ (14:ℕ) * ν ^ (9:ℕ) - 225143192 * e * s ^ (12:ℕ) * ν ^ (11:ℕ)
  - 546516435 * e * s ^ (10:ℕ) * ν ^ (13:ℕ) - 526427334 * e * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 108963769 * e * s ^ (6:ℕ) * ν ^ (17:ℕ) + 67476060 * e * s ^ (4:ℕ) * ν ^ (19:ℕ)
  - 6625152 * e * s ^ (2:ℕ) * ν ^ (21:ℕ) - 14929920 * e * ν ^ (23:ℕ)
  - 173 * s ^ (19:ℕ) * ν ^ (5:ℕ) - 53304 * s ^ (17:ℕ) * ν ^ (7:ℕ)
  + 858861 * s ^ (15:ℕ) * ν ^ (9:ℕ) + 36951482 * s ^ (13:ℕ) * ν ^ (11:ℕ)
  + 289884549 * s ^ (11:ℕ) * ν ^ (13:ℕ) + 744080292 * s ^ (9:ℕ) * ν ^ (15:ℕ)
  + 526037251 * s ^ (7:ℕ) * ν ^ (17:ℕ) - 202939974 * s ^ (5:ℕ) * ν ^ (19:ℕ)
  - 241821288 * s ^ (3:ℕ) * ν ^ (21:ℕ) - 3079296 * s * ν ^ (23:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r7 (e s ν : ℝ) : ℝ :=
  17616 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) + 831312 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 14823648 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) + 127821984 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 563694480 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 1254874896 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 1355754432 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 645815808 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) + 95053824 * e ^ (4:ℕ) * s * ν ^ (19:ℕ)
  + 5784 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) + 388008 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  + 9031392 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) + 97802256 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 535429080 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 1495294344 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 2133799728 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 1545659712 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 520598016 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) + 59719680 * e ^ (3:ℕ) * ν ^ (21:ℕ)
  - 11832 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (3:ℕ) - 536352 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (5:ℕ)
  - 9547272 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ) - 87623472 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ)
  - 453794952 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 1360861632 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ)
  - 2352853752 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 2302889712 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ)
  - 1184784192 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ) - 249080832 * e ^ (2:ℕ) * s * ν ^ (21:ℕ)
  - 12936 * e * s ^ (18:ℕ) * ν ^ (5:ℕ) - 429912 * e * s ^ (16:ℕ) * ν ^ (7:ℕ)
  - 5980608 * e * s ^ (14:ℕ) * ν ^ (9:ℕ) - 47136624 * e * s ^ (12:ℕ) * ν ^ (11:ℕ)
  - 242100360 * e * s ^ (10:ℕ) * ν ^ (13:ℕ) - 826273656 * e * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 1645467312 * e * s ^ (6:ℕ) * ν ^ (17:ℕ) - 1756968768 * e * s ^ (4:ℕ) * ν ^ (19:ℕ)
  - 916406784 * e * s ^ (2:ℕ) * ν ^ (21:ℕ) - 179159040 * e * ν ^ (23:ℕ)
  + 336 * s ^ (19:ℕ) * ν ^ (5:ℕ) + 14400 * s ^ (17:ℕ) * ν ^ (7:ℕ)
  + 406944 * s ^ (15:ℕ) * ν ^ (9:ℕ) + 4044048 * s ^ (13:ℕ) * ν ^ (11:ℕ)
  + 7535952 * s ^ (11:ℕ) * ν ^ (13:ℕ) - 64602144 * s ^ (9:ℕ) * ν ^ (15:ℕ)
  - 276305280 * s ^ (7:ℕ) * ν ^ (17:ℕ) - 318916656 * s ^ (5:ℕ) * ν ^ (19:ℕ)
  - 83477952 * s ^ (3:ℕ) * ν ^ (21:ℕ) + 27620352 * s * ν ^ (23:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r8 (e s ν : ℝ) : ℝ :=
  13512 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν + 301896 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 3383568 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) - 121234800 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 930138840 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  - 2680037208 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 3075775584 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 1248127488 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) - 39813120 * e ^ (6:ℕ) * ν ^ (17:ℕ)
  + 34380 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν + 1061604 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  + 3678912 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) - 134113176 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  - 1356131700 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  - 4540949100 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 6417291096 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 3950778528 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) - 855069696 * e ^ (5:ℕ) * s * ν ^ (17:ℕ)
  + 28224 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν + 1168656 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ)
  + 16026336 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ) + 90432144 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ)
  + 262130880 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 738312624 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  + 1926197856 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 2665412016 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  + 1634330304 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) + 343388160 * e ^ (4:ℕ) * ν ^ (19:ℕ)
  + 7356 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν + 452916 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ)
  + 10579248 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ) + 119099832 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ)
  + 688077468 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 2075297796 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 3688505976 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 4639368528 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 3718124352 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) + 1271075328 * e ^ (3:ℕ) * s * ν ^ (19:ℕ)
  + 43038 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) + 1826322 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  + 24407352 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) + 116116308 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 150152430 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  - 29667222 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ) + 29322972 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 554302128 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 1525934592 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) - 855982080 * e ^ (2:ℕ) * ν ^ (21:ℕ)
  - 930 * e * s ^ (19:ℕ) * ν ^ (3:ℕ) - 2310 * e * s ^ (17:ℕ) * ν ^ (5:ℕ)
  + 421848 * e * s ^ (15:ℕ) * ν ^ (7:ℕ) + 6715164 * e * s ^ (13:ℕ) * ν ^ (9:ℕ)
  + 72619278 * e * s ^ (11:ℕ) * ν ^ (11:ℕ) + 401836770 * e * s ^ (9:ℕ) * ν ^ (13:ℕ)
  + 1191775740 * e * s ^ (7:ℕ) * ν ^ (15:ℕ) + 2207161128 * e * s ^ (5:ℕ) * ν ^ (17:ℕ)
  + 2120573664 * e * s ^ (3:ℕ) * ν ^ (19:ℕ) + 769678848 * e * s * ν ^ (21:ℕ)
  + 9384 * s ^ (18:ℕ) * ν ^ (5:ℕ) + 499788 * s ^ (16:ℕ) * ν ^ (7:ℕ)
  + 7315812 * s ^ (14:ℕ) * ν ^ (9:ℕ) + 30725976 * s ^ (12:ℕ) * ν ^ (11:ℕ)
  + 19646640 * s ^ (10:ℕ) * ν ^ (13:ℕ) + 54848124 * s ^ (8:ℕ) * ν ^ (15:ℕ)
  + 703146948 * s ^ (6:ℕ) * ν ^ (17:ℕ) + 1162387872 * s ^ (4:ℕ) * ν ^ (19:ℕ)
  + 473553216 * s ^ (2:ℕ) * ν ^ (21:ℕ) - 44789760 * ν ^ (23:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r9 (e s ν : ℝ) : ℝ :=
  26424 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) + 1246968 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 22235472 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) + 191732976 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 845541720 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 1882312344 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 2033631648 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 968723712 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) + 142580736 * e ^ (4:ℕ) * s * ν ^ (19:ℕ)
  + 12576 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) + 744912 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  + 15944688 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) + 162436704 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 849473280 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 2295977616 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 3211487472 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 2330745408 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 832425984 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) + 119439360 * e ^ (3:ℕ) * ν ^ (21:ℕ)
  - 13848 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (3:ℕ) - 563520 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (5:ℕ)
  - 8819352 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ) - 68283264 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ)
  - 287983176 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 725159808 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ)
  - 1134731400 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 979211712 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ)
  - 367300224 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ) - 25629696 * e ^ (2:ℕ) * s * ν ^ (21:ℕ)
  - 21792 * e * s ^ (18:ℕ) * ν ^ (5:ℕ) - 802224 * e * s ^ (16:ℕ) * ν ^ (7:ℕ)
  - 10971216 * e * s ^ (14:ℕ) * ν ^ (9:ℕ) - 76255008 * e * s ^ (12:ℕ) * ν ^ (11:ℕ)
  - 322522560 * e * s ^ (10:ℕ) * ν ^ (13:ℕ) - 902583792 * e * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 1546086864 * e * s ^ (6:ℕ) * ν ^ (17:ℕ) - 1413343296 * e * s ^ (4:ℕ) * ν ^ (19:ℕ)
  - 573101568 * e * s ^ (2:ℕ) * ν ^ (21:ℕ) - 59719680 * e * ν ^ (23:ℕ)
  - 2376 * s ^ (19:ℕ) * ν ^ (5:ℕ) - 18648 * s ^ (17:ℕ) * ν ^ (7:ℕ)
  + 1020960 * s ^ (15:ℕ) * ν ^ (9:ℕ) + 18349488 * s ^ (13:ℕ) * ν ^ (11:ℕ)
  + 103883256 * s ^ (11:ℕ) * ν ^ (13:ℕ) + 161240904 * s ^ (9:ℕ) * ν ^ (15:ℕ)
  - 171284688 * s ^ (7:ℕ) * ν ^ (17:ℕ) - 447000480 * s ^ (5:ℕ) * ν ^ (19:ℕ)
  - 151777152 * s ^ (3:ℕ) * ν ^ (21:ℕ) + 49268736 * s * ν ^ (23:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r10 (e s ν : ℝ) : ℝ :=
  4320 * e * s ^ (18:ℕ) * ν ^ (5:ℕ) + 181440 * e * s ^ (16:ℕ) * ν ^ (7:ℕ)
  + 2864160 * e * s ^ (14:ℕ) * ν ^ (9:ℕ) + 21703680 * e * s ^ (12:ℕ) * ν ^ (11:ℕ)
  + 84045600 * e * s ^ (10:ℕ) * ν ^ (13:ℕ) + 170320320 * e * s ^ (8:ℕ) * ν ^ (15:ℕ)
  + 184451040 * e * s ^ (6:ℕ) * ν ^ (17:ℕ) + 101554560 * e * s ^ (4:ℕ) * ν ^ (19:ℕ)
  + 22394880 * e * s ^ (2:ℕ) * ν ^ (21:ℕ) - 1440 * s ^ (19:ℕ) * ν ^ (5:ℕ)
  - 57600 * s ^ (17:ℕ) * ν ^ (7:ℕ) - 833760 * s ^ (15:ℕ) * ν ^ (9:ℕ)
  - 5325120 * s ^ (13:ℕ) * ν ^ (11:ℕ) - 13546080 * s ^ (11:ℕ) * ν ^ (13:ℕ)
  - 743040 * s ^ (9:ℕ) * ν ^ (15:ℕ) + 52063200 * s ^ (7:ℕ) * ν ^ (17:ℕ)
  + 89115840 * s ^ (5:ℕ) * ν ^ (19:ℕ) + 60238080 * s ^ (3:ℕ) * ν ^ (21:ℕ)
  + 14929920 * s * ν ^ (23:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r11 (e s ν : ℝ) : ℝ :=
  -(28224 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ)) - 1251288 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 20869272 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) - 168570576 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 702503280 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  - 1501966584 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 1539734328 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 657411552 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) - 66064896 * e ^ (3:ℕ) * s * ν ^ (19:ℕ)
  - 16368 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) - 743256 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  - 12871944 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) - 111134352 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  - 524240640 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  - 1411220088 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  - 2190836616 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 1880902944 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 795474432 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) - 119439360 * e ^ (2:ℕ) * ν ^ (21:ℕ)
  + 11856 * e * s ^ (19:ℕ) * ν ^ (3:ℕ) + 513984 * e * s ^ (17:ℕ) * ν ^ (5:ℕ)
  + 8556552 * e * s ^ (15:ℕ) * ν ^ (7:ℕ) + 70786680 * e * s ^ (13:ℕ) * ν ^ (9:ℕ)
  + 317741568 * e * s ^ (11:ℕ) * ν ^ (11:ℕ) + 811834416 * e * s ^ (9:ℕ) * ν ^ (13:ℕ)
  + 1166685384 * e * s ^ (7:ℕ) * ν ^ (15:ℕ) + 761088792 * e * s ^ (5:ℕ) * ν ^ (17:ℕ)
  + 49580640 * e * s ^ (3:ℕ) * ν ^ (19:ℕ) - 101647872 * e * s * ν ^ (21:ℕ)
  + 696 * s ^ (18:ℕ) * ν ^ (5:ℕ) - 20088 * s ^ (16:ℕ) * ν ^ (7:ℕ)
  - 808992 * s ^ (14:ℕ) * ν ^ (9:ℕ) - 6565296 * s ^ (12:ℕ) * ν ^ (11:ℕ)
  + 4502520 * s ^ (10:ℕ) * ν ^ (13:ℕ) + 248213736 * s ^ (8:ℕ) * ν ^ (15:ℕ)
  + 972218352 * s ^ (6:ℕ) * ν ^ (17:ℕ) + 1305643968 * s ^ (4:ℕ) * ν ^ (19:ℕ)
  + 631079424 * s ^ (2:ℕ) * ν ^ (21:ℕ) + 59719680 * ν ^ (23:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r12 (e s ν : ℝ) : ℝ :=
  1200 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) + 2880 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 910800 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) - 15441600 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 95358960 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ) - 253563840 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 329264880 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 207541440 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) - 51010560 * e ^ (3:ℕ) * s * ν ^ (19:ℕ)
  + 2820 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) + 94680 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  + 999180 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) + 2793120 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  - 12680100 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ) - 82559880 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  - 156746220 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 125143920 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ) - 36391680 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ)
  + 1620 * e * s ^ (19:ℕ) * ν ^ (3:ℕ) + 77880 * e * s ^ (17:ℕ) * ν ^ (5:ℕ)
  + 1506780 * e * s ^ (15:ℕ) * ν ^ (7:ℕ) + 15269760 * e * s ^ (13:ℕ) * ν ^ (9:ℕ)
  + 87307980 * e * s ^ (11:ℕ) * ν ^ (11:ℕ) + 287072280 * e * s ^ (9:ℕ) * ν ^ (13:ℕ)
  + 561122820 * e * s ^ (7:ℕ) * ν ^ (15:ℕ) + 634488240 * e * s ^ (5:ℕ) * ν ^ (17:ℕ)
  + 379036800 * e * s ^ (3:ℕ) * ν ^ (19:ℕ) + 92067840 * e * s * ν ^ (21:ℕ)
  + 6420 * s ^ (18:ℕ) * ν ^ (5:ℕ) + 240840 * s ^ (16:ℕ) * ν ^ (7:ℕ)
  + 3323340 * s ^ (14:ℕ) * ν ^ (9:ℕ) + 22352640 * s ^ (12:ℕ) * ν ^ (11:ℕ)
  + 83267820 * s ^ (10:ℕ) * ν ^ (13:ℕ) + 184530600 * s ^ (8:ℕ) * ν ^ (15:ℕ)
  + 232539060 * s ^ (6:ℕ) * ν ^ (17:ℕ) + 151099920 * s ^ (4:ℕ) * ν ^ (19:ℕ)
  + 39087360 * s ^ (2:ℕ) * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r13 (e s ν : ℝ) : ℝ :=
  -(10134 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν) - 226422 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 2537676 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) + 90926100 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 697604130 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  + 2010027906 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 2306831688 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 936095616 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 29859840 * e ^ (5:ℕ) * ν ^ (17:ℕ)
  - 23441 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν - 743667 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  - 3014208 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) + 87340226 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 913134495 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 3091854249 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 4365524098 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 2658255192 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 561085056 * e ^ (4:ℕ) * s * ν ^ (17:ℕ)
  - 13307 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν - 611049 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ)
  - 9308376 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ) - 59326618 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ)
  - 172153755 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 266499477 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  - 353152034 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 420139896 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 281622528 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) - 69672960 * e ^ (3:ℕ) * ν ^ (19:ℕ)
  - 85235 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) - 3413391 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 48982518 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) - 315762286 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 997704015 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  - 1822123395 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 2286476216 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 1789270128 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) - 597321216 * e ^ (2:ℕ) * s * ν ^ (19:ℕ)
  + 613 * e * s ^ (18:ℕ) * ν ^ (3:ℕ) - 3003 * e * s ^ (16:ℕ) * ν ^ (5:ℕ)
  + 1099062 * e * s ^ (14:ℕ) * ν ^ (7:ℕ) + 27429578 * e * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 171362145 * e * s ^ (10:ℕ) * ν ^ (11:ℕ) + 219096513 * e * s ^ (8:ℕ) * ν ^ (13:ℕ)
  - 528495788 * e * s ^ (6:ℕ) * ν ^ (15:ℕ) - 1119547008 * e * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 477176832 * e * s ^ (2:ℕ) * ν ^ (19:ℕ) + 39813120 * e * ν ^ (21:ℕ)
  - 15930 * s ^ (17:ℕ) * ν ^ (5:ℕ) - 551412 * s ^ (15:ℕ) * ν ^ (7:ℕ)
  - 7158726 * s ^ (13:ℕ) * ν ^ (9:ℕ) - 44461152 * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 134343270 * s ^ (9:ℕ) * ν ^ (13:ℕ) - 201458340 * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 125943642 * s ^ (5:ℕ) * ν ^ (17:ℕ) - 1799496 * s ^ (3:ℕ) * ν ^ (19:ℕ)
  + 19191168 * s * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r14 (e s ν : ℝ) : ℝ :=
  8808 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) + 415656 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 7411824 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) + 63910992 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 281847240 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 627437448 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 677877216 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 322907904 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) + 47526912 * e ^ (2:ℕ) * s * ν ^ (19:ℕ)
  - 4728 * e * s ^ (18:ℕ) * ν ^ (3:ℕ) - 161136 * e * s ^ (16:ℕ) * ν ^ (5:ℕ)
  - 1786824 * e * s ^ (14:ℕ) * ν ^ (7:ℕ) - 5583552 * e * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 24057720 * e * s ^ (10:ℕ) * ν ^ (11:ℕ) + 184742352 * e * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 407455944 * e * s ^ (6:ℕ) * ν ^ (15:ℕ) + 405062496 * e * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 184197888 * e * s ^ (2:ℕ) * ν ^ (19:ℕ) + 29859840 * e * ν ^ (21:ℕ)
  - 15048 * s ^ (17:ℕ) * ν ^ (5:ℕ) - 508536 * s ^ (15:ℕ) * ν ^ (7:ℕ)
  - 5976864 * s ^ (13:ℕ) * ν ^ (9:ℕ) - 28449072 * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 40696200 * s ^ (9:ℕ) * ν ^ (13:ℕ) + 40690152 * s ^ (7:ℕ) * ν ^ (15:ℕ)
  + 111385584 * s ^ (5:ℕ) * ν ^ (17:ℕ) + 47739456 * s ^ (3:ℕ) * ν ^ (19:ℕ)
  - 5225472 * s * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r15 (e s ν : ℝ) : ℝ :=
  13512 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν + 301896 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 3383568 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) - 121234800 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 930138840 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  - 2680037208 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 3075775584 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 1248127488 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) - 39813120 * e ^ (4:ℕ) * ν ^ (17:ℕ)
  + 22778 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν + 768174 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  + 5031648 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) - 53357300 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  - 699928230 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  - 2583701802 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 4026894676 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 2810615472 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) - 725137920 * e ^ (3:ℕ) * s * ν ^ (17:ℕ)
  + 9266 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν + 484506 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ)
  + 9527940 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ) + 92017588 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ)
  + 474890970 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 1311982866 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  + 1962939536 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 1682322240 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  + 838505088 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) + 199065600 * e ^ (2:ℕ) * ν ^ (19:ℕ)
  + 55990 * e * s ^ (17:ℕ) * ν ^ (3:ℕ) + 2385930 * e * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 34057800 * e * s ^ (13:ℕ) * ν ^ (7:ℕ) + 199494980 * e * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 494814630 * e * s ^ (9:ℕ) * ν ^ (11:ℕ) + 681566850 * e * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 1004489980 * e * s ^ (5:ℕ) * ν ^ (15:ℕ) + 1134156240 * e * s ^ (3:ℕ) * ν ^ (17:ℕ)
  + 484185600 * e * s * ν ^ (19:ℕ) - 1730 * s ^ (18:ℕ) * ν ^ (3:ℕ)
  - 71034 * s ^ (16:ℕ) * ν ^ (5:ℕ) - 1064052 * s ^ (14:ℕ) * ν ^ (7:ℕ)
  - 6046324 * s ^ (12:ℕ) * ν ^ (9:ℕ) + 5229750 * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 128586510 * s ^ (8:ℕ) * ν ^ (13:ℕ) + 333733216 * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 317003328 * s ^ (4:ℕ) * ν ^ (17:ℕ) + 91622016 * s ^ (2:ℕ) * ν ^ (19:ℕ) - 9953280 * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r16 (e s ν : ℝ) : ℝ :=
  -(9408 * e * s ^ (17:ℕ) * ν ^ (3:ℕ)) - 417096 * e * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 6956424 * e * s ^ (13:ℕ) * ν ^ (7:ℕ) - 56190192 * e * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 234167760 * e * s ^ (9:ℕ) * ν ^ (11:ℕ) - 500655528 * e * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 513244776 * e * s ^ (5:ℕ) * ν ^ (15:ℕ) - 219137184 * e * s ^ (3:ℕ) * ν ^ (17:ℕ)
  - 22021632 * e * s * ν ^ (19:ℕ) + 3324 * s ^ (18:ℕ) * ν ^ (3:ℕ)
  + 139968 * s ^ (16:ℕ) * ν ^ (5:ℕ) + 2149452 * s ^ (14:ℕ) * ν ^ (7:ℕ)
  + 14824176 * s ^ (12:ℕ) * ν ^ (9:ℕ) + 42061140 * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 4365504 * s ^ (8:ℕ) * ν ^ (13:ℕ) - 200050332 * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 336989808 * s ^ (4:ℕ) * ν ^ (17:ℕ) - 191683584 * s ^ (2:ℕ) * ν ^ (19:ℕ)
  - 29859840 * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r17 (e s ν : ℝ) : ℝ :=
  -(3378 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν) - 75474 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 845892 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) + 30308700 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 232534710 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ) + 670009302 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 768943896 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 312031872 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 9953280 * e ^ (3:ℕ) * ν ^ (17:ℕ)
  - 4041 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν - 160299 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  - 1971504 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) - 6799086 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 23155335 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ) + 203419089 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 497045826 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 499711896 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 177945984 * e ^ (2:ℕ) * s * ν ^ (17:ℕ)
  - 663 * e * s ^ (18:ℕ) * ν - 52269 * e * s ^ (16:ℕ) * ν ^ (3:ℕ)
  - 1430568 * e * s ^ (14:ℕ) * ν ^ (5:ℕ) - 17843970 * e * s ^ (12:ℕ) * ν ^ (7:ℕ)
  - 109975575 * e * s ^ (10:ℕ) * ν ^ (9:ℕ) - 326669193 * e * s ^ (8:ℕ) * ν ^ (11:ℕ)
  - 498328314 * e * s ^ (6:ℕ) * ν ^ (13:ℕ) - 514900248 * e * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 389076480 * e * s ^ (2:ℕ) * ν ^ (17:ℕ) - 139345920 * e * ν ^ (19:ℕ)
  - 4152 * s ^ (17:ℕ) * ν ^ (3:ℕ) - 174726 * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 2454462 * s ^ (13:ℕ) * ν ^ (7:ℕ) - 14349300 * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 43252020 * s ^ (9:ℕ) * ν ^ (11:ℕ) - 59605902 * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 59630154 * s ^ (5:ℕ) * ν ^ (15:ℕ) + 183279528 * s ^ (3:ℕ) * ν ^ (17:ℕ)
  + 95230080 * s * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r18 (e s ν : ℝ) : ℝ :=
  600 * e * s ^ (17:ℕ) * ν ^ (3:ℕ) + 1440 * e * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 455400 * e * s ^ (13:ℕ) * ν ^ (7:ℕ) - 7720800 * e * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 47679480 * e * s ^ (9:ℕ) * ν ^ (11:ℕ) - 126781920 * e * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 164632440 * e * s ^ (5:ℕ) * ν ^ (15:ℕ) - 103770720 * e * s ^ (3:ℕ) * ν ^ (17:ℕ)
  - 25505280 * e * s * ν ^ (19:ℕ) + 60 * s ^ (18:ℕ) * ν ^ (3:ℕ) + 10440 * s ^ (16:ℕ) * ν ^ (5:ℕ)
  + 318420 * s ^ (14:ℕ) * ν ^ (7:ℕ) + 3666720 * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 18221220 * s ^ (10:ℕ) * ν ^ (11:ℕ) + 38076840 * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 37011660 * s ^ (6:ℕ) * ν ^ (15:ℕ) + 16182000 * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 2384640 * s ^ (2:ℕ) * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r19 (e s ν : ℝ) : ℝ :=
  -(1689 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν) - 37737 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 422946 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) + 15154350 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 116267355 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ) + 335004651 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 384471948 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 156015936 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 4976640 * e ^ (3:ℕ) * ν ^ (17:ℕ)
  - 2573 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν - 93291 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  - 786564 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) + 3371138 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 64555995 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ) + 256199697 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 413481094 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 295644456 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 77874048 * e ^ (2:ℕ) * s * ν ^ (17:ℕ)
  - 18657 * e * s ^ (16:ℕ) * ν ^ (3:ℕ) - 663201 * e * s ^ (14:ℕ) * ν ^ (5:ℕ)
  - 8136702 * e * s ^ (12:ℕ) * ν ^ (7:ℕ) - 39470850 * e * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 54057645 * e * s ^ (8:ℕ) * ν ^ (11:ℕ) + 65256723 * e * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 166661244 * e * s ^ (4:ℕ) * ν ^ (15:ℕ) + 74348928 * e * s ^ (2:ℕ) * ν ^ (17:ℕ)
  - 4976640 * e * ν ^ (19:ℕ) + 211 * s ^ (17:ℕ) * ν ^ (3:ℕ) - 21219 * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 501660 * s ^ (13:ℕ) * ν ^ (7:ℕ) - 2737102 * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 1506165 * s ^ (9:ℕ) * ν ^ (11:ℕ) + 15929721 * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 25123726 * s ^ (5:ℕ) * ν ^ (15:ℕ) + 7259400 * s ^ (3:ℕ) * ν ^ (17:ℕ)
  - 2685312 * s * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r20 (e s ν : ℝ) : ℝ :=
  3378 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν + 75474 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 845892 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) - 30308700 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 232534710 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ) - 670009302 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 768943896 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 312031872 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) - 9953280 * e ^ (2:ℕ) * ν ^ (17:ℕ)
  + 2794 * e * s ^ (17:ℕ) * ν + 118686 * e * s ^ (15:ℕ) * ν ^ (3:ℕ)
  + 1596096 * e * s ^ (13:ℕ) * ν ^ (5:ℕ) + 6849644 * e * s ^ (11:ℕ) * ν ^ (7:ℕ)
  - 10931190 * e * s ^ (9:ℕ) * ν ^ (9:ℕ) - 156613626 * e * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 409124564 * e * s ^ (5:ℕ) * ν ^ (13:ℕ) - 417613104 * e * s ^ (3:ℕ) * ν ^ (15:ℕ)
  - 148801536 * e * s * ν ^ (17:ℕ) + 16344 * s ^ (16:ℕ) * ν ^ (3:ℕ)
  + 702792 * s ^ (14:ℕ) * ν ^ (5:ℕ) + 9905184 * s ^ (12:ℕ) * ν ^ (7:ℕ)
  + 54282960 * s ^ (10:ℕ) * ν ^ (9:ℕ) + 100978200 * s ^ (8:ℕ) * ν ^ (11:ℕ)
  - 3582936 * s ^ (6:ℕ) * ν ^ (13:ℕ) - 133415568 * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 68942016 * s ^ (2:ℕ) * ν ^ (17:ℕ) + 4976640 * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u0r21 (e s ν : ℝ) : ℝ :=
  -(1689 * e * s ^ (16:ℕ) * ν) - 37737 * e * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 422946 * e * s ^ (12:ℕ) * ν ^ (5:ℕ) + 15154350 * e * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 116267355 * e * s ^ (8:ℕ) * ν ^ (9:ℕ) + 335004651 * e * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 384471948 * e * s ^ (4:ℕ) * ν ^ (13:ℕ) + 156015936 * e * s ^ (2:ℕ) * ν ^ (15:ℕ)
  + 4976640 * e * ν ^ (17:ℕ) - 221 * s ^ (17:ℕ) * ν - 25395 * s ^ (15:ℕ) * ν ^ (3:ℕ)
  - 809532 * s ^ (13:ℕ) * ν ^ (5:ℕ) - 10220782 * s ^ (11:ℕ) * ν ^ (7:ℕ)
  - 53624805 * s ^ (9:ℕ) * ν ^ (9:ℕ) - 99586071 * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 4356530 * s ^ (5:ℕ) * ν ^ (13:ℕ) + 121968648 * s ^ (3:ℕ) * ν ^ (15:ℕ)
  + 70927488 * s * ν ^ (17:ℕ)
/-- Real part of the numerator of `b3_0`. -/
def qb3_0R (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℝ :=
  pb3u0r0 e s ν * w * β * k ^ (2:ℕ) * V + pb3u0r1 e s ν * w ^ (2:ℕ) * c * α * k ^ (2:ℕ) * V
  + pb3u0r2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k ^ (2:ℕ) * V
  + pb3u0r3 e s ν * w ^ (3:ℕ) * β ^ (3:ℕ) * V ^ (3:ℕ)
  + pb3u0r4 e s ν * w ^ (3:ℕ) * c * β * β₂ * V ^ (3:ℕ)
  + pb3u0r5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * V ^ (3:ℕ)
  + pb3u0r6 e s ν * w ^ (4:ℕ) * c * α * β ^ (2:ℕ) * V ^ (3:ℕ)
  + pb3u0r7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * α₂ * V ^ (3:ℕ)
  + pb3u0r8 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pb3u0r9 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * β₂ * V ^ (3:ℕ)
  + pb3u0r10 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α₃ * V ^ (3:ℕ)
  + pb3u0r11 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ * β₂ * V ^ (3:ℕ)
  + pb3u0r12 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * β * γ₂ * V ^ (3:ℕ)
  + pb3u0r13 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β * V ^ (3:ℕ)
  + pb3u0r14 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * α₂ * V ^ (3:ℕ)
  + pb3u0r15 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pb3u0r16 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * α₂ * V ^ (3:ℕ)
  + pb3u0r17 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pb3u0r18 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * α * γ₂ * V ^ (3:ℕ)
  + pb3u0r19 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * V ^ (3:ℕ)
  + pb3u0r20 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pb3u0r21 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
/-- Imaginary part of the numerator of `b3_0`. -/
def qb3_0I (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℝ :=
  pb3u0i0 e s ν * w * β * k ^ (2:ℕ) * V + pb3u0i1 e s ν * w ^ (2:ℕ) * c * α * k ^ (2:ℕ) * V
  + pb3u0i2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k ^ (2:ℕ) * V
  + pb3u0i3 e s ν * w ^ (3:ℕ) * β ^ (3:ℕ) * V ^ (3:ℕ)
  + pb3u0i4 e s ν * w ^ (3:ℕ) * c * β * β₂ * V ^ (3:ℕ)
  + pb3u0i5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * V ^ (3:ℕ)
  + pb3u0i6 e s ν * w ^ (4:ℕ) * c * α * β ^ (2:ℕ) * V ^ (3:ℕ)
  + pb3u0i7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * α₂ * V ^ (3:ℕ)
  + pb3u0i8 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pb3u0i9 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * β₂ * V ^ (3:ℕ)
  + pb3u0i10 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α₃ * V ^ (3:ℕ)
  + pb3u0i11 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ * β₂ * V ^ (3:ℕ)
  + pb3u0i12 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * β * γ₂ * V ^ (3:ℕ)
  + pb3u0i13 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β * V ^ (3:ℕ)
  + pb3u0i14 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * α₂ * V ^ (3:ℕ)
  + pb3u0i15 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pb3u0i16 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * α₂ * V ^ (3:ℕ)
  + pb3u0i17 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pb3u0i18 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * α * γ₂ * V ^ (3:ℕ)
  + pb3u0i19 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * V ^ (3:ℕ)
  + pb3u0i20 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pb3u0i21 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
/-- Denominator of `b3_0`. -/
def qb3_0D (_w _c _e s ν : ℝ) : ℝ := 1244160 * ν ^ (11:ℕ) * s * (fS1 s ν) ^ (5:ℕ) * (fS4 s ν) ^
    (3:ℕ) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c0 (e s ν : ℝ) :
    (pb3u0i0 e s ν =
      pu1r0 e s ν * pmb31i0 e s ν - pu1i0 e s ν * pmb31r0 e s ν) := by
  simp only [pb3u0i0, pmb31i0, pmb31r0, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c1 (e s ν : ℝ) :
    (pb3u0i1 e s ν =
      pu1r0 e s ν * pmb31i1 e s ν - pu1i0 e s ν * pmb31r1 e s ν) := by
  simp only [pb3u0i1, pmb31i1, pmb31r1, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c2 (e s ν : ℝ) :
    (pb3u0i2 e s ν =
      pu1r0 e s ν * pmb31i2 e s ν - pu1i0 e s ν * pmb31r2 e s ν) := by
  simp only [pb3u0i2, pmb31i2, pmb31r2, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c3 (e s ν : ℝ) :
    (pb3u0i3 e s ν =
      pu1r0 e s ν * pmb31i3 e s ν - pu1i0 e s ν * pmb31r3 e s ν) := by
  simp only [pb3u0i3, pmb31i3, pmb31r3, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c4 (e s ν : ℝ) :
    (pb3u0i4 e s ν =
      pu1r0 e s ν * pmb31i4 e s ν - pu1i0 e s ν * pmb31r4 e s ν) := by
  simp only [pb3u0i4, pmb31i4, pmb31r4, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c5 (e s ν : ℝ) :
    (pb3u0i5 e s ν =
      pu1r0 e s ν * pmb31i5 e s ν - pu1i0 e s ν * pmb31r5 e s ν) := by
  simp only [pb3u0i5, pmb31i5, pmb31r5, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c6 (e s ν : ℝ) :
    (pb3u0i6 e s ν =
      pu1r0 e s ν * pmb31i6 e s ν - pu1i0 e s ν * pmb31r6 e s ν) := by
  simp only [pb3u0i6, pmb31i6, pmb31r6, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c7 (e s ν : ℝ) :
    (pb3u0i7 e s ν =
      pu1r0 e s ν * pmb31i7 e s ν - pu1i0 e s ν * pmb31r7 e s ν) := by
  simp only [pb3u0i7, pmb31i7, pmb31r7, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c8 (e s ν : ℝ) :
    (pb3u0i8 e s ν =
      pu1r0 e s ν * pmb31i8 e s ν - pu1i0 e s ν * pmb31r8 e s ν) := by
  simp only [pb3u0i8, pmb31i8, pmb31r8, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c9 (e s ν : ℝ) :
    (pb3u0i9 e s ν =
      pu1r0 e s ν * pmb31i9 e s ν - pu1i0 e s ν * pmb31r9 e s ν) := by
  simp only [pb3u0i9, pmb31i9, pmb31r9, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c10 (e s ν : ℝ) :
    (pb3u0i10 e s ν =
      pu1r0 e s ν * pmb31i10 e s ν - pu1i0 e s ν * pmb31r10 e s ν) := by
  simp only [pb3u0i10, pmb31i10, pmb31r10, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c11 (e s ν : ℝ) :
    (pb3u0i11 e s ν =
      pu1r0 e s ν * pmb31i11 e s ν - pu1i0 e s ν * pmb31r11 e s ν) := by
  simp only [pb3u0i11, pmb31i11, pmb31r11, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c12 (e s ν : ℝ) :
    (pb3u0i12 e s ν =
      pu1r0 e s ν * pmb31i12 e s ν - pu1i0 e s ν * pmb31r12 e s ν) := by
  simp only [pb3u0i12, pmb31i12, pmb31r12, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c13 (e s ν : ℝ) :
    (pb3u0i13 e s ν =
      pu1r0 e s ν * pmb31i13 e s ν - pu1i0 e s ν * pmb31r13 e s ν) := by
  simp only [pb3u0i13, pmb31i13, pmb31r13, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c14 (e s ν : ℝ) :
    (pb3u0i14 e s ν =
      pu1r0 e s ν * pmb31i14 e s ν - pu1i0 e s ν * pmb31r14 e s ν) := by
  simp only [pb3u0i14, pmb31i14, pmb31r14, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c15 (e s ν : ℝ) :
    (pb3u0i15 e s ν =
      pu1r0 e s ν * pmb31i15 e s ν - pu1i0 e s ν * pmb31r15 e s ν) := by
  simp only [pb3u0i15, pmb31i15, pmb31r15, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c16 (e s ν : ℝ) :
    (pb3u0i16 e s ν =
      pu1r0 e s ν * pmb31i16 e s ν - pu1i0 e s ν * pmb31r16 e s ν) := by
  simp only [pb3u0i16, pmb31i16, pmb31r16, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c17 (e s ν : ℝ) :
    (pb3u0i17 e s ν =
      pu1r0 e s ν * pmb31i17 e s ν - pu1i0 e s ν * pmb31r17 e s ν) := by
  simp only [pb3u0i17, pmb31i17, pmb31r17, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c18 (e s ν : ℝ) :
    (pb3u0i18 e s ν =
      pu1r0 e s ν * pmb31i18 e s ν - pu1i0 e s ν * pmb31r18 e s ν) := by
  simp only [pb3u0i18, pmb31i18, pmb31r18, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c19 (e s ν : ℝ) :
    (pb3u0i19 e s ν =
      pu1r0 e s ν * pmb31i19 e s ν - pu1i0 e s ν * pmb31r19 e s ν) := by
  simp only [pb3u0i19, pmb31i19, pmb31r19, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c20 (e s ν : ℝ) :
    (pb3u0i20 e s ν =
      pu1r0 e s ν * pmb31i20 e s ν - pu1i0 e s ν * pmb31r20 e s ν) := by
  simp only [pb3u0i20, pmb31i20, pmb31r20, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c21 (e s ν : ℝ) :
    (pb3u0i21 e s ν =
      pu1r0 e s ν * pmb31i21 e s ν - pu1i0 e s ν * pmb31r21 e s ν) := by
  simp only [pb3u0i21, pmb31i21, pmb31r21, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c22 (e s ν : ℝ) :
    (pb3u0r0 e s ν =
      pu1r0 e s ν * pmb31r0 e s ν + pu1i0 e s ν * pmb31i0 e s ν) := by
  simp only [pb3u0r0, pmb31i0, pmb31r0, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c23 (e s ν : ℝ) :
    (pb3u0r1 e s ν =
      pu1r0 e s ν * pmb31r1 e s ν + pu1i0 e s ν * pmb31i1 e s ν) := by
  simp only [pb3u0r1, pmb31i1, pmb31r1, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c24 (e s ν : ℝ) :
    (pb3u0r2 e s ν =
      pu1r0 e s ν * pmb31r2 e s ν + pu1i0 e s ν * pmb31i2 e s ν) := by
  simp only [pb3u0r2, pmb31i2, pmb31r2, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c25 (e s ν : ℝ) :
    (pb3u0r3 e s ν =
      pu1r0 e s ν * pmb31r3 e s ν + pu1i0 e s ν * pmb31i3 e s ν) := by
  simp only [pb3u0r3, pmb31i3, pmb31r3, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c26 (e s ν : ℝ) :
    (pb3u0r4 e s ν =
      pu1r0 e s ν * pmb31r4 e s ν + pu1i0 e s ν * pmb31i4 e s ν) := by
  simp only [pb3u0r4, pmb31i4, pmb31r4, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c27 (e s ν : ℝ) :
    (pb3u0r5 e s ν =
      pu1r0 e s ν * pmb31r5 e s ν + pu1i0 e s ν * pmb31i5 e s ν) := by
  simp only [pb3u0r5, pmb31i5, pmb31r5, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c28 (e s ν : ℝ) :
    (pb3u0r6 e s ν =
      pu1r0 e s ν * pmb31r6 e s ν + pu1i0 e s ν * pmb31i6 e s ν) := by
  simp only [pb3u0r6, pmb31i6, pmb31r6, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c29 (e s ν : ℝ) :
    (pb3u0r7 e s ν =
      pu1r0 e s ν * pmb31r7 e s ν + pu1i0 e s ν * pmb31i7 e s ν) := by
  simp only [pb3u0r7, pmb31i7, pmb31r7, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c30 (e s ν : ℝ) :
    (pb3u0r8 e s ν =
      pu1r0 e s ν * pmb31r8 e s ν + pu1i0 e s ν * pmb31i8 e s ν) := by
  simp only [pb3u0r8, pmb31i8, pmb31r8, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c31 (e s ν : ℝ) :
    (pb3u0r9 e s ν =
      pu1r0 e s ν * pmb31r9 e s ν + pu1i0 e s ν * pmb31i9 e s ν) := by
  simp only [pb3u0r9, pmb31i9, pmb31r9, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c32 (e s ν : ℝ) :
    (pb3u0r10 e s ν =
      pu1r0 e s ν * pmb31r10 e s ν + pu1i0 e s ν * pmb31i10 e s ν) := by
  simp only [pb3u0r10, pmb31i10, pmb31r10, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c33 (e s ν : ℝ) :
    (pb3u0r11 e s ν =
      pu1r0 e s ν * pmb31r11 e s ν + pu1i0 e s ν * pmb31i11 e s ν) := by
  simp only [pb3u0r11, pmb31i11, pmb31r11, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c34 (e s ν : ℝ) :
    (pb3u0r12 e s ν =
      pu1r0 e s ν * pmb31r12 e s ν + pu1i0 e s ν * pmb31i12 e s ν) := by
  simp only [pb3u0r12, pmb31i12, pmb31r12, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c35 (e s ν : ℝ) :
    (pb3u0r13 e s ν =
      pu1r0 e s ν * pmb31r13 e s ν + pu1i0 e s ν * pmb31i13 e s ν) := by
  simp only [pb3u0r13, pmb31i13, pmb31r13, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c36 (e s ν : ℝ) :
    (pb3u0r14 e s ν =
      pu1r0 e s ν * pmb31r14 e s ν + pu1i0 e s ν * pmb31i14 e s ν) := by
  simp only [pb3u0r14, pmb31i14, pmb31r14, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c37 (e s ν : ℝ) :
    (pb3u0r15 e s ν =
      pu1r0 e s ν * pmb31r15 e s ν + pu1i0 e s ν * pmb31i15 e s ν) := by
  simp only [pb3u0r15, pmb31i15, pmb31r15, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c38 (e s ν : ℝ) :
    (pb3u0r16 e s ν =
      pu1r0 e s ν * pmb31r16 e s ν + pu1i0 e s ν * pmb31i16 e s ν) := by
  simp only [pb3u0r16, pmb31i16, pmb31r16, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c39 (e s ν : ℝ) :
    (pb3u0r17 e s ν =
      pu1r0 e s ν * pmb31r17 e s ν + pu1i0 e s ν * pmb31i17 e s ν) := by
  simp only [pb3u0r17, pmb31i17, pmb31r17, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c40 (e s ν : ℝ) :
    (pb3u0r18 e s ν =
      pu1r0 e s ν * pmb31r18 e s ν + pu1i0 e s ν * pmb31i18 e s ν) := by
  simp only [pb3u0r18, pmb31i18, pmb31r18, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c41 (e s ν : ℝ) :
    (pb3u0r19 e s ν =
      pu1r0 e s ν * pmb31r19 e s ν + pu1i0 e s ν * pmb31i19 e s ν) := by
  simp only [pb3u0r19, pmb31i19, pmb31r19, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c42 (e s ν : ℝ) :
    (pb3u0r20 e s ν =
      pu1r0 e s ν * pmb31r20 e s ν + pu1i0 e s ν * pmb31i20 e s ν) := by
  simp only [pb3u0r20, pmb31i20, pmb31r20, pu1i0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ib3u0c43 (e s ν : ℝ) :
    (pb3u0r21 e s ν =
      pu1r0 e s ν * pmb31r21 e s ν + pu1i0 e s ν * pmb31i21 e s ν) := by
  simp only [pb3u0r21, pmb31i21, pmb31r21, pu1i0, pu1r0]; poly_rfl
/-- The real part of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ab3u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qb3_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qu1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmb31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qu1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmb31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hib3u0c22_0 := ib3u0c22 e s ν
  have hib3u0c23_0 := ib3u0c23 e s ν
  have hib3u0c24_0 := ib3u0c24 e s ν
  have hib3u0c25_0 := ib3u0c25 e s ν
  have hib3u0c26_0 := ib3u0c26 e s ν
  have hib3u0c27_0 := ib3u0c27 e s ν
  have hib3u0c28_0 := ib3u0c28 e s ν
  have hib3u0c29_0 := ib3u0c29 e s ν
  have hib3u0c30_0 := ib3u0c30 e s ν
  have hib3u0c31_0 := ib3u0c31 e s ν
  have hib3u0c32_0 := ib3u0c32 e s ν
  have hib3u0c33_0 := ib3u0c33 e s ν
  have hib3u0c34_0 := ib3u0c34 e s ν
  have hib3u0c35_0 := ib3u0c35 e s ν
  have hib3u0c36_0 := ib3u0c36 e s ν
  have hib3u0c37_0 := ib3u0c37 e s ν
  have hib3u0c38_0 := ib3u0c38 e s ν
  have hib3u0c39_0 := ib3u0c39 e s ν
  have hib3u0c40_0 := ib3u0c40 e s ν
  have hib3u0c41_0 := ib3u0c41 e s ν
  have hib3u0c42_0 := ib3u0c42 e s ν
  have hib3u0c43_0 := ib3u0c43 e s ν
  simp only [qb3_0R, qmb31I, qmb31R, qu1I, qu1R]
  linear_combination (norm := poly_rfl)
      w * β * k ^ (2:ℕ) * V * hib3u0c22_0 + w ^ (2:ℕ) * c * α * k ^ (2:ℕ) * V *
      hib3u0c23_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k ^ (2:ℕ) * V * hib3u0c24_0
    + w ^ (3:ℕ) * β ^ (3:ℕ) * V ^ (3:ℕ) * hib3u0c25_0
    + w ^ (3:ℕ) * c * β * β₂ * V ^ (3:ℕ) * hib3u0c26_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * V ^ (3:ℕ) * hib3u0c27_0
    + w ^ (4:ℕ) * c * α * β ^ (2:ℕ) * V ^ (3:ℕ) * hib3u0c28_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * α₂ * V ^ (3:ℕ) * hib3u0c29_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * hib3u0c30_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * β₂ * V ^ (3:ℕ) * hib3u0c31_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α₃ * V ^ (3:ℕ) * hib3u0c32_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ * β₂ * V ^ (3:ℕ) * hib3u0c33_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * β * γ₂ * V ^ (3:ℕ) * hib3u0c34_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β * V ^ (3:ℕ) * hib3u0c35_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * α₂ * V ^ (3:ℕ) * hib3u0c36_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * γ * V ^ (3:ℕ) * hib3u0c37_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * α₂ * V ^ (3:ℕ) * hib3u0c38_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * hib3u0c39_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * α * γ₂ * V ^ (3:ℕ) * hib3u0c40_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * V ^ (3:ℕ) * hib3u0c41_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * hib3u0c42_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * hib3u0c43_0
/-- The imaginary part of the step `b3_0`. -/
@[tmio M, powerlib_domain] private theorem ab3u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qb3_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qu1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmb31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qu1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmb31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hib3u0c0_0 := ib3u0c0 e s ν
  have hib3u0c1_0 := ib3u0c1 e s ν
  have hib3u0c2_0 := ib3u0c2 e s ν
  have hib3u0c3_0 := ib3u0c3 e s ν
  have hib3u0c4_0 := ib3u0c4 e s ν
  have hib3u0c5_0 := ib3u0c5 e s ν
  have hib3u0c6_0 := ib3u0c6 e s ν
  have hib3u0c7_0 := ib3u0c7 e s ν
  have hib3u0c8_0 := ib3u0c8 e s ν
  have hib3u0c9_0 := ib3u0c9 e s ν
  have hib3u0c10_0 := ib3u0c10 e s ν
  have hib3u0c11_0 := ib3u0c11 e s ν
  have hib3u0c12_0 := ib3u0c12 e s ν
  have hib3u0c13_0 := ib3u0c13 e s ν
  have hib3u0c14_0 := ib3u0c14 e s ν
  have hib3u0c15_0 := ib3u0c15 e s ν
  have hib3u0c16_0 := ib3u0c16 e s ν
  have hib3u0c17_0 := ib3u0c17 e s ν
  have hib3u0c18_0 := ib3u0c18 e s ν
  have hib3u0c19_0 := ib3u0c19 e s ν
  have hib3u0c20_0 := ib3u0c20 e s ν
  have hib3u0c21_0 := ib3u0c21 e s ν
  simp only [qb3_0I, qmb31I, qmb31R, qu1I, qu1R]
  linear_combination (norm := poly_rfl)
      w * β * k ^ (2:ℕ) * V * hib3u0c0_0 + w ^ (2:ℕ) * c * α * k ^ (2:ℕ) * V *
      hib3u0c1_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k ^ (2:ℕ) * V * hib3u0c2_0
    + w ^ (3:ℕ) * β ^ (3:ℕ) * V ^ (3:ℕ) * hib3u0c3_0
    + w ^ (3:ℕ) * c * β * β₂ * V ^ (3:ℕ) * hib3u0c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * V ^ (3:ℕ) * hib3u0c5_0
    + w ^ (4:ℕ) * c * α * β ^ (2:ℕ) * V ^ (3:ℕ) * hib3u0c6_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * α₂ * V ^ (3:ℕ) * hib3u0c7_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * hib3u0c8_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * β₂ * V ^ (3:ℕ) * hib3u0c9_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α₃ * V ^ (3:ℕ) * hib3u0c10_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ * β₂ * V ^ (3:ℕ) * hib3u0c11_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * β * γ₂ * V ^ (3:ℕ) * hib3u0c12_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β * V ^ (3:ℕ) * hib3u0c13_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * α₂ * V ^ (3:ℕ) * hib3u0c14_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * γ * V ^ (3:ℕ) * hib3u0c15_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * α₂ * V ^ (3:ℕ) * hib3u0c16_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * hib3u0c17_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * α * γ₂ * V ^ (3:ℕ) * hib3u0c18_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * V ^ (3:ℕ) * hib3u0c19_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * hib3u0c20_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * hib3u0c21_0
/-- The closed form of the step `b3_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gb3u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_u1 x_mb31 : ℂ)
    (hX : X = (1:ℂ) * star x_u1 * x_mb31) (h_u1 : x_u1 * ((qu1D w c e s ν : ℝ) : ℂ) = ((qu1R w c e
    s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qu1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_mb31 : x_mb31 * ((qmb31D w c e s ν : ℝ) : ℂ) = ((qmb31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) + ((qmb31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qb3_0D w c e s ν : ℝ) : ℂ) = ((qb3_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qb3_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hs_u1 := rep_star h_u1
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ab3u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ab3u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qb3_0D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qu1D w c e s ν * qmb31D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qb3_0D, qmb31D, qu1D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * star x_u1 * x_mb31) * hD0 + ((1:ℂ) * x_mb31 * ((qmb31D w c e s ν :
      ℝ) : ℂ)) * hs_u1 + ((1:ℂ) * (((qu1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qu1I w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_mb31 - hr - I * hi + ((-1:ℂ) * ((qmb31I w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qu1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1i0 (e s ν : ℝ) : ℝ :=
  -(63360 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)) - 1359360 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 7156800 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 336208320 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 2520889920 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 6742728000 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 8463306240 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 3615114240 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) - 2090188800 * e ^ (4:ℕ) * s * ν ^ (22:ℕ)
  + 718560 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ) + 25032960 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 281799360 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 1010730240 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 1084044960 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 10285344000 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 22930076160 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 21648384000 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) - 203040 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 5140800 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ) - 10514880 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 535299840 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 3780488160 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 3831140160 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 9756149760 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 13393382400 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) + 7703838720 * e ^ (2:ℕ) * s * ν ^ (24:ℕ)
  + 1018080 * e * s ^ (16:ℕ) * ν ^ (10:ℕ) + 32405760 * e * s ^ (14:ℕ) * ν ^ (12:ℕ)
  + 286729920 * e * s ^ (12:ℕ) * ν ^ (14:ℕ) + 20471040 * e * s ^ (10:ℕ) * ν ^ (16:ℕ)
  - 8419497120 * e * s ^ (8:ℕ) * ν ^ (18:ℕ) - 22717451520 * e * s ^ (6:ℕ) * ν ^ (20:ℕ)
  - 15637639680 * e * s ^ (4:ℕ) * ν ^ (22:ℕ) + 6061547520 * e * s ^ (2:ℕ) * ν ^ (24:ℕ)
  - 231840 * s ^ (17:ℕ) * ν ^ (10:ℕ) - 5532480 * s ^ (15:ℕ) * ν ^ (12:ℕ)
  + 1221120 * s ^ (13:ℕ) * ν ^ (14:ℕ) + 805412160 * s ^ (11:ℕ) * ν ^ (16:ℕ)
  + 5757559200 * s ^ (9:ℕ) * ν ^ (18:ℕ) + 10845319680 * s ^ (7:ℕ) * ν ^ (20:ℕ)
  + 6959946240 * s ^ (5:ℕ) * ν ^ (22:ℕ) + 237219840 * s ^ (3:ℕ) * ν ^ (24:ℕ)
  - 2627665920 * s * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1i1 (e s ν : ℝ) : ℝ :=
  884 * e ^ (8:ℕ) * s ^ (15:ℕ) + 100696 * e ^ (8:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 3137432 * e ^ (8:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 37745696 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 176753524 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 221590760 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 204164640 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 283709952 * e ^ (8:ℕ) * s * ν ^ (14:ℕ)
  + 1768 * e ^ (7:ℕ) * s ^ (16:ℕ) + 226328 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 7601296 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 101137456 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 581404424 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 1394594104 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 1261905792 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 345002112 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 9953280 * e ^ (7:ℕ) * ν ^ (16:ℕ)
  + 884 * e ^ (6:ℕ) * s ^ (17:ℕ) + 126369 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 4758774 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 74201230 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 552320316 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 2068755153 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 4039394930 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 4069213848 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 1615821696 * e ^ (6:ℕ) * s * ν ^ (16:ℕ)
  - 21986 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) - 677326 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 3805052 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 43010068 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 415869782 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 918480442 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 575782536 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 514722816 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 487710720 * e ^ (5:ℕ) * ν ^ (18:ℕ)
  - 22723 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) - 1014445 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 16501820 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 138594354 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 787217131 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 3200468297 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 6962114726 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 6232144104 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 1806364800 * e ^ (4:ℕ) * s * ν ^ (18:ℕ)
  - 22066 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) - 953468 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 15141916 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 114963760 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 593726930 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 2138718916 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 4084924368 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 3822685056 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 1383505920 * e ^ (3:ℕ) * ν ^ (20:ℕ)
  + 13780 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) + 700275 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 15944922 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 178944074 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 942330108 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 2065820067 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 1646094238 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 98567784 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 260350848 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  - 28408 * e * s ^ (16:ℕ) * ν ^ (6:ℕ) - 1185110 * e * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 19246960 * e * s ^ (12:ℕ) * ν ^ (10:ℕ) - 139006804 * e * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 438343856 * e * s ^ (8:ℕ) * ν ^ (14:ℕ) - 304856902 * e * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 1000454184 * e * s ^ (4:ℕ) * ν ^ (18:ℕ) + 1017743616 * e * s ^ (2:ℕ) * ν ^ (20:ℕ)
  + 29859840 * e * ν ^ (22:ℕ) + 1531 * s ^ (17:ℕ) * ν ^ (6:ℕ) + 40493 * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 1268692 * s ^ (13:ℕ) * ν ^ (10:ℕ) + 18951922 * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 105447539 * s ^ (9:ℕ) * ν ^ (14:ℕ) + 172824937 * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 79480782 * s ^ (5:ℕ) * ν ^ (18:ℕ) - 41730552 * s ^ (3:ℕ) * ν ^ (20:ℕ)
  - 36111744 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1i2 (e s ν : ℝ) : ℝ :=
  180 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 31140 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 924120 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 10076040 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 44587620 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) + 69642900 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 41392080 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) + 7153920 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 180 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 40740 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 1352280 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 17360520 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 104472420 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 315896340 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 520645200 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 432518400 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 139345920 * e ^ (4:ℕ) * s * ν ^ (18:ℕ)
  + 6000 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) + 341040 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 7118880 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ) + 68523360 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 318379440 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 693141360 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 671647680 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 235146240 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 4680 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 159480 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 1945440 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 12682800 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ) - 67272840 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 293425560 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 677036880 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 690068160 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 250076160 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  - 33540 * e * s ^ (16:ℕ) * ν ^ (6:ℕ) - 1321140 * e * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 19531320 * e * s ^ (12:ℕ) * ν ^ (10:ℕ) - 141322920 * e * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 533588340 * e * s ^ (8:ℕ) * ν ^ (14:ℕ) - 999530340 * e * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 873622800 * e * s ^ (4:ℕ) * ν ^ (18:ℕ) - 284601600 * e * s ^ (2:ℕ) * ν ^ (20:ℕ)
  + 4260 * s ^ (17:ℕ) * ν ^ (6:ℕ) + 183300 * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 2993160 * s ^ (13:ℕ) * ν ^ (10:ℕ) + 23262600 * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 84209460 * s ^ (9:ℕ) * ν ^ (14:ℕ) + 108390900 * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 32110560 * s ^ (5:ℕ) * ν ^ (18:ℕ) - 23716800 * s ^ (3:ℕ) * ν ^ (20:ℕ)
  - 11197440 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1i3 (e s ν : ℝ) : ℝ :=
  6648 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 273288 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 4025616 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 25622736 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 58499544 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) - 49768536 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 350332128 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 323647488 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 59719680 * e ^ (5:ℕ) * ν ^ (18:ℕ)
  + 6648 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 323688 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 6101736 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 57368976 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 285870504 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 736209384 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 883476792 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 399593952 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 18040320 * e ^ (4:ℕ) * s * ν ^ (18:ℕ)
  + 17544 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) + 857904 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 15860208 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 144527808 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 694190472 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 1725630672 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 2061637056 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 1139567616 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 238878720 * e ^ (3:ℕ) * ν ^ (20:ℕ)
  - 14532 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) - 650748 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 11758200 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 109861656 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 564960468 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 1578961644 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 2258570736 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 1507133952 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 361304064 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  - 15024 * e * s ^ (16:ℕ) * ν ^ (6:ℕ) - 417624 * e * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 5047968 * e * s ^ (12:ℕ) * ν ^ (10:ℕ) - 37617168 * e * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 185964432 * e * s ^ (8:ℕ) * ν ^ (14:ℕ) - 531826392 * e * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 762781536 * e * s ^ (4:ℕ) * ν ^ (18:ℕ) - 563106816 * e * s ^ (2:ℕ) * ν ^ (20:ℕ)
  - 179159040 * e * ν ^ (22:ℕ) + 3876 * s ^ (17:ℕ) * ν ^ (6:ℕ) + 127164 * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 1557600 * s ^ (13:ℕ) * ν ^ (10:ℕ) + 8221848 * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 10273764 * s ^ (9:ℕ) * ν ^ (14:ℕ) - 66926388 * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 227547432 * s ^ (5:ℕ) * ν ^ (18:ℕ) - 146310624 * s ^ (3:ℕ) * ν ^ (20:ℕ)
  + 10824192 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1i4 (e s ν : ℝ) : ℝ :=
  -(1440 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)) - 56160 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 777600 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) - 4547520 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 8998560 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ) + 8255520 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 43807680 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ) + 45308160 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 14929920 * e ^ (2:ℕ) * s * ν ^ (20:ℕ) - 8640 * e * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 354240 * e * s ^ (14:ℕ) * ν ^ (8:ℕ) - 5374080 * e * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 38033280 * e * s ^ (10:ℕ) * ν ^ (12:ℕ) - 130057920 * e * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 210582720 * e * s ^ (6:ℕ) * ν ^ (16:ℕ) - 158319360 * e * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 44789760 * e * s ^ (2:ℕ) * ν ^ (20:ℕ) + 1440 * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 56160 * s ^ (15:ℕ) * ν ^ (8:ℕ) + 777600 * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 4547520 * s ^ (11:ℕ) * ν ^ (12:ℕ) + 8998560 * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 8255520 * s ^ (7:ℕ) * ν ^ (16:ℕ) - 43807680 * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 45308160 * s ^ (3:ℕ) * ν ^ (20:ℕ) - 14929920 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1i5 (e s ν : ℝ) : ℝ :=
  884 * e ^ (6:ℕ) * s ^ (15:ℕ) + 100696 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 3137432 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 37745696 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 176753524 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 221590760 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 204164640 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 283709952 * e ^ (6:ℕ) * s * ν ^ (14:ℕ)
  + 884 * e ^ (5:ℕ) * s ^ (16:ℕ) + 139096 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 5029352 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 70842176 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 439612084 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 1215413000 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 1445689680 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 628820928 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 24883200 * e ^ (5:ℕ) * ν ^ (16:ℕ)
  + 15594 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ) + 1081020 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 25074060 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) + 261063312 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 1294836618 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 2971176036 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 2935409328 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 1022015232 * e ^ (4:ℕ) * s * ν ^ (16:ℕ)
  - 22068 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) - 859656 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 10610232 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 45162048 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 46169652 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) - 79299096 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 467047488 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 269136000 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 129392640 * e ^ (3:ℕ) * ν ^ (18:ℕ)
  - 66620 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) - 2596432 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  - 38962184 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ) - 286866128 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 1120776412 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 2200877888 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 1770801984 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 440266752 * e ^ (2:ℕ) * s * ν ^ (18:ℕ)
  + 5752 * e * s ^ (16:ℕ) * ν ^ (4:ℕ) + 180896 * e * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 3461152 * e * s ^ (12:ℕ) * ν ^ (8:ℕ) + 39930880 * e * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 182705720 * e * s ^ (8:ℕ) * ν ^ (12:ℕ) + 105819232 * e * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 661649424 * e * s ^ (4:ℕ) * ν ^ (16:ℕ) - 596524608 * e * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 24883200 * e * ν ^ (20:ℕ) + 1326 * s ^ (15:ℕ) * ν ^ (6:ℕ) - 121332 * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 3176124 * s ^ (11:ℕ) * ν ^ (10:ℕ) - 21641280 * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 57084690 * s ^ (7:ℕ) * ν ^ (14:ℕ) - 75207804 * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 19479312 * s ^ (3:ℕ) * ν ^ (18:ℕ) + 17231616 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1i6 (e s ν : ℝ) : ℝ :=
  60 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 10380 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 308040 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 3358680 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 14862540 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) + 23214300 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 13797360 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) + 2384640 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 6840 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) + 273960 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 4081680 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ) + 29016720 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 104388120 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 188356680 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 160803360 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 51632640 * e ^ (2:ℕ) * s * ν ^ (18:ℕ)
  - 1620 * e * s ^ (16:ℕ) * ν ^ (4:ℕ) - 26820 * e * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 380520 * e * s ^ (12:ℕ) * ν ^ (8:ℕ) + 9585720 * e * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 60548220 * e * s ^ (8:ℕ) * ν ^ (12:ℕ) + 140745420 * e * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 136136880 * e * s ^ (4:ℕ) * ν ^ (16:ℕ) + 46759680 * e * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 8040 * s ^ (15:ℕ) * ν ^ (6:ℕ) - 275640 * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 3169200 * s ^ (11:ℕ) * ν ^ (10:ℕ) - 14487600 * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 23558280 * s ^ (7:ℕ) * ν ^ (14:ℕ) - 15622680 * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 4272480 * s ^ (3:ℕ) * ν ^ (18:ℕ) - 622080 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1i7 (e s ν : ℝ) : ℝ :=
  -(884 * e ^ (5:ℕ) * s ^ (15:ℕ)) - 100696 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  - 3137432 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 37745696 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 176753524 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) - 221590760 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 204164640 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 283709952 * e ^ (5:ℕ) * s * ν ^ (14:ℕ)
  - 884 * e ^ (4:ℕ) * s ^ (16:ℕ) - 106408 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 3656456 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 52404704 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 349483636 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 1103585048 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 1564683504 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 776658240 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 14929920 * e ^ (4:ℕ) * ν ^ (16:ℕ)
  + 6904 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ) + 70400 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 5180240 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) - 110909888 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 763937512 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 2124994304 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 2441895552 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 975172608 * e ^ (3:ℕ) * s * ν ^ (16:ℕ)
  + 12058 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 525356 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 8041132 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 58363408 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 263727962 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 904194676 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 1656027408 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 795519360 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 169205760 * e ^ (2:ℕ) * ν ^ (18:ℕ)
  + 38392 * e * s ^ (15:ℕ) * ν ^ (4:ℕ) + 1789304 * e * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 26372848 * e * s ^ (11:ℕ) * ν ^ (8:ℕ) + 149579152 * e * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 343379768 * e * s ^ (7:ℕ) * ν ^ (12:ℕ) + 483474424 * e * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 687444192 * e * s ^ (3:ℕ) * ν ^ (16:ℕ) + 422392320 * e * s * ν ^ (18:ℕ)
  - 6470 * s ^ (16:ℕ) * ν ^ (4:ℕ) - 278740 * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 3955940 * s ^ (12:ℕ) * ν ^ (8:ℕ) - 21596240 * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 34939270 * s ^ (8:ℕ) * ν ^ (12:ℕ) + 73796500 * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 323939040 * s ^ (4:ℕ) * ν ^ (16:ℕ) + 238092480 * s ^ (2:ℕ) * ν ^ (18:ℕ) + 4976640 * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1i8 (e s ν : ℝ) : ℝ :=
  3324 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 136644 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 2012808 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 12811368 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 29249772 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) - 24884268 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 175166064 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 161823744 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 29859840 * e ^ (3:ℕ) * ν ^ (18:ℕ)
  + 25824 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) + 1033224 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 15411648 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ) + 107761008 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 363224832 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 558215112 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 336993696 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 48646656 * e ^ (2:ℕ) * s * ν ^ (18:ℕ)
  - 4452 * e * s ^ (16:ℕ) * ν ^ (4:ℕ) - 138972 * e * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 1320504 * e * s ^ (12:ℕ) * ν ^ (8:ℕ) - 1321944 * e * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 39585804 * e * s ^ (8:ℕ) * ν ^ (12:ℕ) + 171047604 * e * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 203943312 * e * s ^ (4:ℕ) * ν ^ (16:ℕ) + 102477312 * e * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 29859840 * e * ν ^ (20:ℕ) - 7008 * s ^ (15:ℕ) * ν ^ (6:ℕ) - 217848 * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 2314176 * s ^ (11:ℕ) * ν ^ (10:ℕ) - 8478096 * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 5827776 * s ^ (7:ℕ) * ν ^ (14:ℕ) + 74043336 * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 57237408 * s ^ (3:ℕ) * ν ^ (18:ℕ) - 4603392 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1i9 (e s ν : ℝ) : ℝ :=
  -(3384 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)) - 147024 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 2320848 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 16170048 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 44112312 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) + 1669968 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 161368704 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 159439104 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 29859840 * e ^ (2:ℕ) * ν ^ (18:ℕ)
  - 17616 * e * s ^ (15:ℕ) * ν ^ (4:ℕ) - 813696 * e * s ^ (13:ℕ) * ν ^ (6:ℕ)
  - 14009952 * e * s ^ (11:ℕ) * ν ^ (8:ℕ) - 113812032 * e * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 449882448 * e * s ^ (7:ℕ) * ν ^ (12:ℕ) - 804992448 * e * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 550761984 * e * s ^ (3:ℕ) * ν ^ (16:ℕ) - 95053824 * e * s * ν ^ (18:ℕ)
  + 3384 * s ^ (16:ℕ) * ν ^ (4:ℕ) + 147024 * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 2320848 * s ^ (12:ℕ) * ν ^ (8:ℕ) + 16170048 * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 44112312 * s ^ (8:ℕ) * ν ^ (12:ℕ) - 1669968 * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 161368704 * s ^ (4:ℕ) * ν ^ (16:ℕ) - 159439104 * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 29859840 * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1i10 (e s ν : ℝ) : ℝ :=
  221 * e ^ (4:ℕ) * s ^ (15:ℕ) + 25174 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 784358 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 9436424 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 44188381 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 55397690 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 51041160 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 70927488 * e ^ (4:ℕ) * s * ν ^ (14:ℕ)
  + 12966 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ) + 614352 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 10136724 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) + 74454936 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 259057974 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 407368392 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 228159936 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 14929920 * e ^ (3:ℕ) * ν ^ (16:ℕ)
  - 5136 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ) - 134832 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 127104 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) + 19827264 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 164415696 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 431640048 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 374554944 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 87505920 * e ^ (2:ℕ) * s * ν ^ (16:ℕ)
  - 20970 * e * s ^ (14:ℕ) * ν ^ (4:ℕ) - 602640 * e * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 5765580 * e * s ^ (10:ℕ) * ν ^ (8:ℕ) - 18893160 * e * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 11756070 * e * s ^ (6:ℕ) * ν ^ (12:ℕ) + 115174440 * e * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 84732480 * e * s ^ (2:ℕ) * ν ^ (16:ℕ) - 4976640 * e * ν ^ (18:ℕ)
  + 211 * s ^ (15:ℕ) * ν ^ (4:ℕ) - 21430 * s ^ (13:ℕ) * ν ^ (6:ℕ)
  - 480230 * s ^ (11:ℕ) * ν ^ (8:ℕ) - 2256872 * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 750707 * s ^ (7:ℕ) * ν ^ (12:ℕ) + 15179014 * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 9944712 * s ^ (3:ℕ) * ν ^ (16:ℕ) - 2685312 * s * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1i11 (e s ν : ℝ) : ℝ :=
  -(442 * e ^ (3:ℕ) * s ^ (15:ℕ)) - 50348 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  - 1568716 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 18872848 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 88376762 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) - 110795380 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 102082320 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 141854976 * e ^ (3:ℕ) * s * ν ^ (14:ℕ)
  - 9588 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ) - 542256 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  - 11054712 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) - 103845648 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 462201972 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 874233696 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 530238528 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 24883200 * e ^ (2:ℕ) * ν ^ (16:ℕ)
  + 5146 * e * s ^ (15:ℕ) * ν ^ (2:ℕ) + 181436 * e * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 1391692 * e * s ^ (11:ℕ) * ν ^ (6:ℕ) - 8133968 * e * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 120978022 * e * s ^ (7:ℕ) * ν ^ (10:ℕ) - 391421372 * e * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 435540816 * e * s ^ (3:ℕ) * ν ^ (14:ℕ) - 155748096 * e * s * ν ^ (16:ℕ)
  + 16344 * s ^ (14:ℕ) * ν ^ (4:ℕ) + 686448 * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 9218736 * s ^ (10:ℕ) * ν ^ (8:ℕ) + 45064224 * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 55913976 * s ^ (6:ℕ) * ν ^ (12:ℕ) - 59496912 * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 73918656 * s ^ (2:ℕ) * ν ^ (16:ℕ) + 4976640 * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1i12 (e s ν : ℝ) : ℝ :=
  221 * e ^ (2:ℕ) * s ^ (15:ℕ) + 25174 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 784358 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 9436424 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 44188381 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 55397690 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 51041160 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 70927488 * e ^ (2:ℕ) * s * ν ^ (14:ℕ)
  - 3378 * e * s ^ (14:ℕ) * ν ^ (2:ℕ) - 72096 * e * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 917988 * e * s ^ (10:ℕ) * ν ^ (6:ℕ) + 29390712 * e * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 203143998 * e * s ^ (6:ℕ) * ν ^ (10:ℕ) + 466865304 * e * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 302078592 * e * s ^ (2:ℕ) * ν ^ (14:ℕ) + 9953280 * e * ν ^ (16:ℕ)
  - 221 * s ^ (15:ℕ) * ν ^ (2:ℕ) - 25174 * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 784358 * s ^ (11:ℕ) * ν ^ (6:ℕ) - 9436424 * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 44188381 * s ^ (7:ℕ) * ν ^ (10:ℕ) - 55397690 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 51041160 * s ^ (3:ℕ) * ν ^ (14:ℕ) + 70927488 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1r0 (e s ν : ℝ) : ℝ :=
  439200 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (7:ℕ) + 15877440 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (9:ℕ)
  + 195068160 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (11:ℕ)
  + 950523840 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (13:ℕ)
  + 1644858720 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (15:ℕ)
  + 2261410560 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (17:ℕ)
  + 4940766720 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (19:ℕ)
  + 5344911360 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (21:ℕ) + 122400 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (7:ℕ)
  + 3297600 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (9:ℕ) + 15382080 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (11:ℕ)
  - 166043520 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (13:ℕ)
  - 987688800 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (15:ℕ)
  + 2775862080 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (17:ℕ)
  + 14093061120 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (19:ℕ)
  + 12000752640 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (21:ℕ) - 5673369600 * e ^ (3:ℕ) * s * ν ^ (23:ℕ)
  + 1447200 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (9:ℕ) + 53101440 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (11:ℕ)
  + 669470400 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (13:ℕ)
  + 3406907520 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (15:ℕ)
  + 5873398560 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (17:ℕ)
  + 453530880 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (19:ℕ)
  - 16694760960 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (21:ℕ)
  - 24813527040 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (23:ℕ) + 214560 * e * s ^ (17:ℕ) * ν ^ (9:ℕ)
  + 5048640 * e * s ^ (15:ℕ) * ν ^ (11:ℕ) - 3510720 * e * s ^ (13:ℕ) * ν ^ (13:ℕ)
  - 772364160 * e * s ^ (11:ℕ) * ν ^ (15:ℕ) - 5485649760 * e * s ^ (9:ℕ) * ν ^ (17:ℕ)
  - 10981045440 * e * s ^ (7:ℕ) * ν ^ (19:ℕ) - 11086341120 * e * s ^ (5:ℕ) * ν ^ (21:ℕ)
  - 5244963840 * e * s ^ (3:ℕ) * ν ^ (23:ℕ) + 6748323840 * e * s * ν ^ (25:ℕ)
  + 1307520 * s ^ (16:ℕ) * ν ^ (11:ℕ) + 44596800 * s ^ (14:ℕ) * ν ^ (13:ℕ)
  + 479332800 * s ^ (12:ℕ) * ν ^ (15:ℕ) + 1466124480 * s ^ (10:ℕ) * ν ^ (17:ℕ)
  - 3106912320 * s ^ (8:ℕ) * ν ^ (19:ℕ) - 14239987200 * s ^ (6:ℕ) * ν ^ (21:ℕ)
  - 14343091200 * s ^ (4:ℕ) * ν ^ (23:ℕ) - 2448506880 * s ^ (2:ℕ) * ν ^ (25:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1r1 (e s ν : ℝ) : ℝ :=
  6756 * e ^ (8:ℕ) * s ^ (14:ℕ) * ν + 144192 * e ^ (8:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  - 1835976 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) - 58781424 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 406287996 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) - 933730608 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 604157184 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) - 19906560 * e ^ (8:ℕ) * ν ^ (15:ℕ)
  + 19984 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν + 603584 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ)
  + 1665568 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) - 81208832 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 753303088 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 2177281088 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 2216974464 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) - 710705664 * e ^ (7:ℕ) * s * ν ^ (15:ℕ)
  + 19700 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν + 858853 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 12882536 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) + 83490662 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 256164328 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ) + 496268477 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 738939396 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 208415808 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) - 218972160 * e ^ (6:ℕ) * ν ^ (17:ℕ)
  + 6472 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν + 458104 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  + 12104876 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) + 148584048 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 895028080 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 2796907592 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 5041772924 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 5155214256 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 2152251648 * e ^ (5:ℕ) * s * ν ^ (17:ℕ)
  + 27637 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ) + 1367021 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ)
  + 19601062 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ) + 98109850 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 199550225 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  + 889753417 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 3143837796 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  + 3428834112 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) + 1055047680 * e ^ (4:ℕ) * ν ^ (19:ℕ)
  - 31006 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) - 1348624 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 22505036 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) - 189190200 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 919722718 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  - 2619551048 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 4013490152 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 3302893728 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) - 1157234688 * e ^ (3:ℕ) * s * ν ^ (19:ℕ)
  + 38432 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ) + 1832323 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ)
  + 24159056 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ) + 81917498 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  - 280695668 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  - 1805222245 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 3314464740 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 2506406976 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) - 656916480 * e ^ (2:ℕ) * ν ^ (21:ℕ)
  - 1622 * e * s ^ (17:ℕ) * ν ^ (5:ℕ) + 12968 * e * s ^ (15:ℕ) * ν ^ (7:ℕ)
  + 1829800 * e * s ^ (13:ℕ) * ν ^ (9:ℕ) + 33541624 * e * s ^ (11:ℕ) * ν ^ (11:ℕ)
  + 242714690 * e * s ^ (9:ℕ) * ν ^ (13:ℕ) + 815703328 * e * s ^ (7:ℕ) * ν ^ (15:ℕ)
  + 1113988188 * e * s ^ (5:ℕ) * ν ^ (17:ℕ) - 29261520 * e * s ^ (3:ℕ) * ν ^ (19:ℕ)
  - 538534656 * e * s * ν ^ (21:ℕ) + 399 * s ^ (16:ℕ) * ν ^ (7:ℕ)
  + 182103 * s ^ (14:ℕ) * ν ^ (9:ℕ) + 1784946 * s ^ (12:ℕ) * ν ^ (11:ℕ)
  - 13036146 * s ^ (10:ℕ) * ν ^ (13:ℕ) - 175451709 * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 434670837 * s ^ (6:ℕ) * ν ^ (17:ℕ) - 386377236 * s ^ (4:ℕ) * ν ^ (19:ℕ)
  - 112518720 * s ^ (2:ℕ) * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1r2 (e s ν : ℝ) : ℝ :=
  1800 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ) + 2520 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ)
  - 1368720 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ) - 21793680 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  - 121244760 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 259101000 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 234796320 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) - 76515840 * e ^ (5:ℕ) * s * ν ^ (17:ℕ)
  + 2280 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ) + 22200 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ)
  - 1104720 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ) - 20924880 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 129156600 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  - 318872040 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 328332960 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 118817280 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) + 480 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ)
  + 52800 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ) + 1509600 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ)
  + 18013440 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ) + 104652960 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 323872320 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 585228960 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 536077440 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) + 186624000 * e ^ (3:ℕ) * s * ν ^ (19:ℕ)
  + 29880 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ) + 1138680 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ)
  + 15924240 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 106406640 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 374581080 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 727625880 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 684136800 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 239500800 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) - 8640 * e * s ^ (17:ℕ) * ν ^ (5:ℕ)
  - 332520 * e * s ^ (15:ℕ) * ν ^ (7:ℕ) - 4783800 * e * s ^ (13:ℕ) * ν ^ (9:ℕ)
  - 33923760 * e * s ^ (11:ℕ) * ν ^ (11:ℕ) - 129508080 * e * s ^ (9:ℕ) * ν ^ (13:ℕ)
  - 272595720 * e * s ^ (7:ℕ) * ν ^ (15:ℕ) - 385462680 * e * s ^ (5:ℕ) * ν ^ (17:ℕ)
  - 327996000 * e * s ^ (3:ℕ) * ν ^ (19:ℕ) - 115084800 * e * s * ν ^ (21:ℕ)
  - 11760 * s ^ (16:ℕ) * ν ^ (7:ℕ) - 514560 * s ^ (14:ℕ) * ν ^ (9:ℕ)
  - 8697120 * s ^ (12:ℕ) * ν ^ (11:ℕ) - 72438720 * s ^ (10:ℕ) * ν ^ (13:ℕ)
  - 303642480 * s ^ (8:ℕ) * ν ^ (15:ℕ) - 576530880 * s ^ (6:ℕ) * ν ^ (17:ℕ)
  - 491408640 * s ^ (4:ℕ) * ν ^ (19:ℕ) - 154275840 * s ^ (2:ℕ) * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1r3 (e s ν : ℝ) : ℝ :=
  -(18816 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)) - 815376 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ)
  - 13097472 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ) - 99282912 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  - 369052608 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 632258448 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 394231104 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) - 44043264 * e ^ (5:ℕ) * s * ν ^ (17:ℕ)
  - 3516 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ) - 217236 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ)
  - 4842312 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ) - 52471752 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 297799788 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  - 866833188 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 1196427024 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 698989824 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) - 119439360 * e ^ (4:ℕ) * ν ^ (19:ℕ)
  + 15300 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) + 709692 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 12622152 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) + 110678424 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 507583284 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 1189152876 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 1303757376 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 637651008 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) + 114213888 * e ^ (3:ℕ) * s * ν ^ (19:ℕ)
  + 10176 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ) + 377976 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ)
  + 6565632 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ) + 66599952 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 392419488 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 1245114168 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 1956822624 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 1402043904 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) + 358318080 * e ^ (2:ℕ) * ν ^ (21:ℕ)
  - 9756 * e * s ^ (17:ℕ) * ν ^ (5:ℕ) - 373092 * e * s ^ (15:ℕ) * ν ^ (7:ℕ)
  - 5980008 * e * s ^ (13:ℕ) * ν ^ (9:ℕ) - 51676584 * e * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 254238540 * e * s ^ (9:ℕ) * ν ^ (13:ℕ) - 690039156 * e * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 978484272 * e * s ^ (5:ℕ) * ν ^ (17:ℕ) - 728535168 * e * s ^ (3:ℕ) * ν ^ (19:ℕ)
  - 231911424 * e * s * ν ^ (21:ℕ) - 12228 * s ^ (16:ℕ) * ν ^ (7:ℕ)
  - 407028 * s ^ (14:ℕ) * ν ^ (9:ℕ) - 5474616 * s ^ (12:ℕ) * ν ^ (11:ℕ)
  - 37450536 * s ^ (10:ℕ) * ν ^ (13:ℕ) - 131436084 * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 195278244 * s ^ (6:ℕ) * ν ^ (17:ℕ) - 21501072 * s ^ (4:ℕ) * ν ^ (19:ℕ)
  + 74711808 * s ^ (2:ℕ) * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1r4 (e s ν : ℝ) : ℝ :=
  4320 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ) + 177120 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ)
  + 2687040 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ) + 19016640 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 65028960 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ) + 105291360 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 79159680 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ) + 22394880 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ)
  - 2880 * e * s ^ (17:ℕ) * ν ^ (5:ℕ) - 112320 * e * s ^ (15:ℕ) * ν ^ (7:ℕ)
  - 1555200 * e * s ^ (13:ℕ) * ν ^ (9:ℕ) - 9095040 * e * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 17997120 * e * s ^ (9:ℕ) * ν ^ (13:ℕ) + 16511040 * e * s ^ (7:ℕ) * ν ^ (15:ℕ)
  + 87615360 * e * s ^ (5:ℕ) * ν ^ (17:ℕ) + 90616320 * e * s ^ (3:ℕ) * ν ^ (19:ℕ)
  + 29859840 * e * s * ν ^ (21:ℕ) - 4320 * s ^ (16:ℕ) * ν ^ (7:ℕ)
  - 177120 * s ^ (14:ℕ) * ν ^ (9:ℕ) - 2687040 * s ^ (12:ℕ) * ν ^ (11:ℕ)
  - 19016640 * s ^ (10:ℕ) * ν ^ (13:ℕ) - 65028960 * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 105291360 * s ^ (6:ℕ) * ν ^ (17:ℕ) - 79159680 * s ^ (4:ℕ) * ν ^ (19:ℕ)
  - 22394880 * s ^ (2:ℕ) * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1r5 (e s ν : ℝ) : ℝ :=
  6756 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν + 144192 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  - 1835976 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) - 58781424 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 406287996 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) - 933730608 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 604157184 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) - 19906560 * e ^ (6:ℕ) * ν ^ (15:ℕ)
  + 15580 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν + 533576 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ)
  + 3793192 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) - 29865536 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 409252804 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 1369266536 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 1646110368 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) - 652955904 * e ^ (5:ℕ) * s * ν ^ (15:ℕ)
  + 8824 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν + 498602 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 10309264 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) + 99325420 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 460478720 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ) + 969358714 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 836708232 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 158696064 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) - 79626240 * e ^ (4:ℕ) * ν ^ (17:ℕ)
  + 84988 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ) + 3795824 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ)
  + 58423048 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ) + 391753360 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 1270796060 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 2302296928 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 2516445504 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 1147903488 * e ^ (3:ℕ) * s * ν ^ (17:ℕ)
  - 20540 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ) - 750736 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ)
  - 10033352 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ) - 60655184 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 162335836 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ) - 52809344 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 490637568 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  + 452369664 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) + 19906560 * e ^ (2:ℕ) * ν ^ (19:ℕ)
  - 13248 * e * s ^ (15:ℕ) * ν ^ (5:ℕ) - 193176 * e * s ^ (13:ℕ) * ν ^ (7:ℕ)
  - 3092832 * e * s ^ (11:ℕ) * ν ^ (9:ℕ) - 66923568 * e * s ^ (9:ℕ) * ν ^ (11:ℕ)
  - 501725952 * e * s ^ (7:ℕ) * ν ^ (13:ℕ) - 1203691896 * e * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 728340768 * e * s ^ (3:ℕ) * ν ^ (17:ℕ) + 37635840 * e * s * ν ^ (19:ℕ)
  - 660 * s ^ (16:ℕ) * ν ^ (5:ℕ) - 62934 * s ^ (14:ℕ) * ν ^ (7:ℕ)
  - 1097688 * s ^ (12:ℕ) * ν ^ (9:ℕ) - 5881476 * s ^ (10:ℕ) * ν ^ (11:ℕ)
  - 13108524 * s ^ (8:ℕ) * ν ^ (13:ℕ) - 27924726 * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 28713528 * s ^ (4:ℕ) * ν ^ (17:ℕ) - 9051264 * s ^ (2:ℕ) * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1r6 (e s ν : ℝ) : ℝ :=
  600 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ) + 840 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ)
  - 456240 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ) - 7264560 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  - 40414920 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ) - 86367000 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 78265440 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) - 25505280 * e ^ (3:ℕ) * s * ν ^ (17:ℕ)
  + 900 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ) + 28980 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ)
  + 271800 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ) + 245160 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 7980300 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ) - 35551260 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 47372400 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ) - 19802880 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ)
  + 15480 * e * s ^ (15:ℕ) * ν ^ (5:ℕ) + 550440 * e * s ^ (13:ℕ) * ν ^ (7:ℕ)
  + 6794640 * e * s ^ (11:ℕ) * ν ^ (9:ℕ) + 36239760 * e * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 87531480 * e * s ^ (7:ℕ) * ν ^ (13:ℕ) + 117612360 * e * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 86810400 * e * s ^ (3:ℕ) * ν ^ (17:ℕ) + 26749440 * e * s * ν ^ (19:ℕ)
  - 780 * s ^ (16:ℕ) * ν ^ (5:ℕ) - 8220 * s ^ (14:ℕ) * ν ^ (7:ℕ) + 344280 * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 6472200 * s ^ (10:ℕ) * ν ^ (11:ℕ) + 37705380 * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 81979860 * s ^ (6:ℕ) * ν ^ (15:ℕ) + 74967120 * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 24572160 * s ^ (2:ℕ) * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1r7 (e s ν : ℝ) : ℝ :=
  -(6756 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν) - 144192 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  + 1835976 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) + 58781424 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 406287996 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) + 933730608 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 604157184 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) + 19906560 * e ^ (5:ℕ) * ν ^ (15:ℕ)
  - 10876 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν - 402488 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ)
  - 3970216 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) + 2858720 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 199898020 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ) + 867049784 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  + 1312651872 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) + 639062784 * e ^ (4:ℕ) * s * ν ^ (15:ℕ)
  - 4120 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν - 296432 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 7815664 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) - 93318688 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 521056952 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  - 1331797168 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 1469547264 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 473478912 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 99532800 * e ^ (3:ℕ) * ν ^ (17:ℕ)
  - 28382 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ) - 1342288 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ)
  - 21053636 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ) - 141072728 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  - 475916302 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 1141152200 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 1891673280 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) - 1105104384 * e ^ (2:ℕ) * s * ν ^ (17:ℕ)
  + 15292 * e * s ^ (16:ℕ) * ν ^ (3:ℕ) + 620828 * e * s ^ (14:ℕ) * ν ^ (5:ℕ)
  + 7982056 * e * s ^ (12:ℕ) * ν ^ (7:ℕ) + 37209688 * e * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 68312492 * e * s ^ (8:ℕ) * ν ^ (11:ℕ) + 195898060 * e * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 493494000 * e * s ^ (4:ℕ) * ν ^ (15:ℕ) + 256449024 * e * s ^ (2:ℕ) * ν ^ (17:ℕ)
  - 79626240 * e * ν ^ (19:ℕ) + 13098 * s ^ (15:ℕ) * ν ^ (5:ℕ) + 678408 * s ^ (13:ℕ) * ν ^ (7:ℕ)
  + 11332236 * s ^ (11:ℕ) * ν ^ (9:ℕ) + 78811896 * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 254749434 * s ^ (7:ℕ) * ν ^ (13:ℕ) + 378675984 * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 129179232 * s ^ (3:ℕ) * ν ^ (17:ℕ) - 62892288 * s * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1r8 (e s ν : ℝ) : ℝ :=
  -(9408 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)) - 407688 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ)
  - 6548736 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ) - 49641456 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  - 184526304 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 316129224 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 197115552 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) - 22021632 * e ^ (3:ℕ) * s * ν ^ (17:ℕ)
  + 7212 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ) + 274452 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ)
  + 3679464 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ) + 19878024 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 24081756 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ) - 122850204 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 364720752 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 293974272 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) - 59719680 * e ^ (2:ℕ) * ν ^ (19:ℕ)
  + 23424 * e * s ^ (15:ℕ) * ν ^ (5:ℕ) + 843384 * e * s ^ (13:ℕ) * ν ^ (7:ℕ)
  + 11177088 * e * s ^ (11:ℕ) * ν ^ (9:ℕ) + 66597648 * e * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 172870752 * e * s ^ (7:ℕ) * ν ^ (13:ℕ) + 168042552 * e * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 82640736 * e * s ^ (3:ℕ) * ν ^ (17:ℕ) + 31228416 * e * s * ν ^ (19:ℕ)
  - 564 * s ^ (16:ℕ) * ν ^ (5:ℕ) - 1164 * s ^ (14:ℕ) * ν ^ (7:ℕ) + 346152 * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 5744712 * s ^ (10:ℕ) * ν ^ (11:ℕ) + 34417788 * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 73081668 * s ^ (6:ℕ) * ν ^ (15:ℕ) + 14388624 * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 29673216 * s ^ (2:ℕ) * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1r9 (e s ν : ℝ) : ℝ :=
  8808 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ) + 406848 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ)
  + 7004976 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ) + 56906016 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 224941224 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 402496224 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 275380992 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 47526912 * e ^ (2:ℕ) * s * ν ^ (17:ℕ)
  - 6768 * e * s ^ (16:ℕ) * ν ^ (3:ℕ) - 294048 * e * s ^ (14:ℕ) * ν ^ (5:ℕ)
  - 4641696 * e * s ^ (12:ℕ) * ν ^ (7:ℕ) - 32340096 * e * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 88224624 * e * s ^ (8:ℕ) * ν ^ (11:ℕ) + 3339936 * e * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 322737408 * e * s ^ (4:ℕ) * ν ^ (15:ℕ) + 318878208 * e * s ^ (2:ℕ) * ν ^ (17:ℕ)
  + 59719680 * e * ν ^ (19:ℕ) - 8808 * s ^ (15:ℕ) * ν ^ (5:ℕ) - 406848 * s ^ (13:ℕ) * ν ^ (7:ℕ)
  - 7004976 * s ^ (11:ℕ) * ν ^ (9:ℕ) - 56906016 * s ^ (9:ℕ) * ν ^ (11:ℕ)
  - 224941224 * s ^ (7:ℕ) * ν ^ (13:ℕ) - 402496224 * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 275380992 * s ^ (3:ℕ) * ν ^ (17:ℕ) - 47526912 * s * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1r10 (e s ν : ℝ) : ℝ :=
  1689 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν + 36048 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  - 458994 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) - 14695356 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 101571999 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) - 233432652 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 151039296 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) - 4976640 * e ^ (4:ℕ) * ν ^ (15:ℕ)
  + 2794 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν + 115892 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ)
  + 1480204 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) + 5369440 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 16300630 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ) - 140312996 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 268811568 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) - 148801536 * e ^ (3:ℕ) * s * ν ^ (15:ℕ)
  + 33312 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ) + 1294944 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ)
  + 17169888 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ) + 91738272 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  + 179564928 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ) + 86600064 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 2204928 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 14929920 * e ^ (2:ℕ) * ν ^ (17:ℕ)
  - 2774 * e * s ^ (15:ℕ) * ν ^ (3:ℕ) - 22684 * e * s ^ (13:ℕ) * ν ^ (5:ℕ)
  + 1048972 * e * s ^ (11:ℕ) * ν ^ (7:ℕ) + 18017152 * e * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 103175978 * e * s ^ (7:ℕ) * ν ^ (11:ℕ) + 220750348 * e * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 146839824 * e * s ^ (3:ℕ) * ν ^ (15:ℕ) + 12317184 * e * s * ν ^ (17:ℕ)
  - 2313 * s ^ (14:ℕ) * ν ^ (5:ℕ) + 41904 * s ^ (12:ℕ) * ν ^ (7:ℕ)
  + 1726578 * s ^ (10:ℕ) * ν ^ (9:ℕ) + 13085532 * s ^ (8:ℕ) * ν ^ (11:ℕ)
  + 33835023 * s ^ (6:ℕ) * ν ^ (13:ℕ) + 27838764 * s ^ (4:ℕ) * ν ^ (15:ℕ)
  + 5406912 * s ^ (2:ℕ) * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1r11 (e s ν : ℝ) : ℝ :=
  -(3378 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν) - 72096 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  + 917988 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) + 29390712 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 203143998 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) + 466865304 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 302078592 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) + 9953280 * e ^ (3:ℕ) * ν ^ (15:ℕ)
  - 3236 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν - 166240 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ)
  - 3048920 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) - 24242288 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 72076132 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ) + 29517616 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  + 370893888 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) + 290656512 * e ^ (2:ℕ) * s * ν ^ (15:ℕ)
  - 29310 * e * s ^ (14:ℕ) * ν ^ (3:ℕ) - 1300800 * e * s ^ (12:ℕ) * ν ^ (5:ℕ)
  - 19355460 * e * s ^ (10:ℕ) * ν ^ (7:ℕ) - 119519160 * e * s ^ (8:ℕ) * ν ^ (9:ℕ)
  - 314971950 * e * s ^ (6:ℕ) * ν ^ (11:ℕ) - 347871480 * e * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 154241280 * e * s ^ (2:ℕ) * ν ^ (15:ℕ) - 19906560 * e * ν ^ (17:ℕ)
  + 2352 * s ^ (15:ℕ) * ν ^ (3:ℕ) + 65544 * s ^ (13:ℕ) * ν ^ (5:ℕ)
  - 88512 * s ^ (11:ℕ) * ν ^ (7:ℕ) - 13503408 * s ^ (9:ℕ) * ν ^ (9:ℕ)
  - 104677392 * s ^ (7:ℕ) * ν ^ (11:ℕ) - 251108376 * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 166729248 * s ^ (3:ℕ) * ν ^ (15:ℕ) - 6946560 * s * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3u1r12 (e s ν : ℝ) : ℝ :=
  1689 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν + 36048 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  - 458994 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) - 14695356 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 101571999 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) - 233432652 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 151039296 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) - 4976640 * e ^ (2:ℕ) * ν ^ (15:ℕ)
  + 442 * e * s ^ (15:ℕ) * ν + 50348 * e * s ^ (13:ℕ) * ν ^ (3:ℕ)
  + 1568716 * e * s ^ (11:ℕ) * ν ^ (5:ℕ) + 18872848 * e * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 88376762 * e * s ^ (7:ℕ) * ν ^ (9:ℕ) + 110795380 * e * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 102082320 * e * s ^ (3:ℕ) * ν ^ (13:ℕ) - 141854976 * e * s * ν ^ (15:ℕ)
  - 1689 * s ^ (14:ℕ) * ν ^ (3:ℕ) - 36048 * s ^ (12:ℕ) * ν ^ (5:ℕ)
  + 458994 * s ^ (10:ℕ) * ν ^ (7:ℕ) + 14695356 * s ^ (8:ℕ) * ν ^ (9:ℕ)
  + 101571999 * s ^ (6:ℕ) * ν ^ (11:ℕ) + 233432652 * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 151039296 * s ^ (2:ℕ) * ν ^ (15:ℕ) + 4976640 * ν ^ (17:ℕ)
/-- Real part of the numerator of `b3_1`. -/
def qb3_1R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pb3u1r0 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k ^ (2:ℕ) * V
  + pb3u1r1 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pb3u1r2 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ * β₂ * V ^ (3:ℕ)
  + pb3u1r3 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * β * γ₂ * V ^ (3:ℕ)
  + pb3u1r4 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ * V ^ (3:ℕ)
  + pb3u1r5 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pb3u1r6 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * α₂ * V ^ (3:ℕ)
  + pb3u1r7 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pb3u1r8 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * α * γ₂ * V ^ (3:ℕ)
  + pb3u1r9 e s ν * w ^ (5:ℕ) * c ^ (5:ℕ) * γ * γ₂ * V ^ (3:ℕ)
  + pb3u1r10 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pb3u1r11 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pb3u1r12 e s ν * w ^ (6:ℕ) * c ^ (6:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ)
/-- Imaginary part of the numerator of `b3_1`. -/
def qb3_1I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pb3u1i0 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k ^ (2:ℕ) * V
  + pb3u1i1 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pb3u1i2 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ * β₂ * V ^ (3:ℕ)
  + pb3u1i3 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * β * γ₂ * V ^ (3:ℕ)
  + pb3u1i4 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ * V ^ (3:ℕ)
  + pb3u1i5 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pb3u1i6 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * α₂ * V ^ (3:ℕ)
  + pb3u1i7 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pb3u1i8 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * α * γ₂ * V ^ (3:ℕ)
  + pb3u1i9 e s ν * w ^ (5:ℕ) * c ^ (5:ℕ) * γ * γ₂ * V ^ (3:ℕ)
  + pb3u1i10 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pb3u1i11 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pb3u1i12 e s ν * w ^ (6:ℕ) * c ^ (6:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ)
/-- Denominator of `b3_1`. -/
def qb3_1D (_w _c e s ν : ℝ) : ℝ := 1244160 * ν ^ (11:ℕ) * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) ^
    (3:ℕ) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * (fEN e ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c0 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1i0 e s ν =
      pu2r0 e s ν * pmb32i0 e s ν - pu2i0 e s ν * pmb32r0 e s ν) := by
  simp only [fS1, pb3u1i0, pmb32i0, pmb32r0, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c1 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1i1 e s ν =
      pu2r0 e s ν * pmb32i1 e s ν - pu2i0 e s ν * pmb32r1 e s ν) := by
  simp only [fS1, pb3u1i1, pmb32i1, pmb32r1, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c2 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1i2 e s ν =
      pu2r0 e s ν * pmb32i2 e s ν - pu2i0 e s ν * pmb32r2 e s ν) := by
  simp only [fS1, pb3u1i2, pmb32i2, pmb32r2, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c3 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1i3 e s ν =
      pu2r0 e s ν * pmb32i3 e s ν - pu2i0 e s ν * pmb32r3 e s ν) := by
  simp only [fS1, pb3u1i3, pmb32i3, pmb32r3, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c4 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1i4 e s ν =
      -(pu2r0 e s ν * pmb31i10 e s ν) + pu2i0 e s ν * pmb31r10 e s ν) := by
  simp only [fS1, pb3u1i4, pmb31i10, pmb31r10, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c5 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1i5 e s ν =
      pu2r0 e s ν * pmb32i5 e s ν - pu2i0 e s ν * pmb32r5 e s ν) := by
  simp only [fS1, pb3u1i5, pmb32i5, pmb32r5, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c6 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1i6 e s ν =
      pu2r0 e s ν * pmb32i6 e s ν - pu2i0 e s ν * pmb32r6 e s ν) := by
  simp only [fS1, pb3u1i6, pmb32i6, pmb32r6, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c7 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1i7 e s ν =
      pu2r0 e s ν * pmb32i7 e s ν - pu2i0 e s ν * pmb32r7 e s ν) := by
  simp only [fS1, pb3u1i7, pmb32i7, pmb32r7, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c8 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1i8 e s ν =
      pu2r0 e s ν * pmb32i8 e s ν - pu2i0 e s ν * pmb32r8 e s ν) := by
  simp only [fS1, pb3u1i8, pmb32i8, pmb32r8, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c9 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1i9 e s ν =
      pu2r0 e s ν * pmb32i9 e s ν - pu2i0 e s ν * pmb32r9 e s ν) := by
  simp only [fS1, pb3u1i9, pmb32i9, pmb32r9, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c10 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1i10 e s ν =
      pu2r0 e s ν * pmb31i19 e s ν - pu2i0 e s ν * pmb31r19 e s ν) := by
  simp only [fS1, pb3u1i10, pmb31i19, pmb31r19, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c11 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1i11 e s ν =
      pu2r0 e s ν * pmb31i20 e s ν - pu2i0 e s ν * pmb31r20 e s ν) := by
  simp only [fS1, pb3u1i11, pmb31i20, pmb31r20, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c12 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1i12 e s ν =
      pu2r0 e s ν * pmb31i21 e s ν - pu2i0 e s ν * pmb31r21 e s ν) := by
  simp only [fS1, pb3u1i12, pmb31i21, pmb31r21, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c13 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1r0 e s ν =
      pu2r0 e s ν * pmb32r0 e s ν + pu2i0 e s ν * pmb32i0 e s ν) := by
  simp only [fS1, pb3u1r0, pmb32i0, pmb32r0, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c14 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1r1 e s ν =
      pu2r0 e s ν * pmb32r1 e s ν + pu2i0 e s ν * pmb32i1 e s ν) := by
  simp only [fS1, pb3u1r1, pmb32i1, pmb32r1, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c15 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1r2 e s ν =
      pu2r0 e s ν * pmb32r2 e s ν + pu2i0 e s ν * pmb32i2 e s ν) := by
  simp only [fS1, pb3u1r2, pmb32i2, pmb32r2, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c16 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1r3 e s ν =
      pu2r0 e s ν * pmb32r3 e s ν + pu2i0 e s ν * pmb32i3 e s ν) := by
  simp only [fS1, pb3u1r3, pmb32i3, pmb32r3, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c17 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1r4 e s ν =
      -(pu2r0 e s ν * pmb31r10 e s ν) - pu2i0 e s ν * pmb31i10 e s ν) := by
  simp only [fS1, pb3u1r4, pmb31i10, pmb31r10, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c18 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1r5 e s ν =
      pu2r0 e s ν * pmb32r5 e s ν + pu2i0 e s ν * pmb32i5 e s ν) := by
  simp only [fS1, pb3u1r5, pmb32i5, pmb32r5, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c19 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1r6 e s ν =
      pu2r0 e s ν * pmb32r6 e s ν + pu2i0 e s ν * pmb32i6 e s ν) := by
  simp only [fS1, pb3u1r6, pmb32i6, pmb32r6, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c20 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1r7 e s ν =
      pu2r0 e s ν * pmb32r7 e s ν + pu2i0 e s ν * pmb32i7 e s ν) := by
  simp only [fS1, pb3u1r7, pmb32i7, pmb32r7, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c21 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1r8 e s ν =
      pu2r0 e s ν * pmb32r8 e s ν + pu2i0 e s ν * pmb32i8 e s ν) := by
  simp only [fS1, pb3u1r8, pmb32i8, pmb32r8, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c22 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1r9 e s ν =
      pu2r0 e s ν * pmb32r9 e s ν + pu2i0 e s ν * pmb32i9 e s ν) := by
  simp only [fS1, pb3u1r9, pmb32i9, pmb32r9, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c23 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1r10 e s ν =
      pu2r0 e s ν * pmb31r19 e s ν + pu2i0 e s ν * pmb31i19 e s ν) := by
  simp only [fS1, pb3u1r10, pmb31i19, pmb31r19, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c24 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1r11 e s ν =
      pu2r0 e s ν * pmb31r20 e s ν + pu2i0 e s ν * pmb31i20 e s ν) := by
  simp only [fS1, pb3u1r11, pmb31i20, pmb31r20, pu2i0, pu2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ib3u1c25 (e s ν : ℝ) :
    ((fS1 s ν) * pb3u1r12 e s ν =
      pu2r0 e s ν * pmb31r21 e s ν + pu2i0 e s ν * pmb31i21 e s ν) := by
  simp only [fS1, pb3u1r12, pmb31i21, pmb31r21, pu2i0, pu2r0]; poly_rfl
/-- The real part of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ab3u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qb3_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν)) =
      qu2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmb32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qu2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmb32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hib3u1c13_0 := ib3u1c13 e s ν
  have hib3u1c14_0 := ib3u1c14 e s ν
  have hib3u1c15_0 := ib3u1c15 e s ν
  have hib3u1c16_0 := ib3u1c16 e s ν
  have hib3u1c17_0 := ib3u1c17 e s ν
  have hib3u1c18_0 := ib3u1c18 e s ν
  have hib3u1c19_0 := ib3u1c19 e s ν
  have hib3u1c20_0 := ib3u1c20 e s ν
  have hib3u1c21_0 := ib3u1c21 e s ν
  have hib3u1c22_0 := ib3u1c22 e s ν
  have hib3u1c23_0 := ib3u1c23 e s ν
  have hib3u1c24_0 := ib3u1c24 e s ν
  have hib3u1c25_0 := ib3u1c25 e s ν
  simp only [qb3_1R, qmb32I, qmb32R, qu2I, qu2R]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k ^ (2:ℕ) * V * hib3u1c13_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * hib3u1c14_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ * β₂ * V ^ (3:ℕ) * hib3u1c15_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * β * γ₂ * V ^ (3:ℕ) * hib3u1c16_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ * V ^ (3:ℕ) * hib3u1c17_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * γ * V ^ (3:ℕ) * hib3u1c18_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * α₂ * V ^ (3:ℕ) * hib3u1c19_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * hib3u1c20_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * α * γ₂ * V ^ (3:ℕ) * hib3u1c21_0
    + w ^ (5:ℕ) * c ^ (5:ℕ) * γ * γ₂ * V ^ (3:ℕ) * hib3u1c22_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * hib3u1c23_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * hib3u1c24_0
    + w ^ (6:ℕ) * c ^ (6:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ) * hib3u1c25_0
/-- The imaginary part of the step `b3_1`. -/
@[tmio M, powerlib_domain] private theorem ab3u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qb3_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν)) =
      qu2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmb32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qu2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmb32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hib3u1c0_0 := ib3u1c0 e s ν
  have hib3u1c1_0 := ib3u1c1 e s ν
  have hib3u1c2_0 := ib3u1c2 e s ν
  have hib3u1c3_0 := ib3u1c3 e s ν
  have hib3u1c4_0 := ib3u1c4 e s ν
  have hib3u1c5_0 := ib3u1c5 e s ν
  have hib3u1c6_0 := ib3u1c6 e s ν
  have hib3u1c7_0 := ib3u1c7 e s ν
  have hib3u1c8_0 := ib3u1c8 e s ν
  have hib3u1c9_0 := ib3u1c9 e s ν
  have hib3u1c10_0 := ib3u1c10 e s ν
  have hib3u1c11_0 := ib3u1c11 e s ν
  have hib3u1c12_0 := ib3u1c12 e s ν
  simp only [qb3_1I, qmb32I, qmb32R, qu2I, qu2R]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k ^ (2:ℕ) * V * hib3u1c0_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * hib3u1c1_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ * β₂ * V ^ (3:ℕ) * hib3u1c2_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * β * γ₂ * V ^ (3:ℕ) * hib3u1c3_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ * V ^ (3:ℕ) * hib3u1c4_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * γ * V ^ (3:ℕ) * hib3u1c5_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * α₂ * V ^ (3:ℕ) * hib3u1c6_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * hib3u1c7_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * α * γ₂ * V ^ (3:ℕ) * hib3u1c8_0
    + w ^ (5:ℕ) * c ^ (5:ℕ) * γ * γ₂ * V ^ (3:ℕ) * hib3u1c9_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * hib3u1c10_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * hib3u1c11_0
    + w ^ (6:ℕ) * c ^ (6:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ) * hib3u1c12_0
/-- The closed form of the step `b3_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gb3u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X x_u2
    x_mb32 : ℂ) (hX : X = (1:ℂ) * star x_u2 * x_mb32) (h_u2 : x_u2 * ((qu2D w c e s ν : ℝ) : ℂ) =
    ((qu2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qu2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_mb32 : x_mb32 * ((qmb32D w c e s ν : ℝ) : ℂ) = ((qmb32R w c e s ν α β γ α₂ β₂
    γ₂ α₃ k V : ℝ) : ℂ) + ((qmb32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qb3_1D w c e s ν : ℝ) : ℂ) = ((qb3_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qb3_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fS1 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fS1 s ν) : ℝ) ≠ 0 := fS1_ne s hν
    exact_mod_cast h
  have hs_u2 := rep_star h_u2
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ab3u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ab3u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qb3_1D w c e s ν * ((fS1 s ν)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qu2D w c e s ν * qmb32D w c
      e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qb3_1D, qmb32D, qu2D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * star x_u2 * x_mb32) * hD0 + ((1:ℂ) * x_mb32 * ((qmb32D w c e s ν :
      ℝ) : ℂ)) * hs_u2 + ((1:ℂ) * (((qu2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qu2I w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_mb32 - hr - I * hi + ((-1:ℂ) * ((qmb32I w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qu2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i0 (e s ν : ℝ) : ℝ :=
  161280 * e ^ (7:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ) + 2396160 * e ^ (7:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 62398080 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 1517760000 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 10619470080 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 25348446720 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 5846405760 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 28237501440 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 19482716160 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) + 5613649920 * e ^ (7:ℕ) * s * ν ^ (24:ℕ)
  + 161280 * e ^ (6:ℕ) * s ^ (20:ℕ) * ν ^ (6:ℕ) - 910080 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ)
  - 184248000 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ)
  - 3041406720 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  - 17724447360 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  - 28570821120 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  + 46491474240 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 147646010880 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  + 58366448640 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  + 35413770240 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ)
  - 2920320 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (8:ℕ) - 110727360 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (10:ℕ)
  - 1464894720 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (12:ℕ)
  - 7878902400 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (14:ℕ)
  - 11648822400 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (16:ℕ)
  + 32741340480 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (18:ℕ)
  + 134834353920 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (20:ℕ)
  + 139604198400 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (22:ℕ)
  - 2987642880 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (24:ℕ) - 24126750720 * e ^ (5:ℕ) * s * ν ^ (26:ℕ)
  + 385920 * e ^ (4:ℕ) * s ^ (20:ℕ) * ν ^ (8:ℕ) + 4976640 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (10:ℕ)
  - 163797120 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (12:ℕ)
  - 3451392000 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (14:ℕ)
  - 19466904960 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (16:ℕ)
  - 12455838720 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (18:ℕ)
  + 143350600320 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (20:ℕ)
  + 285017564160 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (22:ℕ)
  + 30374922240 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (24:ℕ)
  - 29023764480 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (26:ℕ)
  - 5857920 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (10:ℕ)
  - 208270080 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (12:ℕ)
  - 2408849280 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (14:ℕ)
  - 8690388480 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (16:ℕ)
  + 16141276800 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (18:ℕ)
  + 135295868160 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (20:ℕ)
  + 197355312000 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (22:ℕ)
  + 27303183360 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (24:ℕ)
  + 2218752000 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (26:ℕ) - 26396098560 * e ^ (3:ℕ) * s * ν ^ (28:ℕ)
  + 288000 * e ^ (2:ℕ) * s ^ (20:ℕ) * ν ^ (10:ℕ) + 11439360 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (12:ℕ)
  + 167918400 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (14:ℕ)
  + 1196248320 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (16:ℕ)
  + 5065096320 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (18:ℕ)
  + 17734187520 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (20:ℕ)
  + 49679657280 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (22:ℕ)
  + 67994519040 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (24:ℕ)
  - 7570713600 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (26:ℕ)
  - 61093232640 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (28:ℕ) - 2776320 * e * s ^ (19:ℕ) * ν ^ (12:ℕ)
  - 95146560 * e * s ^ (17:ℕ) * ν ^ (14:ℕ) - 1006352640 * e * s ^ (15:ℕ) * ν ^ (16:ℕ)
  - 2329246080 * e * s ^ (13:ℕ) * ν ^ (18:ℕ) + 17170629120 * e * s ^ (11:ℕ) * ν ^ (20:ℕ)
  + 77206080960 * e * s ^ (9:ℕ) * ν ^ (22:ℕ) + 56674552320 * e * s ^ (7:ℕ) * ν ^ (24:ℕ)
  - 84063513600 * e * s ^ (5:ℕ) * ν ^ (26:ℕ) - 14276321280 * e * s ^ (3:ℕ) * ν ^ (28:ℕ)
  + 3344302080 * e * s * ν ^ (30:ℕ) + 63360 * s ^ (20:ℕ) * ν ^ (12:ℕ)
  + 5552640 * s ^ (18:ℕ) * ν ^ (14:ℕ) + 147467520 * s ^ (16:ℕ) * ν ^ (16:ℕ)
  + 1606233600 * s ^ (14:ℕ) * ν ^ (18:ℕ) + 6807553920 * s ^ (12:ℕ) * ν ^ (20:ℕ)
  + 1619205120 * s ^ (10:ℕ) * ν ^ (22:ℕ) - 47179468800 * s ^ (8:ℕ) * ν ^ (24:ℕ)
  - 69377034240 * s ^ (6:ℕ) * ν ^ (26:ℕ) + 20420812800 * s ^ (4:ℕ) * ν ^ (28:ℕ)
  + 3344302080 * s ^ (2:ℕ) * ν ^ (30:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i1 (e s ν : ℝ) : ℝ :=
  80640 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ) + 1198080 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 31199040 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 758880000 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 5309735040 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 12674223360 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 2923202880 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 14118750720 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 9741358080 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) + 2806824960 * e ^ (5:ℕ) * s * ν ^ (24:ℕ)
  - 2108160 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ) - 78045120 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ)
  - 985685760 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  - 4747213440 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  - 3730199040 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  + 25739104320 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 54067115520 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  + 19656483840 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  + 12720291840 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ) + 80640 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (8:ℕ)
  + 403200 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (10:ℕ) - 61706880 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (12:ℕ)
  - 1164994560 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (14:ℕ)
  - 7410170880 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (16:ℕ)
  - 14295156480 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (18:ℕ)
  + 13088073600 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (20:ℕ)
  + 42126382080 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (22:ℕ)
  - 25411553280 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (24:ℕ) - 3463741440 * e ^ (3:ℕ) * s * ν ^ (26:ℕ)
  - 4521600 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (10:ℕ)
  - 165680640 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (12:ℕ)
  - 2048751360 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (14:ℕ)
  - 9299427840 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (16:ℕ)
  - 2900188800 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (18:ℕ)
  + 66935669760 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (20:ℕ)
  + 123016273920 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (22:ℕ)
  + 32404561920 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (24:ℕ)
  + 14810480640 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (26:ℕ) - 794880 * e * s ^ (17:ℕ) * ν ^ (12:ℕ)
  - 30507840 * e * s ^ (15:ℕ) * ν ^ (14:ℕ) - 406114560 * e * s ^ (13:ℕ) * ν ^ (16:ℕ)
  - 2100435840 * e * s ^ (11:ℕ) * ν ^ (18:ℕ) - 1620933120 * e * s ^ (9:ℕ) * ν ^ (20:ℕ)
  + 16011276480 * e * s ^ (7:ℕ) * ν ^ (22:ℕ) + 28007631360 * e * s ^ (5:ℕ) * ν ^ (24:ℕ)
  - 15670195200 * e * s ^ (3:ℕ) * ν ^ (26:ℕ) - 6270566400 * e * s * ν ^ (28:ℕ)
  - 2413440 * s ^ (18:ℕ) * ν ^ (12:ℕ) - 87635520 * s ^ (16:ℕ) * ν ^ (14:ℕ)
  - 1063065600 * s ^ (14:ℕ) * ν ^ (16:ℕ) - 4552214400 * s ^ (12:ℕ) * ν ^ (18:ℕ)
  + 830010240 * s ^ (10:ℕ) * ν ^ (20:ℕ) + 41196565440 * s ^ (8:ℕ) * ν ^ (22:ℕ)
  + 68949158400 * s ^ (6:ℕ) * ν ^ (24:ℕ) + 12748078080 * s ^ (4:ℕ) * ν ^ (26:ℕ)
  + 2090188800 * s ^ (2:ℕ) * ν ^ (28:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i2 (e s ν : ℝ) : ℝ :=
  -(80640 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ)) - 1198080 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ)
  + 31199040 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  + 758880000 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 5309735040 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 12674223360 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 2923202880 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 14118750720 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 9741358080 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) - 2806824960 * e ^ (4:ℕ) * s * ν ^ (24:ℕ)
  + 1025280 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ) + 37532160 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ)
  + 465177600 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  + 2156382720 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 1207975680 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  - 14251576320 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  - 39106068480 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  - 40662466560 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 15288238080 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ) - 293760 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (8:ℕ)
  - 6549120 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (10:ℕ) + 26075520 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (12:ℕ)
  + 1481829120 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (14:ℕ)
  + 10758268800 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (16:ℕ)
  + 19319886720 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (18:ℕ)
  - 28347857280 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (20:ℕ)
  - 83847951360 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (22:ℕ)
  + 5750507520 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (24:ℕ) + 8241315840 * e ^ (2:ℕ) * s * ν ^ (26:ℕ)
  + 1324800 * e * s ^ (18:ℕ) * ν ^ (10:ℕ) + 45204480 * e * s ^ (16:ℕ) * ν ^ (12:ℕ)
  + 477480960 * e * s ^ (14:ℕ) * ν ^ (14:ℕ) + 1171054080 * e * s ^ (12:ℕ) * ν ^ (16:ℕ)
  - 7117735680 * e * s ^ (10:ℕ) * ν ^ (18:ℕ) - 34019136000 * e * s ^ (8:ℕ) * ν ^ (20:ℕ)
  - 44245739520 * e * s ^ (6:ℕ) * ν ^ (22:ℕ) - 5660098560 * e * s ^ (4:ℕ) * ν ^ (24:ℕ)
  + 12421693440 * e * s ^ (2:ℕ) * ν ^ (26:ℕ) - 305280 * s ^ (19:ℕ) * ν ^ (10:ℕ)
  - 7194240 * s ^ (17:ℕ) * ν ^ (12:ℕ) + 12018240 * s ^ (15:ℕ) * ν ^ (14:ℕ)
  + 1348162560 * s ^ (13:ℕ) * ν ^ (16:ℕ) + 10552815360 * s ^ (11:ℕ) * ν ^ (18:ℕ)
  + 24900531840 * s ^ (9:ℕ) * ν ^ (20:ℕ) + 7665249600 * s ^ (7:ℕ) * ν ^ (22:ℕ)
  - 27304081920 * s ^ (5:ℕ) * ν ^ (24:ℕ) + 833172480 * s ^ (3:ℕ) * ν ^ (26:ℕ)
  - 1373552640 * s * ν ^ (28:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i3 (e s ν : ℝ) : ℝ :=
  -(1768 * e ^ (11:ℕ) * s ^ (17:ℕ)) - 203160 * e ^ (11:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 6476256 * e ^ (11:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 81766256 * e ^ (11:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 428998440 * e ^ (11:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 796688568 * e ^ (11:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 34852240 * e ^ (11:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 975749184 * e ^ (11:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 567419904 * e ^ (11:ℕ) * s * ν ^ (16:ℕ)
  - 5304 * e ^ (10:ℕ) * s ^ (18:ℕ) - 654588 * e ^ (10:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  - 21787092 * e ^ (10:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 289994856 * e ^ (10:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 1685979360 * e ^ (10:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 4189186764 * e ^ (10:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 4110280788 * e ^ (10:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 1152753552 * e ^ (10:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 105836544 * e ^ (10:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 79626240 * e ^ (10:ℕ) * ν ^ (18:ℕ)
  - 5304 * e ^ (9:ℕ) * s ^ (19:ℕ) - 731446 * e ^ (9:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)
  - 25810842 * e ^ (9:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) - 365744832 * e ^ (9:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  - 2362807676 * e ^ (9:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 7363973334 * e ^ (9:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 12140762466 * e ^ (9:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 11932669012 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 7104502512 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 1970770176 * e ^ (9:ℕ) * s * ν ^ (18:ℕ)
  - 1768 * e ^ (8:ℕ) * s ^ (20:ℕ) - 306366 * e ^ (8:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)
  - 12251943 * e ^ (8:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) - 197827349 * e ^ (8:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 1525350114 * e ^ (8:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 6028220808 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 12422392651 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 12732155733 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 5727182004 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 668948544 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 59719680 * e ^ (8:ℕ) * ν ^ (20:ℕ)
  - 20946 * e ^ (7:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) - 1942503 * e ^ (7:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 54910557 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 647960838 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 3323363196 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 6588789651 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 2885162133 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 2042733648 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 516131568 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 1583629056 * e ^ (7:ℕ) * s * ν ^ (20:ℕ)
  + 5402 * e ^ (6:ℕ) * s ^ (20:ℕ) * ν ^ (2:ℕ) - 272910 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ)
  - 18923580 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ) - 295314428 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 1643205054 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 2841312438 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 917358080 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 4701178080 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 2277441792 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 386436096 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 418037760 * e ^ (6:ℕ) * ν ^ (22:ℕ)
  - 62919 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) - 3837526 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  - 66458685 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 419128236 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 523163009 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 4538709546 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 19095963669 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 28597056440 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 18597182544 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 4390661376 * e ^ (5:ℕ) * s * ν ^ (22:ℕ)
  + 19425 * e ^ (4:ℕ) * s ^ (20:ℕ) * ν ^ (4:ℕ) + 414771 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ)
  - 3644298 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ) - 99255612 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 111683931 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 4105573155 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 17975805276 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 25938737142 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 14702302008 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 2955740544 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) + 338411520 * e ^ (4:ℕ) * ν ^ (24:ℕ)
  - 68016 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ) - 3970687 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 54764067 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 162421206 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 856944346 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 5019596709 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 9625133913 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 12285749888 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 10867431024 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) + 4155722496 * e ^ (3:ℕ) * s * ν ^ (24:ℕ)
  + 12332 * e ^ (2:ℕ) * s ^ (20:ℕ) * ν ^ (6:ℕ) + 394248 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ)
  + 4764672 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ) + 35378044 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  + 334559484 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 2324778912 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  + 7569163688 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 11465798172 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  + 8092101744 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  + 2233972224 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ) + 59719680 * e ^ (2:ℕ) * ν ^ (26:ℕ)
  - 20739 * e * s ^ (19:ℕ) * ν ^ (8:ℕ) - 1345986 * e * s ^ (17:ℕ) * ν ^ (10:ℕ)
  - 17608257 * e * s ^ (15:ℕ) * ν ^ (12:ℕ) - 31985232 * e * s ^ (13:ℕ) * ν ^ (14:ℕ)
  + 337785579 * e * s ^ (11:ℕ) * ν ^ (16:ℕ) + 827072406 * e * s ^ (9:ℕ) * ν ^ (18:ℕ)
  - 1011917991 * e * s ^ (7:ℕ) * ν ^ (20:ℕ) - 2370756132 * e * s ^ (5:ℕ) * ν ^ (22:ℕ)
  - 165631392 * e * s ^ (3:ℕ) * ν ^ (24:ℕ) + 719622144 * e * s * ν ^ (26:ℕ)
  + 77 * s ^ (20:ℕ) * ν ^ (8:ℕ) + 7629 * s ^ (18:ℕ) * ν ^ (10:ℕ)
  + 1082745 * s ^ (16:ℕ) * ν ^ (12:ℕ) + 15359485 * s ^ (14:ℕ) * ν ^ (14:ℕ)
  + 38393619 * s ^ (12:ℕ) * ν ^ (16:ℕ) - 279865233 * s ^ (10:ℕ) * ν ^ (18:ℕ)
  - 1256077621 * s ^ (8:ℕ) * ν ^ (20:ℕ) - 1149885945 * s ^ (6:ℕ) * ν ^ (22:ℕ)
  + 241669980 * s ^ (4:ℕ) * ν ^ (24:ℕ) + 439452864 * s ^ (2:ℕ) * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i4 (e s ν : ℝ) : ℝ :=
  -(20304 * e ^ (8:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)) - 902448 * e ^ (8:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 14807232 * e ^ (8:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 110945376 * e ^ (8:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 361694160 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 254654064 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 978232032 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 1924846848 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 1135793664 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 179159040 * e ^ (8:ℕ) * ν ^ (20:ℕ)
  - 40608 * e ^ (7:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) - 1936584 * e ^ (7:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 35101800 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 308390256 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 1383434352 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 3101957928 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 3317510664 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 1582014240 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 321912576 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 63700992 * e ^ (7:ℕ) * s * ν ^ (20:ℕ)
  - 20304 * e ^ (6:ℕ) * s ^ (20:ℕ) * ν ^ (2:ℕ) - 1098720 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ)
  - 23111136 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ) - 245471472 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 1442251728 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 4922766144 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 10235125440 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 13200600816 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 10032766272 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 3900814848 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 537477120 * e ^ (6:ℕ) * ν ^ (22:ℕ)
  - 78336 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) - 3325176 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  - 52066296 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 379735056 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 1303274736 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 1708401816 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 603788904 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 3473116704 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 2877790464 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 744505344 * e ^ (5:ℕ) * s * ν ^ (22:ℕ)
  - 13752 * e ^ (4:ℕ) * s ^ (20:ℕ) * ν ^ (4:ℕ) - 696960 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ)
  - 11121768 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ) - 57553776 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 128429496 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 2081644128 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 6245911080 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 7006445712 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 2507505984 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 338287104 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) - 179159040 * e ^ (4:ℕ) * ν ^ (24:ℕ)
  - 111744 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ) - 4049496 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 52307928 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 301484880 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 811786032 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 1208339064 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 1617853176 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 1640785248 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 676581120 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) - 3981312 * e ^ (3:ℕ) * s * ν ^ (24:ℕ)
  + 7056 * e ^ (2:ℕ) * s ^ (20:ℕ) * ν ^ (6:ℕ) + 315072 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ)
  + 9347328 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ)
  + 158297904 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  + 1397370960 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 6431223456 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  + 15798112992 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 21230975088 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  + 15229940544 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  + 5151444480 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ) + 537477120 * e ^ (2:ℕ) * ν ^ (26:ℕ)
  - 74016 * e * s ^ (19:ℕ) * ν ^ (8:ℕ) - 2660904 * e * s ^ (17:ℕ) * ν ^ (10:ℕ)
  - 35343432 * e * s ^ (15:ℕ) * ν ^ (12:ℕ) - 230140080 * e * s ^ (13:ℕ) * ν ^ (14:ℕ)
  - 891945648 * e * s ^ (11:ℕ) * ν ^ (16:ℕ) - 2601895176 * e * s ^ (9:ℕ) * ν ^ (18:ℕ)
  - 5539152744 * e * s ^ (7:ℕ) * ν ^ (20:ℕ) - 6695916192 * e * s ^ (5:ℕ) * ν ^ (22:ℕ)
  - 3876284160 * e * s ^ (3:ℕ) * ν ^ (24:ℕ) - 812187648 * e * s * ν ^ (26:ℕ)
  + 504 * s ^ (20:ℕ) * ν ^ (8:ℕ) - 66384 * s ^ (18:ℕ) * ν ^ (10:ℕ)
  - 1739592 * s ^ (16:ℕ) * ν ^ (12:ℕ) - 14812560 * s ^ (14:ℕ) * ν ^ (14:ℕ)
  - 62364888 * s ^ (12:ℕ) * ν ^ (16:ℕ) - 211492656 * s ^ (10:ℕ) * ν ^ (18:ℕ)
  - 428269464 * s ^ (8:ℕ) * ν ^ (20:ℕ) + 45696528 * s ^ (6:ℕ) * ν ^ (22:ℕ)
  + 764821440 * s ^ (4:ℕ) * ν ^ (24:ℕ) + 453123072 * s ^ (2:ℕ) * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i5 (e s ν : ℝ) : ℝ :=
  5760 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) + 230400 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 3335040 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ) + 21300480 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 54184320 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ) + 2972160 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 208252800 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 356463360 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 240952320 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) - 59719680 * e ^ (5:ℕ) * s * ν ^ (22:ℕ)
  + 5760 * e ^ (4:ℕ) * s ^ (20:ℕ) * ν ^ (4:ℕ) + 252000 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ)
  + 4242240 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ) + 35621280 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 162702720 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 423200160 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 643348800 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 565791840 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 266820480 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ) + 52254720 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ)
  + 12960 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ) + 561600 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ)
  + 9318240 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ) + 76567680 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 338951520 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 847143360 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 1234634400 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 1042467840 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 473402880 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) + 89579520 * e ^ (3:ℕ) * s * ν ^ (24:ℕ)
  + 4320 * e ^ (2:ℕ) * s ^ (20:ℕ) * ν ^ (6:ℕ) + 155520 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ)
  + 1775520 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ) + 4518720 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  - 46176480 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  - 333953280 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  - 837470880 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  - 1005151680 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  - 586932480 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 134369280 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ) + 7200 * e * s ^ (19:ℕ) * ν ^ (8:ℕ)
  + 331200 * e * s ^ (17:ℕ) * ν ^ (10:ℕ) + 5983200 * e * s ^ (15:ℕ) * ν ^ (12:ℕ)
  + 55267200 * e * s ^ (13:ℕ) * ν ^ (14:ℕ) + 284767200 * e * s ^ (11:ℕ) * ν ^ (16:ℕ)
  + 844171200 * e * s ^ (9:ℕ) * ν ^ (18:ℕ) + 1442887200 * e * s ^ (7:ℕ) * ν ^ (20:ℕ)
  + 1398931200 * e * s ^ (5:ℕ) * ν ^ (22:ℕ) + 714355200 * e * s ^ (3:ℕ) * ν ^ (24:ℕ)
  + 149299200 * e * s * ν ^ (26:ℕ) - 1440 * s ^ (20:ℕ) * ν ^ (8:ℕ)
  - 96480 * s ^ (18:ℕ) * ν ^ (10:ℕ) - 2466720 * s ^ (16:ℕ) * ν ^ (12:ℕ)
  - 31102560 * s ^ (14:ℕ) * ν ^ (14:ℕ) - 208879200 * s ^ (12:ℕ) * ν ^ (16:ℕ)
  - 757153440 * s ^ (10:ℕ) * ν ^ (18:ℕ) - 1480819680 * s ^ (8:ℕ) * ν ^ (20:ℕ)
  - 1570943520 * s ^ (6:ℕ) * ν ^ (22:ℕ) - 853752960 * s ^ (4:ℕ) * ν ^ (24:ℕ)
  - 186624000 * s ^ (2:ℕ) * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i6 (e s ν : ℝ) : ℝ :=
  -(2652 * e ^ (9:ℕ) * s ^ (17:ℕ)) - 304740 * e ^ (9:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 9714384 * e ^ (9:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 122649384 * e ^ (9:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 643497660 * e ^ (9:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 1195032852 * e ^ (9:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 52278360 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 1463623776 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 851129856 * e ^ (9:ℕ) * s * ν ^ (16:ℕ)
  - 5304 * e ^ (8:ℕ) * s ^ (18:ℕ) - 713208 * e ^ (8:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  - 24447312 * e ^ (8:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) - 331307376 * e ^ (8:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 1963728600 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 5058168984 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 5435967648 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 2156979072 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 242459136 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 119439360 * e ^ (8:ℕ) * ν ^ (18:ℕ)
  - 2652 * e ^ (7:ℕ) * s ^ (19:ℕ) - 484089 * e ^ (7:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)
  - 18743571 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) - 283559628 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  - 1974311850 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 6841984257 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 12710495679 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 13222139946 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 7383172248 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 1738558080 * e ^ (7:ℕ) * s * ν ^ (18:ℕ)
  - 55470 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) - 3647643 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 81749889 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 835785618 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 4173396240 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 9832816575 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 9988636593 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 3349403844 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 331670592 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 109486080 * e ^ (6:ℕ) * ν ^ (20:ℕ)
  + 20151 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) + 214734 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 13853817 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 285887682 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 1799513571 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 3936403854 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 2296557171 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 490439742 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 2456068392 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 1853456256 * e ^ (5:ℕ) * s * ν ^ (20:ℕ)
  - 114201 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) - 5949516 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 94901265 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 596464668 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 1537446795 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 1514663676 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 311882571 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 323620260 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 250420032 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 99532800 * e ^ (4:ℕ) * ν ^ (22:ℕ)
  + 32922 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) + 936495 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 4879431 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ) - 42139440 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 197139888 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 1594931247 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 8527013415 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 12171055266 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 5846697720 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 456700032 * e ^ (3:ℕ) * s * ν ^ (22:ℕ)
  - 66000 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) - 3599919 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 47289807 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 115014354 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 901279890 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 4269427965 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 5345580381 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 1674608148 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 503475264 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) - 129392640 * e ^ (2:ℕ) * ν ^ (24:ℕ)
  + 10119 * e * s ^ (19:ℕ) * ν ^ (6:ℕ) + 240324 * e * s ^ (17:ℕ) * ν ^ (8:ℕ)
  + 294417 * e * s ^ (15:ℕ) * ν ^ (10:ℕ) - 30097002 * e * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 249288783 * e * s ^ (11:ℕ) * ν ^ (14:ℕ) - 667151496 * e * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 691892241 * e * s ^ (7:ℕ) * ν ^ (18:ℕ) - 508366578 * e * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 544029912 * e * s ^ (3:ℕ) * ν ^ (22:ℕ) - 279531648 * e * s * ν ^ (24:ℕ)
  - 1965 * s ^ (18:ℕ) * ν ^ (8:ℕ) - 584838 * s ^ (16:ℕ) * ν ^ (10:ℕ)
  - 9691119 * s ^ (14:ℕ) * ν ^ (12:ℕ) - 23027928 * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 229059045 * s ^ (10:ℕ) * ν ^ (16:ℕ) + 1009444050 * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 1104794007 * s ^ (6:ℕ) * ν ^ (20:ℕ) + 158563116 * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 179765568 * s ^ (2:ℕ) * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i7 (e s ν : ℝ) : ℝ :=
  -(6768 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)) - 300816 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 4935744 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 36981792 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 120564720 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 84884688 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ) + 326077344 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 641615616 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 378597888 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 59719680 * e ^ (6:ℕ) * ν ^ (20:ℕ)
  - 6768 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) - 349560 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 6912072 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 67056624 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 340246656 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 905058648 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 1264653000 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 945600192 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 372933504 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 66686976 * e ^ (5:ℕ) * s * ν ^ (20:ℕ)
  - 30168 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) - 1322496 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 22199544 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 185828832 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 837888840 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 2055230208 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 2710487016 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 1921315104 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 712530432 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 119439360 * e ^ (4:ℕ) * ν ^ (22:ℕ)
  - 1368 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) - 130752 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  - 3038616 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ) - 27622080 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 91340424 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ) + 49836672 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 802117368 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 1448527104 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 1001255040 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 238381056 * e ^ (3:ℕ) * s * ν ^ (22:ℕ)
  - 21312 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) - 924624 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 14579856 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 115773408 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 536554080 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 1534238352 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 2619939024 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 2464848576 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 1123849728 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) - 179159040 * e ^ (2:ℕ) * ν ^ (24:ℕ)
  + 5400 * e * s ^ (19:ℕ) * ν ^ (6:ℕ) + 218808 * e * s ^ (17:ℕ) * ν ^ (8:ℕ)
  + 3873456 * e * s ^ (15:ℕ) * ν ^ (10:ℕ) + 39434544 * e * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 248906232 * e * s ^ (11:ℕ) * ν ^ (14:ℕ) + 954895320 * e * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 2066770368 * e * s ^ (7:ℕ) * ν ^ (18:ℕ) + 2394127296 * e * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 1374188544 * e * s ^ (3:ℕ) * ν ^ (22:ℕ) + 305068032 * e * s * ν ^ (24:ℕ)
  + 2088 * s ^ (18:ℕ) * ν ^ (8:ℕ) + 97056 * s ^ (16:ℕ) * ν ^ (10:ℕ)
  + 2683944 * s ^ (14:ℕ) * ν ^ (12:ℕ) + 33073632 * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 180770040 * s ^ (10:ℕ) * ν ^ (16:ℕ) + 436107168 * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 416625336 * s ^ (6:ℕ) * ν ^ (20:ℕ) + 98082144 * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 32721408 * s ^ (2:ℕ) * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i8 (e s ν : ℝ) : ℝ :=
  2652 * e ^ (8:ℕ) * s ^ (17:ℕ) + 304740 * e ^ (8:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 9714384 * e ^ (8:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 122649384 * e ^ (8:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 643497660 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 1195032852 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 52278360 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 1463623776 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 851129856 * e ^ (8:ℕ) * s * ν ^ (16:ℕ)
  + 5304 * e ^ (7:ℕ) * s ^ (18:ℕ) + 641076 * e ^ (7:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  + 21485196 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) + 293378424 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 1807214160 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 5119325604 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 6790317996 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 4228529136 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 1142290944 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 119439360 * e ^ (7:ℕ) * ν ^ (18:ℕ)
  + 2652 * e ^ (6:ℕ) * s ^ (19:ℕ) + 354789 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)
  + 13084407 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) + 203772396 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 1551333906 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 6207993837 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 13569327699 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 16027223922 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 9555628536 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 2250032256 * e ^ (6:ℕ) * s * ν ^ (18:ℕ)
  - 7038 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 460536 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 26790642 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 411807960 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 2500612230 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 6107662872 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 5248007046 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 463010712 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 603348480 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 189112320 * e ^ (5:ℕ) * ν ^ (20:ℕ)
  - 25491 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) - 931182 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 9005247 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 10369626 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 34996551 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 1064483946 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 5131293357 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 6821990862 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 2689421256 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 103026816 * e ^ (4:ℕ) * s * ν ^ (20:ℕ)
  - 8208 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) - 66168 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 4110840 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) + 69606576 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 253617120 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 862834968 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 5837550408 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 9569584800 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 5957535744 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 1174487040 * e ^ (3:ℕ) * ν ^ (22:ℕ)
  + 11226 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) + 671337 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 18977877 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 244515696 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 1345089564 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 2839384521 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 1615394397 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 277740018 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 569945736 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 742587264 * e ^ (2:ℕ) * s * ν ^ (22:ℕ)
  - 25962 * e * s ^ (18:ℕ) * ν ^ (6:ℕ) - 1051020 * e * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 17841294 * e * s ^ (14:ℕ) * ν ^ (10:ℕ) - 146504784 * e * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 532102950 * e * s ^ (10:ℕ) * ν ^ (14:ℕ) - 503575452 * e * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 1461764190 * e * s ^ (6:ℕ) * ν ^ (18:ℕ) + 3605338296 * e * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 2709282816 * e * s ^ (2:ℕ) * ν ^ (22:ℕ) + 666869760 * e * ν ^ (24:ℕ)
  + 3513 * s ^ (19:ℕ) * ν ^ (6:ℕ) + 119088 * s ^ (17:ℕ) * ν ^ (8:ℕ)
  + 3126951 * s ^ (15:ℕ) * ν ^ (10:ℕ) + 43456902 * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 230452911 * s ^ (11:ℕ) * ν ^ (14:ℕ) + 344225268 * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 211014807 * s ^ (7:ℕ) * ν ^ (18:ℕ) - 473156874 * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 151141032 * s ^ (3:ℕ) * ν ^ (22:ℕ) + 259065216 * s * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i9 (e s ν : ℝ) : ℝ :=
  -(10152 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)) - 451224 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 7403616 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 55472688 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 180847080 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 127327032 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 489116016 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 962423424 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 567896832 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 89579520 * e ^ (6:ℕ) * ν ^ (20:ℕ)
  - 10152 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) - 515520 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 9955368 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 93776256 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 458427384 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 1161021312 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 1522017720 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 1072081728 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 427061376 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 90077184 * e ^ (5:ℕ) * s * ν ^ (20:ℕ)
  - 62616 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) - 2550312 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 39712608 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 302006544 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 1196550360 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 2512787976 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 2785474992 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 1529679168 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 325223424 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 8832 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ)
  - 459744 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ) - 8823456 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 78684288 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 333255360 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 590100192 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 198276384 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 421679424 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 330124032 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 37324800 * e ^ (3:ℕ) * s * ν ^ (22:ℕ)
  - 60408 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) - 2199816 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 30298464 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 198903312 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 678563640 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 1445033448 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 2280723696 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 2202539904 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 948609792 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) - 89579520 * e ^ (2:ℕ) * ν ^ (24:ℕ)
  + 1320 * e * s ^ (19:ℕ) * ν ^ (6:ℕ) + 55776 * e * s ^ (17:ℕ) * ν ^ (8:ℕ)
  + 1131912 * e * s ^ (15:ℕ) * ν ^ (10:ℕ) + 15091968 * e * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 125172024 * e * s ^ (11:ℕ) * ν ^ (14:ℕ) + 570921120 * e * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 1323741336 * e * s ^ (7:ℕ) * ν ^ (18:ℕ) + 1493761152 * e * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 757185408 * e * s ^ (3:ℕ) * ν ^ (22:ℕ) + 127401984 * e * s * ν ^ (24:ℕ)
  - 7944 * s ^ (18:ℕ) * ν ^ (8:ℕ) - 100728 * s ^ (16:ℕ) * ν ^ (10:ℕ)
  + 2010528 * s ^ (14:ℕ) * ν ^ (12:ℕ) + 47630544 * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 337139640 * s ^ (10:ℕ) * ν ^ (16:ℕ) + 940427496 * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 993867312 * s ^ (6:ℕ) * ν ^ (20:ℕ) + 289562688 * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 55489536 * s ^ (2:ℕ) * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i10 (e s ν : ℝ) : ℝ :=
  -(1440 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ)) - 57600 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  - 833760 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ) - 5325120 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 13546080 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ) - 743040 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 52063200 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ) + 89115840 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 60238080 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 14929920 * e ^ (3:ℕ) * s * ν ^ (22:ℕ)
  - 4320 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) - 181440 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 2864160 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ) - 21703680 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 84045600 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 170320320 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 184451040 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 101554560 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ) - 22394880 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ)
  - 1440 * e * s ^ (19:ℕ) * ν ^ (6:ℕ) - 57600 * e * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 833760 * e * s ^ (15:ℕ) * ν ^ (10:ℕ) - 5325120 * e * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 13546080 * e * s ^ (11:ℕ) * ν ^ (14:ℕ) - 743040 * e * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 52063200 * e * s ^ (7:ℕ) * ν ^ (18:ℕ) + 89115840 * e * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 60238080 * e * s ^ (3:ℕ) * ν ^ (22:ℕ) + 14929920 * e * s * ν ^ (24:ℕ)
  - 4320 * s ^ (18:ℕ) * ν ^ (8:ℕ) - 181440 * s ^ (16:ℕ) * ν ^ (10:ℕ)
  - 2864160 * s ^ (14:ℕ) * ν ^ (12:ℕ) - 21703680 * s ^ (12:ℕ) * ν ^ (14:ℕ)
  - 84045600 * s ^ (10:ℕ) * ν ^ (16:ℕ) - 170320320 * s ^ (8:ℕ) * ν ^ (18:ℕ)
  - 184451040 * s ^ (6:ℕ) * ν ^ (20:ℕ) - 101554560 * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 22394880 * s ^ (2:ℕ) * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i11 (e s ν : ℝ) : ℝ :=
  10152 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 451224 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 7403616 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 55472688 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 180847080 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 127327032 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 489116016 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 962423424 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 567896832 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 89579520 * e ^ (5:ℕ) * ν ^ (20:ℕ)
  + 10152 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) + 492696 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  + 9276480 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) + 87546384 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 449212968 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 1296108792 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 2141976816 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 1959821280 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 896275584 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 152782848 * e ^ (4:ℕ) * s * ν ^ (20:ℕ)
  + 43008 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 1910016 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 32419584 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 269156352 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 1168012800 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 2697147648 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 3327542016 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 2071401984 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 511598592 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 3408 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ)
  + 197184 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ) + 3854160 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 31382976 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 88492272 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 123556032 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 1028243856 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 1654612800 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 998313984 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) - 187619328 * e ^ (2:ℕ) * s * ν ^ (22:ℕ)
  - 6504 * e * s ^ (18:ℕ) * ν ^ (6:ℕ) - 211608 * e * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 2341152 * e * s ^ (14:ℕ) * ν ^ (10:ℕ) - 11812656 * e * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 19984680 * e * s ^ (10:ℕ) * ν ^ (14:ℕ) + 139411656 * e * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 689750832 * e * s ^ (6:ℕ) * ν ^ (18:ℕ) + 1017353088 * e * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 566901504 * e * s ^ (2:ℕ) * ν ^ (22:ℕ) + 89579520 * e * ν ^ (24:ℕ)
  + 2376 * s ^ (19:ℕ) * ν ^ (6:ℕ) + 97128 * s ^ (17:ℕ) * ν ^ (8:ℕ)
  + 1252080 * s ^ (15:ℕ) * ν ^ (10:ℕ) + 3433392 * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 51460056 * s ^ (11:ℕ) * ν ^ (14:ℕ) - 445997304 * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 1222715232 * s ^ (7:ℕ) * ν ^ (18:ℕ) - 1285771680 * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 417495168 * s ^ (3:ℕ) * ν ^ (22:ℕ) + 37822464 * s * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i12 (e s ν : ℝ) : ℝ :=
  6768 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 300816 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 4935744 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 36981792 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 120564720 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 84884688 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ) - 326077344 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 641615616 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 378597888 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 59719680 * e ^ (5:ℕ) * ν ^ (20:ℕ)
  + 6768 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) + 352296 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  + 7178904 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) + 74079792 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 417313440 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 1297302408 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 2187602136 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 1932299424 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 801418752 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 109486080 * e ^ (4:ℕ) * s * ν ^ (20:ℕ)
  + 21384 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 1063368 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 20315952 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 194614416 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 1007551080 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 2839218984 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 4324599648 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 3542176512 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 1463463936 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 238878720 * e ^ (3:ℕ) * ν ^ (22:ℕ)
  - 15912 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) - 698040 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  - 12405888 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 116582256 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 629423784 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 1975908312 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 3516387120 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 3431000448 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 1687447296 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) - 321490944 * e ^ (2:ℕ) * s * ν ^ (22:ℕ)
  - 11304 * e * s ^ (18:ℕ) * ν ^ (6:ℕ) - 265608 * e * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 2504592 * e * s ^ (14:ℕ) * ν ^ (10:ℕ) - 15772176 * e * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 91191240 * e * s ^ (10:ℕ) * ν ^ (14:ℕ) - 374546664 * e * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 831299328 * e * s ^ (6:ℕ) * ν ^ (18:ℕ) - 1017280512 * e * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 662017536 * e * s ^ (2:ℕ) * ν ^ (22:ℕ) - 179159040 * e * ν ^ (24:ℕ)
  + 2376 * s ^ (19:ℕ) * ν ^ (6:ℕ) + 76320 * s ^ (17:ℕ) * ν ^ (8:ℕ)
  + 934344 * s ^ (15:ℕ) * ν ^ (10:ℕ) + 4207968 * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 10180008 * s ^ (11:ℕ) * ν ^ (14:ℕ) - 163861344 * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 541244520 * s ^ (7:ℕ) * ν ^ (18:ℕ) - 688382496 * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 338280192 * s ^ (3:ℕ) * ν ^ (22:ℕ) - 40808448 * s * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i13 (e s ν : ℝ) : ℝ :=
  -(1440 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ)) - 57600 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  - 833760 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ) - 5325120 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 13546080 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ) - 743040 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 52063200 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ) + 89115840 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 60238080 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 14929920 * e ^ (2:ℕ) * s * ν ^ (22:ℕ)
  - 8640 * e * s ^ (18:ℕ) * ν ^ (6:ℕ) - 362880 * e * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 5728320 * e * s ^ (14:ℕ) * ν ^ (10:ℕ) - 43407360 * e * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 168091200 * e * s ^ (10:ℕ) * ν ^ (14:ℕ) - 340640640 * e * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 368902080 * e * s ^ (6:ℕ) * ν ^ (18:ℕ) - 203109120 * e * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 44789760 * e * s ^ (2:ℕ) * ν ^ (22:ℕ) + 1440 * s ^ (19:ℕ) * ν ^ (6:ℕ)
  + 57600 * s ^ (17:ℕ) * ν ^ (8:ℕ) + 833760 * s ^ (15:ℕ) * ν ^ (10:ℕ)
  + 5325120 * s ^ (13:ℕ) * ν ^ (12:ℕ) + 13546080 * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 743040 * s ^ (9:ℕ) * ν ^ (16:ℕ) - 52063200 * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 89115840 * s ^ (5:ℕ) * ν ^ (20:ℕ) - 60238080 * s ^ (3:ℕ) * ν ^ (22:ℕ)
  - 14929920 * s * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i14 (e s ν : ℝ) : ℝ :=
  -(1326 * e ^ (7:ℕ) * s ^ (17:ℕ)) - 152370 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 4857192 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 61324692 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 321748830 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) - 597516426 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 26139180 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) + 731811888 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 425564928 * e ^ (7:ℕ) * s * ν ^ (16:ℕ) - 1326 * e ^ (6:ℕ) * s ^ (18:ℕ)
  - 222267 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) - 8106993 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 113811234 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 699244080 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 1916278911 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 2353257057 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 1292413908 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 321836544 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 59719680 * e ^ (6:ℕ) * ν ^ (18:ℕ)
  - 54499 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) - 2876511 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 53011926 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 449553614 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 1926622335 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 4198941459 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 4422043576 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 2004356016 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 253995264 * e ^ (5:ℕ) * s * ν ^ (18:ℕ)
  + 13409 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 221676 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 5197959 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 133267076 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 947411805 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 2598788196 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 2759727229 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 859127364 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 141269184 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 19906560 * e ^ (4:ℕ) * ν ^ (20:ℕ)
  - 59156 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) - 3177600 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 52642692 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 356491792 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 1111502940 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 1892814336 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 2239612940 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 1758421872 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 607087872 * e ^ (3:ℕ) * s * ν ^ (20:ℕ)
  + 16876 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 512241 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 3744045 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) - 14394322 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 231533370 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 631939779 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 294367439 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 551562420 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 507506688 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 79626240 * e ^ (2:ℕ) * ν ^ (22:ℕ)
  - 5983 * e * s ^ (17:ℕ) * ν ^ (6:ℕ) - 453459 * e * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 4487958 * e * s ^ (13:ℕ) * ν ^ (10:ℕ) + 31737130 * e * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 493370565 * e * s ^ (9:ℕ) * ν ^ (14:ℕ) + 1708610697 * e * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 2156291456 * e * s ^ (5:ℕ) * ν ^ (18:ℕ) + 977746032 * e * s ^ (3:ℕ) * ν ^ (20:ℕ)
  + 72472320 * e * s * ν ^ (22:ℕ) + 2141 * s ^ (18:ℕ) * ν ^ (6:ℕ) + 68298 * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 835011 * s ^ (14:ℕ) * ν ^ (10:ℕ) + 5061520 * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 16634355 * s ^ (10:ℕ) * ν ^ (14:ℕ) + 50569506 * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 112102733 * s ^ (6:ℕ) * ν ^ (18:ℕ) + 118275876 * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 44400960 * s ^ (2:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i15 (e s ν : ℝ) : ℝ :=
  -(3384 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)) - 150408 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 2467872 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 18490896 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 60282360 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ) - 42442344 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 163038672 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 320807808 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 189298944 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 29859840 * e ^ (4:ℕ) * ν ^ (20:ℕ)
  - 23856 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) - 924192 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 13388688 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) - 92360064 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 322543440 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 586747296 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 566491632 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 275168448 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 52752384 * e ^ (3:ℕ) * s * ν ^ (20:ℕ)
  - 2040 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) - 139680 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 3148920 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) - 31398240 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 144622440 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 269627040 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ) - 81378600 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 236553120 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 194400000 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 29859840 * e ^ (2:ℕ) * ν ^ (22:ℕ)
  - 23856 * e * s ^ (17:ℕ) * ν ^ (6:ℕ) - 924192 * e * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 13388688 * e * s ^ (13:ℕ) * ν ^ (10:ℕ) - 92360064 * e * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 322543440 * e * s ^ (9:ℕ) * ν ^ (14:ℕ) - 586747296 * e * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 566491632 * e * s ^ (5:ℕ) * ν ^ (18:ℕ) - 275168448 * e * s ^ (3:ℕ) * ν ^ (20:ℕ)
  - 52752384 * e * s * ν ^ (22:ℕ) + 1344 * s ^ (18:ℕ) * ν ^ (6:ℕ) + 10728 * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 681048 * s ^ (14:ℕ) * ν ^ (10:ℕ) - 12907344 * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 84340080 * s ^ (10:ℕ) * ν ^ (14:ℕ) - 227184696 * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 244417272 * s ^ (6:ℕ) * ν ^ (18:ℕ) - 84254688 * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 5101056 * s ^ (2:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i16 (e s ν : ℝ) : ℝ :=
  2652 * e ^ (6:ℕ) * s ^ (17:ℕ) + 304740 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 9714384 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 122649384 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 643497660 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 1195032852 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 52278360 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 1463623776 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 851129856 * e ^ (6:ℕ) * s * ν ^ (16:ℕ)
  + 2652 * e ^ (5:ℕ) * s ^ (18:ℕ) + 372402 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  + 13251870 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) + 189693516 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 1241973720 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 3893714442 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 6060864462 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 4656377880 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 1543504896 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 119439360 * e ^ (5:ℕ) * ν ^ (18:ℕ)
  + 44308 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 2736984 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 60885468 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 635786720 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 3315725580 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 8492673528 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 10329697924 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 5611852368 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 1036696320 * e ^ (4:ℕ) * s * ν ^ (18:ℕ)
  - 29528 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) - 958908 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 5593140 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 70424216 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 780811200 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 2238374772 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 1943933452 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 13543440 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) - 355152384 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 69672960 * e ^ (3:ℕ) * ν ^ (20:ℕ) - 47708 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 1609548 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 20552760 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 124680664 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 369729420 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 523666908 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 261396128 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ) + 80262720 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 82031616 * e ^ (2:ℕ) * s * ν ^ (20:ℕ) - 3476 * e * s ^ (18:ℕ) * ν ^ (4:ℕ)
  - 122958 * e * s ^ (16:ℕ) * ν ^ (6:ℕ) + 1435374 * e * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 55766540 * e * s ^ (12:ℕ) * ν ^ (10:ℕ) + 363260040 * e * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 413679114 * e * s ^ (8:ℕ) * ν ^ (14:ℕ) - 1465311938 * e * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 3117401256 * e * s ^ (4:ℕ) * ν ^ (18:ℕ) - 1676851200 * e * s ^ (2:ℕ) * ν ^ (20:ℕ)
  - 129392640 * e * ν ^ (22:ℕ) - 6708 * s ^ (17:ℕ) * ν ^ (6:ℕ) - 503712 * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 10545732 * s ^ (13:ℕ) * ν ^ (10:ℕ) - 91552848 * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 371640060 * s ^ (9:ℕ) * ν ^ (14:ℕ) - 764277408 * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 772663692 * s ^ (5:ℕ) * ν ^ (18:ℕ) - 341093232 * s ^ (3:ℕ) * ν ^ (20:ℕ)
  - 42571008 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i17 (e s ν : ℝ) : ℝ :=
  3384 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 150408 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 2467872 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 18490896 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 60282360 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ) + 42442344 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 163038672 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 320807808 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 189298944 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 29859840 * e ^ (3:ℕ) * ν ^ (20:ℕ)
  + 16248 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) + 697896 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 11312064 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) + 89288592 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 367572600 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 793400328 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 862404816 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 431573184 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 73654272 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  + 1704 * e * s ^ (18:ℕ) * ν ^ (4:ℕ) + 111528 * e * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 2503152 * e * s ^ (14:ℕ) * ν ^ (8:ℕ) + 24790416 * e * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 112195080 * e * s ^ (10:ℕ) * ν ^ (12:ℕ) + 205659144 * e * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 76831968 * e * s ^ (6:ℕ) * ν ^ (16:ℕ) - 154093248 * e * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 144923904 * e * s ^ (2:ℕ) * ν ^ (20:ℕ) - 29859840 * e * ν ^ (22:ℕ)
  + 1368 * s ^ (17:ℕ) * ν ^ (6:ℕ) + 133416 * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 3511584 * s ^ (13:ℕ) * ν ^ (10:ℕ) + 38533392 * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 196121880 * s ^ (9:ℕ) * ν ^ (14:ℕ) + 461474568 * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 493349616 * s ^ (5:ℕ) * ν ^ (18:ℕ) + 214242624 * s ^ (3:ℕ) * ν ^ (20:ℕ)
  + 21399552 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i18 (e s ν : ℝ) : ℝ :=
  -(1326 * e ^ (5:ℕ) * s ^ (17:ℕ)) - 152370 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 4857192 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 61324692 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 321748830 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) - 597516426 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 26139180 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) + 731811888 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 425564928 * e ^ (5:ℕ) * s * ν ^ (16:ℕ) - 1326 * e ^ (4:ℕ) * s ^ (18:ℕ)
  - 150135 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) - 5144877 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 75882282 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 542729640 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 1977435531 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 3707607405 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 3363963972 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 1221668352 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 59719680 * e ^ (4:ℕ) * ν ^ (18:ℕ)
  + 5909 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) - 38703 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 8830926 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 164523470 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 1155753975 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 3550301091 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 5021731648 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 3245625936 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 774178560 * e ^ (3:ℕ) * s * ν ^ (18:ℕ)
  + 11837 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 500619 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 7157556 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 45452158 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 180693045 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 678392847 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 1649881994 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 1690146456 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 467261568 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 109486080 * e ^ (2:ℕ) * ν ^ (20:ℕ)
  + 37839 * e * s ^ (17:ℕ) * ν ^ (4:ℕ) + 1762479 * e * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 26060130 * e * s ^ (13:ℕ) * ν ^ (8:ℕ) + 147960222 * e * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 319301955 * e * s ^ (9:ℕ) * ν ^ (12:ℕ) + 364657059 * e * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 724789884 * e * s ^ (5:ℕ) * ν ^ (16:ℕ) + 1037341440 * e * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 481531392 * e * s * ν ^ (20:ℕ) - 6249 * s ^ (18:ℕ) * ν ^ (4:ℕ)
  - 279162 * s ^ (16:ℕ) * ν ^ (6:ℕ) - 4261599 * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 26683440 * s ^ (12:ℕ) * ν ^ (10:ℕ) - 57092535 * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 73694286 * s ^ (8:ℕ) * ν ^ (14:ℕ) + 526734303 * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 823253436 * s ^ (4:ℕ) * ν ^ (18:ℕ) + 514097280 * s ^ (2:ℕ) * ν ^ (20:ℕ)
  + 109486080 * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i19 (e s ν : ℝ) : ℝ :=
  3384 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 150408 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 2467872 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 18490896 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 60282360 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ) + 42442344 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 163038672 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 320807808 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 189298944 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 29859840 * e ^ (3:ℕ) * ν ^ (20:ℕ)
  + 25224 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) + 1057608 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 16900272 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 130893456 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 518665320 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 1048221864 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 1059841248 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 489411072 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 74151936 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  - 4392 * e * s ^ (18:ℕ) * ν ^ (4:ℕ) - 132984 * e * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 1141056 * e * s ^ (14:ℕ) * ν ^ (8:ℕ) + 1024272 * e * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 56485080 * e * s ^ (10:ℕ) * ν ^ (12:ℕ) + 248710248 * e * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 412002576 * e * s ^ (6:ℕ) * ν ^ (16:ℕ) + 322602624 * e * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 134721792 * e * s ^ (2:ℕ) * ν ^ (20:ℕ) + 29859840 * e * ν ^ (22:ℕ)
  - 7608 * s ^ (17:ℕ) * ν ^ (6:ℕ) - 226296 * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 2076624 * s ^ (13:ℕ) * ν ^ (10:ℕ) - 3071472 * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 45029160 * s ^ (9:ℕ) * ν ^ (14:ℕ) + 206653032 * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 295913184 * s ^ (5:ℕ) * ν ^ (18:ℕ) + 156404736 * s ^ (3:ℕ) * ν ^ (20:ℕ)
  + 20901888 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i20 (e s ν : ℝ) : ℝ :=
  -(3384 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)) - 150408 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 2467872 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 18490896 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 60282360 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ) - 42442344 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 163038672 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 320807808 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 189298944 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 29859840 * e ^ (2:ℕ) * ν ^ (20:ℕ)
  - 17616 * e * s ^ (17:ℕ) * ν ^ (4:ℕ) - 831312 * e * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 14823648 * e * s ^ (13:ℕ) * ν ^ (8:ℕ) - 127821984 * e * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 563694480 * e * s ^ (9:ℕ) * ν ^ (12:ℕ) - 1254874896 * e * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 1355754432 * e * s ^ (5:ℕ) * ν ^ (16:ℕ) - 645815808 * e * s ^ (3:ℕ) * ν ^ (18:ℕ)
  - 95053824 * e * s * ν ^ (20:ℕ) + 3384 * s ^ (18:ℕ) * ν ^ (4:ℕ)
  + 150408 * s ^ (16:ℕ) * ν ^ (6:ℕ) + 2467872 * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 18490896 * s ^ (12:ℕ) * ν ^ (10:ℕ) + 60282360 * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 42442344 * s ^ (8:ℕ) * ν ^ (14:ℕ) - 163038672 * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 320807808 * s ^ (4:ℕ) * ν ^ (18:ℕ) - 189298944 * s ^ (2:ℕ) * ν ^ (20:ℕ)
  - 29859840 * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i21 (e s ν : ℝ) : ℝ :=
  -(221 * e ^ (5:ℕ) * s ^ (17:ℕ)) - 25395 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 809532 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 10220782 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 53624805 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) - 99586071 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 4356530 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) + 121968648 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 70927488 * e ^ (5:ℕ) * s * ν ^ (16:ℕ) - 14655 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  - 665055 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) - 10328130 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 69437310 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ) - 217245555 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 331421715 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 251056380 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 87073920 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  - 9953280 * e ^ (4:ℕ) * ν ^ (18:ℕ) + 2342 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)
  + 21282 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) - 1334160 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  - 26549804 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ) - 173311770 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 439442118 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 397070428 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ) - 44447760 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 61295616 * e ^ (3:ℕ) * s * ν ^ (18:ℕ) - 12342 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 704646 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 12096612 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 84249420 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 264166110 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 393095502 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 284302056 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) - 92480832 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 9953280 * e ^ (2:ℕ) * ν ^ (20:ℕ) + 2563 * e * s ^ (17:ℕ) * ν ^ (4:ℕ)
  + 46677 * e * s ^ (15:ℕ) * ν ^ (6:ℕ) - 524628 * e * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 16329022 * e * s ^ (11:ℕ) * ν ^ (10:ℕ) - 119686965 * e * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 339856047 * e * s ^ (7:ℕ) * ν ^ (14:ℕ) - 392713898 * e * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 166416408 * e * s ^ (3:ℕ) * ν ^ (18:ℕ) - 9631872 * e * s * ν ^ (20:ℕ)
  + 2313 * s ^ (16:ℕ) * ν ^ (6:ℕ) - 39591 * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 1768482 * s ^ (12:ℕ) * ν ^ (10:ℕ) - 14812110 * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 46920555 * s ^ (8:ℕ) * ν ^ (14:ℕ) - 61673787 * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 33245676 * s ^ (4:ℕ) * ν ^ (18:ℕ) - 5406912 * s ^ (2:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i22 (e s ν : ℝ) : ℝ :=
  663 * e ^ (4:ℕ) * s ^ (17:ℕ) + 76185 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 2428596 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 30662346 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 160874415 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) + 298758213 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 13069590 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) - 365905944 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 212782464 * e ^ (4:ℕ) * s * ν ^ (16:ℕ) + 25932 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  + 1254636 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) + 21502152 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 169183320 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 667025820 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 1332852732 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 1271056656 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 486179712 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 29859840 * e ^ (3:ℕ) * ν ^ (18:ℕ)
  - 7046 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) - 157074 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 1380096 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 53733644 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 409673370 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 1151013654 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 1232745676 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 391799376 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 47402496 * e ^ (2:ℕ) * s * ν ^ (18:ℕ)
  - 8004 * e * s ^ (16:ℕ) * ν ^ (4:ℕ) + 3708 * e * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 4382856 * e * s ^ (12:ℕ) * ν ^ (8:ℕ) + 59932920 * e * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 326375820 * e * s ^ (8:ℕ) * ν ^ (12:ℕ) + 793356876 * e * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 835435248 * e * s ^ (4:ℕ) * ν ^ (16:ℕ) + 322845696 * e * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 9953280 * e * ν ^ (20:ℕ) - 2141 * s ^ (17:ℕ) * ν ^ (4:ℕ) - 89115 * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 478692 * s ^ (13:ℕ) * ν ^ (8:ℕ) + 10854818 * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 116674635 * s ^ (9:ℕ) * ν ^ (12:ℕ) + 371715489 * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 442961350 * s ^ (5:ℕ) * ν ^ (16:ℕ) + 180935208 * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 4261248 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i23 (e s ν : ℝ) : ℝ :=
  -(663 * e ^ (3:ℕ) * s ^ (17:ℕ)) - 76185 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 2428596 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 30662346 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 160874415 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) - 298758213 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 13069590 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) + 365905944 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 212782464 * e ^ (3:ℕ) * s * ν ^ (16:ℕ) - 7899 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  - 514107 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) - 12019914 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 130054710 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 682314975 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 1671440319 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 1788944172 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 711137664 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 29859840 * e ^ (2:ℕ) * ν ^ (18:ℕ)
  + 4925 * e * s ^ (17:ℕ) * ν ^ (2:ℕ) + 161187 * e * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 763596 * e * s ^ (13:ℕ) * ν ^ (6:ℕ) - 16963058 * e * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 182736795 * e * s ^ (9:ℕ) * ν ^ (10:ℕ) - 611985465 * e * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 831318718 * e * s ^ (5:ℕ) * ν ^ (14:ℕ) - 469320264 * e * s ^ (3:ℕ) * ν ^ (16:ℕ)
  - 84820608 * e * s * ν ^ (18:ℕ) + 18033 * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 740529 * s ^ (14:ℕ) * ν ^ (6:ℕ) + 9482238 * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 39128610 * s ^ (10:ℕ) * ν ^ (10:ℕ) - 15289155 * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 338587587 * s ^ (6:ℕ) * ν ^ (14:ℕ) - 517887516 * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 224957952 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3i24 (e s ν : ℝ) : ℝ :=
  221 * e ^ (2:ℕ) * s ^ (17:ℕ) + 25395 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 809532 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 10220782 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 53624805 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) + 99586071 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 4356530 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) - 121968648 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 70927488 * e ^ (2:ℕ) * s * ν ^ (16:ℕ) - 3378 * e * s ^ (16:ℕ) * ν ^ (2:ℕ)
  - 75474 * e * s ^ (14:ℕ) * ν ^ (4:ℕ) + 845892 * e * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 30308700 * e * s ^ (10:ℕ) * ν ^ (8:ℕ) + 232534710 * e * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 670009302 * e * s ^ (6:ℕ) * ν ^ (12:ℕ) + 768943896 * e * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 312031872 * e * s ^ (2:ℕ) * ν ^ (16:ℕ) + 9953280 * e * ν ^ (18:ℕ)
  - 221 * s ^ (17:ℕ) * ν ^ (2:ℕ) - 25395 * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 809532 * s ^ (13:ℕ) * ν ^ (6:ℕ) - 10220782 * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 53624805 * s ^ (9:ℕ) * ν ^ (10:ℕ) - 99586071 * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 4356530 * s ^ (5:ℕ) * ν ^ (14:ℕ) + 121968648 * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 70927488 * s * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r0 (e s ν : ℝ) : ℝ :=
  -(1310400 * e ^ (7:ℕ) * s ^ (18:ℕ) * ν ^ (7:ℕ)) - 46474560 * e ^ (7:ℕ) * s ^ (16:ℕ) * ν ^ (9:ℕ)
  - 533347200 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (11:ℕ)
  - 1859495040 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (13:ℕ)
  + 3884604480 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (15:ℕ)
  + 26164278720 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (17:ℕ)
  + 10252961280 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (19:ℕ)
  - 58251985920 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (21:ℕ)
  - 4598415360 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (23:ℕ) - 1847520 * e ^ (6:ℕ) * s ^ (19:ℕ) * ν ^ (7:ℕ)
  - 60504480 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (9:ℕ)
  - 561228480 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (11:ℕ)
  - 74733120 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (13:ℕ)
  + 19781304480 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (15:ℕ)
  + 66504192480 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (17:ℕ)
  + 19741489920 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (19:ℕ)
  - 122068247040 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (21:ℕ)
  - 13918003200 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (23:ℕ) + 16243752960 * e ^ (6:ℕ) * s * ν ^ (25:ℕ)
  - 537120 * e ^ (5:ℕ) * s ^ (20:ℕ) * ν ^ (7:ℕ) - 16575840 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (9:ℕ)
  - 126584640 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (11:ℕ)
  + 423581760 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (13:ℕ)
  + 7829382240 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (15:ℕ)
  + 21836662560 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (17:ℕ)
  + 3500524800 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (19:ℕ)
  - 44648133120 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (21:ℕ)
  - 5658439680 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (23:ℕ)
  + 49447895040 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (25:ℕ)
  - 3620160 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (9:ℕ) - 125985600 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (11:ℕ)
  - 1380862080 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (13:ℕ)
  - 3842432640 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (15:ℕ)
  + 19295087040 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (17:ℕ)
  + 104172972480 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (19:ℕ)
  + 112443310080 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (21:ℕ)
  - 49314309120 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (23:ℕ)
  + 321822720 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (25:ℕ) - 6210846720 * e ^ (4:ℕ) * s * ν ^ (27:ℕ)
  - 1074240 * e ^ (3:ℕ) * s ^ (20:ℕ) * ν ^ (9:ℕ) - 27976320 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (11:ℕ)
  - 56514240 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (13:ℕ)
  + 3472392960 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (15:ℕ)
  + 30411685440 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (17:ℕ)
  + 75086110080 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (19:ℕ)
  + 26055334080 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (21:ℕ)
  - 60952573440 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (23:ℕ)
  + 56660290560 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (25:ℕ)
  + 9495429120 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (27:ℕ)
  - 1231200 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (11:ℕ) - 50084640 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (13:ℕ)
  - 744292800 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (15:ℕ)
  - 4946529600 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (17:ℕ)
  - 13173228000 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (19:ℕ)
  + 2601214560 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (21:ℕ)
  + 75809537280 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (23:ℕ)
  + 100383413760 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (25:ℕ)
  - 7856455680 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (27:ℕ) - 22454599680 * e ^ (2:ℕ) * s * ν ^ (29:ℕ)
  - 537120 * e * s ^ (20:ℕ) * ν ^ (11:ℕ) - 12710880 * e * s ^ (18:ℕ) * ν ^ (13:ℕ)
  + 23595840 * e * s ^ (16:ℕ) * ν ^ (15:ℕ) + 2515464000 * e * s ^ (14:ℕ) * ν ^ (17:ℕ)
  + 20722808160 * e * s ^ (12:ℕ) * ν ^ (19:ℕ) + 57134052000 * e * s ^ (10:ℕ) * ν ^ (21:ℕ)
  + 48719088000 * e * s ^ (8:ℕ) * ν ^ (23:ℕ) - 6051479040 * e * s ^ (6:ℕ) * ν ^ (25:ℕ)
  + 4066744320 * e * s ^ (4:ℕ) * ν ^ (27:ℕ) - 44550881280 * e * s ^ (2:ℕ) * ν ^ (29:ℕ)
  + 541440 * s ^ (19:ℕ) * ν ^ (13:ℕ) + 15396480 * s ^ (17:ℕ) * ν ^ (15:ℕ)
  + 75340800 * s ^ (15:ℕ) * ν ^ (17:ℕ) - 1178830080 * s ^ (13:ℕ) * ν ^ (19:ℕ)
  - 12687010560 * s ^ (11:ℕ) * ν ^ (21:ℕ) - 35067565440 * s ^ (9:ℕ) * ν ^ (23:ℕ)
  - 16892282880 * s ^ (7:ℕ) * ν ^ (25:ℕ) + 27629475840 * s ^ (5:ℕ) * ν ^ (27:ℕ)
  - 22096281600 * s ^ (3:ℕ) * ν ^ (29:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r1 (e s ν : ℝ) : ℝ :=
  -(655200 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (7:ℕ)) - 23237280 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (9:ℕ)
  - 266673600 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (11:ℕ)
  - 929747520 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (13:ℕ)
  + 1942302240 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (15:ℕ)
  + 13082139360 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (17:ℕ)
  + 5126480640 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (19:ℕ)
  - 29125992960 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (21:ℕ)
  - 2299207680 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (23:ℕ) - 332640 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (7:ℕ)
  - 8497440 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (9:ℕ) - 9201600 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (11:ℕ)
  + 1231416000 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (13:ℕ)
  + 10752959520 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (15:ℕ)
  + 27942058080 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (17:ℕ)
  + 9487722240 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (19:ℕ)
  - 36952312320 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (21:ℕ)
  - 786309120 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (23:ℕ) + 5733089280 * e ^ (4:ℕ) * s * ν ^ (25:ℕ)
  - 1005120 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (9:ℕ) - 36884160 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (11:ℕ)
  - 455967360 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (13:ℕ)
  - 2054494080 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (15:ℕ)
  - 675604800 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (17:ℕ)
  + 10706817600 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (19:ℕ)
  - 4629081600 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (21:ℕ)
  - 51343580160 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (23:ℕ)
  + 6031687680 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (25:ℕ) - 745920 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (9:ℕ)
  - 18987840 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (11:ℕ)
  - 17712000 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (13:ℕ)
  + 2815597440 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (15:ℕ)
  + 24715218240 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (17:ℕ)
  + 66937406400 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (19:ℕ)
  + 37909923840 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (21:ℕ)
  - 60015744000 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (23:ℕ)
  - 7501455360 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (25:ℕ) + 2388787200 * e ^ (2:ℕ) * s * ν ^ (27:ℕ)
  - 349920 * e * s ^ (18:ℕ) * ν ^ (11:ℕ) - 13646880 * e * s ^ (16:ℕ) * ν ^ (13:ℕ)
  - 189293760 * e * s ^ (14:ℕ) * ν ^ (15:ℕ) - 1124746560 * e * s ^ (12:ℕ) * ν ^ (17:ℕ)
  - 2617907040 * e * s ^ (10:ℕ) * ν ^ (19:ℕ) - 2375321760 * e * s ^ (8:ℕ) * ν ^ (21:ℕ)
  - 9755562240 * e * s ^ (6:ℕ) * ν ^ (23:ℕ) - 22217587200 * e * s ^ (4:ℕ) * ν ^ (25:ℕ)
  + 8330895360 * e * s ^ (2:ℕ) * ν ^ (27:ℕ) - 413280 * s ^ (19:ℕ) * ν ^ (11:ℕ)
  - 10490400 * s ^ (17:ℕ) * ν ^ (13:ℕ) - 8510400 * s ^ (15:ℕ) * ν ^ (15:ℕ)
  + 1584181440 * s ^ (13:ℕ) * ν ^ (17:ℕ) + 13962258720 * s ^ (11:ℕ) * ν ^ (19:ℕ)
  + 38995348320 * s ^ (9:ℕ) * ν ^ (21:ℕ) + 28422201600 * s ^ (7:ℕ) * ν ^ (23:ℕ)
  - 23063431680 * s ^ (5:ℕ) * ν ^ (25:ℕ) - 6715146240 * s ^ (3:ℕ) * ν ^ (27:ℕ)
  - 3344302080 * s * ν ^ (29:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r2 (e s ν : ℝ) : ℝ :=
  655200 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (7:ℕ) + 23237280 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (9:ℕ)
  + 266673600 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (11:ℕ)
  + 929747520 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (13:ℕ)
  - 1942302240 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (15:ℕ)
  - 13082139360 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (17:ℕ)
  - 5126480640 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (19:ℕ)
  + 29125992960 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (21:ℕ)
  + 2299207680 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (23:ℕ) + 178560 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (7:ℕ)
  + 5074560 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (9:ℕ) + 27751680 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (11:ℕ)
  - 276675840 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (13:ℕ)
  - 2690939520 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (15:ℕ)
  - 3098874240 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (17:ℕ)
  + 14726108160 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (19:ℕ)
  + 34397890560 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (21:ℕ)
  + 11320197120 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (23:ℕ) - 7644119040 * e ^ (3:ℕ) * s * ν ^ (25:ℕ)
  + 2185920 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (9:ℕ) + 80170560 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (11:ℕ)
  + 992373120 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (13:ℕ)
  + 4508542080 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (15:ℕ)
  + 1486226880 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (17:ℕ)
  - 30532075200 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (19:ℕ)
  - 46789194240 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (21:ℕ)
  + 88335360 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (23:ℕ)
  - 24544788480 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (25:ℕ) + 270720 * e * s ^ (19:ℕ) * ν ^ (9:ℕ)
  + 6917760 * e * s ^ (17:ℕ) * ν ^ (11:ℕ) + 10609920 * e * s ^ (15:ℕ) * ν ^ (13:ℕ)
  - 901889280 * e * s ^ (13:ℕ) * ν ^ (15:ℕ) - 7795221120 * e * s ^ (11:ℕ) * ν ^ (17:ℕ)
  - 21353742720 * e * s ^ (9:ℕ) * ν ^ (19:ℕ) - 24210201600 * e * s ^ (7:ℕ) * ν ^ (21:ℕ)
  - 8027228160 * e * s ^ (5:ℕ) * ν ^ (23:ℕ) + 6496174080 * e * s ^ (3:ℕ) * ν ^ (25:ℕ)
  + 4777574400 * e * s * ν ^ (27:ℕ) + 1830240 * s ^ (18:ℕ) * ν ^ (11:ℕ)
  + 64605600 * s ^ (16:ℕ) * ν ^ (13:ℕ) + 738002880 * s ^ (14:ℕ) * ν ^ (15:ℕ)
  + 2593465920 * s ^ (12:ℕ) * ν ^ (17:ℕ) - 4897182240 * s ^ (10:ℕ) * ν ^ (19:ℕ)
  - 37217495520 * s ^ (8:ℕ) * ν ^ (21:ℕ) - 46802384640 * s ^ (6:ℕ) * ν ^ (23:ℕ)
  + 5964710400 * s ^ (4:ℕ) * ν ^ (25:ℕ) + 865935360 * s ^ (2:ℕ) * ν ^ (27:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r3 (e s ν : ℝ) : ℝ :=
  -(13512 * e ^ (11:ℕ) * s ^ (16:ℕ) * ν) - 301896 * e ^ (11:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 3383568 * e ^ (11:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ)
  + 121234800 * e ^ (11:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 930138840 * e ^ (11:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  + 2680037208 * e ^ (11:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 3075775584 * e ^ (11:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 1248127488 * e ^ (11:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 39813120 * e ^ (11:ℕ) * ν ^ (17:ℕ)
  - 52596 * e ^ (10:ℕ) * s ^ (17:ℕ) * ν - 1482012 * e ^ (10:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  + 528192 * e ^ (10:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) + 295422696 * e ^ (10:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 2619642060 * e ^ (10:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 8268221844 * e ^ (10:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 10846398888 * e ^ (10:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 5902709472 * e ^ (10:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 998355456 * e ^ (10:ℕ) * s * ν ^ (17:ℕ)
  - 76716 * e ^ (9:ℕ) * s ^ (18:ℕ) * ν - 2683134 * e ^ (9:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ)
  - 21364794 * e ^ (9:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ) + 102302604 * e ^ (9:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ)
  + 1693833120 * e ^ (9:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 5736602394 * e ^ (9:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  + 6875879526 * e ^ (9:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 2606171256 * e ^ (9:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 195457536 * e ^ (9:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) - 89579520 * e ^ (9:ℕ) * ν ^ (19:ℕ)
  - 49692 * e ^ (8:ℕ) * s ^ (19:ℕ) * ν - 2214093 * e ^ (8:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ)
  - 33912891 * e ^ (8:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ) - 228471576 * e ^ (8:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ)
  - 779939178 * e ^ (8:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 1811872557 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  - 3997328583 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 6591894366 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 5690302056 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) - 1867079808 * e ^ (8:ℕ) * s * ν ^ (19:ℕ)
  - 12060 * e ^ (7:ℕ) * s ^ (20:ℕ) * ν - 826143 * e ^ (7:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ)
  - 19882827 * e ^ (7:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ) - 208001682 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ)
  - 929768178 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  - 1559108115 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  - 2115181143 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  - 7781717292 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 11980533312 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 5555443968 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) - 59719680 * e ^ (7:ℕ) * ν ^ (21:ℕ)
  - 143859 * e ^ (6:ℕ) * s ^ (19:ℕ) * ν ^ (3:ℕ) - 5917464 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (5:ℕ)
  - 75133683 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ) - 333228336 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ)
  - 640245753 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 3742261344 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ)
  - 16497573969 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 26204726808 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ)
  - 16204027536 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ) - 3130990848 * e ^ (6:ℕ) * s * ν ^ (21:ℕ)
  - 28791 * e ^ (5:ℕ) * s ^ (20:ℕ) * ν ^ (3:ℕ) - 1589958 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (5:ℕ)
  - 29390061 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (7:ℕ) - 254025180 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (9:ℕ)
  - 1254737745 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (11:ℕ)
  - 4164072486 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (13:ℕ)
  - 9641775483 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 13556004696 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (17:ℕ)
  - 9860352240 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (19:ℕ)
  - 2770778880 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (21:ℕ) + 39813120 * e ^ (5:ℕ) * ν ^ (23:ℕ)
  - 170010 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (5:ℕ) - 6569487 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (7:ℕ)
  - 75467169 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (9:ℕ)
  - 195016266 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (11:ℕ)
  + 994952772 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (13:ℕ)
  + 4509798525 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (15:ℕ)
  + 5023306503 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (17:ℕ)
  + 2872361196 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (19:ℕ)
  + 3046379904 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (21:ℕ) + 1808428032 * e ^ (4:ℕ) * s * ν ^ (23:ℕ)
  - 18162 * e ^ (3:ℕ) * s ^ (20:ℕ) * ν ^ (5:ℕ) - 953271 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (7:ℕ)
  - 10813977 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (9:ℕ) + 1685070 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (11:ℕ)
  + 392383260 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (13:ℕ)
  + 1245656133 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (15:ℕ)
  + 2244443679 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (17:ℕ)
  + 6267397428 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (19:ℕ)
  + 8601919200 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (21:ℕ)
  + 3415530240 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (23:ℕ) - 298598400 * e ^ (3:ℕ) * ν ^ (25:ℕ)
  - 91011 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (7:ℕ) - 3186174 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (9:ℕ)
  - 38125593 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (11:ℕ)
  - 144323988 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (13:ℕ)
  + 289352811 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (15:ℕ)
  + 3387390354 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (17:ℕ)
  + 9566238561 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (19:ℕ)
  + 12535583712 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (21:ℕ)
  + 7851514032 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (23:ℕ) + 1893424896 * e ^ (2:ℕ) * s * ν ^ (25:ℕ)
  - 1431 * e * s ^ (20:ℕ) * ν ^ (7:ℕ) - 112740 * e * s ^ (18:ℕ) * ν ^ (9:ℕ)
  + 1362879 * e * s ^ (16:ℕ) * ν ^ (11:ℕ) + 68771466 * e * s ^ (14:ℕ) * ν ^ (13:ℕ)
  + 618433791 * e * s ^ (12:ℕ) * ν ^ (15:ℕ) + 2278022184 * e * s ^ (10:ℕ) * ν ^ (17:ℕ)
  + 4964574465 * e * s ^ (8:ℕ) * ν ^ (19:ℕ) + 7845842514 * e * s ^ (6:ℕ) * ν ^ (21:ℕ)
  + 6951342456 * e * s ^ (4:ℕ) * ν ^ (23:ℕ) + 2074450176 * e * s ^ (2:ℕ) * ν ^ (25:ℕ)
  - 268738560 * e * ν ^ (27:ℕ) - 15168 * s ^ (19:ℕ) * ν ^ (9:ℕ) - 372654 * s ^ (17:ℕ) * ν ^ (11:ℕ)
  - 5361228 * s ^ (15:ℕ) * ν ^ (13:ℕ) - 53536290 * s ^ (13:ℕ) * ν ^ (15:ℕ)
  - 270483840 * s ^ (11:ℕ) * ν ^ (17:ℕ) - 433154898 * s ^ (9:ℕ) * ν ^ (19:ℕ)
  + 310908516 * s ^ (7:ℕ) * ν ^ (21:ℕ) + 896788962 * s ^ (5:ℕ) * ν ^ (23:ℕ)
  + 194118120 * s ^ (3:ℕ) * ν ^ (25:ℕ) - 180558720 * s * ν ^ (27:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r4 (e s ν : ℝ) : ℝ :=
  52848 * e ^ (8:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) + 2493936 * e ^ (8:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 44470944 * e ^ (8:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) + 383465952 * e ^ (8:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 1691083440 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 3764624688 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 4067263296 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 1937447424 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) + 285161472 * e ^ (8:ℕ) * s * ν ^ (19:ℕ)
  + 70872 * e ^ (7:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) + 3620664 * e ^ (7:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  + 69704496 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) + 651781488 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 3160887480 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 7969384152 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 10379638464 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 6868094976 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 2121458688 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) + 238878720 * e ^ (7:ℕ) * ν ^ (21:ℕ)
  - 16800 * e ^ (6:ℕ) * s ^ (19:ℕ) * ν ^ (3:ℕ) - 478608 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (5:ℕ)
  - 4030416 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ) - 7492224 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ)
  - 345792 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ) - 348581520 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ)
  - 1753497168 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 2833321056 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ)
  - 1819165824 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ) - 387182592 * e ^ (6:ℕ) * s * ν ^ (21:ℕ)
  - 34824 * e ^ (5:ℕ) * s ^ (20:ℕ) * ν ^ (3:ℕ) - 1539144 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (5:ℕ)
  - 26022384 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (7:ℕ) - 219981264 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (9:ℕ)
  - 1040322024 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (11:ℕ)
  - 3082855464 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (13:ℕ)
  - 6420988704 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 9219991104 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (17:ℕ)
  - 8053755264 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (19:ℕ)
  - 3613953024 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (21:ℕ) - 597196800 * e ^ (5:ℕ) * ν ^ (23:ℕ)
  + 22896 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (5:ℕ) + 1707072 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (7:ℕ)
  + 36869328 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (9:ℕ)
  + 333617184 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (11:ℕ)
  + 1306108560 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (13:ℕ)
  + 1661435136 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (15:ℕ)
  - 1337886288 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (17:ℕ)
  - 4202831712 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (19:ℕ)
  - 2519738496 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (21:ℕ) - 308551680 * e ^ (4:ℕ) * s * ν ^ (23:ℕ)
  - 43296 * e ^ (3:ℕ) * s ^ (20:ℕ) * ν ^ (5:ℕ) - 1784952 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (7:ℕ)
  - 28774008 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (9:ℕ)
  - 245295984 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (11:ℕ)
  - 1293526800 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (13:ℕ)
  - 4594786776 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (15:ℕ)
  - 10369660632 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (17:ℕ)
  - 13282250688 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (19:ℕ)
  - 9129037824 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (21:ℕ)
  - 3174681600 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (23:ℕ) - 477757440 * e ^ (3:ℕ) * ν ^ (25:ℕ)
  + 19296 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (7:ℕ) + 1852464 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (9:ℕ)
  + 42324912 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (11:ℕ)
  + 400409280 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (13:ℕ)
  + 1791578688 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (15:ℕ)
  + 4035539376 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (17:ℕ)
  + 4865254704 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (19:ℕ)
  + 3030291552 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (21:ℕ)
  + 769910400 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (23:ℕ) + 995328 * e ^ (2:ℕ) * s * ν ^ (25:ℕ)
  - 8472 * e * s ^ (20:ℕ) * ν ^ (7:ℕ) - 174936 * e * s ^ (18:ℕ) * ν ^ (9:ℕ)
  + 869040 * e * s ^ (16:ℕ) * ν ^ (11:ℕ) + 44389776 * e * s ^ (14:ℕ) * ν ^ (13:ℕ)
  + 398576712 * e * s ^ (12:ℕ) * ν ^ (15:ℕ) + 1648956168 * e * s ^ (10:ℕ) * ν ^ (17:ℕ)
  + 4020712224 * e * s ^ (8:ℕ) * ν ^ (19:ℕ) + 6317378880 * e * s ^ (6:ℕ) * ν ^ (21:ℕ)
  + 5792812416 * e * s ^ (4:ℕ) * ν ^ (23:ℕ) + 2560730112 * e * s ^ (2:ℕ) * ν ^ (25:ℕ)
  + 358318080 * e * ν ^ (27:ℕ) - 20400 * s ^ (19:ℕ) * ν ^ (9:ℕ) - 386064 * s ^ (17:ℕ) * ν ^ (11:ℕ)
  - 1068768 * s ^ (15:ℕ) * ν ^ (13:ℕ) + 14828928 * s ^ (13:ℕ) * ν ^ (15:ℕ)
  + 101658384 * s ^ (11:ℕ) * ν ^ (17:ℕ) + 334439280 * s ^ (9:ℕ) * ν ^ (19:ℕ)
  + 685019136 * s ^ (7:ℕ) * ν ^ (21:ℕ) + 332538912 * s ^ (5:ℕ) * ν ^ (23:ℕ)
  - 466964352 * s ^ (3:ℕ) * ν ^ (25:ℕ) - 362797056 * s * ν ^ (27:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r5 (e s ν : ℝ) : ℝ :=
  -(17280 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (5:ℕ)) - 725760 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (7:ℕ)
  - 11456640 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (9:ℕ) - 86814720 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (11:ℕ)
  - 336182400 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (13:ℕ)
  - 681281280 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 737804160 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (17:ℕ)
  - 406218240 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (19:ℕ) - 89579520 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (21:ℕ)
  - 10080 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (5:ℕ) - 437760 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (7:ℕ)
  - 7287840 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (9:ℕ) - 60189120 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (11:ℕ)
  - 268452000 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (13:ℕ)
  - 677566080 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (15:ℕ)
  - 998120160 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (17:ℕ)
  - 851797440 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (19:ℕ)
  - 390769920 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (21:ℕ) - 74649600 * e ^ (4:ℕ) * s * ν ^ (23:ℕ)
  + 7200 * e ^ (3:ℕ) * s ^ (20:ℕ) * ν ^ (5:ℕ) + 313920 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (7:ℕ)
  + 5257440 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (9:ℕ) + 43810560 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (11:ℕ)
  + 197952480 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (13:ℕ)
  + 507988800 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (15:ℕ)
  + 761605920 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (17:ℕ)
  + 661127040 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (19:ℕ)
  + 308136960 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (21:ℕ) + 59719680 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (23:ℕ)
  - 18720 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (7:ℕ) - 774720 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (9:ℕ)
  - 11927520 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (11:ℕ)
  - 86411520 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (13:ℕ)
  - 306321120 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (15:ℕ)
  - 513933120 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (17:ℕ)
  - 345100320 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (19:ℕ) + 51799680 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (21:ℕ)
  + 173767680 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (23:ℕ) + 59719680 * e ^ (2:ℕ) * s * ν ^ (25:ℕ)
  + 7200 * e * s ^ (20:ℕ) * ν ^ (7:ℕ) + 331200 * e * s ^ (18:ℕ) * ν ^ (9:ℕ)
  + 5983200 * e * s ^ (16:ℕ) * ν ^ (11:ℕ) + 55267200 * e * s ^ (14:ℕ) * ν ^ (13:ℕ)
  + 284767200 * e * s ^ (12:ℕ) * ν ^ (15:ℕ) + 844171200 * e * s ^ (10:ℕ) * ν ^ (17:ℕ)
  + 1442887200 * e * s ^ (8:ℕ) * ν ^ (19:ℕ) + 1398931200 * e * s ^ (6:ℕ) * ν ^ (21:ℕ)
  + 714355200 * e * s ^ (4:ℕ) * ν ^ (23:ℕ) + 149299200 * e * s ^ (2:ℕ) * ν ^ (25:ℕ)
  - 8640 * s ^ (19:ℕ) * ν ^ (9:ℕ) - 336960 * s ^ (17:ℕ) * ν ^ (11:ℕ)
  - 4639680 * s ^ (15:ℕ) * ν ^ (13:ℕ) - 26222400 * s ^ (13:ℕ) * ν ^ (15:ℕ)
  - 37869120 * s ^ (11:ℕ) * ν ^ (17:ℕ) + 163632960 * s ^ (9:ℕ) * ν ^ (19:ℕ)
  + 653019840 * s ^ (7:ℕ) * ν ^ (21:ℕ) + 903597120 * s ^ (5:ℕ) * ν ^ (23:ℕ)
  + 564537600 * s ^ (3:ℕ) * ν ^ (25:ℕ) + 134369280 * s * ν ^ (27:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r6 (e s ν : ℝ) : ℝ :=
  -(20268 * e ^ (9:ℕ) * s ^ (16:ℕ) * ν) - 452844 * e ^ (9:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 5075352 * e ^ (9:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) + 181852200 * e ^ (9:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 1395208260 * e ^ (9:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  + 4020055812 * e ^ (9:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 4613663376 * e ^ (9:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 1872191232 * e ^ (9:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 59719680 * e ^ (9:ℕ) * ν ^ (17:ℕ)
  - 62888 * e ^ (8:ℕ) * s ^ (17:ℕ) * ν - 1855176 * e ^ (8:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  - 2618064 * e ^ (8:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) + 308907248 * e ^ (8:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 2877866040 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 9293020632 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 12500323264 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 7085287296 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 1309851648 * e ^ (8:ℕ) * s * ν ^ (17:ℕ)
  - 64972 * e ^ (7:ℕ) * s ^ (18:ℕ) * ν - 2502549 * e ^ (7:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ)
  - 26948241 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ) - 31571558 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ)
  + 781727250 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 3481671663 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  + 5150646011 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 2871936444 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  + 289757952 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) - 124416000 * e ^ (7:ℕ) * ν ^ (19:ℕ)
  - 22352 * e ^ (6:ℕ) * s ^ (19:ℕ) * ν - 1269081 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ)
  - 25825059 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ) - 241622536 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ)
  - 1071418062 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 2040881337 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  - 1610794151 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 1672341654 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 2597647176 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) - 1349592192 * e ^ (6:ℕ) * s * ν ^ (19:ℕ)
  - 198405 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) - 7822092 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  - 97405821 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) - 407724732 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  - 217719375 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 284272740 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  - 4120532847 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 8422568796 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 4083149952 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) + 34836480 * e ^ (5:ℕ) * ν ^ (21:ℕ)
  - 29541 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (3:ℕ) - 1468170 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (5:ℕ)
  - 22801041 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ) - 156253974 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ)
  - 749222559 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 3487057326 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ)
  - 10343385075 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 14743221426 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ)
  - 9447800184 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ) - 2175237504 * e ^ (4:ℕ) * s * ν ^ (21:ℕ)
  - 219102 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (5:ℕ) - 8426625 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (7:ℕ)
  - 110830599 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (9:ℕ)
  - 596221014 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (11:ℕ)
  - 1364110860 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (13:ℕ)
  - 2328617997 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 5360086815 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (17:ℕ)
  - 6613365804 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (19:ℕ)
  - 2507341824 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (21:ℕ) + 204042240 * e ^ (3:ℕ) * ν ^ (23:ℕ)
  - 7362 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (5:ℕ) - 315281 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (7:ℕ)
  + 2027703 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (9:ℕ) + 119701980 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (11:ℕ)
  + 920987300 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (13:ℕ)
  + 2175770343 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (15:ℕ)
  + 1086466959 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (17:ℕ)
  - 773496482 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (19:ℕ) - 6687000 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (21:ℕ)
  + 481127040 * e ^ (2:ℕ) * s * ν ^ (23:ℕ) - 85669 * e * s ^ (18:ℕ) * ν ^ (7:ℕ)
  - 3086814 * e * s ^ (16:ℕ) * ν ^ (9:ℕ) - 39920175 * e * s ^ (14:ℕ) * ν ^ (11:ℕ)
  - 225143192 * e * s ^ (12:ℕ) * ν ^ (13:ℕ) - 546516435 * e * s ^ (10:ℕ) * ν ^ (15:ℕ)
  - 526427334 * e * s ^ (8:ℕ) * ν ^ (17:ℕ) - 108963769 * e * s ^ (6:ℕ) * ν ^ (19:ℕ)
  + 67476060 * e * s ^ (4:ℕ) * ν ^ (21:ℕ) - 6625152 * e * s ^ (2:ℕ) * ν ^ (23:ℕ)
  - 14929920 * e * ν ^ (25:ℕ) - 173 * s ^ (19:ℕ) * ν ^ (7:ℕ) - 53304 * s ^ (17:ℕ) * ν ^ (9:ℕ)
  + 858861 * s ^ (15:ℕ) * ν ^ (11:ℕ) + 36951482 * s ^ (13:ℕ) * ν ^ (13:ℕ)
  + 289884549 * s ^ (11:ℕ) * ν ^ (15:ℕ) + 744080292 * s ^ (9:ℕ) * ν ^ (17:ℕ)
  + 526037251 * s ^ (7:ℕ) * ν ^ (19:ℕ) - 202939974 * s ^ (5:ℕ) * ν ^ (21:ℕ)
  - 241821288 * s ^ (3:ℕ) * ν ^ (23:ℕ) - 3079296 * s * ν ^ (25:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r7 (e s ν : ℝ) : ℝ :=
  17616 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) + 831312 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 14823648 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) + 127821984 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 563694480 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 1254874896 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 1355754432 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 645815808 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) + 95053824 * e ^ (6:ℕ) * s * ν ^ (19:ℕ)
  + 5784 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) + 388008 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  + 9031392 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) + 97802256 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 535429080 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 1495294344 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 2133799728 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 1545659712 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 520598016 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) + 59719680 * e ^ (5:ℕ) * ν ^ (21:ℕ)
  - 11832 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (3:ℕ) - 518736 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (5:ℕ)
  - 8715960 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ) - 72799824 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ)
  - 325972968 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 797167152 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ)
  - 1097978856 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 947135280 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ)
  - 538968384 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ) - 154027008 * e ^ (4:ℕ) * s * ν ^ (21:ℕ)
  - 7152 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (5:ℕ) - 41904 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (7:ℕ)
  + 3050784 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (9:ℕ) + 50665632 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (11:ℕ)
  + 293328720 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (13:ℕ)
  + 669020688 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (15:ℕ)
  + 488332416 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (17:ℕ)
  - 211309056 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (19:ℕ)
  - 395808768 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (21:ℕ) - 119439360 * e ^ (3:ℕ) * ν ^ (23:ℕ)
  - 11496 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (5:ℕ) - 521952 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (7:ℕ)
  - 9140328 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (9:ℕ) - 83579424 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (11:ℕ)
  - 446259000 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (13:ℕ)
  - 1425463776 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (15:ℕ)
  - 2629159032 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (17:ℕ)
  - 2621806368 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (19:ℕ)
  - 1268262144 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (21:ℕ) - 221460480 * e ^ (2:ℕ) * s * ν ^ (23:ℕ)
  - 12936 * e * s ^ (18:ℕ) * ν ^ (7:ℕ) - 429912 * e * s ^ (16:ℕ) * ν ^ (9:ℕ)
  - 5980608 * e * s ^ (14:ℕ) * ν ^ (11:ℕ) - 47136624 * e * s ^ (12:ℕ) * ν ^ (13:ℕ)
  - 242100360 * e * s ^ (10:ℕ) * ν ^ (15:ℕ) - 826273656 * e * s ^ (8:ℕ) * ν ^ (17:ℕ)
  - 1645467312 * e * s ^ (6:ℕ) * ν ^ (19:ℕ) - 1756968768 * e * s ^ (4:ℕ) * ν ^ (21:ℕ)
  - 916406784 * e * s ^ (2:ℕ) * ν ^ (23:ℕ) - 179159040 * e * ν ^ (25:ℕ)
  + 336 * s ^ (19:ℕ) * ν ^ (7:ℕ) + 14400 * s ^ (17:ℕ) * ν ^ (9:ℕ)
  + 406944 * s ^ (15:ℕ) * ν ^ (11:ℕ) + 4044048 * s ^ (13:ℕ) * ν ^ (13:ℕ)
  + 7535952 * s ^ (11:ℕ) * ν ^ (15:ℕ) - 64602144 * s ^ (9:ℕ) * ν ^ (17:ℕ)
  - 276305280 * s ^ (7:ℕ) * ν ^ (19:ℕ) - 318916656 * s ^ (5:ℕ) * ν ^ (21:ℕ)
  - 83477952 * s ^ (3:ℕ) * ν ^ (23:ℕ) + 27620352 * s * ν ^ (25:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r8 (e s ν : ℝ) : ℝ :=
  20268 * e ^ (8:ℕ) * s ^ (16:ℕ) * ν + 452844 * e ^ (8:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 5075352 * e ^ (8:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) - 181852200 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 1395208260 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  - 4020055812 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 4613663376 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 1872191232 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) - 59719680 * e ^ (8:ℕ) * ν ^ (17:ℕ)
  + 54364 * e ^ (7:ℕ) * s ^ (17:ℕ) * ν + 1685172 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  + 5948064 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) - 213656440 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  - 2190643620 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  - 7471533276 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 10811546648 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 6878458656 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) - 1565775360 * e ^ (7:ℕ) * s * ν ^ (17:ℕ)
  + 47924 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν + 2060721 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ)
  + 30069621 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ) + 183421774 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ)
  + 480551070 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 560606589 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  + 481368521 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 536991636 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  + 375646464 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) + 84602880 * e ^ (6:ℕ) * ν ^ (19:ℕ)
  + 13828 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν + 951872 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ)
  + 24203832 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ) + 283467668 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ)
  + 1597576420 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 4411101768 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 6986237392 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 8419064612 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 7074811728 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) + 2568257280 * e ^ (5:ℕ) * s * ν ^ (19:ℕ)
  + 98899 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) + 4389636 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  + 61401771 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) + 324259364 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 709943385 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 1797949044 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 5989112041 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 8683781796 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 4592277504 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) + 542453760 * e ^ (4:ℕ) * ν ^ (21:ℕ)
  - 24580 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (3:ℕ) - 929024 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (5:ℕ)
  - 12852564 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ) - 85880240 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ)
  - 348216172 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 1062139200 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ)
  - 1752759484 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 469854224 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ)
  + 1378569600 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ) + 883519488 * e ^ (3:ℕ) * s * ν ^ (21:ℕ)
  + 90854 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (5:ℕ) + 4196865 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (7:ℕ)
  + 57714543 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (9:ℕ)
  + 252918838 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (11:ℕ)
  - 28979100 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (13:ℕ)
  - 2060737011 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 4387217065 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (17:ℕ)
  - 5212785972 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (19:ℕ)
  - 4215704832 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (21:ℕ) - 1557688320 * e ^ (2:ℕ) * ν ^ (23:ℕ)
  - 2552 * e * s ^ (19:ℕ) * ν ^ (5:ℕ) + 9036 * e * s ^ (17:ℕ) * ν ^ (7:ℕ)
  + 2264616 * e * s ^ (15:ℕ) * ν ^ (9:ℕ) + 42086588 * e * s ^ (13:ℕ) * ν ^ (11:ℕ)
  + 348875592 * e * s ^ (11:ℕ) * ν ^ (13:ℕ) + 1460254788 * e * s ^ (9:ℕ) * ν ^ (15:ℕ)
  + 3121467256 * e * s ^ (7:ℕ) * ν ^ (17:ℕ) + 3291887796 * e * s ^ (5:ℕ) * ν ^ (19:ℕ)
  + 1552777488 * e * s ^ (3:ℕ) * ν ^ (21:ℕ) + 231144192 * e * s * ν ^ (23:ℕ)
  + 9783 * s ^ (18:ℕ) * ν ^ (7:ℕ) + 682290 * s ^ (16:ℕ) * ν ^ (9:ℕ)
  + 9282861 * s ^ (14:ℕ) * ν ^ (11:ℕ) + 19474776 * s ^ (12:ℕ) * ν ^ (13:ℕ)
  - 168841215 * s ^ (10:ℕ) * ν ^ (15:ℕ) - 555274422 * s ^ (8:ℕ) * ν ^ (17:ℕ)
  - 117901125 * s ^ (6:ℕ) * ν ^ (19:ℕ) + 663491916 * s ^ (4:ℕ) * ν ^ (21:ℕ)
  + 361034496 * s ^ (2:ℕ) * ν ^ (23:ℕ) - 44789760 * ν ^ (25:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r9 (e s ν : ℝ) : ℝ :=
  26424 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) + 1246968 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 22235472 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) + 191732976 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 845541720 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 1882312344 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 2033631648 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 968723712 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) + 142580736 * e ^ (6:ℕ) * s * ν ^ (19:ℕ)
  + 12576 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) + 744912 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  + 15944688 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) + 162436704 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 849473280 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 2295977616 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 3211487472 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 2330745408 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 832425984 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) + 119439360 * e ^ (5:ℕ) * ν ^ (21:ℕ)
  - 13848 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (3:ℕ) - 537096 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (5:ℕ)
  - 7572384 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ) - 46047792 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ)
  - 96250200 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ)
  + 120381912 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ)
  + 747580944 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ)
  + 1054419936 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ)
  + 601423488 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ) + 116951040 * e ^ (4:ℕ) * s * ν ^ (21:ℕ)
  - 9216 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (5:ℕ) - 57312 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (7:ℕ)
  + 4973472 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (9:ℕ) + 86181696 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (11:ℕ)
  + 526950720 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (13:ℕ)
  + 1393393824 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (15:ℕ)
  + 1665400608 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (17:ℕ)
  + 917402112 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (19:ℕ)
  + 259324416 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (21:ℕ) + 59719680 * e ^ (3:ℕ) * ν ^ (23:ℕ)
  - 16224 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (5:ℕ) - 582168 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (7:ℕ)
  - 7798392 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (9:ℕ) - 49933776 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (11:ℕ)
  - 184099920 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (13:ℕ)
  - 563918904 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (15:ℕ)
  - 1306016088 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (17:ℕ)
  - 1426212192 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (19:ℕ)
  - 519077376 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (21:ℕ) + 23639040 * e ^ (2:ℕ) * s * ν ^ (23:ℕ)
  - 21792 * e * s ^ (18:ℕ) * ν ^ (7:ℕ) - 802224 * e * s ^ (16:ℕ) * ν ^ (9:ℕ)
  - 10971216 * e * s ^ (14:ℕ) * ν ^ (11:ℕ) - 76255008 * e * s ^ (12:ℕ) * ν ^ (13:ℕ)
  - 322522560 * e * s ^ (10:ℕ) * ν ^ (15:ℕ) - 902583792 * e * s ^ (8:ℕ) * ν ^ (17:ℕ)
  - 1546086864 * e * s ^ (6:ℕ) * ν ^ (19:ℕ) - 1413343296 * e * s ^ (4:ℕ) * ν ^ (21:ℕ)
  - 573101568 * e * s ^ (2:ℕ) * ν ^ (23:ℕ) - 59719680 * e * ν ^ (25:ℕ)
  - 2376 * s ^ (19:ℕ) * ν ^ (7:ℕ) - 18648 * s ^ (17:ℕ) * ν ^ (9:ℕ)
  + 1020960 * s ^ (15:ℕ) * ν ^ (11:ℕ) + 18349488 * s ^ (13:ℕ) * ν ^ (13:ℕ)
  + 103883256 * s ^ (11:ℕ) * ν ^ (15:ℕ) + 161240904 * s ^ (9:ℕ) * ν ^ (17:ℕ)
  - 171284688 * s ^ (7:ℕ) * ν ^ (19:ℕ) - 447000480 * s ^ (5:ℕ) * ν ^ (21:ℕ)
  - 151777152 * s ^ (3:ℕ) * ν ^ (23:ℕ) + 49268736 * s * ν ^ (25:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r10 (e s ν : ℝ) : ℝ :=
  4320 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (5:ℕ) + 181440 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (7:ℕ)
  + 2864160 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (9:ℕ) + 21703680 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (11:ℕ)
  + 84045600 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (13:ℕ)
  + 170320320 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (15:ℕ)
  + 184451040 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (17:ℕ)
  + 101554560 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (19:ℕ) + 22394880 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (21:ℕ)
  - 1440 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (5:ℕ) - 57600 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (7:ℕ)
  - 833760 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (9:ℕ) - 5325120 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (11:ℕ)
  - 13546080 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (13:ℕ) - 743040 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (15:ℕ)
  + 52063200 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (17:ℕ) + 89115840 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (19:ℕ)
  + 60238080 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (21:ℕ) + 14929920 * e ^ (2:ℕ) * s * ν ^ (23:ℕ)
  + 4320 * e * s ^ (18:ℕ) * ν ^ (7:ℕ) + 181440 * e * s ^ (16:ℕ) * ν ^ (9:ℕ)
  + 2864160 * e * s ^ (14:ℕ) * ν ^ (11:ℕ) + 21703680 * e * s ^ (12:ℕ) * ν ^ (13:ℕ)
  + 84045600 * e * s ^ (10:ℕ) * ν ^ (15:ℕ) + 170320320 * e * s ^ (8:ℕ) * ν ^ (17:ℕ)
  + 184451040 * e * s ^ (6:ℕ) * ν ^ (19:ℕ) + 101554560 * e * s ^ (4:ℕ) * ν ^ (21:ℕ)
  + 22394880 * e * s ^ (2:ℕ) * ν ^ (23:ℕ) - 1440 * s ^ (19:ℕ) * ν ^ (7:ℕ)
  - 57600 * s ^ (17:ℕ) * ν ^ (9:ℕ) - 833760 * s ^ (15:ℕ) * ν ^ (11:ℕ)
  - 5325120 * s ^ (13:ℕ) * ν ^ (13:ℕ) - 13546080 * s ^ (11:ℕ) * ν ^ (15:ℕ)
  - 743040 * s ^ (9:ℕ) * ν ^ (17:ℕ) + 52063200 * s ^ (7:ℕ) * ν ^ (19:ℕ)
  + 89115840 * s ^ (5:ℕ) * ν ^ (21:ℕ) + 60238080 * s ^ (3:ℕ) * ν ^ (23:ℕ)
  + 14929920 * s * ν ^ (25:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r11 (e s ν : ℝ) : ℝ :=
  -(26424 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ)) - 1246968 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 22235472 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) - 191732976 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 845541720 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  - 1882312344 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 2033631648 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 968723712 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) - 142580736 * e ^ (5:ℕ) * s * ν ^ (19:ℕ)
  - 14088 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) - 718776 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  - 13954464 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) - 133163952 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  - 674322120 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  - 1859248728 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  - 2838041616 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 2328053184 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 914291712 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) - 119439360 * e ^ (4:ℕ) * ν ^ (21:ℕ)
  + 12336 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (3:ℕ) + 539040 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (5:ℕ)
  + 8867664 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ) + 69440448 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ)
  + 271837392 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ)
  + 537856416 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ)
  + 573820080 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ)
  + 342660864 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ)
  + 114870528 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ) + 18911232 * e ^ (3:ℕ) * s * ν ^ (21:ℕ)
  + 14208 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (5:ℕ) + 405216 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (7:ℕ)
  + 3381984 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (9:ℕ) + 4631232 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (11:ℕ)
  - 38750400 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (13:ℕ) - 60799392 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (15:ℕ)
  + 193144416 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (17:ℕ)
  + 348378624 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (19:ℕ) + 75105792 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (21:ℕ)
  - 59719680 * e ^ (2:ℕ) * ν ^ (23:ℕ) + 3216 * e * s ^ (19:ℕ) * ν ^ (5:ℕ)
  + 172824 * e * s ^ (17:ℕ) * ν ^ (7:ℕ) + 3440232 * e * s ^ (15:ℕ) * ν ^ (9:ℕ)
  + 32079120 * e * s ^ (13:ℕ) * ν ^ (11:ℕ) + 154309728 * e * s ^ (11:ℕ) * ν ^ (13:ℕ)
  + 409730616 * e * s ^ (9:ℕ) * ν ^ (15:ℕ) + 508626984 * e * s ^ (7:ℕ) * ν ^ (17:ℕ)
  + 47630112 * e * s ^ (5:ℕ) * ν ^ (19:ℕ) - 393500160 * e * s ^ (3:ℕ) * ν ^ (21:ℕ)
  - 216732672 * e * s * ν ^ (23:ℕ) - 11064 * s ^ (18:ℕ) * ν ^ (7:ℕ)
  - 546408 * s ^ (16:ℕ) * ν ^ (9:ℕ) - 10020672 * s ^ (14:ℕ) * ν ^ (11:ℕ)
  - 87701136 * s ^ (12:ℕ) * ν ^ (13:ℕ) - 371578680 * s ^ (10:ℕ) * ν ^ (15:ℕ)
  - 631959624 * s ^ (8:ℕ) * ν ^ (17:ℕ) - 95721168 * s ^ (6:ℕ) * ν ^ (19:ℕ)
  + 659959488 * s ^ (4:ℕ) * ν ^ (21:ℕ) + 476803584 * s ^ (2:ℕ) * ν ^ (23:ℕ)
  + 59719680 * ν ^ (25:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r12 (e s ν : ℝ) : ℝ :=
  -(17616 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ)) - 831312 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 14823648 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) - 127821984 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 563694480 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  - 1254874896 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 1355754432 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 645815808 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) - 95053824 * e ^ (5:ℕ) * s * ν ^ (19:ℕ)
  - 696 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) - 126072 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  - 4060368 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) - 54520944 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  - 362951640 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  - 1247192856 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  - 2220006432 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 2020560768 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 854820864 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) - 119439360 * e ^ (4:ℕ) * ν ^ (21:ℕ)
  + 16920 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (3:ℕ) + 804072 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (5:ℕ)
  + 14841504 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ) + 137659536 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ)
  + 690128088 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ)
  + 1888449480 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ)
  + 2800469232 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ)
  + 2246631744 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ)
  + 923360256 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ) + 155271168 * e ^ (3:ℕ) * s * ν ^ (21:ℕ)
  + 19416 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (5:ℕ) + 723672 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (7:ℕ)
  + 11266128 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (9:ℕ) + 98311344 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (11:ℕ)
  + 529607160 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (13:ℕ)
  + 1739504376 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (15:ℕ)
  + 3277729632 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (17:ℕ)
  + 3384822528 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (19:ℕ)
  + 1763057664 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (21:ℕ) + 358318080 * e ^ (2:ℕ) * ν ^ (23:ℕ)
  - 8136 * e * s ^ (19:ℕ) * ν ^ (5:ℕ) - 304968 * e * s ^ (17:ℕ) * ν ^ (7:ℕ)
  - 4846320 * e * s ^ (15:ℕ) * ν ^ (9:ℕ) - 42386832 * e * s ^ (13:ℕ) * ν ^ (11:ℕ)
  - 218607144 * e * s ^ (11:ℕ) * ν ^ (13:ℕ) - 657205416 * e * s ^ (9:ℕ) * ν ^ (15:ℕ)
  - 1107400608 * e * s ^ (7:ℕ) * ν ^ (17:ℕ) - 1072531200 * e * s ^ (5:ℕ) * ν ^ (19:ℕ)
  - 581409792 * e * s ^ (3:ℕ) * ν ^ (21:ℕ) - 139843584 * e * s * ν ^ (23:ℕ)
  - 5808 * s ^ (18:ℕ) * ν ^ (7:ℕ) - 178416 * s ^ (16:ℕ) * ν ^ (9:ℕ)
  - 2558304 * s ^ (14:ℕ) * ν ^ (11:ℕ) - 20572512 * s ^ (12:ℕ) * ν ^ (13:ℕ)
  - 85618800 * s ^ (10:ℕ) * ν ^ (15:ℕ) - 142183728 * s ^ (8:ℕ) * ν ^ (17:ℕ)
  + 15759744 * s ^ (6:ℕ) * ν ^ (19:ℕ) + 204310656 * s ^ (4:ℕ) * ν ^ (21:ℕ)
  + 113799168 * s ^ (2:ℕ) * ν ^ (23:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r13 (e s ν : ℝ) : ℝ :=
  4320 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (5:ℕ) + 181440 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (7:ℕ)
  + 2864160 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (9:ℕ) + 21703680 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (11:ℕ)
  + 84045600 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (13:ℕ)
  + 170320320 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (15:ℕ)
  + 184451040 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (17:ℕ)
  + 101554560 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (19:ℕ) + 22394880 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (21:ℕ)
  - 2880 * e * s ^ (19:ℕ) * ν ^ (5:ℕ) - 115200 * e * s ^ (17:ℕ) * ν ^ (7:ℕ)
  - 1667520 * e * s ^ (15:ℕ) * ν ^ (9:ℕ) - 10650240 * e * s ^ (13:ℕ) * ν ^ (11:ℕ)
  - 27092160 * e * s ^ (11:ℕ) * ν ^ (13:ℕ) - 1486080 * e * s ^ (9:ℕ) * ν ^ (15:ℕ)
  + 104126400 * e * s ^ (7:ℕ) * ν ^ (17:ℕ) + 178231680 * e * s ^ (5:ℕ) * ν ^ (19:ℕ)
  + 120476160 * e * s ^ (3:ℕ) * ν ^ (21:ℕ) + 29859840 * e * s * ν ^ (23:ℕ)
  - 4320 * s ^ (18:ℕ) * ν ^ (7:ℕ) - 181440 * s ^ (16:ℕ) * ν ^ (9:ℕ)
  - 2864160 * s ^ (14:ℕ) * ν ^ (11:ℕ) - 21703680 * s ^ (12:ℕ) * ν ^ (13:ℕ)
  - 84045600 * s ^ (10:ℕ) * ν ^ (15:ℕ) - 170320320 * s ^ (8:ℕ) * ν ^ (17:ℕ)
  - 184451040 * s ^ (6:ℕ) * ν ^ (19:ℕ) - 101554560 * s ^ (4:ℕ) * ν ^ (21:ℕ)
  - 22394880 * s ^ (2:ℕ) * ν ^ (23:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r14 (e s ν : ℝ) : ℝ :=
  -(10134 * e ^ (7:ℕ) * s ^ (16:ℕ) * ν) - 226422 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 2537676 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) + 90926100 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 697604130 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  + 2010027906 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 2306831688 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 936095616 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 29859840 * e ^ (7:ℕ) * ν ^ (17:ℕ)
  - 23441 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν - 743667 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  - 3014208 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) + 87340226 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 913134495 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 3091854249 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 4365524098 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 2658255192 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 561085056 * e ^ (6:ℕ) * s * ν ^ (17:ℕ)
  - 13307 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν - 621183 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ)
  - 9534798 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ) - 56788942 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ)
  - 81227655 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ) + 431104653 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  + 1656875872 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 1886691792 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  + 654473088 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) - 39813120 * e ^ (5:ℕ) * ν ^ (19:ℕ)
  - 108676 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) - 4157058 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 51996726 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) - 228422060 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 84569520 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 1269730854 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 2079047882 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 868985064 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) - 36236160 * e ^ (4:ℕ) * s * ν ^ (19:ℕ)
  - 12694 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) - 614052 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  - 8209314 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) - 31897040 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  - 791610 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ) - 47402964 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  - 881647822 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 1539686904 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 758799360 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) - 29859840 * e ^ (3:ℕ) * ν ^ (21:ℕ)
  - 101165 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (5:ℕ) - 3964803 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ)
  - 56141244 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ)
  - 360223438 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 1132047285 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ)
  - 2023581735 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 2412419858 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ)
  - 1791069624 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ) - 578130048 * e ^ (2:ℕ) * s * ν ^ (21:ℕ)
  + 613 * e * s ^ (18:ℕ) * ν ^ (5:ℕ) - 3003 * e * s ^ (16:ℕ) * ν ^ (7:ℕ)
  + 1099062 * e * s ^ (14:ℕ) * ν ^ (9:ℕ) + 27429578 * e * s ^ (12:ℕ) * ν ^ (11:ℕ)
  + 171362145 * e * s ^ (10:ℕ) * ν ^ (13:ℕ) + 219096513 * e * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 528495788 * e * s ^ (6:ℕ) * ν ^ (17:ℕ) - 1119547008 * e * s ^ (4:ℕ) * ν ^ (19:ℕ)
  - 477176832 * e * s ^ (2:ℕ) * ν ^ (21:ℕ) + 39813120 * e * ν ^ (23:ℕ)
  - 15930 * s ^ (17:ℕ) * ν ^ (7:ℕ) - 551412 * s ^ (15:ℕ) * ν ^ (9:ℕ)
  - 7158726 * s ^ (13:ℕ) * ν ^ (11:ℕ) - 44461152 * s ^ (11:ℕ) * ν ^ (13:ℕ)
  - 134343270 * s ^ (9:ℕ) * ν ^ (15:ℕ) - 201458340 * s ^ (7:ℕ) * ν ^ (17:ℕ)
  - 125943642 * s ^ (5:ℕ) * ν ^ (19:ℕ) - 1799496 * s ^ (3:ℕ) * ν ^ (21:ℕ)
  + 19191168 * s * ν ^ (23:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r15 (e s ν : ℝ) : ℝ :=
  8808 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) + 415656 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 7411824 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) + 63910992 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 281847240 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 627437448 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 677877216 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 322907904 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) + 47526912 * e ^ (4:ℕ) * s * ν ^ (19:ℕ)
  - 4728 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) - 161136 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  - 1786824 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) - 5583552 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 24057720 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 184742352 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 407455944 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 405062496 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 184197888 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) + 29859840 * e ^ (3:ℕ) * ν ^ (21:ℕ)
  - 6240 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (5:ℕ) - 92880 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ)
  + 1434960 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ) + 35461920 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ)
  + 241151040 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ)
  + 668127600 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ)
  + 789262800 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ)
  + 370647360 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ) + 42301440 * e ^ (2:ℕ) * s * ν ^ (21:ℕ)
  - 4728 * e * s ^ (18:ℕ) * ν ^ (5:ℕ) - 161136 * e * s ^ (16:ℕ) * ν ^ (7:ℕ)
  - 1786824 * e * s ^ (14:ℕ) * ν ^ (9:ℕ) - 5583552 * e * s ^ (12:ℕ) * ν ^ (11:ℕ)
  + 24057720 * e * s ^ (10:ℕ) * ν ^ (13:ℕ) + 184742352 * e * s ^ (8:ℕ) * ν ^ (15:ℕ)
  + 407455944 * e * s ^ (6:ℕ) * ν ^ (17:ℕ) + 405062496 * e * s ^ (4:ℕ) * ν ^ (19:ℕ)
  + 184197888 * e * s ^ (2:ℕ) * ν ^ (21:ℕ) + 29859840 * e * ν ^ (23:ℕ)
  - 15048 * s ^ (17:ℕ) * ν ^ (7:ℕ) - 508536 * s ^ (15:ℕ) * ν ^ (9:ℕ)
  - 5976864 * s ^ (13:ℕ) * ν ^ (11:ℕ) - 28449072 * s ^ (11:ℕ) * ν ^ (13:ℕ)
  - 40696200 * s ^ (9:ℕ) * ν ^ (15:ℕ) + 40690152 * s ^ (7:ℕ) * ν ^ (17:ℕ)
  + 111385584 * s ^ (5:ℕ) * ν ^ (19:ℕ) + 47739456 * s ^ (3:ℕ) * ν ^ (21:ℕ)
  - 5225472 * s * ν ^ (23:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r16 (e s ν : ℝ) : ℝ :=
  20268 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν + 452844 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 5075352 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) - 181852200 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 1395208260 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  - 4020055812 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 4613663376 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 1872191232 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) - 59719680 * e ^ (6:ℕ) * ν ^ (17:ℕ)
  + 38358 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν + 1317330 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  + 9358416 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) - 79429644 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  - 1139046570 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  - 4362221142 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 7042271580 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 5109681744 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) - 1378093824 * e ^ (5:ℕ) * s * ν ^ (17:ℕ)
  + 18090 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν + 1005444 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ)
  + 20637702 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ) + 198268704 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ)
  + 913460310 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 1811681460 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  + 1088969274 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 398049048 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 330552576 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) + 79626240 * e ^ (4:ℕ) * ν ^ (19:ℕ)
  + 163756 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) + 7034916 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 101308320 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ)
  + 596314088 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 1457435820 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 1670958036 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 1796337736 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 1987889760 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) + 906951168 * e ^ (3:ℕ) * s * ν ^ (19:ℕ)
  - 13004 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) - 357804 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  - 2320200 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) + 15282728 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 257129700 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 1225424196 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 2734500976 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 2942332800 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 1402403328 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) + 209018880 * e ^ (2:ℕ) * ν ^ (21:ℕ)
  + 42742 * e * s ^ (17:ℕ) * ν ^ (5:ℕ) + 2179506 * e * s ^ (15:ℕ) * ν ^ (7:ℕ)
  + 30771792 * e * s ^ (13:ℕ) * ν ^ (9:ℕ) + 129478580 * e * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 73834890 * e * s ^ (9:ℕ) * ν ^ (13:ℕ) - 1023850998 * e * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 927542684 * e * s ^ (5:ℕ) * ν ^ (17:ℕ) + 443451312 * e * s ^ (3:ℕ) * ν ^ (19:ℕ)
  + 521821440 * e * s * ν ^ (21:ℕ) - 2390 * s ^ (18:ℕ) * ν ^ (5:ℕ)
  - 134628 * s ^ (16:ℕ) * ν ^ (7:ℕ) - 2224674 * s ^ (14:ℕ) * ν ^ (9:ℕ)
  - 13025488 * s ^ (12:ℕ) * ν ^ (11:ℕ) - 13760250 * s ^ (10:ℕ) * ν ^ (13:ℕ)
  + 87553260 * s ^ (8:ℕ) * ν ^ (15:ℕ) + 277094962 * s ^ (6:ℕ) * ν ^ (17:ℕ)
  + 279238536 * s ^ (4:ℕ) * ν ^ (19:ℕ) + 82570752 * s ^ (2:ℕ) * ν ^ (21:ℕ) - 9953280 * ν ^ (23:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r17 (e s ν : ℝ) : ℝ :=
  -(8808 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ)) - 415656 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 7411824 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) - 63910992 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 281847240 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  - 627437448 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 677877216 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 322907904 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) - 47526912 * e ^ (3:ℕ) * s * ν ^ (19:ℕ)
  + 4224 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) + 169848 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  + 2450232 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) + 15341136 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 34326000 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ) - 39166056 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  - 282973992 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 404165088 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 211486464 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) - 29859840 * e ^ (2:ℕ) * ν ^ (21:ℕ)
  + 6072 * e * s ^ (17:ℕ) * ν ^ (5:ℕ) + 148824 * e * s ^ (15:ℕ) * ν ^ (7:ℕ)
  + 388656 * e * s ^ (13:ℕ) * ν ^ (9:ℕ) - 13155792 * e * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 110396520 * e * s ^ (9:ℕ) * ν ^ (13:ℕ) - 295511688 * e * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 308822016 * e * s ^ (5:ℕ) * ν ^ (17:ℕ) - 105577344 * e * s ^ (3:ℕ) * ν ^ (19:ℕ)
  + 4727808 * e * s * ν ^ (21:ℕ) + 2544 * s ^ (18:ℕ) * ν ^ (5:ℕ) + 130968 * s ^ (16:ℕ) * ν ^ (7:ℕ)
  + 2485512 * s ^ (14:ℕ) * ν ^ (9:ℕ) + 21640656 * s ^ (12:ℕ) * ν ^ (11:ℕ)
  + 86238720 * s ^ (10:ℕ) * ν ^ (13:ℕ) + 124050744 * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 43103352 * s ^ (6:ℕ) * ν ^ (17:ℕ) - 237450528 * s ^ (4:ℕ) * ν ^ (19:ℕ)
  - 167111424 * s ^ (2:ℕ) * ν ^ (21:ℕ) - 29859840 * ν ^ (23:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r18 (e s ν : ℝ) : ℝ :=
  -(10134 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν) - 226422 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 2537676 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) + 90926100 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 697604130 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  + 2010027906 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 2306831688 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 936095616 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 29859840 * e ^ (5:ℕ) * ν ^ (17:ℕ)
  - 14917 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν - 573663 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  - 6344208 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) - 7910582 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 225912075 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 1270366893 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 2676747482 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 2451426552 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 817008768 * e ^ (4:ℕ) * s * ν ^ (17:ℕ)
  - 4783 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν - 356199 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ)
  - 9618138 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ) - 118132430 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ)
  - 694042515 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 1946988603 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  - 2629663444 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 1688982528 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 450990720 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) - 29859840 * e ^ (3:ℕ) * ν ^ (19:ℕ)
  - 36575 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) - 1705695 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 26821890 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) - 183274750 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 637085715 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  - 1473255315 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 2476149500 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 2313786240 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) - 831928320 * e ^ (2:ℕ) * s * ν ^ (19:ℕ)
  + 14629 * e * s ^ (18:ℕ) * ν ^ (3:ℕ) + 583851 * e * s ^ (16:ℕ) * ν ^ (5:ℕ)
  + 7172316 * e * s ^ (14:ℕ) * ν ^ (7:ℕ) + 27347774 * e * s ^ (12:ℕ) * ν ^ (9:ℕ)
  - 4453395 * e * s ^ (10:ℕ) * ν ^ (11:ℕ) - 62458641 * e * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 191063746 * e * s ^ (6:ℕ) * ν ^ (15:ℕ) + 235042776 * e * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 212253696 * e * s ^ (2:ℕ) * ν ^ (19:ℕ) - 218972160 * e * ν ^ (21:ℕ)
  + 8946 * s ^ (17:ℕ) * ν ^ (5:ℕ) + 516780 * s ^ (15:ℕ) * ν ^ (7:ℕ)
  + 9556182 * s ^ (13:ℕ) * ν ^ (9:ℕ) + 75794832 * s ^ (11:ℕ) * ν ^ (11:ℕ)
  + 290309310 * s ^ (9:ℕ) * ν ^ (13:ℕ) + 573819516 * s ^ (7:ℕ) * ν ^ (15:ℕ)
  + 567485370 * s ^ (5:ℕ) * ν ^ (17:ℕ) + 249566472 * s ^ (3:ℕ) * ν ^ (19:ℕ)
  + 32337792 * s * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r19 (e s ν : ℝ) : ℝ :=
  -(8808 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ)) - 415656 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 7411824 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) - 63910992 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 281847240 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  - 627437448 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 677877216 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 322907904 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) - 47526912 * e ^ (3:ℕ) * s * ν ^ (19:ℕ)
  + 7272 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) + 292104 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  + 4272336 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) + 27224208 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 62181000 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ) - 60691608 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  - 450559296 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 642513024 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 351309312 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) - 59719680 * e ^ (2:ℕ) * ν ^ (21:ℕ)
  + 24024 * e * s ^ (17:ℕ) * ν ^ (5:ℕ) + 868248 * e * s ^ (15:ℕ) * ν ^ (7:ℕ)
  + 11565072 * e * s ^ (13:ℕ) * ν ^ (9:ℕ) + 70053936 * e * s ^ (11:ℕ) * ν ^ (11:ℕ)
  + 191788920 * e * s ^ (9:ℕ) * ν ^ (13:ℕ) + 214131384 * e * s ^ (7:ℕ) * ν ^ (15:ℕ)
  + 86050848 * e * s ^ (5:ℕ) * ν ^ (17:ℕ) + 10098432 * e * s ^ (3:ℕ) * ν ^ (19:ℕ)
  + 5723136 * e * s * ν ^ (21:ℕ) - 504 * s ^ (18:ℕ) * ν ^ (5:ℕ) + 8712 * s ^ (16:ℕ) * ν ^ (7:ℕ)
  + 663408 * s ^ (14:ℕ) * ν ^ (9:ℕ) + 9757584 * s ^ (12:ℕ) * ν ^ (11:ℕ)
  + 58383720 * s ^ (10:ℕ) * ν ^ (13:ℕ) + 145576296 * s ^ (8:ℕ) * ν ^ (15:ℕ)
  + 124481952 * s ^ (6:ℕ) * ν ^ (17:ℕ) + 897408 * s ^ (4:ℕ) * ν ^ (19:ℕ)
  - 27288576 * s ^ (2:ℕ) * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r20 (e s ν : ℝ) : ℝ :=
  8808 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) + 415656 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 7411824 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) + 63910992 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 281847240 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 627437448 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 677877216 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 322907904 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) + 47526912 * e ^ (2:ℕ) * s * ν ^ (19:ℕ)
  - 6768 * e * s ^ (18:ℕ) * ν ^ (3:ℕ) - 300816 * e * s ^ (16:ℕ) * ν ^ (5:ℕ)
  - 4935744 * e * s ^ (14:ℕ) * ν ^ (7:ℕ) - 36981792 * e * s ^ (12:ℕ) * ν ^ (9:ℕ)
  - 120564720 * e * s ^ (10:ℕ) * ν ^ (11:ℕ) - 84884688 * e * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 326077344 * e * s ^ (6:ℕ) * ν ^ (15:ℕ) + 641615616 * e * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 378597888 * e * s ^ (2:ℕ) * ν ^ (19:ℕ) + 59719680 * e * ν ^ (21:ℕ)
  - 8808 * s ^ (17:ℕ) * ν ^ (5:ℕ) - 415656 * s ^ (15:ℕ) * ν ^ (7:ℕ)
  - 7411824 * s ^ (13:ℕ) * ν ^ (9:ℕ) - 63910992 * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 281847240 * s ^ (9:ℕ) * ν ^ (13:ℕ) - 627437448 * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 677877216 * s ^ (5:ℕ) * ν ^ (17:ℕ) - 322907904 * s ^ (3:ℕ) * ν ^ (19:ℕ)
  - 47526912 * s * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r21 (e s ν : ℝ) : ℝ :=
  -(1689 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν) - 37737 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 422946 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) + 15154350 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 116267355 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ) + 335004651 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 384471948 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 156015936 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 4976640 * e ^ (5:ℕ) * ν ^ (17:ℕ)
  - 2573 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν - 93291 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  - 786564 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) + 3371138 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 64555995 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ) + 256199697 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 413481094 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 295644456 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 77874048 * e ^ (4:ℕ) * s * ν ^ (17:ℕ)
  - 20346 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ) - 700938 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ)
  - 7713756 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ) - 24316500 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 62209710 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ) + 400261374 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 551133192 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  + 230364864 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) - 2362 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ)
  - 114510 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ) - 1288224 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ)
  + 634036 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ) + 63049830 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  + 272129418 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 438604820 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 302903856 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) + 75188736 * e ^ (2:ℕ) * s * ν ^ (19:ℕ)
  - 18657 * e * s ^ (16:ℕ) * ν ^ (5:ℕ) - 663201 * e * s ^ (14:ℕ) * ν ^ (7:ℕ)
  - 8136702 * e * s ^ (12:ℕ) * ν ^ (9:ℕ) - 39470850 * e * s ^ (10:ℕ) * ν ^ (11:ℕ)
  - 54057645 * e * s ^ (8:ℕ) * ν ^ (13:ℕ) + 65256723 * e * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 166661244 * e * s ^ (4:ℕ) * ν ^ (17:ℕ) + 74348928 * e * s ^ (2:ℕ) * ν ^ (19:ℕ)
  - 4976640 * e * ν ^ (21:ℕ) + 211 * s ^ (17:ℕ) * ν ^ (5:ℕ) - 21219 * s ^ (15:ℕ) * ν ^ (7:ℕ)
  - 501660 * s ^ (13:ℕ) * ν ^ (9:ℕ) - 2737102 * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 1506165 * s ^ (9:ℕ) * ν ^ (13:ℕ) + 15929721 * s ^ (7:ℕ) * ν ^ (15:ℕ)
  + 25123726 * s ^ (5:ℕ) * ν ^ (17:ℕ) + 7259400 * s ^ (3:ℕ) * ν ^ (19:ℕ)
  - 2685312 * s * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r22 (e s ν : ℝ) : ℝ :=
  5067 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν + 113211 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 1268838 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) - 45463050 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 348802065 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  - 1005013953 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 1153415844 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 468047808 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) - 14929920 * e ^ (4:ℕ) * ν ^ (17:ℕ)
  + 5588 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν + 237372 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  + 3192192 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) + 13699288 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  - 21862380 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ) - 313227252 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 818249128 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 835226208 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) - 297603072 * e ^ (3:ℕ) * s * ν ^ (17:ℕ)
  + 53034 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ) + 2106522 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ)
  + 27524124 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ) + 132882420 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 139746690 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  - 407427246 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 817964328 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 368248896 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) + 9953280 * e ^ (2:ℕ) * ν ^ (19:ℕ)
  + 20 * e * s ^ (17:ℕ) * ν ^ (3:ℕ) + 93228 * e * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 2622384 * e * s ^ (13:ℕ) * ν ^ (7:ℕ) + 25915768 * e * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 110261940 * e * s ^ (9:ℕ) * ν ^ (11:ℕ) + 167312700 * e * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 41534392 * e * s ^ (5:ℕ) * ν ^ (15:ℕ) - 258456096 * e * s ^ (3:ℕ) * ν ^ (17:ℕ)
  - 136484352 * e * s * ν ^ (19:ℕ) + 14031 * s ^ (16:ℕ) * ν ^ (5:ℕ)
  + 742383 * s ^ (14:ℕ) * ν ^ (7:ℕ) + 11673666 * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 69095070 * s ^ (10:ℕ) * ν ^ (11:ℕ) + 147898755 * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 58090851 * s ^ (6:ℕ) * ν ^ (15:ℕ) - 100169892 * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 63535104 * s ^ (2:ℕ) * ν ^ (19:ℕ) + 4976640 * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r23 (e s ν : ℝ) : ℝ :=
  -(5067 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν) - 113211 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 1268838 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) + 45463050 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 348802065 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  + 1005013953 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 1153415844 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 468047808 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 14929920 * e ^ (3:ℕ) * ν ^ (17:ℕ)
  - 3457 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν - 194871 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  - 4024692 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) - 37511990 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  - 149943225 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ) - 142144587 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 396054974 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 783519048 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 361584000 * e ^ (2:ℕ) * s * ν ^ (17:ℕ)
  - 30999 * e * s ^ (16:ℕ) * ν ^ (3:ℕ) - 1367847 * e * s ^ (14:ℕ) * ν ^ (5:ℕ)
  - 20233314 * e * s ^ (12:ℕ) * ν ^ (7:ℕ) - 123720270 * e * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 318223755 * e * s ^ (8:ℕ) * ν ^ (11:ℕ) - 327838779 * e * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 117640812 * e * s ^ (4:ℕ) * ν ^ (15:ℕ) - 18131904 * e * s ^ (2:ℕ) * ν ^ (17:ℕ)
  - 14929920 * e * ν ^ (19:ℕ) + 2131 * s ^ (17:ℕ) * ν ^ (3:ℕ) + 42501 * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 832500 * s ^ (13:ℕ) * ν ^ (7:ℕ) - 23812702 * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 171805605 * s ^ (9:ℕ) * ν ^ (11:ℕ) - 455371839 * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 422194154 * s ^ (5:ℕ) * ν ^ (15:ℕ) - 51707160 * s ^ (3:ℕ) * ν ^ (17:ℕ)
  + 63980928 * s * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pb3r24 (e s ν : ℝ) : ℝ :=
  1689 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν + 37737 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 422946 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) - 15154350 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 116267355 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ) - 335004651 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 384471948 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 156015936 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) - 4976640 * e ^ (2:ℕ) * ν ^ (17:ℕ)
  + 442 * e * s ^ (17:ℕ) * ν + 50790 * e * s ^ (15:ℕ) * ν ^ (3:ℕ)
  + 1619064 * e * s ^ (13:ℕ) * ν ^ (5:ℕ) + 20441564 * e * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 107249610 * e * s ^ (9:ℕ) * ν ^ (9:ℕ) + 199172142 * e * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 8713060 * e * s ^ (5:ℕ) * ν ^ (13:ℕ) - 243937296 * e * s ^ (3:ℕ) * ν ^ (15:ℕ)
  - 141854976 * e * s * ν ^ (17:ℕ) - 1689 * s ^ (16:ℕ) * ν ^ (3:ℕ)
  - 37737 * s ^ (14:ℕ) * ν ^ (5:ℕ) + 422946 * s ^ (12:ℕ) * ν ^ (7:ℕ)
  + 15154350 * s ^ (10:ℕ) * ν ^ (9:ℕ) + 116267355 * s ^ (8:ℕ) * ν ^ (11:ℕ)
  + 335004651 * s ^ (6:ℕ) * ν ^ (13:ℕ) + 384471948 * s ^ (4:ℕ) * ν ^ (15:ℕ)
  + 156015936 * s ^ (2:ℕ) * ν ^ (17:ℕ) + 4976640 * ν ^ (19:ℕ)
/-- Real part of the numerator of `b3`. -/
def qb3R (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℝ :=
  pb3r0 e s ν * w * β * k ^ (2:ℕ) * V + pb3r1 e s ν * w ^ (2:ℕ) * c * α * k ^ (2:ℕ) * V
  + pb3r2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k ^ (2:ℕ) * V
  + pb3r3 e s ν * w ^ (3:ℕ) * β ^ (3:ℕ) * V ^ (3:ℕ)
  + pb3r4 e s ν * w ^ (3:ℕ) * c * β * β₂ * V ^ (3:ℕ)
  + pb3r5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * V ^ (3:ℕ)
  + pb3r6 e s ν * w ^ (4:ℕ) * c * α * β ^ (2:ℕ) * V ^ (3:ℕ)
  + pb3r7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * α₂ * V ^ (3:ℕ)
  + pb3r8 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pb3r9 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * β₂ * V ^ (3:ℕ)
  + pb3r10 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α₃ * V ^ (3:ℕ)
  + pb3r11 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ * β₂ * V ^ (3:ℕ)
  + pb3r12 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * β * γ₂ * V ^ (3:ℕ)
  + pb3r13 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ * V ^ (3:ℕ)
  + pb3r14 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β * V ^ (3:ℕ)
  + pb3r15 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * α₂ * V ^ (3:ℕ)
  + pb3r16 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pb3r17 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * α₂ * V ^ (3:ℕ)
  + pb3r18 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pb3r19 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * α * γ₂ * V ^ (3:ℕ)
  + pb3r20 e s ν * w ^ (5:ℕ) * c ^ (5:ℕ) * γ * γ₂ * V ^ (3:ℕ)
  + pb3r21 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * V ^ (3:ℕ)
  + pb3r22 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pb3r23 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pb3r24 e s ν * w ^ (6:ℕ) * c ^ (6:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ)
/-- Imaginary part of the numerator of `b3`. -/
def qb3I (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℝ :=
  pb3i0 e s ν * w * β * k ^ (2:ℕ) * V + pb3i1 e s ν * w ^ (2:ℕ) * c * α * k ^ (2:ℕ) * V
  + pb3i2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k ^ (2:ℕ) * V
  + pb3i3 e s ν * w ^ (3:ℕ) * β ^ (3:ℕ) * V ^ (3:ℕ)
  + pb3i4 e s ν * w ^ (3:ℕ) * c * β * β₂ * V ^ (3:ℕ)
  + pb3i5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * V ^ (3:ℕ)
  + pb3i6 e s ν * w ^ (4:ℕ) * c * α * β ^ (2:ℕ) * V ^ (3:ℕ)
  + pb3i7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * α₂ * V ^ (3:ℕ)
  + pb3i8 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pb3i9 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * β₂ * V ^ (3:ℕ)
  + pb3i10 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α₃ * V ^ (3:ℕ)
  + pb3i11 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ * β₂ * V ^ (3:ℕ)
  + pb3i12 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * β * γ₂ * V ^ (3:ℕ)
  + pb3i13 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ * V ^ (3:ℕ)
  + pb3i14 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β * V ^ (3:ℕ)
  + pb3i15 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * α₂ * V ^ (3:ℕ)
  + pb3i16 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pb3i17 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * α₂ * V ^ (3:ℕ)
  + pb3i18 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pb3i19 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * α * γ₂ * V ^ (3:ℕ)
  + pb3i20 e s ν * w ^ (5:ℕ) * c ^ (5:ℕ) * γ * γ₂ * V ^ (3:ℕ)
  + pb3i21 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * V ^ (3:ℕ)
  + pb3i22 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pb3i23 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pb3i24 e s ν * w ^ (6:ℕ) * c ^ (6:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ)
/-- Denominator of `b3`. -/
def qb3D (_w _c e s ν : ℝ) : ℝ := 1244160 * ν ^ (11:ℕ) * s * (fS1 s ν) ^ (5:ℕ) * (fS4 s ν) ^ (3:ℕ)
    * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * (fEN e ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c0 (e s ν : ℝ) :
    (pb3i0 e s ν =
      (fEN e ν) * pb3u0i0 e s ν) := by
  simp only [fEN, pb3i0, pb3u0i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c1 (e s ν : ℝ) :
    (pb3i1 e s ν =
      (fEN e ν) * pb3u0i1 e s ν) := by
  simp only [fEN, pb3i1, pb3u0i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c2 (e s ν : ℝ) :
    (pb3i2 e s ν =
      (fEN e ν) * pb3u0i2 e s ν + (fS1 s ν) * pb3u1i0 e s ν) := by
  simp only [fEN, fS1, pb3i2, pb3u0i2, pb3u1i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c3 (e s ν : ℝ) :
    (pb3i3 e s ν =
      (fEN e ν) * pb3u0i3 e s ν) := by
  simp only [fEN, pb3i3, pb3u0i3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c4 (e s ν : ℝ) :
    (pb3i4 e s ν =
      (fEN e ν) * pb3u0i4 e s ν) := by
  simp only [fEN, pb3i4, pb3u0i4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c5 (e s ν : ℝ) :
    (pb3i5 e s ν =
      (fEN e ν) * pb3u0i5 e s ν) := by
  simp only [fEN, pb3i5, pb3u0i5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c6 (e s ν : ℝ) :
    (pb3i6 e s ν =
      (fEN e ν) * pb3u0i6 e s ν) := by
  simp only [fEN, pb3i6, pb3u0i6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c7 (e s ν : ℝ) :
    (pb3i7 e s ν =
      (fEN e ν) * pb3u0i7 e s ν) := by
  simp only [fEN, pb3i7, pb3u0i7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c8 (e s ν : ℝ) :
    (pb3i8 e s ν =
      (fEN e ν) * pb3u0i8 e s ν + (fS1 s ν) * pb3u1i1 e s ν) := by
  simp only [fEN, fS1, pb3i8, pb3u0i8, pb3u1i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c9 (e s ν : ℝ) :
    (pb3i9 e s ν =
      (fEN e ν) * pb3u0i9 e s ν) := by
  simp only [fEN, pb3i9, pb3u0i9]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c10 (e s ν : ℝ) :
    (pb3i10 e s ν =
      (fEN e ν) * pb3u0i10 e s ν) := by
  simp only [fEN, pb3i10, pb3u0i10]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c11 (e s ν : ℝ) :
    (pb3i11 e s ν =
      (fEN e ν) * pb3u0i11 e s ν + (fS1 s ν) * pb3u1i2 e s ν) := by
  simp only [fEN, fS1, pb3i11, pb3u0i11, pb3u1i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c12 (e s ν : ℝ) :
    (pb3i12 e s ν =
      (fEN e ν) * pb3u0i12 e s ν + (fS1 s ν) * pb3u1i3 e s ν) := by
  simp only [fEN, fS1, pb3i12, pb3u0i12, pb3u1i3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c13 (e s ν : ℝ) :
    (pb3i13 e s ν =
      (fS1 s ν) * pb3u1i4 e s ν) := by
  simp only [fS1, pb3i13, pb3u1i4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c14 (e s ν : ℝ) :
    (pb3i14 e s ν =
      (fEN e ν) * pb3u0i13 e s ν) := by
  simp only [fEN, pb3i14, pb3u0i13]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c15 (e s ν : ℝ) :
    (pb3i15 e s ν =
      (fEN e ν) * pb3u0i14 e s ν) := by
  simp only [fEN, pb3i15, pb3u0i14]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c16 (e s ν : ℝ) :
    (pb3i16 e s ν =
      (fEN e ν) * pb3u0i15 e s ν + (fS1 s ν) * pb3u1i5 e s ν) := by
  simp only [fEN, fS1, pb3i16, pb3u0i15, pb3u1i5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c17 (e s ν : ℝ) :
    (pb3i17 e s ν =
      (fEN e ν) * pb3u0i16 e s ν + (fS1 s ν) * pb3u1i6 e s ν) := by
  simp only [fEN, fS1, pb3i17, pb3u0i16, pb3u1i6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c18 (e s ν : ℝ) :
    (pb3i18 e s ν =
      (fEN e ν) * pb3u0i17 e s ν + (fS1 s ν) * pb3u1i7 e s ν) := by
  simp only [fEN, fS1, pb3i18, pb3u0i17, pb3u1i7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c19 (e s ν : ℝ) :
    (pb3i19 e s ν =
      (fEN e ν) * pb3u0i18 e s ν + (fS1 s ν) * pb3u1i8 e s ν) := by
  simp only [fEN, fS1, pb3i19, pb3u0i18, pb3u1i8]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c20 (e s ν : ℝ) :
    (pb3i20 e s ν =
      (fS1 s ν) * pb3u1i9 e s ν) := by
  simp only [fS1, pb3i20, pb3u1i9]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c21 (e s ν : ℝ) :
    (pb3i21 e s ν =
      (fEN e ν) * pb3u0i19 e s ν) := by
  simp only [fEN, pb3i21, pb3u0i19]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c22 (e s ν : ℝ) :
    (pb3i22 e s ν =
      (fEN e ν) * pb3u0i20 e s ν + (fS1 s ν) * pb3u1i10 e s ν) := by
  simp only [fEN, fS1, pb3i22, pb3u0i20, pb3u1i10]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c23 (e s ν : ℝ) :
    (pb3i23 e s ν =
      (fEN e ν) * pb3u0i21 e s ν + (fS1 s ν) * pb3u1i11 e s ν) := by
  simp only [fEN, fS1, pb3i23, pb3u0i21, pb3u1i11]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c24 (e s ν : ℝ) :
    (pb3i24 e s ν =
      (fS1 s ν) * pb3u1i12 e s ν) := by
  simp only [fS1, pb3i24, pb3u1i12]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c25 (e s ν : ℝ) :
    (pb3r0 e s ν =
      (fEN e ν) * pb3u0r0 e s ν) := by
  simp only [fEN, pb3r0, pb3u0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c26 (e s ν : ℝ) :
    (pb3r1 e s ν =
      (fEN e ν) * pb3u0r1 e s ν) := by
  simp only [fEN, pb3r1, pb3u0r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c27 (e s ν : ℝ) :
    (pb3r2 e s ν =
      (fEN e ν) * pb3u0r2 e s ν + (fS1 s ν) * pb3u1r0 e s ν) := by
  simp only [fEN, fS1, pb3r2, pb3u0r2, pb3u1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c28 (e s ν : ℝ) :
    (pb3r3 e s ν =
      (fEN e ν) * pb3u0r3 e s ν) := by
  simp only [fEN, pb3r3, pb3u0r3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c29 (e s ν : ℝ) :
    (pb3r4 e s ν =
      (fEN e ν) * pb3u0r4 e s ν) := by
  simp only [fEN, pb3r4, pb3u0r4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c30 (e s ν : ℝ) :
    (pb3r5 e s ν =
      (fEN e ν) * pb3u0r5 e s ν) := by
  simp only [fEN, pb3r5, pb3u0r5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c31 (e s ν : ℝ) :
    (pb3r6 e s ν =
      (fEN e ν) * pb3u0r6 e s ν) := by
  simp only [fEN, pb3r6, pb3u0r6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c32 (e s ν : ℝ) :
    (pb3r7 e s ν =
      (fEN e ν) * pb3u0r7 e s ν) := by
  simp only [fEN, pb3r7, pb3u0r7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c33 (e s ν : ℝ) :
    (pb3r8 e s ν =
      (fEN e ν) * pb3u0r8 e s ν + (fS1 s ν) * pb3u1r1 e s ν) := by
  simp only [fEN, fS1, pb3r8, pb3u0r8, pb3u1r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c34 (e s ν : ℝ) :
    (pb3r9 e s ν =
      (fEN e ν) * pb3u0r9 e s ν) := by
  simp only [fEN, pb3r9, pb3u0r9]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c35 (e s ν : ℝ) :
    (pb3r10 e s ν =
      (fEN e ν) * pb3u0r10 e s ν) := by
  simp only [fEN, pb3r10, pb3u0r10]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c36 (e s ν : ℝ) :
    (pb3r11 e s ν =
      (fEN e ν) * pb3u0r11 e s ν + (fS1 s ν) * pb3u1r2 e s ν) := by
  simp only [fEN, fS1, pb3r11, pb3u0r11, pb3u1r2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c37 (e s ν : ℝ) :
    (pb3r12 e s ν =
      (fEN e ν) * pb3u0r12 e s ν + (fS1 s ν) * pb3u1r3 e s ν) := by
  simp only [fEN, fS1, pb3r12, pb3u0r12, pb3u1r3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c38 (e s ν : ℝ) :
    (pb3r13 e s ν =
      (fS1 s ν) * pb3u1r4 e s ν) := by
  simp only [fS1, pb3r13, pb3u1r4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c39 (e s ν : ℝ) :
    (pb3r14 e s ν =
      (fEN e ν) * pb3u0r13 e s ν) := by
  simp only [fEN, pb3r14, pb3u0r13]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c40 (e s ν : ℝ) :
    (pb3r15 e s ν =
      (fEN e ν) * pb3u0r14 e s ν) := by
  simp only [fEN, pb3r15, pb3u0r14]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c41 (e s ν : ℝ) :
    (pb3r16 e s ν =
      (fEN e ν) * pb3u0r15 e s ν + (fS1 s ν) * pb3u1r5 e s ν) := by
  simp only [fEN, fS1, pb3r16, pb3u0r15, pb3u1r5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c42 (e s ν : ℝ) :
    (pb3r17 e s ν =
      (fEN e ν) * pb3u0r16 e s ν + (fS1 s ν) * pb3u1r6 e s ν) := by
  simp only [fEN, fS1, pb3r17, pb3u0r16, pb3u1r6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c43 (e s ν : ℝ) :
    (pb3r18 e s ν =
      (fEN e ν) * pb3u0r17 e s ν + (fS1 s ν) * pb3u1r7 e s ν) := by
  simp only [fEN, fS1, pb3r18, pb3u0r17, pb3u1r7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c44 (e s ν : ℝ) :
    (pb3r19 e s ν =
      (fEN e ν) * pb3u0r18 e s ν + (fS1 s ν) * pb3u1r8 e s ν) := by
  simp only [fEN, fS1, pb3r19, pb3u0r18, pb3u1r8]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c45 (e s ν : ℝ) :
    (pb3r20 e s ν =
      (fS1 s ν) * pb3u1r9 e s ν) := by
  simp only [fS1, pb3r20, pb3u1r9]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c46 (e s ν : ℝ) :
    (pb3r21 e s ν =
      (fEN e ν) * pb3u0r19 e s ν) := by
  simp only [fEN, pb3r21, pb3u0r19]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c47 (e s ν : ℝ) :
    (pb3r22 e s ν =
      (fEN e ν) * pb3u0r20 e s ν + (fS1 s ν) * pb3u1r10 e s ν) := by
  simp only [fEN, fS1, pb3r22, pb3u0r20, pb3u1r10]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c48 (e s ν : ℝ) :
    (pb3r23 e s ν =
      (fEN e ν) * pb3u0r21 e s ν + (fS1 s ν) * pb3u1r11 e s ν) := by
  simp only [fEN, fS1, pb3r23, pb3u0r21, pb3u1r11]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ib3c49 (e s ν : ℝ) :
    (pb3r24 e s ν =
      (fS1 s ν) * pb3u1r12 e s ν) := by
  simp only [fS1, pb3r24, pb3u1r12]; poly_rfl
/-- The real part of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ab3r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qb3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      (fEN e ν) * qb3_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + (fS1 s ν) * qb3_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hib3c25_0 := ib3c25 e s ν
  have hib3c26_0 := ib3c26 e s ν
  have hib3c27_0 := ib3c27 e s ν
  have hib3c28_0 := ib3c28 e s ν
  have hib3c29_0 := ib3c29 e s ν
  have hib3c30_0 := ib3c30 e s ν
  have hib3c31_0 := ib3c31 e s ν
  have hib3c32_0 := ib3c32 e s ν
  have hib3c33_0 := ib3c33 e s ν
  have hib3c34_0 := ib3c34 e s ν
  have hib3c35_0 := ib3c35 e s ν
  have hib3c36_0 := ib3c36 e s ν
  have hib3c37_0 := ib3c37 e s ν
  have hib3c38_0 := ib3c38 e s ν
  have hib3c39_0 := ib3c39 e s ν
  have hib3c40_0 := ib3c40 e s ν
  have hib3c41_0 := ib3c41 e s ν
  have hib3c42_0 := ib3c42 e s ν
  have hib3c43_0 := ib3c43 e s ν
  have hib3c44_0 := ib3c44 e s ν
  have hib3c45_0 := ib3c45 e s ν
  have hib3c46_0 := ib3c46 e s ν
  have hib3c47_0 := ib3c47 e s ν
  have hib3c48_0 := ib3c48 e s ν
  have hib3c49_0 := ib3c49 e s ν
  simp only [qb3R, qb3_0R, qb3_1R]
  linear_combination (norm := poly_rfl)
      w * β * k ^ (2:ℕ) * V * hib3c25_0 + w ^ (2:ℕ) * c * α * k ^ (2:ℕ) * V *
      hib3c26_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k ^ (2:ℕ) * V * hib3c27_0
    + w ^ (3:ℕ) * β ^ (3:ℕ) * V ^ (3:ℕ) * hib3c28_0
    + w ^ (3:ℕ) * c * β * β₂ * V ^ (3:ℕ) * hib3c29_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * V ^ (3:ℕ) * hib3c30_0
    + w ^ (4:ℕ) * c * α * β ^ (2:ℕ) * V ^ (3:ℕ) * hib3c31_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * α₂ * V ^ (3:ℕ) * hib3c32_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * hib3c33_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * β₂ * V ^ (3:ℕ) * hib3c34_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α₃ * V ^ (3:ℕ) * hib3c35_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ * β₂ * V ^ (3:ℕ) * hib3c36_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * β * γ₂ * V ^ (3:ℕ) * hib3c37_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ * V ^ (3:ℕ) * hib3c38_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β * V ^ (3:ℕ) * hib3c39_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * α₂ * V ^ (3:ℕ) * hib3c40_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * γ * V ^ (3:ℕ) * hib3c41_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * α₂ * V ^ (3:ℕ) * hib3c42_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * hib3c43_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * α * γ₂ * V ^ (3:ℕ) * hib3c44_0
    + w ^ (5:ℕ) * c ^ (5:ℕ) * γ * γ₂ * V ^ (3:ℕ) * hib3c45_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * V ^ (3:ℕ) * hib3c46_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * hib3c47_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * hib3c48_0
    + w ^ (6:ℕ) * c ^ (6:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ) * hib3c49_0
/-- The imaginary part of the step `b3`. -/
@[tmio M, powerlib_domain] private theorem ab3i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qb3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      (fEN e ν) * qb3_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + (fS1 s ν) * qb3_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hib3c0_0 := ib3c0 e s ν
  have hib3c1_0 := ib3c1 e s ν
  have hib3c2_0 := ib3c2 e s ν
  have hib3c3_0 := ib3c3 e s ν
  have hib3c4_0 := ib3c4 e s ν
  have hib3c5_0 := ib3c5 e s ν
  have hib3c6_0 := ib3c6 e s ν
  have hib3c7_0 := ib3c7 e s ν
  have hib3c8_0 := ib3c8 e s ν
  have hib3c9_0 := ib3c9 e s ν
  have hib3c10_0 := ib3c10 e s ν
  have hib3c11_0 := ib3c11 e s ν
  have hib3c12_0 := ib3c12 e s ν
  have hib3c13_0 := ib3c13 e s ν
  have hib3c14_0 := ib3c14 e s ν
  have hib3c15_0 := ib3c15 e s ν
  have hib3c16_0 := ib3c16 e s ν
  have hib3c17_0 := ib3c17 e s ν
  have hib3c18_0 := ib3c18 e s ν
  have hib3c19_0 := ib3c19 e s ν
  have hib3c20_0 := ib3c20 e s ν
  have hib3c21_0 := ib3c21 e s ν
  have hib3c22_0 := ib3c22 e s ν
  have hib3c23_0 := ib3c23 e s ν
  have hib3c24_0 := ib3c24 e s ν
  simp only [qb3I, qb3_0I, qb3_1I]
  linear_combination (norm := poly_rfl)
      w * β * k ^ (2:ℕ) * V * hib3c0_0 + w ^ (2:ℕ) * c * α * k ^ (2:ℕ) * V * hib3c1_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k ^ (2:ℕ) * V * hib3c2_0
    + w ^ (3:ℕ) * β ^ (3:ℕ) * V ^ (3:ℕ) * hib3c3_0 + w ^ (3:ℕ) * c * β * β₂ * V ^ (3:ℕ) * hib3c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * V ^ (3:ℕ) * hib3c5_0
    + w ^ (4:ℕ) * c * α * β ^ (2:ℕ) * V ^ (3:ℕ) * hib3c6_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * α₂ * V ^ (3:ℕ) * hib3c7_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * hib3c8_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * β₂ * V ^ (3:ℕ) * hib3c9_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α₃ * V ^ (3:ℕ) * hib3c10_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ * β₂ * V ^ (3:ℕ) * hib3c11_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * β * γ₂ * V ^ (3:ℕ) * hib3c12_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ * V ^ (3:ℕ) * hib3c13_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β * V ^ (3:ℕ) * hib3c14_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * α₂ * V ^ (3:ℕ) * hib3c15_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * γ * V ^ (3:ℕ) * hib3c16_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * α₂ * V ^ (3:ℕ) * hib3c17_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * hib3c18_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * α * γ₂ * V ^ (3:ℕ) * hib3c19_0
    + w ^ (5:ℕ) * c ^ (5:ℕ) * γ * γ₂ * V ^ (3:ℕ) * hib3c20_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * V ^ (3:ℕ) * hib3c21_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * hib3c22_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * hib3c23_0
    + w ^ (6:ℕ) * c ^ (6:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ) * hib3c24_0
/-- The closed form of the step `b3` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gb3 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_b3_0 x_b3_1 : ℂ)
    (hX : X = (1:ℂ) * x_b3_0 + (1:ℂ) * x_b3_1) (h_b3_0 : x_b3_0 * ((qb3_0D w c e s ν : ℝ) : ℂ) =
    ((qb3_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qb3_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_b3_1 : x_b3_1 * ((qb3_1D w c e s ν : ℝ) : ℂ) = ((qb3_1R w c e s ν α β γ α₂ β₂
    γ₂ α₃ k V : ℝ) : ℂ) + ((qb3_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qb3D w c e s ν : ℝ) : ℂ) = ((qb3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qb3I w c
        e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ab3r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ab3i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qb3D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * (fEN e ν) * qb3_0D w c e s ν : ℝ) :
      ℂ) :=
    congrArg _ (by simp only [qb3D, qb3_0D]; poly_rfl)
  push_cast at hD0
  have hD1 : ((qb3D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * (fS1 s ν) * qb3_1D w c e s ν : ℝ) :
      ℂ) :=
    congrArg _ (by simp only [qb3D, qb3_1D]; poly_rfl)
  push_cast at hD1
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_b3_0) * hD0 + ((1:ℂ) * ((fEN e ν : ℝ) : ℂ)) * h_b3_0 + ((1:ℂ) *
      x_b3_1) * hD1 + ((1:ℂ) * ((fS1 s ν : ℝ) : ℂ)) * h_b3_1 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r0 (e s ν : ℝ) : ℝ :=
  5184 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ) + 103680 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 736128 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ) + 2384640 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 3696192 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ) + 2695680 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  + 746496 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ) + 41472 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (14:ℕ)
  + 787968 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (16:ℕ) + 5101056 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (18:ℕ)
  + 13976064 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (20:ℕ) + 15593472 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (22:ℕ)
  + 5971968 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (24:ℕ) + 51840 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (14:ℕ)
  + 995328 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (16:ℕ) + 6573312 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (18:ℕ)
  + 18745344 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (20:ℕ) + 22985856 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (22:ℕ)
  + 11363328 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (24:ℕ) + 1492992 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (26:ℕ)
  + 41472 * e * s ^ (13:ℕ) * ν ^ (16:ℕ) + 787968 * e * s ^ (11:ℕ) * ν ^ (18:ℕ)
  + 5101056 * e * s ^ (9:ℕ) * ν ^ (20:ℕ) + 13976064 * e * s ^ (7:ℕ) * ν ^ (22:ℕ)
  + 15593472 * e * s ^ (5:ℕ) * ν ^ (24:ℕ) + 5971968 * e * s ^ (3:ℕ) * ν ^ (26:ℕ)
  + 46656 * s ^ (14:ℕ) * ν ^ (16:ℕ) + 891648 * s ^ (12:ℕ) * ν ^ (18:ℕ)
  + 5837184 * s ^ (10:ℕ) * ν ^ (20:ℕ) + 16360704 * s ^ (8:ℕ) * ν ^ (22:ℕ)
  + 19289664 * s ^ (6:ℕ) * ν ^ (24:ℕ) + 8667648 * s ^ (4:ℕ) * ν ^ (26:ℕ)
  + 746496 * s ^ (2:ℕ) * ν ^ (28:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r1 (e s ν : ℝ) : ℝ :=
  5184 * e ^ (8:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 69120 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 146304 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) - 665856 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 1999296 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 366336 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 10368 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 105984 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 239616 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ) - 4117248 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 8922240 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ) - 1684224 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ)
  - 82944 * e ^ (7:ℕ) * s * ν ^ (18:ℕ) + 5184 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 10800 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ) - 1163520 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 7337376 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ) - 12508416 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 1117008 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) + 578880 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 47520 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) - 782784 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 3930624 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ) - 4469184 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 7526304 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ) + 1805184 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 82944 * e ^ (5:ℕ) * s * ν ^ (20:ℕ) + 144 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 66384 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ) - 923616 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 2238048 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ) + 2313360 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 3481776 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ) + 1556928 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ)
  - 71424 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ) - 936000 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 2741184 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ) + 2790720 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 14795712 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ) + 5677056 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ)
  + 414720 * e ^ (3:ℕ) * s * ν ^ (22:ℕ) - 8928 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 43344 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ) + 702720 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 6539616 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ) + 14947488 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 2310768 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ) + 907200 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ)
  - 13536 * e * s ^ (13:ℕ) * ν ^ (12:ℕ) - 47232 * e * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 949824 * e * s ^ (9:ℕ) * ν ^ (16:ℕ) + 3142656 * e * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 1652832 * e * s ^ (5:ℕ) * ν ^ (20:ℕ) + 2187648 * e * s ^ (3:ℕ) * ν ^ (22:ℕ)
  + 248832 * e * s * ν ^ (24:ℕ) - 3888 * s ^ (14:ℕ) * ν ^ (12:ℕ) + 7056 * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 393696 * s ^ (10:ℕ) * ν ^ (16:ℕ) + 1293984 * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 791568 * s ^ (6:ℕ) * ν ^ (20:ℕ) + 1945296 * s ^ (4:ℕ) * ν ^ (22:ℕ)
  + 295488 * s ^ (2:ℕ) * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r2 (e s ν : ℝ) : ℝ :=
  3456 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) + 41472 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 62208 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ) - 359424 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 756864 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ) - 373248 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 3456 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) + 20736 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 251136 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ) - 1700352 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 2664576 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ) - 1315584 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 82944 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 27648 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 405504 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ) - 1603584 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 1769472 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ) - 211968 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 331776 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 4608 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 73728 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ) + 359424 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 681984 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ) + 557568 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 165888 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) - 31104 * e * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 446976 * e * s ^ (11:ℕ) * ν ^ (14:ℕ) - 1665792 * e * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 1410048 * e * s ^ (7:ℕ) * ν ^ (18:ℕ) + 544896 * e * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 705024 * e * s ^ (3:ℕ) * ν ^ (22:ℕ) - 3456 * s ^ (14:ℕ) * ν ^ (12:ℕ)
  - 16128 * s ^ (12:ℕ) * ν ^ (14:ℕ) + 324864 * s ^ (10:ℕ) * ν ^ (16:ℕ)
  + 2059776 * s ^ (8:ℕ) * ν ^ (18:ℕ) + 3346560 * s ^ (6:ℕ) * ν ^ (20:ℕ)
  + 1873152 * s ^ (4:ℕ) * ν ^ (22:ℕ) + 248832 * s ^ (2:ℕ) * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r3 (e s ν : ℝ) : ℝ :=
  5184 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 69120 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 146304 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) - 665856 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 1999296 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 366336 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 5184 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 42624 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 309888 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ) - 3197952 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 6773184 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ) - 1392768 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ)
  - 124416 * e ^ (5:ℕ) * s * ν ^ (18:ℕ) - 33120 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 571392 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ) - 3240000 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 5970816 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ) - 120672 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 51840 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 1152 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 19584 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ) - 537984 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 1922688 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ) - 647424 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 43776 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 82944 * e ^ (3:ℕ) * s * ν ^ (20:ℕ)
  - 48384 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ) - 745344 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 3337344 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ) - 4176000 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 1464192 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ) + 345600 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ)
  - 4032 * e * s ^ (13:ℕ) * ν ^ (10:ℕ) - 62208 * e * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 228096 * e * s ^ (9:ℕ) * ν ^ (14:ℕ) + 1275264 * e * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 6125760 * e * s ^ (5:ℕ) * ν ^ (18:ℕ) + 1348992 * e * s ^ (3:ℕ) * ν ^ (20:ℕ)
  + 207360 * e * s * ν ^ (22:ℕ) - 10080 * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 104832 * s ^ (10:ℕ) * ν ^ (14:ℕ) + 48960 * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 1128960 * s ^ (6:ℕ) * ν ^ (18:ℕ) - 414432 * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 72576 * s ^ (2:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r4 (e s ν : ℝ) : ℝ :=
  1152 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) + 13824 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 20736 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ) - 119808 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 252288 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ) - 124416 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ)
  - 5760 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ) - 87552 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 380160 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ) - 562176 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 305280 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ) - 41472 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ)
  + 1152 * e * s ^ (13:ℕ) * ν ^ (10:ℕ) + 13824 * e * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 20736 * e * s ^ (9:ℕ) * ν ^ (14:ℕ) - 119808 * e * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 252288 * e * s ^ (5:ℕ) * ν ^ (18:ℕ) - 124416 * e * s ^ (3:ℕ) * ν ^ (20:ℕ)
  - 5760 * s ^ (12:ℕ) * ν ^ (12:ℕ) - 87552 * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 380160 * s ^ (8:ℕ) * ν ^ (16:ℕ) - 562176 * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 305280 * s ^ (4:ℕ) * ν ^ (20:ℕ) - 41472 * s ^ (2:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r5 (e s ν : ℝ) : ℝ :=
  -(5184 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)) - 69120 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 146304 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) + 665856 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 1999296 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) + 366336 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  - 5184 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 31104 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 461952 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ) + 3704832 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 7072704 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ) + 1243008 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 41472 * e ^ (4:ℕ) * s * ν ^ (18:ℕ) + 52992 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 854784 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ) + 4200192 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 6250752 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ) - 1184256 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 497664 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 10656 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 161280 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ) + 596160 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 503424 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ) - 4203360 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 959616 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 82944 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  + 4032 * e * s ^ (12:ℕ) * ν ^ (10:ℕ) + 5760 * e * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 69120 * e * s ^ (8:ℕ) * ν ^ (14:ℕ) - 8064 * e * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 525888 * e * s ^ (4:ℕ) * ν ^ (18:ℕ) + 463104 * e * s ^ (2:ℕ) * ν ^ (20:ℕ)
  + 864 * s ^ (13:ℕ) * ν ^ (10:ℕ) + 27648 * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 195264 * s ^ (9:ℕ) * ν ^ (14:ℕ) + 366336 * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 55584 * s ^ (5:ℕ) * ν ^ (18:ℕ) + 230400 * s ^ (3:ℕ) * ν ^ (20:ℕ) + 41472 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r6 (e s ν : ℝ) : ℝ :=
  -(1152 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)) - 13824 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 20736 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ) + 119808 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 252288 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ) + 124416 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 9216 * e * s ^ (12:ℕ) * ν ^ (10:ℕ) + 138240 * e * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 580608 * e * s ^ (8:ℕ) * ν ^ (14:ℕ) + 783360 * e * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 331776 * e * s ^ (4:ℕ) * ν ^ (18:ℕ) + 3456 * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 50688 * s ^ (11:ℕ) * ν ^ (12:ℕ) + 200448 * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 221184 * s ^ (7:ℕ) * ν ^ (16:ℕ) + 26496 * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 41472 * s ^ (3:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r7 (e s ν : ℝ) : ℝ :=
  1296 * e ^ (12:ℕ) * s ^ (10:ℕ) + 21184 * e ^ (12:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 86496 * e ^ (12:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 123840 * e ^ (12:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 66448 * e ^ (12:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 9216 * e ^ (12:ℕ) * ν ^ (10:ℕ)
  + 5184 * e ^ (11:ℕ) * s ^ (11:ℕ) + 86912 * e ^ (11:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 363648 * e ^ (11:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 523008 * e ^ (11:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 276800 * e ^ (11:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 35712 * e ^ (11:ℕ) * s * ν ^ (10:ℕ)
  + 7776 * e ^ (10:ℕ) * s ^ (12:ℕ) + 131528 * e ^ (10:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 518944 * e ^ (10:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 553328 * e ^ (10:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 2496 * e ^ (10:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 190200 * e ^ (10:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 34560 * e ^ (10:ℕ) * ν ^ (12:ℕ) + 5184 * e ^ (9:ℕ) * s ^ (13:ℕ)
  + 88448 * e ^ (9:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 288416 * e ^ (9:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 88768 * e ^ (9:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 795840 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 582848 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 80928 * e ^ (9:ℕ) * s * ν ^ (12:ℕ)
  + 1296 * e ^ (8:ℕ) * s ^ (14:ℕ) + 27536 * e ^ (8:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  + 95697 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) - 198228 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 659698 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) - 499476 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 135111 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) - 27648 * e ^ (8:ℕ) * ν ^ (14:ℕ)
  + 8384 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ) + 98604 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 72976 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) - 590424 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 1178608 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) - 736756 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 131328 * e ^ (7:ℕ) * s * ν ^ (14:ℕ) + 3496 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 48662 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 73204 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 1048956 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) - 1475384 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 213066 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 437716 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 105984 * e ^ (6:ℕ) * ν ^ (16:ℕ) + 2316 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 65804 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) - 454920 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 77208 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ) + 1034044 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 822948 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 98496 * e ^ (5:ℕ) * s * ν ^ (16:ℕ)
  + 3185 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) + 33770 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 27940 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ) + 23496 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 307189 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ) + 392982 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 278406 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 110592 * e ^ (4:ℕ) * ν ^ (18:ℕ)
  - 840 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 100220 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 290912 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ) + 74360 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 787208 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ) + 683748 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 162432 * e ^ (3:ℕ) * s * ν ^ (18:ℕ) + 1066 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 3090 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ) + 22320 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 394612 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ) + 679290 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 275706 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) - 8532 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 20736 * e ^ (2:ℕ) * ν ^ (20:ℕ) + 44 * e * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 19076 * e * s ^ (11:ℕ) * ν ^ (10:ℕ) + 35480 * e * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 13560 * e * s ^ (7:ℕ) * ν ^ (14:ℕ) - 106596 * e * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 16308 * e * s ^ (3:ℕ) * ν ^ (18:ℕ) + 49248 * e * s * ν ^ (20:ℕ) + 81 * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 1778 * s ^ (12:ℕ) * ν ^ (10:ℕ) + 11591 * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 18148 * s ^ (8:ℕ) * ν ^ (14:ℕ) + 23247 * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 47790 * s ^ (4:ℕ) * ν ^ (18:ℕ) + 29241 * s ^ (2:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r8 (e s ν : ℝ) : ℝ :=
  1728 * e ^ (9:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 25344 * e ^ (9:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 91776 * e ^ (9:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 128256 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 73920 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 13824 * e ^ (9:ℕ) * s * ν ^ (12:ℕ)
  + 5184 * e ^ (8:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 77440 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 285056 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 397312 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 223296 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 38784 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 5184 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ) + 74864 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 224704 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) + 127264 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 192128 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) - 210448 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 46080 * e ^ (7:ℕ) * s * ν ^ (14:ℕ) + 1728 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 22032 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 3488 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 296864 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) - 576832 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 348912 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) - 52128 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 2512 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 16816 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 22112 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) - 52000 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 1392 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) - 4240 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 18432 * e ^ (5:ℕ) * s * ν ^ (16:ℕ) + 3248 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 38224 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 2816 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 303456 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) - 597840 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 445680 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 119136 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  - 4864 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 108656 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 348224 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ) - 242720 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 231872 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ) + 313104 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 82944 * e ^ (3:ℕ) * s * ν ^ (18:ℕ) + 1664 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 20016 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ) + 99680 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 365088 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ) + 523904 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 261168 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) + 21024 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 2192 * e * s ^ (13:ℕ) * ν ^ (8:ℕ) - 52336 * e * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 126752 * e * s ^ (9:ℕ) * ν ^ (12:ℕ) - 155232 * e * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 87120 * e * s ^ (5:ℕ) * ν ^ (16:ℕ) + 32976 * e * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 41472 * e * s * ν ^ (20:ℕ) + 144 * s ^ (14:ℕ) * ν ^ (8:ℕ) - 1360 * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 22912 * s ^ (10:ℕ) * ν ^ (12:ℕ) + 86624 * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 147600 * s ^ (6:ℕ) * ν ^ (16:ℕ) + 134640 * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 49248 * s ^ (2:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r9 (e s ν : ℝ) : ℝ :=
  576 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 7488 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 24192 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 33408 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 21312 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 5184 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 1152 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 14976 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 48384 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) + 66816 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 42624 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) + 10368 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 576 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) + 5824 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 2560 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ) - 36480 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 75200 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ) - 56384 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 14976 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 1024 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  - 13312 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ) - 43008 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 59392 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ) - 37888 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 9216 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 640 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 8384 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ) + 27712 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 39808 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ) + 27392 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 8128 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) + 576 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 2176 * e * s ^ (13:ℕ) * ν ^ (8:ℕ) - 28288 * e * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 91392 * e * s ^ (9:ℕ) * ν ^ (12:ℕ) - 126208 * e * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 80512 * e * s ^ (5:ℕ) * ν ^ (16:ℕ) - 19584 * e * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 64 * s ^ (14:ℕ) * ν ^ (8:ℕ) + 3136 * s ^ (12:ℕ) * ν ^ (10:ℕ) + 32640 * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 100480 * s ^ (8:ℕ) * ν ^ (14:ℕ) + 136000 * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 85824 * s ^ (4:ℕ) * ν ^ (18:ℕ) + 20736 * s ^ (2:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r10 (e s ν : ℝ) : ℝ :=
  1296 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 17280 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 36576 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) - 166464 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 499824 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 91584 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  - 5184 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ) - 95040 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 569664 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ) - 1156032 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 275328 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 41472 * e ^ (3:ℕ) * s * ν ^ (18:ℕ)
  + 864 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ) + 7488 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 73728 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ) - 474048 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 480096 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) - 86400 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 5184 * e * s ^ (11:ℕ) * ν ^ (10:ℕ) - 95040 * e * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 569664 * e * s ^ (7:ℕ) * ν ^ (14:ℕ) - 1156032 * e * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 275328 * e * s ^ (3:ℕ) * ν ^ (18:ℕ) - 41472 * e * s * ν ^ (20:ℕ)
  - 432 * s ^ (12:ℕ) * ν ^ (10:ℕ) - 9792 * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 110304 * s ^ (8:ℕ) * ν ^ (14:ℕ) - 307584 * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 19728 * s ^ (4:ℕ) * ν ^ (18:ℕ) + 5184 * s ^ (2:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r11 (e s ν : ℝ) : ℝ :=
  -(2592 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)) - 34560 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 73152 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) + 332928 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 999648 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) + 183168 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 16128 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ) + 266112 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 1392768 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ) + 2461824 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 475776 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 41472 * e ^ (2:ℕ) * s * ν ^ (18:ℕ)
  + 3168 * e * s ^ (12:ℕ) * ν ^ (8:ℕ) + 61056 * e * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 414144 * e * s ^ (8:ℕ) * ν ^ (12:ℕ) + 914688 * e * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 133344 * e * s ^ (4:ℕ) * ν ^ (16:ℕ) + 17280 * e * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 12672 * s ^ (11:ℕ) * ν ^ (10:ℕ) + 163584 * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 612864 * s ^ (7:ℕ) * ν ^ (14:ℕ) + 716544 * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 296064 * s ^ (3:ℕ) * ν ^ (18:ℕ) + 41472 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r12 (e s ν : ℝ) : ℝ :=
  1296 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 17280 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 36576 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) - 166464 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 499824 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 91584 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  - 10944 * e * s ^ (11:ℕ) * ν ^ (8:ℕ) - 171072 * e * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 823104 * e * s ^ (7:ℕ) * ν ^ (12:ℕ) - 1305792 * e * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 200448 * e * s ^ (3:ℕ) * ν ^ (16:ℕ) - 3888 * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 62784 * s ^ (10:ℕ) * ν ^ (10:ℕ) - 280800 * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 323712 * s ^ (6:ℕ) * ν ^ (14:ℕ) + 193680 * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 74304 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r13 (e s ν : ℝ) : ℝ :=
  2592 * e ^ (10:ℕ) * s ^ (10:ℕ) + 42368 * e ^ (10:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 172992 * e ^ (10:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 247680 * e ^ (10:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 132896 * e ^ (10:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 18432 * e ^ (10:ℕ) * ν ^ (10:ℕ)
  + 7776 * e ^ (9:ℕ) * s ^ (11:ℕ) + 132544 * e ^ (9:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 563136 * e ^ (9:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 812160 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 426208 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 52416 * e ^ (9:ℕ) * s * ν ^ (10:ℕ)
  + 7776 * e ^ (8:ℕ) * s ^ (12:ℕ) + 137208 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 550624 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 523664 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 142976 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 293832 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 48384 * e ^ (8:ℕ) * ν ^ (12:ℕ) + 2592 * e ^ (7:ℕ) * s ^ (13:ℕ)
  + 51704 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 177424 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 183696 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 762688 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 507560 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 56880 * e ^ (7:ℕ) * s * ν ^ (12:ℕ)
  + 10120 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 98476 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 89440 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 177304 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 323400 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 188788 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 43776 * e ^ (6:ℕ) * ν ^ (14:ℕ) + 5448 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 80608 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 104352 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 601376 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) - 1361304 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 871424 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 140688 * e ^ (5:ℕ) * s * ν ^ (14:ℕ)
  + 2548 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 92060 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 668344 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) - 820728 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 40196 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 344788 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 57600 * e ^ (4:ℕ) * ν ^ (16:ℕ) + 3472 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 36760 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) + 33488 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 230640 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ) + 488048 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 255160 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 2448 * e ^ (3:ℕ) * s * ν ^ (16:ℕ)
  + 496 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 62460 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 239184 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) - 265640 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 31488 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) + 92484 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 34560 * e ^ (2:ℕ) * ν ^ (18:ℕ) + 616 * e * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 80 * e * s ^ (11:ℕ) * ν ^ (8:ℕ) - 25984 * e * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 85184 * e * s ^ (7:ℕ) * ν ^ (12:ℕ) + 274504 * e * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 192816 * e * s ^ (3:ℕ) * ν ^ (16:ℕ) + 28944 * e * s * ν ^ (18:ℕ)
  + 292 * s ^ (12:ℕ) * ν ^ (8:ℕ) - 6540 * s ^ (10:ℕ) * ν ^ (10:ℕ) + 10344 * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 27112 * s ^ (6:ℕ) * ν ^ (14:ℕ) - 4428 * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 14364 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r14 (e s ν : ℝ) : ℝ :=
  576 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 8448 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 30592 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 42752 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 24640 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 4608 * e ^ (7:ℕ) * s * ν ^ (12:ℕ)
  + 1152 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 17344 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 64512 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 88704 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 47488 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 7104 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 576 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ) + 8592 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 26176 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) + 6368 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 41216 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) - 36336 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 6912 * e ^ (5:ℕ) * s * ν ^ (14:ℕ) + 672 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 5744 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) + 2816 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 5984 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) - 800 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 2928 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 976 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 12864 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) + 23392 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 20800 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ) - 83632 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 69760 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 18432 * e ^ (3:ℕ) * s * ν ^ (16:ℕ)
  - 368 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 16288 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 76448 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) - 117888 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 69744 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 12384 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 400 * e * s ^ (13:ℕ) * ν ^ (6:ℕ) + 4848 * e * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 5664 * e * s ^ (9:ℕ) * ν ^ (10:ℕ) + 3424 * e * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 336 * e * s ^ (5:ℕ) * ν ^ (14:ℕ) - 8784 * e * s ^ (3:ℕ) * ν ^ (16:ℕ)
  - 6912 * e * s * ν ^ (18:ℕ) + 112 * s ^ (12:ℕ) * ν ^ (8:ℕ) - 4688 * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 14752 * s ^ (8:ℕ) * ν ^ (12:ℕ) - 23200 * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 21456 * s ^ (4:ℕ) * ν ^ (16:ℕ) - 8208 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r15 (e s ν : ℝ) : ℝ :=
  -(2592 * e ^ (9:ℕ) * s ^ (10:ℕ)) - 42368 * e ^ (9:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 172992 * e ^ (9:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 247680 * e ^ (9:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 132896 * e ^ (9:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 18432 * e ^ (9:ℕ) * ν ^ (10:ℕ)
  - 7776 * e ^ (8:ℕ) * s ^ (11:ℕ) - 130368 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 545472 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 784512 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 415200 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 53568 * e ^ (8:ℕ) * s * ν ^ (10:ℕ)
  - 7776 * e ^ (7:ℕ) * s ^ (12:ℕ) - 130600 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 493344 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 416560 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 216384 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 315416 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 52992 * e ^ (7:ℕ) * ν ^ (12:ℕ) - 2592 * e ^ (6:ℕ) * s ^ (13:ℕ)
  - 43208 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) - 95472 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 355824 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 927616 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 606360 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 89424 * e ^ (6:ℕ) * s * ν ^ (12:ℕ)
  - 4248 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) - 31560 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 46768 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 220880 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 217192 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 91128 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 20736 * e ^ (5:ℕ) * ν ^ (14:ℕ) - 3640 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  - 54628 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 89872 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 325224 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 772600 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 461340 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 52848 * e ^ (4:ℕ) * s * ν ^ (14:ℕ)
  + 1240 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 88552 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 511952 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 601456 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 28712 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) - 249304 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  - 43776 * e ^ (3:ℕ) * ν ^ (16:ℕ) - 1084 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 10656 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) - 20152 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 213456 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ) - 411868 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 217200 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 8208 * e ^ (2:ℕ) * s * ν ^ (16:ℕ)
  + 208 * e * s ^ (12:ℕ) * ν ^ (6:ℕ) + 9576 * e * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 36288 * e * s ^ (8:ℕ) * ν ^ (10:ℕ) + 77296 * e * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 89904 * e * s ^ (4:ℕ) * ν ^ (14:ℕ) + 46440 * e * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 6912 * e * ν ^ (18:ℕ) - 36 * s ^ (13:ℕ) * ν ^ (6:ℕ) - 484 * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 7656 * s ^ (9:ℕ) * ν ^ (10:ℕ) + 6072 * s ^ (7:ℕ) * ν ^ (12:ℕ) - 4372 * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 5868 * s ^ (3:ℕ) * ν ^ (16:ℕ) + 8208 * s * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r16 (e s ν : ℝ) : ℝ :=
  1728 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 25344 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 91776 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 128256 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 73920 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 13824 * e ^ (7:ℕ) * s * ν ^ (12:ℕ)
  + 3456 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 52864 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 197888 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 278272 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 157056 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 27264 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 1728 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ) + 25952 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 65536 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) - 27072 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 185536 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) - 147104 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 29952 * e ^ (5:ℕ) * s * ν ^ (14:ℕ) + 736 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  - 12992 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) - 96448 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 156928 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) - 80160 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 5952 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 2304 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 28864 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) + 79616 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 75392 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ) + 6656 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 24896 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 9216 * e ^ (3:ℕ) * s * ν ^ (16:ℕ)
  - 3328 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 68352 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 279552 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) - 412672 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 243456 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 45312 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 576 * e * s ^ (13:ℕ) * ν ^ (6:ℕ) + 4640 * e * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 39424 * e * s ^ (9:ℕ) * ν ^ (10:ℕ) + 194240 * e * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 320448 * e * s ^ (5:ℕ) * ν ^ (14:ℕ) + 196128 * e * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 34560 * e * s * ν ^ (18:ℕ) - 608 * s ^ (12:ℕ) * ν ^ (8:ℕ) - 2496 * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 14784 * s ^ (8:ℕ) * ν ^ (12:ℕ) + 22528 * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 6240 * s ^ (4:ℕ) * ν ^ (16:ℕ) - 12096 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r17 (e s ν : ℝ) : ℝ :=
  384 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 4992 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 16128 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 22272 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 14208 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 3456 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 384 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 4992 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 16128 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) + 22272 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 14208 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) + 3456 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 384 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 4992 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 16128 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) - 22272 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 14208 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 3456 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 384 * e * s ^ (13:ℕ) * ν ^ (6:ℕ) + 4992 * e * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 16128 * e * s ^ (9:ℕ) * ν ^ (10:ℕ) + 22272 * e * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 14208 * e * s ^ (5:ℕ) * ν ^ (14:ℕ) + 3456 * e * s ^ (3:ℕ) * ν ^ (16:ℕ)
  - 768 * s ^ (12:ℕ) * ν ^ (8:ℕ) - 9984 * s ^ (10:ℕ) * ν ^ (10:ℕ) - 32256 * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 44544 * s ^ (6:ℕ) * ν ^ (14:ℕ) - 28416 * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 6912 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r18 (e s ν : ℝ) : ℝ :=
  -(1728 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)) - 25344 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 91776 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 128256 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 73920 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 13824 * e ^ (6:ℕ) * s * ν ^ (12:ℕ)
  - 3456 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) - 51328 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 188672 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 259840 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 141696 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 22656 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 1728 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ) - 22656 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 43392 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) + 84480 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 251712 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) + 179328 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 34560 * e ^ (4:ℕ) * s * ν ^ (14:ℕ) + 2400 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 38656 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) + 170816 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 241024 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) + 112224 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 5760 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 928 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 16512 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) - 69824 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 177024 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ) - 224416 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 120064 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 18432 * e ^ (2:ℕ) * s * ν ^ (16:ℕ)
  + 1184 * e * s ^ (12:ℕ) * ν ^ (6:ℕ) + 21632 * e * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 73920 * e * s ^ (8:ℕ) * ν ^ (10:ℕ) + 109952 * e * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 78752 * e * s ^ (4:ℕ) * ν ^ (14:ℕ) + 22272 * e * s ^ (2:ℕ) * ν ^ (16:ℕ)
  - 32 * s ^ (13:ℕ) * ν ^ (6:ℕ) - 1216 * s ^ (11:ℕ) * ν ^ (8:ℕ) + 64 * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 3840 * s ^ (7:ℕ) * ν ^ (12:ℕ) + 9696 * s ^ (5:ℕ) * ν ^ (14:ℕ) + 14016 * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 6912 * s * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r19 (e s ν : ℝ) : ℝ :=
  -(576 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)) - 8448 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 30592 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 42752 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 24640 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 4608 * e ^ (6:ℕ) * s * ν ^ (12:ℕ)
  - 1152 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) - 17408 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 64256 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 91648 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 54400 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 10752 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 576 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ) - 8464 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 21312 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) + 1568 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 45312 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) + 39536 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 9216 * e ^ (4:ℕ) * s * ν ^ (14:ℕ) - 224 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 3456 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) + 21440 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 39296 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) + 29216 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 7680 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 720 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 8736 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) - 18400 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 11008 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ) + 59696 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 52128 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 13824 * e ^ (2:ℕ) * s * ν ^ (16:ℕ)
  + 160 * e * s ^ (12:ℕ) * ν ^ (6:ℕ) + 13184 * e * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 58048 * e * s ^ (8:ℕ) * ν ^ (10:ℕ) + 86400 * e * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 50592 * e * s ^ (4:ℕ) * ν ^ (14:ℕ) + 9216 * e * s ^ (2:ℕ) * ν ^ (16:ℕ)
  - 144 * s ^ (13:ℕ) * ν ^ (6:ℕ) + 688 * s ^ (11:ℕ) * ν ^ (8:ℕ) + 5216 * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 1888 * s ^ (7:ℕ) * ν ^ (12:ℕ) - 8400 * s ^ (5:ℕ) * ν ^ (14:ℕ) - 5904 * s ^ (3:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r20 (e s ν : ℝ) : ℝ :=
  -(384 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)) - 4992 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 16128 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) - 22272 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 14208 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) - 3456 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  - 384 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 4992 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 16128 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) - 22272 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 14208 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) - 3456 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 640 * e * s ^ (12:ℕ) * ν ^ (6:ℕ) + 8320 * e * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 26880 * e * s ^ (8:ℕ) * ν ^ (10:ℕ) + 37120 * e * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 23680 * e * s ^ (4:ℕ) * ν ^ (14:ℕ) + 5760 * e * s ^ (2:ℕ) * ν ^ (16:ℕ)
  - 128 * s ^ (13:ℕ) * ν ^ (6:ℕ) - 1664 * s ^ (11:ℕ) * ν ^ (8:ℕ) - 5376 * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 7424 * s ^ (7:ℕ) * ν ^ (12:ℕ) - 4736 * s ^ (5:ℕ) * ν ^ (14:ℕ) - 1152 * s ^ (3:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r21 (e s ν : ℝ) : ℝ :=
  1944 * e ^ (8:ℕ) * s ^ (10:ℕ) + 31776 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 129744 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 185760 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 99672 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 13824 * e ^ (8:ℕ) * ν ^ (10:ℕ)
  + 3888 * e ^ (7:ℕ) * s ^ (11:ℕ) + 68448 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 299232 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 433728 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 224112 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 25056 * e ^ (7:ℕ) * s * ν ^ (10:ℕ)
  + 1944 * e ^ (6:ℕ) * s ^ (12:ℕ) + 38890 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 167528 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 131948 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 113008 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 134534 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 20160 * e ^ (6:ℕ) * ν ^ (12:ℕ) + 5372 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 42272 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 16936 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 66416 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 41412 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 5040 * e ^ (5:ℕ) * s * ν ^ (12:ℕ) + 3154 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  + 48570 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) + 134772 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 44724 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) - 162854 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 144718 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) - 26496 * e ^ (4:ℕ) * ν ^ (14:ℕ)
  + 2552 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 30816 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 298288 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) - 531360 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 303880 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 37440 * e ^ (3:ℕ) * s * ν ^ (14:ℕ)
  + 1292 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 11446 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 7152 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 33828 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 135924 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 92278 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 7488 * e ^ (2:ℕ) * ν ^ (16:ℕ) + 1068 * e * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 4640 * e * s ^ (9:ℕ) * ν ^ (8:ℕ) - 15992 * e * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 31216 * e * s ^ (5:ℕ) * ν ^ (12:ℕ) - 38356 * e * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 17424 * e * s * ν ^ (16:ℕ) + 82 * s ^ (12:ℕ) * ν ^ (6:ℕ) - 178 * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 6172 * s ^ (8:ℕ) * ν ^ (10:ℕ) - 8692 * s ^ (6:ℕ) * ν ^ (12:ℕ) + 10 * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 2790 * s ^ (2:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r22 (e s ν : ℝ) : ℝ :=
  576 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 8448 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 30592 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 42752 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 24640 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 4608 * e ^ (5:ℕ) * s * ν ^ (12:ℕ)
  + 576 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 9152 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 35456 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 49024 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 25408 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 3264 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 544 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 2816 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 2112 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) - 11648 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 8416 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 1152 * e ^ (3:ℕ) * s * ν ^ (14:ℕ)
  + 704 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 9888 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 32768 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 43968 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 25664 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 5280 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  - 32 * e * s ^ (11:ℕ) * ν ^ (6:ℕ) - 5632 * e * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 32704 * e * s ^ (7:ℕ) * ν ^ (10:ℕ) - 54400 * e * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 33056 * e * s ^ (3:ℕ) * ν ^ (14:ℕ) - 5760 * e * s * ν ^ (16:ℕ) + 128 * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 736 * s ^ (10:ℕ) * ν ^ (8:ℕ) - 2688 * s ^ (8:ℕ) * ν ^ (10:ℕ) - 5056 * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 256 * s ^ (4:ℕ) * ν ^ (14:ℕ) + 2016 * s ^ (2:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r23 (e s ν : ℝ) : ℝ :=
  -(3888 * e ^ (7:ℕ) * s ^ (10:ℕ)) - 63552 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 259488 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 371520 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 199344 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 27648 * e ^ (7:ℕ) * ν ^ (10:ℕ)
  - 7776 * e ^ (6:ℕ) * s ^ (11:ℕ) - 133632 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 571968 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 825984 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 431712 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 51840 * e ^ (6:ℕ) * s * ν ^ (10:ℕ)
  - 3888 * e ^ (5:ℕ) * s ^ (12:ℕ) - 70516 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 265552 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 110232 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 363104 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 323948 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 49536 * e ^ (5:ℕ) * ν ^ (12:ℕ) - 4280 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 6736 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 187152 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 405472 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 243944 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 28080 * e ^ (4:ℕ) * s * ν ^ (12:ℕ) - 3844 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  - 57320 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) - 174296 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 142144 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 44668 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 82120 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) + 16128 * e ^ (3:ℕ) * ν ^ (14:ℕ)
  - 880 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 32768 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 280320 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 480416 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 255344 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 21600 * e ^ (2:ℕ) * s * ν ^ (14:ℕ)
  - 788 * e * s ^ (12:ℕ) * ν ^ (4:ℕ) - 8420 * e * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 26104 * e * s ^ (8:ℕ) * ν ^ (8:ℕ) + 38392 * e * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 18596 * e * s ^ (4:ℕ) * ν ^ (12:ℕ) - 10580 * e * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 12672 * e * ν ^ (16:ℕ) - 408 * s ^ (11:ℕ) * ν ^ (6:ℕ) + 5392 * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 23280 * s ^ (7:ℕ) * ν ^ (10:ℕ) + 34944 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 23656 * s ^ (3:ℕ) * ν ^ (14:ℕ) + 6192 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r24 (e s ν : ℝ) : ℝ :=
  432 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 6336 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 22944 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 32064 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 18480 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 3456 * e ^ (5:ℕ) * s * ν ^ (12:ℕ)
  + 432 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 7072 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 27680 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 39808 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 22704 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 3936 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 320 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 1664 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 14464 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) - 26112 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 17088 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 3456 * e ^ (3:ℕ) * s * ν ^ (14:ℕ)
  + 448 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 5568 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 18816 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 27520 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 18624 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 4800 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  - 112 * e * s ^ (11:ℕ) * ν ^ (6:ℕ) - 8000 * e * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 37408 * e * s ^ (7:ℕ) * ν ^ (10:ℕ) - 58176 * e * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 35568 * e * s ^ (3:ℕ) * ν ^ (14:ℕ) - 6912 * e * s * ν ^ (16:ℕ) + 16 * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 1504 * s ^ (10:ℕ) * ν ^ (8:ℕ) - 8864 * s ^ (8:ℕ) * ν ^ (10:ℕ) - 12288 * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 4080 * s ^ (4:ℕ) * ν ^ (14:ℕ) + 864 * s ^ (2:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r25 (e s ν : ℝ) : ℝ :=
  64 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 832 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 2688 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 3712 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 2368 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 576 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 64 * s ^ (12:ℕ) * ν ^ (6:ℕ) + 832 * s ^ (10:ℕ) * ν ^ (8:ℕ) + 2688 * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 3712 * s ^ (6:ℕ) * ν ^ (12:ℕ) + 2368 * s ^ (4:ℕ) * ν ^ (14:ℕ) + 576 * s ^ (2:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r26 (e s ν : ℝ) : ℝ :=
  -(576 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)) - 8448 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 30592 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 42752 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 24640 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 4608 * e ^ (4:ℕ) * s * ν ^ (12:ℕ)
  - 576 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) - 8640 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 32384 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 42880 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 20288 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 1728 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 128 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 2944 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 19712 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 34560 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 21120 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 3456 * e ^ (2:ℕ) * s * ν ^ (14:ℕ)
  - 160 * e * s ^ (12:ℕ) * ν ^ (4:ℕ) - 3136 * e * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 9664 * e * s ^ (8:ℕ) * ν ^ (8:ℕ) - 13824 * e * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 10400 * e * s ^ (4:ℕ) * ν ^ (12:ℕ) - 3264 * e * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 32 * s ^ (11:ℕ) * ν ^ (6:ℕ) - 768 * s ^ (9:ℕ) * ν ^ (8:ℕ) - 1600 * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 1920 * s ^ (5:ℕ) * ν ^ (12:ℕ) - 2272 * s ^ (3:ℕ) * ν ^ (14:ℕ) - 1152 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r27 (e s ν : ℝ) : ℝ :=
  1944 * e ^ (6:ℕ) * s ^ (10:ℕ) + 31776 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 129744 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 185760 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 99672 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 13824 * e ^ (6:ℕ) * ν ^ (10:ℕ)
  + 3888 * e ^ (5:ℕ) * s ^ (11:ℕ) + 65184 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 272736 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 392256 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 207600 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 26784 * e ^ (5:ℕ) * s * ν ^ (10:ℕ)
  + 1944 * e ^ (4:ℕ) * s ^ (12:ℕ) + 31954 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 104136 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 1564 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 218256 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 172766 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 27072 * e ^ (4:ℕ) * ν ^ (12:ℕ) - 436 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 21936 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 142744 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 248496 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 154324 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 27072 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) + 1018 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  + 17524 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) + 66076 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 79968 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 23258 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 10596 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) - 3456 * e ^ (2:ℕ) * ν ^ (14:ℕ)
  - 292 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) - 16880 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 103512 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) - 156112 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 67748 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) + 1440 * e * s * ν ^ (14:ℕ) + 166 * s ^ (12:ℕ) * ν ^ (4:ℕ)
  - 310 * s ^ (10:ℕ) * ν ^ (6:ℕ) - 5876 * s ^ (8:ℕ) * ν ^ (8:ℕ) + 1060 * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 18254 * s ^ (4:ℕ) * ν ^ (12:ℕ) + 12370 * s ^ (2:ℕ) * ν ^ (14:ℕ) + 576 * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r28 (e s ν : ℝ) : ℝ :=
  -(864 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)) - 12672 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 45888 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 64128 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 36960 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 6912 * e ^ (4:ℕ) * s * ν ^ (12:ℕ)
  - 864 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) - 13376 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 50752 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 70400 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 37728 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 5568 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 480 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 11904 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 56384 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 88192 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 52448 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 9216 * e ^ (2:ℕ) * s * ν ^ (14:ℕ)
  - 544 * e * s ^ (12:ℕ) * ν ^ (4:ℕ) - 7488 * e * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 20672 * e * s ^ (8:ℕ) * ν ^ (8:ℕ) - 32768 * e * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 30752 * e * s ^ (4:ℕ) * ν ^ (12:ℕ) - 11712 * e * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 512 * s ^ (11:ℕ) * ν ^ (6:ℕ) + 11520 * s ^ (9:ℕ) * ν ^ (8:ℕ) + 38400 * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 51200 * s ^ (5:ℕ) * ν ^ (12:ℕ) + 30720 * s ^ (3:ℕ) * ν ^ (14:ℕ) + 6912 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r29 (e s ν : ℝ) : ℝ :=
  -(576 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)) - 8448 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 30592 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 42752 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 24640 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 4608 * e ^ (4:ℕ) * s * ν ^ (12:ℕ)
  - 576 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) - 9216 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 35200 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 51968 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 32320 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 6912 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 224 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 3968 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 19904 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 31616 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 20512 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 4608 * e ^ (2:ℕ) * s * ν ^ (14:ℕ)
  - 320 * e * s ^ (12:ℕ) * ν ^ (4:ℕ) - 2816 * e * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 9088 * e * s ^ (8:ℕ) * ν ^ (8:ℕ) - 9472 * e * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 1344 * e * s ^ (4:ℕ) * ν ^ (12:ℕ) + 1536 * e * s ^ (2:ℕ) * ν ^ (14:ℕ)
  - 160 * s ^ (11:ℕ) * ν ^ (6:ℕ) - 1920 * s ^ (9:ℕ) * ν ^ (8:ℕ) + 1344 * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 7808 * s ^ (5:ℕ) * ν ^ (12:ℕ) + 4704 * s ^ (3:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r30 (e s ν : ℝ) : ℝ :=
  -(128 * e * s ^ (12:ℕ) * ν ^ (4:ℕ)) - 1664 * e * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 5376 * e * s ^ (8:ℕ) * ν ^ (8:ℕ) - 7424 * e * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 4736 * e * s ^ (4:ℕ) * ν ^ (12:ℕ) - 1152 * e * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r31 (e s ν : ℝ) : ℝ :=
  432 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 6336 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 22944 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 32064 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 18480 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 3456 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  + 432 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 6304 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 23072 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 30592 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 15024 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 1632 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 752 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) - 10432 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 39712 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) - 56896 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 32624 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) - 5760 * e * s * ν ^ (14:ℕ) + 144 * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 2208 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 7264 * s ^ (8:ℕ) * ν ^ (8:ℕ) + 15104 * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 16528 * s ^ (4:ℕ) * ν ^ (12:ℕ) + 6624 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r32 (e s ν : ℝ) : ℝ :=
  576 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 8448 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 30592 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 42752 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 24640 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 4608 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  + 576 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 8704 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 32128 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 45824 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 27200 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 5376 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 192 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) - 5376 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 23680 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) - 36608 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 22720 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) - 4608 * e * s * ν ^ (14:ℕ) + 32 * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 1024 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 4544 * s ^ (8:ℕ) * ν ^ (8:ℕ) + 5760 * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 1824 * s ^ (4:ℕ) * ν ^ (12:ℕ) - 384 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r33 (_e s ν : ℝ) : ℝ :=
  64 * s ^ (12:ℕ) * ν ^ (4:ℕ) + 832 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 2688 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 3712 * s ^ (6:ℕ) * ν ^ (10:ℕ) + 2368 * s ^ (4:ℕ) * ν ^ (12:ℕ) + 576 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r34 (e s ν : ℝ) : ℝ :=
  648 * e ^ (6:ℕ) * s ^ (10:ℕ) + 10592 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 43248 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 61920 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 33224 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 4608 * e ^ (6:ℕ) * ν ^ (10:ℕ)
  + 648 * e ^ (5:ℕ) * s ^ (11:ℕ) + 12496 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 58704 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 86112 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 42856 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 3600 * e ^ (5:ℕ) * s * ν ^ (10:ℕ)
  + 1748 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 14032 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 15864 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 4528 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 9260 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 1152 * e ^ (4:ℕ) * ν ^ (12:ℕ)
  + 816 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 13376 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 47712 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 64896 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 36080 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 6336 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  + 1360 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) + 3200 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 28896 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) - 67712 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 42736 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) - 5760 * e ^ (2:ℕ) * ν ^ (14:ℕ)
  + 168 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) + 880 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 10992 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) - 21216 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 6776 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) + 2736 * e * s * ν ^ (14:ℕ) + 260 * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 240 * s ^ (8:ℕ) * ν ^ (8:ℕ) - 1512 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 1264 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 252 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r35 (e s ν : ℝ) : ℝ :=
  144 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 2112 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 7648 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 10688 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 6160 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 1152 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  + 240 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) + 1600 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 2336 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 832 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 144 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) + 144 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 2112 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) + 7648 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 10688 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) + 6160 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 1152 * e * s * ν ^ (14:ℕ) + 240 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 1600 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 2336 * s ^ (6:ℕ) * ν ^ (10:ℕ) + 832 * s ^ (4:ℕ) * ν ^ (12:ℕ) - 144 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r36 (e s ν : ℝ) : ℝ :=
  -(1944 * e ^ (5:ℕ) * s ^ (10:ℕ)) - 31776 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 129744 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 185760 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 99672 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 13824 * e ^ (5:ℕ) * ν ^ (10:ℕ)
  - 1944 * e ^ (4:ℕ) * s ^ (11:ℕ) - 35856 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 162864 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 237600 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 120312 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 11664 * e ^ (4:ℕ) * s * ν ^ (10:ℕ)
  - 2936 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) - 15552 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 25744 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) + 95616 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 66472 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) + 9216 * e ^ (3:ℕ) * ν ^ (12:ℕ)
  - 1340 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) - 20080 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 62408 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 78864 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 44124 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 8928 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  - 1024 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) - 2528 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 34912 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) + 77920 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 46112 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) + 4608 * e * ν ^ (14:ℕ) - 132 * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 1568 * s ^ (9:ℕ) * ν ^ (6:ℕ) + 2152 * s ^ (7:ℕ) * ν ^ (8:ℕ) + 6608 * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 1148 * s ^ (3:ℕ) * ν ^ (12:ℕ) - 1872 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r37 (e s ν : ℝ) : ℝ :=
  -(288 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)) - 4224 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 15296 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 21376 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 12320 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 2304 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  - 224 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) - 1664 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 1600 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) + 896 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 1056 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) - 128 * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 2176 * s ^ (9:ℕ) * ν ^ (6:ℕ) - 6912 * s ^ (7:ℕ) * ν ^ (8:ℕ) - 8960 * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 5248 * s ^ (3:ℕ) * ν ^ (12:ℕ) - 1152 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r38 (e s ν : ℝ) : ℝ :=
  1944 * e ^ (4:ℕ) * s ^ (10:ℕ) + 31776 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 129744 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 185760 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 99672 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 13824 * e ^ (4:ℕ) * ν ^ (10:ℕ)
  + 1944 * e ^ (3:ℕ) * s ^ (11:ℕ) + 34224 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 149616 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 216864 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 112056 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 12528 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  + 956 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) - 4880 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 75800 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 145808 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 88516 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 12672 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  + 560 * e * s ^ (11:ℕ) * ν ^ (2:ℕ) + 8464 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 25600 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) + 29056 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 12368 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 1008 * e * s * ν ^ (12:ℕ) + 196 * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 4880 * s ^ (8:ℕ) * ν ^ (6:ℕ) + 3096 * s ^ (6:ℕ) * ν ^ (8:ℕ) - 6512 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 3772 * s ^ (2:ℕ) * ν ^ (12:ℕ) + 1152 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r39 (e s ν : ℝ) : ℝ :=
  -(144 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)) - 2112 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 7648 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 10688 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 6160 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 1152 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  - 256 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) - 1536 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 3072 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) - 2560 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 768 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) - 16 * s ^ (11:ℕ) * ν ^ (4:ℕ) + 64 * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 736 * s ^ (7:ℕ) * ν ^ (8:ℕ) - 1728 * s ^ (5:ℕ) * ν ^ (10:ℕ) - 912 * s ^ (3:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r40 (e s ν : ℝ) : ℝ :=
  144 * e * s ^ (11:ℕ) * ν ^ (2:ℕ) + 2112 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 7648 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) + 10688 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 6160 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 1152 * e * s * ν ^ (12:ℕ) - 16 * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 64 * s ^ (8:ℕ) * ν ^ (6:ℕ) - 736 * s ^ (6:ℕ) * ν ^ (8:ℕ) - 1728 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 912 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r41 (e s ν : ℝ) : ℝ :=
  -(648 * e ^ (3:ℕ) * s ^ (10:ℕ)) - 10592 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 43248 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 61920 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 33224 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 4608 * e ^ (3:ℕ) * ν ^ (10:ℕ)
  - 648 * e ^ (2:ℕ) * s ^ (11:ℕ) - 10864 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 45456 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 65376 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 34600 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 4464 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 232 * e * s ^ (10:ℕ) * ν ^ (2:ℕ) + 6400 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 34192 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) + 54720 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 31304 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 4608 * e * ν ^ (12:ℕ) - 36 * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 1216 * s ^ (9:ℕ) * ν ^ (4:ℕ) - 6488 * s ^ (7:ℕ) * ν ^ (6:ℕ) - 8176 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 1572 * s ^ (3:ℕ) * ν ^ (10:ℕ) + 1296 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r42 (e s ν : ℝ) : ℝ :=
  288 * e * s ^ (11:ℕ) * ν ^ (2:ℕ) + 4224 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 15296 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) + 21376 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 12320 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 2304 * e * s * ν ^ (12:ℕ) + 256 * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 1536 * s ^ (8:ℕ) * ν ^ (6:ℕ) + 3072 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 2560 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 768 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r43 (_e s ν : ℝ) : ℝ :=
  -(144 * s ^ (11:ℕ) * ν ^ (2:ℕ)) - 2112 * s ^ (9:ℕ) * ν ^ (4:ℕ) - 7648 * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 10688 * s ^ (5:ℕ) * ν ^ (8:ℕ) - 6160 * s ^ (3:ℕ) * ν ^ (10:ℕ) - 1152 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r44 (e s ν : ℝ) : ℝ :=
  81 * e ^ (4:ℕ) * s ^ (10:ℕ) + 1324 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 5406 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 7740 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 4153 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 576 * e ^ (4:ℕ) * ν ^ (10:ℕ)
  + 272 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 2208 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 3456 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 1376 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 144 * e ^ (3:ℕ) * s * ν ^ (10:ℕ) + 82 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 1528 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 5820 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 7960 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 4162 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 576 * e ^ (2:ℕ) * ν ^ (12:ℕ) + 272 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 2208 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) + 3456 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 1376 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) - 144 * e * s * ν ^ (12:ℕ) + s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 204 * s ^ (8:ℕ) * ν ^ (6:ℕ) + 414 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 220 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 9 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r45 (e s ν : ℝ) : ℝ :=
  -(324 * e ^ (3:ℕ) * s ^ (10:ℕ)) - 5296 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 21624 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 30960 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 16612 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 2304 * e ^ (3:ℕ) * ν ^ (10:ℕ)
  - 816 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 6624 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 10368 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 4128 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 432 * e ^ (2:ℕ) * s * ν ^ (10:ℕ) - 164 * e * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 3056 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) - 11640 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 15920 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) - 8324 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 1152 * e * ν ^ (12:ℕ)
  - 272 * s ^ (9:ℕ) * ν ^ (4:ℕ) - 2208 * s ^ (7:ℕ) * ν ^ (6:ℕ) - 3456 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 1376 * s ^ (3:ℕ) * ν ^ (10:ℕ) + 144 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r46 (e s ν : ℝ) : ℝ :=
  486 * e ^ (2:ℕ) * s ^ (10:ℕ) + 7944 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 32436 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 46440 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 24918 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 3456 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  + 816 * e * s ^ (9:ℕ) * ν ^ (2:ℕ) + 6624 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 10368 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) + 4128 * e * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 432 * e * s * ν ^ (10:ℕ) + 82 * s ^ (10:ℕ) * ν ^ (2:ℕ) + 1528 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 5820 * s ^ (6:ℕ) * ν ^ (6:ℕ) + 7960 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 4162 * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 576 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r47 (e s ν : ℝ) : ℝ :=
  -(324 * e * s ^ (10:ℕ)) - 5296 * e * s ^ (8:ℕ) * ν ^ (2:ℕ) - 21624 * e * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 30960 * e * s ^ (4:ℕ) * ν ^ (6:ℕ) - 16612 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 2304 * e * ν ^ (10:ℕ)
  - 272 * s ^ (9:ℕ) * ν ^ (2:ℕ) - 2208 * s ^ (7:ℕ) * ν ^ (4:ℕ) - 3456 * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 1376 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 144 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT1r48 (_e s ν : ℝ) : ℝ :=
  81 * s ^ (10:ℕ) + 1324 * s ^ (8:ℕ) * ν ^ (2:ℕ) + 5406 * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 7740 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 4153 * s ^ (2:ℕ) * ν ^ (8:ℕ) + 576 * ν ^ (10:ℕ)
/-- Real part of the numerator of `T1`. -/
def qT1R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pT1r0 e s ν * k ^ (4:ℕ) + pT1r1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT1r2 e s ν * w ^ (2:ℕ) * c * β₂ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT1r3 e s ν * w ^ (3:ℕ) * c * α * β * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT1r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT1r5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT1r6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT1r7 e s ν * w ^ (4:ℕ) * β ^ (4:ℕ) * V ^ (4:ℕ)
  + pT1r8 e s ν * w ^ (4:ℕ) * c * β ^ (2:ℕ) * β₂ * V ^ (4:ℕ)
  + pT1r9 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β₂ ^ (2:ℕ) * V ^ (4:ℕ)
  + pT1r10 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT1r11 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT1r12 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT1r13 e s ν * w ^ (5:ℕ) * c * α * β ^ (3:ℕ) * V ^ (4:ℕ)
  + pT1r14 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * α₂ * V ^ (4:ℕ)
  + pT1r15 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (3:ℕ) * γ * V ^ (4:ℕ)
  + pT1r16 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * β₂ * V ^ (4:ℕ)
  + pT1r17 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α₂ * β₂ * V ^ (4:ℕ)
  + pT1r18 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ * β₂ * V ^ (4:ℕ)
  + pT1r19 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β ^ (2:ℕ) * γ₂ * V ^ (4:ℕ)
  + pT1r20 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * β₂ * γ₂ * V ^ (4:ℕ)
  + pT1r21 e s ν * w ^ (6:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (4:ℕ)
  + pT1r22 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α * β * α₂ * V ^ (4:ℕ)
  + pT1r23 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α * β ^ (2:ℕ) * γ * V ^ (4:ℕ)
  + pT1r24 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * β₂ * V ^ (4:ℕ)
  + pT1r25 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α₂ ^ (2:ℕ) * V ^ (4:ℕ)
  + pT1r26 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * β * γ * α₂ * V ^ (4:ℕ)
  + pT1r27 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * β ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ)
  + pT1r28 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ * β₂ * V ^ (4:ℕ)
  + pT1r29 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * β * γ₂ * V ^ (4:ℕ)
  + pT1r30 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * α₂ * γ₂ * V ^ (4:ℕ)
  + pT1r31 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (2:ℕ) * β₂ * V ^ (4:ℕ)
  + pT1r32 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * β * γ * γ₂ * V ^ (4:ℕ)
  + pT1r33 e s ν * w ^ (6:ℕ) * c ^ (6:ℕ) * γ₂ ^ (2:ℕ) * V ^ (4:ℕ)
  + pT1r34 e s ν * w ^ (7:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * β * V ^ (4:ℕ)
  + pT1r35 e s ν * w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * α₂ * V ^ (4:ℕ)
  + pT1r36 e s ν * w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * β * γ * V ^ (4:ℕ)
  + pT1r37 e s ν * w ^ (7:ℕ) * c ^ (5:ℕ) * α * γ * α₂ * V ^ (4:ℕ)
  + pT1r38 e s ν * w ^ (7:ℕ) * c ^ (5:ℕ) * α * β * γ ^ (2:ℕ) * V ^ (4:ℕ)
  + pT1r39 e s ν * w ^ (7:ℕ) * c ^ (5:ℕ) * α ^ (2:ℕ) * γ₂ * V ^ (4:ℕ)
  + pT1r40 e s ν * w ^ (7:ℕ) * c ^ (6:ℕ) * γ ^ (2:ℕ) * α₂ * V ^ (4:ℕ)
  + pT1r41 e s ν * w ^ (7:ℕ) * c ^ (6:ℕ) * β * γ ^ (3:ℕ) * V ^ (4:ℕ)
  + pT1r42 e s ν * w ^ (7:ℕ) * c ^ (6:ℕ) * α * γ * γ₂ * V ^ (4:ℕ)
  + pT1r43 e s ν * w ^ (7:ℕ) * c ^ (7:ℕ) * γ ^ (2:ℕ) * γ₂ * V ^ (4:ℕ)
  + pT1r44 e s ν * w ^ (8:ℕ) * c ^ (4:ℕ) * α ^ (4:ℕ) * V ^ (4:ℕ)
  + pT1r45 e s ν * w ^ (8:ℕ) * c ^ (5:ℕ) * α ^ (3:ℕ) * γ * V ^ (4:ℕ)
  + pT1r46 e s ν * w ^ (8:ℕ) * c ^ (6:ℕ) * α ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ)
  + pT1r47 e s ν * w ^ (8:ℕ) * c ^ (7:ℕ) * α * γ ^ (3:ℕ) * V ^ (4:ℕ)
  + pT1r48 e s ν * w ^ (8:ℕ) * c ^ (8:ℕ) * γ ^ (4:ℕ) * V ^ (4:ℕ)
/-- Imaginary part of the numerator of `T1`. -/
def qT1I (_w _c _e _s _ν _α _β _γ _α₂ _β₂ _γ₂ _α₃ _k _V : ℝ) : ℝ :=
  0
/-- Denominator of `T1`. -/
def qT1D (_w _c _e s ν : ℝ) : ℝ := 331776 * ν ^ (14:ℕ) * s ^ (2:ℕ) * (fS1 s ν) ^ (5:ℕ) * (fS4 s ν)
    ^ (2:ℕ) * (fS9 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c0 (e s ν : ℝ) :
    (0 =
      -(pa2u0r0 e s ν * pa2u0i0 e s ν) + pa2u0i0 e s ν * pa2u0r0 e s ν) := by
  simp only [pa2u0i0, pa2u0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c1 (e s ν : ℝ) :
    (0 =
      -(pa2u0r0 e s ν * pa2u0i1 e s ν) - pa2u0r1 e s ν * pa2u0i0 e s ν
      + pa2u0i0 e s ν * pa2u0r1 e s ν + pa2u0i1 e s ν * pa2u0r0 e s ν) := by
  simp only [pa2u0i0, pa2u0i1, pa2u0r0, pa2u0r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c2 (e s ν : ℝ) :
    (0 =
      -(pa2u0r0 e s ν * pa2u0i2 e s ν) - pa2u0r2 e s ν * pa2u0i0 e s ν
      + pa2u0i0 e s ν * pa2u0r2 e s ν + pa2u0i2 e s ν * pa2u0r0 e s ν) := by
  simp only [pa2u0i0, pa2u0i2, pa2u0r0, pa2u0r2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c3 (e s ν : ℝ) :
    (0 =
      -(pa2u0r0 e s ν * pa2u0i3 e s ν) - pa2u0r3 e s ν * pa2u0i0 e s ν
      + pa2u0i0 e s ν * pa2u0r3 e s ν + pa2u0i3 e s ν * pa2u0r0 e s ν) := by
  simp only [pa2u0i0, pa2u0i3, pa2u0r0, pa2u0r3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c4 (e s ν : ℝ) :
    (0 =
      -(pa2u0r0 e s ν * pa2u0i4 e s ν) - pa2u0r4 e s ν * pa2u0i0 e s ν
      + pa2u0i0 e s ν * pa2u0r4 e s ν + pa2u0i4 e s ν * pa2u0r0 e s ν) := by
  simp only [pa2u0i0, pa2u0i4, pa2u0r0, pa2u0r4]; poly_rfl

end powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

end
