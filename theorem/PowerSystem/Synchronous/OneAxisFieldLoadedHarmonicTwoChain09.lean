import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoChain08

/-! # The loaded one-axis machine: the chain of `harmG G 2` (9)

Continuation of `OneAxisFieldLoadedHarmonicTwoChain08` (the closed-form chain of
`harmG_two_loaded`, files `…Chain01` to `…Chain18`, in order): coefficient identities of the step
`T1`.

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
* `HarmTwoChain.iT1c…` — coefficient identities of the step `T1` (one `ring` identity per outer
  monomial).

Corrections.
None: an extension (closed forms of the steps of `harmG_two_loaded`).

Family and connection conclusions.
None: algebra of the response amplitudes of the machine; no family membership is stated.
-/

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

open Complex

set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c5 (e s ν : ℝ) :
    (0 =
      -(pa2u0r0 e s ν * pa2i5 e s ν) - pa2r5 e s ν * pa2u0i0 e s ν + pa2u0i0 e s ν * pa2r5 e s ν
      + pa2i5 e s ν * pa2u0r0 e s ν) := by
  simp only [pa2i5, pa2r5, pa2u0i0, pa2u0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c6 (e s ν : ℝ) :
    (0 =
      -(pa2u0r0 e s ν * pa2i6 e s ν) + pma21i4 e s ν * pa2u0i0 e s ν
      - pa2u0i0 e s ν * pma21i4 e s ν + pa2i6 e s ν * pa2u0r0 e s ν) := by
  simp only [pa2i6, pa2u0i0, pa2u0r0, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c7 (e s ν : ℝ) :
    (0 =
      -(pa2u0r1 e s ν * pa2u0i1 e s ν) + pa2u0i1 e s ν * pa2u0r1 e s ν) := by
  simp only [pa2u0i1, pa2u0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c8 (e s ν : ℝ) :
    (0 =
      -(pa2u0r1 e s ν * pa2u0i2 e s ν) - pa2u0r2 e s ν * pa2u0i1 e s ν
      + pa2u0i1 e s ν * pa2u0r2 e s ν + pa2u0i2 e s ν * pa2u0r1 e s ν) := by
  simp only [pa2u0i1, pa2u0i2, pa2u0r1, pa2u0r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c9 (e s ν : ℝ) :
    (0 =
      -(pa2u0r2 e s ν * pa2u0i2 e s ν) + pa2u0i2 e s ν * pa2u0r2 e s ν) := by
  simp only [pa2u0i2, pa2u0r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c10 (e s ν : ℝ) :
    (0 =
      -(pa2u0r0 e s ν * pa2u0i6 e s ν) - pa2u0r6 e s ν * pa2u0i0 e s ν
      + pa2u0i0 e s ν * pa2u0r6 e s ν + pa2u0i6 e s ν * pa2u0r0 e s ν) := by
  simp only [pa2u0i0, pa2u0i6, pa2u0r0, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c11 (e s ν : ℝ) :
    (0 =
      -(pa2u0r0 e s ν * pa2i8 e s ν) - pa2r8 e s ν * pa2u0i0 e s ν + pa2u0i0 e s ν * pa2r8 e s ν
      + pa2i8 e s ν * pa2u0r0 e s ν) := by
  simp only [pa2i8, pa2r8, pa2u0i0, pa2u0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c12 (e s ν : ℝ) :
    (0 =
      -(pa2u0r0 e s ν * pa2i9 e s ν) - pa2r9 e s ν * pa2u0i0 e s ν + pa2u0i0 e s ν * pa2r9 e s ν
      + pa2i9 e s ν * pa2u0r0 e s ν) := by
  simp only [pa2i9, pa2r9, pa2u0i0, pa2u0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c13 (e s ν : ℝ) :
    (0 =
      -(pa2u0r1 e s ν * pa2u0i3 e s ν) - pa2u0r3 e s ν * pa2u0i1 e s ν
      + pa2u0i1 e s ν * pa2u0r3 e s ν + pa2u0i3 e s ν * pa2u0r1 e s ν) := by
  simp only [pa2u0i1, pa2u0i3, pa2u0r1, pa2u0r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c14 (e s ν : ℝ) :
    (0 =
      -(pa2u0r1 e s ν * pa2u0i4 e s ν) - pa2u0r4 e s ν * pa2u0i1 e s ν
      + pa2u0i1 e s ν * pa2u0r4 e s ν + pa2u0i4 e s ν * pa2u0r1 e s ν) := by
  simp only [pa2u0i1, pa2u0i4, pa2u0r1, pa2u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c15 (e s ν : ℝ) :
    (0 =
      -(pa2u0r1 e s ν * pa2i5 e s ν) - pa2r5 e s ν * pa2u0i1 e s ν + pa2u0i1 e s ν * pa2r5 e s ν
      + pa2i5 e s ν * pa2u0r1 e s ν) := by
  simp only [pa2i5, pa2r5, pa2u0i1, pa2u0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c16 (e s ν : ℝ) :
    (0 =
      -(pa2u0r2 e s ν * pa2u0i3 e s ν) - pa2u0r3 e s ν * pa2u0i2 e s ν
      + pa2u0i2 e s ν * pa2u0r3 e s ν + pa2u0i3 e s ν * pa2u0r2 e s ν) := by
  simp only [pa2u0i2, pa2u0i3, pa2u0r2, pa2u0r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c17 (e s ν : ℝ) :
    (0 =
      -(pa2u0r2 e s ν * pa2u0i4 e s ν) - pa2u0r4 e s ν * pa2u0i2 e s ν
      + pa2u0i2 e s ν * pa2u0r4 e s ν + pa2u0i4 e s ν * pa2u0r2 e s ν) := by
  simp only [pa2u0i2, pa2u0i4, pa2u0r2, pa2u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c18 (e s ν : ℝ) :
    (0 =
      -(pa2u0r2 e s ν * pa2i5 e s ν) - pa2r5 e s ν * pa2u0i2 e s ν + pa2u0i2 e s ν * pa2r5 e s ν
      + pa2i5 e s ν * pa2u0r2 e s ν) := by
  simp only [pa2i5, pa2r5, pa2u0i2, pa2u0r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c19 (e s ν : ℝ) :
    (0 =
      -(pa2u0r1 e s ν * pa2i6 e s ν) + pma21i4 e s ν * pa2u0i1 e s ν
      - pa2u0i1 e s ν * pma21i4 e s ν + pa2i6 e s ν * pa2u0r1 e s ν) := by
  simp only [pa2i6, pa2u0i1, pa2u0r1, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c20 (e s ν : ℝ) :
    (0 =
      -(pa2u0r2 e s ν * pa2i6 e s ν) + pma21i4 e s ν * pa2u0i2 e s ν
      - pa2u0i2 e s ν * pma21i4 e s ν + pa2i6 e s ν * pa2u0r2 e s ν) := by
  simp only [pa2i6, pa2u0i2, pa2u0r2, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c21 (e s ν : ℝ) :
    (0 =
      -(pa2u0r1 e s ν * pa2u0i6 e s ν) - pa2u0r3 e s ν * pa2u0i3 e s ν
      - pa2u0r6 e s ν * pa2u0i1 e s ν + pa2u0i1 e s ν * pa2u0r6 e s ν
      + pa2u0i3 e s ν * pa2u0r3 e s ν + pa2u0i6 e s ν * pa2u0r1 e s ν) := by
  simp only [pa2u0i1, pa2u0i3, pa2u0i6, pa2u0r1, pa2u0r3, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c22 (e s ν : ℝ) :
    (0 =
      -(pa2u0r3 e s ν * pa2u0i4 e s ν) - pa2u0r4 e s ν * pa2u0i3 e s ν
      + pa2u0i3 e s ν * pa2u0r4 e s ν + pa2u0i4 e s ν * pa2u0r3 e s ν) := by
  simp only [pa2u0i3, pa2u0i4, pa2u0r3, pa2u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c23 (e s ν : ℝ) :
    (0 =
      -(pa2u0r1 e s ν * pa2i8 e s ν) - pa2u0r3 e s ν * pa2i5 e s ν - pa2r5 e s ν * pa2u0i3 e s ν
      - pa2r8 e s ν * pa2u0i1 e s ν + pa2u0i1 e s ν * pa2r8 e s ν + pa2u0i3 e s ν * pa2r5 e s ν
      + pa2i5 e s ν * pa2u0r3 e s ν + pa2i8 e s ν * pa2u0r1 e s ν) := by
  simp only [pa2i5, pa2i8, pa2r5, pa2r8, pa2u0i1, pa2u0i3, pa2u0r1, pa2u0r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c24 (e s ν : ℝ) :
    (0 =
      -(pa2u0r2 e s ν * pa2u0i6 e s ν) - pa2u0r6 e s ν * pa2u0i2 e s ν
      + pa2u0i2 e s ν * pa2u0r6 e s ν + pa2u0i6 e s ν * pa2u0r2 e s ν) := by
  simp only [pa2u0i2, pa2u0i6, pa2u0r2, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c25 (e s ν : ℝ) :
    (0 =
      -(pa2u0r4 e s ν * pa2u0i4 e s ν) + pa2u0i4 e s ν * pa2u0r4 e s ν) := by
  simp only [pa2u0i4, pa2u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c26 (e s ν : ℝ) :
    (0 =
      -(pa2u0r4 e s ν * pa2i5 e s ν) - pa2r5 e s ν * pa2u0i4 e s ν + pa2u0i4 e s ν * pa2r5 e s ν
      + pa2i5 e s ν * pa2u0r4 e s ν) := by
  simp only [pa2i5, pa2r5, pa2u0i4, pa2u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c27 (e s ν : ℝ) :
    (0 =
      -(pa2u0r1 e s ν * pa2i9 e s ν) - pa2r5 e s ν * pa2i5 e s ν - pa2r9 e s ν * pa2u0i1 e s ν
      + pa2u0i1 e s ν * pa2r9 e s ν + pa2i5 e s ν * pa2r5 e s ν + pa2i9 e s ν * pa2u0r1 e s ν) := by
  simp only [pa2i5, pa2i9, pa2r5, pa2r9, pa2u0i1, pa2u0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c28 (e s ν : ℝ) :
    (0 =
      -(pa2u0r2 e s ν * pa2i8 e s ν) - pa2r8 e s ν * pa2u0i2 e s ν + pa2u0i2 e s ν * pa2r8 e s ν
      + pa2i8 e s ν * pa2u0r2 e s ν) := by
  simp only [pa2i8, pa2r8, pa2u0i2, pa2u0r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c29 (e s ν : ℝ) :
    (0 =
      -(pa2u0r3 e s ν * pa2i6 e s ν) + pma21i4 e s ν * pa2u0i3 e s ν
      - pa2u0i3 e s ν * pma21i4 e s ν + pa2i6 e s ν * pa2u0r3 e s ν) := by
  simp only [pa2i6, pa2u0i3, pa2u0r3, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c30 (e s ν : ℝ) :
    (0 =
      -(pa2u0r4 e s ν * pa2i6 e s ν) + pma21i4 e s ν * pa2u0i4 e s ν
      - pa2u0i4 e s ν * pma21i4 e s ν + pa2i6 e s ν * pa2u0r4 e s ν) := by
  simp only [pa2i6, pa2u0i4, pa2u0r4, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c31 (e s ν : ℝ) :
    (0 =
      -(pa2u0r2 e s ν * pa2i9 e s ν) - pa2r9 e s ν * pa2u0i2 e s ν + pa2u0i2 e s ν * pa2r9 e s ν
      + pa2i9 e s ν * pa2u0r2 e s ν) := by
  simp only [pa2i9, pa2r9, pa2u0i2, pa2u0r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c32 (e s ν : ℝ) :
    (0 =
      -(pa2r5 e s ν * pa2i6 e s ν) + pma21i4 e s ν * pa2i5 e s ν - pa2i5 e s ν * pma21i4 e s ν
      + pa2i6 e s ν * pa2r5 e s ν) := by
  simp only [pa2i5, pa2i6, pa2r5, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c33 (e s ν : ℝ) :
    (0 =
      pma21i4 e s ν * pa2i6 e s ν - pa2i6 e s ν * pma21i4 e s ν) := by
  simp only [pa2i6, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c34 (e s ν : ℝ) :
    (0 =
      -(pa2u0r3 e s ν * pa2u0i6 e s ν) - pa2u0r6 e s ν * pa2u0i3 e s ν
      + pa2u0i3 e s ν * pa2u0r6 e s ν + pa2u0i6 e s ν * pa2u0r3 e s ν) := by
  simp only [pa2u0i3, pa2u0i6, pa2u0r3, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c35 (e s ν : ℝ) :
    (0 =
      -(pa2u0r4 e s ν * pa2u0i6 e s ν) - pa2u0r6 e s ν * pa2u0i4 e s ν
      + pa2u0i4 e s ν * pa2u0r6 e s ν + pa2u0i6 e s ν * pa2u0r4 e s ν) := by
  simp only [pa2u0i4, pa2u0i6, pa2u0r4, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c36 (e s ν : ℝ) :
    (0 =
      -(pa2u0r3 e s ν * pa2i8 e s ν) - pa2r5 e s ν * pa2u0i6 e s ν - pa2u0r6 e s ν * pa2i5 e s ν
      - pa2r8 e s ν * pa2u0i3 e s ν + pa2u0i3 e s ν * pa2r8 e s ν + pa2i5 e s ν * pa2u0r6 e s ν
      + pa2u0i6 e s ν * pa2r5 e s ν + pa2i8 e s ν * pa2u0r3 e s ν) := by
  simp only [pa2i5, pa2i8, pa2r5, pa2r8, pa2u0i3, pa2u0i6, pa2u0r3, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c37 (e s ν : ℝ) :
    (0 =
      -(pa2u0r4 e s ν * pa2i8 e s ν) - pa2r8 e s ν * pa2u0i4 e s ν + pa2u0i4 e s ν * pa2r8 e s ν
      + pa2i8 e s ν * pa2u0r4 e s ν) := by
  simp only [pa2i8, pa2r8, pa2u0i4, pa2u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c38 (e s ν : ℝ) :
    (0 =
      -(pa2u0r3 e s ν * pa2i9 e s ν) - pa2r5 e s ν * pa2i8 e s ν - pa2r8 e s ν * pa2i5 e s ν
      - pa2r9 e s ν * pa2u0i3 e s ν + pa2u0i3 e s ν * pa2r9 e s ν + pa2i5 e s ν * pa2r8 e s ν
      + pa2i8 e s ν * pa2r5 e s ν + pa2i9 e s ν * pa2u0r3 e s ν) := by
  simp only [pa2i5, pa2i8, pa2i9, pa2r5, pa2r8, pa2r9, pa2u0i3, pa2u0r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c39 (e s ν : ℝ) :
    (0 =
      pma21i4 e s ν * pa2u0i6 e s ν - pa2u0r6 e s ν * pa2i6 e s ν + pa2i6 e s ν * pa2u0r6 e s ν
      - pa2u0i6 e s ν * pma21i4 e s ν) := by
  simp only [pa2i6, pa2u0i6, pa2u0r6, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c40 (e s ν : ℝ) :
    (0 =
      -(pa2u0r4 e s ν * pa2i9 e s ν) - pa2r9 e s ν * pa2u0i4 e s ν + pa2u0i4 e s ν * pa2r9 e s ν
      + pa2i9 e s ν * pa2u0r4 e s ν) := by
  simp only [pa2i9, pa2r9, pa2u0i4, pa2u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c41 (e s ν : ℝ) :
    (0 =
      -(pa2r5 e s ν * pa2i9 e s ν) - pa2r9 e s ν * pa2i5 e s ν + pa2i5 e s ν * pa2r9 e s ν
      + pa2i9 e s ν * pa2r5 e s ν) := by
  simp only [pa2i5, pa2i9, pa2r5, pa2r9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c42 (e s ν : ℝ) :
    (0 =
      pma21i4 e s ν * pa2i8 e s ν - pa2r8 e s ν * pa2i6 e s ν + pa2i6 e s ν * pa2r8 e s ν
      - pa2i8 e s ν * pma21i4 e s ν) := by
  simp only [pa2i6, pa2i8, pa2r8, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c43 (e s ν : ℝ) :
    (0 =
      pma21i4 e s ν * pa2i9 e s ν - pa2r9 e s ν * pa2i6 e s ν + pa2i6 e s ν * pa2r9 e s ν
      - pa2i9 e s ν * pma21i4 e s ν) := by
  simp only [pa2i6, pa2i9, pa2r9, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c44 (e s ν : ℝ) :
    (0 =
      -(pa2u0r6 e s ν * pa2u0i6 e s ν) + pa2u0i6 e s ν * pa2u0r6 e s ν) := by
  simp only [pa2u0i6, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c45 (e s ν : ℝ) :
    (0 =
      -(pa2u0r6 e s ν * pa2i8 e s ν) - pa2r8 e s ν * pa2u0i6 e s ν + pa2u0i6 e s ν * pa2r8 e s ν
      + pa2i8 e s ν * pa2u0r6 e s ν) := by
  simp only [pa2i8, pa2r8, pa2u0i6, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c46 (e s ν : ℝ) :
    (0 =
      -(pa2u0r6 e s ν * pa2i9 e s ν) - pa2r8 e s ν * pa2i8 e s ν - pa2r9 e s ν * pa2u0i6 e s ν
      + pa2u0i6 e s ν * pa2r9 e s ν + pa2i8 e s ν * pa2r8 e s ν + pa2i9 e s ν * pa2u0r6 e s ν) := by
  simp only [pa2i8, pa2i9, pa2r8, pa2r9, pa2u0i6, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c47 (e s ν : ℝ) :
    (0 =
      -(pa2r8 e s ν * pa2i9 e s ν) - pa2r9 e s ν * pa2i8 e s ν + pa2i8 e s ν * pa2r9 e s ν
      + pa2i9 e s ν * pa2r8 e s ν) := by
  simp only [pa2i8, pa2i9, pa2r8, pa2r9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c48 (e s ν : ℝ) :
    (0 =
      -(pa2r9 e s ν * pa2i9 e s ν) + pa2i9 e s ν * pa2r9 e s ν) := by
  simp only [pa2i9, pa2r9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c49 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r0 e s ν =
      pa2u0r0 e s ν * pa2u0r0 e s ν + pa2u0i0 e s ν * pa2u0i0 e s ν) := by
  simp only [fS1, fS9, pT1r0, pa2u0i0, pa2u0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c50 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r1 e s ν =
      pa2u0r0 e s ν * pa2u0r1 e s ν + pa2u0r1 e s ν * pa2u0r0 e s ν
      + pa2u0i0 e s ν * pa2u0i1 e s ν + pa2u0i1 e s ν * pa2u0i0 e s ν) := by
  simp only [fS1, fS9, pT1r1, pa2u0i0, pa2u0i1, pa2u0r0, pa2u0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c51 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r2 e s ν =
      pa2u0r0 e s ν * pa2u0r2 e s ν + pa2u0r2 e s ν * pa2u0r0 e s ν
      + pa2u0i0 e s ν * pa2u0i2 e s ν + pa2u0i2 e s ν * pa2u0i0 e s ν) := by
  simp only [fS1, fS9, pT1r2, pa2u0i0, pa2u0i2, pa2u0r0, pa2u0r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c52 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r3 e s ν =
      pa2u0r0 e s ν * pa2u0r3 e s ν + pa2u0r3 e s ν * pa2u0r0 e s ν
      + pa2u0i0 e s ν * pa2u0i3 e s ν + pa2u0i3 e s ν * pa2u0i0 e s ν) := by
  simp only [fS1, fS9, pT1r3, pa2u0i0, pa2u0i3, pa2u0r0, pa2u0r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c53 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r4 e s ν =
      pa2u0r0 e s ν * pa2u0r4 e s ν + pa2u0r4 e s ν * pa2u0r0 e s ν
      + pa2u0i0 e s ν * pa2u0i4 e s ν + pa2u0i4 e s ν * pa2u0i0 e s ν) := by
  simp only [fS1, fS9, pT1r4, pa2u0i0, pa2u0i4, pa2u0r0, pa2u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c54 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r5 e s ν =
      pa2u0r0 e s ν * pa2r5 e s ν + pa2r5 e s ν * pa2u0r0 e s ν + pa2u0i0 e s ν * pa2i5 e s ν
      + pa2i5 e s ν * pa2u0i0 e s ν) := by
  simp only [fS1, fS9, pT1r5, pa2i5, pa2r5, pa2u0i0, pa2u0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] theorem iT1c55 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r6 e s ν =
      -(pa2u0r0 e s ν * pma21i4 e s ν) - pma21i4 e s ν * pa2u0r0 e s ν
      + pa2u0i0 e s ν * pa2i6 e s ν + pa2i6 e s ν * pa2u0i0 e s ν) := by
  simp only [fS1, fS9, pT1r6, pa2i6, pa2u0i0, pa2u0r0, pma21i4]; ring

end powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

end
