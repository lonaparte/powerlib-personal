import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoChain09

/-! # The loaded one-axis machine: the chain of `harmG G 2` (10)

Continuation of `OneAxisFieldLoadedHarmonicTwoChain09` (the closed-form chain of
`harmG_two_loaded`, files `…Chain01` to `…Chain18`, in order): the steps from `T1` on.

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
* `HarmTwoChain.gT1` — the closed forms of these steps of the composition (one theorem `g…` per
  step, 1 steps in this file, from `T1` to `T1`).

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
@[tmio M, powerlib_domain] private theorem iT1c56 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r7 e s ν =
      pa2u0r1 e s ν * pa2u0r1 e s ν + pa2u0i1 e s ν * pa2u0i1 e s ν) := by
  simp only [fS1, fS9, pT1r7, pa2u0i1, pa2u0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c57 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r8 e s ν =
      pa2u0r1 e s ν * pa2u0r2 e s ν + pa2u0r2 e s ν * pa2u0r1 e s ν
      + pa2u0i1 e s ν * pa2u0i2 e s ν + pa2u0i2 e s ν * pa2u0i1 e s ν) := by
  simp only [fS1, fS9, pT1r8, pa2u0i1, pa2u0i2, pa2u0r1, pa2u0r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c58 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r9 e s ν =
      pa2u0r2 e s ν * pa2u0r2 e s ν + pa2u0i2 e s ν * pa2u0i2 e s ν) := by
  simp only [fS1, fS9, pT1r9, pa2u0i2, pa2u0r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c59 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r10 e s ν =
      pa2u0r0 e s ν * pa2u0r6 e s ν + pa2u0r6 e s ν * pa2u0r0 e s ν
      + pa2u0i0 e s ν * pa2u0i6 e s ν + pa2u0i6 e s ν * pa2u0i0 e s ν) := by
  simp only [fS1, fS9, pT1r10, pa2u0i0, pa2u0i6, pa2u0r0, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c60 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r11 e s ν =
      pa2u0r0 e s ν * pa2r8 e s ν + pa2r8 e s ν * pa2u0r0 e s ν + pa2u0i0 e s ν * pa2i8 e s ν
      + pa2i8 e s ν * pa2u0i0 e s ν) := by
  simp only [fS1, fS9, pT1r11, pa2i8, pa2r8, pa2u0i0, pa2u0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c61 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r12 e s ν =
      pa2u0r0 e s ν * pa2r9 e s ν + pa2r9 e s ν * pa2u0r0 e s ν + pa2u0i0 e s ν * pa2i9 e s ν
      + pa2i9 e s ν * pa2u0i0 e s ν) := by
  simp only [fS1, fS9, pT1r12, pa2i9, pa2r9, pa2u0i0, pa2u0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c62 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r13 e s ν =
      pa2u0r1 e s ν * pa2u0r3 e s ν + pa2u0r3 e s ν * pa2u0r1 e s ν
      + pa2u0i1 e s ν * pa2u0i3 e s ν + pa2u0i3 e s ν * pa2u0i1 e s ν) := by
  simp only [fS1, fS9, pT1r13, pa2u0i1, pa2u0i3, pa2u0r1, pa2u0r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c63 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r14 e s ν =
      pa2u0r1 e s ν * pa2u0r4 e s ν + pa2u0r4 e s ν * pa2u0r1 e s ν
      + pa2u0i1 e s ν * pa2u0i4 e s ν + pa2u0i4 e s ν * pa2u0i1 e s ν) := by
  simp only [fS1, fS9, pT1r14, pa2u0i1, pa2u0i4, pa2u0r1, pa2u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c64 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r15 e s ν =
      pa2u0r1 e s ν * pa2r5 e s ν + pa2r5 e s ν * pa2u0r1 e s ν + pa2u0i1 e s ν * pa2i5 e s ν
      + pa2i5 e s ν * pa2u0i1 e s ν) := by
  simp only [fS1, fS9, pT1r15, pa2i5, pa2r5, pa2u0i1, pa2u0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c65 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r16 e s ν =
      pa2u0r2 e s ν * pa2u0r3 e s ν + pa2u0r3 e s ν * pa2u0r2 e s ν
      + pa2u0i2 e s ν * pa2u0i3 e s ν + pa2u0i3 e s ν * pa2u0i2 e s ν) := by
  simp only [fS1, fS9, pT1r16, pa2u0i2, pa2u0i3, pa2u0r2, pa2u0r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c66 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r17 e s ν =
      pa2u0r2 e s ν * pa2u0r4 e s ν + pa2u0r4 e s ν * pa2u0r2 e s ν
      + pa2u0i2 e s ν * pa2u0i4 e s ν + pa2u0i4 e s ν * pa2u0i2 e s ν) := by
  simp only [fS1, fS9, pT1r17, pa2u0i2, pa2u0i4, pa2u0r2, pa2u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c67 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r18 e s ν =
      pa2u0r2 e s ν * pa2r5 e s ν + pa2r5 e s ν * pa2u0r2 e s ν + pa2u0i2 e s ν * pa2i5 e s ν
      + pa2i5 e s ν * pa2u0i2 e s ν) := by
  simp only [fS1, fS9, pT1r18, pa2i5, pa2r5, pa2u0i2, pa2u0r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c68 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r19 e s ν =
      -(pa2u0r1 e s ν * pma21i4 e s ν) - pma21i4 e s ν * pa2u0r1 e s ν
      + pa2u0i1 e s ν * pa2i6 e s ν + pa2i6 e s ν * pa2u0i1 e s ν) := by
  simp only [fS1, fS9, pT1r19, pa2i6, pa2u0i1, pa2u0r1, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c69 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r20 e s ν =
      -(pa2u0r2 e s ν * pma21i4 e s ν) - pma21i4 e s ν * pa2u0r2 e s ν
      + pa2u0i2 e s ν * pa2i6 e s ν + pa2i6 e s ν * pa2u0i2 e s ν) := by
  simp only [fS1, fS9, pT1r20, pa2i6, pa2u0i2, pa2u0r2, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c70 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r21 e s ν =
      pa2u0r1 e s ν * pa2u0r6 e s ν + pa2u0r3 e s ν * pa2u0r3 e s ν
      + pa2u0r6 e s ν * pa2u0r1 e s ν + pa2u0i1 e s ν * pa2u0i6 e s ν
      + pa2u0i3 e s ν * pa2u0i3 e s ν + pa2u0i6 e s ν * pa2u0i1 e s ν) := by
  simp only [fS1, fS9, pT1r21, pa2u0i1, pa2u0i3, pa2u0i6, pa2u0r1, pa2u0r3, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c71 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r22 e s ν =
      pa2u0r3 e s ν * pa2u0r4 e s ν + pa2u0r4 e s ν * pa2u0r3 e s ν
      + pa2u0i3 e s ν * pa2u0i4 e s ν + pa2u0i4 e s ν * pa2u0i3 e s ν) := by
  simp only [fS1, fS9, pT1r22, pa2u0i3, pa2u0i4, pa2u0r3, pa2u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c72 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r23 e s ν =
      pa2u0r1 e s ν * pa2r8 e s ν + pa2u0r3 e s ν * pa2r5 e s ν + pa2r5 e s ν * pa2u0r3 e s ν
      + pa2r8 e s ν * pa2u0r1 e s ν + pa2u0i1 e s ν * pa2i8 e s ν + pa2u0i3 e s ν * pa2i5 e s ν
      + pa2i5 e s ν * pa2u0i3 e s ν + pa2i8 e s ν * pa2u0i1 e s ν) := by
  simp only [fS1, fS9, pT1r23, pa2i5, pa2i8, pa2r5, pa2r8, pa2u0i1, pa2u0i3, pa2u0r1, pa2u0r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c73 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r24 e s ν =
      pa2u0r2 e s ν * pa2u0r6 e s ν + pa2u0r6 e s ν * pa2u0r2 e s ν
      + pa2u0i2 e s ν * pa2u0i6 e s ν + pa2u0i6 e s ν * pa2u0i2 e s ν) := by
  simp only [fS1, fS9, pT1r24, pa2u0i2, pa2u0i6, pa2u0r2, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c74 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r25 e s ν =
      pa2u0r4 e s ν * pa2u0r4 e s ν + pa2u0i4 e s ν * pa2u0i4 e s ν) := by
  simp only [fS1, fS9, pT1r25, pa2u0i4, pa2u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c75 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r26 e s ν =
      pa2u0r4 e s ν * pa2r5 e s ν + pa2r5 e s ν * pa2u0r4 e s ν + pa2u0i4 e s ν * pa2i5 e s ν
      + pa2i5 e s ν * pa2u0i4 e s ν) := by
  simp only [fS1, fS9, pT1r26, pa2i5, pa2r5, pa2u0i4, pa2u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c76 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r27 e s ν =
      pa2u0r1 e s ν * pa2r9 e s ν + pa2r5 e s ν * pa2r5 e s ν + pa2r9 e s ν * pa2u0r1 e s ν
      + pa2u0i1 e s ν * pa2i9 e s ν + pa2i5 e s ν * pa2i5 e s ν + pa2i9 e s ν * pa2u0i1 e s ν) := by
  simp only [fS1, fS9, pT1r27, pa2i5, pa2i9, pa2r5, pa2r9, pa2u0i1, pa2u0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c77 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r28 e s ν =
      pa2u0r2 e s ν * pa2r8 e s ν + pa2r8 e s ν * pa2u0r2 e s ν + pa2u0i2 e s ν * pa2i8 e s ν
      + pa2i8 e s ν * pa2u0i2 e s ν) := by
  simp only [fS1, fS9, pT1r28, pa2i8, pa2r8, pa2u0i2, pa2u0r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c78 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r29 e s ν =
      -(pa2u0r3 e s ν * pma21i4 e s ν) - pma21i4 e s ν * pa2u0r3 e s ν
      + pa2u0i3 e s ν * pa2i6 e s ν + pa2i6 e s ν * pa2u0i3 e s ν) := by
  simp only [fS1, fS9, pT1r29, pa2i6, pa2u0i3, pa2u0r3, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c79 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r30 e s ν =
      -(pa2u0r4 e s ν * pma21i4 e s ν) - pma21i4 e s ν * pa2u0r4 e s ν
      + pa2u0i4 e s ν * pa2i6 e s ν + pa2i6 e s ν * pa2u0i4 e s ν) := by
  simp only [fS1, fS9, pT1r30, pa2i6, pa2u0i4, pa2u0r4, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c80 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r31 e s ν =
      pa2u0r2 e s ν * pa2r9 e s ν + pa2r9 e s ν * pa2u0r2 e s ν + pa2u0i2 e s ν * pa2i9 e s ν
      + pa2i9 e s ν * pa2u0i2 e s ν) := by
  simp only [fS1, fS9, pT1r31, pa2i9, pa2r9, pa2u0i2, pa2u0r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c81 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r32 e s ν =
      -(pa2r5 e s ν * pma21i4 e s ν) - pma21i4 e s ν * pa2r5 e s ν + pa2i5 e s ν * pa2i6 e s ν
      + pa2i6 e s ν * pa2i5 e s ν) := by
  simp only [fS1, fS9, pT1r32, pa2i5, pa2i6, pa2r5, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c82 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r33 e s ν =
      pma21i4 e s ν * pma21i4 e s ν + pa2i6 e s ν * pa2i6 e s ν) := by
  simp only [fS1, fS9, pT1r33, pa2i6, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c83 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r34 e s ν =
      pa2u0r3 e s ν * pa2u0r6 e s ν + pa2u0r6 e s ν * pa2u0r3 e s ν
      + pa2u0i3 e s ν * pa2u0i6 e s ν + pa2u0i6 e s ν * pa2u0i3 e s ν) := by
  simp only [fS1, fS9, pT1r34, pa2u0i3, pa2u0i6, pa2u0r3, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c84 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r35 e s ν =
      pa2u0r4 e s ν * pa2u0r6 e s ν + pa2u0r6 e s ν * pa2u0r4 e s ν
      + pa2u0i4 e s ν * pa2u0i6 e s ν + pa2u0i6 e s ν * pa2u0i4 e s ν) := by
  simp only [fS1, fS9, pT1r35, pa2u0i4, pa2u0i6, pa2u0r4, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c85 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r36 e s ν =
      pa2u0r3 e s ν * pa2r8 e s ν + pa2r5 e s ν * pa2u0r6 e s ν + pa2u0r6 e s ν * pa2r5 e s ν
      + pa2r8 e s ν * pa2u0r3 e s ν + pa2u0i3 e s ν * pa2i8 e s ν + pa2i5 e s ν * pa2u0i6 e s ν
      + pa2u0i6 e s ν * pa2i5 e s ν + pa2i8 e s ν * pa2u0i3 e s ν) := by
  simp only [fS1, fS9, pT1r36, pa2i5, pa2i8, pa2r5, pa2r8, pa2u0i3, pa2u0i6, pa2u0r3, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c86 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r37 e s ν =
      pa2u0r4 e s ν * pa2r8 e s ν + pa2r8 e s ν * pa2u0r4 e s ν + pa2u0i4 e s ν * pa2i8 e s ν
      + pa2i8 e s ν * pa2u0i4 e s ν) := by
  simp only [fS1, fS9, pT1r37, pa2i8, pa2r8, pa2u0i4, pa2u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c87 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r38 e s ν =
      pa2u0r3 e s ν * pa2r9 e s ν + pa2r5 e s ν * pa2r8 e s ν + pa2r8 e s ν * pa2r5 e s ν
      + pa2r9 e s ν * pa2u0r3 e s ν + pa2u0i3 e s ν * pa2i9 e s ν + pa2i5 e s ν * pa2i8 e s ν
      + pa2i8 e s ν * pa2i5 e s ν + pa2i9 e s ν * pa2u0i3 e s ν) := by
  simp only [fS1, fS9, pT1r38, pa2i5, pa2i8, pa2i9, pa2r5, pa2r8, pa2r9, pa2u0i3, pa2u0r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c88 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r39 e s ν =
      -(pma21i4 e s ν * pa2u0r6 e s ν) - pa2u0r6 e s ν * pma21i4 e s ν
      + pa2i6 e s ν * pa2u0i6 e s ν + pa2u0i6 e s ν * pa2i6 e s ν) := by
  simp only [fS1, fS9, pT1r39, pa2i6, pa2u0i6, pa2u0r6, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c89 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r40 e s ν =
      pa2u0r4 e s ν * pa2r9 e s ν + pa2r9 e s ν * pa2u0r4 e s ν + pa2u0i4 e s ν * pa2i9 e s ν
      + pa2i9 e s ν * pa2u0i4 e s ν) := by
  simp only [fS1, fS9, pT1r40, pa2i9, pa2r9, pa2u0i4, pa2u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c90 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r41 e s ν =
      pa2r5 e s ν * pa2r9 e s ν + pa2r9 e s ν * pa2r5 e s ν + pa2i5 e s ν * pa2i9 e s ν
      + pa2i9 e s ν * pa2i5 e s ν) := by
  simp only [fS1, fS9, pT1r41, pa2i5, pa2i9, pa2r5, pa2r9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c91 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r42 e s ν =
      -(pma21i4 e s ν * pa2r8 e s ν) - pa2r8 e s ν * pma21i4 e s ν + pa2i6 e s ν * pa2i8 e s ν
      + pa2i8 e s ν * pa2i6 e s ν) := by
  simp only [fS1, fS9, pT1r42, pa2i6, pa2i8, pa2r8, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c92 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r43 e s ν =
      -(pma21i4 e s ν * pa2r9 e s ν) - pa2r9 e s ν * pma21i4 e s ν + pa2i6 e s ν * pa2i9 e s ν
      + pa2i9 e s ν * pa2i6 e s ν) := by
  simp only [fS1, fS9, pT1r43, pa2i6, pa2i9, pa2r9, pma21i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c93 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r44 e s ν =
      pa2u0r6 e s ν * pa2u0r6 e s ν + pa2u0i6 e s ν * pa2u0i6 e s ν) := by
  simp only [fS1, fS9, pT1r44, pa2u0i6, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c94 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r45 e s ν =
      pa2u0r6 e s ν * pa2r8 e s ν + pa2r8 e s ν * pa2u0r6 e s ν + pa2u0i6 e s ν * pa2i8 e s ν
      + pa2i8 e s ν * pa2u0i6 e s ν) := by
  simp only [fS1, fS9, pT1r45, pa2i8, pa2r8, pa2u0i6, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c95 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r46 e s ν =
      pa2u0r6 e s ν * pa2r9 e s ν + pa2r8 e s ν * pa2r8 e s ν + pa2r9 e s ν * pa2u0r6 e s ν
      + pa2u0i6 e s ν * pa2i9 e s ν + pa2i8 e s ν * pa2i8 e s ν + pa2i9 e s ν * pa2u0i6 e s ν) := by
  simp only [fS1, fS9, pT1r46, pa2i8, pa2i9, pa2r8, pa2r9, pa2u0i6, pa2u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c96 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r47 e s ν =
      pa2r8 e s ν * pa2r9 e s ν + pa2r9 e s ν * pa2r8 e s ν + pa2i8 e s ν * pa2i9 e s ν
      + pa2i9 e s ν * pa2i8 e s ν) := by
  simp only [fS1, fS9, pT1r47, pa2i8, pa2i9, pa2r8, pa2r9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem iT1c97 (e s ν : ℝ) :
    ((fS1 s ν) * (fS9 s ν) * pT1r48 e s ν =
      pa2r9 e s ν * pa2r9 e s ν + pa2i9 e s ν * pa2i9 e s ν) := by
  simp only [fS1, fS9, pT1r48, pa2i9, pa2r9]; ring
/-- The real part of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem aT1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qT1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν) * (fS9 s ν)) =
      qa2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qa2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qa2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qa2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiT1c49_0 := iT1c49 e s ν
  have hiT1c50_0 := iT1c50 e s ν
  have hiT1c51_0 := iT1c51 e s ν
  have hiT1c52_0 := iT1c52 e s ν
  have hiT1c53_0 := iT1c53 e s ν
  have hiT1c54_0 := iT1c54 e s ν
  have hiT1c55_0 := iT1c55 e s ν
  have hiT1c56_0 := iT1c56 e s ν
  have hiT1c57_0 := iT1c57 e s ν
  have hiT1c58_0 := iT1c58 e s ν
  have hiT1c59_0 := iT1c59 e s ν
  have hiT1c60_0 := iT1c60 e s ν
  have hiT1c61_0 := iT1c61 e s ν
  have hiT1c62_0 := iT1c62 e s ν
  have hiT1c63_0 := iT1c63 e s ν
  have hiT1c64_0 := iT1c64 e s ν
  have hiT1c65_0 := iT1c65 e s ν
  have hiT1c66_0 := iT1c66 e s ν
  have hiT1c67_0 := iT1c67 e s ν
  have hiT1c68_0 := iT1c68 e s ν
  have hiT1c69_0 := iT1c69 e s ν
  have hiT1c70_0 := iT1c70 e s ν
  have hiT1c71_0 := iT1c71 e s ν
  have hiT1c72_0 := iT1c72 e s ν
  have hiT1c73_0 := iT1c73 e s ν
  have hiT1c74_0 := iT1c74 e s ν
  have hiT1c75_0 := iT1c75 e s ν
  have hiT1c76_0 := iT1c76 e s ν
  have hiT1c77_0 := iT1c77 e s ν
  have hiT1c78_0 := iT1c78 e s ν
  have hiT1c79_0 := iT1c79 e s ν
  have hiT1c80_0 := iT1c80 e s ν
  have hiT1c81_0 := iT1c81 e s ν
  have hiT1c82_0 := iT1c82 e s ν
  have hiT1c83_0 := iT1c83 e s ν
  have hiT1c84_0 := iT1c84 e s ν
  have hiT1c85_0 := iT1c85 e s ν
  have hiT1c86_0 := iT1c86 e s ν
  have hiT1c87_0 := iT1c87 e s ν
  have hiT1c88_0 := iT1c88 e s ν
  have hiT1c89_0 := iT1c89 e s ν
  have hiT1c90_0 := iT1c90 e s ν
  have hiT1c91_0 := iT1c91 e s ν
  have hiT1c92_0 := iT1c92 e s ν
  have hiT1c93_0 := iT1c93 e s ν
  have hiT1c94_0 := iT1c94 e s ν
  have hiT1c95_0 := iT1c95 e s ν
  have hiT1c96_0 := iT1c96 e s ν
  have hiT1c97_0 := iT1c97 e s ν
  simp only [qT1R, qa2I, qa2R]
  linear_combination k ^ (4:ℕ) * hiT1c49_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) *
      hiT1c50_0
    + w ^ (2:ℕ) * c * β₂ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT1c51_0
    + w ^ (3:ℕ) * c * α * β * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT1c52_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT1c53_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT1c54_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT1c55_0
    + w ^ (4:ℕ) * β ^ (4:ℕ) * V ^ (4:ℕ) * hiT1c56_0
    + w ^ (4:ℕ) * c * β ^ (2:ℕ) * β₂ * V ^ (4:ℕ) * hiT1c57_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β₂ ^ (2:ℕ) * V ^ (4:ℕ) * hiT1c58_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT1c59_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT1c60_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT1c61_0
    + w ^ (5:ℕ) * c * α * β ^ (3:ℕ) * V ^ (4:ℕ) * hiT1c62_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * α₂ * V ^ (4:ℕ) * hiT1c63_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (3:ℕ) * γ * V ^ (4:ℕ) * hiT1c64_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * β₂ * V ^ (4:ℕ) * hiT1c65_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α₂ * β₂ * V ^ (4:ℕ) * hiT1c66_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ * β₂ * V ^ (4:ℕ) * hiT1c67_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β ^ (2:ℕ) * γ₂ * V ^ (4:ℕ) * hiT1c68_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * β₂ * γ₂ * V ^ (4:ℕ) * hiT1c69_0
    + w ^ (6:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (4:ℕ) * hiT1c70_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α * β * α₂ * V ^ (4:ℕ) * hiT1c71_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α * β ^ (2:ℕ) * γ * V ^ (4:ℕ) * hiT1c72_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * β₂ * V ^ (4:ℕ) * hiT1c73_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α₂ ^ (2:ℕ) * V ^ (4:ℕ) * hiT1c74_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * β * γ * α₂ * V ^ (4:ℕ) * hiT1c75_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * β ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiT1c76_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ * β₂ * V ^ (4:ℕ) * hiT1c77_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * β * γ₂ * V ^ (4:ℕ) * hiT1c78_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * α₂ * γ₂ * V ^ (4:ℕ) * hiT1c79_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (2:ℕ) * β₂ * V ^ (4:ℕ) * hiT1c80_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * β * γ * γ₂ * V ^ (4:ℕ) * hiT1c81_0
    + w ^ (6:ℕ) * c ^ (6:ℕ) * γ₂ ^ (2:ℕ) * V ^ (4:ℕ) * hiT1c82_0
    + w ^ (7:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * β * V ^ (4:ℕ) * hiT1c83_0
    + w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * α₂ * V ^ (4:ℕ) * hiT1c84_0
    + w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * β * γ * V ^ (4:ℕ) * hiT1c85_0
    + w ^ (7:ℕ) * c ^ (5:ℕ) * α * γ * α₂ * V ^ (4:ℕ) * hiT1c86_0
    + w ^ (7:ℕ) * c ^ (5:ℕ) * α * β * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiT1c87_0
    + w ^ (7:ℕ) * c ^ (5:ℕ) * α ^ (2:ℕ) * γ₂ * V ^ (4:ℕ) * hiT1c88_0
    + w ^ (7:ℕ) * c ^ (6:ℕ) * γ ^ (2:ℕ) * α₂ * V ^ (4:ℕ) * hiT1c89_0
    + w ^ (7:ℕ) * c ^ (6:ℕ) * β * γ ^ (3:ℕ) * V ^ (4:ℕ) * hiT1c90_0
    + w ^ (7:ℕ) * c ^ (6:ℕ) * α * γ * γ₂ * V ^ (4:ℕ) * hiT1c91_0
    + w ^ (7:ℕ) * c ^ (7:ℕ) * γ ^ (2:ℕ) * γ₂ * V ^ (4:ℕ) * hiT1c92_0
    + w ^ (8:ℕ) * c ^ (4:ℕ) * α ^ (4:ℕ) * V ^ (4:ℕ) * hiT1c93_0
    + w ^ (8:ℕ) * c ^ (5:ℕ) * α ^ (3:ℕ) * γ * V ^ (4:ℕ) * hiT1c94_0
    + w ^ (8:ℕ) * c ^ (6:ℕ) * α ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiT1c95_0
    + w ^ (8:ℕ) * c ^ (7:ℕ) * α * γ ^ (3:ℕ) * V ^ (4:ℕ) * hiT1c96_0
    + w ^ (8:ℕ) * c ^ (8:ℕ) * γ ^ (4:ℕ) * V ^ (4:ℕ) * hiT1c97_0
/-- The imaginary part of the step `T1`. -/
@[tmio M, powerlib_domain] private theorem aT1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qT1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν) * (fS9 s ν)) =
      -(qa2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qa2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
      + qa2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qa2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiT1c0_0 := iT1c0 e s ν
  have hiT1c1_0 := iT1c1 e s ν
  have hiT1c2_0 := iT1c2 e s ν
  have hiT1c3_0 := iT1c3 e s ν
  have hiT1c4_0 := iT1c4 e s ν
  have hiT1c5_0 := iT1c5 e s ν
  have hiT1c6_0 := iT1c6 e s ν
  have hiT1c7_0 := iT1c7 e s ν
  have hiT1c8_0 := iT1c8 e s ν
  have hiT1c9_0 := iT1c9 e s ν
  have hiT1c10_0 := iT1c10 e s ν
  have hiT1c11_0 := iT1c11 e s ν
  have hiT1c12_0 := iT1c12 e s ν
  have hiT1c13_0 := iT1c13 e s ν
  have hiT1c14_0 := iT1c14 e s ν
  have hiT1c15_0 := iT1c15 e s ν
  have hiT1c16_0 := iT1c16 e s ν
  have hiT1c17_0 := iT1c17 e s ν
  have hiT1c18_0 := iT1c18 e s ν
  have hiT1c19_0 := iT1c19 e s ν
  have hiT1c20_0 := iT1c20 e s ν
  have hiT1c21_0 := iT1c21 e s ν
  have hiT1c22_0 := iT1c22 e s ν
  have hiT1c23_0 := iT1c23 e s ν
  have hiT1c24_0 := iT1c24 e s ν
  have hiT1c25_0 := iT1c25 e s ν
  have hiT1c26_0 := iT1c26 e s ν
  have hiT1c27_0 := iT1c27 e s ν
  have hiT1c28_0 := iT1c28 e s ν
  have hiT1c29_0 := iT1c29 e s ν
  have hiT1c30_0 := iT1c30 e s ν
  have hiT1c31_0 := iT1c31 e s ν
  have hiT1c32_0 := iT1c32 e s ν
  have hiT1c33_0 := iT1c33 e s ν
  have hiT1c34_0 := iT1c34 e s ν
  have hiT1c35_0 := iT1c35 e s ν
  have hiT1c36_0 := iT1c36 e s ν
  have hiT1c37_0 := iT1c37 e s ν
  have hiT1c38_0 := iT1c38 e s ν
  have hiT1c39_0 := iT1c39 e s ν
  have hiT1c40_0 := iT1c40 e s ν
  have hiT1c41_0 := iT1c41 e s ν
  have hiT1c42_0 := iT1c42 e s ν
  have hiT1c43_0 := iT1c43 e s ν
  have hiT1c44_0 := iT1c44 e s ν
  have hiT1c45_0 := iT1c45 e s ν
  have hiT1c46_0 := iT1c46 e s ν
  have hiT1c47_0 := iT1c47 e s ν
  have hiT1c48_0 := iT1c48 e s ν
  simp only [qT1I, qa2I, qa2R]
  linear_combination k ^ (4:ℕ) * hiT1c0_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT1c1_0
    + w ^ (2:ℕ) * c * β₂ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT1c2_0
    + w ^ (3:ℕ) * c * α * β * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT1c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT1c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT1c5_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT1c6_0
    + w ^ (4:ℕ) * β ^ (4:ℕ) * V ^ (4:ℕ) * hiT1c7_0
    + w ^ (4:ℕ) * c * β ^ (2:ℕ) * β₂ * V ^ (4:ℕ) * hiT1c8_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β₂ ^ (2:ℕ) * V ^ (4:ℕ) * hiT1c9_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT1c10_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT1c11_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT1c12_0
    + w ^ (5:ℕ) * c * α * β ^ (3:ℕ) * V ^ (4:ℕ) * hiT1c13_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * α₂ * V ^ (4:ℕ) * hiT1c14_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (3:ℕ) * γ * V ^ (4:ℕ) * hiT1c15_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * β₂ * V ^ (4:ℕ) * hiT1c16_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α₂ * β₂ * V ^ (4:ℕ) * hiT1c17_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ * β₂ * V ^ (4:ℕ) * hiT1c18_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β ^ (2:ℕ) * γ₂ * V ^ (4:ℕ) * hiT1c19_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * β₂ * γ₂ * V ^ (4:ℕ) * hiT1c20_0
    + w ^ (6:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (4:ℕ) * hiT1c21_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α * β * α₂ * V ^ (4:ℕ) * hiT1c22_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α * β ^ (2:ℕ) * γ * V ^ (4:ℕ) * hiT1c23_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * β₂ * V ^ (4:ℕ) * hiT1c24_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α₂ ^ (2:ℕ) * V ^ (4:ℕ) * hiT1c25_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * β * γ * α₂ * V ^ (4:ℕ) * hiT1c26_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * β ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiT1c27_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ * β₂ * V ^ (4:ℕ) * hiT1c28_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * β * γ₂ * V ^ (4:ℕ) * hiT1c29_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * α₂ * γ₂ * V ^ (4:ℕ) * hiT1c30_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (2:ℕ) * β₂ * V ^ (4:ℕ) * hiT1c31_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * β * γ * γ₂ * V ^ (4:ℕ) * hiT1c32_0
    + w ^ (6:ℕ) * c ^ (6:ℕ) * γ₂ ^ (2:ℕ) * V ^ (4:ℕ) * hiT1c33_0
    + w ^ (7:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * β * V ^ (4:ℕ) * hiT1c34_0
    + w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * α₂ * V ^ (4:ℕ) * hiT1c35_0
    + w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * β * γ * V ^ (4:ℕ) * hiT1c36_0
    + w ^ (7:ℕ) * c ^ (5:ℕ) * α * γ * α₂ * V ^ (4:ℕ) * hiT1c37_0
    + w ^ (7:ℕ) * c ^ (5:ℕ) * α * β * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiT1c38_0
    + w ^ (7:ℕ) * c ^ (5:ℕ) * α ^ (2:ℕ) * γ₂ * V ^ (4:ℕ) * hiT1c39_0
    + w ^ (7:ℕ) * c ^ (6:ℕ) * γ ^ (2:ℕ) * α₂ * V ^ (4:ℕ) * hiT1c40_0
    + w ^ (7:ℕ) * c ^ (6:ℕ) * β * γ ^ (3:ℕ) * V ^ (4:ℕ) * hiT1c41_0
    + w ^ (7:ℕ) * c ^ (6:ℕ) * α * γ * γ₂ * V ^ (4:ℕ) * hiT1c42_0
    + w ^ (7:ℕ) * c ^ (7:ℕ) * γ ^ (2:ℕ) * γ₂ * V ^ (4:ℕ) * hiT1c43_0
    + w ^ (8:ℕ) * c ^ (4:ℕ) * α ^ (4:ℕ) * V ^ (4:ℕ) * hiT1c44_0
    + w ^ (8:ℕ) * c ^ (5:ℕ) * α ^ (3:ℕ) * γ * V ^ (4:ℕ) * hiT1c45_0
    + w ^ (8:ℕ) * c ^ (6:ℕ) * α ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiT1c46_0
    + w ^ (8:ℕ) * c ^ (7:ℕ) * α * γ ^ (3:ℕ) * V ^ (4:ℕ) * hiT1c47_0
    + w ^ (8:ℕ) * c ^ (8:ℕ) * γ ^ (4:ℕ) * V ^ (4:ℕ) * hiT1c48_0
/-- The closed form of the step `T1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gT1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X x_a2 :
    ℂ) (hX : X = (1:ℂ) * x_a2 * star x_a2) (h_a2 : x_a2 * ((qa2D w c e s ν : ℝ) : ℂ) = ((qa2R w c e
    s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qa2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qT1D w c e s ν : ℝ) : ℂ) = ((qT1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qT1I w c
        e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fS1 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fS1 s ν) * (fS9 s ν) : ℝ) ≠ 0 := mul_ne_zero (fS1_ne s hν) (fS9_ne s hν)
    exact_mod_cast h
  have hs_a2 := rep_star h_a2
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aT1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aT1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qT1D w c e s ν * ((fS1 s ν) * (fS9 s ν)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qa2D w c e s ν *
      qa2D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qT1D, qa2D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_a2 * star x_a2) * hD0 + ((1:ℂ) * star x_a2 * ((qa2D w c e s ν :
      ℝ) : ℂ)) * h_a2 + ((1:ℂ) * (((qa2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qa2I w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * hs_a2 - hr - I * hi + ((-1:ℂ) * 1 * ((qa2I w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qa2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ)) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT2r0 (e s ν : ℝ) : ℝ :=
  196 * e ^ (8:ℕ) * s ^ (8:ℕ) + 1288 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 1668 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 896 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 256 * e ^ (8:ℕ) * ν ^ (8:ℕ) + 392 * e ^ (7:ℕ) * s ^ (9:ℕ)
  + 2828 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 1872 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 7348 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 128 * e ^ (7:ℕ) * s * ν ^ (8:ℕ)
  + 196 * e ^ (6:ℕ) * s ^ (10:ℕ) + 2200 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 1395 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 12866 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 4921 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 996 * e ^ (6:ℕ) * ν ^ (10:ℕ)
  + 1320 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 870 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 5772 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 12690 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 2448 * e ^ (5:ℕ) * s * ν ^ (10:ℕ) + 660 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 3 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 3315 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 2013 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 1467 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 252 * e ^ (4:ℕ) * ν ^ (12:ℕ) - 318 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 4500 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 5550 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 10056 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 1920 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  + 489 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) - 1085 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 790 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 14763 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 2885 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) - 164 * e ^ (2:ℕ) * ν ^ (14:ℕ)
  - 1246 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) - 802 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 2094 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) - 9982 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 400 * e * s * ν ^ (14:ℕ) + 25 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 916 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 1422 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 1784 * s ^ (4:ℕ) * ν ^ (12:ℕ) + 1465 * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 324 * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT2r1 (e s ν : ℝ) : ℝ :=
  196 * e ^ (6:ℕ) * s ^ (8:ℕ) + 1288 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 1668 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 896 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 256 * e ^ (6:ℕ) * ν ^ (8:ℕ) + 196 * e ^ (5:ℕ) * s ^ (9:ℕ)
  + 1666 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 672 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 6110 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 128 * e ^ (5:ℕ) * s * ν ^ (8:ℕ)
  + 1022 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 398 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 4302 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 3290 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 920 * e ^ (4:ℕ) * ν ^ (10:ℕ) + 770 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 1862 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 870 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 2546 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 1040 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  - 92 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 2708 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 5412 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 2548 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 160 * e ^ (2:ℕ) * ν ^ (12:ℕ) + 574 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 196 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) + 198 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 8656 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 1168 * e * s * ν ^ (12:ℕ) - 918 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 1818 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 558 * s ^ (4:ℕ) * ν ^ (10:ℕ) - 1638 * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 504 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT2r2 (e s ν : ℝ) : ℝ :=
  -(196 * e ^ (5:ℕ) * s ^ (8:ℕ)) - 1288 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 1668 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 896 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 256 * e ^ (5:ℕ) * ν ^ (8:ℕ) - 196 * e ^ (4:ℕ) * s ^ (9:ℕ)
  - 1582 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 456 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 5858 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 256 * e ^ (4:ℕ) * s * ν ^ (8:ℕ)
  - 690 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 1344 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 6414 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 3108 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 576 * e ^ (3:ℕ) * ν ^ (10:ℕ) - 522 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 324 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 222 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 5280 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 984 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 334 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) + 1120 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 654 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) - 68 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 64 * e * ν ^ (12:ℕ)
  - 110 * s ^ (9:ℕ) * ν ^ (4:ℕ) + 334 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 918 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 398 * s ^ (3:ℕ) * ν ^ (10:ℕ) - 8 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT2r3 (e s ν : ℝ) : ℝ :=
  49 * e ^ (4:ℕ) * s ^ (8:ℕ) + 322 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 417 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 224 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 64 * e ^ (4:ℕ) * ν ^ (8:ℕ) + 126 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 132 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 1218 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 96 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) + 245 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 851 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 795 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 449 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 260 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  + 126 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) - 132 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 1218 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) - 96 * e * s * ν ^ (10:ℕ) + 196 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 529 * s ^ (6:ℕ) * ν ^ (6:ℕ) + 378 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 673 * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 196 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT2r4 (e s ν : ℝ) : ℝ :=
  -(98 * e ^ (3:ℕ) * s ^ (8:ℕ)) - 644 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 834 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 448 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 128 * e ^ (3:ℕ) * ν ^ (8:ℕ) - 210 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 372 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 2310 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 266 * e * s ^ (8:ℕ) * ν ^ (2:ℕ) - 392 * e * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 270 * e * s ^ (4:ℕ) * ν ^ (6:ℕ) - 788 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 320 * e * ν ^ (10:ℕ)
  - 30 * s ^ (7:ℕ) * ν ^ (4:ℕ) - 108 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 342 * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 264 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT2r5 (e s ν : ℝ) : ℝ :=
  49 * e ^ (2:ℕ) * s ^ (8:ℕ) + 322 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 417 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 224 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 64 * e ^ (2:ℕ) * ν ^ (8:ℕ) + 84 * e * s ^ (7:ℕ) * ν ^ (2:ℕ) - 240 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 1092 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) + 96 * e * s * ν ^ (8:ℕ) + 121 * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 190 * s ^ (6:ℕ) * ν ^ (4:ℕ) + 9 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 436 * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 64 * ν ^ (10:ℕ)
/-- Real part of the numerator of `T2`. -/
def qT2R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pT2r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT2r1 e s ν * w ^ (3:ℕ) * c * α * β * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT2r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT2r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT2r4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT2r5 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `T2`. -/
def qT2I (_w _c _e _s _ν _α _β _γ _α₂ _β₂ _γ₂ _α₃ _k _V : ℝ) : ℝ :=
  0
/-- Denominator of `T2`. -/
def qT2D (_w _c _e s ν : ℝ) : ℝ := 5184 * ν ^ (8:ℕ) * (fS1 s ν) ^ (5:ℕ) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T2`. -/
@[tmio M, powerlib_domain] theorem iT2c0 (e s ν : ℝ) :
    (0 =
      -(pb2r0 e s ν * pb2i0 e s ν) + pb2i0 e s ν * pb2r0 e s ν) := by
  simp only [pb2i0, pb2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T2`. -/
@[tmio M, powerlib_domain] theorem iT2c1 (e s ν : ℝ) :
    (0 =
      -(pb2r0 e s ν * pb2i1 e s ν) - pb2r1 e s ν * pb2i0 e s ν + pb2i0 e s ν * pb2r1 e s ν
      + pb2i1 e s ν * pb2r0 e s ν) := by
  simp only [pb2i0, pb2i1, pb2r0, pb2r1]; ring

end powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

end
