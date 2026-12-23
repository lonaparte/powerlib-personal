import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoChain11

/-! # The loaded one-axis machine: the chain of `harmG G 2` (12)

Continuation of `OneAxisFieldLoadedHarmonicTwoChain11` (the closed-form chain of
`harmG_two_loaded`, files `…Chain01` to `…Chain14`, in order): coefficient identities of the step
`T4`.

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
  a step (`ν ≠ 0`, and `s ≠ 0`, `c ≠ 0`, `e + s ≠ 0` where a common factor is cancelled) are
  stated on that step.
* The identification of the inputs of the chain with the machine (`HarmTwoChain.leaf_…`) is in
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoLeaves.lean`; the matching of the
  steps with the `let`s of `harmG_two_loaded`, giving `harmG harmData 2 = qHR / qHD`, is
  `Loaded.harmG_two_closed` in
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoClosed.lean`. Not covered: the
  sign of `qHR` (positivity certificates towards it:
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoSign.lean`).

Source: the Scope item on the expansion of the composition into one rational function of
`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwo.lean`; `Loaded.harmG_two_loaded`,
`Loaded.harmData_solve`.

Results.
* `HarmTwoChain.iT4c…` — coefficient identities of the step `T4` (one `ring` identity per outer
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
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c63 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r16 e s ν =
      pb1r1 e s ν * pb3r5 e s ν + pb1i1 e s ν * pb3i5 e s ν + pb1r1 e s ν * pb3r5 e s ν
      + pb1i1 e s ν * pb3i5 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r16, pb1i1, pb1r1, pb3i5, pb3r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c64 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r17 e s ν =
      pb1r0 e s ν * pb3r13 e s ν + pb1u1r0 e s ν * pb3r5 e s ν + pb1i0 e s ν * pb3i13 e s ν
      + pb1u1i0 e s ν * pb3i5 e s ν + pb1r0 e s ν * pb3r13 e s ν + pb1u1r0 e s ν * pb3r5 e s ν
      + pb1i0 e s ν * pb3i13 e s ν + pb1u1i0 e s ν * pb3i5 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r17, pb1i0, pb1r0, pb1u1i0, pb1u1r0, pb3i13, pb3i5, pb3r13, pb3r5];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c65 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r18 e s ν =
      pb1r0 e s ν * pb3r14 e s ν + pb1r1 e s ν * pb3r6 e s ν + pb1i0 e s ν * pb3i14 e s ν
      + pb1i1 e s ν * pb3i6 e s ν + pb1r0 e s ν * pb3r14 e s ν + pb1r1 e s ν * pb3r6 e s ν
      + pb1i0 e s ν * pb3i14 e s ν + pb1i1 e s ν * pb3i6 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r18, pb1i0, pb1i1, pb1r0, pb1r1, pb3i14, pb3i6, pb3r14, pb3r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c66 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r19 e s ν =
      pb1r0 e s ν * pb3r15 e s ν + pb1r1 e s ν * pb3r7 e s ν + pb1i0 e s ν * pb3i15 e s ν
      + pb1i1 e s ν * pb3i7 e s ν + pb1r0 e s ν * pb3r15 e s ν + pb1r1 e s ν * pb3r7 e s ν
      + pb1i0 e s ν * pb3i15 e s ν + pb1i1 e s ν * pb3i7 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r19, pb1i0, pb1i1, pb1r0, pb1r1, pb3i15, pb3i7, pb3r15, pb3r7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c67 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r20 e s ν =
      pb1r0 e s ν * pb3r16 e s ν + pb1r1 e s ν * pb3r8 e s ν + pb1u1r0 e s ν * pb3r6 e s ν
      + pb1i0 e s ν * pb3i16 e s ν + pb1i1 e s ν * pb3i8 e s ν + pb1u1i0 e s ν * pb3i6 e s ν
      + pb1r0 e s ν * pb3r16 e s ν + pb1r1 e s ν * pb3r8 e s ν + pb1u1r0 e s ν * pb3r6 e s ν
      + pb1i0 e s ν * pb3i16 e s ν + pb1i1 e s ν * pb3i8 e s ν + pb1u1i0 e s ν * pb3i6 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r20, pb1i0, pb1i1, pb1r0, pb1r1, pb1u1i0, pb1u1r0, pb3i16, pb3i6,
      pb3i8, pb3r16, pb3r6, pb3r8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c68 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r21 e s ν =
      pb1r1 e s ν * pb3r9 e s ν + pb1i1 e s ν * pb3i9 e s ν + pb1r1 e s ν * pb3r9 e s ν
      + pb1i1 e s ν * pb3i9 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r21, pb1i1, pb1r1, pb3i9, pb3r9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c69 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r22 e s ν =
      pb1r0 e s ν * pb3r17 e s ν + pb1u1r0 e s ν * pb3r7 e s ν + pb1i0 e s ν * pb3i17 e s ν
      + pb1u1i0 e s ν * pb3i7 e s ν + pb1r0 e s ν * pb3r17 e s ν + pb1u1r0 e s ν * pb3r7 e s ν
      + pb1i0 e s ν * pb3i17 e s ν + pb1u1i0 e s ν * pb3i7 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r22, pb1i0, pb1r0, pb1u1i0, pb1u1r0, pb3i17, pb3i7, pb3r17, pb3r7];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c70 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r23 e s ν =
      pb1r0 e s ν * pb3r18 e s ν + pb1u1r0 e s ν * pb3r8 e s ν + pb1i0 e s ν * pb3i18 e s ν
      + pb1u1i0 e s ν * pb3i8 e s ν + pb1r0 e s ν * pb3r18 e s ν + pb1u1r0 e s ν * pb3r8 e s ν
      + pb1i0 e s ν * pb3i18 e s ν + pb1u1i0 e s ν * pb3i8 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r23, pb1i0, pb1r0, pb1u1i0, pb1u1r0, pb3i18, pb3i8, pb3r18, pb3r8];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c71 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r24 e s ν =
      pb1r1 e s ν * pb3r10 e s ν + pb1i1 e s ν * pb3i10 e s ν + pb1r1 e s ν * pb3r10 e s ν
      + pb1i1 e s ν * pb3i10 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r24, pb1i1, pb1r1, pb3i10, pb3r10]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c72 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r25 e s ν =
      pb1r1 e s ν * pb3r11 e s ν + pb1u1r0 e s ν * pb3r9 e s ν + pb1i1 e s ν * pb3i11 e s ν
      + pb1u1i0 e s ν * pb3i9 e s ν + pb1r1 e s ν * pb3r11 e s ν + pb1u1r0 e s ν * pb3r9 e s ν
      + pb1i1 e s ν * pb3i11 e s ν + pb1u1i0 e s ν * pb3i9 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r25, pb1i1, pb1r1, pb1u1i0, pb1u1r0, pb3i11, pb3i9, pb3r11, pb3r9];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c73 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r26 e s ν =
      pb1r0 e s ν * pb3r19 e s ν + pb1r1 e s ν * pb3r12 e s ν + pb1i0 e s ν * pb3i19 e s ν
      + pb1i1 e s ν * pb3i12 e s ν + pb1r0 e s ν * pb3r19 e s ν + pb1r1 e s ν * pb3r12 e s ν
      + pb1i0 e s ν * pb3i19 e s ν + pb1i1 e s ν * pb3i12 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r26, pb1i0, pb1i1, pb1r0, pb1r1, pb3i12, pb3i19, pb3r12, pb3r19];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c74 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r27 e s ν =
      pb1u1r0 e s ν * pb3r10 e s ν + pb1u1i0 e s ν * pb3i10 e s ν + pb1u1r0 e s ν * pb3r10 e s ν
      + pb1u1i0 e s ν * pb3i10 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r27, pb1u1i0, pb1u1r0, pb3i10, pb3r10]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c75 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r28 e s ν =
      pb1u1r0 e s ν * pb3r11 e s ν + pb1u1i0 e s ν * pb3i11 e s ν + pb1u1r0 e s ν * pb3r11 e s ν
      + pb1u1i0 e s ν * pb3i11 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r28, pb1u1i0, pb1u1r0, pb3i11, pb3r11]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c76 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r29 e s ν =
      pb1r0 e s ν * pb3r20 e s ν + pb1u1r0 e s ν * pb3r12 e s ν + pb1i0 e s ν * pb3i20 e s ν
      + pb1u1i0 e s ν * pb3i12 e s ν + pb1r0 e s ν * pb3r20 e s ν + pb1u1r0 e s ν * pb3r12 e s ν
      + pb1i0 e s ν * pb3i20 e s ν + pb1u1i0 e s ν * pb3i12 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r29, pb1i0, pb1r0, pb1u1i0, pb1u1r0, pb3i12, pb3i20, pb3r12,
      pb3r20]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c77 (e s ν : ℝ) :
    (-(2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r27 e s ν) =
      pb1r1 e s ν * pb3r13 e s ν + pb1i1 e s ν * pb3i13 e s ν + pb1r1 e s ν * pb3r13 e s ν
      + pb1i1 e s ν * pb3i13 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r27, pb1i1, pb1r1, pb3i13, pb3r13]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c78 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r31 e s ν =
      pb1u1r0 e s ν * pb3r13 e s ν + pb1u1i0 e s ν * pb3i13 e s ν + pb1u1r0 e s ν * pb3r13 e s ν
      + pb1u1i0 e s ν * pb3i13 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r31, pb1u1i0, pb1u1r0, pb3i13, pb3r13]; ring

end powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

end
