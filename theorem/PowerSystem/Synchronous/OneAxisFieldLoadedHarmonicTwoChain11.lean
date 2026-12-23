import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoChain10

/-! # The loaded one-axis machine: the chain of `harmG G 2` (11)

Continuation of `OneAxisFieldLoadedHarmonicTwoChain10` (the closed-form chain of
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
@[tmio M, powerlib_domain] theorem iT4c47 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r0 e s ν =
      pb1r0 e s ν * pb3r0 e s ν + pb1i0 e s ν * pb3i0 e s ν + pb1r0 e s ν * pb3r0 e s ν
      + pb1i0 e s ν * pb3i0 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r0, pb1i0, pb1r0, pb3i0, pb3r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c48 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r1 e s ν =
      pb1r0 e s ν * pb3r1 e s ν + pb1r1 e s ν * pb3r0 e s ν + pb1i0 e s ν * pb3i1 e s ν
      + pb1i1 e s ν * pb3i0 e s ν + pb1r0 e s ν * pb3r1 e s ν + pb1r1 e s ν * pb3r0 e s ν
      + pb1i0 e s ν * pb3i1 e s ν + pb1i1 e s ν * pb3i0 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r1, pb1i0, pb1i1, pb1r0, pb1r1, pb3i0, pb3i1, pb3r0, pb3r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c49 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r2 e s ν =
      pb1r0 e s ν * pb3r2 e s ν + pb1u1r0 e s ν * pb3r0 e s ν + pb1i0 e s ν * pb3i2 e s ν
      + pb1u1i0 e s ν * pb3i0 e s ν + pb1r0 e s ν * pb3r2 e s ν + pb1u1r0 e s ν * pb3r0 e s ν
      + pb1i0 e s ν * pb3i2 e s ν + pb1u1i0 e s ν * pb3i0 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r2, pb1i0, pb1r0, pb1u1i0, pb1u1r0, pb3i0, pb3i2, pb3r0, pb3r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c50 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r3 e s ν =
      pb1r0 e s ν * pb3r3 e s ν + pb1i0 e s ν * pb3i3 e s ν + pb1r0 e s ν * pb3r3 e s ν
      + pb1i0 e s ν * pb3i3 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r3, pb1i0, pb1r0, pb3i3, pb3r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c51 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r4 e s ν =
      pb1r0 e s ν * pb3r4 e s ν + pb1i0 e s ν * pb3i4 e s ν + pb1r0 e s ν * pb3r4 e s ν
      + pb1i0 e s ν * pb3i4 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r4, pb1i0, pb1r0, pb3i4, pb3r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c52 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r5 e s ν =
      pb1r0 e s ν * pb3r5 e s ν + pb1i0 e s ν * pb3i5 e s ν + pb1r0 e s ν * pb3r5 e s ν
      + pb1i0 e s ν * pb3i5 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r5, pb1i0, pb1r0, pb3i5, pb3r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c53 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r6 e s ν =
      pb1r1 e s ν * pb3r1 e s ν + pb1i1 e s ν * pb3i1 e s ν + pb1r1 e s ν * pb3r1 e s ν
      + pb1i1 e s ν * pb3i1 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r6, pb1i1, pb1r1, pb3i1, pb3r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c54 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r7 e s ν =
      pb1r1 e s ν * pb3r2 e s ν + pb1u1r0 e s ν * pb3r1 e s ν + pb1i1 e s ν * pb3i2 e s ν
      + pb1u1i0 e s ν * pb3i1 e s ν + pb1r1 e s ν * pb3r2 e s ν + pb1u1r0 e s ν * pb3r1 e s ν
      + pb1i1 e s ν * pb3i2 e s ν + pb1u1i0 e s ν * pb3i1 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r7, pb1i1, pb1r1, pb1u1i0, pb1u1r0, pb3i1, pb3i2, pb3r1, pb3r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c55 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r8 e s ν =
      pb1u1r0 e s ν * pb3r2 e s ν + pb1u1i0 e s ν * pb3i2 e s ν + pb1u1r0 e s ν * pb3r2 e s ν
      + pb1u1i0 e s ν * pb3i2 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r8, pb1u1i0, pb1u1r0, pb3i2, pb3r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c56 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r9 e s ν =
      pb1r0 e s ν * pb3r6 e s ν + pb1r1 e s ν * pb3r3 e s ν + pb1i0 e s ν * pb3i6 e s ν
      + pb1i1 e s ν * pb3i3 e s ν + pb1r0 e s ν * pb3r6 e s ν + pb1r1 e s ν * pb3r3 e s ν
      + pb1i0 e s ν * pb3i6 e s ν + pb1i1 e s ν * pb3i3 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r9, pb1i0, pb1i1, pb1r0, pb1r1, pb3i3, pb3i6, pb3r3, pb3r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c57 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r10 e s ν =
      pb1r0 e s ν * pb3r7 e s ν + pb1i0 e s ν * pb3i7 e s ν + pb1r0 e s ν * pb3r7 e s ν
      + pb1i0 e s ν * pb3i7 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r10, pb1i0, pb1r0, pb3i7, pb3r7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c58 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r11 e s ν =
      pb1r0 e s ν * pb3r8 e s ν + pb1u1r0 e s ν * pb3r3 e s ν + pb1i0 e s ν * pb3i8 e s ν
      + pb1u1i0 e s ν * pb3i3 e s ν + pb1r0 e s ν * pb3r8 e s ν + pb1u1r0 e s ν * pb3r3 e s ν
      + pb1i0 e s ν * pb3i8 e s ν + pb1u1i0 e s ν * pb3i3 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r11, pb1i0, pb1r0, pb1u1i0, pb1u1r0, pb3i3, pb3i8, pb3r3, pb3r8];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c59 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r12 e s ν =
      pb1r0 e s ν * pb3r9 e s ν + pb1r1 e s ν * pb3r4 e s ν + pb1i0 e s ν * pb3i9 e s ν
      + pb1i1 e s ν * pb3i4 e s ν + pb1r0 e s ν * pb3r9 e s ν + pb1r1 e s ν * pb3r4 e s ν
      + pb1i0 e s ν * pb3i9 e s ν + pb1i1 e s ν * pb3i4 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r12, pb1i0, pb1i1, pb1r0, pb1r1, pb3i4, pb3i9, pb3r4, pb3r9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c60 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r13 e s ν =
      pb1r0 e s ν * pb3r10 e s ν + pb1i0 e s ν * pb3i10 e s ν + pb1r0 e s ν * pb3r10 e s ν
      + pb1i0 e s ν * pb3i10 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r13, pb1i0, pb1r0, pb3i10, pb3r10]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c61 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r14 e s ν =
      pb1r0 e s ν * pb3r11 e s ν + pb1u1r0 e s ν * pb3r4 e s ν + pb1i0 e s ν * pb3i11 e s ν
      + pb1u1i0 e s ν * pb3i4 e s ν + pb1r0 e s ν * pb3r11 e s ν + pb1u1r0 e s ν * pb3r4 e s ν
      + pb1i0 e s ν * pb3i11 e s ν + pb1u1i0 e s ν * pb3i4 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r14, pb1i0, pb1r0, pb1u1i0, pb1u1r0, pb3i11, pb3i4, pb3r11, pb3r4];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c62 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r15 e s ν =
      pb1r0 e s ν * pb3r12 e s ν + pb1i0 e s ν * pb3i12 e s ν + pb1r0 e s ν * pb3r12 e s ν
      + pb1i0 e s ν * pb3i12 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r15, pb1i0, pb1r0, pb3i12, pb3r12]; ring

end powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

end
