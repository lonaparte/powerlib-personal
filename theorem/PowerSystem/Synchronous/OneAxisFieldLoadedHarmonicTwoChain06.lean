import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoChain05

/-! # The loaded one-axis machine: the chain of `harmG G 2` (6)

Continuation of `OneAxisFieldLoadedHarmonicTwoChain05` (the closed-form chain of
`harmG_two_loaded`, files `…Chain01` to `…Chain14`, in order): coefficient identities of the step
`mb31`.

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
* `HarmTwoChain.imb31c…` — coefficient identities of the step `mb31` (one `ring` identity per outer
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
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c5 (e s ν : ℝ) :
    (pmb31i5 e s ν =
      32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i4 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12i3 e s ν) := by
  simp only [fS1, fS9, pmb31i5, pmb31u11i4, pmb31u12i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c6 (e s ν : ℝ) :
    (pmb31i6 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0i2 e s ν
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u1i2 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3i4 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u4i3 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5i2 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u6i2 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9i2 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u10i2 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i5 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12i4 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31i6, pmb31u0i2, pmb31u10i2, pmb31u11i5, pmb31u12i4,
      pmb31u1i2, pmb31u3i4, pmb31u4i3, pmb31u5i2, pmb31u6i2, pmb31u9i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c7 (e s ν : ℝ) :
    (pmb31i7 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0i3 e s ν
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u1i3 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3i5 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u4i4 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5i3 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9i3 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i6 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12i5 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31i7, pmb31u0i3, pmb31u11i6, pmb31u12i5, pmb31u1i3, pmb31u3i5,
      pmb31u4i4, pmb31u5i3, pmb31u9i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c8 (e s ν : ℝ) :
    (pmb31i8 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0i4 e s ν
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u1i4 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3i6 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u4i5 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5i4 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u6i3 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9i4 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u10i3 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i7 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12i6 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31i8, pmb31u0i4, pmb31u10i3, pmb31u11i7, pmb31u12i6,
      pmb31u1i4, pmb31u3i6, pmb31u4i5, pmb31u5i4, pmb31u6i3, pmb31u9i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c9 (e s ν : ℝ) :
    (pmb31i9 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0i5 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3i7 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5i5 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u6i4 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9i5 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u10i4 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i8 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12i7 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31i9, pmb31u0i5, pmb31u10i4, pmb31u11i8, pmb31u12i7,
      pmb31u3i7, pmb31u5i5, pmb31u6i4, pmb31u9i5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c10 (e s ν : ℝ) :
    (pmb31i10 e s ν =
      32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i9 e s ν) := by
  simp only [fS1, fS9, pmb31i10, pmb31u11i9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c11 (e s ν : ℝ) :
    (pmb31i11 e s ν =
      720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5i6 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u6i5 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9i6 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u10i5 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i10 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12i8 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31i11, pmb31u10i5, pmb31u11i10, pmb31u12i8, pmb31u5i6,
      pmb31u6i5, pmb31u9i6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c12 (e s ν : ℝ) :
    (pmb31i12 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0i6 e s ν
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u1i5 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3i8 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u4i6 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i11 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pv12i4 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31i12, pmb31u0i6, pmb31u11i11, pmb31u1i5, pmb31u3i8,
      pmb31u4i6, pv12i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c13 (e s ν : ℝ) :
    (pmb31i13 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0i7 e s ν
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u1i6 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3i9 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u4i7 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5i7 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u6i6 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9i7 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u10i6 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i12 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12i10 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31i13, pmb31u0i7, pmb31u10i6, pmb31u11i12, pmb31u12i10,
      pmb31u1i6, pmb31u3i9, pmb31u4i7, pmb31u5i7, pmb31u6i6, pmb31u9i7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c14 (e s ν : ℝ) :
    (pmb31i14 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0i8 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3i10 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5i8 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9i8 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i13 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31i14, pmb31u0i8, pmb31u11i13, pmb31u3i10, pmb31u5i8,
      pmb31u9i8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c15 (e s ν : ℝ) :
    (pmb31i15 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0i9 e s ν
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u1i7 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3i11 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u4i8 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5i9 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u6i7 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9i9 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u10i7 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i14 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12i11 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31i15, pmb31u0i9, pmb31u10i7, pmb31u11i14, pmb31u12i11,
      pmb31u1i7, pmb31u3i11, pmb31u4i8, pmb31u5i9, pmb31u6i7, pmb31u9i9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c16 (e s ν : ℝ) :
    (pmb31i16 e s ν =
      720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5i10 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9i10 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i15 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31i16, pmb31u11i15, pmb31u5i10, pmb31u9i10]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c17 (e s ν : ℝ) :
    (pmb31i17 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0i10 e s ν
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u1i8 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3i12 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u4i9 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5i11 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pxCm12i2 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9i11 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u10i8 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i16 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12i12 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31i17, pmb31u0i10, pmb31u10i8, pmb31u11i16, pmb31u12i12,
      pmb31u1i8, pmb31u3i12, pmb31u4i9, pmb31u5i11, pmb31u9i11, pxCm12i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c18 (e s ν : ℝ) :
    (pmb31i18 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0i11 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3i13 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i17 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31i18, pmb31u0i11, pmb31u11i17, pmb31u3i13]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c19 (e s ν : ℝ) :
    (pmb31i19 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0i12 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3i14 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5i12 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9i12 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i18 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31i19, pmb31u0i12, pmb31u11i18, pmb31u3i14, pmb31u5i12,
      pmb31u9i12]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c20 (e s ν : ℝ) :
    (pmb31i20 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0i13 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3i15 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5i13 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9i13 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i19 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31i20, pmb31u0i13, pmb31u11i19, pmb31u3i15, pmb31u5i13,
      pmb31u9i13]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c21 (e s ν : ℝ) :
    (pmb31i21 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0i14 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3i16 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pxCm10i2 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9i14 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i20 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31i21, pmb31u0i14, pmb31u11i20, pmb31u3i16, pmb31u9i14,
      pxCm10i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c22 (e s ν : ℝ) :
    (pmb31r0 e s ν =
      -(4320 * ν ^ (6:ℕ) * s * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pxDm11r0 e s ν)
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r0 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u4r0 e s ν
      + 17280 * ν ^ (6:ℕ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * pmb31u7r0 e s ν
      + 17280 * ν ^ (6:ℕ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * pmb31u8r0 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r0 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12r0 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r0, pmb31u11r0, pmb31u12r0, pmb31u3r0, pmb31u4r0, pmb31u7r0,
      pmb31u8r0, pxDm11r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c23 (e s ν : ℝ) :
    (pmb31r1 e s ν =
      -(4320 * ν ^ (6:ℕ) * s * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pxDm11r1 e s ν)
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r1 e s ν
      + 17280 * ν ^ (6:ℕ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * pmb31u7r1 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r1 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r1, pmb31u11r1, pmb31u3r1, pmb31u7r1, pxDm11r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c24 (e s ν : ℝ) :
    (pmb31r2 e s ν =
      -(4320 * ν ^ (6:ℕ) * s * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pxDm11r2 e s ν)) := by
  simp only [fS16, fS4, fS9, pmb31r2, pxDm11r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c25 (e s ν : ℝ) :
    (pmb31r3 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r0 e s ν
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u1r0 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r2 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u4r1 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5r0 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u6r0 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r0 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u10r0 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r2 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12r1 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r3, pmb31u0r0, pmb31u10r0, pmb31u11r2, pmb31u12r1,
      pmb31u1r0, pmb31u3r2, pmb31u4r1, pmb31u5r0, pmb31u6r0, pmb31u9r0]; ring

end powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

end
