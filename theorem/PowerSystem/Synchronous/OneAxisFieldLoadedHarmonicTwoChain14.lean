import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoChain13

/-! # The loaded one-axis machine: the chain of `harmG G 2` (14)

Continuation of `OneAxisFieldLoadedHarmonicTwoChain13` (the closed-form chain of
`harmG_two_loaded`, files `…Chain01` to `…Chain18`, in order): coefficient identities of the step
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
@[tmio M, powerlib_domain] theorem iT4c33 (e s ν : ℝ) :
    (0 =
      -(pb1r1 e s ν * pb3i15 e s ν) + pb1i1 e s ν * pb3r15 e s ν + pb1r1 e s ν * pb3i15 e s ν
      - pb1i1 e s ν * pb3r15 e s ν) := by
  simp only [pb1i1, pb1r1, pb3i15, pb3r15]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c34 (e s ν : ℝ) :
    (0 =
      -(pb1r0 e s ν * pb3i22 e s ν) - pb1r1 e s ν * pb3i16 e s ν - pb1u1r0 e s ν * pb3i14 e s ν
      + pb1i0 e s ν * pb3r22 e s ν + pb1i1 e s ν * pb3r16 e s ν + pb1u1i0 e s ν * pb3r14 e s ν
      + pb1r0 e s ν * pb3i22 e s ν + pb1r1 e s ν * pb3i16 e s ν + pb1u1r0 e s ν * pb3i14 e s ν
      - pb1i0 e s ν * pb3r22 e s ν - pb1i1 e s ν * pb3r16 e s ν - pb1u1i0 e s ν * pb3r14 e s ν) :=
          by
  simp only [pb1i0, pb1i1, pb1r0, pb1r1, pb1u1i0, pb1u1r0, pb3i14, pb3i16, pb3i22, pb3r14, pb3r16,
      pb3r22]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c35 (e s ν : ℝ) :
    (0 =
      -(pb1r1 e s ν * pb3i17 e s ν) - pb1u1r0 e s ν * pb3i15 e s ν + pb1i1 e s ν * pb3r17 e s ν
      + pb1u1i0 e s ν * pb3r15 e s ν + pb1r1 e s ν * pb3i17 e s ν + pb1u1r0 e s ν * pb3i15 e s ν
      - pb1i1 e s ν * pb3r17 e s ν - pb1u1i0 e s ν * pb3r15 e s ν) := by
  simp only [pb1i1, pb1r1, pb1u1i0, pb1u1r0, pb3i15, pb3i17, pb3r15, pb3r17]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c36 (e s ν : ℝ) :
    (0 =
      -(pb1r0 e s ν * pb3i23 e s ν) - pb1r1 e s ν * pb3i18 e s ν - pb1u1r0 e s ν * pb3i16 e s ν
      + pb1i0 e s ν * pb3r23 e s ν + pb1i1 e s ν * pb3r18 e s ν + pb1u1i0 e s ν * pb3r16 e s ν
      + pb1r0 e s ν * pb3i23 e s ν + pb1r1 e s ν * pb3i18 e s ν + pb1u1r0 e s ν * pb3i16 e s ν
      - pb1i0 e s ν * pb3r23 e s ν - pb1i1 e s ν * pb3r18 e s ν - pb1u1i0 e s ν * pb3r16 e s ν) :=
          by
  simp only [pb1i0, pb1i1, pb1r0, pb1r1, pb1u1i0, pb1u1r0, pb3i16, pb3i18, pb3i23, pb3r16, pb3r18,
      pb3r23]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c37 (e s ν : ℝ) :
    (0 =
      -(pb1r1 e s ν * pb3i19 e s ν) + pb1i1 e s ν * pb3r19 e s ν + pb1r1 e s ν * pb3i19 e s ν
      - pb1i1 e s ν * pb3r19 e s ν) := by
  simp only [pb1i1, pb1r1, pb3i19, pb3r19]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c38 (e s ν : ℝ) :
    (0 =
      -(pb1u1r0 e s ν * pb3i17 e s ν) + pb1u1i0 e s ν * pb3r17 e s ν
      + pb1u1r0 e s ν * pb3i17 e s ν - pb1u1i0 e s ν * pb3r17 e s ν) := by
  simp only [pb1u1i0, pb1u1r0, pb3i17, pb3r17]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c39 (e s ν : ℝ) :
    (0 =
      -(pb1r0 e s ν * pb3i24 e s ν) - pb1u1r0 e s ν * pb3i18 e s ν + pb1i0 e s ν * pb3r24 e s ν
      + pb1u1i0 e s ν * pb3r18 e s ν + pb1r0 e s ν * pb3i24 e s ν + pb1u1r0 e s ν * pb3i18 e s ν
      - pb1i0 e s ν * pb3r24 e s ν - pb1u1i0 e s ν * pb3r18 e s ν) := by
  simp only [pb1i0, pb1r0, pb1u1i0, pb1u1r0, pb3i18, pb3i24, pb3r18, pb3r24]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c40 (e s ν : ℝ) :
    (0 =
      -(pb1r1 e s ν * pb3i20 e s ν) - pb1u1r0 e s ν * pb3i19 e s ν + pb1i1 e s ν * pb3r20 e s ν
      + pb1u1i0 e s ν * pb3r19 e s ν + pb1r1 e s ν * pb3i20 e s ν + pb1u1r0 e s ν * pb3i19 e s ν
      - pb1i1 e s ν * pb3r20 e s ν - pb1u1i0 e s ν * pb3r19 e s ν) := by
  simp only [pb1i1, pb1r1, pb1u1i0, pb1u1r0, pb3i19, pb3i20, pb3r19, pb3r20]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c41 (e s ν : ℝ) :
    (0 =
      -(pb1u1r0 e s ν * pb3i20 e s ν) + pb1u1i0 e s ν * pb3r20 e s ν
      + pb1u1r0 e s ν * pb3i20 e s ν - pb1u1i0 e s ν * pb3r20 e s ν) := by
  simp only [pb1u1i0, pb1u1r0, pb3i20, pb3r20]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c42 (e s ν : ℝ) :
    (0 =
      -(pb1r1 e s ν * pb3i21 e s ν) + pb1i1 e s ν * pb3r21 e s ν + pb1r1 e s ν * pb3i21 e s ν
      - pb1i1 e s ν * pb3r21 e s ν) := by
  simp only [pb1i1, pb1r1, pb3i21, pb3r21]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c43 (e s ν : ℝ) :
    (0 =
      -(pb1r1 e s ν * pb3i22 e s ν) - pb1u1r0 e s ν * pb3i21 e s ν + pb1i1 e s ν * pb3r22 e s ν
      + pb1u1i0 e s ν * pb3r21 e s ν + pb1r1 e s ν * pb3i22 e s ν + pb1u1r0 e s ν * pb3i21 e s ν
      - pb1i1 e s ν * pb3r22 e s ν - pb1u1i0 e s ν * pb3r21 e s ν) := by
  simp only [pb1i1, pb1r1, pb1u1i0, pb1u1r0, pb3i21, pb3i22, pb3r21, pb3r22]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c44 (e s ν : ℝ) :
    (0 =
      -(pb1r1 e s ν * pb3i23 e s ν) - pb1u1r0 e s ν * pb3i22 e s ν + pb1i1 e s ν * pb3r23 e s ν
      + pb1u1i0 e s ν * pb3r22 e s ν + pb1r1 e s ν * pb3i23 e s ν + pb1u1r0 e s ν * pb3i22 e s ν
      - pb1i1 e s ν * pb3r23 e s ν - pb1u1i0 e s ν * pb3r22 e s ν) := by
  simp only [pb1i1, pb1r1, pb1u1i0, pb1u1r0, pb3i22, pb3i23, pb3r22, pb3r23]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c45 (e s ν : ℝ) :
    (0 =
      -(pb1r1 e s ν * pb3i24 e s ν) - pb1u1r0 e s ν * pb3i23 e s ν + pb1i1 e s ν * pb3r24 e s ν
      + pb1u1i0 e s ν * pb3r23 e s ν + pb1r1 e s ν * pb3i24 e s ν + pb1u1r0 e s ν * pb3i23 e s ν
      - pb1i1 e s ν * pb3r24 e s ν - pb1u1i0 e s ν * pb3r23 e s ν) := by
  simp only [pb1i1, pb1r1, pb1u1i0, pb1u1r0, pb3i23, pb3i24, pb3r23, pb3r24]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c46 (e s ν : ℝ) :
    (0 =
      -(pb1u1r0 e s ν * pb3i24 e s ν) + pb1u1i0 e s ν * pb3r24 e s ν
      + pb1u1r0 e s ν * pb3i24 e s ν - pb1u1i0 e s ν * pb3r24 e s ν) := by
  simp only [pb1u1i0, pb1u1r0, pb3i24, pb3r24]; ring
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

end powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

end
