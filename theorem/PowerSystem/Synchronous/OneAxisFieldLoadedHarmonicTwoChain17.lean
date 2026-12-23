import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoChain16

/-! # The loaded one-axis machine: the chain of `harmG G 2` (17)

Continuation of `OneAxisFieldLoadedHarmonicTwoChain16` (the closed-form chain of
`harmG_two_loaded`, files `…Chain01` to `…Chain18`, in order): the steps from `T4` on.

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
* `HarmTwoChain.gT4` — the closed forms of these steps of the composition (one theorem `g…` per
  step, 5 steps in this file, from `T4` to `H_3`).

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
@[tmio M, powerlib_domain] private theorem iT4c79 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r32 e s ν =
      pb1r0 e s ν * pb3r21 e s ν + pb1r1 e s ν * pb3r14 e s ν + pb1i0 e s ν * pb3i21 e s ν
      + pb1i1 e s ν * pb3i14 e s ν + pb1r0 e s ν * pb3r21 e s ν + pb1r1 e s ν * pb3r14 e s ν
      + pb1i0 e s ν * pb3i21 e s ν + pb1i1 e s ν * pb3i14 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r32, pb1i0, pb1i1, pb1r0, pb1r1, pb3i14, pb3i21, pb3r14, pb3r21];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] private theorem iT4c80 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r33 e s ν =
      pb1r1 e s ν * pb3r15 e s ν + pb1i1 e s ν * pb3i15 e s ν + pb1r1 e s ν * pb3r15 e s ν
      + pb1i1 e s ν * pb3i15 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r33, pb1i1, pb1r1, pb3i15, pb3r15]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] private theorem iT4c81 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r34 e s ν =
      pb1r0 e s ν * pb3r22 e s ν + pb1r1 e s ν * pb3r16 e s ν + pb1u1r0 e s ν * pb3r14 e s ν
      + pb1i0 e s ν * pb3i22 e s ν + pb1i1 e s ν * pb3i16 e s ν + pb1u1i0 e s ν * pb3i14 e s ν
      + pb1r0 e s ν * pb3r22 e s ν + pb1r1 e s ν * pb3r16 e s ν + pb1u1r0 e s ν * pb3r14 e s ν
      + pb1i0 e s ν * pb3i22 e s ν + pb1i1 e s ν * pb3i16 e s ν + pb1u1i0 e s ν * pb3i14 e s ν) :=
          by
  simp only [fEN, fS1, fS4, pT4r34, pb1i0, pb1i1, pb1r0, pb1r1, pb1u1i0, pb1u1r0, pb3i14, pb3i16,
      pb3i22, pb3r14, pb3r16, pb3r22]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] private theorem iT4c82 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r35 e s ν =
      pb1r1 e s ν * pb3r17 e s ν + pb1u1r0 e s ν * pb3r15 e s ν + pb1i1 e s ν * pb3i17 e s ν
      + pb1u1i0 e s ν * pb3i15 e s ν + pb1r1 e s ν * pb3r17 e s ν + pb1u1r0 e s ν * pb3r15 e s ν
      + pb1i1 e s ν * pb3i17 e s ν + pb1u1i0 e s ν * pb3i15 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r35, pb1i1, pb1r1, pb1u1i0, pb1u1r0, pb3i15, pb3i17, pb3r15,
      pb3r17]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] private theorem iT4c83 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r36 e s ν =
      pb1r0 e s ν * pb3r23 e s ν + pb1r1 e s ν * pb3r18 e s ν + pb1u1r0 e s ν * pb3r16 e s ν
      + pb1i0 e s ν * pb3i23 e s ν + pb1i1 e s ν * pb3i18 e s ν + pb1u1i0 e s ν * pb3i16 e s ν
      + pb1r0 e s ν * pb3r23 e s ν + pb1r1 e s ν * pb3r18 e s ν + pb1u1r0 e s ν * pb3r16 e s ν
      + pb1i0 e s ν * pb3i23 e s ν + pb1i1 e s ν * pb3i18 e s ν + pb1u1i0 e s ν * pb3i16 e s ν) :=
          by
  simp only [fEN, fS1, fS4, pT4r36, pb1i0, pb1i1, pb1r0, pb1r1, pb1u1i0, pb1u1r0, pb3i16, pb3i18,
      pb3i23, pb3r16, pb3r18, pb3r23]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] private theorem iT4c84 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r37 e s ν =
      pb1r1 e s ν * pb3r19 e s ν + pb1i1 e s ν * pb3i19 e s ν + pb1r1 e s ν * pb3r19 e s ν
      + pb1i1 e s ν * pb3i19 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r37, pb1i1, pb1r1, pb3i19, pb3r19]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] private theorem iT4c85 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r38 e s ν =
      pb1u1r0 e s ν * pb3r17 e s ν + pb1u1i0 e s ν * pb3i17 e s ν + pb1u1r0 e s ν * pb3r17 e s ν
      + pb1u1i0 e s ν * pb3i17 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r38, pb1u1i0, pb1u1r0, pb3i17, pb3r17]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] private theorem iT4c86 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r39 e s ν =
      pb1r0 e s ν * pb3r24 e s ν + pb1u1r0 e s ν * pb3r18 e s ν + pb1i0 e s ν * pb3i24 e s ν
      + pb1u1i0 e s ν * pb3i18 e s ν + pb1r0 e s ν * pb3r24 e s ν + pb1u1r0 e s ν * pb3r18 e s ν
      + pb1i0 e s ν * pb3i24 e s ν + pb1u1i0 e s ν * pb3i18 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r39, pb1i0, pb1r0, pb1u1i0, pb1u1r0, pb3i18, pb3i24, pb3r18,
      pb3r24]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] private theorem iT4c87 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r40 e s ν =
      pb1r1 e s ν * pb3r20 e s ν + pb1u1r0 e s ν * pb3r19 e s ν + pb1i1 e s ν * pb3i20 e s ν
      + pb1u1i0 e s ν * pb3i19 e s ν + pb1r1 e s ν * pb3r20 e s ν + pb1u1r0 e s ν * pb3r19 e s ν
      + pb1i1 e s ν * pb3i20 e s ν + pb1u1i0 e s ν * pb3i19 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r40, pb1i1, pb1r1, pb1u1i0, pb1u1r0, pb3i19, pb3i20, pb3r19,
      pb3r20]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] private theorem iT4c88 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r41 e s ν =
      pb1u1r0 e s ν * pb3r20 e s ν + pb1u1i0 e s ν * pb3i20 e s ν + pb1u1r0 e s ν * pb3r20 e s ν
      + pb1u1i0 e s ν * pb3i20 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r41, pb1u1i0, pb1u1r0, pb3i20, pb3r20]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] private theorem iT4c89 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r42 e s ν =
      pb1r1 e s ν * pb3r21 e s ν + pb1i1 e s ν * pb3i21 e s ν + pb1r1 e s ν * pb3r21 e s ν
      + pb1i1 e s ν * pb3i21 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r42, pb1i1, pb1r1, pb3i21, pb3r21]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] private theorem iT4c90 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r43 e s ν =
      pb1r1 e s ν * pb3r22 e s ν + pb1u1r0 e s ν * pb3r21 e s ν + pb1i1 e s ν * pb3i22 e s ν
      + pb1u1i0 e s ν * pb3i21 e s ν + pb1r1 e s ν * pb3r22 e s ν + pb1u1r0 e s ν * pb3r21 e s ν
      + pb1i1 e s ν * pb3i22 e s ν + pb1u1i0 e s ν * pb3i21 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r43, pb1i1, pb1r1, pb1u1i0, pb1u1r0, pb3i21, pb3i22, pb3r21,
      pb3r22]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] private theorem iT4c91 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r44 e s ν =
      pb1r1 e s ν * pb3r23 e s ν + pb1u1r0 e s ν * pb3r22 e s ν + pb1i1 e s ν * pb3i23 e s ν
      + pb1u1i0 e s ν * pb3i22 e s ν + pb1r1 e s ν * pb3r23 e s ν + pb1u1r0 e s ν * pb3r22 e s ν
      + pb1i1 e s ν * pb3i23 e s ν + pb1u1i0 e s ν * pb3i22 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r44, pb1i1, pb1r1, pb1u1i0, pb1u1r0, pb3i22, pb3i23, pb3r22,
      pb3r23]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] private theorem iT4c92 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r45 e s ν =
      pb1r1 e s ν * pb3r24 e s ν + pb1u1r0 e s ν * pb3r23 e s ν + pb1i1 e s ν * pb3i24 e s ν
      + pb1u1i0 e s ν * pb3i23 e s ν + pb1r1 e s ν * pb3r24 e s ν + pb1u1r0 e s ν * pb3r23 e s ν
      + pb1i1 e s ν * pb3i24 e s ν + pb1u1i0 e s ν * pb3i23 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r45, pb1i1, pb1r1, pb1u1i0, pb1u1r0, pb3i23, pb3i24, pb3r23,
      pb3r24]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] private theorem iT4c93 (e s ν : ℝ) :
    (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) * pT4r46 e s ν =
      pb1u1r0 e s ν * pb3r24 e s ν + pb1u1i0 e s ν * pb3i24 e s ν + pb1u1r0 e s ν * pb3r24 e s ν
      + pb1u1i0 e s ν * pb3i24 e s ν) := by
  simp only [fEN, fS1, fS4, pT4r46, pb1u1i0, pb1u1r0, pb3i24, pb3r24]; ring
/-- The real part of the step `T4`. -/
@[tmio M, powerlib_domain] private theorem aT4r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qT4R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ)) =
      qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qb3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qb3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qb3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qb3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiT4c47_0 := iT4c47 e s ν
  have hiT4c48_0 := iT4c48 e s ν
  have hiT4c49_0 := iT4c49 e s ν
  have hiT4c50_0 := iT4c50 e s ν
  have hiT4c51_0 := iT4c51 e s ν
  have hiT4c52_0 := iT4c52 e s ν
  have hiT4c53_0 := iT4c53 e s ν
  have hiT4c54_0 := iT4c54 e s ν
  have hiT4c55_0 := iT4c55 e s ν
  have hiT4c56_0 := iT4c56 e s ν
  have hiT4c57_0 := iT4c57 e s ν
  have hiT4c58_0 := iT4c58 e s ν
  have hiT4c59_0 := iT4c59 e s ν
  have hiT4c60_0 := iT4c60 e s ν
  have hiT4c61_0 := iT4c61 e s ν
  have hiT4c62_0 := iT4c62 e s ν
  have hiT4c63_0 := iT4c63 e s ν
  have hiT4c64_0 := iT4c64 e s ν
  have hiT4c65_0 := iT4c65 e s ν
  have hiT4c66_0 := iT4c66 e s ν
  have hiT4c67_0 := iT4c67 e s ν
  have hiT4c68_0 := iT4c68 e s ν
  have hiT4c69_0 := iT4c69 e s ν
  have hiT4c70_0 := iT4c70 e s ν
  have hiT4c71_0 := iT4c71 e s ν
  have hiT4c72_0 := iT4c72 e s ν
  have hiT4c73_0 := iT4c73 e s ν
  have hiT4c74_0 := iT4c74 e s ν
  have hiT4c75_0 := iT4c75 e s ν
  have hiT4c76_0 := iT4c76 e s ν
  have hiT4c77_0 := iT4c77 e s ν
  have hiT4c78_0 := iT4c78 e s ν
  have hiT4c79_0 := iT4c79 e s ν
  have hiT4c80_0 := iT4c80 e s ν
  have hiT4c81_0 := iT4c81 e s ν
  have hiT4c82_0 := iT4c82 e s ν
  have hiT4c83_0 := iT4c83 e s ν
  have hiT4c84_0 := iT4c84 e s ν
  have hiT4c85_0 := iT4c85 e s ν
  have hiT4c86_0 := iT4c86 e s ν
  have hiT4c87_0 := iT4c87 e s ν
  have hiT4c88_0 := iT4c88 e s ν
  have hiT4c89_0 := iT4c89 e s ν
  have hiT4c90_0 := iT4c90 e s ν
  have hiT4c91_0 := iT4c91 e s ν
  have hiT4c92_0 := iT4c92 e s ν
  have hiT4c93_0 := iT4c93 e s ν
  simp only [qT4R, qb1I, qb1R, qb3I, qb3R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT4c47_0
    + w ^ (3:ℕ) * c * α * β * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT4c48_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT4c49_0
    + w ^ (4:ℕ) * β ^ (4:ℕ) * V ^ (4:ℕ) * hiT4c50_0
    + w ^ (4:ℕ) * c * β ^ (2:ℕ) * β₂ * V ^ (4:ℕ) * hiT4c51_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (4:ℕ) * hiT4c52_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT4c53_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT4c54_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT4c55_0
    + w ^ (5:ℕ) * c * α * β ^ (3:ℕ) * V ^ (4:ℕ) * hiT4c56_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * α₂ * V ^ (4:ℕ) * hiT4c57_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (3:ℕ) * γ * V ^ (4:ℕ) * hiT4c58_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * β₂ * V ^ (4:ℕ) * hiT4c59_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * α₃ * V ^ (4:ℕ) * hiT4c60_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ * β₂ * V ^ (4:ℕ) * hiT4c61_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β ^ (2:ℕ) * γ₂ * V ^ (4:ℕ) * hiT4c62_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * V ^ (4:ℕ) * hiT4c63_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ * V ^ (4:ℕ) * hiT4c64_0
    + w ^ (6:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (4:ℕ) * hiT4c65_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α * β * α₂ * V ^ (4:ℕ) * hiT4c66_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α * β ^ (2:ℕ) * γ * V ^ (4:ℕ) * hiT4c67_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * β₂ * V ^ (4:ℕ) * hiT4c68_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * β * γ * α₂ * V ^ (4:ℕ) * hiT4c69_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * β ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiT4c70_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * α₃ * V ^ (4:ℕ) * hiT4c71_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ * β₂ * V ^ (4:ℕ) * hiT4c72_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * β * γ₂ * V ^ (4:ℕ) * hiT4c73_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ * α₃ * V ^ (4:ℕ) * hiT4c74_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (2:ℕ) * β₂ * V ^ (4:ℕ) * hiT4c75_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * β * γ * γ₂ * V ^ (4:ℕ) * hiT4c76_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ * V ^ (4:ℕ) * hiT4c77_0
    + w ^ (6:ℕ) * c ^ (6:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiT4c78_0
    + w ^ (7:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * β * V ^ (4:ℕ) * hiT4c79_0
    + w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * α₂ * V ^ (4:ℕ) * hiT4c80_0
    + w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * β * γ * V ^ (4:ℕ) * hiT4c81_0
    + w ^ (7:ℕ) * c ^ (5:ℕ) * α * γ * α₂ * V ^ (4:ℕ) * hiT4c82_0
    + w ^ (7:ℕ) * c ^ (5:ℕ) * α * β * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiT4c83_0
    + w ^ (7:ℕ) * c ^ (5:ℕ) * α ^ (2:ℕ) * γ₂ * V ^ (4:ℕ) * hiT4c84_0
    + w ^ (7:ℕ) * c ^ (6:ℕ) * γ ^ (2:ℕ) * α₂ * V ^ (4:ℕ) * hiT4c85_0
    + w ^ (7:ℕ) * c ^ (6:ℕ) * β * γ ^ (3:ℕ) * V ^ (4:ℕ) * hiT4c86_0
    + w ^ (7:ℕ) * c ^ (6:ℕ) * α * γ * γ₂ * V ^ (4:ℕ) * hiT4c87_0
    + w ^ (7:ℕ) * c ^ (7:ℕ) * γ ^ (2:ℕ) * γ₂ * V ^ (4:ℕ) * hiT4c88_0
    + w ^ (8:ℕ) * c ^ (4:ℕ) * α ^ (4:ℕ) * V ^ (4:ℕ) * hiT4c89_0
    + w ^ (8:ℕ) * c ^ (5:ℕ) * α ^ (3:ℕ) * γ * V ^ (4:ℕ) * hiT4c90_0
    + w ^ (8:ℕ) * c ^ (6:ℕ) * α ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiT4c91_0
    + w ^ (8:ℕ) * c ^ (7:ℕ) * α * γ ^ (3:ℕ) * V ^ (4:ℕ) * hiT4c92_0
    + w ^ (8:ℕ) * c ^ (8:ℕ) * γ ^ (4:ℕ) * V ^ (4:ℕ) * hiT4c93_0
/-- The imaginary part of the step `T4`. -/
@[tmio M, powerlib_domain] private theorem aT4i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qT4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ)) =
      -(qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qb3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
      + qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qb3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qb3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qb3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiT4c0_0 := iT4c0 e s ν
  have hiT4c1_0 := iT4c1 e s ν
  have hiT4c2_0 := iT4c2 e s ν
  have hiT4c3_0 := iT4c3 e s ν
  have hiT4c4_0 := iT4c4 e s ν
  have hiT4c5_0 := iT4c5 e s ν
  have hiT4c6_0 := iT4c6 e s ν
  have hiT4c7_0 := iT4c7 e s ν
  have hiT4c8_0 := iT4c8 e s ν
  have hiT4c9_0 := iT4c9 e s ν
  have hiT4c10_0 := iT4c10 e s ν
  have hiT4c11_0 := iT4c11 e s ν
  have hiT4c12_0 := iT4c12 e s ν
  have hiT4c13_0 := iT4c13 e s ν
  have hiT4c14_0 := iT4c14 e s ν
  have hiT4c15_0 := iT4c15 e s ν
  have hiT4c16_0 := iT4c16 e s ν
  have hiT4c17_0 := iT4c17 e s ν
  have hiT4c18_0 := iT4c18 e s ν
  have hiT4c19_0 := iT4c19 e s ν
  have hiT4c20_0 := iT4c20 e s ν
  have hiT4c21_0 := iT4c21 e s ν
  have hiT4c22_0 := iT4c22 e s ν
  have hiT4c23_0 := iT4c23 e s ν
  have hiT4c24_0 := iT4c24 e s ν
  have hiT4c25_0 := iT4c25 e s ν
  have hiT4c26_0 := iT4c26 e s ν
  have hiT4c27_0 := iT4c27 e s ν
  have hiT4c28_0 := iT4c28 e s ν
  have hiT4c29_0 := iT4c29 e s ν
  have hiT4c30_0 := iT4c30 e s ν
  have hiT4c31_0 := iT4c31 e s ν
  have hiT4c32_0 := iT4c32 e s ν
  have hiT4c33_0 := iT4c33 e s ν
  have hiT4c34_0 := iT4c34 e s ν
  have hiT4c35_0 := iT4c35 e s ν
  have hiT4c36_0 := iT4c36 e s ν
  have hiT4c37_0 := iT4c37 e s ν
  have hiT4c38_0 := iT4c38 e s ν
  have hiT4c39_0 := iT4c39 e s ν
  have hiT4c40_0 := iT4c40 e s ν
  have hiT4c41_0 := iT4c41 e s ν
  have hiT4c42_0 := iT4c42 e s ν
  have hiT4c43_0 := iT4c43 e s ν
  have hiT4c44_0 := iT4c44 e s ν
  have hiT4c45_0 := iT4c45 e s ν
  have hiT4c46_0 := iT4c46 e s ν
  simp only [qT4I, qb1I, qb1R, qb3I, qb3R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT4c0_0
    + w ^ (3:ℕ) * c * α * β * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT4c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT4c2_0
    + w ^ (4:ℕ) * β ^ (4:ℕ) * V ^ (4:ℕ) * hiT4c3_0
    + w ^ (4:ℕ) * c * β ^ (2:ℕ) * β₂ * V ^ (4:ℕ) * hiT4c4_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (4:ℕ) * hiT4c5_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT4c6_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT4c7_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT4c8_0
    + w ^ (5:ℕ) * c * α * β ^ (3:ℕ) * V ^ (4:ℕ) * hiT4c9_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * α₂ * V ^ (4:ℕ) * hiT4c10_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (3:ℕ) * γ * V ^ (4:ℕ) * hiT4c11_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * β₂ * V ^ (4:ℕ) * hiT4c12_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * α₃ * V ^ (4:ℕ) * hiT4c13_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ * β₂ * V ^ (4:ℕ) * hiT4c14_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β ^ (2:ℕ) * γ₂ * V ^ (4:ℕ) * hiT4c15_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * V ^ (4:ℕ) * hiT4c16_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ * V ^ (4:ℕ) * hiT4c17_0
    + w ^ (6:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (4:ℕ) * hiT4c18_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α * β * α₂ * V ^ (4:ℕ) * hiT4c19_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α * β ^ (2:ℕ) * γ * V ^ (4:ℕ) * hiT4c20_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * β₂ * V ^ (4:ℕ) * hiT4c21_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * β * γ * α₂ * V ^ (4:ℕ) * hiT4c22_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * β ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiT4c23_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * α₃ * V ^ (4:ℕ) * hiT4c24_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ * β₂ * V ^ (4:ℕ) * hiT4c25_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * β * γ₂ * V ^ (4:ℕ) * hiT4c26_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ * α₃ * V ^ (4:ℕ) * hiT4c27_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (2:ℕ) * β₂ * V ^ (4:ℕ) * hiT4c28_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * β * γ * γ₂ * V ^ (4:ℕ) * hiT4c29_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ * V ^ (4:ℕ) * hiT4c30_0
    + w ^ (6:ℕ) * c ^ (6:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiT4c31_0
    + w ^ (7:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * β * V ^ (4:ℕ) * hiT4c32_0
    + w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * α₂ * V ^ (4:ℕ) * hiT4c33_0
    + w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * β * γ * V ^ (4:ℕ) * hiT4c34_0
    + w ^ (7:ℕ) * c ^ (5:ℕ) * α * γ * α₂ * V ^ (4:ℕ) * hiT4c35_0
    + w ^ (7:ℕ) * c ^ (5:ℕ) * α * β * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiT4c36_0
    + w ^ (7:ℕ) * c ^ (5:ℕ) * α ^ (2:ℕ) * γ₂ * V ^ (4:ℕ) * hiT4c37_0
    + w ^ (7:ℕ) * c ^ (6:ℕ) * γ ^ (2:ℕ) * α₂ * V ^ (4:ℕ) * hiT4c38_0
    + w ^ (7:ℕ) * c ^ (6:ℕ) * β * γ ^ (3:ℕ) * V ^ (4:ℕ) * hiT4c39_0
    + w ^ (7:ℕ) * c ^ (6:ℕ) * α * γ * γ₂ * V ^ (4:ℕ) * hiT4c40_0
    + w ^ (7:ℕ) * c ^ (7:ℕ) * γ ^ (2:ℕ) * γ₂ * V ^ (4:ℕ) * hiT4c41_0
    + w ^ (8:ℕ) * c ^ (4:ℕ) * α ^ (4:ℕ) * V ^ (4:ℕ) * hiT4c42_0
    + w ^ (8:ℕ) * c ^ (5:ℕ) * α ^ (3:ℕ) * γ * V ^ (4:ℕ) * hiT4c43_0
    + w ^ (8:ℕ) * c ^ (6:ℕ) * α ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiT4c44_0
    + w ^ (8:ℕ) * c ^ (7:ℕ) * α * γ ^ (3:ℕ) * V ^ (4:ℕ) * hiT4c45_0
    + w ^ (8:ℕ) * c ^ (8:ℕ) * γ ^ (4:ℕ) * V ^ (4:ℕ) * hiT4c46_0
/-- The closed form of the step `T4` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gT4 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X x_b1
    x_b3 : ℂ) (hX : X = (1:ℂ) * x_b1 * star x_b3 + (1:ℂ) * star x_b1 * x_b3) (h_b1 : x_b1 * ((qb1D
    w c e s ν : ℝ) : ℂ) = ((qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qb1I w c e s ν α β γ
    α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_b3 : x_b3 * ((qb3D w c e s ν : ℝ) : ℂ) = ((qb3R w c e s ν α β
    γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qb3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qT4D w c e s ν : ℝ) : ℂ) = ((qT4R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qT4I w c
        e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : ((2:ℂ) * ((fS1 s ν : ℝ) : ℂ) * ((fS4 s ν : ℝ) : ℂ) * ((fEN e ν : ℝ) : ℂ) ^ (2:ℕ)) ≠
      0 := by
    have h : (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ) : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero
        (mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0)) (fS1_ne s hν)) (fS4_ne s hν)) (pow_ne_zero _
        (fEN_ne e hν))
    exact_mod_cast h
  have hs_b1 := rep_star h_b1
  have hs_b3 := rep_star h_b3
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aT4r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aT4i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qT4D w c e s ν * (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ)) : ℝ) : ℂ) = (((1:ℝ)
      * 1 * qb1D w c e s ν * qb3D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qT4D, qb1D, qb3D]; ring)
  push_cast at hD0
  have hD1 : ((qT4D w c e s ν * (2 * (fS1 s ν) * (fS4 s ν) * (fEN e ν) ^ (2:ℕ)) : ℝ) : ℂ) = (((1:ℝ)
      * 1 * qb1D w c e s ν * qb3D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qT4D, qb1D, qb3D]; ring)
  push_cast at hD1
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_b1 * star x_b3) * hD0 + ((1:ℂ) * star x_b3 * ((qb3D w c e s ν :
      ℝ) : ℂ)) * h_b1 + ((1:ℂ) * (((qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qb1I w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * hs_b3 + ((1:ℂ) * star x_b1 * x_b3) * hD1 + ((1:ℂ) *
      x_b3 * ((qb3D w c e s ν : ℝ) : ℂ)) * hs_b1 + ((1:ℂ) * (((qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k
      V : ℝ) : ℂ) - ((qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_b3 - hr - I * hi +
      ((-1:ℂ) * ((qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qb3I w c e s ν α β γ α₂ β₂ γ₂
      α₃ k V : ℝ) : ℂ) * 1 + (-1:ℂ) * ((qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qb3I w c
      e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) * Complex.I_sq
/-- Real part of the numerator of `H_0`. -/
def qH_0R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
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
/-- Imaginary part of the numerator of `H_0`. -/
def qH_0I (_w _c _e _s _ν _α _β _γ _α₂ _β₂ _γ₂ _α₃ _k _V : ℝ) : ℝ :=
  0
/-- Denominator of `H_0`. -/
def qH_0D (_w _c _e s ν : ℝ) : ℝ := 331776 * ν ^ (14:ℕ) * s ^ (2:ℕ) * (fS1 s ν) ^ (5:ℕ) * (fS4 s ν)
    ^ (2:ℕ) * (fS9 s ν)
/-- The real part of the step `H_0`. -/
@[tmio M, powerlib_domain] private theorem aHu0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qH_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qT1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  simp only [qH_0R, qT1R]
  ring
/-- The imaginary part of the step `H_0`. -/
@[tmio M, powerlib_domain] private theorem aHu0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qH_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qT1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  simp only [qH_0I, qT1I]
  ring
/-- The closed form of the step `H_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gHu0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_T1 : ℂ) (hX : X
    = (1:ℂ) * x_T1) (h_T1 : x_T1 * ((qT1D w c e s ν : ℝ) : ℂ) = ((qT1R w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qT1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qH_0D w c e s ν : ℝ) : ℂ) = ((qH_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qH_0I w
        c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aHu0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aHu0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qH_0D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qT1D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qH_0D, qT1D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_T1) * hD0 + ((1:ℂ)) * h_T1 - hr - I * hi
/-- Real part of the numerator of `H_1`. -/
def qH_1R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  -(pT2r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ))
  - pT2r1 e s ν * w ^ (3:ℕ) * c * α * β * k ^ (2:ℕ) * V ^ (2:ℕ)
  - pT2r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k ^ (2:ℕ) * V ^ (2:ℕ)
  - pT2r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  - pT2r4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k ^ (2:ℕ) * V ^ (2:ℕ)
  - pT2r5 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `H_1`. -/
def qH_1I (_w _c _e _s _ν _α _β _γ _α₂ _β₂ _γ₂ _α₃ _k _V : ℝ) : ℝ :=
  0
/-- Denominator of `H_1`. -/
def qH_1D (_w _c _e s ν : ℝ) : ℝ := 5184 * ν ^ (8:ℕ) * (fS1 s ν) ^ (5:ℕ) * (fS4 s ν) ^ (2:ℕ)
/-- The real part of the step `H_1`. -/
@[tmio M, powerlib_domain] private theorem aHu1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qH_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      -(qT2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V) := by
  simp only [qH_1R, qT2R]
  ring
/-- The imaginary part of the step `H_1`. -/
@[tmio M, powerlib_domain] private theorem aHu1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qH_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      -(qT2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V) := by
  simp only [qH_1I, qT2I]
  ring
/-- The closed form of the step `H_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gHu1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_T2 : ℂ) (hX : X
    = (-1:ℂ) * x_T2) (h_T2 : x_T2 * ((qT2D w c e s ν : ℝ) : ℂ) = ((qT2R w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qT2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qH_1D w c e s ν : ℝ) : ℂ) = ((qH_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qH_1I w
        c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aHu1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aHu1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qH_1D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qT2D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qH_1D, qT2D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((-1:ℂ) * x_T2) * hD0 + ((-1:ℂ)) * h_T2 - hr - I * hi
/-- Real part of the numerator of `H_2`. -/
def qH_2R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pT3r0 e s ν * k ^ (4:ℕ) + pT3r1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT3r2 e s ν * w ^ (2:ℕ) * c * β₂ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT3r3 e s ν * w ^ (3:ℕ) * c * α * β * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT3r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT3r5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT3r6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT3r7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT3r8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT3r9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `H_2`. -/
def qH_2I (_w _c _e _s _ν _α _β _γ _α₂ _β₂ _γ₂ _α₃ _k _V : ℝ) : ℝ :=
  0
/-- Denominator of `H_2`. -/
def qH_2D (_w _c _e s ν : ℝ) : ℝ := 6912 * ν ^ (6:ℕ) * s * (fS1 s ν) ^ (5:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ)
/-- The real part of the step `H_2`. -/
@[tmio M, powerlib_domain] private theorem aHu2r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qH_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qT3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  simp only [qH_2R, qT3R]
  ring
/-- The imaginary part of the step `H_2`. -/
@[tmio M, powerlib_domain] private theorem aHu2i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qH_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qT3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  simp only [qH_2I, qT3I]
  ring
/-- The closed form of the step `H_2` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gHu2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_T3 : ℂ) (hX : X
    = (1:ℂ) * x_T3) (h_T3 : x_T3 * ((qT3D w c e s ν : ℝ) : ℂ) = ((qT3R w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qT3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qH_2D w c e s ν : ℝ) : ℂ) = ((qH_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qH_2I w
        c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aHu2r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aHu2i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qH_2D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qT3D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qH_2D, qT3D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_T3) * hD0 + ((1:ℂ)) * h_T3 - hr - I * hi
/-- Real part of the numerator of `H_3`. -/
def qH_3R (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℝ :=
  -(pT4r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ))
  - pT4r1 e s ν * w ^ (3:ℕ) * c * α * β * k ^ (2:ℕ) * V ^ (2:ℕ)
  - pT4r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k ^ (2:ℕ) * V ^ (2:ℕ)
  - pT4r3 e s ν * w ^ (4:ℕ) * β ^ (4:ℕ) * V ^ (4:ℕ)
  - pT4r4 e s ν * w ^ (4:ℕ) * c * β ^ (2:ℕ) * β₂ * V ^ (4:ℕ)
  - pT4r5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (4:ℕ)
  - pT4r6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  - pT4r7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k ^ (2:ℕ) * V ^ (2:ℕ)
  - pT4r8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  - pT4r9 e s ν * w ^ (5:ℕ) * c * α * β ^ (3:ℕ) * V ^ (4:ℕ)
  - pT4r10 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * α₂ * V ^ (4:ℕ)
  - pT4r11 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (3:ℕ) * γ * V ^ (4:ℕ)
  - pT4r12 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * β₂ * V ^ (4:ℕ)
  - pT4r13 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * α₃ * V ^ (4:ℕ)
  - pT4r14 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ * β₂ * V ^ (4:ℕ)
  - pT4r15 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β ^ (2:ℕ) * γ₂ * V ^ (4:ℕ)
  - pT4r16 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * V ^ (4:ℕ)
  - pT4r17 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ * V ^ (4:ℕ)
  - pT4r18 e s ν * w ^ (6:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (4:ℕ)
  - pT4r19 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α * β * α₂ * V ^ (4:ℕ)
  - pT4r20 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α * β ^ (2:ℕ) * γ * V ^ (4:ℕ)
  - pT4r21 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * β₂ * V ^ (4:ℕ)
  - pT4r22 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * β * γ * α₂ * V ^ (4:ℕ)
  - pT4r23 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * β ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ)
  - pT4r24 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * α₃ * V ^ (4:ℕ)
  - pT4r25 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ * β₂ * V ^ (4:ℕ)
  - pT4r26 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * β * γ₂ * V ^ (4:ℕ)
  - pT4r27 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ * α₃ * V ^ (4:ℕ)
  - pT4r28 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (2:ℕ) * β₂ * V ^ (4:ℕ)
  - pT4r29 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * β * γ * γ₂ * V ^ (4:ℕ)
  + pT4r27 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ * V ^ (4:ℕ)
  - pT4r31 e s ν * w ^ (6:ℕ) * c ^ (6:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ)
  - pT4r32 e s ν * w ^ (7:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * β * V ^ (4:ℕ)
  - pT4r33 e s ν * w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * α₂ * V ^ (4:ℕ)
  - pT4r34 e s ν * w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * β * γ * V ^ (4:ℕ)
  - pT4r35 e s ν * w ^ (7:ℕ) * c ^ (5:ℕ) * α * γ * α₂ * V ^ (4:ℕ)
  - pT4r36 e s ν * w ^ (7:ℕ) * c ^ (5:ℕ) * α * β * γ ^ (2:ℕ) * V ^ (4:ℕ)
  - pT4r37 e s ν * w ^ (7:ℕ) * c ^ (5:ℕ) * α ^ (2:ℕ) * γ₂ * V ^ (4:ℕ)
  - pT4r38 e s ν * w ^ (7:ℕ) * c ^ (6:ℕ) * γ ^ (2:ℕ) * α₂ * V ^ (4:ℕ)
  - pT4r39 e s ν * w ^ (7:ℕ) * c ^ (6:ℕ) * β * γ ^ (3:ℕ) * V ^ (4:ℕ)
  - pT4r40 e s ν * w ^ (7:ℕ) * c ^ (6:ℕ) * α * γ * γ₂ * V ^ (4:ℕ)
  - pT4r41 e s ν * w ^ (7:ℕ) * c ^ (7:ℕ) * γ ^ (2:ℕ) * γ₂ * V ^ (4:ℕ)
  - pT4r42 e s ν * w ^ (8:ℕ) * c ^ (4:ℕ) * α ^ (4:ℕ) * V ^ (4:ℕ)
  - pT4r43 e s ν * w ^ (8:ℕ) * c ^ (5:ℕ) * α ^ (3:ℕ) * γ * V ^ (4:ℕ)
  - pT4r44 e s ν * w ^ (8:ℕ) * c ^ (6:ℕ) * α ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ)
  - pT4r45 e s ν * w ^ (8:ℕ) * c ^ (7:ℕ) * α * γ ^ (3:ℕ) * V ^ (4:ℕ)
  - pT4r46 e s ν * w ^ (8:ℕ) * c ^ (8:ℕ) * γ ^ (4:ℕ) * V ^ (4:ℕ)
/-- Imaginary part of the numerator of `H_3`. -/
def qH_3I (_w _c _e _s _ν _α _β _γ _α₂ _β₂ _γ₂ _α₃ _k _V : ℝ) : ℝ :=
  0
/-- Denominator of `H_3`. -/
def qH_3D (_w _c _e s ν : ℝ) : ℝ := 7464960 * ν ^ (14:ℕ) * s * (fS1 s ν) ^ (5:ℕ) * (fS4 s ν) ^
    (3:ℕ) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
/-- The real part of the step `H_3`. -/
@[tmio M, powerlib_domain] private theorem aHu3r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qH_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      -(qT4R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V) := by
  simp only [qH_3R, qT4R]
  ring
/-- The imaginary part of the step `H_3`. -/
@[tmio M, powerlib_domain] private theorem aHu3i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qH_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      -(qT4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V) := by
  simp only [qH_3I, qT4I]
  ring
/-- The closed form of the step `H_3` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gHu3 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_T4 : ℂ) (hX : X
    = (-1:ℂ) * x_T4) (h_T4 : x_T4 * ((qT4D w c e s ν : ℝ) : ℂ) = ((qT4R w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qT4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qH_3D w c e s ν : ℝ) : ℂ) = ((qH_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qH_3I w
        c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aHu3r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aHu3i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qH_3D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qT4D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qH_3D, qT4D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((-1:ℂ) * x_T4) * hD0 + ((-1:ℂ)) * h_T4 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr0 (e s ν : ℝ) : ℝ :=
  233280 * e ^ (4:ℕ) * s ^ (20:ℕ) * ν ^ (12:ℕ) + 23561280 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (14:ℕ)
  + 766558080 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (16:ℕ)
  + 11576753280 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (18:ℕ)
  + 90243201600 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (20:ℕ)
  + 356257984320 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (22:ℕ)
  + 558706533120 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (24:ℕ)
  - 275908654080 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (26:ℕ)
  - 1234988052480 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (28:ℕ)
  + 96745881600 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (30:ℕ)
  + 18662400 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (14:ℕ)
  + 821145600 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (16:ℕ)
  + 13683271680 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (18:ℕ)
  + 107853742080 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (20:ℕ)
  + 387524736000 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (22:ℕ)
  + 306585907200 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (24:ℕ)
  - 1523150438400 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (26:ℕ)
  - 2775531847680 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (28:ℕ)
  + 309586821120 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (30:ℕ)
  + 6998400 * e ^ (2:ℕ) * s ^ (20:ℕ) * ν ^ (14:ℕ)
  + 314928000 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (16:ℕ)
  + 5439156480 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (18:ℕ)
  + 45576380160 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (20:ℕ)
  + 185766929280 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (22:ℕ)
  + 260291491200 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (24:ℕ)
  - 456211699200 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (26:ℕ)
  - 1612005857280 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (28:ℕ)
  - 924729384960 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (30:ℕ)
  + 116095057920 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (32:ℕ) + 18662400 * e * s ^ (19:ℕ) * ν ^ (16:ℕ)
  + 821145600 * e * s ^ (17:ℕ) * ν ^ (18:ℕ) + 13683271680 * e * s ^ (15:ℕ) * ν ^ (20:ℕ)
  + 107853742080 * e * s ^ (13:ℕ) * ν ^ (22:ℕ) + 387524736000 * e * s ^ (11:ℕ) * ν ^ (24:ℕ)
  + 306585907200 * e * s ^ (9:ℕ) * ν ^ (26:ℕ) - 1523150438400 * e * s ^ (7:ℕ) * ν ^ (28:ℕ)
  - 2775531847680 * e * s ^ (5:ℕ) * ν ^ (30:ℕ) + 309586821120 * e * s ^ (3:ℕ) * ν ^ (32:ℕ)
  + 6765120 * s ^ (20:ℕ) * ν ^ (16:ℕ) + 291366720 * s ^ (18:ℕ) * ν ^ (18:ℕ)
  + 4672598400 * s ^ (16:ℕ) * ν ^ (20:ℕ) + 33999626880 * s ^ (14:ℕ) * ν ^ (22:ℕ)
  + 95523727680 * s ^ (12:ℕ) * ν ^ (24:ℕ) - 95966493120 * s ^ (10:ℕ) * ν ^ (26:ℕ)
  - 1014918232320 * s ^ (8:ℕ) * ν ^ (28:ℕ) - 1336097203200 * s ^ (6:ℕ) * ν ^ (30:ℕ)
  + 310258667520 * s ^ (4:ℕ) * ν ^ (32:ℕ) + 19349176320 * s ^ (2:ℕ) * ν ^ (34:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr1 (e s ν : ℝ) : ℝ :=
  313920 * e ^ (8:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) + 6606720 * e ^ (8:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 23368320 * e ^ (8:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 1236303360 * e ^ (8:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 8060137920 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 9997073280 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 37257615360 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 85907589120 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 16840949760 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) + 627840 * e ^ (7:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ)
  - 1843200 * e ^ (7:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ) - 613463040 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 10116057600 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 62063948160 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 139865448960 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 36300706560 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 172649871360 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 3399045120 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) - 3583180800 * e ^ (7:ℕ) * s * ν ^ (24:ℕ)
  + 313920 * e ^ (6:ℕ) * s ^ (20:ℕ) * ν ^ (6:ℕ) - 30812400 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ)
  - 1429333920 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ)
  - 20095570080 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  - 119820813120 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  - 291929710320 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  - 206581885920 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 64145272320 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  - 162630581760 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 20394270720 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ)
  - 28726560 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (8:ℕ)
  - 1067012640 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (10:ℕ)
  - 13899458880 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (12:ℕ)
  - 76114728000 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (14:ℕ)
  - 146155646880 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (16:ℕ)
  + 38946353760 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (18:ℕ)
  + 297178859520 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (20:ℕ)
  + 26513948160 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (22:ℕ)
  + 85523558400 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (24:ℕ) + 5016453120 * e ^ (5:ℕ) * s * ν ^ (26:ℕ)
  - 6364080 * e ^ (4:ℕ) * s ^ (20:ℕ) * ν ^ (8:ℕ) - 236331360 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (10:ℕ)
  - 2945941200 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (12:ℕ)
  - 12869254080 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (14:ℕ)
  + 6177835440 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (16:ℕ)
  + 160086782880 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (18:ℕ)
  + 294693086160 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (20:ℕ)
  + 20405232000 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (22:ℕ)
  - 176620849920 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (24:ℕ)
  - 103419555840 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (26:ℕ)
  - 16102080 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (10:ℕ)
  - 500404320 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (12:ℕ)
  - 4739639040 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (14:ℕ)
  - 11126237760 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (16:ℕ)
  + 57421736640 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (18:ℕ)
  + 282732665760 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (20:ℕ)
  + 299089175040 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (22:ℕ)
  - 74089520640 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (24:ℕ)
  + 17970647040 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (26:ℕ) + 15049359360 * e ^ (3:ℕ) * s * ν ^ (28:ℕ)
  - 7719120 * e ^ (2:ℕ) * s ^ (20:ℕ) * ν ^ (10:ℕ)
  - 232035840 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (12:ℕ)
  - 1729954080 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (14:ℕ)
  + 5879540160 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (16:ℕ)
  + 117237875760 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (18:ℕ)
  + 429420150720 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (20:ℕ)
  + 517268116800 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (22:ℕ)
  + 75429181440 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (24:ℕ)
  + 65188592640 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (26:ℕ)
  - 63362580480 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (28:ℕ) + 13252320 * e * s ^ (19:ℕ) * ν ^ (12:ℕ)
  + 564765120 * e * s ^ (17:ℕ) * ν ^ (14:ℕ) + 8546356800 * e * s ^ (15:ℕ) * ν ^ (16:ℕ)
  + 54872432640 * e * s ^ (13:ℕ) * ν ^ (18:ℕ) + 141513435360 * e * s ^ (11:ℕ) * ν ^ (20:ℕ)
  + 103920863040 * e * s ^ (9:ℕ) * ν ^ (22:ℕ) - 34390391040 * e * s ^ (7:ℕ) * ν ^ (24:ℕ)
  + 72046402560 * e * s ^ (5:ℕ) * ν ^ (26:ℕ) - 64153866240 * e * s ^ (3:ℕ) * ν ^ (28:ℕ)
  + 6449725440 * e * s * ν ^ (30:ℕ) - 1041120 * s ^ (20:ℕ) * ν ^ (12:ℕ)
  - 26830800 * s ^ (18:ℕ) * ν ^ (14:ℕ) - 219953520 * s ^ (16:ℕ) * ν ^ (16:ℕ)
  - 1323407520 * s ^ (14:ℕ) * ν ^ (18:ℕ) - 7524469440 * s ^ (12:ℕ) * ν ^ (20:ℕ)
  - 14536204560 * s ^ (10:ℕ) * ν ^ (22:ℕ) + 25990218000 * s ^ (8:ℕ) * ν ^ (24:ℕ)
  + 81911606400 * s ^ (6:ℕ) * ν ^ (26:ℕ) - 6728728320 * s ^ (4:ℕ) * ν ^ (28:ℕ)
  + 2821754880 * s ^ (2:ℕ) * ν ^ (30:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr2 (e s ν : ℝ) : ℝ :=
  155520 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (8:ℕ) + 7620480 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (10:ℕ)
  + 149610240 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (12:ℕ)
  + 1533116160 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (14:ℕ)
  + 8903986560 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (16:ℕ)
  + 29647866240 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (18:ℕ)
  + 54137134080 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (20:ℕ)
  + 48126597120 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (22:ℕ)
  + 16124313600 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (24:ℕ) + 155520 * e ^ (4:ℕ) * s ^ (20:ℕ) * ν ^ (8:ℕ)
  + 7067520 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (10:ℕ)
  + 126385920 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (12:ℕ)
  + 1166503680 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (14:ℕ)
  + 6125915520 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (16:ℕ)
  + 18890029440 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (18:ℕ)
  + 32336133120 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (20:ℕ)
  + 24516864000 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (22:ℕ)
  + 3125329920 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (24:ℕ)
  - 2866544640 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (26:ℕ)
  - 1520640 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (10:ℕ) - 65111040 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (12:ℕ)
  - 1059194880 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (14:ℕ)
  - 8413562880 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (16:ℕ)
  - 35060843520 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (18:ℕ)
  - 78681093120 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (20:ℕ)
  - 95250677760 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (22:ℕ)
  - 58545192960 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (24:ℕ)
  - 14332723200 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (26:ℕ)
  - 656640 * e ^ (2:ℕ) * s ^ (20:ℕ) * ν ^ (10:ℕ) - 28131840 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (12:ℕ)
  - 457332480 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (14:ℕ)
  - 3614561280 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (16:ℕ)
  - 14779134720 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (18:ℕ)
  - 31169733120 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (20:ℕ)
  - 31109218560 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (22:ℕ)
  - 8722114560 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (24:ℕ)
  + 6394982400 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (26:ℕ)
  + 3583180800 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (28:ℕ) - 1676160 * e * s ^ (19:ℕ) * ν ^ (12:ℕ)
  - 72731520 * e * s ^ (17:ℕ) * ν ^ (14:ℕ) - 1208805120 * e * s ^ (15:ℕ) * ν ^ (16:ℕ)
  - 9946679040 * e * s ^ (13:ℕ) * ν ^ (18:ℕ) - 43964830080 * e * s ^ (11:ℕ) * ν ^ (20:ℕ)
  - 108328959360 * e * s ^ (9:ℕ) * ν ^ (22:ℕ) - 149387811840 * e * s ^ (7:ℕ) * ν ^ (24:ℕ)
  - 106671790080 * e * s ^ (5:ℕ) * ν ^ (26:ℕ) - 30457036800 * e * s ^ (3:ℕ) * ν ^ (28:ℕ)
  - 812160 * s ^ (20:ℕ) * ν ^ (12:ℕ) - 35199360 * s ^ (18:ℕ) * ν ^ (14:ℕ)
  - 583718400 * s ^ (16:ℕ) * ν ^ (16:ℕ) - 4781064960 * s ^ (14:ℕ) * ν ^ (18:ℕ)
  - 20905050240 * s ^ (12:ℕ) * ν ^ (20:ℕ) - 50059762560 * s ^ (10:ℕ) * ν ^ (22:ℕ)
  - 63445351680 * s ^ (8:ℕ) * ν ^ (24:ℕ) - 33238978560 * s ^ (6:ℕ) * ν ^ (26:ℕ)
  + 3269652480 * s ^ (4:ℕ) * ν ^ (28:ℕ) + 6449725440 * s ^ (2:ℕ) * ν ^ (30:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr3 (e s ν : ℝ) : ℝ :=
  313920 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) + 6606720 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 23368320 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 1236303360 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 8060137920 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 9997073280 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 37257615360 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 85907589120 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 16840949760 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) + 313920 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ)
  - 7940160 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ) - 559457280 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 8247980160 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 48287378880 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 104941396800 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 20622994560 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 137360793600 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 3695155200 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) - 3941498880 * e ^ (5:ℕ) * s * ν ^ (24:ℕ)
  - 21157920 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ)
  - 780592320 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ)
  - 10192155840 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  - 57846147840 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  - 131314943520 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  - 62151232320 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 96567321600 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  - 25049502720 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 537477120 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ) - 6140160 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (8:ℕ)
  - 229769280 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (10:ℕ)
  - 3041706240 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (12:ℕ)
  - 17322595200 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (14:ℕ)
  - 37905361920 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (16:ℕ)
  - 7254043200 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (18:ℕ)
  + 61577026560 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (20:ℕ)
  + 28340444160 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (22:ℕ)
  + 13008936960 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (24:ℕ) + 1433272320 * e ^ (3:ℕ) * s * ν ^ (26:ℕ)
  - 13851360 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (10:ℕ)
  - 503638560 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (12:ℕ)
  - 6475273920 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (14:ℕ)
  - 36541120320 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (16:ℕ)
  - 86502699360 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (18:ℕ)
  - 72175462560 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (20:ℕ)
  - 43389446400 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (22:ℕ)
  - 134925212160 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (24:ℕ)
  - 21767823360 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (26:ℕ) - 6454080 * e * s ^ (19:ℕ) * ν ^ (10:ℕ)
  - 221829120 * e * s ^ (17:ℕ) * ν ^ (12:ℕ) - 2482248960 * e * s ^ (15:ℕ) * ν ^ (14:ℕ)
  - 9074615040 * e * s ^ (13:ℕ) * ν ^ (16:ℕ) + 10382016960 * e * s ^ (11:ℕ) * ν ^ (18:ℕ)
  + 97687353600 * e * s ^ (9:ℕ) * ν ^ (20:ℕ) + 82200021120 * e * s ^ (7:ℕ) * ν ^ (22:ℕ)
  - 109020349440 * e * s ^ (5:ℕ) * ν ^ (24:ℕ) + 9313781760 * e * s ^ (3:ℕ) * ν ^ (26:ℕ)
  + 5374771200 * e * s * ν ^ (28:ℕ) + 7620480 * s ^ (18:ℕ) * ν ^ (12:ℕ)
  + 283560480 * s ^ (16:ℕ) * ν ^ (14:ℕ) + 3693513600 * s ^ (14:ℕ) * ν ^ (16:ℕ)
  + 20068724160 * s ^ (12:ℕ) * ν ^ (18:ℕ) + 36752106240 * s ^ (10:ℕ) * ν ^ (20:ℕ)
  - 20021303520 * s ^ (8:ℕ) * ν ^ (22:ℕ) - 102699152640 * s ^ (6:ℕ) * ν ^ (24:ℕ)
  - 23968120320 * s ^ (4:ℕ) * ν ^ (26:ℕ) - 4389396480 * s ^ (2:ℕ) * ν ^ (28:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr4 (e s ν : ℝ) : ℝ :=
  51840 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (8:ℕ) + 2540160 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (10:ℕ)
  + 49870080 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (12:ℕ)
  + 511038720 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (14:ℕ)
  + 2967995520 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (16:ℕ)
  + 9882622080 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (18:ℕ)
  + 18045711360 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (20:ℕ)
  + 16042199040 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (22:ℕ)
  + 5374771200 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (24:ℕ) + 155520 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (10:ℕ)
  + 6791040 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (12:ℕ)
  + 113114880 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (14:ℕ)
  + 917671680 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (16:ℕ)
  + 3804589440 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (18:ℕ)
  + 7656923520 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (20:ℕ)
  + 5969894400 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (22:ℕ)
  + 231413760 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (24:ℕ)
  - 1074954240 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (26:ℕ) + 51840 * e * s ^ (19:ℕ) * ν ^ (10:ℕ)
  + 2540160 * e * s ^ (17:ℕ) * ν ^ (12:ℕ) + 49870080 * e * s ^ (15:ℕ) * ν ^ (14:ℕ)
  + 511038720 * e * s ^ (13:ℕ) * ν ^ (16:ℕ) + 2967995520 * e * s ^ (11:ℕ) * ν ^ (18:ℕ)
  + 9882622080 * e * s ^ (9:ℕ) * ν ^ (20:ℕ) + 18045711360 * e * s ^ (7:ℕ) * ν ^ (22:ℕ)
  + 16042199040 * e * s ^ (5:ℕ) * ν ^ (24:ℕ) + 5374771200 * e * s ^ (3:ℕ) * ν ^ (26:ℕ)
  + 155520 * s ^ (18:ℕ) * ν ^ (12:ℕ) + 6791040 * s ^ (16:ℕ) * ν ^ (14:ℕ)
  + 113114880 * s ^ (14:ℕ) * ν ^ (16:ℕ) + 917671680 * s ^ (12:ℕ) * ν ^ (18:ℕ)
  + 3804589440 * s ^ (10:ℕ) * ν ^ (20:ℕ) + 7656923520 * s ^ (8:ℕ) * ν ^ (22:ℕ)
  + 5969894400 * s ^ (6:ℕ) * ν ^ (24:ℕ) + 231413760 * s ^ (4:ℕ) * ν ^ (26:ℕ)
  - 1074954240 * s ^ (2:ℕ) * ν ^ (28:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr5 (e s ν : ℝ) : ℝ :=
  -(313920 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ)) - 6606720 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 23368320 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 1236303360 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 8060137920 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 9997073280 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 37257615360 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 85907589120 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 16840949760 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) - 313920 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ)
  + 8959680 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ) + 620732160 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  + 9511528320 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 59720241600 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 154795354560 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 126493649280 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 36123770880 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 30578964480 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) + 3224862720 * e ^ (4:ℕ) * s * ν ^ (24:ℕ)
  + 22939200 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ)
  + 884672640 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ)
  + 12286212480 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  + 76260464640 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 208928001600 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  + 223890042240 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 67246110720 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  + 101512673280 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 597196800 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ) + 7057440 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (8:ℕ)
  + 270118080 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (10:ℕ)
  + 3585274560 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (12:ℕ)
  + 18856569600 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (14:ℕ)
  + 23014455840 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (16:ℕ)
  - 91800480960 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (18:ℕ)
  - 264948088320 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (20:ℕ)
  - 190700006400 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (22:ℕ)
  - 98129387520 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (24:ℕ) - 1433272320 * e ^ (2:ℕ) * s * ν ^ (26:ℕ)
  - 636480 * e * s ^ (18:ℕ) * ν ^ (10:ℕ) - 67893120 * e * s ^ (16:ℕ) * ν ^ (12:ℕ)
  - 1719930240 * e * s ^ (14:ℕ) * ν ^ (14:ℕ) - 16799869440 * e * s ^ (12:ℕ) * ν ^ (16:ℕ)
  - 73564545600 * e * s ^ (10:ℕ) * ν ^ (18:ℕ) - 145957368960 * e * s ^ (8:ℕ) * ν ^ (20:ℕ)
  - 110755215360 * e * s ^ (6:ℕ) * ν ^ (22:ℕ) - 3746580480 * e * s ^ (4:ℕ) * ν ^ (24:ℕ)
  + 19468615680 * e * s ^ (2:ℕ) * ν ^ (26:ℕ) + 1270080 * s ^ (19:ℕ) * ν ^ (10:ℕ)
  + 48996000 * s ^ (17:ℕ) * ν ^ (12:ℕ) + 628513920 * s ^ (15:ℕ) * ν ^ (14:ℕ)
  + 2717300160 * s ^ (13:ℕ) * ν ^ (16:ℕ) - 1817179200 * s ^ (11:ℕ) * ν ^ (18:ℕ)
  - 33113973600 * s ^ (9:ℕ) * ν ^ (20:ℕ) - 58181765760 * s ^ (7:ℕ) * ν ^ (22:ℕ)
  - 15208819200 * s ^ (5:ℕ) * ν ^ (24:ℕ) + 554895360 * s ^ (3:ℕ) * ν ^ (26:ℕ)
  + 1074954240 * s * ν ^ (28:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr6 (e s ν : ℝ) : ℝ :=
  -(51840 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (8:ℕ)) - 2540160 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (10:ℕ)
  - 49870080 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (12:ℕ)
  - 511038720 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (14:ℕ)
  - 2967995520 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (16:ℕ)
  - 9882622080 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (18:ℕ)
  - 18045711360 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (20:ℕ)
  - 16042199040 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (22:ℕ)
  - 5374771200 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (24:ℕ) + 864000 * e * s ^ (18:ℕ) * ν ^ (10:ℕ)
  + 36806400 * e * s ^ (16:ℕ) * ν ^ (12:ℕ) + 592842240 * e * s ^ (14:ℕ) * ν ^ (14:ℕ)
  + 4613414400 * e * s ^ (12:ℕ) * ν ^ (16:ℕ) + 18367015680 * e * s ^ (10:ℕ) * ν ^ (18:ℕ)
  + 37114848000 * e * s ^ (8:ℕ) * ν ^ (20:ℕ) + 35549521920 * e * s ^ (6:ℕ) * ν ^ (22:ℕ)
  + 13461811200 * e * s ^ (4:ℕ) * ν ^ (24:ℕ) + 716636160 * e * s ^ (2:ℕ) * ν ^ (26:ℕ)
  + 812160 * s ^ (19:ℕ) * ν ^ (10:ℕ) + 34266240 * s ^ (17:ℕ) * ν ^ (12:ℕ)
  + 542972160 * s ^ (15:ℕ) * ν ^ (14:ℕ) + 4102375680 * s ^ (13:ℕ) * ν ^ (16:ℕ)
  + 15399020160 * s ^ (11:ℕ) * ν ^ (18:ℕ) + 27232225920 * s ^ (9:ℕ) * ν ^ (20:ℕ)
  + 17503810560 * s ^ (7:ℕ) * ν ^ (22:ℕ) - 2580387840 * s ^ (5:ℕ) * ν ^ (24:ℕ)
  - 4658135040 * s ^ (3:ℕ) * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr7 (e s ν : ℝ) : ℝ :=
  51248 * e ^ (12:ℕ) * s ^ (16:ℕ) + 2043568 * e ^ (12:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 28143776 * e ^ (12:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 159307616 * e ^ (12:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 343905904 * e ^ (12:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 271330544 * e ^ (12:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 390946752 * e ^ (12:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 569244672 * e ^ (12:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 238878720 * e ^ (12:ℕ) * ν ^ (16:ℕ)
  + 204992 * e ^ (11:ℕ) * s ^ (17:ℕ) + 8123584 * e ^ (11:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 109490048 * e ^ (11:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 582515072 * e ^ (11:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 999974848 * e ^ (11:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 34288064 * e ^ (11:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 394877952 * e ^ (11:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 1845089280 * e ^ (11:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 965468160 * e ^ (11:ℕ) * s * ν ^ (16:ℕ)
  + 307488 * e ^ (10:ℕ) * s ^ (18:ℕ) + 11868344 * e ^ (10:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  + 148774936 * e ^ (10:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 628627856 * e ^ (10:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 61106608 * e ^ (10:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 3954024104 * e ^ (10:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 3482602504 * e ^ (10:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 164788704 * e ^ (10:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 649907712 * e ^ (10:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 895795200 * e ^ (10:ℕ) * ν ^ (18:ℕ)
  + 204992 * e ^ (9:ℕ) * s ^ (19:ℕ) + 7416384 * e ^ (9:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)
  + 75526272 * e ^ (9:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) + 55944640 * e ^ (9:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  - 2205028416 * e ^ (9:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 7260247872 * e ^ (9:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 4490893312 * e ^ (9:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 322244928 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 2441684736 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 2187233280 * e ^ (9:ℕ) * s * ν ^ (18:ℕ)
  + 51248 * e ^ (8:ℕ) * s ^ (20:ℕ) + 1621408 * e ^ (8:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)
  + 6539843 * e ^ (8:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) - 177825733 * e ^ (8:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 1593684614 * e ^ (8:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 3247285066 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 411556167 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 1490069919 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 4287548484 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 4246302528 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 716636160 * e ^ (8:ℕ) * ν ^ (20:ℕ)
  + 110528 * e ^ (7:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) + 2460292 * e ^ (7:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  + 7346084 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 186096328 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 1924589432 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 7201707340 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 13382751660 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 17129308464 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 13215985920 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 4001218560 * e ^ (7:ℕ) * s * ν ^ (20:ℕ)
  + 117176 * e ^ (6:ℕ) * s ^ (20:ℕ) * ν ^ (2:ℕ) + 3542938 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ)
  + 11572654 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ) - 452550312 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 4286792604 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 11613051158 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 9807629018 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 6047942140 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 4611049488 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 2163324672 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 2747105280 * e ^ (6:ℕ) * ν ^ (22:ℕ)
  - 397500 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) - 21568912 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  - 324592316 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 1522310032 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 163119220 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 8435220400 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 6478137068 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 224428176 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 4523827968 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 3846942720 * e ^ (5:ℕ) * s * ν ^ (22:ℕ)
  + 77619 * e ^ (4:ℕ) * s ^ (20:ℕ) * ν ^ (4:ℕ) + 2189493 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ)
  + 30976934 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 270998500 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 958312103 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 234718699 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 3532806584 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 5547667586 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 18870669288 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 13607637120 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) + 2866544640 * e ^ (4:ℕ) * ν ^ (24:ℕ)
  - 349816 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ) - 16750284 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 264480036 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 1556779400 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 2219615808 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 6844647972 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 23617730588 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 30196071792 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 19499657472 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) + 5165752320 * e ^ (3:ℕ) * s * ν ^ (24:ℕ)
  + 15182 * e ^ (2:ℕ) * s ^ (20:ℕ) * ν ^ (6:ℕ) - 29396 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ)
  + 10841846 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ)
  + 359104052 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  + 3002235658 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 9190133348 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  + 14044152738 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 20113577532 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  + 20701475856 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  + 8633412864 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ) + 537477120 * e ^ (2:ℕ) * ν ^ (26:ℕ)
  - 46780 * e * s ^ (19:ℕ) * ν ^ (8:ℕ) + 67528 * e * s ^ (17:ℕ) * ν ^ (10:ℕ)
  + 55676 * e * s ^ (15:ℕ) * ν ^ (12:ℕ) - 167020288 * e * s ^ (13:ℕ) * ν ^ (14:ℕ)
  - 1193542532 * e * s ^ (11:ℕ) * ν ^ (16:ℕ) - 532057048 * e * s ^ (9:ℕ) * ν ^ (18:ℕ)
  + 8282023236 * e * s ^ (7:ℕ) * ν ^ (20:ℕ) + 13363824528 * e * s ^ (5:ℕ) * ν ^ (22:ℕ)
  + 6046617600 * e * s ^ (3:ℕ) * ν ^ (24:ℕ) + 470292480 * e * s * ν ^ (26:ℕ)
  + 3491 * s ^ (20:ℕ) * ν ^ (8:ℕ) + 10129 * s ^ (18:ℕ) * ν ^ (10:ℕ)
  - 3285181 * s ^ (16:ℕ) * ν ^ (12:ℕ) - 39887659 * s ^ (14:ℕ) * ν ^ (14:ℕ)
  - 48700355 * s ^ (12:ℕ) * ν ^ (16:ℕ) + 838671731 * s ^ (10:ℕ) * ν ^ (18:ℕ)
  + 3059844129 * s ^ (8:ℕ) * ν ^ (20:ℕ) + 3273964839 * s ^ (6:ℕ) * ν ^ (22:ℕ)
  + 1281147516 * s ^ (4:ℕ) * ν ^ (24:ℕ) + 216250560 * s ^ (2:ℕ) * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr8 (e s ν : ℝ) : ℝ :=
  -(3456 * e ^ (9:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)) - 279936 * e ^ (9:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 7057152 * e ^ (9:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 79494912 * e ^ (9:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 432044928 * e ^ (9:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 1084675968 * e ^ (9:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 1157566464 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 432221184 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 10368 * e ^ (8:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)
  - 933696 * e ^ (8:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) - 24513984 * e ^ (8:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 281930112 * e ^ (8:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 1549347840 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 3909261888 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 4172700096 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 1545986304 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) + 8460288 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 10368 * e ^ (7:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) - 1060992 * e ^ (7:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 28249920 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 313689024 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 1550829312 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 2843398656 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 46004544 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 3880037952 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 2585862144 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 238878720 * e ^ (7:ℕ) * s * ν ^ (20:ℕ)
  - 3456 * e ^ (6:ℕ) * s ^ (20:ℕ) * ν ^ (2:ℕ) - 436608 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ)
  - 10890432 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ) - 91209024 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 77891328 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 2302364160 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 9345658176 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 12322747584 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 5732951040 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 456357888 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 25344 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ)
  - 187488 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ) + 13366368 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 232700544 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 1248891840 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 1574114976 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 3600530208 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 9204426432 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 6253894656 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) - 1194393600 * e ^ (5:ℕ) * s * ν ^ (22:ℕ)
  + 4032 * e ^ (4:ℕ) * s ^ (20:ℕ) * ν ^ (4:ℕ) - 186048 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ)
  - 9087552 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ) - 141964992 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 1077587136 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 4212495936 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 8596152000 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 9279005760 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 5021305344 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 1070475264 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) - 82944 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ)
  - 1459584 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ) + 5049792 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  + 280711872 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 2257872768 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 6828000768 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 8481910464 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 4864238784 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 1943377920 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) + 716636160 * e ^ (3:ℕ) * s * ν ^ (24:ℕ)
  + 12960 * e ^ (2:ℕ) * s ^ (20:ℕ) * ν ^ (6:ℕ) + 497664 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ)
  + 5220576 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ) - 21418560 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  - 796660128 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  - 5716278144 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  - 16386911712 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  - 20006849088 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  - 9895965696 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 1330255872 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ) - 67968 * e * s ^ (19:ℕ) * ν ^ (8:ℕ)
  - 2329632 * e * s ^ (17:ℕ) * ν ^ (10:ℕ) - 36286560 * e * s ^ (15:ℕ) * ν ^ (12:ℕ)
  - 258620544 * e * s ^ (13:ℕ) * ν ^ (14:ℕ) - 462353472 * e * s ^ (11:ℕ) * ν ^ (16:ℕ)
  + 2842532064 * e * s ^ (9:ℕ) * ν ^ (18:ℕ) + 13121112096 * e * s ^ (7:ℕ) * ν ^ (20:ℕ)
  + 19106269632 * e * s ^ (5:ℕ) * ν ^ (22:ℕ) + 11215355904 * e * s ^ (3:ℕ) * ν ^ (24:ℕ)
  + 2149908480 * e * s * ν ^ (26:ℕ) + 5472 * s ^ (20:ℕ) * ν ^ (8:ℕ)
  + 257472 * s ^ (18:ℕ) * ν ^ (10:ℕ) + 4351392 * s ^ (16:ℕ) * ν ^ (12:ℕ)
  + 53851392 * s ^ (14:ℕ) * ν ^ (14:ℕ) + 484965792 * s ^ (12:ℕ) * ν ^ (16:ℕ)
  + 2347929792 * s ^ (10:ℕ) * ν ^ (18:ℕ) + 5464160352 * s ^ (8:ℕ) * ν ^ (20:ℕ)
  + 5767604352 * s ^ (6:ℕ) * ν ^ (22:ℕ) + 2404276992 * s ^ (4:ℕ) * ν ^ (24:ℕ)
  + 188116992 * s ^ (2:ℕ) * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr9 (e s ν : ℝ) : ℝ :=
  25920 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 1088640 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 17184960 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 130222080 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 504273600 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 1021921920 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 1106706240 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 609327360 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 134369280 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 51840 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ)
  + 2177280 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ) + 34369920 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 260444160 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 1008547200 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 2043843840 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 2213412480 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 1218654720 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 268738560 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 25920 * e ^ (4:ℕ) * s ^ (20:ℕ) * ν ^ (4:ℕ)
  + 1013760 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) + 14040000 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 80576640 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 128076480 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 434868480 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 1845512640 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 2587824000 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 1625909760 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 388177920 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) - 46080 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ)
  - 1935360 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ) - 30551040 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 231505920 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 896486400 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 1816750080 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 1967477760 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 1083248640 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 238878720 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) + 28800 * e ^ (2:ℕ) * s ^ (20:ℕ) * ν ^ (6:ℕ)
  + 1212480 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ) + 19215360 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ)
  + 146600640 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  + 574773120 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 1191499200 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  + 1343220480 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 799997760 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  + 217002240 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ) + 14929920 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ)
  - 97920 * e * s ^ (19:ℕ) * ν ^ (8:ℕ) - 4112640 * e * s ^ (17:ℕ) * ν ^ (10:ℕ)
  - 64920960 * e * s ^ (15:ℕ) * ν ^ (12:ℕ) - 491950080 * e * s ^ (13:ℕ) * ν ^ (14:ℕ)
  - 1905033600 * e * s ^ (11:ℕ) * ν ^ (16:ℕ) - 3860593920 * e * s ^ (9:ℕ) * ν ^ (18:ℕ)
  - 4180890240 * e * s ^ (7:ℕ) * ν ^ (20:ℕ) - 2301903360 * e * s ^ (5:ℕ) * ν ^ (22:ℕ)
  - 507617280 * e * s ^ (3:ℕ) * ν ^ (24:ℕ) + 2880 * s ^ (20:ℕ) * ν ^ (8:ℕ)
  + 224640 * s ^ (18:ℕ) * ν ^ (10:ℕ) + 6264000 * s ^ (16:ℕ) * ν ^ (12:ℕ)
  + 83208960 * s ^ (14:ℕ) * ν ^ (14:ℕ) + 576918720 * s ^ (12:ℕ) * ν ^ (16:ℕ)
  + 2130641280 * s ^ (10:ℕ) * ν ^ (18:ℕ) + 4210655040 * s ^ (8:ℕ) * ν ^ (20:ℕ)
  + 4494528000 * s ^ (6:ℕ) * ν ^ (22:ℕ) + 2452239360 * s ^ (4:ℕ) * ν ^ (24:ℕ)
  + 537477120 * s ^ (2:ℕ) * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr10 (e s ν : ℝ) : ℝ :=
  23040 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 967680 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 15275520 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 115752960 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 448243200 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 908375040 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 983738880 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 541624320 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 119439360 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 46080 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ)
  + 1935360 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ) + 30551040 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 231505920 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 896486400 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 1816750080 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 1967477760 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 1083248640 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 238878720 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 23040 * e ^ (4:ℕ) * s ^ (20:ℕ) * ν ^ (4:ℕ)
  + 907200 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) + 12735360 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 75654720 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 144391680 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 268263360 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 1400745600 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 2040690240 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 1302324480 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 313528320 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) - 34560 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ)
  - 1451520 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ) - 22913280 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 173629440 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 672364800 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 1362562560 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 1475608320 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 812436480 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 179159040 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) + 25920 * e ^ (2:ℕ) * s ^ (20:ℕ) * ν ^ (6:ℕ)
  + 1082880 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ) + 16943040 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ)
  + 126403200 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  + 475335360 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 909861120 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  + 879612480 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 363392640 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ) - 1036800 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 29859840 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ) - 80640 * e * s ^ (19:ℕ) * ν ^ (8:ℕ)
  - 3386880 * e * s ^ (17:ℕ) * ν ^ (10:ℕ) - 53464320 * e * s ^ (15:ℕ) * ν ^ (12:ℕ)
  - 405135360 * e * s ^ (13:ℕ) * ν ^ (14:ℕ) - 1568851200 * e * s ^ (11:ℕ) * ν ^ (16:ℕ)
  - 3179312640 * e * s ^ (9:ℕ) * ν ^ (18:ℕ) - 3443086080 * e * s ^ (7:ℕ) * ν ^ (20:ℕ)
  - 1895685120 * e * s ^ (5:ℕ) * ν ^ (22:ℕ) - 418037760 * e * s ^ (3:ℕ) * ν ^ (24:ℕ)
  + 2880 * s ^ (20:ℕ) * ν ^ (8:ℕ) + 198720 * s ^ (18:ℕ) * ν ^ (10:ℕ)
  + 5175360 * s ^ (16:ℕ) * ν ^ (12:ℕ) + 66024000 * s ^ (14:ℕ) * ν ^ (14:ℕ)
  + 446696640 * s ^ (12:ℕ) * ν ^ (16:ℕ) + 1626367680 * s ^ (10:ℕ) * ν ^ (18:ℕ)
  + 3188733120 * s ^ (8:ℕ) * ν ^ (20:ℕ) + 3387821760 * s ^ (6:ℕ) * ν ^ (22:ℕ)
  + 1842912000 * s ^ (4:ℕ) * ν ^ (24:ℕ) + 403107840 * s ^ (2:ℕ) * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr11 (e s ν : ℝ) : ℝ :=
  78480 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) + 1651680 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 5842080 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 309075840 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 2015034480 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 2499268320 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 9314403840 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 21476897280 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 4210237440 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) - 3509280 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 126362880 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 1594975680 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 8627702400 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 17504336160 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 1236320640 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 25517928960 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 997816320 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) - 1074954240 * e ^ (3:ℕ) * s * ν ^ (24:ℕ)
  - 1472400 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ) - 53652240 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ)
  - 689329440 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  - 3817781280 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  - 7818636240 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  + 2677477680 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 28603785600 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  + 26050947840 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  + 4762644480 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ) - 3509280 * e * s ^ (17:ℕ) * ν ^ (10:ℕ)
  - 126362880 * e * s ^ (15:ℕ) * ν ^ (12:ℕ) - 1594975680 * e * s ^ (13:ℕ) * ν ^ (14:ℕ)
  - 8627702400 * e * s ^ (11:ℕ) * ν ^ (16:ℕ) - 17504336160 * e * s ^ (9:ℕ) * ν ^ (18:ℕ)
  - 1236320640 * e * s ^ (7:ℕ) * ν ^ (20:ℕ) + 25517928960 * e * s ^ (5:ℕ) * ν ^ (22:ℕ)
  + 997816320 * e * s ^ (3:ℕ) * ν ^ (24:ℕ) - 1074954240 * e * s * ν ^ (26:ℕ)
  - 1550880 * s ^ (18:ℕ) * ν ^ (10:ℕ) - 55303920 * s ^ (16:ℕ) * ν ^ (12:ℕ)
  - 683487360 * s ^ (14:ℕ) * ν ^ (14:ℕ) - 3508705440 * s ^ (12:ℕ) * ν ^ (16:ℕ)
  - 5803601760 * s ^ (10:ℕ) * ν ^ (18:ℕ) + 5176746000 * s ^ (8:ℕ) * ν ^ (20:ℕ)
  + 19289381760 * s ^ (6:ℕ) * ν ^ (22:ℕ) + 4574050560 * s ^ (4:ℕ) * ν ^ (24:ℕ)
  + 552407040 * s ^ (2:ℕ) * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr12 (e s ν : ℝ) : ℝ :=
  -(156960 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ)) - 3303360 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 11684160 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 618151680 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 4030068960 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 4998536640 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 18628807680 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 42953794560 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 8420474880 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) + 7528320 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ)
  + 283363200 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  + 3821725440 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 22971836160 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 59935651200 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 55407968640 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 417346560 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 15141427200 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) + 1791590400 * e ^ (2:ℕ) * s * ν ^ (24:ℕ)
  + 3352320 * e * s ^ (18:ℕ) * ν ^ (8:ℕ) + 130592160 * e * s ^ (16:ℕ) * ν ^ (10:ℕ)
  + 1825188480 * e * s ^ (14:ℕ) * ν ^ (12:ℕ) + 11219647680 * e * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 28793485440 * e * s ^ (10:ℕ) * ν ^ (16:ℕ) + 19622651040 * e * s ^ (8:ℕ) * ν ^ (18:ℕ)
  - 25164161280 * e * s ^ (6:ℕ) * ν ^ (20:ℕ) - 21901985280 * e * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 10719682560 * e * s ^ (2:ℕ) * ν ^ (24:ℕ) + 1684800 * s ^ (17:ℕ) * ν ^ (10:ℕ)
  + 48263040 * s ^ (15:ℕ) * ν ^ (12:ℕ) + 407410560 * s ^ (13:ℕ) * ν ^ (14:ℕ)
  + 983508480 * s ^ (11:ℕ) * ν ^ (16:ℕ) - 1930495680 * s ^ (9:ℕ) * ν ^ (18:ℕ)
  - 11039172480 * s ^ (7:ℕ) * ν ^ (20:ℕ) - 13037137920 * s ^ (5:ℕ) * ν ^ (22:ℕ)
  - 3476183040 * s ^ (3:ℕ) * ν ^ (24:ℕ) + 1074954240 * s * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr13 (e s ν : ℝ) : ℝ :=
  78480 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) + 1651680 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 5842080 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 309075840 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 2015034480 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 2499268320 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 9314403840 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 21476897280 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 4210237440 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) - 4019040 * e * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 157000320 * e * s ^ (15:ℕ) * ν ^ (10:ℕ) - 2226749760 * e * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 14344133760 * e * s ^ (11:ℕ) * ν ^ (14:ℕ) - 42431315040 * e * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 54171648000 * e * s ^ (7:ℕ) * ν ^ (18:ℕ) - 25100582400 * e * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 16139243520 * e * s ^ (3:ℕ) * ν ^ (22:ℕ) - 716636160 * e * s * ν ^ (24:ℕ)
  - 1853280 * s ^ (18:ℕ) * ν ^ (8:ℕ) - 75054960 * s ^ (16:ℕ) * ν ^ (10:ℕ)
  - 1104583680 * s ^ (14:ℕ) * ν ^ (12:ℕ) - 7308508320 * s ^ (12:ℕ) * ν ^ (14:ℕ)
  - 21698186400 * s ^ (10:ℕ) * ν ^ (16:ℕ) - 25256599920 * s ^ (8:ℕ) * ν ^ (18:ℕ)
  - 2684419200 * s ^ (6:ℕ) * ν ^ (20:ℕ) + 4956422400 * s ^ (4:ℕ) * ν ^ (22:ℕ)
  + 4971663360 * s ^ (2:ℕ) * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr14 (e s ν : ℝ) : ℝ :=
  102496 * e ^ (10:ℕ) * s ^ (16:ℕ) + 4087136 * e ^ (10:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 56287552 * e ^ (10:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 318615232 * e ^ (10:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 687811808 * e ^ (10:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 542661088 * e ^ (10:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 781893504 * e ^ (10:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 1138489344 * e ^ (10:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 477757440 * e ^ (10:ℕ) * ν ^ (16:ℕ)
  + 307488 * e ^ (9:ℕ) * s ^ (17:ℕ) + 12134688 * e ^ (9:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 161150016 * e ^ (9:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 819057216 * e ^ (9:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 1124313504 * e ^ (9:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 999602016 * e ^ (9:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 576592128 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 2335744512 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 1458155520 * e ^ (9:ℕ) * s * ν ^ (16:ℕ)
  + 307488 * e ^ (8:ℕ) * s ^ (18:ℕ) + 11617800 * e ^ (8:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  + 134743656 * e ^ (8:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 389274096 * e ^ (8:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 1663925520 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 8324949912 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 8251094520 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 2047387104 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 1445589504 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 1254113280 * e ^ (8:ℕ) * ν ^ (18:ℕ)
  + 102496 * e ^ (7:ℕ) * s ^ (19:ℕ) + 3377864 * e ^ (7:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)
  + 18985000 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) - 283551152 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  - 3008566096 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 7591151768 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 3018685752 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 3659717376 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 108231552 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 1688325120 * e ^ (7:ℕ) * s * ν ^ (18:ℕ)
  + 5400 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) - 3469140 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 71424540 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 302804280 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 740031840 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 5485854780 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 7540847460 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 663590160 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 3500962560 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 1134673920 * e ^ (6:ℕ) * ν ^ (20:ℕ)
  + 197784 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) + 6658440 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  + 64290720 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) + 26264112 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 2185551912 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 8368649304 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 11122232592 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 12289015008 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 11411280000 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 4029834240 * e ^ (5:ℕ) * s * ν ^ (20:ℕ)
  - 669588 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) - 33024488 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 502612396 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 2785276736 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 4340014124 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 2569795256 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 4209596908 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 1366524432 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 511660800 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 1492992000 * e ^ (4:ℕ) * ν ^ (22:ℕ)
  + 99024 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) + 3313368 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 61770024 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 698683440 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 3627809568 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 6290972856 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 1791179544 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 10401217344 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 5215923072 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 90823680 * e ^ (3:ℕ) * s * ν ^ (22:ℕ)
  - 380304 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) - 17267316 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 284525508 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 2107528728 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 7412984088 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 13297823076 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 13124023764 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 5067539280 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 1227550464 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) + 895795200 * e ^ (2:ℕ) * ν ^ (24:ℕ)
  + 3736 * e * s ^ (19:ℕ) * ν ^ (6:ℕ) - 274696 * e * s ^ (17:ℕ) * ν ^ (8:ℕ)
  + 4329616 * e * s ^ (15:ℕ) * ν ^ (10:ℕ) + 227718160 * e * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 1985738168 * e * s ^ (11:ℕ) * ν ^ (14:ℕ) + 5944156888 * e * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 7311969312 * e * s ^ (7:ℕ) * ν ^ (18:ℕ) + 6124107168 * e * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 3967843968 * e * s ^ (3:ℕ) * ν ^ (22:ℕ) + 974177280 * e * s * ν ^ (24:ℕ)
  - 12804 * s ^ (18:ℕ) * ν ^ (8:ℕ) + 772728 * s ^ (16:ℕ) * ν ^ (10:ℕ)
  + 16005828 * s ^ (14:ℕ) * ν ^ (12:ℕ) + 41957184 * s ^ (12:ℕ) * ν ^ (14:ℕ)
  - 350397372 * s ^ (10:ℕ) * ν ^ (16:ℕ) - 1369001832 * s ^ (8:ℕ) * ν ^ (18:ℕ)
  - 999017604 * s ^ (6:ℕ) * ν ^ (20:ℕ) - 208144080 * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 200994048 * s ^ (2:ℕ) * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr15 (e s ν : ℝ) : ℝ :=
  -(1152 * e ^ (7:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)) - 93312 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 2352384 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 26498304 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 144014976 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 361558656 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 385855488 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 144073728 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 2304 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)
  - 235584 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) - 6458688 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 75731328 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 419640192 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 1062211392 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 1135043136 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 420477696 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) + 2488320 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 1152 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) - 140544 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 3704256 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 36831168 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 127526400 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 112457088 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 1340928576 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 2236163904 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 1340831232 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 238878720 * e ^ (5:ℕ) * s * ν ^ (20:ℕ)
  + 9792 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 754272 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 18764064 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 204473664 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 1063863936 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 2648069856 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 3124212768 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 1644686208 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 291133440 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 8064 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ)
  + 242784 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ) + 1840608 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 15008832 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 282472128 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 1403908128 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 3084529824 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 3480528384 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 2011806720 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) - 477757440 * e ^ (3:ℕ) * s * ν ^ (22:ℕ)
  + 12960 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) + 726624 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 14125824 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 141018048 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 766512288 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 2024824032 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 2406578112 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 1179415296 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 158754816 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) + 9216 * e * s ^ (19:ℕ) * ν ^ (6:ℕ)
  + 382176 * e * s ^ (17:ℕ) * ν ^ (8:ℕ) + 5451552 * e * s ^ (15:ℕ) * ν ^ (10:ℕ)
  + 19469952 * e * s ^ (13:ℕ) * ν ^ (12:ℕ) - 181444032 * e * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 1660380192 * e * s ^ (9:ℕ) * ν ^ (16:ℕ) - 4787017056 * e * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 6102547776 * e * s ^ (5:ℕ) * ν ^ (20:ℕ) - 3496711680 * e * s ^ (3:ℕ) * ν ^ (22:ℕ)
  - 716636160 * e * s * ν ^ (24:ℕ) + 864 * s ^ (18:ℕ) * ν ^ (8:ℕ)
  - 263232 * s ^ (16:ℕ) * ν ^ (10:ℕ) - 11096928 * s ^ (14:ℕ) * ν ^ (12:ℕ)
  - 139186944 * s ^ (12:ℕ) * ν ^ (14:ℕ) - 716991840 * s ^ (10:ℕ) * ν ^ (16:ℕ)
  - 1685457216 * s ^ (8:ℕ) * ν ^ (18:ℕ) - 1852677792 * s ^ (6:ℕ) * ν ^ (20:ℕ)
  - 885748608 * s ^ (4:ℕ) * ν ^ (22:ℕ) - 129890304 * s ^ (2:ℕ) * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr16 (e s ν : ℝ) : ℝ :=
  -(102496 * e ^ (9:ℕ) * s ^ (16:ℕ)) - 4087136 * e ^ (9:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 56287552 * e ^ (9:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 318615232 * e ^ (9:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 687811808 * e ^ (9:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) - 542661088 * e ^ (9:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 781893504 * e ^ (9:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 1138489344 * e ^ (9:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 477757440 * e ^ (9:ℕ) * ν ^ (16:ℕ)
  - 307488 * e ^ (8:ℕ) * s ^ (17:ℕ) - 12185376 * e ^ (8:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 164235072 * e ^ (8:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 873772608 * e ^ (8:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 1499962272 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) - 51432096 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 592316928 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 2767633920 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 1448202240 * e ^ (8:ℕ) * s * ν ^ (16:ℕ)
  - 307488 * e ^ (7:ℕ) * s ^ (18:ℕ) - 11740504 * e ^ (7:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  - 143145272 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 544982608 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 567546224 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 5167352968 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 4609718120 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 833049504 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 1783420416 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 1373552640 * e ^ (7:ℕ) * ν ^ (18:ℕ)
  - 102496 * e ^ (6:ℕ) * s ^ (19:ℕ) - 3445304 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)
  - 25744024 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) + 150772304 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 2126366320 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 5589027944 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 2490229896 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 901096704 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 2248850304 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 2004341760 * e ^ (6:ℕ) * s * ν ^ (18:ℕ)
  + 25080 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 2568832 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 43333496 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 162904672 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 468191000 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 2655988480 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 2120116568 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 1687431456 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 2279342592 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 537477120 * e ^ (5:ℕ) * ν ^ (20:ℕ)
  - 171880 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) - 6171812 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 64026988 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 60088696 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 2094213952 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 9437594348 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 15745416660 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 16567207920 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 11857021056 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 3693911040 * e ^ (4:ℕ) * s * ν ^ (20:ℕ)
  + 677544 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 32139712 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 500163944 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 3148558240 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 8101438840 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 9329843264 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 9647733112 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 7890417504 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 1016271360 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 1134673920 * e ^ (3:ℕ) * ν ^ (22:ℕ)
  - 35540 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) - 1300324 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  - 32184584 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 460308968 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 3019050148 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 8595540692 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 11441143872 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 10563556896 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 7675088256 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) - 2546795520 * e ^ (2:ℕ) * s * ν ^ (22:ℕ)
  + 181968 * e * s ^ (18:ℕ) * ν ^ (6:ℕ) + 7077576 * e * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 98872728 * e * s ^ (14:ℕ) * ν ^ (10:ℕ) + 587154480 * e * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 1419442176 * e * s ^ (10:ℕ) * ν ^ (14:ℕ) + 843064872 * e * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 1370867688 * e * s ^ (6:ℕ) * ν ^ (18:ℕ) - 1605559968 * e * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 136733184 * e * s ^ (2:ℕ) * ν ^ (22:ℕ) + 179159040 * e * ν ^ (24:ℕ)
  - 8492 * s ^ (19:ℕ) * ν ^ (6:ℕ) - 215800 * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 3352532 * s ^ (15:ℕ) * ν ^ (10:ℕ) - 45992480 * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 281368852 * s ^ (11:ℕ) * ν ^ (14:ℕ) - 508717400 * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 184830228 * s ^ (7:ℕ) * ν ^ (18:ℕ) + 794588400 * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 417944448 * s ^ (3:ℕ) * ν ^ (22:ℕ) + 78382080 * s * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr17 (e s ν : ℝ) : ℝ :=
  -(3456 * e ^ (7:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)) - 279936 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 7057152 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 79494912 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 432044928 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 1084675968 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 1157566464 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 432221184 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 6912 * e ^ (6:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)
  - 647712 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) - 17208864 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 199399104 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 1102291776 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 2790154656 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 2975138208 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 1090758528 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 13685760 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 3456 * e ^ (5:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ)
  - 473472 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) - 13667328 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 160867584 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 854432640 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 1843733376 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 1041760512 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 636129792 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 421479936 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 119439360 * e ^ (5:ℕ) * s * ν ^ (20:ℕ)
  - 116064 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) - 3862944 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 44707968 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 192863808 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 64966752 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 1112334048 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 1627827264 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 380968704 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 221460480 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 10368 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ)
  - 467712 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ) - 7274880 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 41531904 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ) - 9804672 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 611345664 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 1882371456 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 2297567232 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 1240510464 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 238878720 * e ^ (3:ℕ) * s * ν ^ (22:ℕ)
  - 158400 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) - 4816224 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 47068704 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 128132928 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 413229312 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 2364906528 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 3147077088 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 1243050624 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 38071296 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) - 6912 * e * s ^ (19:ℕ) * ν ^ (6:ℕ)
  + 2304 * e * s ^ (17:ℕ) * ν ^ (8:ℕ) + 6112512 * e * s ^ (15:ℕ) * ν ^ (10:ℕ)
  + 112278528 * e * s ^ (13:ℕ) * ν ^ (12:ℕ) + 765133056 * e * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 2023034112 * e * s ^ (9:ℕ) * ν ^ (16:ℕ) + 1839456000 * e * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 503870976 * e * s ^ (5:ℕ) * ν ^ (20:ℕ) + 386809344 * e * s ^ (3:ℕ) * ν ^ (22:ℕ)
  + 358318080 * e * s * ν ^ (24:ℕ) - 49248 * s ^ (18:ℕ) * ν ^ (8:ℕ)
  - 1600992 * s ^ (16:ℕ) * ν ^ (10:ℕ) - 19569600 * s ^ (14:ℕ) * ν ^ (12:ℕ)
  - 134668224 * s ^ (12:ℕ) * ν ^ (14:ℕ) - 624095712 * s ^ (10:ℕ) * ν ^ (16:ℕ)
  - 1537582176 * s ^ (8:ℕ) * ν ^ (18:ℕ) - 1455888384 * s ^ (6:ℕ) * ν ^ (20:ℕ)
  - 228676608 * s ^ (4:ℕ) * ν ^ (22:ℕ) + 197074944 * s ^ (2:ℕ) * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr18 (e s ν : ℝ) : ℝ :=
  17280 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 725760 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 11456640 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) + 86814720 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 336182400 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 681281280 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 737804160 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 406218240 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ) + 89579520 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ)
  + 17280 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) + 725760 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 11456640 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ) + 86814720 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 336182400 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 681281280 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 737804160 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 406218240 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ) + 89579520 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ)
  - 17280 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) - 725760 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 11456640 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 86814720 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 336182400 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 681281280 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 737804160 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 406218240 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ) - 89579520 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ)
  + 17280 * e * s ^ (19:ℕ) * ν ^ (6:ℕ) + 725760 * e * s ^ (17:ℕ) * ν ^ (8:ℕ)
  + 11456640 * e * s ^ (15:ℕ) * ν ^ (10:ℕ) + 86814720 * e * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 336182400 * e * s ^ (11:ℕ) * ν ^ (14:ℕ) + 681281280 * e * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 737804160 * e * s ^ (7:ℕ) * ν ^ (18:ℕ) + 406218240 * e * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 89579520 * e * s ^ (3:ℕ) * ν ^ (22:ℕ) - 34560 * s ^ (18:ℕ) * ν ^ (8:ℕ)
  - 1451520 * s ^ (16:ℕ) * ν ^ (10:ℕ) - 22913280 * s ^ (14:ℕ) * ν ^ (12:ℕ)
  - 173629440 * s ^ (12:ℕ) * ν ^ (14:ℕ) - 672364800 * s ^ (10:ℕ) * ν ^ (16:ℕ)
  - 1362562560 * s ^ (8:ℕ) * ν ^ (18:ℕ) - 1475608320 * s ^ (6:ℕ) * ν ^ (20:ℕ)
  - 812436480 * s ^ (4:ℕ) * ν ^ (22:ℕ) - 179159040 * s ^ (2:ℕ) * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr19 (e s ν : ℝ) : ℝ :=
  -(5760 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ)) - 241920 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 3818880 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) - 28938240 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 112060800 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 227093760 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 245934720 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 135406080 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ) - 29859840 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ)
  - 5760 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) - 241920 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  - 3818880 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ) - 28938240 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 112060800 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 227093760 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 245934720 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 135406080 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ) - 29859840 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ)
  + 2880 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) + 120960 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 1909440 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ) + 14469120 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 56030400 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 113546880 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 122967360 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ) + 67703040 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 14929920 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) - 5760 * e * s ^ (19:ℕ) * ν ^ (6:ℕ)
  - 241920 * e * s ^ (17:ℕ) * ν ^ (8:ℕ) - 3818880 * e * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 28938240 * e * s ^ (13:ℕ) * ν ^ (12:ℕ) - 112060800 * e * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 227093760 * e * s ^ (9:ℕ) * ν ^ (16:ℕ) - 245934720 * e * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 135406080 * e * s ^ (5:ℕ) * ν ^ (20:ℕ) - 29859840 * e * s ^ (3:ℕ) * ν ^ (22:ℕ)
  + 8640 * s ^ (18:ℕ) * ν ^ (8:ℕ) + 362880 * s ^ (16:ℕ) * ν ^ (10:ℕ)
  + 5728320 * s ^ (14:ℕ) * ν ^ (12:ℕ) + 43407360 * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 168091200 * s ^ (10:ℕ) * ν ^ (16:ℕ) + 340640640 * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 368902080 * s ^ (6:ℕ) * ν ^ (20:ℕ) + 203109120 * s ^ (4:ℕ) * ν ^ (22:ℕ)
  + 44789760 * s ^ (2:ℕ) * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr20 (e s ν : ℝ) : ℝ :=
  3456 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 279936 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 7057152 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 79494912 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 432044928 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 1084675968 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 1157566464 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 432221184 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 6912 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)
  + 659808 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) + 17704800 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 205471296 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 1132314048 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 2859017184 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 3055129056 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 1136771712 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) - 3234816 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 3456 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) + 499968 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  + 14644224 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) + 170822016 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 880947072 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 1779277824 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 675221760 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 1113879168 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 614656512 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 119439360 * e ^ (4:ℕ) * s * ν ^ (20:ℕ)
  + 150048 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 4974048 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 54251136 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 194602176 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 196567776 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 2048520096 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 2705139648 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 732112128 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 266250240 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 29952 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ)
  + 1005408 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ) + 9686880 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 7407936 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 308538432 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 1357026336 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 2118180384 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 1862909568 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 1272278016 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) - 477757440 * e ^ (2:ℕ) * s * ν ^ (22:ℕ)
  + 2016 * e * s ^ (18:ℕ) * ν ^ (6:ℕ) - 872640 * e * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 24365664 * e * s ^ (14:ℕ) * ν ^ (10:ℕ) - 241966080 * e * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 1092667104 * e * s ^ (10:ℕ) * ν ^ (14:ℕ) - 2464067520 * e * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 3008290464 * e * s ^ (6:ℕ) * ν ^ (18:ℕ) - 1925285760 * e * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 506870784 * e * s ^ (2:ℕ) * ν ^ (22:ℕ) - 5184 * s ^ (19:ℕ) * ν ^ (6:ℕ)
  - 317664 * s ^ (17:ℕ) * ν ^ (8:ℕ) - 5708448 * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 41381568 * s ^ (13:ℕ) * ν ^ (12:ℕ) - 92840832 * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 280840608 * s ^ (9:ℕ) * ν ^ (16:ℕ) + 1589058144 * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 2497388544 * s ^ (5:ℕ) * ν ^ (20:ℕ) + 1604344320 * s ^ (3:ℕ) * ν ^ (22:ℕ)
  + 358318080 * s * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr21 (e s ν : ℝ) : ℝ :=
  1152 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 93312 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 2352384 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 26498304 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 144014976 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 361558656 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 385855488 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 144073728 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 2304 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)
  + 182592 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) + 4539456 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 50972544 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 278022528 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 700163136 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 745047360 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 272809728 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) - 3483648 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 1152 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) + 30528 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 259200 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 14025024 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 161926272 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 850395456 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 2136737664 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 2540507328 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 1344854016 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 238878720 * e ^ (4:ℕ) * s * ν ^ (20:ℕ)
  - 93888 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) - 3745728 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 56232576 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 409193856 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 1549185984 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 3106931904 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 3316983552 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 1775872512 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 373248000 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 35136 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ)
  - 1190880 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ) - 12941856 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 33566400 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 270002304 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 1891620000 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 4489799904 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 5199621120 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 3026294784 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 716636160 * e ^ (2:ℕ) * s * ν ^ (22:ℕ)
  + 18720 * e * s ^ (18:ℕ) * ν ^ (6:ℕ) + 997344 * e * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 18693504 * e * s ^ (14:ℕ) * ν ^ (10:ℕ) + 153517248 * e * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 580297248 * e * s ^ (10:ℕ) * ν ^ (14:ℕ) + 1109439072 * e * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 1287611712 * e * s ^ (6:ℕ) * ν ^ (18:ℕ) + 905838336 * e * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 283170816 * e * s ^ (2:ℕ) * ν ^ (22:ℕ) - 11232 * s ^ (19:ℕ) * ν ^ (6:ℕ)
  - 319104 * s ^ (17:ℕ) * ν ^ (8:ℕ) - 2625696 * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 1389888 * s ^ (13:ℕ) * ν ^ (12:ℕ) + 77165280 * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 416613888 * s ^ (9:ℕ) * ν ^ (16:ℕ) + 938660256 * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 929479104 * s ^ (5:ℕ) * ν ^ (20:ℕ) + 331195392 * s ^ (3:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr22 (e s ν : ℝ) : ℝ :=
  11520 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 483840 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 7637760 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) + 57876480 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 224121600 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 454187520 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 491869440 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 270812160 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ) + 59719680 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ)
  + 11520 * e ^ (3:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) + 483840 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 7637760 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ) + 57876480 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 224121600 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 454187520 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 491869440 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 270812160 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ) + 59719680 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ)
  - 14400 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) - 604800 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 9547200 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ) - 72345600 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 280152000 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 567734400 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 614836800 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 338515200 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ) - 74649600 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ)
  + 11520 * e * s ^ (19:ℕ) * ν ^ (6:ℕ) + 483840 * e * s ^ (17:ℕ) * ν ^ (8:ℕ)
  + 7637760 * e * s ^ (15:ℕ) * ν ^ (10:ℕ) + 57876480 * e * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 224121600 * e * s ^ (11:ℕ) * ν ^ (14:ℕ) + 454187520 * e * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 491869440 * e * s ^ (7:ℕ) * ν ^ (18:ℕ) + 270812160 * e * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 59719680 * e * s ^ (3:ℕ) * ν ^ (22:ℕ) - 25920 * s ^ (18:ℕ) * ν ^ (8:ℕ)
  - 1088640 * s ^ (16:ℕ) * ν ^ (10:ℕ) - 17184960 * s ^ (14:ℕ) * ν ^ (12:ℕ)
  - 130222080 * s ^ (12:ℕ) * ν ^ (14:ℕ) - 504273600 * s ^ (10:ℕ) * ν ^ (16:ℕ)
  - 1021921920 * s ^ (8:ℕ) * ν ^ (18:ℕ) - 1106706240 * s ^ (6:ℕ) * ν ^ (20:ℕ)
  - 609327360 * s ^ (4:ℕ) * ν ^ (22:ℕ) - 134369280 * s ^ (2:ℕ) * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr23 (e s ν : ℝ) : ℝ :=
  -(17280 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ)) - 725760 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 11456640 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) - 86814720 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 336182400 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 681281280 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 737804160 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 406218240 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ) - 89579520 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ)
  - 17280 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) - 725760 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  - 11456640 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ) - 86814720 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 336182400 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 681281280 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 737804160 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 406218240 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ) - 89579520 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ)
  + 28800 * e * s ^ (18:ℕ) * ν ^ (6:ℕ) + 1209600 * e * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 19094400 * e * s ^ (14:ℕ) * ν ^ (10:ℕ) + 144691200 * e * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 560304000 * e * s ^ (10:ℕ) * ν ^ (14:ℕ) + 1135468800 * e * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 1229673600 * e * s ^ (6:ℕ) * ν ^ (18:ℕ) + 677030400 * e * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 149299200 * e * s ^ (2:ℕ) * ν ^ (22:ℕ) - 5760 * s ^ (19:ℕ) * ν ^ (6:ℕ)
  - 241920 * s ^ (17:ℕ) * ν ^ (8:ℕ) - 3818880 * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 28938240 * s ^ (13:ℕ) * ν ^ (12:ℕ) - 112060800 * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 227093760 * s ^ (9:ℕ) * ν ^ (16:ℕ) - 245934720 * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 135406080 * s ^ (5:ℕ) * ν ^ (20:ℕ) - 29859840 * s ^ (3:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr25 (e s ν : ℝ) : ℝ :=
  76872 * e ^ (8:ℕ) * s ^ (16:ℕ) + 3065352 * e ^ (8:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 42215664 * e ^ (8:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 238961424 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 515858856 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 406995816 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 586420128 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 853867008 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 358318080 * e ^ (8:ℕ) * ν ^ (16:ℕ)
  + 153744 * e ^ (7:ℕ) * s ^ (17:ℕ) + 6016656 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 77489952 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 354813216 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 186507984 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 1550835120 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 1457205120 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 735982848 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 739031040 * e ^ (7:ℕ) * s * ν ^ (16:ℕ)
  + 76872 * e ^ (6:ℕ) * s ^ (18:ℕ) + 2731222 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  + 23589230 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) - 77977964 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 1602812060 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 5361679138 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 5706467258 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 2130313320 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 804173184 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 522547200 * e ^ (6:ℕ) * ν ^ (18:ℕ)
  - 95500 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) - 7010924 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 124405768 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  - 745448536 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 1251829724 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 1123623044 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 3820130352 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 2058950016 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 13685760 * e ^ (5:ℕ) * s * ν ^ (18:ℕ)
  + 124582 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 4374748 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 55104074 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 300630144 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 681552154 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 894291308 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 1586613302 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 398659320 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 1412214912 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 686776320 * e ^ (4:ℕ) * ν ^ (20:ℕ)
  - 376904 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) - 17979400 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 278318000 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 1690721552 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 3798002728 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 2395871336 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 674153568 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 1716256512 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 1069977600 * e ^ (3:ℕ) * s * ν ^ (20:ℕ)
  + 46772 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 1558262 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 31899274 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 412840644 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 2554189256 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 6777865726 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 7301725018 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 2880301608 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 378794880 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 194088960 * e ^ (2:ℕ) * ν ^ (22:ℕ)
  - 127660 * e * s ^ (17:ℕ) * ν ^ (6:ℕ) - 4951820 * e * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 76422280 * e * s ^ (13:ℕ) * ν ^ (10:ℕ) - 590459800 * e * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 2359665020 * e * s ^ (9:ℕ) * ν ^ (14:ℕ) - 5070329500 * e * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 5951489040 * e * s ^ (5:ℕ) * ν ^ (18:ℕ) - 3039223680 * e * s ^ (3:ℕ) * ν ^ (20:ℕ)
  - 317260800 * e * s * ν ^ (22:ℕ) - 938 * s ^ (18:ℕ) * ν ^ (6:ℕ)
  - 162136 * s ^ (16:ℕ) * ν ^ (8:ℕ) - 2680922 * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 7983128 * s ^ (12:ℕ) * ν ^ (12:ℕ) + 30863618 * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 6036424 * s ^ (8:ℕ) * ν ^ (16:ℕ) - 398351358 * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 235091160 * s ^ (4:ℕ) * ν ^ (20:ℕ) + 132969600 * s ^ (2:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr26 (e s ν : ℝ) : ℝ :=
  -(1152 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)) - 93312 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 2352384 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 26498304 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 144014976 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 361558656 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 385855488 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 144073728 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 1152 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)
  - 140256 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) - 4023648 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 48220992 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 270621504 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 689175648 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 735855840 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 268735104 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) + 4230144 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 23040 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) - 659520 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 5371200 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) + 1756800 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 191018880 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 737184960 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 1050840000 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 617621760 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 119439360 * e ^ (3:ℕ) * s * ν ^ (20:ℕ)
  + 2592 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 69696 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 550368 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) - 430848 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 22595616 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ) - 80678592 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 84457440 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ) - 12272256 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 13188096 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 21888 * e * s ^ (17:ℕ) * ν ^ (6:ℕ)
  - 566208 * e * s ^ (15:ℕ) * ν ^ (8:ℕ) - 3018816 * e * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 28255104 * e * s ^ (11:ℕ) * ν ^ (12:ℕ) + 335033856 * e * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 1098743616 * e * s ^ (7:ℕ) * ν ^ (16:ℕ) + 1436695488 * e * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 761695488 * e * s ^ (3:ℕ) * ν ^ (20:ℕ) + 119439360 * e * s * ν ^ (22:ℕ)
  + 3744 * s ^ (18:ℕ) * ν ^ (6:ℕ) + 209952 * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 4574016 * s ^ (14:ℕ) * ν ^ (10:ℕ) + 47790144 * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 248025888 * s ^ (10:ℕ) * ν ^ (14:ℕ) + 608497056 * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 651398400 * s ^ (6:ℕ) * ν ^ (18:ℕ) + 256462848 * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 8957952 * s ^ (2:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr27 (e s ν : ℝ) : ℝ :=
  -(153744 * e ^ (7:ℕ) * s ^ (16:ℕ)) - 6130704 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 84431328 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 477922848 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 1031717712 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 813991632 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 1172840256 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 1707734016 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 716636160 * e ^ (7:ℕ) * ν ^ (16:ℕ)
  - 307488 * e ^ (6:ℕ) * s ^ (17:ℕ) - 12109344 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 159607488 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 791699520 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) - 936489120 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 1525119072 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 1161046656 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 2119799808 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 1463132160 * e ^ (6:ℕ) * s * ν ^ (16:ℕ)
  - 153744 * e ^ (5:ℕ) * s ^ (18:ℕ) - 5555788 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  - 54726524 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) + 8685080 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 2139811832 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 7561266724 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 7636908884 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 3127619664 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 2254148352 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 1283973120 * e ^ (5:ℕ) * ν ^ (18:ℕ)
  + 228952 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 12686936 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 203072752 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 1141182640 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 1650987320 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 2339400968 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 5467497984 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 1953652608 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 474024960 * e ^ (4:ℕ) * s * ν ^ (18:ℕ)
  - 193900 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) - 7489716 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 106263312 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 697484744 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 2264090316 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 4261976484 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 5554456312 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 3164790816 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 211299840 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 418037760 * e ^ (3:ℕ) * ν ^ (20:ℕ)
  + 565504 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) + 25244000 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 380976640 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 2389233472 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 6315256448 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 7461130336 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 6512370048 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 5008200192 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 1674639360 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  - 19996 * e * s ^ (18:ℕ) * ν ^ (4:ℕ) - 865976 * e * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 20802916 * e * s ^ (14:ℕ) * ν ^ (8:ℕ) - 251118400 * e * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 1258268324 * e * s ^ (10:ℕ) * ν ^ (12:ℕ) - 1883132632 * e * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 1533097380 * e * s ^ (6:ℕ) * ν ^ (16:ℕ) + 4616812368 * e * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 2556147456 * e * s ^ (2:ℕ) * ν ^ (20:ℕ) + 328458240 * e * ν ^ (22:ℕ)
  + 32808 * s ^ (17:ℕ) * ν ^ (6:ℕ) + 1725000 * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 32255760 * s ^ (13:ℕ) * ν ^ (10:ℕ) + 266874384 * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 1042744776 * s ^ (9:ℕ) * ν ^ (14:ℕ) + 2104295592 * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 2371188096 * s ^ (5:ℕ) * ν ^ (18:ℕ) + 1248753024 * s ^ (3:ℕ) * ν ^ (20:ℕ)
  + 175426560 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr28 (e s ν : ℝ) : ℝ :=
  -(864 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)) - 69984 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 1764288 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 19873728 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 108011232 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 271168992 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 289391616 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 108055296 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 864 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)
  - 90432 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) - 2475936 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 29217024 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 163808928 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 417761856 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 444394080 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 158882688 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) + 4727808 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 43200 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) - 1630080 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 23342400 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 157662720 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 521213760 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 880629120 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 840473280 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 464590080 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 119439360 * e ^ (3:ℕ) * s * ν ^ (20:ℕ)
  - 4896 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) - 188928 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 2872224 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) - 21499776 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 83030112 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 168228864 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 182250720 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 100386432 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ) - 22146048 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ)
  - 42336 * e * s ^ (17:ℕ) * ν ^ (6:ℕ) - 1560096 * e * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 21578112 * e * s ^ (13:ℕ) * ν ^ (10:ℕ) - 137788992 * e * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 413202528 * e * s ^ (9:ℕ) * ν ^ (14:ℕ) - 609460128 * e * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 551081664 * e * s ^ (5:ℕ) * ν ^ (18:ℕ) - 356534784 * e * s ^ (3:ℕ) * ν ^ (20:ℕ)
  - 119439360 * e * s * ν ^ (22:ℕ) - 4032 * s ^ (18:ℕ) * ν ^ (6:ℕ)
  - 98496 * s ^ (16:ℕ) * ν ^ (8:ℕ) - 396288 * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 7717248 * s ^ (12:ℕ) * ν ^ (12:ℕ) + 80778816 * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 249532992 * s ^ (8:ℕ) * ν ^ (16:ℕ) + 262143360 * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 58496256 * s ^ (4:ℕ) * ν ^ (20:ℕ) - 26873856 * s ^ (2:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr29 (e s ν : ℝ) : ℝ :=
  2880 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 120960 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 1909440 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) + 14469120 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 56030400 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 113546880 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 122967360 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ) + 67703040 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 14929920 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 2880 * s ^ (18:ℕ) * ν ^ (6:ℕ)
  + 120960 * s ^ (16:ℕ) * ν ^ (8:ℕ) + 1909440 * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 14469120 * s ^ (12:ℕ) * ν ^ (12:ℕ) + 56030400 * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 113546880 * s ^ (8:ℕ) * ν ^ (16:ℕ) + 122967360 * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 67703040 * s ^ (4:ℕ) * ν ^ (20:ℕ) + 14929920 * s ^ (2:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr30 (e s ν : ℝ) : ℝ :=
  1152 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 93312 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 2352384 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 26498304 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 144014976 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 361558656 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 385855488 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 144073728 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 1152 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)
  + 144288 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) + 4188960 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 50245056 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 280628928 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 712129824 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 762519456 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 284072832 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) - 746496 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 26496 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) + 778176 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 6219072 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) - 4998528 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 240072192 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 891300672 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 1228430016 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 686174976 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 119439360 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  + 14112 * e * s ^ (18:ℕ) * ν ^ (4:ℕ) + 540288 * e * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 7299360 * e * s ^ (14:ℕ) * ν ^ (8:ℕ) + 44919936 * e * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 136158048 * e * s ^ (10:ℕ) * ν ^ (12:ℕ) + 219982464 * e * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 226836576 * e * s ^ (6:ℕ) * ν ^ (16:ℕ) + 153885312 * e * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 49019904 * e * s ^ (2:ℕ) * ν ^ (20:ℕ) + 864 * s ^ (17:ℕ) * ν ^ (6:ℕ)
  - 146016 * s ^ (15:ℕ) * ν ^ (8:ℕ) - 4735872 * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 54355392 * s ^ (11:ℕ) * ν ^ (12:ℕ) - 289135008 * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 739039968 * s ^ (7:ℕ) * ν ^ (16:ℕ) - 924738624 * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 544506624 * s ^ (3:ℕ) * ν ^ (20:ℕ) - 119439360 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr31 (e s ν : ℝ) : ℝ :=
  76872 * e ^ (6:ℕ) * s ^ (16:ℕ) + 3065352 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 42215664 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 238961424 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 515858856 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 406995816 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 586420128 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 853867008 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 358318080 * e ^ (6:ℕ) * ν ^ (16:ℕ)
  + 153744 * e ^ (5:ℕ) * s ^ (17:ℕ) + 6092688 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 82117536 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 436886304 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 749981136 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) + 25716048 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 296158464 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 1383816960 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 724101120 * e ^ (5:ℕ) * s * ν ^ (16:ℕ)
  + 76872 * e ^ (4:ℕ) * s ^ (18:ℕ) + 2839246 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  + 31564070 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) + 73511716 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 521716268 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 2201834890 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 1997766242 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 956641032 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 1295989632 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 701706240 * e ^ (4:ℕ) * ν ^ (18:ℕ)
  - 104092 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) - 4860476 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 72543112 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 406203640 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 685388780 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 292853108 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 852016464 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 121243392 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 333434880 * e ^ (3:ℕ) * s * ν ^ (18:ℕ)
  + 83998 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 3448946 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 49794376 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 309258196 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 825417038 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 942579850 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 650541804 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 298315728 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) - 61814016 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 89579520 * e ^ (2:ℕ) * ν ^ (20:ℕ) - 215532 * e * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 9823788 * e * s ^ (15:ℕ) * ν ^ (6:ℕ) - 153263016 * e * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 1022988888 * e * s ^ (11:ℕ) * ν ^ (10:ℕ) - 3081588732 * e * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 4633489980 * e * s ^ (7:ℕ) * ν ^ (14:ℕ) - 4641983280 * e * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 3148844544 * e * s ^ (3:ℕ) * ν ^ (18:ℕ) - 938096640 * e * s * ν ^ (20:ℕ)
  + 26994 * s ^ (18:ℕ) * ν ^ (4:ℕ) + 916296 * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 11730162 * s ^ (14:ℕ) * ν ^ (8:ℕ) + 75481176 * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 248988534 * s ^ (10:ℕ) * ν ^ (12:ℕ) + 299343720 * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 180201690 * s ^ (6:ℕ) * ν ^ (16:ℕ) - 461240712 * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 151113600 * s ^ (2:ℕ) * ν ^ (20:ℕ) + 14929920 * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr33 (e s ν : ℝ) : ℝ :=
  1728 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 139968 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 3528576 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 39747456 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 216022464 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 542337984 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 578783232 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 216110592 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 1728 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)
  + 186912 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) + 5199840 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 61470144 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 342628992 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 869954976 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 928783584 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 340771968 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) - 4230144 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 98784 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) + 3618144 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 48869568 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 303023808 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 888520032 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 1290550752 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 1143184896 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 722359296 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 238878720 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  - 1152 * e * s ^ (18:ℕ) * ν ^ (4:ℕ) - 230688 * e * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 6706080 * e * s ^ (14:ℕ) * ν ^ (8:ℕ) - 77420736 * e * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 415654848 * e * s ^ (10:ℕ) * ν ^ (12:ℕ) - 1031112864 * e * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 1111949856 * e * s ^ (6:ℕ) * ν ^ (16:ℕ) - 444707712 * e * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 19160064 * e * s ^ (2:ℕ) * ν ^ (20:ℕ) + 13536 * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 710496 * s ^ (15:ℕ) * ν ^ (8:ℕ) + 12756672 * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 104617152 * s ^ (11:ℕ) * ν ^ (12:ℕ) + 424077408 * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 881162208 * s ^ (7:ℕ) * ν ^ (16:ℕ) + 968385024 * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 538182144 * s ^ (3:ℕ) * ν ^ (20:ℕ) + 119439360 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr34 (e s ν : ℝ) : ℝ :=
  1152 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 93312 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 2352384 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 26498304 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 144014976 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 361558656 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 385855488 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 144073728 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 1152 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)
  + 87264 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) + 2104416 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 23462208 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 129003840 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 327127392 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 345860064 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 121067136 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) - 5225472 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 36000 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) - 1447200 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 21395520 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 152700480 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 573829920 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 1150907040 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 1212019200 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 621665280 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 119439360 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  - 20160 * e * s ^ (18:ℕ) * ν ^ (4:ℕ) - 685152 * e * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 8170272 * e * s ^ (14:ℕ) * ν ^ (8:ℕ) - 41995584 * e * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 91563264 * e * s ^ (10:ℕ) * ν ^ (12:ℕ) - 80215776 * e * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 68848416 * e * s ^ (6:ℕ) * ν ^ (16:ℕ) - 97711488 * e * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 52005888 * e * s ^ (2:ℕ) * ν ^ (20:ℕ) + 10656 * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 292896 * s ^ (15:ℕ) * ν ^ (8:ℕ) + 1415232 * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 16049088 * s ^ (11:ℕ) * ν ^ (12:ℕ) - 162443232 * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 480585312 * s ^ (7:ℕ) * ν ^ (16:ℕ) - 543430656 * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 208106496 * s ^ (3:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr35 (e s ν : ℝ) : ℝ :=
  -(5760 * e * s ^ (18:ℕ) * ν ^ (4:ℕ)) - 241920 * e * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 3818880 * e * s ^ (14:ℕ) * ν ^ (8:ℕ) - 28938240 * e * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 112060800 * e * s ^ (10:ℕ) * ν ^ (12:ℕ) - 227093760 * e * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 245934720 * e * s ^ (6:ℕ) * ν ^ (16:ℕ) - 135406080 * e * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 29859840 * e * s ^ (2:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr36 (e s ν : ℝ) : ℝ :=
  2880 * e * s ^ (18:ℕ) * ν ^ (4:ℕ) + 120960 * e * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 1909440 * e * s ^ (14:ℕ) * ν ^ (8:ℕ) + 14469120 * e * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 56030400 * e * s ^ (10:ℕ) * ν ^ (12:ℕ) + 113546880 * e * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 122967360 * e * s ^ (6:ℕ) * ν ^ (16:ℕ) + 67703040 * e * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 14929920 * e * s ^ (2:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr37 (e s ν : ℝ) : ℝ :=
  -(864 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)) - 69984 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 1764288 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 19873728 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 108011232 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 271168992 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 289391616 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 108055296 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 864 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)
  - 96480 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) - 2723904 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 32253120 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 178820064 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 452193120 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 484389504 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 181889280 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) - 497664 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 50400 * e * s ^ (17:ℕ) * ν ^ (4:ℕ) - 1870560 * e * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 25283520 * e * s ^ (13:ℕ) * ν ^ (8:ℕ) - 155908800 * e * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 454554720 * e * s ^ (9:ℕ) * ν ^ (12:ℕ) - 657364320 * e * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 578592000 * e * s ^ (5:ℕ) * ν ^ (16:ℕ) - 362776320 * e * s ^ (3:ℕ) * ν ^ (18:ℕ)
  - 119439360 * e * s * ν ^ (20:ℕ) + 11232 * s ^ (18:ℕ) * ν ^ (4:ℕ)
  + 514656 * s ^ (16:ℕ) * ν ^ (6:ℕ) + 9027648 * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 78017472 * s ^ (12:ℕ) * ν ^ (10:ℕ) + 350635104 * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 793829088 * s ^ (8:ℕ) * ν ^ (14:ℕ) + 849985920 * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 381590784 * s ^ (4:ℕ) * ν ^ (18:ℕ) + 44292096 * s ^ (2:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr38 (e s ν : ℝ) : ℝ :=
  -(1152 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)) - 93312 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 2352384 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 26498304 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 144014976 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 361558656 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 385855488 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 144073728 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 1152 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)
  - 91296 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) - 2269728 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 25486272 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 139011264 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 350081568 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 372523680 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 136404864 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) + 1741824 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 28512 * e * s ^ (17:ℕ) * ν ^ (4:ℕ) + 1203552 * e * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 19209024 * e * s ^ (13:ℕ) * ν ^ (8:ℕ) + 149724864 * e * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 609041376 * e * s ^ (9:ℕ) * ν ^ (12:ℕ) + 1289205216 * e * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 1380601728 * e * s ^ (5:ℕ) * ν ^ (16:ℕ) + 688186368 * e * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 119439360 * e * s * ν ^ (20:ℕ) - 576 * s ^ (18:ℕ) * ν ^ (4:ℕ) - 72288 * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 1812384 * s ^ (14:ℕ) * ν ^ (8:ℕ) - 19066176 * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 96642432 * s ^ (10:ℕ) * ν ^ (12:ℕ) - 232975584 * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 250872480 * s ^ (6:ℕ) * ν ^ (16:ℕ) - 104429952 * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 7216128 * s ^ (2:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr40 (_e s ν : ℝ) : ℝ :=
  2880 * s ^ (18:ℕ) * ν ^ (4:ℕ) + 120960 * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 1909440 * s ^ (14:ℕ) * ν ^ (8:ℕ) + 14469120 * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 56030400 * s ^ (10:ℕ) * ν ^ (12:ℕ) + 113546880 * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 122967360 * s ^ (6:ℕ) * ν ^ (16:ℕ) + 67703040 * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 14929920 * s ^ (2:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr42 (e s ν : ℝ) : ℝ :=
  25624 * e ^ (6:ℕ) * s ^ (16:ℕ) + 1021784 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 14071888 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 79653808 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 171952952 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 135665272 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 195473376 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 284622336 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 119439360 * e ^ (6:ℕ) * ν ^ (16:ℕ)
  + 25624 * e ^ (5:ℕ) * s ^ (17:ℕ) + 977432 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 11372464 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 31777840 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 156739720 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) - 783989576 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 827322048 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) - 93280896 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 128148480 * e ^ (5:ℕ) * s * ν ^ (16:ℕ) - 47956 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  - 3081044 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) - 55619608 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 385421224 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 1094978756 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 1259447620 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 512378640 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 44934912 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  - 29859840 * e ^ (4:ℕ) * ν ^ (18:ℕ) + 34832 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)
  + 1176400 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) + 14906720 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 90109856 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ) + 270429904 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 492362768 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 743189184 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 589234176 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 144322560 * e ^ (3:ℕ) * s * ν ^ (18:ℕ)
  - 85520 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) - 4236112 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 68079584 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 438400928 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 1133639632 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 1135754768 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 590624064 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 363336192 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 149299200 * e ^ (2:ℕ) * ν ^ (20:ℕ)
  + 9208 * e * s ^ (17:ℕ) * ν ^ (4:ℕ) + 198968 * e * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 3534256 * e * s ^ (13:ℕ) * ν ^ (8:ℕ) + 58332016 * e * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 427169624 * e * s ^ (9:ℕ) * ν ^ (12:ℕ) + 1276352344 * e * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 1570511232 * e * s ^ (5:ℕ) * ν ^ (16:ℕ) + 682515072 * e * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 16174080 * e * s * ν ^ (20:ℕ) - 11940 * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 133284 * s ^ (14:ℕ) * ν ^ (8:ℕ) + 1611912 * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 26674104 * s ^ (10:ℕ) * ν ^ (12:ℕ) + 133292076 * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 259358124 * s ^ (6:ℕ) * ν ^ (16:ℕ) + 117227952 * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 33778944 * s ^ (2:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr43 (e s ν : ℝ) : ℝ :=
  -(288 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)) - 23328 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 588096 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 6624576 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 36003744 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ) - 90389664 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 96463872 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ) - 36018432 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ)
  - 11232 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) - 397152 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 5177664 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ) - 30400704 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 79034976 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ) - 84167136 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 29248128 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) + 1492992 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 288 * e * s ^ (17:ℕ) * ν ^ (4:ℕ) - 23328 * e * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 588096 * e * s ^ (13:ℕ) * ν ^ (8:ℕ) - 6624576 * e * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 36003744 * e * s ^ (9:ℕ) * ν ^ (12:ℕ) - 90389664 * e * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 96463872 * e * s ^ (5:ℕ) * ν ^ (16:ℕ) - 36018432 * e * s ^ (3:ℕ) * ν ^ (18:ℕ)
  - 11232 * s ^ (16:ℕ) * ν ^ (6:ℕ) - 397152 * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 5177664 * s ^ (12:ℕ) * ν ^ (10:ℕ) - 30400704 * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 79034976 * s ^ (8:ℕ) * ν ^ (14:ℕ) - 84167136 * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 29248128 * s ^ (4:ℕ) * ν ^ (18:ℕ) + 1492992 * s ^ (2:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr44 (e s ν : ℝ) : ℝ :=
  -(76872 * e ^ (5:ℕ) * s ^ (16:ℕ)) - 3065352 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 42215664 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 238961424 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 515858856 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) - 406995816 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 586420128 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 853867008 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 358318080 * e ^ (5:ℕ) * ν ^ (16:ℕ)
  - 76872 * e ^ (4:ℕ) * s ^ (17:ℕ) - 2970312 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 36431184 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 136370064 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 188482584 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 1563693144 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 1605284352 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 44074368 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 376980480 * e ^ (4:ℕ) * s * ν ^ (16:ℕ)
  + 142552 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 7996280 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 136369360 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 912735856 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 2491042424 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 2733349528 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 1314882144 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 527233536 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 238878720 * e ^ (3:ℕ) * ν ^ (18:ℕ)
  - 68660 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) - 2544916 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 36708632 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 265673384 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 1018831396 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 2179327364 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 2709523152 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 1598766336 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 281180160 * e ^ (2:ℕ) * s * ν ^ (18:ℕ)
  + 120640 * e * s ^ (16:ℕ) * ν ^ (4:ℕ) + 5189600 * e * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 74358400 * e * s ^ (12:ℕ) * ν ^ (8:ℕ) + 421729600 * e * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 846729920 * e * s ^ (8:ℕ) * ν ^ (12:ℕ) + 277466080 * e * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 254977920 * e * s ^ (4:ℕ) * ν ^ (16:ℕ) + 81285120 * e * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 119439360 * e * ν ^ (20:ℕ) - 2156 * s ^ (17:ℕ) * ν ^ (4:ℕ) - 129868 * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 3833096 * s ^ (13:ℕ) * ν ^ (8:ℕ) - 52603160 * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 321425980 * s ^ (9:ℕ) * ν ^ (12:ℕ) - 871296476 * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 1027142928 * s ^ (5:ℕ) * ν ^ (16:ℕ) - 452013696 * s ^ (3:ℕ) * ν ^ (18:ℕ)
  - 23639040 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr45 (e s ν : ℝ) : ℝ :=
  576 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 46656 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 1176192 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 13249152 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 72007488 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ) + 180779328 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 192927744 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ) + 72036864 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 24480 * e * s ^ (16:ℕ) * ν ^ (4:ℕ) + 876960 * e * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 11367360 * e * s ^ (12:ℕ) * ν ^ (8:ℕ) + 65805120 * e * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 169547040 * e * s ^ (8:ℕ) * ν ^ (12:ℕ) + 181666080 * e * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 66165120 * e * s ^ (4:ℕ) * ν ^ (16:ℕ) - 1244160 * e * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 2016 * s ^ (17:ℕ) * ν ^ (4:ℕ) + 62496 * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 669312 * s ^ (13:ℕ) * ν ^ (8:ℕ) + 3108672 * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 6920928 * s ^ (9:ℕ) * ν ^ (12:ℕ) + 7908768 * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 4503744 * s ^ (5:ℕ) * ν ^ (16:ℕ) + 1016064 * s ^ (3:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr46 (e s ν : ℝ) : ℝ :=
  76872 * e ^ (4:ℕ) * s ^ (16:ℕ) + 3065352 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 42215664 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 238961424 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 515858856 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 406995816 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 586420128 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 853867008 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 358318080 * e ^ (4:ℕ) * ν ^ (16:ℕ)
  + 76872 * e ^ (3:ℕ) * s ^ (17:ℕ) + 3008328 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 38744976 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 177406608 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 93253992 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) - 775417560 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 728602560 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 367991424 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 369515520 * e ^ (3:ℕ) * s * ν ^ (16:ℕ)
  - 126556 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) - 6322652 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 101661064 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 653924536 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 1699395884 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 1755680812 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 1051963056 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 765676800 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 328458240 * e ^ (2:ℕ) * ν ^ (18:ℕ)
  + 47504 * e * s ^ (17:ℕ) * ν ^ (2:ℕ) + 1930384 * e * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 29445248 * e * s ^ (13:ℕ) * ν ^ (6:ℕ) + 214745888 * e * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 801520912 * e * s ^ (9:ℕ) * ν ^ (10:ℕ) + 1631828432 * e * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 1915121376 * e * s ^ (5:ℕ) * ν ^ (14:ℕ) + 1097940096 * e * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 200309760 * e * s * ν ^ (18:ℕ) - 45924 * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 1808868 * s ^ (14:ℕ) * ν ^ (6:ℕ) - 22774776 * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 101784264 * s ^ (10:ℕ) * ν ^ (10:ℕ) - 64072596 * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 430904172 * s ^ (6:ℕ) * ν ^ (14:ℕ) + 680558256 * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 296213760 * s ^ (2:ℕ) * ν ^ (18:ℕ) + 29859840 * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr47 (e s ν : ℝ) : ℝ :=
  288 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 23328 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 588096 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 6624576 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 36003744 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ) + 90389664 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 96463872 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ) + 36018432 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ)
  - 2016 * e * s ^ (16:ℕ) * ν ^ (4:ℕ) - 82656 * e * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 1012032 * e * s ^ (12:ℕ) * ν ^ (8:ℕ) - 5003712 * e * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 11477088 * e * s ^ (8:ℕ) * ν ^ (12:ℕ) - 13331808 * e * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 7668864 * e * s ^ (4:ℕ) * ν ^ (16:ℕ) - 1741824 * e * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 1728 * s ^ (17:ℕ) * ν ^ (4:ℕ) - 39168 * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 81216 * s ^ (13:ℕ) * ν ^ (8:ℕ) + 3515904 * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 29082816 * s ^ (9:ℕ) * ν ^ (12:ℕ) + 82480896 * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 91960128 * s ^ (5:ℕ) * ν ^ (16:ℕ) + 35002368 * s ^ (3:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr48 (e s ν : ℝ) : ℝ :=
  -(288 * e * s ^ (17:ℕ) * ν ^ (2:ℕ)) - 23328 * e * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 588096 * e * s ^ (13:ℕ) * ν ^ (6:ℕ) - 6624576 * e * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 36003744 * e * s ^ (9:ℕ) * ν ^ (10:ℕ) - 90389664 * e * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 96463872 * e * s ^ (5:ℕ) * ν ^ (14:ℕ) - 36018432 * e * s ^ (3:ℕ) * ν ^ (16:ℕ)
  - 13248 * s ^ (16:ℕ) * ν ^ (4:ℕ) - 479808 * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 6189696 * s ^ (12:ℕ) * ν ^ (8:ℕ) - 35404416 * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 90512064 * s ^ (8:ℕ) * ν ^ (12:ℕ) - 97498944 * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 36916992 * s ^ (4:ℕ) * ν ^ (16:ℕ) - 248832 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr49 (e s ν : ℝ) : ℝ :=
  -(25624 * e ^ (3:ℕ) * s ^ (16:ℕ)) - 1021784 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 14071888 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 79653808 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 171952952 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) - 135665272 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 195473376 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 284622336 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 119439360 * e ^ (3:ℕ) * ν ^ (16:ℕ)
  - 25624 * e ^ (2:ℕ) * s ^ (17:ℕ) - 1015448 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 13686256 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 72814384 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 124996856 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) - 4286008 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 49359744 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) - 230636160 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 120683520 * e ^ (2:ℕ) * s * ν ^ (16:ℕ) + 31960 * e * s ^ (16:ℕ) * ν ^ (2:ℕ)
  + 1407416 * e * s ^ (14:ℕ) * ν ^ (4:ℕ) + 20911312 * e * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 126609904 * e * s ^ (10:ℕ) * ν ^ (8:ℕ) + 303332216 * e * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 281778904 * e * s ^ (6:ℕ) * ν ^ (12:ℕ) + 249459552 * e * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 283378176 * e * s ^ (2:ℕ) * ν ^ (16:ℕ) + 119439360 * e * ν ^ (18:ℕ)
  - 13676 * s ^ (17:ℕ) * ν ^ (2:ℕ) - 574540 * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 8414600 * s ^ (13:ℕ) * ν ^ (6:ℕ) - 52861208 * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 147031612 * s ^ (9:ℕ) * ν ^ (10:ℕ) - 207622364 * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 241014672 * s ^ (5:ℕ) * ν ^ (14:ℕ) - 196380288 * s ^ (3:ℕ) * ν ^ (16:ℕ)
  - 60963840 * s * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr50 (e s ν : ℝ) : ℝ :=
  -(576 * e * s ^ (17:ℕ) * ν ^ (2:ℕ)) - 46656 * e * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 1176192 * e * s ^ (13:ℕ) * ν ^ (6:ℕ) - 13249152 * e * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 72007488 * e * s ^ (9:ℕ) * ν ^ (10:ℕ) - 180779328 * e * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 192927744 * e * s ^ (5:ℕ) * ν ^ (14:ℕ) - 72036864 * e * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 2016 * s ^ (16:ℕ) * ν ^ (4:ℕ) + 82656 * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 1012032 * s ^ (12:ℕ) * ν ^ (8:ℕ) + 5003712 * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 11477088 * s ^ (8:ℕ) * ν ^ (12:ℕ) + 13331808 * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 7668864 * s ^ (4:ℕ) * ν ^ (16:ℕ) + 1741824 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr51 (_e s ν : ℝ) : ℝ :=
  288 * s ^ (17:ℕ) * ν ^ (2:ℕ) + 23328 * s ^ (15:ℕ) * ν ^ (4:ℕ) + 588096 * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 6624576 * s ^ (11:ℕ) * ν ^ (8:ℕ) + 36003744 * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 90389664 * s ^ (7:ℕ) * ν ^ (12:ℕ) + 96463872 * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 36018432 * s ^ (3:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr52 (e s ν : ℝ) : ℝ :=
  3203 * e ^ (4:ℕ) * s ^ (16:ℕ) + 127723 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 1758986 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 9956726 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 21494119 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 16958159 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 24434172 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 35577792 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 14929920 * e ^ (4:ℕ) * ν ^ (16:ℕ) - 6336 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 385632 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 6839424 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 46956096 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) - 131379264 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 146113632 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) - 53986176 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 1244160 * e ^ (3:ℕ) * s * ν ^ (16:ℕ) + 3670 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  + 106694 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) + 1054708 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 3820876 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ) - 561826 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 16831154 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ) + 10166328 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 38496384 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 14929920 * e ^ (2:ℕ) * ν ^ (18:ℕ)
  - 6336 * e * s ^ (15:ℕ) * ν ^ (4:ℕ) - 385632 * e * s ^ (13:ℕ) * ν ^ (6:ℕ)
  - 6839424 * e * s ^ (11:ℕ) * ν ^ (8:ℕ) - 46956096 * e * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 131379264 * e * s ^ (7:ℕ) * ν ^ (12:ℕ) - 146113632 * e * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 53986176 * e * s ^ (3:ℕ) * ν ^ (16:ℕ) + 1244160 * e * s * ν ^ (18:ℕ)
  + 467 * s ^ (16:ℕ) * ν ^ (4:ℕ) - 21029 * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 704278 * s ^ (12:ℕ) * ν ^ (8:ℕ) - 6135850 * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 22055945 * s ^ (8:ℕ) * ν ^ (12:ℕ) - 33789313 * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 14267844 * s ^ (4:ℕ) * ν ^ (16:ℕ) + 2918592 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr53 (e s ν : ℝ) : ℝ :=
  -(12812 * e ^ (3:ℕ) * s ^ (16:ℕ)) - 510892 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 7035944 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 39826904 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 85976476 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) - 67832636 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 97736688 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) - 142311168 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  - 59719680 * e ^ (3:ℕ) * ν ^ (16:ℕ) + 19008 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 1156896 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 20518272 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 140868288 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) + 394137792 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 438340896 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 161958528 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 3732480 * e ^ (2:ℕ) * s * ν ^ (16:ℕ)
  - 7340 * e * s ^ (16:ℕ) * ν ^ (2:ℕ) - 213388 * e * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 2109416 * e * s ^ (12:ℕ) * ν ^ (6:ℕ) - 7641752 * e * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 1123652 * e * s ^ (8:ℕ) * ν ^ (10:ℕ) + 33662308 * e * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 20332656 * e * s ^ (4:ℕ) * ν ^ (14:ℕ) - 76992768 * e * s ^ (2:ℕ) * ν ^ (16:ℕ)
  - 29859840 * e * ν ^ (18:ℕ) + 6336 * s ^ (15:ℕ) * ν ^ (4:ℕ) + 385632 * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 6839424 * s ^ (11:ℕ) * ν ^ (8:ℕ) + 46956096 * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 131379264 * s ^ (7:ℕ) * ν ^ (12:ℕ) + 146113632 * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 53986176 * s ^ (3:ℕ) * ν ^ (16:ℕ) - 1244160 * s * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr54 (e s ν : ℝ) : ℝ :=
  19218 * e ^ (2:ℕ) * s ^ (16:ℕ) + 766338 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 10553916 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 59740356 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 128964714 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 101748954 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 146605032 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 213466752 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 89579520 * e ^ (2:ℕ) * ν ^ (16:ℕ)
  - 19008 * e * s ^ (15:ℕ) * ν ^ (2:ℕ) - 1156896 * e * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 20518272 * e * s ^ (11:ℕ) * ν ^ (6:ℕ) - 140868288 * e * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 394137792 * e * s ^ (7:ℕ) * ν ^ (10:ℕ) - 438340896 * e * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 161958528 * e * s ^ (3:ℕ) * ν ^ (14:ℕ) + 3732480 * e * s * ν ^ (16:ℕ)
  + 3670 * s ^ (16:ℕ) * ν ^ (2:ℕ) + 106694 * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 1054708 * s ^ (12:ℕ) * ν ^ (6:ℕ) + 3820876 * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 561826 * s ^ (8:ℕ) * ν ^ (10:ℕ) - 16831154 * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 10166328 * s ^ (4:ℕ) * ν ^ (14:ℕ) + 38496384 * s ^ (2:ℕ) * ν ^ (16:ℕ) + 14929920 * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr55 (e s ν : ℝ) : ℝ :=
  -(12812 * e * s ^ (16:ℕ)) - 510892 * e * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 7035944 * e * s ^ (12:ℕ) * ν ^ (4:ℕ) - 39826904 * e * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 85976476 * e * s ^ (8:ℕ) * ν ^ (8:ℕ) - 67832636 * e * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 97736688 * e * s ^ (4:ℕ) * ν ^ (12:ℕ) - 142311168 * e * s ^ (2:ℕ) * ν ^ (14:ℕ)
  - 59719680 * e * ν ^ (16:ℕ) + 6336 * s ^ (15:ℕ) * ν ^ (2:ℕ) + 385632 * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 6839424 * s ^ (11:ℕ) * ν ^ (6:ℕ) + 46956096 * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 131379264 * s ^ (7:ℕ) * ν ^ (10:ℕ) + 146113632 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 53986176 * s ^ (3:ℕ) * ν ^ (14:ℕ) - 1244160 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pHr56 (_e s ν : ℝ) : ℝ :=
  3203 * s ^ (16:ℕ) + 127723 * s ^ (14:ℕ) * ν ^ (2:ℕ) + 1758986 * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 9956726 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 21494119 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 16958159 * s ^ (6:ℕ) * ν ^ (10:ℕ) + 24434172 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 35577792 * s ^ (2:ℕ) * ν ^ (14:ℕ) + 14929920 * ν ^ (16:ℕ)
/-- Real part of the numerator of `H`. -/
def qHR (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℝ :=
  pHr0 e s ν * k ^ (4:ℕ) + pHr1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pHr2 e s ν * w ^ (2:ℕ) * c * β₂ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pHr3 e s ν * w ^ (3:ℕ) * c * α * β * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pHr4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pHr5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pHr6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pHr7 e s ν * w ^ (4:ℕ) * β ^ (4:ℕ) * V ^ (4:ℕ)
  + pHr8 e s ν * w ^ (4:ℕ) * c * β ^ (2:ℕ) * β₂ * V ^ (4:ℕ)
  + pHr9 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β₂ ^ (2:ℕ) * V ^ (4:ℕ)
  + pHr10 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (4:ℕ)
  + pHr11 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pHr12 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pHr13 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pHr14 e s ν * w ^ (5:ℕ) * c * α * β ^ (3:ℕ) * V ^ (4:ℕ)
  + pHr15 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * α₂ * V ^ (4:ℕ)
  + pHr16 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (3:ℕ) * γ * V ^ (4:ℕ)
  + pHr17 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * β₂ * V ^ (4:ℕ)
  + pHr18 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α₂ * β₂ * V ^ (4:ℕ)
  + pHr19 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * α₃ * V ^ (4:ℕ)
  + pHr20 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ * β₂ * V ^ (4:ℕ)
  + pHr21 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β ^ (2:ℕ) * γ₂ * V ^ (4:ℕ)
  + pHr22 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * V ^ (4:ℕ)
  + pHr23 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * β₂ * γ₂ * V ^ (4:ℕ)
  + pHr23 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ * V ^ (4:ℕ)
  + pHr25 e s ν * w ^ (6:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (4:ℕ)
  + pHr26 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α * β * α₂ * V ^ (4:ℕ)
  + pHr27 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α * β ^ (2:ℕ) * γ * V ^ (4:ℕ)
  + pHr28 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * β₂ * V ^ (4:ℕ)
  + pHr29 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α₂ ^ (2:ℕ) * V ^ (4:ℕ)
  + pHr30 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * β * γ * α₂ * V ^ (4:ℕ)
  + pHr31 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * β ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ)
  - pHr29 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * α₃ * V ^ (4:ℕ)
  + pHr33 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ * β₂ * V ^ (4:ℕ)
  + pHr34 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * β * γ₂ * V ^ (4:ℕ)
  + pHr35 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * α₂ * γ₂ * V ^ (4:ℕ)
  + pHr36 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ * α₃ * V ^ (4:ℕ)
  + pHr37 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (2:ℕ) * β₂ * V ^ (4:ℕ)
  + pHr38 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * β * γ * γ₂ * V ^ (4:ℕ)
  - pHr36 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ * V ^ (4:ℕ)
  + pHr40 e s ν * w ^ (6:ℕ) * c ^ (6:ℕ) * γ₂ ^ (2:ℕ) * V ^ (4:ℕ)
  + pHr40 e s ν * w ^ (6:ℕ) * c ^ (6:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ)
  + pHr42 e s ν * w ^ (7:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * β * V ^ (4:ℕ)
  + pHr43 e s ν * w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * α₂ * V ^ (4:ℕ)
  + pHr44 e s ν * w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * β * γ * V ^ (4:ℕ)
  + pHr45 e s ν * w ^ (7:ℕ) * c ^ (5:ℕ) * α * γ * α₂ * V ^ (4:ℕ)
  + pHr46 e s ν * w ^ (7:ℕ) * c ^ (5:ℕ) * α * β * γ ^ (2:ℕ) * V ^ (4:ℕ)
  + pHr47 e s ν * w ^ (7:ℕ) * c ^ (5:ℕ) * α ^ (2:ℕ) * γ₂ * V ^ (4:ℕ)
  + pHr48 e s ν * w ^ (7:ℕ) * c ^ (6:ℕ) * γ ^ (2:ℕ) * α₂ * V ^ (4:ℕ)
  + pHr49 e s ν * w ^ (7:ℕ) * c ^ (6:ℕ) * β * γ ^ (3:ℕ) * V ^ (4:ℕ)
  + pHr50 e s ν * w ^ (7:ℕ) * c ^ (6:ℕ) * α * γ * γ₂ * V ^ (4:ℕ)
  + pHr51 e s ν * w ^ (7:ℕ) * c ^ (7:ℕ) * γ ^ (2:ℕ) * γ₂ * V ^ (4:ℕ)
  + pHr52 e s ν * w ^ (8:ℕ) * c ^ (4:ℕ) * α ^ (4:ℕ) * V ^ (4:ℕ)
  + pHr53 e s ν * w ^ (8:ℕ) * c ^ (5:ℕ) * α ^ (3:ℕ) * γ * V ^ (4:ℕ)
  + pHr54 e s ν * w ^ (8:ℕ) * c ^ (6:ℕ) * α ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ)
  + pHr55 e s ν * w ^ (8:ℕ) * c ^ (7:ℕ) * α * γ ^ (3:ℕ) * V ^ (4:ℕ)
  + pHr56 e s ν * w ^ (8:ℕ) * c ^ (8:ℕ) * γ ^ (4:ℕ) * V ^ (4:ℕ)
/-- Imaginary part of the numerator of `H`. -/
def qHI (_w _c _e _s _ν _α _β _γ _α₂ _β₂ _γ₂ _α₃ _k _V : ℝ) : ℝ :=
  0
/-- Denominator of `H`. -/
def qHD (_w _c _e s ν : ℝ) : ℝ := 14929920 * ν ^ (14:ℕ) * s ^ (2:ℕ) * (fS1 s ν) ^ (5:ℕ) * (fS4 s ν)
    ^ (3:ℕ) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] theorem iHc0 (e s ν : ℝ) :
    (pHr0 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r0 e s ν
      + 2160 * ν ^ (8:ℕ) * s * (fS4 s ν) * (fS16 s ν) * pT3r0 e s ν) := by
  simp only [fS16, fS4, fS9, pHr0, pT1r0, pT3r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] theorem iHc1 (e s ν : ℝ) :
    (pHr1 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r1 e s ν
      - 2880 * ν ^ (6:ℕ) * s ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pT2r0 e s ν
      + 2160 * ν ^ (8:ℕ) * s * (fS4 s ν) * (fS16 s ν) * pT3r1 e s ν - 2 * s * pT4r0 e s ν) := by
  simp only [fS16, fS4, fS9, pHr1, pT1r1, pT2r0, pT3r1, pT4r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] theorem iHc2 (e s ν : ℝ) :
    (pHr2 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r2 e s ν
      + 2160 * ν ^ (8:ℕ) * s * (fS4 s ν) * (fS16 s ν) * pT3r2 e s ν) := by
  simp only [fS16, fS4, fS9, pHr2, pT1r2, pT3r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] theorem iHc3 (e s ν : ℝ) :
    (pHr3 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r3 e s ν
      - 2880 * ν ^ (6:ℕ) * s ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pT2r1 e s ν
      + 2160 * ν ^ (8:ℕ) * s * (fS4 s ν) * (fS16 s ν) * pT3r3 e s ν - 2 * s * pT4r1 e s ν) := by
  simp only [fS16, fS4, fS9, pHr3, pT1r3, pT2r1, pT3r3, pT4r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] theorem iHc4 (e s ν : ℝ) :
    (pHr4 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r4 e s ν
      + 2160 * ν ^ (8:ℕ) * s * (fS4 s ν) * (fS16 s ν) * pT3r4 e s ν) := by
  simp only [fS16, fS4, fS9, pHr4, pT1r4, pT3r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] theorem iHc5 (e s ν : ℝ) :
    (pHr5 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r5 e s ν
      - 2880 * ν ^ (6:ℕ) * s ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pT2r2 e s ν
      + 2160 * ν ^ (8:ℕ) * s * (fS4 s ν) * (fS16 s ν) * pT3r5 e s ν - 2 * s * pT4r2 e s ν) := by
  simp only [fS16, fS4, fS9, pHr5, pT1r5, pT2r2, pT3r5, pT4r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] theorem iHc6 (e s ν : ℝ) :
    (pHr6 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r6 e s ν
      + 2160 * ν ^ (8:ℕ) * s * (fS4 s ν) * (fS16 s ν) * pT3r6 e s ν) := by
  simp only [fS16, fS4, fS9, pHr6, pT1r6, pT3r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] theorem iHc7 (e s ν : ℝ) :
    (pHr7 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r7 e s ν - 2 * s * pT4r3 e s ν) := by
  simp only [fS16, fS4, fS9, pHr7, pT1r7, pT4r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] theorem iHc8 (e s ν : ℝ) :
    (pHr8 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r8 e s ν - 2 * s * pT4r4 e s ν) := by
  simp only [fS16, fS4, fS9, pHr8, pT1r8, pT4r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] theorem iHc9 (e s ν : ℝ) :
    (pHr9 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r9 e s ν) := by
  simp only [fS16, fS4, fS9, pHr9, pT1r9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] theorem iHc10 (e s ν : ℝ) :
    (pHr10 e s ν =
      -(2 * s * pT4r5 e s ν)) := by
  simp only [pHr10, pT4r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] theorem iHc11 (e s ν : ℝ) :
    (pHr11 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r10 e s ν
      - 2880 * ν ^ (6:ℕ) * s ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pT2r3 e s ν
      + 2160 * ν ^ (8:ℕ) * s * (fS4 s ν) * (fS16 s ν) * pT3r7 e s ν - 2 * s * pT4r6 e s ν) := by
  simp only [fS16, fS4, fS9, pHr11, pT1r10, pT2r3, pT3r7, pT4r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] theorem iHc12 (e s ν : ℝ) :
    (pHr12 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r11 e s ν
      - 2880 * ν ^ (6:ℕ) * s ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pT2r4 e s ν
      + 2160 * ν ^ (8:ℕ) * s * (fS4 s ν) * (fS16 s ν) * pT3r8 e s ν - 2 * s * pT4r7 e s ν) := by
  simp only [fS16, fS4, fS9, pHr12, pT1r11, pT2r4, pT3r8, pT4r7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] theorem iHc13 (e s ν : ℝ) :
    (pHr13 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r12 e s ν
      - 2880 * ν ^ (6:ℕ) * s ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pT2r5 e s ν
      + 2160 * ν ^ (8:ℕ) * s * (fS4 s ν) * (fS16 s ν) * pT3r9 e s ν - 2 * s * pT4r8 e s ν) := by
  simp only [fS16, fS4, fS9, pHr13, pT1r12, pT2r5, pT3r9, pT4r8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] theorem iHc14 (e s ν : ℝ) :
    (pHr14 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r13 e s ν - 2 * s * pT4r9 e s ν) := by
  simp only [fS16, fS4, fS9, pHr14, pT1r13, pT4r9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] theorem iHc15 (e s ν : ℝ) :
    (pHr15 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r14 e s ν - 2 * s * pT4r10 e s ν) := by
  simp only [fS16, fS4, fS9, pHr15, pT1r14, pT4r10]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] theorem iHc16 (e s ν : ℝ) :
    (pHr16 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r15 e s ν - 2 * s * pT4r11 e s ν) := by
  simp only [fS16, fS4, fS9, pHr16, pT1r15, pT4r11]; ring

end powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

end
