import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoChain06

/-! # The loaded one-axis machine: the chain of `harmG G 2` (7)

Continuation of `OneAxisFieldLoadedHarmonicTwoChain06` (the closed-form chain of
`harmG_two_loaded`, files `…Chain01` to `…Chain18`, in order): the steps from `mb31` on.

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
* `HarmTwoChain.gmb31` — the closed forms of these steps of the composition (one theorem `g…` per
  step, 7 steps in this file, from `mb31` to `mb32_5`).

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
@[tmio M, powerlib_domain] private theorem imb31c26 (e s ν : ℝ) :
    (pmb31r4 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r1 e s ν
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u1r1 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r3 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u4r2 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5r1 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u6r1 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r1 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u10r1 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r3 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12r2 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r4, pmb31u0r1, pmb31u10r1, pmb31u11r3, pmb31u12r2,
      pmb31u1r1, pmb31u3r3, pmb31u4r2, pmb31u5r1, pmb31u6r1, pmb31u9r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] private theorem imb31c27 (e s ν : ℝ) :
    (pmb31r5 e s ν =
      32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r4 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12r3 e s ν) := by
  simp only [fS1, fS9, pmb31r5, pmb31u11r4, pmb31u12r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] private theorem imb31c28 (e s ν : ℝ) :
    (pmb31r6 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r2 e s ν
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u1r2 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r4 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u4r3 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5r2 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u6r2 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r2 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u10r2 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r5 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12r4 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r6, pmb31u0r2, pmb31u10r2, pmb31u11r5, pmb31u12r4,
      pmb31u1r2, pmb31u3r4, pmb31u4r3, pmb31u5r2, pmb31u6r2, pmb31u9r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] private theorem imb31c29 (e s ν : ℝ) :
    (pmb31r7 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r3 e s ν
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u1r3 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r5 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u4r4 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5r3 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r3 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r6 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12r5 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r7, pmb31u0r3, pmb31u11r6, pmb31u12r5, pmb31u1r3, pmb31u3r5,
      pmb31u4r4, pmb31u5r3, pmb31u9r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] private theorem imb31c30 (e s ν : ℝ) :
    (pmb31r8 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r4 e s ν
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u1r4 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r6 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u4r5 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5r4 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u6r3 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r4 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u10r3 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r7 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12r6 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r8, pmb31u0r4, pmb31u10r3, pmb31u11r7, pmb31u12r6,
      pmb31u1r4, pmb31u3r6, pmb31u4r5, pmb31u5r4, pmb31u6r3, pmb31u9r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] private theorem imb31c31 (e s ν : ℝ) :
    (pmb31r9 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r5 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r7 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5r5 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u6r4 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r5 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u10r4 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r8 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12r7 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r9, pmb31u0r5, pmb31u10r4, pmb31u11r8, pmb31u12r7,
      pmb31u3r7, pmb31u5r5, pmb31u6r4, pmb31u9r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] private theorem imb31c32 (e s ν : ℝ) :
    (pmb31r10 e s ν =
      32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r9 e s ν) := by
  simp only [fS1, fS9, pmb31r10, pmb31u11r9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] private theorem imb31c33 (e s ν : ℝ) :
    (pmb31r11 e s ν =
      720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5r6 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u6r5 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r6 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u10r5 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r10 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12r8 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r11, pmb31u10r5, pmb31u11r10, pmb31u12r8, pmb31u5r6,
      pmb31u6r5, pmb31u9r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] private theorem imb31c34 (e s ν : ℝ) :
    (pmb31r12 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r6 e s ν
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u1r5 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r8 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u4r6 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r11 e s ν
      - 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pv12r4 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r12, pmb31u0r6, pmb31u11r11, pmb31u1r5, pmb31u3r8,
      pmb31u4r6, pv12r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] private theorem imb31c35 (e s ν : ℝ) :
    (pmb31r13 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r7 e s ν
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u1r6 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r9 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u4r7 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5r7 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u6r6 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r7 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u10r6 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r12 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12r10 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r13, pmb31u0r7, pmb31u10r6, pmb31u11r12, pmb31u12r10,
      pmb31u1r6, pmb31u3r9, pmb31u4r7, pmb31u5r7, pmb31u6r6, pmb31u9r7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] private theorem imb31c36 (e s ν : ℝ) :
    (pmb31r14 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r8 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r10 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5r8 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r8 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r13 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r14, pmb31u0r8, pmb31u11r13, pmb31u3r10, pmb31u5r8,
      pmb31u9r8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] private theorem imb31c37 (e s ν : ℝ) :
    (pmb31r15 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r9 e s ν
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u1r7 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r11 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u4r8 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5r9 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u6r7 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r9 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u10r7 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r14 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12r11 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r15, pmb31u0r9, pmb31u10r7, pmb31u11r14, pmb31u12r11,
      pmb31u1r7, pmb31u3r11, pmb31u4r8, pmb31u5r9, pmb31u6r7, pmb31u9r9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] private theorem imb31c38 (e s ν : ℝ) :
    (pmb31r16 e s ν =
      720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5r10 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r10 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r15 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r16, pmb31u11r15, pmb31u5r10, pmb31u9r10]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] private theorem imb31c39 (e s ν : ℝ) :
    (pmb31r17 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r10 e s ν
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u1r8 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r12 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u4r9 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5r11 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pxCm12r2 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r11 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u10r8 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r16 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u12r12 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r17, pmb31u0r10, pmb31u10r8, pmb31u11r16, pmb31u12r12,
      pmb31u1r8, pmb31u3r12, pmb31u4r9, pmb31u5r11, pmb31u9r11, pxCm12r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] private theorem imb31c40 (e s ν : ℝ) :
    (pmb31r18 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r11 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r13 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r17 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r18, pmb31u0r11, pmb31u11r17, pmb31u3r13]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c41 (e s ν : ℝ) :
    (pmb31r19 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r12 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r14 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5r12 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r12 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r18 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r19, pmb31u0r12, pmb31u11r18, pmb31u3r14, pmb31u5r12,
      pmb31u9r12]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c42 (e s ν : ℝ) :
    (pmb31r20 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r13 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r15 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pmb31u5r13 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r13 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r19 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r20, pmb31u0r13, pmb31u11r19, pmb31u3r15, pmb31u5r13,
      pmb31u9r13]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31`. -/
@[tmio M, powerlib_domain] theorem imb31c43 (e s ν : ℝ) :
    (pmb31r21 e s ν =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * pmb31u0r14 e s ν
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3r16 e s ν
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * pxCm10r2 e s ν
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν) * pmb31u9r14 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11r20 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31r21, pmb31u0r14, pmb31u11r20, pmb31u3r16, pmb31u9r14,
      pxCm10r2]; ring
/-- The real part of the step `mb31`. -/
@[tmio M, powerlib_domain] private theorem amb31r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmb31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * qmb31_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * qmb31_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 4320 * ν ^ (6:ℕ) * s * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * qmb31_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * qmb31_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * qmb31_4R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * qmb31_5R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * qmb31_6R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 17280 * ν ^ (6:ℕ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * qmb31_7R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 17280 * ν ^ (6:ℕ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * qmb31_8R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν)
      * qmb31_9R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν)
      * qmb31_10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * qmb31_11R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * qmb31_12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himb31c22_0 := imb31c22 e s ν
  have himb31c23_0 := imb31c23 e s ν
  have himb31c24_0 := imb31c24 e s ν
  have himb31c25_0 := imb31c25 e s ν
  have himb31c26_0 := imb31c26 e s ν
  have himb31c27_0 := imb31c27 e s ν
  have himb31c28_0 := imb31c28 e s ν
  have himb31c29_0 := imb31c29 e s ν
  have himb31c30_0 := imb31c30 e s ν
  have himb31c31_0 := imb31c31 e s ν
  have himb31c32_0 := imb31c32 e s ν
  have himb31c33_0 := imb31c33 e s ν
  have himb31c34_0 := imb31c34 e s ν
  have himb31c35_0 := imb31c35 e s ν
  have himb31c36_0 := imb31c36 e s ν
  have himb31c37_0 := imb31c37 e s ν
  have himb31c38_0 := imb31c38 e s ν
  have himb31c39_0 := imb31c39 e s ν
  have himb31c40_0 := imb31c40 e s ν
  have himb31c41_0 := imb31c41 e s ν
  have himb31c42_0 := imb31c42 e s ν
  have himb31c43_0 := imb31c43 e s ν
  simp only [qmb31R, qmb31_0R, qmb31_10R, qmb31_11R, qmb31_12R, qmb31_1R, qmb31_2R, qmb31_3R,
      qmb31_4R, qmb31_5R, qmb31_6R, qmb31_7R, qmb31_8R, qmb31_9R]
  linear_combination w * β * k ^ (2:ℕ) * V * himb31c22_0 + w ^ (2:ℕ) * c * α * k ^ (2:ℕ) * V *
      himb31c23_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k ^ (2:ℕ) * V * himb31c24_0
    + w ^ (3:ℕ) * β ^ (3:ℕ) * V ^ (3:ℕ) * himb31c25_0
    + w ^ (3:ℕ) * c * β * β₂ * V ^ (3:ℕ) * himb31c26_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * V ^ (3:ℕ) * himb31c27_0
    + w ^ (4:ℕ) * c * α * β ^ (2:ℕ) * V ^ (3:ℕ) * himb31c28_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * α₂ * V ^ (3:ℕ) * himb31c29_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb31c30_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * β₂ * V ^ (3:ℕ) * himb31c31_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α₃ * V ^ (3:ℕ) * himb31c32_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ * β₂ * V ^ (3:ℕ) * himb31c33_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * β * γ₂ * V ^ (3:ℕ) * himb31c34_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β * V ^ (3:ℕ) * himb31c35_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * α₂ * V ^ (3:ℕ) * himb31c36_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * γ * V ^ (3:ℕ) * himb31c37_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * α₂ * V ^ (3:ℕ) * himb31c38_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb31c39_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * α * γ₂ * V ^ (3:ℕ) * himb31c40_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * V ^ (3:ℕ) * himb31c41_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb31c42_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb31c43_0
/-- The imaginary part of the step `mb31`. -/
@[tmio M, powerlib_domain] private theorem amb31i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmb31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * qmb31_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 3 * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * qmb31_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 4320 * ν ^ (6:ℕ) * s * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * qmb31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * qmb31_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * qmb31_4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * qmb31_5I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 720 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * qmb31_6I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 17280 * ν ^ (6:ℕ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * qmb31_7I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 17280 * ν ^ (6:ℕ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * qmb31_8I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν)
      * qmb31_9I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 12 * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν)
      * qmb31_10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * qmb31_11I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * qmb31_12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himb31c0_0 := imb31c0 e s ν
  have himb31c1_0 := imb31c1 e s ν
  have himb31c2_0 := imb31c2 e s ν
  have himb31c3_0 := imb31c3 e s ν
  have himb31c4_0 := imb31c4 e s ν
  have himb31c5_0 := imb31c5 e s ν
  have himb31c6_0 := imb31c6 e s ν
  have himb31c7_0 := imb31c7 e s ν
  have himb31c8_0 := imb31c8 e s ν
  have himb31c9_0 := imb31c9 e s ν
  have himb31c10_0 := imb31c10 e s ν
  have himb31c11_0 := imb31c11 e s ν
  have himb31c12_0 := imb31c12 e s ν
  have himb31c13_0 := imb31c13 e s ν
  have himb31c14_0 := imb31c14 e s ν
  have himb31c15_0 := imb31c15 e s ν
  have himb31c16_0 := imb31c16 e s ν
  have himb31c17_0 := imb31c17 e s ν
  have himb31c18_0 := imb31c18 e s ν
  have himb31c19_0 := imb31c19 e s ν
  have himb31c20_0 := imb31c20 e s ν
  have himb31c21_0 := imb31c21 e s ν
  simp only [qmb31I, qmb31_0I, qmb31_10I, qmb31_11I, qmb31_12I, qmb31_1I, qmb31_2I, qmb31_3I,
      qmb31_4I, qmb31_5I, qmb31_6I, qmb31_7I, qmb31_8I, qmb31_9I]
  linear_combination w * β * k ^ (2:ℕ) * V * himb31c0_0 + w ^ (2:ℕ) * c * α * k ^ (2:ℕ) * V *
      himb31c1_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k ^ (2:ℕ) * V * himb31c2_0
    + w ^ (3:ℕ) * β ^ (3:ℕ) * V ^ (3:ℕ) * himb31c3_0
    + w ^ (3:ℕ) * c * β * β₂ * V ^ (3:ℕ) * himb31c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * V ^ (3:ℕ) * himb31c5_0
    + w ^ (4:ℕ) * c * α * β ^ (2:ℕ) * V ^ (3:ℕ) * himb31c6_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * α₂ * V ^ (3:ℕ) * himb31c7_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb31c8_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * β₂ * V ^ (3:ℕ) * himb31c9_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α₃ * V ^ (3:ℕ) * himb31c10_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ * β₂ * V ^ (3:ℕ) * himb31c11_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * β * γ₂ * V ^ (3:ℕ) * himb31c12_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β * V ^ (3:ℕ) * himb31c13_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * α₂ * V ^ (3:ℕ) * himb31c14_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * γ * V ^ (3:ℕ) * himb31c15_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * α₂ * V ^ (3:ℕ) * himb31c16_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb31c17_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * α * γ₂ * V ^ (3:ℕ) * himb31c18_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * V ^ (3:ℕ) * himb31c19_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb31c20_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb31c21_0
/-- The closed form of the step `mb31` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gmb31 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_mb31_0
    x_mb31_1 x_mb31_2 x_mb31_3 x_mb31_4 x_mb31_5 x_mb31_6 x_mb31_7 x_mb31_8 x_mb31_9 x_mb31_10
    x_mb31_11 x_mb31_12 : ℂ) (hX : X = (1:ℂ) * x_mb31_0 + (1:ℂ) * x_mb31_1 + (1:ℂ) * x_mb31_2 +
    (1:ℂ) * x_mb31_3 + (1:ℂ) * x_mb31_4 + (1:ℂ) * x_mb31_5 + (1:ℂ) * x_mb31_6 + (1:ℂ) * x_mb31_7 +
    (1:ℂ) * x_mb31_8 + (1:ℂ) * x_mb31_9 + (1:ℂ) * x_mb31_10 + (1:ℂ) * x_mb31_11 + (1:ℂ) *
    x_mb31_12) (h_mb31_0 : x_mb31_0 * ((qmb31_0D w c e s ν : ℝ) : ℂ) = ((qmb31_0R w c e s ν α β γ
    α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmb31_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_mb31_1 : x_mb31_1 * ((qmb31_1D w c e s ν : ℝ) : ℂ) = ((qmb31_1R w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qmb31_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_mb31_2 : x_mb31_2
    * ((qmb31_2D w c e s ν : ℝ) : ℂ) = ((qmb31_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qmb31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_mb31_3 : x_mb31_3 * ((qmb31_3D w c
    e s ν : ℝ) : ℂ) = ((qmb31_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmb31_3I w c e s ν α
    β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_mb31_4 : x_mb31_4 * ((qmb31_4D w c e s ν : ℝ) : ℂ) =
    ((qmb31_4R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmb31_4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) (h_mb31_5 : x_mb31_5 * ((qmb31_5D w c e s ν : ℝ) : ℂ) = ((qmb31_5R w c e s ν α
    β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmb31_5I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_mb31_6 : x_mb31_6 * ((qmb31_6D w c e s ν : ℝ) : ℂ) = ((qmb31_6R w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qmb31_6I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_mb31_7 : x_mb31_7
    * ((qmb31_7D w c e s ν : ℝ) : ℂ) = ((qmb31_7R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qmb31_7I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_mb31_8 : x_mb31_8 * ((qmb31_8D w c
    e s ν : ℝ) : ℂ) = ((qmb31_8R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmb31_8I w c e s ν α
    β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_mb31_9 : x_mb31_9 * ((qmb31_9D w c e s ν : ℝ) : ℂ) =
    ((qmb31_9R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmb31_9I w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) (h_mb31_10 : x_mb31_10 * ((qmb31_10D w c e s ν : ℝ) : ℂ) = ((qmb31_10R w c e s
    ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmb31_10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_mb31_11 : x_mb31_11 * ((qmb31_11D w c e s ν : ℝ) : ℂ) = ((qmb31_11R w c e s ν α β γ α₂ β₂ γ₂
    α₃ k V : ℝ) : ℂ) + ((qmb31_11I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_mb31_12 :
    x_mb31_12 * ((qmb31_12D w c e s ν : ℝ) : ℂ) = ((qmb31_12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) + ((qmb31_12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qmb31D w c e s ν : ℝ) : ℂ) = ((qmb31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qmb31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (amb31r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (amb31i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qmb31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((3:ℝ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) *
      qmb31_0D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb31D, qmb31_0D]; ring)
  push_cast at hD0
  have hD1 : ((qmb31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((3:ℝ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) *
      qmb31_1D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb31D, qmb31_1D]; ring)
  push_cast at hD1
  have hD2 : ((qmb31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((4320:ℝ) * ν ^ (6:ℕ) * s * (fS4 s ν) * (fS9
      s ν) ^ (2:ℕ) * (fS16 s ν) * qmb31_2D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb31D, qmb31_2D]; ring)
  push_cast at hD2
  have hD3 : ((qmb31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((90:ℝ) * (fS4 s ν) * (fS9 s ν) * (fS16 s ν)
      * qmb31_3D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb31D, qmb31_3D]; ring)
  push_cast at hD3
  have hD4 : ((qmb31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((90:ℝ) * (fS4 s ν) * (fS9 s ν) * (fS16 s ν)
      * qmb31_4D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb31D, qmb31_4D]; ring)
  push_cast at hD4
  have hD5 : ((qmb31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((720:ℝ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) *
      (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * qmb31_5D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb31D, qmb31_5D]; ring)
  push_cast at hD5
  have hD6 : ((qmb31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((720:ℝ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) *
      (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * qmb31_6D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb31D, qmb31_6D]; ring)
  push_cast at hD6
  have hD7 : ((qmb31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((17280:ℝ) * ν ^ (6:ℕ) * s * (fS1 s ν) ^
      (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * qmb31_7D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb31D, qmb31_7D]; ring)
  push_cast at hD7
  have hD8 : ((qmb31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((17280:ℝ) * ν ^ (6:ℕ) * s * (fS1 s ν) ^
      (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * qmb31_8D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb31D, qmb31_8D]; ring)
  push_cast at hD8
  have hD9 : ((qmb31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((12:ℝ) * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν)
      * (fS9 s ν) * qmb31_9D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb31D, qmb31_9D]; ring)
  push_cast at hD9
  have hD10 : ((qmb31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((12:ℝ) * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν)
      * (fS9 s ν) * qmb31_10D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb31D, qmb31_10D]; ring)
  push_cast at hD10
  have hD11 : ((qmb31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((32:ℝ) * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^
      (2:ℕ) * qmb31_11D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb31D, qmb31_11D]; ring)
  push_cast at hD11
  have hD12 : ((qmb31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((32:ℝ) * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^
      (2:ℕ) * qmb31_12D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmb31D, qmb31_12D]; ring)
  push_cast at hD12
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_mb31_0) * hD0 + ((3:ℂ) * ((s : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ) ^
      (2:ℕ) * ((fS4 s ν : ℝ) : ℂ)) * h_mb31_0 + ((1:ℂ) * x_mb31_1) * hD1 + ((3:ℂ) * ((s : ℝ) : ℂ) *
      ((fS1 s ν : ℝ) : ℂ) ^ (2:ℕ) * ((fS4 s ν : ℝ) : ℂ)) * h_mb31_1 + ((1:ℂ) * x_mb31_2) * hD2 +
      ((4320:ℂ) * ((ν : ℝ) : ℂ) ^ (6:ℕ) * ((s : ℝ) : ℂ) * ((fS4 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ)
      ^ (2:ℕ) * ((fS16 s ν : ℝ) : ℂ)) * h_mb31_2 + ((1:ℂ) * x_mb31_3) * hD3 + ((90:ℂ) * ((fS4 s ν :
      ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ) * ((fS16 s ν : ℝ) : ℂ)) * h_mb31_3 + ((1:ℂ) * x_mb31_4) * hD4 +
      ((90:ℂ) * ((fS4 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ) * ((fS16 s ν : ℝ) : ℂ)) * h_mb31_4 +
      ((1:ℂ) * x_mb31_5) * hD5 + ((720:ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (2:ℕ) * ((fS4 s ν : ℝ) : ℂ) *
      ((fS9 s ν : ℝ) : ℂ) ^ (2:ℕ) * ((fS16 s ν : ℝ) : ℂ)) * h_mb31_5 + ((1:ℂ) * x_mb31_6) * hD6 +
      ((720:ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (2:ℕ) * ((fS4 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ) ^ (2:ℕ) *
      ((fS16 s ν : ℝ) : ℂ)) * h_mb31_6 + ((1:ℂ) * x_mb31_7) * hD7 + ((17280:ℂ) * ((ν : ℝ) : ℂ) ^
      (6:ℕ) * ((s : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (2:ℕ) * ((fS4 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) :
      ℂ) ^ (2:ℕ) * ((fS16 s ν : ℝ) : ℂ)) * h_mb31_7 + ((1:ℂ) * x_mb31_8) * hD8 + ((17280:ℂ) * ((ν :
      ℝ) : ℂ) ^ (6:ℕ) * ((s : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (2:ℕ) * ((fS4 s ν : ℝ) : ℂ) * ((fS9 s
      ν : ℝ) : ℂ) ^ (2:ℕ) * ((fS16 s ν : ℝ) : ℂ)) * h_mb31_8 + ((1:ℂ) * x_mb31_9) * hD9 + ((12:ℂ) *
      ((s : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (4:ℕ) * ((fS4 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ)) *
      h_mb31_9 + ((1:ℂ) * x_mb31_10) * hD10 + ((12:ℂ) * ((s : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (4:ℕ)
      * ((fS4 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ)) * h_mb31_10 + ((1:ℂ) * x_mb31_11) * hD11 +
      ((32:ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (4:ℕ) * ((fS9 s ν : ℝ) : ℂ) ^ (2:ℕ)) * h_mb31_11 + ((1:ℂ) *
      x_mb31_12) * hD12 + ((32:ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (4:ℕ) * ((fS9 s ν : ℝ) : ℂ) ^ (2:ℕ)) *
      h_mb31_12 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u0i0 (e s ν : ℝ) : ℝ :=
  1176 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν + 44760 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 435048 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 550440 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 532224 * e ^ (7:ℕ) * ν ^ (9:ℕ) + 2252 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν
  + 93060 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 953076 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 1238540 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 1697328 * e ^ (6:ℕ) * s * ν ^ (9:ℕ)
  + 976 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν + 52530 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 666378 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 1775230 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 67446 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 1265760 * e ^ (5:ℕ) * ν ^ (11:ℕ)
  - 100 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν + 6665 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 292455 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) + 3072275 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 7735145 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 4084560 * e ^ (4:ℕ) * s * ν ^ (11:ℕ)
  + 976 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 106200 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 1661028 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 5595040 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 6190596 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 3706560 * e ^ (3:ℕ) * ν ^ (13:ℕ)
  - 1459 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 41811 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 405027 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 1391593 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 1481814 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 754704 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  - 2160 * e * s ^ (10:ℕ) * ν ^ (5:ℕ) - 16434 * e * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 255330 * e * s ^ (6:ℕ) * ν ^ (9:ℕ) + 714618 * e * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 115830 * e * s ^ (2:ℕ) * ν ^ (13:ℕ) + 707616 * e * ν ^ (15:ℕ) - 279 * s ^ (11:ℕ) * ν ^ (5:ℕ)
  - 8424 * s ^ (9:ℕ) * ν ^ (7:ℕ) - 147582 * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 1150992 * s ^ (5:ℕ) * ν ^ (11:ℕ) - 2928339 * s ^ (3:ℕ) * ν ^ (13:ℕ) - 1916784 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u0i2 (e s ν : ℝ) : ℝ :=
  1176 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν + 44760 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 435048 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 550440 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 532224 * e ^ (5:ℕ) * ν ^ (9:ℕ) + 1288 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  + 56160 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 562704 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 305440 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 2275992 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  + 112 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν + 14304 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 233256 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 787792 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 372168 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 1286496 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  + 3430 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 146610 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 1677210 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 4198390 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 1627560 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) - 752 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 6744 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 73584 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 448648 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) + 575568 * e * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 552096 * e * ν ^ (13:ℕ) - 1746 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 11070 * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 264762 * s ^ (5:ℕ) * ν ^ (9:ℕ) + 1445670 * s ^ (3:ℕ) * ν ^ (11:ℕ) + 2208384 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u0i4 (e s ν : ℝ) : ℝ :=
  -(1176 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν) - 44760 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 435048 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 550440 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 532224 * e ^ (4:ℕ) * ν ^ (9:ℕ) - 984 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 42240 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 459312 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 864960 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 244296 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  + 192 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν + 3156 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 40884 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 773892 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 1465308 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 647136 * e ^ (2:ℕ) * ν ^ (11:ℕ)
  + 20 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) - 38820 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 696540 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) - 2149180 * e * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 1837080 * e * s * ν ^ (11:ℕ) + 230 * s ^ (10:ℕ) * ν ^ (3:ℕ) + 13206 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 160470 * s ^ (6:ℕ) * ν ^ (7:ℕ) + 229538 * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 497700 * s ^ (2:ℕ) * ν ^ (11:ℕ) - 925344 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u0r0 (e s ν : ℝ) : ℝ :=
  284 * e ^ (7:ℕ) * s ^ (9:ℕ) + 8580 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 34452 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 491380 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 1208736 * e ^ (7:ℕ) * s * ν ^ (8:ℕ) + 568 * e ^ (6:ℕ) * s ^ (10:ℕ)
  + 18360 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 79944 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 1111160 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 3030912 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 216000 * e ^ (6:ℕ) * ν ^ (10:ℕ) + 284 * e ^ (5:ℕ) * s ^ (11:ℕ)
  + 11375 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 76137 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 576235 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 3112321 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 2643840 * e ^ (5:ℕ) * s * ν ^ (10:ℕ) + 2842 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 83112 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 595656 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 603584 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 5548698 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 3565728 * e ^ (4:ℕ) * ν ^ (12:ℕ) + 1247 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 58143 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 702831 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 2080349 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 2619822 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 2740608 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) + 4884 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 136572 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 1324632 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 4810476 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 6527484 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 1700352 * e ^ (2:ℕ) * ν ^ (14:ℕ) - 117 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 9252 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) + 178434 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 331236 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) + 190683 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 1065312 * e * s * ν ^ (14:ℕ) + 450 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 540 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 24840 * s ^ (6:ℕ) * ν ^ (10:ℕ) + 762660 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 2487510 * s ^ (2:ℕ) * ν ^ (14:ℕ) + 1749600 * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u0r2 (e s ν : ℝ) : ℝ :=
  284 * e ^ (5:ℕ) * s ^ (9:ℕ) + 8580 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 34452 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 491380 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 1208736 * e ^ (5:ℕ) * s * ν ^ (8:ℕ) + 284 * e ^ (4:ℕ) * s ^ (10:ℕ)
  + 9072 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 10632 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 1004464 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 2386116 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 693792 * e ^ (4:ℕ) * ν ^ (10:ℕ) + 1178 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 3810 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 429546 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 2320390 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 2241432 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  + 1112 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 39312 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 318216 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 442144 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 3475728 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 1716768 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  + 4782 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) + 89130 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 385746 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) + 618270 * e * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 662472 * e * s * ν ^ (12:ℕ) - 36 * s ^ (10:ℕ) * ν ^ (4:ℕ) + 10368 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 192672 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 658224 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 408564 * s ^ (2:ℕ) * ν ^ (12:ℕ) - 1104192 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u0r4 (e s ν : ℝ) : ℝ :=
  -(284 * e ^ (4:ℕ) * s ^ (9:ℕ)) - 8580 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 34452 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 491380 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 1208736 * e ^ (4:ℕ) * s * ν ^ (8:ℕ) - 284 * e ^ (3:ℕ) * s ^ (10:ℕ)
  - 9768 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 62352 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 338056 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 1240236 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 158112 * e ^ (3:ℕ) * ν ^ (10:ℕ) - 1264 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 38040 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 281592 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 185240 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 1812456 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  - 322 * e * s ^ (10:ℕ) * ν ^ (2:ℕ) - 18642 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 218946 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) - 230326 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 823068 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 1198368 * e * ν ^ (12:ℕ) + 24 * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 26040 * s ^ (7:ℕ) * ν ^ (6:ℕ) - 484368 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 1590360 * s ^ (3:ℕ) * ν ^ (10:ℕ) - 1477656 * s * ν ^ (12:ℕ)
/-- Real part of the numerator of `mb32_0`. -/
def qmb32_0R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmb32u0r0 e s ν * w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u0r5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * γ * β₂ * V ^ (3:ℕ)
  + pmb32u0r2 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pmb31u0r8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * γ * α₂ * V ^ (3:ℕ)
  + pmb32u0r4 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u0r11 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ)
  + pmb31u0r12 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u0r13 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u0r14 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ)
/-- Imaginary part of the numerator of `mb32_0`. -/
def qmb32_0I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmb32u0i0 e s ν * w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u0i5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * γ * β₂ * V ^ (3:ℕ)
  + pmb32u0i2 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pmb31u0i8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * γ * α₂ * V ^ (3:ℕ)
  + pmb32u0i4 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u0i11 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ)
  + pmb31u0i12 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u0i13 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u0i14 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ)
/-- Denominator of `mb32_0`. -/
def qmb32_0D (_w _c _e s ν : ℝ) : ℝ := 207360 * ν ^ (10:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ)
    * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_0`. -/
@[tmio M, powerlib_domain] private theorem imb32u0c0 (e s ν : ℝ) :
    ((fS4 s ν) * pmb32u0i0 e s ν =
      -(pu1i0 e s ν * pxDm30i0 e s ν) - pz0i0 e s ν * pxDm30r0 e s ν) := by
  simp only [fS4, pmb32u0i0, pu1i0, pxDm30i0, pxDm30r0, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_0`. -/
@[tmio M, powerlib_domain] private theorem imb32u0c2 (e s ν : ℝ) :
    ((fS4 s ν) * pmb32u0i2 e s ν =
      -(pu1i0 e s ν * pxDm30i2 e s ν) - pz0i0 e s ν * pxDm30r2 e s ν) := by
  simp only [fS4, pmb32u0i2, pu1i0, pxDm30i2, pxDm30r2, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_0`. -/
@[tmio M, powerlib_domain] private theorem imb32u0c4 (e s ν : ℝ) :
    ((fS4 s ν) * pmb32u0i4 e s ν =
      -(pu1i0 e s ν * pxDm30i4 e s ν) - pz0i0 e s ν * pxDm30r4 e s ν) := by
  simp only [fS4, pmb32u0i4, pu1i0, pxDm30i4, pxDm30r4, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_0`. -/
@[tmio M, powerlib_domain] private theorem imb32u0c9 (e s ν : ℝ) :
    ((fS4 s ν) * pmb32u0r0 e s ν =
      -(pu1i0 e s ν * pxDm30r0 e s ν) + pz0i0 e s ν * pxDm30i0 e s ν) := by
  simp only [fS4, pmb32u0r0, pu1i0, pxDm30i0, pxDm30r0, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_0`. -/
@[tmio M, powerlib_domain] private theorem imb32u0c11 (e s ν : ℝ) :
    ((fS4 s ν) * pmb32u0r2 e s ν =
      -(pu1i0 e s ν * pxDm30r2 e s ν) + pz0i0 e s ν * pxDm30i2 e s ν) := by
  simp only [fS4, pmb32u0r2, pu1i0, pxDm30i2, pxDm30r2, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_0`. -/
@[tmio M, powerlib_domain] private theorem imb32u0c13 (e s ν : ℝ) :
    ((fS4 s ν) * pmb32u0r4 e s ν =
      -(pu1i0 e s ν * pxDm30r4 e s ν) + pz0i0 e s ν * pxDm30i4 e s ν) := by
  simp only [fS4, pmb32u0r4, pu1i0, pxDm30i4, pxDm30r4, pz0i0]; ring
/-- The real part of the step `mb32_0`. -/
@[tmio M, powerlib_domain] private theorem amb32u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmb32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS4 s ν)) =
      qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxDm30R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qZ1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxDm30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himb32u0c9_0 := imb32u0c9 e s ν
  have himb32u0c10_0 := imb31u0c20 e s ν
  have himb32u0c11_0 := imb32u0c11 e s ν
  have himb32u0c12_0 := imb31u0c23 e s ν
  have himb32u0c13_0 := imb32u0c13 e s ν
  have himb32u0c14_0 := imb31u0c26 e s ν
  have himb32u0c15_0 := imb31u0c27 e s ν
  have himb32u0c16_0 := imb31u0c28 e s ν
  have himb32u0c17_0 := imb31u0c29 e s ν
  simp only [qZ1I, qZ1R, qmb32_0R, qxDm30I, qxDm30R]
  linear_combination w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u0c9_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * γ * β₂ * V ^ (3:ℕ) * himb32u0c10_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ) * himb32u0c11_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * γ * α₂ * V ^ (3:ℕ) * himb32u0c12_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u0c13_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ) * himb32u0c14_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u0c15_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u0c16_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ) * himb32u0c17_0
/-- The imaginary part of the step `mb32_0`. -/
@[tmio M, powerlib_domain] private theorem amb32u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmb32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS4 s ν)) =
      qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxDm30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qZ1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxDm30R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himb32u0c0_0 := imb32u0c0 e s ν
  have himb32u0c1_0 := imb31u0c5 e s ν
  have himb32u0c2_0 := imb32u0c2 e s ν
  have himb32u0c3_0 := imb31u0c8 e s ν
  have himb32u0c4_0 := imb32u0c4 e s ν
  have himb32u0c5_0 := imb31u0c11 e s ν
  have himb32u0c6_0 := imb31u0c12 e s ν
  have himb32u0c7_0 := imb31u0c13 e s ν
  have himb32u0c8_0 := imb31u0c14 e s ν
  simp only [qZ1I, qZ1R, qmb32_0I, qxDm30I, qxDm30R]
  linear_combination w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u0c0_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * γ * β₂ * V ^ (3:ℕ) * himb32u0c1_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ) * himb32u0c2_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * γ * α₂ * V ^ (3:ℕ) * himb32u0c3_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u0c4_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ) * himb32u0c5_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u0c6_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u0c7_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ) * himb32u0c8_0
/-- The closed form of the step `mb32_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gmb32u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_Z1 x_xDm30 : ℂ) (hX : X = (1/2:ℂ) * x_Z1 * x_xDm30) (h_Z1 : x_Z1 * ((qZ1D w c e s ν : ℝ) : ℂ)
    = ((qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZ1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_xDm30 : x_xDm30 * ((qxDm30D w c e s ν : ℝ) : ℂ) = ((qxDm30R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxDm30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qmb32_0D w c e s ν : ℝ) : ℂ) = ((qmb32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qmb32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fS4 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fS4 s ν) : ℝ) ≠ 0 := fS4_ne s hν
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (amb32u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (amb32u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qmb32_0D w c e s ν * ((fS4 s ν)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qZ1D w c e s ν * qxDm30D
      w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qZ1D, qmb32_0D, qxDm30D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * x_Z1 * x_xDm30) * hD0 + ((1:ℂ) * x_xDm30 * ((qxDm30D w c e s ν :
      ℝ) : ℂ)) * h_Z1 + ((1:ℂ) * (((qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZ1I w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xDm30 - hr - I * hi + ((1:ℂ) * ((qZ1I w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxDm30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u1i1 (e s ν : ℝ) : ℝ :=
  -(80 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν) - 1208 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 5064 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 6312 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 2376 * e ^ (7:ℕ) * s * ν ^ (9:ℕ) - 172 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν
  - 2680 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 11328 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 12328 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 2068 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 1440 * e ^ (6:ℕ) * ν ^ (11:ℕ) - 104 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν
  - 1604 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 5126 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 4886 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 16822 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 8310 * e ^ (5:ℕ) * s * ν ^ (11:ℕ) - 12 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν
  - 223 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 314 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 8528 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 10738 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 145 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 2880 * e ^ (4:ℕ) * ν ^ (13:ℕ)
  - 110 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 954 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 1494 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 2030 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 4636 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 1956 * e ^ (3:ℕ) * s * ν ^ (13:ℕ)
  - 19 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) - 156 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 1396 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) + 12038 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 12863 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) - 1962 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 4320 * e ^ (2:ℕ) * ν ^ (15:ℕ) - 6 * e * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 954 * e * s ^ (9:ℕ) * ν ^ (7:ℕ) + 5880 * e * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 2448 * e * s ^ (5:ℕ) * ν ^ (11:ℕ) - 6594 * e * s ^ (3:ℕ) * ν ^ (13:ℕ)
  - 4122 * e * s * ν ^ (15:ℕ) - 7 * s ^ (12:ℕ) * ν ^ (5:ℕ) + 87 * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 514 * s ^ (8:ℕ) * ν ^ (9:ℕ) - 330 * s ^ (6:ℕ) * ν ^ (11:ℕ) - 795 * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 45 * s ^ (2:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u1i3 (e s ν : ℝ) : ℝ :=
  -(80 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν) - 1208 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 5064 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 6312 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 2376 * e ^ (5:ℕ) * s * ν ^ (9:ℕ) - 84 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν
  - 1376 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 5976 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 5264 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 1292 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 1872 * e ^ (4:ℕ) * ν ^ (11:ℕ) - 4 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν
  - 72 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 892 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 8764 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 13816 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 6012 * e ^ (3:ℕ) * s * ν ^ (11:ℕ) - 34 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 60 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 912 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 972 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 4526 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 2736 * e ^ (2:ℕ) * ν ^ (13:ℕ) - 4 * e * s ^ (11:ℕ) * ν ^ (3:ℕ)
  - 120 * e * s ^ (9:ℕ) * ν ^ (5:ℕ) - 1740 * e * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 4604 * e * s ^ (5:ℕ) * ν ^ (9:ℕ) - 5728 * e * s ^ (3:ℕ) * ν ^ (11:ℕ)
  - 2748 * e * s * ν ^ (13:ℕ) - 14 * s ^ (10:ℕ) * ν ^ (5:ℕ) - 228 * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 792 * s ^ (6:ℕ) * ν ^ (9:ℕ) - 1724 * s ^ (4:ℕ) * ν ^ (11:ℕ) - 1146 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u1i5 (e s ν : ℝ) : ℝ :=
  80 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν + 1208 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 5064 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 6312 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 2376 * e ^ (4:ℕ) * s * ν ^ (9:ℕ) + 72 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν
  + 1088 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 4192 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 2800 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 1960 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 1584 * e ^ (3:ℕ) * ν ^ (11:ℕ) - 8 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν
  - 220 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 2360 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 9424 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 11584 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 4308 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 36 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 524 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 3164 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 7028 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) + 6224 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 1872 * e * ν ^ (13:ℕ)
  + 24 * s ^ (11:ℕ) * ν ^ (3:ℕ) + 352 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 1588 * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 2188 * s ^ (5:ℕ) * ν ^ (9:ℕ) + 1156 * s ^ (3:ℕ) * ν ^ (11:ℕ) + 228 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u1r1 (e s ν : ℝ) : ℝ :=
  -(28 * e ^ (7:ℕ) * s ^ (10:ℕ)) - 504 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 2944 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 6728 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 5988 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 1728 * e ^ (7:ℕ) * ν ^ (10:ℕ)
  - 56 * e ^ (6:ℕ) * s ^ (11:ℕ) - 1152 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 7992 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 21080 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 20976 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 6792 * e ^ (6:ℕ) * s * ν ^ (10:ℕ)
  - 28 * e ^ (5:ℕ) * s ^ (12:ℕ) - 759 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 6574 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 17944 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 12886 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 2959 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 3744 * e ^ (5:ℕ) * ν ^ (12:ℕ) - 162 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 2196 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 4414 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 7626 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 18856 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 8850 * e ^ (4:ℕ) * s * ν ^ (12:ℕ) - 51 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  - 768 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) - 1816 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 4378 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 16635 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 15766 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) + 4608 * e ^ (3:ℕ) * ν ^ (14:ℕ)
  - 130 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 1298 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 722 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 17326 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 25768 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 10332 * e ^ (2:ℕ) * s * ν ^ (14:ℕ)
  - 23 * e * s ^ (12:ℕ) * ν ^ (4:ℕ) - 229 * e * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 2142 * e * s ^ (8:ℕ) * ν ^ (8:ℕ) + 11890 * e * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 13385 * e * s ^ (4:ℕ) * ν ^ (12:ℕ) + 2979 * e * s ^ (2:ℕ) * ν ^ (14:ℕ) - 864 * e * ν ^ (16:ℕ)
  - 24 * s ^ (11:ℕ) * ν ^ (6:ℕ) + 130 * s ^ (9:ℕ) * ν ^ (8:ℕ) + 600 * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 1012 * s ^ (5:ℕ) * ν ^ (12:ℕ) - 2160 * s ^ (3:ℕ) * ν ^ (14:ℕ) - 702 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u1r3 (e s ν : ℝ) : ℝ :=
  -(28 * e ^ (5:ℕ) * s ^ (10:ℕ)) - 504 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 2944 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 6728 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 5988 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 1728 * e ^ (5:ℕ) * ν ^ (10:ℕ)
  - 28 * e ^ (4:ℕ) * s ^ (11:ℕ) - 688 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 5576 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 16080 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 17020 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 5856 * e ^ (4:ℕ) * s * ν ^ (10:ℕ)
  - 178 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) - 2668 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 9320 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 8420 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 570 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) + 2160 * e ^ (3:ℕ) * ν ^ (12:ℕ)
  - 36 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) - 576 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 1124 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 4396 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 10296 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 5316 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  - 86 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) - 500 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 1304 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) + 4324 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 1886 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) - 720 * e * ν ^ (14:ℕ) - 8 * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 16 * s ^ (9:ℕ) * ν ^ (6:ℕ) + 612 * s ^ (7:ℕ) * ν ^ (8:ℕ) + 2044 * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 1460 * s ^ (3:ℕ) * ν ^ (12:ℕ) + 36 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u1r5 (e s ν : ℝ) : ℝ :=
  28 * e ^ (4:ℕ) * s ^ (10:ℕ) + 504 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 2944 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 6728 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 5988 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 1728 * e ^ (4:ℕ) * ν ^ (10:ℕ)
  + 28 * e ^ (3:ℕ) * s ^ (11:ℕ) + 616 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 4600 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 13072 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 13644 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 4584 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  + 90 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 1280 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 4116 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) + 1856 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 2942 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 1872 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  - 4 * e * s ^ (11:ℕ) * ν ^ (2:ℕ) - 36 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 556 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) - 3604 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 5408 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) - 2328 * e * s * ν ^ (12:ℕ) + 26 * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 212 * s ^ (8:ℕ) * ν ^ (6:ℕ) + 144 * s ^ (6:ℕ) * ν ^ (8:ℕ) - 644 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 746 * s ^ (2:ℕ) * ν ^ (12:ℕ) - 144 * ν ^ (14:ℕ)
/-- Real part of the numerator of `mb32_1`. -/
def qmb32_1R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pmb31u3r1 e s ν * w ^ (2:ℕ) * c * γ * k ^ (2:ℕ) * V
  + pmb32u1r1 e s ν * w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u3r7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * γ * β₂ * V ^ (3:ℕ)
  + pmb32u1r3 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pmb31u3r10 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * γ * α₂ * V ^ (3:ℕ)
  + pmb32u1r5 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u3r13 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ)
  + pmb31u3r14 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u3r15 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u3r16 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ)
/-- Imaginary part of the numerator of `mb32_1`. -/
def qmb32_1I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pmb31u3i1 e s ν * w ^ (2:ℕ) * c * γ * k ^ (2:ℕ) * V
  + pmb32u1i1 e s ν * w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u3i7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * γ * β₂ * V ^ (3:ℕ)
  + pmb32u1i3 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pmb31u3i10 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * γ * α₂ * V ^ (3:ℕ)
  + pmb32u1i5 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u3i13 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ)
  + pmb31u3i14 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u3i15 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u3i16 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ)
/-- Denominator of `mb32_1`. -/
def qmb32_1D (_w _c _e s ν : ℝ) : ℝ := 6912 * ν ^ (10:ℕ) * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) ^
    (2:ℕ) * (fS9 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_1`. -/
@[tmio M, powerlib_domain] private theorem imb32u1c1 (e s ν : ℝ) :
    (pmb32u1i1 e s ν =
      -(pu1i0 e s ν * pxD10i1 e s ν) + pz0i0 e s ν * pxD10r1 e s ν) := by
  simp only [pmb32u1i1, pu1i0, pxD10i1, pxD10r1, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_1`. -/
@[tmio M, powerlib_domain] private theorem imb32u1c3 (e s ν : ℝ) :
    (pmb32u1i3 e s ν =
      -(pu1i0 e s ν * pxD10i3 e s ν) + pz0i0 e s ν * pxD10r3 e s ν) := by
  simp only [pmb32u1i3, pu1i0, pxD10i3, pxD10r3, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_1`. -/
@[tmio M, powerlib_domain] private theorem imb32u1c5 (e s ν : ℝ) :
    (pmb32u1i5 e s ν =
      -(pu1i0 e s ν * pxD10i5 e s ν) + pz0i0 e s ν * pxD10r5 e s ν) := by
  simp only [pmb32u1i5, pu1i0, pxD10i5, pxD10r5, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_1`. -/
@[tmio M, powerlib_domain] private theorem imb32u1c11 (e s ν : ℝ) :
    (pmb32u1r1 e s ν =
      -(pu1i0 e s ν * pxD10r1 e s ν) - pz0i0 e s ν * pxD10i1 e s ν) := by
  simp only [pmb32u1r1, pu1i0, pxD10i1, pxD10r1, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_1`. -/
@[tmio M, powerlib_domain] private theorem imb32u1c13 (e s ν : ℝ) :
    (pmb32u1r3 e s ν =
      -(pu1i0 e s ν * pxD10r3 e s ν) - pz0i0 e s ν * pxD10i3 e s ν) := by
  simp only [pmb32u1r3, pu1i0, pxD10i3, pxD10r3, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_1`. -/
@[tmio M, powerlib_domain] private theorem imb32u1c15 (e s ν : ℝ) :
    (pmb32u1r5 e s ν =
      -(pu1i0 e s ν * pxD10r5 e s ν) - pz0i0 e s ν * pxD10i5 e s ν) := by
  simp only [pmb32u1r5, pu1i0, pxD10i5, pxD10r5, pz0i0]; ring
/-- The real part of the step `mb32_1`. -/
@[tmio M, powerlib_domain] private theorem amb32u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmb32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxD10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qZ1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxD10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himb32u1c10_0 := imb31u3c18 e s ν
  have himb32u1c11_0 := imb32u1c11 e s ν
  have himb32u1c12_0 := imb31u3c24 e s ν
  have himb32u1c13_0 := imb32u1c13 e s ν
  have himb32u1c14_0 := imb31u3c27 e s ν
  have himb32u1c15_0 := imb32u1c15 e s ν
  have himb32u1c16_0 := imb31u3c30 e s ν
  have himb32u1c17_0 := imb31u3c31 e s ν
  have himb32u1c18_0 := imb31u3c32 e s ν
  have himb32u1c19_0 := imb31u3c33 e s ν
  simp only [qZ1I, qZ1R, qmb32_1R, qxD10I, qxD10R]
  linear_combination w ^ (2:ℕ) * c * γ * k ^ (2:ℕ) * V * himb32u1c10_0
    + w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u1c11_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * γ * β₂ * V ^ (3:ℕ) * himb32u1c12_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ) * himb32u1c13_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * γ * α₂ * V ^ (3:ℕ) * himb32u1c14_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u1c15_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ) * himb32u1c16_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u1c17_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u1c18_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ) * himb32u1c19_0
/-- The imaginary part of the step `mb32_1`. -/
@[tmio M, powerlib_domain] private theorem amb32u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmb32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxD10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qZ1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxD10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himb32u1c0_0 := imb31u3c1 e s ν
  have himb32u1c1_0 := imb32u1c1 e s ν
  have himb32u1c2_0 := imb31u3c7 e s ν
  have himb32u1c3_0 := imb32u1c3 e s ν
  have himb32u1c4_0 := imb31u3c10 e s ν
  have himb32u1c5_0 := imb32u1c5 e s ν
  have himb32u1c6_0 := imb31u3c13 e s ν
  have himb32u1c7_0 := imb31u3c14 e s ν
  have himb32u1c8_0 := imb31u3c15 e s ν
  have himb32u1c9_0 := imb31u3c16 e s ν
  simp only [qZ1I, qZ1R, qmb32_1I, qxD10I, qxD10R]
  linear_combination w ^ (2:ℕ) * c * γ * k ^ (2:ℕ) * V * himb32u1c0_0
    + w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u1c1_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * γ * β₂ * V ^ (3:ℕ) * himb32u1c2_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ) * himb32u1c3_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * γ * α₂ * V ^ (3:ℕ) * himb32u1c4_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u1c5_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ) * himb32u1c6_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u1c7_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u1c8_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ) * himb32u1c9_0
/-- The closed form of the step `mb32_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gmb32u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_Z1 x_xD10 :
    ℂ) (hX : X = (1/2:ℂ) * star x_Z1 * x_xD10) (h_Z1 : x_Z1 * ((qZ1D w c e s ν : ℝ) : ℂ) = ((qZ1R w
    c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZ1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_xD10 : x_xD10 * ((qxD10D w c e s ν : ℝ) : ℂ) = ((qxD10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) + ((qxD10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qmb32_1D w c e s ν : ℝ) : ℂ) = ((qmb32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qmb32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hs_Z1 := rep_star h_Z1
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (amb32u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (amb32u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qmb32_1D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qZ1D w c e s ν * qxD10D w c e
      s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qZ1D, qmb32_1D, qxD10D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * star x_Z1 * x_xD10) * hD0 + ((1:ℂ) * x_xD10 * ((qxD10D w c e s ν :
      ℝ) : ℂ)) * hs_Z1 + ((1:ℂ) * (((qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qZ1I w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xD10 - hr - I * hi + ((-1:ℂ) * ((qZ1I w c e s ν
      α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxD10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u2i0 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν) - 52 * e ^ (7:ℕ) * s * ν ^ (3:ℕ)
  + 2 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν - 98 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  - 28 * e ^ (6:ℕ) * ν ^ (5:ℕ) + 16 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν
  + 10 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) + 162 * e ^ (5:ℕ) * s * ν ^ (5:ℕ)
  + 10 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν + 44 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 186 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 104 * e ^ (4:ℕ) * ν ^ (7:ℕ)
  - 14 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) - 130 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 44 * e ^ (3:ℕ) * s * ν ^ (7:ℕ) - 2 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 66 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 4 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 60 * e ^ (2:ℕ) * ν ^ (9:ℕ) + 6 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) + 36 * e * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 114 * e * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u2i2 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν) - 52 * e ^ (5:ℕ) * s * ν ^ (3:ℕ)
  + 5 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν - 53 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  - 22 * e ^ (4:ℕ) * ν ^ (5:ℕ) + 9 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν
  + 34 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) + 73 * e ^ (3:ℕ) * s * ν ^ (5:ℕ)
  + 7 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) + 5 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 34 * e ^ (2:ℕ) * ν ^ (7:ℕ) - e * s ^ (5:ℕ) * ν ^ (3:ℕ) - 36 * e * s ^ (3:ℕ) * ν ^ (5:ℕ)
  + 61 * e * s * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u2i3 (e s ν : ℝ) : ℝ :=
  4 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν + 52 * e ^ (4:ℕ) * s * ν ^ (3:ℕ) - 3 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν
  + 35 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) + 26 * e ^ (3:ℕ) * ν ^ (5:ℕ)
  - 7 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν - 42 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 83 * e ^ (2:ℕ) * s * ν ^ (5:ℕ) - 3 * e * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 35 * e * s ^ (2:ℕ) * ν ^ (5:ℕ) - 46 * e * ν ^ (7:ℕ) + s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 6 * s ^ (3:ℕ) * ν ^ (5:ℕ) - 19 * s * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u2r0 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (7:ℕ) * s ^ (4:ℕ)) - 28 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  + 24 * e ^ (7:ℕ) * ν ^ (4:ℕ) - 8 * e ^ (6:ℕ) * s ^ (5:ℕ)
  - 82 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) - 2 * e ^ (6:ℕ) * s * ν ^ (4:ℕ)
  - 4 * e ^ (5:ℕ) * s ^ (6:ℕ) - 54 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  + 10 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) - 108 * e ^ (5:ℕ) * ν ^ (6:ℕ)
  + 8 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ) + 120 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ)
  + 64 * e ^ (4:ℕ) * s * ν ^ (6:ℕ) + 8 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 46 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 206 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 96 * e ^ (3:ℕ) * ν ^ (8:ℕ) - 20 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 22 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 78 * e ^ (2:ℕ) * s * ν ^ (8:ℕ)
  - 12 * e * s ^ (4:ℕ) * ν ^ (6:ℕ) - 120 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) + 36 * e * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u2r2 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (5:ℕ) * s ^ (4:ℕ)) - 28 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  + 24 * e ^ (5:ℕ) * ν ^ (4:ℕ) - 4 * e ^ (4:ℕ) * s ^ (5:ℕ)
  - 53 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) - 13 * e ^ (4:ℕ) * s * ν ^ (4:ℕ)
  - 10 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) - 12 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  - 50 * e ^ (3:ℕ) * ν ^ (6:ℕ) + 6 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 21 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 51 * e ^ (2:ℕ) * s * ν ^ (6:ℕ)
  - 4 * e * s ^ (4:ℕ) * ν ^ (4:ℕ) + 74 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) - 18 * e * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u2r3 (e s ν : ℝ) : ℝ :=
  4 * e ^ (4:ℕ) * s ^ (4:ℕ) + 28 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) - 24 * e ^ (4:ℕ) * ν ^ (4:ℕ)
  + 4 * e ^ (3:ℕ) * s ^ (5:ℕ) + 43 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ)
  + 27 * e ^ (3:ℕ) * s * ν ^ (4:ℕ) + 2 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  + 8 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 54 * e ^ (2:ℕ) * ν ^ (6:ℕ)
  - 4 * e * s ^ (5:ℕ) * ν ^ (2:ℕ) - 9 * e * s ^ (3:ℕ) * ν ^ (4:ℕ) - 89 * e * s * ν ^ (6:ℕ)
  - 2 * s ^ (4:ℕ) * ν ^ (4:ℕ) - 20 * s ^ (2:ℕ) * ν ^ (6:ℕ) + 6 * ν ^ (8:ℕ)
/-- Real part of the numerator of `mb32_2`. -/
def qmb32_2R (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmb32u2r0 e s ν * w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u5r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ₂ * V ^ (3:ℕ)
  + pmb32u2r2 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pmb32u2r3 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u5r8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ₂ * V ^ (3:ℕ)
  + pmb31u5r10 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ)
  + pmb31u5r12 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u5r13 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pxCm10r2 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ)
/-- Imaginary part of the numerator of `mb32_2`. -/
def qmb32_2I (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmb32u2i0 e s ν * w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u5i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ₂ * V ^ (3:ℕ)
  + pmb32u2i2 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pmb32u2i3 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u5i8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ₂ * V ^ (3:ℕ)
  + pmb31u5i10 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ)
  + pmb31u5i12 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u5i13 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pxCm10i2 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ)
/-- Denominator of `mb32_2`. -/
def qmb32_2D (_w _c _e s ν : ℝ) : ℝ := 864 * ν ^ (10:ℕ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_2`. -/
@[tmio M, powerlib_domain] private theorem imb32u2c0 (e s ν : ℝ) :
    (pmb32u2i0 e s ν =
      -(pw00r0 e s ν * pxCm10i0 e s ν)) := by
  simp only [pmb32u2i0, pw00r0, pxCm10i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_2`. -/
@[tmio M, powerlib_domain] private theorem imb32u2c2 (e s ν : ℝ) :
    (pmb32u2i2 e s ν =
      -(pw00r0 e s ν * pxCm10i1 e s ν) + pr0r0 e s ν * pxCm10i0 e s ν) := by
  simp only [pmb32u2i2, pr0r0, pw00r0, pxCm10i0, pxCm10i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_2`. -/
@[tmio M, powerlib_domain] private theorem imb32u2c3 (e s ν : ℝ) :
    (pmb32u2i3 e s ν =
      -(pw00r0 e s ν * pxCm10i2 e s ν) + pl1r0 e s ν * pxCm10i0 e s ν) := by
  simp only [pl1r0, pmb32u2i3, pw00r0, pxCm10i0, pxCm10i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_2`. -/
@[tmio M, powerlib_domain] private theorem imb32u2c9 (e s ν : ℝ) :
    (pmb32u2r0 e s ν =
      -(pw00r0 e s ν * pxCm10r0 e s ν)) := by
  simp only [pmb32u2r0, pw00r0, pxCm10r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_2`. -/
@[tmio M, powerlib_domain] private theorem imb32u2c11 (e s ν : ℝ) :
    (pmb32u2r2 e s ν =
      -(pw00r0 e s ν * pxCm10r1 e s ν) + pr0r0 e s ν * pxCm10r0 e s ν) := by
  simp only [pmb32u2r2, pr0r0, pw00r0, pxCm10r0, pxCm10r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_2`. -/
@[tmio M, powerlib_domain] private theorem imb32u2c12 (e s ν : ℝ) :
    (pmb32u2r3 e s ν =
      -(pw00r0 e s ν * pxCm10r2 e s ν) + pl1r0 e s ν * pxCm10r0 e s ν) := by
  simp only [pl1r0, pmb32u2r3, pw00r0, pxCm10r0, pxCm10r2]; ring
/-- The real part of the step `mb32_2`. -/
@[tmio M, powerlib_domain] private theorem amb32u2r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmb32_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qZcR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qZcI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himb32u2c9_0 := imb32u2c9 e s ν
  have himb32u2c10_0 := imb31u5c18 e s ν
  have himb32u2c11_0 := imb32u2c11 e s ν
  have himb32u2c12_0 := imb32u2c12 e s ν
  have himb32u2c13_0 := imb31u5c23 e s ν
  have himb32u2c14_0 := imb31u5c25 e s ν
  have himb32u2c15_0 := imb31u5c27 e s ν
  have himb32u2c16_0 := imb31u5c28 e s ν
  have himb32u2c17_0 := imb31u5c29 e s ν
  simp only [qZcI, qZcR, qmb32_2R, qxCm10I, qxCm10R]
  linear_combination w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u2c9_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ₂ * V ^ (3:ℕ) * himb32u2c10_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ) * himb32u2c11_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u2c12_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ₂ * V ^ (3:ℕ) * himb32u2c13_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ) * himb32u2c14_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u2c15_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u2c16_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ) * himb32u2c17_0
/-- The imaginary part of the step `mb32_2`. -/
@[tmio M, powerlib_domain] private theorem amb32u2i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmb32_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qZcR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qZcI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himb32u2c0_0 := imb32u2c0 e s ν
  have himb32u2c1_0 := imb31u5c3 e s ν
  have himb32u2c2_0 := imb32u2c2 e s ν
  have himb32u2c3_0 := imb32u2c3 e s ν
  have himb32u2c4_0 := imb31u5c8 e s ν
  have himb32u2c5_0 := imb31u5c10 e s ν
  have himb32u2c6_0 := imb31u5c12 e s ν
  have himb32u2c7_0 := imb31u5c13 e s ν
  have himb32u2c8_0 := imb31u5c14 e s ν
  simp only [qZcI, qZcR, qmb32_2I, qxCm10I, qxCm10R]
  linear_combination w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u2c0_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ₂ * V ^ (3:ℕ) * himb32u2c1_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ) * himb32u2c2_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u2c3_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ₂ * V ^ (3:ℕ) * himb32u2c4_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ) * himb32u2c5_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u2c6_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u2c7_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ) * himb32u2c8_0
/-- The closed form of the step `mb32_2` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gmb32u2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_Zc x_xCm10 :
    ℂ) (hX : X = (1:ℂ) * x_Zc * x_xCm10) (h_Zc : x_Zc * ((qZcD w c e s ν : ℝ) : ℂ) = ((qZcR w c e s
    ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZcI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_xCm10 : x_xCm10 * ((qxCm10D w c e s ν : ℝ) : ℂ) = ((qxCm10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) + ((qxCm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qmb32_2D w c e s ν : ℝ) : ℂ) = ((qmb32_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qmb32_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (amb32u2r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (amb32u2i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qmb32_2D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qZcD w c e s ν * qxCm10D w c
      e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qZcD, qmb32_2D, qxCm10D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_Zc * x_xCm10) * hD0 + ((1:ℂ) * x_xCm10 * ((qxCm10D w c e s ν : ℝ) :
      ℂ)) * h_Zc + ((1:ℂ) * (((qZcR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZcI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xCm10 - hr - I * hi + ((1:ℂ) * ((qZcI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxCm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- Real part of the numerator of `mb32_3`. -/
def qmb32_3R (w c e s ν _α _β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pmb31u7r1 e s ν * w ^ (2:ℕ) * c * γ * k ^ (2:ℕ) * V
/-- Imaginary part of the numerator of `mb32_3`. -/
def qmb32_3I (w c e s ν _α _β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pmb31u7i1 e s ν * w ^ (2:ℕ) * c * γ * k ^ (2:ℕ) * V
/-- Denominator of `mb32_3`. -/
def qmb32_3D (_w _c _e s ν : ℝ) : ℝ := 36 * ν ^ (4:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ)
/-- The real part of the step `mb32_3`. -/
@[tmio M, powerlib_domain] private theorem amb32u3r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmb32_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2) =
      qZfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qZfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himb32u3c1_0 := imb31u7c3 e s ν
  simp only [qZfI, qZfR, qmb32_3R, qxC10I, qxC10R]
  linear_combination w ^ (2:ℕ) * c * γ * k ^ (2:ℕ) * V * himb32u3c1_0
/-- The imaginary part of the step `mb32_3`. -/
@[tmio M, powerlib_domain] private theorem amb32u3i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmb32_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2) =
      qZfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qZfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himb32u3c0_0 := imb31u7c1 e s ν
  simp only [qZfI, qZfR, qmb32_3I, qxC10I, qxC10R]
  linear_combination w ^ (2:ℕ) * c * γ * k ^ (2:ℕ) * V * himb32u3c0_0
/-- The closed form of the step `mb32_3` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gmb32u3 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_Zf x_xC10 :
    ℂ) (hX : X = (1/2:ℂ) * star x_Zf * x_xC10) (h_Zf : x_Zf * ((qZfD w c e s ν : ℝ) : ℂ) = ((qZfR w
    c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_xC10 : x_xC10 * ((qxC10D w c e s ν : ℝ) : ℂ) = ((qxC10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) + ((qxC10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qmb32_3D w c e s ν : ℝ) : ℂ) = ((qmb32_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qmb32_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : ((2:ℂ)) ≠ 0 := by
    have h : (2 : ℝ) ≠ 0 := (by norm_num : (2:ℝ) ≠ 0)
    exact_mod_cast h
  have hs_Zf := rep_star h_Zf
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (amb32u3r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (amb32u3i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qmb32_3D w c e s ν * (2) : ℝ) : ℂ) = (((2:ℝ) * 1 * qZfD w c e s ν * qxC10D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qZfD, qmb32_3D, qxC10D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * star x_Zf * x_xC10) * hD0 + ((1:ℂ) * x_xC10 * ((qxC10D w c e s ν :
      ℝ) : ℂ)) * hs_Zf + ((1:ℂ) * (((qZfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qZfI w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xC10 - hr - I * hi + ((-1:ℂ) * ((qZfI w c e s ν
      α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxC10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u4i0 (e s ν : ℝ) : ℝ :=
  -(12 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν) - 96 * e ^ (7:ℕ) * ν ^ (3:ℕ) - 22 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν
  - 172 * e ^ (6:ℕ) * s * ν ^ (3:ℕ) - 8 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν
  - 194 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) - 1104 * e ^ (5:ℕ) * ν ^ (5:ℕ)
  + 2 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν - 230 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 1840 * e ^ (4:ℕ) * s * ν ^ (5:ℕ) - 38 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 256 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 2016 * e ^ (3:ℕ) * ν ^ (7:ℕ)
  + 74 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) + 656 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 660 * e ^ (2:ℕ) * s * ν ^ (7:ℕ) - 246 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 2154 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) - 3888 * e * ν ^ (9:ℕ) + 144 * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 1872 * s ^ (3:ℕ) * ν ^ (7:ℕ) + 3888 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u4i2 (e s ν : ℝ) : ℝ :=
  -(12 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν) - 96 * e ^ (5:ℕ) * ν ^ (3:ℕ) - 11 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν
  - 86 * e ^ (4:ℕ) * s * ν ^ (3:ℕ) + e ^ (3:ℕ) * s ^ (4:ℕ) * ν
  - 119 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) - 1032 * e ^ (3:ℕ) * ν ^ (5:ℕ)
  - 95 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) - 638 * e ^ (2:ℕ) * s * ν ^ (5:ℕ)
  + 61 * e * s ^ (4:ℕ) * ν ^ (3:ℕ) + 997 * e * s ^ (2:ℕ) * ν ^ (5:ℕ) + 3096 * e * ν ^ (7:ℕ)
  - 72 * s ^ (3:ℕ) * ν ^ (5:ℕ) - 792 * s * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u4i3 (e s ν : ℝ) : ℝ :=
  12 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν + 96 * e ^ (4:ℕ) * ν ^ (3:ℕ) + 9 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν
  + 66 * e ^ (3:ℕ) * s * ν ^ (3:ℕ) - 3 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν
  + 21 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) + 408 * e ^ (2:ℕ) * ν ^ (5:ℕ)
  + 47 * e * s ^ (3:ℕ) * ν ^ (3:ℕ) + 314 * e * s * ν ^ (5:ℕ) - 25 * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 295 * s ^ (2:ℕ) * ν ^ (5:ℕ) - 360 * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u4r0 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (7:ℕ) * s ^ (3:ℕ)) - 40 * e ^ (7:ℕ) * s * ν ^ (2:ℕ) - 8 * e ^ (6:ℕ) * s ^ (4:ℕ)
  - 86 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) - 48 * e ^ (6:ℕ) * ν ^ (4:ℕ)
  - 4 * e ^ (5:ℕ) * s ^ (5:ℕ) - 98 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ)
  - 556 * e ^ (5:ℕ) * s * ν ^ (4:ℕ) - 116 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 1388 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) - 1920 * e ^ (4:ℕ) * ν ^ (6:ℕ)
  - 64 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ) - 1018 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ)
  - 2856 * e ^ (3:ℕ) * s * ν ^ (6:ℕ) - 252 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 2094 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) - 144 * e ^ (2:ℕ) * ν ^ (8:ℕ)
  - 132 * e * s ^ (5:ℕ) * ν ^ (4:ℕ) - 1932 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 5220 * e * s * ν ^ (8:ℕ)
  - 360 * s ^ (4:ℕ) * ν ^ (6:ℕ) - 3384 * s ^ (2:ℕ) * ν ^ (8:ℕ) - 5184 * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u4r2 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (5:ℕ) * s ^ (3:ℕ)) - 40 * e ^ (5:ℕ) * s * ν ^ (2:ℕ) - 4 * e ^ (4:ℕ) * s ^ (4:ℕ)
  - 43 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) - 24 * e ^ (4:ℕ) * ν ^ (4:ℕ)
  - 46 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) - 454 * e ^ (3:ℕ) * s * ν ^ (4:ℕ)
  - 52 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) - 703 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  - 1464 * e ^ (2:ℕ) * ν ^ (6:ℕ) - 54 * e * s ^ (3:ℕ) * ν ^ (4:ℕ) - 174 * e * s * ν ^ (6:ℕ)
  + 12 * s ^ (4:ℕ) * ν ^ (4:ℕ) + 444 * s ^ (2:ℕ) * ν ^ (6:ℕ) + 2592 * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u4r3 (e s ν : ℝ) : ℝ :=
  4 * e ^ (4:ℕ) * s ^ (3:ℕ) + 40 * e ^ (4:ℕ) * s * ν ^ (2:ℕ) + 4 * e ^ (3:ℕ) * s ^ (4:ℕ)
  + 49 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) + 72 * e ^ (3:ℕ) * ν ^ (4:ℕ)
  + 26 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) + 242 * e ^ (2:ℕ) * s * ν ^ (4:ℕ)
  + 26 * e * s ^ (4:ℕ) * ν ^ (2:ℕ) + 353 * e * s ^ (2:ℕ) * ν ^ (4:ℕ) + 744 * e * ν ^ (6:ℕ)
  + 60 * s ^ (3:ℕ) * ν ^ (4:ℕ) + 450 * s * ν ^ (6:ℕ)
/-- Real part of the numerator of `mb32_4`. -/
def qmb32_4R (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmb32u4r0 e s ν * w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u9r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ₂ * V ^ (3:ℕ)
  + pmb32u4r2 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pmb32u4r3 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u9r8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ₂ * V ^ (3:ℕ)
  + pmb31u9r10 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ)
  + pmb31u9r12 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u9r13 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u9r14 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ)
/-- Imaginary part of the numerator of `mb32_4`. -/
def qmb32_4I (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmb32u4i0 e s ν * w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u9i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ₂ * V ^ (3:ℕ)
  + pmb32u4i2 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pmb32u4i3 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u9i8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ₂ * V ^ (3:ℕ)
  + pmb31u9i10 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ)
  + pmb31u9i12 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u9i13 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u9i14 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ)
/-- Denominator of `mb32_4`. -/
def qmb32_4D (_w _c _e s ν : ℝ) : ℝ := 51840 * ν ^ (10:ℕ) * (fS4 s ν) ^ (2:ℕ) * (fS9 s ν) * (fS16 s
    ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_4`. -/
@[tmio M, powerlib_domain] private theorem imb32u4c0 (e s ν : ℝ) :
    ((fS4 s ν) * pmb32u4i0 e s ν =
      -(pw20r0 e s ν * pxC30i0 e s ν) + pw20i0 e s ν * pxC30r0 e s ν) := by
  simp only [fS4, pmb32u4i0, pw20i0, pw20r0, pxC30i0, pxC30r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_4`. -/
@[tmio M, powerlib_domain] private theorem imb32u4c2 (e s ν : ℝ) :
    ((fS4 s ν) * pmb32u4i2 e s ν =
      -(pw20r0 e s ν * pxC30i1 e s ν) - pw20r1 e s ν * pxC30i0 e s ν
      + pw20i0 e s ν * pxC30r1 e s ν + pw20i1 e s ν * pxC30r0 e s ν) := by
  simp only [fS4, pmb32u4i2, pw20i0, pw20i1, pw20r0, pw20r1, pxC30i0, pxC30i1, pxC30r0, pxC30r1];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_4`. -/
@[tmio M, powerlib_domain] private theorem imb32u4c3 (e s ν : ℝ) :
    ((fS4 s ν) * pmb32u4i3 e s ν =
      -(pw20r0 e s ν * pC3yi2 e s ν) - pw20r2 e s ν * pxC30i0 e s ν + pw20i0 e s ν * pC3yr2 e s ν
      + pw20i2 e s ν * pxC30r0 e s ν) := by
  simp only [fS4, pC3yi2, pC3yr2, pmb32u4i3, pw20i0, pw20i2, pw20r0, pw20r2, pxC30i0, pxC30r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_4`. -/
@[tmio M, powerlib_domain] private theorem imb32u4c9 (e s ν : ℝ) :
    ((fS4 s ν) * pmb32u4r0 e s ν =
      -(pw20r0 e s ν * pxC30r0 e s ν) - pw20i0 e s ν * pxC30i0 e s ν) := by
  simp only [fS4, pmb32u4r0, pw20i0, pw20r0, pxC30i0, pxC30r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_4`. -/
@[tmio M, powerlib_domain] private theorem imb32u4c11 (e s ν : ℝ) :
    ((fS4 s ν) * pmb32u4r2 e s ν =
      -(pw20r0 e s ν * pxC30r1 e s ν) - pw20r1 e s ν * pxC30r0 e s ν
      - pw20i0 e s ν * pxC30i1 e s ν - pw20i1 e s ν * pxC30i0 e s ν) := by
  simp only [fS4, pmb32u4r2, pw20i0, pw20i1, pw20r0, pw20r1, pxC30i0, pxC30i1, pxC30r0, pxC30r1];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_4`. -/
@[tmio M, powerlib_domain] private theorem imb32u4c12 (e s ν : ℝ) :
    ((fS4 s ν) * pmb32u4r3 e s ν =
      -(pw20r0 e s ν * pC3yr2 e s ν) - pw20r2 e s ν * pxC30r0 e s ν - pw20i0 e s ν * pC3yi2 e s ν
      - pw20i2 e s ν * pxC30i0 e s ν) := by
  simp only [fS4, pC3yi2, pC3yr2, pmb32u4r3, pw20i0, pw20i2, pw20r0, pw20r2, pxC30i0, pxC30r0]; ring
/-- The real part of the step `mb32_4`. -/
@[tmio M, powerlib_domain] private theorem amb32u4r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmb32_4R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS4 s ν)) =
      qZsR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC30R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qZsI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himb32u4c9_0 := imb32u4c9 e s ν
  have himb32u4c10_0 := imb31u9c18 e s ν
  have himb32u4c11_0 := imb32u4c11 e s ν
  have himb32u4c12_0 := imb32u4c12 e s ν
  have himb32u4c13_0 := imb31u9c23 e s ν
  have himb32u4c14_0 := imb31u9c25 e s ν
  have himb32u4c15_0 := imb31u9c27 e s ν
  have himb32u4c16_0 := imb31u9c28 e s ν
  have himb32u4c17_0 := imb31u9c29 e s ν
  simp only [qZsI, qZsR, qmb32_4R, qxC30I, qxC30R]
  linear_combination w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u4c9_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ₂ * V ^ (3:ℕ) * himb32u4c10_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ) * himb32u4c11_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u4c12_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ₂ * V ^ (3:ℕ) * himb32u4c13_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ) * himb32u4c14_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u4c15_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u4c16_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ) * himb32u4c17_0
/-- The imaginary part of the step `mb32_4`. -/
@[tmio M, powerlib_domain] private theorem amb32u4i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmb32_4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS4 s ν)) =
      qZsR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qZsI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC30R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himb32u4c0_0 := imb32u4c0 e s ν
  have himb32u4c1_0 := imb31u9c3 e s ν
  have himb32u4c2_0 := imb32u4c2 e s ν
  have himb32u4c3_0 := imb32u4c3 e s ν
  have himb32u4c4_0 := imb31u9c8 e s ν
  have himb32u4c5_0 := imb31u9c10 e s ν
  have himb32u4c6_0 := imb31u9c12 e s ν
  have himb32u4c7_0 := imb31u9c13 e s ν
  have himb32u4c8_0 := imb31u9c14 e s ν
  simp only [qZsI, qZsR, qmb32_4I, qxC30I, qxC30R]
  linear_combination w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u4c0_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ₂ * V ^ (3:ℕ) * himb32u4c1_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ) * himb32u4c2_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u4c3_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ₂ * V ^ (3:ℕ) * himb32u4c4_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ) * himb32u4c5_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u4c6_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u4c7_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ) * himb32u4c8_0
/-- The closed form of the step `mb32_4` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gmb32u4 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_Zs x_xC30 : ℂ) (hX : X = (1/2:ℂ) * star x_Zs * x_xC30) (h_Zs : x_Zs * ((qZsD w c e s ν : ℝ) :
    ℂ) = ((qZsR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZsI w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) (h_xC30 : x_xC30 * ((qxC30D w c e s ν : ℝ) : ℂ) = ((qxC30R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxC30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qmb32_4D w c e s ν : ℝ) : ℂ) = ((qmb32_4R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qmb32_4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fS4 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fS4 s ν) : ℝ) ≠ 0 := fS4_ne s hν
    exact_mod_cast h
  have hs_Zs := rep_star h_Zs
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (amb32u4r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (amb32u4i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qmb32_4D w c e s ν * ((fS4 s ν)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qZsD w c e s ν * qxC30D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qZsD, qmb32_4D, qxC30D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * star x_Zs * x_xC30) * hD0 + ((1:ℂ) * x_xC30 * ((qxC30D w c e s ν :
      ℝ) : ℂ)) * hs_Zs + ((1:ℂ) * (((qZsR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qZsI w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xC30 - hr - I * hi + ((-1:ℂ) * ((qZsI w c e s ν
      α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxC30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u5i1 (e s ν : ℝ) : ℝ :=
  448 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν + 7744 * e ^ (7:ℕ) * s * ν ^ (3:ℕ)
  + 888 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν + 15648 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  + 432 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν + 7616 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 7744 * e ^ (5:ℕ) * s * ν ^ (5:ℕ) - 8 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν
  + 940 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) + 14640 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 23040 * e ^ (4:ℕ) * ν ^ (7:ℕ) + 1002 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 17176 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 26624 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  - 226 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ) - 5644 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 63120 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ) - 69120 * e ^ (2:ℕ) * ν ^ (9:ℕ)
  + 1074 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) + 17496 * e * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 10752 * e * s * ν ^ (9:ℕ) - 56 * s ^ (6:ℕ) * ν ^ (5:ℕ) - 368 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 20352 * s ^ (2:ℕ) * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u5i2 (e s ν : ℝ) : ℝ :=
  180 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) + 2880 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 195 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) + 3060 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 960 * e ^ (3:ℕ) * s * ν ^ (7:ℕ) + 15 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 120 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 1920 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 285 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) + 5340 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) + 12480 * e * s * ν ^ (9:ℕ)
  - 60 * s ^ (6:ℕ) * ν ^ (5:ℕ) - 1800 * s ^ (4:ℕ) * ν ^ (7:ℕ) - 13440 * s ^ (2:ℕ) * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u5i3 (e s ν : ℝ) : ℝ :=
  -(324 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)) - 7056 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 23040 * e ^ (4:ℕ) * ν ^ (7:ℕ) - 138 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 3480 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 11712 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  + 186 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ) + 4908 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 33936 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ) + 69120 * e ^ (2:ℕ) * ν ^ (9:ℕ)
  - 282 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) - 8952 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 31296 * e * s * ν ^ (9:ℕ)
  - 48 * s ^ (6:ℕ) * ν ^ (5:ℕ) - 240 * s ^ (4:ℕ) * ν ^ (7:ℕ) - 192 * s ^ (2:ℕ) * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u5i5 (e s ν : ℝ) : ℝ :=
  448 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν + 7744 * e ^ (5:ℕ) * s * ν ^ (3:ℕ)
  + 494 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν + 8744 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  - 3840 * e ^ (4:ℕ) * ν ^ (5:ℕ) + 46 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν
  + 1256 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) - 32 * e ^ (3:ℕ) * s * ν ^ (5:ℕ)
  + 920 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) + 16592 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 23040 * e ^ (2:ℕ) * ν ^ (7:ℕ) - 119 * e * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 2708 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) - 24384 * e * s * ν ^ (7:ℕ) + 168 * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 2688 * s ^ (2:ℕ) * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u5i6 (e s ν : ℝ) : ℝ :=
  60 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) + 960 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 15 * e * s ^ (5:ℕ) * ν ^ (3:ℕ) + 180 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) - 960 * e * s * ν ^ (7:ℕ)
  + 120 * s ^ (4:ℕ) * ν ^ (5:ℕ) + 1920 * s ^ (2:ℕ) * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u5i7 (e s ν : ℝ) : ℝ :=
  -(448 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν) - 7744 * e ^ (4:ℕ) * s * ν ^ (3:ℕ)
  - 386 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν - 7064 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  - 3840 * e ^ (3:ℕ) * ν ^ (5:ℕ) + 62 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν
  + 936 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) - 32 * e ^ (2:ℕ) * s * ν ^ (5:ℕ)
  - 568 * e * s ^ (4:ℕ) * ν ^ (3:ℕ) - 10816 * e * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 100 * s ^ (5:ℕ) * ν ^ (3:ℕ) + 1840 * s ^ (3:ℕ) * ν ^ (5:ℕ) + 960 * s * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u5i8 (e s ν : ℝ) : ℝ :=
  -(162 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)) - 3528 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 11520 * e ^ (2:ℕ) * ν ^ (7:ℕ) + 99 * e * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 1764 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) + 5472 * e * s * ν ^ (7:ℕ) + 72 * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 288 * s ^ (2:ℕ) * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u5i9 (e s ν : ℝ) : ℝ :=
  102 * e * s ^ (4:ℕ) * ν ^ (3:ℕ) + 2568 * e * s ^ (2:ℕ) * ν ^ (5:ℕ) + 11520 * e * ν ^ (7:ℕ)
  - 72 * s ^ (5:ℕ) * ν ^ (3:ℕ) - 1632 * s ^ (3:ℕ) * ν ^ (5:ℕ) - 6816 * s * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u5r1 (e s ν : ℝ) : ℝ :=
  116 * e ^ (7:ℕ) * s ^ (4:ℕ) + 1520 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 7680 * e ^ (7:ℕ) * ν ^ (4:ℕ) + 232 * e ^ (6:ℕ) * s ^ (5:ℕ)
  + 3104 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) - 15488 * e ^ (6:ℕ) * s * ν ^ (4:ℕ)
  + 116 * e ^ (5:ℕ) * s ^ (6:ℕ) + 1532 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 9456 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 7680 * e ^ (5:ℕ) * ν ^ (6:ℕ)
  + 354 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ) + 4952 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ)
  + 4160 * e ^ (4:ℕ) * s * ν ^ (6:ℕ) + 406 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 6712 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 3936 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 61440 * e ^ (3:ℕ) * ν ^ (8:ℕ) - 282 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 9944 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 18496 * e ^ (2:ℕ) * s * ν ^ (8:ℕ)
  + 128 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) - 32 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 34720 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 46080 * e * ν ^ (10:ℕ) + 100 * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 4304 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 20736 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u5r2 (e s ν : ℝ) : ℝ :=
  45 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ) + 540 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ)
  - 2880 * e ^ (4:ℕ) * s * ν ^ (6:ℕ) + 45 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 480 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 3840 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 75 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 1140 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 960 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) + 120 * e * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 2220 * e * s ^ (4:ℕ) * ν ^ (6:ℕ) + 4800 * e * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 30 * s ^ (5:ℕ) * ν ^ (6:ℕ) + 600 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 17280 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u5r3 (e s ν : ℝ) : ℝ :=
  -(174 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)) - 3624 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ)
  - 11712 * e ^ (4:ℕ) * s * ν ^ (6:ℕ) - 174 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 4020 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 19056 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 23040 * e ^ (3:ℕ) * ν ^ (8:ℕ) + 186 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 3288 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 10176 * e ^ (2:ℕ) * s * ν ^ (8:ℕ)
  + 60 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 1452 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 22128 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) + 69120 * e * ν ^ (10:ℕ) + 216 * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 1440 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 2304 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u5r5 (e s ν : ℝ) : ℝ :=
  116 * e ^ (5:ℕ) * s ^ (4:ℕ) + 1520 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 7680 * e ^ (5:ℕ) * ν ^ (4:ℕ) + 116 * e ^ (4:ℕ) * s ^ (5:ℕ)
  + 1392 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) - 11744 * e ^ (4:ℕ) * s * ν ^ (4:ℕ)
  - 66 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) - 3384 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  - 3840 * e ^ (3:ℕ) * ν ^ (6:ℕ) + 323 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 5412 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 2176 * e ^ (2:ℕ) * s * ν ^ (6:ℕ)
  + 76 * e * s ^ (4:ℕ) * ν ^ (4:ℕ) + 256 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) + 30720 * e * ν ^ (8:ℕ)
  + 42 * s ^ (5:ℕ) * ν ^ (4:ℕ) + 504 * s ^ (3:ℕ) * ν ^ (6:ℕ) - 2688 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u5r6 (e s ν : ℝ) : ℝ :=
  15 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ) + 180 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ)
  - 960 * e ^ (2:ℕ) * s * ν ^ (6:ℕ) - 60 * e * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 960 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) + 30 * s ^ (5:ℕ) * ν ^ (4:ℕ) + 360 * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 1920 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u5r7 (e s ν : ℝ) : ℝ :=
  -(116 * e ^ (4:ℕ) * s ^ (4:ℕ)) - 1520 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  + 7680 * e ^ (4:ℕ) * ν ^ (4:ℕ) - 116 * e ^ (3:ℕ) * s ^ (5:ℕ)
  - 1776 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) + 3872 * e ^ (3:ℕ) * s * ν ^ (4:ℕ)
  - 194 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) - 3128 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  - 3840 * e ^ (2:ℕ) * ν ^ (6:ℕ) - 154 * e * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 2232 * e * s ^ (3:ℕ) * ν ^ (4:ℕ) + 10624 * e * s * ν ^ (6:ℕ) - 260 * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 5360 * s ^ (2:ℕ) * ν ^ (6:ℕ) - 7680 * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u5r8 (e s ν : ℝ) : ℝ :=
  -(87 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)) - 1812 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ)
  - 5856 * e ^ (2:ℕ) * s * ν ^ (6:ℕ) - 234 * e * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 3816 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) - 11520 * e * ν ^ (8:ℕ) + 12 * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 48 * s ^ (3:ℕ) * ν ^ (6:ℕ) - 384 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32u5r9 (e s ν : ℝ) : ℝ :=
  72 * e * s ^ (5:ℕ) * ν ^ (2:ℕ) + 1632 * e * s ^ (3:ℕ) * ν ^ (4:ℕ) + 6816 * e * s * ν ^ (6:ℕ)
  + 102 * s ^ (4:ℕ) * ν ^ (4:ℕ) + 2568 * s ^ (2:ℕ) * ν ^ (6:ℕ) + 11520 * ν ^ (8:ℕ)
/-- Real part of the numerator of `mb32_5`. -/
def qmb32_5R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pmb31u11r1 e s ν * w ^ (2:ℕ) * c * γ * k ^ (2:ℕ) * V
  + pmb32u5r1 e s ν * w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb32u5r2 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * γ * β₂ * V ^ (3:ℕ)
  + pmb32u5r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ₂ * V ^ (3:ℕ)
  - pmb31u11r9 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ * V ^ (3:ℕ)
  + pmb32u5r5 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pmb32u5r6 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * γ * α₂ * V ^ (3:ℕ)
  + pmb32u5r7 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb32u5r8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ₂ * V ^ (3:ℕ)
  + pmb32u5r9 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ)
  + pmb31u11r18 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u11r19 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u11r20 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ)
/-- Imaginary part of the numerator of `mb32_5`. -/
def qmb32_5I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pmb31u11i1 e s ν * w ^ (2:ℕ) * c * γ * k ^ (2:ℕ) * V
  + pmb32u5i1 e s ν * w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb32u5i2 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * γ * β₂ * V ^ (3:ℕ)
  + pmb32u5i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ₂ * V ^ (3:ℕ)
  - pmb31u11i9 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ * V ^ (3:ℕ)
  + pmb32u5i5 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pmb32u5i6 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * γ * α₂ * V ^ (3:ℕ)
  + pmb32u5i7 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb32u5i8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ₂ * V ^ (3:ℕ)
  + pmb32u5i9 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ)
  + pmb31u11i18 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u11i19 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u11i20 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ)
/-- Denominator of `mb32_5`. -/
def qmb32_5D (_w _c _e s ν : ℝ) : ℝ := 19440 * ν ^ (10:ℕ) * s * (fS4 s ν) ^ (3:ℕ) * (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c1 (e s ν : ℝ) :
    (pmb32u5i1 e s ν =
      pv10r1 e s ν * pu1r0 e s ν + pv10i1 e s ν * pr0r0 e s ν) := by
  simp only [pmb32u5i1, pr0r0, pu1r0, pv10i1, pv10r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c2 (e s ν : ℝ) :
    (pmb32u5i2 e s ν =
      pv10r2 e s ν * pu1r0 e s ν + pv10i2 e s ν * pr0r0 e s ν) := by
  simp only [pmb32u5i2, pr0r0, pu1r0, pv10i2, pv10r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c3 (e s ν : ℝ) :
    (pmb32u5i3 e s ν =
      -(pZ3fr3 e s ν * pu1r0 e s ν) - pZ3fi3 e s ν * pr0r0 e s ν) := by
  simp only [pZ3fi3, pZ3fr3, pmb32u5i3, pr0r0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c4 (e s ν : ℝ) :
    (-(pmb31u11i9 e s ν) =
      pX3fr9 e s ν * pu1r0 e s ν + pX3fi9 e s ν * pr0r0 e s ν) := by
  simp only [pX3fi9, pX3fr9, pmb31u11i9, pr0r0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c5 (e s ν : ℝ) :
    (pmb32u5i5 e s ν =
      pv10r3 e s ν * pu1r0 e s ν + pv10i3 e s ν * pr0r0 e s ν) := by
  simp only [pmb32u5i5, pr0r0, pu1r0, pv10i3, pv10r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c6 (e s ν : ℝ) :
    (pmb32u5i6 e s ν =
      pv10r4 e s ν * pu1r0 e s ν + pv10i4 e s ν * pr0r0 e s ν) := by
  simp only [pmb32u5i6, pr0r0, pu1r0, pv10i4, pv10r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c7 (e s ν : ℝ) :
    (pmb32u5i7 e s ν =
      pv10r5 e s ν * pu1r0 e s ν + pv10i5 e s ν * pr0r0 e s ν) := by
  simp only [pmb32u5i7, pr0r0, pu1r0, pv10i5, pv10r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c8 (e s ν : ℝ) :
    (pmb32u5i8 e s ν =
      -(pY3fr7 e s ν * pu1r0 e s ν) - pY3fi7 e s ν * pr0r0 e s ν) := by
  simp only [pY3fi7, pY3fr7, pmb32u5i8, pr0r0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c9 (e s ν : ℝ) :
    (pmb32u5i9 e s ν =
      -(pZ3fr9 e s ν * pu1r0 e s ν) - pZ3fi9 e s ν * pr0r0 e s ν) := by
  simp only [pZ3fi9, pZ3fr9, pmb32u5i9, pr0r0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c14 (e s ν : ℝ) :
    (pmb32u5r1 e s ν =
      -(pv10r1 e s ν * pr0r0 e s ν) + pv10i1 e s ν * pu1r0 e s ν) := by
  simp only [pmb32u5r1, pr0r0, pu1r0, pv10i1, pv10r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c15 (e s ν : ℝ) :
    (pmb32u5r2 e s ν =
      -(pv10r2 e s ν * pr0r0 e s ν) + pv10i2 e s ν * pu1r0 e s ν) := by
  simp only [pmb32u5r2, pr0r0, pu1r0, pv10i2, pv10r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c16 (e s ν : ℝ) :
    (pmb32u5r3 e s ν =
      pZ3fr3 e s ν * pr0r0 e s ν - pZ3fi3 e s ν * pu1r0 e s ν) := by
  simp only [pZ3fi3, pZ3fr3, pmb32u5r3, pr0r0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c17 (e s ν : ℝ) :
    (-(pmb31u11r9 e s ν) =
      -(pX3fr9 e s ν * pr0r0 e s ν) + pX3fi9 e s ν * pu1r0 e s ν) := by
  simp only [pX3fi9, pX3fr9, pmb31u11r9, pr0r0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c18 (e s ν : ℝ) :
    (pmb32u5r5 e s ν =
      -(pv10r3 e s ν * pr0r0 e s ν) + pv10i3 e s ν * pu1r0 e s ν) := by
  simp only [pmb32u5r5, pr0r0, pu1r0, pv10i3, pv10r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c19 (e s ν : ℝ) :
    (pmb32u5r6 e s ν =
      -(pv10r4 e s ν * pr0r0 e s ν) + pv10i4 e s ν * pu1r0 e s ν) := by
  simp only [pmb32u5r6, pr0r0, pu1r0, pv10i4, pv10r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c20 (e s ν : ℝ) :
    (pmb32u5r7 e s ν =
      -(pv10r5 e s ν * pr0r0 e s ν) + pv10i5 e s ν * pu1r0 e s ν) := by
  simp only [pmb32u5r7, pr0r0, pu1r0, pv10i5, pv10r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c21 (e s ν : ℝ) :
    (pmb32u5r8 e s ν =
      pY3fr7 e s ν * pr0r0 e s ν - pY3fi7 e s ν * pu1r0 e s ν) := by
  simp only [pY3fi7, pY3fr7, pmb32u5r8, pr0r0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem imb32u5c22 (e s ν : ℝ) :
    (pmb32u5r9 e s ν =
      pZ3fr9 e s ν * pr0r0 e s ν - pZ3fi9 e s ν * pu1r0 e s ν) := by
  simp only [pZ3fi9, pZ3fr9, pmb32u5r9, pr0r0, pu1r0]; ring
/-- The real part of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem amb32u5r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmb32_5R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qZ3fR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qZ3fI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himb32u5c13_0 := imb31u11c22 e s ν
  have himb32u5c14_0 := imb32u5c14 e s ν
  have himb32u5c15_0 := imb32u5c15 e s ν
  have himb32u5c16_0 := imb32u5c16 e s ν
  have himb32u5c17_0 := imb32u5c17 e s ν
  have himb32u5c18_0 := imb32u5c18 e s ν
  have himb32u5c19_0 := imb32u5c19 e s ν
  have himb32u5c20_0 := imb32u5c20 e s ν
  have himb32u5c21_0 := imb32u5c21 e s ν
  have himb32u5c22_0 := imb32u5c22 e s ν
  have himb32u5c23_0 := imb31u11c39 e s ν
  have himb32u5c24_0 := imb31u11c40 e s ν
  have himb32u5c25_0 := imb31u11c41 e s ν
  simp only [qZ3fI, qZ3fR, qmb32_5R, qr0I, qr0R]
  linear_combination w ^ (2:ℕ) * c * γ * k ^ (2:ℕ) * V * himb32u5c13_0
    + w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u5c14_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * γ * β₂ * V ^ (3:ℕ) * himb32u5c15_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ₂ * V ^ (3:ℕ) * himb32u5c16_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ * V ^ (3:ℕ) * himb32u5c17_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ) * himb32u5c18_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * γ * α₂ * V ^ (3:ℕ) * himb32u5c19_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u5c20_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ₂ * V ^ (3:ℕ) * himb32u5c21_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ) * himb32u5c22_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u5c23_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u5c24_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ) * himb32u5c25_0
/-- The imaginary part of the step `mb32_5`. -/
@[tmio M, powerlib_domain] private theorem amb32u5i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmb32_5I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qZ3fR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qZ3fI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himb32u5c0_0 := imb31u11c1 e s ν
  have himb32u5c1_0 := imb32u5c1 e s ν
  have himb32u5c2_0 := imb32u5c2 e s ν
  have himb32u5c3_0 := imb32u5c3 e s ν
  have himb32u5c4_0 := imb32u5c4 e s ν
  have himb32u5c5_0 := imb32u5c5 e s ν
  have himb32u5c6_0 := imb32u5c6 e s ν
  have himb32u5c7_0 := imb32u5c7 e s ν
  have himb32u5c8_0 := imb32u5c8 e s ν
  have himb32u5c9_0 := imb32u5c9 e s ν
  have himb32u5c10_0 := imb31u11c18 e s ν
  have himb32u5c11_0 := imb31u11c19 e s ν
  have himb32u5c12_0 := imb31u11c20 e s ν
  simp only [qZ3fI, qZ3fR, qmb32_5I, qr0I, qr0R]
  linear_combination w ^ (2:ℕ) * c * γ * k ^ (2:ℕ) * V * himb32u5c0_0
    + w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u5c1_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * γ * β₂ * V ^ (3:ℕ) * himb32u5c2_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ₂ * V ^ (3:ℕ) * himb32u5c3_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ * V ^ (3:ℕ) * himb32u5c4_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ) * himb32u5c5_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * γ * α₂ * V ^ (3:ℕ) * himb32u5c6_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u5c7_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ₂ * V ^ (3:ℕ) * himb32u5c8_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ) * himb32u5c9_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ) * himb32u5c10_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ) * himb32u5c11_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ) * himb32u5c12_0
/-- The closed form of the step `mb32_5` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gmb32u5 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_Z3f x_r0 :
    ℂ) (hX : X = (1/2:ℂ) * star x_Z3f * x_r0) (h_Z3f : x_Z3f * ((qZ3fD w c e s ν : ℝ) : ℂ) =
    ((qZ3fR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZ3fI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_r0 : x_r0 * ((qr0D w c e s ν : ℝ) : ℂ) = ((qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) + ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qmb32_5D w c e s ν : ℝ) : ℂ) = ((qmb32_5R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qmb32_5I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hs_Z3f := rep_star h_Z3f
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (amb32u5r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (amb32u5i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qmb32_5D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qZ3fD w c e s ν * qr0D w c e
      s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qZ3fD, qmb32_5D, qr0D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * star x_Z3f * x_r0) * hD0 + ((1:ℂ) * x_r0 * ((qr0D w c e s ν : ℝ) :
      ℂ)) * hs_Z3f + ((1:ℂ) * (((qZ3fR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qZ3fI w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_r0 - hr - I * hi + ((-1:ℂ) * ((qZ3fI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32i0 (e s ν : ℝ) : ℝ :=
  375840 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (7:ℕ) + 14518080 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (9:ℕ)
  + 202224960 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (11:ℕ)
  + 1286732160 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (13:ℕ)
  + 4165748640 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (15:ℕ)
  + 9004138560 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (17:ℕ)
  + 13404072960 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (19:ℕ)
  + 8960025600 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (21:ℕ) - 2090188800 * e ^ (3:ℕ) * s * ν ^ (23:ℕ)
  + 185760 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (7:ℕ) + 5814720 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (9:ℕ)
  + 49135680 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (11:ℕ)
  - 25384320 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (13:ℕ)
  - 1547324640 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (15:ℕ)
  - 3406052160 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (17:ℕ)
  - 2394178560 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (19:ℕ)
  - 9603671040 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (21:ℕ)
  - 19886653440 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (23:ℕ) + 272160 * e * s ^ (17:ℕ) * ν ^ (9:ℕ)
  + 11707200 * e * s ^ (15:ℕ) * ν ^ (11:ℕ) + 190313280 * e * s ^ (13:ℕ) * ν ^ (13:ℕ)
  + 1478701440 * e * s ^ (11:ℕ) * ν ^ (15:ℕ) + 5584494240 * e * s ^ (9:ℕ) * ν ^ (17:ℕ)
  + 8341738560 * e * s ^ (7:ℕ) * ν ^ (19:ℕ) - 2831846400 * e * s ^ (5:ℕ) * ν ^ (21:ℕ)
  - 13517798400 * e * s ^ (3:ℕ) * ν ^ (23:ℕ) + 4120657920 * e * s * ν ^ (25:ℕ)
  + 231840 * s ^ (18:ℕ) * ν ^ (9:ℕ) + 6840000 * s ^ (16:ℕ) * ν ^ (11:ℕ)
  + 43375680 * s ^ (14:ℕ) * ν ^ (13:ℕ) - 326079360 * s ^ (12:ℕ) * ν ^ (15:ℕ)
  - 4291434720 * s ^ (10:ℕ) * ν ^ (17:ℕ) - 13952232000 * s ^ (8:ℕ) * ν ^ (19:ℕ)
  - 21199933440 * s ^ (6:ℕ) * ν ^ (21:ℕ) - 14580311040 * s ^ (4:ℕ) * ν ^ (23:ℕ)
  + 179159040 * s ^ (2:ℕ) * ν ^ (25:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32i1 (e s ν : ℝ) : ℝ :=
  7640 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν + 244888 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ)
  + 1301456 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) - 21035728 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 229534472 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ) - 712139848 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 808321824 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) - 303616512 * e ^ (7:ℕ) * s * ν ^ (15:ℕ)
  + 20868 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν + 735972 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 6273624 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) - 19653048 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 407433612 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  - 1410565740 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 1684634640 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 686150784 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) - 29859840 * e ^ (6:ℕ) * ν ^ (17:ℕ)
  + 18816 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν + 771238 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  + 10398710 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) + 56918548 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 166907116 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ) + 646660910 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 2051287294 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 2523974904 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 999713664 * e ^ (5:ℕ) * s * ν ^ (17:ℕ)
  + 5588 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν + 308581 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ)
  + 6791657 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ) + 77186678 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ)
  + 488861542 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 1807620161 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  + 3827692653 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 4085356980 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  + 1945719360 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) + 298598400 * e ^ (4:ℕ) * ν ^ (19:ℕ)
  + 14556 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) + 716768 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 8610460 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) + 8170928 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 275415724 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  - 1078948640 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 1403573836 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 686793456 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) - 86489856 * e ^ (3:ℕ) * s * ν ^ (19:ℕ)
  - 13871 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) - 637189 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  - 12381320 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) - 123323378 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  - 638221039 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  - 1620879617 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  - 2128033578 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 2097193176 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 1690440192 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) - 627056640 * e ^ (2:ℕ) * ν ^ (21:ℕ)
  + 28716 * e * s ^ (17:ℕ) * ν ^ (5:ℕ) + 1420674 * e * s ^ (15:ℕ) * ν ^ (7:ℕ)
  + 24130398 * e * s ^ (13:ℕ) * ν ^ (9:ℕ) + 178464204 * e * s ^ (11:ℕ) * ν ^ (11:ℕ)
  + 611054376 * e * s ^ (9:ℕ) * ν ^ (13:ℕ) + 858714330 * e * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 193362450 * e * s ^ (5:ℕ) * ν ^ (17:ℕ) - 1201254408 * e * s ^ (3:ℕ) * ν ^ (19:ℕ)
  - 604506240 * e * s * ν ^ (21:ℕ) - 1531 * s ^ (18:ℕ) * ν ^ (5:ℕ)
  - 40094 * s ^ (16:ℕ) * ν ^ (7:ℕ) - 1086589 * s ^ (14:ℕ) * ν ^ (9:ℕ)
  - 17166976 * s ^ (12:ℕ) * ν ^ (11:ℕ) - 118483685 * s ^ (10:ℕ) * ν ^ (13:ℕ)
  - 348276646 * s ^ (8:ℕ) * ν ^ (15:ℕ) - 514151619 * s ^ (6:ℕ) * ν ^ (17:ℕ)
  - 344646684 * s ^ (4:ℕ) * ν ^ (19:ℕ) - 76406976 * s ^ (2:ℕ) * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32i2 (e s ν : ℝ) : ℝ :=
  1980 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ) + 33660 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ)
  - 444600 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ) - 11717640 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 76657140 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ) - 189458100 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 193404240 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ) - 69361920 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ)
  + 2280 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) + 33600 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 674040 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) - 15009120 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 91065480 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ) - 193863360 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 108180840 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ) + 71750880 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ)
  + 62830080 * e ^ (3:ℕ) * s * ν ^ (19:ℕ) + 300 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ)
  + 18360 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ) + 486900 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ)
  + 7111680 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ) + 59496660 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 273855960 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 628311180 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 640278000 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 232968960 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) + 17400 * e * s ^ (17:ℕ) * ν ^ (5:ℕ)
  + 657360 * e * s ^ (15:ℕ) * ν ^ (7:ℕ) + 9043560 * e * s ^ (13:ℕ) * ν ^ (9:ℕ)
  + 58223040 * e * s ^ (11:ℕ) * ν ^ (11:ℕ) + 184647240 * e * s ^ (9:ℕ) * ν ^ (13:ℕ)
  + 258794640 * e * s ^ (7:ℕ) * ν ^ (15:ℕ) + 28862040 * e * s ^ (5:ℕ) * ν ^ (17:ℕ)
  - 221387040 * e * s ^ (3:ℕ) * ν ^ (19:ℕ) - 126282240 * e * s * ν ^ (21:ℕ)
  - 4260 * s ^ (18:ℕ) * ν ^ (5:ℕ) - 195060 * s ^ (16:ℕ) * ν ^ (7:ℕ)
  - 3507720 * s ^ (14:ℕ) * ν ^ (9:ℕ) - 31959720 * s ^ (12:ℕ) * ν ^ (11:ℕ)
  - 156648180 * s ^ (10:ℕ) * ν ^ (13:ℕ) - 412033380 * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 608641440 * s ^ (6:ℕ) * ν ^ (17:ℕ) - 467691840 * s ^ (4:ℕ) * ν ^ (19:ℕ)
  - 143078400 * s ^ (2:ℕ) * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32i3 (e s ν : ℝ) : ℝ :=
  -(12168 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ)) - 542088 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ)
  - 9071856 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ) - 73660176 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 310553064 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  - 682026984 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 744563232 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 367690752 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) - 59719680 * e ^ (4:ℕ) * ν ^ (19:ℕ)
  - 3516 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (3:ℕ) - 185652 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 3581568 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (7:ℕ) - 33822984 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 169711740 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ)
  - 449907876 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 594876552 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 369979488 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ) - 85722624 * e ^ (3:ℕ) * s * ν ^ (19:ℕ)
  + 8652 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (3:ℕ) + 412200 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (5:ℕ)
  + 7703172 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) + 73399200 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 387429012 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 1159887240 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 1961105052 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 1847830320 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 904442112 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) + 179159040 * e ^ (2:ℕ) * ν ^ (21:ℕ)
  - 3084 * e * s ^ (17:ℕ) * ν ^ (5:ℕ) - 235332 * e * s ^ (15:ℕ) * ν ^ (7:ℕ)
  - 4849056 * e * s ^ (13:ℕ) * ν ^ (9:ℕ) - 43288104 * e * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 189436428 * e * s ^ (9:ℕ) * ν ^ (13:ℕ) - 420417396 * e * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 464751240 * e * s ^ (5:ℕ) * ν ^ (17:ℕ) - 237027168 * e * s ^ (3:ℕ) * ν ^ (19:ℕ)
  - 41928192 * e * s * ν ^ (21:ℕ) - 3876 * s ^ (18:ℕ) * ν ^ (5:ℕ)
  - 139392 * s ^ (16:ℕ) * ν ^ (7:ℕ) - 1964628 * s ^ (14:ℕ) * ν ^ (9:ℕ)
  - 13696464 * s ^ (12:ℕ) * ν ^ (11:ℕ) - 47724300 * s ^ (10:ℕ) * ν ^ (13:ℕ)
  - 64509696 * s ^ (8:ℕ) * ν ^ (15:ℕ) + 32269188 * s ^ (6:ℕ) * ν ^ (17:ℕ)
  + 124809552 * s ^ (4:ℕ) * ν ^ (19:ℕ) + 63887616 * s ^ (2:ℕ) * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32i5 (e s ν : ℝ) : ℝ :=
  7640 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν + 244888 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ)
  + 1301456 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) - 21035728 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 229534472 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ) - 712139848 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 808321824 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) - 303616512 * e ^ (5:ℕ) * s * ν ^ (15:ℕ)
  + 15580 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν + 578732 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 5829304 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) + 1394968 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 205175668 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ) - 781732292 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 929986656 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 344582208 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 4976640 * e ^ (4:ℕ) * ν ^ (17:ℕ)
  + 7940 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν + 383040 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  + 6649620 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) + 56049040 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 273100140 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ) + 869064000 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 1705067900 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 1627495920 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 568166400 * e ^ (3:ℕ) * s * ν ^ (17:ℕ)
  + 40570 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ) + 1775018 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ)
  + 27218716 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ) + 183458452 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 595444178 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  + 1002912802 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 880683576 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  + 360030528 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) + 44789760 * e ^ (2:ℕ) * ν ^ (19:ℕ)
  - 6412 * e * s ^ (17:ℕ) * ν ^ (3:ℕ) - 255752 * e * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 4873348 * e * s ^ (13:ℕ) * ν ^ (7:ℕ) - 52081312 * e * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 284379092 * e * s ^ (9:ℕ) * ν ^ (11:ℕ) - 692554600 * e * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 645963804 * e * s ^ (5:ℕ) * ν ^ (15:ℕ) - 160346736 * e * s ^ (3:ℕ) * ν ^ (17:ℕ)
  + 29984256 * e * s * ν ^ (19:ℕ) - 1986 * s ^ (16:ℕ) * ν ^ (5:ℕ) + 58398 * s ^ (14:ℕ) * ν ^ (7:ℕ)
  + 2078436 * s ^ (12:ℕ) * ν ^ (9:ℕ) + 15759804 * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 43976166 * s ^ (8:ℕ) * ν ^ (13:ℕ) + 47283078 * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 9234216 * s ^ (4:ℕ) * ν ^ (17:ℕ) - 26282880 * s ^ (2:ℕ) * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32i6 (e s ν : ℝ) : ℝ :=
  660 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ) + 11220 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ)
  - 148200 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ) - 3905880 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 25552380 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ) - 63152700 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 64468080 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ) - 23120640 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ)
  + 840 * e * s ^ (17:ℕ) * ν ^ (3:ℕ) + 26040 * e * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 238560 * e * s ^ (13:ℕ) * ν ^ (7:ℕ) + 511920 * e * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 1090680 * e * s ^ (9:ℕ) * ν ^ (11:ℕ) + 5207640 * e * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 40819920 * e * s ^ (5:ℕ) * ν ^ (15:ℕ) + 60350400 * e * s ^ (3:ℕ) * ν ^ (17:ℕ)
  + 26127360 * e * s * ν ^ (19:ℕ) + 7260 * s ^ (16:ℕ) * ν ^ (5:ℕ)
  + 267420 * s ^ (14:ℕ) * ν ^ (7:ℕ) + 3513480 * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 20959800 * s ^ (10:ℕ) * ν ^ (11:ℕ) + 61263660 * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 97602540 * s ^ (6:ℕ) * ν ^ (15:ℕ) + 79239600 * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 25194240 * s ^ (2:ℕ) * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32i7 (e s ν : ℝ) : ℝ :=
  -(7640 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν) - 244888 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ)
  - 1301456 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) + 21035728 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 229534472 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ) + 712139848 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  + 808321824 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) + 303616512 * e ^ (4:ℕ) * s * ν ^ (15:ℕ)
  - 10876 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν - 414956 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 4633432 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) - 9964312 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 85949332 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ) + 391343492 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 477534336 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 182851776 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 4976640 * e ^ (3:ℕ) * ν ^ (17:ℕ)
  - 3236 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν - 186356 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  - 4246408 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) - 48762984 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  - 300660212 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  - 1021786084 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 1874948128 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 1634386176 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) - 525263616 * e ^ (2:ℕ) * s * ν ^ (17:ℕ)
  - 16472 * e * s ^ (16:ℕ) * ν ^ (3:ℕ) - 768808 * e * s ^ (14:ℕ) * ν ^ (5:ℕ)
  - 11014496 * e * s ^ (12:ℕ) * ν ^ (7:ℕ) - 55153808 * e * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 55257112 * e * s ^ (8:ℕ) * ν ^ (11:ℕ) + 164896120 * e * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 259168080 * e * s ^ (4:ℕ) * ν ^ (15:ℕ) + 9256896 * e * s ^ (2:ℕ) * ν ^ (17:ℕ)
  - 74649600 * e * ν ^ (19:ℕ) + 6470 * s ^ (17:ℕ) * ν ^ (3:ℕ) + 291838 * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 4634348 * s ^ (13:ℕ) * ν ^ (7:ℕ) + 32928476 * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 113751166 * s ^ (9:ℕ) * ν ^ (11:ℕ) + 180952934 * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 54736944 * s ^ (5:ℕ) * ν ^ (15:ℕ) - 108913248 * s ^ (3:ℕ) * ν ^ (17:ℕ)
  - 67868928 * s * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32i8 (e s ν : ℝ) : ℝ :=
  -(6084 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ)) - 271044 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ)
  - 4535928 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ) - 36830088 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 155276532 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  - 341013492 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 372281616 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 183845376 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) - 29859840 * e ^ (2:ℕ) * ν ^ (19:ℕ)
  + 3888 * e * s ^ (17:ℕ) * ν ^ (3:ℕ) + 154224 * e * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 2292192 * e * s ^ (13:ℕ) * ν ^ (7:ℕ) + 15929568 * e * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 52951536 * e * s ^ (9:ℕ) * ν ^ (11:ℕ) + 80732592 * e * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 52531200 * e * s ^ (5:ℕ) * ν ^ (15:ℕ) + 7727616 * e * s ^ (3:ℕ) * ν ^ (17:ℕ)
  - 3234816 * e * s * ν ^ (19:ℕ) + 6444 * s ^ (16:ℕ) * ν ^ (5:ℕ) + 216684 * s ^ (14:ℕ) * ν ^ (7:ℕ)
  + 2660328 * s ^ (12:ℕ) * ν ^ (9:ℕ) + 14222808 * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 28590012 * s ^ (8:ℕ) * ν ^ (13:ℕ) - 961668 * s ^ (6:ℕ) * ν ^ (15:ℕ)
  - 42848784 * s ^ (4:ℕ) * ν ^ (17:ℕ) - 25069824 * s ^ (2:ℕ) * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32i9 (e s ν : ℝ) : ℝ :=
  5424 * e * s ^ (16:ℕ) * ν ^ (3:ℕ) + 259824 * e * s ^ (14:ℕ) * ν ^ (5:ℕ)
  + 4684128 * e * s ^ (12:ℕ) * ν ^ (7:ℕ) + 40735968 * e * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 180828912 * e * s ^ (8:ℕ) * ν ^ (11:ℕ) + 404166192 * e * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 436749696 * e * s ^ (4:ℕ) * ν ^ (15:ℕ) + 206966016 * e * s ^ (2:ℕ) * ν ^ (17:ℕ)
  + 29859840 * e * ν ^ (19:ℕ) - 3384 * s ^ (17:ℕ) * ν ^ (3:ℕ) - 155832 * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 2727696 * s ^ (13:ℕ) * ν ^ (7:ℕ) - 23175024 * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 101018328 * s ^ (9:ℕ) * ν ^ (11:ℕ) - 223271256 * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 241127520 * s ^ (5:ℕ) * ν ^ (15:ℕ) - 115941888 * s ^ (3:ℕ) * ν ^ (17:ℕ)
  - 17667072 * s * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32r0 (e s ν : ℝ) : ℝ :=
  63360 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) + 1798560 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 8720640 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 141140160 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 1570366080 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 5097869280 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 6201895680 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 1325652480 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 7435100160 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) - 972000 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 36253440 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 468642240 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 2463505920 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 4069392480 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 4057067520 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 23619064320 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 24689111040 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) - 3583180800 * e ^ (2:ℕ) * s * ν ^ (24:ℕ)
  + 17280 * e * s ^ (18:ℕ) * ν ^ (8:ℕ) + 773280 * e * s ^ (16:ℕ) * ν ^ (10:ℕ)
  + 14480640 * e * s ^ (14:ℕ) * ν ^ (12:ℕ) + 159554880 * e * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 1173744000 * e * s ^ (10:ℕ) * ν ^ (16:ℕ) + 5448310560 * e * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 12603859200 * e * s ^ (6:ℕ) * ν ^ (20:ℕ) + 6302292480 * e * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 12630712320 * e * s ^ (2:ℕ) * ν ^ (24:ℕ) - 1075680 * s ^ (17:ℕ) * ν ^ (10:ℕ)
  - 39064320 * s ^ (15:ℕ) * ν ^ (12:ℕ) - 480553920 * s ^ (13:ℕ) * ν ^ (14:ℕ)
  - 2271536640 * s ^ (11:ℕ) * ν ^ (16:ℕ) - 2650646880 * s ^ (9:ℕ) * ν ^ (18:ℕ)
  + 3394667520 * s ^ (7:ℕ) * ν ^ (20:ℕ) + 7383144960 * s ^ (5:ℕ) * ν ^ (22:ℕ)
  + 2211287040 * s ^ (3:ℕ) * ν ^ (24:ℕ) + 2627665920 * s * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32r1 (e s ν : ℝ) : ℝ :=
  -(884 * e ^ (7:ℕ) * s ^ (16:ℕ)) - 93940 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 2993240 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 39581672 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 235534948 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) - 627878756 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 729565968 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 320447232 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 19906560 * e ^ (7:ℕ) * ν ^ (16:ℕ)
  - 1768 * e ^ (6:ℕ) * s ^ (17:ℕ) - 213984 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 7242600 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 100773344 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 641577528 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 1918362720 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 2727047032 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 1753654752 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 397135872 * e ^ (6:ℕ) * s * ν ^ (16:ℕ)
  - 884 * e ^ (5:ℕ) * s ^ (18:ℕ) - 127537 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  - 4635893 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) - 67592318 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 449176606 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 1405157213 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 2132560713 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 1645639812 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 721255104 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 189112320 * e ^ (5:ℕ) * ν ^ (18:ℕ)
  + 9642 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 364192 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 5511218 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 48655432 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 312251182 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 1231766240 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 2414703094 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 2116516536 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 664827264 * e ^ (4:ℕ) * s * ν ^ (18:ℕ)
  + 17135 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 733501 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 11077184 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 81008738 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 396465439 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 1592398361 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 4024175490 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 5290624920 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 3289479552 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 756449280 * e ^ (3:ℕ) * ν ^ (20:ℕ)
  - 23496 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) - 1111924 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 15973580 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) - 82397368 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 50580064 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ) + 598116508 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 1475008052 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 1206584784 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 312761088 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  + 91 * e * s ^ (18:ℕ) * ν ^ (4:ℕ) - 24654 * e * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 1731279 * e * s ^ (14:ℕ) * ν ^ (8:ℕ) - 31461640 * e * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 222191571 * e * s ^ (10:ℕ) * ν ^ (12:ℕ) - 725636118 * e * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 1323282905 * e * s ^ (6:ℕ) * ν ^ (16:ℕ) - 1315839348 * e * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 555615936 * e * s ^ (2:ℕ) * ν ^ (20:ℕ) - 29859840 * e * ν ^ (22:ℕ)
  - 1930 * s ^ (17:ℕ) * ν ^ (6:ℕ) - 222596 * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 3053638 * s ^ (13:ℕ) * ν ^ (10:ℕ) - 5915776 * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 70004170 * s ^ (9:ℕ) * ν ^ (14:ℕ) + 261845900 * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 306896454 * s ^ (5:ℕ) * ν ^ (18:ℕ) + 154249272 * s ^ (3:ℕ) * ν ^ (20:ℕ)
  + 36111744 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32r2 (e s ν : ℝ) : ℝ :=
  -(180 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)) - 29340 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 921600 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 11444760 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 66381300 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ) - 190887660 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 300493080 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 241950240 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 76515840 * e ^ (4:ℕ) * s * ν ^ (18:ℕ)
  - 180 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) - 40440 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 1363740 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 18020640 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 113679660 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 368395800 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 650059140 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 567447120 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 188801280 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 7800 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 321840 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) - 4935240 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 35500800 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 122661000 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 175405680 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ) + 21762120 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 229180320 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 123793920 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  + 4380 * e * s ^ (18:ℕ) * ν ^ (4:ℕ) + 171000 * e * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 2597220 * e * s ^ (14:ℕ) * ν ^ (8:ℕ) + 21495360 * e * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 114182820 * e * s ^ (10:ℕ) * ν ^ (12:ℕ) + 394150680 * e * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 776351580 * e * s ^ (6:ℕ) * ν ^ (16:ℕ) + 733926960 * e * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 256608000 * e * s ^ (2:ℕ) * ν ^ (20:ℕ) + 7500 * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 331260 * s ^ (15:ℕ) * ν ^ (8:ℕ) + 5703960 * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 49176120 * s ^ (11:ℕ) * ν ^ (12:ℕ) + 219433020 * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 468139980 * s ^ (7:ℕ) * ν ^ (16:ℕ) + 459298080 * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 177992640 * s ^ (3:ℕ) * ν ^ (20:ℕ) + 11197440 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32r3 (e s ν : ℝ) : ℝ :=
  -(6648 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)) - 292104 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 4840992 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 38720208 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 157782456 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 319284072 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 281926320 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ) - 70583616 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 15676416 * e ^ (4:ℕ) * s * ν ^ (18:ℕ) - 6648 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ)
  - 315036 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) - 5776884 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 53139432 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 264682080 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 723456108 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 1068282996 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 851457744 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 349339392 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 59719680 * e ^ (3:ℕ) * ν ^ (20:ℕ)
  + 1272 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) + 37440 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 343512 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) - 26400 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 16895448 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ) - 86569920 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 163003128 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 131937120 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 38942208 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  + 5880 * e * s ^ (18:ℕ) * ν ^ (4:ℕ) + 248724 * e * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 4433004 * e * s ^ (14:ℕ) * ν ^ (8:ℕ) + 43028088 * e * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 244131408 * e * s ^ (10:ℕ) * ν ^ (12:ℕ) + 811493892 * e * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 1542579852 * e * s ^ (6:ℕ) * ν ^ (16:ℕ) + 1616126256 * e * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 858905856 * e * s ^ (2:ℕ) * ν ^ (20:ℕ) + 179159040 * e * ν ^ (22:ℕ)
  + 8352 * s ^ (17:ℕ) * ν ^ (6:ℕ) + 279864 * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 3917016 * s ^ (13:ℕ) * ν ^ (10:ℕ) + 29228688 * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 121162320 * s ^ (9:ℕ) * ν ^ (14:ℕ) + 262204632 * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 249048504 * s ^ (5:ℕ) * ν ^ (18:ℕ) + 71598816 * s ^ (3:ℕ) * ν ^ (20:ℕ)
  - 10824192 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32r5 (e s ν : ℝ) : ℝ :=
  -(884 * e ^ (5:ℕ) * s ^ (16:ℕ)) - 93940 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 2993240 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 39581672 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 235534948 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) - 627878756 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 729565968 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 320447232 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 19906560 * e ^ (5:ℕ) * ν ^ (16:ℕ)
  - 884 * e ^ (4:ℕ) * s ^ (17:ℕ) - 131156 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 4740664 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 68350440 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 448441892 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 1395131332 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 2102816368 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 1466609472 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 374222592 * e ^ (4:ℕ) * s * ν ^ (16:ℕ)
  - 22350 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) - 1161150 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 20594100 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 163132860 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 629182230 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 1220085030 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 1168714440 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 518736960 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 84602880 * e ^ (3:ℕ) * ν ^ (18:ℕ)
  + 14128 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 561604 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 7756436 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 47536056 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 164822872 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 481031156 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 1064276516 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 1158085584 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 450344448 * e ^ (2:ℕ) * s * ν ^ (18:ℕ)
  + 5510 * e * s ^ (16:ℕ) * ν ^ (4:ℕ) + 70678 * e * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 1710116 * e * s ^ (12:ℕ) * ν ^ (8:ℕ) + 42752492 * e * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 362996398 * e * s ^ (8:ℕ) * ν ^ (12:ℕ) + 1145155742 * e * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 1380755976 * e * s ^ (4:ℕ) * ν ^ (16:ℕ) + 532605888 * e * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 24883200 * e * ν ^ (20:ℕ) + 660 * s ^ (17:ℕ) * ν ^ (4:ℕ) + 61608 * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 1219020 * s ^ (13:ℕ) * ν ^ (8:ℕ) + 9057600 * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 34749804 * s ^ (9:ℕ) * ν ^ (12:ℕ) + 85009416 * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 103921332 * s ^ (5:ℕ) * ν ^ (16:ℕ) + 28530576 * s ^ (3:ℕ) * ν ^ (18:ℕ)
  - 17231616 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32r6 (e s ν : ℝ) : ℝ :=
  -(60 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)) - 9780 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 307200 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 3814920 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 22127100 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ) - 63629220 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 100164360 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ) - 80650080 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ)
  - 25505280 * e ^ (2:ℕ) * s * ν ^ (18:ℕ) - 6600 * e * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 256200 * e * s ^ (14:ℕ) * ν ^ (6:ℕ) - 3661680 * e * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 24865680 * e * s ^ (10:ℕ) * ν ^ (10:ℕ) - 86816040 * e * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 160755240 * e * s ^ (6:ℕ) * ν ^ (14:ℕ) - 143707680 * e * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 48314880 * e * s ^ (2:ℕ) * ν ^ (18:ℕ) + 780 * s ^ (17:ℕ) * ν ^ (4:ℕ)
  + 16260 * s ^ (15:ℕ) * ν ^ (6:ℕ) - 68640 * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 3303000 * s ^ (11:ℕ) * ν ^ (10:ℕ) - 23217780 * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 58421580 * s ^ (7:ℕ) * ν ^ (14:ℕ) - 59344440 * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 20299680 * s ^ (3:ℕ) * ν ^ (18:ℕ) + 622080 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32r7 (e s ν : ℝ) : ℝ :=
  884 * e ^ (4:ℕ) * s ^ (16:ℕ) + 93940 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 2993240 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 39581672 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 235534948 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 627878756 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 729565968 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 320447232 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 19906560 * e ^ (4:ℕ) * ν ^ (16:ℕ)
  + 884 * e ^ (3:ℕ) * s ^ (17:ℕ) + 103172 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 3498856 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 49735944 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 331306628 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 1073948596 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 1719593440 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 1280988288 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 350376192 * e ^ (3:ℕ) * s * ν ^ (16:ℕ)
  - 148 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 48124 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 1998008 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 27555512 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 156931228 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 401853644 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 494813952 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 318841920 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 94556160 * e ^ (2:ℕ) * ν ^ (18:ℕ)
  - 8822 * e * s ^ (17:ℕ) * ν ^ (2:ℕ) - 367382 * e * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 5137012 * e * s ^ (13:ℕ) * ν ^ (6:ℕ) - 30654060 * e * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 104140478 * e * s ^ (9:ℕ) * ν ^ (10:ℕ) - 358324894 * e * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 922231480 * e * s ^ (5:ℕ) * ν ^ (14:ℕ) - 1052806464 * e * s ^ (3:ℕ) * ν ^ (16:ℕ)
  - 410635008 * e * s * ν ^ (18:ℕ) - 6628 * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 399668 * s ^ (14:ℕ) * ν ^ (6:ℕ) - 7376296 * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 57215656 * s ^ (10:ℕ) * ν ^ (10:ℕ) - 219810164 * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 452472484 * s ^ (6:ℕ) * ν ^ (14:ℕ) - 453118272 * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 175200192 * s ^ (2:ℕ) * ν ^ (18:ℕ) - 4976640 * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32r8 (e s ν : ℝ) : ℝ :=
  -(3324 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)) - 146052 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 2420496 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 19360104 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 78891228 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ) - 159642036 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 140963160 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ) - 35291808 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 7838208 * e ^ (2:ℕ) * s * ν ^ (18:ℕ) - 12528 * e * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 487728 * e * s ^ (14:ℕ) * ν ^ (6:ℕ) - 7196256 * e * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 51052896 * e * s ^ (10:ℕ) * ν ^ (10:ℕ) - 183866544 * e * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 340051824 * e * s ^ (6:ℕ) * ν ^ (14:ℕ) - 329432832 * e * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 158775552 * e * s ^ (2:ℕ) * ν ^ (18:ℕ) - 29859840 * e * ν ^ (20:ℕ)
  + 564 * s ^ (17:ℕ) * ν ^ (4:ℕ) + 8172 * s ^ (15:ℕ) * ν ^ (6:ℕ) - 128304 * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 3430536 * s ^ (11:ℕ) * ν ^ (10:ℕ) - 25939692 * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 78909444 * s ^ (7:ℕ) * ν ^ (14:ℕ) - 88431960 * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 27564192 * s ^ (3:ℕ) * ν ^ (18:ℕ) + 4603392 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb32r9 (e s ν : ℝ) : ℝ :=
  3384 * e * s ^ (17:ℕ) * ν ^ (2:ℕ) + 155832 * e * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 2727696 * e * s ^ (13:ℕ) * ν ^ (6:ℕ) + 23175024 * e * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 101018328 * e * s ^ (9:ℕ) * ν ^ (10:ℕ) + 223271256 * e * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 241127520 * e * s ^ (5:ℕ) * ν ^ (14:ℕ) + 115941888 * e * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 17667072 * e * s * ν ^ (18:ℕ) + 5424 * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 259824 * s ^ (14:ℕ) * ν ^ (6:ℕ) + 4684128 * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 40735968 * s ^ (10:ℕ) * ν ^ (10:ℕ) + 180828912 * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 404166192 * s ^ (6:ℕ) * ν ^ (14:ℕ) + 436749696 * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 206966016 * s ^ (2:ℕ) * ν ^ (18:ℕ) + 29859840 * ν ^ (20:ℕ)
/-- Real part of the numerator of `mb32`. -/
def qmb32R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pmb32r0 e s ν * w ^ (2:ℕ) * c * γ * k ^ (2:ℕ) * V
  + pmb32r1 e s ν * w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb32r2 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * γ * β₂ * V ^ (3:ℕ)
  + pmb32r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ₂ * V ^ (3:ℕ)
  - pmb31r10 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ * V ^ (3:ℕ)
  + pmb32r5 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pmb32r6 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * γ * α₂ * V ^ (3:ℕ)
  + pmb32r7 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb32r8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ₂ * V ^ (3:ℕ)
  + pmb32r9 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ)
  + pmb31r19 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31r20 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31r21 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ)
/-- Imaginary part of the numerator of `mb32`. -/
def qmb32I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pmb32i0 e s ν * w ^ (2:ℕ) * c * γ * k ^ (2:ℕ) * V
  + pmb32i1 e s ν * w ^ (4:ℕ) * c * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb32i2 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * γ * β₂ * V ^ (3:ℕ)
  + pmb32i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ₂ * V ^ (3:ℕ)
  - pmb31i10 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ * V ^ (3:ℕ)
  + pmb32i5 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pmb32i6 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * γ * α₂ * V ^ (3:ℕ)
  + pmb32i7 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb32i8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ₂ * V ^ (3:ℕ)
  + pmb32i9 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ * γ₂ * V ^ (3:ℕ)
  + pmb31i19 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31i20 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31i21 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (3:ℕ) * V ^ (3:ℕ)
/-- Denominator of `mb32`. -/
def qmb32D (_w _c _e s ν : ℝ) : ℝ := 622080 * ν ^ (10:ℕ) * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) ^
    (3:ℕ) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb32`. -/
@[tmio M, powerlib_domain] theorem imb32c0 (e s ν : ℝ) :
    (pmb32i0 e s ν =
      90 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pmb31u3i1 e s ν
      + 17280 * ν ^ (6:ℕ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * pmb31u7i1 e s ν
      + 32 * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pmb31u11i1 e s ν) := by
  simp only [fS1, fS16, fS4, fS9, pmb31u11i1, pmb31u3i1, pmb31u7i1, pmb32i0]; ring

end powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

end
