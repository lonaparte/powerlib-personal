import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoChain17

/-! # The loaded one-axis machine: the chain of `harmG G 2` (18)

Continuation of `OneAxisFieldLoadedHarmonicTwoChain17` (the closed-form chain of
`harmG_two_loaded`, files `…Chain01` to `…Chain18`, in order): the steps from `H` on.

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
* `HarmTwoChain.gH` — the closed forms of these steps of the composition (one theorem `g…` per
  step, 1 steps in this file, from `H` to `H`).
* `HarmTwoChain.gH` — the end of the chain: `H · qHD = qHR` with `qHI = 0`, `qHD = 14929920 ν¹⁴ s²
  fS1⁵ fS4³ fS9² fS16`, `qHR` of 57 outer monomials.

Corrections.
None: an extension (closed forms of the steps of `harmG_two_loaded`).

Family and connection conclusions.
None: algebra of the response amplitudes of the machine; no family membership is stated.
-/

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

open Complex

set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc17 (e s ν : ℝ) :
    (pHr17 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r16 e s ν - 2 * s * pT4r12 e s ν) := by
  simp only [fS16, fS4, fS9, pHr17, pT1r16, pT4r12]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc18 (e s ν : ℝ) :
    (pHr18 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r17 e s ν) := by
  simp only [fS16, fS4, fS9, pHr18, pT1r17]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc19 (e s ν : ℝ) :
    (pHr19 e s ν =
      -(2 * s * pT4r13 e s ν)) := by
  simp only [pHr19, pT4r13]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc20 (e s ν : ℝ) :
    (pHr20 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r18 e s ν - 2 * s * pT4r14 e s ν) := by
  simp only [fS16, fS4, fS9, pHr20, pT1r18, pT4r14]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc21 (e s ν : ℝ) :
    (pHr21 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r19 e s ν - 2 * s * pT4r15 e s ν) := by
  simp only [fS16, fS4, fS9, pHr21, pT1r19, pT4r15]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc22 (e s ν : ℝ) :
    (pHr22 e s ν =
      -(2 * s * pT4r16 e s ν)) := by
  simp only [pHr22, pT4r16]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc23 (e s ν : ℝ) :
    (pHr23 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r20 e s ν) := by
  simp only [fS16, fS4, fS9, pHr23, pT1r20]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc24 (e s ν : ℝ) :
    (pHr23 e s ν =
      -(2 * s * pT4r17 e s ν)) := by
  simp only [pHr23, pT4r17]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc25 (e s ν : ℝ) :
    (pHr25 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r21 e s ν - 2 * s * pT4r18 e s ν) := by
  simp only [fS16, fS4, fS9, pHr25, pT1r21, pT4r18]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc26 (e s ν : ℝ) :
    (pHr26 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r22 e s ν - 2 * s * pT4r19 e s ν) := by
  simp only [fS16, fS4, fS9, pHr26, pT1r22, pT4r19]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc27 (e s ν : ℝ) :
    (pHr27 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r23 e s ν - 2 * s * pT4r20 e s ν) := by
  simp only [fS16, fS4, fS9, pHr27, pT1r23, pT4r20]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc28 (e s ν : ℝ) :
    (pHr28 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r24 e s ν - 2 * s * pT4r21 e s ν) := by
  simp only [fS16, fS4, fS9, pHr28, pT1r24, pT4r21]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc29 (e s ν : ℝ) :
    (pHr29 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r25 e s ν) := by
  simp only [fS16, fS4, fS9, pHr29, pT1r25]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc30 (e s ν : ℝ) :
    (pHr30 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r26 e s ν - 2 * s * pT4r22 e s ν) := by
  simp only [fS16, fS4, fS9, pHr30, pT1r26, pT4r22]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc31 (e s ν : ℝ) :
    (pHr31 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r27 e s ν - 2 * s * pT4r23 e s ν) := by
  simp only [fS16, fS4, fS9, pHr31, pT1r27, pT4r23]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc32 (e s ν : ℝ) :
    (-(pHr29 e s ν) =
      -(2 * s * pT4r24 e s ν)) := by
  simp only [pHr29, pT4r24]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc33 (e s ν : ℝ) :
    (pHr33 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r28 e s ν - 2 * s * pT4r25 e s ν) := by
  simp only [fS16, fS4, fS9, pHr33, pT1r28, pT4r25]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc34 (e s ν : ℝ) :
    (pHr34 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r29 e s ν - 2 * s * pT4r26 e s ν) := by
  simp only [fS16, fS4, fS9, pHr34, pT1r29, pT4r26]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc35 (e s ν : ℝ) :
    (pHr35 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r30 e s ν) := by
  simp only [fS16, fS4, fS9, pHr35, pT1r30]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc36 (e s ν : ℝ) :
    (pHr36 e s ν =
      -(2 * s * pT4r27 e s ν)) := by
  simp only [pHr36, pT4r27]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc37 (e s ν : ℝ) :
    (pHr37 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r31 e s ν - 2 * s * pT4r28 e s ν) := by
  simp only [fS16, fS4, fS9, pHr37, pT1r31, pT4r28]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc38 (e s ν : ℝ) :
    (pHr38 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r32 e s ν - 2 * s * pT4r29 e s ν) := by
  simp only [fS16, fS4, fS9, pHr38, pT1r32, pT4r29]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc39 (e s ν : ℝ) :
    (-(pHr36 e s ν) =
      2 * s * pT4r27 e s ν) := by
  simp only [pHr36, pT4r27]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc40 (e s ν : ℝ) :
    (pHr40 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r33 e s ν) := by
  simp only [fS16, fS4, fS9, pHr40, pT1r33]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc41 (e s ν : ℝ) :
    (pHr40 e s ν =
      -(2 * s * pT4r31 e s ν)) := by
  simp only [pHr40, pT4r31]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc42 (e s ν : ℝ) :
    (pHr42 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r34 e s ν - 2 * s * pT4r32 e s ν) := by
  simp only [fS16, fS4, fS9, pHr42, pT1r34, pT4r32]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc43 (e s ν : ℝ) :
    (pHr43 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r35 e s ν - 2 * s * pT4r33 e s ν) := by
  simp only [fS16, fS4, fS9, pHr43, pT1r35, pT4r33]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc44 (e s ν : ℝ) :
    (pHr44 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r36 e s ν - 2 * s * pT4r34 e s ν) := by
  simp only [fS16, fS4, fS9, pHr44, pT1r36, pT4r34]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc45 (e s ν : ℝ) :
    (pHr45 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r37 e s ν - 2 * s * pT4r35 e s ν) := by
  simp only [fS16, fS4, fS9, pHr45, pT1r37, pT4r35]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc46 (e s ν : ℝ) :
    (pHr46 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r38 e s ν - 2 * s * pT4r36 e s ν) := by
  simp only [fS16, fS4, fS9, pHr46, pT1r38, pT4r36]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc47 (e s ν : ℝ) :
    (pHr47 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r39 e s ν - 2 * s * pT4r37 e s ν) := by
  simp only [fS16, fS4, fS9, pHr47, pT1r39, pT4r37]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc48 (e s ν : ℝ) :
    (pHr48 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r40 e s ν - 2 * s * pT4r38 e s ν) := by
  simp only [fS16, fS4, fS9, pHr48, pT1r40, pT4r38]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc49 (e s ν : ℝ) :
    (pHr49 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r41 e s ν - 2 * s * pT4r39 e s ν) := by
  simp only [fS16, fS4, fS9, pHr49, pT1r41, pT4r39]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc50 (e s ν : ℝ) :
    (pHr50 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r42 e s ν - 2 * s * pT4r40 e s ν) := by
  simp only [fS16, fS4, fS9, pHr50, pT1r42, pT4r40]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc51 (e s ν : ℝ) :
    (pHr51 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r43 e s ν - 2 * s * pT4r41 e s ν) := by
  simp only [fS16, fS4, fS9, pHr51, pT1r43, pT4r41]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc52 (e s ν : ℝ) :
    (pHr52 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r44 e s ν - 2 * s * pT4r42 e s ν) := by
  simp only [fS16, fS4, fS9, pHr52, pT1r44, pT4r42]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc53 (e s ν : ℝ) :
    (pHr53 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r45 e s ν - 2 * s * pT4r43 e s ν) := by
  simp only [fS16, fS4, fS9, pHr53, pT1r45, pT4r43]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc54 (e s ν : ℝ) :
    (pHr54 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r46 e s ν - 2 * s * pT4r44 e s ν) := by
  simp only [fS16, fS4, fS9, pHr54, pT1r46, pT4r44]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc55 (e s ν : ℝ) :
    (pHr55 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r47 e s ν - 2 * s * pT4r45 e s ν) := by
  simp only [fS16, fS4, fS9, pHr55, pT1r47, pT4r45]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `H`. -/
@[tmio M, powerlib_domain] private theorem iHc56 (e s ν : ℝ) :
    (pHr56 e s ν =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * pT1r48 e s ν - 2 * s * pT4r46 e s ν) := by
  simp only [fS16, fS4, fS9, pHr56, pT1r48, pT4r46]; ring
/-- The real part of the step `H`. -/
@[tmio M, powerlib_domain] private theorem aHr (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qHR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * qH_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2880 * ν ^ (6:ℕ) * s ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * qH_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2160 * ν ^ (8:ℕ) * s * (fS4 s ν) * (fS16 s ν) * qH_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2 * s * qH_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiHc0_0 := iHc0 e s ν
  have hiHc1_0 := iHc1 e s ν
  have hiHc2_0 := iHc2 e s ν
  have hiHc3_0 := iHc3 e s ν
  have hiHc4_0 := iHc4 e s ν
  have hiHc5_0 := iHc5 e s ν
  have hiHc6_0 := iHc6 e s ν
  have hiHc7_0 := iHc7 e s ν
  have hiHc8_0 := iHc8 e s ν
  have hiHc9_0 := iHc9 e s ν
  have hiHc10_0 := iHc10 e s ν
  have hiHc11_0 := iHc11 e s ν
  have hiHc12_0 := iHc12 e s ν
  have hiHc13_0 := iHc13 e s ν
  have hiHc14_0 := iHc14 e s ν
  have hiHc15_0 := iHc15 e s ν
  have hiHc16_0 := iHc16 e s ν
  have hiHc17_0 := iHc17 e s ν
  have hiHc18_0 := iHc18 e s ν
  have hiHc19_0 := iHc19 e s ν
  have hiHc20_0 := iHc20 e s ν
  have hiHc21_0 := iHc21 e s ν
  have hiHc22_0 := iHc22 e s ν
  have hiHc23_0 := iHc23 e s ν
  have hiHc24_0 := iHc24 e s ν
  have hiHc25_0 := iHc25 e s ν
  have hiHc26_0 := iHc26 e s ν
  have hiHc27_0 := iHc27 e s ν
  have hiHc28_0 := iHc28 e s ν
  have hiHc29_0 := iHc29 e s ν
  have hiHc30_0 := iHc30 e s ν
  have hiHc31_0 := iHc31 e s ν
  have hiHc32_0 := iHc32 e s ν
  have hiHc33_0 := iHc33 e s ν
  have hiHc34_0 := iHc34 e s ν
  have hiHc35_0 := iHc35 e s ν
  have hiHc36_0 := iHc36 e s ν
  have hiHc37_0 := iHc37 e s ν
  have hiHc38_0 := iHc38 e s ν
  have hiHc39_0 := iHc39 e s ν
  have hiHc40_0 := iHc40 e s ν
  have hiHc41_0 := iHc41 e s ν
  have hiHc42_0 := iHc42 e s ν
  have hiHc43_0 := iHc43 e s ν
  have hiHc44_0 := iHc44 e s ν
  have hiHc45_0 := iHc45 e s ν
  have hiHc46_0 := iHc46 e s ν
  have hiHc47_0 := iHc47 e s ν
  have hiHc48_0 := iHc48 e s ν
  have hiHc49_0 := iHc49 e s ν
  have hiHc50_0 := iHc50 e s ν
  have hiHc51_0 := iHc51 e s ν
  have hiHc52_0 := iHc52 e s ν
  have hiHc53_0 := iHc53 e s ν
  have hiHc54_0 := iHc54 e s ν
  have hiHc55_0 := iHc55 e s ν
  have hiHc56_0 := iHc56 e s ν
  simp only [qHR, qH_0R, qH_1R, qH_2R, qH_3R]
  linear_combination k ^ (4:ℕ) * hiHc0_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiHc1_0
    + w ^ (2:ℕ) * c * β₂ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiHc2_0
    + w ^ (3:ℕ) * c * α * β * k ^ (2:ℕ) * V ^ (2:ℕ) * hiHc3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiHc4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiHc5_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiHc6_0
    + w ^ (4:ℕ) * β ^ (4:ℕ) * V ^ (4:ℕ) * hiHc7_0
    + w ^ (4:ℕ) * c * β ^ (2:ℕ) * β₂ * V ^ (4:ℕ) * hiHc8_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β₂ ^ (2:ℕ) * V ^ (4:ℕ) * hiHc9_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (4:ℕ) * hiHc10_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiHc11_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiHc12_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiHc13_0
    + w ^ (5:ℕ) * c * α * β ^ (3:ℕ) * V ^ (4:ℕ) * hiHc14_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * α₂ * V ^ (4:ℕ) * hiHc15_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (3:ℕ) * γ * V ^ (4:ℕ) * hiHc16_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * β₂ * V ^ (4:ℕ) * hiHc17_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α₂ * β₂ * V ^ (4:ℕ) * hiHc18_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * α₃ * V ^ (4:ℕ) * hiHc19_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ * β₂ * V ^ (4:ℕ) * hiHc20_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * β ^ (2:ℕ) * γ₂ * V ^ (4:ℕ) * hiHc21_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * V ^ (4:ℕ) * hiHc22_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * β₂ * γ₂ * V ^ (4:ℕ) * hiHc23_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ * V ^ (4:ℕ) * hiHc24_0
    + w ^ (6:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (4:ℕ) * hiHc25_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α * β * α₂ * V ^ (4:ℕ) * hiHc26_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α * β ^ (2:ℕ) * γ * V ^ (4:ℕ) * hiHc27_0
    + w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * β₂ * V ^ (4:ℕ) * hiHc28_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α₂ ^ (2:ℕ) * V ^ (4:ℕ) * hiHc29_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * β * γ * α₂ * V ^ (4:ℕ) * hiHc30_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * β ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiHc31_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * α₃ * V ^ (4:ℕ) * hiHc32_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ * β₂ * V ^ (4:ℕ) * hiHc33_0
    + w ^ (6:ℕ) * c ^ (4:ℕ) * α * β * γ₂ * V ^ (4:ℕ) * hiHc34_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * α₂ * γ₂ * V ^ (4:ℕ) * hiHc35_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ * α₃ * V ^ (4:ℕ) * hiHc36_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (2:ℕ) * β₂ * V ^ (4:ℕ) * hiHc37_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * β * γ * γ₂ * V ^ (4:ℕ) * hiHc38_0
    + w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ * V ^ (4:ℕ) * hiHc39_0
    + w ^ (6:ℕ) * c ^ (6:ℕ) * γ₂ ^ (2:ℕ) * V ^ (4:ℕ) * hiHc40_0
    + w ^ (6:ℕ) * c ^ (6:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiHc41_0
    + w ^ (7:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * β * V ^ (4:ℕ) * hiHc42_0
    + w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * α₂ * V ^ (4:ℕ) * hiHc43_0
    + w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * β * γ * V ^ (4:ℕ) * hiHc44_0
    + w ^ (7:ℕ) * c ^ (5:ℕ) * α * γ * α₂ * V ^ (4:ℕ) * hiHc45_0
    + w ^ (7:ℕ) * c ^ (5:ℕ) * α * β * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiHc46_0
    + w ^ (7:ℕ) * c ^ (5:ℕ) * α ^ (2:ℕ) * γ₂ * V ^ (4:ℕ) * hiHc47_0
    + w ^ (7:ℕ) * c ^ (6:ℕ) * γ ^ (2:ℕ) * α₂ * V ^ (4:ℕ) * hiHc48_0
    + w ^ (7:ℕ) * c ^ (6:ℕ) * β * γ ^ (3:ℕ) * V ^ (4:ℕ) * hiHc49_0
    + w ^ (7:ℕ) * c ^ (6:ℕ) * α * γ * γ₂ * V ^ (4:ℕ) * hiHc50_0
    + w ^ (7:ℕ) * c ^ (7:ℕ) * γ ^ (2:ℕ) * γ₂ * V ^ (4:ℕ) * hiHc51_0
    + w ^ (8:ℕ) * c ^ (4:ℕ) * α ^ (4:ℕ) * V ^ (4:ℕ) * hiHc52_0
    + w ^ (8:ℕ) * c ^ (5:ℕ) * α ^ (3:ℕ) * γ * V ^ (4:ℕ) * hiHc53_0
    + w ^ (8:ℕ) * c ^ (6:ℕ) * α ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ) * hiHc54_0
    + w ^ (8:ℕ) * c ^ (7:ℕ) * α * γ ^ (3:ℕ) * V ^ (4:ℕ) * hiHc55_0
    + w ^ (8:ℕ) * c ^ (8:ℕ) * γ ^ (4:ℕ) * V ^ (4:ℕ) * hiHc56_0
/-- The imaginary part of the step `H`. -/
@[tmio M, powerlib_domain] private theorem aHi (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qHI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      45 * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) * qH_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2880 * ν ^ (6:ℕ) * s ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
      * qH_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2160 * ν ^ (8:ℕ) * s * (fS4 s ν) * (fS16 s ν) * qH_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2 * s * qH_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  simp only [qHI, qH_0I, qH_1I, qH_2I, qH_3I]
  ring
/-- The closed form of the step `H` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gH (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_H_0 x_H_1 x_H_2
    x_H_3 : ℂ) (hX : X = (1:ℂ) * x_H_0 + (1:ℂ) * x_H_1 + (1:ℂ) * x_H_2 + (1:ℂ) * x_H_3) (h_H_0 :
    x_H_0 * ((qH_0D w c e s ν : ℝ) : ℂ) = ((qH_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qH_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_H_1 : x_H_1 * ((qH_1D w c e s ν :
    ℝ) : ℂ) = ((qH_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qH_1I w c e s ν α β γ α₂ β₂ γ₂
    α₃ k V : ℝ) : ℂ) * I) (h_H_2 : x_H_2 * ((qH_2D w c e s ν : ℝ) : ℂ) = ((qH_2R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qH_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_H_3 : x_H_3
    * ((qH_3D w c e s ν : ℝ) : ℂ) = ((qH_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qH_3I w c
    e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qHD w c e s ν : ℝ) : ℂ) = ((qHR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qHI w c e s
        ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aHr w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aHi w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qHD w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((45:ℝ) * (fS4 s ν) * (fS9 s ν) * (fS16 s ν) *
      qH_0D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qHD, qH_0D]; ring)
  push_cast at hD0
  have hD1 : ((qHD w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((2880:ℝ) * ν ^ (6:ℕ) * s ^ (2:ℕ) * (fS4 s ν) *
      (fS9 s ν) ^ (2:ℕ) * (fS16 s ν) * qH_1D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qHD, qH_1D]; ring)
  push_cast at hD1
  have hD2 : ((qHD w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((2160:ℝ) * ν ^ (8:ℕ) * s * (fS4 s ν) * (fS16 s
      ν) * qH_2D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qHD, qH_2D]; ring)
  push_cast at hD2
  have hD3 : ((qHD w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((2:ℝ) * s * qH_3D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qHD, qH_3D]; ring)
  push_cast at hD3
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_H_0) * hD0 + ((45:ℂ) * ((fS4 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ) *
      ((fS16 s ν : ℝ) : ℂ)) * h_H_0 + ((1:ℂ) * x_H_1) * hD1 + ((2880:ℂ) * ((ν : ℝ) : ℂ) ^ (6:ℕ) *
      ((s : ℝ) : ℂ) ^ (2:ℕ) * ((fS4 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ) ^ (2:ℕ) * ((fS16 s ν : ℝ) :
      ℂ)) * h_H_1 + ((1:ℂ) * x_H_2) * hD2 + ((2160:ℂ) * ((ν : ℝ) : ℂ) ^ (8:ℕ) * ((s : ℝ) : ℂ) *
      ((fS4 s ν : ℝ) : ℂ) * ((fS16 s ν : ℝ) : ℂ)) * h_H_2 + ((1:ℂ) * x_H_3) * hD3 + ((2:ℂ) * ((s :
      ℝ) : ℂ)) * h_H_3 - hr - I * hi

end powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

end
