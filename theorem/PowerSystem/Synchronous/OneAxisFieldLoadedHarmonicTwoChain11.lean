import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoChain10

/-! # The loaded one-axis machine: the chain of `harmG G 2` (11)

Continuation of `OneAxisFieldLoadedHarmonicTwoChain10` (the closed-form chain of
`harmG_two_loaded`, files `…Chain01` to `…Chain18`, in order): the steps from `T2` on.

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
* `HarmTwoChain.gT2`, `HarmTwoChain.gT3` — the closed forms of these steps of the composition (one
  theorem `g…` per step, 2 steps in this file, from `T2` to `T3`).

Corrections.
None: an extension (closed forms of the steps of `harmG_two_loaded`).

Family and connection conclusions.
None: algebra of the response amplitudes of the machine; no family membership is stated.
-/

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

open Complex

set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T2`. -/
@[tmio M, powerlib_domain] private theorem iT2c2 (e s ν : ℝ) :
    (0 =
      -(pb2r0 e s ν * pb2i2 e s ν) - pb2r2 e s ν * pb2i0 e s ν + pb2i0 e s ν * pb2r2 e s ν
      + pb2i2 e s ν * pb2r0 e s ν) := by
  simp only [pb2i0, pb2i2, pb2r0, pb2r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T2`. -/
@[tmio M, powerlib_domain] private theorem iT2c3 (e s ν : ℝ) :
    (0 =
      -(pb2r1 e s ν * pb2i1 e s ν) + pb2i1 e s ν * pb2r1 e s ν) := by
  simp only [pb2i1, pb2r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T2`. -/
@[tmio M, powerlib_domain] private theorem iT2c4 (e s ν : ℝ) :
    (0 =
      -(pb2r1 e s ν * pb2i2 e s ν) - pb2r2 e s ν * pb2i1 e s ν + pb2i1 e s ν * pb2r2 e s ν
      + pb2i2 e s ν * pb2r1 e s ν) := by
  simp only [pb2i1, pb2i2, pb2r1, pb2r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T2`. -/
@[tmio M, powerlib_domain] private theorem iT2c5 (e s ν : ℝ) :
    (0 =
      -(pb2r2 e s ν * pb2i2 e s ν) + pb2i2 e s ν * pb2r2 e s ν) := by
  simp only [pb2i2, pb2r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T2`. -/
@[tmio M, powerlib_domain] private theorem iT2c6 (e s ν : ℝ) :
    ((fS1 s ν) * (fS4 s ν) ^ (2:ℕ) * (fEN e ν) ^ (2:ℕ) * pT2r0 e s ν =
      pb2r0 e s ν * pb2r0 e s ν + pb2i0 e s ν * pb2i0 e s ν) := by
  simp only [fEN, fS1, fS4, pT2r0, pb2i0, pb2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T2`. -/
@[tmio M, powerlib_domain] private theorem iT2c7 (e s ν : ℝ) :
    ((fS1 s ν) * (fS4 s ν) ^ (2:ℕ) * (fEN e ν) ^ (2:ℕ) * pT2r1 e s ν =
      pb2r0 e s ν * pb2r1 e s ν + pb2r1 e s ν * pb2r0 e s ν + pb2i0 e s ν * pb2i1 e s ν
      + pb2i1 e s ν * pb2i0 e s ν) := by
  simp only [fEN, fS1, fS4, pT2r1, pb2i0, pb2i1, pb2r0, pb2r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T2`. -/
@[tmio M, powerlib_domain] private theorem iT2c8 (e s ν : ℝ) :
    ((fS1 s ν) * (fS4 s ν) ^ (2:ℕ) * (fEN e ν) ^ (2:ℕ) * pT2r2 e s ν =
      pb2r0 e s ν * pb2r2 e s ν + pb2r2 e s ν * pb2r0 e s ν + pb2i0 e s ν * pb2i2 e s ν
      + pb2i2 e s ν * pb2i0 e s ν) := by
  simp only [fEN, fS1, fS4, pT2r2, pb2i0, pb2i2, pb2r0, pb2r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T2`. -/
@[tmio M, powerlib_domain] private theorem iT2c9 (e s ν : ℝ) :
    ((fS1 s ν) * (fS4 s ν) ^ (2:ℕ) * (fEN e ν) ^ (2:ℕ) * pT2r3 e s ν =
      pb2r1 e s ν * pb2r1 e s ν + pb2i1 e s ν * pb2i1 e s ν) := by
  simp only [fEN, fS1, fS4, pT2r3, pb2i1, pb2r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T2`. -/
@[tmio M, powerlib_domain] private theorem iT2c10 (e s ν : ℝ) :
    ((fS1 s ν) * (fS4 s ν) ^ (2:ℕ) * (fEN e ν) ^ (2:ℕ) * pT2r4 e s ν =
      pb2r1 e s ν * pb2r2 e s ν + pb2r2 e s ν * pb2r1 e s ν + pb2i1 e s ν * pb2i2 e s ν
      + pb2i2 e s ν * pb2i1 e s ν) := by
  simp only [fEN, fS1, fS4, pT2r4, pb2i1, pb2i2, pb2r1, pb2r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T2`. -/
@[tmio M, powerlib_domain] private theorem iT2c11 (e s ν : ℝ) :
    ((fS1 s ν) * (fS4 s ν) ^ (2:ℕ) * (fEN e ν) ^ (2:ℕ) * pT2r5 e s ν =
      pb2r2 e s ν * pb2r2 e s ν + pb2i2 e s ν * pb2i2 e s ν) := by
  simp only [fEN, fS1, fS4, pT2r5, pb2i2, pb2r2]; ring
/-- The real part of the step `T2`. -/
@[tmio M, powerlib_domain] private theorem aT2r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qT2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν) * (fS4 s ν) ^ (2:ℕ) * (fEN e ν) ^ (2:ℕ)) =
      qb2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qb2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qb2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qb2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiT2c6_0 := iT2c6 e s ν
  have hiT2c7_0 := iT2c7 e s ν
  have hiT2c8_0 := iT2c8 e s ν
  have hiT2c9_0 := iT2c9 e s ν
  have hiT2c10_0 := iT2c10 e s ν
  have hiT2c11_0 := iT2c11 e s ν
  simp only [qT2R, qb2I, qb2R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT2c6_0
    + w ^ (3:ℕ) * c * α * β * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT2c7_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT2c8_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT2c9_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT2c10_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT2c11_0
/-- The imaginary part of the step `T2`. -/
@[tmio M, powerlib_domain] private theorem aT2i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qT2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν) * (fS4 s ν) ^ (2:ℕ) * (fEN e ν) ^ (2:ℕ)) =
      -(qb2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qb2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
      + qb2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qb2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiT2c0_0 := iT2c0 e s ν
  have hiT2c1_0 := iT2c1 e s ν
  have hiT2c2_0 := iT2c2 e s ν
  have hiT2c3_0 := iT2c3 e s ν
  have hiT2c4_0 := iT2c4 e s ν
  have hiT2c5_0 := iT2c5 e s ν
  simp only [qT2I, qb2I, qb2R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT2c0_0
    + w ^ (3:ℕ) * c * α * β * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT2c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT2c2_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT2c3_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT2c4_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT2c5_0
/-- The closed form of the step `T2` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gT2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X x_b2 :
    ℂ) (hX : X = (1:ℂ) * x_b2 * star x_b2) (h_b2 : x_b2 * ((qb2D w c e s ν : ℝ) : ℂ) = ((qb2R w c e
    s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qb2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qT2D w c e s ν : ℝ) : ℂ) = ((qT2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qT2I w c
        e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fS1 s ν : ℝ) : ℂ) * ((fS4 s ν : ℝ) : ℂ) ^ (2:ℕ) * ((fEN e ν : ℝ) : ℂ) ^ (2:ℕ)) ≠
      0 := by
    have h : ((fS1 s ν) * (fS4 s ν) ^ (2:ℕ) * (fEN e ν) ^ (2:ℕ) : ℝ) ≠ 0 := mul_ne_zero
        (mul_ne_zero (fS1_ne s hν) (pow_ne_zero _ (fS4_ne s hν))) (pow_ne_zero _ (fEN_ne e hν))
    exact_mod_cast h
  have hs_b2 := rep_star h_b2
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aT2r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aT2i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qT2D w c e s ν * ((fS1 s ν) * (fS4 s ν) ^ (2:ℕ) * (fEN e ν) ^ (2:ℕ)) : ℝ) : ℂ) =
      (((1:ℝ) * 1 * qb2D w c e s ν * qb2D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qT2D, qb2D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_b2 * star x_b2) * hD0 + ((1:ℂ) * star x_b2 * ((qb2D w c e s ν :
      ℝ) : ℂ)) * h_b2 + ((1:ℂ) * (((qb2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qb2I w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * hs_b2 - hr - I * hi + ((-1:ℂ) * 1 * ((qb2I w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qb2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ)) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT3r0 (e s ν : ℝ) : ℝ :=
  5616 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 138240 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 1151712 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ) + 3393792 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 104112 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ) - 9673344 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 559872 * e ^ (4:ℕ) * s * ν ^ (18:ℕ) + 7776 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 183168 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ) + 1380672 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 2719872 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ) - 7505568 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 23825664 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) + 1119744 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 2160 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) + 50544 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 367200 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ) + 477792 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 4215888 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ) - 14048208 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 9113472 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 559872 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  + 7776 * e * s ^ (14:ℕ) * ν ^ (8:ℕ) + 183168 * e * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 1380672 * e * s ^ (10:ℕ) * ν ^ (12:ℕ) + 2719872 * e * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 7505568 * e * s ^ (6:ℕ) * ν ^ (16:ℕ) - 23825664 * e * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 1119744 * e * s ^ (2:ℕ) * ν ^ (20:ℕ) + 2160 * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 44928 * s ^ (13:ℕ) * ν ^ (10:ℕ) + 228960 * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 673920 * s ^ (9:ℕ) * ν ^ (14:ℕ) - 7609680 * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 14152320 * s ^ (5:ℕ) * ν ^ (18:ℕ) + 559872 * s ^ (3:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT3r1 (e s ν : ℝ) : ℝ :=
  508 * e ^ (8:ℕ) * s ^ (11:ℕ) + 22880 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 201640 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 500880 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 326076 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 299376 * e ^ (8:ℕ) * s * ν ^ (10:ℕ)
  + 488 * e ^ (7:ℕ) * s ^ (12:ℕ) + 45472 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 422128 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 922528 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 403688 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 1027584 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 10368 * e ^ (7:ℕ) * ν ^ (12:ℕ) - 1392 * e ^ (6:ℕ) * s ^ (13:ℕ)
  + 3155 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 56152 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 461854 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 1409052 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 1001283 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 388692 * e ^ (6:ℕ) * s * ν ^ (12:ℕ)
  - 2216 * e ^ (5:ℕ) * s ^ (14:ℕ) - 37532 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  - 295760 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) - 1171720 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 1033848 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 1903364 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 312624 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) + 20736 * e ^ (5:ℕ) * ν ^ (14:ℕ)
  - 844 * e ^ (4:ℕ) * s ^ (15:ℕ) - 18770 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  - 109630 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 24012 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 943608 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 856278 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 1553166 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 943704 * e ^ (4:ℕ) * s * ν ^ (14:ℕ)
  - 1828 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ) + 7426 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 169432 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) + 93628 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 1089580 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) - 754830 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 1322712 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 31104 * e ^ (3:ℕ) * ν ^ (16:ℕ)
  - 1153 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ) - 13671 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 53035 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) + 54258 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 1260365 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ) + 2077569 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 1924137 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 255636 * e ^ (2:ℕ) * s * ν ^ (16:ℕ)
  + 388 * e * s ^ (14:ℕ) * ν ^ (4:ℕ) + 45446 * e * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 510664 * e * s ^ (10:ℕ) * ν ^ (8:ℕ) + 1687476 * e * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 866796 * e * s ^ (6:ℕ) * ν ^ (12:ℕ) - 2254506 * e * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 17496 * e * s ^ (2:ℕ) * ν ^ (16:ℕ) - 309 * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 3707 * s ^ (13:ℕ) * ν ^ (6:ℕ) + 59242 * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 111542 * s ^ (9:ℕ) * ν ^ (10:ℕ) - 346737 * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 688641 * s ^ (5:ℕ) * ν ^ (14:ℕ) + 304236 * s ^ (3:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT3r2 (e s ν : ℝ) : ℝ :=
  576 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 13824 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 114048 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 375552 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 461376 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 186624 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 752 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ) + 18608 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 160032 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) + 555104 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 695600 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) + 277488 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 5184 * e ^ (4:ℕ) * s * ν ^ (14:ℕ) - 128 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 2432 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 14592 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 48896 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) - 228992 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 358272 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) - 165888 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  - 304 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ) - 7040 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 55792 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) - 182464 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 283664 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ) - 214912 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 69840 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 5184 * e ^ (2:ℕ) * s * ν ^ (16:ℕ)
  - 128 * e * s ^ (14:ℕ) * ν ^ (4:ℕ) - 3008 * e * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 28416 * e * s ^ (10:ℕ) * ν ^ (8:ℕ) - 162944 * e * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 604544 * e * s ^ (6:ℕ) * ν ^ (12:ℕ) - 819648 * e * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 352512 * e * s ^ (2:ℕ) * ν ^ (16:ℕ) - 304 * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 7792 * s ^ (13:ℕ) * ν ^ (6:ℕ) - 74400 * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 342496 * s ^ (9:ℕ) * ν ^ (10:ℕ) - 838768 * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 910512 * s ^ (5:ℕ) * ν ^ (14:ℕ) - 347328 * s ^ (3:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT3r3 (e s ν : ℝ) : ℝ :=
  508 * e ^ (6:ℕ) * s ^ (11:ℕ) + 22880 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 201640 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 500880 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 326076 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 299376 * e ^ (6:ℕ) * s * ν ^ (10:ℕ)
  + 368 * e ^ (5:ℕ) * s ^ (12:ℕ) + 35248 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 328608 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 731360 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 389680 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 831600 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 5184 * e ^ (5:ℕ) * ν ^ (12:ℕ) - 692 * e ^ (4:ℕ) * s ^ (13:ℕ)
  + 3598 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 57656 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 68284 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 283500 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 810942 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 59400 * e ^ (4:ℕ) * s * ν ^ (12:ℕ)
  - 552 * e ^ (3:ℕ) * s ^ (14:ℕ) - 9308 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  - 66976 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) - 221896 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 74776 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 482884 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 93888 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) - 5184 * e ^ (3:ℕ) * ν ^ (14:ℕ)
  - 1090 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ) - 6942 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 15324 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) - 228076 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 643818 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) + 100746 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 358776 * e ^ (2:ℕ) * s * ν ^ (14:ℕ) - 552 * e * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 9676 * e * s ^ (12:ℕ) * ν ^ (4:ℕ) - 102224 * e * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 550504 * e * s ^ (8:ℕ) * ν ^ (8:ℕ) - 806136 * e * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 93204 * e * s ^ (4:ℕ) * ν ^ (12:ℕ) - 737712 * e * s ^ (2:ℕ) * ν ^ (14:ℕ)
  - 398 * s ^ (13:ℕ) * ν ^ (4:ℕ) - 10032 * s ^ (11:ℕ) * ν ^ (6:ℕ) - 50100 * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 41848 * s ^ (7:ℕ) * ν ^ (10:ℕ) + 140562 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 384120 * s ^ (3:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT3r4 (e s ν : ℝ) : ℝ :=
  192 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 4608 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 38016 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 125184 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 153792 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 62208 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 192 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ) + 4608 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 38016 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) + 125184 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 153792 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) + 62208 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 192 * e * s ^ (12:ℕ) * ν ^ (4:ℕ) + 4608 * e * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 38016 * e * s ^ (8:ℕ) * ν ^ (8:ℕ) + 125184 * e * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 153792 * e * s ^ (4:ℕ) * ν ^ (12:ℕ) + 62208 * e * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 192 * s ^ (13:ℕ) * ν ^ (4:ℕ) + 4608 * s ^ (11:ℕ) * ν ^ (6:ℕ) + 38016 * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 125184 * s ^ (7:ℕ) * ν ^ (10:ℕ) + 153792 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 62208 * s ^ (3:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT3r5 (e s ν : ℝ) : ℝ :=
  -(508 * e ^ (5:ℕ) * s ^ (11:ℕ)) - 22880 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 201640 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 500880 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 326076 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 299376 * e ^ (5:ℕ) * s * ν ^ (10:ℕ)
  + 360 * e ^ (4:ℕ) * s ^ (12:ℕ) - 10896 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 117456 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 109632 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 287592 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 578160 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 15552 * e ^ (4:ℕ) * ν ^ (12:ℕ) + 1956 * e ^ (3:ℕ) * s ^ (13:ℕ)
  + 39064 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 320312 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 1232992 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 1661220 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 304920 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 163296 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  + 1088 * e ^ (2:ℕ) * s ^ (14:ℕ) + 26670 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  + 198112 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) + 431796 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 326488 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) - 1597426 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 300312 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) - 25920 * e ^ (2:ℕ) * ν ^ (14:ℕ)
  + 56 * e * s ^ (13:ℕ) * ν ^ (2:ℕ) - 16756 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 196080 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) - 613432 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 629464 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) - 174132 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 21168 * e * s * ν ^ (14:ℕ) + 82 * s ^ (14:ℕ) * ν ^ (2:ℕ) + 4364 * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 41836 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 111648 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 25470 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 319740 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 72720 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT3r6 (e s ν : ℝ) : ℝ :=
  -(192 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)) - 4608 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 38016 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 125184 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 153792 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 62208 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 208 * e * s ^ (13:ℕ) * ν ^ (2:ℕ) + 4432 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 30048 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) + 70816 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 73360 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) + 33552 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 5184 * e * s * ν ^ (14:ℕ) + 304 * s ^ (14:ℕ) * ν ^ (2:ℕ) + 6640 * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 46752 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 114400 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 87664 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 12240 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 25920 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT3r7 (e s ν : ℝ) : ℝ :=
  127 * e ^ (4:ℕ) * s ^ (11:ℕ) + 5720 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 50410 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 125220 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 81519 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 74844 * e ^ (4:ℕ) * s * ν ^ (10:ℕ)
  + 62 * e ^ (3:ℕ) * s ^ (12:ℕ) + 6256 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 58772 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 135048 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 93918 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 158904 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 65 * e ^ (2:ℕ) * s ^ (13:ℕ) + 663 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 14082 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 60238 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 137619 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 165579 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 74844 * e ^ (2:ℕ) * s * ν ^ (12:ℕ) + 62 * e * s ^ (12:ℕ) * ν ^ (2:ℕ)
  + 6256 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) + 58772 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 135048 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) + 93918 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 158904 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) - 65 * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 536 * s ^ (11:ℕ) * ν ^ (4:ℕ) + 8362 * s ^ (9:ℕ) * ν ^ (6:ℕ) + 9828 * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 12399 * s ^ (5:ℕ) * ν ^ (10:ℕ) + 84060 * s ^ (3:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT3r8 (e s ν : ℝ) : ℝ :=
  -(254 * e ^ (3:ℕ) * s ^ (11:ℕ)) - 11440 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 100820 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 250440 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 163038 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 149688 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  + 240 * e ^ (2:ℕ) * s ^ (12:ℕ) - 336 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 11968 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 40768 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 150800 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 191088 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 5184 * e ^ (2:ℕ) * ν ^ (12:ℕ) + 398 * e * s ^ (13:ℕ) + 9036 * e * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 70420 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) + 206704 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 117886 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) - 262188 * e * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 87696 * e * s * ν ^ (12:ℕ) + 716 * s ^ (12:ℕ) * ν ^ (2:ℕ) + 5184 * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 12120 * s ^ (8:ℕ) * ν ^ (6:ℕ) - 130960 * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 226836 * s ^ (4:ℕ) * ν ^ (10:ℕ) - 112464 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT3r9 (e s ν : ℝ) : ℝ :=
  127 * e ^ (2:ℕ) * s ^ (11:ℕ) + 5720 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 50410 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 125220 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 81519 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 74844 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  - 302 * e * s ^ (12:ℕ) - 5920 * e * s ^ (10:ℕ) * ν ^ (2:ℕ) - 46804 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 175816 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) - 244718 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 32184 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 5184 * e * ν ^ (12:ℕ) - 333 * s ^ (13:ℕ)
  - 8280 * s ^ (11:ℕ) * ν ^ (2:ℕ) - 64766 * s ^ (9:ℕ) * ν ^ (4:ℕ) - 180268 * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 144893 * s ^ (5:ℕ) * ν ^ (8:ℕ) + 71292 * s ^ (3:ℕ) * ν ^ (10:ℕ) + 19008 * s * ν ^ (12:ℕ)
/-- Real part of the numerator of `T3`. -/
def qT3R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pT3r0 e s ν * k ^ (4:ℕ) + pT3r1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT3r2 e s ν * w ^ (2:ℕ) * c * β₂ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT3r3 e s ν * w ^ (3:ℕ) * c * α * β * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT3r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT3r5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT3r6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT3r7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT3r8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT3r9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `T3`. -/
def qT3I (_w _c _e _s _ν _α _β _γ _α₂ _β₂ _γ₂ _α₃ _k _V : ℝ) : ℝ :=
  0
/-- Denominator of `T3`. -/
def qT3D (_w _c _e s ν : ℝ) : ℝ := 6912 * ν ^ (6:ℕ) * s * (fS1 s ν) ^ (5:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c0 (e s ν : ℝ) :
    (0 =
      -(pa1r0 e s ν * pa3i0 e s ν) + pa1i0 e s ν * pa3r0 e s ν + pa1r0 e s ν * pa3i0 e s ν
      - pa1i0 e s ν * pa3r0 e s ν) := by
  simp only [pa1i0, pa1r0, pa3i0, pa3r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c1 (e s ν : ℝ) :
    (0 =
      -(pa1r0 e s ν * pa3i1 e s ν) + pa1i0 e s ν * pa3r1 e s ν + pa1r0 e s ν * pa3i1 e s ν
      - pa1i0 e s ν * pa3r1 e s ν) := by
  simp only [pa1i0, pa1r0, pa3i1, pa3r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c2 (e s ν : ℝ) :
    (0 =
      -(pa1r0 e s ν * pa3i2 e s ν) + pa1i0 e s ν * pa3r2 e s ν + pa1r0 e s ν * pa3i2 e s ν
      - pa1i0 e s ν * pa3r2 e s ν) := by
  simp only [pa1i0, pa1r0, pa3i2, pa3r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c3 (e s ν : ℝ) :
    (0 =
      -(pa1r0 e s ν * pa3i3 e s ν) + pa1i0 e s ν * pa3r3 e s ν + pa1r0 e s ν * pa3i3 e s ν
      - pa1i0 e s ν * pa3r3 e s ν) := by
  simp only [pa1i0, pa1r0, pa3i3, pa3r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c4 (e s ν : ℝ) :
    (0 =
      -(pa1r0 e s ν * pa3i4 e s ν) + pa1i0 e s ν * pa3r4 e s ν + pa1r0 e s ν * pa3i4 e s ν
      - pa1i0 e s ν * pa3r4 e s ν) := by
  simp only [pa1i0, pa1r0, pa3i4, pa3r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c5 (e s ν : ℝ) :
    (0 =
      -(pa1r0 e s ν * pa3i5 e s ν) + pa1i0 e s ν * pa3r5 e s ν + pa1r0 e s ν * pa3i5 e s ν
      - pa1i0 e s ν * pa3r5 e s ν) := by
  simp only [pa1i0, pa1r0, pa3i5, pa3r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c6 (e s ν : ℝ) :
    (0 =
      -(pa1r0 e s ν * pa3i6 e s ν) + pa1i0 e s ν * pa3r6 e s ν + pa1r0 e s ν * pa3i6 e s ν
      - pa1i0 e s ν * pa3r6 e s ν) := by
  simp only [pa1i0, pa1r0, pa3i6, pa3r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c7 (e s ν : ℝ) :
    (0 =
      -(pa1r0 e s ν * pa3i7 e s ν) + pa1i0 e s ν * pa3r7 e s ν + pa1r0 e s ν * pa3i7 e s ν
      - pa1i0 e s ν * pa3r7 e s ν) := by
  simp only [pa1i0, pa1r0, pa3i7, pa3r7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c8 (e s ν : ℝ) :
    (0 =
      -(pa1r0 e s ν * pa3i8 e s ν) + pa1i0 e s ν * pa3r8 e s ν + pa1r0 e s ν * pa3i8 e s ν
      - pa1i0 e s ν * pa3r8 e s ν) := by
  simp only [pa1i0, pa1r0, pa3i8, pa3r8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c9 (e s ν : ℝ) :
    (0 =
      -(pa1r0 e s ν * pa3i9 e s ν) + pa1i0 e s ν * pa3r9 e s ν + pa1r0 e s ν * pa3i9 e s ν
      - pa1i0 e s ν * pa3r9 e s ν) := by
  simp only [pa1i0, pa1r0, pa3i9, pa3r9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c10 (e s ν : ℝ) :
    (2 * ν * (fS1 s ν) * pT3r0 e s ν =
      pa1r0 e s ν * pa3r0 e s ν + pa1i0 e s ν * pa3i0 e s ν + pa1r0 e s ν * pa3r0 e s ν
      + pa1i0 e s ν * pa3i0 e s ν) := by
  simp only [fS1, pT3r0, pa1i0, pa1r0, pa3i0, pa3r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c11 (e s ν : ℝ) :
    (2 * ν * (fS1 s ν) * pT3r1 e s ν =
      pa1r0 e s ν * pa3r1 e s ν + pa1i0 e s ν * pa3i1 e s ν + pa1r0 e s ν * pa3r1 e s ν
      + pa1i0 e s ν * pa3i1 e s ν) := by
  simp only [fS1, pT3r1, pa1i0, pa1r0, pa3i1, pa3r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c12 (e s ν : ℝ) :
    (2 * ν * (fS1 s ν) * pT3r2 e s ν =
      pa1r0 e s ν * pa3r2 e s ν + pa1i0 e s ν * pa3i2 e s ν + pa1r0 e s ν * pa3r2 e s ν
      + pa1i0 e s ν * pa3i2 e s ν) := by
  simp only [fS1, pT3r2, pa1i0, pa1r0, pa3i2, pa3r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c13 (e s ν : ℝ) :
    (2 * ν * (fS1 s ν) * pT3r3 e s ν =
      pa1r0 e s ν * pa3r3 e s ν + pa1i0 e s ν * pa3i3 e s ν + pa1r0 e s ν * pa3r3 e s ν
      + pa1i0 e s ν * pa3i3 e s ν) := by
  simp only [fS1, pT3r3, pa1i0, pa1r0, pa3i3, pa3r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c14 (e s ν : ℝ) :
    (2 * ν * (fS1 s ν) * pT3r4 e s ν =
      pa1r0 e s ν * pa3r4 e s ν + pa1i0 e s ν * pa3i4 e s ν + pa1r0 e s ν * pa3r4 e s ν
      + pa1i0 e s ν * pa3i4 e s ν) := by
  simp only [fS1, pT3r4, pa1i0, pa1r0, pa3i4, pa3r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c15 (e s ν : ℝ) :
    (2 * ν * (fS1 s ν) * pT3r5 e s ν =
      pa1r0 e s ν * pa3r5 e s ν + pa1i0 e s ν * pa3i5 e s ν + pa1r0 e s ν * pa3r5 e s ν
      + pa1i0 e s ν * pa3i5 e s ν) := by
  simp only [fS1, pT3r5, pa1i0, pa1r0, pa3i5, pa3r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c16 (e s ν : ℝ) :
    (2 * ν * (fS1 s ν) * pT3r6 e s ν =
      pa1r0 e s ν * pa3r6 e s ν + pa1i0 e s ν * pa3i6 e s ν + pa1r0 e s ν * pa3r6 e s ν
      + pa1i0 e s ν * pa3i6 e s ν) := by
  simp only [fS1, pT3r6, pa1i0, pa1r0, pa3i6, pa3r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c17 (e s ν : ℝ) :
    (2 * ν * (fS1 s ν) * pT3r7 e s ν =
      pa1r0 e s ν * pa3r7 e s ν + pa1i0 e s ν * pa3i7 e s ν + pa1r0 e s ν * pa3r7 e s ν
      + pa1i0 e s ν * pa3i7 e s ν) := by
  simp only [fS1, pT3r7, pa1i0, pa1r0, pa3i7, pa3r7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c18 (e s ν : ℝ) :
    (2 * ν * (fS1 s ν) * pT3r8 e s ν =
      pa1r0 e s ν * pa3r8 e s ν + pa1i0 e s ν * pa3i8 e s ν + pa1r0 e s ν * pa3r8 e s ν
      + pa1i0 e s ν * pa3i8 e s ν) := by
  simp only [fS1, pT3r8, pa1i0, pa1r0, pa3i8, pa3r8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem iT3c19 (e s ν : ℝ) :
    (2 * ν * (fS1 s ν) * pT3r9 e s ν =
      pa1r0 e s ν * pa3r9 e s ν + pa1i0 e s ν * pa3i9 e s ν + pa1r0 e s ν * pa3r9 e s ν
      + pa1i0 e s ν * pa3i9 e s ν) := by
  simp only [fS1, pT3r9, pa1i0, pa1r0, pa3i9, pa3r9]; ring
/-- The real part of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem aT3r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qT3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2 * ν * (fS1 s ν)) =
      qa1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qa3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qa1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qa3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qa1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qa3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qa1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qa3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiT3c10_0 := iT3c10 e s ν
  have hiT3c11_0 := iT3c11 e s ν
  have hiT3c12_0 := iT3c12 e s ν
  have hiT3c13_0 := iT3c13 e s ν
  have hiT3c14_0 := iT3c14 e s ν
  have hiT3c15_0 := iT3c15 e s ν
  have hiT3c16_0 := iT3c16 e s ν
  have hiT3c17_0 := iT3c17 e s ν
  have hiT3c18_0 := iT3c18 e s ν
  have hiT3c19_0 := iT3c19 e s ν
  simp only [qT3R, qa1I, qa1R, qa3I, qa3R]
  linear_combination k ^ (4:ℕ) * hiT3c10_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) *
      hiT3c11_0
    + w ^ (2:ℕ) * c * β₂ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT3c12_0
    + w ^ (3:ℕ) * c * α * β * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT3c13_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT3c14_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT3c15_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT3c16_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT3c17_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT3c18_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT3c19_0
/-- The imaginary part of the step `T3`. -/
@[tmio M, powerlib_domain] private theorem aT3i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qT3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2 * ν * (fS1 s ν)) =
      -(qa1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qa3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
      + qa1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qa3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qa1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qa3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qa1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qa3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiT3c0_0 := iT3c0 e s ν
  have hiT3c1_0 := iT3c1 e s ν
  have hiT3c2_0 := iT3c2 e s ν
  have hiT3c3_0 := iT3c3 e s ν
  have hiT3c4_0 := iT3c4 e s ν
  have hiT3c5_0 := iT3c5 e s ν
  have hiT3c6_0 := iT3c6 e s ν
  have hiT3c7_0 := iT3c7 e s ν
  have hiT3c8_0 := iT3c8 e s ν
  have hiT3c9_0 := iT3c9 e s ν
  simp only [qT3I, qa1I, qa1R, qa3I, qa3R]
  linear_combination k ^ (4:ℕ) * hiT3c0_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT3c1_0
    + w ^ (2:ℕ) * c * β₂ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT3c2_0
    + w ^ (3:ℕ) * c * α * β * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT3c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT3c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT3c5_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT3c6_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT3c7_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT3c8_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ) * hiT3c9_0
/-- The closed form of the step `T3` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gT3 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X x_a1
    x_a3 : ℂ) (hX : X = (1:ℂ) * x_a1 * star x_a3 + (1:ℂ) * star x_a1 * x_a3) (h_a1 : x_a1 * ((qa1D
    w c e s ν : ℝ) : ℂ) = ((qa1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qa1I w c e s ν α β γ
    α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_a3 : x_a3 * ((qa3D w c e s ν : ℝ) : ℂ) = ((qa3R w c e s ν α β
    γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qa3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qT3D w c e s ν : ℝ) : ℂ) = ((qT3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qT3I w c
        e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : ((2:ℂ) * ((ν : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (2 * ν * (fS1 s ν) : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0))
        (hν)) (fS1_ne s hν)
    exact_mod_cast h
  have hs_a1 := rep_star h_a1
  have hs_a3 := rep_star h_a3
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aT3r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aT3i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qT3D w c e s ν * (2 * ν * (fS1 s ν)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qa1D w c e s ν * qa3D
      w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qT3D, qa1D, qa3D]; ring)
  push_cast at hD0
  have hD1 : ((qT3D w c e s ν * (2 * ν * (fS1 s ν)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qa1D w c e s ν * qa3D
      w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qT3D, qa1D, qa3D]; ring)
  push_cast at hD1
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_a1 * star x_a3) * hD0 + ((1:ℂ) * star x_a3 * ((qa3D w c e s ν :
      ℝ) : ℂ)) * h_a1 + ((1:ℂ) * (((qa1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qa1I w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * hs_a3 + ((1:ℂ) * star x_a1 * x_a3) * hD1 + ((1:ℂ) *
      x_a3 * ((qa3D w c e s ν : ℝ) : ℂ)) * hs_a1 + ((1:ℂ) * (((qa1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k
      V : ℝ) : ℂ) - ((qa1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_a3 - hr - I * hi +
      ((-1:ℂ) * ((qa1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qa3I w c e s ν α β γ α₂ β₂ γ₂
      α₃ k V : ℝ) : ℂ) * 1 + (-1:ℂ) * ((qa1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qa3I w c
      e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) * Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r0 (e s ν : ℝ) : ℝ :=
  -(322560 * e ^ (8:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)) - 10396800 * e ^ (8:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 91192320 * e ^ (8:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 83393280 * e ^ (8:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 3958732800 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 11399402880 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 5547248640 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 36204226560 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 5613649920 * e ^ (8:ℕ) * s * ν ^ (22:ℕ)
  - 645120 * e ^ (7:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) - 14924160 * e ^ (7:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 44559360 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 3283971840 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 26285944320 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 64657157760 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 3564864000 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 106828554240 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 45864714240 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) - 322560 * e ^ (6:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ)
  + 3149280 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ) + 422334720 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  + 6876619200 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 40712348160 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 73081162080 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 62870745600 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 188180536320 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 119071918080 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) - 16602071040 * e ^ (6:ℕ) * s * ν ^ (24:ℕ)
  + 9000000 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ) + 325509120 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ)
  + 3902371200 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  + 15891863040 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  - 11143131840 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  - 171090754560 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  - 204042297600 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  + 114576768000 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 58346127360 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ)
  + 1323360 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (8:ℕ) + 42144480 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (10:ℕ)
  + 352152000 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (12:ℕ)
  - 730486080 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (14:ℕ)
  - 20145814560 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (16:ℕ)
  - 71399993760 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (18:ℕ)
  - 63673539840 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (20:ℕ)
  + 43461711360 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (22:ℕ)
  + 2285936640 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (24:ℕ) + 4777574400 * e ^ (4:ℕ) * s * ν ^ (26:ℕ)
  + 4927680 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (10:ℕ)
  + 174954240 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (12:ℕ)
  + 2007803520 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (14:ℕ)
  + 6878096640 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (16:ℕ)
  - 17360573760 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (18:ℕ)
  - 121339307520 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (20:ℕ)
  - 121585443840 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (22:ℕ)
  + 96792330240 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (24:ℕ)
  - 38220595200 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (26:ℕ)
  + 1709280 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (10:ℕ) + 44352000 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (12:ℕ)
  + 73857600 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (14:ℕ)
  - 5947073280 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (16:ℕ)
  - 52549495200 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (18:ℕ)
  - 132308628480 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (20:ℕ)
  - 23096430720 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (22:ℕ)
  + 172477094400 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (24:ℕ)
  - 113993256960 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (26:ℕ) + 26993295360 * e ^ (2:ℕ) * s * ν ^ (28:ℕ)
  - 4717440 * e * s ^ (18:ℕ) * ν ^ (12:ℕ) - 165479040 * e * s ^ (16:ℕ) * ν ^ (14:ℕ)
  - 1850008320 * e * s ^ (14:ℕ) * ν ^ (16:ℕ) - 5729794560 * e * s ^ (12:ℕ) * ν ^ (18:ℕ)
  + 20068502400 * e * s ^ (10:ℕ) * ν ^ (20:ℕ) + 114408604800 * e * s ^ (8:ℕ) * ν ^ (22:ℕ)
  + 86021717760 * e * s ^ (6:ℕ) * ν ^ (24:ℕ) - 124612992000 * e * s ^ (4:ℕ) * ν ^ (26:ℕ)
  + 65990246400 * e * s ^ (2:ℕ) * ν ^ (28:ℕ) + 63360 * s ^ (19:ℕ) * ν ^ (12:ℕ)
  + 5679360 * s ^ (17:ℕ) * ν ^ (14:ℕ) + 154437120 * s ^ (15:ℕ) * ν ^ (16:ℕ)
  + 1751224320 * s ^ (13:ℕ) * ν ^ (18:ℕ) + 8225274240 * s ^ (11:ℕ) * ν ^ (20:ℕ)
  + 8213794560 * s ^ (9:ℕ) * ν ^ (22:ℕ) - 33693039360 * s ^ (7:ℕ) * ν ^ (24:ℕ)
  - 53617904640 * s ^ (5:ℕ) * ν ^ (26:ℕ) + 38996951040 * s ^ (3:ℕ) * ν ^ (28:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r1 (e s ν : ℝ) : ℝ :=
  -(322560 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)) - 10396800 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 91192320 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 83393280 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 3958732800 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 11399402880 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 5547248640 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 36204226560 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 5613649920 * e ^ (6:ℕ) * s * ν ^ (22:ℕ)
  - 322560 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) - 4415040 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 140382720 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 3270856320 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 22812468480 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 54709732800 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 10102291200 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 73174855680 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 37742837760 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ)
  + 7614720 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ) + 288270720 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  + 3801888000 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 20390515200 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 32499210240 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 41981385600 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 110124817920 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 37782650880 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) - 10032906240 * e ^ (4:ℕ) * s * ν ^ (24:ℕ)
  + 1391040 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ) + 48404160 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ)
  + 527667840 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  + 1365805440 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  - 8980879680 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  - 50036212800 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  - 71338049280 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  - 10504857600 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 8002437120 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ)
  + 4792320 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (10:ℕ)
  + 181370880 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (12:ℕ)
  + 2391621120 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (14:ℕ)
  + 12851804160 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (16:ℕ)
  + 21189012480 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (18:ℕ)
  - 18733178880 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (20:ℕ)
  - 36761172480 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (22:ℕ)
  + 67890493440 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (24:ℕ) - 10630103040 * e ^ (2:ℕ) * s * ν ^ (26:ℕ)
  + 1713600 * e * s ^ (18:ℕ) * ν ^ (10:ℕ) + 52819200 * e * s ^ (16:ℕ) * ν ^ (12:ℕ)
  + 387285120 * e * s ^ (14:ℕ) * ν ^ (14:ℕ) - 1905050880 * e * s ^ (12:ℕ) * ν ^ (16:ℕ)
  - 31793348160 * e * s ^ (10:ℕ) * ν ^ (18:ℕ) - 104745945600 * e * s ^ (8:ℕ) * ν ^ (20:ℕ)
  - 81440340480 * e * s ^ (6:ℕ) * ν ^ (22:ℕ) + 62669998080 * e * s ^ (4:ℕ) * ν ^ (24:ℕ)
  - 45745274880 * e * s ^ (2:ℕ) * ν ^ (26:ℕ) - 3144960 * s ^ (17:ℕ) * ν ^ (12:ℕ)
  - 117296640 * s ^ (15:ℕ) * ν ^ (14:ℕ) - 1501459200 * s ^ (13:ℕ) * ν ^ (16:ℕ)
  - 7455317760 * s ^ (11:ℕ) * ν ^ (18:ℕ) - 7351464960 * s ^ (9:ℕ) * ν ^ (20:ℕ)
  + 34647609600 * s ^ (7:ℕ) * ν ^ (22:ℕ) + 67816396800 * s ^ (5:ℕ) * ν ^ (24:ℕ)
  - 6096384000 * s ^ (3:ℕ) * ν ^ (26:ℕ) + 5016453120 * s * ν ^ (28:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r2 (e s ν : ℝ) : ℝ :=
  322560 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ) + 10396800 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 91192320 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 83393280 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 3958732800 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 11399402880 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 5547248640 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 36204226560 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) - 5613649920 * e ^ (5:ℕ) * s * ν ^ (22:ℕ)
  + 322560 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) + 4829760 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 122964480 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 2996933760 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 20769765120 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 47220511680 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 2625672960 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 81274337280 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 36667883520 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ)
  - 7171200 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ) - 268266240 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 3456023040 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 17488546560 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 20415623040 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 63455731200 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 113918768640 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 60885043200 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) + 9435709440 * e ^ (3:ℕ) * s * ν ^ (24:ℕ)
  - 1362240 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (8:ℕ) - 43142400 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (10:ℕ)
  - 353243520 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (12:ℕ)
  + 876625920 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 21419421120 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (16:ℕ)
  + 74592725760 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (18:ℕ)
  + 64987764480 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (20:ℕ)
  - 37925729280 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (22:ℕ)
  + 23111516160 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (24:ℕ) - 11520 * e * s ^ (17:ℕ) * ν ^ (10:ℕ)
  - 69120 * e * s ^ (15:ℕ) * ν ^ (12:ℕ) + 9365760 * e * s ^ (13:ℕ) * ν ^ (14:ℕ)
  + 199146240 * e * s ^ (11:ℕ) * ν ^ (16:ℕ) + 1565084160 * e * s ^ (9:ℕ) * ν ^ (18:ℕ)
  + 5281908480 * e * s ^ (7:ℕ) * ν ^ (20:ℕ) + 6558266880 * e * s ^ (5:ℕ) * ν ^ (22:ℕ)
  - 95385600 * e * s ^ (3:ℕ) * ν ^ (24:ℕ) - 2747105280 * e * s * ν ^ (26:ℕ)
  - 368640 * s ^ (18:ℕ) * ν ^ (10:ℕ) - 11289600 * s ^ (16:ℕ) * ν ^ (12:ℕ)
  - 81573120 * s ^ (14:ℕ) * ν ^ (14:ℕ) + 412404480 * s ^ (12:ℕ) * ν ^ (16:ℕ)
  + 6694629120 * s ^ (10:ℕ) * ν ^ (18:ℕ) + 22021551360 * s ^ (8:ℕ) * ν ^ (20:ℕ)
  + 19680975360 * s ^ (6:ℕ) * ν ^ (22:ℕ) - 12492195840 * s ^ (4:ℕ) * ν ^ (24:ℕ)
  - 2030469120 * s ^ (2:ℕ) * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r3 (e s ν : ℝ) : ℝ :=
  3536 * e ^ (12:ℕ) * s ^ (15:ℕ) + 300496 * e ^ (12:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 8811872 * e ^ (12:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 112667552 * e ^ (12:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 659755408 * e ^ (12:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 1708769168 * e ^ (12:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 1780305984 * e ^ (12:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 627139584 * e ^ (12:ℕ) * s * ν ^ (14:ℕ)
  + 14144 * e ^ (11:ℕ) * s ^ (16:ℕ) + 1276288 * e ^ (11:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 38607296 * e ^ (11:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 502121984 * e ^ (11:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 2970310336 * e ^ (11:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 7748463488 * e ^ (11:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 8123678784 * e ^ (11:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 2860842240 * e ^ (11:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 19906560 * e ^ (11:ℕ) * ν ^ (16:ℕ)
  + 21216 * e ^ (10:ℕ) * s ^ (17:ℕ) + 2099048 * e ^ (10:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 65801032 * e ^ (10:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 859612592 * e ^ (10:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 4945261424 * e ^ (10:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 11737646152 * e ^ (10:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 8801252072 * e ^ (10:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 1116794592 * e ^ (10:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 2329772544 * e ^ (10:ℕ) * s * ν ^ (16:ℕ)
  + 14144 * e ^ (9:ℕ) * s ^ (18:ℕ) + 1664448 * e ^ (9:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  + 54898704 * e ^ (9:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) + 710986000 * e ^ (9:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 3756376608 * e ^ (9:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 6348259296 * e ^ (9:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 3656277424 * e ^ (9:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 13727849904 * e ^ (9:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 6777162432 * e ^ (9:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 44789760 * e ^ (9:ℕ) * ν ^ (18:ℕ)
  + 3536 * e ^ (8:ℕ) * s ^ (19:ℕ) + 654496 * e ^ (8:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ)
  + 23965541 * e ^ (8:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) + 314863829 * e ^ (8:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 1534898422 * e ^ (8:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 1333912778 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 6725503071 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 12125626287 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 5089234428 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 220325184 * e ^ (8:ℕ) * s * ν ^ (18:ℕ)
  + 133376 * e ^ (7:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 6459004 * e ^ (7:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 108336188 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 777373064 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 2229070456 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 519576140 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 7914765300 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 10840587408 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 3661355520 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 298598400 * e ^ (7:ℕ) * ν ^ (20:ℕ)
  + 20072 * e ^ (6:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) + 1604566 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  + 43511578 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) + 467370576 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 1654525932 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 1868448746 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 16919690366 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 16978743580 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 2016404784 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 5172989184 * e ^ (6:ℕ) * s * ν ^ (20:ℕ)
  + 250860 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 10815056 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 121838188 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 131333936 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 3295883260 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 9844015280 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 1976407076 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 18095677488 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 8944235136 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 646963200 * e ^ (5:ℕ) * ν ^ (22:ℕ)
  + 32853 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) + 1743291 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 23403458 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ) + 73473460 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 172644559 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 93532907 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 4020063952 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 3548955062 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 2741677704 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) - 2588526720 * e ^ (4:ℕ) * s * ν ^ (22:ℕ)
  + 156008 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) + 5572092 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 55689348 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 29148520 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 1719918096 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 6255269556 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 6073587484 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 1036056816 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ) + 3297024 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ)
  - 477757440 * e ^ (3:ℕ) * ν ^ (24:ℕ) + 16394 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ)
  + 779788 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ) + 2949842 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 125329996 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 1065766274 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 1689939484 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 2001103446 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 255335004 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 6810898608 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) - 4313440512 * e ^ (2:ℕ) * s * ν ^ (24:ℕ)
  + 24380 * e * s ^ (18:ℕ) * ν ^ (8:ℕ) - 434264 * e * s ^ (16:ℕ) * ν ^ (10:ℕ)
  - 11435068 * e * s ^ (14:ℕ) * ν ^ (12:ℕ) + 2808944 * e * s ^ (12:ℕ) * ν ^ (14:ℕ)
  + 550780996 * e * s ^ (10:ℕ) * ν ^ (16:ℕ) + 730372904 * e * s ^ (8:ℕ) * ν ^ (18:ℕ)
  - 4560018948 * e * s ^ (6:ℕ) * ν ^ (20:ℕ) - 8120793024 * e * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 2964288960 * e * s ^ (2:ℕ) * ν ^ (24:ℕ) + 403107840 * e * ν ^ (26:ℕ)
  + 77 * s ^ (19:ℕ) * ν ^ (8:ℕ) + 7783 * s ^ (17:ℕ) * ν ^ (10:ℕ)
  + 1187933 * s ^ (15:ℕ) * ν ^ (12:ℕ) + 19203827 * s ^ (13:ℕ) * ν ^ (14:ℕ)
  + 77306515 * s ^ (11:ℕ) * ν ^ (16:ℕ) - 153240043 * s ^ (9:ℕ) * ν ^ (18:ℕ)
  - 1135257057 * s ^ (7:ℕ) * ν ^ (20:ℕ) - 1054254447 * s ^ (5:ℕ) * ν ^ (22:ℕ)
  + 139317732 * s ^ (3:ℕ) * ν ^ (24:ℕ) + 270838080 * s * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r4 (e s ν : ℝ) : ℝ :=
  40608 * e ^ (9:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 1837728 * e ^ (9:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 31617216 * e ^ (9:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 264050496 * e ^ (9:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 1133681184 * e ^ (9:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 2484424224 * e ^ (9:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 2655821952 * e ^ (9:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 1250007552 * e ^ (9:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 179159040 * e ^ (9:ℕ) * ν ^ (18:ℕ)
  + 121824 * e ^ (8:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 5591808 * e ^ (8:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 97660512 * e ^ (8:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 828233856 * e ^ (8:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 3607524000 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 7976772864 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 8486715168 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 3879833472 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 498410496 * e ^ (8:ℕ) * s * ν ^ (18:ℕ)
  + 121824 * e ^ (7:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 5597496 * e ^ (7:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 96489720 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 784515312 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 3057993936 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 4902443928 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 479206872 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 5615424576 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 4273316352 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 716636160 * e ^ (7:ℕ) * ν ^ (20:ℕ)
  + 40608 * e ^ (6:ℕ) * s ^ (19:ℕ) * ν ^ (2:ℕ) + 1841544 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  + 29386296 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) + 184551552 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 136947024 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 3119994360 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 11915832168 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 15586656912 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 7674557760 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 903757824 * e ^ (6:ℕ) * s * ν ^ (20:ℕ)
  + 69192 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 2111184 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 17582616 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) - 7072992 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 561866760 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 1360112688 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 1115521704 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 4548868416 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 2970805248 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 358318080 * e ^ (5:ℕ) * ν ^ (22:ℕ)
  + 71064 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ) + 3072384 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 47379816 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 317936016 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 838180008 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 76651488 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 3210342120 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 5633022960 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 3919416768 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) - 1008764928 * e ^ (4:ℕ) * s * ν ^ (22:ℕ)
  - 67968 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) - 4888728 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 107961336 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 1032592176 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 4602025584 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 9101174904 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 5907462552 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 2346003648 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 3541501440 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) + 716636160 * e ^ (3:ℕ) * ν ^ (24:ℕ)
  + 30960 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ) + 1287288 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ)
  + 21828312 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  + 215418240 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 1454988384 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 6502048632 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 15972114456 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 18240750864 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 8448141888 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) + 937598976 * e ^ (2:ℕ) * s * ν ^ (24:ℕ)
  - 15336 * e * s ^ (18:ℕ) * ν ^ (8:ℕ) - 1443024 * e * s ^ (16:ℕ) * ν ^ (10:ℕ)
  - 30891960 * e * s ^ (14:ℕ) * ν ^ (12:ℕ) - 272621088 * e * s ^ (12:ℕ) * ν ^ (14:ℕ)
  - 1246215384 * e * s ^ (10:ℕ) * ν ^ (16:ℕ) - 3972299472 * e * s ^ (8:ℕ) * ν ^ (18:ℕ)
  - 9028201608 * e * s ^ (6:ℕ) * ν ^ (20:ℕ) - 10474111296 * e * s ^ (4:ℕ) * ν ^ (22:ℕ)
  - 4952627712 * e * s ^ (2:ℕ) * ν ^ (24:ℕ) - 537477120 * e * ν ^ (26:ℕ)
  + 504 * s ^ (19:ℕ) * ν ^ (8:ℕ) - 65376 * s ^ (17:ℕ) * ν ^ (10:ℕ)
  - 1757016 * s ^ (15:ℕ) * ν ^ (12:ℕ) - 15626736 * s ^ (13:ℕ) * ν ^ (14:ℕ)
  - 74478456 * s ^ (11:ℕ) * ν ^ (16:ℕ) - 302121216 * s ^ (9:ℕ) * ν ^ (18:ℕ)
  - 710148456 * s ^ (7:ℕ) * ν ^ (20:ℕ) - 199598256 * s ^ (5:ℕ) * ν ^ (22:ℕ)
  + 813167424 * s ^ (3:ℕ) * ν ^ (24:ℕ) + 544195584 * s * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r5 (e s ν : ℝ) : ℝ :=
  -(11520 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)) - 483840 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 7637760 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) - 57876480 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 224121600 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 454187520 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 491869440 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 270812160 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 59719680 * e ^ (6:ℕ) * s * ν ^ (20:ℕ)
  - 23040 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) - 967680 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 15275520 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 115752960 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 448243200 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 908375040 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 983738880 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 541624320 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 119439360 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 11520 * e ^ (4:ℕ) * s ^ (19:ℕ) * ν ^ (4:ℕ)
  - 453600 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ) - 6367680 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 37827360 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 72195840 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 134131680 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 700372800 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 1020345120 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 651162240 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 156764160 * e ^ (4:ℕ) * s * ν ^ (22:ℕ)
  + 17280 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (6:ℕ) + 725760 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 11456640 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 86814720 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 336182400 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 681281280 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 737804160 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 406218240 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ) + 89579520 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ)
  - 12960 * e ^ (2:ℕ) * s ^ (19:ℕ) * ν ^ (6:ℕ) - 541440 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 8471520 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ) - 63201600 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 237667680 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 454930560 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 439806240 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 181696320 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ) + 518400 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ)
  + 14929920 * e ^ (2:ℕ) * s * ν ^ (24:ℕ) + 40320 * e * s ^ (18:ℕ) * ν ^ (8:ℕ)
  + 1693440 * e * s ^ (16:ℕ) * ν ^ (10:ℕ) + 26732160 * e * s ^ (14:ℕ) * ν ^ (12:ℕ)
  + 202567680 * e * s ^ (12:ℕ) * ν ^ (14:ℕ) + 784425600 * e * s ^ (10:ℕ) * ν ^ (16:ℕ)
  + 1589656320 * e * s ^ (8:ℕ) * ν ^ (18:ℕ) + 1721543040 * e * s ^ (6:ℕ) * ν ^ (20:ℕ)
  + 947842560 * e * s ^ (4:ℕ) * ν ^ (22:ℕ) + 209018880 * e * s ^ (2:ℕ) * ν ^ (24:ℕ)
  - 1440 * s ^ (19:ℕ) * ν ^ (8:ℕ) - 99360 * s ^ (17:ℕ) * ν ^ (10:ℕ)
  - 2587680 * s ^ (15:ℕ) * ν ^ (12:ℕ) - 33012000 * s ^ (13:ℕ) * ν ^ (14:ℕ)
  - 223348320 * s ^ (11:ℕ) * ν ^ (16:ℕ) - 813183840 * s ^ (9:ℕ) * ν ^ (18:ℕ)
  - 1594366560 * s ^ (7:ℕ) * ν ^ (20:ℕ) - 1693910880 * s ^ (5:ℕ) * ν ^ (22:ℕ)
  - 921456000 * s ^ (3:ℕ) * ν ^ (24:ℕ) - 201553920 * s * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r6 (e s ν : ℝ) : ℝ :=
  -(80640 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)) - 2599200 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 22798080 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 20848320 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 989683200 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 2849850720 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 1386812160 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 9051056640 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 1403412480 * e ^ (4:ℕ) * s * ν ^ (22:ℕ)
  + 1523520 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ) + 59051520 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 814435200 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 4834748160 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 11190576960 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 4159929600 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 9880289280 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 7405240320 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) + 332640 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (8:ℕ)
  + 12238560 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (10:ℕ)
  + 151796160 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 676520640 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 124308000 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 7763744160 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 17884074240 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 11050007040 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (22:ℕ) - 268738560 * e ^ (2:ℕ) * s * ν ^ (24:ℕ)
  + 1523520 * e * s ^ (16:ℕ) * ν ^ (10:ℕ) + 59051520 * e * s ^ (14:ℕ) * ν ^ (12:ℕ)
  + 814435200 * e * s ^ (12:ℕ) * ν ^ (14:ℕ) + 4834748160 * e * s ^ (10:ℕ) * ν ^ (16:ℕ)
  + 11190576960 * e * s ^ (8:ℕ) * ν ^ (18:ℕ) + 4159929600 * e * s ^ (6:ℕ) * ν ^ (20:ℕ)
  - 9880289280 * e * s ^ (4:ℕ) * ν ^ (22:ℕ) + 7405240320 * e * s ^ (2:ℕ) * ν ^ (24:ℕ)
  + 413280 * s ^ (17:ℕ) * ν ^ (10:ℕ) + 14837760 * s ^ (15:ℕ) * ν ^ (12:ℕ)
  + 174594240 * s ^ (13:ℕ) * ν ^ (14:ℕ) + 655672320 * s ^ (11:ℕ) * ν ^ (16:ℕ)
  - 1113991200 * s ^ (9:ℕ) * ν ^ (18:ℕ) - 10613594880 * s ^ (7:ℕ) * ν ^ (20:ℕ)
  - 16497262080 * s ^ (5:ℕ) * ν ^ (22:ℕ) - 1998950400 * s ^ (3:ℕ) * ν ^ (24:ℕ)
  - 1672151040 * s * ν ^ (26:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r7 (e s ν : ℝ) : ℝ :=
  161280 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ) + 5198400 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 45596160 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 41696640 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 1979366400 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 5699701440 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 2773624320 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 18102113280 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) - 2806824960 * e ^ (3:ℕ) * s * ν ^ (22:ℕ)
  - 2839680 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (8:ℕ) - 109393920 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 1491909120 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 8648144640 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 18636543360 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 1955877120 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 23810319360 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 14273003520 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (22:ℕ) - 792000 * e * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 28379520 * e * s ^ (15:ℕ) * ν ^ (10:ℕ) - 332807040 * e * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 1240669440 * e * s ^ (11:ℕ) * ν ^ (14:ℕ) + 2125235520 * e * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 19654623360 * e * s ^ (7:ℕ) * ν ^ (18:ℕ) + 28932687360 * e * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 82944000 * e * s ^ (3:ℕ) * ν ^ (22:ℕ) + 1911029760 * e * s * ν ^ (24:ℕ)
  + 259200 * s ^ (16:ℕ) * ν ^ (10:ℕ) + 10679040 * s ^ (14:ℕ) * ν ^ (12:ℕ)
  + 162984960 * s ^ (12:ℕ) * ν ^ (14:ℕ) + 1159038720 * s ^ (10:ℕ) * ν ^ (16:ℕ)
  + 3930871680 * s ^ (8:ℕ) * ν ^ (18:ℕ) + 5880522240 * s ^ (6:ℕ) * ν ^ (20:ℕ)
  + 2956124160 * s ^ (4:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r8 (e s ν : ℝ) : ℝ :=
  -(80640 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)) - 2599200 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 22798080 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 20848320 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 989683200 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 2849850720 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 1386812160 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 9051056640 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 1403412480 * e ^ (2:ℕ) * s * ν ^ (22:ℕ)
  + 1316160 * e * s ^ (16:ℕ) * ν ^ (8:ℕ) + 50342400 * e * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 677473920 * e * s ^ (12:ℕ) * ν ^ (12:ℕ) + 3813396480 * e * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 7445966400 * e * s ^ (8:ℕ) * ν ^ (16:ℕ) - 2204052480 * e * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 13930030080 * e * s ^ (4:ℕ) * ν ^ (20:ℕ) + 6867763200 * e * s ^ (2:ℕ) * ν ^ (22:ℕ)
  + 305280 * s ^ (17:ℕ) * ν ^ (8:ℕ) + 10548000 * s ^ (15:ℕ) * ν ^ (10:ℕ)
  + 113448960 * s ^ (13:ℕ) * ν ^ (12:ℕ) + 280445760 * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 1932117120 * s ^ (9:ℕ) * ν ^ (16:ℕ) - 9947645280 * s ^ (7:ℕ) * ν ^ (18:ℕ)
  - 12049977600 * s ^ (5:ℕ) * ν ^ (20:ℕ) + 2267896320 * s ^ (3:ℕ) * ν ^ (22:ℕ)
  - 686776320 * s * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r9 (e s ν : ℝ) : ℝ :=
  7072 * e ^ (10:ℕ) * s ^ (15:ℕ) + 600992 * e ^ (10:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 17623744 * e ^ (10:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 225335104 * e ^ (10:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 1319510816 * e ^ (10:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 3417538336 * e ^ (10:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 3560611968 * e ^ (10:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 1254279168 * e ^ (10:ℕ) * s * ν ^ (14:ℕ)
  + 21216 * e ^ (9:ℕ) * s ^ (16:ℕ) + 1988736 * e ^ (9:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 61270752 * e ^ (9:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 804634752 * e ^ (9:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 4786754208 * e ^ (9:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 12536082048 * e ^ (9:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 13187973024 * e ^ (9:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 4643547264 * e ^ (9:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 49766400 * e ^ (9:ℕ) * ν ^ (16:ℕ)
  + 21216 * e ^ (8:ℕ) * s ^ (17:ℕ) + 2352120 * e ^ (8:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 77235672 * e ^ (8:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 1030476432 * e ^ (8:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 5971578000 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 14073574296 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 9934480440 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 2473983648 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 3350896128 * e ^ (8:ℕ) * s * ν ^ (16:ℕ)
  + 7072 * e ^ (7:ℕ) * s ^ (18:ℕ) + 1165688 * e ^ (7:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  + 42466480 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) + 570858856 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 3011402528 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 4577425864 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 5390977104 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 14537913768 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 6944364576 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 106997760 * e ^ (7:ℕ) * ν ^ (18:ℕ)
  + 225000 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 10553580 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 157539060 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 877560840 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 1274291280 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 2772450180 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 7967918700 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 5588069040 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 936541440 * e ^ (6:ℕ) * s * ν ^ (18:ℕ)
  + 23688 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 2039280 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 52708800 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 554570664 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 2287320936 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 1327314432 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 10278045264 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 16373909016 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 6360392160 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 191600640 * e ^ (5:ℕ) * ν ^ (20:ℕ)
  + 392124 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) + 16103464 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 190187828 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 465690208 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 3226919708 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 14418446968 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 12294487124 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 3134672496 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 4528846080 * e ^ (4:ℕ) * s * ν ^ (20:ℕ)
  + 28608 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 1435896 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 12915648 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) - 75491880 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 992172384 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 1121075928 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 6730504512 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 12924941832 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 5901395616 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 77137920 * e ^ (3:ℕ) * ν ^ (22:ℕ)
  + 201312 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ) + 7551948 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 98849004 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 555242664 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 1409851704 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 2072258268 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 3007571772 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 2655972720 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 774551808 * e ^ (2:ℕ) * s * ν ^ (22:ℕ)
  + 11992 * e * s ^ (18:ℕ) * ν ^ (6:ℕ) + 541088 * e * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 684592 * e * s ^ (14:ℕ) * ν ^ (10:ℕ) - 120474440 * e * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 1072725544 * e * s ^ (10:ℕ) * ν ^ (14:ℕ) - 2657718704 * e * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 918509376 * e * s ^ (6:ℕ) * ν ^ (18:ℕ) + 1572964056 * e * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 673875936 * e * s ^ (2:ℕ) * ν ^ (22:ℕ) - 111974400 * e * ν ^ (24:ℕ)
  + 12972 * s ^ (17:ℕ) * ν ^ (8:ℕ) - 342984 * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 10434444 * s ^ (13:ℕ) * ν ^ (12:ℕ) - 45739392 * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 164819796 * s ^ (9:ℕ) * ν ^ (16:ℕ) + 964191576 * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 817198092 * s ^ (5:ℕ) * ν ^ (20:ℕ) - 32173200 * s ^ (3:ℕ) * ν ^ (22:ℕ)
  - 85660416 * s * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r10 (e s ν : ℝ) : ℝ :=
  13536 * e ^ (7:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 612576 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 10539072 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 88016832 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 377893728 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 828141408 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 885273984 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 416669184 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 59719680 * e ^ (7:ℕ) * ν ^ (18:ℕ)
  + 27072 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 1259712 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 22322304 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 192104064 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 847717056 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 1885311936 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 1982469888 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 864684288 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 90823680 * e ^ (6:ℕ) * s * ν ^ (18:ℕ)
  + 13536 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 639432 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 11209608 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 90273744 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 322049520 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 290261736 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 838075608 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 1856236032 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 1179277056 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 209018880 * e ^ (5:ℕ) * ν ^ (20:ℕ)
  + 10224 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) + 190584 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 1881432 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) - 60290352 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 445952448 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 1320847848 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 1642140504 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 816636384 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 107619840 * e ^ (4:ℕ) * s * ν ^ (20:ℕ)
  + 17928 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 804888 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 13358016 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 105572016 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 420921864 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 834782904 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 767624112 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 261384192 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ) + 622080 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ)
  - 14760 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ) - 969912 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 21431232 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 217234224 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 1092539304 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 2696169816 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 3122092656 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 1561578048 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) - 239874048 * e ^ (2:ℕ) * s * ν ^ (22:ℕ)
  + 4392 * e * s ^ (18:ℕ) * ν ^ (6:ℕ) + 178992 * e * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 2760984 * e * s ^ (14:ℕ) * ν ^ (10:ℕ) + 25837344 * e * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 186889176 * e * s ^ (10:ℕ) * ν ^ (14:ℕ) + 922414896 * e * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 2433841128 * e * s ^ (6:ℕ) * ν ^ (18:ℕ) + 3002894208 * e * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 1596568320 * e * s ^ (2:ℕ) * ν ^ (22:ℕ) + 268738560 * e * ν ^ (24:ℕ)
  + 2088 * s ^ (17:ℕ) * ν ^ (8:ℕ) + 99216 * s ^ (15:ℕ) * ν ^ (10:ℕ)
  + 2772504 * s ^ (13:ℕ) * ν ^ (12:ℕ) + 35160192 * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 201130200 * s ^ (9:ℕ) * ν ^ (16:ℕ) + 509989968 * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 502517736 * s ^ (5:ℕ) * ν ^ (20:ℕ) + 119742624 * s ^ (3:ℕ) * ν ^ (22:ℕ)
  - 41430528 * s * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r11 (e s ν : ℝ) : ℝ :=
  -(7072 * e ^ (9:ℕ) * s ^ (15:ℕ)) - 600992 * e ^ (9:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  - 17623744 * e ^ (9:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 225335104 * e ^ (9:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 1319510816 * e ^ (9:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 3417538336 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 3560611968 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 1254279168 * e ^ (9:ℕ) * s * ν ^ (14:ℕ)
  - 21216 * e ^ (8:ℕ) * s ^ (16:ℕ) - 1914432 * e ^ (8:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 57910944 * e ^ (8:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 753182976 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 4455465504 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 11622695232 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 12185518176 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 4291263360 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 29859840 * e ^ (8:ℕ) * ν ^ (16:ℕ)
  - 21216 * e ^ (7:ℕ) * s ^ (17:ℕ) - 2142088 * e ^ (7:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 67434344 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 876559216 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 4951744432 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 11116041704 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 6308527240 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 4154023008 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 3487007232 * e ^ (7:ℕ) * s * ν ^ (16:ℕ)
  - 7072 * e ^ (6:ℕ) * s ^ (18:ℕ) - 940808 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  - 31699408 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) - 400479832 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 1894253600 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 1459444792 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 8856637872 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 15859717272 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 7224938208 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 156764160 * e ^ (6:ℕ) * ν ^ (18:ℕ)
  - 108120 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) - 4766336 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 64528888 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 274284896 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 230845240 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 3290506880 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 5174974744 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 2484915552 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 155188224 * e ^ (5:ℕ) * s * ν ^ (18:ℕ)
  + 4040 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) - 518324 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 25636996 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 368361712 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 2018890976 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 3583556884 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 885982140 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 4296531960 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 340591392 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 1162045440 * e ^ (4:ℕ) * ν ^ (20:ℕ)
  - 310872 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) - 13268336 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 173975272 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 724476800 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 299335000 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 5247625808 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 2649718504 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 5714559072 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 3979445760 * e ^ (3:ℕ) * s * ν ^ (20:ℕ)
  - 6620 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) - 296908 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 2734672 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) + 139652464 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 1112241764 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 2591096116 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 551119176 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 1253814552 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 977570208 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 1167022080 * e ^ (2:ℕ) * ν ^ (22:ℕ)
  - 86304 * e * s ^ (17:ℕ) * ν ^ (6:ℕ) - 3187608 * e * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 41229624 * e * s ^ (13:ℕ) * ν ^ (10:ℕ) - 212892240 * e * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 333936528 * e * s ^ (9:ℕ) * ν ^ (14:ℕ) + 532822344 * e * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 2211220584 * e * s ^ (5:ℕ) * ν ^ (18:ℕ) + 2227401504 * e * s ^ (3:ℕ) * ν ^ (20:ℕ)
  + 708175872 * e * s * ν ^ (22:ℕ) + 3436 * s ^ (18:ℕ) * ν ^ (6:ℕ)
  + 73520 * s ^ (16:ℕ) * ν ^ (8:ℕ) + 1335076 * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 25004680 * s ^ (12:ℕ) * ν ^ (12:ℕ) + 180306836 * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 384195040 * s ^ (8:ℕ) * ν ^ (16:ℕ) - 33710724 * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 416384280 * s ^ (4:ℕ) * ν ^ (20:ℕ) - 87861024 * s ^ (2:ℕ) * ν ^ (22:ℕ) + 67184640 * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r12 (e s ν : ℝ) : ℝ :=
  40608 * e ^ (7:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 1837728 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 31617216 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 264050496 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 1133681184 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 2484424224 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 2655821952 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 1250007552 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 179159040 * e ^ (7:ℕ) * ν ^ (18:ℕ)
  + 81216 * e ^ (6:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 3768336 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 66524112 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 570095712 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 2507774688 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 5590511568 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 5974001424 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 2730504384 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 346498560 * e ^ (6:ℕ) * s * ν ^ (18:ℕ)
  + 40608 * e ^ (5:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) + 1948176 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 34728624 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) + 287458272 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 1101507840 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 1498215888 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 945224784 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 3549756096 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 2281644288 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 328458240 * e ^ (5:ℕ) * ν ^ (20:ℕ)
  + 74592 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) + 2119392 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 15747264 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) - 31818816 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 769591584 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 2720106144 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 3291662592 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 1262034432 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 33592320 * e ^ (4:ℕ) * s * ν ^ (20:ℕ)
  + 57024 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 2386656 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 36911520 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 262734912 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 865414656 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 1143835488 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 55984032 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 1205214336 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 993503232 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 238878720 * e ^ (3:ℕ) * ν ^ (22:ℕ)
  + 4320 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ) - 1301328 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 45625968 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 546009696 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 2901943296 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 7230891024 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 8287907184 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 4025477952 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) - 568207872 * e ^ (2:ℕ) * s * ν ^ (22:ℕ)
  + 16416 * e * s ^ (18:ℕ) * ν ^ (6:ℕ) + 479088 * e * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 4020624 * e * s ^ (14:ℕ) * ν ^ (10:ℕ) + 6893856 * e * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 27957312 * e * s ^ (10:ℕ) * ν ^ (14:ℕ) + 779300784 * e * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 3485633040 * e * s ^ (6:ℕ) * ν ^ (18:ℕ) + 5000363712 * e * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 2538148608 * e * s ^ (2:ℕ) * ν ^ (22:ℕ) + 268738560 * e * ν ^ (24:ℕ)
  + 10944 * s ^ (17:ℕ) * ν ^ (8:ℕ) + 347616 * s ^ (15:ℕ) * ν ^ (10:ℕ)
  + 5150880 * s ^ (13:ℕ) * ν ^ (12:ℕ) + 55904832 * s ^ (11:ℕ) * ν ^ (14:ℕ)
  + 375422976 * s ^ (9:ℕ) * ν ^ (16:ℕ) + 1079726688 * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 977756832 * s ^ (5:ℕ) * ν ^ (20:ℕ) - 32939136 * s ^ (3:ℕ) * ν ^ (22:ℕ)
  - 255301632 * s * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r13 (e s ν : ℝ) : ℝ :=
  2880 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) + 120960 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 1909440 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) + 14469120 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 56030400 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ) + 113546880 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 122967360 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ) + 67703040 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 14929920 * e ^ (4:ℕ) * s * ν ^ (20:ℕ) + 2880 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ)
  + 120960 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ) + 1909440 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 14469120 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 56030400 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 113546880 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 122967360 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ) + 67703040 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 14929920 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 1440 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ)
  - 60480 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ) - 954720 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 7234560 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ) - 28015200 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 56773440 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ) - 61483680 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 33851520 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) - 7464960 * e ^ (2:ℕ) * s * ν ^ (22:ℕ)
  + 2880 * e * s ^ (18:ℕ) * ν ^ (6:ℕ) + 120960 * e * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 1909440 * e * s ^ (14:ℕ) * ν ^ (10:ℕ) + 14469120 * e * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 56030400 * e * s ^ (10:ℕ) * ν ^ (14:ℕ) + 113546880 * e * s ^ (8:ℕ) * ν ^ (16:ℕ)
  + 122967360 * e * s ^ (6:ℕ) * ν ^ (18:ℕ) + 67703040 * e * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 14929920 * e * s ^ (2:ℕ) * ν ^ (22:ℕ) - 4320 * s ^ (17:ℕ) * ν ^ (8:ℕ)
  - 181440 * s ^ (15:ℕ) * ν ^ (10:ℕ) - 2864160 * s ^ (13:ℕ) * ν ^ (12:ℕ)
  - 21703680 * s ^ (11:ℕ) * ν ^ (14:ℕ) - 84045600 * s ^ (9:ℕ) * ν ^ (16:ℕ)
  - 170320320 * s ^ (7:ℕ) * ν ^ (18:ℕ) - 184451040 * s ^ (5:ℕ) * ν ^ (20:ℕ)
  - 101554560 * s ^ (3:ℕ) * ν ^ (22:ℕ) - 22394880 * s * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r14 (e s ν : ℝ) : ℝ :=
  -(40608 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)) - 1837728 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 31617216 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 264050496 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 1133681184 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 2484424224 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 2655821952 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 1250007552 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 179159040 * e ^ (6:ℕ) * ν ^ (18:ℕ)
  - 81216 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) - 3739824 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 65562480 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 558271008 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 2439910944 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 5394185712 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 5687785008 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 2529147456 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 292004352 * e ^ (5:ℕ) * s * ν ^ (18:ℕ)
  - 40608 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) - 1887264 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 32568192 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 258599808 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 911530656 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 819927072 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 2256937920 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 4826188224 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 2821153536 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 388177920 * e ^ (4:ℕ) * ν ^ (20:ℕ)
  - 21024 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) - 51264 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 15116832 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 262904832 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 1696838688 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 4634612928 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 5096109024 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 1852101504 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 58475520 * e ^ (3:ℕ) * s * ν ^ (20:ℕ)
  - 35856 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) - 1479744 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 22283280 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 155924928 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 563617584 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 1347400512 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 2545941168 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 2648154816 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 1021082112 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 25632 * e * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 1695600 * e * s ^ (15:ℕ) * ν ^ (8:ℕ) + 34461072 * e * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 305794080 * e * s ^ (11:ℕ) * ν ^ (12:ℕ) + 1306020672 * e * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 2845560240 * e * s ^ (7:ℕ) * ν ^ (16:ℕ) + 3376004112 * e * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 2105542080 * e * s ^ (3:ℕ) * ν ^ (20:ℕ) + 542080512 * e * s * ν ^ (22:ℕ)
  + 1872 * s ^ (18:ℕ) * ν ^ (6:ℕ) + 110592 * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 1886544 * s ^ (14:ℕ) * ν ^ (10:ℕ) + 13728384 * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 33736176 * s ^ (10:ℕ) * ν ^ (14:ℕ) - 111867264 * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 682230672 * s ^ (6:ℕ) * ν ^ (18:ℕ) - 1041576192 * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 582577920 * s ^ (2:ℕ) * ν ^ (22:ℕ) - 89579520 * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r15 (e s ν : ℝ) : ℝ :=
  -(13536 * e ^ (6:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)) - 612576 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 10539072 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 88016832 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 377893728 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 828141408 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 885273984 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 416669184 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 59719680 * e ^ (6:ℕ) * ν ^ (18:ℕ)
  - 27072 * e ^ (5:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) - 1234656 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 21398688 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 179975232 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 778408704 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 1721724768 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 1865953440 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 900457344 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 137604096 * e ^ (5:ℕ) * s * ν ^ (18:ℕ)
  - 13536 * e ^ (4:ℕ) * s ^ (18:ℕ) * ν ^ (2:ℕ) - 581544 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ)
  - 9034920 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ) - 60790608 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 143690544 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 188058168 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 1363457592 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 2080563264 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 1235409408 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 238878720 * e ^ (4:ℕ) * ν ^ (20:ℕ)
  + 41904 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) + 1804464 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 29623968 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 235541088 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 963386352 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 2066299632 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 2333174976 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 1308738816 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 286156800 * e ^ (3:ℕ) * s * ν ^ (20:ℕ)
  + 1368 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) - 70920 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 3596112 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) - 52266960 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 340709832 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 1083715560 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 1740180672 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 1530947520 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 761674752 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) - 179159040 * e ^ (2:ℕ) * ν ^ (22:ℕ)
  - 5760 * e * s ^ (17:ℕ) * ν ^ (6:ℕ) - 97632 * e * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 1440288 * e * s ^ (13:ℕ) * ν ^ (10:ℕ) + 37515456 * e * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 256913856 * e * s ^ (9:ℕ) * ν ^ (14:ℕ) + 705137184 * e * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 759701664 * e * s ^ (5:ℕ) * ν ^ (18:ℕ) + 253348992 * e * s ^ (3:ℕ) * ν ^ (20:ℕ)
  - 22146048 * e * s * ν ^ (22:ℕ) + 2376 * s ^ (18:ℕ) * ν ^ (6:ℕ) + 81072 * s ^ (16:ℕ) * ν ^ (8:ℕ)
  + 1088568 * s ^ (14:ℕ) * ν ^ (10:ℕ) + 6051744 * s ^ (12:ℕ) * ν ^ (12:ℕ)
  + 12600 * s ^ (10:ℕ) * ν ^ (14:ℕ) - 135956304 * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 494830008 * s ^ (6:ℕ) * ν ^ (18:ℕ) - 606016512 * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 242113536 * s ^ (2:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r16 (e s ν : ℝ) : ℝ :=
  -(5760 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)) - 241920 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 3818880 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) - 28938240 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 112060800 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 227093760 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 245934720 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 135406080 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 29859840 * e ^ (4:ℕ) * s * ν ^ (20:ℕ)
  - 5760 * e ^ (3:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) - 241920 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 3818880 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) - 28938240 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 112060800 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 227093760 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 245934720 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 135406080 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ) - 29859840 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ)
  + 7200 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (6:ℕ) + 302400 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 4773600 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ) + 36172800 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  + 140076000 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 283867200 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 307418400 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 169257600 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ) + 37324800 * e ^ (2:ℕ) * s * ν ^ (22:ℕ)
  - 5760 * e * s ^ (18:ℕ) * ν ^ (6:ℕ) - 241920 * e * s ^ (16:ℕ) * ν ^ (8:ℕ)
  - 3818880 * e * s ^ (14:ℕ) * ν ^ (10:ℕ) - 28938240 * e * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 112060800 * e * s ^ (10:ℕ) * ν ^ (14:ℕ) - 227093760 * e * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 245934720 * e * s ^ (6:ℕ) * ν ^ (18:ℕ) - 135406080 * e * s ^ (4:ℕ) * ν ^ (20:ℕ)
  - 29859840 * e * s ^ (2:ℕ) * ν ^ (22:ℕ) + 12960 * s ^ (17:ℕ) * ν ^ (8:ℕ)
  + 544320 * s ^ (15:ℕ) * ν ^ (10:ℕ) + 8592480 * s ^ (13:ℕ) * ν ^ (12:ℕ)
  + 65111040 * s ^ (11:ℕ) * ν ^ (14:ℕ) + 252136800 * s ^ (9:ℕ) * ν ^ (16:ℕ)
  + 510960960 * s ^ (7:ℕ) * ν ^ (18:ℕ) + 553353120 * s ^ (5:ℕ) * ν ^ (20:ℕ)
  + 304663680 * s ^ (3:ℕ) * ν ^ (22:ℕ) + 67184640 * s * ν ^ (24:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r17 (e s ν : ℝ) : ℝ :=
  8640 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) + 362880 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 5728320 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) + 43407360 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 168091200 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 340640640 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 368902080 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 203109120 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 44789760 * e ^ (3:ℕ) * s * ν ^ (20:ℕ)
  + 8640 * e ^ (2:ℕ) * s ^ (18:ℕ) * ν ^ (4:ℕ) + 362880 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ)
  + 5728320 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) + 43407360 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 168091200 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 340640640 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 368902080 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 203109120 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ) + 44789760 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ)
  - 14400 * e * s ^ (17:ℕ) * ν ^ (6:ℕ) - 604800 * e * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 9547200 * e * s ^ (13:ℕ) * ν ^ (10:ℕ) - 72345600 * e * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 280152000 * e * s ^ (9:ℕ) * ν ^ (14:ℕ) - 567734400 * e * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 614836800 * e * s ^ (5:ℕ) * ν ^ (18:ℕ) - 338515200 * e * s ^ (3:ℕ) * ν ^ (20:ℕ)
  - 74649600 * e * s * ν ^ (22:ℕ) + 2880 * s ^ (18:ℕ) * ν ^ (6:ℕ)
  + 120960 * s ^ (16:ℕ) * ν ^ (8:ℕ) + 1909440 * s ^ (14:ℕ) * ν ^ (10:ℕ)
  + 14469120 * s ^ (12:ℕ) * ν ^ (12:ℕ) + 56030400 * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 113546880 * s ^ (8:ℕ) * ν ^ (16:ℕ) + 122967360 * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 67703040 * s ^ (4:ℕ) * ν ^ (20:ℕ) + 14929920 * s ^ (2:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r18 (e s ν : ℝ) : ℝ :=
  5304 * e ^ (8:ℕ) * s ^ (15:ℕ) + 450744 * e ^ (8:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 13217808 * e ^ (8:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 169001328 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 989633112 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 2563153752 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 2670458976 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 940709376 * e ^ (8:ℕ) * s * ν ^ (14:ℕ)
  + 10608 * e ^ (7:ℕ) * s ^ (16:ℕ) + 1068672 * e ^ (7:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 33995184 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 453769152 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 2724665808 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 7181427840 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 7596441360 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 2674057536 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 44789760 * e ^ (7:ℕ) * ν ^ (16:ℕ)
  + 5304 * e ^ (6:ℕ) * s ^ (17:ℕ) + 777874 * e ^ (6:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 28023050 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 389970172 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 2308702540 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 5499632234 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 3854628754 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 1151173080 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 1452152448 * e ^ (6:ℕ) * s * ν ^ (16:ℕ)
  + 168620 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 7961812 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 119658704 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 683975048 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 1222470412 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 733852732 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 2994879816 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 1538504928 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 72161280 * e ^ (5:ℕ) * ν ^ (18:ℕ)
  + 8674 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 963436 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 24487718 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 246155088 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 1054107598 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 1435515836 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 1202776726 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 3121707960 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 1314900864 * e ^ (4:ℕ) * s * ν ^ (18:ℕ)
  + 245872 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) + 9961520 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 126350560 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 502666336 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 491524816 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 5784167312 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 8242079616 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 3285702144 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 49766400 * e ^ (3:ℕ) * ν ^ (20:ℕ)
  + 5684 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) + 321434 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 1548962 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) - 130743012 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 1142887888 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 3205140398 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 2405848994 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 832916376 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 1047634560 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  + 87860 * e * s ^ (16:ℕ) * ν ^ (6:ℕ) + 3068380 * e * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 40687040 * e * s ^ (12:ℕ) * ν ^ (10:ℕ) + 272460440 * e * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 1010670580 * e * s ^ (8:ℕ) * ν ^ (14:ℕ) + 2131113260 * e * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 2349241560 * e * s ^ (4:ℕ) * ν ^ (18:ℕ) + 926860320 * e * s ^ (2:ℕ) * ν ^ (20:ℕ)
  - 67184640 * e * ν ^ (22:ℕ) + 2314 * s ^ (17:ℕ) * ν ^ (6:ℕ) + 130568 * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 1535626 * s ^ (13:ℕ) * ν ^ (10:ℕ) - 145736 * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 57294274 * s ^ (9:ℕ) * ν ^ (14:ℕ) - 130657112 * s ^ (7:ℕ) * ν ^ (16:ℕ)
  + 88402734 * s ^ (5:ℕ) * ν ^ (18:ℕ) + 132992280 * s ^ (3:ℕ) * ν ^ (20:ℕ)
  - 30326400 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r19 (e s ν : ℝ) : ℝ :=
  13536 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 612576 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 10539072 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 88016832 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 377893728 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 828141408 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 885273984 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 416669184 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 59719680 * e ^ (5:ℕ) * ν ^ (18:ℕ)
  + 13536 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 651888 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 11943504 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 106058016 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 481133952 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 1089891504 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 1144898640 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 481574592 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 40186368 * e ^ (4:ℕ) * s * ν ^ (18:ℕ)
  + 23760 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) + 748080 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 7462080 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ) + 19991520 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 78398640 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ) - 465428880 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 723333600 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 424206720 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 74649600 * e ^ (3:ℕ) * ν ^ (20:ℕ)
  + 14544 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) + 646992 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 10778976 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) + 85994784 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 348609168 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 723261456 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 756394560 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 367728768 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 61834752 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  + 10224 * e * s ^ (16:ℕ) * ν ^ (6:ℕ) + 135504 * e * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 3076992 * e * s ^ (12:ℕ) * ν ^ (10:ℕ) - 68025312 * e * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 456292368 * e * s ^ (8:ℕ) * ν ^ (14:ℕ) - 1293570288 * e * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 1608607584 * e * s ^ (4:ℕ) * ν ^ (18:ℕ) - 840875904 * e * s ^ (2:ℕ) * ν ^ (20:ℕ)
  - 134369280 * e * ν ^ (22:ℕ) + 1008 * s ^ (17:ℕ) * ν ^ (6:ℕ) - 4896 * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 1164528 * s ^ (13:ℕ) * ν ^ (10:ℕ) - 20063232 * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 132524784 * s ^ (9:ℕ) * ν ^ (14:ℕ) - 366630048 * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 388504080 * s ^ (5:ℕ) * ν ^ (18:ℕ) - 113845824 * s ^ (3:ℕ) * ν ^ (20:ℕ)
  + 21648384 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r20 (e s ν : ℝ) : ℝ :=
  -(10608 * e ^ (7:ℕ) * s ^ (15:ℕ)) - 901488 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  - 26435616 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 338002656 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 1979266224 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 5126307504 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 5340917952 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 1881418752 * e ^ (7:ℕ) * s * ν ^ (14:ℕ)
  - 21216 * e ^ (6:ℕ) * s ^ (16:ℕ) - 2025888 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 62950656 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 830360640 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 4952398560 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 12992775456 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 13689200448 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 4819689216 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 59719680 * e ^ (6:ℕ) * ν ^ (16:ℕ)
  - 10608 * e ^ (5:ℕ) * s ^ (17:ℕ) - 1345636 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 45968468 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) - 617616760 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 3505430296 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 7583146772 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 3041129572 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 4952814768 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 3343244544 * e ^ (5:ℕ) * s * ν ^ (16:ℕ)
  - 210776 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) - 9287728 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 125217896 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 531800960 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 384731480 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 5981036944 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 9346240872 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 4292499744 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 126904320 * e ^ (4:ℕ) * ν ^ (18:ℕ)
  + 10460 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) - 53052 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 9294864 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 132689048 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 659451012 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 877264908 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 1234215416 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 2622655008 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 1047168000 * e ^ (3:ℕ) * s * ν ^ (18:ℕ)
  - 302552 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) - 12458920 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 167631200 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 832407056 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 874781464 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 2706963832 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 4385938896 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 923742144 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 557383680 * e ^ (2:ℕ) * ν ^ (20:ℕ)
  - 7732 * e * s ^ (17:ℕ) * ν ^ (4:ℕ) - 270632 * e * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 1168628 * e * s ^ (13:ℕ) * ν ^ (8:ℕ) + 87017600 * e * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 687954292 * e * s ^ (9:ℕ) * ν ^ (12:ℕ) + 1478274296 * e * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 377698740 * e * s ^ (5:ℕ) * ν ^ (16:ℕ) - 2599226064 * e * s ^ (3:ℕ) * ν ^ (18:ℕ)
  - 1345621248 * e * s * ν ^ (20:ℕ) - 25584 * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 1007400 * s ^ (14:ℕ) * ν ^ (8:ℕ) - 14325720 * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 93146352 * s ^ (10:ℕ) * ν ^ (12:ℕ) - 300351648 * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 543021576 * s ^ (6:ℕ) * ν ^ (16:ℕ) - 598808088 * s ^ (4:ℕ) * ν ^ (18:ℕ)
  - 283800672 * s ^ (2:ℕ) * ν ^ (20:ℕ) - 7464960 * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r21 (e s ν : ℝ) : ℝ :=
  10152 * e ^ (5:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 459432 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 7904304 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 66012624 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 283420296 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 621106056 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 663955488 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 312501888 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 44789760 * e ^ (5:ℕ) * ν ^ (18:ℕ)
  + 10152 * e ^ (4:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 486216 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 8846928 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 77989392 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 352006344 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 801062568 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 865321920 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 395293824 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 48646656 * e ^ (4:ℕ) * s * ν ^ (18:ℕ)
  + 28800 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) + 986400 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 12016800 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ) + 63817920 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 142211520 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ) + 98278560 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 14243040 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) - 8138880 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 14929920 * e ^ (3:ℕ) * ν ^ (20:ℕ) + 12528 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ)
  + 512064 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) + 7952112 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 60020928 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 235352016 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 491314752 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 553162320 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 317912256 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) + 73281024 * e ^ (2:ℕ) * s * ν ^ (20:ℕ)
  + 18648 * e * s ^ (16:ℕ) * ν ^ (6:ℕ) + 526968 * e * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 4112496 * e * s ^ (12:ℕ) * ν ^ (10:ℕ) - 2194704 * e * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 141208776 * e * s ^ (8:ℕ) * ν ^ (14:ℕ) - 522827496 * e * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 678198528 * e * s ^ (4:ℕ) * ν ^ (18:ℕ) - 320640768 * e * s ^ (2:ℕ) * ν ^ (20:ℕ)
  - 29859840 * e * ν ^ (22:ℕ) + 2376 * s ^ (17:ℕ) * ν ^ (6:ℕ) + 25848 * s ^ (15:ℕ) * ν ^ (8:ℕ)
  - 894816 * s ^ (13:ℕ) * ν ^ (10:ℕ) - 17968464 * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 116654328 * s ^ (9:ℕ) * ν ^ (14:ℕ) - 309747816 * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 312159600 * s ^ (5:ℕ) * ν ^ (18:ℕ) - 77381568 * s ^ (3:ℕ) * ν ^ (20:ℕ)
  + 24634368 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r22 (e s ν : ℝ) : ℝ :=
  -(13536 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)) - 612576 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 10539072 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 88016832 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 377893728 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 828141408 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 885273984 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 416669184 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 59719680 * e ^ (4:ℕ) * ν ^ (18:ℕ)
  - 13536 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) - 642384 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 11622960 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 102116448 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 458512704 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 1024449552 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 1049493168 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 414455616 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 22021632 * e ^ (3:ℕ) * s * ν ^ (18:ℕ)
  - 10368 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) - 239328 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 42336 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ) + 33960384 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 289434816 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 904710816 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 1180316448 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 635776128 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 104509440 * e ^ (2:ℕ) * ν ^ (20:ℕ)
  - 10656 * e * s ^ (17:ℕ) * ν ^ (4:ℕ) - 445104 * e * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 6791760 * e * s ^ (13:ℕ) * ν ^ (8:ℕ) - 48367008 * e * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 171031104 * e * s ^ (9:ℕ) * ν ^ (12:ℕ) - 317989872 * e * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 351803088 * e * s ^ (5:ℕ) * ν ^ (16:ℕ) - 229646016 * e * s ^ (3:ℕ) * ν ^ (18:ℕ)
  - 66811392 * e * s * ν ^ (20:ℕ) + 288 * s ^ (16:ℕ) * ν ^ (6:ℕ) + 76608 * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 2006496 * s ^ (12:ℕ) * ν ^ (10:ℕ) + 22288896 * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 124526304 * s ^ (8:ℕ) * ν ^ (14:ℕ) + 336734784 * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 424261152 * s ^ (4:ℕ) * ν ^ (18:ℕ) + 236483712 * s ^ (2:ℕ) * ν ^ (20:ℕ)
  + 44789760 * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r23 (e s ν : ℝ) : ℝ :=
  5304 * e ^ (6:ℕ) * s ^ (15:ℕ) + 450744 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 13217808 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 169001328 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 989633112 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 2563153752 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 2670458976 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 940709376 * e ^ (6:ℕ) * s * ν ^ (14:ℕ)
  + 10608 * e ^ (5:ℕ) * s ^ (16:ℕ) + 957216 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 28955472 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 376591488 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 2227732752 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 5811347616 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 6092759088 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 2145631680 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 14929920 * e ^ (5:ℕ) * ν ^ (16:ℕ)
  + 5304 * e ^ (4:ℕ) * s ^ (17:ℕ) + 567802 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 18083570 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 231849772 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 1242798364 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 2312807090 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 292411814 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 3316427064 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 1739677824 * e ^ (4:ℕ) * s * ν ^ (16:ℕ)
  + 42236 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 1652188 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 16352936 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 21709000 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 890876660 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 3461937364 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 4511419632 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 2088042624 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 184135680 * e ^ (3:ℕ) * ν ^ (18:ℕ)
  - 19094 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) - 665938 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 6387248 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 315188 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 229862186 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 839016790 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 831809148 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ) + 91838736 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ)
  - 125390592 * e ^ (2:ℕ) * s * ν ^ (18:ℕ) + 101196 * e * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 4341564 * e * s ^ (14:ℕ) * ν ^ (6:ℕ) + 61685208 * e * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 343984824 * e * s ^ (10:ℕ) * ν ^ (10:ℕ) + 650361276 * e * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 74001420 * e * s ^ (6:ℕ) * ν ^ (14:ℕ) - 73216800 * e * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 704313792 * e * s ^ (2:ℕ) * ν ^ (18:ℕ) + 487710720 * e * ν ^ (20:ℕ)
  - 9762 * s ^ (17:ℕ) * ν ^ (4:ℕ) - 356808 * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 5288226 * s ^ (13:ℕ) * ν ^ (8:ℕ) - 41101368 * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 159668742 * s ^ (9:ℕ) * ν ^ (12:ℕ) - 207816360 * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 212137290 * s ^ (5:ℕ) * ν ^ (16:ℕ) + 535479336 * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 239034240 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r24 (e s ν : ℝ) : ℝ :=
  1440 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (4:ℕ) + 60480 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 954720 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) + 7234560 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 28015200 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ) + 56773440 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 61483680 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ) + 33851520 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 7464960 * e ^ (2:ℕ) * s * ν ^ (20:ℕ) + 1440 * s ^ (17:ℕ) * ν ^ (6:ℕ)
  + 60480 * s ^ (15:ℕ) * ν ^ (8:ℕ) + 954720 * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 7234560 * s ^ (11:ℕ) * ν ^ (12:ℕ) + 28015200 * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 56773440 * s ^ (7:ℕ) * ν ^ (16:ℕ) + 61483680 * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 33851520 * s ^ (3:ℕ) * ν ^ (20:ℕ) + 7464960 * s * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r25 (e s ν : ℝ) : ℝ :=
  -(20304 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)) - 918864 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 15808608 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 132025248 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 566840592 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 1242212112 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 1327910976 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 625003776 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 89579520 * e ^ (4:ℕ) * ν ^ (18:ℕ)
  - 20304 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) - 958176 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 17213040 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 150066432 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 670080816 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 1503962208 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 1587535632 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 689909184 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 70046208 * e ^ (3:ℕ) * s * ν ^ (18:ℕ)
  - 38592 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) - 1228032 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 12763584 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ) - 41163264 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 78289344 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ) + 604065024 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 865328832 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 369142272 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) - 11664 * e * s ^ (17:ℕ) * ν ^ (4:ℕ)
  - 408096 * e * s ^ (15:ℕ) * ν ^ (6:ℕ) - 4984560 * e * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 23674752 * e * s ^ (11:ℕ) * ν ^ (10:ℕ) - 24779376 * e * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 47421792 * e * s ^ (7:ℕ) * ν ^ (14:ℕ) - 45168912 * e * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 240490944 * e * s ^ (3:ℕ) * ν ^ (18:ℕ) - 142207488 * e * s * ν ^ (20:ℕ)
  + 4752 * s ^ (16:ℕ) * ν ^ (6:ℕ) + 238032 * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 4813344 * s ^ (12:ℕ) * ν ^ (10:ℕ) + 43779744 * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 182175696 * s ^ (8:ℕ) * ν ^ (14:ℕ) + 358371216 * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 352522368 * s ^ (4:ℕ) * ν ^ (18:ℕ) + 166987008 * s ^ (2:ℕ) * ν ^ (20:ℕ)
  + 29859840 * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r26 (e s ν : ℝ) : ℝ :=
  -(13536 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)) - 612576 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 10539072 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 88016832 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 377893728 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 828141408 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 885273984 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 416669184 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 59719680 * e ^ (4:ℕ) * ν ^ (18:ℕ)
  - 13536 * e ^ (3:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) - 626832 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 11019888 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) - 93929184 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 411825600 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 926304336 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 1028382192 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 517347648 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 86966784 * e ^ (3:ℕ) * s * ν ^ (18:ℕ)
  + 12960 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (4:ℕ) + 666720 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 12504960 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ)
  + 108930240 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 468704160 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 1020468960 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 1131370560 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 601966080 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ) + 119439360 * e ^ (2:ℕ) * ν ^ (20:ℕ)
  + 2880 * e * s ^ (17:ℕ) * ν ^ (4:ℕ) + 70416 * e * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 286416 * e * s ^ (13:ℕ) * ν ^ (8:ℕ) - 4752288 * e * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 46817568 * e * s ^ (9:ℕ) * ν ^ (12:ℕ) - 130516272 * e * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 94709232 * e * s ^ (5:ℕ) * ν ^ (16:ℕ) + 39870144 * e * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 45909504 * e * s * ν ^ (20:ℕ) - 8928 * s ^ (16:ℕ) * ν ^ (6:ℕ)
  - 294048 * s ^ (14:ℕ) * ν ^ (8:ℕ) - 2808576 * s ^ (12:ℕ) * ν ^ (10:ℕ)
  - 3537216 * s ^ (10:ℕ) * ν ^ (12:ℕ) + 68917536 * s ^ (8:ℕ) * ν ^ (14:ℕ)
  + 303646176 * s ^ (6:ℕ) * ν ^ (16:ℕ) + 398731968 * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 165017088 * s ^ (2:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r27 (e s ν : ℝ) : ℝ :=
  -(1440 * e * s ^ (17:ℕ) * ν ^ (4:ℕ)) - 60480 * e * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 954720 * e * s ^ (13:ℕ) * ν ^ (8:ℕ) - 7234560 * e * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 28015200 * e * s ^ (9:ℕ) * ν ^ (12:ℕ) - 56773440 * e * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 61483680 * e * s ^ (5:ℕ) * ν ^ (16:ℕ) - 33851520 * e * s ^ (3:ℕ) * ν ^ (18:ℕ)
  - 7464960 * e * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r28 (e s ν : ℝ) : ℝ :=
  10152 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 459432 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 7904304 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 66012624 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 283420296 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 621106056 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 663955488 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 312501888 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 44789760 * e ^ (3:ℕ) * ν ^ (18:ℕ)
  + 10152 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 471960 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 8366112 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 72077040 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 318074472 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 702899640 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 722213712 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 294615360 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 21399552 * e ^ (2:ℕ) * s * ν ^ (18:ℕ)
  + 8280 * e * s ^ (16:ℕ) * ν ^ (4:ℕ) + 209880 * e * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 812880 * e * s ^ (12:ℕ) * ν ^ (8:ℕ) - 16255440 * e * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 163798920 * e * s ^ (8:ℕ) * ν ^ (12:ℕ) - 519761160 * e * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 630940320 * e * s ^ (4:ℕ) * ν ^ (16:ℕ) - 273041280 * e * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 14929920 * e * ν ^ (20:ℕ) - 2376 * s ^ (17:ℕ) * ν ^ (4:ℕ) - 113688 * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 2119104 * s ^ (13:ℕ) * ν ^ (8:ℕ) - 19940976 * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 96595272 * s ^ (9:ℕ) * ν ^ (12:ℕ) - 208918584 * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 134184240 * s ^ (5:ℕ) * ν ^ (16:ℕ) + 59773248 * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 63700992 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r29 (e s ν : ℝ) : ℝ :=
  13536 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 612576 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 10539072 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 88016832 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 377893728 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 828141408 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 885273984 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 416669184 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 59719680 * e ^ (3:ℕ) * ν ^ (18:ℕ)
  + 13536 * e ^ (2:ℕ) * s ^ (17:ℕ) * ν ^ (2:ℕ) + 617328 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 10699344 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 89987616 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 389204352 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 860862384 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 932976720 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 450228672 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 68802048 * e ^ (2:ℕ) * s * ν ^ (18:ℕ)
  - 18576 * e * s ^ (16:ℕ) * ν ^ (4:ℕ) - 848016 * e * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 14699232 * e * s ^ (12:ℕ) * ν ^ (8:ℕ) - 123139872 * e * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 528594768 * e * s ^ (8:ℕ) * ν ^ (12:ℕ) - 1167401808 * e * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 1292480064 * e * s ^ (4:ℕ) * ν ^ (16:ℕ) - 663842304 * e * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 119439360 * e * ν ^ (20:ℕ) + 1008 * s ^ (17:ℕ) * ν ^ (4:ℕ) + 80064 * s ^ (15:ℕ) * ν ^ (6:ℕ)
  + 1852272 * s ^ (13:ℕ) * ν ^ (8:ℕ) + 18664128 * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 90338256 * s ^ (9:ℕ) * ν ^ (12:ℕ) + 208181952 * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 209849040 * s ^ (5:ℕ) * ν ^ (16:ℕ) + 73745856 * s ^ (3:ℕ) * ν ^ (18:ℕ)
  - 1368576 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r31 (_e s ν : ℝ) : ℝ :=
  -(1440 * s ^ (17:ℕ) * ν ^ (4:ℕ)) - 60480 * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 954720 * s ^ (13:ℕ) * ν ^ (8:ℕ) - 7234560 * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 28015200 * s ^ (9:ℕ) * ν ^ (12:ℕ) - 56773440 * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 61483680 * s ^ (5:ℕ) * ν ^ (16:ℕ) - 33851520 * s ^ (3:ℕ) * ν ^ (18:ℕ)
  - 7464960 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r32 (e s ν : ℝ) : ℝ :=
  1768 * e ^ (6:ℕ) * s ^ (15:ℕ) + 150248 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 4405936 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 56333776 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 329877704 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 854384584 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 890152992 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 313569792 * e ^ (6:ℕ) * s * ν ^ (14:ℕ)
  + 1768 * e ^ (5:ℕ) * s ^ (16:ℕ) + 215264 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 7345768 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 101354080 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 619755320 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 1653598048 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 1767300984 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 621818208 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 17418240 * e ^ (5:ℕ) * ν ^ (16:ℕ)
  + 63308 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ) + 2996812 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 46919144 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) + 302649752 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 813274588 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 804394460 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 145917360 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 103866624 * e ^ (4:ℕ) * s * ν ^ (16:ℕ)
  + 944 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 245200 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 6827840 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 71546912 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 343233328 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 752129936 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 671671008 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 207764352 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 9953280 * e ^ (3:ℕ) * ν ^ (18:ℕ)
  + 73360 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) + 3077456 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 42944032 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ) + 234015904 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 404509136 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 206368496 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 820614528 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 403812864 * e ^ (2:ℕ) * s * ν ^ (18:ℕ)
  - 824 * e * s ^ (16:ℕ) * ν ^ (4:ℕ) + 29936 * e * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 517928 * e * s ^ (12:ℕ) * ν ^ (8:ℕ) - 29807168 * e * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 276521992 * e * s ^ (8:ℕ) * ν ^ (12:ℕ) - 901468112 * e * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 1095629976 * e * s ^ (4:ℕ) * ν ^ (16:ℕ) - 414053856 * e * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 27371520 * e * ν ^ (20:ℕ) + 11820 * s ^ (15:ℕ) * ν ^ (6:ℕ) + 230892 * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 430824 * s ^ (11:ℕ) * ν ^ (10:ℕ) - 12300072 * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 78887748 * s ^ (7:ℕ) * ν ^ (14:ℕ) - 156378372 * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 76378896 * s ^ (3:ℕ) * ν ^ (18:ℕ) + 13623552 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r33 (e s ν : ℝ) : ℝ :=
  3384 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 153144 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 2634768 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 22004208 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 94473432 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) + 207035352 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 221318496 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 104167296 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 14929920 * e ^ (3:ℕ) * ν ^ (18:ℕ)
  + 11016 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) + 391176 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 5002992 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ) + 28637712 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 73617768 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ) + 76831848 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 24616224 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 2612736 * e ^ (2:ℕ) * s * ν ^ (18:ℕ)
  + 3384 * e * s ^ (16:ℕ) * ν ^ (4:ℕ) + 153144 * e * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 2634768 * e * s ^ (12:ℕ) * ν ^ (8:ℕ) + 22004208 * e * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 94473432 * e * s ^ (8:ℕ) * ν ^ (12:ℕ) + 207035352 * e * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 221318496 * e * s ^ (4:ℕ) * ν ^ (16:ℕ) + 104167296 * e * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 14929920 * e * ν ^ (20:ℕ) + 11016 * s ^ (15:ℕ) * ν ^ (6:ℕ) + 391176 * s ^ (13:ℕ) * ν ^ (8:ℕ)
  + 5002992 * s ^ (11:ℕ) * ν ^ (10:ℕ) + 28637712 * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 73617768 * s ^ (7:ℕ) * ν ^ (14:ℕ) + 76831848 * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 24616224 * s ^ (3:ℕ) * ν ^ (18:ℕ) - 2612736 * s * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r34 (e s ν : ℝ) : ℝ :=
  -(5304 * e ^ (5:ℕ) * s ^ (15:ℕ)) - 450744 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  - 13217808 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 169001328 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 989633112 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 2563153752 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 2670458976 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 940709376 * e ^ (5:ℕ) * s * ν ^ (14:ℕ)
  - 5304 * e ^ (4:ℕ) * s ^ (16:ℕ) - 590064 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 19517448 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 265473408 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 1610799432 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 4275754032 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 4550061816 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 1601241696 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 37324800 * e ^ (4:ℕ) * ν ^ (16:ℕ)
  - 137336 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ) - 6263800 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 93871760 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) - 560849648 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 1241855512 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 464520344 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 952687008 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 648456192 * e ^ (3:ℕ) * s * ν ^ (16:ℕ)
  + 4180 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) - 53692 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 3508664 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 37264568 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 145892572 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 181099148 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ) + 84617856 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 178521408 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 24883200 * e ^ (2:ℕ) * ν ^ (18:ℕ)
  - 83360 * e * s ^ (15:ℕ) * ν ^ (4:ℕ) - 3319840 * e * s ^ (13:ℕ) * ν ^ (6:ℕ)
  - 43664960 * e * s ^ (11:ℕ) * ν ^ (8:ℕ) - 213481280 * e * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 212580640 * e * s ^ (7:ℕ) * ν ^ (12:ℕ) + 771699040 * e * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 1393493760 * e * s ^ (3:ℕ) * ν ^ (16:ℕ) + 582266880 * e * s * ν ^ (18:ℕ)
  - 1892 * s ^ (16:ℕ) * ν ^ (4:ℕ) - 56476 * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 217168 * s ^ (12:ℕ) * ν ^ (8:ℕ) + 17535400 * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 156543740 * s ^ (8:ℕ) * ν ^ (12:ℕ) + 500523028 * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 604292184 * s ^ (4:ℕ) * ν ^ (16:ℕ) + 230607648 * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 12441600 * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r35 (e s ν : ℝ) : ℝ :=
  -(6768 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)) - 306288 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 5269536 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 44008416 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 188946864 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 414070704 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 442636992 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 208334592 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 29859840 * e ^ (2:ℕ) * ν ^ (18:ℕ)
  - 17280 * e * s ^ (15:ℕ) * ν ^ (4:ℕ) - 622080 * e * s ^ (13:ℕ) * ν ^ (6:ℕ)
  - 8035200 * e * s ^ (11:ℕ) * ν ^ (8:ℕ) - 45964800 * e * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 114514560 * e * s ^ (7:ℕ) * ν ^ (12:ℕ) - 105960960 * e * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 15672960 * e * s ^ (3:ℕ) * ν ^ (16:ℕ) + 14307840 * e * s * ν ^ (18:ℕ)
  - 3888 * s ^ (16:ℕ) * ν ^ (4:ℕ) - 163728 * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 2612736 * s ^ (12:ℕ) * ν ^ (8:ℕ) - 19871136 * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 75572784 * s ^ (8:ℕ) * ν ^ (12:ℕ) - 146174544 * s ^ (6:ℕ) * ν ^ (14:ℕ)
  - 147936672 * s ^ (4:ℕ) * ν ^ (16:ℕ) - 74846592 * s ^ (2:ℕ) * ν ^ (18:ℕ) - 14929920 * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r36 (e s ν : ℝ) : ℝ :=
  5304 * e ^ (4:ℕ) * s ^ (15:ℕ) + 450744 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 13217808 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 169001328 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 989633112 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 2563153752 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 2670458976 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 940709376 * e ^ (4:ℕ) * s * ν ^ (14:ℕ)
  + 5304 * e ^ (3:ℕ) * s ^ (16:ℕ) + 534336 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 16997592 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 226884576 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 1362332904 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 3590713920 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 3798220680 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 1337028768 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 22394880 * e ^ (3:ℕ) * ν ^ (16:ℕ)
  + 84788 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ) + 3675316 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 51189272 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) + 259820648 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 273179812 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 963055324 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 1857911472 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 833898240 * e ^ (2:ℕ) * s * ν ^ (16:ℕ)
  - 11152 * e * s ^ (16:ℕ) * ν ^ (2:ℕ) - 409352 * e * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 5549464 * e * s ^ (12:ℕ) * ν ^ (6:ℕ) - 36290224 * e * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 131285696 * e * s ^ (8:ℕ) * ν ^ (10:ℕ) - 316527976 * e * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 512436888 * e * s ^ (4:ℕ) * ν ^ (14:ℕ) - 383146848 * e * s ^ (2:ℕ) * ν ^ (16:ℕ)
  - 87091200 * e * ν ^ (18:ℕ) + 27372 * s ^ (15:ℕ) * ν ^ (4:ℕ) + 1142124 * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 15717288 * s ^ (11:ℕ) * ν ^ (8:ℕ) + 82097112 * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 107944188 * s ^ (7:ℕ) * ν ^ (12:ℕ) - 213514116 * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 444631248 * s ^ (3:ℕ) * ν ^ (16:ℕ) - 190667520 * s * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r37 (e s ν : ℝ) : ℝ :=
  -(3384 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)) - 153144 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 2634768 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 22004208 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 94473432 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) - 207035352 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 221318496 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 104167296 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 14929920 * e ^ (2:ℕ) * ν ^ (18:ℕ)
  - 4752 * e * s ^ (15:ℕ) * ν ^ (4:ℕ) - 160272 * e * s ^ (13:ℕ) * ν ^ (6:ℕ)
  - 1970784 * e * s ^ (11:ℕ) * ν ^ (8:ℕ) - 11310624 * e * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 32720976 * e * s ^ (7:ℕ) * ν ^ (12:ℕ) - 47702736 * e * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 33559488 * e * s ^ (3:ℕ) * ν ^ (16:ℕ) - 9082368 * e * s * ν ^ (18:ℕ)
  + 504 * s ^ (16:ℕ) * ν ^ (4:ℕ) + 10584 * s ^ (14:ℕ) * ν ^ (6:ℕ) - 22032 * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 2133072 * s ^ (10:ℕ) * ν ^ (10:ℕ) - 18900648 * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 60860808 * s ^ (6:ℕ) * ν ^ (14:ℕ) - 73381824 * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 29320704 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r38 (e s ν : ℝ) : ℝ :=
  3384 * e * s ^ (16:ℕ) * ν ^ (2:ℕ) + 153144 * e * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 2634768 * e * s ^ (12:ℕ) * ν ^ (6:ℕ) + 22004208 * e * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 94473432 * e * s ^ (8:ℕ) * ν ^ (10:ℕ) + 207035352 * e * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 221318496 * e * s ^ (4:ℕ) * ν ^ (14:ℕ) + 104167296 * e * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 14929920 * e * ν ^ (18:ℕ) + 6264 * s ^ (15:ℕ) * ν ^ (4:ℕ) + 230904 * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 3032208 * s ^ (11:ℕ) * ν ^ (8:ℕ) + 17327088 * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 40896792 * s ^ (7:ℕ) * ν ^ (12:ℕ) + 29129112 * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 8943264 * s ^ (3:ℕ) * ν ^ (16:ℕ) - 11695104 * s * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r39 (e s ν : ℝ) : ℝ :=
  -(1768 * e ^ (3:ℕ) * s ^ (15:ℕ)) - 150248 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  - 4405936 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 56333776 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 329877704 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) - 854384584 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 890152992 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 313569792 * e ^ (3:ℕ) * s * ν ^ (14:ℕ)
  - 1768 * e ^ (2:ℕ) * s ^ (16:ℕ) - 159536 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 4825912 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 62765248 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 371288792 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) - 968557936 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 1015459848 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 357605280 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 2488320 * e ^ (2:ℕ) * ν ^ (16:ℕ)
  - 10760 * e * s ^ (15:ℕ) * ν ^ (2:ℕ) - 408328 * e * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 4236656 * e * s ^ (11:ℕ) * ν ^ (6:ℕ) - 1620752 * e * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 155401112 * e * s ^ (7:ℕ) * ν ^ (10:ℕ) + 623181208 * e * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 759307104 * e * s ^ (3:ℕ) * ν ^ (14:ℕ) + 289308672 * e * s * ν ^ (16:ℕ)
  + 6028 * s ^ (16:ℕ) * ν ^ (2:ℕ) + 236420 * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 3070240 * s ^ (12:ℕ) * ν ^ (6:ℕ) + 14870824 * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 16767116 * s ^ (8:ℕ) * ν ^ (10:ℕ) - 26156108 * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 6761736 * s ^ (4:ℕ) * ν ^ (14:ℕ) + 84932064 * s ^ (2:ℕ) * ν ^ (16:ℕ) + 47278080 * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r40 (e s ν : ℝ) : ℝ :=
  6768 * e * s ^ (16:ℕ) * ν ^ (2:ℕ) + 306288 * e * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 5269536 * e * s ^ (12:ℕ) * ν ^ (6:ℕ) + 44008416 * e * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 188946864 * e * s ^ (8:ℕ) * ν ^ (10:ℕ) + 414070704 * e * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 442636992 * e * s ^ (4:ℕ) * ν ^ (14:ℕ) + 208334592 * e * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 29859840 * e * ν ^ (18:ℕ) + 4752 * s ^ (15:ℕ) * ν ^ (4:ℕ) + 160272 * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 1970784 * s ^ (11:ℕ) * ν ^ (8:ℕ) + 11310624 * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 32720976 * s ^ (7:ℕ) * ν ^ (12:ℕ) + 47702736 * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 33559488 * s ^ (3:ℕ) * ν ^ (16:ℕ) + 9082368 * s * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r41 (_e s ν : ℝ) : ℝ :=
  -(3384 * s ^ (16:ℕ) * ν ^ (2:ℕ)) - 153144 * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 2634768 * s ^ (12:ℕ) * ν ^ (6:ℕ) - 22004208 * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 94473432 * s ^ (8:ℕ) * ν ^ (10:ℕ) - 207035352 * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 221318496 * s ^ (4:ℕ) * ν ^ (14:ℕ) - 104167296 * s ^ (2:ℕ) * ν ^ (16:ℕ)
  - 14929920 * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r42 (e s ν : ℝ) : ℝ :=
  221 * e ^ (4:ℕ) * s ^ (15:ℕ) + 18781 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 550742 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 7041722 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 41234713 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 106798073 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 111269124 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 39196224 * e ^ (4:ℕ) * s * ν ^ (14:ℕ)
  + 9288 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ) + 419976 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 6431472 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) + 41411088 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 114173352 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 125306856 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 44035488 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  - 2488320 * e ^ (3:ℕ) * ν ^ (16:ℕ) + 10 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 34538 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 1050796 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 11517652 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) + 57323138 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 130271842 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 121303656 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 37853568 * e ^ (2:ℕ) * s * ν ^ (16:ℕ)
  + 9288 * e * s ^ (14:ℕ) * ν ^ (4:ℕ) + 419976 * e * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 6431472 * e * s ^ (10:ℕ) * ν ^ (8:ℕ) + 41411088 * e * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 114173352 * e * s ^ (6:ℕ) * ν ^ (12:ℕ) + 125306856 * e * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 44035488 * e * s ^ (2:ℕ) * ν ^ (16:ℕ) - 2488320 * e * ν ^ (18:ℕ)
  - 211 * s ^ (15:ℕ) * ν ^ (4:ℕ) + 15757 * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 500054 * s ^ (11:ℕ) * ν ^ (8:ℕ) + 4475930 * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 16088425 * s ^ (7:ℕ) * ν ^ (12:ℕ) + 23473769 * s ^ (5:ℕ) * ν ^ (14:ℕ)
  + 10034532 * s ^ (3:ℕ) * ν ^ (16:ℕ) - 1342656 * s * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r43 (e s ν : ℝ) : ℝ :=
  -(884 * e ^ (3:ℕ) * s ^ (15:ℕ)) - 75124 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  - 2202968 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 28166888 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 164938852 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) - 427192292 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 445076496 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 156784896 * e ^ (3:ℕ) * s * ν ^ (14:ℕ)
  - 27864 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ) - 1259928 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  - 19294416 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) - 124233264 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 342520056 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 375920568 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 132106464 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 7464960 * e ^ (2:ℕ) * ν ^ (16:ℕ)
  - 20 * e * s ^ (15:ℕ) * ν ^ (2:ℕ) - 69076 * e * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 2101592 * e * s ^ (11:ℕ) * ν ^ (6:ℕ) - 23035304 * e * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 114646276 * e * s ^ (7:ℕ) * ν ^ (10:ℕ) - 260543684 * e * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 242607312 * e * s ^ (3:ℕ) * ν ^ (14:ℕ) - 75707136 * e * s * ν ^ (16:ℕ)
  - 9288 * s ^ (14:ℕ) * ν ^ (4:ℕ) - 419976 * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 6431472 * s ^ (10:ℕ) * ν ^ (8:ℕ) - 41411088 * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 114173352 * s ^ (6:ℕ) * ν ^ (12:ℕ) - 125306856 * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 44035488 * s ^ (2:ℕ) * ν ^ (16:ℕ) + 2488320 * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r44 (e s ν : ℝ) : ℝ :=
  1326 * e ^ (2:ℕ) * s ^ (15:ℕ) + 112686 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 3304452 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 42250332 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 247408278 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 640788438 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 667614744 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 235177344 * e ^ (2:ℕ) * s * ν ^ (14:ℕ)
  + 27864 * e * s ^ (14:ℕ) * ν ^ (2:ℕ) + 1259928 * e * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 19294416 * e * s ^ (10:ℕ) * ν ^ (6:ℕ) + 124233264 * e * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 342520056 * e * s ^ (6:ℕ) * ν ^ (10:ℕ) + 375920568 * e * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 132106464 * e * s ^ (2:ℕ) * ν ^ (14:ℕ) - 7464960 * e * ν ^ (16:ℕ)
  + 10 * s ^ (15:ℕ) * ν ^ (2:ℕ) + 34538 * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 1050796 * s ^ (11:ℕ) * ν ^ (6:ℕ) + 11517652 * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 57323138 * s ^ (7:ℕ) * ν ^ (10:ℕ) + 130271842 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 121303656 * s ^ (3:ℕ) * ν ^ (14:ℕ) + 37853568 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r45 (e s ν : ℝ) : ℝ :=
  -(884 * e * s ^ (15:ℕ)) - 75124 * e * s ^ (13:ℕ) * ν ^ (2:ℕ)
  - 2202968 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) - 28166888 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 164938852 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) - 427192292 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 445076496 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) - 156784896 * e * s * ν ^ (14:ℕ)
  - 9288 * s ^ (14:ℕ) * ν ^ (2:ℕ) - 419976 * s ^ (12:ℕ) * ν ^ (4:ℕ)
  - 6431472 * s ^ (10:ℕ) * ν ^ (6:ℕ) - 41411088 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 114173352 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 125306856 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 44035488 * s ^ (2:ℕ) * ν ^ (14:ℕ) + 2488320 * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pT4r46 (_e s ν : ℝ) : ℝ :=
  221 * s ^ (15:ℕ) + 18781 * s ^ (13:ℕ) * ν ^ (2:ℕ) + 550742 * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 7041722 * s ^ (9:ℕ) * ν ^ (6:ℕ) + 41234713 * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 106798073 * s ^ (5:ℕ) * ν ^ (10:ℕ) + 111269124 * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 39196224 * s * ν ^ (14:ℕ)
/-- Real part of the numerator of `T4`. -/
def qT4R (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℝ :=
  pT4r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT4r1 e s ν * w ^ (3:ℕ) * c * α * β * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT4r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT4r3 e s ν * w ^ (4:ℕ) * β ^ (4:ℕ) * V ^ (4:ℕ)
  + pT4r4 e s ν * w ^ (4:ℕ) * c * β ^ (2:ℕ) * β₂ * V ^ (4:ℕ)
  + pT4r5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (4:ℕ)
  + pT4r6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT4r7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT4r8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k ^ (2:ℕ) * V ^ (2:ℕ)
  + pT4r9 e s ν * w ^ (5:ℕ) * c * α * β ^ (3:ℕ) * V ^ (4:ℕ)
  + pT4r10 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * α₂ * V ^ (4:ℕ)
  + pT4r11 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * β ^ (3:ℕ) * γ * V ^ (4:ℕ)
  + pT4r12 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α * β * β₂ * V ^ (4:ℕ)
  + pT4r13 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * α₃ * V ^ (4:ℕ)
  + pT4r14 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β * γ * β₂ * V ^ (4:ℕ)
  + pT4r15 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * β ^ (2:ℕ) * γ₂ * V ^ (4:ℕ)
  + pT4r16 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * V ^ (4:ℕ)
  + pT4r17 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ * V ^ (4:ℕ)
  + pT4r18 e s ν * w ^ (6:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (4:ℕ)
  + pT4r19 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α * β * α₂ * V ^ (4:ℕ)
  + pT4r20 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α * β ^ (2:ℕ) * γ * V ^ (4:ℕ)
  + pT4r21 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (2:ℕ) * β₂ * V ^ (4:ℕ)
  + pT4r22 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * β * γ * α₂ * V ^ (4:ℕ)
  + pT4r23 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * β ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ)
  + pT4r24 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * α₃ * V ^ (4:ℕ)
  + pT4r25 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * γ * β₂ * V ^ (4:ℕ)
  + pT4r26 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α * β * γ₂ * V ^ (4:ℕ)
  + pT4r27 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ * α₃ * V ^ (4:ℕ)
  + pT4r28 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * γ ^ (2:ℕ) * β₂ * V ^ (4:ℕ)
  + pT4r29 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * β * γ * γ₂ * V ^ (4:ℕ)
  - pT4r27 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ * V ^ (4:ℕ)
  + pT4r31 e s ν * w ^ (6:ℕ) * c ^ (6:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ)
  + pT4r32 e s ν * w ^ (7:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * β * V ^ (4:ℕ)
  + pT4r33 e s ν * w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * α₂ * V ^ (4:ℕ)
  + pT4r34 e s ν * w ^ (7:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * β * γ * V ^ (4:ℕ)
  + pT4r35 e s ν * w ^ (7:ℕ) * c ^ (5:ℕ) * α * γ * α₂ * V ^ (4:ℕ)
  + pT4r36 e s ν * w ^ (7:ℕ) * c ^ (5:ℕ) * α * β * γ ^ (2:ℕ) * V ^ (4:ℕ)
  + pT4r37 e s ν * w ^ (7:ℕ) * c ^ (5:ℕ) * α ^ (2:ℕ) * γ₂ * V ^ (4:ℕ)
  + pT4r38 e s ν * w ^ (7:ℕ) * c ^ (6:ℕ) * γ ^ (2:ℕ) * α₂ * V ^ (4:ℕ)
  + pT4r39 e s ν * w ^ (7:ℕ) * c ^ (6:ℕ) * β * γ ^ (3:ℕ) * V ^ (4:ℕ)
  + pT4r40 e s ν * w ^ (7:ℕ) * c ^ (6:ℕ) * α * γ * γ₂ * V ^ (4:ℕ)
  + pT4r41 e s ν * w ^ (7:ℕ) * c ^ (7:ℕ) * γ ^ (2:ℕ) * γ₂ * V ^ (4:ℕ)
  + pT4r42 e s ν * w ^ (8:ℕ) * c ^ (4:ℕ) * α ^ (4:ℕ) * V ^ (4:ℕ)
  + pT4r43 e s ν * w ^ (8:ℕ) * c ^ (5:ℕ) * α ^ (3:ℕ) * γ * V ^ (4:ℕ)
  + pT4r44 e s ν * w ^ (8:ℕ) * c ^ (6:ℕ) * α ^ (2:ℕ) * γ ^ (2:ℕ) * V ^ (4:ℕ)
  + pT4r45 e s ν * w ^ (8:ℕ) * c ^ (7:ℕ) * α * γ ^ (3:ℕ) * V ^ (4:ℕ)
  + pT4r46 e s ν * w ^ (8:ℕ) * c ^ (8:ℕ) * γ ^ (4:ℕ) * V ^ (4:ℕ)
/-- Imaginary part of the numerator of `T4`. -/
def qT4I (_w _c _e _s _ν _α _β _γ _α₂ _β₂ _γ₂ _α₃ _k _V : ℝ) : ℝ :=
  0
/-- Denominator of `T4`. -/
def qT4D (_w _c _e s ν : ℝ) : ℝ := 7464960 * ν ^ (14:ℕ) * s * (fS1 s ν) ^ (5:ℕ) * (fS4 s ν) ^ (3:ℕ)
    * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c0 (e s ν : ℝ) :
    (0 =
      -(pb1r0 e s ν * pb3i0 e s ν) + pb1i0 e s ν * pb3r0 e s ν + pb1r0 e s ν * pb3i0 e s ν
      - pb1i0 e s ν * pb3r0 e s ν) := by
  simp only [pb1i0, pb1r0, pb3i0, pb3r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c1 (e s ν : ℝ) :
    (0 =
      -(pb1r0 e s ν * pb3i1 e s ν) - pb1r1 e s ν * pb3i0 e s ν + pb1i0 e s ν * pb3r1 e s ν
      + pb1i1 e s ν * pb3r0 e s ν + pb1r0 e s ν * pb3i1 e s ν + pb1r1 e s ν * pb3i0 e s ν
      - pb1i0 e s ν * pb3r1 e s ν - pb1i1 e s ν * pb3r0 e s ν) := by
  simp only [pb1i0, pb1i1, pb1r0, pb1r1, pb3i0, pb3i1, pb3r0, pb3r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c2 (e s ν : ℝ) :
    (0 =
      -(pb1r0 e s ν * pb3i2 e s ν) - pb1u1r0 e s ν * pb3i0 e s ν + pb1i0 e s ν * pb3r2 e s ν
      + pb1u1i0 e s ν * pb3r0 e s ν + pb1r0 e s ν * pb3i2 e s ν + pb1u1r0 e s ν * pb3i0 e s ν
      - pb1i0 e s ν * pb3r2 e s ν - pb1u1i0 e s ν * pb3r0 e s ν) := by
  simp only [pb1i0, pb1r0, pb1u1i0, pb1u1r0, pb3i0, pb3i2, pb3r0, pb3r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c3 (e s ν : ℝ) :
    (0 =
      -(pb1r0 e s ν * pb3i3 e s ν) + pb1i0 e s ν * pb3r3 e s ν + pb1r0 e s ν * pb3i3 e s ν
      - pb1i0 e s ν * pb3r3 e s ν) := by
  simp only [pb1i0, pb1r0, pb3i3, pb3r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `T4`. -/
@[tmio M, powerlib_domain] theorem iT4c4 (e s ν : ℝ) :
    (0 =
      -(pb1r0 e s ν * pb3i4 e s ν) + pb1i0 e s ν * pb3r4 e s ν + pb1r0 e s ν * pb3i4 e s ν
      - pb1i0 e s ν * pb3r4 e s ν) := by
  simp only [pb1i0, pb1r0, pb3i4, pb3r4]; ring

end powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

end
