import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoChain03

/-! # The loaded one-axis machine: the chain of `harmG G 2` (4)

Continuation of `OneAxisFieldLoadedHarmonicTwoChain03` (the closed-form chain of
`harmG_two_loaded`, files `…Chain01` to `…Chain18`, in order): the steps from `ma31_0` on.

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
* `HarmTwoChain.gma31`, `HarmTwoChain.gma32`, `HarmTwoChain.ga3` — the closed forms of these steps
  of the composition (one theorem `g…` per step, 24 steps in this file, from `ma31_0` to `a3`).

Corrections.
None: an extension (closed forms of the steps of `harmG_two_loaded`).

Family and connection conclusions.
None: algebra of the response amplitudes of the machine; no family membership is stated.
-/

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

open Complex

set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_0`. -/
@[tmio M, powerlib_domain] private theorem ima31u0c1 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u0i1 e s ν =
      -(pz2r0 e s ν * pxDm10i1 e s ν) - pu1i0 e s ν * pxDm10i0 e s ν
      - pz2i0 e s ν * pxDm10r1 e s ν - pz0i0 e s ν * pxDm10r0 e s ν) := by
  simp only [fS4, pma31u0i1, pu1i0, pxDm10i0, pxDm10i1, pxDm10r0, pxDm10r1, pz0i0, pz2i0, pz2r0];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_0`. -/
@[tmio M, powerlib_domain] private theorem ima31u0c2 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u0i2 e s ν =
      -(pz2r0 e s ν * pxDm10i2 e s ν) - pz2i0 e s ν * pxDm10r2 e s ν) := by
  simp only [fS4, pma31u0i2, pxDm10i2, pxDm10r2, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_0`. -/
@[tmio M, powerlib_domain] private theorem ima31u0c3 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u0i3 e s ν =
      -(pu1i0 e s ν * pxDm10i1 e s ν) - pz0i0 e s ν * pxDm10r1 e s ν) := by
  simp only [fS4, pma31u0i3, pu1i0, pxDm10i1, pxDm10r1, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_0`. -/
@[tmio M, powerlib_domain] private theorem ima31u0c4 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u0i4 e s ν =
      -(pu1i0 e s ν * pxDm10i2 e s ν) - pz0i0 e s ν * pxDm10r2 e s ν) := by
  simp only [fS4, pma31u0i4, pu1i0, pxDm10i2, pxDm10r2, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_0`. -/
@[tmio M, powerlib_domain] private theorem ima31u0c5 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u0r0 e s ν =
      -(pz2r0 e s ν * pxDm10r0 e s ν) + pz2i0 e s ν * pxDm10i0 e s ν) := by
  simp only [fS4, pma31u0r0, pxDm10i0, pxDm10r0, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_0`. -/
@[tmio M, powerlib_domain] private theorem ima31u0c6 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u0r1 e s ν =
      -(pz2r0 e s ν * pxDm10r1 e s ν) - pu1i0 e s ν * pxDm10r0 e s ν
      + pz2i0 e s ν * pxDm10i1 e s ν + pz0i0 e s ν * pxDm10i0 e s ν) := by
  simp only [fS4, pma31u0r1, pu1i0, pxDm10i0, pxDm10i1, pxDm10r0, pxDm10r1, pz0i0, pz2i0, pz2r0];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_0`. -/
@[tmio M, powerlib_domain] private theorem ima31u0c7 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u0r2 e s ν =
      -(pz2r0 e s ν * pxDm10r2 e s ν) + pz2i0 e s ν * pxDm10i2 e s ν) := by
  simp only [fS4, pma31u0r2, pxDm10i2, pxDm10r2, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_0`. -/
@[tmio M, powerlib_domain] private theorem ima31u0c8 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u0r3 e s ν =
      -(pu1i0 e s ν * pxDm10r1 e s ν) + pz0i0 e s ν * pxDm10i1 e s ν) := by
  simp only [fS4, pma31u0r3, pu1i0, pxDm10i1, pxDm10r1, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_0`. -/
@[tmio M, powerlib_domain] private theorem ima31u0c9 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u0r4 e s ν =
      -(pu1i0 e s ν * pxDm10r2 e s ν) + pz0i0 e s ν * pxDm10i2 e s ν) := by
  simp only [fS4, pma31u0r4, pu1i0, pxDm10i2, pxDm10r2, pz0i0]; ring
/-- The real part of the step `ma31_0`. -/
@[tmio M, powerlib_domain] private theorem ama31u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS4 s ν)) =
      qX1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxDm10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qX1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxDm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u0c5_0 := ima31u0c5 e s ν
  have hima31u0c6_0 := ima31u0c6 e s ν
  have hima31u0c7_0 := ima31u0c7 e s ν
  have hima31u0c8_0 := ima31u0c8 e s ν
  have hima31u0c9_0 := ima31u0c9 e s ν
  simp only [qX1I, qX1R, qma31_0R, qxDm10I, qxDm10R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u0c5_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hima31u0c6_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hima31u0c7_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u0c8_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hima31u0c9_0
/-- The imaginary part of the step `ma31_0`. -/
@[tmio M, powerlib_domain] private theorem ama31u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS4 s ν)) =
      qX1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxDm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qX1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxDm10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u0c0_0 := ima31u0c0 e s ν
  have hima31u0c1_0 := ima31u0c1 e s ν
  have hima31u0c2_0 := ima31u0c2 e s ν
  have hima31u0c3_0 := ima31u0c3 e s ν
  have hima31u0c4_0 := ima31u0c4 e s ν
  simp only [qX1I, qX1R, qma31_0I, qxDm10I, qxDm10R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u0c0_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hima31u0c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hima31u0c2_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u0c3_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hima31u0c4_0
/-- The closed form of the step `ma31_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma31u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_X1 x_xDm10 : ℂ) (hX : X = (1/2:ℂ) * x_X1 * x_xDm10) (h_X1 : x_X1 * ((qX1D w c e s ν : ℝ) : ℂ)
    = ((qX1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qX1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_xDm10 : x_xDm10 * ((qxDm10D w c e s ν : ℝ) : ℂ) = ((qxDm10R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxDm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma31_0D w c e s ν : ℝ) : ℂ) = ((qma31_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma31_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fS4 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fS4 s ν) : ℝ) ≠ 0 := fS4_ne s hν
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama31u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama31u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma31_0D w c e s ν * ((fS4 s ν)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qX1D w c e s ν * qxDm10D
      w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qX1D, qma31_0D, qxDm10D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * x_X1 * x_xDm10) * hD0 + ((1:ℂ) * x_xDm10 * ((qxDm10D w c e s ν :
      ℝ) : ℂ)) * h_X1 + ((1:ℂ) * (((qX1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qX1I w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xDm10 - hr - I * hi + ((1:ℂ) * ((qX1I w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxDm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u1i0 (e s ν : ℝ) : ℝ :=
  8 * e ^ (7:ℕ) * s ^ (8:ℕ) + 108 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 96 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 484 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 96 * e ^ (7:ℕ) * ν ^ (8:ℕ) + 16 * e ^ (6:ℕ) * s ^ (9:ℕ)
  + 236 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 324 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 716 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 44 * e ^ (6:ℕ) * s * ν ^ (8:ℕ)
  + 8 * e ^ (5:ℕ) * s ^ (10:ℕ) + 182 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 612 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 230 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 592 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 96 * e ^ (5:ℕ) * ν ^ (10:ℕ)
  + 88 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 658 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 540 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 1742 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 560 * e ^ (4:ℕ) * s * ν ^ (10:ℕ) + 34 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 286 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 126 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 998 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 56 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 336 * e ^ (3:ℕ) * ν ^ (12:ℕ) + 38 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 194 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 54 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 562 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 748 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  + 26 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) + 112 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 378 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) - 1132 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 52 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) - 144 * e * ν ^ (14:ℕ) - 34 * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 228 * s ^ (7:ℕ) * ν ^ (8:ℕ) - 162 * s ^ (5:ℕ) * ν ^ (10:ℕ) + 464 * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 144 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u1i1 (e s ν : ℝ) : ℝ :=
  4 * e ^ (5:ℕ) * s ^ (8:ℕ) + 54 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 48 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 242 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 48 * e ^ (5:ℕ) * ν ^ (8:ℕ) + 4 * e ^ (4:ℕ) * s ^ (9:ℕ)
  + 62 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 60 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 242 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 44 * e ^ (4:ℕ) * s * ν ^ (8:ℕ)
  + 26 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 186 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 150 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 538 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 48 * e ^ (3:ℕ) * ν ^ (10:ℕ) + 18 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 182 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 162 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 534 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 44 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 22 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) + 132 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 102 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) - 296 * e * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 14 * s ^ (9:ℕ) * ν ^ (4:ℕ) + 120 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 102 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 292 * s ^ (3:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u1i2 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (4:ℕ) * s ^ (8:ℕ)) - 54 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 48 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 242 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 48 * e ^ (4:ℕ) * ν ^ (8:ℕ) - 4 * e ^ (3:ℕ) * s ^ (9:ℕ)
  - 36 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 84 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 4 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 48 * e ^ (3:ℕ) * s * ν ^ (8:ℕ)
  - 8 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 164 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 192 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 532 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 8 * e ^ (2:ℕ) * ν ^ (10:ℕ) - 4 * e * s ^ (9:ℕ) * ν ^ (2:ℕ) - 36 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 84 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) - 4 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 48 * e * s * ν ^ (10:ℕ)
  - 4 * s ^ (8:ℕ) * ν ^ (4:ℕ) - 110 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 144 * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 290 * s ^ (2:ℕ) * ν ^ (10:ℕ) + 40 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u1r0 (e s ν : ℝ) : ℝ :=
  -(20 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν) - 288 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 612 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 232 * e ^ (7:ℕ) * s * ν ^ (7:ℕ)
  - 53 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν - 627 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 1203 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 415 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 180 * e ^ (6:ℕ) * ν ^ (9:ℕ) - 46 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν
  - 376 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 678 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 172 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 464 * e ^ (5:ℕ) * s * ν ^ (9:ℕ)
  - 13 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν - 31 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 369 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 1105 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 614 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 216 * e ^ (4:ℕ) * ν ^ (11:ℕ)
  - 2 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 278 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 438 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 718 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 272 * e ^ (3:ℕ) * s * ν ^ (11:ℕ) - 8 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 43 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 369 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 229 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 341 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 36 * e ^ (2:ℕ) * ν ^ (13:ℕ) + 44 * e * s ^ (9:ℕ) * ν ^ (5:ℕ) + 78 * e * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 48 * e * s ^ (5:ℕ) * ν ^ (9:ℕ) + 278 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) - 504 * e * s * ν ^ (13:ℕ)
  + 5 * s ^ (10:ℕ) * ν ^ (5:ℕ) + 21 * s ^ (8:ℕ) * ν ^ (7:ℕ) + 111 * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 131 * s ^ (4:ℕ) * ν ^ (11:ℕ) - 540 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u1r1 (e s ν : ℝ) : ℝ :=
  -(10 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν) - 144 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 306 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 116 * e ^ (5:ℕ) * s * ν ^ (7:ℕ)
  - 20 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν - 210 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 360 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 166 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 48 * e ^ (4:ℕ) * ν ^ (9:ℕ) - 10 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 78 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 330 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 562 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 276 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 22 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 342 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 666 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 278 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 48 * e ^ (2:ℕ) * ν ^ (11:ℕ) - 10 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) - 68 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 186 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) - 256 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) + 160 * e * s * ν ^ (11:ℕ)
  - 2 * s ^ (8:ℕ) * ν ^ (5:ℕ) - 132 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 306 * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 112 * s ^ (2:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u1r2 (e s ν : ℝ) : ℝ :=
  10 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν + 144 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 306 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 116 * e ^ (4:ℕ) * s * ν ^ (7:ℕ)
  + 21 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν + 131 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 195 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 9 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 76 * e ^ (3:ℕ) * ν ^ (9:ℕ) + 11 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  + 53 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 321 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 695 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 160 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  + 21 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) + 131 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 195 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) + 9 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) - 76 * e * ν ^ (11:ℕ)
  + 11 * s ^ (9:ℕ) * ν ^ (3:ℕ) + 43 * s ^ (7:ℕ) * ν ^ (5:ℕ) + 177 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 389 * s ^ (3:ℕ) * ν ^ (9:ℕ) - 44 * s * ν ^ (11:ℕ)
/-- Real part of the numerator of `ma31_1`. -/
def qma31_1R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u1r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u1r1 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u1r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma31_1`. -/
def qma31_1I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u1i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u1i1 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u1i2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
/-- Denominator of `ma31_1`. -/
def qma31_1D (_w _c _e s ν : ℝ) : ℝ := 864 * ν ^ (7:ℕ) * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_1`. -/
@[tmio M, powerlib_domain] private theorem ima31u1c0 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u1i0 e s ν =
      -(pu1i0 e s ν * pxDm12i0 e s ν) - pz0i0 e s ν * pxDm12r0 e s ν) := by
  simp only [fS4, pma31u1i0, pu1i0, pxDm12i0, pxDm12r0, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_1`. -/
@[tmio M, powerlib_domain] private theorem ima31u1c1 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u1i1 e s ν =
      -(pu1i0 e s ν * pxDm12i1 e s ν) - pz0i0 e s ν * pxDm12r1 e s ν) := by
  simp only [fS4, pma31u1i1, pu1i0, pxDm12i1, pxDm12r1, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_1`. -/
@[tmio M, powerlib_domain] private theorem ima31u1c2 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u1i2 e s ν =
      -(pu1i0 e s ν * pxDm12i2 e s ν) - pz0i0 e s ν * pxDm12r2 e s ν) := by
  simp only [fS4, pma31u1i2, pu1i0, pxDm12i2, pxDm12r2, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_1`. -/
@[tmio M, powerlib_domain] private theorem ima31u1c3 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u1r0 e s ν =
      -(pu1i0 e s ν * pxDm12r0 e s ν) + pz0i0 e s ν * pxDm12i0 e s ν) := by
  simp only [fS4, pma31u1r0, pu1i0, pxDm12i0, pxDm12r0, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_1`. -/
@[tmio M, powerlib_domain] private theorem ima31u1c4 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u1r1 e s ν =
      -(pu1i0 e s ν * pxDm12r1 e s ν) + pz0i0 e s ν * pxDm12i1 e s ν) := by
  simp only [fS4, pma31u1r1, pu1i0, pxDm12i1, pxDm12r1, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_1`. -/
@[tmio M, powerlib_domain] private theorem ima31u1c5 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u1r2 e s ν =
      -(pu1i0 e s ν * pxDm12r2 e s ν) + pz0i0 e s ν * pxDm12i2 e s ν) := by
  simp only [fS4, pma31u1r2, pu1i0, pxDm12i2, pxDm12r2, pz0i0]; ring
/-- The real part of the step `ma31_1`. -/
@[tmio M, powerlib_domain] private theorem ama31u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (c * (fS4 s ν)) =
      qY1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxDm12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qY1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxDm12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u1c3_0 := ima31u1c3 e s ν
  have hima31u1c4_0 := ima31u1c4 e s ν
  have hima31u1c5_0 := ima31u1c5 e s ν
  simp only [qY1I, qY1R, qma31_1R, qxDm12I, qxDm12R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * c * hima31u1c3_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * c * hima31u1c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * c * hima31u1c5_0
/-- The imaginary part of the step `ma31_1`. -/
@[tmio M, powerlib_domain] private theorem ama31u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (c * (fS4 s ν)) =
      qY1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxDm12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qY1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxDm12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u1c0_0 := ima31u1c0 e s ν
  have hima31u1c1_0 := ima31u1c1 e s ν
  have hima31u1c2_0 := ima31u1c2 e s ν
  simp only [qY1I, qY1R, qma31_1I, qxDm12I, qxDm12R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * c * hima31u1c0_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * c * hima31u1c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * c * hima31u1c2_0
/-- The closed form of the step `ma31_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma31u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hc : c ≠ 0) (hν :
    ν ≠ 0) (X x_Y1 x_xDm12 : ℂ) (hX : X = (1/2:ℂ) * x_Y1 * x_xDm12) (h_Y1 : x_Y1 * ((qY1D w c e s
    ν : ℝ) : ℂ) = ((qY1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qY1I w c e s ν α β γ α₂ β₂
    γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xDm12 : x_xDm12 * ((qxDm12D w c e s ν : ℝ) : ℂ) = ((qxDm12R w c e s
    ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxDm12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma31_1D w c e s ν : ℝ) : ℂ) = ((qma31_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma31_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((c : ℝ) : ℂ) * ((fS4 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (c * (fS4 s ν) : ℝ) ≠ 0 := mul_ne_zero (hc) (fS4_ne s hν)
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama31u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama31u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma31_1D w c e s ν * (c * (fS4 s ν)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qY1D w c e s ν *
      qxDm12D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qY1D, qma31_1D, qxDm12D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * x_Y1 * x_xDm12) * hD0 + ((1:ℂ) * x_xDm12 * ((qxDm12D w c e s ν :
      ℝ) : ℂ)) * h_Y1 + ((1:ℂ) * (((qY1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qY1I w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xDm12 - hr - I * hi + ((1:ℂ) * ((qY1I w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxDm12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- Real part of the numerator of `ma31_2`. -/
def qma31_2R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  -(pxD11r0 e s ν * k ^ (3:ℕ)) - pxD11r1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  - pxD11r2 e s ν * w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ)
  - pxD11r3 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  - pxD11r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ)
  - pxD11r5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  - pxD11r6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ)
  - pxD11r7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  - pxD11r8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
  - pxD11r9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma31_2`. -/
def qma31_2I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  -(pxD11i0 e s ν * k ^ (3:ℕ)) - pxD11i1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  - pxD11i2 e s ν * w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ)
  - pxD11i3 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  - pxD11i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ)
  - pxD11i5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  - pxD11i6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ)
  - pxD11i7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  - pxD11i8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
  - pxD11i9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Denominator of `ma31_2`. -/
def qma31_2D (_w _c _e s ν : ℝ) : ℝ := 1152 * ν ^ (7:ℕ) * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9
    s ν)
/-- The real part of the step `ma31_2`. -/
@[tmio M, powerlib_domain] private theorem ama31u2r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      -(k * qxD11R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V) := by
  simp only [qma31_2R, qxD11R]
  ring
/-- The imaginary part of the step `ma31_2`. -/
@[tmio M, powerlib_domain] private theorem ama31u2i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      -(k * qxD11I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V) := by
  simp only [qma31_2I, qxD11I]
  ring
/-- The closed form of the step `ma31_2` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma31u2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_xD11 : ℂ)
    (hX : X = (-1:ℂ) * (k : ℂ) * x_xD11) (h_xD11 : x_xD11 * ((qxD11D w c e s ν : ℝ) : ℂ) = ((qxD11R
    w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxD11I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ)
    * I) :
    X * ((qma31_2D w c e s ν : ℝ) : ℂ) = ((qma31_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama31u2r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama31u2i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma31_2D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qxD11D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma31_2D, qxD11D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((-1:ℂ) * (k : ℂ) * x_xD11) * hD0 + ((-1:ℂ) * (k : ℂ)) * h_xD11 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u3i0 (e s ν : ℝ) : ℝ :=
  10 * e ^ (7:ℕ) * s ^ (8:ℕ) - 256 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 2318 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 2196 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 2160 * e ^ (7:ℕ) * ν ^ (8:ℕ) + 20 * e ^ (6:ℕ) * s ^ (9:ℕ)
  - 1311 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 8910 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 3041 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 27900 * e ^ (6:ℕ) * s * ν ^ (8:ℕ)
  + 10 * e ^ (5:ℕ) * s ^ (10:ℕ) - 2171 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 8761 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 44819 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 93267 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 11124 * e ^ (5:ℕ) * ν ^ (10:ℕ)
  - 1412 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 1159 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 77702 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 99287 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 57636 * e ^ (4:ℕ) * s * ν ^ (10:ℕ) - 296 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 3597 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 42606 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 51493 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 14004 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 18144 * e ^ (3:ℕ) * ν ^ (12:ℕ) - 154 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 10930 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 94946 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 172134 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 72144 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  - 450 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) + 8370 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 86679 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) + 122436 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 24219 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) - 51516 * e * ν ^ (14:ℕ) + 2574 * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 16812 * s ^ (7:ℕ) * ν ^ (8:ℕ) + 414 * s ^ (5:ℕ) * ν ^ (10:ℕ) - 56592 * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 42768 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u3i1 (e s ν : ℝ) : ℝ :=
  15 * e ^ (5:ℕ) * s ^ (8:ℕ) - 384 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 3477 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 3294 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 3240 * e ^ (5:ℕ) * ν ^ (8:ℕ) + 15 * e ^ (4:ℕ) * s ^ (9:ℕ)
  - 1472 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 9661 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 4210 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 31968 * e ^ (4:ℕ) * s * ν ^ (8:ℕ)
  - 1463 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 4369 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 41047 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 78405 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 7020 * e ^ (3:ℕ) * ν ^ (10:ℕ) - 369 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 3745 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 44921 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 37963 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 58140 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 1786 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) + 8399 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 29972 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) - 69885 * e * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 13932 * e * ν ^ (12:ℕ) - 1791 * s ^ (7:ℕ) * ν ^ (6:ℕ) - 14346 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 13959 * s ^ (3:ℕ) * ν ^ (10:ℕ) + 15876 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u3i2 (e s ν : ℝ) : ℝ :=
  -(5 * e ^ (4:ℕ) * s ^ (8:ℕ)) + 128 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 1159 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 1098 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 1080 * e ^ (4:ℕ) * ν ^ (8:ℕ) - 5 * e ^ (3:ℕ) * s ^ (9:ℕ)
  + 442 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 2891 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 1372 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 9576 * e ^ (3:ℕ) * s * ν ^ (8:ℕ)
  + 423 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 945 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 13959 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 23877 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 4428 * e ^ (2:ℕ) * ν ^ (10:ℕ) + 94 * e * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 1385 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) - 14776 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 14413 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 13860 * e * s * ν ^ (10:ℕ) - 418 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 2369 * s ^ (6:ℕ) * ν ^ (6:ℕ) + 3296 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 11979 * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 972 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u3i3 (e s ν : ℝ) : ℝ :=
  5 * e ^ (3:ℕ) * s ^ (8:ℕ) - 128 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 1159 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 1098 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 1080 * e ^ (3:ℕ) * ν ^ (8:ℕ) - 387 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 2226 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 2517 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 10116 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) - 139 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 448 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 10985 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 17814 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 648 * e * ν ^ (10:ℕ) + 525 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 4110 * s ^ (5:ℕ) * ν ^ (6:ℕ) + 4773 * s ^ (3:ℕ) * ν ^ (8:ℕ) - 2268 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u3i4 (e s ν : ℝ) : ℝ :=
  -(5 * e ^ (2:ℕ) * s ^ (8:ℕ)) + 128 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 1159 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 1098 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 1080 * e ^ (2:ℕ) * ν ^ (8:ℕ) + 216 * e * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 1416 * e * s ^ (5:ℕ) * ν ^ (4:ℕ) - 24 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 3528 * e * s * ν ^ (8:ℕ)
  + 28 * s ^ (8:ℕ) * ν ^ (2:ℕ) - 49 * s ^ (6:ℕ) * ν ^ (4:ℕ) - 1898 * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 3297 * s ^ (2:ℕ) * ν ^ (8:ℕ) - 324 * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u3r0 (e s ν : ℝ) : ℝ :=
  98 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν + 316 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 2446 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 4968 * e ^ (7:ℕ) * s * ν ^ (7:ℕ)
  + 303 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν - 552 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 19077 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 27078 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 8424 * e ^ (6:ℕ) * ν ^ (9:ℕ) + 312 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν
  - 4192 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 44192 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 34144 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 58536 * e ^ (5:ℕ) * s * ν ^ (9:ℕ)
  + 107 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν - 5513 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 38356 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 16155 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 118695 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 11988 * e ^ (4:ℕ) * ν ^ (11:ℕ)
  - 2298 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 12687 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 18708 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 48861 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 25164 * e ^ (3:ℕ) * s * ν ^ (11:ℕ) - 109 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 5465 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 29821 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 2517 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) + 96894 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 53784 * e ^ (2:ℕ) * ν ^ (13:ℕ) - 3906 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 16749 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) + 71136 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 213039 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) + 111780 * e * s * ν ^ (13:ℕ)
  - 360 * s ^ (10:ℕ) * ν ^ (5:ℕ) + 2943 * s ^ (8:ℕ) * ν ^ (7:ℕ) + 43551 * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 85365 * s ^ (4:ℕ) * ν ^ (11:ℕ) + 36369 * s ^ (2:ℕ) * ν ^ (13:ℕ) - 8748 * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u3r1 (e s ν : ℝ) : ℝ :=
  147 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν + 474 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 3669 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 7452 * e ^ (5:ℕ) * s * ν ^ (7:ℕ)
  + 298 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν - 949 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 22028 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 30753 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 9612 * e ^ (4:ℕ) * ν ^ (9:ℕ) + 151 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 3847 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 34607 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 25389 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 46692 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 2663 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 13681 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 30919 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 80709 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 16524 * e ^ (2:ℕ) * ν ^ (11:ℕ) - 233 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 3014 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) + 33847 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 25992 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) - 51840 * e * s * ν ^ (11:ℕ) + 303 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 348 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 21549 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 40122 * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 1944 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u3r2 (e s ν : ℝ) : ℝ :=
  -(49 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν) - 158 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 1223 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 2484 * e ^ (4:ℕ) * s * ν ^ (7:ℕ)
  - 92 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν + 275 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 6598 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 9075 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 2916 * e ^ (3:ℕ) * ν ^ (9:ℕ) - 43 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  + 1179 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 9939 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 4073 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 18468 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  + 754 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) + 3461 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 11816 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) - 27879 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 1620 * e * ν ^ (11:ℕ)
  + 56 * s ^ (9:ℕ) * ν ^ (3:ℕ) - 599 * s ^ (7:ℕ) * ν ^ (5:ℕ) - 7570 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 10191 * s ^ (3:ℕ) * ν ^ (9:ℕ) + 2484 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u3r3 (e s ν : ℝ) : ℝ :=
  49 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν + 158 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 1223 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 2484 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  + 54 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν - 495 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 6492 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 8355 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 3348 * e ^ (2:ℕ) * ν ^ (9:ℕ) - 863 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 6178 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) - 3479 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) + 9900 * e * s * ν ^ (9:ℕ)
  - 90 * s ^ (8:ℕ) * ν ^ (3:ℕ) + 81 * s ^ (6:ℕ) * ν ^ (5:ℕ) + 5652 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 10557 * s ^ (2:ℕ) * ν ^ (9:ℕ) + 1620 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u3r4 (e s ν : ℝ) : ℝ :=
  -(49 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν) - 158 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 1223 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 2484 * e ^ (2:ℕ) * s * ν ^ (7:ℕ)
  - 33 * e * s ^ (8:ℕ) * ν + 177 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) + 3057 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 4395 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) - 756 * e * ν ^ (9:ℕ) + 167 * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 1258 * s ^ (5:ℕ) * ν ^ (5:ℕ) + 1199 * s ^ (3:ℕ) * ν ^ (7:ℕ) - 1044 * s * ν ^ (9:ℕ)
/-- Real part of the numerator of `ma31_3`. -/
def qma31_3R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u3r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u3r1 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u3r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pma31u3r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u3r4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma31_3`. -/
def qma31_3I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u3i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u3i1 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u3i2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pma31u3i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u3i4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
/-- Denominator of `ma31_3`. -/
def qma31_3D (_w _c _e s ν : ℝ) : ℝ := 3456 * ν ^ (7:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_3`. -/
@[tmio M, powerlib_domain] private theorem ima31u3c0 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u3i0 e s ν =
      -(pz2r0 e s ν * pxD30i0 e s ν) + pz2i0 e s ν * pxD30r0 e s ν) := by
  simp only [fS4, pma31u3i0, pxD30i0, pxD30r0, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_3`. -/
@[tmio M, powerlib_domain] private theorem ima31u3c1 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u3i1 e s ν =
      -(pz2r0 e s ν * pxD30i1 e s ν) - pu1i0 e s ν * pxD30i0 e s ν + pz2i0 e s ν * pxD30r1 e s ν
      + pz0i0 e s ν * pxD30r0 e s ν) := by
  simp only [fS4, pma31u3i1, pu1i0, pxD30i0, pxD30i1, pxD30r0, pxD30r1, pz0i0, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_3`. -/
@[tmio M, powerlib_domain] private theorem ima31u3c2 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u3i2 e s ν =
      -(pz2r0 e s ν * pxD30i2 e s ν) + pz2i0 e s ν * pxD30r2 e s ν) := by
  simp only [fS4, pma31u3i2, pxD30i2, pxD30r2, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_3`. -/
@[tmio M, powerlib_domain] private theorem ima31u3c3 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u3i3 e s ν =
      -(pu1i0 e s ν * pxD30i1 e s ν) + pz0i0 e s ν * pxD30r1 e s ν) := by
  simp only [fS4, pma31u3i3, pu1i0, pxD30i1, pxD30r1, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_3`. -/
@[tmio M, powerlib_domain] private theorem ima31u3c4 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u3i4 e s ν =
      -(pu1i0 e s ν * pxD30i2 e s ν) + pz0i0 e s ν * pxD30r2 e s ν) := by
  simp only [fS4, pma31u3i4, pu1i0, pxD30i2, pxD30r2, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_3`. -/
@[tmio M, powerlib_domain] private theorem ima31u3c5 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u3r0 e s ν =
      -(pz2r0 e s ν * pxD30r0 e s ν) - pz2i0 e s ν * pxD30i0 e s ν) := by
  simp only [fS4, pma31u3r0, pxD30i0, pxD30r0, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_3`. -/
@[tmio M, powerlib_domain] private theorem ima31u3c6 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u3r1 e s ν =
      -(pz2r0 e s ν * pxD30r1 e s ν) - pu1i0 e s ν * pxD30r0 e s ν - pz2i0 e s ν * pxD30i1 e s ν
      - pz0i0 e s ν * pxD30i0 e s ν) := by
  simp only [fS4, pma31u3r1, pu1i0, pxD30i0, pxD30i1, pxD30r0, pxD30r1, pz0i0, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_3`. -/
@[tmio M, powerlib_domain] private theorem ima31u3c7 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u3r2 e s ν =
      -(pz2r0 e s ν * pxD30r2 e s ν) - pz2i0 e s ν * pxD30i2 e s ν) := by
  simp only [fS4, pma31u3r2, pxD30i2, pxD30r2, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_3`. -/
@[tmio M, powerlib_domain] private theorem ima31u3c8 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u3r3 e s ν =
      -(pu1i0 e s ν * pxD30r1 e s ν) - pz0i0 e s ν * pxD30i1 e s ν) := by
  simp only [fS4, pma31u3r3, pu1i0, pxD30i1, pxD30r1, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_3`. -/
@[tmio M, powerlib_domain] private theorem ima31u3c9 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u3r4 e s ν =
      -(pu1i0 e s ν * pxD30r2 e s ν) - pz0i0 e s ν * pxD30i2 e s ν) := by
  simp only [fS4, pma31u3r4, pu1i0, pxD30i2, pxD30r2, pz0i0]; ring
/-- The real part of the step `ma31_3`. -/
@[tmio M, powerlib_domain] private theorem ama31u3r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS4 s ν)) =
      qX1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxD30R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qX1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxD30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u3c5_0 := ima31u3c5 e s ν
  have hima31u3c6_0 := ima31u3c6 e s ν
  have hima31u3c7_0 := ima31u3c7 e s ν
  have hima31u3c8_0 := ima31u3c8 e s ν
  have hima31u3c9_0 := ima31u3c9 e s ν
  simp only [qX1I, qX1R, qma31_3R, qxD30I, qxD30R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u3c5_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hima31u3c6_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hima31u3c7_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u3c8_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hima31u3c9_0
/-- The imaginary part of the step `ma31_3`. -/
@[tmio M, powerlib_domain] private theorem ama31u3i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS4 s ν)) =
      qX1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxD30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qX1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxD30R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u3c0_0 := ima31u3c0 e s ν
  have hima31u3c1_0 := ima31u3c1 e s ν
  have hima31u3c2_0 := ima31u3c2 e s ν
  have hima31u3c3_0 := ima31u3c3 e s ν
  have hima31u3c4_0 := ima31u3c4 e s ν
  simp only [qX1I, qX1R, qma31_3I, qxD30I, qxD30R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u3c0_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hima31u3c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hima31u3c2_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u3c3_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hima31u3c4_0
/-- The closed form of the step `ma31_3` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma31u3 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_X1 x_xD30 : ℂ) (hX : X = (1/2:ℂ) * star x_X1 * x_xD30) (h_X1 : x_X1 * ((qX1D w c e s ν : ℝ) :
    ℂ) = ((qX1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qX1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) (h_xD30 : x_xD30 * ((qxD30D w c e s ν : ℝ) : ℂ) = ((qxD30R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxD30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma31_3D w c e s ν : ℝ) : ℂ) = ((qma31_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma31_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fS4 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fS4 s ν) : ℝ) ≠ 0 := fS4_ne s hν
    exact_mod_cast h
  have hs_X1 := rep_star h_X1
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama31u3r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama31u3i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma31_3D w c e s ν * ((fS4 s ν)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qX1D w c e s ν * qxD30D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qX1D, qma31_3D, qxD30D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * star x_X1 * x_xD30) * hD0 + ((1:ℂ) * x_xD30 * ((qxD30D w c e s ν :
      ℝ) : ℂ)) * hs_X1 + ((1:ℂ) * (((qX1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qX1I w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xD30 - hr - I * hi + ((-1:ℂ) * ((qX1I w c e s ν
      α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxD30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u4i0 (e s ν : ℝ) : ℝ :=
  10 * e ^ (7:ℕ) * s ^ (8:ℕ) - 256 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 2318 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 2196 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 2160 * e ^ (7:ℕ) * ν ^ (8:ℕ) + 20 * e ^ (6:ℕ) * s ^ (9:ℕ)
  - 773 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 6658 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 6837 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 4788 * e ^ (6:ℕ) * s * ν ^ (8:ℕ)
  + 10 * e ^ (5:ℕ) * s ^ (10:ℕ) - 740 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 6667 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 11302 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 2397 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 1836 * e ^ (5:ℕ) * ν ^ (10:ℕ)
  - 194 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 3466 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 17078 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 20790 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 72 * e ^ (4:ℕ) * s * ν ^ (10:ℕ) + 29 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 1693 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 14993 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 23687 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 4512 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 1296 * e ^ (3:ℕ) * ν ^ (12:ℕ) - 535 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 5198 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 13999 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 13728 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 3240 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  + 19 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) - 943 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 8582 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) - 14703 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 4311 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) + 1620 * e * ν ^ (14:ℕ) - 321 * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 2505 * s ^ (7:ℕ) * ν ^ (8:ℕ) - 3579 * s ^ (5:ℕ) * ν ^ (10:ℕ) + 225 * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 1620 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u4i1 (e s ν : ℝ) : ℝ :=
  5 * e ^ (5:ℕ) * s ^ (8:ℕ) - 128 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 1159 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 1098 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 1080 * e ^ (5:ℕ) * ν ^ (8:ℕ) + 5 * e ^ (4:ℕ) * s ^ (9:ℕ)
  - 344 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 2575 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 1074 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 4608 * e ^ (4:ℕ) * s * ν ^ (8:ℕ)
  - 239 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 1495 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 763 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 5727 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 1404 * e ^ (3:ℕ) * ν ^ (10:ℕ) - 23 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 295 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 677 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 2223 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 4932 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  - 244 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) - 1367 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 1922 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) + 6825 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 324 * e * ν ^ (12:ℕ)
  - 28 * s ^ (9:ℕ) * ν ^ (4:ℕ) + 49 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 1898 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 3297 * s ^ (3:ℕ) * ν ^ (10:ℕ) + 324 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u4i2 (e s ν : ℝ) : ℝ :=
  -(5 * e ^ (4:ℕ) * s ^ (8:ℕ)) + 128 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 1159 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 1098 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 1080 * e ^ (4:ℕ) * ν ^ (8:ℕ) - 5 * e ^ (3:ℕ) * s ^ (9:ℕ)
  + 173 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 1765 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 3567 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 1980 * e ^ (3:ℕ) * s * ν ^ (8:ℕ)
  + 38 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 328 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 638 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 1500 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 3456 * e ^ (2:ℕ) * ν ^ (10:ℕ) - 47 * e * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 601 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) - 1793 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 5133 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 15588 * e * s * ν ^ (10:ℕ) + 157 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 2486 * s ^ (6:ℕ) * ν ^ (6:ℕ) + 12901 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 18924 * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 2592 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u4r0 (e s ν : ℝ) : ℝ :=
  98 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν + 316 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 2446 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 4968 * e ^ (7:ℕ) * s * ν ^ (7:ℕ)
  + 241 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν + 596 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 7571 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 14766 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 1080 * e ^ (6:ℕ) * ν ^ (9:ℕ) + 188 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν
  + 509 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 6230 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 15875 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 8172 * e ^ (5:ℕ) * s * ν ^ (9:ℕ)
  + 45 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν + 593 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 145 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 14773 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 27546 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 6264 * e ^ (4:ℕ) * ν ^ (11:ℕ)
  + 463 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 1309 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 13591 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 31753 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 12708 * e ^ (3:ℕ) * s * ν ^ (11:ℕ) + 99 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 280 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 3925 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 14870 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 17100 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 5184 * e ^ (2:ℕ) * ν ^ (13:ℕ) + 275 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 898 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) - 7045 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 18324 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) - 9504 * e * s * ν ^ (13:ℕ) + 54 * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 72 * s ^ (8:ℕ) * ν ^ (7:ℕ) - 3474 * s ^ (6:ℕ) * ν ^ (9:ℕ) - 7668 * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 4320 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u4r1 (e s ν : ℝ) : ℝ :=
  49 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν + 158 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 1223 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 2484 * e ^ (5:ℕ) * s * ν ^ (7:ℕ)
  + 82 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν - 19 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 4280 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 6879 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 756 * e ^ (4:ℕ) * ν ^ (9:ℕ) + 33 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 295 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 4157 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 6817 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 684 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 85 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 1277 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 5479 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 5835 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 756 * e ^ (2:ℕ) * ν ^ (11:ℕ) + 33 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 344 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) - 4315 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 5594 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) + 1800 * e * s * ν ^ (11:ℕ) - 167 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 1258 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 1199 * s ^ (4:ℕ) * ν ^ (9:ℕ) + 1044 * s ^ (2:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u4r2 (e s ν : ℝ) : ℝ :=
  -(49 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν) - 158 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 1223 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 2484 * e ^ (4:ℕ) * s * ν ^ (7:ℕ)
  - 61 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν - 299 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 845 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 2919 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 1836 * e ^ (3:ℕ) * ν ^ (9:ℕ) - 12 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  - 134 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 760 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 3374 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 5040 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  - 175 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) - 2585 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 12577 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) - 15603 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 3780 * e * ν ^ (11:ℕ)
  - 54 * s ^ (9:ℕ) * ν ^ (3:ℕ) - 859 * s ^ (7:ℕ) * ν ^ (5:ℕ) - 4160 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 3031 * s ^ (3:ℕ) * ν ^ (9:ℕ) + 6084 * s * ν ^ (11:ℕ)
/-- Real part of the numerator of `ma31_4`. -/
def qma31_4R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u4r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u4r1 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u4r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma31_4`. -/
def qma31_4I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u4i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u4i1 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u4i2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
/-- Denominator of `ma31_4`. -/
def qma31_4D (_w _c _e s ν : ℝ) : ℝ := 3456 * ν ^ (7:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_4`. -/
@[tmio M, powerlib_domain] private theorem ima31u4c0 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u4i0 e s ν =
      -(pu1i0 e s ν * pxD32i0 e s ν) + pz0i0 e s ν * pxD32r0 e s ν) := by
  simp only [fS4, pma31u4i0, pu1i0, pxD32i0, pxD32r0, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_4`. -/
@[tmio M, powerlib_domain] private theorem ima31u4c1 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u4i1 e s ν =
      -(pu1i0 e s ν * pxD32i1 e s ν) + pz0i0 e s ν * pxD32r1 e s ν) := by
  simp only [fS4, pma31u4i1, pu1i0, pxD32i1, pxD32r1, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_4`. -/
@[tmio M, powerlib_domain] private theorem ima31u4c2 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u4i2 e s ν =
      -(pu1i0 e s ν * pxD32i2 e s ν) + pz0i0 e s ν * pxD32r2 e s ν) := by
  simp only [fS4, pma31u4i2, pu1i0, pxD32i2, pxD32r2, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_4`. -/
@[tmio M, powerlib_domain] private theorem ima31u4c3 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u4r0 e s ν =
      -(pu1i0 e s ν * pxD32r0 e s ν) - pz0i0 e s ν * pxD32i0 e s ν) := by
  simp only [fS4, pma31u4r0, pu1i0, pxD32i0, pxD32r0, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_4`. -/
@[tmio M, powerlib_domain] private theorem ima31u4c4 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u4r1 e s ν =
      -(pu1i0 e s ν * pxD32r1 e s ν) - pz0i0 e s ν * pxD32i1 e s ν) := by
  simp only [fS4, pma31u4r1, pu1i0, pxD32i1, pxD32r1, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_4`. -/
@[tmio M, powerlib_domain] private theorem ima31u4c5 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u4r2 e s ν =
      -(pu1i0 e s ν * pxD32r2 e s ν) - pz0i0 e s ν * pxD32i2 e s ν) := by
  simp only [fS4, pma31u4r2, pu1i0, pxD32i2, pxD32r2, pz0i0]; ring
/-- The real part of the step `ma31_4`. -/
@[tmio M, powerlib_domain] private theorem ama31u4r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_4R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (c * (fS4 s ν)) =
      qY1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxD32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qY1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxD32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u4c3_0 := ima31u4c3 e s ν
  have hima31u4c4_0 := ima31u4c4 e s ν
  have hima31u4c5_0 := ima31u4c5 e s ν
  simp only [qY1I, qY1R, qma31_4R, qxD32I, qxD32R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * c * hima31u4c3_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * c * hima31u4c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * c * hima31u4c5_0
/-- The imaginary part of the step `ma31_4`. -/
@[tmio M, powerlib_domain] private theorem ama31u4i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (c * (fS4 s ν)) =
      qY1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxD32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qY1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxD32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u4c0_0 := ima31u4c0 e s ν
  have hima31u4c1_0 := ima31u4c1 e s ν
  have hima31u4c2_0 := ima31u4c2 e s ν
  simp only [qY1I, qY1R, qma31_4I, qxD32I, qxD32R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * c * hima31u4c0_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * c * hima31u4c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * c * hima31u4c2_0
/-- The closed form of the step `ma31_4` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma31u4 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hc : c ≠ 0) (hν :
    ν ≠ 0) (X x_Y1 x_xD32 : ℂ) (hX : X = (1/2:ℂ) * star x_Y1 * x_xD32) (h_Y1 : x_Y1 * ((qY1D w c e
    s ν : ℝ) : ℂ) = ((qY1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qY1I w c e s ν α β γ α₂ β₂
    γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xD32 : x_xD32 * ((qxD32D w c e s ν : ℝ) : ℂ) = ((qxD32R w c e s ν α
    β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxD32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma31_4D w c e s ν : ℝ) : ℂ) = ((qma31_4R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma31_4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((c : ℝ) : ℂ) * ((fS4 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (c * (fS4 s ν) : ℝ) ≠ 0 := mul_ne_zero (hc) (fS4_ne s hν)
    exact_mod_cast h
  have hs_Y1 := rep_star h_Y1
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama31u4r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama31u4i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma31_4D w c e s ν * (c * (fS4 s ν)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qY1D w c e s ν *
      qxD32D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qY1D, qma31_4D, qxD32D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * star x_Y1 * x_xD32) * hD0 + ((1:ℂ) * x_xD32 * ((qxD32D w c e s ν :
      ℝ) : ℂ)) * hs_Y1 + ((1:ℂ) * (((qY1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qY1I w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xD32 - hr - I * hi + ((-1:ℂ) * ((qY1I w c e s ν
      α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxD32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u5i0 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (7:ℕ) * s ^ (4:ℕ)) - 6 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 12 * e ^ (7:ℕ) * ν ^ (4:ℕ) - 4 * e ^ (6:ℕ) * s ^ (5:ℕ) - 5 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ)
  - 13 * e ^ (6:ℕ) * s * ν ^ (4:ℕ) - 2 * e ^ (5:ℕ) * s ^ (6:ℕ)
  + 13 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) + 25 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  + 6 * e ^ (5:ℕ) * ν ^ (6:ℕ) + 14 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 34 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 4 * e ^ (4:ℕ) * s * ν ^ (6:ℕ)
  + 2 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ) + 20 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 26 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) + 24 * e ^ (3:ℕ) * ν ^ (8:ℕ)
  + 16 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 35 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 23 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) + 4 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 5 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 5 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) + 6 * e * ν ^ (10:ℕ) - 2 * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 4 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 6 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u5i1 (e s ν : ℝ) : ℝ :=
  -(3 * e ^ (5:ℕ) * s ^ (4:ℕ)) - 9 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 18 * e ^ (5:ℕ) * ν ^ (4:ℕ) - 3 * e ^ (4:ℕ) * s ^ (5:ℕ)
  + 12 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) + 23 * e ^ (4:ℕ) * s * ν ^ (4:ℕ)
  + 38 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) + 92 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  + 38 * e ^ (3:ℕ) * ν ^ (6:ℕ) + 14 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 21 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 5 * e ^ (2:ℕ) * s * ν ^ (6:ℕ)
  - 13 * e * s ^ (4:ℕ) * ν ^ (4:ℕ) - 25 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) - 16 * e * ν ^ (8:ℕ)
  - s ^ (5:ℕ) * ν ^ (4:ℕ) - 9 * s ^ (3:ℕ) * ν ^ (6:ℕ) - 28 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u5i2 (e s ν : ℝ) : ℝ :=
  e ^ (4:ℕ) * s ^ (4:ℕ) + 3 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) + 6 * e ^ (4:ℕ) * ν ^ (4:ℕ)
  + e ^ (3:ℕ) * s ^ (5:ℕ) - e ^ (3:ℕ) * s * ν ^ (4:ℕ) - 2 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 4 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 6 * e ^ (2:ℕ) * ν ^ (6:ℕ) + e * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - e * s * ν ^ (6:ℕ) - 3 * s ^ (4:ℕ) * ν ^ (4:ℕ) - 7 * s ^ (2:ℕ) * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u5i3 (e s ν : ℝ) : ℝ :=
  -(e ^ (3:ℕ) * s ^ (4:ℕ)) - 3 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) - 6 * e ^ (3:ℕ) * ν ^ (4:ℕ)
  + 8 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) + 16 * e ^ (2:ℕ) * s * ν ^ (4:ℕ)
  + 5 * e * s ^ (4:ℕ) * ν ^ (2:ℕ) + 15 * e * s ^ (2:ℕ) * ν ^ (4:ℕ) + 6 * e * ν ^ (6:ℕ)
  + 2 * s ^ (3:ℕ) * ν ^ (4:ℕ) + 10 * s * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u5i4 (e s ν : ℝ) : ℝ :=
  e ^ (2:ℕ) * s ^ (4:ℕ) + 3 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) + 6 * e ^ (2:ℕ) * ν ^ (4:ℕ)
  - 9 * e * s ^ (3:ℕ) * ν ^ (2:ℕ) - 21 * e * s * ν ^ (4:ℕ) - 2 * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 6 * s ^ (2:ℕ) * ν ^ (4:ℕ) - 12 * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u5r0 (e s ν : ℝ) : ℝ :=
  -(6 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν) - 14 * e ^ (7:ℕ) * s * ν ^ (3:ℕ)
  - 17 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν - 43 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  - 14 * e ^ (6:ℕ) * ν ^ (5:ℕ) - 16 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν
  - 41 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) - 29 * e ^ (5:ℕ) * s * ν ^ (5:ℕ)
  - 5 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν - 16 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 31 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 4 * e ^ (4:ℕ) * ν ^ (7:ℕ)
  - 8 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) - 16 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  + 8 * e ^ (3:ℕ) * s * ν ^ (7:ℕ) - 4 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 7 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 25 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 10 * e ^ (2:ℕ) * ν ^ (9:ℕ) + 8 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) + 19 * e * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 23 * e * s * ν ^ (9:ℕ) + s ^ (6:ℕ) * ν ^ (5:ℕ) + 6 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 13 * s ^ (2:ℕ) * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u5r1 (e s ν : ℝ) : ℝ :=
  -(9 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν) - 21 * e ^ (5:ℕ) * s * ν ^ (3:ℕ)
  - 20 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν - 54 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  - 42 * e ^ (4:ℕ) * ν ^ (5:ℕ) - 11 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν
  - 14 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) - 19 * e ^ (3:ℕ) * s * ν ^ (5:ℕ)
  + 29 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) + 59 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 42 * e ^ (2:ℕ) * ν ^ (7:ℕ) + 7 * e * s ^ (5:ℕ) * ν ^ (3:ℕ) + 13 * e * s ^ (3:ℕ) * ν ^ (5:ℕ)
  + 2 * e * s * ν ^ (7:ℕ) - 5 * s ^ (4:ℕ) * ν ^ (5:ℕ) - 13 * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 12 * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u5r2 (e s ν : ℝ) : ℝ :=
  3 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν + 7 * e ^ (4:ℕ) * s * ν ^ (3:ℕ) + 4 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν
  + 10 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) + 6 * e ^ (3:ℕ) * ν ^ (5:ℕ) + e ^ (2:ℕ) * s ^ (5:ℕ) * ν
  + 6 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) + 13 * e ^ (2:ℕ) * s * ν ^ (5:ℕ)
  + 4 * e * s ^ (4:ℕ) * ν ^ (3:ℕ) + 10 * e * s ^ (2:ℕ) * ν ^ (5:ℕ) + 6 * e * ν ^ (7:ℕ)
  + s ^ (5:ℕ) * ν ^ (3:ℕ) + 3 * s ^ (3:ℕ) * ν ^ (5:ℕ) + 6 * s * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u5r3 (e s ν : ℝ) : ℝ :=
  -(3 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν) - 7 * e ^ (3:ℕ) * s * ν ^ (3:ℕ) - 4 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν
  - 12 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) - 16 * e ^ (2:ℕ) * ν ^ (5:ℕ)
  + 3 * e * s ^ (3:ℕ) * ν ^ (3:ℕ) - e * s * ν ^ (5:ℕ) + 2 * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 6 * s ^ (2:ℕ) * ν ^ (5:ℕ) - 4 * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u5r4 (e s ν : ℝ) : ℝ :=
  3 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν + 7 * e ^ (2:ℕ) * s * ν ^ (3:ℕ) + 3 * e * s ^ (4:ℕ) * ν
  + 9 * e * s ^ (2:ℕ) * ν ^ (3:ℕ) + 18 * e * ν ^ (5:ℕ) - 6 * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 14 * s * ν ^ (5:ℕ)
/-- Real part of the numerator of `ma31_5`. -/
def qma31_5R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u5r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u5r1 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u5r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pma31u5r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u5r4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma31_5`. -/
def qma31_5I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u5i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u5i1 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u5i2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pma31u5i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u5i4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
/-- Denominator of `ma31_5`. -/
def qma31_5D (_w _c _e s ν : ℝ) : ℝ := 216 * ν ^ (7:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_5`. -/
@[tmio M, powerlib_domain] private theorem ima31u5c0 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u5i0 e s ν =
      -(pw12r0 e s ν * pxCm10i0 e s ν) - pw12i0 e s ν * pxCm10r0 e s ν) := by
  simp only [fS4, pma31u5i0, pw12i0, pw12r0, pxCm10i0, pxCm10r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_5`. -/
@[tmio M, powerlib_domain] private theorem ima31u5c1 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u5i1 e s ν =
      -(pw12r0 e s ν * pxCm10i1 e s ν) - pw10r0 e s ν * pxCm10i0 e s ν
      - pw12i0 e s ν * pxCm10r1 e s ν - pw10i0 e s ν * pxCm10r0 e s ν) := by
  simp only [fS4, pma31u5i1, pw10i0, pw10r0, pw12i0, pw12r0, pxCm10i0, pxCm10i1, pxCm10r0,
      pxCm10r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_5`. -/
@[tmio M, powerlib_domain] private theorem ima31u5c2 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u5i2 e s ν =
      -(pw12r0 e s ν * pxCm10i2 e s ν) - pw12i0 e s ν * pxCm10r2 e s ν) := by
  simp only [fS4, pma31u5i2, pw12i0, pw12r0, pxCm10i2, pxCm10r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_5`. -/
@[tmio M, powerlib_domain] private theorem ima31u5c3 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u5i3 e s ν =
      -(pw10r0 e s ν * pxCm10i1 e s ν) - pw10i0 e s ν * pxCm10r1 e s ν) := by
  simp only [fS4, pma31u5i3, pw10i0, pw10r0, pxCm10i1, pxCm10r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_5`. -/
@[tmio M, powerlib_domain] private theorem ima31u5c4 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u5i4 e s ν =
      -(pw10r0 e s ν * pxCm10i2 e s ν) - pw10i0 e s ν * pxCm10r2 e s ν) := by
  simp only [fS4, pma31u5i4, pw10i0, pw10r0, pxCm10i2, pxCm10r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_5`. -/
@[tmio M, powerlib_domain] private theorem ima31u5c5 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u5r0 e s ν =
      -(pw12r0 e s ν * pxCm10r0 e s ν) + pw12i0 e s ν * pxCm10i0 e s ν) := by
  simp only [fS4, pma31u5r0, pw12i0, pw12r0, pxCm10i0, pxCm10r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_5`. -/
@[tmio M, powerlib_domain] private theorem ima31u5c6 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u5r1 e s ν =
      -(pw12r0 e s ν * pxCm10r1 e s ν) - pw10r0 e s ν * pxCm10r0 e s ν
      + pw12i0 e s ν * pxCm10i1 e s ν + pw10i0 e s ν * pxCm10i0 e s ν) := by
  simp only [fS4, pma31u5r1, pw10i0, pw10r0, pw12i0, pw12r0, pxCm10i0, pxCm10i1, pxCm10r0,
      pxCm10r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_5`. -/
@[tmio M, powerlib_domain] private theorem ima31u5c7 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u5r2 e s ν =
      -(pw12r0 e s ν * pxCm10r2 e s ν) + pw12i0 e s ν * pxCm10i2 e s ν) := by
  simp only [fS4, pma31u5r2, pw12i0, pw12r0, pxCm10i2, pxCm10r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_5`. -/
@[tmio M, powerlib_domain] private theorem ima31u5c8 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u5r3 e s ν =
      -(pw10r0 e s ν * pxCm10r1 e s ν) + pw10i0 e s ν * pxCm10i1 e s ν) := by
  simp only [fS4, pma31u5r3, pw10i0, pw10r0, pxCm10i1, pxCm10r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_5`. -/
@[tmio M, powerlib_domain] private theorem ima31u5c9 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u5r4 e s ν =
      -(pw10r0 e s ν * pxCm10r2 e s ν) + pw10i0 e s ν * pxCm10i2 e s ν) := by
  simp only [fS4, pma31u5r4, pw10i0, pw10r0, pxCm10i2, pxCm10r2]; ring
/-- The real part of the step `ma31_5`. -/
@[tmio M, powerlib_domain] private theorem ama31u5r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_5R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2 * (fS4 s ν)) =
      qXfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qXfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u5c5_0 := ima31u5c5 e s ν
  have hima31u5c6_0 := ima31u5c6 e s ν
  have hima31u5c7_0 := ima31u5c7 e s ν
  have hima31u5c8_0 := ima31u5c8 e s ν
  have hima31u5c9_0 := ima31u5c9 e s ν
  simp only [qXfI, qXfR, qma31_5R, qxCm10I, qxCm10R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u5c5_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hima31u5c6_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hima31u5c7_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u5c8_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hima31u5c9_0
/-- The imaginary part of the step `ma31_5`. -/
@[tmio M, powerlib_domain] private theorem ama31u5i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_5I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2 * (fS4 s ν)) =
      qXfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qXfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u5c0_0 := ima31u5c0 e s ν
  have hima31u5c1_0 := ima31u5c1 e s ν
  have hima31u5c2_0 := ima31u5c2 e s ν
  have hima31u5c3_0 := ima31u5c3 e s ν
  have hima31u5c4_0 := ima31u5c4 e s ν
  simp only [qXfI, qXfR, qma31_5I, qxCm10I, qxCm10R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u5c0_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hima31u5c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hima31u5c2_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u5c3_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hima31u5c4_0
/-- The closed form of the step `ma31_5` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma31u5 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_Xf x_xCm10 : ℂ) (hX : X = (1/2:ℂ) * x_Xf * x_xCm10) (h_Xf : x_Xf * ((qXfD w c e s ν : ℝ) : ℂ)
    = ((qXfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qXfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_xCm10 : x_xCm10 * ((qxCm10D w c e s ν : ℝ) : ℂ) = ((qxCm10R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxCm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma31_5D w c e s ν : ℝ) : ℂ) = ((qma31_5R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma31_5I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : ((2:ℂ) * ((fS4 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (2 * (fS4 s ν) : ℝ) ≠ 0 := mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0)) (fS4_ne s hν)
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama31u5r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama31u5i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma31_5D w c e s ν * (2 * (fS4 s ν)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qXfD w c e s ν *
      qxCm10D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qXfD, qma31_5D, qxCm10D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * x_Xf * x_xCm10) * hD0 + ((1:ℂ) * x_xCm10 * ((qxCm10D w c e s ν :
      ℝ) : ℂ)) * h_Xf + ((1:ℂ) * (((qXfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qXfI w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xCm10 - hr - I * hi + ((1:ℂ) * ((qXfI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxCm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u6i0 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (7:ℕ) * s ^ (4:ℕ)) - 6 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 12 * e ^ (7:ℕ) * ν ^ (4:ℕ) - 4 * e ^ (6:ℕ) * s ^ (5:ℕ) + 9 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ)
  + 25 * e ^ (6:ℕ) * s * ν ^ (4:ℕ) - 2 * e ^ (5:ℕ) * s ^ (6:ℕ)
  + 44 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) + 110 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  + 48 * e ^ (5:ℕ) * ν ^ (6:ℕ) + 34 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 76 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 50 * e ^ (4:ℕ) * s * ν ^ (6:ℕ)
  + 5 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ) + 22 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 49 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) + 24 * e ^ (3:ℕ) * ν ^ (8:ℕ)
  + 26 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 35 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 11 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) + 7 * e * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 24 * e * s ^ (4:ℕ) * ν ^ (6:ℕ) - 67 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 36 * e * ν ^ (10:ℕ)
  - 12 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 32 * s ^ (3:ℕ) * ν ^ (8:ℕ) - 36 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u6i1 (e s ν : ℝ) : ℝ :=
  -(e ^ (5:ℕ) * s ^ (4:ℕ)) - 3 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) - 6 * e ^ (5:ℕ) * ν ^ (4:ℕ)
  - e ^ (4:ℕ) * s ^ (5:ℕ) + 6 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) + 15 * e ^ (4:ℕ) * s * ν ^ (4:ℕ)
  + 10 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) + 24 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  + 6 * e ^ (3:ℕ) * ν ^ (6:ℕ) + e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 12 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 27 * e ^ (2:ℕ) * s * ν ^ (6:ℕ)
  + 11 * e * s ^ (4:ℕ) * ν ^ (4:ℕ) + 27 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) + 12 * e * ν ^ (8:ℕ)
  + 2 * s ^ (5:ℕ) * ν ^ (4:ℕ) + 6 * s ^ (3:ℕ) * ν ^ (6:ℕ) + 12 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u6i2 (e s ν : ℝ) : ℝ :=
  e ^ (4:ℕ) * s ^ (4:ℕ) + 3 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) + 6 * e ^ (4:ℕ) * ν ^ (4:ℕ)
  + e ^ (3:ℕ) * s ^ (5:ℕ) - 7 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) - 20 * e ^ (3:ℕ) * s * ν ^ (4:ℕ)
  - 5 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) - 11 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  - 10 * e ^ (2:ℕ) * ν ^ (6:ℕ) + e * s ^ (5:ℕ) * ν ^ (2:ℕ) - 7 * e * s ^ (3:ℕ) * ν ^ (4:ℕ)
  - 20 * e * s * ν ^ (6:ℕ) - 6 * s ^ (4:ℕ) * ν ^ (4:ℕ) - 14 * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 16 * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u6r0 (e s ν : ℝ) : ℝ :=
  -(6 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν) - 14 * e ^ (7:ℕ) * s * ν ^ (3:ℕ)
  - 19 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν - 49 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  - 42 * e ^ (6:ℕ) * ν ^ (5:ℕ) - 20 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν
  - 32 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) - 28 * e ^ (5:ℕ) * s * ν ^ (5:ℕ)
  - 7 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν + 22 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 61 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 24 * e ^ (4:ℕ) * ν ^ (7:ℕ)
  + 14 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) + 44 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  + 22 * e ^ (3:ℕ) * s * ν ^ (7:ℕ) - 5 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 29 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 80 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 66 * e ^ (2:ℕ) * ν ^ (9:ℕ) + 34 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) + 70 * e * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 36 * e * s * ν ^ (9:ℕ) + 2 * s ^ (6:ℕ) * ν ^ (5:ℕ) - 12 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 30 * s ^ (2:ℕ) * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u6r1 (e s ν : ℝ) : ℝ :=
  -(3 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν) - 7 * e ^ (5:ℕ) * s * ν ^ (3:ℕ) - 6 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν
  - 16 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) - 18 * e ^ (4:ℕ) * ν ^ (5:ℕ)
  - 3 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν - 6 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 11 * e ^ (3:ℕ) * s * ν ^ (5:ℕ) - 2 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 18 * e ^ (2:ℕ) * ν ^ (7:ℕ) - 3 * e * s ^ (5:ℕ) * ν ^ (3:ℕ) - 3 * e * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 4 * e * s * ν ^ (7:ℕ) + 6 * s ^ (4:ℕ) * ν ^ (5:ℕ) + 14 * s ^ (2:ℕ) * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u6r2 (e s ν : ℝ) : ℝ :=
  3 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν + 7 * e ^ (4:ℕ) * s * ν ^ (3:ℕ) + 5 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν
  + 13 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) + 20 * e ^ (3:ℕ) * ν ^ (5:ℕ)
  + 2 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν + e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 5 * e ^ (2:ℕ) * s * ν ^ (5:ℕ) + 5 * e * s ^ (4:ℕ) * ν ^ (3:ℕ) + 13 * e * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 20 * e * ν ^ (7:ℕ) + 2 * s ^ (5:ℕ) * ν ^ (3:ℕ) - 2 * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 12 * s * ν ^ (7:ℕ)
/-- Real part of the numerator of `ma31_6`. -/
def qma31_6R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u6r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u6r1 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u6r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma31_6`. -/
def qma31_6I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u6i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u6i1 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u6i2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
/-- Denominator of `ma31_6`. -/
def qma31_6D (_w _c _e s ν : ℝ) : ℝ := 216 * ν ^ (7:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_6`. -/
@[tmio M, powerlib_domain] private theorem ima31u6c0 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u6i0 e s ν =
      -(pw10r0 e s ν * pxCm12i0 e s ν) - pw10i0 e s ν * pxCm12r0 e s ν) := by
  simp only [fS4, pma31u6i0, pw10i0, pw10r0, pxCm12i0, pxCm12r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_6`. -/
@[tmio M, powerlib_domain] private theorem ima31u6c1 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u6i1 e s ν =
      -(pw10r0 e s ν * pxCm12i1 e s ν) - pw10i0 e s ν * pxCm12r1 e s ν) := by
  simp only [fS4, pma31u6i1, pw10i0, pw10r0, pxCm12i1, pxCm12r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_6`. -/
@[tmio M, powerlib_domain] private theorem ima31u6c2 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u6i2 e s ν =
      -(pw10r0 e s ν * pxCm12i2 e s ν) - pw10i0 e s ν * pxCm12r2 e s ν) := by
  simp only [fS4, pma31u6i2, pw10i0, pw10r0, pxCm12i2, pxCm12r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_6`. -/
@[tmio M, powerlib_domain] private theorem ima31u6c3 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u6r0 e s ν =
      -(pw10r0 e s ν * pxCm12r0 e s ν) + pw10i0 e s ν * pxCm12i0 e s ν) := by
  simp only [fS4, pma31u6r0, pw10i0, pw10r0, pxCm12i0, pxCm12r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_6`. -/
@[tmio M, powerlib_domain] private theorem ima31u6c4 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u6r1 e s ν =
      -(pw10r0 e s ν * pxCm12r1 e s ν) + pw10i0 e s ν * pxCm12i1 e s ν) := by
  simp only [fS4, pma31u6r1, pw10i0, pw10r0, pxCm12i1, pxCm12r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_6`. -/
@[tmio M, powerlib_domain] private theorem ima31u6c5 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u6r2 e s ν =
      -(pw10r0 e s ν * pxCm12r2 e s ν) + pw10i0 e s ν * pxCm12i2 e s ν) := by
  simp only [fS4, pma31u6r2, pw10i0, pw10r0, pxCm12i2, pxCm12r2]; ring
/-- The real part of the step `ma31_6`. -/
@[tmio M, powerlib_domain] private theorem ama31u6r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_6R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2 * c * (fS4 s ν)) =
      qYfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qYfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u6c3_0 := ima31u6c3 e s ν
  have hima31u6c4_0 := ima31u6c4 e s ν
  have hima31u6c5_0 := ima31u6c5 e s ν
  simp only [qYfI, qYfR, qma31_6R, qxCm12I, qxCm12R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * c * hima31u6c3_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * c * hima31u6c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * c * hima31u6c5_0
/-- The imaginary part of the step `ma31_6`. -/
@[tmio M, powerlib_domain] private theorem ama31u6i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_6I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2 * c * (fS4 s ν)) =
      qYfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qYfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u6c0_0 := ima31u6c0 e s ν
  have hima31u6c1_0 := ima31u6c1 e s ν
  have hima31u6c2_0 := ima31u6c2 e s ν
  simp only [qYfI, qYfR, qma31_6I, qxCm12I, qxCm12R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * c * hima31u6c0_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * c * hima31u6c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * c * hima31u6c2_0
/-- The closed form of the step `ma31_6` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma31u6 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hc : c ≠ 0) (hν :
    ν ≠ 0) (X x_Yf x_xCm12 : ℂ) (hX : X = (1/2:ℂ) * x_Yf * x_xCm12) (h_Yf : x_Yf * ((qYfD w c e s
    ν : ℝ) : ℂ) = ((qYfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qYfI w c e s ν α β γ α₂ β₂
    γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xCm12 : x_xCm12 * ((qxCm12D w c e s ν : ℝ) : ℂ) = ((qxCm12R w c e s
    ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxCm12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma31_6D w c e s ν : ℝ) : ℂ) = ((qma31_6R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma31_6I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : ((2:ℂ) * ((c : ℝ) : ℂ) * ((fS4 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (2 * c * (fS4 s ν) : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0))
        (hc)) (fS4_ne s hν)
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama31u6r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama31u6i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma31_6D w c e s ν * (2 * c * (fS4 s ν)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qYfD w c e s ν *
      qxCm12D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qYfD, qma31_6D, qxCm12D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * x_Yf * x_xCm12) * hD0 + ((1:ℂ) * x_xCm12 * ((qxCm12D w c e s ν :
      ℝ) : ℂ)) * h_Yf + ((1:ℂ) * (((qYfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qYfI w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xCm12 - hr - I * hi + ((1:ℂ) * ((qYfI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxCm12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u7i0 (e s ν : ℝ) : ℝ :=
  2 * e ^ (7:ℕ) * s ^ (3:ℕ) + 10 * e ^ (7:ℕ) * s * ν ^ (2:ℕ) + 4 * e ^ (6:ℕ) * s ^ (4:ℕ)
  + 28 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) - 8 * e ^ (6:ℕ) * ν ^ (4:ℕ) + 2 * e ^ (5:ℕ) * s ^ (5:ℕ)
  + 24 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) - 42 * e ^ (5:ℕ) * s * ν ^ (4:ℕ)
  + 10 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) - 46 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  + 16 * e ^ (4:ℕ) * ν ^ (6:ℕ) + 4 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 14 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 10 * e ^ (3:ℕ) * s * ν ^ (6:ℕ)
  - 56 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) + 24 * e ^ (2:ℕ) * ν ^ (8:ℕ)
  + 2 * e * s ^ (5:ℕ) * ν ^ (4:ℕ) - 36 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) + 42 * e * s * ν ^ (8:ℕ)
  - 6 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 18 * s ^ (2:ℕ) * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u7i1 (e s ν : ℝ) : ℝ :=
  2 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) + 10 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  + 2 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ) + 18 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ)
  - 8 * e ^ (3:ℕ) * s * ν ^ (6:ℕ) + 4 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 44 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) + 2 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 30 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) + 24 * e * s * ν ^ (8:ℕ) - 6 * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 18 * s ^ (2:ℕ) * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u7i2 (e s ν : ℝ) : ℝ :=
  3 * e ^ (5:ℕ) * s ^ (3:ℕ) + 15 * e ^ (5:ℕ) * s * ν ^ (2:ℕ) + 3 * e ^ (4:ℕ) * s ^ (4:ℕ)
  + 27 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) - 12 * e ^ (4:ℕ) * ν ^ (4:ℕ)
  + 10 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) - 46 * e ^ (3:ℕ) * s * ν ^ (4:ℕ)
  + 4 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) - 24 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  + 20 * e ^ (2:ℕ) * ν ^ (6:ℕ) - e * s ^ (3:ℕ) * ν ^ (4:ℕ) + 11 * e * s * ν ^ (6:ℕ)
  + s ^ (4:ℕ) * ν ^ (4:ℕ) - 3 * s ^ (2:ℕ) * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u7i3 (e s ν : ℝ) : ℝ :=
  e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) + 5 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  + 4 * e * s ^ (3:ℕ) * ν ^ (4:ℕ) - 4 * e * s * ν ^ (6:ℕ) + s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 3 * s ^ (2:ℕ) * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u7i4 (e s ν : ℝ) : ℝ :=
  -(e ^ (4:ℕ) * s ^ (3:ℕ)) - 5 * e ^ (4:ℕ) * s * ν ^ (2:ℕ) - e ^ (3:ℕ) * s ^ (4:ℕ)
  - 9 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) + 4 * e ^ (3:ℕ) * ν ^ (4:ℕ)
  - 6 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) + 2 * e ^ (2:ℕ) * s * ν ^ (4:ℕ)
  - e * s ^ (4:ℕ) * ν ^ (2:ℕ) - e * s ^ (2:ℕ) * ν ^ (4:ℕ) + 4 * e * ν ^ (6:ℕ)
  - s ^ (3:ℕ) * ν ^ (4:ℕ) + 3 * s * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u7i5 (e s ν : ℝ) : ℝ :=
  e ^ (3:ℕ) * s ^ (3:ℕ) + 5 * e ^ (3:ℕ) * s * ν ^ (2:ℕ) + 4 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 4 * e ^ (2:ℕ) * ν ^ (4:ℕ) + e * s ^ (3:ℕ) * ν ^ (2:ℕ) - 3 * e * s * ν ^ (4:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u7r0 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν) + 6 * e ^ (7:ℕ) * ν ^ (3:ℕ) - 4 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν
  + 28 * e ^ (6:ℕ) * s * ν ^ (3:ℕ) - 2 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν
  + 48 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) - 14 * e ^ (5:ℕ) * ν ^ (5:ℕ)
  + 30 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) - 42 * e ^ (4:ℕ) * s * ν ^ (5:ℕ)
  + 4 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) - 18 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 14 * e ^ (3:ℕ) * ν ^ (7:ℕ) + 16 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 64 * e ^ (2:ℕ) * s * ν ^ (7:ℕ) + 6 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 68 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) + 6 * e * ν ^ (9:ℕ) - 18 * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 6 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u7r1 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)) + 6 * e ^ (4:ℕ) * s * ν ^ (5:ℕ)
  - 2 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) + 22 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 28 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 20 * e ^ (2:ℕ) * s * ν ^ (7:ℕ)
  + 6 * e * s ^ (4:ℕ) * ν ^ (5:ℕ) - 50 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) - 18 * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 6 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u7r2 (e s ν : ℝ) : ℝ :=
  -(3 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν) + 9 * e ^ (5:ℕ) * ν ^ (3:ℕ) - 3 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν
  + 33 * e ^ (4:ℕ) * s * ν ^ (3:ℕ) + 38 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  - 18 * e ^ (3:ℕ) * ν ^ (5:ℕ) + 8 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 40 * e ^ (2:ℕ) * s * ν ^ (5:ℕ) - 7 * e * s ^ (2:ℕ) * ν ^ (5:ℕ) + 5 * e * ν ^ (7:ℕ)
  + 3 * s ^ (3:ℕ) * ν ^ (5:ℕ) - s * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u7r3 (e s ν : ℝ) : ℝ :=
  -(e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)) + 3 * e ^ (2:ℕ) * s * ν ^ (5:ℕ)
  + 8 * e * s ^ (2:ℕ) * ν ^ (5:ℕ) + 3 * s ^ (3:ℕ) * ν ^ (5:ℕ) - s * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u7r4 (e s ν : ℝ) : ℝ :=
  e ^ (4:ℕ) * s ^ (2:ℕ) * ν - 3 * e ^ (4:ℕ) * ν ^ (3:ℕ) + e ^ (3:ℕ) * s ^ (3:ℕ) * ν
  - 11 * e ^ (3:ℕ) * s * ν ^ (3:ℕ) - 10 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  - 2 * e ^ (2:ℕ) * ν ^ (5:ℕ) - 3 * e * s ^ (3:ℕ) * ν ^ (3:ℕ) - 7 * e * s * ν ^ (5:ℕ)
  - 3 * s ^ (2:ℕ) * ν ^ (5:ℕ) + ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u7r5 (e s ν : ℝ) : ℝ :=
  -(e ^ (3:ℕ) * s ^ (2:ℕ) * ν) + 3 * e ^ (3:ℕ) * ν ^ (3:ℕ) + 8 * e ^ (2:ℕ) * s * ν ^ (3:ℕ)
  + 3 * e * s ^ (2:ℕ) * ν ^ (3:ℕ) - e * ν ^ (5:ℕ)
/-- Real part of the numerator of `ma31_7`. -/
def qma31_7R (w c e s ν α β γ α₂ β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u7r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u7r1 e s ν * w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ)
  + pma31u7r2 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u7r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ)
  + pma31u7r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pma31u7r5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pxC10r0 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma31_7`. -/
def qma31_7I (w c e s ν α β γ α₂ β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u7i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u7i1 e s ν * w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ)
  + pma31u7i2 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u7i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ)
  + pma31u7i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pma31u7i5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pxC10i0 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
/-- Denominator of `ma31_7`. -/
def qma31_7D (_w _c _e s ν : ℝ) : ℝ := 144 * ν ^ (7:ℕ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_7`. -/
@[tmio M, powerlib_domain] private theorem ima31u7c0 (e s ν : ℝ) :
    (pma31u7i0 e s ν =
      -(pw02r0 e s ν * pxC10i0 e s ν)) := by
  simp only [pma31u7i0, pw02r0, pxC10i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_7`. -/
@[tmio M, powerlib_domain] private theorem ima31u7c1 (e s ν : ℝ) :
    (pma31u7i1 e s ν =
      pXcr1 e s ν * pxC10i0 e s ν) := by
  simp only [pXcr1, pma31u7i1, pxC10i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_7`. -/
@[tmio M, powerlib_domain] private theorem ima31u7c2 (e s ν : ℝ) :
    (pma31u7i2 e s ν =
      pXcu0r1 e s ν * pxC10i0 e s ν) := by
  simp only [pXcu0r1, pma31u7i2, pxC10i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_7`. -/
@[tmio M, powerlib_domain] private theorem ima31u7c3 (e s ν : ℝ) :
    (pma31u7i3 e s ν =
      pXcr3 e s ν * pxC10i0 e s ν) := by
  simp only [pXcr3, pma31u7i3, pxC10i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_7`. -/
@[tmio M, powerlib_domain] private theorem ima31u7c4 (e s ν : ℝ) :
    (pma31u7i4 e s ν =
      -(pw02r2 e s ν * pxC10i0 e s ν)) := by
  simp only [pma31u7i4, pw02r2, pxC10i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_7`. -/
@[tmio M, powerlib_domain] private theorem ima31u7c5 (e s ν : ℝ) :
    (pma31u7i5 e s ν =
      pr0r0 e s ν * pxC10i0 e s ν) := by
  simp only [pma31u7i5, pr0r0, pxC10i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_7`. -/
@[tmio M, powerlib_domain] private theorem ima31u7c6 (e s ν : ℝ) :
    (pxC10i0 e s ν =
      pl1r0 e s ν * pxC10i0 e s ν) := by
  simp only [pl1r0, pxC10i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_7`. -/
@[tmio M, powerlib_domain] private theorem ima31u7c7 (e s ν : ℝ) :
    (pma31u7r0 e s ν =
      -(pw02r0 e s ν * pxC10r0 e s ν)) := by
  simp only [pma31u7r0, pw02r0, pxC10r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_7`. -/
@[tmio M, powerlib_domain] private theorem ima31u7c8 (e s ν : ℝ) :
    (pma31u7r1 e s ν =
      pXcr1 e s ν * pxC10r0 e s ν) := by
  simp only [pXcr1, pma31u7r1, pxC10r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_7`. -/
@[tmio M, powerlib_domain] private theorem ima31u7c9 (e s ν : ℝ) :
    (pma31u7r2 e s ν =
      pXcu0r1 e s ν * pxC10r0 e s ν) := by
  simp only [pXcu0r1, pma31u7r2, pxC10r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_7`. -/
@[tmio M, powerlib_domain] private theorem ima31u7c10 (e s ν : ℝ) :
    (pma31u7r3 e s ν =
      pXcr3 e s ν * pxC10r0 e s ν) := by
  simp only [pXcr3, pma31u7r3, pxC10r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_7`. -/
@[tmio M, powerlib_domain] private theorem ima31u7c11 (e s ν : ℝ) :
    (pma31u7r4 e s ν =
      -(pw02r2 e s ν * pxC10r0 e s ν)) := by
  simp only [pma31u7r4, pw02r2, pxC10r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_7`. -/
@[tmio M, powerlib_domain] private theorem ima31u7c12 (e s ν : ℝ) :
    (pma31u7r5 e s ν =
      pr0r0 e s ν * pxC10r0 e s ν) := by
  simp only [pma31u7r5, pr0r0, pxC10r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_7`. -/
@[tmio M, powerlib_domain] private theorem ima31u7c13 (e s ν : ℝ) :
    (pxC10r0 e s ν =
      pl1r0 e s ν * pxC10r0 e s ν) := by
  simp only [pl1r0, pxC10r0]; ring
/-- The real part of the step `ma31_7`. -/
@[tmio M, powerlib_domain] private theorem ama31u7r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_7R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qXcR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qXcI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u7c7_0 := ima31u7c7 e s ν
  have hima31u7c8_0 := ima31u7c8 e s ν
  have hima31u7c9_0 := ima31u7c9 e s ν
  have hima31u7c10_0 := ima31u7c10 e s ν
  have hima31u7c11_0 := ima31u7c11 e s ν
  have hima31u7c12_0 := ima31u7c12 e s ν
  have hima31u7c13_0 := ima31u7c13 e s ν
  simp only [qXcI, qXcR, qma31_7R, qxC10I, qxC10R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u7c7_0
    + w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ) * hima31u7c8_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hima31u7c9_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ) * hima31u7c10_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hima31u7c11_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u7c12_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hima31u7c13_0
/-- The imaginary part of the step `ma31_7`. -/
@[tmio M, powerlib_domain] private theorem ama31u7i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_7I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qXcR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qXcI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u7c0_0 := ima31u7c0 e s ν
  have hima31u7c1_0 := ima31u7c1 e s ν
  have hima31u7c2_0 := ima31u7c2 e s ν
  have hima31u7c3_0 := ima31u7c3 e s ν
  have hima31u7c4_0 := ima31u7c4 e s ν
  have hima31u7c5_0 := ima31u7c5 e s ν
  have hima31u7c6_0 := ima31u7c6 e s ν
  simp only [qXcI, qXcR, qma31_7I, qxC10I, qxC10R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u7c0_0
    + w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ) * hima31u7c1_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hima31u7c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ) * hima31u7c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hima31u7c4_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u7c5_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hima31u7c6_0
/-- The closed form of the step `ma31_7` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma31u7 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_Xc x_xC10 :
    ℂ) (hX : X = (1:ℂ) * x_Xc * x_xC10) (h_Xc : x_Xc * ((qXcD w c e s ν : ℝ) : ℂ) = ((qXcR w c e s
    ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qXcI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_xC10 : x_xC10 * ((qxC10D w c e s ν : ℝ) : ℂ) = ((qxC10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) + ((qxC10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma31_7D w c e s ν : ℝ) : ℂ) = ((qma31_7R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma31_7I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama31u7r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama31u7i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma31_7D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qXcD w c e s ν * qxC10D w c e
      s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qXcD, qma31_7D, qxC10D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_Xc * x_xC10) * hD0 + ((1:ℂ) * x_xC10 * ((qxC10D w c e s ν : ℝ) :
      ℂ)) * h_Xc + ((1:ℂ) * (((qXcR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qXcI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xC10 - hr - I * hi + ((1:ℂ) * ((qXcI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxC10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u8i0 (e s ν : ℝ) : ℝ :=
  2 * e ^ (7:ℕ) * s ^ (3:ℕ) + 10 * e ^ (7:ℕ) * s * ν ^ (2:ℕ) + 4 * e ^ (6:ℕ) * s ^ (4:ℕ)
  + 22 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) - 6 * e ^ (6:ℕ) * ν ^ (4:ℕ) + 2 * e ^ (5:ℕ) * s ^ (5:ℕ)
  + 10 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) - 32 * e ^ (5:ℕ) * s * ν ^ (4:ℕ)
  - 20 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 12 * e ^ (4:ℕ) * ν ^ (6:ℕ)
  + 2 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ) + 2 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ)
  - 24 * e ^ (3:ℕ) * s * ν ^ (6:ℕ) - 4 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 42 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) + 18 * e ^ (2:ℕ) * ν ^ (8:ℕ)
  - 6 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) + 18 * e * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u8i1 (e s ν : ℝ) : ℝ :=
  e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) + 5 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  + e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ) + 6 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ)
  - 3 * e ^ (3:ℕ) * s * ν ^ (6:ℕ) + 2 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 2 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) + e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 6 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 3 * e * s * ν ^ (8:ℕ) + s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 3 * s ^ (2:ℕ) * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u8i2 (e s ν : ℝ) : ℝ :=
  e ^ (5:ℕ) * s ^ (3:ℕ) + 5 * e ^ (5:ℕ) * s * ν ^ (2:ℕ) + e ^ (4:ℕ) * s ^ (4:ℕ)
  + 6 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) - 3 * e ^ (4:ℕ) * ν ^ (4:ℕ)
  + 2 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) + 2 * e ^ (3:ℕ) * s * ν ^ (4:ℕ)
  + e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) + 6 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  - 3 * e ^ (2:ℕ) * ν ^ (6:ℕ) + e * s ^ (3:ℕ) * ν ^ (4:ℕ) - 3 * e * s * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u8r0 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν) + 6 * e ^ (7:ℕ) * ν ^ (3:ℕ) - 2 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν
  + 22 * e ^ (6:ℕ) * s * ν ^ (3:ℕ) + 2 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν
  + 30 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) - 12 * e ^ (5:ℕ) * ν ^ (5:ℕ)
  + 2 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν + 8 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 26 * e ^ (4:ℕ) * s * ν ^ (5:ℕ) - 4 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 2 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 18 * e ^ (3:ℕ) * ν ^ (7:ℕ)
  + 2 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) + 10 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 48 * e ^ (2:ℕ) * s * ν ^ (7:ℕ) - 6 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 30 * e * s ^ (2:ℕ) * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u8r1 (e s ν : ℝ) : ℝ :=
  -(e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)) + 3 * e ^ (4:ℕ) * s * ν ^ (5:ℕ)
  + 8 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 4 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 3 * e ^ (2:ℕ) * s * ν ^ (7:ℕ)
  + 8 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) + s ^ (5:ℕ) * ν ^ (5:ℕ) + 5 * s ^ (3:ℕ) * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u8r2 (e s ν : ℝ) : ℝ :=
  -(e ^ (5:ℕ) * s ^ (2:ℕ) * ν) + 3 * e ^ (5:ℕ) * ν ^ (3:ℕ) + 8 * e ^ (4:ℕ) * s * ν ^ (3:ℕ)
  + e ^ (3:ℕ) * s ^ (4:ℕ) * ν + 4 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) + 3 * e ^ (3:ℕ) * ν ^ (5:ℕ)
  + 8 * e ^ (2:ℕ) * s * ν ^ (5:ℕ) + e * s ^ (4:ℕ) * ν ^ (3:ℕ) + 5 * e * s ^ (2:ℕ) * ν ^ (5:ℕ)
/-- Real part of the numerator of `ma31_8`. -/
def qma31_8R (w c e s ν α β γ _α₂ β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u8r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u8r1 e s ν * w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ)
  + pma31u8r2 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pxC12r0 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma31_8`. -/
def qma31_8I (w c e s ν α β γ _α₂ β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u8i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u8i1 e s ν * w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ)
  + pma31u8i2 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pxC12i0 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
/-- Denominator of `ma31_8`. -/
def qma31_8D (_w _c _e s ν : ℝ) : ℝ := 144 * ν ^ (7:ℕ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_8`. -/
@[tmio M, powerlib_domain] private theorem ima31u8c0 (e s ν : ℝ) :
    (pma31u8i0 e s ν =
      -(pw00r0 e s ν * pxC12i0 e s ν)) := by
  simp only [pma31u8i0, pw00r0, pxC12i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_8`. -/
@[tmio M, powerlib_domain] private theorem ima31u8c1 (e s ν : ℝ) :
    (pma31u8i1 e s ν =
      pXcr3 e s ν * pxC12i0 e s ν) := by
  simp only [pXcr3, pma31u8i1, pxC12i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_8`. -/
@[tmio M, powerlib_domain] private theorem ima31u8c2 (e s ν : ℝ) :
    (pma31u8i2 e s ν =
      pr0r0 e s ν * pxC12i0 e s ν) := by
  simp only [pma31u8i2, pr0r0, pxC12i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_8`. -/
@[tmio M, powerlib_domain] private theorem ima31u8c3 (e s ν : ℝ) :
    (pxC12i0 e s ν =
      pl1r0 e s ν * pxC12i0 e s ν) := by
  simp only [pl1r0, pxC12i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_8`. -/
@[tmio M, powerlib_domain] private theorem ima31u8c4 (e s ν : ℝ) :
    (pma31u8r0 e s ν =
      -(pw00r0 e s ν * pxC12r0 e s ν)) := by
  simp only [pma31u8r0, pw00r0, pxC12r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_8`. -/
@[tmio M, powerlib_domain] private theorem ima31u8c5 (e s ν : ℝ) :
    (pma31u8r1 e s ν =
      pXcr3 e s ν * pxC12r0 e s ν) := by
  simp only [pXcr3, pma31u8r1, pxC12r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_8`. -/
@[tmio M, powerlib_domain] private theorem ima31u8c6 (e s ν : ℝ) :
    (pma31u8r2 e s ν =
      pr0r0 e s ν * pxC12r0 e s ν) := by
  simp only [pma31u8r2, pr0r0, pxC12r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_8`. -/
@[tmio M, powerlib_domain] private theorem ima31u8c7 (e s ν : ℝ) :
    (pxC12r0 e s ν =
      pl1r0 e s ν * pxC12r0 e s ν) := by
  simp only [pl1r0, pxC12r0]; ring
/-- The real part of the step `ma31_8`. -/
@[tmio M, powerlib_domain] private theorem ama31u8r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_8R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (c) =
      qYcR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qYcI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u8c4_0 := ima31u8c4 e s ν
  have hima31u8c5_0 := ima31u8c5 e s ν
  have hima31u8c6_0 := ima31u8c6 e s ν
  have hima31u8c7_0 := ima31u8c7 e s ν
  simp only [qYcI, qYcR, qma31_8R, qxC12I, qxC12R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * c * hima31u8c4_0
    + w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ) * c * hima31u8c5_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * c * hima31u8c6_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * c * hima31u8c7_0
/-- The imaginary part of the step `ma31_8`. -/
@[tmio M, powerlib_domain] private theorem ama31u8i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_8I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (c) =
      qYcR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qYcI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u8c0_0 := ima31u8c0 e s ν
  have hima31u8c1_0 := ima31u8c1 e s ν
  have hima31u8c2_0 := ima31u8c2 e s ν
  have hima31u8c3_0 := ima31u8c3 e s ν
  simp only [qYcI, qYcR, qma31_8I, qxC12I, qxC12R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * c * hima31u8c0_0
    + w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ) * c * hima31u8c1_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * c * hima31u8c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * c * hima31u8c3_0
/-- The closed form of the step `ma31_8` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma31u8 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hc : c ≠ 0) (X
    x_Yc x_xC12 : ℂ) (hX : X = (1:ℂ) * x_Yc * x_xC12) (h_Yc : x_Yc * ((qYcD w c e s ν : ℝ) : ℂ) =
    ((qYcR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qYcI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_xC12 : x_xC12 * ((qxC12D w c e s ν : ℝ) : ℂ) = ((qxC12R w c e s ν α β γ α₂ β₂
    γ₂ α₃ k V : ℝ) : ℂ) + ((qxC12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma31_8D w c e s ν : ℝ) : ℂ) = ((qma31_8R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma31_8I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((c : ℝ) : ℂ)) ≠ 0 := by
    have h : (c : ℝ) ≠ 0 := hc
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama31u8r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama31u8i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma31_8D w c e s ν * (c) : ℝ) : ℂ) = (((1:ℝ) * 1 * qYcD w c e s ν * qxC12D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qYcD, qma31_8D, qxC12D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_Yc * x_xC12) * hD0 + ((1:ℂ) * x_xC12 * ((qxC12D w c e s ν : ℝ) :
      ℂ)) * h_Yc + ((1:ℂ) * (((qYcR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qYcI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xC12 - hr - I * hi + ((1:ℂ) * ((qYcI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxC12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u9i0 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (7:ℕ) * s ^ (2:ℕ)) - 12 * e ^ (7:ℕ) * ν ^ (2:ℕ) - 4 * e ^ (6:ℕ) * s ^ (3:ℕ)
  - 19 * e ^ (6:ℕ) * s * ν ^ (2:ℕ) - 2 * e ^ (5:ℕ) * s ^ (4:ℕ)
  - 7 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) - 30 * e ^ (5:ℕ) * ν ^ (4:ℕ)
  - 8 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) - 76 * e ^ (4:ℕ) * s * ν ^ (4:ℕ)
  - 8 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) - 44 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  - 72 * e ^ (3:ℕ) * ν ^ (6:ℕ) - 4 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ)
  - 111 * e ^ (2:ℕ) * s * ν ^ (6:ℕ) - 6 * e * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 39 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) - 54 * e * ν ^ (8:ℕ) - 54 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u9i1 (e s ν : ℝ) : ℝ :=
  -(3 * e ^ (5:ℕ) * s ^ (2:ℕ)) - 18 * e ^ (5:ℕ) * ν ^ (2:ℕ) - 3 * e ^ (4:ℕ) * s ^ (3:ℕ)
  - 13 * e ^ (4:ℕ) * s * ν ^ (2:ℕ) - 6 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 66 * e ^ (3:ℕ) * ν ^ (4:ℕ) - 14 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ)
  - 89 * e ^ (2:ℕ) * s * ν ^ (4:ℕ) + e * s ^ (2:ℕ) * ν ^ (4:ℕ) - 15 * s ^ (3:ℕ) * ν ^ (4:ℕ)
  - 108 * s * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u9i2 (e s ν : ℝ) : ℝ :=
  e ^ (4:ℕ) * s ^ (2:ℕ) + 6 * e ^ (4:ℕ) * ν ^ (2:ℕ) + e ^ (3:ℕ) * s ^ (3:ℕ)
  + 5 * e ^ (3:ℕ) * s * ν ^ (2:ℕ) + 6 * e ^ (2:ℕ) * ν ^ (4:ℕ) + e * s ^ (3:ℕ) * ν ^ (2:ℕ)
  + 5 * e * s * ν ^ (4:ℕ) - s ^ (2:ℕ) * ν ^ (4:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u9i3 (e s ν : ℝ) : ℝ :=
  -(e ^ (3:ℕ) * s ^ (2:ℕ)) - 6 * e ^ (3:ℕ) * ν ^ (2:ℕ) + 2 * e ^ (2:ℕ) * s * ν ^ (2:ℕ)
  - 5 * e * s ^ (2:ℕ) * ν ^ (2:ℕ) - 30 * e * ν ^ (4:ℕ) + 6 * s * ν ^ (4:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u9i4 (e s ν : ℝ) : ℝ :=
  e ^ (2:ℕ) * s ^ (2:ℕ) + 6 * e ^ (2:ℕ) * ν ^ (2:ℕ) + e * s * ν ^ (2:ℕ)
  + 2 * s ^ (2:ℕ) * ν ^ (2:ℕ) + 12 * ν ^ (4:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u9r0 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (7:ℕ) * s * ν) - 9 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν - 30 * e ^ (6:ℕ) * ν ^ (3:ℕ)
  - 12 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν - 65 * e ^ (5:ℕ) * s * ν ^ (3:ℕ)
  - 5 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν - 45 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  - 12 * e ^ (4:ℕ) * ν ^ (5:ℕ) - 24 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 108 * e ^ (3:ℕ) * s * ν ^ (5:ℕ) - 14 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 99 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 18 * e ^ (2:ℕ) * ν ^ (7:ℕ)
  - 12 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) - 45 * e * s * ν ^ (7:ℕ) - 9 * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 63 * s ^ (2:ℕ) * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u9r1 (e s ν : ℝ) : ℝ :=
  -(3 * e ^ (5:ℕ) * s * ν) - 8 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν - 30 * e ^ (4:ℕ) * ν ^ (3:ℕ)
  - 5 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν - 41 * e ^ (3:ℕ) * s * ν ^ (3:ℕ)
  - 9 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) + 30 * e ^ (2:ℕ) * ν ^ (5:ℕ) - e * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 6 * e * s * ν ^ (5:ℕ) + 3 * s ^ (2:ℕ) * ν ^ (5:ℕ) + 108 * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u9r2 (e s ν : ℝ) : ℝ :=
  e ^ (4:ℕ) * s * ν + 2 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν + 6 * e ^ (3:ℕ) * ν ^ (3:ℕ)
  + e ^ (2:ℕ) * s ^ (3:ℕ) * ν + 7 * e ^ (2:ℕ) * s * ν ^ (3:ℕ) + 2 * e * s ^ (2:ℕ) * ν ^ (3:ℕ)
  + 6 * e * ν ^ (5:ℕ) + s ^ (3:ℕ) * ν ^ (3:ℕ) + 6 * s * ν ^ (5:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u9r3 (e s ν : ℝ) : ℝ :=
  -(e ^ (3:ℕ) * s * ν) - 2 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν - 12 * e ^ (2:ℕ) * ν ^ (3:ℕ)
  - 5 * e * s * ν ^ (3:ℕ) - 6 * s ^ (2:ℕ) * ν ^ (3:ℕ) - 36 * ν ^ (5:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u9r4 (e s ν : ℝ) : ℝ :=
  e ^ (2:ℕ) * s * ν - e * s ^ (2:ℕ) * ν - 6 * e * ν ^ (3:ℕ) + 2 * s * ν ^ (3:ℕ)
/-- Real part of the numerator of `ma31_9`. -/
def qma31_9R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u9r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u9r1 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u9r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pma31u9r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u9r4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma31_9`. -/
def qma31_9I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u9i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u9i1 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u9i2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pma31u9i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u9i4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
/-- Denominator of `ma31_9`. -/
def qma31_9D (_w _c _e s ν : ℝ) : ℝ := 432 * ν ^ (7:ℕ) * (fS4 s ν) ^ (2:ℕ) * (fS9 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_9`. -/
@[tmio M, powerlib_domain] private theorem ima31u9c0 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u9i0 e s ν =
      -(pw12r0 e s ν * pxC30i0 e s ν) + pw12i0 e s ν * pxC30r0 e s ν) := by
  simp only [fS4, pma31u9i0, pw12i0, pw12r0, pxC30i0, pxC30r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_9`. -/
@[tmio M, powerlib_domain] private theorem ima31u9c1 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u9i1 e s ν =
      -(pw12r0 e s ν * pxC30i1 e s ν) - pw10r0 e s ν * pxC30i0 e s ν
      + pw12i0 e s ν * pxC30r1 e s ν + pw10i0 e s ν * pxC30r0 e s ν) := by
  simp only [fS4, pma31u9i1, pw10i0, pw10r0, pw12i0, pw12r0, pxC30i0, pxC30i1, pxC30r0, pxC30r1];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_9`. -/
@[tmio M, powerlib_domain] private theorem ima31u9c2 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u9i2 e s ν =
      -(pw12r0 e s ν * pC3yi2 e s ν) + pw12i0 e s ν * pC3yr2 e s ν) := by
  simp only [fS4, pC3yi2, pC3yr2, pma31u9i2, pw12i0, pw12r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_9`. -/
@[tmio M, powerlib_domain] private theorem ima31u9c3 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u9i3 e s ν =
      -(pw10r0 e s ν * pxC30i1 e s ν) + pw10i0 e s ν * pxC30r1 e s ν) := by
  simp only [fS4, pma31u9i3, pw10i0, pw10r0, pxC30i1, pxC30r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_9`. -/
@[tmio M, powerlib_domain] private theorem ima31u9c4 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u9i4 e s ν =
      -(pw10r0 e s ν * pC3yi2 e s ν) + pw10i0 e s ν * pC3yr2 e s ν) := by
  simp only [fS4, pC3yi2, pC3yr2, pma31u9i4, pw10i0, pw10r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_9`. -/
@[tmio M, powerlib_domain] private theorem ima31u9c5 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u9r0 e s ν =
      -(pw12r0 e s ν * pxC30r0 e s ν) - pw12i0 e s ν * pxC30i0 e s ν) := by
  simp only [fS4, pma31u9r0, pw12i0, pw12r0, pxC30i0, pxC30r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_9`. -/
@[tmio M, powerlib_domain] private theorem ima31u9c6 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u9r1 e s ν =
      -(pw12r0 e s ν * pxC30r1 e s ν) - pw10r0 e s ν * pxC30r0 e s ν
      - pw12i0 e s ν * pxC30i1 e s ν - pw10i0 e s ν * pxC30i0 e s ν) := by
  simp only [fS4, pma31u9r1, pw10i0, pw10r0, pw12i0, pw12r0, pxC30i0, pxC30i1, pxC30r0, pxC30r1];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_9`. -/
@[tmio M, powerlib_domain] private theorem ima31u9c7 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u9r2 e s ν =
      -(pw12r0 e s ν * pC3yr2 e s ν) - pw12i0 e s ν * pC3yi2 e s ν) := by
  simp only [fS4, pC3yi2, pC3yr2, pma31u9r2, pw12i0, pw12r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_9`. -/
@[tmio M, powerlib_domain] private theorem ima31u9c8 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u9r3 e s ν =
      -(pw10r0 e s ν * pxC30r1 e s ν) - pw10i0 e s ν * pxC30i1 e s ν) := by
  simp only [fS4, pma31u9r3, pw10i0, pw10r0, pxC30i1, pxC30r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_9`. -/
@[tmio M, powerlib_domain] private theorem ima31u9c9 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u9r4 e s ν =
      -(pw10r0 e s ν * pC3yr2 e s ν) - pw10i0 e s ν * pC3yi2 e s ν) := by
  simp only [fS4, pC3yi2, pC3yr2, pma31u9r4, pw10i0, pw10r0]; ring
/-- The real part of the step `ma31_9`. -/
@[tmio M, powerlib_domain] private theorem ama31u9r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_9R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2 * (fS4 s ν)) =
      qXfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC30R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qXfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u9c5_0 := ima31u9c5 e s ν
  have hima31u9c6_0 := ima31u9c6 e s ν
  have hima31u9c7_0 := ima31u9c7 e s ν
  have hima31u9c8_0 := ima31u9c8 e s ν
  have hima31u9c9_0 := ima31u9c9 e s ν
  simp only [qXfI, qXfR, qma31_9R, qxC30I, qxC30R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u9c5_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hima31u9c6_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hima31u9c7_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u9c8_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hima31u9c9_0
/-- The imaginary part of the step `ma31_9`. -/
@[tmio M, powerlib_domain] private theorem ama31u9i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_9I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2 * (fS4 s ν)) =
      qXfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qXfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC30R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u9c0_0 := ima31u9c0 e s ν
  have hima31u9c1_0 := ima31u9c1 e s ν
  have hima31u9c2_0 := ima31u9c2 e s ν
  have hima31u9c3_0 := ima31u9c3 e s ν
  have hima31u9c4_0 := ima31u9c4 e s ν
  simp only [qXfI, qXfR, qma31_9I, qxC30I, qxC30R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u9c0_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hima31u9c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hima31u9c2_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u9c3_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hima31u9c4_0
/-- The closed form of the step `ma31_9` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma31u9 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_Xf x_xC30 : ℂ) (hX : X = (1/2:ℂ) * star x_Xf * x_xC30) (h_Xf : x_Xf * ((qXfD w c e s ν : ℝ) :
    ℂ) = ((qXfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qXfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) (h_xC30 : x_xC30 * ((qxC30D w c e s ν : ℝ) : ℂ) = ((qxC30R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxC30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma31_9D w c e s ν : ℝ) : ℂ) = ((qma31_9R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma31_9I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : ((2:ℂ) * ((fS4 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (2 * (fS4 s ν) : ℝ) ≠ 0 := mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0)) (fS4_ne s hν)
    exact_mod_cast h
  have hs_Xf := rep_star h_Xf
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama31u9r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama31u9i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma31_9D w c e s ν * (2 * (fS4 s ν)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qXfD w c e s ν *
      qxC30D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qXfD, qma31_9D, qxC30D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * star x_Xf * x_xC30) * hD0 + ((1:ℂ) * x_xC30 * ((qxC30D w c e s ν :
      ℝ) : ℂ)) * hs_Xf + ((1:ℂ) * (((qXfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qXfI w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xC30 - hr - I * hi + ((-1:ℂ) * ((qXfI w c e s ν
      α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxC30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u10i0 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (7:ℕ) * s ^ (2:ℕ)) - 12 * e ^ (7:ℕ) * ν ^ (2:ℕ) - 4 * e ^ (6:ℕ) * s ^ (3:ℕ)
  - 29 * e ^ (6:ℕ) * s * ν ^ (2:ℕ) - 2 * e ^ (5:ℕ) * s ^ (4:ℕ)
  - 22 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) - 8 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ)
  - 26 * e ^ (4:ℕ) * s * ν ^ (4:ℕ) - 3 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 29 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 48 * e ^ (3:ℕ) * ν ^ (6:ℕ)
  - 4 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 39 * e ^ (2:ℕ) * s * ν ^ (6:ℕ)
  - e * s ^ (4:ℕ) * ν ^ (4:ℕ) - 9 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) + 36 * e * ν ^ (8:ℕ)
  + 36 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u10i1 (e s ν : ℝ) : ℝ :=
  -(e ^ (5:ℕ) * s ^ (2:ℕ)) - 6 * e ^ (5:ℕ) * ν ^ (2:ℕ) - e ^ (4:ℕ) * s ^ (3:ℕ)
  - 7 * e ^ (4:ℕ) * s * ν ^ (2:ℕ) - 4 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 18 * e ^ (3:ℕ) * ν ^ (4:ℕ) - 3 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ)
  - 19 * e ^ (2:ℕ) * s * ν ^ (4:ℕ) - 3 * e * s ^ (2:ℕ) * ν ^ (4:ℕ) - 12 * e * ν ^ (6:ℕ)
  - 2 * s ^ (3:ℕ) * ν ^ (4:ℕ) - 12 * s * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u10i2 (e s ν : ℝ) : ℝ :=
  e ^ (4:ℕ) * s ^ (2:ℕ) + 6 * e ^ (4:ℕ) * ν ^ (2:ℕ) + e ^ (3:ℕ) * s ^ (3:ℕ)
  + 10 * e ^ (3:ℕ) * s * ν ^ (2:ℕ) - 5 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 54 * e ^ (2:ℕ) * ν ^ (4:ℕ) - e * s ^ (3:ℕ) * ν ^ (2:ℕ) - 8 * e * s * ν ^ (4:ℕ)
  - 10 * s ^ (2:ℕ) * ν ^ (4:ℕ) - 96 * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u10r0 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (7:ℕ) * s * ν) + e ^ (6:ℕ) * s ^ (2:ℕ) * ν + 30 * e ^ (6:ℕ) * ν ^ (3:ℕ)
  + 8 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν + 60 * e ^ (5:ℕ) * s * ν ^ (3:ℕ) + 5 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν
  + 35 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) + 48 * e ^ (4:ℕ) * ν ^ (5:ℕ)
  + 16 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) + 122 * e ^ (3:ℕ) * s * ν ^ (5:ℕ)
  + 11 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) + 76 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 18 * e ^ (2:ℕ) * ν ^ (7:ℕ) + 8 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) + 60 * e * s * ν ^ (7:ℕ)
  + 6 * s ^ (4:ℕ) * ν ^ (5:ℕ) + 42 * s ^ (2:ℕ) * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u10r1 (e s ν : ℝ) : ℝ :=
  -(e ^ (5:ℕ) * s * ν) + 6 * e ^ (4:ℕ) * ν ^ (3:ℕ) + e ^ (3:ℕ) * s ^ (3:ℕ) * ν
  + 3 * e ^ (3:ℕ) * s * ν ^ (3:ℕ) - 2 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  + 6 * e ^ (2:ℕ) * ν ^ (5:ℕ) + e * s ^ (3:ℕ) * ν ^ (3:ℕ) + 4 * e * s * ν ^ (5:ℕ)
  - 2 * s ^ (2:ℕ) * ν ^ (5:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u10r2 (e s ν : ℝ) : ℝ :=
  e ^ (4:ℕ) * s * ν - 3 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν - 24 * e ^ (3:ℕ) * ν ^ (3:ℕ)
  - 4 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν - 33 * e ^ (2:ℕ) * s * ν ^ (3:ℕ) + e * s ^ (2:ℕ) * ν ^ (3:ℕ)
  + 12 * e * ν ^ (5:ℕ) - 6 * s ^ (3:ℕ) * ν ^ (3:ℕ) - 52 * s * ν ^ (5:ℕ)
/-- Real part of the numerator of `ma31_10`. -/
def qma31_10R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u10r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u10r1 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u10r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma31_10`. -/
def qma31_10I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u10i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u10i1 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u10i2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
/-- Denominator of `ma31_10`. -/
def qma31_10D (_w _c _e s ν : ℝ) : ℝ := 432 * ν ^ (7:ℕ) * (fS4 s ν) ^ (2:ℕ) * (fS9 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_10`. -/
@[tmio M, powerlib_domain] private theorem ima31u10c0 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u10i0 e s ν =
      pw10r0 e s ν * pxC32u2i0 e s ν - pw10i0 e s ν * pxC32u2r0 e s ν) := by
  simp only [fS4, pma31u10i0, pw10i0, pw10r0, pxC32u2i0, pxC32u2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_10`. -/
@[tmio M, powerlib_domain] private theorem ima31u10c1 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u10i1 e s ν =
      pw10r0 e s ν * pxC32u2i1 e s ν - pw10i0 e s ν * pxC32u2r1 e s ν) := by
  simp only [fS4, pma31u10i1, pw10i0, pw10r0, pxC32u2i1, pxC32u2r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_10`. -/
@[tmio M, powerlib_domain] private theorem ima31u10c2 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u10i2 e s ν =
      -(pw10r0 e s ν * pxC32i2 e s ν) + pw10i0 e s ν * pxC32r2 e s ν) := by
  simp only [fS4, pma31u10i2, pw10i0, pw10r0, pxC32i2, pxC32r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_10`. -/
@[tmio M, powerlib_domain] private theorem ima31u10c3 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u10r0 e s ν =
      pw10r0 e s ν * pxC32u2r0 e s ν + pw10i0 e s ν * pxC32u2i0 e s ν) := by
  simp only [fS4, pma31u10r0, pw10i0, pw10r0, pxC32u2i0, pxC32u2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_10`. -/
@[tmio M, powerlib_domain] private theorem ima31u10c4 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u10r1 e s ν =
      pw10r0 e s ν * pxC32u2r1 e s ν + pw10i0 e s ν * pxC32u2i1 e s ν) := by
  simp only [fS4, pma31u10r1, pw10i0, pw10r0, pxC32u2i1, pxC32u2r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_10`. -/
@[tmio M, powerlib_domain] private theorem ima31u10c5 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma31u10r2 e s ν =
      -(pw10r0 e s ν * pxC32r2 e s ν) - pw10i0 e s ν * pxC32i2 e s ν) := by
  simp only [fS4, pma31u10r2, pw10i0, pw10r0, pxC32i2, pxC32r2]; ring
/-- The real part of the step `ma31_10`. -/
@[tmio M, powerlib_domain] private theorem ama31u10r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2 * c * (fS4 s ν)) =
      qYfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qYfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u10c3_0 := ima31u10c3 e s ν
  have hima31u10c4_0 := ima31u10c4 e s ν
  have hima31u10c5_0 := ima31u10c5 e s ν
  simp only [qYfI, qYfR, qma31_10R, qxC32I, qxC32R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * c * hima31u10c3_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * c * hima31u10c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * c * hima31u10c5_0
/-- The imaginary part of the step `ma31_10`. -/
@[tmio M, powerlib_domain] private theorem ama31u10i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2 * c * (fS4 s ν)) =
      qYfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qYfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u10c0_0 := ima31u10c0 e s ν
  have hima31u10c1_0 := ima31u10c1 e s ν
  have hima31u10c2_0 := ima31u10c2 e s ν
  simp only [qYfI, qYfR, qma31_10I, qxC32I, qxC32R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * c * hima31u10c0_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * c * hima31u10c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * c * hima31u10c2_0
/-- The closed form of the step `ma31_10` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma31u10 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hc : c ≠ 0)
    (hν : ν ≠ 0) (X x_Yf x_xC32 : ℂ) (hX : X = (1/2:ℂ) * star x_Yf * x_xC32) (h_Yf : x_Yf * ((qYfD
    w c e s ν : ℝ) : ℂ) = ((qYfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qYfI w c e s ν α β γ
    α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xC32 : x_xC32 * ((qxC32D w c e s ν : ℝ) : ℂ) = ((qxC32R w c e
    s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxC32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma31_10D w c e s ν : ℝ) : ℂ) = ((qma31_10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma31_10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : ((2:ℂ) * ((c : ℝ) : ℂ) * ((fS4 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (2 * c * (fS4 s ν) : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0))
        (hc)) (fS4_ne s hν)
    exact_mod_cast h
  have hs_Yf := rep_star h_Yf
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama31u10r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama31u10i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma31_10D w c e s ν * (2 * c * (fS4 s ν)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qYfD w c e s ν *
      qxC32D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qYfD, qma31_10D, qxC32D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * star x_Yf * x_xC32) * hD0 + ((1:ℂ) * x_xC32 * ((qxC32D w c e s ν :
      ℝ) : ℂ)) * hs_Yf + ((1:ℂ) * (((qYfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qYfI w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xC32 - hr - I * hi + ((-1:ℂ) * ((qYfI w c e s ν
      α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxC32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u11i0 (e s ν : ℝ) : ℝ :=
  4 * e ^ (6:ℕ) * ν + 12 * e ^ (5:ℕ) * s * ν + 12 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν
  - 8 * e ^ (4:ℕ) * ν ^ (3:ℕ) + 4 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν - 12 * e ^ (3:ℕ) * s * ν ^ (3:ℕ)
  - 12 * e ^ (2:ℕ) * ν ^ (5:ℕ) + 4 * e * s ^ (3:ℕ) * ν ^ (3:ℕ) - 24 * e * s * ν ^ (5:ℕ)
  - 12 * s ^ (2:ℕ) * ν ^ (5:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u11i1 (e s ν : ℝ) : ℝ :=
  4 * e ^ (3:ℕ) * s * ν ^ (3:ℕ) + 8 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  + 4 * e * s ^ (3:ℕ) * ν ^ (3:ℕ) - 12 * e * s * ν ^ (5:ℕ) - 12 * s ^ (2:ℕ) * ν ^ (5:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u11i2 (e s ν : ℝ) : ℝ :=
  6 * e ^ (4:ℕ) * ν + 12 * e ^ (3:ℕ) * s * ν + 6 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν
  - 10 * e ^ (2:ℕ) * ν ^ (3:ℕ) - 8 * e * s * ν ^ (3:ℕ) + 2 * s ^ (2:ℕ) * ν ^ (3:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u11i3 (e s ν : ℝ) : ℝ :=
  2 * e * s * ν ^ (3:ℕ) + 2 * s ^ (2:ℕ) * ν ^ (3:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u11i4 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (3:ℕ) * ν) - 4 * e ^ (2:ℕ) * s * ν - 2 * e * s ^ (2:ℕ) * ν - 2 * e * ν ^ (3:ℕ)
  - 2 * s * ν ^ (3:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u11i5 (e s ν : ℝ) : ℝ :=
  2 * e ^ (2:ℕ) * ν + 2 * e * s * ν
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u11i6 (e s ν : ℝ) : ℝ :=
  -(2 * e * ν) - 2 * s * ν
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u11r0 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (7:ℕ)) - 12 * e ^ (6:ℕ) * s - 12 * e ^ (5:ℕ) * s ^ (2:ℕ) + 8 * e ^ (5:ℕ) * ν ^ (2:ℕ)
  - 4 * e ^ (4:ℕ) * s ^ (3:ℕ) + 12 * e ^ (4:ℕ) * s * ν ^ (2:ℕ) + 12 * e ^ (3:ℕ) * ν ^ (4:ℕ)
  - 4 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) + 24 * e ^ (2:ℕ) * s * ν ^ (4:ℕ)
  + 12 * e * s ^ (2:ℕ) * ν ^ (4:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u11r1 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (4:ℕ) * s * ν ^ (2:ℕ)) - 8 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 4 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) + 12 * e ^ (2:ℕ) * s * ν ^ (4:ℕ)
  + 12 * e * s ^ (2:ℕ) * ν ^ (4:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u11r2 (e s ν : ℝ) : ℝ :=
  -(6 * e ^ (5:ℕ)) - 12 * e ^ (4:ℕ) * s - 6 * e ^ (3:ℕ) * s ^ (2:ℕ) + 10 * e ^ (3:ℕ) * ν ^ (2:ℕ)
  + 8 * e ^ (2:ℕ) * s * ν ^ (2:ℕ) - 2 * e * s ^ (2:ℕ) * ν ^ (2:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u11r3 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (2:ℕ) * s * ν ^ (2:ℕ)) - 2 * e * s ^ (2:ℕ) * ν ^ (2:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u11r4 (e s ν : ℝ) : ℝ :=
  2 * e ^ (4:ℕ) + 4 * e ^ (3:ℕ) * s + 2 * e ^ (2:ℕ) * s ^ (2:ℕ) + 2 * e ^ (2:ℕ) * ν ^ (2:ℕ)
  + 2 * e * s * ν ^ (2:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u11r5 (e s _ν : ℝ) : ℝ :=
  -(2 * e ^ (3:ℕ)) - 2 * e ^ (2:ℕ) * s
/-- Real part of the numerator of `ma31_11`. -/
def qma31_11R (w c e s ν α β γ α₂ β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u11r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u11r1 e s ν * w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ)
  + pma31u11r2 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u11r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ)
  + pma31u11r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pma31u11r5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  - pv00r1 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma31_11`. -/
def qma31_11I (w c e s ν α β γ α₂ β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u11i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u11i1 e s ν * w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ)
  + pma31u11i2 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u11i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ)
  + pma31u11i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pma31u11i5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u11i6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
/-- Denominator of `ma31_11`. -/
def qma31_11D (_w _c _e s ν : ℝ) : ℝ := 27 * ν ^ (6:ℕ) * s * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_11`. -/
@[tmio M, powerlib_domain] private theorem ima31u11c0 (e s ν : ℝ) :
    (pma31u11i0 e s ν =
      pv02r0 e s ν * pu1r0 e s ν) := by
  simp only [pma31u11i0, pu1r0, pv02r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_11`. -/
@[tmio M, powerlib_domain] private theorem ima31u11c1 (e s ν : ℝ) :
    (pma31u11i1 e s ν =
      -(pX3cr1 e s ν * pu1r0 e s ν)) := by
  simp only [pX3cr1, pma31u11i1, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_11`. -/
@[tmio M, powerlib_domain] private theorem ima31u11c2 (e s ν : ℝ) :
    (pma31u11i2 e s ν =
      -(pX3cu0r1 e s ν * pu1r0 e s ν)) := by
  simp only [pX3cu0r1, pma31u11i2, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_11`. -/
@[tmio M, powerlib_domain] private theorem ima31u11c3 (e s ν : ℝ) :
    (pma31u11i3 e s ν =
      -(pX3cr3 e s ν * pu1r0 e s ν)) := by
  simp only [pX3cr3, pma31u11i3, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_11`. -/
@[tmio M, powerlib_domain] private theorem ima31u11c4 (e s ν : ℝ) :
    (pma31u11i4 e s ν =
      pv02r2 e s ν * pu1r0 e s ν) := by
  simp only [pma31u11i4, pu1r0, pv02r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_11`. -/
@[tmio M, powerlib_domain] private theorem ima31u11c5 (e s ν : ℝ) :
    (pma31u11i5 e s ν =
      pv00r1 e s ν * pu1r0 e s ν) := by
  simp only [pma31u11i5, pu1r0, pv00r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_11`. -/
@[tmio M, powerlib_domain] private theorem ima31u11c6 (e s ν : ℝ) :
    (pma31u11i6 e s ν =
      pv00r2 e s ν * pu1r0 e s ν) := by
  simp only [pma31u11i6, pu1r0, pv00r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_11`. -/
@[tmio M, powerlib_domain] private theorem ima31u11c7 (e s ν : ℝ) :
    (pma31u11r0 e s ν =
      -(pv02r0 e s ν * pr0r0 e s ν)) := by
  simp only [pma31u11r0, pr0r0, pv02r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_11`. -/
@[tmio M, powerlib_domain] private theorem ima31u11c8 (e s ν : ℝ) :
    (pma31u11r1 e s ν =
      pX3cr1 e s ν * pr0r0 e s ν) := by
  simp only [pX3cr1, pma31u11r1, pr0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_11`. -/
@[tmio M, powerlib_domain] private theorem ima31u11c9 (e s ν : ℝ) :
    (pma31u11r2 e s ν =
      pX3cu0r1 e s ν * pr0r0 e s ν) := by
  simp only [pX3cu0r1, pma31u11r2, pr0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_11`. -/
@[tmio M, powerlib_domain] private theorem ima31u11c10 (e s ν : ℝ) :
    (pma31u11r3 e s ν =
      pX3cr3 e s ν * pr0r0 e s ν) := by
  simp only [pX3cr3, pma31u11r3, pr0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_11`. -/
@[tmio M, powerlib_domain] private theorem ima31u11c11 (e s ν : ℝ) :
    (pma31u11r4 e s ν =
      -(pv02r2 e s ν * pr0r0 e s ν)) := by
  simp only [pma31u11r4, pr0r0, pv02r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_11`. -/
@[tmio M, powerlib_domain] private theorem ima31u11c12 (e s ν : ℝ) :
    (pma31u11r5 e s ν =
      -(pv00r1 e s ν * pr0r0 e s ν)) := by
  simp only [pma31u11r5, pr0r0, pv00r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_11`. -/
@[tmio M, powerlib_domain] private theorem ima31u11c13 (e s ν : ℝ) :
    (-(pv00r1 e s ν) =
      -(pv00r2 e s ν * pr0r0 e s ν)) := by
  simp only [pr0r0, pv00r1, pv00r2]; ring
/-- The real part of the step `ma31_11`. -/
@[tmio M, powerlib_domain] private theorem ama31u11r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_11R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qX3cR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qX3cI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u11c7_0 := ima31u11c7 e s ν
  have hima31u11c8_0 := ima31u11c8 e s ν
  have hima31u11c9_0 := ima31u11c9 e s ν
  have hima31u11c10_0 := ima31u11c10 e s ν
  have hima31u11c11_0 := ima31u11c11 e s ν
  have hima31u11c12_0 := ima31u11c12 e s ν
  have hima31u11c13_0 := ima31u11c13 e s ν
  simp only [qX3cI, qX3cR, qma31_11R, qr0I, qr0R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u11c7_0
    + w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ) * hima31u11c8_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hima31u11c9_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ) * hima31u11c10_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hima31u11c11_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u11c12_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hima31u11c13_0
/-- The imaginary part of the step `ma31_11`. -/
@[tmio M, powerlib_domain] private theorem ama31u11i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_11I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qX3cR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qX3cI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u11c0_0 := ima31u11c0 e s ν
  have hima31u11c1_0 := ima31u11c1 e s ν
  have hima31u11c2_0 := ima31u11c2 e s ν
  have hima31u11c3_0 := ima31u11c3 e s ν
  have hima31u11c4_0 := ima31u11c4 e s ν
  have hima31u11c5_0 := ima31u11c5 e s ν
  have hima31u11c6_0 := ima31u11c6 e s ν
  simp only [qX3cI, qX3cR, qma31_11I, qr0I, qr0R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u11c0_0
    + w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ) * hima31u11c1_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hima31u11c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ) * hima31u11c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hima31u11c4_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31u11c5_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hima31u11c6_0
/-- The closed form of the step `ma31_11` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma31u11 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_X3c x_r0 :
    ℂ) (hX : X = (1:ℂ) * x_X3c * x_r0) (h_X3c : x_X3c * ((qX3cD w c e s ν : ℝ) : ℂ) = ((qX3cR w c e
    s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qX3cI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_r0 : x_r0 * ((qr0D w c e s ν : ℝ) : ℂ) = ((qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma31_11D w c e s ν : ℝ) : ℂ) = ((qma31_11R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma31_11I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama31u11r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama31u11i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma31_11D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qX3cD w c e s ν * qr0D w c e
      s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qX3cD, qma31_11D, qr0D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_X3c * x_r0) * hD0 + ((1:ℂ) * x_r0 * ((qr0D w c e s ν : ℝ) : ℂ)) *
      h_X3c + ((1:ℂ) * (((qX3cR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qX3cI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_r0 - hr - I * hi + ((1:ℂ) * ((qX3cI w c e s ν α β γ α₂ β₂
      γ₂ α₃ k V : ℝ) : ℂ) * ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) * Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u12r1 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (4:ℕ) * s * ν ^ (2:ℕ)) - 4 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 2 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) - 2 * e ^ (2:ℕ) * s * ν ^ (4:ℕ)
  - 4 * e * s ^ (2:ℕ) * ν ^ (4:ℕ) - 2 * s ^ (3:ℕ) * ν ^ (4:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u12r2 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (5:ℕ)) - 4 * e ^ (4:ℕ) * s - 2 * e ^ (3:ℕ) * s ^ (2:ℕ) - 2 * e ^ (3:ℕ) * ν ^ (2:ℕ)
  - 4 * e ^ (2:ℕ) * s * ν ^ (2:ℕ) - 2 * e * s ^ (2:ℕ) * ν ^ (2:ℕ)
/-- Real part of the numerator of `ma31_12`. -/
def qma31_12R (w c e s ν α β γ _α₂ β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u11r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u12r1 e s ν * w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ)
  + pma31u12r2 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  - pv02r1 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma31_12`. -/
def qma31_12I (_w _c _e _s _ν _α _β _γ _α₂ _β₂ _γ₂ _α₃ _k _V : ℝ) : ℝ :=
  0
/-- Denominator of `ma31_12`. -/
def qma31_12D (_w _c _e s ν : ℝ) : ℝ := 27 * ν ^ (6:ℕ) * s * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_12`. -/
@[tmio M, powerlib_domain] private theorem ima31u12c0 (e s ν : ℝ) :
    (pma31u11r0 e s ν =
      -(pv00r0 e s ν * pr2r0 e s ν)) := by
  simp only [pma31u11r0, pr2r0, pv00r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_12`. -/
@[tmio M, powerlib_domain] private theorem ima31u12c1 (e s ν : ℝ) :
    (pma31u12r1 e s ν =
      pX3cr3 e s ν * pr2r0 e s ν) := by
  simp only [pX3cr3, pma31u12r1, pr2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_12`. -/
@[tmio M, powerlib_domain] private theorem ima31u12c2 (e s ν : ℝ) :
    (pma31u12r2 e s ν =
      -(pv00r1 e s ν * pr2r0 e s ν)) := by
  simp only [pma31u12r2, pr2r0, pv00r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_12`. -/
@[tmio M, powerlib_domain] private theorem ima31u12c3 (e s ν : ℝ) :
    (-(pv02r1 e s ν) =
      -(pv00r2 e s ν * pr2r0 e s ν)) := by
  simp only [pr2r0, pv00r2, pv02r1]; ring
/-- The real part of the step `ma31_12`. -/
@[tmio M, powerlib_domain] private theorem ama31u12r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (c) =
      qY3cR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qY3cI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31u12c0_0 := ima31u12c0 e s ν
  have hima31u12c1_0 := ima31u12c1 e s ν
  have hima31u12c2_0 := ima31u12c2 e s ν
  have hima31u12c3_0 := ima31u12c3 e s ν
  simp only [qY3cI, qY3cR, qma31_12R, qr2I, qr2R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * c * hima31u12c0_0
    + w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ) * c * hima31u12c1_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * c * hima31u12c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * c * hima31u12c3_0
/-- The imaginary part of the step `ma31_12`. -/
@[tmio M, powerlib_domain] private theorem ama31u12i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31_12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (c) =
      qY3cR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qY3cI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  simp only [qY3cI, qY3cR, qma31_12I, qr2I, qr2R]
  ring
/-- The closed form of the step `ma31_12` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma31u12 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hc : c ≠ 0) (X
    x_Y3c x_r2 : ℂ) (hX : X = (1:ℂ) * x_Y3c * x_r2) (h_Y3c : x_Y3c * ((qY3cD w c e s ν : ℝ) : ℂ) =
    ((qY3cR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qY3cI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_r2 : x_r2 * ((qr2D w c e s ν : ℝ) : ℂ) = ((qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) + ((qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma31_12D w c e s ν : ℝ) : ℂ) = ((qma31_12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma31_12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((c : ℝ) : ℂ)) ≠ 0 := by
    have h : (c : ℝ) ≠ 0 := hc
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama31u12r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama31u12i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma31_12D w c e s ν * (c) : ℝ) : ℂ) = (((1:ℝ) * 1 * qY3cD w c e s ν * qr2D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qY3cD, qma31_12D, qr2D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_Y3c * x_r2) * hD0 + ((1:ℂ) * x_r2 * ((qr2D w c e s ν : ℝ) : ℂ)) *
      h_Y3c + ((1:ℂ) * (((qY3cR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qY3cI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_r2 - hr - I * hi + ((1:ℂ) * ((qY3cI w c e s ν α β γ α₂ β₂
      γ₂ α₃ k V : ℝ) : ℂ) * ((qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) * Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31i0 (e s ν : ℝ) : ℝ :=
  5616 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ) + 138240 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ)
  + 1151712 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ) + 3393792 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ)
  + 104112 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ) - 9673344 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ)
  + 559872 * e ^ (3:ℕ) * s * ν ^ (20:ℕ) + 9072 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  + 207360 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ) + 1448928 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 1721088 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ) - 13992912 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 33312384 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ) + 5038848 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ)
  + 3456 * e * s ^ (15:ℕ) * ν ^ (8:ℕ) + 60912 * e * s ^ (13:ℕ) * ν ^ (10:ℕ)
  + 89856 * e * s ^ (11:ℕ) * ν ^ (12:ℕ) - 3493152 * e * s ^ (9:ℕ) * ν ^ (14:ℕ)
  - 20310912 * e * s ^ (7:ℕ) * ν ^ (16:ℕ) - 28511568 * e * s ^ (5:ℕ) * ν ^ (18:ℕ)
  + 12721536 * e * s ^ (3:ℕ) * ν ^ (20:ℕ) + 559872 * e * s * ν ^ (22:ℕ)
  - 8208 * s ^ (14:ℕ) * ν ^ (10:ℕ) - 207360 * s ^ (12:ℕ) * ν ^ (12:ℕ)
  - 1820448 * s ^ (10:ℕ) * ν ^ (14:ℕ) - 6213888 * s ^ (8:ℕ) * ν ^ (16:ℕ)
  - 4872528 * s ^ (6:ℕ) * ν ^ (18:ℕ) + 8242560 * s ^ (4:ℕ) * ν ^ (20:ℕ)
  + 559872 * s ^ (2:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31i1 (e s ν : ℝ) : ℝ :=
  508 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 22880 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 201640 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 500880 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 326076 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 299376 * e ^ (7:ℕ) * s * ν ^ (12:ℕ)
  + 2156 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 88000 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 768840 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 1986320 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 1549996 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 1079568 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 51840 * e ^ (6:ℕ) * ν ^ (14:ℕ) + 3492 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 128787 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 1074448 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 2577362 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 1582264 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 713907 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 640980 * e ^ (5:ℕ) * s * ν ^ (14:ℕ)
  + 2548 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ) + 85009 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 639968 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) + 1088742 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 649648 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) - 1423919 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 1097820 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 103680 * e ^ (4:ℕ) * ν ^ (16:ℕ)
  + 704 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ) + 21853 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 146978 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) + 61966 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 1246744 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ) - 2738555 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 1750578 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 563544 * e ^ (3:ℕ) * s * ν ^ (16:ℕ)
  + 1215 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) + 40864 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 236426 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ) - 235436 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 2457393 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ) - 2330460 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 1403136 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) + 155520 * e ^ (2:ℕ) * ν ^ (18:ℕ)
  + 704 * e * s ^ (15:ℕ) * ν ^ (4:ℕ) + 27001 * e * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 145419 * e * s ^ (11:ℕ) * ν ^ (8:ℕ) - 306466 * e * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 1998146 * e * s ^ (7:ℕ) * ν ^ (12:ℕ) - 2239971 * e * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 1700649 * e * s ^ (3:ℕ) * ν ^ (16:ℕ) + 293868 * e * s * ν ^ (18:ℕ)
  + 395 * s ^ (14:ℕ) * ν ^ (6:ℕ) - 25861 * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 309782 * s ^ (10:ℕ) * ν ^ (10:ℕ) - 921674 * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 1151409 * s ^ (6:ℕ) * ν ^ (14:ℕ) - 964737 * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 138348 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31i2 (e s ν : ℝ) : ℝ :=
  576 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 13824 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 114048 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 375552 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 461376 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 186624 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 1808 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 42128 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 332256 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) + 1020704 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 1167824 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) + 402768 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 36288 * e ^ (3:ℕ) * s * ν ^ (16:ℕ) + 1936 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 43024 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 309984 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 765472 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) + 395344 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 469296 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 368064 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 704 * e * s ^ (15:ℕ) * ν ^ (4:ℕ) + 12752 * e * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 48144 * e * s ^ (11:ℕ) * ν ^ (8:ℕ) - 196768 * e * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 1157920 * e * s ^ (7:ℕ) * ν ^ (12:ℕ) - 1545840 * e * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 574128 * e * s ^ (3:ℕ) * ν ^ (16:ℕ) + 46656 * e * s * ν ^ (18:ℕ)
  - 1968 * s ^ (14:ℕ) * ν ^ (6:ℕ) - 43632 * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 317088 * s ^ (10:ℕ) * ν ^ (10:ℕ) - 846816 * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 860400 * s ^ (6:ℕ) * ν ^ (14:ℕ) - 242352 * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 46656 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31i3 (e s ν : ℝ) : ℝ :=
  508 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 22880 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 201640 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 500880 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 326076 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 299376 * e ^ (5:ℕ) * s * ν ^ (12:ℕ)
  + 2036 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 77776 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 675320 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 1795152 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 1535988 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 883584 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 46656 * e ^ (4:ℕ) * ν ^ (14:ℕ) + 2584 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 89470 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 757056 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 2004724 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 1674208 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 465150 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 316872 * e ^ (3:ℕ) * s * ν ^ (14:ℕ)
  + 1056 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ) + 35078 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 265824 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) + 445316 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 558744 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) - 1529050 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 573048 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 36288 * e ^ (2:ℕ) * ν ^ (16:ℕ)
  + 856 * e * s ^ (13:ℕ) * ν ^ (4:ℕ) - 12990 * e * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 262304 * e * s ^ (9:ℕ) * ν ^ (8:ℕ) - 1151796 * e * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 1600112 * e * s ^ (5:ℕ) * ν ^ (12:ℕ) - 29694 * e * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 70200 * e * s * ν ^ (16:ℕ) + 352 * s ^ (14:ℕ) * ν ^ (4:ℕ) + 4562 * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 2832 * s ^ (10:ℕ) * ν ^ (8:ℕ) - 128756 * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 190120 * s ^ (6:ℕ) * ν ^ (12:ℕ) + 273138 * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 106488 * s ^ (2:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31i4 (e s ν : ℝ) : ℝ :=
  192 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 4608 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 38016 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 125184 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 153792 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 62208 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 544 * e * s ^ (13:ℕ) * ν ^ (4:ℕ) + 12448 * e * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 95424 * e * s ^ (9:ℕ) * ν ^ (8:ℕ) + 280384 * e * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 311200 * e * s ^ (5:ℕ) * ν ^ (12:ℕ) + 103968 * e * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 10368 * e * s * ν ^ (16:ℕ) + 352 * s ^ (14:ℕ) * ν ^ (4:ℕ) + 7840 * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 57408 * s ^ (10:ℕ) * ν ^ (8:ℕ) + 155200 * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 157408 * s ^ (6:ℕ) * ν ^ (12:ℕ) + 41760 * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 10368 * s ^ (2:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31i5 (e s ν : ℝ) : ℝ :=
  42 * e ^ (4:ℕ) * s ^ (13:ℕ) + 616 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 7492 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 115832 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 362550 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 312096 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 204768 * e ^ (4:ℕ) * s * ν ^ (12:ℕ) + 42 * e ^ (3:ℕ) * s ^ (14:ℕ)
  - 41 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) - 29468 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 312510 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 958370 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 926129 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 430596 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 41472 * e ^ (3:ℕ) * ν ^ (14:ℕ) - 1021 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  - 33023 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 281270 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 781094 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) - 676177 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 202491 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 89316 * e ^ (2:ℕ) * s * ν ^ (14:ℕ)
  - 301 * e * s ^ (14:ℕ) * ν ^ (2:ℕ) - 10500 * e * s ^ (12:ℕ) * ν ^ (4:ℕ)
  - 92078 * e * s ^ (10:ℕ) * ν ^ (6:ℕ) - 272164 * e * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 257757 * e * s ^ (6:ℕ) * ν ^ (10:ℕ) - 55808 * e * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 230256 * e * s ^ (2:ℕ) * ν ^ (14:ℕ) - 20736 * e * ν ^ (16:ℕ) - 959 * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 14587 * s ^ (11:ℕ) * ν ^ (6:ℕ) - 69058 * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 66790 * s ^ (7:ℕ) * ν ^ (10:ℕ) + 21565 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 254319 * s ^ (3:ℕ) * ν ^ (14:ℕ) + 7668 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31i6 (e s ν : ℝ) : ℝ :=
  24 * e * s ^ (14:ℕ) * ν ^ (2:ℕ) + 504 * e * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 3024 * e * s ^ (10:ℕ) * ν ^ (6:ℕ) + 1392 * e * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 27720 * e * s ^ (6:ℕ) * ν ^ (10:ℕ) - 49896 * e * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 23328 * e * s ^ (2:ℕ) * ν ^ (14:ℕ) - 72 * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 1704 * s ^ (11:ℕ) * ν ^ (6:ℕ) - 13680 * s ^ (9:ℕ) * ν ^ (8:ℕ) - 42192 * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 42024 * s ^ (5:ℕ) * ν ^ (12:ℕ) - 4104 * s ^ (3:ℕ) * ν ^ (14:ℕ) + 7776 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31i7 (e s ν : ℝ) : ℝ :=
  127 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 5720 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 50410 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 125220 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 81519 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 74844 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  + 479 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 16888 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 145450 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 400996 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 380495 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 171900 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 10368 * e ^ (2:ℕ) * ν ^ (14:ℕ) + 352 * e * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 12191 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) + 109208 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 336938 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) + 368644 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 64527 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) + 9180 * e * s * ν ^ (14:ℕ) + 1023 * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 14168 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 61162 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 69668 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 32529 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 19548 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31i8 (e s ν : ℝ) : ℝ :=
  21 * e ^ (2:ℕ) * s ^ (13:ℕ) + 308 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 3746 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 57916 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 181275 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 156048 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 102384 * e ^ (2:ℕ) * s * ν ^ (12:ℕ) - 628 * e * s ^ (12:ℕ) * ν ^ (2:ℕ)
  - 18632 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) - 160536 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 483904 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) - 502580 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 143064 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) + 18144 * e * ν ^ (14:ℕ) - 402 * s ^ (13:ℕ) * ν ^ (2:ℕ)
  - 10311 * s ^ (11:ℕ) * ν ^ (4:ℕ) - 85076 * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 263842 * s ^ (7:ℕ) * ν ^ (8:ℕ) - 291110 * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 32703 * s ^ (3:ℕ) * ν ^ (12:ℕ) - 3996 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31i9 (e s ν : ℝ) : ℝ :=
  -(21 * e * s ^ (13:ℕ)) - 435 * e * s ^ (11:ℕ) * ν ^ (2:ℕ) - 1974 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 7506 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) + 56055 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 74529 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 27540 * e * s * ν ^ (12:ℕ) + 90 * s ^ (12:ℕ) * ν ^ (2:ℕ)
  + 2280 * s ^ (10:ℕ) * ν ^ (4:ℕ) + 19020 * s ^ (8:ℕ) * ν ^ (6:ℕ) + 57624 * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 49866 * s ^ (4:ℕ) * ν ^ (10:ℕ) + 1296 * s ^ (2:ℕ) * ν ^ (12:ℕ) - 7776 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31r0 (e s ν : ℝ) : ℝ :=
  -(1296 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ)) - 24192 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  - 68256 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ) + 998784 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  + 6487344 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ) + 9486720 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  - 3919104 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) - 1296 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ)
  - 10368 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ) + 277344 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ)
  + 3970944 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ) + 16095024 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ)
  + 14463360 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ) - 21835008 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ)
  + 15984 * e * s ^ (14:ℕ) * ν ^ (9:ℕ) + 390528 * e * s ^ (12:ℕ) * ν ^ (11:ℕ)
  + 3201120 * e * s ^ (10:ℕ) * ν ^ (13:ℕ) + 8933760 * e * s ^ (8:ℕ) * ν ^ (15:ℕ)
  - 2633040 * e * s ^ (6:ℕ) * ν ^ (17:ℕ) - 32068224 * e * s ^ (4:ℕ) * ν ^ (19:ℕ)
  + 559872 * e * s ^ (2:ℕ) * ν ^ (21:ℕ) + 2160 * s ^ (15:ℕ) * ν ^ (9:ℕ)
  + 44928 * s ^ (13:ℕ) * ν ^ (11:ℕ) + 228960 * s ^ (11:ℕ) * ν ^ (13:ℕ)
  - 673920 * s ^ (9:ℕ) * ν ^ (15:ℕ) - 7609680 * s ^ (7:ℕ) * ν ^ (17:ℕ)
  - 14152320 * s ^ (5:ℕ) * ν ^ (19:ℕ) + 559872 * s ^ (3:ℕ) * ν ^ (21:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31r1 (e s ν : ℝ) : ℝ :=
  -(1668 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν) - 42528 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 346712 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 1063792 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 1146308 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 51984 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 41472 * e ^ (7:ℕ) * ν ^ (13:ℕ) - 4884 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν
  - 125632 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 1018296 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 3039216 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 2991316 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 287376 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 252288 * e ^ (6:ℕ) * s * ν ^ (13:ℕ)
  - 4764 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν - 122541 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  - 935728 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) - 2260462 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 384200 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) + 3327283 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 785196 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) - 82944 * e ^ (5:ℕ) * ν ^ (15:ℕ)
  - 1548 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν - 40623 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ)
  - 256608 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) - 85978 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 2190352 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ) + 3594833 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  + 197412 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) - 380160 * e ^ (4:ℕ) * s * ν ^ (15:ℕ)
  - 3043 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ) - 33438 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ)
  - 66994 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ) + 329064 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  + 1367813 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ) + 1575630 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 80424 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) - 124416 * e ^ (3:ℕ) * ν ^ (17:ℕ)
  - 1857 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ) - 40672 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ)
  - 198454 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ) + 360724 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 3258511 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ) + 4317540 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 223488 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) - 549504 * e ^ (2:ℕ) * s * ν ^ (17:ℕ)
  - 7 * e * s ^ (14:ℕ) * ν ^ (5:ℕ) + 71307 * e * s ^ (12:ℕ) * ν ^ (7:ℕ)
  + 820446 * e * s ^ (10:ℕ) * ν ^ (9:ℕ) + 2609150 * e * s ^ (8:ℕ) * ν ^ (11:ℕ)
  + 2018205 * e * s ^ (6:ℕ) * ν ^ (13:ℕ) - 1289769 * e * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 120852 * e * s ^ (2:ℕ) * ν ^ (17:ℕ) - 309 * s ^ (15:ℕ) * ν ^ (5:ℕ)
  + 3707 * s ^ (13:ℕ) * ν ^ (7:ℕ) + 59242 * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 111542 * s ^ (9:ℕ) * ν ^ (11:ℕ) - 346737 * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 688641 * s ^ (5:ℕ) * ν ^ (15:ℕ) + 304236 * s ^ (3:ℕ) * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31r2 (e s ν : ℝ) : ℝ :=
  -(1056 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ)) - 23520 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ)
  - 172224 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ) - 465600 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 472224 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ) - 125280 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 31104 * e ^ (4:ℕ) * s * ν ^ (15:ℕ) - 2064 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 45456 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) - 324576 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 814368 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ) - 624336 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 111024 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ) + 202176 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ)
  - 1008 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ) - 19792 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ)
  - 103936 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ) + 14304 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 874256 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ) + 1330928 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 504288 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) - 51840 * e ^ (2:ℕ) * s * ν ^ (17:ℕ)
  + 1840 * e * s ^ (14:ℕ) * ν ^ (5:ℕ) + 40624 * e * s ^ (12:ℕ) * ν ^ (7:ℕ)
  + 288672 * e * s ^ (10:ℕ) * ν ^ (9:ℕ) + 683872 * e * s ^ (8:ℕ) * ν ^ (11:ℕ)
  + 255856 * e * s ^ (6:ℕ) * ν ^ (13:ℕ) - 577296 * e * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 399168 * e * s ^ (2:ℕ) * ν ^ (17:ℕ) - 304 * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 7792 * s ^ (13:ℕ) * ν ^ (7:ℕ) - 74400 * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 342496 * s ^ (9:ℕ) * ν ^ (11:ℕ) - 838768 * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 910512 * s ^ (5:ℕ) * ν ^ (15:ℕ) - 347328 * s ^ (3:ℕ) * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31r3 (e s ν : ℝ) : ℝ :=
  -(1668 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν) - 42528 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 346712 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 1063792 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 1146308 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 51984 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 41472 * e ^ (5:ℕ) * ν ^ (13:ℕ) - 3276 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν
  - 85872 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 699400 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 2073008 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 1957708 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 345792 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 257472 * e ^ (4:ℕ) * s * ν ^ (13:ℕ)
  - 1608 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν - 44386 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  - 332800 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) - 667212 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 483968 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) + 2011934 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 666936 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) - 41472 * e ^ (3:ℕ) * ν ^ (15:ℕ)
  - 1946 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ) + 6048 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 246980 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ) + 923720 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 956294 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ) + 130440 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ)
  - 288576 * e ^ (2:ℕ) * s * ν ^ (15:ℕ) - 904 * e * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 14238 * e * s ^ (12:ℕ) * ν ^ (5:ℕ) - 105056 * e * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 421748 * e * s ^ (8:ℕ) * ν ^ (9:ℕ) - 616016 * e * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 179934 * e * s ^ (4:ℕ) * ν ^ (13:ℕ) - 631224 * e * s ^ (2:ℕ) * ν ^ (15:ℕ)
  - 398 * s ^ (13:ℕ) * ν ^ (5:ℕ) - 10032 * s ^ (11:ℕ) * ν ^ (7:ℕ) - 50100 * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 41848 * s ^ (7:ℕ) * ν ^ (11:ℕ) + 140562 * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 384120 * s ^ (3:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31r4 (e s ν : ℝ) : ℝ :=
  -(352 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ)) - 7840 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ)
  - 57408 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ) - 155200 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 157408 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ) - 41760 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 10368 * e ^ (2:ℕ) * s * ν ^ (15:ℕ) - 352 * e * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 7648 * e * s ^ (12:ℕ) * ν ^ (5:ℕ) - 52800 * e * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 117184 * e * s ^ (8:ℕ) * ν ^ (9:ℕ) - 32224 * e * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 112032 * e * s ^ (4:ℕ) * ν ^ (13:ℕ) + 72576 * e * s ^ (2:ℕ) * ν ^ (15:ℕ)
  + 192 * s ^ (13:ℕ) * ν ^ (5:ℕ) + 4608 * s ^ (11:ℕ) * ν ^ (7:ℕ) + 38016 * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 125184 * s ^ (7:ℕ) * ν ^ (11:ℕ) + 153792 * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 62208 * s ^ (3:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31r5 (e s ν : ℝ) : ℝ :=
  1014 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν + 25824 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 211396 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 647144 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 672886 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) + 28584 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 36288 * e ^ (4:ℕ) * ν ^ (13:ℕ) + 1815 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν
  + 45486 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 358842 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 1004472 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 807999 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 270750 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 168264 * e ^ (3:ℕ) * s * ν ^ (13:ℕ)
  + 801 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν + 20663 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  + 156254 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) + 356966 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 19851 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) - 564317 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 150516 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) + 25920 * e ^ (2:ℕ) * ν ^ (15:ℕ)
  + 1711 * e * s ^ (13:ℕ) * ν ^ (3:ℕ) + 26434 * e * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 154122 * e * s ^ (9:ℕ) * ν ^ (7:ℕ) + 406000 * e * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 472807 * e * s ^ (5:ℕ) * ν ^ (11:ℕ) + 93174 * e * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 118152 * e * s * ν ^ (15:ℕ) + 458 * s ^ (14:ℕ) * ν ^ (3:ℕ) + 9190 * s ^ (12:ℕ) * ν ^ (5:ℕ)
  + 67820 * s ^ (10:ℕ) * ν ^ (7:ℕ) + 185916 * s ^ (8:ℕ) * ν ^ (9:ℕ)
  + 33618 * s ^ (6:ℕ) * ν ^ (11:ℕ) - 366882 * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 21240 * s ^ (2:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31r6 (e s ν : ℝ) : ℝ :=
  72 * e * s ^ (13:ℕ) * ν ^ (3:ℕ) + 1704 * e * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 13680 * e * s ^ (9:ℕ) * ν ^ (7:ℕ) + 42192 * e * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 42024 * e * s ^ (5:ℕ) * ν ^ (11:ℕ) + 4104 * e * s ^ (3:ℕ) * ν ^ (13:ℕ)
  - 7776 * e * s * ν ^ (15:ℕ) + 24 * s ^ (14:ℕ) * ν ^ (3:ℕ) + 504 * s ^ (12:ℕ) * ν ^ (5:ℕ)
  + 3024 * s ^ (10:ℕ) * ν ^ (7:ℕ) + 1392 * s ^ (8:ℕ) * ν ^ (9:ℕ) - 27720 * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 49896 * s ^ (4:ℕ) * ν ^ (13:ℕ) - 23328 * s ^ (2:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31r7 (e s ν : ℝ) : ℝ :=
  -(417 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν) - 10632 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 86678 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 265948 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 286577 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 12996 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 10368 * e ^ (3:ℕ) * ν ^ (13:ℕ) - 417 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν
  - 11528 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 95126 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 276700 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 231025 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 101052 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 65664 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  - 961 * e * s ^ (12:ℕ) * ν ^ (3:ℕ) - 7912 * e * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 2390 * e * s ^ (8:ℕ) * ν ^ (7:ℕ) + 65380 * e * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 126447 * e * s ^ (4:ℕ) * ν ^ (11:ℕ) + 139356 * e * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 65 * s ^ (13:ℕ) * ν ^ (3:ℕ) + 536 * s ^ (11:ℕ) * ν ^ (5:ℕ) + 8362 * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 9828 * s ^ (7:ℕ) * ν ^ (9:ℕ) + 12399 * s ^ (5:ℕ) * ν ^ (11:ℕ) + 84060 * s ^ (3:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31r8 (e s ν : ℝ) : ℝ :=
  507 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν + 12912 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 105698 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 323572 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 336443 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) + 14292 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 18144 * e ^ (2:ℕ) * ν ^ (13:ℕ) + 423 * e * s ^ (13:ℕ) * ν + 10619 * e * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 81330 * e * s ^ (9:ℕ) * ν ^ (5:ℕ) + 205926 * e * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 109835 * e * s ^ (5:ℕ) * ν ^ (9:ℕ) - 123345 * e * s ^ (3:ℕ) * ν ^ (11:ℕ)
  - 98388 * e * s * ν ^ (13:ℕ) - 121 * s ^ (12:ℕ) * ν ^ (3:ℕ) - 5720 * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 54838 * s ^ (8:ℕ) * ν ^ (7:ℕ) - 160332 * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 166137 * s ^ (4:ℕ) * ν ^ (11:ℕ) - 128772 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31r9 (e s ν : ℝ) : ℝ :=
  -(90 * e * s ^ (12:ℕ) * ν) - 2280 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 19020 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) - 57624 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 49866 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) - 1296 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 7776 * e * ν ^ (13:ℕ)
  - 21 * s ^ (13:ℕ) * ν - 435 * s ^ (11:ℕ) * ν ^ (3:ℕ) - 1974 * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 7506 * s ^ (7:ℕ) * ν ^ (7:ℕ) + 56055 * s ^ (5:ℕ) * ν ^ (9:ℕ) + 74529 * s ^ (3:ℕ) * ν ^ (11:ℕ)
  + 27540 * s * ν ^ (13:ℕ)
/-- Real part of the numerator of `ma31`. -/
def qma31R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31r0 e s ν * k ^ (3:ℕ) + pma31r1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31r2 e s ν * w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ)
  + pma31r3 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ)
  + pma31r5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pma31r6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ)
  + pma31r7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31r8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pma31r9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma31`. -/
def qma31I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31i0 e s ν * k ^ (3:ℕ) + pma31i1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31i2 e s ν * w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ)
  + pma31i3 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ)
  + pma31i5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pma31i6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ)
  + pma31i7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31i8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pma31i9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Denominator of `ma31`. -/
def qma31D (_w _c _e s ν : ℝ) : ℝ := 3456 * ν ^ (7:ℕ) * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c0 (e s ν : ℝ) :
    (pma31i0 e s ν =
      -(3 * (fS4 s ν) * (fS9 s ν) * pxD11i0 e s ν)) := by
  simp only [fS4, fS9, pma31i0, pxD11i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c1 (e s ν : ℝ) :
    (pma31i1 e s ν =
      4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u0i0 e s ν + 4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u1i0 e s ν
      - 3 * (fS4 s ν) * (fS9 s ν) * pxD11i1 e s ν + s * (fS1 s ν) ^ (2:ℕ) * pma31u3i0 e s ν
      + s * (fS1 s ν) ^ (2:ℕ) * pma31u4i0 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u5i0 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u6i0 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u7i0 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u8i0 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u9i0 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u10i0 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11i0 e s ν) := by
  simp only [fS1, fS4, fS9, pma31i1, pma31u0i0, pma31u10i0, pma31u11i0, pma31u1i0, pma31u3i0,
      pma31u4i0, pma31u5i0, pma31u6i0, pma31u7i0, pma31u8i0, pma31u9i0, pxD11i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c2 (e s ν : ℝ) :
    (pma31i2 e s ν =
      -(3 * (fS4 s ν) * (fS9 s ν) * pxD11i2 e s ν)
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u7i1 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u8i1 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11i1 e s ν) := by
  simp only [fS1, fS4, fS9, pma31i2, pma31u11i1, pma31u7i1, pma31u8i1, pxD11i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c3 (e s ν : ℝ) :
    (pma31i3 e s ν =
      4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u0i1 e s ν + 4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u1i1 e s ν
      - 3 * (fS4 s ν) * (fS9 s ν) * pxD11i3 e s ν + s * (fS1 s ν) ^ (2:ℕ) * pma31u3i1 e s ν
      + s * (fS1 s ν) ^ (2:ℕ) * pma31u4i1 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u5i1 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u6i1 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u7i2 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u8i2 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u9i1 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u10i1 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11i2 e s ν) := by
  simp only [fS1, fS4, fS9, pma31i3, pma31u0i1, pma31u10i1, pma31u11i2, pma31u1i1, pma31u3i1,
      pma31u4i1, pma31u5i1, pma31u6i1, pma31u7i2, pma31u8i2, pma31u9i1, pxD11i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c4 (e s ν : ℝ) :
    (pma31i4 e s ν =
      -(3 * (fS4 s ν) * (fS9 s ν) * pxD11i4 e s ν)
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u7i3 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11i3 e s ν) := by
  simp only [fS1, fS4, fS9, pma31i4, pma31u11i3, pma31u7i3, pxD11i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c5 (e s ν : ℝ) :
    (pma31i5 e s ν =
      4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u0i2 e s ν + 4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u1i2 e s ν
      - 3 * (fS4 s ν) * (fS9 s ν) * pxD11i5 e s ν + s * (fS1 s ν) ^ (2:ℕ) * pma31u3i2 e s ν
      + s * (fS1 s ν) ^ (2:ℕ) * pma31u4i2 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u5i2 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u6i2 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u7i4 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pxC12i0 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u9i2 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u10i2 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11i4 e s ν) := by
  simp only [fS1, fS4, fS9, pma31i5, pma31u0i2, pma31u10i2, pma31u11i4, pma31u1i2, pma31u3i2,
      pma31u4i2, pma31u5i2, pma31u6i2, pma31u7i4, pma31u9i2, pxC12i0, pxD11i5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c6 (e s ν : ℝ) :
    (pma31i6 e s ν =
      -(3 * (fS4 s ν) * (fS9 s ν) * pxD11i6 e s ν)) := by
  simp only [fS4, fS9, pma31i6, pxD11i6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c7 (e s ν : ℝ) :
    (pma31i7 e s ν =
      4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u0i3 e s ν - 3 * (fS4 s ν) * (fS9 s ν) * pxD11i7 e s ν
      + s * (fS1 s ν) ^ (2:ℕ) * pma31u3i3 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u5i3 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u7i5 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u9i3 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11i5 e s ν) := by
  simp only [fS1, fS4, fS9, pma31i7, pma31u0i3, pma31u11i5, pma31u3i3, pma31u5i3, pma31u7i5,
      pma31u9i3, pxD11i7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c8 (e s ν : ℝ) :
    (pma31i8 e s ν =
      4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u0i4 e s ν - 3 * (fS4 s ν) * (fS9 s ν) * pxD11i8 e s ν
      + s * (fS1 s ν) ^ (2:ℕ) * pma31u3i4 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u5i4 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pxC10i0 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u9i4 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11i6 e s ν) := by
  simp only [fS1, fS4, fS9, pma31i8, pma31u0i4, pma31u11i6, pma31u3i4, pma31u5i4, pma31u9i4,
      pxC10i0, pxD11i8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c9 (e s ν : ℝ) :
    (pma31i9 e s ν =
      -(3 * (fS4 s ν) * (fS9 s ν) * pxD11i9 e s ν)) := by
  simp only [fS4, fS9, pma31i9, pxD11i9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c10 (e s ν : ℝ) :
    (pma31r0 e s ν =
      -(3 * (fS4 s ν) * (fS9 s ν) * pxD11r0 e s ν)) := by
  simp only [fS4, fS9, pma31r0, pxD11r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c11 (e s ν : ℝ) :
    (pma31r1 e s ν =
      4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u0r0 e s ν + 4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u1r0 e s ν
      - 3 * (fS4 s ν) * (fS9 s ν) * pxD11r1 e s ν + s * (fS1 s ν) ^ (2:ℕ) * pma31u3r0 e s ν
      + s * (fS1 s ν) ^ (2:ℕ) * pma31u4r0 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u5r0 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u6r0 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u7r0 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u8r0 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u9r0 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u10r0 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11r0 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11r0 e s ν) := by
  simp only [fS1, fS4, fS9, pma31r1, pma31u0r0, pma31u10r0, pma31u11r0, pma31u1r0, pma31u3r0,
      pma31u4r0, pma31u5r0, pma31u6r0, pma31u7r0, pma31u8r0, pma31u9r0, pxD11r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c12 (e s ν : ℝ) :
    (pma31r2 e s ν =
      -(3 * (fS4 s ν) * (fS9 s ν) * pxD11r2 e s ν)
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u7r1 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u8r1 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11r1 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u12r1 e s ν) := by
  simp only [fS1, fS4, fS9, pma31r2, pma31u11r1, pma31u12r1, pma31u7r1, pma31u8r1, pxD11r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c13 (e s ν : ℝ) :
    (pma31r3 e s ν =
      4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u0r1 e s ν + 4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u1r1 e s ν
      - 3 * (fS4 s ν) * (fS9 s ν) * pxD11r3 e s ν + s * (fS1 s ν) ^ (2:ℕ) * pma31u3r1 e s ν
      + s * (fS1 s ν) ^ (2:ℕ) * pma31u4r1 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u5r1 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u6r1 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u7r2 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u8r2 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u9r1 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u10r1 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11r2 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u12r2 e s ν) := by
  simp only [fS1, fS4, fS9, pma31r3, pma31u0r1, pma31u10r1, pma31u11r2, pma31u12r2, pma31u1r1,
      pma31u3r1, pma31u4r1, pma31u5r1, pma31u6r1, pma31u7r2, pma31u8r2, pma31u9r1, pxD11r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c14 (e s ν : ℝ) :
    (pma31r4 e s ν =
      -(3 * (fS4 s ν) * (fS9 s ν) * pxD11r4 e s ν)
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u7r3 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11r3 e s ν) := by
  simp only [fS1, fS4, fS9, pma31r4, pma31u11r3, pma31u7r3, pxD11r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c15 (e s ν : ℝ) :
    (pma31r5 e s ν =
      4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u0r2 e s ν + 4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u1r2 e s ν
      - 3 * (fS4 s ν) * (fS9 s ν) * pxD11r5 e s ν + s * (fS1 s ν) ^ (2:ℕ) * pma31u3r2 e s ν
      + s * (fS1 s ν) ^ (2:ℕ) * pma31u4r2 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u5r2 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u6r2 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u7r4 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pxC12r0 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u9r2 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u10r2 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11r4 e s ν
      - 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pv02r1 e s ν) := by
  simp only [fS1, fS4, fS9, pma31r5, pma31u0r2, pma31u10r2, pma31u11r4, pma31u1r2, pma31u3r2,
      pma31u4r2, pma31u5r2, pma31u6r2, pma31u7r4, pma31u9r2, pv02r1, pxC12r0, pxD11r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c16 (e s ν : ℝ) :
    (pma31r6 e s ν =
      -(3 * (fS4 s ν) * (fS9 s ν) * pxD11r6 e s ν)) := by
  simp only [fS4, fS9, pma31r6, pxD11r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c17 (e s ν : ℝ) :
    (pma31r7 e s ν =
      4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u0r3 e s ν - 3 * (fS4 s ν) * (fS9 s ν) * pxD11r7 e s ν
      + s * (fS1 s ν) ^ (2:ℕ) * pma31u3r3 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u5r3 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u7r5 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u9r3 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11r5 e s ν) := by
  simp only [fS1, fS4, fS9, pma31r7, pma31u0r3, pma31u11r5, pma31u3r3, pma31u5r3, pma31u7r5,
      pma31u9r3, pxD11r7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c18 (e s ν : ℝ) :
    (pma31r8 e s ν =
      4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u0r4 e s ν - 3 * (fS4 s ν) * (fS9 s ν) * pxD11r8 e s ν
      + s * (fS1 s ν) ^ (2:ℕ) * pma31u3r4 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u5r4 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pxC10r0 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u9r4 e s ν
      - 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pv00r1 e s ν) := by
  simp only [fS1, fS4, fS9, pma31r8, pma31u0r4, pma31u3r4, pma31u5r4, pma31u9r4, pv00r1, pxC10r0,
      pxD11r8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ima31c19 (e s ν : ℝ) :
    (pma31r9 e s ν =
      -(3 * (fS4 s ν) * (fS9 s ν) * pxD11r9 e s ν)) := by
  simp only [fS4, fS9, pma31r9, pxD11r9]; ring
/-- The real part of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ama31r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      4 * s * (fS9 s ν) ^ (2:ℕ) * qma31_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 4 * s * (fS9 s ν) ^ (2:ℕ) * qma31_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 3 * (fS4 s ν) * (fS9 s ν) * qma31_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + s * (fS1 s ν) ^ (2:ℕ) * qma31_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + s * (fS1 s ν) ^ (2:ℕ) * qma31_4R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * qma31_5R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * qma31_6R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ)
      * qma31_7R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ)
      * qma31_8R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * qma31_9R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * qma31_10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ)
      * qma31_11R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ)
      * qma31_12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31c10_0 := ima31c10 e s ν
  have hima31c11_0 := ima31c11 e s ν
  have hima31c12_0 := ima31c12 e s ν
  have hima31c13_0 := ima31c13 e s ν
  have hima31c14_0 := ima31c14 e s ν
  have hima31c15_0 := ima31c15 e s ν
  have hima31c16_0 := ima31c16 e s ν
  have hima31c17_0 := ima31c17 e s ν
  have hima31c18_0 := ima31c18 e s ν
  have hima31c19_0 := ima31c19 e s ν
  simp only [qma31R, qma31_0R, qma31_10R, qma31_11R, qma31_12R, qma31_1R, qma31_2R, qma31_3R,
      qma31_4R, qma31_5R, qma31_6R, qma31_7R, qma31_8R, qma31_9R]
  linear_combination k ^ (3:ℕ) * hima31c10_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31c11_0
    + w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ) * hima31c12_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hima31c13_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ) * hima31c14_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hima31c15_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ) * hima31c16_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31c17_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hima31c18_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31c19_0
/-- The imaginary part of the step `ma31`. -/
@[tmio M, powerlib_domain] private theorem ama31i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      4 * s * (fS9 s ν) ^ (2:ℕ) * qma31_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 4 * s * (fS9 s ν) ^ (2:ℕ) * qma31_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 3 * (fS4 s ν) * (fS9 s ν) * qma31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + s * (fS1 s ν) ^ (2:ℕ) * qma31_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + s * (fS1 s ν) ^ (2:ℕ) * qma31_4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * qma31_5I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * qma31_6I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ)
      * qma31_7I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ)
      * qma31_8I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * qma31_9I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * qma31_10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ)
      * qma31_11I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ)
      * qma31_12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima31c0_0 := ima31c0 e s ν
  have hima31c1_0 := ima31c1 e s ν
  have hima31c2_0 := ima31c2 e s ν
  have hima31c3_0 := ima31c3 e s ν
  have hima31c4_0 := ima31c4 e s ν
  have hima31c5_0 := ima31c5 e s ν
  have hima31c6_0 := ima31c6 e s ν
  have hima31c7_0 := ima31c7 e s ν
  have hima31c8_0 := ima31c8 e s ν
  have hima31c9_0 := ima31c9 e s ν
  simp only [qma31I, qma31_0I, qma31_10I, qma31_11I, qma31_12I, qma31_1I, qma31_2I, qma31_3I,
      qma31_4I, qma31_5I, qma31_6I, qma31_7I, qma31_8I, qma31_9I]
  linear_combination k ^ (3:ℕ) * hima31c0_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31c1_0
    + w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ) * hima31c2_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hima31c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ) * hima31c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hima31c5_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ) * hima31c6_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31c7_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hima31c8_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hima31c9_0
/-- The closed form of the step `ma31` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma31 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_ma31_0
    x_ma31_1 x_ma31_2 x_ma31_3 x_ma31_4 x_ma31_5 x_ma31_6 x_ma31_7 x_ma31_8 x_ma31_9 x_ma31_10
    x_ma31_11 x_ma31_12 : ℂ) (hX : X = (1:ℂ) * x_ma31_0 + (1:ℂ) * x_ma31_1 + (1:ℂ) * x_ma31_2 +
    (1:ℂ) * x_ma31_3 + (1:ℂ) * x_ma31_4 + (1:ℂ) * x_ma31_5 + (1:ℂ) * x_ma31_6 + (1:ℂ) * x_ma31_7 +
    (1:ℂ) * x_ma31_8 + (1:ℂ) * x_ma31_9 + (1:ℂ) * x_ma31_10 + (1:ℂ) * x_ma31_11 + (1:ℂ) *
    x_ma31_12) (h_ma31_0 : x_ma31_0 * ((qma31_0D w c e s ν : ℝ) : ℂ) = ((qma31_0R w c e s ν α β γ
    α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qma31_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_ma31_1 : x_ma31_1 * ((qma31_1D w c e s ν : ℝ) : ℂ) = ((qma31_1R w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qma31_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_ma31_2 : x_ma31_2
    * ((qma31_2D w c e s ν : ℝ) : ℂ) = ((qma31_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qma31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_ma31_3 : x_ma31_3 * ((qma31_3D w c
    e s ν : ℝ) : ℂ) = ((qma31_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qma31_3I w c e s ν α
    β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_ma31_4 : x_ma31_4 * ((qma31_4D w c e s ν : ℝ) : ℂ) =
    ((qma31_4R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qma31_4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) (h_ma31_5 : x_ma31_5 * ((qma31_5D w c e s ν : ℝ) : ℂ) = ((qma31_5R w c e s ν α
    β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qma31_5I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_ma31_6 : x_ma31_6 * ((qma31_6D w c e s ν : ℝ) : ℂ) = ((qma31_6R w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qma31_6I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_ma31_7 : x_ma31_7
    * ((qma31_7D w c e s ν : ℝ) : ℂ) = ((qma31_7R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qma31_7I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_ma31_8 : x_ma31_8 * ((qma31_8D w c
    e s ν : ℝ) : ℂ) = ((qma31_8R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qma31_8I w c e s ν α
    β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_ma31_9 : x_ma31_9 * ((qma31_9D w c e s ν : ℝ) : ℂ) =
    ((qma31_9R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qma31_9I w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) (h_ma31_10 : x_ma31_10 * ((qma31_10D w c e s ν : ℝ) : ℂ) = ((qma31_10R w c e s
    ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qma31_10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_ma31_11 : x_ma31_11 * ((qma31_11D w c e s ν : ℝ) : ℂ) = ((qma31_11R w c e s ν α β γ α₂ β₂ γ₂
    α₃ k V : ℝ) : ℂ) + ((qma31_11I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_ma31_12 :
    x_ma31_12 * ((qma31_12D w c e s ν : ℝ) : ℂ) = ((qma31_12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) + ((qma31_12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma31D w c e s ν : ℝ) : ℂ) = ((qma31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama31r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama31i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((4:ℝ) * s * (fS9 s ν) ^ (2:ℕ) * qma31_0D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma31D, qma31_0D]; ring)
  push_cast at hD0
  have hD1 : ((qma31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((4:ℝ) * s * (fS9 s ν) ^ (2:ℕ) * qma31_1D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma31D, qma31_1D]; ring)
  push_cast at hD1
  have hD2 : ((qma31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((3:ℝ) * (fS4 s ν) * (fS9 s ν) * qma31_2D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma31D, qma31_2D]; ring)
  push_cast at hD2
  have hD3 : ((qma31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * s * (fS1 s ν) ^ (2:ℕ) * qma31_3D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma31D, qma31_3D]; ring)
  push_cast at hD3
  have hD4 : ((qma31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * s * (fS1 s ν) ^ (2:ℕ) * qma31_4D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma31D, qma31_4D]; ring)
  push_cast at hD4
  have hD5 : ((qma31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((16:ℝ) * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν)
      ^ (2:ℕ) * qma31_5D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma31D, qma31_5D]; ring)
  push_cast at hD5
  have hD6 : ((qma31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((16:ℝ) * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν)
      ^ (2:ℕ) * qma31_6D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma31D, qma31_6D]; ring)
  push_cast at hD6
  have hD7 : ((qma31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((24:ℝ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) *
      (fS9 s ν) ^ (2:ℕ) * qma31_7D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma31D, qma31_7D]; ring)
  push_cast at hD7
  have hD8 : ((qma31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((24:ℝ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) *
      (fS9 s ν) ^ (2:ℕ) * qma31_8D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma31D, qma31_8D]; ring)
  push_cast at hD8
  have hD9 : ((qma31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((8:ℝ) * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) *
      qma31_9D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma31D, qma31_9D]; ring)
  push_cast at hD9
  have hD10 : ((qma31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((8:ℝ) * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν)
      * qma31_10D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma31D, qma31_10D]; ring)
  push_cast at hD10
  have hD11 : ((qma31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((128:ℝ) * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s
      ν) ^ (2:ℕ) * qma31_11D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma31D, qma31_11D]; ring)
  push_cast at hD11
  have hD12 : ((qma31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((128:ℝ) * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s
      ν) ^ (2:ℕ) * qma31_12D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma31D, qma31_12D]; ring)
  push_cast at hD12
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_ma31_0) * hD0 + ((4:ℂ) * ((s : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ) ^
      (2:ℕ)) * h_ma31_0 + ((1:ℂ) * x_ma31_1) * hD1 + ((4:ℂ) * ((s : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ) ^
      (2:ℕ)) * h_ma31_1 + ((1:ℂ) * x_ma31_2) * hD2 + ((3:ℂ) * ((fS4 s ν : ℝ) : ℂ) * ((fS9 s ν :
      ℝ) : ℂ)) * h_ma31_2 + ((1:ℂ) * x_ma31_3) * hD3 + ((1:ℂ) * ((s : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ)
      ^ (2:ℕ)) * h_ma31_3 + ((1:ℂ) * x_ma31_4) * hD4 + ((1:ℂ) * ((s : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ)
      ^ (2:ℕ)) * h_ma31_4 + ((1:ℂ) * x_ma31_5) * hD5 + ((16:ℂ) * ((s : ℝ) : ℂ) * ((fS1 s ν : ℝ) :
      ℂ) ^ (2:ℕ) * ((fS9 s ν : ℝ) : ℂ) ^ (2:ℕ)) * h_ma31_5 + ((1:ℂ) * x_ma31_6) * hD6 + ((16:ℂ) *
      ((s : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (2:ℕ) * ((fS9 s ν : ℝ) : ℂ) ^ (2:ℕ)) * h_ma31_6 +
      ((1:ℂ) * x_ma31_7) * hD7 + ((24:ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (2:ℕ) * ((fS4 s ν : ℝ) : ℂ) *
      ((fS9 s ν : ℝ) : ℂ) ^ (2:ℕ)) * h_ma31_7 + ((1:ℂ) * x_ma31_8) * hD8 + ((24:ℂ) * ((fS1 s ν :
      ℝ) : ℂ) ^ (2:ℕ) * ((fS4 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ) ^ (2:ℕ)) * h_ma31_8 + ((1:ℂ) *
      x_ma31_9) * hD9 + ((8:ℂ) * ((s : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (4:ℕ) * ((fS9 s ν : ℝ) : ℂ))
      * h_ma31_9 + ((1:ℂ) * x_ma31_10) * hD10 + ((8:ℂ) * ((s : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ) ^
      (4:ℕ) * ((fS9 s ν : ℝ) : ℂ)) * h_ma31_10 + ((1:ℂ) * x_ma31_11) * hD11 + ((128:ℂ) * ((ν : ℝ) :
      ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (4:ℕ) * ((fS9 s ν : ℝ) : ℂ) ^ (2:ℕ)) * h_ma31_11 + ((1:ℂ) *
      x_ma31_12) * hD12 + ((128:ℂ) * ((ν : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (4:ℕ) * ((fS9 s ν : ℝ) :
      ℂ) ^ (2:ℕ)) * h_ma31_12 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32u0i0 (e s ν : ℝ) : ℝ :=
  8 * e ^ (5:ℕ) * s ^ (8:ℕ) + 108 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 96 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 484 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 96 * e ^ (5:ℕ) * ν ^ (8:ℕ) + 8 * e ^ (4:ℕ) * s ^ (9:ℕ)
  + 204 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 276 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 748 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 36 * e ^ (4:ℕ) * s * ν ^ (8:ℕ)
  + 135 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 419 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 141 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 45 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 100 * e ^ (3:ℕ) * ν ^ (10:ℕ) + 39 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 263 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 153 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 807 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 448 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 19 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) - 337 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 927 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) + 97 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 196 * e * ν ^ (12:ℕ)
  - 5 * s ^ (9:ℕ) * ν ^ (4:ℕ) - 85 * s ^ (7:ℕ) * ν ^ (6:ℕ) - 15 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 445 * s ^ (3:ℕ) * ν ^ (10:ℕ) - 196 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32u0r0 (e s ν : ℝ) : ℝ :=
  -(20 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν) - 288 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 612 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 232 * e ^ (5:ℕ) * s * ν ^ (7:ℕ)
  - 25 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν - 503 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 1071 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 419 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 148 * e ^ (4:ℕ) * ν ^ (9:ℕ) - 5 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 177 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 243 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 361 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 144 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  + 69 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 217 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 39 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 327 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 148 * e ^ (2:ℕ) * ν ^ (11:ℕ) + 31 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) - 13 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 63 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) + 469 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) - 376 * e * s * ν ^ (11:ℕ)
  - 14 * s ^ (8:ℕ) * ν ^ (5:ℕ) + 72 * s ^ (6:ℕ) * ν ^ (7:ℕ) + 138 * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 524 * s ^ (2:ℕ) * ν ^ (11:ℕ)
/-- Real part of the numerator of `ma32_0`. -/
def qma32_0R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma32u0r0 e s ν * w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ)
  + pma31u0r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pma31u0r4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma32_0`. -/
def qma32_0I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma32u0i0 e s ν * w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ)
  + pma31u0i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pma31u0i4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Denominator of `ma32_0`. -/
def qma32_0D (_w _c _e s ν : ℝ) : ℝ := 864 * ν ^ (7:ℕ) * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32_0`. -/
@[tmio M, powerlib_domain] private theorem ima32u0c0 (e s ν : ℝ) :
    ((fS4 s ν) * pma32u0i0 e s ν =
      -(pu1i0 e s ν * pxDm10i0 e s ν) - pz0i0 e s ν * pxDm10r0 e s ν) := by
  simp only [fS4, pma32u0i0, pu1i0, pxDm10i0, pxDm10r0, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32_0`. -/
@[tmio M, powerlib_domain] private theorem ima32u0c3 (e s ν : ℝ) :
    ((fS4 s ν) * pma32u0r0 e s ν =
      -(pu1i0 e s ν * pxDm10r0 e s ν) + pz0i0 e s ν * pxDm10i0 e s ν) := by
  simp only [fS4, pma32u0r0, pu1i0, pxDm10i0, pxDm10r0, pz0i0]; ring
/-- The real part of the step `ma32_0`. -/
@[tmio M, powerlib_domain] private theorem ama32u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS4 s ν)) =
      qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxDm10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qZ1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxDm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima32u0c3_0 := ima32u0c3 e s ν
  have hima32u0c4_0 := ima31u0c8 e s ν
  have hima32u0c5_0 := ima31u0c9 e s ν
  simp only [qZ1I, qZ1R, qma32_0R, qxDm10I, qxDm10R]
  linear_combination w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ) * hima32u0c3_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ) * hima32u0c4_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hima32u0c5_0
/-- The imaginary part of the step `ma32_0`. -/
@[tmio M, powerlib_domain] private theorem ama32u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS4 s ν)) =
      qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxDm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qZ1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxDm10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima32u0c0_0 := ima32u0c0 e s ν
  have hima32u0c1_0 := ima31u0c3 e s ν
  have hima32u0c2_0 := ima31u0c4 e s ν
  simp only [qZ1I, qZ1R, qma32_0I, qxDm10I, qxDm10R]
  linear_combination w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ) * hima32u0c0_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ) * hima32u0c1_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hima32u0c2_0
/-- The closed form of the step `ma32_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma32u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_Z1 x_xDm10 : ℂ) (hX : X = (1/2:ℂ) * x_Z1 * x_xDm10) (h_Z1 : x_Z1 * ((qZ1D w c e s ν : ℝ) : ℂ)
    = ((qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZ1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_xDm10 : x_xDm10 * ((qxDm10D w c e s ν : ℝ) : ℂ) = ((qxDm10R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxDm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma32_0D w c e s ν : ℝ) : ℂ) = ((qma32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fS4 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fS4 s ν) : ℝ) ≠ 0 := fS4_ne s hν
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama32u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama32u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma32_0D w c e s ν * ((fS4 s ν)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qZ1D w c e s ν * qxDm10D
      w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qZ1D, qma32_0D, qxDm10D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * x_Z1 * x_xDm10) * hD0 + ((1:ℂ) * x_xDm10 * ((qxDm10D w c e s ν :
      ℝ) : ℂ)) * h_Z1 + ((1:ℂ) * (((qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZ1I w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xDm10 - hr - I * hi + ((1:ℂ) * ((qZ1I w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxDm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32u1i0 (e s ν : ℝ) : ℝ :=
  10 * e ^ (5:ℕ) * s ^ (8:ℕ) - 256 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 2318 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 2196 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 2160 * e ^ (5:ℕ) * ν ^ (8:ℕ) + 10 * e ^ (4:ℕ) * s ^ (9:ℕ)
  - 859 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 5960 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 345 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 15804 * e ^ (4:ℕ) * s * ν ^ (8:ℕ)
  - 716 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 3649 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 8638 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 25503 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 3564 * e ^ (3:ℕ) * ν ^ (10:ℕ) - 122 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 1105 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 2192 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 741 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 1620 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  - 1062 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) - 6561 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 2556 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) + 26739 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 15228 * e * ν ^ (12:ℕ)
  - 180 * s ^ (9:ℕ) * ν ^ (4:ℕ) - 54 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 9288 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 21474 * s ^ (3:ℕ) * ν ^ (10:ℕ) + 12312 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32u1r0 (e s ν : ℝ) : ℝ :=
  98 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν + 316 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 2446 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 4968 * e ^ (5:ℕ) * s * ν ^ (7:ℕ)
  + 185 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν - 356 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 11995 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 17718 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 4104 * e ^ (4:ℕ) * ν ^ (9:ℕ) + 87 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 1312 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 14693 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 20062 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 3600 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 496 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 5513 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 17734 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 20673 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 6804 * e ^ (2:ℕ) * ν ^ (11:ℕ) + 135 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 1602 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) - 20529 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 40176 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) - 17928 * e * s * ν ^ (11:ℕ) - 1017 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 8325 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 14139 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 3915 * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 2916 * ν ^ (13:ℕ)
/-- Real part of the numerator of `ma32_1`. -/
def qma32_1R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma32u1r0 e s ν * w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ)
  + pma31u3r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pma31u3r4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma32_1`. -/
def qma32_1I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma32u1i0 e s ν * w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ)
  + pma31u3i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pma31u3i4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Denominator of `ma32_1`. -/
def qma32_1D (_w _c _e s ν : ℝ) : ℝ := 3456 * ν ^ (7:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32_1`. -/
@[tmio M, powerlib_domain] private theorem ima32u1c0 (e s ν : ℝ) :
    ((fS4 s ν) * pma32u1i0 e s ν =
      -(pu1i0 e s ν * pxD30i0 e s ν) + pz0i0 e s ν * pxD30r0 e s ν) := by
  simp only [fS4, pma32u1i0, pu1i0, pxD30i0, pxD30r0, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32_1`. -/
@[tmio M, powerlib_domain] private theorem ima32u1c3 (e s ν : ℝ) :
    ((fS4 s ν) * pma32u1r0 e s ν =
      -(pu1i0 e s ν * pxD30r0 e s ν) - pz0i0 e s ν * pxD30i0 e s ν) := by
  simp only [fS4, pma32u1r0, pu1i0, pxD30i0, pxD30r0, pz0i0]; ring
/-- The real part of the step `ma32_1`. -/
@[tmio M, powerlib_domain] private theorem ama32u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS4 s ν)) =
      qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxD30R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qZ1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxD30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima32u1c3_0 := ima32u1c3 e s ν
  have hima32u1c4_0 := ima31u3c8 e s ν
  have hima32u1c5_0 := ima31u3c9 e s ν
  simp only [qZ1I, qZ1R, qma32_1R, qxD30I, qxD30R]
  linear_combination w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ) * hima32u1c3_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ) * hima32u1c4_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hima32u1c5_0
/-- The imaginary part of the step `ma32_1`. -/
@[tmio M, powerlib_domain] private theorem ama32u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS4 s ν)) =
      qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxD30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qZ1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxD30R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima32u1c0_0 := ima32u1c0 e s ν
  have hima32u1c1_0 := ima31u3c3 e s ν
  have hima32u1c2_0 := ima31u3c4 e s ν
  simp only [qZ1I, qZ1R, qma32_1I, qxD30I, qxD30R]
  linear_combination w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ) * hima32u1c0_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ) * hima32u1c1_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hima32u1c2_0
/-- The closed form of the step `ma32_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma32u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_Z1 x_xD30 : ℂ) (hX : X = (1/2:ℂ) * star x_Z1 * x_xD30) (h_Z1 : x_Z1 * ((qZ1D w c e s ν : ℝ) :
    ℂ) = ((qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZ1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) (h_xD30 : x_xD30 * ((qxD30D w c e s ν : ℝ) : ℂ) = ((qxD30R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxD30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma32_1D w c e s ν : ℝ) : ℂ) = ((qma32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fS4 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fS4 s ν) : ℝ) ≠ 0 := fS4_ne s hν
    exact_mod_cast h
  have hs_Z1 := rep_star h_Z1
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama32u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama32u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma32_1D w c e s ν * ((fS4 s ν)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qZ1D w c e s ν * qxD30D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qZ1D, qma32_1D, qxD30D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * star x_Z1 * x_xD30) * hD0 + ((1:ℂ) * x_xD30 * ((qxD30D w c e s ν :
      ℝ) : ℂ)) * hs_Z1 + ((1:ℂ) * (((qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qZ1I w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xD30 - hr - I * hi + ((-1:ℂ) * ((qZ1I w c e s ν
      α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxD30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32u2i0 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (5:ℕ) * s ^ (4:ℕ)) - 6 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 12 * e ^ (5:ℕ) * ν ^ (4:ℕ) - 2 * e ^ (4:ℕ) * s ^ (5:ℕ)
  + 13 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) + 27 * e ^ (4:ℕ) * s * ν ^ (4:ℕ)
  + 36 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) + 90 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  + 46 * e ^ (3:ℕ) * ν ^ (6:ℕ) + 14 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 19 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + e ^ (2:ℕ) * s * ν ^ (6:ℕ)
  - 16 * e * s ^ (4:ℕ) * ν ^ (4:ℕ) - 30 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) - 14 * e * ν ^ (8:ℕ)
  - 2 * s ^ (5:ℕ) * ν ^ (4:ℕ) - 12 * s ^ (3:ℕ) * ν ^ (6:ℕ) - 26 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32u2r0 (e s ν : ℝ) : ℝ :=
  -(6 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν) - 14 * e ^ (5:ℕ) * s * ν ^ (3:ℕ)
  - 15 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν - 41 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  - 38 * e ^ (4:ℕ) * ν ^ (5:ℕ) - 9 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν
  - 4 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) - 3 * e ^ (3:ℕ) * s * ν ^ (5:ℕ)
  + 35 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) + 77 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 46 * e ^ (2:ℕ) * ν ^ (7:ℕ) + 9 * e * s ^ (5:ℕ) * ν ^ (3:ℕ) + 20 * e * s ^ (3:ℕ) * ν ^ (5:ℕ)
  + 11 * e * s * ν ^ (7:ℕ) - 4 * s ^ (4:ℕ) * ν ^ (5:ℕ) - 8 * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 12 * ν ^ (9:ℕ)
/-- Real part of the numerator of `ma32_2`. -/
def qma32_2R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma32u2r0 e s ν * w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ)
  + pma31u5r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pma31u5r4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma32_2`. -/
def qma32_2I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma32u2i0 e s ν * w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ)
  + pma31u5i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pma31u5i4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Denominator of `ma32_2`. -/
def qma32_2D (_w _c _e s ν : ℝ) : ℝ := 216 * ν ^ (7:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32_2`. -/
@[tmio M, powerlib_domain] private theorem ima32u2c0 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma32u2i0 e s ν =
      -(pw10r0 e s ν * pxCm10i0 e s ν) - pw10i0 e s ν * pxCm10r0 e s ν) := by
  simp only [fS4, pma32u2i0, pw10i0, pw10r0, pxCm10i0, pxCm10r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32_2`. -/
@[tmio M, powerlib_domain] private theorem ima32u2c3 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma32u2r0 e s ν =
      -(pw10r0 e s ν * pxCm10r0 e s ν) + pw10i0 e s ν * pxCm10i0 e s ν) := by
  simp only [fS4, pma32u2r0, pw10i0, pw10r0, pxCm10i0, pxCm10r0]; ring
/-- The real part of the step `ma32_2`. -/
@[tmio M, powerlib_domain] private theorem ama32u2r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma32_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2 * (fS4 s ν)) =
      qZfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qZfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima32u2c3_0 := ima32u2c3 e s ν
  have hima32u2c4_0 := ima31u5c8 e s ν
  have hima32u2c5_0 := ima31u5c9 e s ν
  simp only [qZfI, qZfR, qma32_2R, qxCm10I, qxCm10R]
  linear_combination w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ) * hima32u2c3_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ) * hima32u2c4_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hima32u2c5_0
/-- The imaginary part of the step `ma32_2`. -/
@[tmio M, powerlib_domain] private theorem ama32u2i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma32_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2 * (fS4 s ν)) =
      qZfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qZfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima32u2c0_0 := ima32u2c0 e s ν
  have hima32u2c1_0 := ima31u5c3 e s ν
  have hima32u2c2_0 := ima31u5c4 e s ν
  simp only [qZfI, qZfR, qma32_2I, qxCm10I, qxCm10R]
  linear_combination w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ) * hima32u2c0_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ) * hima32u2c1_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hima32u2c2_0
/-- The closed form of the step `ma32_2` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma32u2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_Zf x_xCm10 : ℂ) (hX : X = (1/2:ℂ) * x_Zf * x_xCm10) (h_Zf : x_Zf * ((qZfD w c e s ν : ℝ) : ℂ)
    = ((qZfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_xCm10 : x_xCm10 * ((qxCm10D w c e s ν : ℝ) : ℂ) = ((qxCm10R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxCm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma32_2D w c e s ν : ℝ) : ℂ) = ((qma32_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma32_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : ((2:ℂ) * ((fS4 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (2 * (fS4 s ν) : ℝ) ≠ 0 := mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0)) (fS4_ne s hν)
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama32u2r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama32u2i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma32_2D w c e s ν * (2 * (fS4 s ν)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qZfD w c e s ν *
      qxCm10D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qZfD, qma32_2D, qxCm10D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * x_Zf * x_xCm10) * hD0 + ((1:ℂ) * x_xCm10 * ((qxCm10D w c e s ν :
      ℝ) : ℂ)) * h_Zf + ((1:ℂ) * (((qZfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZfI w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xCm10 - hr - I * hi + ((1:ℂ) * ((qZfI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxCm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32u3i0 (e s ν : ℝ) : ℝ :=
  2 * e ^ (5:ℕ) * s ^ (3:ℕ) + 10 * e ^ (5:ℕ) * s * ν ^ (2:ℕ) + 2 * e ^ (4:ℕ) * s ^ (4:ℕ)
  + 18 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) - 8 * e ^ (4:ℕ) * ν ^ (4:ℕ)
  + 4 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) - 44 * e ^ (3:ℕ) * s * ν ^ (4:ℕ)
  + 2 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) - 30 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  + 24 * e ^ (2:ℕ) * ν ^ (6:ℕ) - 6 * e * s ^ (3:ℕ) * ν ^ (4:ℕ) + 18 * e * s * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32u3r0 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν) + 6 * e ^ (5:ℕ) * ν ^ (3:ℕ) - 2 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν
  + 22 * e ^ (4:ℕ) * s * ν ^ (3:ℕ) + 28 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  - 20 * e ^ (3:ℕ) * ν ^ (5:ℕ) + 6 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 50 * e ^ (2:ℕ) * s * ν ^ (5:ℕ) - 18 * e * s ^ (2:ℕ) * ν ^ (5:ℕ) + 6 * e * ν ^ (7:ℕ)
/-- Real part of the numerator of `ma32_3`. -/
def qma32_3R (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pma32u3r0 e s ν * w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ)
  + pma31u7r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * k * V ^ (2:ℕ)
  + pma31u7r5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pxC10r0 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma32_3`. -/
def qma32_3I (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pma32u3i0 e s ν * w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ)
  + pma31u7i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * k * V ^ (2:ℕ)
  + pma31u7i5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pxC10i0 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Denominator of `ma32_3`. -/
def qma32_3D (_w _c _e s ν : ℝ) : ℝ := 144 * ν ^ (7:ℕ) * s * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32_3`. -/
@[tmio M, powerlib_domain] private theorem ima32u3c0 (e s ν : ℝ) :
    (pma32u3i0 e s ν =
      -(pw00r0 e s ν * pxC10i0 e s ν)) := by
  simp only [pma32u3i0, pw00r0, pxC10i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32_3`. -/
@[tmio M, powerlib_domain] private theorem ima32u3c4 (e s ν : ℝ) :
    (pma32u3r0 e s ν =
      -(pw00r0 e s ν * pxC10r0 e s ν)) := by
  simp only [pma32u3r0, pw00r0, pxC10r0]; ring
/-- The real part of the step `ma32_3`. -/
@[tmio M, powerlib_domain] private theorem ama32u3r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma32_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qZcR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qZcI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima32u3c4_0 := ima32u3c4 e s ν
  have hima32u3c5_0 := ima31u7c10 e s ν
  have hima32u3c6_0 := ima31u7c12 e s ν
  have hima32u3c7_0 := ima31u7c13 e s ν
  simp only [qZcI, qZcR, qma32_3R, qxC10I, qxC10R]
  linear_combination w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ) * hima32u3c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * k * V ^ (2:ℕ) * hima32u3c5_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ) * hima32u3c6_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hima32u3c7_0
/-- The imaginary part of the step `ma32_3`. -/
@[tmio M, powerlib_domain] private theorem ama32u3i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma32_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qZcR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qZcI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima32u3c0_0 := ima32u3c0 e s ν
  have hima32u3c1_0 := ima31u7c3 e s ν
  have hima32u3c2_0 := ima31u7c5 e s ν
  have hima32u3c3_0 := ima31u7c6 e s ν
  simp only [qZcI, qZcR, qma32_3I, qxC10I, qxC10R]
  linear_combination w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ) * hima32u3c0_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * k * V ^ (2:ℕ) * hima32u3c1_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ) * hima32u3c2_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hima32u3c3_0
/-- The closed form of the step `ma32_3` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma32u3 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_Zc x_xC10 :
    ℂ) (hX : X = (1:ℂ) * x_Zc * x_xC10) (h_Zc : x_Zc * ((qZcD w c e s ν : ℝ) : ℂ) = ((qZcR w c e s
    ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZcI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_xC10 : x_xC10 * ((qxC10D w c e s ν : ℝ) : ℂ) = ((qxC10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) + ((qxC10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma32_3D w c e s ν : ℝ) : ℂ) = ((qma32_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma32_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama32u3r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama32u3i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma32_3D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qZcD w c e s ν * qxC10D w c e
      s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qZcD, qma32_3D, qxC10D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_Zc * x_xC10) * hD0 + ((1:ℂ) * x_xC10 * ((qxC10D w c e s ν : ℝ) :
      ℂ)) * h_Zc + ((1:ℂ) * (((qZcR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZcI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xC10 - hr - I * hi + ((1:ℂ) * ((qZcI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxC10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32u4i0 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (5:ℕ) * s ^ (2:ℕ)) - 12 * e ^ (5:ℕ) * ν ^ (2:ℕ) - 2 * e ^ (4:ℕ) * s ^ (3:ℕ)
  - 11 * e ^ (4:ℕ) * s * ν ^ (2:ℕ) - 12 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 78 * e ^ (3:ℕ) * ν ^ (4:ℕ) - 16 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ)
  - 105 * e ^ (2:ℕ) * s * ν ^ (4:ℕ) - 6 * e * s ^ (2:ℕ) * ν ^ (4:ℕ) - 18 * e * ν ^ (6:ℕ)
  - 18 * s ^ (3:ℕ) * ν ^ (4:ℕ) - 126 * s * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32u4r0 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (5:ℕ) * s * ν) - 3 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν - 6 * e ^ (4:ℕ) * ν ^ (3:ℕ)
  - e ^ (3:ℕ) * s ^ (3:ℕ) * ν - 19 * e ^ (3:ℕ) * s * ν ^ (3:ℕ)
  - 7 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) + 54 * e ^ (2:ℕ) * ν ^ (5:ℕ)
  + 3 * e * s ^ (3:ℕ) * ν ^ (3:ℕ) + 15 * e * s * ν ^ (5:ℕ) + 108 * ν ^ (7:ℕ)
/-- Real part of the numerator of `ma32_4`. -/
def qma32_4R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma32u4r0 e s ν * w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ)
  + pma31u9r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pma31u9r4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma32_4`. -/
def qma32_4I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma32u4i0 e s ν * w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ)
  + pma31u9i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pma31u9i4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Denominator of `ma32_4`. -/
def qma32_4D (_w _c _e s ν : ℝ) : ℝ := 432 * ν ^ (7:ℕ) * (fS4 s ν) ^ (2:ℕ) * (fS9 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32_4`. -/
@[tmio M, powerlib_domain] private theorem ima32u4c0 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma32u4i0 e s ν =
      -(pw10r0 e s ν * pxC30i0 e s ν) + pw10i0 e s ν * pxC30r0 e s ν) := by
  simp only [fS4, pma32u4i0, pw10i0, pw10r0, pxC30i0, pxC30r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32_4`. -/
@[tmio M, powerlib_domain] private theorem ima32u4c3 (e s ν : ℝ) :
    (2 * (fS4 s ν) * pma32u4r0 e s ν =
      -(pw10r0 e s ν * pxC30r0 e s ν) - pw10i0 e s ν * pxC30i0 e s ν) := by
  simp only [fS4, pma32u4r0, pw10i0, pw10r0, pxC30i0, pxC30r0]; ring
/-- The real part of the step `ma32_4`. -/
@[tmio M, powerlib_domain] private theorem ama32u4r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma32_4R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2 * (fS4 s ν)) =
      qZfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC30R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qZfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima32u4c3_0 := ima32u4c3 e s ν
  have hima32u4c4_0 := ima31u9c8 e s ν
  have hima32u4c5_0 := ima31u9c9 e s ν
  simp only [qZfI, qZfR, qma32_4R, qxC30I, qxC30R]
  linear_combination w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ) * hima32u4c3_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ) * hima32u4c4_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hima32u4c5_0
/-- The imaginary part of the step `ma32_4`. -/
@[tmio M, powerlib_domain] private theorem ama32u4i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma32_4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2 * (fS4 s ν)) =
      qZfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qZfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxC30R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima32u4c0_0 := ima32u4c0 e s ν
  have hima32u4c1_0 := ima31u9c3 e s ν
  have hima32u4c2_0 := ima31u9c4 e s ν
  simp only [qZfI, qZfR, qma32_4I, qxC30I, qxC30R]
  linear_combination w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ) * hima32u4c0_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ) * hima32u4c1_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hima32u4c2_0
/-- The closed form of the step `ma32_4` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma32u4 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_Zf x_xC30 : ℂ) (hX : X = (1/2:ℂ) * star x_Zf * x_xC30) (h_Zf : x_Zf * ((qZfD w c e s ν : ℝ) :
    ℂ) = ((qZfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZfI w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) (h_xC30 : x_xC30 * ((qxC30D w c e s ν : ℝ) : ℂ) = ((qxC30R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxC30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma32_4D w c e s ν : ℝ) : ℂ) = ((qma32_4R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma32_4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : ((2:ℂ) * ((fS4 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (2 * (fS4 s ν) : ℝ) ≠ 0 := mul_ne_zero ((by norm_num : (2:ℝ) ≠ 0)) (fS4_ne s hν)
    exact_mod_cast h
  have hs_Zf := rep_star h_Zf
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama32u4r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama32u4i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma32_4D w c e s ν * (2 * (fS4 s ν)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qZfD w c e s ν *
      qxC30D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qZfD, qma32_4D, qxC30D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * star x_Zf * x_xC30) * hD0 + ((1:ℂ) * x_xC30 * ((qxC30D w c e s ν :
      ℝ) : ℂ)) * hs_Zf + ((1:ℂ) * (((qZfR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qZfI w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xC30 - hr - I * hi + ((-1:ℂ) * ((qZfI w c e s ν
      α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxC30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32u5i0 (e s ν : ℝ) : ℝ :=
  4 * e ^ (4:ℕ) * ν + 8 * e ^ (3:ℕ) * s * ν + 4 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν
  - 12 * e ^ (2:ℕ) * ν ^ (3:ℕ) - 12 * e * s * ν ^ (3:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32u5r0 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (5:ℕ)) - 8 * e ^ (4:ℕ) * s - 4 * e ^ (3:ℕ) * s ^ (2:ℕ) + 12 * e ^ (3:ℕ) * ν ^ (2:ℕ)
  + 12 * e ^ (2:ℕ) * s * ν ^ (2:ℕ)
/-- Real part of the numerator of `ma32_5`. -/
def qma32_5R (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pma32u5r0 e s ν * w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ)
  + pma31u11r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * k * V ^ (2:ℕ)
  + pma31u11r5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ)
  - pv00r1 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma32_5`. -/
def qma32_5I (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pma32u5i0 e s ν * w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ)
  + pma31u11i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * k * V ^ (2:ℕ)
  + pma31u11i5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pma31u11i6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Denominator of `ma32_5`. -/
def qma32_5D (_w _c _e s ν : ℝ) : ℝ := 27 * ν ^ (6:ℕ) * s * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32_5`. -/
@[tmio M, powerlib_domain] private theorem ima32u5c0 (e s ν : ℝ) :
    (pma32u5i0 e s ν =
      pv00r0 e s ν * pu1r0 e s ν) := by
  simp only [pma32u5i0, pu1r0, pv00r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32_5`. -/
@[tmio M, powerlib_domain] private theorem ima32u5c4 (e s ν : ℝ) :
    (pma32u5r0 e s ν =
      -(pv00r0 e s ν * pr0r0 e s ν)) := by
  simp only [pma32u5r0, pr0r0, pv00r0]; ring
/-- The real part of the step `ma32_5`. -/
@[tmio M, powerlib_domain] private theorem ama32u5r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma32_5R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qZ3cR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qZ3cI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima32u5c4_0 := ima32u5c4 e s ν
  have hima32u5c5_0 := ima31u11c10 e s ν
  have hima32u5c6_0 := ima31u11c12 e s ν
  have hima32u5c7_0 := ima31u11c13 e s ν
  simp only [qZ3cI, qZ3cR, qma32_5R, qr0I, qr0R]
  linear_combination w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ) * hima32u5c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * k * V ^ (2:ℕ) * hima32u5c5_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ) * hima32u5c6_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hima32u5c7_0
/-- The imaginary part of the step `ma32_5`. -/
@[tmio M, powerlib_domain] private theorem ama32u5i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma32_5I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qZ3cR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qZ3cI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hima32u5c0_0 := ima32u5c0 e s ν
  have hima32u5c1_0 := ima31u11c3 e s ν
  have hima32u5c2_0 := ima31u11c5 e s ν
  have hima32u5c3_0 := ima31u11c6 e s ν
  simp only [qZ3cI, qZ3cR, qma32_5I, qr0I, qr0R]
  linear_combination w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ) * hima32u5c0_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * k * V ^ (2:ℕ) * hima32u5c1_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ) * hima32u5c2_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hima32u5c3_0
/-- The closed form of the step `ma32_5` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma32u5 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_Z3c x_r0 :
    ℂ) (hX : X = (1:ℂ) * x_Z3c * x_r0) (h_Z3c : x_Z3c * ((qZ3cD w c e s ν : ℝ) : ℂ) = ((qZ3cR w c e
    s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZ3cI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_r0 : x_r0 * ((qr0D w c e s ν : ℝ) : ℂ) = ((qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma32_5D w c e s ν : ℝ) : ℂ) = ((qma32_5R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma32_5I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama32u5r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama32u5i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma32_5D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qZ3cD w c e s ν * qr0D w c e
      s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qZ3cD, qma32_5D, qr0D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_Z3c * x_r0) * hD0 + ((1:ℂ) * x_r0 * ((qr0D w c e s ν : ℝ) : ℂ)) *
      h_Z3c + ((1:ℂ) * (((qZ3cR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZ3cI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_r0 - hr - I * hi + ((1:ℂ) * ((qZ3cI w c e s ν α β γ α₂ β₂
      γ₂ α₃ k V : ℝ) : ℂ) * ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) * Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32i0 (e s ν : ℝ) : ℝ :=
  42 * e ^ (5:ℕ) * s ^ (13:ℕ) + 1124 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 15388 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 85808 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 138330 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 13980 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 94608 * e ^ (5:ℕ) * s * ν ^ (12:ℕ) + 42 * e ^ (4:ℕ) * s ^ (14:ℕ)
  + 1921 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 40660 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 286974 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 631702 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 406009 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 222948 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 20736 * e ^ (4:ℕ) * ν ^ (14:ℕ) + 1424 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 41179 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 316936 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 741730 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 425492 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 199365 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 234036 * e ^ (3:ℕ) * s * ν ^ (14:ℕ)
  + 690 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ) + 14951 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 84308 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) + 2146 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 691514 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) - 1165089 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 405540 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 62208 * e ^ (2:ℕ) * ν ^ (16:ℕ)
  - 2970 * e * s ^ (13:ℕ) * ν ^ (4:ℕ) - 51849 * e * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 339732 * e * s ^ (9:ℕ) * ν ^ (8:ℕ) - 944334 * e * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 1058886 * e * s ^ (5:ℕ) * ν ^ (12:ℕ) - 236385 * e * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 52164 * e * s * ν ^ (16:ℕ) - 376 * s ^ (14:ℕ) * ν ^ (4:ℕ) - 4826 * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 25984 * s ^ (10:ℕ) * ν ^ (8:ℕ) - 74268 * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 59088 * s ^ (6:ℕ) * ν ^ (12:ℕ) + 47142 * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 93960 * s ^ (2:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32i1 (e s ν : ℝ) : ℝ :=
  24 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ) + 696 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 7632 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) + 39408 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 97464 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) + 103896 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 38880 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 352 * e * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 7840 * e * s ^ (11:ℕ) * ν ^ (6:ℕ) + 57408 * e * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 155200 * e * s ^ (7:ℕ) * ν ^ (10:ℕ) + 157408 * e * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 41760 * e * s ^ (3:ℕ) * ν ^ (14:ℕ) - 10368 * e * s * ν ^ (16:ℕ) + 280 * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 6136 * s ^ (12:ℕ) * ν ^ (6:ℕ) + 43728 * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 113008 * s ^ (8:ℕ) * ν ^ (10:ℕ) + 115384 * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 37656 * s ^ (4:ℕ) * ν ^ (14:ℕ) - 2592 * s ^ (2:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32i2 (e s ν : ℝ) : ℝ :=
  21 * e ^ (3:ℕ) * s ^ (13:ℕ) + 562 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 7694 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 42904 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 69165 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 6990 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 47304 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) + 293 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  + 11320 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) + 92446 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 215548 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 156485 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 85716 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) - 10368 * e ^ (2:ℕ) * ν ^ (14:ℕ)
  + 277 * e * s ^ (13:ℕ) * ν ^ (2:ℕ) + 9650 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 82958 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) + 237464 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 233005 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) + 8142 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 12744 * e * s * ν ^ (14:ℕ) + 837 * s ^ (12:ℕ) * ν ^ (4:ℕ) + 10904 * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 42718 * s ^ (8:ℕ) * ν ^ (8:ℕ) + 29372 * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 60699 * s ^ (4:ℕ) * ν ^ (12:ℕ) + 16308 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32i3 (e s ν : ℝ) : ℝ :=
  -(21 * e ^ (2:ℕ) * s ^ (13:ℕ)) - 562 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 7694 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 42904 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 69165 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 6990 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 47304 * e ^ (2:ℕ) * s * ν ^ (12:ℕ) - 352 * e * s ^ (12:ℕ) * ν ^ (2:ℕ)
  - 10784 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) - 88512 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 240832 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) - 228704 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 55584 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) + 10368 * e * ν ^ (14:ℕ) - 312 * s ^ (13:ℕ) * ν ^ (2:ℕ)
  - 7845 * s ^ (11:ℕ) * ν ^ (4:ℕ) - 62792 * s ^ (9:ℕ) * ν ^ (6:ℕ) - 187774 * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 200948 * s ^ (5:ℕ) * ν ^ (10:ℕ) - 3237 * s ^ (3:ℕ) * ν ^ (12:ℕ) - 8532 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32r0 (e s ν : ℝ) : ℝ :=
  -(654 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν) - 16704 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 135316 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 416648 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 473422 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 23400 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 5184 * e ^ (5:ℕ) * ν ^ (13:ℕ) - 1251 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν
  - 32766 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 264450 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 789864 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 839115 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 29502 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 90504 * e ^ (4:ℕ) * s * ν ^ (13:ℕ)
  - 597 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν - 14462 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  - 85166 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) - 22912 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 585251 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) + 1003782 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 362088 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) - 31104 * e ^ (3:ℕ) * ν ^ (15:ℕ)
  + 1964 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ) + 47515 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 347536 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ) + 814546 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 539408 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ) - 59157 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ)
  - 159732 * e ^ (2:ℕ) * s * ν ^ (15:ℕ) + 427 * e * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 4048 * e * s ^ (12:ℕ) * ν ^ (5:ℕ) + 1170 * e * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 98156 * e * s ^ (8:ℕ) * ν ^ (9:ℕ) - 262229 * e * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 141036 * e * s ^ (4:ℕ) * ν ^ (13:ℕ) - 149040 * e * s ^ (2:ℕ) * ν ^ (15:ℕ)
  + 46656 * e * ν ^ (17:ℕ) - 1137 * s ^ (13:ℕ) * ν ^ (5:ℕ) - 11623 * s ^ (11:ℕ) * ν ^ (7:ℕ)
  - 29294 * s ^ (9:ℕ) * ν ^ (9:ℕ) + 4154 * s ^ (7:ℕ) * ν ^ (11:ℕ) + 32475 * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 111699 * s ^ (3:ℕ) * ν ^ (15:ℕ) + 26244 * s * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32r1 (e s ν : ℝ) : ℝ :=
  -(280 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ)) - 6136 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ)
  - 43728 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ) - 113008 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 115384 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ) - 37656 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 2592 * e ^ (2:ℕ) * s * ν ^ (15:ℕ) - 256 * e * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 5440 * e * s ^ (12:ℕ) * ν ^ (5:ℕ) - 36096 * e * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 73600 * e * s ^ (8:ℕ) * ν ^ (9:ℕ) - 17920 * e * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 66240 * e * s ^ (4:ℕ) * ν ^ (13:ℕ) + 41472 * e * s ^ (2:ℕ) * ν ^ (15:ℕ)
  + 72 * s ^ (13:ℕ) * ν ^ (5:ℕ) + 1704 * s ^ (11:ℕ) * ν ^ (7:ℕ) + 13680 * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 42192 * s ^ (7:ℕ) * ν ^ (11:ℕ) + 42024 * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 4104 * s ^ (3:ℕ) * ν ^ (15:ℕ) - 7776 * s * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32r2 (e s ν : ℝ) : ℝ :=
  -(327 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν) - 8352 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 67658 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 208324 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 236711 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 11700 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 2592 * e ^ (3:ℕ) * ν ^ (13:ℕ) - 306 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν
  - 8627 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 70868 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 208138 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 196918 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 55989 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 33588 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  - 871 * e * s ^ (12:ℕ) * ν ^ (3:ℕ) - 7936 * e * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 17930 * e * s ^ (8:ℕ) * ν ^ (7:ℕ) - 22148 * e * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 19527 * e * s ^ (4:ℕ) * ν ^ (11:ℕ) + 57708 * e * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 7776 * e * ν ^ (15:ℕ) - 50 * s ^ (13:ℕ) * ν ^ (3:ℕ) + 461 * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 4396 * s ^ (9:ℕ) * ν ^ (7:ℕ) - 13578 * s ^ (7:ℕ) * ν ^ (9:ℕ) - 33078 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  + 57141 * s ^ (3:ℕ) * ν ^ (13:ℕ) - 972 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma32r3 (e s ν : ℝ) : ℝ :=
  327 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν + 8352 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 67658 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 208324 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 236711 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) + 11700 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 2592 * e ^ (2:ℕ) * ν ^ (13:ℕ) + 291 * e * s ^ (13:ℕ) * ν + 7283 * e * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 55098 * e * s ^ (9:ℕ) * ν ^ (5:ℕ) + 144870 * e * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 131783 * e * s ^ (5:ℕ) * ν ^ (9:ℕ) - 3753 * e * s ^ (3:ℕ) * ν ^ (11:ℕ)
  - 38772 * e * s * ν ^ (13:ℕ) - 25 * s ^ (12:ℕ) * ν ^ (3:ℕ) - 2432 * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 20854 * s ^ (8:ℕ) * ν ^ (7:ℕ) - 32508 * s ^ (6:ℕ) * ν ^ (9:ℕ) + 8007 * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 43884 * s ^ (2:ℕ) * ν ^ (13:ℕ) + 7776 * ν ^ (15:ℕ)
/-- Real part of the numerator of `ma32`. -/
def qma32R (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pma32r0 e s ν * w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ)
  + pma32r1 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * k * V ^ (2:ℕ)
  + pma32r2 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pma32r3 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma32`. -/
def qma32I (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pma32i0 e s ν * w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ)
  + pma32i1 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * k * V ^ (2:ℕ)
  + pma32i2 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pma32i3 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Denominator of `ma32`. -/
def qma32D (_w _c _e s ν : ℝ) : ℝ := 3456 * ν ^ (7:ℕ) * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32`. -/
@[tmio M, powerlib_domain] private theorem ima32c0 (e s ν : ℝ) :
    (pma32i0 e s ν =
      4 * s * (fS9 s ν) ^ (2:ℕ) * pma32u0i0 e s ν + s * (fS1 s ν) ^ (2:ℕ) * pma32u1i0 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma32u2i0 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma32u3i0 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma32u4i0 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma32u5i0 e s ν) := by
  simp only [fS1, fS4, fS9, pma32i0, pma32u0i0, pma32u1i0, pma32u2i0, pma32u3i0, pma32u4i0,
      pma32u5i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32`. -/
@[tmio M, powerlib_domain] private theorem ima32c1 (e s ν : ℝ) :
    (pma32i1 e s ν =
      24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u7i3 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11i3 e s ν) := by
  simp only [fS1, fS4, fS9, pma31u11i3, pma31u7i3, pma32i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32`. -/
@[tmio M, powerlib_domain] private theorem ima32c2 (e s ν : ℝ) :
    (pma32i2 e s ν =
      4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u0i3 e s ν + s * (fS1 s ν) ^ (2:ℕ) * pma31u3i3 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u5i3 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u7i5 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u9i3 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11i5 e s ν) := by
  simp only [fS1, fS4, fS9, pma31u0i3, pma31u11i5, pma31u3i3, pma31u5i3, pma31u7i5, pma31u9i3,
      pma32i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32`. -/
@[tmio M, powerlib_domain] private theorem ima32c3 (e s ν : ℝ) :
    (pma32i3 e s ν =
      4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u0i4 e s ν + s * (fS1 s ν) ^ (2:ℕ) * pma31u3i4 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u5i4 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pxC10i0 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u9i4 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11i6 e s ν) := by
  simp only [fS1, fS4, fS9, pma31u0i4, pma31u11i6, pma31u3i4, pma31u5i4, pma31u9i4, pma32i3,
      pxC10i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32`. -/
@[tmio M, powerlib_domain] private theorem ima32c4 (e s ν : ℝ) :
    (pma32r0 e s ν =
      4 * s * (fS9 s ν) ^ (2:ℕ) * pma32u0r0 e s ν + s * (fS1 s ν) ^ (2:ℕ) * pma32u1r0 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma32u2r0 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma32u3r0 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma32u4r0 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma32u5r0 e s ν) := by
  simp only [fS1, fS4, fS9, pma32r0, pma32u0r0, pma32u1r0, pma32u2r0, pma32u3r0, pma32u4r0,
      pma32u5r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32`. -/
@[tmio M, powerlib_domain] private theorem ima32c5 (e s ν : ℝ) :
    (pma32r1 e s ν =
      24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u7r3 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11r3 e s ν) := by
  simp only [fS1, fS4, fS9, pma31u11r3, pma31u7r3, pma32r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32`. -/
@[tmio M, powerlib_domain] private theorem ima32c6 (e s ν : ℝ) :
    (pma32r2 e s ν =
      4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u0r3 e s ν + s * (fS1 s ν) ^ (2:ℕ) * pma31u3r3 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u5r3 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pma31u7r5 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u9r3 e s ν
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u11r5 e s ν) := by
  simp only [fS1, fS4, fS9, pma31u0r3, pma31u11r5, pma31u3r3, pma31u5r3, pma31u7r5, pma31u9r3,
      pma32r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma32`. -/
@[tmio M, powerlib_domain] private theorem ima32c7 (e s ν : ℝ) :
    (pma32r3 e s ν =
      4 * s * (fS9 s ν) ^ (2:ℕ) * pma31u0r4 e s ν + s * (fS1 s ν) ^ (2:ℕ) * pma31u3r4 e s ν
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * pma31u5r4 e s ν
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ) * pxC10r0 e s ν
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * pma31u9r4 e s ν
      - 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * pv00r1 e s ν) := by
  simp only [fS1, fS4, fS9, pma31u0r4, pma31u3r4, pma31u5r4, pma31u9r4, pma32r3, pv00r1, pxC10r0];
      ring
/-- The real part of the step `ma32`. -/
@[tmio M, powerlib_domain] private theorem ama32r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      4 * s * (fS9 s ν) ^ (2:ℕ) * qma32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + s * (fS1 s ν) ^ (2:ℕ) * qma32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * qma32_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ)
      * qma32_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * qma32_4R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * qma32_5R w c e s ν α β γ α₂ β₂ γ₂ α₃ k
          V := by
  have hima32c4_0 := ima32c4 e s ν
  have hima32c5_0 := ima32c5 e s ν
  have hima32c6_0 := ima32c6 e s ν
  have hima32c7_0 := ima32c7 e s ν
  simp only [qma32R, qma32_0R, qma32_1R, qma32_2R, qma32_3R, qma32_4R, qma32_5R]
  linear_combination w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ) * hima32c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * k * V ^ (2:ℕ) * hima32c5_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ) * hima32c6_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hima32c7_0
/-- The imaginary part of the step `ma32`. -/
@[tmio M, powerlib_domain] private theorem ama32i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qma32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      4 * s * (fS9 s ν) ^ (2:ℕ) * qma32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + s * (fS1 s ν) ^ (2:ℕ) * qma32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 16 * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν) ^ (2:ℕ) * qma32_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 24 * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) * (fS9 s ν) ^ (2:ℕ)
      * qma32_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 8 * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) * qma32_4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 128 * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) ^ (2:ℕ) * qma32_5I w c e s ν α β γ α₂ β₂ γ₂ α₃ k
          V := by
  have hima32c0_0 := ima32c0 e s ν
  have hima32c1_0 := ima32c1 e s ν
  have hima32c2_0 := ima32c2 e s ν
  have hima32c3_0 := ima32c3 e s ν
  simp only [qma32I, qma32_0I, qma32_1I, qma32_2I, qma32_3I, qma32_4I, qma32_5I]
  linear_combination w ^ (3:ℕ) * c * β * γ * k * V ^ (2:ℕ) * hima32c0_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * k * V ^ (2:ℕ) * hima32c1_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * k * V ^ (2:ℕ) * hima32c2_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hima32c3_0
/-- The closed form of the step `ma32` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gma32 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_ma32_0
    x_ma32_1 x_ma32_2 x_ma32_3 x_ma32_4 x_ma32_5 : ℂ) (hX : X = (1:ℂ) * x_ma32_0 + (1:ℂ) * x_ma32_1
    + (1:ℂ) * x_ma32_2 + (1:ℂ) * x_ma32_3 + (1:ℂ) * x_ma32_4 + (1:ℂ) * x_ma32_5) (h_ma32_0 :
    x_ma32_0 * ((qma32_0D w c e s ν : ℝ) : ℂ) = ((qma32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    ℂ) + ((qma32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_ma32_1 : x_ma32_1 *
    ((qma32_1D w c e s ν : ℝ) : ℂ) = ((qma32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qma32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_ma32_2 : x_ma32_2 * ((qma32_2D w c
    e s ν : ℝ) : ℂ) = ((qma32_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qma32_2I w c e s ν α
    β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_ma32_3 : x_ma32_3 * ((qma32_3D w c e s ν : ℝ) : ℂ) =
    ((qma32_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qma32_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) (h_ma32_4 : x_ma32_4 * ((qma32_4D w c e s ν : ℝ) : ℂ) = ((qma32_4R w c e s ν α
    β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qma32_4I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_ma32_5 : x_ma32_5 * ((qma32_5D w c e s ν : ℝ) : ℂ) = ((qma32_5R w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qma32_5I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qma32D w c e s ν : ℝ) : ℂ) = ((qma32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qma32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (ama32r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (ama32i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qma32D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((4:ℝ) * s * (fS9 s ν) ^ (2:ℕ) * qma32_0D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma32D, qma32_0D]; ring)
  push_cast at hD0
  have hD1 : ((qma32D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * s * (fS1 s ν) ^ (2:ℕ) * qma32_1D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma32D, qma32_1D]; ring)
  push_cast at hD1
  have hD2 : ((qma32D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((16:ℝ) * s * (fS1 s ν) ^ (2:ℕ) * (fS9 s ν)
      ^ (2:ℕ) * qma32_2D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma32D, qma32_2D]; ring)
  push_cast at hD2
  have hD3 : ((qma32D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((24:ℝ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) *
      (fS9 s ν) ^ (2:ℕ) * qma32_3D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma32D, qma32_3D]; ring)
  push_cast at hD3
  have hD4 : ((qma32D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((8:ℝ) * s * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν) *
      qma32_4D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma32D, qma32_4D]; ring)
  push_cast at hD4
  have hD5 : ((qma32D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((128:ℝ) * ν * (fS1 s ν) ^ (4:ℕ) * (fS9 s ν)
      ^ (2:ℕ) * qma32_5D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qma32D, qma32_5D]; ring)
  push_cast at hD5
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_ma32_0) * hD0 + ((4:ℂ) * ((s : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ) ^
      (2:ℕ)) * h_ma32_0 + ((1:ℂ) * x_ma32_1) * hD1 + ((1:ℂ) * ((s : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ) ^
      (2:ℕ)) * h_ma32_1 + ((1:ℂ) * x_ma32_2) * hD2 + ((16:ℂ) * ((s : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ)
      ^ (2:ℕ) * ((fS9 s ν : ℝ) : ℂ) ^ (2:ℕ)) * h_ma32_2 + ((1:ℂ) * x_ma32_3) * hD3 + ((24:ℂ) *
      ((fS1 s ν : ℝ) : ℂ) ^ (2:ℕ) * ((fS4 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ) ^ (2:ℕ)) * h_ma32_3 +
      ((1:ℂ) * x_ma32_4) * hD4 + ((8:ℂ) * ((s : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (4:ℕ) * ((fS9 s ν :
      ℝ) : ℂ)) * h_ma32_4 + ((1:ℂ) * x_ma32_5) * hD5 + ((128:ℂ) * ((ν : ℝ) : ℂ) * ((fS1 s ν : ℝ) :
      ℂ) ^ (4:ℕ) * ((fS9 s ν : ℝ) : ℂ) ^ (2:ℕ)) * h_ma32_5 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0i0 (e s ν : ℝ) : ℝ :=
  1296 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ) + 18576 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ)
  - 69984 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ) - 2150496 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ)
  - 9881136 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ) - 9590832 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ)
  + 13592448 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ) - 559872 * e ^ (3:ℕ) * s * ν ^ (21:ℕ)
  + 1296 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (7:ℕ) + 1296 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (9:ℕ)
  - 484704 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (11:ℕ) - 5419872 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (13:ℕ)
  - 17816112 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (15:ℕ) - 470448 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (17:ℕ)
  + 55147392 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (19:ℕ) - 5038848 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (21:ℕ)
  - 19440 * e * s ^ (15:ℕ) * ν ^ (9:ℕ) - 451440 * e * s ^ (13:ℕ) * ν ^ (11:ℕ)
  - 3290976 * e * s ^ (11:ℕ) * ν ^ (13:ℕ) - 5440608 * e * s ^ (9:ℕ) * ν ^ (15:ℕ)
  + 22943952 * e * s ^ (7:ℕ) * ν ^ (17:ℕ) + 60579792 * e * s ^ (5:ℕ) * ν ^ (19:ℕ)
  - 13281408 * e * s ^ (3:ℕ) * ν ^ (21:ℕ) - 559872 * e * s * ν ^ (23:ℕ)
  - 2160 * s ^ (16:ℕ) * ν ^ (9:ℕ) - 36720 * s ^ (14:ℕ) * ν ^ (11:ℕ)
  - 21600 * s ^ (12:ℕ) * ν ^ (13:ℕ) + 2494368 * s ^ (10:ℕ) * ν ^ (15:ℕ)
  + 13823568 * s ^ (8:ℕ) * ν ^ (17:ℕ) + 19024848 * s ^ (6:ℕ) * ν ^ (19:ℕ)
  - 8802432 * s ^ (4:ℕ) * ν ^ (21:ℕ) - 559872 * s ^ (2:ℕ) * ν ^ (23:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0i1 (e s ν : ℝ) : ℝ :=
  1668 * e ^ (7:ℕ) * s ^ (13:ℕ) * ν + 42020 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 323832 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) + 862152 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 645428 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) - 274092 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  - 340848 * e ^ (7:ℕ) * s * ν ^ (13:ℕ) + 4884 * e ^ (6:ℕ) * s ^ (14:ℕ) * ν
  + 123476 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) + 930296 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 2270376 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) + 1004996 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 1837372 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) - 1331856 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 51840 * e ^ (6:ℕ) * ν ^ (15:ℕ) + 4764 * e ^ (5:ℕ) * s ^ (15:ℕ) * ν
  + 119049 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ) + 806941 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 1186014 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ) - 2193162 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 4909547 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ) - 1499103 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 723924 * e ^ (5:ℕ) * s * ν ^ (15:ℕ) + 1548 * e ^ (4:ℕ) * s ^ (16:ℕ) * ν
  + 38075 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ) + 171599 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ)
  - 553990 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ) - 3279094 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  - 2945185 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ) + 1226507 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 1477980 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) - 103680 * e ^ (4:ℕ) * ν ^ (17:ℕ)
  + 2339 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ) + 11585 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ)
  - 79984 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ) - 391030 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  - 121069 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ) + 1162925 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 1670154 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 687960 * e ^ (3:ℕ) * s * ν ^ (17:ℕ)
  + 1857 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ) + 39457 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ)
  + 157590 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ) - 597150 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 3023075 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ) - 1860147 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 2553948 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ) + 1952640 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ)
  - 155520 * e ^ (2:ℕ) * ν ^ (19:ℕ) - 697 * e * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 98308 * e * s ^ (13:ℕ) * ν ^ (7:ℕ) - 965865 * e * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 2302684 * e * s ^ (9:ℕ) * ν ^ (11:ℕ) - 20059 * e * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 3529740 * e * s ^ (5:ℕ) * ν ^ (15:ℕ) + 1821501 * e * s ^ (3:ℕ) * ν ^ (17:ℕ)
  - 293868 * e * s * ν ^ (19:ℕ) + 309 * s ^ (16:ℕ) * ν ^ (5:ℕ) - 4102 * s ^ (14:ℕ) * ν ^ (7:ℕ)
  - 33381 * s ^ (12:ℕ) * ν ^ (9:ℕ) + 198240 * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 1268411 * s ^ (8:ℕ) * ν ^ (13:ℕ) + 1840050 * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 660501 * s ^ (4:ℕ) * ν ^ (17:ℕ) - 138348 * s ^ (2:ℕ) * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0i2 (e s ν : ℝ) : ℝ :=
  1056 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ) + 22944 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ)
  + 158400 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ) + 351552 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  + 96672 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ) - 336096 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 217728 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 2064 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  + 43648 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) + 282448 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 482112 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ) - 396368 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 1278848 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ) - 604944 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ)
  + 36288 * e ^ (3:ℕ) * s * ν ^ (17:ℕ) + 1008 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (3:ℕ)
  + 17856 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (5:ℕ) + 60912 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ)
  - 324288 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ) - 1639728 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  - 1726272 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ) - 34992 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  + 419904 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) - 2544 * e * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 53376 * e * s ^ (13:ℕ) * ν ^ (7:ℕ) - 336816 * e * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 487104 * e * s ^ (9:ℕ) * ν ^ (11:ℕ) + 902064 * e * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 2123136 * e * s ^ (5:ℕ) * ν ^ (15:ℕ) + 973296 * e * s ^ (3:ℕ) * ν ^ (17:ℕ)
  - 46656 * e * s * ν ^ (19:ℕ) + 304 * s ^ (16:ℕ) * ν ^ (5:ℕ) + 9760 * s ^ (14:ℕ) * ν ^ (7:ℕ)
  + 118032 * s ^ (12:ℕ) * ν ^ (9:ℕ) + 659584 * s ^ (10:ℕ) * ν ^ (11:ℕ)
  + 1685584 * s ^ (8:ℕ) * ν ^ (13:ℕ) + 1770912 * s ^ (6:ℕ) * ν ^ (15:ℕ)
  + 589680 * s ^ (4:ℕ) * ν ^ (17:ℕ) - 46656 * s ^ (2:ℕ) * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0i3 (e s ν : ℝ) : ℝ :=
  1668 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν + 42020 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 323832 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) + 862152 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 645428 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) - 274092 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  - 340848 * e ^ (5:ℕ) * s * ν ^ (13:ℕ) + 3276 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν
  + 83836 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) + 621624 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 1397688 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) + 162556 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 1881780 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) - 1141056 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 46656 * e ^ (4:ℕ) * ν ^ (15:ℕ) + 1608 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν
  + 41802 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ) + 243330 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ)
  - 89844 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ) - 2488692 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 3686142 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ) - 1132086 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 358344 * e ^ (3:ℕ) * s * ν ^ (15:ℕ) + 890 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 41126 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) - 512804 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 1369036 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ) - 397550 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 1398610 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ) + 861624 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ)
  - 36288 * e ^ (2:ℕ) * ν ^ (17:ℕ) + 904 * e * s ^ (15:ℕ) * ν ^ (3:ℕ)
  + 13382 * e * s ^ (13:ℕ) * ν ^ (5:ℕ) + 118046 * e * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 684052 * e * s ^ (9:ℕ) * ν ^ (9:ℕ) + 1767812 * e * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 1780046 * e * s ^ (5:ℕ) * ν ^ (13:ℕ) + 660918 * e * s ^ (3:ℕ) * ν ^ (15:ℕ)
  + 70200 * e * s * ν ^ (17:ℕ) + 46 * s ^ (14:ℕ) * ν ^ (5:ℕ) + 5470 * s ^ (12:ℕ) * ν ^ (7:ℕ)
  + 47268 * s ^ (10:ℕ) * ν ^ (9:ℕ) + 86908 * s ^ (8:ℕ) * ν ^ (11:ℕ)
  + 49558 * s ^ (6:ℕ) * ν ^ (13:ℕ) + 110982 * s ^ (4:ℕ) * ν ^ (15:ℕ)
  + 106488 * s ^ (2:ℕ) * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0i4 (e s ν : ℝ) : ℝ :=
  352 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ) + 7648 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ)
  + 52800 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ) + 117184 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  + 32224 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ) - 112032 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 72576 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 352 * e * s ^ (15:ℕ) * ν ^ (3:ℕ)
  + 7104 * e * s ^ (13:ℕ) * ν ^ (5:ℕ) + 40352 * e * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 21760 * e * s ^ (9:ℕ) * ν ^ (9:ℕ) - 248160 * e * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 423232 * e * s ^ (5:ℕ) * ν ^ (13:ℕ) - 176544 * e * s ^ (3:ℕ) * ν ^ (15:ℕ)
  + 10368 * e * s * ν ^ (17:ℕ) - 544 * s ^ (14:ℕ) * ν ^ (5:ℕ) - 12448 * s ^ (12:ℕ) * ν ^ (7:ℕ)
  - 95424 * s ^ (10:ℕ) * ν ^ (9:ℕ) - 280384 * s ^ (8:ℕ) * ν ^ (11:ℕ)
  - 311200 * s ^ (6:ℕ) * ν ^ (13:ℕ) - 103968 * s ^ (4:ℕ) * ν ^ (15:ℕ)
  + 10368 * s ^ (2:ℕ) * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0i5 (e s ν : ℝ) : ℝ :=
  -(1056 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν) - 26440 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ)
  - 203904 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) - 531312 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 310336 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) + 283512 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  + 241056 * e ^ (4:ℕ) * s * ν ^ (13:ℕ) - 1857 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν
  - 45445 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) - 329374 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 691962 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) + 150371 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 1196879 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) + 598860 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 41472 * e ^ (3:ℕ) * ν ^ (15:ℕ) - 801 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν
  - 19642 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ) - 123231 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ)
  - 75696 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ) + 800945 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 1240494 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ) + 353007 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ)
  - 115236 * e ^ (2:ℕ) * s * ν ^ (15:ℕ) - 1410 * e * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 15934 * e * s ^ (12:ℕ) * ν ^ (5:ℕ) - 62044 * e * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 133836 * e * s ^ (8:ℕ) * ν ^ (9:ℕ) - 215050 * e * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 37366 * e * s ^ (4:ℕ) * ν ^ (13:ℕ) + 112104 * e * s ^ (2:ℕ) * ν ^ (15:ℕ)
  + 20736 * e * ν ^ (17:ℕ) - 458 * s ^ (15:ℕ) * ν ^ (3:ℕ) - 8231 * s ^ (13:ℕ) * ν ^ (5:ℕ)
  - 53233 * s ^ (11:ℕ) * ν ^ (7:ℕ) - 116858 * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 33172 * s ^ (7:ℕ) * ν ^ (11:ℕ) + 345317 * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 233079 * s ^ (3:ℕ) * ν ^ (15:ℕ) - 7668 * s * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0i6 (e s ν : ℝ) : ℝ :=
  -(96 * e * s ^ (14:ℕ) * ν ^ (3:ℕ)) - 2208 * e * s ^ (12:ℕ) * ν ^ (5:ℕ)
  - 16704 * e * s ^ (10:ℕ) * ν ^ (7:ℕ) - 43584 * e * s ^ (8:ℕ) * ν ^ (9:ℕ)
  - 14304 * e * s ^ (6:ℕ) * ν ^ (11:ℕ) + 45792 * e * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 31104 * e * s ^ (2:ℕ) * ν ^ (15:ℕ) - 24 * s ^ (15:ℕ) * ν ^ (3:ℕ)
  - 432 * s ^ (13:ℕ) * ν ^ (5:ℕ) - 1320 * s ^ (11:ℕ) * ν ^ (7:ℕ) + 12288 * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 69912 * s ^ (7:ℕ) * ν ^ (11:ℕ) + 91920 * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 27432 * s ^ (3:ℕ) * ν ^ (15:ℕ) - 7776 * s * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0i7 (e s ν : ℝ) : ℝ :=
  417 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν + 10505 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 80958 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) + 215538 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 161357 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) - 68523 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  - 85212 * e ^ (3:ℕ) * s * ν ^ (13:ℕ) + 417 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν
  + 11049 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) + 78238 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 131250 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) - 169971 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 481547 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) - 237564 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 10368 * e ^ (2:ℕ) * ν ^ (15:ℕ) + 609 * e * s ^ (13:ℕ) * ν ^ (3:ℕ)
  - 4279 * e * s ^ (11:ℕ) * ν ^ (5:ℕ) - 106818 * e * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 402318 * e * s ^ (7:ℕ) * ν ^ (9:ℕ) - 495091 * e * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 203883 * e * s ^ (3:ℕ) * ν ^ (13:ℕ) - 9180 * e * s * ν ^ (15:ℕ) + 65 * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 1559 * s ^ (12:ℕ) * ν ^ (5:ℕ) - 22530 * s ^ (10:ℕ) * ν ^ (7:ℕ) - 70990 * s ^ (8:ℕ) * ν ^ (9:ℕ)
  - 82067 * s ^ (6:ℕ) * ν ^ (11:ℕ) - 51531 * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 19548 * s ^ (2:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0i8 (e s ν : ℝ) : ℝ :=
  -(528 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν) - 13220 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ)
  - 101952 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) - 265656 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 155168 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) + 141756 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  + 120528 * e ^ (2:ℕ) * s * ν ^ (13:ℕ) - 423 * e * s ^ (14:ℕ) * ν
  - 9991 * e * s ^ (12:ℕ) * ν ^ (3:ℕ) - 62698 * e * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 45390 * e * s ^ (8:ℕ) * ν ^ (7:ℕ) + 374069 * e * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 625925 * e * s ^ (4:ℕ) * ν ^ (11:ℕ) + 241452 * e * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 18144 * e * ν ^ (15:ℕ) + 523 * s ^ (13:ℕ) * ν ^ (3:ℕ) + 16031 * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 139914 * s ^ (9:ℕ) * ν ^ (7:ℕ) + 424174 * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 457247 * s ^ (5:ℕ) * ν ^ (11:ℕ) + 161475 * s ^ (3:ℕ) * ν ^ (13:ℕ) + 3996 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0i9 (e s ν : ℝ) : ℝ :=
  111 * e * s ^ (13:ℕ) * ν + 2715 * e * s ^ (11:ℕ) * ν ^ (3:ℕ) + 20994 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 50118 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) - 6189 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 73233 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) - 35316 * e * s * ν ^ (13:ℕ) + 21 * s ^ (14:ℕ) * ν
  + 345 * s ^ (12:ℕ) * ν ^ (3:ℕ) - 306 * s ^ (10:ℕ) * ν ^ (5:ℕ) - 26526 * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 113679 * s ^ (6:ℕ) * ν ^ (9:ℕ) - 124395 * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 28836 * s ^ (2:ℕ) * ν ^ (13:ℕ) + 7776 * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0r0 (e s ν : ℝ) : ℝ :=
  6912 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ) + 162432 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ)
  + 1219968 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ) + 2395008 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ)
  - 6383232 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ) - 19160064 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ)
  + 4478976 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ) + 10368 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (8:ℕ)
  + 217728 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (10:ℕ) + 1171584 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (12:ℕ)
  - 2249856 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (14:ℕ) - 30087936 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (16:ℕ)
  - 47775744 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (18:ℕ) + 26873856 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (20:ℕ)
  + 3456 * e * s ^ (16:ℕ) * ν ^ (8:ℕ) + 44928 * e * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 300672 * e * s ^ (12:ℕ) * ν ^ (12:ℕ) - 6694272 * e * s ^ (10:ℕ) * ν ^ (14:ℕ)
  - 29244672 * e * s ^ (8:ℕ) * ν ^ (16:ℕ) - 25878528 * e * s ^ (6:ℕ) * ν ^ (18:ℕ)
  + 44789760 * e * s ^ (4:ℕ) * ν ^ (20:ℕ) - 10368 * s ^ (15:ℕ) * ν ^ (10:ℕ)
  - 252288 * s ^ (13:ℕ) * ν ^ (12:ℕ) - 2049408 * s ^ (11:ℕ) * ν ^ (14:ℕ)
  - 5539968 * s ^ (9:ℕ) * ν ^ (16:ℕ) + 2737152 * s ^ (7:ℕ) * ν ^ (18:ℕ)
  + 22394880 * s ^ (5:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0r1 (e s ν : ℝ) : ℝ :=
  2176 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 65408 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 548352 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 1564672 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 1472384 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 351360 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 41472 * e ^ (7:ℕ) * ν ^ (14:ℕ) + 7040 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 213632 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 1787136 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 5025536 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 4541312 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 792192 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 304128 * e ^ (6:ℕ) * s * ν ^ (14:ℕ)
  + 8256 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ) + 251328 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 2010176 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) + 4837824 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 1966464 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) - 2613376 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 1426176 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 82944 * e ^ (5:ℕ) * ν ^ (16:ℕ)
  + 4096 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ) + 125632 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 896576 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) + 1174720 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 2840000 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ) - 5018752 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 1295232 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 483840 * e ^ (4:ℕ) * s * ν ^ (16:ℕ)
  + 704 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 24896 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 180416 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 128960 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 1575808 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) - 4106368 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 3326208 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 643968 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 124416 * e ^ (3:ℕ) * ν ^ (18:ℕ) + 3072 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 81536 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ) + 434880 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 596160 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ) - 5715904 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 6648000 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ) - 1179648 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 705024 * e ^ (2:ℕ) * s * ν ^ (18:ℕ) + 704 * e * s ^ (16:ℕ) * ν ^ (4:ℕ)
  + 27008 * e * s ^ (14:ℕ) * ν ^ (6:ℕ) + 74112 * e * s ^ (12:ℕ) * ν ^ (8:ℕ)
  - 1126912 * e * s ^ (10:ℕ) * ν ^ (10:ℕ) - 4607296 * e * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 4258176 * e * s ^ (6:ℕ) * ν ^ (14:ℕ) - 410880 * e * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 414720 * e * s ^ (2:ℕ) * ν ^ (18:ℕ) + 704 * s ^ (15:ℕ) * ν ^ (6:ℕ)
  - 29568 * s ^ (13:ℕ) * ν ^ (8:ℕ) - 369024 * s ^ (11:ℕ) * ν ^ (10:ℕ)
  - 1033216 * s ^ (9:ℕ) * ν ^ (12:ℕ) - 804672 * s ^ (7:ℕ) * ν ^ (14:ℕ)
  - 276096 * s ^ (5:ℕ) * ν ^ (16:ℕ) - 165888 * s ^ (3:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0r2 (e s ν : ℝ) : ℝ :=
  1632 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 37344 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 286272 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) + 841152 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 933600 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) + 311904 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 31104 * e ^ (4:ℕ) * s * ν ^ (16:ℕ) + 3872 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 87584 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) + 656832 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 1835072 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) + 1792160 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 291744 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 238464 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 2944 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (4:ℕ) + 62816 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (6:ℕ)
  + 413920 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ) + 751168 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  - 478912 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ) - 1800224 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 872352 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) + 51840 * e ^ (2:ℕ) * s * ν ^ (18:ℕ)
  + 704 * e * s ^ (16:ℕ) * ν ^ (4:ℕ) + 10912 * e * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 7520 * e * s ^ (12:ℕ) * ν ^ (8:ℕ) - 485440 * e * s ^ (10:ℕ) * ν ^ (10:ℕ)
  - 1841792 * e * s ^ (8:ℕ) * ν ^ (12:ℕ) - 1801696 * e * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 3168 * e * s ^ (4:ℕ) * ν ^ (16:ℕ) + 445824 * e * s ^ (2:ℕ) * ν ^ (18:ℕ)
  - 1664 * s ^ (15:ℕ) * ν ^ (6:ℕ) - 35840 * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 242688 * s ^ (11:ℕ) * ν ^ (10:ℕ) - 504320 * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 21632 * s ^ (7:ℕ) * ν ^ (14:ℕ) + 668160 * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 393984 * s ^ (3:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0r3 (e s ν : ℝ) : ℝ :=
  2176 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 65408 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 548352 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 1564672 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 1472384 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 351360 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 41472 * e ^ (5:ℕ) * ν ^ (14:ℕ) + 5312 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 163648 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 1374720 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 3868160 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 3493696 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 537792 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 304128 * e ^ (4:ℕ) * s * ν ^ (14:ℕ)
  + 4192 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ) + 133856 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 1089856 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) + 2671936 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 1190240 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) - 1546784 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 983808 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 41472 * e ^ (3:ℕ) * ν ^ (16:ℕ)
  + 1056 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ) + 37024 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 259776 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) + 198336 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 1482464 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ) - 2485344 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 703488 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 324864 * e ^ (2:ℕ) * s * ν ^ (16:ℕ)
  + 1760 * e * s ^ (14:ℕ) * ν ^ (4:ℕ) + 1248 * e * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 157248 * e * s ^ (10:ℕ) * ν ^ (8:ℕ) - 730048 * e * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 984096 * e * s ^ (6:ℕ) * ν ^ (12:ℕ) + 150240 * e * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 561024 * e * s ^ (2:ℕ) * ν ^ (16:ℕ) + 352 * s ^ (15:ℕ) * ν ^ (4:ℕ)
  + 4960 * s ^ (13:ℕ) * ν ^ (6:ℕ) + 12864 * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 78656 * s ^ (9:ℕ) * ν ^ (10:ℕ) - 231968 * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 132576 * s ^ (5:ℕ) * ν ^ (14:ℕ) + 277632 * s ^ (3:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0r4 (e s ν : ℝ) : ℝ :=
  544 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 12448 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 95424 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) + 280384 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 311200 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) + 103968 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 10368 * e ^ (2:ℕ) * s * ν ^ (16:ℕ) + 896 * e * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 20096 * e * s ^ (12:ℕ) * ν ^ (6:ℕ) + 148224 * e * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 397568 * e * s ^ (8:ℕ) * ν ^ (10:ℕ) + 343424 * e * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 8064 * e * s ^ (4:ℕ) * ν ^ (14:ℕ) - 82944 * e * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 352 * s ^ (15:ℕ) * ν ^ (4:ℕ) + 7648 * s ^ (13:ℕ) * ν ^ (6:ℕ) + 52800 * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 117184 * s ^ (9:ℕ) * ν ^ (10:ℕ) + 32224 * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 112032 * s ^ (5:ℕ) * ν ^ (14:ℕ) - 72576 * s ^ (3:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0r5 (e s ν : ℝ) : ℝ :=
  42 * e ^ (4:ℕ) * s ^ (14:ℕ) - 398 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  - 33316 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) - 327228 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 1009694 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) - 984982 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 233352 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) + 36288 * e ^ (4:ℕ) * ν ^ (14:ℕ)
  + 42 * e ^ (3:ℕ) * s ^ (15:ℕ) - 1856 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  - 74954 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 671352 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 1962842 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) - 1734128 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 159846 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 209736 * e ^ (3:ℕ) * s * ν ^ (14:ℕ)
  - 1822 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ) - 53686 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  - 437524 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) - 1138060 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 656326 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) + 361826 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 239832 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 25920 * e ^ (2:ℕ) * ν ^ (16:ℕ)
  - 301 * e * s ^ (15:ℕ) * ν ^ (2:ℕ) - 12211 * e * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 118512 * e * s ^ (11:ℕ) * ν ^ (6:ℕ) - 426286 * e * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 663757 * e * s ^ (7:ℕ) * ν ^ (10:ℕ) - 528615 * e * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 323430 * e * s ^ (3:ℕ) * ν ^ (14:ℕ) - 138888 * e * s * ν ^ (16:ℕ)
  - 1417 * s ^ (14:ℕ) * ν ^ (4:ℕ) - 23777 * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 136878 * s ^ (10:ℕ) * ν ^ (8:ℕ) - 252706 * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 12053 * s ^ (6:ℕ) * ν ^ (12:ℕ) + 112563 * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 13572 * s ^ (2:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0r6 (e s ν : ℝ) : ℝ :=
  24 * e * s ^ (15:ℕ) * ν ^ (2:ℕ) + 432 * e * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 1320 * e * s ^ (11:ℕ) * ν ^ (6:ℕ) - 12288 * e * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 69912 * e * s ^ (7:ℕ) * ν ^ (10:ℕ) - 91920 * e * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 27432 * e * s ^ (3:ℕ) * ν ^ (14:ℕ) + 7776 * e * s * ν ^ (16:ℕ) - 96 * s ^ (14:ℕ) * ν ^ (4:ℕ)
  - 2208 * s ^ (12:ℕ) * ν ^ (6:ℕ) - 16704 * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 43584 * s ^ (8:ℕ) * ν ^ (10:ℕ) - 14304 * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 45792 * s ^ (4:ℕ) * ν ^ (14:ℕ) + 31104 * s ^ (2:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0r7 (e s ν : ℝ) : ℝ :=
  544 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 16352 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 137088 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 391168 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 368096 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 87840 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 10368 * e ^ (3:ℕ) * ν ^ (14:ℕ) + 896 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 28416 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 240576 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 677696 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 611520 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 70848 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 76032 * e ^ (2:ℕ) * s * ν ^ (14:ℕ)
  + 352 * e * s ^ (14:ℕ) * ν ^ (2:ℕ) + 13152 * e * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 117120 * e * s ^ (10:ℕ) * ν ^ (6:ℕ) + 339328 * e * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 303264 * e * s ^ (6:ℕ) * ν ^ (10:ℕ) - 61920 * e * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 130176 * e * s ^ (2:ℕ) * ν ^ (14:ℕ) + 1088 * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 13632 * s ^ (11:ℕ) * ν ^ (6:ℕ) + 52800 * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 59840 * s ^ (7:ℕ) * ν ^ (10:ℕ) - 44928 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 64512 * s ^ (3:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0r8 (e s ν : ℝ) : ℝ :=
  21 * e ^ (2:ℕ) * s ^ (14:ℕ) - 199 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  - 16658 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) - 163614 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 504847 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) - 492491 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 116676 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) + 18144 * e ^ (2:ℕ) * ν ^ (14:ℕ)
  - 1051 * e * s ^ (13:ℕ) * ν ^ (2:ℕ) - 29251 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 241866 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) - 689830 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 612415 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) - 19719 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 116532 * e * s * ν ^ (14:ℕ) - 402 * s ^ (14:ℕ) * ν ^ (2:ℕ) - 10190 * s ^ (12:ℕ) * ν ^ (4:ℕ)
  - 79356 * s ^ (10:ℕ) * ν ^ (6:ℕ) - 209004 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 130778 * s ^ (6:ℕ) * ν ^ (10:ℕ) + 133434 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 124776 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u0r9 (e s ν : ℝ) : ℝ :=
  -(21 * e * s ^ (14:ℕ)) - 345 * e * s ^ (12:ℕ) * ν ^ (2:ℕ) + 306 * e * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 26526 * e * s ^ (8:ℕ) * ν ^ (6:ℕ) + 113679 * e * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 124395 * e * s ^ (4:ℕ) * ν ^ (10:ℕ) + 28836 * e * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 7776 * e * ν ^ (14:ℕ) + 111 * s ^ (13:ℕ) * ν ^ (2:ℕ) + 2715 * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 20994 * s ^ (9:ℕ) * ν ^ (6:ℕ) + 50118 * s ^ (7:ℕ) * ν ^ (8:ℕ) - 6189 * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 73233 * s ^ (3:ℕ) * ν ^ (12:ℕ) - 35316 * s * ν ^ (14:ℕ)
/-- Real part of the numerator of `a3_0`. -/
def qa3_0R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pa3u0r0 e s ν * k ^ (3:ℕ) + pa3u0r1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pa3u0r2 e s ν * w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ)
  + pa3u0r3 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pa3u0r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ)
  + pa3u0r5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pa3u0r6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ)
  + pa3u0r7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pa3u0r8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pa3u0r9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `a3_0`. -/
def qa3_0I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pa3u0i0 e s ν * k ^ (3:ℕ) + pa3u0i1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pa3u0i2 e s ν * w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ)
  + pa3u0i3 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pa3u0i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ)
  + pa3u0i5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pa3u0i6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ)
  + pa3u0i7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pa3u0i8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pa3u0i9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Denominator of `a3_0`. -/
def qa3_0D (_w _c _e s ν : ℝ) : ℝ := 6912 * ν ^ (8:ℕ) * s * (fS1 s ν) ^ (5:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c0 (e s ν : ℝ) :
    (pa3u0i0 e s ν =
      pu1r0 e s ν * pma31i0 e s ν + pu1i0 e s ν * pma31r0 e s ν) := by
  simp only [pa3u0i0, pma31i0, pma31r0, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c1 (e s ν : ℝ) :
    (pa3u0i1 e s ν =
      pu1r0 e s ν * pma31i1 e s ν + pu1i0 e s ν * pma31r1 e s ν) := by
  simp only [pa3u0i1, pma31i1, pma31r1, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c2 (e s ν : ℝ) :
    (pa3u0i2 e s ν =
      pu1r0 e s ν * pma31i2 e s ν + pu1i0 e s ν * pma31r2 e s ν) := by
  simp only [pa3u0i2, pma31i2, pma31r2, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c3 (e s ν : ℝ) :
    (pa3u0i3 e s ν =
      pu1r0 e s ν * pma31i3 e s ν + pu1i0 e s ν * pma31r3 e s ν) := by
  simp only [pa3u0i3, pma31i3, pma31r3, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c4 (e s ν : ℝ) :
    (pa3u0i4 e s ν =
      pu1r0 e s ν * pma31i4 e s ν + pu1i0 e s ν * pma31r4 e s ν) := by
  simp only [pa3u0i4, pma31i4, pma31r4, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c5 (e s ν : ℝ) :
    (pa3u0i5 e s ν =
      pu1r0 e s ν * pma31i5 e s ν + pu1i0 e s ν * pma31r5 e s ν) := by
  simp only [pa3u0i5, pma31i5, pma31r5, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c6 (e s ν : ℝ) :
    (pa3u0i6 e s ν =
      pu1r0 e s ν * pma31i6 e s ν + pu1i0 e s ν * pma31r6 e s ν) := by
  simp only [pa3u0i6, pma31i6, pma31r6, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c7 (e s ν : ℝ) :
    (pa3u0i7 e s ν =
      pu1r0 e s ν * pma31i7 e s ν + pu1i0 e s ν * pma31r7 e s ν) := by
  simp only [pa3u0i7, pma31i7, pma31r7, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c8 (e s ν : ℝ) :
    (pa3u0i8 e s ν =
      pu1r0 e s ν * pma31i8 e s ν + pu1i0 e s ν * pma31r8 e s ν) := by
  simp only [pa3u0i8, pma31i8, pma31r8, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c9 (e s ν : ℝ) :
    (pa3u0i9 e s ν =
      pu1r0 e s ν * pma31i9 e s ν + pu1i0 e s ν * pma31r9 e s ν) := by
  simp only [pa3u0i9, pma31i9, pma31r9, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c10 (e s ν : ℝ) :
    (pa3u0r0 e s ν =
      pu1r0 e s ν * pma31r0 e s ν - pu1i0 e s ν * pma31i0 e s ν) := by
  simp only [pa3u0r0, pma31i0, pma31r0, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c11 (e s ν : ℝ) :
    (pa3u0r1 e s ν =
      pu1r0 e s ν * pma31r1 e s ν - pu1i0 e s ν * pma31i1 e s ν) := by
  simp only [pa3u0r1, pma31i1, pma31r1, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c12 (e s ν : ℝ) :
    (pa3u0r2 e s ν =
      pu1r0 e s ν * pma31r2 e s ν - pu1i0 e s ν * pma31i2 e s ν) := by
  simp only [pa3u0r2, pma31i2, pma31r2, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c13 (e s ν : ℝ) :
    (pa3u0r3 e s ν =
      pu1r0 e s ν * pma31r3 e s ν - pu1i0 e s ν * pma31i3 e s ν) := by
  simp only [pa3u0r3, pma31i3, pma31r3, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c14 (e s ν : ℝ) :
    (pa3u0r4 e s ν =
      pu1r0 e s ν * pma31r4 e s ν - pu1i0 e s ν * pma31i4 e s ν) := by
  simp only [pa3u0r4, pma31i4, pma31r4, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c15 (e s ν : ℝ) :
    (pa3u0r5 e s ν =
      pu1r0 e s ν * pma31r5 e s ν - pu1i0 e s ν * pma31i5 e s ν) := by
  simp only [pa3u0r5, pma31i5, pma31r5, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c16 (e s ν : ℝ) :
    (pa3u0r6 e s ν =
      pu1r0 e s ν * pma31r6 e s ν - pu1i0 e s ν * pma31i6 e s ν) := by
  simp only [pa3u0r6, pma31i6, pma31r6, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c17 (e s ν : ℝ) :
    (pa3u0r7 e s ν =
      pu1r0 e s ν * pma31r7 e s ν - pu1i0 e s ν * pma31i7 e s ν) := by
  simp only [pa3u0r7, pma31i7, pma31r7, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c18 (e s ν : ℝ) :
    (pa3u0r8 e s ν =
      pu1r0 e s ν * pma31r8 e s ν - pu1i0 e s ν * pma31i8 e s ν) := by
  simp only [pa3u0r8, pma31i8, pma31r8, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem ia3u0c19 (e s ν : ℝ) :
    (pa3u0r9 e s ν =
      pu1r0 e s ν * pma31r9 e s ν - pu1i0 e s ν * pma31i9 e s ν) := by
  simp only [pa3u0r9, pma31i9, pma31r9, pu1i0, pu1r0]; ring
/-- The real part of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem aa3u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qa3_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qu1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qma31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qu1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qma31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hia3u0c10_0 := ia3u0c10 e s ν
  have hia3u0c11_0 := ia3u0c11 e s ν
  have hia3u0c12_0 := ia3u0c12 e s ν
  have hia3u0c13_0 := ia3u0c13 e s ν
  have hia3u0c14_0 := ia3u0c14 e s ν
  have hia3u0c15_0 := ia3u0c15 e s ν
  have hia3u0c16_0 := ia3u0c16 e s ν
  have hia3u0c17_0 := ia3u0c17 e s ν
  have hia3u0c18_0 := ia3u0c18 e s ν
  have hia3u0c19_0 := ia3u0c19 e s ν
  simp only [qa3_0R, qma31I, qma31R, qu1I, qu1R]
  linear_combination k ^ (3:ℕ) * hia3u0c10_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hia3u0c11_0
    + w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ) * hia3u0c12_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hia3u0c13_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ) * hia3u0c14_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hia3u0c15_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ) * hia3u0c16_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hia3u0c17_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hia3u0c18_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hia3u0c19_0
/-- The imaginary part of the step `a3_0`. -/
@[tmio M, powerlib_domain] private theorem aa3u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qa3_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qu1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qma31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qu1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qma31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hia3u0c0_0 := ia3u0c0 e s ν
  have hia3u0c1_0 := ia3u0c1 e s ν
  have hia3u0c2_0 := ia3u0c2 e s ν
  have hia3u0c3_0 := ia3u0c3 e s ν
  have hia3u0c4_0 := ia3u0c4 e s ν
  have hia3u0c5_0 := ia3u0c5 e s ν
  have hia3u0c6_0 := ia3u0c6 e s ν
  have hia3u0c7_0 := ia3u0c7 e s ν
  have hia3u0c8_0 := ia3u0c8 e s ν
  have hia3u0c9_0 := ia3u0c9 e s ν
  simp only [qa3_0I, qma31I, qma31R, qu1I, qu1R]
  linear_combination k ^ (3:ℕ) * hia3u0c0_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hia3u0c1_0
    + w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ) * hia3u0c2_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hia3u0c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ) * hia3u0c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hia3u0c5_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ) * hia3u0c6_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hia3u0c7_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hia3u0c8_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hia3u0c9_0
/-- The closed form of the step `a3_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem ga3u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_u1 x_ma31 : ℂ)
    (hX : X = (1:ℂ) * x_u1 * x_ma31) (h_u1 : x_u1 * ((qu1D w c e s ν : ℝ) : ℂ) = ((qu1R w c e s ν α
    β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qu1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_ma31 :
    x_ma31 * ((qma31D w c e s ν : ℝ) : ℂ) = ((qma31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qma31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qa3_0D w c e s ν : ℝ) : ℂ) = ((qa3_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qa3_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aa3u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aa3u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qa3_0D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qu1D w c e s ν * qma31D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qa3_0D, qma31D, qu1D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_u1 * x_ma31) * hD0 + ((1:ℂ) * x_ma31 * ((qma31D w c e s ν : ℝ) :
      ℂ)) * h_u1 + ((1:ℂ) * (((qu1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qu1I w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_ma31 - hr - I * hi + ((1:ℂ) * ((qma31I w c e s ν α β
      γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qu1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u1i0 (e s ν : ℝ) : ℝ :=
  -(612 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν) - 14968 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 104960 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 225880 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 109212 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 99792 * e ^ (4:ℕ) * s * ν ^ (11:ℕ)
  - 1251 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν - 31372 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 224510 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 499504 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 262887 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) + 210996 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 15552 * e ^ (3:ℕ) * ν ^ (13:ℕ) - 639 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν
  - 14959 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 86874 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 50598 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 286853 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 232389 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 253692 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  + 1884 * e * s ^ (12:ℕ) * ν ^ (3:ℕ) + 37564 * e * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 248060 * e * s ^ (8:ℕ) * ν ^ (7:ℕ) + 528004 * e * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 242040 * e * s ^ (4:ℕ) * ν ^ (11:ℕ) - 211248 * e * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 46656 * e * ν ^ (15:ℕ) + 376 * s ^ (13:ℕ) * ν ^ (3:ℕ) + 3313 * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 11048 * s ^ (9:ℕ) * ν ^ (7:ℕ) + 33926 * s ^ (7:ℕ) * ν ^ (9:ℕ) + 29316 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 43983 * s ^ (3:ℕ) * ν ^ (13:ℕ) + 26244 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u1i1 (e s ν : ℝ) : ℝ :=
  -(256 * e * s ^ (12:ℕ) * ν ^ (3:ℕ)) - 5184 * e * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 30912 * e * s ^ (8:ℕ) * ν ^ (7:ℕ) - 42688 * e * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 24768 * e * s ^ (4:ℕ) * ν ^ (11:ℕ) + 41472 * e * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 280 * s ^ (13:ℕ) * ν ^ (3:ℕ) - 5784 * s ^ (11:ℕ) * ν ^ (5:ℕ) - 36240 * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 63088 * s ^ (7:ℕ) * ν ^ (9:ℕ) - 10104 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  + 14472 * s ^ (3:ℕ) * ν ^ (13:ℕ) - 7776 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u1i2 (e s ν : ℝ) : ℝ :=
  -(306 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν) - 7484 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 52480 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 112940 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 54606 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 49896 * e ^ (2:ℕ) * s * ν ^ (11:ℕ)
  - 327 * e * s ^ (12:ℕ) * ν - 8896 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 66698 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) - 159556 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 99303 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) + 68076 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) - 7776 * e * ν ^ (13:ℕ)
  - 887 * s ^ (11:ℕ) * ν ^ (3:ℕ) - 9556 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 28766 * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 14184 * s ^ (5:ℕ) * ν ^ (9:ℕ) + 41805 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 972 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u1i3 (e s ν : ℝ) : ℝ :=
  306 * e * s ^ (11:ℕ) * ν + 7484 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) + 52480 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 112940 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) + 54606 * e * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 49896 * e * s * ν ^ (11:ℕ) + 312 * s ^ (12:ℕ) * ν + 7508 * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 52852 * s ^ (8:ℕ) * ν ^ (5:ℕ) + 114068 * s ^ (6:ℕ) * ν ^ (7:ℕ) + 54372 * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 43128 * s ^ (2:ℕ) * ν ^ (11:ℕ) + 7776 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u1r0 (e s ν : ℝ) : ℝ :=
  -(42 * e ^ (4:ℕ) * s ^ (12:ℕ)) - 1736 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 30356 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 190768 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 364210 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 123192 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 5184 * e ^ (4:ℕ) * ν ^ (12:ℕ) - 42 * e ^ (3:ℕ) * s ^ (13:ℕ)
  - 2518 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) - 55328 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 376168 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 714558 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 195474 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 11448 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  - 770 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) - 22248 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 123972 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 83344 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 838806 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 416232 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 15552 * e ^ (2:ℕ) * ν ^ (14:ℕ) - 51 * e * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 2662 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) + 62378 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 420484 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) + 849321 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 335934 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) + 31752 * e * s * ν ^ (14:ℕ)
  + 1513 * s ^ (12:ℕ) * ν ^ (4:ℕ) + 14936 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 40342 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 29772 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 3159 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 67716 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u1r1 (e s ν : ℝ) : ℝ :=
  -(24 * e * s ^ (13:ℕ) * ν ^ (2:ℕ)) - 952 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 12816 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) - 70320 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 140152 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) - 79128 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 2592 * e * s * ν ^ (14:ℕ) - 352 * s ^ (12:ℕ) * ν ^ (4:ℕ) - 7488 * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 49920 * s ^ (8:ℕ) * ν ^ (8:ℕ) - 105280 * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 52128 * s ^ (4:ℕ) * ν ^ (12:ℕ) + 10368 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u1r2 (e s ν : ℝ) : ℝ :=
  -(21 * e ^ (2:ℕ) * s ^ (12:ℕ)) - 868 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 15178 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 95384 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 182105 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 61596 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 2592 * e ^ (2:ℕ) * ν ^ (12:ℕ) - 293 * e * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 11864 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) - 91486 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 166780 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) - 19077 * e * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 5940 * e * s * ν ^ (12:ℕ) + 50 * s ^ (12:ℕ) * ν ^ (2:ℕ) - 1348 * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 13952 * s ^ (8:ℕ) * ν ^ (6:ℕ) - 15188 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 18894 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 15336 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3u1r3 (e s ν : ℝ) : ℝ :=
  21 * e * s ^ (12:ℕ) + 868 * e * s ^ (10:ℕ) * ν ^ (2:ℕ) + 15178 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 95384 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) + 182105 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 61596 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 2592 * e * ν ^ (12:ℕ) + 337 * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 9940 * s ^ (9:ℕ) * ν ^ (4:ℕ) + 73706 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 146576 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 46365 * s ^ (3:ℕ) * ν ^ (10:ℕ) + 756 * s * ν ^ (12:ℕ)
/-- Real part of the numerator of `a3_1`. -/
def qa3_1R (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pa3u1r0 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pa3u1r1 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ)
  + pa3u1r2 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pa3u1r3 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `a3_1`. -/
def qa3_1I (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pa3u1i0 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pa3u1i1 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ)
  + pa3u1i2 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pa3u1i3 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Denominator of `a3_1`. -/
def qa3_1D (_w _c _e s ν : ℝ) : ℝ := 6912 * ν ^ (8:ℕ) * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_1`. -/
@[tmio M, powerlib_domain] private theorem ia3u1c0 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) * pa3u1i0 e s ν =
      pu2r0 e s ν * pma32i0 e s ν + pu2i0 e s ν * pma32r0 e s ν) := by
  simp only [fEN, fS1, pa3u1i0, pma32i0, pma32r0, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_1`. -/
@[tmio M, powerlib_domain] private theorem ia3u1c1 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) * pa3u1i1 e s ν =
      pu2r0 e s ν * pma32i1 e s ν + pu2i0 e s ν * pma32r1 e s ν) := by
  simp only [fEN, fS1, pa3u1i1, pma32i1, pma32r1, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_1`. -/
@[tmio M, powerlib_domain] private theorem ia3u1c2 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) * pa3u1i2 e s ν =
      pu2r0 e s ν * pma32i2 e s ν + pu2i0 e s ν * pma32r2 e s ν) := by
  simp only [fEN, fS1, pa3u1i2, pma32i2, pma32r2, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_1`. -/
@[tmio M, powerlib_domain] private theorem ia3u1c3 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) * pa3u1i3 e s ν =
      pu2r0 e s ν * pma32i3 e s ν + pu2i0 e s ν * pma32r3 e s ν) := by
  simp only [fEN, fS1, pa3u1i3, pma32i3, pma32r3, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_1`. -/
@[tmio M, powerlib_domain] private theorem ia3u1c4 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) * pa3u1r0 e s ν =
      pu2r0 e s ν * pma32r0 e s ν - pu2i0 e s ν * pma32i0 e s ν) := by
  simp only [fEN, fS1, pa3u1r0, pma32i0, pma32r0, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_1`. -/
@[tmio M, powerlib_domain] private theorem ia3u1c5 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) * pa3u1r1 e s ν =
      pu2r0 e s ν * pma32r1 e s ν - pu2i0 e s ν * pma32i1 e s ν) := by
  simp only [fEN, fS1, pa3u1r1, pma32i1, pma32r1, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_1`. -/
@[tmio M, powerlib_domain] private theorem ia3u1c6 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) * pa3u1r2 e s ν =
      pu2r0 e s ν * pma32r2 e s ν - pu2i0 e s ν * pma32i2 e s ν) := by
  simp only [fEN, fS1, pa3u1r2, pma32i2, pma32r2, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3_1`. -/
@[tmio M, powerlib_domain] private theorem ia3u1c7 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) * pa3u1r3 e s ν =
      pu2r0 e s ν * pma32r3 e s ν - pu2i0 e s ν * pma32i3 e s ν) := by
  simp only [fEN, fS1, pa3u1r3, pma32i3, pma32r3, pu2i0, pu2r0]; ring
/-- The real part of the step `a3_1`. -/
@[tmio M, powerlib_domain] private theorem aa3u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qa3_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν) * (fEN e ν)) =
      qu2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qma32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qu2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qma32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hia3u1c4_0 := ia3u1c4 e s ν
  have hia3u1c5_0 := ia3u1c5 e s ν
  have hia3u1c6_0 := ia3u1c6 e s ν
  have hia3u1c7_0 := ia3u1c7 e s ν
  simp only [qa3_1R, qma32I, qma32R, qu2I, qu2R]
  linear_combination w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hia3u1c4_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ) * hia3u1c5_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hia3u1c6_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hia3u1c7_0
/-- The imaginary part of the step `a3_1`. -/
@[tmio M, powerlib_domain] private theorem aa3u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qa3_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν) * (fEN e ν)) =
      qu2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qma32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qu2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qma32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hia3u1c0_0 := ia3u1c0 e s ν
  have hia3u1c1_0 := ia3u1c1 e s ν
  have hia3u1c2_0 := ia3u1c2 e s ν
  have hia3u1c3_0 := ia3u1c3 e s ν
  simp only [qa3_1I, qma32I, qma32R, qu2I, qu2R]
  linear_combination w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hia3u1c0_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ) * hia3u1c1_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hia3u1c2_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hia3u1c3_0
/-- The closed form of the step `a3_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem ga3u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X x_u2
    x_ma32 : ℂ) (hX : X = (1:ℂ) * x_u2 * x_ma32) (h_u2 : x_u2 * ((qu2D w c e s ν : ℝ) : ℂ) = ((qu2R
    w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qu2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) *
    I) (h_ma32 : x_ma32 * ((qma32D w c e s ν : ℝ) : ℂ) = ((qma32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) + ((qma32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qa3_1D w c e s ν : ℝ) : ℂ) = ((qa3_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qa3_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fS1 s ν : ℝ) : ℂ) * ((fEN e ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fS1 s ν) * (fEN e ν) : ℝ) ≠ 0 := mul_ne_zero (fS1_ne s hν) (fEN_ne e hν)
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aa3u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aa3u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qa3_1D w c e s ν * ((fS1 s ν) * (fEN e ν)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qu2D w c e s ν
      * qma32D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qa3_1D, qma32D, qu2D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_u2 * x_ma32) * hD0 + ((1:ℂ) * x_ma32 * ((qma32D w c e s ν : ℝ) :
      ℂ)) * h_u2 + ((1:ℂ) * (((qu2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qu2I w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_ma32 - hr - I * hi + ((1:ℂ) * ((qma32I w c e s ν α β
      γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qu2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3i0 (e s ν : ℝ) : ℝ :=
  1296 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (6:ℕ) + 18576 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (8:ℕ)
  - 69984 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (10:ℕ) - 2150496 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (12:ℕ)
  - 9881136 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (14:ℕ) - 9590832 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (16:ℕ)
  + 13592448 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (18:ℕ) - 559872 * e ^ (3:ℕ) * s * ν ^ (20:ℕ)
  + 1296 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (6:ℕ) + 1296 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (8:ℕ)
  - 484704 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (10:ℕ) - 5419872 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (12:ℕ)
  - 17816112 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (14:ℕ) - 470448 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (16:ℕ)
  + 55147392 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (18:ℕ) - 5038848 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (20:ℕ)
  - 19440 * e * s ^ (15:ℕ) * ν ^ (8:ℕ) - 451440 * e * s ^ (13:ℕ) * ν ^ (10:ℕ)
  - 3290976 * e * s ^ (11:ℕ) * ν ^ (12:ℕ) - 5440608 * e * s ^ (9:ℕ) * ν ^ (14:ℕ)
  + 22943952 * e * s ^ (7:ℕ) * ν ^ (16:ℕ) + 60579792 * e * s ^ (5:ℕ) * ν ^ (18:ℕ)
  - 13281408 * e * s ^ (3:ℕ) * ν ^ (20:ℕ) - 559872 * e * s * ν ^ (22:ℕ)
  - 2160 * s ^ (16:ℕ) * ν ^ (8:ℕ) - 36720 * s ^ (14:ℕ) * ν ^ (10:ℕ)
  - 21600 * s ^ (12:ℕ) * ν ^ (12:ℕ) + 2494368 * s ^ (10:ℕ) * ν ^ (14:ℕ)
  + 13823568 * s ^ (8:ℕ) * ν ^ (16:ℕ) + 19024848 * s ^ (6:ℕ) * ν ^ (18:ℕ)
  - 8802432 * s ^ (4:ℕ) * ν ^ (20:ℕ) - 559872 * s ^ (2:ℕ) * ν ^ (22:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3i1 (e s ν : ℝ) : ℝ :=
  1668 * e ^ (7:ℕ) * s ^ (13:ℕ) + 42020 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 323832 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 862152 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 645428 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 274092 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 340848 * e ^ (7:ℕ) * s * ν ^ (12:ℕ) + 4884 * e ^ (6:ℕ) * s ^ (14:ℕ)
  + 123476 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 930296 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 2270376 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 1004996 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 1837372 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 1331856 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 51840 * e ^ (6:ℕ) * ν ^ (14:ℕ) + 4764 * e ^ (5:ℕ) * s ^ (15:ℕ)
  + 119049 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ) + 806941 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 1186014 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) - 2193162 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 4909547 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) - 1499103 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 723924 * e ^ (5:ℕ) * s * ν ^ (14:ℕ) + 1548 * e ^ (4:ℕ) * s ^ (16:ℕ)
  + 38075 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ) + 171599 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  - 553990 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) - 3279094 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 2945185 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) + 1226507 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 1477980 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 103680 * e ^ (4:ℕ) * ν ^ (16:ℕ)
  + 2339 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ) + 11585 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 79984 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) - 391030 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 121069 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ) + 1162925 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 1670154 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 687960 * e ^ (3:ℕ) * s * ν ^ (16:ℕ)
  + 1857 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ) + 39457 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ)
  + 157590 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ) - 597150 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 3023075 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) - 1860147 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 2553948 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) + 1952640 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  - 155520 * e ^ (2:ℕ) * ν ^ (18:ℕ) - 697 * e * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 98308 * e * s ^ (13:ℕ) * ν ^ (6:ℕ) - 965865 * e * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 2302684 * e * s ^ (9:ℕ) * ν ^ (10:ℕ) - 20059 * e * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 3529740 * e * s ^ (5:ℕ) * ν ^ (14:ℕ) + 1821501 * e * s ^ (3:ℕ) * ν ^ (16:ℕ)
  - 293868 * e * s * ν ^ (18:ℕ) + 309 * s ^ (16:ℕ) * ν ^ (4:ℕ) - 4102 * s ^ (14:ℕ) * ν ^ (6:ℕ)
  - 33381 * s ^ (12:ℕ) * ν ^ (8:ℕ) + 198240 * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 1268411 * s ^ (8:ℕ) * ν ^ (12:ℕ) + 1840050 * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 660501 * s ^ (4:ℕ) * ν ^ (16:ℕ) - 138348 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3i2 (e s ν : ℝ) : ℝ :=
  1056 * e ^ (4:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ) + 22944 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 158400 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) + 351552 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 96672 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) - 336096 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 217728 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 2064 * e ^ (3:ℕ) * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 43648 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ) + 282448 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 482112 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) - 396368 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 1278848 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) - 604944 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 36288 * e ^ (3:ℕ) * s * ν ^ (16:ℕ) + 1008 * e ^ (2:ℕ) * s ^ (16:ℕ) * ν ^ (2:ℕ)
  + 17856 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (4:ℕ) + 60912 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 324288 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ) - 1639728 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 1726272 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ) - 34992 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 419904 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ) - 2544 * e * s ^ (15:ℕ) * ν ^ (4:ℕ)
  - 53376 * e * s ^ (13:ℕ) * ν ^ (6:ℕ) - 336816 * e * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 487104 * e * s ^ (9:ℕ) * ν ^ (10:ℕ) + 902064 * e * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 2123136 * e * s ^ (5:ℕ) * ν ^ (14:ℕ) + 973296 * e * s ^ (3:ℕ) * ν ^ (16:ℕ)
  - 46656 * e * s * ν ^ (18:ℕ) + 304 * s ^ (16:ℕ) * ν ^ (4:ℕ) + 9760 * s ^ (14:ℕ) * ν ^ (6:ℕ)
  + 118032 * s ^ (12:ℕ) * ν ^ (8:ℕ) + 659584 * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 1685584 * s ^ (8:ℕ) * ν ^ (12:ℕ) + 1770912 * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 589680 * s ^ (4:ℕ) * ν ^ (16:ℕ) - 46656 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3i3 (e s ν : ℝ) : ℝ :=
  1668 * e ^ (5:ℕ) * s ^ (13:ℕ) + 42020 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 323832 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 862152 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 645428 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 274092 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 340848 * e ^ (5:ℕ) * s * ν ^ (12:ℕ) + 3276 * e ^ (4:ℕ) * s ^ (14:ℕ)
  + 83836 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 621624 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 1397688 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 162556 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 1881780 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 1141056 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 46656 * e ^ (4:ℕ) * ν ^ (14:ℕ) + 1608 * e ^ (3:ℕ) * s ^ (15:ℕ)
  + 41802 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ) + 243330 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 89844 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) - 2488692 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 3686142 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) - 1132086 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 358344 * e ^ (3:ℕ) * s * ν ^ (14:ℕ) + 890 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 41126 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 512804 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 1369036 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) - 397550 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 1398610 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 861624 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  - 36288 * e ^ (2:ℕ) * ν ^ (16:ℕ) + 904 * e * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 13382 * e * s ^ (13:ℕ) * ν ^ (4:ℕ) + 118046 * e * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 684052 * e * s ^ (9:ℕ) * ν ^ (8:ℕ) + 1767812 * e * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 1780046 * e * s ^ (5:ℕ) * ν ^ (12:ℕ) + 660918 * e * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 70200 * e * s * ν ^ (16:ℕ) + 46 * s ^ (14:ℕ) * ν ^ (4:ℕ) + 5470 * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 47268 * s ^ (10:ℕ) * ν ^ (8:ℕ) + 86908 * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 49558 * s ^ (6:ℕ) * ν ^ (12:ℕ) + 110982 * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 106488 * s ^ (2:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3i4 (e s ν : ℝ) : ℝ :=
  352 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ) + 7648 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 52800 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) + 117184 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 32224 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) - 112032 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 72576 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 352 * e * s ^ (15:ℕ) * ν ^ (2:ℕ)
  + 7104 * e * s ^ (13:ℕ) * ν ^ (4:ℕ) + 40352 * e * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 21760 * e * s ^ (9:ℕ) * ν ^ (8:ℕ) - 248160 * e * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 423232 * e * s ^ (5:ℕ) * ν ^ (12:ℕ) - 176544 * e * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 10368 * e * s * ν ^ (16:ℕ) - 544 * s ^ (14:ℕ) * ν ^ (4:ℕ) - 12448 * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 95424 * s ^ (10:ℕ) * ν ^ (8:ℕ) - 280384 * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 311200 * s ^ (6:ℕ) * ν ^ (12:ℕ) - 103968 * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 10368 * s ^ (2:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3i5 (e s ν : ℝ) : ℝ :=
  -(1668 * e ^ (4:ℕ) * s ^ (13:ℕ)) - 42020 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 323832 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 862152 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 645428 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 274092 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 340848 * e ^ (4:ℕ) * s * ν ^ (12:ℕ) - 3108 * e ^ (3:ℕ) * s ^ (14:ℕ)
  - 78068 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) - 585256 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 1415976 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 612020 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 1144988 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 794304 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 57024 * e ^ (3:ℕ) * ν ^ (14:ℕ) - 1440 * e ^ (2:ℕ) * s ^ (15:ℕ)
  - 35240 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ) - 225064 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 213168 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) + 1037200 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 1759736 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) + 331704 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 368928 * e ^ (2:ℕ) * s * ν ^ (14:ℕ) + 474 * e * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 23514 * e * s ^ (12:ℕ) * ν ^ (4:ℕ) + 223580 * e * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 642228 * e * s ^ (8:ℕ) * ν ^ (8:ℕ) + 554994 * e * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 6574 * e * s ^ (4:ℕ) * ν ^ (12:ℕ) - 52488 * e * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 67392 * e * ν ^ (16:ℕ) - 82 * s ^ (15:ℕ) * ν ^ (2:ℕ) - 4542 * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 38872 * s ^ (11:ℕ) * ν ^ (6:ℕ) - 71884 * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 96414 * s ^ (7:ℕ) * ν ^ (10:ℕ) + 330650 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 215340 * s ^ (3:ℕ) * ν ^ (14:ℕ) + 18576 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3i6 (e s ν : ℝ) : ℝ :=
  -(352 * e * s ^ (14:ℕ) * ν ^ (2:ℕ)) - 7648 * e * s ^ (12:ℕ) * ν ^ (4:ℕ)
  - 52800 * e * s ^ (10:ℕ) * ν ^ (6:ℕ) - 117184 * e * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 32224 * e * s ^ (6:ℕ) * ν ^ (10:ℕ) + 112032 * e * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 72576 * e * s ^ (2:ℕ) * ν ^ (14:ℕ) - 304 * s ^ (15:ℕ) * ν ^ (2:ℕ)
  - 6496 * s ^ (13:ℕ) * ν ^ (4:ℕ) - 43344 * s ^ (11:ℕ) * ν ^ (6:ℕ) - 87040 * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 3280 * s ^ (7:ℕ) * ν ^ (10:ℕ) + 96288 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 34128 * s ^ (3:ℕ) * ν ^ (14:ℕ) - 15552 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3i7 (e s ν : ℝ) : ℝ :=
  417 * e ^ (3:ℕ) * s ^ (13:ℕ) + 10505 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 80958 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 215538 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 161357 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 68523 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 85212 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) + 417 * e ^ (2:ℕ) * s ^ (14:ℕ)
  + 11049 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 78238 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 131250 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 169971 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 481547 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 237564 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 10368 * e ^ (2:ℕ) * ν ^ (14:ℕ) + 609 * e * s ^ (13:ℕ) * ν ^ (2:ℕ)
  - 4279 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) - 106818 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 402318 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) - 495091 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 203883 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) - 9180 * e * s * ν ^ (14:ℕ) + 65 * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 1559 * s ^ (12:ℕ) * ν ^ (4:ℕ) - 22530 * s ^ (10:ℕ) * ν ^ (6:ℕ) - 70990 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 82067 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 51531 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 19548 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3i8 (e s ν : ℝ) : ℝ :=
  -(834 * e ^ (2:ℕ) * s ^ (13:ℕ)) - 21010 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 161916 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 431076 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 322714 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 137046 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 170424 * e ^ (2:ℕ) * s * ν ^ (12:ℕ) - 750 * e * s ^ (14:ℕ)
  - 19214 * e * s ^ (12:ℕ) * ν ^ (2:ℕ) - 138292 * e * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 271644 * e * s ^ (8:ℕ) * ν ^ (6:ℕ) + 115210 * e * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 594698 * e * s ^ (4:ℕ) * ν ^ (10:ℕ) + 301752 * e * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 25920 * e * ν ^ (14:ℕ) - 364 * s ^ (13:ℕ) * ν ^ (2:ℕ) + 5588 * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 101592 * s ^ (9:ℕ) * ν ^ (6:ℕ) + 381224 * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 484868 * s ^ (5:ℕ) * ν ^ (10:ℕ) + 202308 * s ^ (3:ℕ) * ν ^ (12:ℕ) + 3024 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3i9 (e s ν : ℝ) : ℝ :=
  417 * e * s ^ (13:ℕ) + 10505 * e * s ^ (11:ℕ) * ν ^ (2:ℕ) + 80958 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 215538 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) + 161357 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 68523 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) - 85212 * e * s * ν ^ (12:ℕ) + 333 * s ^ (14:ℕ)
  + 8165 * s ^ (12:ℕ) * ν ^ (2:ℕ) + 60054 * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 140394 * s ^ (8:ℕ) * ν ^ (6:ℕ) + 54761 * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 113151 * s ^ (4:ℕ) * ν ^ (10:ℕ) - 64188 * s ^ (2:ℕ) * ν ^ (12:ℕ) + 15552 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3r0 (e s ν : ℝ) : ℝ :=
  6912 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (7:ℕ) + 162432 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 1219968 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (11:ℕ) + 2395008 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (13:ℕ)
  - 6383232 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (15:ℕ) - 19160064 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 4478976 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (19:ℕ) + 10368 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (7:ℕ)
  + 217728 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (9:ℕ) + 1171584 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 2249856 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (13:ℕ) - 30087936 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 47775744 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (17:ℕ) + 26873856 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (19:ℕ)
  + 3456 * e * s ^ (16:ℕ) * ν ^ (7:ℕ) + 44928 * e * s ^ (14:ℕ) * ν ^ (9:ℕ)
  - 300672 * e * s ^ (12:ℕ) * ν ^ (11:ℕ) - 6694272 * e * s ^ (10:ℕ) * ν ^ (13:ℕ)
  - 29244672 * e * s ^ (8:ℕ) * ν ^ (15:ℕ) - 25878528 * e * s ^ (6:ℕ) * ν ^ (17:ℕ)
  + 44789760 * e * s ^ (4:ℕ) * ν ^ (19:ℕ) - 10368 * s ^ (15:ℕ) * ν ^ (9:ℕ)
  - 252288 * s ^ (13:ℕ) * ν ^ (11:ℕ) - 2049408 * s ^ (11:ℕ) * ν ^ (13:ℕ)
  - 5539968 * s ^ (9:ℕ) * ν ^ (15:ℕ) + 2737152 * s ^ (7:ℕ) * ν ^ (17:ℕ)
  + 22394880 * s ^ (5:ℕ) * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3r1 (e s ν : ℝ) : ℝ :=
  2176 * e ^ (7:ℕ) * s ^ (12:ℕ) * ν + 65408 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 548352 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 1564672 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 1472384 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) + 351360 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 41472 * e ^ (7:ℕ) * ν ^ (13:ℕ) + 7040 * e ^ (6:ℕ) * s ^ (13:ℕ) * ν
  + 213632 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 1787136 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 5025536 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 4541312 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 792192 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 304128 * e ^ (6:ℕ) * s * ν ^ (13:ℕ)
  + 8256 * e ^ (5:ℕ) * s ^ (14:ℕ) * ν + 251328 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  + 2010176 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) + 4837824 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 1966464 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) - 2613376 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 1426176 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) + 82944 * e ^ (5:ℕ) * ν ^ (15:ℕ)
  + 4096 * e ^ (4:ℕ) * s ^ (15:ℕ) * ν + 125632 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ)
  + 896576 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) + 1174720 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 2840000 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ) - 5018752 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 1295232 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) + 483840 * e ^ (4:ℕ) * s * ν ^ (15:ℕ)
  + 704 * e ^ (3:ℕ) * s ^ (16:ℕ) * ν + 24896 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 180416 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) + 128960 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 1575808 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ) - 4106368 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 3326208 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ) - 643968 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ)
  + 124416 * e ^ (3:ℕ) * ν ^ (17:ℕ) + 3072 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ)
  + 81536 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ) + 434880 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  - 596160 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ) - 5715904 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 6648000 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ) - 1179648 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ)
  + 705024 * e ^ (2:ℕ) * s * ν ^ (17:ℕ) + 704 * e * s ^ (16:ℕ) * ν ^ (3:ℕ)
  + 27008 * e * s ^ (14:ℕ) * ν ^ (5:ℕ) + 74112 * e * s ^ (12:ℕ) * ν ^ (7:ℕ)
  - 1126912 * e * s ^ (10:ℕ) * ν ^ (9:ℕ) - 4607296 * e * s ^ (8:ℕ) * ν ^ (11:ℕ)
  - 4258176 * e * s ^ (6:ℕ) * ν ^ (13:ℕ) - 410880 * e * s ^ (4:ℕ) * ν ^ (15:ℕ)
  + 414720 * e * s ^ (2:ℕ) * ν ^ (17:ℕ) + 704 * s ^ (15:ℕ) * ν ^ (5:ℕ)
  - 29568 * s ^ (13:ℕ) * ν ^ (7:ℕ) - 369024 * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 1033216 * s ^ (9:ℕ) * ν ^ (11:ℕ) - 804672 * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 276096 * s ^ (5:ℕ) * ν ^ (15:ℕ) - 165888 * s ^ (3:ℕ) * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3r2 (e s ν : ℝ) : ℝ :=
  1632 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ) + 37344 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 286272 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ) + 841152 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 933600 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ) + 311904 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ)
  - 31104 * e ^ (4:ℕ) * s * ν ^ (15:ℕ) + 3872 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 87584 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) + 656832 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 1835072 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ) + 1792160 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 291744 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ) - 238464 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ)
  + 2944 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν ^ (3:ℕ) + 62816 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (5:ℕ)
  + 413920 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ) + 751168 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ)
  - 478912 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ) - 1800224 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 872352 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ) + 51840 * e ^ (2:ℕ) * s * ν ^ (17:ℕ)
  + 704 * e * s ^ (16:ℕ) * ν ^ (3:ℕ) + 10912 * e * s ^ (14:ℕ) * ν ^ (5:ℕ)
  + 7520 * e * s ^ (12:ℕ) * ν ^ (7:ℕ) - 485440 * e * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 1841792 * e * s ^ (8:ℕ) * ν ^ (11:ℕ) - 1801696 * e * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 3168 * e * s ^ (4:ℕ) * ν ^ (15:ℕ) + 445824 * e * s ^ (2:ℕ) * ν ^ (17:ℕ)
  - 1664 * s ^ (15:ℕ) * ν ^ (5:ℕ) - 35840 * s ^ (13:ℕ) * ν ^ (7:ℕ)
  - 242688 * s ^ (11:ℕ) * ν ^ (9:ℕ) - 504320 * s ^ (9:ℕ) * ν ^ (11:ℕ)
  - 21632 * s ^ (7:ℕ) * ν ^ (13:ℕ) + 668160 * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 393984 * s ^ (3:ℕ) * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3r3 (e s ν : ℝ) : ℝ :=
  2176 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν + 65408 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 548352 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 1564672 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 1472384 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) + 351360 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 41472 * e ^ (5:ℕ) * ν ^ (13:ℕ) + 5312 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν
  + 163648 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 1374720 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 3868160 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 3493696 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 537792 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 304128 * e ^ (4:ℕ) * s * ν ^ (13:ℕ)
  + 4192 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν + 133856 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  + 1089856 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) + 2671936 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 1190240 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) - 1546784 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 983808 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) + 41472 * e ^ (3:ℕ) * ν ^ (15:ℕ)
  + 1056 * e ^ (2:ℕ) * s ^ (15:ℕ) * ν + 37024 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ)
  + 259776 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) + 198336 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 1482464 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ) - 2485344 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 703488 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) + 324864 * e ^ (2:ℕ) * s * ν ^ (15:ℕ)
  + 1760 * e * s ^ (14:ℕ) * ν ^ (3:ℕ) + 1248 * e * s ^ (12:ℕ) * ν ^ (5:ℕ)
  - 157248 * e * s ^ (10:ℕ) * ν ^ (7:ℕ) - 730048 * e * s ^ (8:ℕ) * ν ^ (9:ℕ)
  - 984096 * e * s ^ (6:ℕ) * ν ^ (11:ℕ) + 150240 * e * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 561024 * e * s ^ (2:ℕ) * ν ^ (15:ℕ) + 352 * s ^ (15:ℕ) * ν ^ (3:ℕ)
  + 4960 * s ^ (13:ℕ) * ν ^ (5:ℕ) + 12864 * s ^ (11:ℕ) * ν ^ (7:ℕ) - 78656 * s ^ (9:ℕ) * ν ^ (9:ℕ)
  - 231968 * s ^ (7:ℕ) * ν ^ (11:ℕ) + 132576 * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 277632 * s ^ (3:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3r4 (e s ν : ℝ) : ℝ :=
  544 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ) + 12448 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 95424 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ) + 280384 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 311200 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ) + 103968 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ)
  - 10368 * e ^ (2:ℕ) * s * ν ^ (15:ℕ) + 896 * e * s ^ (14:ℕ) * ν ^ (3:ℕ)
  + 20096 * e * s ^ (12:ℕ) * ν ^ (5:ℕ) + 148224 * e * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 397568 * e * s ^ (8:ℕ) * ν ^ (9:ℕ) + 343424 * e * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 8064 * e * s ^ (4:ℕ) * ν ^ (13:ℕ) - 82944 * e * s ^ (2:ℕ) * ν ^ (15:ℕ)
  + 352 * s ^ (15:ℕ) * ν ^ (3:ℕ) + 7648 * s ^ (13:ℕ) * ν ^ (5:ℕ) + 52800 * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 117184 * s ^ (9:ℕ) * ν ^ (9:ℕ) + 32224 * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 112032 * s ^ (5:ℕ) * ν ^ (13:ℕ) - 72576 * s ^ (3:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3r5 (e s ν : ℝ) : ℝ :=
  -(2176 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν) - 65408 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 548352 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 1564672 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 1472384 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 351360 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 41472 * e ^ (4:ℕ) * ν ^ (13:ℕ) - 4416 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν
  - 132800 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 1102848 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 3053568 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 2644160 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 343872 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 221184 * e ^ (3:ℕ) * s * ν ^ (13:ℕ)
  - 2592 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν - 76704 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  - 583744 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) - 1178688 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 265824 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) + 1616864 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 640512 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) - 41472 * e ^ (2:ℕ) * ν ^ (15:ℕ)
  - 352 * e * s ^ (15:ℕ) * ν - 9600 * e * s ^ (13:ℕ) * ν ^ (3:ℕ)
  - 53472 * e * s ^ (11:ℕ) * ν ^ (5:ℕ) + 56576 * e * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 606048 * e * s ^ (7:ℕ) * ν ^ (9:ℕ) + 656640 * e * s ^ (5:ℕ) * ν ^ (11:ℕ)
  + 44256 * e * s ^ (3:ℕ) * ν ^ (13:ℕ) - 107136 * e * s * ν ^ (15:ℕ) + 96 * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 7328 * s ^ (12:ℕ) * ν ^ (5:ℕ) - 81600 * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 182592 * s ^ (8:ℕ) * ν ^ (9:ℕ) + 14560 * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 177120 * s ^ (4:ℕ) * ν ^ (13:ℕ) + 54144 * s ^ (2:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3r6 (e s ν : ℝ) : ℝ :=
  -(544 * e * s ^ (13:ℕ) * ν ^ (3:ℕ)) - 12448 * e * s ^ (11:ℕ) * ν ^ (5:ℕ)
  - 95424 * e * s ^ (9:ℕ) * ν ^ (7:ℕ) - 280384 * e * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 311200 * e * s ^ (5:ℕ) * ν ^ (11:ℕ) - 103968 * e * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 10368 * e * s * ν ^ (15:ℕ) - 448 * s ^ (14:ℕ) * ν ^ (3:ℕ) - 10048 * s ^ (12:ℕ) * ν ^ (5:ℕ)
  - 74112 * s ^ (10:ℕ) * ν ^ (7:ℕ) - 198784 * s ^ (8:ℕ) * ν ^ (9:ℕ)
  - 171712 * s ^ (6:ℕ) * ν ^ (11:ℕ) + 4032 * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 41472 * s ^ (2:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3r7 (e s ν : ℝ) : ℝ :=
  544 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν + 16352 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 137088 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 391168 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 368096 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) + 87840 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 10368 * e ^ (3:ℕ) * ν ^ (13:ℕ) + 896 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν
  + 28416 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 240576 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 677696 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 611520 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 70848 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 76032 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  + 352 * e * s ^ (14:ℕ) * ν + 13152 * e * s ^ (12:ℕ) * ν ^ (3:ℕ)
  + 117120 * e * s ^ (10:ℕ) * ν ^ (5:ℕ) + 339328 * e * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 303264 * e * s ^ (6:ℕ) * ν ^ (9:ℕ) - 61920 * e * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 130176 * e * s ^ (2:ℕ) * ν ^ (13:ℕ) + 1088 * s ^ (13:ℕ) * ν ^ (3:ℕ)
  + 13632 * s ^ (11:ℕ) * ν ^ (5:ℕ) + 52800 * s ^ (9:ℕ) * ν ^ (7:ℕ) + 59840 * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 44928 * s ^ (5:ℕ) * ν ^ (11:ℕ) - 64512 * s ^ (3:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3r8 (e s ν : ℝ) : ℝ :=
  -(1088 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν) - 32704 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 274176 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 782336 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 736192 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 175680 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 20736 * e ^ (2:ℕ) * ν ^ (13:ℕ) - 1344 * e * s ^ (13:ℕ) * ν
  - 41408 * e * s ^ (11:ℕ) * ν ^ (3:ℕ) - 345216 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 948096 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) - 798272 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 44736 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) + 110592 * e * s * ν ^ (13:ℕ) - 352 * s ^ (14:ℕ) * ν
  - 11488 * s ^ (12:ℕ) * ν ^ (3:ℕ) - 94656 * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 238144 * s ^ (8:ℕ) * ν ^ (7:ℕ) - 127072 * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 136992 * s ^ (4:ℕ) * ν ^ (11:ℕ) + 109440 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pa3r9 (e s ν : ℝ) : ℝ :=
  544 * e * s ^ (12:ℕ) * ν + 16352 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 137088 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 391168 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 368096 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) + 87840 * e * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 10368 * e * ν ^ (13:ℕ) + 448 * s ^ (13:ℕ) * ν + 12992 * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 104640 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 270400 * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 186752 * s ^ (5:ℕ) * ν ^ (9:ℕ) - 26112 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 34560 * s * ν ^ (13:ℕ)
/-- Real part of the numerator of `a3`. -/
def qa3R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pa3r0 e s ν * k ^ (3:ℕ) + pa3r1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pa3r2 e s ν * w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ)
  + pa3r3 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pa3r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ)
  + pa3r5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pa3r6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ)
  + pa3r7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pa3r8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pa3r9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `a3`. -/
def qa3I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pa3i0 e s ν * k ^ (3:ℕ) + pa3i1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pa3i2 e s ν * w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ)
  + pa3i3 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pa3i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ)
  + pa3i5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pa3i6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ)
  + pa3i7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pa3i8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
  + pa3i9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ)
/-- Denominator of `a3`. -/
def qa3D (_w _c _e s ν : ℝ) : ℝ := 6912 * ν ^ (7:ℕ) * s * (fS1 s ν) ^ (5:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c0 (e s ν : ℝ) :
    (ν * pa3i0 e s ν =
      pa3u0i0 e s ν) := by
  simp only [pa3i0, pa3u0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c1 (e s ν : ℝ) :
    (ν * pa3i1 e s ν =
      pa3u0i1 e s ν) := by
  simp only [pa3i1, pa3u0i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c2 (e s ν : ℝ) :
    (ν * pa3i2 e s ν =
      pa3u0i2 e s ν) := by
  simp only [pa3i2, pa3u0i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c3 (e s ν : ℝ) :
    (ν * pa3i3 e s ν =
      pa3u0i3 e s ν) := by
  simp only [pa3i3, pa3u0i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c4 (e s ν : ℝ) :
    (ν * pa3i4 e s ν =
      pa3u0i4 e s ν) := by
  simp only [pa3i4, pa3u0i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c5 (e s ν : ℝ) :
    (ν * pa3i5 e s ν =
      pa3u0i5 e s ν + (fS1 s ν) * pa3u1i0 e s ν) := by
  simp only [fS1, pa3i5, pa3u0i5, pa3u1i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c6 (e s ν : ℝ) :
    (ν * pa3i6 e s ν =
      pa3u0i6 e s ν + (fS1 s ν) * pa3u1i1 e s ν) := by
  simp only [fS1, pa3i6, pa3u0i6, pa3u1i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c7 (e s ν : ℝ) :
    (ν * pa3i7 e s ν =
      pa3u0i7 e s ν) := by
  simp only [pa3i7, pa3u0i7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c8 (e s ν : ℝ) :
    (ν * pa3i8 e s ν =
      pa3u0i8 e s ν + (fS1 s ν) * pa3u1i2 e s ν) := by
  simp only [fS1, pa3i8, pa3u0i8, pa3u1i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c9 (e s ν : ℝ) :
    (ν * pa3i9 e s ν =
      pa3u0i9 e s ν + (fS1 s ν) * pa3u1i3 e s ν) := by
  simp only [fS1, pa3i9, pa3u0i9, pa3u1i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c10 (e s ν : ℝ) :
    (ν * pa3r0 e s ν =
      pa3u0r0 e s ν) := by
  simp only [pa3r0, pa3u0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c11 (e s ν : ℝ) :
    (ν * pa3r1 e s ν =
      pa3u0r1 e s ν) := by
  simp only [pa3r1, pa3u0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c12 (e s ν : ℝ) :
    (ν * pa3r2 e s ν =
      pa3u0r2 e s ν) := by
  simp only [pa3r2, pa3u0r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c13 (e s ν : ℝ) :
    (ν * pa3r3 e s ν =
      pa3u0r3 e s ν) := by
  simp only [pa3r3, pa3u0r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c14 (e s ν : ℝ) :
    (ν * pa3r4 e s ν =
      pa3u0r4 e s ν) := by
  simp only [pa3r4, pa3u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c15 (e s ν : ℝ) :
    (ν * pa3r5 e s ν =
      pa3u0r5 e s ν + (fS1 s ν) * pa3u1r0 e s ν) := by
  simp only [fS1, pa3r5, pa3u0r5, pa3u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c16 (e s ν : ℝ) :
    (ν * pa3r6 e s ν =
      pa3u0r6 e s ν + (fS1 s ν) * pa3u1r1 e s ν) := by
  simp only [fS1, pa3r6, pa3u0r6, pa3u1r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c17 (e s ν : ℝ) :
    (ν * pa3r7 e s ν =
      pa3u0r7 e s ν) := by
  simp only [pa3r7, pa3u0r7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c18 (e s ν : ℝ) :
    (ν * pa3r8 e s ν =
      pa3u0r8 e s ν + (fS1 s ν) * pa3u1r2 e s ν) := by
  simp only [fS1, pa3r8, pa3u0r8, pa3u1r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem ia3c19 (e s ν : ℝ) :
    (ν * pa3r9 e s ν =
      pa3u0r9 e s ν + (fS1 s ν) * pa3u1r3 e s ν) := by
  simp only [fS1, pa3r9, pa3u0r9, pa3u1r3]; ring
/-- The real part of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem aa3r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qa3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (ν) =
      qa3_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V + (fS1 s ν) * qa3_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k
          V := by
  have hia3c10_0 := ia3c10 e s ν
  have hia3c11_0 := ia3c11 e s ν
  have hia3c12_0 := ia3c12 e s ν
  have hia3c13_0 := ia3c13 e s ν
  have hia3c14_0 := ia3c14 e s ν
  have hia3c15_0 := ia3c15 e s ν
  have hia3c16_0 := ia3c16 e s ν
  have hia3c17_0 := ia3c17 e s ν
  have hia3c18_0 := ia3c18 e s ν
  have hia3c19_0 := ia3c19 e s ν
  simp only [qa3R, qa3_0R, qa3_1R]
  linear_combination k ^ (3:ℕ) * hia3c10_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hia3c11_0
    + w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ) * hia3c12_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hia3c13_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ) * hia3c14_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hia3c15_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ) * hia3c16_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hia3c17_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hia3c18_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hia3c19_0
/-- The imaginary part of the step `a3`. -/
@[tmio M, powerlib_domain] private theorem aa3i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qa3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (ν) =
      qa3_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V + (fS1 s ν) * qa3_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k
          V := by
  have hia3c0_0 := ia3c0 e s ν
  have hia3c1_0 := ia3c1 e s ν
  have hia3c2_0 := ia3c2 e s ν
  have hia3c3_0 := ia3c3 e s ν
  have hia3c4_0 := ia3c4 e s ν
  have hia3c5_0 := ia3c5 e s ν
  have hia3c6_0 := ia3c6 e s ν
  have hia3c7_0 := ia3c7 e s ν
  have hia3c8_0 := ia3c8 e s ν
  have hia3c9_0 := ia3c9 e s ν
  simp only [qa3I, qa3_0I, qa3_1I]
  linear_combination k ^ (3:ℕ) * hia3c0_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ) * hia3c1_0
    + w ^ (2:ℕ) * c * β₂ * k * V ^ (2:ℕ) * hia3c2_0
    + w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ) * hia3c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * k * V ^ (2:ℕ) * hia3c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ) * hia3c5_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * k * V ^ (2:ℕ) * hia3c6_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ) * hia3c7_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ) * hia3c8_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * k * V ^ (2:ℕ) * hia3c9_0
/-- The closed form of the step `a3` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem ga3 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X x_a3_0
    x_a3_1 : ℂ) (hX : X = (1:ℂ) * x_a3_0 + (1:ℂ) * x_a3_1) (h_a3_0 : x_a3_0 * ((qa3_0D w c e s ν :
    ℝ) : ℂ) = ((qa3_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qa3_0I w c e s ν α β γ α₂ β₂
    γ₂ α₃ k V : ℝ) : ℂ) * I) (h_a3_1 : x_a3_1 * ((qa3_1D w c e s ν : ℝ) : ℂ) = ((qa3_1R w c e s ν α
    β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qa3_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qa3D w c e s ν : ℝ) : ℂ) = ((qa3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qa3I w c
        e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (ν : ℝ) ≠ 0 := hν
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aa3r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aa3i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qa3D w c e s ν * (ν) : ℝ) : ℂ) = (((1:ℝ) * 1 * qa3_0D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qa3D, qa3_0D]; ring)
  push_cast at hD0
  have hD1 : ((qa3D w c e s ν * (ν) : ℝ) : ℂ) = (((1:ℝ) * (fS1 s ν) * qa3_1D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qa3D, qa3_1D]; ring)
  push_cast at hD1
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_a3_0) * hD0 + ((1:ℂ)) * h_a3_0 + ((1:ℂ) * x_a3_1) * hD1 + ((1:ℂ) *
      ((fS1 s ν : ℝ) : ℂ)) * h_a3_1 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0i0 (e s ν : ℝ) : ℝ :=
  1176 * e ^ (9:ℕ) * s ^ (8:ℕ) * ν + 44760 * e ^ (9:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 435048 * e ^ (9:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 550440 * e ^ (9:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 532224 * e ^ (9:ℕ) * ν ^ (9:ℕ) + 3996 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν
  + 154980 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 1457028 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 806220 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 4647024 * e ^ (8:ℕ) * s * ν ^ (9:ℕ)
  + 4932 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν + 195942 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 1713966 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 1496454 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 11760498 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 762912 * e ^ (7:ℕ) * ν ^ (11:ℕ)
  + 2580 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν + 111909 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 991815 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 1386513 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 8199495 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 3055104 * e ^ (6:ℕ) * s * ν ^ (11:ℕ)
  + 468 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν + 33147 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 559563 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 2773011 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 572685 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 6312258 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 372384 * e ^ (5:ℕ) * ν ^ (13:ℕ) + 7995 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 326904 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) + 2975610 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 2059848 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) - 24354405 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  - 9442656 * e ^ (4:ℕ) * s * ν ^ (13:ℕ) + 1035 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  + 79155 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) + 938745 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 690615 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) - 2691720 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 834930 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) - 7011360 * e ^ (3:ℕ) * ν ^ (15:ℕ)
  + 11472 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) + 392223 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 4328961 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ) + 14021829 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  + 15069267 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) + 2058048 * e ^ (2:ℕ) * s * ν ^ (15:ℕ)
  - 513 * e * s ^ (12:ℕ) * ν ^ (5:ℕ) + 17460 * e * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 259668 * e * s ^ (8:ℕ) * ν ^ (9:ℕ) - 1204830 * e * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 3165507 * e * s ^ (4:ℕ) * ν ^ (13:ℕ) + 4841370 * e * s ^ (2:ℕ) * ν ^ (15:ℕ)
  + 1376352 * e * ν ^ (17:ℕ) + 1737 * s ^ (11:ℕ) * ν ^ (7:ℕ) + 26352 * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 492426 * s ^ (7:ℕ) * ν ^ (11:ℕ) + 4978296 * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 13760037 * s ^ (3:ℕ) * ν ^ (15:ℕ) + 9249552 * s * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0i1 (e s ν : ℝ) : ℝ :=
  900 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 24300 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 175500 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 281700 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 129600 * e ^ (6:ℕ) * s * ν ^ (11:ℕ) + 2340 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 59940 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 368820 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 100620 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 677160 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 466560 * e ^ (5:ℕ) * ν ^ (13:ℕ) + 1980 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 45180 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) + 162540 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 994860 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) - 2306520 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  - 1192320 * e ^ (4:ℕ) * s * ν ^ (13:ℕ) + 540 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  + 11520 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) + 27000 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 311040 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) - 37620 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 911520 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) + 622080 * e ^ (3:ℕ) * ν ^ (15:ℕ)
  + 3240 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) + 83340 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 520020 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ) + 206820 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 829260 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) - 596160 * e ^ (2:ℕ) * s * ν ^ (15:ℕ)
  + 1260 * e * s ^ (12:ℕ) * ν ^ (5:ℕ) + 27180 * e * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 51300 * e * s ^ (8:ℕ) * ν ^ (9:ℕ) - 1201860 * e * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 3854880 * e * s ^ (4:ℕ) * ν ^ (13:ℕ) - 4027320 * e * s ^ (2:ℕ) * ν ^ (15:ℕ)
  - 1399680 * e * ν ^ (17:ℕ) + 4860 * s ^ (11:ℕ) * ν ^ (7:ℕ) + 150660 * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 1472580 * s ^ (7:ℕ) * ν ^ (11:ℕ) + 5311980 * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 6784560 * s ^ (3:ℕ) * ν ^ (15:ℕ) + 2799360 * s * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0i2 (e s ν : ℝ) : ℝ :=
  2352 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν + 89520 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 870096 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 1100880 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 1064448 * e ^ (7:ℕ) * ν ^ (9:ℕ) + 5284 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν
  + 211140 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 2019732 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 1111660 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 6923016 * e ^ (6:ℕ) * s * ν ^ (9:ℕ)
  + 3512 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν + 154770 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 1418226 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 1428370 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 11421738 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 432000 * e ^ (5:ℕ) * ν ^ (11:ℕ)
  + 580 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν + 41035 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 517485 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) + 981145 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 1232035 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 8158320 * e ^ (4:ℕ) * s * ν ^ (11:ℕ)
  + 7898 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 274158 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 2489394 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 2353634 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 1924092 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 4684608 * e ^ (3:ℕ) * ν ^ (13:ℕ)
  + 13 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 27597 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 32349 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 5822609 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 17770662 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 3476088 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  + 7842 * e * s ^ (10:ℕ) * ν ^ (5:ℕ) + 191724 * e * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 1456176 * e * s ^ (6:ℕ) * ν ^ (9:ℕ) + 3367332 * e * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 2739582 * e * s ^ (2:ℕ) * ν ^ (13:ℕ) - 3157056 * e * ν ^ (15:ℕ) - 351 * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 17550 * s ^ (9:ℕ) * ν ^ (7:ℕ) + 270972 * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 628830 * s ^ (5:ℕ) * ν ^ (11:ℕ) - 6448221 * s ^ (3:ℕ) * ν ^ (13:ℕ) - 10750320 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0i3 (e s ν : ℝ) : ℝ :=
  300 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 8100 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 58500 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 93900 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 43200 * e ^ (4:ℕ) * s * ν ^ (11:ℕ) + 540 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 13140 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 66420 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 111780 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 372960 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 207360 * e ^ (3:ℕ) * ν ^ (13:ℕ) + 240 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 3840 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) - 24480 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 439680 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) - 791760 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  - 380160 * e ^ (2:ℕ) * s * ν ^ (13:ℕ) - 300 * e * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 8100 * e * s ^ (8:ℕ) * ν ^ (7:ℕ) - 58500 * e * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 93900 * e * s ^ (4:ℕ) * ν ^ (11:ℕ) - 43200 * e * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 360 * s ^ (11:ℕ) * ν ^ (5:ℕ) + 4860 * s ^ (9:ℕ) * ν ^ (7:ℕ) - 61020 * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 835020 * s ^ (5:ℕ) * ν ^ (11:ℕ) - 1469340 * s ^ (3:ℕ) * ν ^ (13:ℕ) - 699840 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0i4 (e s ν : ℝ) : ℝ :=
  -(1176 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν) - 44760 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 435048 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 550440 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 532224 * e ^ (6:ℕ) * ν ^ (9:ℕ) - 2728 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν
  - 104160 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 963264 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 432640 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 3193992 * e ^ (5:ℕ) * s * ν ^ (9:ℕ)
  - 1928 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν - 72252 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 559524 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 1325164 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 5328252 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 633312 * e ^ (4:ℕ) * ν ^ (11:ℕ)
  - 376 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν - 15936 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 153768 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) + 20432 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 1831344 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 2018304 * e ^ (3:ℕ) * s * ν ^ (11:ℕ)
  - 3498 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) - 148446 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 1414494 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 311862 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 7332192 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 470016 * e ^ (2:ℕ) * ν ^ (13:ℕ)
  - 414 * e * s ^ (11:ℕ) * ν ^ (3:ℕ) - 24090 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 213042 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) + 889770 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 4415256 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) + 4027320 * e * s * ν ^ (13:ℕ)
  - 642 * s ^ (10:ℕ) * ν ^ (5:ℕ) - 91698 * s ^ (8:ℕ) * ν ^ (7:ℕ) - 1450146 * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 3869334 * s ^ (4:ℕ) * ν ^ (11:ℕ) - 1462212 * s ^ (2:ℕ) * ν ^ (13:ℕ) + 2776032 * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0i5 (e s ν : ℝ) : ℝ :=
  900 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 24300 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 175500 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 281700 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 129600 * e ^ (4:ℕ) * s * ν ^ (11:ℕ) + 1080 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 28080 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 181440 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 127440 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 182520 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 155520 * e ^ (3:ℕ) * ν ^ (13:ℕ) + 180 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 6480 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) + 78840 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 372240 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) + 532980 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  + 233280 * e ^ (2:ℕ) * s * ν ^ (13:ℕ) + 3240 * e * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 95040 * e * s ^ (8:ℕ) * ν ^ (7:ℕ) + 835920 * e * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 2488320 * e * s ^ (4:ℕ) * ν ^ (11:ℕ) + 2832840 * e * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 1088640 * e * ν ^ (15:ℕ) - 540 * s ^ (11:ℕ) * ν ^ (5:ℕ) - 16740 * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 163620 * s ^ (7:ℕ) * ν ^ (9:ℕ) - 590220 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 753840 * s ^ (3:ℕ) * ν ^ (13:ℕ) - 311040 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0i6 (e s ν : ℝ) : ℝ :=
  -(300 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)) - 8100 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 58500 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 93900 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 43200 * e ^ (3:ℕ) * s * ν ^ (11:ℕ) - 360 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 9360 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 60480 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 42480 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) + 60840 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 51840 * e ^ (2:ℕ) * ν ^ (13:ℕ) - 60 * e * s ^ (11:ℕ) * ν ^ (3:ℕ)
  - 960 * e * s ^ (9:ℕ) * ν ^ (5:ℕ) + 6120 * e * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 109920 * e * s ^ (5:ℕ) * ν ^ (9:ℕ) + 197940 * e * s ^ (3:ℕ) * ν ^ (11:ℕ)
  + 95040 * e * s * ν ^ (13:ℕ) - 780 * s ^ (10:ℕ) * ν ^ (5:ℕ) - 19980 * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 122940 * s ^ (6:ℕ) * ν ^ (9:ℕ) - 33540 * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 225720 * s ^ (2:ℕ) * ν ^ (13:ℕ) + 155520 * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0i7 (e s ν : ℝ) : ℝ :=
  1470 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν + 55950 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 543810 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 688050 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 665280 * e ^ (5:ℕ) * ν ^ (9:ℕ) + 1805 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  + 76455 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 731775 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 40445 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 3727080 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  + 335 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν + 23649 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 261645 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 180493 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 2863080 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 543456 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  + 4676 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 144360 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 1348428 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 3289040 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 2598696 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) - 385 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 1875 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 30735 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 1047295 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) - 2194650 * e * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 1645920 * e * ν ^ (13:ℕ) + 207 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 10935 * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 173259 * s ^ (5:ℕ) * ν ^ (9:ℕ) + 339435 * s ^ (3:ℕ) * ν ^ (11:ℕ) + 4130352 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0i8 (e s ν : ℝ) : ℝ :=
  300 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 8100 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 58500 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 93900 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 43200 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 120 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 2520 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 3960 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 102840 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) - 208080 * e * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 103680 * e * ν ^ (13:ℕ) + 900 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 24300 * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 175500 * s ^ (5:ℕ) * ν ^ (9:ℕ) + 281700 * s ^ (3:ℕ) * ν ^ (11:ℕ) + 129600 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0i9 (e s ν : ℝ) : ℝ :=
  -(1764 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν) - 67140 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 652572 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 825660 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 798336 * e ^ (4:ℕ) * ν ^ (9:ℕ) - 1866 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 75870 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 745758 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 614730 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 2130624 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 102 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν - 7158 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 61566 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 302286 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 1003068 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 44928 * e ^ (2:ℕ) * ν ^ (11:ℕ)
  - 1082 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) - 63630 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 798366 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) - 1669370 * e * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 933552 * e * s * ν ^ (11:ℕ) - 74 * s ^ (10:ℕ) * ν ^ (3:ℕ) + 330 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 134658 * s ^ (6:ℕ) * ν ^ (7:ℕ) + 1788670 * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 3252816 * s ^ (2:ℕ) * ν ^ (11:ℕ) - 2203200 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0i10 (e s ν : ℝ) : ℝ :=
  294 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν + 11190 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 108762 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 137610 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 133056 * e ^ (3:ℕ) * ν ^ (9:ℕ) + 365 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  + 13335 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 117375 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 14765 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 435240 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  + 71 * e * s ^ (10:ℕ) * ν + 1851 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) - 2577 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 231607 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) - 439794 * e * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 133056 * e * ν ^ (11:ℕ) + 801 * s ^ (9:ℕ) * ν ^ (3:ℕ) + 28815 * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 243363 * s ^ (5:ℕ) * ν ^ (7:ℕ) - 93315 * s ^ (3:ℕ) * ν ^ (9:ℕ) - 1172664 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0i11 (e s ν : ℝ) : ℝ :=
  -(300 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)) - 8100 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 58500 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) - 93900 * e * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 43200 * e * s * ν ^ (11:ℕ) + 60 * s ^ (10:ℕ) * ν ^ (3:ℕ) + 1260 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 1980 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 51420 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 104040 * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 51840 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0i12 (e s ν : ℝ) : ℝ :=
  294 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν + 11190 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 108762 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 137610 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 133056 * e ^ (3:ℕ) * ν ^ (9:ℕ) + 81 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  + 4815 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 43083 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 156915 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 713664 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  + 1230 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) + 30990 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 209490 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) + 110610 * e * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 241920 * e * ν ^ (11:ℕ) - 63 * s ^ (9:ℕ) * ν ^ (3:ℕ) + 3375 * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 63531 * s ^ (5:ℕ) * ν ^ (7:ℕ) + 60525 * s ^ (3:ℕ) * ν ^ (9:ℕ) - 517968 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0i13 (e s ν : ℝ) : ℝ :=
  -(588 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν) - 22380 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 217524 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 275220 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 266112 * e ^ (2:ℕ) * ν ^ (9:ℕ) - 10 * e * s ^ (9:ℕ) * ν - 2670 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 34470 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) + 34070 * e * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 411480 * e * s * ν ^ (9:ℕ) - 348 * s ^ (8:ℕ) * ν ^ (3:ℕ) - 25860 * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 333204 * s ^ (4:ℕ) * ν ^ (7:ℕ) - 572940 * s ^ (2:ℕ) * ν ^ (9:ℕ) + 425952 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0i14 (e s ν : ℝ) : ℝ :=
  294 * e * s ^ (8:ℕ) * ν + 11190 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) + 108762 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 137610 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) - 133056 * e * ν ^ (9:ℕ) - 71 * s ^ (9:ℕ) * ν
  - 2145 * s ^ (7:ℕ) * ν ^ (3:ℕ) - 8613 * s ^ (5:ℕ) * ν ^ (5:ℕ) + 122845 * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 302184 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0r0 (e s ν : ℝ) : ℝ :=
  284 * e ^ (9:ℕ) * s ^ (9:ℕ) + 8580 * e ^ (9:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 34452 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 491380 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 1208736 * e ^ (9:ℕ) * s * ν ^ (8:ℕ) + 852 * e ^ (8:ℕ) * s ^ (10:ℕ)
  + 24588 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 24876 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 2472636 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 5340528 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 1280448 * e ^ (8:ℕ) * ν ^ (10:ℕ) + 852 * e ^ (7:ℕ) * s ^ (11:ℕ)
  + 22027 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 145299 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 4566999 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 8247053 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 5657472 * e ^ (7:ℕ) * s * ν ^ (10:ℕ) + 284 * e ^ (6:ℕ) * s ^ (12:ℕ)
  + 6057 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) - 187011 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 3459319 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 6409965 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 4159962 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 1682208 * e ^ (6:ℕ) * ν ^ (12:ℕ)
  + 1485 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) - 11260 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 847590 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 6489540 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 9197095 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 1468800 * e ^ (5:ℕ) * s * ν ^ (12:ℕ)
  + 1447 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 39219 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 207243 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 7848593 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 17419320 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 5363874 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 4984416 * e ^ (4:ℕ) * ν ^ (14:ℕ) + 1992 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 157383 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) - 3117429 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 9506229 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) - 10558863 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 14378688 * e ^ (3:ℕ) * s * ν ^ (14:ℕ) + 2801 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 82992 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) + 612180 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 1345294 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) - 11943693 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 17770698 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 4766688 * e ^ (2:ℕ) * ν ^ (16:ℕ)
  + 5679 * e * s ^ (11:ℕ) * ν ^ (6:ℕ) + 22500 * e * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 725958 * e * s ^ (7:ℕ) * ν ^ (10:ℕ) + 641700 * e * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 7540479 * e * s ^ (3:ℕ) * ν ^ (14:ℕ) + 972000 * e * s * ν ^ (16:ℕ)
  + 558 * s ^ (12:ℕ) * ν ^ (6:ℕ) + 15498 * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 293544 * s ^ (8:ℕ) * ν ^ (10:ℕ) + 2227464 * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 3568698 * s ^ (4:ℕ) * ν ^ (14:ℕ) - 3628962 * s ^ (2:ℕ) * ν ^ (16:ℕ) - 5248800 * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0r1 (e s ν : ℝ) : ℝ :=
  180 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 3780 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 5940 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 154260 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 312120 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 155520 * e ^ (6:ℕ) * ν ^ (12:ℕ)
  + 360 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 4860 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 61020 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 835020 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 1469340 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 699840 * e ^ (5:ℕ) * s * ν ^ (12:ℕ)
  + 180 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) - 1980 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 147420 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 1219140 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 1693800 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 308880 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 311040 * e ^ (4:ℕ) * ν ^ (14:ℕ) - 2520 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 65520 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) - 423360 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 297360 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) + 425880 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 362880 * e ^ (3:ℕ) * s * ν ^ (14:ℕ) + 540 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 8460 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) - 58860 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 995220 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) - 1627200 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 543240 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 155520 * e ^ (2:ℕ) * ν ^ (16:ℕ)
  - 6480 * e * s ^ (11:ℕ) * ν ^ (6:ℕ) - 181980 * e * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 1453140 * e * s ^ (7:ℕ) * ν ^ (10:ℕ) - 3397140 * e * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 3130380 * e * s ^ (3:ℕ) * ν ^ (14:ℕ) - 1010880 * e * s * ν ^ (16:ℕ)
  + 1080 * s ^ (12:ℕ) * ν ^ (6:ℕ) + 28620 * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 176580 * s ^ (8:ℕ) * ν ^ (10:ℕ) - 292140 * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 3804300 * s ^ (4:ℕ) * ν ^ (14:ℕ) - 6162480 * s ^ (2:ℕ) * ν ^ (16:ℕ) - 2799360 * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0r2 (e s ν : ℝ) : ℝ :=
  568 * e ^ (7:ℕ) * s ^ (9:ℕ) + 17160 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 68904 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 982760 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 2417472 * e ^ (7:ℕ) * s * ν ^ (8:ℕ) + 1136 * e ^ (6:ℕ) * s ^ (10:ℕ)
  + 33660 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 35508 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 3477100 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 7726644 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 1974240 * e ^ (6:ℕ) * ν ^ (10:ℕ) + 568 * e ^ (5:ℕ) * s ^ (11:ℕ)
  + 15845 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 144621 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 4109105 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 8056447 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 5051160 * e ^ (5:ℕ) * s * ν ^ (10:ℕ) + 1480 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 49530 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 1139490 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 2539190 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 1188810 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 4790880 * e ^ (4:ℕ) * ν ^ (12:ℕ) + 2135 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 63235 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 361875 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 1617415 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 928910 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 7728480 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) + 938 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 161598 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 2553186 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 1880674 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 13619448 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 4642272 * e ^ (2:ℕ) * ν ^ (14:ℕ) + 1351 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 22254 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) - 21312 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 1594598 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) - 5298039 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 7547256 * e * s * ν ^ (14:ℕ) + 4050 * s ^ (10:ℕ) * ν ^ (6:ℕ) - 8424 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 1082700 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 4103352 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 3154950 * s ^ (2:ℕ) * ν ^ (14:ℕ) + 5062176 * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0r3 (e s ν : ℝ) : ℝ :=
  60 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 1260 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 1980 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 51420 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 104040 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 51840 * e ^ (4:ℕ) * ν ^ (12:ℕ)
  + 60 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 60 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 30420 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 285420 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 479640 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 224640 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  - 1440 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) - 37440 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 241920 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) - 169920 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 243360 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) + 207360 * e ^ (2:ℕ) * ν ^ (14:ℕ)
  - 60 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) - 1260 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 1980 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) + 51420 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 104040 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) + 51840 * e * s * ν ^ (14:ℕ)
  - 2340 * s ^ (10:ℕ) * ν ^ (6:ℕ) - 59940 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 368820 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 100620 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 677160 * s ^ (2:ℕ) * ν ^ (14:ℕ) + 466560 * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0r4 (e s ν : ℝ) : ℝ :=
  -(284 * e ^ (6:ℕ) * s ^ (9:ℕ)) - 8580 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 34452 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 491380 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 1208736 * e ^ (6:ℕ) * s * ν ^ (8:ℕ) - 568 * e ^ (5:ℕ) * s ^ (10:ℕ)
  - 15996 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 7284 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 1699532 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 3549852 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 906336 * e ^ (5:ℕ) * ν ^ (10:ℕ) - 284 * e ^ (4:ℕ) * s ^ (11:ℕ)
  - 5860 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 99348 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 1948540 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 2782136 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 3208680 * e ^ (4:ℕ) * s * ν ^ (10:ℕ) + 850 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 50790 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 686910 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 2218450 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 1356840 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 570240 * e ^ (3:ℕ) * ν ^ (12:ℕ) - 706 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 21178 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 28542 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 3070946 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 5905964 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 3336768 * e ^ (2:ℕ) * s * ν ^ (12:ℕ) + 490 * e * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 81114 * e * s ^ (8:ℕ) * ν ^ (6:ℕ) + 1244610 * e * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 2939902 * e * s ^ (4:ℕ) * ν ^ (10:ℕ) + 722700 * e * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 1744416 * e * ν ^ (14:ℕ) - 460 * s ^ (11:ℕ) * ν ^ (4:ℕ) - 26484 * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 242820 * s ^ (7:ℕ) * ν ^ (8:ℕ) + 994028 * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 5766480 * s ^ (3:ℕ) * ν ^ (12:ℕ) + 6283656 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0r5 (e s ν : ℝ) : ℝ :=
  180 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 3780 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 5940 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 154260 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 312120 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 155520 * e ^ (4:ℕ) * ν ^ (12:ℕ)
  + 180 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 2880 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 18360 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 329760 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 593820 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 285120 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  - 360 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) - 12960 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 157680 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) - 744480 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 1065960 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) - 466560 * e ^ (2:ℕ) * ν ^ (14:ℕ)
  + 900 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) + 25200 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 199800 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) + 457200 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 411300 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) + 129600 * e * s * ν ^ (14:ℕ)
  + 1620 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 50220 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 490860 * s ^ (6:ℕ) * ν ^ (10:ℕ) + 1770660 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 2261520 * s ^ (2:ℕ) * ν ^ (14:ℕ) + 933120 * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0r6 (e s ν : ℝ) : ℝ :=
  -(60 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)) - 1260 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 1980 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) + 51420 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 104040 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) + 51840 * e ^ (3:ℕ) * ν ^ (12:ℕ)
  - 60 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) - 960 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 6120 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 109920 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 197940 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 95040 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  + 360 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) + 9360 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 60480 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) + 42480 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 60840 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) - 51840 * e * ν ^ (14:ℕ) - 120 * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 1620 * s ^ (9:ℕ) * ν ^ (6:ℕ) + 20340 * s ^ (7:ℕ) * ν ^ (8:ℕ) + 278340 * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 489780 * s ^ (3:ℕ) * ν ^ (12:ℕ) + 233280 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0r7 (e s ν : ℝ) : ℝ :=
  355 * e ^ (5:ℕ) * s ^ (9:ℕ) + 10725 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 43065 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 614225 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 1510920 * e ^ (5:ℕ) * s * ν ^ (8:ℕ) + 355 * e ^ (4:ℕ) * s ^ (10:ℕ)
  + 10575 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 17805 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 1569275 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 3398850 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 1252800 * e ^ (4:ℕ) * ν ^ (10:ℕ) + 376 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 53340 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 995352 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 2688860 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 153576 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  + 1165 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 31851 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 207375 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 337967 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 1923840 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 1927584 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  + 2685 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) + 14775 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 248505 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) + 834525 * e * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 3859920 * e * s * ν ^ (12:ℕ) + 90 * s ^ (10:ℕ) * ν ^ (4:ℕ) + 972 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 50220 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 908316 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 2831490 * s ^ (2:ℕ) * ν ^ (12:ℕ) - 1656288 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0r8 (e s ν : ℝ) : ℝ :=
  60 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 1260 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 1980 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 51420 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 104040 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 51840 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  - 600 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) - 16200 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 117000 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) - 187800 * e * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 86400 * e * s * ν ^ (12:ℕ) + 180 * s ^ (10:ℕ) * ν ^ (4:ℕ) + 3780 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 5940 * s ^ (6:ℕ) * ν ^ (8:ℕ) - 154260 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 312120 * s ^ (2:ℕ) * ν ^ (12:ℕ) - 155520 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0r9 (e s ν : ℝ) : ℝ :=
  -(426 * e ^ (4:ℕ) * s ^ (9:ℕ)) - 12870 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 51678 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 737070 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 1813104 * e ^ (4:ℕ) * s * ν ^ (8:ℕ) - 426 * e ^ (3:ℕ) * s ^ (10:ℕ)
  - 13122 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 31338 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 1134474 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 2692764 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 533952 * e ^ (3:ℕ) * ν ^ (10:ℕ) - 34 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 21450 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 338058 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 507950 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 499824 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  - 454 * e * s ^ (10:ℕ) * ν ^ (2:ℕ) - 18846 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 160422 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) + 300662 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 1268676 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 825984 * e * ν ^ (12:ℕ) + 1176 * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 46560 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 337128 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 1283760 * s ^ (3:ℕ) * ν ^ (10:ℕ) - 5377104 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0r10 (e s ν : ℝ) : ℝ :=
  71 * e ^ (3:ℕ) * s ^ (9:ℕ) + 2145 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 8613 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 122845 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 302184 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) + 71 * e ^ (2:ℕ) * s ^ (10:ℕ)
  + 1851 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 2577 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 231607 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 439794 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 133056 * e ^ (2:ℕ) * ν ^ (10:ℕ) - 365 * e * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 13335 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) - 117375 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 14765 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 435240 * e * s * ν ^ (10:ℕ) + 142 * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 3408 * s ^ (8:ℕ) * ν ^ (4:ℕ) - 16344 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 571976 * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 1017198 * s ^ (2:ℕ) * ν ^ (10:ℕ) + 399168 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0r11 (e s ν : ℝ) : ℝ :=
  -(60 * e * s ^ (10:ℕ) * ν ^ (2:ℕ)) - 1260 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 1980 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) + 51420 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 104040 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 51840 * e * ν ^ (12:ℕ) - 300 * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 8100 * s ^ (7:ℕ) * ν ^ (6:ℕ) - 58500 * s ^ (5:ℕ) * ν ^ (8:ℕ) - 93900 * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 43200 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0r12 (e s ν : ℝ) : ℝ :=
  71 * e ^ (3:ℕ) * s ^ (9:ℕ) + 2145 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 8613 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 122845 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 302184 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) - 54 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 14670 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 224442 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 435330 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 292896 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  + 215 * e * s ^ (9:ℕ) * ν ^ (2:ℕ) + 3585 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 11835 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) - 340285 * e * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 497880 * e * s * ν ^ (10:ℕ) + 882 * s ^ (8:ℕ) * ν ^ (4:ℕ) + 5130 * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 123714 * s ^ (4:ℕ) * ν ^ (8:ℕ) - 462330 * s ^ (2:ℕ) * ν ^ (10:ℕ) + 184032 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0r13 (e s ν : ℝ) : ℝ :=
  -(142 * e ^ (2:ℕ) * s ^ (9:ℕ)) - 4290 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 17226 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 245690 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 604368 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) - 240 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 3480 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 115680 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 297720 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 159840 * e * ν ^ (10:ℕ) - 152 * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 6960 * s ^ (7:ℕ) * ν ^ (4:ℕ) - 51696 * s ^ (5:ℕ) * ν ^ (6:ℕ) + 279760 * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 1015848 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmb31u0r14 (e s ν : ℝ) : ℝ :=
  71 * e * s ^ (9:ℕ) + 2145 * e * s ^ (7:ℕ) * ν ^ (2:ℕ) + 8613 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 122845 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 302184 * e * s * ν ^ (8:ℕ) + 294 * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 11190 * s ^ (6:ℕ) * ν ^ (4:ℕ) + 108762 * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 137610 * s ^ (2:ℕ) * ν ^ (8:ℕ) - 133056 * ν ^ (10:ℕ)
/-- Real part of the numerator of `mb31_0`. -/
def qmb31_0R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmb31u0r0 e s ν * w ^ (3:ℕ) * β ^ (3:ℕ) * V ^ (3:ℕ)
  + pmb31u0r1 e s ν * w ^ (3:ℕ) * c * β * β₂ * V ^ (3:ℕ)
  + pmb31u0r2 e s ν * w ^ (4:ℕ) * c * α * β ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u0r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * α₂ * V ^ (3:ℕ)
  + pmb31u0r4 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u0r5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * β₂ * V ^ (3:ℕ)
  + pmb31u0r6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * β * γ₂ * V ^ (3:ℕ)
  + pmb31u0r7 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β * V ^ (3:ℕ)
  + pmb31u0r8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * α₂ * V ^ (3:ℕ)
  + pmb31u0r9 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pmb31u0r10 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u0r11 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * α * γ₂ * V ^ (3:ℕ)
  + pmb31u0r12 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * V ^ (3:ℕ)
  + pmb31u0r13 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u0r14 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
/-- Imaginary part of the numerator of `mb31_0`. -/
def qmb31_0I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmb31u0i0 e s ν * w ^ (3:ℕ) * β ^ (3:ℕ) * V ^ (3:ℕ)
  + pmb31u0i1 e s ν * w ^ (3:ℕ) * c * β * β₂ * V ^ (3:ℕ)
  + pmb31u0i2 e s ν * w ^ (4:ℕ) * c * α * β ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u0i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * α₂ * V ^ (3:ℕ)
  + pmb31u0i4 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u0i5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * β₂ * V ^ (3:ℕ)
  + pmb31u0i6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * β * γ₂ * V ^ (3:ℕ)
  + pmb31u0i7 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * β * V ^ (3:ℕ)
  + pmb31u0i8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * α₂ * V ^ (3:ℕ)
  + pmb31u0i9 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * β * γ * V ^ (3:ℕ)
  + pmb31u0i10 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * β * γ ^ (2:ℕ) * V ^ (3:ℕ)
  + pmb31u0i11 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * α * γ₂ * V ^ (3:ℕ)
  + pmb31u0i12 e s ν * w ^ (6:ℕ) * c ^ (3:ℕ) * α ^ (3:ℕ) * V ^ (3:ℕ)
  + pmb31u0i13 e s ν * w ^ (6:ℕ) * c ^ (4:ℕ) * α ^ (2:ℕ) * γ * V ^ (3:ℕ)
  + pmb31u0i14 e s ν * w ^ (6:ℕ) * c ^ (5:ℕ) * α * γ ^ (2:ℕ) * V ^ (3:ℕ)
/-- Denominator of `mb31_0`. -/
def qmb31_0D (_w _c _e s ν : ℝ) : ℝ := 207360 * ν ^ (10:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ)
    * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c0 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0i0 e s ν =
      -(pz2r0 e s ν * pxDm30i0 e s ν) - pz2i0 e s ν * pxDm30r0 e s ν) := by
  simp only [fS4, pmb31u0i0, pxDm30i0, pxDm30r0, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c1 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0i1 e s ν =
      -(pz2r0 e s ν * pxDm30i1 e s ν) - pz2i0 e s ν * pxDm30r1 e s ν) := by
  simp only [fS4, pmb31u0i1, pxDm30i1, pxDm30r1, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c2 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0i2 e s ν =
      -(pz2r0 e s ν * pxDm30i2 e s ν) - pu1i0 e s ν * pxDm30i0 e s ν
      - pz2i0 e s ν * pxDm30r2 e s ν - pz0i0 e s ν * pxDm30r0 e s ν) := by
  simp only [fS4, pmb31u0i2, pu1i0, pxDm30i0, pxDm30i2, pxDm30r0, pxDm30r2, pz0i0, pz2i0, pz2r0];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c3 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0i3 e s ν =
      -(pz2r0 e s ν * pxDm30i3 e s ν) - pz2i0 e s ν * pxDm30r3 e s ν) := by
  simp only [fS4, pmb31u0i3, pxDm30i3, pxDm30r3, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c4 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0i4 e s ν =
      -(pz2r0 e s ν * pxDm30i4 e s ν) - pz2i0 e s ν * pxDm30r4 e s ν) := by
  simp only [fS4, pmb31u0i4, pxDm30i4, pxDm30r4, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c5 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0i5 e s ν =
      -(pu1i0 e s ν * pxDm30i1 e s ν) - pz0i0 e s ν * pxDm30r1 e s ν) := by
  simp only [fS4, pmb31u0i5, pu1i0, pxDm30i1, pxDm30r1, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c6 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0i6 e s ν =
      -(pz2r0 e s ν * pxDm30i5 e s ν) - pz2i0 e s ν * pxDm30r5 e s ν) := by
  simp only [fS4, pmb31u0i6, pxDm30i5, pxDm30r5, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c7 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0i7 e s ν =
      -(pz2r0 e s ν * pxDm30i6 e s ν) - pu1i0 e s ν * pxDm30i2 e s ν
      - pz2i0 e s ν * pxDm30r6 e s ν - pz0i0 e s ν * pxDm30r2 e s ν) := by
  simp only [fS4, pmb31u0i7, pu1i0, pxDm30i2, pxDm30i6, pxDm30r2, pxDm30r6, pz0i0, pz2i0, pz2r0];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c8 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0i8 e s ν =
      -(pu1i0 e s ν * pxDm30i3 e s ν) - pz0i0 e s ν * pxDm30r3 e s ν) := by
  simp only [fS4, pmb31u0i8, pu1i0, pxDm30i3, pxDm30r3, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c9 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0i9 e s ν =
      -(pz2r0 e s ν * pxDm30i7 e s ν) - pu1i0 e s ν * pxDm30i4 e s ν
      - pz2i0 e s ν * pxDm30r7 e s ν - pz0i0 e s ν * pxDm30r4 e s ν) := by
  simp only [fS4, pmb31u0i9, pu1i0, pxDm30i4, pxDm30i7, pxDm30r4, pxDm30r7, pz0i0, pz2i0, pz2r0];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c10 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0i10 e s ν =
      -(pz2r0 e s ν * pxDm30i8 e s ν) - pz2i0 e s ν * pxDm30r8 e s ν) := by
  simp only [fS4, pmb31u0i10, pxDm30i8, pxDm30r8, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c11 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0i11 e s ν =
      -(pu1i0 e s ν * pxDm30i5 e s ν) - pz0i0 e s ν * pxDm30r5 e s ν) := by
  simp only [fS4, pmb31u0i11, pu1i0, pxDm30i5, pxDm30r5, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c12 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0i12 e s ν =
      -(pu1i0 e s ν * pxDm30i6 e s ν) - pz0i0 e s ν * pxDm30r6 e s ν) := by
  simp only [fS4, pmb31u0i12, pu1i0, pxDm30i6, pxDm30r6, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c13 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0i13 e s ν =
      -(pu1i0 e s ν * pxDm30i7 e s ν) - pz0i0 e s ν * pxDm30r7 e s ν) := by
  simp only [fS4, pmb31u0i13, pu1i0, pxDm30i7, pxDm30r7, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c14 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0i14 e s ν =
      -(pu1i0 e s ν * pxDm30i8 e s ν) - pz0i0 e s ν * pxDm30r8 e s ν) := by
  simp only [fS4, pmb31u0i14, pu1i0, pxDm30i8, pxDm30r8, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c15 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0r0 e s ν =
      -(pz2r0 e s ν * pxDm30r0 e s ν) + pz2i0 e s ν * pxDm30i0 e s ν) := by
  simp only [fS4, pmb31u0r0, pxDm30i0, pxDm30r0, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c16 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0r1 e s ν =
      -(pz2r0 e s ν * pxDm30r1 e s ν) + pz2i0 e s ν * pxDm30i1 e s ν) := by
  simp only [fS4, pmb31u0r1, pxDm30i1, pxDm30r1, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c17 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0r2 e s ν =
      -(pz2r0 e s ν * pxDm30r2 e s ν) - pu1i0 e s ν * pxDm30r0 e s ν
      + pz2i0 e s ν * pxDm30i2 e s ν + pz0i0 e s ν * pxDm30i0 e s ν) := by
  simp only [fS4, pmb31u0r2, pu1i0, pxDm30i0, pxDm30i2, pxDm30r0, pxDm30r2, pz0i0, pz2i0, pz2r0];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c18 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0r3 e s ν =
      -(pz2r0 e s ν * pxDm30r3 e s ν) + pz2i0 e s ν * pxDm30i3 e s ν) := by
  simp only [fS4, pmb31u0r3, pxDm30i3, pxDm30r3, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c19 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0r4 e s ν =
      -(pz2r0 e s ν * pxDm30r4 e s ν) + pz2i0 e s ν * pxDm30i4 e s ν) := by
  simp only [fS4, pmb31u0r4, pxDm30i4, pxDm30r4, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c20 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0r5 e s ν =
      -(pu1i0 e s ν * pxDm30r1 e s ν) + pz0i0 e s ν * pxDm30i1 e s ν) := by
  simp only [fS4, pmb31u0r5, pu1i0, pxDm30i1, pxDm30r1, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c21 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0r6 e s ν =
      -(pz2r0 e s ν * pxDm30r5 e s ν) + pz2i0 e s ν * pxDm30i5 e s ν) := by
  simp only [fS4, pmb31u0r6, pxDm30i5, pxDm30r5, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c22 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0r7 e s ν =
      -(pz2r0 e s ν * pxDm30r6 e s ν) - pu1i0 e s ν * pxDm30r2 e s ν
      + pz2i0 e s ν * pxDm30i6 e s ν + pz0i0 e s ν * pxDm30i2 e s ν) := by
  simp only [fS4, pmb31u0r7, pu1i0, pxDm30i2, pxDm30i6, pxDm30r2, pxDm30r6, pz0i0, pz2i0, pz2r0];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c23 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0r8 e s ν =
      -(pu1i0 e s ν * pxDm30r3 e s ν) + pz0i0 e s ν * pxDm30i3 e s ν) := by
  simp only [fS4, pmb31u0r8, pu1i0, pxDm30i3, pxDm30r3, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c24 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0r9 e s ν =
      -(pz2r0 e s ν * pxDm30r7 e s ν) - pu1i0 e s ν * pxDm30r4 e s ν
      + pz2i0 e s ν * pxDm30i7 e s ν + pz0i0 e s ν * pxDm30i4 e s ν) := by
  simp only [fS4, pmb31u0r9, pu1i0, pxDm30i4, pxDm30i7, pxDm30r4, pxDm30r7, pz0i0, pz2i0, pz2r0];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c25 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0r10 e s ν =
      -(pz2r0 e s ν * pxDm30r8 e s ν) + pz2i0 e s ν * pxDm30i8 e s ν) := by
  simp only [fS4, pmb31u0r10, pxDm30i8, pxDm30r8, pz2i0, pz2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c26 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0r11 e s ν =
      -(pu1i0 e s ν * pxDm30r5 e s ν) + pz0i0 e s ν * pxDm30i5 e s ν) := by
  simp only [fS4, pmb31u0r11, pu1i0, pxDm30i5, pxDm30r5, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mb31_0`. -/
@[tmio M, powerlib_domain] theorem imb31u0c27 (e s ν : ℝ) :
    ((fS4 s ν) * pmb31u0r12 e s ν =
      -(pu1i0 e s ν * pxDm30r6 e s ν) + pz0i0 e s ν * pxDm30i6 e s ν) := by
  simp only [fS4, pmb31u0r12, pu1i0, pxDm30i6, pxDm30r6, pz0i0]; ring

end powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

end
