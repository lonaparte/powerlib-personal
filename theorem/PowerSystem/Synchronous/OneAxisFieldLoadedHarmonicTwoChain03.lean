import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoChain02
import theorem.Dynamics.PolyIdentityField

/-! # The loaded one-axis machine: the chain of `harmG G 2` (3)

Continuation of `OneAxisFieldLoadedHarmonicTwoChain02` (the closed-form chain of
`harmG_two_loaded`, files `…Chain01` to `…Chain18`, in order): the steps from `xDm12_1` on.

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
* `HarmTwoChain.gxDm32` — the closed forms of these steps of the composition (one theorem `g…` per
  step, 26 steps in this file, from `xDm12_1` to `xDm32`).

Corrections.
None: an extension (closed forms of the steps of `harmG_two_loaded`).

Family and connection conclusions.
None: algebra of the response amplitudes of the machine; no family membership is stated.
-/

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

open Complex

set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm12u1c0 (e s ν : ℝ) :
    ((fES e s) * pxDm12u1i0 e s ν =
      pDm1yi0 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm1yi0, pr2r0, pxDm12u1i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm12u1c1 (e s ν : ℝ) :
    ((fES e s) * pxDm12u1i1 e s ν =
      pDm1yi1 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm1yi1, pr2r0, pxDm12u1i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm12u1c2 (e s ν : ℝ) :
    ((fES e s) * pxDm12u1i2 e s ν =
      pDm1yi2 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm1yi2, pr2r0, pxDm12u1i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm12u1c3 (e s ν : ℝ) :
    ((fES e s) * pxDm12u1r0 e s ν =
      pDm1yr0 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm1yr0, pr2r0, pxDm12u1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm12u1c4 (e s ν : ℝ) :
    ((fES e s) * pxDm12u1r1 e s ν =
      pDm1yr1 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm1yr1, pr2r0, pxDm12u1r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm12u1c5 (e s ν : ℝ) :
    ((fES e s) * pxDm12u1r2 e s ν =
      pDm1yr2 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm1yr2, pr2r0, pxDm12u1r2]; poly_rfl
/-- The real part of the step `xDm12_1`. -/
@[tmio M, powerlib_domain] private theorem axDm12u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm12_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qDm1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qDm1yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm12u1c3_0 := ixDm12u1c3 e s ν
  have hixDm12u1c4_0 := ixDm12u1c4 e s ν
  have hixDm12u1c5_0 := ixDm12u1c5 e s ν
  simp only [qDm1yI, qDm1yR, qp2I, qp2R, qxDm12_1R]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixDm12u1c3_0 + w ^ (2:ℕ) * c * α * k * V * hixDm12u1c4_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm12u1c5_0
/-- The imaginary part of the step `xDm12_1`. -/
@[tmio M, powerlib_domain] private theorem axDm12u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm12_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qDm1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qDm1yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm12u1c0_0 := ixDm12u1c0 e s ν
  have hixDm12u1c1_0 := ixDm12u1c1 e s ν
  have hixDm12u1c2_0 := ixDm12u1c2 e s ν
  simp only [qDm1yI, qDm1yR, qp2I, qp2R, qxDm12_1I]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixDm12u1c0_0 + w ^ (2:ℕ) * c * α * k * V * hixDm12u1c1_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm12u1c2_0
/-- The closed form of the step `xDm12_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm12u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hes : e + s ≠ 0)
    (X x_Dm1y x_p2 : ℂ) (hX : X = (1:ℂ) * x_Dm1y * x_p2) (h_Dm1y : x_Dm1y * ((qDm1yD w c e s ν :
    ℝ) : ℂ) = ((qDm1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm1yI w c e s ν α β γ α₂ β₂
    γ₂ α₃ k V : ℝ) : ℂ) * I) (h_p2 : x_p2 * ((qp2D w c e s ν : ℝ) : ℂ) = ((qp2R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qp2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm12_1D w c e s ν : ℝ) : ℂ) = ((qxDm12_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm12_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fES e s : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fES e s) : ℝ) ≠ 0 := fES_ne hes
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm12u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm12u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm12_1D w c e s ν * ((fES e s)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qDm1yD w c e s ν * qp2D
      w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm1yD, qp2D, qxDm12_1D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_Dm1y * x_p2) * hD0 + ((1:ℂ) * x_p2 * ((qp2D w c e s ν : ℝ) : ℂ)) *
      h_Dm1y + ((1:ℂ) * (((qDm1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm1yI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_p2 - hr - I * hi + ((1:ℂ) * ((qDm1yI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qp2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12i0 (e s ν : ℝ) : ℝ :=
  8 * e ^ (7:ℕ) * s ^ (9:ℕ) + 68 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 480 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 1708 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 560 * e ^ (7:ℕ) * s * ν ^ (8:ℕ) + 16 * e ^ (6:ℕ) * s ^ (10:ℕ)
  + 130 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 930 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 3122 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 874 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 360 * e ^ (6:ℕ) * ν ^ (10:ℕ) + 8 * e ^ (5:ℕ) * s ^ (11:ℕ)
  + 90 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 140 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 1126 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 936 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 832 * e ^ (5:ℕ) * s * ν ^ (10:ℕ) + 62 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 596 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 198 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 3952 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 668 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 432 * e ^ (4:ℕ) * ν ^ (12:ℕ) + 34 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 282 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 430 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 1874 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 1380 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 880 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) + 22 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 280 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 792 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 104 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 1430 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 72 * e ^ (2:ℕ) * ν ^ (14:ℕ) + 26 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 200 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) - 222 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 1228 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) + 608 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 1152 * e * s * ν ^ (14:ℕ) - 24 * s ^ (10:ℕ) * ν ^ (6:ℕ) - 186 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 60 * s ^ (6:ℕ) * ν ^ (10:ℕ) + 726 * s ^ (4:ℕ) * ν ^ (12:ℕ) - 1224 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12i1 (e s ν : ℝ) : ℝ :=
  4 * e ^ (5:ℕ) * s ^ (9:ℕ) + 34 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 240 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 854 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 280 * e ^ (5:ℕ) * s * ν ^ (8:ℕ) + 4 * e ^ (4:ℕ) * s ^ (10:ℕ)
  + 22 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 360 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 962 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 376 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 96 * e ^ (4:ℕ) * ν ^ (10:ℕ) + 6 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 30 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 510 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 1662 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 600 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  + 18 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 138 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 522 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 1866 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 600 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) + 96 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  + 2 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) - 4 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 270 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) - 808 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 320 * e * s * ν ^ (12:ℕ)
  + 14 * s ^ (10:ℕ) * ν ^ (4:ℕ) + 116 * s ^ (8:ℕ) * ν ^ (6:ℕ) - 162 * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 904 * s ^ (4:ℕ) * ν ^ (10:ℕ) + 224 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12i2 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (4:ℕ) * s ^ (9:ℕ)) - 34 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 240 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 854 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 280 * e ^ (4:ℕ) * s * ν ^ (8:ℕ) - 4 * e ^ (3:ℕ) * s ^ (10:ℕ)
  + 6 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 178 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 386 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 66 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 152 * e ^ (3:ℕ) * ν ^ (10:ℕ) + 14 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 58 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 450 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 1922 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 328 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  - 4 * e * s ^ (10:ℕ) * ν ^ (2:ℕ) + 6 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 178 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) + 386 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 66 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 152 * e * ν ^ (12:ℕ) + 18 * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 24 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 210 * s ^ (5:ℕ) * ν ^ (8:ℕ) + 1068 * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 48 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12r0 (e s ν : ℝ) : ℝ :=
  -(36 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν) - 504 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 804 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 1200 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 192 * e ^ (7:ℕ) * ν ^ (9:ℕ) - 85 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν
  - 1099 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 1851 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 1847 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 92 * e ^ (6:ℕ) * s * ν ^ (9:ℕ)
  - 62 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν - 740 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 1902 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 632 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 1648 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 192 * e ^ (5:ℕ) * ν ^ (11:ℕ)
  - 13 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν - 207 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 1685 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 2185 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 4098 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 1336 * e ^ (4:ℕ) * s * ν ^ (11:ℕ)
  - 70 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) - 850 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 690 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 2714 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 160 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 672 * e ^ (3:ℕ) * ν ^ (13:ℕ)
  - 8 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 33 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 19 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 121 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 783 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 1532 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  - 8 * e * s ^ (10:ℕ) * ν ^ (5:ℕ) - 146 * e * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 708 * e * s ^ (6:ℕ) * ν ^ (9:ℕ) + 2542 * e * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 608 * e * s ^ (2:ℕ) * ν ^ (13:ℕ) + 288 * e * ν ^ (15:ℕ) + 5 * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 89 * s ^ (9:ℕ) * ν ^ (7:ℕ) + 567 * s ^ (7:ℕ) * ν ^ (9:ℕ) + 455 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 1468 * s ^ (3:ℕ) * ν ^ (13:ℕ) + 288 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12r1 (e s ν : ℝ) : ℝ :=
  -(18 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν) - 252 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 402 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 600 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 96 * e ^ (5:ℕ) * ν ^ (9:ℕ) - 28 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  - 334 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 480 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 650 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 40 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  - 10 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν - 130 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 702 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 862 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 1352 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 96 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  - 58 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 706 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 990 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 1346 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 40 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) - 10 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 112 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) - 450 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 460 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) + 752 * e * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 30 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 372 * s ^ (7:ℕ) * ν ^ (7:ℕ) - 510 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 696 * s ^ (3:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12r2 (e s ν : ℝ) : ℝ :=
  18 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν + 252 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 402 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 600 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 96 * e ^ (4:ℕ) * ν ^ (9:ℕ) + 29 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  + 203 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 363 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 17 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 172 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  + 11 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν + 69 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 649 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 1079 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 1224 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 16 * e ^ (2:ℕ) * ν ^ (11:ℕ)
  + 29 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) + 203 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 363 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) + 17 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) - 172 * e * s * ν ^ (11:ℕ)
  + 11 * s ^ (10:ℕ) * ν ^ (3:ℕ) + 51 * s ^ (8:ℕ) * ν ^ (5:ℕ) + 397 * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 677 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 624 * s ^ (2:ℕ) * ν ^ (11:ℕ) - 80 * ν ^ (13:ℕ)
/-- Real part of the numerator of `xDm12`. -/
def qxDm12R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxDm12r0 e s ν * w * β * k * V + pxDm12r1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxDm12r2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xDm12`. -/
def qxDm12I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxDm12i0 e s ν * w * β * k * V + pxDm12i1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxDm12i2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xDm12`. -/
def qxDm12D (_w c _e s ν : ℝ) : ℝ := 144 * c * ν ^ (5:ℕ) * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12`. -/
@[tmio M, powerlib_domain] private theorem ixDm12c0 (e s ν : ℝ) :
    (pxDm12i0 e s ν =
      (fS1 s ν) * pxDm12u0i0 e s ν + 2 * ν ^ (2:ℕ) * pxDm12u1i0 e s ν) := by
  simp only [fS1, pxDm12i0, pxDm12u0i0, pxDm12u1i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12`. -/
@[tmio M, powerlib_domain] private theorem ixDm12c1 (e s ν : ℝ) :
    (pxDm12i1 e s ν =
      (fS1 s ν) * pxDm12u0i1 e s ν + 2 * ν ^ (2:ℕ) * pxDm12u1i1 e s ν) := by
  simp only [fS1, pxDm12i1, pxDm12u0i1, pxDm12u1i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12`. -/
@[tmio M, powerlib_domain] private theorem ixDm12c2 (e s ν : ℝ) :
    (pxDm12i2 e s ν =
      (fS1 s ν) * pxDm12u0i2 e s ν + 2 * ν ^ (2:ℕ) * pxDm12u1i2 e s ν) := by
  simp only [fS1, pxDm12i2, pxDm12u0i2, pxDm12u1i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12`. -/
@[tmio M, powerlib_domain] private theorem ixDm12c3 (e s ν : ℝ) :
    (pxDm12r0 e s ν =
      (fS1 s ν) * pxDm12u0r0 e s ν + 2 * ν ^ (2:ℕ) * pxDm12u1r0 e s ν) := by
  simp only [fS1, pxDm12r0, pxDm12u0r0, pxDm12u1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12`. -/
@[tmio M, powerlib_domain] private theorem ixDm12c4 (e s ν : ℝ) :
    (pxDm12r1 e s ν =
      (fS1 s ν) * pxDm12u0r1 e s ν + 2 * ν ^ (2:ℕ) * pxDm12u1r1 e s ν) := by
  simp only [fS1, pxDm12r1, pxDm12u0r1, pxDm12u1r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12`. -/
@[tmio M, powerlib_domain] private theorem ixDm12c5 (e s ν : ℝ) :
    (pxDm12r2 e s ν =
      (fS1 s ν) * pxDm12u0r2 e s ν + 2 * ν ^ (2:ℕ) * pxDm12u1r2 e s ν) := by
  simp only [fS1, pxDm12r2, pxDm12u0r2, pxDm12u1r2]; poly_rfl
/-- The real part of the step `xDm12`. -/
@[tmio M, powerlib_domain] private theorem axDm12r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      (fS1 s ν) * qxDm12_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2 * ν ^ (2:ℕ) * qxDm12_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm12c3_0 := ixDm12c3 e s ν
  have hixDm12c4_0 := ixDm12c4 e s ν
  have hixDm12c5_0 := ixDm12c5 e s ν
  simp only [qxDm12R, qxDm12_0R, qxDm12_1R]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixDm12c3_0 + w ^ (2:ℕ) * c * α * k * V * hixDm12c4_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm12c5_0
/-- The imaginary part of the step `xDm12`. -/
@[tmio M, powerlib_domain] private theorem axDm12i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      (fS1 s ν) * qxDm12_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2 * ν ^ (2:ℕ) * qxDm12_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm12c0_0 := ixDm12c0 e s ν
  have hixDm12c1_0 := ixDm12c1 e s ν
  have hixDm12c2_0 := ixDm12c2 e s ν
  simp only [qxDm12I, qxDm12_0I, qxDm12_1I]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixDm12c0_0 + w ^ (2:ℕ) * c * α * k * V * hixDm12c1_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm12c2_0
/-- The closed form of the step `xDm12` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm12 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_xDm12_0
    x_xDm12_1 : ℂ) (hX : X = (1:ℂ) * x_xDm12_0 + (1:ℂ) * x_xDm12_1) (h_xDm12_0 : x_xDm12_0 *
    ((qxDm12_0D w c e s ν : ℝ) : ℂ) = ((qxDm12_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qxDm12_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xDm12_1 : x_xDm12_1 * ((qxDm12_1D
    w c e s ν : ℝ) : ℂ) = ((qxDm12_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxDm12_1I w c e
    s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm12D w c e s ν : ℝ) : ℂ) = ((qxDm12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm12r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm12i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm12D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * (fS1 s ν) * qxDm12_0D w c e s ν :
      ℝ) : ℂ) :=
    congrArg _ (by simp only [qxDm12D, qxDm12_0D]; poly_rfl)
  push_cast at hD0
  have hD1 : ((qxDm12D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((2:ℝ) * ν ^ (2:ℕ) * qxDm12_1D w c e s ν :
      ℝ) : ℂ) :=
    congrArg _ (by simp only [qxDm12D, qxDm12_1D]; poly_rfl)
  push_cast at hD1
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_xDm12_0) * hD0 + ((1:ℂ) * ((fS1 s ν : ℝ) : ℂ)) * h_xDm12_0 + ((1:ℂ)
      * x_xDm12_1) * hD1 + ((2:ℂ) * ((ν : ℝ) : ℂ) ^ (2:ℕ)) * h_xDm12_1 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30u0i0 (e s ν : ℝ) : ℝ :=
  26 * e ^ (5:ℕ) * s ^ (9:ℕ) - 330 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 4122 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 3406 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 7272 * e ^ (5:ℕ) * s * ν ^ (8:ℕ) + 26 * e ^ (4:ℕ) * s ^ (10:ℕ)
  - 1048 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 8940 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 1744 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 23474 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 72 * e ^ (4:ℕ) * ν ^ (10:ℕ) - 752 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 4776 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 3792 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 20200 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 2016 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  - 43 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) - 1069 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 6021 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 4255 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 10532 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) + 6336 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  - 1066 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) - 7134 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 1674 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) + 28982 * e * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 17784 * e * s * ν ^ (12:ℕ) - 117 * s ^ (10:ℕ) * ν ^ (4:ℕ) + 27 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 7191 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 16641 * s ^ (4:ℕ) * ν ^ (10:ℕ) + 8946 * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 648 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30u0i1 (e s ν : ℝ) : ℝ :=
  13 * e ^ (3:ℕ) * s ^ (9:ℕ) - 165 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 2061 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 1703 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 3636 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) - 530 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 3462 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 2802 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 15166 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 936 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  - 131 * e * s ^ (9:ℕ) * ν ^ (2:ℕ) + 363 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 10947 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) + 18121 * e * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 2700 * e * s * ν ^ (10:ℕ) + 334 * s ^ (8:ℕ) * ν ^ (4:ℕ) + 2490 * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 1170 * s ^ (4:ℕ) * ν ^ (8:ℕ) - 5378 * s ^ (2:ℕ) * ν ^ (10:ℕ) - 936 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30u0i2 (e s ν : ℝ) : ℝ :=
  -(13 * e ^ (2:ℕ) * s ^ (9:ℕ)) + 165 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 2061 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 1703 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 3636 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) + 324 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 2436 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) - 1140 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 9732 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) + 432 * e * ν ^ (10:ℕ) + 41 * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 9 * s ^ (7:ℕ) * ν ^ (4:ℕ) - 3417 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 6499 * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 324 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30u0r0 (e s ν : ℝ) : ℝ :=
  196 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν + 972 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 3972 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 9788 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 1872 * e ^ (5:ℕ) * ν ^ (9:ℕ) + 315 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  + 501 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 14667 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 25401 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 6732 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  + 119 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν - 659 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 12051 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 16753 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 5896 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 1008 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  - 30 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 1770 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 14178 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 26478 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 10584 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 167 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 903 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) - 17295 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 31933 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) - 6204 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 6048 * e * ν ^ (13:ℕ)
  - 633 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 4959 * s ^ (7:ℕ) * ν ^ (7:ℕ) - 5751 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 4299 * s ^ (3:ℕ) * ν ^ (11:ℕ) + 5724 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30u0r1 (e s ν : ℝ) : ℝ :=
  98 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν + 486 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 1986 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 4894 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 936 * e ^ (3:ℕ) * ν ^ (9:ℕ) + 85 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  - 429 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 8565 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 11615 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 6804 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  - 766 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) - 5466 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 354 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) + 15650 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 936 * e * ν ^ (11:ℕ)
  - 59 * s ^ (9:ℕ) * ν ^ (3:ℕ) + 99 * s ^ (7:ℕ) * ν ^ (5:ℕ) + 4443 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 8209 * s ^ (3:ℕ) * ν ^ (9:ℕ) + 468 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30u0r2 (e s ν : ℝ) : ℝ :=
  -(98 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν) - 486 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 1986 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 4894 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 936 * e ^ (2:ℕ) * ν ^ (9:ℕ) - 54 * e * s ^ (9:ℕ) * ν + 174 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 5478 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) + 8202 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 3960 * e * s * ν ^ (9:ℕ)
  + 226 * s ^ (8:ℕ) * ν ^ (3:ℕ) + 1950 * s ^ (6:ℕ) * ν ^ (5:ℕ) + 846 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 4838 * s ^ (2:ℕ) * ν ^ (9:ℕ) - 504 * ν ^ (11:ℕ)
/-- Real part of the numerator of `xD30_0`. -/
def qxD30_0R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD30u0r0 e s ν * w ^ (2:ℕ) * β * k * V + pxD30u0r1 e s ν * w ^ (3:ℕ) * c * α * k * V
  + pxD30u0r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xD30_0`. -/
def qxD30_0I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD30u0i0 e s ν * w ^ (2:ℕ) * β * k * V + pxD30u0i1 e s ν * w ^ (3:ℕ) * c * α * k * V
  + pxD30u0i2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xD30_0`. -/
def qxD30_0D (_w _c _e s ν : ℝ) : ℝ := 576 * ν ^ (5:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_0`. -/
@[tmio M, powerlib_domain] private theorem ixD30u0c0 (e s ν : ℝ) :
    (pxD30u0i0 e s ν =
      -(pD3pnr0 e s ν * pr0r0 e s ν) - pD3pni0 e s ν * pu1r0 e s ν) := by
  simp only [pD3pni0, pD3pnr0, pr0r0, pu1r0, pxD30u0i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_0`. -/
@[tmio M, powerlib_domain] private theorem ixD30u0c1 (e s ν : ℝ) :
    (pxD30u0i1 e s ν =
      -(pD3pnr1 e s ν * pr0r0 e s ν) - pD3pni1 e s ν * pu1r0 e s ν) := by
  simp only [pD3pni1, pD3pnr1, pr0r0, pu1r0, pxD30u0i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_0`. -/
@[tmio M, powerlib_domain] private theorem ixD30u0c2 (e s ν : ℝ) :
    (pxD30u0i2 e s ν =
      -(pD3pnr2 e s ν * pr0r0 e s ν) - pD3pni2 e s ν * pu1r0 e s ν) := by
  simp only [pD3pni2, pD3pnr2, pr0r0, pu1r0, pxD30u0i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_0`. -/
@[tmio M, powerlib_domain] private theorem ixD30u0c3 (e s ν : ℝ) :
    (pxD30u0r0 e s ν =
      -(pD3pnr0 e s ν * pu1r0 e s ν) + pD3pni0 e s ν * pr0r0 e s ν) := by
  simp only [pD3pni0, pD3pnr0, pr0r0, pu1r0, pxD30u0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_0`. -/
@[tmio M, powerlib_domain] private theorem ixD30u0c4 (e s ν : ℝ) :
    (pxD30u0r1 e s ν =
      -(pD3pnr1 e s ν * pu1r0 e s ν) + pD3pni1 e s ν * pr0r0 e s ν) := by
  simp only [pD3pni1, pD3pnr1, pr0r0, pu1r0, pxD30u0r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_0`. -/
@[tmio M, powerlib_domain] private theorem ixD30u0c5 (e s ν : ℝ) :
    (pxD30u0r2 e s ν =
      -(pD3pnr2 e s ν * pu1r0 e s ν) + pD3pni2 e s ν * pr0r0 e s ν) := by
  simp only [pD3pni2, pD3pnr2, pr0r0, pu1r0, pxD30u0r2]; poly_rfl
/-- The real part of the step `xD30_0`. -/
@[tmio M, powerlib_domain] private theorem axD30u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD30_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qD3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qD3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD30u0c3_0 := ixD30u0c3 e s ν
  have hixD30u0c4_0 := ixD30u0c4 e s ν
  have hixD30u0c5_0 := ixD30u0c5 e s ν
  simp only [qD3pI, qD3pR, qr0I, qr0R, qxD30_0R]
  linear_combination (norm := poly_rfl)
      w ^ (2:ℕ) * β * k * V * hixD30u0c3_0 + w ^ (3:ℕ) * c * α * k * V * hixD30u0c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD30u0c5_0
/-- The imaginary part of the step `xD30_0`. -/
@[tmio M, powerlib_domain] private theorem axD30u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD30_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qD3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qD3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD30u0c0_0 := ixD30u0c0 e s ν
  have hixD30u0c1_0 := ixD30u0c1 e s ν
  have hixD30u0c2_0 := ixD30u0c2 e s ν
  simp only [qD3pI, qD3pR, qr0I, qr0R, qxD30_0I]
  linear_combination (norm := poly_rfl)
      w ^ (2:ℕ) * β * k * V * hixD30u0c0_0 + w ^ (3:ℕ) * c * α * k * V * hixD30u0c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD30u0c2_0
/-- The closed form of the step `xD30_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD30u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_D3p x_r0 :
    ℂ) (hX : X = (1:ℂ) * x_D3p * x_r0) (h_D3p : x_D3p * ((qD3pD w c e s ν : ℝ) : ℂ) = ((qD3pR w c e
    s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_r0 : x_r0 * ((qr0D w c e s ν : ℝ) : ℂ) = ((qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD30_0D w c e s ν : ℝ) : ℂ) = ((qxD30_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD30_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD30u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD30u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD30_0D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qD3pD w c e s ν * qr0D w c e
      s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qD3pD, qr0D, qxD30_0D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_D3p * x_r0) * hD0 + ((1:ℂ) * x_r0 * ((qr0D w c e s ν : ℝ) : ℂ)) *
      h_D3p + ((1:ℂ) * (((qD3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3pI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_r0 - hr - I * hi + ((1:ℂ) * ((qD3pI w c e s ν α β γ α₂ β₂
      γ₂ α₃ k V : ℝ) : ℂ) * ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) * Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30u1i0 (e s ν : ℝ) : ℝ :=
  -(16 * e ^ (5:ℕ) * s ^ (7:ℕ)) - 34 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 774 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 1656 * e ^ (5:ℕ) * s * ν ^ (6:ℕ)
  - 16 * e ^ (4:ℕ) * s ^ (8:ℕ) + 59 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 1625 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 3782 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 1800 * e ^ (4:ℕ) * ν ^ (8:ℕ) + 14 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 301 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 2123 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 3132 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) - 79 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 457 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 848 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 3458 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 1800 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  + 30 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) + 335 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 1349 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 1476 * e * s * ν ^ (10:ℕ) - 63 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 516 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 777 * s ^ (4:ℕ) * ν ^ (8:ℕ) - 324 * s ^ (2:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30u1i1 (e s ν : ℝ) : ℝ :=
  -(8 * e ^ (3:ℕ) * s ^ (7:ℕ)) - 17 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 387 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 828 * e ^ (3:ℕ) * s * ν ^ (6:ℕ)
  + 111 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ) + 1003 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 1900 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) + 576 * e ^ (2:ℕ) * ν ^ (8:ℕ)
  - 8 * e * s ^ (7:ℕ) * ν ^ (2:ℕ) - 17 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 387 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) + 828 * e * s * ν ^ (8:ℕ) + 111 * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 1003 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 1900 * s ^ (2:ℕ) * ν ^ (8:ℕ) + 576 * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30u1i2 (e s ν : ℝ) : ℝ :=
  8 * e ^ (2:ℕ) * s ^ (7:ℕ) + 17 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 387 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 828 * e ^ (2:ℕ) * s * ν ^ (6:ℕ)
  - 78 * e * s ^ (6:ℕ) * ν ^ (2:ℕ) - 864 * e * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 1434 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) + 216 * e * ν ^ (8:ℕ) - 13 * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 145 * s ^ (5:ℕ) * ν ^ (4:ℕ) + 12 * s ^ (3:ℕ) * ν ^ (6:ℕ) + 576 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30u1r0 (e s ν : ℝ) : ℝ :=
  -(78 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν) - 658 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 724 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 720 * e ^ (5:ℕ) * ν ^ (7:ℕ)
  - 110 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν - 957 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 1531 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 252 * e ^ (4:ℕ) * s * ν ^ (7:ℕ)
  - 32 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν - 581 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 3319 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 5722 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 1656 * e ^ (3:ℕ) * ν ^ (9:ℕ) - 314 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 2811 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 5557 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 2628 * e ^ (2:ℕ) * s * ν ^ (9:ℕ) - 32 * e * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 503 * e * s ^ (6:ℕ) * ν ^ (5:ℕ) - 2661 * e * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 4998 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) - 2376 * e * ν ^ (11:ℕ) - 204 * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 1854 * s ^ (5:ℕ) * ν ^ (7:ℕ) - 4026 * s ^ (3:ℕ) * ν ^ (9:ℕ) - 2376 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30u1r1 (e s ν : ℝ) : ℝ :=
  -(39 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν) - 329 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 362 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 360 * e ^ (3:ℕ) * ν ^ (7:ℕ)
  - 31 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν - 217 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 30 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 648 * e ^ (2:ℕ) * s * ν ^ (7:ℕ)
  - 39 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) - 329 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 362 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) + 360 * e * ν ^ (9:ℕ) - 31 * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 217 * s ^ (5:ℕ) * ν ^ (5:ℕ) + 30 * s ^ (3:ℕ) * ν ^ (7:ℕ) + 648 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30u1r2 (e s ν : ℝ) : ℝ :=
  39 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν + 329 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 362 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 360 * e ^ (2:ℕ) * ν ^ (7:ℕ) + 21 * e * s ^ (7:ℕ) * ν
  + 162 * e * s ^ (5:ℕ) * ν ^ (3:ℕ) - 399 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) - 1404 * e * s * ν ^ (7:ℕ)
  - 39 * s ^ (6:ℕ) * ν ^ (3:ℕ) - 535 * s ^ (4:ℕ) * ν ^ (5:ℕ) - 1072 * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 144 * ν ^ (9:ℕ)
/-- Real part of the numerator of `xD30_1`. -/
def qxD30_1R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD30u1r0 e s ν * w ^ (2:ℕ) * β * k * V + pxD30u1r1 e s ν * w ^ (3:ℕ) * c * α * k * V
  + pxD30u1r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xD30_1`. -/
def qxD30_1I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD30u1i0 e s ν * w ^ (2:ℕ) * β * k * V + pxD30u1i1 e s ν * w ^ (3:ℕ) * c * α * k * V
  + pxD30u1i2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xD30_1`. -/
def qxD30_1D (_w _c _e s ν : ℝ) : ℝ := 576 * ν ^ (5:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_1`. -/
@[tmio M, powerlib_domain] private theorem ixD30u1c0 (e s ν : ℝ) :
    ((fEN e ν) * pxD30u1i0 e s ν =
      -(pD3qnr0 e s ν * pr0r0 e s ν) + pD3qni0 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pD3qni0, pD3qnr0, pr0r0, pu1r0, pxD30u1i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_1`. -/
@[tmio M, powerlib_domain] private theorem ixD30u1c1 (e s ν : ℝ) :
    ((fEN e ν) * pxD30u1i1 e s ν =
      -(pD3qnr1 e s ν * pr0r0 e s ν) + pD3qni1 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pD3qni1, pD3qnr1, pr0r0, pu1r0, pxD30u1i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_1`. -/
@[tmio M, powerlib_domain] private theorem ixD30u1c2 (e s ν : ℝ) :
    ((fEN e ν) * pxD30u1i2 e s ν =
      -(pD3qnr2 e s ν * pr0r0 e s ν) + pD3qni2 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pD3qni2, pD3qnr2, pr0r0, pu1r0, pxD30u1i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_1`. -/
@[tmio M, powerlib_domain] private theorem ixD30u1c3 (e s ν : ℝ) :
    ((fEN e ν) * pxD30u1r0 e s ν =
      pD3qnr0 e s ν * pu1r0 e s ν + pD3qni0 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pD3qni0, pD3qnr0, pr0r0, pu1r0, pxD30u1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_1`. -/
@[tmio M, powerlib_domain] private theorem ixD30u1c4 (e s ν : ℝ) :
    ((fEN e ν) * pxD30u1r1 e s ν =
      pD3qnr1 e s ν * pu1r0 e s ν + pD3qni1 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pD3qni1, pD3qnr1, pr0r0, pu1r0, pxD30u1r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_1`. -/
@[tmio M, powerlib_domain] private theorem ixD30u1c5 (e s ν : ℝ) :
    ((fEN e ν) * pxD30u1r2 e s ν =
      pD3qnr2 e s ν * pu1r0 e s ν + pD3qni2 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pD3qni2, pD3qnr2, pr0r0, pu1r0, pxD30u1r2]; poly_rfl
/-- The real part of the step `xD30_1`. -/
@[tmio M, powerlib_domain] private theorem axD30u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD30_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fEN e ν)) =
      qD3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qD3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD30u1c3_0 := ixD30u1c3 e s ν
  have hixD30u1c4_0 := ixD30u1c4 e s ν
  have hixD30u1c5_0 := ixD30u1c5 e s ν
  simp only [qD3qI, qD3qR, qr0I, qr0R, qxD30_1R]
  linear_combination (norm := poly_rfl)
      w ^ (2:ℕ) * β * k * V * hixD30u1c3_0 + w ^ (3:ℕ) * c * α * k * V * hixD30u1c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD30u1c5_0
/-- The imaginary part of the step `xD30_1`. -/
@[tmio M, powerlib_domain] private theorem axD30u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD30_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fEN e ν)) =
      -(qD3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
      + qD3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD30u1c0_0 := ixD30u1c0 e s ν
  have hixD30u1c1_0 := ixD30u1c1 e s ν
  have hixD30u1c2_0 := ixD30u1c2 e s ν
  simp only [qD3qI, qD3qR, qr0I, qr0R, qxD30_1I]
  linear_combination (norm := poly_rfl)
      w ^ (2:ℕ) * β * k * V * hixD30u1c0_0 + w ^ (3:ℕ) * c * α * k * V * hixD30u1c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD30u1c2_0
/-- The closed form of the step `xD30_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD30u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_D3q x_r0 : ℂ) (hX : X = (1:ℂ) * x_D3q * star x_r0) (h_D3q : x_D3q * ((qD3qD w c e s ν : ℝ) :
    ℂ) = ((qD3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) (h_r0 : x_r0 * ((qr0D w c e s ν : ℝ) : ℂ) = ((qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD30_1D w c e s ν : ℝ) : ℂ) = ((qxD30_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD30_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fEN e ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fEN e ν) : ℝ) ≠ 0 := fEN_ne e hν
    exact_mod_cast h
  have hs_r0 := rep_star h_r0
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD30u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD30u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD30_1D w c e s ν * ((fEN e ν)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qD3qD w c e s ν * qr0D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qD3qD, qr0D, qxD30_1D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_D3q * star x_r0) * hD0 + ((1:ℂ) * star x_r0 * ((qr0D w c e s ν :
      ℝ) : ℂ)) * h_D3q + ((1:ℂ) * (((qD3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3qI w c
      e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * hs_r0 - hr - I * hi + ((-1:ℂ) * ((qD3qI w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- Real part of the numerator of `xD30_2`. -/
def qxD30_2R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  -(pD3yr0 e s ν * w ^ (2:ℕ) * β * k * V) - pD3yr1 e s ν * w ^ (3:ℕ) * c * α * k * V
  - pD3yr2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xD30_2`. -/
def qxD30_2I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  -(pD3yi0 e s ν * w ^ (2:ℕ) * β * k * V) - pD3yi1 e s ν * w ^ (3:ℕ) * c * α * k * V
  - pD3yi2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xD30_2`. -/
def qxD30_2D (_w _c _e s ν : ℝ) : ℝ := 144 * ν ^ (3:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_2`. -/
@[tmio M, powerlib_domain] private theorem ixD30u2c0 (e s ν : ℝ) :
    (-((fES e s) * pD3yi0 e s ν) =
      pD3yi0 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD3yi0, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_2`. -/
@[tmio M, powerlib_domain] private theorem ixD30u2c1 (e s ν : ℝ) :
    (-((fES e s) * pD3yi1 e s ν) =
      pD3yi1 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD3yi1, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_2`. -/
@[tmio M, powerlib_domain] private theorem ixD30u2c2 (e s ν : ℝ) :
    (-((fES e s) * pD3yi2 e s ν) =
      pD3yi2 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD3yi2, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_2`. -/
@[tmio M, powerlib_domain] private theorem ixD30u2c3 (e s ν : ℝ) :
    (-((fES e s) * pD3yr0 e s ν) =
      pD3yr0 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD3yr0, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_2`. -/
@[tmio M, powerlib_domain] private theorem ixD30u2c4 (e s ν : ℝ) :
    (-((fES e s) * pD3yr1 e s ν) =
      pD3yr1 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD3yr1, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30_2`. -/
@[tmio M, powerlib_domain] private theorem ixD30u2c5 (e s ν : ℝ) :
    (-((fES e s) * pD3yr2 e s ν) =
      pD3yr2 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD3yr2, pp0r0]; poly_rfl
/-- The real part of the step `xD30_2`. -/
@[tmio M, powerlib_domain] private theorem axD30u2r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD30_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qD3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qD3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD30u2c3_0 := ixD30u2c3 e s ν
  have hixD30u2c4_0 := ixD30u2c4 e s ν
  have hixD30u2c5_0 := ixD30u2c5 e s ν
  simp only [qD3yI, qD3yR, qp0I, qp0R, qxD30_2R]
  linear_combination (norm := poly_rfl)
      w ^ (2:ℕ) * β * k * V * hixD30u2c3_0 + w ^ (3:ℕ) * c * α * k * V * hixD30u2c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD30u2c5_0
/-- The imaginary part of the step `xD30_2`. -/
@[tmio M, powerlib_domain] private theorem axD30u2i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD30_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qD3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qD3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD30u2c0_0 := ixD30u2c0 e s ν
  have hixD30u2c1_0 := ixD30u2c1 e s ν
  have hixD30u2c2_0 := ixD30u2c2 e s ν
  simp only [qD3yI, qD3yR, qp0I, qp0R, qxD30_2I]
  linear_combination (norm := poly_rfl)
      w ^ (2:ℕ) * β * k * V * hixD30u2c0_0 + w ^ (3:ℕ) * c * α * k * V * hixD30u2c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD30u2c2_0
/-- The closed form of the step `xD30_2` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD30u2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hes : e + s ≠ 0)
    (X x_D3y x_p0 : ℂ) (hX : X = (1:ℂ) * x_D3y * x_p0) (h_D3y : x_D3y * ((qD3yD w c e s ν : ℝ) : ℂ)
    = ((qD3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_p0 : x_p0 * ((qp0D w c e s ν : ℝ) : ℂ) = ((qp0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) + ((qp0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD30_2D w c e s ν : ℝ) : ℂ) = ((qxD30_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD30_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fES e s : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fES e s) : ℝ) ≠ 0 := fES_ne hes
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD30u2r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD30u2i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD30_2D w c e s ν * ((fES e s)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qD3yD w c e s ν * qp0D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qD3yD, qp0D, qxD30_2D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_D3y * x_p0) * hD0 + ((1:ℂ) * x_p0 * ((qp0D w c e s ν : ℝ) : ℂ)) *
      h_D3y + ((1:ℂ) * (((qD3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3yI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_p0 - hr - I * hi + ((1:ℂ) * ((qD3yI w c e s ν α β γ α₂ β₂
      γ₂ α₃ k V : ℝ) : ℂ) * ((qp0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) * Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30i0 (e s ν : ℝ) : ℝ :=
  10 * e ^ (5:ℕ) * s ^ (9:ℕ) - 452 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 2950 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 2696 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 12096 * e ^ (5:ℕ) * s * ν ^ (8:ℕ) + 10 * e ^ (4:ℕ) * s ^ (10:ℕ)
  - 1229 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 5248 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 24335 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 51240 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 8208 * e ^ (4:ℕ) * ν ^ (10:ℕ) - 890 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 1025 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 38024 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 65627 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 3636 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  - 122 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) - 113 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 8834 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) + 34727 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 42966 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) + 13608 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  - 1332 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) - 3357 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 43614 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) + 107091 * e * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 51084 * e * s * ν ^ (12:ℕ) - 180 * s ^ (10:ℕ) * ν ^ (4:ℕ) + 1980 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 25938 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 49752 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 20142 * s ^ (2:ℕ) * ν ^ (12:ℕ) - 5832 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30i1 (e s ν : ℝ) : ℝ :=
  5 * e ^ (3:ℕ) * s ^ (9:ℕ) - 226 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 1475 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 1348 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 6048 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) - 495 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 1236 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 15501 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 26826 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 6696 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  - 139 * e * s ^ (9:ℕ) * ν ^ (2:ℕ) + 2174 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 23341 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) + 24772 * e * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 20448 * e * s * ν ^ (10:ℕ) + 705 * s ^ (8:ℕ) * ν ^ (4:ℕ) + 3948 * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 6531 * s ^ (4:ℕ) * ν ^ (8:ℕ) - 23382 * s ^ (2:ℕ) * ν ^ (10:ℕ) - 3240 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30i2 (e s ν : ℝ) : ℝ :=
  -(5 * e ^ (2:ℕ) * s ^ (9:ℕ)) + 226 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 1475 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 1348 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 6048 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) + 282 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 1062 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) - 6138 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 12318 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) + 1512 * e * ν ^ (10:ℕ) + 28 * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 383 * s ^ (7:ℕ) * ν ^ (4:ℕ) - 4414 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 5695 * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 1764 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30r0 (e s ν : ℝ) : ℝ :=
  118 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν - 196 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 7082 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 9360 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 4320 * e ^ (5:ℕ) * ν ^ (9:ℕ) + 205 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  - 2074 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 23915 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 17028 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 35712 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  + 87 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν - 2744 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 21991 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 2786 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 54606 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 7128 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  - 740 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 7723 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 22118 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 22155 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 3564 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 135 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 3726 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) - 33651 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 35064 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) + 35550 * e * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 30456 * e * ν ^ (13:ℕ) - 1377 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 8433 * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 4437 * s ^ (5:ℕ) * ν ^ (9:ℕ) + 39033 * s ^ (3:ℕ) * ν ^ (11:ℕ) + 27540 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30r1 (e s ν : ℝ) : ℝ :=
  59 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν - 98 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 3541 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 4680 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 2160 * e ^ (3:ℕ) * ν ^ (9:ℕ) + 54 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  - 1269 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 10944 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 3321 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 23580 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  - 1141 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) - 5282 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 18491 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) + 45528 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) - 1296 * e * ν ^ (11:ℕ)
  - 90 * s ^ (9:ℕ) * ν ^ (3:ℕ) + 1131 * s ^ (7:ℕ) * ν ^ (5:ℕ) + 13872 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 20103 * s ^ (3:ℕ) * ν ^ (9:ℕ) - 2916 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD30r2 (e s ν : ℝ) : ℝ :=
  -(59 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν) + 98 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 3541 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 4680 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 2160 * e ^ (2:ℕ) * ν ^ (9:ℕ) - 33 * e * s ^ (9:ℕ) * ν + 609 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 5889 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) + 4347 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 7812 * e * s * ν ^ (9:ℕ)
  + 223 * s ^ (8:ℕ) * ν ^ (3:ℕ) + 1160 * s ^ (6:ℕ) * ν ^ (5:ℕ) - 2597 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 7638 * s ^ (2:ℕ) * ν ^ (9:ℕ) - 648 * ν ^ (11:ℕ)
/-- Real part of the numerator of `xD30`. -/
def qxD30R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD30r0 e s ν * w ^ (2:ℕ) * β * k * V + pxD30r1 e s ν * w ^ (3:ℕ) * c * α * k * V
  + pxD30r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xD30`. -/
def qxD30I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD30i0 e s ν * w ^ (2:ℕ) * β * k * V + pxD30i1 e s ν * w ^ (3:ℕ) * c * α * k * V
  + pxD30i2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xD30`. -/
def qxD30D (_w _c _e s ν : ℝ) : ℝ := 576 * ν ^ (5:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) * (fS9
    s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30`. -/
@[tmio M, powerlib_domain] private theorem ixD30c0 (e s ν : ℝ) :
    ((fS1 s ν) * pxD30i0 e s ν =
      (fS9 s ν) * pxD30u0i0 e s ν + (fS1 s ν) * (fS9 s ν) * pxD30u1i0 e s ν
      - 4 * ν ^ (2:ℕ) * pD3yi0 e s ν) := by
  simp only [fS1, fS9, pD3yi0, pxD30i0, pxD30u0i0, pxD30u1i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30`. -/
@[tmio M, powerlib_domain] private theorem ixD30c1 (e s ν : ℝ) :
    ((fS1 s ν) * pxD30i1 e s ν =
      (fS9 s ν) * pxD30u0i1 e s ν + (fS1 s ν) * (fS9 s ν) * pxD30u1i1 e s ν
      - 4 * ν ^ (2:ℕ) * pD3yi1 e s ν) := by
  simp only [fS1, fS9, pD3yi1, pxD30i1, pxD30u0i1, pxD30u1i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30`. -/
@[tmio M, powerlib_domain] private theorem ixD30c2 (e s ν : ℝ) :
    ((fS1 s ν) * pxD30i2 e s ν =
      (fS9 s ν) * pxD30u0i2 e s ν + (fS1 s ν) * (fS9 s ν) * pxD30u1i2 e s ν
      - 4 * ν ^ (2:ℕ) * pD3yi2 e s ν) := by
  simp only [fS1, fS9, pD3yi2, pxD30i2, pxD30u0i2, pxD30u1i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30`. -/
@[tmio M, powerlib_domain] private theorem ixD30c3 (e s ν : ℝ) :
    ((fS1 s ν) * pxD30r0 e s ν =
      (fS9 s ν) * pxD30u0r0 e s ν + (fS1 s ν) * (fS9 s ν) * pxD30u1r0 e s ν
      - 4 * ν ^ (2:ℕ) * pD3yr0 e s ν) := by
  simp only [fS1, fS9, pD3yr0, pxD30r0, pxD30u0r0, pxD30u1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30`. -/
@[tmio M, powerlib_domain] private theorem ixD30c4 (e s ν : ℝ) :
    ((fS1 s ν) * pxD30r1 e s ν =
      (fS9 s ν) * pxD30u0r1 e s ν + (fS1 s ν) * (fS9 s ν) * pxD30u1r1 e s ν
      - 4 * ν ^ (2:ℕ) * pD3yr1 e s ν) := by
  simp only [fS1, fS9, pD3yr1, pxD30r1, pxD30u0r1, pxD30u1r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD30`. -/
@[tmio M, powerlib_domain] private theorem ixD30c5 (e s ν : ℝ) :
    ((fS1 s ν) * pxD30r2 e s ν =
      (fS9 s ν) * pxD30u0r2 e s ν + (fS1 s ν) * (fS9 s ν) * pxD30u1r2 e s ν
      - 4 * ν ^ (2:ℕ) * pD3yr2 e s ν) := by
  simp only [fS1, fS9, pD3yr2, pxD30r2, pxD30u0r2, pxD30u1r2]; poly_rfl
/-- The real part of the step `xD30`. -/
@[tmio M, powerlib_domain] private theorem axD30r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD30R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν)) =
      (fS9 s ν) * qxD30_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + (fS1 s ν) * (fS9 s ν) * qxD30_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 4 * ν ^ (2:ℕ) * qxD30_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD30c3_0 := ixD30c3 e s ν
  have hixD30c4_0 := ixD30c4 e s ν
  have hixD30c5_0 := ixD30c5 e s ν
  simp only [qxD30R, qxD30_0R, qxD30_1R, qxD30_2R]
  linear_combination (norm := poly_rfl)
      w ^ (2:ℕ) * β * k * V * hixD30c3_0 + w ^ (3:ℕ) * c * α * k * V * hixD30c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD30c5_0
/-- The imaginary part of the step `xD30`. -/
@[tmio M, powerlib_domain] private theorem axD30i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν)) =
      (fS9 s ν) * qxD30_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + (fS1 s ν) * (fS9 s ν) * qxD30_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 4 * ν ^ (2:ℕ) * qxD30_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD30c0_0 := ixD30c0 e s ν
  have hixD30c1_0 := ixD30c1 e s ν
  have hixD30c2_0 := ixD30c2 e s ν
  simp only [qxD30I, qxD30_0I, qxD30_1I, qxD30_2I]
  linear_combination (norm := poly_rfl)
      w ^ (2:ℕ) * β * k * V * hixD30c0_0 + w ^ (3:ℕ) * c * α * k * V * hixD30c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD30c2_0
/-- The closed form of the step `xD30` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD30 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_xD30_0 x_xD30_1 x_xD30_2 : ℂ) (hX : X = (1:ℂ) * x_xD30_0 + (1:ℂ) * x_xD30_1 + (1:ℂ) *
    x_xD30_2) (h_xD30_0 : x_xD30_0 * ((qxD30_0D w c e s ν : ℝ) : ℂ) = ((qxD30_0R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxD30_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xD30_1 :
    x_xD30_1 * ((qxD30_1D w c e s ν : ℝ) : ℂ) = ((qxD30_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    ℂ) + ((qxD30_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xD30_2 : x_xD30_2 *
    ((qxD30_2D w c e s ν : ℝ) : ℂ) = ((qxD30_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qxD30_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD30D w c e s ν : ℝ) : ℂ) = ((qxD30R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fS1 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fS1 s ν) : ℝ) ≠ 0 := fS1_ne s hν
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD30r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD30i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD30D w c e s ν * ((fS1 s ν)) : ℝ) : ℂ) = (((1:ℝ) * (fS9 s ν) * qxD30_0D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qxD30D, qxD30_0D]; poly_rfl)
  push_cast at hD0
  have hD1 : ((qxD30D w c e s ν * ((fS1 s ν)) : ℝ) : ℂ) = (((1:ℝ) * (fS1 s ν) * (fS9 s ν) *
      qxD30_1D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qxD30D, qxD30_1D]; poly_rfl)
  push_cast at hD1
  have hD2 : ((qxD30D w c e s ν * ((fS1 s ν)) : ℝ) : ℂ) = (((4:ℝ) * ν ^ (2:ℕ) * qxD30_2D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qxD30D, qxD30_2D]; poly_rfl)
  push_cast at hD2
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_xD30_0) * hD0 + ((1:ℂ) * ((fS9 s ν : ℝ) : ℂ)) * h_xD30_0 + ((1:ℂ) *
      x_xD30_1) * hD1 + ((1:ℂ) * ((fS1 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ)) * h_xD30_1 + ((1:ℂ) *
      x_xD30_2) * hD2 + ((4:ℂ) * ((ν : ℝ) : ℂ) ^ (2:ℕ)) * h_xD30_2 - hr - I * hi
/-- Real part of the numerator of `xD31_0`. -/
def qxD31_0R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  -(pxD30u0i0 e s ν * w * β * k * V) - pxD30u0i1 e s ν * w ^ (2:ℕ) * c * α * k * V
  - pxD30u0i2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xD31_0`. -/
def qxD31_0I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD30u0r0 e s ν * w * β * k * V + pxD30u0r1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxD30u0r2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xD31_0`. -/
def qxD31_0D (_w _c _e s ν : ℝ) : ℝ := 576 * ν ^ (4:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_0`. -/
@[tmio M, powerlib_domain] private theorem ixD31u0c0 (e s ν : ℝ) :
    (ν * pxD30u0r0 e s ν =
      -(pD3pnr0 e s ν * pr1r0 e s ν) + pD3pni0 e s ν * pr1i0 e s ν) := by
  simp only [pD3pni0, pD3pnr0, pr1i0, pr1r0, pxD30u0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_0`. -/
@[tmio M, powerlib_domain] private theorem ixD31u0c1 (e s ν : ℝ) :
    (ν * pxD30u0r1 e s ν =
      -(pD3pnr1 e s ν * pr1r0 e s ν) + pD3pni1 e s ν * pr1i0 e s ν) := by
  simp only [pD3pni1, pD3pnr1, pr1i0, pr1r0, pxD30u0r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_0`. -/
@[tmio M, powerlib_domain] private theorem ixD31u0c2 (e s ν : ℝ) :
    (ν * pxD30u0r2 e s ν =
      -(pD3pnr2 e s ν * pr1r0 e s ν) + pD3pni2 e s ν * pr1i0 e s ν) := by
  simp only [pD3pni2, pD3pnr2, pr1i0, pr1r0, pxD30u0r2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_0`. -/
@[tmio M, powerlib_domain] private theorem ixD31u0c3 (e s ν : ℝ) :
    (-(ν * pxD30u0i0 e s ν) =
      pD3pnr0 e s ν * pr1i0 e s ν + pD3pni0 e s ν * pr1r0 e s ν) := by
  simp only [pD3pni0, pD3pnr0, pr1i0, pr1r0, pxD30u0i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_0`. -/
@[tmio M, powerlib_domain] private theorem ixD31u0c4 (e s ν : ℝ) :
    (-(ν * pxD30u0i1 e s ν) =
      pD3pnr1 e s ν * pr1i0 e s ν + pD3pni1 e s ν * pr1r0 e s ν) := by
  simp only [pD3pni1, pD3pnr1, pr1i0, pr1r0, pxD30u0i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_0`. -/
@[tmio M, powerlib_domain] private theorem ixD31u0c5 (e s ν : ℝ) :
    (-(ν * pxD30u0i2 e s ν) =
      pD3pnr2 e s ν * pr1i0 e s ν + pD3pni2 e s ν * pr1r0 e s ν) := by
  simp only [pD3pni2, pD3pnr2, pr1i0, pr1r0, pxD30u0i2]; poly_rfl
/-- The real part of the step `xD31_0`. -/
@[tmio M, powerlib_domain] private theorem axD31u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD31_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (ν) =
      qD3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qD3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD31u0c3_0 := ixD31u0c3 e s ν
  have hixD31u0c4_0 := ixD31u0c4 e s ν
  have hixD31u0c5_0 := ixD31u0c5 e s ν
  simp only [qD3pI, qD3pR, qr1I, qr1R, qxD31_0R]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixD31u0c3_0 + w ^ (2:ℕ) * c * α * k * V * hixD31u0c4_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD31u0c5_0
/-- The imaginary part of the step `xD31_0`. -/
@[tmio M, powerlib_domain] private theorem axD31u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD31_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (ν) =
      qD3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qD3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD31u0c0_0 := ixD31u0c0 e s ν
  have hixD31u0c1_0 := ixD31u0c1 e s ν
  have hixD31u0c2_0 := ixD31u0c2 e s ν
  simp only [qD3pI, qD3pR, qr1I, qr1R, qxD31_0I]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixD31u0c0_0 + w ^ (2:ℕ) * c * α * k * V * hixD31u0c1_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD31u0c2_0
/-- The closed form of the step `xD31_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD31u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_D3p x_r1 : ℂ) (hX : X = (1:ℂ) * x_D3p * x_r1) (h_D3p : x_D3p * ((qD3pD w c e s ν : ℝ) : ℂ) =
    ((qD3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_r1 : x_r1 * ((qr1D w c e s ν : ℝ) : ℂ) = ((qr1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) + ((qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD31_0D w c e s ν : ℝ) : ℂ) = ((qxD31_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD31_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (ν : ℝ) ≠ 0 := hν
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD31u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD31u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD31_0D w c e s ν * (ν) : ℝ) : ℂ) = (((1:ℝ) * 1 * qD3pD w c e s ν * qr1D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qD3pD, qr1D, qxD31_0D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_D3p * x_r1) * hD0 + ((1:ℂ) * x_r1 * ((qr1D w c e s ν : ℝ) : ℂ)) *
      h_D3p + ((1:ℂ) * (((qD3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3pI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_r1 - hr - I * hi + ((1:ℂ) * ((qD3pI w c e s ν α β γ α₂ β₂
      γ₂ α₃ k V : ℝ) : ℂ) * ((qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) * Complex.I_sq
/-- Real part of the numerator of `xD31_1`. -/
def qxD31_1R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD30u1i0 e s ν * w * β * k * V + pxD30u1i1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxD30u1i2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xD31_1`. -/
def qxD31_1I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  -(pxD30u1r0 e s ν * w * β * k * V) - pxD30u1r1 e s ν * w ^ (2:ℕ) * c * α * k * V
  - pxD30u1r2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xD31_1`. -/
def qxD31_1D (_w _c _e s ν : ℝ) : ℝ := 576 * ν ^ (4:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_1`. -/
@[tmio M, powerlib_domain] private theorem ixD31u1c0 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxD30u1r0 e s ν) =
      -(pD3qnr0 e s ν * pr1r0 e s ν) - pD3qni0 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pD3qni0, pD3qnr0, pr1i0, pr1r0, pxD30u1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_1`. -/
@[tmio M, powerlib_domain] private theorem ixD31u1c1 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxD30u1r1 e s ν) =
      -(pD3qnr1 e s ν * pr1r0 e s ν) - pD3qni1 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pD3qni1, pD3qnr1, pr1i0, pr1r0, pxD30u1r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_1`. -/
@[tmio M, powerlib_domain] private theorem ixD31u1c2 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxD30u1r2 e s ν) =
      -(pD3qnr2 e s ν * pr1r0 e s ν) - pD3qni2 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pD3qni2, pD3qnr2, pr1i0, pr1r0, pxD30u1r2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_1`. -/
@[tmio M, powerlib_domain] private theorem ixD31u1c3 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxD30u1i0 e s ν =
      -(pD3qnr0 e s ν * pr1i0 e s ν) + pD3qni0 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pD3qni0, pD3qnr0, pr1i0, pr1r0, pxD30u1i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_1`. -/
@[tmio M, powerlib_domain] private theorem ixD31u1c4 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxD30u1i1 e s ν =
      -(pD3qnr1 e s ν * pr1i0 e s ν) + pD3qni1 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pD3qni1, pD3qnr1, pr1i0, pr1r0, pxD30u1i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_1`. -/
@[tmio M, powerlib_domain] private theorem ixD31u1c5 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxD30u1i2 e s ν =
      -(pD3qnr2 e s ν * pr1i0 e s ν) + pD3qni2 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pD3qni2, pD3qnr2, pr1i0, pr1r0, pxD30u1i2]; poly_rfl
/-- The real part of the step `xD31_1`. -/
@[tmio M, powerlib_domain] private theorem axD31u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD31_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (ν * (fEN e ν)) =
      qD3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qD3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD31u1c3_0 := ixD31u1c3 e s ν
  have hixD31u1c4_0 := ixD31u1c4 e s ν
  have hixD31u1c5_0 := ixD31u1c5 e s ν
  simp only [qD3qI, qD3qR, qr1I, qr1R, qxD31_1R]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixD31u1c3_0 + w ^ (2:ℕ) * c * α * k * V * hixD31u1c4_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD31u1c5_0
/-- The imaginary part of the step `xD31_1`. -/
@[tmio M, powerlib_domain] private theorem axD31u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD31_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (ν * (fEN e ν)) =
      -(qD3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
      + qD3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD31u1c0_0 := ixD31u1c0 e s ν
  have hixD31u1c1_0 := ixD31u1c1 e s ν
  have hixD31u1c2_0 := ixD31u1c2 e s ν
  simp only [qD3qI, qD3qR, qr1I, qr1R, qxD31_1I]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixD31u1c0_0 + w ^ (2:ℕ) * c * α * k * V * hixD31u1c1_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD31u1c2_0
/-- The closed form of the step `xD31_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD31u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_D3q x_r1 : ℂ) (hX : X = (1:ℂ) * x_D3q * star x_r1) (h_D3q : x_D3q * ((qD3qD w c e s ν : ℝ) :
    ℂ) = ((qD3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) (h_r1 : x_r1 * ((qr1D w c e s ν : ℝ) : ℂ) = ((qr1R w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD31_1D w c e s ν : ℝ) : ℂ) = ((qxD31_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD31_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((ν : ℝ) : ℂ) * ((fEN e ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (ν * (fEN e ν) : ℝ) ≠ 0 := mul_ne_zero (hν) (fEN_ne e hν)
    exact_mod_cast h
  have hs_r1 := rep_star h_r1
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD31u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD31u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD31_1D w c e s ν * (ν * (fEN e ν)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qD3qD w c e s ν *
      qr1D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qD3qD, qr1D, qxD31_1D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_D3q * star x_r1) * hD0 + ((1:ℂ) * star x_r1 * ((qr1D w c e s ν :
      ℝ) : ℂ)) * h_D3q + ((1:ℂ) * (((qD3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3qI w c
      e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * hs_r1 - hr - I * hi + ((-1:ℂ) * ((qD3qI w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD31u2i0 (e s ν : ℝ) : ℝ :=
  38 * e ^ (5:ℕ) * s ^ (10:ℕ) - 850 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 7790 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 3662 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 17064 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 76 * e ^ (4:ℕ) * s ^ (11:ℕ)
  - 2456 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 20182 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 3388 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 55086 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 6264 * e ^ (4:ℕ) * s * ν ^ (10:ℕ) + 38 * e ^ (3:ℕ) * s ^ (12:ℕ)
  - 2297 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) - 17733 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 5563 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) + 43063 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 12492 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 617 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 7199 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 23545 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 15361 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 23418 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 14904 * e ^ (2:ℕ) * s * ν ^ (12:ℕ) + 74 * e * s ^ (12:ℕ) * ν ^ (2:ℕ)
  - 2851 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) - 24455 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 22169 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) + 36837 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 30564 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) - 993 * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 6747 * s ^ (9:ℕ) * ν ^ (6:ℕ) - 1767 * s ^ (7:ℕ) * ν ^ (8:ℕ) + 19647 * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 15660 * s ^ (3:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD31u2i1 (e s ν : ℝ) : ℝ :=
  19 * e ^ (3:ℕ) * s ^ (10:ℕ) - 425 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 3895 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 1831 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 8532 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 19 * e ^ (2:ℕ) * s ^ (11:ℕ)
  - 1097 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 7423 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 6665 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 34572 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 864 * e ^ (2:ℕ) * s * ν ^ (10:ℕ) - 737 * e * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 2789 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) + 18269 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 41957 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) + 900 * e * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 65 * s ^ (11:ℕ) * ν ^ (2:ℕ) + 739 * s ^ (9:ℕ) * ν ^ (4:ℕ) + 9773 * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 15917 * s ^ (5:ℕ) * ν ^ (8:ℕ) + 36 * s ^ (3:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD31u2i2 (e s ν : ℝ) : ℝ :=
  -(19 * e ^ (2:ℕ) * s ^ (10:ℕ)) + 425 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 3895 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 1831 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 8532 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 9 * e * s ^ (11:ℕ)
  + 591 * e * s ^ (9:ℕ) * ν ^ (2:ℕ) + 3771 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 5859 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) - 21774 * e * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 1080 * e * s * ν ^ (10:ℕ) + 110 * s ^ (10:ℕ) * ν ^ (2:ℕ) - 64 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 6938 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 12092 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 1584 * s ^ (2:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD31u2r0 (e s ν : ℝ) : ℝ :=
  344 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν + 1012 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 10384 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 20124 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 4752 * e ^ (5:ℕ) * s * ν ^ (9:ℕ) + 787 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν
  + 935 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 35159 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 64215 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 5652 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 542 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν - 666 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 36144 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 71362 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 18930 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) - 3240 * e ^ (3:ℕ) * s * ν ^ (11:ℕ)
  + 99 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν + 118 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 9190 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 48326 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 74865 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 28836 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 842 * e * s ^ (11:ℕ) * ν ^ (3:ℕ) + 994 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 38752 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) - 92598 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 46134 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) + 648 * e * s * ν ^ (13:ℕ) + 135 * s ^ (12:ℕ) * ν ^ (3:ℕ)
  - 1185 * s ^ (10:ℕ) * ν ^ (5:ℕ) - 17697 * s ^ (8:ℕ) * ν ^ (7:ℕ) - 37563 * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 20538 * s ^ (4:ℕ) * ν ^ (11:ℕ) + 648 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD31u2r1 (e s ν : ℝ) : ℝ :=
  172 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν + 506 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 5192 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 10062 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 2376 * e ^ (3:ℕ) * s * ν ^ (9:ℕ) + 256 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν
  - 658 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 18860 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 27810 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 10872 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 84 * e * s ^ (11:ℕ) * ν - 1664 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) - 16690 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 14444 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) + 24474 * e * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 3240 * e * s * ν ^ (11:ℕ) - 500 * s ^ (10:ℕ) * ν ^ (3:ℕ) - 3022 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 3304 * s ^ (6:ℕ) * ν ^ (7:ℕ) + 15978 * s ^ (4:ℕ) * ν ^ (9:ℕ) + 3240 * s ^ (2:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD31u2r2 (e s ν : ℝ) : ℝ :=
  -(172 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν) - 506 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 5192 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 10062 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 2376 * e ^ (2:ℕ) * s * ν ^ (9:ℕ) - 129 * e * s ^ (10:ℕ) * ν + 489 * e * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 10833 * e * s ^ (6:ℕ) * ν ^ (5:ℕ) + 13923 * e * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 10116 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) - 9 * s ^ (11:ℕ) * ν + 419 * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 3265 * s ^ (7:ℕ) * ν ^ (5:ℕ) - 667 * s ^ (5:ℕ) * ν ^ (7:ℕ) - 11712 * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 1296 * s * ν ^ (11:ℕ)
/-- Real part of the numerator of `xD31_2`. -/
def qxD31_2R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD31u2r0 e s ν * w * β * k * V + pxD31u2r1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxD31u2r2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xD31_2`. -/
def qxD31_2I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD31u2i0 e s ν * w * β * k * V + pxD31u2i1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxD31u2i2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xD31_2`. -/
def qxD31_2D (_w _c _e s ν : ℝ) : ℝ := 144 * ν ^ (3:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_2`. -/
@[tmio M, powerlib_domain] private theorem ixD31u2c0 (e s ν : ℝ) :
    ((fES e s) * pxD31u2i0 e s ν =
      pD3yi0 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD3yi0, pp1r0, pxD31u2i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_2`. -/
@[tmio M, powerlib_domain] private theorem ixD31u2c1 (e s ν : ℝ) :
    ((fES e s) * pxD31u2i1 e s ν =
      pD3yi1 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD3yi1, pp1r0, pxD31u2i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_2`. -/
@[tmio M, powerlib_domain] private theorem ixD31u2c2 (e s ν : ℝ) :
    ((fES e s) * pxD31u2i2 e s ν =
      pD3yi2 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD3yi2, pp1r0, pxD31u2i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_2`. -/
@[tmio M, powerlib_domain] private theorem ixD31u2c3 (e s ν : ℝ) :
    ((fES e s) * pxD31u2r0 e s ν =
      pD3yr0 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD3yr0, pp1r0, pxD31u2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_2`. -/
@[tmio M, powerlib_domain] private theorem ixD31u2c4 (e s ν : ℝ) :
    ((fES e s) * pxD31u2r1 e s ν =
      pD3yr1 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD3yr1, pp1r0, pxD31u2r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31_2`. -/
@[tmio M, powerlib_domain] private theorem ixD31u2c5 (e s ν : ℝ) :
    ((fES e s) * pxD31u2r2 e s ν =
      pD3yr2 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD3yr2, pp1r0, pxD31u2r2]; poly_rfl
/-- The real part of the step `xD31_2`. -/
@[tmio M, powerlib_domain] private theorem axD31u2r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD31_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qD3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qD3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD31u2c3_0 := ixD31u2c3 e s ν
  have hixD31u2c4_0 := ixD31u2c4 e s ν
  have hixD31u2c5_0 := ixD31u2c5 e s ν
  simp only [qD3yI, qD3yR, qp1I, qp1R, qxD31_2R]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixD31u2c3_0 + w ^ (2:ℕ) * c * α * k * V * hixD31u2c4_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD31u2c5_0
/-- The imaginary part of the step `xD31_2`. -/
@[tmio M, powerlib_domain] private theorem axD31u2i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qD3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qD3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD31u2c0_0 := ixD31u2c0 e s ν
  have hixD31u2c1_0 := ixD31u2c1 e s ν
  have hixD31u2c2_0 := ixD31u2c2 e s ν
  simp only [qD3yI, qD3yR, qp1I, qp1R, qxD31_2I]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixD31u2c0_0 + w ^ (2:ℕ) * c * α * k * V * hixD31u2c1_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD31u2c2_0
/-- The closed form of the step `xD31_2` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD31u2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hes : e + s ≠ 0)
    (X x_D3y x_p1 : ℂ) (hX : X = (1:ℂ) * x_D3y * x_p1) (h_D3y : x_D3y * ((qD3yD w c e s ν : ℝ) : ℂ)
    = ((qD3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_p1 : x_p1 * ((qp1D w c e s ν : ℝ) : ℂ) = ((qp1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) + ((qp1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD31_2D w c e s ν : ℝ) : ℂ) = ((qxD31_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fES e s : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fES e s) : ℝ) ≠ 0 := fES_ne hes
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD31u2r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD31u2i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD31_2D w c e s ν * ((fES e s)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qD3yD w c e s ν * qp1D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qD3yD, qp1D, qxD31_2D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_D3y * x_p1) * hD0 + ((1:ℂ) * x_p1 * ((qp1D w c e s ν : ℝ) : ℂ)) *
      h_D3y + ((1:ℂ) * (((qD3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3yI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_p1 - hr - I * hi + ((1:ℂ) * ((qD3yI w c e s ν α β γ α₂ β₂
      γ₂ α₃ k V : ℝ) : ℂ) * ((qp1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) * Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD31i0 (e s ν : ℝ) : ℝ :=
  142 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν + 116 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 6242 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 9672 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 3456 * e ^ (5:ℕ) * ν ^ (9:ℕ) + 243 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  - 1720 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 24545 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 24382 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 29304 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  + 101 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν - 2726 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 23773 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 10668 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 49374 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 7992 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  - 728 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 7567 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 21698 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 22311 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 3996 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 165 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 3492 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) - 34929 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 45114 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) + 21798 * e * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 25272 * e * ν ^ (13:ℕ) - 1467 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 9783 * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 1233 * s ^ (5:ℕ) * ν ^ (9:ℕ) + 31383 * s ^ (3:ℕ) * ν ^ (11:ℕ) + 24300 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD31i1 (e s ν : ℝ) : ℝ :=
  71 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν + 58 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 3121 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 4836 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 1728 * e ^ (3:ℕ) * ν ^ (9:ℕ) + 64 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  - 1239 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 11994 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 8351 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 19620 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  - 1225 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) - 6374 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 15551 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) + 46620 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 1728 * e * ν ^ (11:ℕ)
  - 96 * s ^ (9:ℕ) * ν ^ (3:ℕ) + 1113 * s ^ (7:ℕ) * ν ^ (5:ℕ) + 14502 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 23121 * s ^ (3:ℕ) * ν ^ (9:ℕ) - 540 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD31i2 (e s ν : ℝ) : ℝ :=
  -(71 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν) - 58 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 3121 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 4836 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 1728 * e ^ (2:ℕ) * ν ^ (9:ℕ) - 37 * e * s ^ (9:ℕ) * ν + 597 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 6309 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) + 6359 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 6228 * e * s * ν ^ (9:ℕ)
  + 235 * s ^ (8:ℕ) * ν ^ (3:ℕ) + 1316 * s ^ (6:ℕ) * ν ^ (5:ℕ) - 2177 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 7794 * s ^ (2:ℕ) * ν ^ (9:ℕ) - 1080 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD31r0 (e s ν : ℝ) : ℝ :=
  -(14 * e ^ (5:ℕ) * s ^ (9:ℕ)) + 440 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 3370 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 684 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 10512 * e ^ (5:ℕ) * s * ν ^ (8:ℕ) - 14 * e ^ (4:ℕ) * s ^ (10:ℕ)
  + 1301 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 6760 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 19383 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 50748 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 5184 * e ^ (4:ℕ) * ν ^ (10:ℕ) + 978 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 2129 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 35504 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 68731 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 972 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  + 120 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 107 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 8624 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 33721 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 42174 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 13608 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  + 1488 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) + 5625 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 34794 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) - 97359 * e * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 48060 * e * s * ν ^ (12:ℕ) + 198 * s ^ (10:ℕ) * ν ^ (4:ℕ) - 1818 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 26424 * s ^ (6:ℕ) * ν ^ (8:ℕ) - 55026 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 28674 * s ^ (2:ℕ) * ν ^ (12:ℕ) + 1944 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD31r1 (e s ν : ℝ) : ℝ :=
  -(7 * e ^ (3:ℕ) * s ^ (9:ℕ)) + 220 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 1685 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 342 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 5256 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) + 555 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 2016 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 13401 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 27606 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 4536 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  + 153 * e * s ^ (9:ℕ) * ν ^ (2:ℕ) - 2132 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 24811 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) - 31814 * e * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 14904 * e * s * ν ^ (10:ℕ) - 741 * s ^ (8:ℕ) * ν ^ (4:ℕ) - 4416 * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 5271 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 23850 * s ^ (2:ℕ) * ν ^ (10:ℕ) + 4536 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD31r2 (e s ν : ℝ) : ℝ :=
  7 * e ^ (2:ℕ) * s ^ (9:ℕ) - 220 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 1685 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 342 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 5256 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) - 306 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 1374 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 5298 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 12630 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 648 * e * ν ^ (10:ℕ) - 30 * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 377 * s ^ (7:ℕ) * ν ^ (4:ℕ) + 4624 * s ^ (5:ℕ) * ν ^ (6:ℕ) + 6701 * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 972 * s * ν ^ (10:ℕ)
/-- Real part of the numerator of `xD31`. -/
def qxD31R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD31r0 e s ν * w * β * k * V + pxD31r1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxD31r2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xD31`. -/
def qxD31I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD31i0 e s ν * w * β * k * V + pxD31i1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxD31i2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xD31`. -/
def qxD31D (_w _c _e s ν : ℝ) : ℝ := 192 * ν ^ (4:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) * (fS9
    s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31`. -/
@[tmio M, powerlib_domain] private theorem ixD31c0 (e s ν : ℝ) :
    (3 * (fS1 s ν) * pxD31i0 e s ν =
      (fS9 s ν) * pxD30u0r0 e s ν - (fS1 s ν) * (fS9 s ν) * pxD30u1r0 e s ν
      + 4 * ν * pxD31u2i0 e s ν) := by
  simp only [fS1, fS9, pxD30u0r0, pxD30u1r0, pxD31i0, pxD31u2i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31`. -/
@[tmio M, powerlib_domain] private theorem ixD31c1 (e s ν : ℝ) :
    (3 * (fS1 s ν) * pxD31i1 e s ν =
      (fS9 s ν) * pxD30u0r1 e s ν - (fS1 s ν) * (fS9 s ν) * pxD30u1r1 e s ν
      + 4 * ν * pxD31u2i1 e s ν) := by
  simp only [fS1, fS9, pxD30u0r1, pxD30u1r1, pxD31i1, pxD31u2i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31`. -/
@[tmio M, powerlib_domain] private theorem ixD31c2 (e s ν : ℝ) :
    (3 * (fS1 s ν) * pxD31i2 e s ν =
      (fS9 s ν) * pxD30u0r2 e s ν - (fS1 s ν) * (fS9 s ν) * pxD30u1r2 e s ν
      + 4 * ν * pxD31u2i2 e s ν) := by
  simp only [fS1, fS9, pxD30u0r2, pxD30u1r2, pxD31i2, pxD31u2i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31`. -/
@[tmio M, powerlib_domain] private theorem ixD31c3 (e s ν : ℝ) :
    (3 * (fS1 s ν) * pxD31r0 e s ν =
      -((fS9 s ν) * pxD30u0i0 e s ν) + (fS1 s ν) * (fS9 s ν) * pxD30u1i0 e s ν
      + 4 * ν * pxD31u2r0 e s ν) := by
  simp only [fS1, fS9, pxD30u0i0, pxD30u1i0, pxD31r0, pxD31u2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31`. -/
@[tmio M, powerlib_domain] private theorem ixD31c4 (e s ν : ℝ) :
    (3 * (fS1 s ν) * pxD31r1 e s ν =
      -((fS9 s ν) * pxD30u0i1 e s ν) + (fS1 s ν) * (fS9 s ν) * pxD30u1i1 e s ν
      + 4 * ν * pxD31u2r1 e s ν) := by
  simp only [fS1, fS9, pxD30u0i1, pxD30u1i1, pxD31r1, pxD31u2r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD31`. -/
@[tmio M, powerlib_domain] private theorem ixD31c5 (e s ν : ℝ) :
    (3 * (fS1 s ν) * pxD31r2 e s ν =
      -((fS9 s ν) * pxD30u0i2 e s ν) + (fS1 s ν) * (fS9 s ν) * pxD30u1i2 e s ν
      + 4 * ν * pxD31u2r2 e s ν) := by
  simp only [fS1, fS9, pxD30u0i2, pxD30u1i2, pxD31r2, pxD31u2r2]; poly_rfl
/-- The real part of the step `xD31`. -/
@[tmio M, powerlib_domain] private theorem axD31r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (3 * (fS1 s ν)) =
      (fS9 s ν) * qxD31_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + (fS1 s ν) * (fS9 s ν) * qxD31_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 4 * ν * qxD31_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD31c3_0 := ixD31c3 e s ν
  have hixD31c4_0 := ixD31c4 e s ν
  have hixD31c5_0 := ixD31c5 e s ν
  simp only [qxD31R, qxD31_0R, qxD31_1R, qxD31_2R]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixD31c3_0 + w ^ (2:ℕ) * c * α * k * V * hixD31c4_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD31c5_0
/-- The imaginary part of the step `xD31`. -/
@[tmio M, powerlib_domain] private theorem axD31i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (3 * (fS1 s ν)) =
      (fS9 s ν) * qxD31_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + (fS1 s ν) * (fS9 s ν) * qxD31_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 4 * ν * qxD31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD31c0_0 := ixD31c0 e s ν
  have hixD31c1_0 := ixD31c1 e s ν
  have hixD31c2_0 := ixD31c2 e s ν
  simp only [qxD31I, qxD31_0I, qxD31_1I, qxD31_2I]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixD31c0_0 + w ^ (2:ℕ) * c * α * k * V * hixD31c1_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD31c2_0
/-- The closed form of the step `xD31` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD31 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_xD31_0 x_xD31_1 x_xD31_2 : ℂ) (hX : X = (1:ℂ) * x_xD31_0 + (1:ℂ) * x_xD31_1 + (1:ℂ) *
    x_xD31_2) (h_xD31_0 : x_xD31_0 * ((qxD31_0D w c e s ν : ℝ) : ℂ) = ((qxD31_0R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxD31_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xD31_1 :
    x_xD31_1 * ((qxD31_1D w c e s ν : ℝ) : ℂ) = ((qxD31_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    ℂ) + ((qxD31_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xD31_2 : x_xD31_2 *
    ((qxD31_2D w c e s ν : ℝ) : ℂ) = ((qxD31_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qxD31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD31D w c e s ν : ℝ) : ℂ) = ((qxD31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : ((3:ℂ) * ((fS1 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (3 * (fS1 s ν) : ℝ) ≠ 0 := mul_ne_zero ((by norm_num : (3:ℝ) ≠ 0)) (fS1_ne s hν)
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD31r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD31i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD31D w c e s ν * (3 * (fS1 s ν)) : ℝ) : ℂ) = (((1:ℝ) * (fS9 s ν) * qxD31_0D w c e
      s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qxD31D, qxD31_0D]; poly_rfl)
  push_cast at hD0
  have hD1 : ((qxD31D w c e s ν * (3 * (fS1 s ν)) : ℝ) : ℂ) = (((1:ℝ) * (fS1 s ν) * (fS9 s ν) *
      qxD31_1D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qxD31D, qxD31_1D]; poly_rfl)
  push_cast at hD1
  have hD2 : ((qxD31D w c e s ν * (3 * (fS1 s ν)) : ℝ) : ℂ) = (((4:ℝ) * ν * qxD31_2D w c e s ν :
      ℝ) : ℂ) :=
    congrArg _ (by simp only [qxD31D, qxD31_2D]; poly_rfl)
  push_cast at hD2
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_xD31_0) * hD0 + ((1:ℂ) * ((fS9 s ν : ℝ) : ℂ)) * h_xD31_0 + ((1:ℂ) *
      x_xD31_1) * hD1 + ((1:ℂ) * ((fS1 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ)) * h_xD31_1 + ((1:ℂ) *
      x_xD31_2) * hD2 + ((4:ℂ) * ((ν : ℝ) : ℂ)) * h_xD31_2 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u0i0 (e s ν : ℝ) : ℝ :=
  26 * e ^ (7:ℕ) * s ^ (9:ℕ) - 330 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 4122 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 3406 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 7272 * e ^ (7:ℕ) * s * ν ^ (8:ℕ) + 52 * e ^ (6:ℕ) * s ^ (10:ℕ)
  - 1182 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 12090 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 9122 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 20958 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 1944 * e ^ (6:ℕ) * ν ^ (10:ℕ) + 26 * e ^ (5:ℕ) * s ^ (11:ℕ)
  - 1289 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 12243 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 16591 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 8485 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 10692 * e ^ (5:ℕ) * s * ν ^ (10:ℕ) - 361 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 6003 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 28947 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 26209 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 25176 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 7344 * e ^ (4:ℕ) * ν ^ (12:ℕ) + 76 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 2824 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 26976 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 33512 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 18932 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 14544 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) - 1046 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 9780 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 22608 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 12788 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 9942 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 5400 * e ^ (2:ℕ) * ν ^ (14:ℕ) + 50 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 1509 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) - 15063 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 21043 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) + 7041 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 11124 * e * s * ν ^ (14:ℕ) - 633 * s ^ (10:ℕ) * ν ^ (6:ℕ) - 4959 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 5751 * s ^ (6:ℕ) * ν ^ (10:ℕ) + 4299 * s ^ (4:ℕ) * ν ^ (12:ℕ) + 5724 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u0i1 (e s ν : ℝ) : ℝ :=
  13 * e ^ (5:ℕ) * s ^ (9:ℕ) - 165 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 2061 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 1703 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 3636 * e ^ (5:ℕ) * s * ν ^ (8:ℕ) + 13 * e ^ (4:ℕ) * s ^ (10:ℕ)
  - 597 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 5037 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 887 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 13908 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 478 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 3042 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 3198 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 16778 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 4104 * e ^ (3:ℕ) * s * ν ^ (10:ℕ) - 46 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 498 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 594 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 7322 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 14376 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 491 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) - 2877 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 5259 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) + 18481 * e * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 468 * e * s * ν ^ (12:ℕ) - 59 * s ^ (10:ℕ) * ν ^ (4:ℕ) + 99 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 4443 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 8209 * s ^ (4:ℕ) * ν ^ (10:ℕ) + 468 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u0i2 (e s ν : ℝ) : ℝ :=
  -(13 * e ^ (4:ℕ) * s ^ (9:ℕ)) + 165 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 2061 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 1703 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 3636 * e ^ (4:ℕ) * s * ν ^ (8:ℕ) - 13 * e ^ (3:ℕ) * s ^ (10:ℕ)
  + 391 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 4011 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 2549 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 8474 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 504 * e ^ (3:ℕ) * ν ^ (10:ℕ) + 213 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 2115 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 2907 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 3135 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 4140 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  - 13 * e * s ^ (10:ℕ) * ν ^ (2:ℕ) + 391 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 4011 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) + 2549 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 8474 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 504 * e * ν ^ (12:ℕ) + 226 * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 1950 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 846 * s ^ (5:ℕ) * ν ^ (8:ℕ) - 4838 * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 504 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u0r0 (e s ν : ℝ) : ℝ :=
  196 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν + 972 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 3972 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 9788 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 1872 * e ^ (7:ℕ) * ν ^ (9:ℕ) + 485 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν
  + 1803 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 14517 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 31783 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 1332 * e ^ (6:ℕ) * s * ν ^ (9:ℕ)
  + 382 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν + 1220 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 13656 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 37004 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 18118 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 936 * e ^ (5:ℕ) * ν ^ (11:ℕ)
  + 93 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν + 1111 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 105 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 32979 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 64256 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) - 11664 * e ^ (4:ℕ) * s * ν ^ (11:ℕ)
  + 932 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 3172 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 29244 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 74356 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 29336 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 288 * e ^ (3:ℕ) * ν ^ (13:ℕ)
  + 210 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 599 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 9099 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 35103 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 41419 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 12348 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  + 550 * e * s ^ (10:ℕ) * ν ^ (5:ℕ) + 2148 * e * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 14616 * e * s ^ (6:ℕ) * ν ^ (9:ℕ) - 41324 * e * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 21006 * e * s ^ (2:ℕ) * ν ^ (13:ℕ) + 648 * e * ν ^ (15:ℕ) + 117 * s ^ (11:ℕ) * ν ^ (5:ℕ)
  - 27 * s ^ (9:ℕ) * ν ^ (7:ℕ) - 7191 * s ^ (7:ℕ) * ν ^ (9:ℕ) - 16641 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 8946 * s ^ (3:ℕ) * ν ^ (13:ℕ) + 648 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u0r1 (e s ν : ℝ) : ℝ :=
  98 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν + 486 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 1986 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 4894 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 936 * e ^ (5:ℕ) * ν ^ (9:ℕ) + 170 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  + 222 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 8490 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 14806 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 4104 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  + 72 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν - 500 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 8508 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 13068 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 3652 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 1872 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  - 164 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 2268 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 9660 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 9428 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 5040 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 72 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 598 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) - 8994 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 11082 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) + 8546 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 936 * e * ν ^ (13:ℕ)
  - 334 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 2490 * s ^ (7:ℕ) * ν ^ (7:ℕ) - 1170 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 5378 * s ^ (3:ℕ) * ν ^ (11:ℕ) + 936 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u0r2 (e s ν : ℝ) : ℝ :=
  -(98 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν) - 486 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 1986 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 4894 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 936 * e ^ (4:ℕ) * ν ^ (9:ℕ) - 139 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 477 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 5403 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 11393 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 1260 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 41 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν - 89 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 2931 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 8485 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 4570 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 936 * e ^ (2:ℕ) * ν ^ (11:ℕ)
  - 139 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) - 477 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 5403 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) + 11393 * e * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 1260 * e * s * ν ^ (11:ℕ) - 41 * s ^ (10:ℕ) * ν ^ (3:ℕ) + 9 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 3417 * s ^ (6:ℕ) * ν ^ (7:ℕ) + 6499 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 324 * s ^ (2:ℕ) * ν ^ (11:ℕ)
/-- Real part of the numerator of `xD32_0`. -/
def qxD32_0R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD32u0r0 e s ν * w * β * k * V + pxD32u0r1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxD32u0r2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xD32_0`. -/
def qxD32_0I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD32u0i0 e s ν * w * β * k * V + pxD32u0i1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxD32u0i2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xD32_0`. -/
def qxD32_0D (_w c _e s ν : ℝ) : ℝ := 576 * c * ν ^ (5:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_0`. -/
@[tmio M, powerlib_domain] private theorem ixD32u0c0 (e s ν : ℝ) :
    (pxD32u0i0 e s ν =
      -(pD3pnr0 e s ν * pr2r0 e s ν)) := by
  simp only [pD3pnr0, pr2r0, pxD32u0i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_0`. -/
@[tmio M, powerlib_domain] private theorem ixD32u0c1 (e s ν : ℝ) :
    (pxD32u0i1 e s ν =
      -(pD3pnr1 e s ν * pr2r0 e s ν)) := by
  simp only [pD3pnr1, pr2r0, pxD32u0i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_0`. -/
@[tmio M, powerlib_domain] private theorem ixD32u0c2 (e s ν : ℝ) :
    (pxD32u0i2 e s ν =
      -(pD3pnr2 e s ν * pr2r0 e s ν)) := by
  simp only [pD3pnr2, pr2r0, pxD32u0i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_0`. -/
@[tmio M, powerlib_domain] private theorem ixD32u0c3 (e s ν : ℝ) :
    (pxD32u0r0 e s ν =
      pD3pni0 e s ν * pr2r0 e s ν) := by
  simp only [pD3pni0, pr2r0, pxD32u0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_0`. -/
@[tmio M, powerlib_domain] private theorem ixD32u0c4 (e s ν : ℝ) :
    (pxD32u0r1 e s ν =
      pD3pni1 e s ν * pr2r0 e s ν) := by
  simp only [pD3pni1, pr2r0, pxD32u0r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_0`. -/
@[tmio M, powerlib_domain] private theorem ixD32u0c5 (e s ν : ℝ) :
    (pxD32u0r2 e s ν =
      pD3pni2 e s ν * pr2r0 e s ν) := by
  simp only [pD3pni2, pr2r0, pxD32u0r2]; poly_rfl
/-- The real part of the step `xD32_0`. -/
@[tmio M, powerlib_domain] private theorem axD32u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qD3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qD3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD32u0c3_0 := ixD32u0c3 e s ν
  have hixD32u0c4_0 := ixD32u0c4 e s ν
  have hixD32u0c5_0 := ixD32u0c5 e s ν
  simp only [qD3pI, qD3pR, qr2I, qr2R, qxD32_0R]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixD32u0c3_0 + w ^ (2:ℕ) * c * α * k * V * hixD32u0c4_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD32u0c5_0
/-- The imaginary part of the step `xD32_0`. -/
@[tmio M, powerlib_domain] private theorem axD32u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qD3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qD3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD32u0c0_0 := ixD32u0c0 e s ν
  have hixD32u0c1_0 := ixD32u0c1 e s ν
  have hixD32u0c2_0 := ixD32u0c2 e s ν
  simp only [qD3pI, qD3pR, qr2I, qr2R, qxD32_0I]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixD32u0c0_0 + w ^ (2:ℕ) * c * α * k * V * hixD32u0c1_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD32u0c2_0
/-- The closed form of the step `xD32_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD32u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_D3p x_r2 :
    ℂ) (hX : X = (1:ℂ) * x_D3p * x_r2) (h_D3p : x_D3p * ((qD3pD w c e s ν : ℝ) : ℂ) = ((qD3pR w c e
    s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_r2 : x_r2 * ((qr2D w c e s ν : ℝ) : ℂ) = ((qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD32_0D w c e s ν : ℝ) : ℂ) = ((qxD32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD32u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD32u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD32_0D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qD3pD w c e s ν * qr2D w c e
      s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qD3pD, qr2D, qxD32_0D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_D3p * x_r2) * hD0 + ((1:ℂ) * x_r2 * ((qr2D w c e s ν : ℝ) : ℂ)) *
      h_D3p + ((1:ℂ) * (((qD3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3pI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_r2 - hr - I * hi + ((1:ℂ) * ((qD3pI w c e s ν α β γ α₂ β₂
      γ₂ α₃ k V : ℝ) : ℂ) * ((qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) * Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u1i0 (e s ν : ℝ) : ℝ :=
  -(16 * e ^ (7:ℕ) * s ^ (7:ℕ)) - 34 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 774 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 1656 * e ^ (7:ℕ) * s * ν ^ (6:ℕ)
  - 32 * e ^ (6:ℕ) * s ^ (8:ℕ) + 103 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 3057 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 6162 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 1080 * e ^ (6:ℕ) * ν ^ (8:ℕ) - 16 * e ^ (5:ℕ) * s ^ (9:ℕ)
  + 261 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 3541 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 8160 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 4464 * e ^ (5:ℕ) * s * ν ^ (8:ℕ)
  + 77 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 1382 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 7821 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 12564 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 3456 * e ^ (4:ℕ) * ν ^ (10:ℕ) - 47 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 468 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 7313 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 16086 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 7560 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  + 313 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 3133 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 8790 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 8778 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 2376 * e ^ (2:ℕ) * ν ^ (12:ℕ) - 31 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 191 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) + 3738 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 8700 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 4752 * e * s * ν ^ (12:ℕ) + 204 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 1854 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 4026 * s ^ (4:ℕ) * ν ^ (10:ℕ) + 2376 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u1i1 (e s ν : ℝ) : ℝ :=
  -(8 * e ^ (5:ℕ) * s ^ (7:ℕ)) - 17 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 387 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 828 * e ^ (5:ℕ) * s * ν ^ (6:ℕ)
  - 8 * e ^ (4:ℕ) * s ^ (8:ℕ) + 133 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 1719 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 3090 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 216 * e ^ (4:ℕ) * ν ^ (8:ℕ) + 173 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 1532 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 2619 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 396 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) + 23 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 350 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 1689 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 2442 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 216 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  + 181 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) + 1549 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 2232 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) - 432 * e * s * ν ^ (10:ℕ) + 31 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 217 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 30 * s ^ (4:ℕ) * ν ^ (8:ℕ) - 648 * s ^ (2:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u1i2 (e s ν : ℝ) : ℝ :=
  8 * e ^ (4:ℕ) * s ^ (7:ℕ) + 17 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 387 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 828 * e ^ (4:ℕ) * s * ν ^ (6:ℕ)
  + 8 * e ^ (3:ℕ) * s ^ (8:ℕ) - 100 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 1580 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 2624 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 576 * e ^ (3:ℕ) * ν ^ (8:ℕ) - 151 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 1500 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 1385 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 2556 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) - 34 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 268 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 946 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 3052 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) + 144 * e * ν ^ (10:ℕ) + 39 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 535 * s ^ (5:ℕ) * ν ^ (6:ℕ) + 1072 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 144 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u1r0 (e s ν : ℝ) : ℝ :=
  -(78 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν) - 658 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 724 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 720 * e ^ (7:ℕ) * ν ^ (7:ℕ)
  - 204 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν - 1649 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 1481 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 2124 * e ^ (6:ℕ) * s * ν ^ (7:ℕ)
  - 174 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν - 1513 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 2451 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 536 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 144 * e ^ (5:ℕ) * ν ^ (9:ℕ) - 48 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  - 822 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 4204 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 5374 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 648 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  - 411 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 3470 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 5247 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 1036 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 576 * e ^ (3:ℕ) * ν ^ (11:ℕ) - 111 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 1134 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 3332 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 4217 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) - 1476 * e ^ (2:ℕ) * s * ν ^ (11:ℕ)
  - 237 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) - 2035 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 3454 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) - 1224 * e * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 63 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 516 * s ^ (7:ℕ) * ν ^ (7:ℕ) - 777 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 324 * s ^ (3:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u1r1 (e s ν : ℝ) : ℝ :=
  -(39 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν) - 329 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 362 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 360 * e ^ (5:ℕ) * ν ^ (7:ℕ)
  - 78 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν - 563 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 55 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 1836 * e ^ (4:ℕ) * s * ν ^ (7:ℕ)
  - 39 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν - 162 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 1091 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 3014 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 936 * e ^ (3:ℕ) * ν ^ (9:ℕ) + 33 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 440 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 1955 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 2412 * e ^ (2:ℕ) * s * ν ^ (9:ℕ) - 39 * e * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 123 * e * s ^ (6:ℕ) * ν ^ (5:ℕ) + 1420 * e * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 3376 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 576 * e * ν ^ (11:ℕ) + 111 * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 1003 * s ^ (5:ℕ) * ν ^ (7:ℕ) + 1900 * s ^ (3:ℕ) * ν ^ (9:ℕ) + 576 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u1r2 (e s ν : ℝ) : ℝ :=
  39 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν + 329 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 362 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 360 * e ^ (4:ℕ) * ν ^ (7:ℕ)
  + 68 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν + 508 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 424 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 2592 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  + 29 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν + 62 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 2185 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 4738 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 72 * e ^ (2:ℕ) * ν ^ (9:ℕ) - 130 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 1544 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) - 2494 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) + 648 * e * s * ν ^ (9:ℕ)
  - 13 * s ^ (8:ℕ) * ν ^ (3:ℕ) - 145 * s ^ (6:ℕ) * ν ^ (5:ℕ) + 12 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 576 * s ^ (2:ℕ) * ν ^ (9:ℕ)
/-- Real part of the numerator of `xD32_1`. -/
def qxD32_1R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD32u1r0 e s ν * w * β * k * V + pxD32u1r1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxD32u1r2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xD32_1`. -/
def qxD32_1I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD32u1i0 e s ν * w * β * k * V + pxD32u1i1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxD32u1i2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xD32_1`. -/
def qxD32_1D (_w c _e s ν : ℝ) : ℝ := 576 * c * ν ^ (5:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_1`. -/
@[tmio M, powerlib_domain] private theorem ixD32u1c0 (e s ν : ℝ) :
    ((fEN e ν) * pxD32u1i0 e s ν =
      -(pD3qnr0 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pD3qnr0, pr2r0, pxD32u1i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_1`. -/
@[tmio M, powerlib_domain] private theorem ixD32u1c1 (e s ν : ℝ) :
    ((fEN e ν) * pxD32u1i1 e s ν =
      -(pD3qnr1 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pD3qnr1, pr2r0, pxD32u1i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_1`. -/
@[tmio M, powerlib_domain] private theorem ixD32u1c2 (e s ν : ℝ) :
    ((fEN e ν) * pxD32u1i2 e s ν =
      -(pD3qnr2 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pD3qnr2, pr2r0, pxD32u1i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_1`. -/
@[tmio M, powerlib_domain] private theorem ixD32u1c3 (e s ν : ℝ) :
    ((fEN e ν) * pxD32u1r0 e s ν =
      pD3qni0 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pD3qni0, pr2r0, pxD32u1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_1`. -/
@[tmio M, powerlib_domain] private theorem ixD32u1c4 (e s ν : ℝ) :
    ((fEN e ν) * pxD32u1r1 e s ν =
      pD3qni1 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pD3qni1, pr2r0, pxD32u1r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_1`. -/
@[tmio M, powerlib_domain] private theorem ixD32u1c5 (e s ν : ℝ) :
    ((fEN e ν) * pxD32u1r2 e s ν =
      pD3qni2 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pD3qni2, pr2r0, pxD32u1r2]; poly_rfl
/-- The real part of the step `xD32_1`. -/
@[tmio M, powerlib_domain] private theorem axD32u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fEN e ν)) =
      qD3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qD3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD32u1c3_0 := ixD32u1c3 e s ν
  have hixD32u1c4_0 := ixD32u1c4 e s ν
  have hixD32u1c5_0 := ixD32u1c5 e s ν
  simp only [qD3qI, qD3qR, qr2I, qr2R, qxD32_1R]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixD32u1c3_0 + w ^ (2:ℕ) * c * α * k * V * hixD32u1c4_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD32u1c5_0
/-- The imaginary part of the step `xD32_1`. -/
@[tmio M, powerlib_domain] private theorem axD32u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fEN e ν)) =
      -(qD3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
      + qD3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD32u1c0_0 := ixD32u1c0 e s ν
  have hixD32u1c1_0 := ixD32u1c1 e s ν
  have hixD32u1c2_0 := ixD32u1c2 e s ν
  simp only [qD3qI, qD3qR, qr2I, qr2R, qxD32_1I]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixD32u1c0_0 + w ^ (2:ℕ) * c * α * k * V * hixD32u1c1_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD32u1c2_0
/-- The closed form of the step `xD32_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD32u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_D3q x_r2 : ℂ) (hX : X = (1:ℂ) * x_D3q * star x_r2) (h_D3q : x_D3q * ((qD3qD w c e s ν : ℝ) :
    ℂ) = ((qD3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) (h_r2 : x_r2 * ((qr2D w c e s ν : ℝ) : ℂ) = ((qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD32_1D w c e s ν : ℝ) : ℂ) = ((qxD32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fEN e ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fEN e ν) : ℝ) ≠ 0 := fEN_ne e hν
    exact_mod_cast h
  have hs_r2 := rep_star h_r2
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD32u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD32u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD32_1D w c e s ν * ((fEN e ν)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qD3qD w c e s ν * qr2D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qD3qD, qr2D, qxD32_1D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_D3q * star x_r2) * hD0 + ((1:ℂ) * star x_r2 * ((qr2D w c e s ν :
      ℝ) : ℂ)) * h_D3q + ((1:ℂ) * (((qD3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3qI w c
      e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * hs_r2 - hr - I * hi + ((-1:ℂ) * ((qD3qI w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u2i0 (e s ν : ℝ) : ℝ :=
  -(38 * e ^ (7:ℕ) * s ^ (9:ℕ)) + 850 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 7790 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 3662 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 17064 * e ^ (7:ℕ) * s * ν ^ (8:ℕ) - 76 * e ^ (6:ℕ) * s ^ (10:ℕ)
  + 2456 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 20182 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 3388 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 55086 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 6264 * e ^ (6:ℕ) * ν ^ (10:ℕ) - 38 * e ^ (5:ℕ) * s ^ (11:ℕ)
  + 2259 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 18583 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 13353 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 39401 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 29556 * e ^ (5:ℕ) * s * ν ^ (10:ℕ) + 541 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 9655 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 43727 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 18749 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 78504 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 21168 * e ^ (4:ℕ) * ν ^ (12:ℕ) - 112 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 5148 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 42188 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 27732 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 79900 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 43056 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) + 1610 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 13946 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 25312 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 4286 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 39078 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 14904 * e ^ (2:ℕ) * ν ^ (14:ℕ) - 74 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 2851 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) + 24455 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 22169 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) - 36837 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 30564 * e * s * ν ^ (14:ℕ) + 993 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 6747 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 1767 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 19647 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 15660 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u2i1 (e s ν : ℝ) : ℝ :=
  -(19 * e ^ (5:ℕ) * s ^ (9:ℕ)) + 425 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 3895 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 1831 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 8532 * e ^ (5:ℕ) * s * ν ^ (8:ℕ) - 19 * e ^ (4:ℕ) * s ^ (10:ℕ)
  + 1097 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 7423 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 6665 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 34572 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 864 * e ^ (4:ℕ) * ν ^ (10:ℕ) + 718 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 3214 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 14374 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 40126 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 9432 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  + 46 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 358 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 2350 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 22582 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 34608 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 864 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  + 737 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) + 2789 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 18269 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) - 41957 * e * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 900 * e * s * ν ^ (12:ℕ) + 65 * s ^ (10:ℕ) * ν ^ (4:ℕ) - 739 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 9773 * s ^ (6:ℕ) * ν ^ (8:ℕ) - 15917 * s ^ (4:ℕ) * ν ^ (10:ℕ) - 36 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u2i2 (e s ν : ℝ) : ℝ :=
  19 * e ^ (4:ℕ) * s ^ (9:ℕ) - 425 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 3895 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 1831 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 8532 * e ^ (4:ℕ) * s * ν ^ (8:ℕ) + 9 * e ^ (3:ℕ) * s ^ (10:ℕ)
  - 591 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 3771 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 5859 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 21774 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 1080 * e ^ (3:ℕ) * ν ^ (10:ℕ) - 91 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 361 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 3043 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 10261 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 6948 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 9 * e * s ^ (10:ℕ) * ν ^ (2:ℕ) - 591 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 3771 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) + 5859 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 21774 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 1080 * e * ν ^ (12:ℕ) - 110 * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 64 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 6938 * s ^ (5:ℕ) * ν ^ (8:ℕ) + 12092 * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 1584 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u2r0 (e s ν : ℝ) : ℝ :=
  -(344 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν) - 1012 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 10384 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 20124 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 4752 * e ^ (7:ℕ) * ν ^ (9:ℕ) - 787 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν
  - 935 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 35159 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 64215 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 5652 * e ^ (6:ℕ) * s * ν ^ (9:ℕ)
  - 542 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν + 322 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 35132 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 81746 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 39054 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 1512 * e ^ (5:ℕ) * ν ^ (11:ℕ)
  - 99 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν - 905 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 8255 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) + 83485 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 139080 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 23184 * e ^ (4:ℕ) * s * ν ^ (11:ℕ)
  - 1384 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) - 328 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 74896 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 163960 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 65064 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 2592 * e ^ (3:ℕ) * ν ^ (13:ℕ)
  - 234 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 1067 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 26887 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 85889 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 95403 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 28188 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  - 842 * e * s ^ (10:ℕ) * ν ^ (5:ℕ) - 994 * e * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 38752 * e * s ^ (6:ℕ) * ν ^ (9:ℕ) + 92598 * e * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 46134 * e * s ^ (2:ℕ) * ν ^ (13:ℕ) - 648 * e * ν ^ (15:ℕ) - 135 * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 1185 * s ^ (9:ℕ) * ν ^ (7:ℕ) + 17697 * s ^ (7:ℕ) * ν ^ (9:ℕ) + 37563 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  + 20538 * s ^ (3:ℕ) * ν ^ (13:ℕ) - 648 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u2r1 (e s ν : ℝ) : ℝ :=
  -(172 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν) - 506 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 5192 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 10062 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 2376 * e ^ (5:ℕ) * ν ^ (9:ℕ) - 256 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  + 658 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 18860 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 27810 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 10872 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  - 84 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν + 1492 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 16184 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 19636 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 14412 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 5616 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  + 244 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 3680 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 15556 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 11832 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 14112 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) - 84 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 1664 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 16690 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 14444 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) - 24474 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) - 3240 * e * ν ^ (13:ℕ)
  + 500 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 3022 * s ^ (7:ℕ) * ν ^ (7:ℕ) - 3304 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 15978 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 3240 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32u2r2 (e s ν : ℝ) : ℝ :=
  172 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν + 506 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 5192 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 10062 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 2376 * e ^ (4:ℕ) * ν ^ (9:ℕ) + 129 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 489 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 10833 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 13923 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 10116 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  + 9 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν - 247 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 2759 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 4525 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 1650 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 3672 * e ^ (2:ℕ) * ν ^ (11:ℕ)
  + 129 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) - 489 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 10833 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) - 13923 * e * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 10116 * e * s * ν ^ (11:ℕ) + 9 * s ^ (10:ℕ) * ν ^ (3:ℕ) - 419 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 3265 * s ^ (6:ℕ) * ν ^ (7:ℕ) + 667 * s ^ (4:ℕ) * ν ^ (9:ℕ) + 11712 * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 1296 * ν ^ (13:ℕ)
/-- Real part of the numerator of `xD32_2`. -/
def qxD32_2R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD32u2r0 e s ν * w * β * k * V + pxD32u2r1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxD32u2r2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xD32_2`. -/
def qxD32_2I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD32u2i0 e s ν * w * β * k * V + pxD32u2i1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxD32u2i2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xD32_2`. -/
def qxD32_2D (_w c _e s ν : ℝ) : ℝ := 144 * c * ν ^ (3:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_2`. -/
@[tmio M, powerlib_domain] private theorem ixD32u2c0 (e s ν : ℝ) :
    ((fES e s) * pxD32u2i0 e s ν =
      pD3yi0 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD3yi0, pr2r0, pxD32u2i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_2`. -/
@[tmio M, powerlib_domain] private theorem ixD32u2c1 (e s ν : ℝ) :
    ((fES e s) * pxD32u2i1 e s ν =
      pD3yi1 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD3yi1, pr2r0, pxD32u2i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_2`. -/
@[tmio M, powerlib_domain] private theorem ixD32u2c2 (e s ν : ℝ) :
    ((fES e s) * pxD32u2i2 e s ν =
      pD3yi2 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD3yi2, pr2r0, pxD32u2i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_2`. -/
@[tmio M, powerlib_domain] private theorem ixD32u2c3 (e s ν : ℝ) :
    ((fES e s) * pxD32u2r0 e s ν =
      pD3yr0 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD3yr0, pr2r0, pxD32u2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_2`. -/
@[tmio M, powerlib_domain] private theorem ixD32u2c4 (e s ν : ℝ) :
    ((fES e s) * pxD32u2r1 e s ν =
      pD3yr1 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD3yr1, pr2r0, pxD32u2r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32_2`. -/
@[tmio M, powerlib_domain] private theorem ixD32u2c5 (e s ν : ℝ) :
    ((fES e s) * pxD32u2r2 e s ν =
      pD3yr2 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD3yr2, pr2r0, pxD32u2r2]; poly_rfl
/-- The real part of the step `xD32_2`. -/
@[tmio M, powerlib_domain] private theorem axD32u2r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD32_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qD3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qD3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD32u2c3_0 := ixD32u2c3 e s ν
  have hixD32u2c4_0 := ixD32u2c4 e s ν
  have hixD32u2c5_0 := ixD32u2c5 e s ν
  simp only [qD3yI, qD3yR, qp2I, qp2R, qxD32_2R]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixD32u2c3_0 + w ^ (2:ℕ) * c * α * k * V * hixD32u2c4_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD32u2c5_0
/-- The imaginary part of the step `xD32_2`. -/
@[tmio M, powerlib_domain] private theorem axD32u2i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD32_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qD3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qD3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD32u2c0_0 := ixD32u2c0 e s ν
  have hixD32u2c1_0 := ixD32u2c1 e s ν
  have hixD32u2c2_0 := ixD32u2c2 e s ν
  simp only [qD3yI, qD3yR, qp2I, qp2R, qxD32_2I]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixD32u2c0_0 + w ^ (2:ℕ) * c * α * k * V * hixD32u2c1_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD32u2c2_0
/-- The closed form of the step `xD32_2` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD32u2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hes : e + s ≠ 0)
    (X x_D3y x_p2 : ℂ) (hX : X = (1:ℂ) * x_D3y * x_p2) (h_D3y : x_D3y * ((qD3yD w c e s ν : ℝ) : ℂ)
    = ((qD3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_p2 : x_p2 * ((qp2D w c e s ν : ℝ) : ℂ) = ((qp2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) + ((qp2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD32_2D w c e s ν : ℝ) : ℂ) = ((qxD32_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD32_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fES e s : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fES e s) : ℝ) ≠ 0 := fES_ne hes
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD32u2r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD32u2i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD32_2D w c e s ν * ((fES e s)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qD3yD w c e s ν * qp2D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qD3yD, qp2D, qxD32_2D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_D3y * x_p2) * hD0 + ((1:ℂ) * x_p2 * ((qp2D w c e s ν : ℝ) : ℂ)) *
      h_D3y + ((1:ℂ) * (((qD3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD3yI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_p2 - hr - I * hi + ((1:ℂ) * ((qD3yI w c e s ν α β γ α₂ β₂
      γ₂ α₃ k V : ℝ) : ℂ) * ((qp2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) * Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32i0 (e s ν : ℝ) : ℝ :=
  10 * e ^ (7:ℕ) * s ^ (9:ℕ) - 452 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 2950 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 2696 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 12096 * e ^ (7:ℕ) * s * ν ^ (8:ℕ) + 20 * e ^ (6:ℕ) * s ^ (10:ℕ)
  - 1255 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 7850 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 8305 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 34320 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 2160 * e ^ (6:ℕ) * ν ^ (10:ℕ) + 10 * e ^ (5:ℕ) * s ^ (11:ℕ)
  - 1116 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 7685 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 1158 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 29353 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 18180 * e ^ (5:ℕ) * s * ν ^ (10:ℕ) - 284 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 4652 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 17368 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 8756 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 55020 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 12528 * e ^ (4:ℕ) * ν ^ (12:ℕ) + 29 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 2619 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 17611 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 3495 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 58994 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 26712 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) - 733 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 5758 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 6149 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 16012 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 30960 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 10368 * e ^ (2:ℕ) * ν ^ (14:ℕ) + 19 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 1493 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) - 10378 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 613 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) + 32337 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 20628 * e * s * ν ^ (14:ℕ) - 429 * s ^ (10:ℕ) * ν ^ (6:ℕ) - 2361 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 3369 * s ^ (6:ℕ) * ν ^ (10:ℕ) + 15561 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 10260 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32i1 (e s ν : ℝ) : ℝ :=
  5 * e ^ (5:ℕ) * s ^ (9:ℕ) - 226 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 1475 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 1348 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 6048 * e ^ (5:ℕ) * s * ν ^ (8:ℕ) + 5 * e ^ (4:ℕ) * s ^ (10:ℕ)
  - 508 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 2537 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 7486 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 18366 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 1512 * e ^ (4:ℕ) * ν ^ (10:ℕ) - 305 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 905 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 9077 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 19361 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 2772 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  - 23 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) - 125 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 1877 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) + 13181 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 16602 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 1512 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  - 310 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) - 679 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 10552 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) + 18013 * e * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 3276 * e * s * ν ^ (12:ℕ) - 28 * s ^ (10:ℕ) * ν ^ (4:ℕ) + 383 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 4414 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 5695 * s ^ (4:ℕ) * ν ^ (10:ℕ) - 1764 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32i2 (e s ν : ℝ) : ℝ :=
  -(5 * e ^ (4:ℕ) * s ^ (9:ℕ)) + 226 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 1475 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 1348 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 6048 * e ^ (4:ℕ) * s * ν ^ (8:ℕ) - 5 * e ^ (3:ℕ) * s ^ (10:ℕ)
  + 295 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 2363 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 1877 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 3858 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 3672 * e ^ (3:ℕ) * ν ^ (10:ℕ) + 62 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 596 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 2158 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 8248 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 13536 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  - 47 * e * s ^ (10:ℕ) * ν ^ (2:ℕ) - 251 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 3377 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) + 30287 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 46794 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 7560 * e * ν ^ (12:ℕ) + 265 * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 4204 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 21221 * s ^ (5:ℕ) * ν ^ (8:ℕ) + 24986 * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 9576 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32r0 (e s ν : ℝ) : ℝ :=
  118 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν - 196 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 7082 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 9360 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 4320 * e ^ (7:ℕ) * ν ^ (9:ℕ) + 281 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν
  - 950 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 20887 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 28440 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 8496 * e ^ (6:ℕ) * s * ν ^ (9:ℕ)
  + 208 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν - 971 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 19564 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 38479 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 12966 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 3672 * e ^ (5:ℕ) * ν ^ (11:ℕ)
  + 45 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν + 205 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 6787 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 48929 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 69126 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) - 6408 * e ^ (4:ℕ) * s * ν ^ (11:ℕ)
  + 521 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) - 2077 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 43577 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 79127 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 21732 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 2592 * e ^ (3:ℕ) * ν ^ (13:ℕ)
  + 99 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 790 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 14321 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 42868 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 44556 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 11664 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  + 313 * e * s ^ (10:ℕ) * ν ^ (5:ℕ) - 988 * e * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 24209 * e * s ^ (6:ℕ) * ν ^ (9:ℕ) - 47730 * e * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 18126 * e * s ^ (2:ℕ) * ν ^ (13:ℕ) + 3240 * e * ν ^ (15:ℕ) + 54 * s ^ (11:ℕ) * ν ^ (5:ℕ)
  - 714 * s ^ (9:ℕ) * ν ^ (7:ℕ) - 8484 * s ^ (7:ℕ) * ν ^ (9:ℕ) - 14826 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 3870 * s ^ (3:ℕ) * ν ^ (13:ℕ) + 3240 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32r1 (e s ν : ℝ) : ℝ :=
  59 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν - 98 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 3541 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 4680 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 2160 * e ^ (5:ℕ) * ν ^ (9:ℕ) + 92 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  - 707 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 9430 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 9027 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 9972 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  + 33 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν - 773 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 7147 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 5291 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 10770 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 2808 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  - 131 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 1867 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 6833 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 1389 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 10620 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 33 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 832 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) - 7049 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 1750 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) + 15450 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 648 * e * ν ^ (13:ℕ)
  - 223 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 1160 * s ^ (7:ℕ) * ν ^ (7:ℕ) + 2597 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 7638 * s ^ (3:ℕ) * ν ^ (11:ℕ) + 648 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD32r2 (e s ν : ℝ) : ℝ :=
  -(59 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν) + 98 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 3541 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 4680 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 2160 * e ^ (4:ℕ) * ν ^ (9:ℕ) - 71 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  + 47 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 4375 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 10053 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 5796 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 12 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν - 58 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 104 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 2098 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 2040 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 6912 * e ^ (2:ℕ) * ν ^ (11:ℕ)
  - 269 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) - 3787 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 16163 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) - 5337 * e * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 34956 * e * s * ν ^ (11:ℕ) - 54 * s ^ (10:ℕ) * ν ^ (3:ℕ) - 545 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 812 * s ^ (6:ℕ) * ν ^ (7:ℕ) + 22771 * s ^ (4:ℕ) * ν ^ (9:ℕ) + 43932 * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 5184 * ν ^ (13:ℕ)
/-- Real part of the numerator of `xD32`. -/
def qxD32R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD32r0 e s ν * w * β * k * V + pxD32r1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxD32r2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xD32`. -/
def qxD32I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD32i0 e s ν * w * β * k * V + pxD32i1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxD32i2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xD32`. -/
def qxD32D (_w c _e s ν : ℝ) : ℝ := 576 * c * ν ^ (5:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32`. -/
@[tmio M, powerlib_domain] private theorem ixD32c0 (e s ν : ℝ) :
    ((fS1 s ν) * pxD32i0 e s ν =
      (fS9 s ν) * pxD32u0i0 e s ν + (fS1 s ν) * (fS9 s ν) * pxD32u1i0 e s ν
      + 4 * ν ^ (2:ℕ) * pxD32u2i0 e s ν) := by
  simp only [fS1, fS9, pxD32i0, pxD32u0i0, pxD32u1i0, pxD32u2i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32`. -/
@[tmio M, powerlib_domain] private theorem ixD32c1 (e s ν : ℝ) :
    ((fS1 s ν) * pxD32i1 e s ν =
      (fS9 s ν) * pxD32u0i1 e s ν + (fS1 s ν) * (fS9 s ν) * pxD32u1i1 e s ν
      + 4 * ν ^ (2:ℕ) * pxD32u2i1 e s ν) := by
  simp only [fS1, fS9, pxD32i1, pxD32u0i1, pxD32u1i1, pxD32u2i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32`. -/
@[tmio M, powerlib_domain] private theorem ixD32c2 (e s ν : ℝ) :
    ((fS1 s ν) * pxD32i2 e s ν =
      (fS9 s ν) * pxD32u0i2 e s ν + (fS1 s ν) * (fS9 s ν) * pxD32u1i2 e s ν
      + 4 * ν ^ (2:ℕ) * pxD32u2i2 e s ν) := by
  simp only [fS1, fS9, pxD32i2, pxD32u0i2, pxD32u1i2, pxD32u2i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32`. -/
@[tmio M, powerlib_domain] private theorem ixD32c3 (e s ν : ℝ) :
    ((fS1 s ν) * pxD32r0 e s ν =
      (fS9 s ν) * pxD32u0r0 e s ν + (fS1 s ν) * (fS9 s ν) * pxD32u1r0 e s ν
      + 4 * ν ^ (2:ℕ) * pxD32u2r0 e s ν) := by
  simp only [fS1, fS9, pxD32r0, pxD32u0r0, pxD32u1r0, pxD32u2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32`. -/
@[tmio M, powerlib_domain] private theorem ixD32c4 (e s ν : ℝ) :
    ((fS1 s ν) * pxD32r1 e s ν =
      (fS9 s ν) * pxD32u0r1 e s ν + (fS1 s ν) * (fS9 s ν) * pxD32u1r1 e s ν
      + 4 * ν ^ (2:ℕ) * pxD32u2r1 e s ν) := by
  simp only [fS1, fS9, pxD32r1, pxD32u0r1, pxD32u1r1, pxD32u2r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD32`. -/
@[tmio M, powerlib_domain] private theorem ixD32c5 (e s ν : ℝ) :
    ((fS1 s ν) * pxD32r2 e s ν =
      (fS9 s ν) * pxD32u0r2 e s ν + (fS1 s ν) * (fS9 s ν) * pxD32u1r2 e s ν
      + 4 * ν ^ (2:ℕ) * pxD32u2r2 e s ν) := by
  simp only [fS1, fS9, pxD32r2, pxD32u0r2, pxD32u1r2, pxD32u2r2]; poly_rfl
/-- The real part of the step `xD32`. -/
@[tmio M, powerlib_domain] private theorem axD32r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν)) =
      (fS9 s ν) * qxD32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + (fS1 s ν) * (fS9 s ν) * qxD32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 4 * ν ^ (2:ℕ) * qxD32_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD32c3_0 := ixD32c3 e s ν
  have hixD32c4_0 := ixD32c4 e s ν
  have hixD32c5_0 := ixD32c5 e s ν
  simp only [qxD32R, qxD32_0R, qxD32_1R, qxD32_2R]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixD32c3_0 + w ^ (2:ℕ) * c * α * k * V * hixD32c4_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD32c5_0
/-- The imaginary part of the step `xD32`. -/
@[tmio M, powerlib_domain] private theorem axD32i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν)) =
      (fS9 s ν) * qxD32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + (fS1 s ν) * (fS9 s ν) * qxD32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 4 * ν ^ (2:ℕ) * qxD32_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD32c0_0 := ixD32c0 e s ν
  have hixD32c1_0 := ixD32c1 e s ν
  have hixD32c2_0 := ixD32c2 e s ν
  simp only [qxD32I, qxD32_0I, qxD32_1I, qxD32_2I]
  linear_combination (norm := poly_rfl)
      w * β * k * V * hixD32c0_0 + w ^ (2:ℕ) * c * α * k * V * hixD32c1_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixD32c2_0
/-- The closed form of the step `xD32` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD32 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_xD32_0 x_xD32_1 x_xD32_2 : ℂ) (hX : X = (1:ℂ) * x_xD32_0 + (1:ℂ) * x_xD32_1 + (1:ℂ) *
    x_xD32_2) (h_xD32_0 : x_xD32_0 * ((qxD32_0D w c e s ν : ℝ) : ℂ) = ((qxD32_0R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxD32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xD32_1 :
    x_xD32_1 * ((qxD32_1D w c e s ν : ℝ) : ℂ) = ((qxD32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    ℂ) + ((qxD32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xD32_2 : x_xD32_2 *
    ((qxD32_2D w c e s ν : ℝ) : ℂ) = ((qxD32_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qxD32_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD32D w c e s ν : ℝ) : ℂ) = ((qxD32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fS1 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fS1 s ν) : ℝ) ≠ 0 := fS1_ne s hν
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD32r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD32i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD32D w c e s ν * ((fS1 s ν)) : ℝ) : ℂ) = (((1:ℝ) * (fS9 s ν) * qxD32_0D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qxD32D, qxD32_0D]; poly_rfl)
  push_cast at hD0
  have hD1 : ((qxD32D w c e s ν * ((fS1 s ν)) : ℝ) : ℂ) = (((1:ℝ) * (fS1 s ν) * (fS9 s ν) *
      qxD32_1D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qxD32D, qxD32_1D]; poly_rfl)
  push_cast at hD1
  have hD2 : ((qxD32D w c e s ν * ((fS1 s ν)) : ℝ) : ℂ) = (((4:ℝ) * ν ^ (2:ℕ) * qxD32_2D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qxD32D, qxD32_2D]; poly_rfl)
  push_cast at hD2
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_xD32_0) * hD0 + ((1:ℂ) * ((fS9 s ν : ℝ) : ℂ)) * h_xD32_0 + ((1:ℂ) *
      x_xD32_1) * hD1 + ((1:ℂ) * ((fS1 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ)) * h_xD32_1 + ((1:ℂ) *
      x_xD32_2) * hD2 + ((4:ℂ) * ((ν : ℝ) : ℂ) ^ (2:ℕ)) * h_xD32_2 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u0i0 (e s ν : ℝ) : ℝ :=
  -(368 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν) - 10144 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 42176 * e ^ (7:ℕ) * s * ν ^ (5:ℕ) - 100 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν
  - 7844 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) - 63280 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 87936 * e ^ (6:ℕ) * ν ^ (7:ℕ) + 904 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν
  + 19240 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) + 85796 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  + 59360 * e ^ (5:ℕ) * s * ν ^ (7:ℕ) + 636 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν
  + 18181 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ) + 132137 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 297148 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ) + 190656 * e ^ (4:ℕ) * ν ^ (9:ℕ)
  + 734 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 14114 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 72928 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 67648 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 507 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 9205 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 47102 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 102712 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 23808 * e ^ (2:ℕ) * ν ^ (11:ℕ) - 170 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 5494 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) - 23012 * e * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 33888 * e * s * ν ^ (11:ℕ) - 63 * s ^ (8:ℕ) * ν ^ (5:ℕ) - 486 * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 5643 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 31140 * s ^ (2:ℕ) * ν ^ (11:ℕ) - 25920 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u0i1 (e s ν : ℝ) : ℝ :=
  -(540 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)) - 9900 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 20880 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ) - 11520 * e ^ (4:ℕ) * ν ^ (9:ℕ)
  - 720 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 12240 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 11520 * e ^ (3:ℕ) * s * ν ^ (9:ℕ) + 540 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 11880 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 58140 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 104400 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 57600 * e ^ (2:ℕ) * ν ^ (11:ℕ)
  + 720 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) + 14400 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 48240 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) + 34560 * e * s * ν ^ (11:ℕ) - 180 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 4140 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 22680 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 41760 * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 23040 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u0i2 (e s ν : ℝ) : ℝ :=
  -(368 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν) - 10144 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 42176 * e ^ (5:ℕ) * s * ν ^ (5:ℕ) + 176 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν
  - 768 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) - 33888 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 65344 * e ^ (4:ℕ) * ν ^ (7:ℕ) + 544 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν
  + 12844 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) + 61412 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  + 32912 * e ^ (3:ℕ) * s * ν ^ (7:ℕ) + 1918 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 30046 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 91496 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 47168 * e ^ (2:ℕ) * ν ^ (9:ℕ) - 320 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 2340 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) + 11940 * e * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 30160 * e * s * ν ^ (9:ℕ) - 418 * s ^ (6:ℕ) * ν ^ (5:ℕ) - 4178 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 4216 * s ^ (2:ℕ) * ν ^ (9:ℕ) + 15744 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u0i3 (e s ν : ℝ) : ℝ :=
  -(180 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)) - 3300 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 6960 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ) - 3840 * e ^ (2:ℕ) * ν ^ (9:ℕ)
  + 120 * e * s ^ (7:ℕ) * ν ^ (3:ℕ) + 2040 * e * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 1920 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) + 180 * s ^ (6:ℕ) * ν ^ (5:ℕ) + 3300 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 6960 * s ^ (2:ℕ) * ν ^ (9:ℕ) + 3840 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u0i4 (e s ν : ℝ) : ℝ :=
  368 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν + 10144 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  + 42176 * e ^ (4:ℕ) * s * ν ^ (5:ℕ) - 32 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν
  + 2064 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) + 26976 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 57280 * e ^ (3:ℕ) * ν ^ (7:ℕ) - 400 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν
  - 9028 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) - 41684 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 65456 * e ^ (2:ℕ) * s * ν ^ (7:ℕ) - 992 * e * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 13832 * e * s ^ (4:ℕ) * ν ^ (5:ℕ) - 46624 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) - 49984 * e * ν ^ (9:ℕ)
  + 142 * s ^ (7:ℕ) * ν ^ (3:ℕ) + 1690 * s ^ (5:ℕ) * ν ^ (5:ℕ) + 7460 * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 10288 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u0i6 (e s ν : ℝ) : ℝ :=
  -(92 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν) - 2536 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 10544 * e ^ (3:ℕ) * s * ν ^ (5:ℕ) + 113 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν
  + 1577 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) - 1124 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 10688 * e ^ (2:ℕ) * ν ^ (7:ℕ) + 556 * e * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 5888 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) - 2768 * e * s * ν ^ (7:ℕ) - 31 * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 281 * s ^ (4:ℕ) * ν ^ (5:ℕ) + 5788 * s ^ (2:ℕ) * ν ^ (7:ℕ) - 2624 * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u0i7 (e s ν : ℝ) : ℝ :=
  184 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν + 5072 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  + 21088 * e ^ (2:ℕ) * s * ν ^ (5:ℕ) - 154 * e * s ^ (6:ℕ) * ν - 2506 * e * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 1208 * e * s ^ (2:ℕ) * ν ^ (5:ℕ) + 17344 * e * ν ^ (7:ℕ) - 324 * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 4212 * s ^ (3:ℕ) * ν ^ (5:ℕ) - 3888 * s * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u0i8 (e s ν : ℝ) : ℝ :=
  -(92 * e * s ^ (5:ℕ) * ν) - 2536 * e * s ^ (3:ℕ) * ν ^ (3:ℕ) - 10544 * e * s * ν ^ (5:ℕ)
  + 41 * s ^ (6:ℕ) * ν + 929 * s ^ (4:ℕ) * ν ^ (3:ℕ) + 2332 * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 6656 * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u0r0 (e s ν : ℝ) : ℝ :=
  -(164 * e ^ (7:ℕ) * s ^ (6:ℕ)) - 3716 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 9328 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 26624 * e ^ (7:ℕ) * ν ^ (6:ℕ)
  - 328 * e ^ (6:ℕ) * s ^ (7:ℕ) - 9184 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 57512 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 81056 * e ^ (6:ℕ) * s * ν ^ (6:ℕ)
  - 164 * e ^ (5:ℕ) * s ^ (8:ℕ) - 5817 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 63293 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 228108 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 162368 * e ^ (5:ℕ) * ν ^ (8:ℕ) + 562 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 5482 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 940 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 2240 * e ^ (4:ℕ) * s * ν ^ (8:ℕ) + 911 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 21225 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 128750 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 242616 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 126080 * e ^ (3:ℕ) * ν ^ (10:ℕ)
  + 1034 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 13046 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 41560 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 70048 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  - 5 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) - 122 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 6887 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) + 29396 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 38592 * e * ν ^ (12:ℕ)
  + 144 * s ^ (7:ℕ) * ν ^ (6:ℕ) - 1620 * s ^ (5:ℕ) * ν ^ (8:ℕ) - 15012 * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 13248 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u0r1 (e s ν : ℝ) : ℝ :=
  -(180 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)) - 3060 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 2880 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 180 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 4680 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 32580 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 62640 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 34560 * e ^ (3:ℕ) * ν ^ (10:ℕ)
  - 720 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 14400 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 48240 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 34560 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 540 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) + 11880 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 58140 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) + 104400 * e * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 57600 * e * ν ^ (12:ℕ) + 180 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 3780 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 15120 * s ^ (3:ℕ) * ν ^ (10:ℕ) + 11520 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u0r2 (e s ν : ℝ) : ℝ :=
  -(164 * e ^ (5:ℕ) * s ^ (6:ℕ)) - 3716 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 9328 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 26624 * e ^ (5:ℕ) * ν ^ (6:ℕ)
  - 164 * e ^ (4:ℕ) * s ^ (7:ℕ) - 5424 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 42252 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 69392 * e ^ (4:ℕ) * s * ν ^ (6:ℕ)
  - 814 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ) - 21518 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 113128 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) - 76224 * e ^ (3:ℕ) * ν ^ (8:ℕ)
  + 648 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 10508 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 27004 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 944 * e ^ (2:ℕ) * s * ν ^ (8:ℕ)
  + 1510 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 17190 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 25800 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 6080 * e * ν ^ (10:ℕ) - 52 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 380 * s ^ (5:ℕ) * ν ^ (6:ℕ) + 9640 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 25408 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u0r3 (e s ν : ℝ) : ℝ :=
  -(60 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)) - 1020 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 960 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 360 * e * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 6600 * e * s ^ (4:ℕ) * ν ^ (6:ℕ) - 13920 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 7680 * e * ν ^ (10:ℕ)
  + 60 * s ^ (7:ℕ) * ν ^ (4:ℕ) + 1020 * s ^ (5:ℕ) * ν ^ (6:ℕ) + 960 * s ^ (3:ℕ) * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u0r4 (e s ν : ℝ) : ℝ :=
  164 * e ^ (4:ℕ) * s ^ (6:ℕ) + 3716 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  + 9328 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) - 26624 * e ^ (4:ℕ) * ν ^ (6:ℕ)
  + 164 * e ^ (3:ℕ) * s ^ (7:ℕ) + 4776 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 33828 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 61616 * e ^ (3:ℕ) * s * ν ^ (6:ℕ)
  + 616 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ) + 14264 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 57472 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) + 76224 * e ^ (2:ℕ) * ν ^ (8:ℕ)
  - 378 * e * s ^ (7:ℕ) * ν ^ (2:ℕ) - 6310 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 25460 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 35728 * e * s * ν ^ (8:ℕ) - 508 * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 5348 * s ^ (4:ℕ) * ν ^ (6:ℕ) - 25456 * s ^ (2:ℕ) * ν ^ (8:ℕ) - 4416 * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u0r6 (e s ν : ℝ) : ℝ :=
  -(41 * e ^ (3:ℕ) * s ^ (6:ℕ)) - 929 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 2332 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 6656 * e ^ (3:ℕ) * ν ^ (6:ℕ)
  - 416 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ) - 6748 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ)
  - 14432 * e ^ (2:ℕ) * s * ν ^ (6:ℕ) + 103 * e * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 367 * e * s ^ (4:ℕ) * ν ^ (4:ℕ) - 9244 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) - 1408 * e * ν ^ (8:ℕ)
  + 232 * s ^ (5:ℕ) * ν ^ (4:ℕ) + 1676 * s ^ (3:ℕ) * ν ^ (6:ℕ) - 6656 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u0r7 (e s ν : ℝ) : ℝ :=
  82 * e ^ (2:ℕ) * s ^ (6:ℕ) + 1858 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  + 4664 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) - 13312 * e ^ (2:ℕ) * ν ^ (6:ℕ)
  + 508 * e * s ^ (5:ℕ) * ν ^ (2:ℕ) + 9284 * e * s ^ (3:ℕ) * ν ^ (4:ℕ) + 24976 * e * s * ν ^ (6:ℕ)
  - 72 * s ^ (6:ℕ) * ν ^ (2:ℕ) - 648 * s ^ (4:ℕ) * ν ^ (4:ℕ) + 3456 * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 4032 * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u0r8 (e s ν : ℝ) : ℝ :=
  -(41 * e * s ^ (6:ℕ)) - 929 * e * s ^ (4:ℕ) * ν ^ (2:ℕ) - 2332 * e * s ^ (2:ℕ) * ν ^ (4:ℕ)
  + 6656 * e * ν ^ (6:ℕ) - 92 * s ^ (5:ℕ) * ν ^ (2:ℕ) - 2536 * s ^ (3:ℕ) * ν ^ (4:ℕ)
  - 10544 * s * ν ^ (6:ℕ)
/-- Real part of the numerator of `xDm30_0`. -/
def qxDm30_0R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm30u0r0 e s ν * w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm30u0r1 e s ν * w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm30u0r2 e s ν * w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm30u0r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm30u0r4 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  - pDm3pni3 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm30u0r6 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm30u0r7 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm30u0r8 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xDm30_0`. -/
def qxDm30_0I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm30u0i0 e s ν * w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm30u0i1 e s ν * w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm30u0i2 e s ν * w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm30u0i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm30u0i4 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3pnr3 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm30u0i6 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm30u0i7 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm30u0i8 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xDm30_0`. -/
def qxDm30_0D (_w _c _e s ν : ℝ) : ℝ := 34560 * ν ^ (8:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c0 (e s ν : ℝ) :
    (pxDm30u0i0 e s ν =
      pDm3pnr0 e s ν * pr0r0 e s ν + pDm3pni0 e s ν * pu1r0 e s ν) := by
  simp only [pDm3pni0, pDm3pnr0, pr0r0, pu1r0, pxDm30u0i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c1 (e s ν : ℝ) :
    (pxDm30u0i1 e s ν =
      pDm3pnr1 e s ν * pr0r0 e s ν + pDm3pni1 e s ν * pu1r0 e s ν) := by
  simp only [pDm3pni1, pDm3pnr1, pr0r0, pu1r0, pxDm30u0i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c2 (e s ν : ℝ) :
    (pxDm30u0i2 e s ν =
      pDm3pnr2 e s ν * pr0r0 e s ν + pDm3pni2 e s ν * pu1r0 e s ν) := by
  simp only [pDm3pni2, pDm3pnr2, pr0r0, pu1r0, pxDm30u0i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c3 (e s ν : ℝ) :
    (pxDm30u0i3 e s ν =
      pDm3pnr3 e s ν * pr0r0 e s ν + pDm3pni3 e s ν * pu1r0 e s ν) := by
  simp only [pDm3pni3, pDm3pnr3, pr0r0, pu1r0, pxDm30u0i3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c4 (e s ν : ℝ) :
    (pxDm30u0i4 e s ν =
      pDm3pnr4 e s ν * pr0r0 e s ν + pDm3pni4 e s ν * pu1r0 e s ν) := by
  simp only [pDm3pni4, pDm3pnr4, pr0r0, pu1r0, pxDm30u0i4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c5 (e s ν : ℝ) :
    (pDm3pnr3 e s ν =
      pDm3pnr5 e s ν * pr0r0 e s ν + pDm3pni5 e s ν * pu1r0 e s ν) := by
  simp only [pDm3pni5, pDm3pnr3, pDm3pnr5, pr0r0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c6 (e s ν : ℝ) :
    (pxDm30u0i6 e s ν =
      pDm3pnr6 e s ν * pr0r0 e s ν + pDm3pni6 e s ν * pu1r0 e s ν) := by
  simp only [pDm3pni6, pDm3pnr6, pr0r0, pu1r0, pxDm30u0i6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c7 (e s ν : ℝ) :
    (pxDm30u0i7 e s ν =
      pDm3pnr7 e s ν * pr0r0 e s ν + pDm3pni7 e s ν * pu1r0 e s ν) := by
  simp only [pDm3pni7, pDm3pnr7, pr0r0, pu1r0, pxDm30u0i7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c8 (e s ν : ℝ) :
    (pxDm30u0i8 e s ν =
      pDm3pnr8 e s ν * pr0r0 e s ν + pDm3pni8 e s ν * pu1r0 e s ν) := by
  simp only [pDm3pni8, pDm3pnr8, pr0r0, pu1r0, pxDm30u0i8]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c9 (e s ν : ℝ) :
    (pxDm30u0r0 e s ν =
      pDm3pnr0 e s ν * pu1r0 e s ν - pDm3pni0 e s ν * pr0r0 e s ν) := by
  simp only [pDm3pni0, pDm3pnr0, pr0r0, pu1r0, pxDm30u0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c10 (e s ν : ℝ) :
    (pxDm30u0r1 e s ν =
      pDm3pnr1 e s ν * pu1r0 e s ν - pDm3pni1 e s ν * pr0r0 e s ν) := by
  simp only [pDm3pni1, pDm3pnr1, pr0r0, pu1r0, pxDm30u0r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c11 (e s ν : ℝ) :
    (pxDm30u0r2 e s ν =
      pDm3pnr2 e s ν * pu1r0 e s ν - pDm3pni2 e s ν * pr0r0 e s ν) := by
  simp only [pDm3pni2, pDm3pnr2, pr0r0, pu1r0, pxDm30u0r2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c12 (e s ν : ℝ) :
    (pxDm30u0r3 e s ν =
      pDm3pnr3 e s ν * pu1r0 e s ν - pDm3pni3 e s ν * pr0r0 e s ν) := by
  simp only [pDm3pni3, pDm3pnr3, pr0r0, pu1r0, pxDm30u0r3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c13 (e s ν : ℝ) :
    (pxDm30u0r4 e s ν =
      pDm3pnr4 e s ν * pu1r0 e s ν - pDm3pni4 e s ν * pr0r0 e s ν) := by
  simp only [pDm3pni4, pDm3pnr4, pr0r0, pu1r0, pxDm30u0r4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c14 (e s ν : ℝ) :
    (-(pDm3pni3 e s ν) =
      pDm3pnr5 e s ν * pu1r0 e s ν - pDm3pni5 e s ν * pr0r0 e s ν) := by
  simp only [pDm3pni3, pDm3pni5, pDm3pnr5, pr0r0, pu1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c15 (e s ν : ℝ) :
    (pxDm30u0r6 e s ν =
      pDm3pnr6 e s ν * pu1r0 e s ν - pDm3pni6 e s ν * pr0r0 e s ν) := by
  simp only [pDm3pni6, pDm3pnr6, pr0r0, pu1r0, pxDm30u0r6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c16 (e s ν : ℝ) :
    (pxDm30u0r7 e s ν =
      pDm3pnr7 e s ν * pu1r0 e s ν - pDm3pni7 e s ν * pr0r0 e s ν) := by
  simp only [pDm3pni7, pDm3pnr7, pr0r0, pu1r0, pxDm30u0r7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u0c17 (e s ν : ℝ) :
    (pxDm30u0r8 e s ν =
      pDm3pnr8 e s ν * pu1r0 e s ν - pDm3pni8 e s ν * pr0r0 e s ν) := by
  simp only [pDm3pni8, pDm3pnr8, pr0r0, pu1r0, pxDm30u0r8]; poly_rfl
/-- The real part of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem axDm30u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm30_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qDm3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qDm3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm30u0c9_0 := ixDm30u0c9 e s ν
  have hixDm30u0c10_0 := ixDm30u0c10 e s ν
  have hixDm30u0c11_0 := ixDm30u0c11 e s ν
  have hixDm30u0c12_0 := ixDm30u0c12 e s ν
  have hixDm30u0c13_0 := ixDm30u0c13 e s ν
  have hixDm30u0c14_0 := ixDm30u0c14 e s ν
  have hixDm30u0c15_0 := ixDm30u0c15 e s ν
  have hixDm30u0c16_0 := ixDm30u0c16 e s ν
  have hixDm30u0c17_0 := ixDm30u0c17 e s ν
  simp only [qDm3pI, qDm3pR, qr0I, qr0R, qxDm30_0R]
  linear_combination (norm := poly_rfl) w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u0c9_0
    + w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm30u0c10_0
    + w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm30u0c11_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm30u0c12_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm30u0c13_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm30u0c14_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u0c15_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm30u0c16_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u0c17_0
/-- The imaginary part of the step `xDm30_0`. -/
@[tmio M, powerlib_domain] private theorem axDm30u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm30_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qDm3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qDm3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm30u0c0_0 := ixDm30u0c0 e s ν
  have hixDm30u0c1_0 := ixDm30u0c1 e s ν
  have hixDm30u0c2_0 := ixDm30u0c2 e s ν
  have hixDm30u0c3_0 := ixDm30u0c3 e s ν
  have hixDm30u0c4_0 := ixDm30u0c4 e s ν
  have hixDm30u0c5_0 := ixDm30u0c5 e s ν
  have hixDm30u0c6_0 := ixDm30u0c6 e s ν
  have hixDm30u0c7_0 := ixDm30u0c7 e s ν
  have hixDm30u0c8_0 := ixDm30u0c8 e s ν
  simp only [qDm3pI, qDm3pR, qr0I, qr0R, qxDm30_0I]
  linear_combination (norm := poly_rfl) w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u0c0_0
    + w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm30u0c1_0
    + w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm30u0c2_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm30u0c3_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm30u0c4_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm30u0c5_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u0c6_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm30u0c7_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u0c8_0
/-- The closed form of the step `xDm30_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm30u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_Dm3p x_r0 :
    ℂ) (hX : X = (1:ℂ) * x_Dm3p * x_r0) (h_Dm3p : x_Dm3p * ((qDm3pD w c e s ν : ℝ) : ℂ) = ((qDm3pR
    w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ)
    * I) (h_r0 : x_r0 * ((qr0D w c e s ν : ℝ) : ℂ) = ((qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    ℂ) + ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm30_0D w c e s ν : ℝ) : ℂ) = ((qxDm30_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm30_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm30u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm30u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm30_0D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qDm3pD w c e s ν * qr0D w c
      e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3pD, qr0D, qxDm30_0D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_Dm3p * x_r0) * hD0 + ((1:ℂ) * x_r0 * ((qr0D w c e s ν : ℝ) : ℂ)) *
      h_Dm3p + ((1:ℂ) * (((qDm3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3pI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_r0 - hr - I * hi + ((1:ℂ) * ((qDm3pI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1i0 (e s ν : ℝ) : ℝ :=
  264 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν + 5652 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 11052 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 26736 * e ^ (7:ℕ) * s * ν ^ (7:ℕ)
  + 436 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν + 10576 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 35052 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 17120 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 9632 * e ^ (6:ℕ) * ν ^ (9:ℕ) + 80 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν
  + 3467 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 26121 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 46346 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 15512 * e ^ (5:ℕ) * s * ν ^ (9:ℕ)
  - 92 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν - 1348 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 7219 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 54475 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 17156 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 4544 * e ^ (4:ℕ) * ν ^ (11:ℕ)
  - 10 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 3737 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 22071 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 16016 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 38192 * e ^ (3:ℕ) * s * ν ^ (11:ℕ) - 119 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 2099 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 7110 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 5194 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) + 32152 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 13728 * e ^ (2:ℕ) * ν ^ (13:ℕ) - 90 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 534 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) + 1602 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 19278 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) - 4056 * e * s * ν ^ (13:ℕ) - 27 * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 315 * s ^ (8:ℕ) * ν ^ (7:ℕ) - 3753 * s ^ (6:ℕ) * ν ^ (9:ℕ) - 14229 * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 2124 * s ^ (2:ℕ) * ν ^ (13:ℕ) + 8640 * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1i1 (e s ν : ℝ) : ℝ :=
  225 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 3870 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 4185 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 2340 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 2880 * e ^ (4:ℕ) * ν ^ (11:ℕ) + 180 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 3420 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) + 9180 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 8820 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 2880 * e ^ (3:ℕ) * s * ν ^ (11:ℕ)
  - 45 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) - 675 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 1125 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 6975 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 8100 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 2880 * e ^ (2:ℕ) * ν ^ (13:ℕ)
  + 180 * e * s ^ (9:ℕ) * ν ^ (5:ℕ) + 3420 * e * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 9180 * e * s ^ (5:ℕ) * ν ^ (9:ℕ) + 8820 * e * s ^ (3:ℕ) * ν ^ (11:ℕ)
  + 2880 * e * s * ν ^ (13:ℕ) - 45 * s ^ (10:ℕ) * ν ^ (5:ℕ) - 900 * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 2745 * s ^ (6:ℕ) * ν ^ (9:ℕ) + 2790 * s ^ (4:ℕ) * ν ^ (11:ℕ) + 10440 * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 5760 * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1i2 (e s ν : ℝ) : ℝ :=
  264 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν + 5652 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 11052 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 26736 * e ^ (5:ℕ) * s * ν ^ (7:ℕ)
  + 210 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν + 5706 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 20448 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 20472 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 3024 * e ^ (4:ℕ) * ν ^ (9:ℕ) - 54 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 165 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 8334 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 17217 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 7428 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  + 147 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 6216 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 28161 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 2508 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 8400 * e ^ (2:ℕ) * ν ^ (11:ℕ) - 54 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 429 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) + 2682 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 6165 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) + 19308 * e * s * ν ^ (11:ℕ) - 63 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 510 * s ^ (6:ℕ) * ν ^ (7:ℕ) + 7713 * s ^ (4:ℕ) * ν ^ (9:ℕ) + 17964 * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 5376 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1i3 (e s ν : ℝ) : ℝ :=
  75 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 1290 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 1395 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 780 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 960 * e ^ (2:ℕ) * ν ^ (11:ℕ) + 75 * s ^ (8:ℕ) * ν ^ (5:ℕ) + 1290 * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 1395 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 780 * s ^ (2:ℕ) * ν ^ (11:ℕ) - 960 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1i4 (e s ν : ℝ) : ℝ :=
  -(264 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν) - 5652 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 11052 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 26736 * e ^ (4:ℕ) * s * ν ^ (7:ℕ)
  - 190 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν - 4906 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 20868 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 7528 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 8624 * e ^ (3:ℕ) * ν ^ (9:ℕ) + 74 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  + 995 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 5694 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 30547 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 7732 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  + 116 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) - 604 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 7368 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) - 4360 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 2288 * e * ν ^ (11:ℕ)
  + 11 * s ^ (9:ℕ) * ν ^ (3:ℕ) + 683 * s ^ (7:ℕ) * ν ^ (5:ℕ) + 2253 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 1279 * s ^ (3:ℕ) * ν ^ (9:ℕ) - 19060 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1i5 (e s ν : ℝ) : ℝ :=
  -(75 * e * s ^ (8:ℕ) * ν ^ (3:ℕ)) - 1290 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 1395 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) + 780 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 960 * e * ν ^ (11:ℕ)
  + 15 * s ^ (9:ℕ) * ν ^ (3:ℕ) + 150 * s ^ (7:ℕ) * ν ^ (5:ℕ) - 1665 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 3720 * s ^ (3:ℕ) * ν ^ (9:ℕ) - 1920 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1i6 (e s ν : ℝ) : ℝ :=
  66 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν + 1413 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 2763 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 6684 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  - 4 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν + 209 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 1461 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 5956 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 896 * e ^ (2:ℕ) * ν ^ (9:ℕ) + 66 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 1413 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) + 2763 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 6684 * e * s * ν ^ (9:ℕ)
  - 4 * s ^ (8:ℕ) * ν ^ (3:ℕ) + 209 * s ^ (6:ℕ) * ν ^ (5:ℕ) + 1461 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 5956 * s ^ (2:ℕ) * ν ^ (9:ℕ) + 896 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1i7 (e s ν : ℝ) : ℝ :=
  -(132 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν) - 2826 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 5526 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 13368 * e ^ (2:ℕ) * s * ν ^ (7:ℕ)
  + 18 * e * s ^ (8:ℕ) * ν - 18 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) - 3132 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 2088 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) + 1008 * e * ν ^ (9:ℕ) - 15 * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 1530 * s ^ (5:ℕ) * ν ^ (5:ℕ) - 7335 * s ^ (3:ℕ) * ν ^ (7:ℕ) + 10380 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1i8 (e s ν : ℝ) : ℝ :=
  66 * e * s ^ (7:ℕ) * ν + 1413 * e * s ^ (5:ℕ) * ν ^ (3:ℕ) + 2763 * e * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 6684 * e * s * ν ^ (7:ℕ) - 14 * s ^ (8:ℕ) * ν - 191 * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 1671 * s ^ (4:ℕ) * ν ^ (5:ℕ) + 8044 * s ^ (2:ℕ) * ν ^ (7:ℕ) - 1904 * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1r0 (e s ν : ℝ) : ℝ :=
  56 * e ^ (7:ℕ) * s ^ (8:ℕ) + 764 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 6684 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 32176 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 7616 * e ^ (7:ℕ) * ν ^ (8:ℕ) + 112 * e ^ (6:ℕ) * s ^ (9:ℕ)
  + 2026 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 5124 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 56918 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 17480 * e ^ (6:ℕ) * s * ν ^ (8:ℕ)
  + 56 * e ^ (5:ℕ) * s ^ (10:ℕ) + 1634 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 9165 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 3131 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 23212 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 10656 * e ^ (5:ℕ) * ν ^ (10:ℕ)
  + 414 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 8829 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 26163 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 25560 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 19008 * e ^ (4:ℕ) * s * ν ^ (10:ℕ) + 42 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 1765 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 6913 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 3606 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 16024 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 15680 * e ^ (3:ℕ) * ν ^ (12:ℕ) + 392 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 7235 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 35553 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 55154 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 18344 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  - 14 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) + 187 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 1488 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) - 13421 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 7060 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) + 2592 * e * ν ^ (14:ℕ) + 90 * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 432 * s ^ (7:ℕ) * ν ^ (8:ℕ) + 4266 * s ^ (5:ℕ) * ν ^ (10:ℕ) + 23796 * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 19872 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1r1 (e s ν : ℝ) : ℝ :=
  45 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 450 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 4995 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 11160 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 5760 * e ^ (4:ℕ) * s * ν ^ (10:ℕ) + 45 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 675 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 1125 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 6975 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 8100 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 2880 * e ^ (3:ℕ) * ν ^ (12:ℕ) + 180 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 3420 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 9180 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 8820 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 2880 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  + 45 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) + 675 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 1125 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) - 6975 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 8100 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) - 2880 * e * ν ^ (14:ℕ) + 135 * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 2970 * s ^ (7:ℕ) * ν ^ (8:ℕ) + 14175 * s ^ (5:ℕ) * ν ^ (10:ℕ) + 19980 * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 8640 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1r2 (e s ν : ℝ) : ℝ :=
  56 * e ^ (5:ℕ) * s ^ (8:ℕ) + 764 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 6684 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 32176 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 7616 * e ^ (5:ℕ) * ν ^ (8:ℕ) + 56 * e ^ (4:ℕ) * s ^ (9:ℕ)
  + 1115 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 2796 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 37603 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 1348 * e ^ (4:ℕ) * s * ν ^ (8:ℕ)
  + 325 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 4324 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 627 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 18788 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 784 * e ^ (3:ℕ) * ν ^ (10:ℕ) + 58 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 1627 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 618 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 36083 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 18932 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 269 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) + 3560 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 7311 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) + 13388 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 6832 * e * ν ^ (12:ℕ)
  + 2 * s ^ (9:ℕ) * ν ^ (4:ℕ) + 512 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 3414 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 1520 * s ^ (3:ℕ) * ν ^ (10:ℕ) - 17584 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1r3 (e s ν : ℝ) : ℝ :=
  15 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 150 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 1665 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 3720 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 1920 * e ^ (2:ℕ) * s * ν ^ (10:ℕ) + 15 * s ^ (9:ℕ) * ν ^ (4:ℕ) + 150 * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 1665 * s ^ (5:ℕ) * ν ^ (8:ℕ) - 3720 * s ^ (3:ℕ) * ν ^ (10:ℕ) - 1920 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1r4 (e s ν : ℝ) : ℝ :=
  -(56 * e ^ (4:ℕ) * s ^ (8:ℕ)) - 764 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 6684 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 32176 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 7616 * e ^ (4:ℕ) * ν ^ (8:ℕ) - 56 * e ^ (3:ℕ) * s ^ (9:ℕ)
  - 1145 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 264 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 22933 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 22108 * e ^ (3:ℕ) * s * ν ^ (8:ℕ)
  - 335 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 6584 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 15717 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 11548 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 4816 * e ^ (2:ℕ) * ν ^ (10:ℕ) + 7 * e * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 569 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) - 2559 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 4717 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 6700 * e * s * ν ^ (10:ℕ) + 27 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 1518 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 8901 * s ^ (4:ℕ) * ν ^ (8:ℕ) - 17460 * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 6096 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1r5 (e s ν : ℝ) : ℝ :=
  -(15 * e * s ^ (9:ℕ) * ν ^ (2:ℕ)) - 150 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 1665 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) + 3720 * e * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 1920 * e * s * ν ^ (10:ℕ) - 75 * s ^ (8:ℕ) * ν ^ (4:ℕ) - 1290 * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 1395 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 780 * s ^ (2:ℕ) * ν ^ (10:ℕ) + 960 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1r6 (e s ν : ℝ) : ℝ :=
  14 * e ^ (3:ℕ) * s ^ (8:ℕ) + 191 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 1671 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 8044 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 1904 * e ^ (3:ℕ) * ν ^ (8:ℕ) + 51 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 117 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 4572 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 3696 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) + 14 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 191 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) - 1671 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 8044 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) + 1904 * e * ν ^ (10:ℕ) + 51 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 117 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 4572 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 3696 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1r7 (e s ν : ℝ) : ℝ :=
  -(28 * e ^ (2:ℕ) * s ^ (8:ℕ)) - 382 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 3342 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 16088 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 3808 * e ^ (2:ℕ) * ν ^ (8:ℕ) - 117 * e * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 1296 * e * s ^ (5:ℕ) * ν ^ (4:ℕ) + 1809 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) + 2988 * e * s * ν ^ (8:ℕ)
  - 10 * s ^ (8:ℕ) * ν ^ (2:ℕ) - 400 * s ^ (6:ℕ) * ν ^ (4:ℕ) + 210 * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 14000 * s ^ (2:ℕ) * ν ^ (8:ℕ) - 2800 * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30u1r8 (e s ν : ℝ) : ℝ :=
  14 * e * s ^ (8:ℕ) + 191 * e * s ^ (6:ℕ) * ν ^ (2:ℕ) - 1671 * e * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 8044 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) + 1904 * e * ν ^ (8:ℕ) + 66 * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 1413 * s ^ (5:ℕ) * ν ^ (4:ℕ) + 2763 * s ^ (3:ℕ) * ν ^ (6:ℕ) - 6684 * s * ν ^ (8:ℕ)
/-- Real part of the numerator of `xDm30_1`. -/
def qxDm30_1R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm30u1r0 e s ν * w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm30u1r1 e s ν * w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm30u1r2 e s ν * w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm30u1r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm30u1r4 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxDm30u1r5 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm30u1r6 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm30u1r7 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm30u1r8 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xDm30_1`. -/
def qxDm30_1I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm30u1i0 e s ν * w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm30u1i1 e s ν * w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm30u1i2 e s ν * w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm30u1i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm30u1i4 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxDm30u1i5 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm30u1i6 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm30u1i7 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm30u1i8 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xDm30_1`. -/
def qxDm30_1D (_w _c _e s ν : ℝ) : ℝ := 4320 * ν ^ (8:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c0 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1i0 e s ν =
      pDm3qnr0 e s ν * pr0r0 e s ν - pDm3qni0 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pDm3qni0, pDm3qnr0, pr0r0, pu1r0, pxDm30u1i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c1 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1i1 e s ν =
      pDm3qnr1 e s ν * pr0r0 e s ν - pDm3qni1 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pDm3qni1, pDm3qnr1, pr0r0, pu1r0, pxDm30u1i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c2 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1i2 e s ν =
      pDm3qnr2 e s ν * pr0r0 e s ν - pDm3qni2 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pDm3qni2, pDm3qnr2, pr0r0, pu1r0, pxDm30u1i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c3 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1i3 e s ν =
      pDm3qnr3 e s ν * pr0r0 e s ν - pDm3qni3 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pDm3qni3, pDm3qnr3, pr0r0, pu1r0, pxDm30u1i3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c4 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1i4 e s ν =
      pDm3qnr4 e s ν * pr0r0 e s ν - pDm3qni4 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pDm3qni4, pDm3qnr4, pr0r0, pu1r0, pxDm30u1i4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c5 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1i5 e s ν =
      pDm3qnr5 e s ν * pr0r0 e s ν - pDm3qni5 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pDm3qni5, pDm3qnr5, pr0r0, pu1r0, pxDm30u1i5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c6 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1i6 e s ν =
      pDm3qnr6 e s ν * pr0r0 e s ν - pDm3qni6 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pDm3qni6, pDm3qnr6, pr0r0, pu1r0, pxDm30u1i6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c7 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1i7 e s ν =
      pDm3qnr7 e s ν * pr0r0 e s ν - pDm3qni7 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pDm3qni7, pDm3qnr7, pr0r0, pu1r0, pxDm30u1i7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c8 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1i8 e s ν =
      pDm3qnr8 e s ν * pr0r0 e s ν - pDm3qni8 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pDm3qni8, pDm3qnr8, pr0r0, pu1r0, pxDm30u1i8]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c9 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1r0 e s ν =
      -(pDm3qnr0 e s ν * pu1r0 e s ν) - pDm3qni0 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pDm3qni0, pDm3qnr0, pr0r0, pu1r0, pxDm30u1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c10 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1r1 e s ν =
      -(pDm3qnr1 e s ν * pu1r0 e s ν) - pDm3qni1 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pDm3qni1, pDm3qnr1, pr0r0, pu1r0, pxDm30u1r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c11 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1r2 e s ν =
      -(pDm3qnr2 e s ν * pu1r0 e s ν) - pDm3qni2 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pDm3qni2, pDm3qnr2, pr0r0, pu1r0, pxDm30u1r2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c12 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1r3 e s ν =
      -(pDm3qnr3 e s ν * pu1r0 e s ν) - pDm3qni3 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pDm3qni3, pDm3qnr3, pr0r0, pu1r0, pxDm30u1r3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c13 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1r4 e s ν =
      -(pDm3qnr4 e s ν * pu1r0 e s ν) - pDm3qni4 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pDm3qni4, pDm3qnr4, pr0r0, pu1r0, pxDm30u1r4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c14 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1r5 e s ν =
      -(pDm3qnr5 e s ν * pu1r0 e s ν) - pDm3qni5 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pDm3qni5, pDm3qnr5, pr0r0, pu1r0, pxDm30u1r5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c15 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1r6 e s ν =
      -(pDm3qnr6 e s ν * pu1r0 e s ν) - pDm3qni6 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pDm3qni6, pDm3qnr6, pr0r0, pu1r0, pxDm30u1r6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c16 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1r7 e s ν =
      -(pDm3qnr7 e s ν * pu1r0 e s ν) - pDm3qni7 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pDm3qni7, pDm3qnr7, pr0r0, pu1r0, pxDm30u1r7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u1c17 (e s ν : ℝ) :
    ((fEN e ν) * pxDm30u1r8 e s ν =
      -(pDm3qnr8 e s ν * pu1r0 e s ν) - pDm3qni8 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pDm3qni8, pDm3qnr8, pr0r0, pu1r0, pxDm30u1r8]; poly_rfl
/-- The real part of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem axDm30u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm30_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fEN e ν)) =
      qDm3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qDm3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm30u1c9_0 := ixDm30u1c9 e s ν
  have hixDm30u1c10_0 := ixDm30u1c10 e s ν
  have hixDm30u1c11_0 := ixDm30u1c11 e s ν
  have hixDm30u1c12_0 := ixDm30u1c12 e s ν
  have hixDm30u1c13_0 := ixDm30u1c13 e s ν
  have hixDm30u1c14_0 := ixDm30u1c14 e s ν
  have hixDm30u1c15_0 := ixDm30u1c15 e s ν
  have hixDm30u1c16_0 := ixDm30u1c16 e s ν
  have hixDm30u1c17_0 := ixDm30u1c17 e s ν
  simp only [qDm3qI, qDm3qR, qr0I, qr0R, qxDm30_1R]
  linear_combination (norm := poly_rfl) w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u1c9_0
    + w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm30u1c10_0
    + w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm30u1c11_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm30u1c12_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm30u1c13_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm30u1c14_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u1c15_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm30u1c16_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u1c17_0
/-- The imaginary part of the step `xDm30_1`. -/
@[tmio M, powerlib_domain] private theorem axDm30u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm30_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fEN e ν)) =
      -(qDm3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
      + qDm3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm30u1c0_0 := ixDm30u1c0 e s ν
  have hixDm30u1c1_0 := ixDm30u1c1 e s ν
  have hixDm30u1c2_0 := ixDm30u1c2 e s ν
  have hixDm30u1c3_0 := ixDm30u1c3 e s ν
  have hixDm30u1c4_0 := ixDm30u1c4 e s ν
  have hixDm30u1c5_0 := ixDm30u1c5 e s ν
  have hixDm30u1c6_0 := ixDm30u1c6 e s ν
  have hixDm30u1c7_0 := ixDm30u1c7 e s ν
  have hixDm30u1c8_0 := ixDm30u1c8 e s ν
  simp only [qDm3qI, qDm3qR, qr0I, qr0R, qxDm30_1I]
  linear_combination (norm := poly_rfl) w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u1c0_0
    + w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm30u1c1_0
    + w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm30u1c2_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm30u1c3_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm30u1c4_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm30u1c5_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u1c6_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm30u1c7_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u1c8_0
/-- The closed form of the step `xDm30_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm30u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_Dm3q x_r0 : ℂ) (hX : X = (1:ℂ) * x_Dm3q * star x_r0) (h_Dm3q : x_Dm3q * ((qDm3qD w c e s ν :
    ℝ) : ℂ) = ((qDm3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3qI w c e s ν α β γ α₂ β₂
    γ₂ α₃ k V : ℝ) : ℂ) * I) (h_r0 : x_r0 * ((qr0D w c e s ν : ℝ) : ℂ) = ((qr0R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm30_1D w c e s ν : ℝ) : ℂ) = ((qxDm30_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm30_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fEN e ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fEN e ν) : ℝ) ≠ 0 := fEN_ne e hν
    exact_mod_cast h
  have hs_r0 := rep_star h_r0
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm30u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm30u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm30_1D w c e s ν * ((fEN e ν)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qDm3qD w c e s ν * qr0D
      w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3qD, qr0D, qxDm30_1D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_Dm3q * star x_r0) * hD0 + ((1:ℂ) * star x_r0 * ((qr0D w c e s ν :
      ℝ) : ℂ)) * h_Dm3q + ((1:ℂ) * (((qDm3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3qI w
      c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * hs_r0 - hr - I * hi + ((-1:ℂ) * ((qDm3qI w c
      e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1)
      * Complex.I_sq
/-- Real part of the numerator of `xDm30_2`. -/
def qxDm30_2R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  -(pDm3yr0 e s ν * w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ))
  - pDm3yr1 e s ν * w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ)
  - pDm3yr2 e s ν * w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ)
  - pDm3yr3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  - pDm3yr4 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  - pDm3yr5 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  - pDm3yr6 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  - pDm3yr7 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  - pDm3yr8 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xDm30_2`. -/
def qxDm30_2I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  -(pDm3yi0 e s ν * w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ))
  - pDm3yi1 e s ν * w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ)
  - pDm3yi2 e s ν * w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ)
  - pDm3yi3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  - pDm3yi4 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  - pDm3yi5 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  - pDm3yi6 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  - pDm3yi7 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  - pDm3yi8 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xDm30_2`. -/
def qxDm30_2D (_w _c _e s ν : ℝ) : ℝ := 2160 * ν ^ (6:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c0 (e s ν : ℝ) :
    (-((fES e s) * pDm3yi0 e s ν) =
      pDm3yi0 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yi0, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c1 (e s ν : ℝ) :
    (-((fES e s) * pDm3yi1 e s ν) =
      pDm3yi1 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yi1, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c2 (e s ν : ℝ) :
    (-((fES e s) * pDm3yi2 e s ν) =
      pDm3yi2 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yi2, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c3 (e s ν : ℝ) :
    (-((fES e s) * pDm3yi3 e s ν) =
      pDm3yi3 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yi3, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c4 (e s ν : ℝ) :
    (-((fES e s) * pDm3yi4 e s ν) =
      pDm3yi4 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yi4, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c5 (e s ν : ℝ) :
    (-((fES e s) * pDm3yi5 e s ν) =
      pDm3yi5 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yi5, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c6 (e s ν : ℝ) :
    (-((fES e s) * pDm3yi6 e s ν) =
      pDm3yi6 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yi6, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c7 (e s ν : ℝ) :
    (-((fES e s) * pDm3yi7 e s ν) =
      pDm3yi7 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yi7, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c8 (e s ν : ℝ) :
    (-((fES e s) * pDm3yi8 e s ν) =
      pDm3yi8 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yi8, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c9 (e s ν : ℝ) :
    (-((fES e s) * pDm3yr0 e s ν) =
      pDm3yr0 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yr0, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c10 (e s ν : ℝ) :
    (-((fES e s) * pDm3yr1 e s ν) =
      pDm3yr1 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yr1, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c11 (e s ν : ℝ) :
    (-((fES e s) * pDm3yr2 e s ν) =
      pDm3yr2 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yr2, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c12 (e s ν : ℝ) :
    (-((fES e s) * pDm3yr3 e s ν) =
      pDm3yr3 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yr3, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c13 (e s ν : ℝ) :
    (-((fES e s) * pDm3yr4 e s ν) =
      pDm3yr4 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yr4, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c14 (e s ν : ℝ) :
    (-((fES e s) * pDm3yr5 e s ν) =
      pDm3yr5 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yr5, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c15 (e s ν : ℝ) :
    (-((fES e s) * pDm3yr6 e s ν) =
      pDm3yr6 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yr6, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c16 (e s ν : ℝ) :
    (-((fES e s) * pDm3yr7 e s ν) =
      pDm3yr7 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yr7, pp0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm30u2c17 (e s ν : ℝ) :
    (-((fES e s) * pDm3yr8 e s ν) =
      pDm3yr8 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm3yr8, pp0r0]; poly_rfl
/-- The real part of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem axDm30u2r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm30_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qDm3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qDm3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm30u2c9_0 := ixDm30u2c9 e s ν
  have hixDm30u2c10_0 := ixDm30u2c10 e s ν
  have hixDm30u2c11_0 := ixDm30u2c11 e s ν
  have hixDm30u2c12_0 := ixDm30u2c12 e s ν
  have hixDm30u2c13_0 := ixDm30u2c13 e s ν
  have hixDm30u2c14_0 := ixDm30u2c14 e s ν
  have hixDm30u2c15_0 := ixDm30u2c15 e s ν
  have hixDm30u2c16_0 := ixDm30u2c16 e s ν
  have hixDm30u2c17_0 := ixDm30u2c17 e s ν
  simp only [qDm3yI, qDm3yR, qp0I, qp0R, qxDm30_2R]
  linear_combination (norm := poly_rfl) w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u2c9_0
    + w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm30u2c10_0
    + w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm30u2c11_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm30u2c12_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm30u2c13_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm30u2c14_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u2c15_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm30u2c16_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u2c17_0
/-- The imaginary part of the step `xDm30_2`. -/
@[tmio M, powerlib_domain] private theorem axDm30u2i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm30_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qDm3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qDm3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm30u2c0_0 := ixDm30u2c0 e s ν
  have hixDm30u2c1_0 := ixDm30u2c1 e s ν
  have hixDm30u2c2_0 := ixDm30u2c2 e s ν
  have hixDm30u2c3_0 := ixDm30u2c3 e s ν
  have hixDm30u2c4_0 := ixDm30u2c4 e s ν
  have hixDm30u2c5_0 := ixDm30u2c5 e s ν
  have hixDm30u2c6_0 := ixDm30u2c6 e s ν
  have hixDm30u2c7_0 := ixDm30u2c7 e s ν
  have hixDm30u2c8_0 := ixDm30u2c8 e s ν
  simp only [qDm3yI, qDm3yR, qp0I, qp0R, qxDm30_2I]
  linear_combination (norm := poly_rfl) w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u2c0_0
    + w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm30u2c1_0
    + w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm30u2c2_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm30u2c3_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm30u2c4_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm30u2c5_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u2c6_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm30u2c7_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30u2c8_0
/-- The closed form of the step `xDm30_2` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm30u2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hes : e + s ≠ 0)
    (X x_Dm3y x_p0 : ℂ) (hX : X = (1:ℂ) * x_Dm3y * x_p0) (h_Dm3y : x_Dm3y * ((qDm3yD w c e s ν :
    ℝ) : ℂ) = ((qDm3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3yI w c e s ν α β γ α₂ β₂
    γ₂ α₃ k V : ℝ) : ℂ) * I) (h_p0 : x_p0 * ((qp0D w c e s ν : ℝ) : ℂ) = ((qp0R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qp0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm30_2D w c e s ν : ℝ) : ℂ) = ((qxDm30_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm30_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fES e s : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fES e s) : ℝ) ≠ 0 := fES_ne hes
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm30u2r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm30u2i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm30_2D w c e s ν * ((fES e s)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qDm3yD w c e s ν * qp0D
      w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3yD, qp0D, qxDm30_2D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_Dm3y * x_p0) * hD0 + ((1:ℂ) * x_p0 * ((qp0D w c e s ν : ℝ) : ℂ)) *
      h_Dm3y + ((1:ℂ) * (((qDm3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3yI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_p0 - hr - I * hi + ((1:ℂ) * ((qDm3yI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qp0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30i0 (e s ν : ℝ) : ℝ :=
  1744 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν + 61920 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 503952 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 432320 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 2949696 * e ^ (7:ℕ) * s * ν ^ (9:ℕ) + 3388 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν
  + 129780 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 1112964 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 983780 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 7759152 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 432000 * e ^ (6:ℕ) * ν ^ (11:ℕ) + 1544 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν
  + 75280 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 818652 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 622760 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 6157196 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 6553440 * e ^ (5:ℕ) * s * ν ^ (11:ℕ) - 100 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν
  + 12349 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 458679 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 4263587 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 6527977 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 7012836 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 7131456 * e ^ (4:ℕ) * ν ^ (13:ℕ)
  + 3470 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 222486 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 3066690 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 9755738 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 11430240 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 9187776 * e ^ (3:ℕ) * s * ν ^ (13:ℕ)
  - 1459 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) - 32043 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 131883 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) + 1257671 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 8139138 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) + 13809672 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 3400704 * e ^ (2:ℕ) * ν ^ (15:ℕ) - 2394 * e * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 2070 * e * s ^ (9:ℕ) * ν ^ (7:ℕ) + 612198 * e * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 1377090 * e * s ^ (5:ℕ) * ν ^ (11:ℕ) + 497196 * e * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 2838240 * e * s * ν ^ (15:ℕ) - 279 * s ^ (12:ℕ) * ν ^ (5:ℕ) - 7524 * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 146502 * s ^ (8:ℕ) * ν ^ (9:ℕ) - 1101312 * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 1403019 * s ^ (4:ℕ) * ν ^ (13:ℕ) + 3058236 * s ^ (2:ℕ) * ν ^ (15:ℕ) + 3499200 * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30i1 (e s ν : ℝ) : ℝ :=
  1260 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 31860 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 187380 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 26820 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 494640 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 311040 * e ^ (4:ℕ) * ν ^ (13:ℕ)
  + 1440 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 33840 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 144720 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 532080 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 1370160 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 725760 * e ^ (3:ℕ) * s * ν ^ (13:ℕ)
  + 180 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) + 5760 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 52920 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) + 56880 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 955980 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) - 1898640 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 933120 * e ^ (2:ℕ) * ν ^ (15:ℕ) + 5040 * e * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 145440 * e * s ^ (9:ℕ) * ν ^ (7:ℕ) + 1235520 * e * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 3402720 * e * s ^ (5:ℕ) * ν ^ (11:ℕ) + 3655440 * e * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 1347840 * e * s * ν ^ (15:ℕ) - 540 * s ^ (12:ℕ) * ν ^ (5:ℕ) - 13500 * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 63180 * s ^ (8:ℕ) * ν ^ (9:ℕ) + 391500 * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 2787480 * s ^ (4:ℕ) * ν ^ (13:ℕ) + 4212000 * s ^ (2:ℕ) * ν ^ (15:ℕ) + 1866240 * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30i2 (e s ν : ℝ) : ℝ :=
  1744 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν + 61920 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 503952 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 432320 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 2949696 * e ^ (5:ℕ) * s * ν ^ (9:ℕ) + 1856 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν
  + 74304 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 583968 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 1703488 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 7048224 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 1387584 * e ^ (4:ℕ) * ν ^ (11:ℕ) + 112 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν
  + 16660 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 225636 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 71300 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 5012948 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 5769360 * e ^ (3:ℕ) * s * ν ^ (11:ℕ) + 5654 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 225234 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 2313642 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 3314102 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 5323896 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 3433536 * e ^ (2:ℕ) * ν ^ (13:ℕ) - 752 * e * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 2820 * e * s ^ (9:ℕ) * ν ^ (5:ℕ) + 251844 * e * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 1220140 * e * s ^ (5:ℕ) * ν ^ (9:ℕ) + 1812108 * e * s ^ (3:ℕ) * ν ^ (11:ℕ)
  + 1877040 * e * s * ν ^ (13:ℕ) - 1818 * s ^ (10:ℕ) * ν ^ (5:ℕ) + 9666 * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 650106 * s ^ (6:ℕ) * ν ^ (9:ℕ) + 2762118 * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 3025512 * s ^ (2:ℕ) * ν ^ (13:ℕ) - 2208384 * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30i3 (e s ν : ℝ) : ℝ :=
  420 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 10620 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 62460 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 8940 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 164880 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 103680 * e ^ (2:ℕ) * ν ^ (13:ℕ)
  + 120 * e * s ^ (11:ℕ) * ν ^ (3:ℕ) + 1320 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 28440 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) - 336840 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 583680 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) - 276480 * e * s * ν ^ (13:ℕ)
  + 1260 * s ^ (10:ℕ) * ν ^ (5:ℕ) + 31860 * s ^ (8:ℕ) * ν ^ (7:ℕ) + 187380 * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 26820 * s ^ (4:ℕ) * ν ^ (11:ℕ) - 494640 * s ^ (2:ℕ) * ν ^ (13:ℕ) - 311040 * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30i4 (e s ν : ℝ) : ℝ :=
  -(1744 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν) - 61920 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 503952 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 432320 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 2949696 * e ^ (4:ℕ) * s * ν ^ (9:ℕ) - 1552 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν
  - 61776 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 584016 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 188848 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 2724768 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 316224 * e ^ (3:ℕ) * ν ^ (11:ℕ) + 192 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν
  + 628 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 116964 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 1337076 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 1094828 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 4272048 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) - 624 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 76104 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) - 1134432 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 2609832 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) - 190944 * e * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 2396736 * e * ν ^ (13:ℕ) + 230 * s ^ (11:ℕ) * ν ^ (3:ℕ) + 13254 * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 108390 * s ^ (7:ℕ) * ν ^ (7:ℕ) - 739198 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 3678420 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 3880656 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30i5 (e s ν : ℝ) : ℝ :=
  -(420 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)) - 10620 * e * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 62460 * e * s ^ (6:ℕ) * ν ^ (7:ℕ) + 8940 * e * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 164880 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 103680 * e * ν ^ (13:ℕ) + 60 * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 660 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 14220 * s ^ (7:ℕ) * ν ^ (7:ℕ) - 168420 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 291840 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 138240 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30i6 (e s ν : ℝ) : ℝ :=
  436 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν + 15480 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 125988 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 108080 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 737424 * e ^ (3:ℕ) * s * ν ^ (9:ℕ) + 81 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν
  + 4707 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 13743 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 605799 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 1584324 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 585792 * e ^ (2:ℕ) * ν ^ (11:ℕ) + 1660 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 38160 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) + 185820 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 569960 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) - 1237680 * e * s * ν ^ (11:ℕ)
  - 63 * s ^ (10:ℕ) * ν ^ (3:ℕ) + 5139 * s ^ (8:ℕ) * ν ^ (5:ℕ) + 73791 * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 186903 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 1442628 * s ^ (2:ℕ) * ν ^ (11:ℕ) + 368064 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30i7 (e s ν : ℝ) : ℝ :=
  -(872 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν) - 30960 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 251976 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 216160 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 1474848 * e ^ (2:ℕ) * s * ν ^ (9:ℕ) - 10 * e * s ^ (10:ℕ) * ν
  - 3150 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) - 27510 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 265430 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) + 1006920 * e * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 319680 * e * ν ^ (11:ℕ) - 652 * s ^ (9:ℕ) * ν ^ (3:ℕ) - 39780 * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 436596 * s ^ (5:ℕ) * ν ^ (7:ℕ) - 13420 * s ^ (3:ℕ) * ν ^ (9:ℕ) + 2457648 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30i8 (e s ν : ℝ) : ℝ :=
  436 * e * s ^ (9:ℕ) * ν + 15480 * e * s ^ (7:ℕ) * ν ^ (3:ℕ) + 125988 * e * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 108080 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 737424 * e * s * ν ^ (9:ℕ) - 71 * s ^ (10:ℕ) * ν
  - 1557 * s ^ (8:ℕ) * ν ^ (3:ℕ) + 13767 * s ^ (6:ℕ) * ν ^ (5:ℕ) + 340369 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 577404 * s ^ (2:ℕ) * ν ^ (9:ℕ) - 266112 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30r0 (e s ν : ℝ) : ℝ :=
  284 * e ^ (7:ℕ) * s ^ (10:ℕ) + 6228 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 55068 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 1361476 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 2309616 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 1064448 * e ^ (7:ℕ) * ν ^ (10:ℕ)
  + 568 * e ^ (6:ℕ) * s ^ (11:ℕ) + 13856 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 106176 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 3017312 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 5507992 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 3610656 * e ^ (6:ℕ) * s * ν ^ (10:ℕ)
  + 284 * e ^ (5:ℕ) * s ^ (12:ℕ) + 9423 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 28923 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 1908991 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 6662781 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 2778732 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 2531520 * e ^ (5:ℕ) * ν ^ (12:ℕ) + 3042 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 69782 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 10746 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 6748134 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 21018988 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 11734848 * e ^ (4:ℕ) * s * ν ^ (12:ℕ) + 1247 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  + 56191 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) + 490431 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 1241707 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) - 8570258 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 9640584 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) - 7413120 * e ^ (3:ℕ) * ν ^ (14:ℕ)
  + 7802 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 220194 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 2134686 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 7593662 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 9491112 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 190944 * e ^ (2:ℕ) * s * ν ^ (14:ℕ)
  - 117 * e * s ^ (12:ℕ) * ν ^ (4:ℕ) + 13572 * e * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 211302 * e * s ^ (8:ℕ) * ν ^ (8:ℕ) - 179424 * e * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 1238553 * e * s ^ (4:ℕ) * ν ^ (12:ℕ) + 833652 * e * s ^ (2:ℕ) * ν ^ (14:ℕ)
  - 1415232 * e * ν ^ (16:ℕ) + 1008 * s ^ (11:ℕ) * ν ^ (6:ℕ) + 17388 * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 320004 * s ^ (7:ℕ) * ν ^ (10:ℕ) + 3064644 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 8344188 * s ^ (3:ℕ) * ν ^ (14:ℕ) + 5583168 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30r1 (e s ν : ℝ) : ℝ :=
  180 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 1980 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 42660 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 505260 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 875520 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 414720 * e ^ (4:ℕ) * s * ν ^ (12:ℕ)
  + 180 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 720 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 74520 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 692640 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 848700 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 79920 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 311040 * e ^ (3:ℕ) * ν ^ (14:ℕ) - 720 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 25920 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) - 315360 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 1488960 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) - 2131920 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 933120 * e ^ (2:ℕ) * s * ν ^ (14:ℕ) + 900 * e * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 18720 * e * s ^ (10:ℕ) * ν ^ (6:ℕ) + 9720 * e * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 1214640 * e * s ^ (6:ℕ) * ν ^ (10:ℕ) - 4565340 * e * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 5536080 * e * s ^ (2:ℕ) * ν ^ (14:ℕ) - 2177280 * e * ν ^ (16:ℕ)
  + 2700 * s ^ (11:ℕ) * ν ^ (6:ℕ) + 83700 * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 818100 * s ^ (7:ℕ) * ν ^ (10:ℕ) + 2951100 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 3769200 * s ^ (3:ℕ) * ν ^ (14:ℕ) + 1555200 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30r2 (e s ν : ℝ) : ℝ :=
  284 * e ^ (5:ℕ) * s ^ (10:ℕ) + 6228 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 55068 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 1361476 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 2309616 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 1064448 * e ^ (5:ℕ) * ν ^ (10:ℕ)
  + 284 * e ^ (4:ℕ) * s ^ (11:ℕ) + 6496 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 101688 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 2129872 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 2996996 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 5245776 * e ^ (4:ℕ) * s * ν ^ (10:ℕ)
  + 954 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) - 32418 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 896058 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 3895974 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 1497096 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) + 2572992 * e ^ (3:ℕ) * ν ^ (12:ℕ)
  + 1112 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 32452 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 24996 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 3796564 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 11872508 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 4971888 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  + 6286 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) + 102618 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 238578 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) - 279026 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 488664 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) - 1104192 * e * ν ^ (14:ℕ) - 36 * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 13860 * s ^ (9:ℕ) * ν ^ (6:ℕ) + 214812 * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 128700 * s ^ (5:ℕ) * ν ^ (10:ℕ) - 2482776 * s ^ (3:ℕ) * ν ^ (12:ℕ) - 5520960 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30r3 (e s ν : ℝ) : ℝ :=
  60 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 660 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 14220 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 168420 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 291840 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 138240 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  - 840 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) - 21240 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 124920 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) + 17880 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 329760 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) + 207360 * e * ν ^ (14:ℕ) + 180 * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 1980 * s ^ (9:ℕ) * ν ^ (6:ℕ) - 42660 * s ^ (7:ℕ) * ν ^ (8:ℕ) - 505260 * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 875520 * s ^ (3:ℕ) * ν ^ (12:ℕ) - 414720 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30r4 (e s ν : ℝ) : ℝ :=
  -(284 * e ^ (4:ℕ) * s ^ (10:ℕ)) - 6228 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 55068 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 1361476 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 2309616 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 1064448 * e ^ (4:ℕ) * ν ^ (10:ℕ)
  - 284 * e ^ (3:ℕ) * s ^ (11:ℕ) - 7800 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 22128 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 1256680 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 2970156 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 330480 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  - 1648 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) - 44352 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 199824 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) + 1733024 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 4743072 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 1294272 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  - 322 * e * s ^ (11:ℕ) * ν ^ (2:ℕ) - 18682 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 141306 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) + 1162754 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 5121428 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 4872528 * e * s * ν ^ (12:ℕ)
  - 436 * s ^ (10:ℕ) * ν ^ (4:ℕ) - 52452 * s ^ (8:ℕ) * ν ^ (6:ℕ) - 805308 * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 2049436 * s ^ (4:ℕ) * ν ^ (10:ℕ) - 482256 * s ^ (2:ℕ) * ν ^ (12:ℕ) + 1850688 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30r5 (e s ν : ℝ) : ℝ :=
  -(60 * e * s ^ (11:ℕ) * ν ^ (2:ℕ)) - 660 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 14220 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) + 168420 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 291840 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 138240 * e * s * ν ^ (12:ℕ)
  - 420 * s ^ (10:ℕ) * ν ^ (4:ℕ) - 10620 * s ^ (8:ℕ) * ν ^ (6:ℕ) - 62460 * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 8940 * s ^ (4:ℕ) * ν ^ (10:ℕ) + 164880 * s ^ (2:ℕ) * ν ^ (12:ℕ) + 103680 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30r6 (e s ν : ℝ) : ℝ :=
  71 * e ^ (3:ℕ) * s ^ (10:ℕ) + 1557 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 13767 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 340369 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 577404 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 266112 * e ^ (3:ℕ) * ν ^ (10:ℕ)
  - 216 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 24300 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 310608 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 121500 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 1720224 * e ^ (2:ℕ) * s * ν ^ (10:ℕ) + 215 * e * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 1125 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) - 73815 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 759265 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) - 719100 * e * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 483840 * e * ν ^ (12:ℕ) + 1008 * s ^ (9:ℕ) * ν ^ (4:ℕ) - 1620 * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 250776 * s ^ (5:ℕ) * ν ^ (8:ℕ) - 583380 * s ^ (3:ℕ) * ν ^ (10:ℕ) + 1219968 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30r7 (e s ν : ℝ) : ℝ :=
  -(142 * e ^ (2:ℕ) * s ^ (10:ℕ)) - 3114 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 27534 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 680738 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 1154808 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 532224 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  - 220 * e * s ^ (9:ℕ) * ν ^ (2:ℕ) + 8820 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 184620 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) + 229580 * e * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 982800 * e * s * ν ^ (10:ℕ) - 152 * s ^ (10:ℕ) * ν ^ (2:ℕ) - 6264 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 24 * s ^ (6:ℕ) * ν ^ (6:ℕ) + 946168 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 2161728 * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 851904 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm30r8 (e s ν : ℝ) : ℝ :=
  71 * e * s ^ (10:ℕ) + 1557 * e * s ^ (8:ℕ) * ν ^ (2:ℕ) - 13767 * e * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 340369 * e * s ^ (4:ℕ) * ν ^ (6:ℕ) - 577404 * e * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 266112 * e * ν ^ (10:ℕ) + 436 * s ^ (9:ℕ) * ν ^ (2:ℕ) + 15480 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 125988 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 108080 * s ^ (3:ℕ) * ν ^ (8:ℕ) - 737424 * s * ν ^ (10:ℕ)
/-- Real part of the numerator of `xDm30`. -/
def qxDm30R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm30r0 e s ν * w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm30r1 e s ν * w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm30r2 e s ν * w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm30r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm30r4 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxDm30r5 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm30r6 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm30r7 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm30r8 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xDm30`. -/
def qxDm30I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm30i0 e s ν * w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm30i1 e s ν * w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm30i2 e s ν * w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm30i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm30i4 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxDm30i5 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm30i6 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm30i7 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm30i8 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xDm30`. -/
def qxDm30D (_w _c _e s ν : ℝ) : ℝ := 34560 * ν ^ (8:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c0 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30i0 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0i0 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i0 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yi0 e s ν) := by
  simp only [fS1, fS9, pDm3yi0, pxDm30i0, pxDm30u0i0, pxDm30u1i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c1 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30i1 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0i1 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i1 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yi1 e s ν) := by
  simp only [fS1, fS9, pDm3yi1, pxDm30i1, pxDm30u0i1, pxDm30u1i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c2 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30i2 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0i2 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i2 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yi2 e s ν) := by
  simp only [fS1, fS9, pDm3yi2, pxDm30i2, pxDm30u0i2, pxDm30u1i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c3 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30i3 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0i3 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i3 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yi3 e s ν) := by
  simp only [fS1, fS9, pDm3yi3, pxDm30i3, pxDm30u0i3, pxDm30u1i3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c4 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30i4 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0i4 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i4 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yi4 e s ν) := by
  simp only [fS1, fS9, pDm3yi4, pxDm30i4, pxDm30u0i4, pxDm30u1i4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c5 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30i5 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pDm3pnr3 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i5 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yi5 e s ν) := by
  simp only [fS1, fS9, pDm3pnr3, pDm3yi5, pxDm30i5, pxDm30u1i5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c6 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30i6 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0i6 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i6 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yi6 e s ν) := by
  simp only [fS1, fS9, pDm3yi6, pxDm30i6, pxDm30u0i6, pxDm30u1i6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c7 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30i7 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0i7 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i7 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yi7 e s ν) := by
  simp only [fS1, fS9, pDm3yi7, pxDm30i7, pxDm30u0i7, pxDm30u1i7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c8 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30i8 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0i8 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i8 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yi8 e s ν) := by
  simp only [fS1, fS9, pDm3yi8, pxDm30i8, pxDm30u0i8, pxDm30u1i8]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c9 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30r0 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0r0 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r0 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yr0 e s ν) := by
  simp only [fS1, fS9, pDm3yr0, pxDm30r0, pxDm30u0r0, pxDm30u1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c10 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30r1 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0r1 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r1 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yr1 e s ν) := by
  simp only [fS1, fS9, pDm3yr1, pxDm30r1, pxDm30u0r1, pxDm30u1r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c11 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30r2 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0r2 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r2 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yr2 e s ν) := by
  simp only [fS1, fS9, pDm3yr2, pxDm30r2, pxDm30u0r2, pxDm30u1r2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c12 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30r3 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0r3 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r3 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yr3 e s ν) := by
  simp only [fS1, fS9, pDm3yr3, pxDm30r3, pxDm30u0r3, pxDm30u1r3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c13 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30r4 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0r4 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r4 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yr4 e s ν) := by
  simp only [fS1, fS9, pDm3yr4, pxDm30r4, pxDm30u0r4, pxDm30u1r4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c14 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30r5 e s ν =
      -((fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pDm3pni3 e s ν) + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r5 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yr5 e s ν) := by
  simp only [fS1, fS9, pDm3pni3, pDm3yr5, pxDm30r5, pxDm30u1r5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c15 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30r6 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0r6 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r6 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yr6 e s ν) := by
  simp only [fS1, fS9, pDm3yr6, pxDm30r6, pxDm30u0r6, pxDm30u1r6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c16 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30r7 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0r7 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r7 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yr7 e s ν) := by
  simp only [fS1, fS9, pDm3yr7, pxDm30r7, pxDm30u0r7, pxDm30u1r7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem ixDm30c17 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm30r8 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0r8 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r8 e s ν
      - 16 * ν ^ (2:ℕ) * pDm3yr8 e s ν) := by
  simp only [fS1, fS9, pDm3yr8, pxDm30r8, pxDm30u0r8, pxDm30u1r8]; poly_rfl
/-- The real part of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem axDm30r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm30R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν)) =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * qxDm30_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 8 * (fS9 s ν) ^ (2:ℕ) * qxDm30_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 16 * ν ^ (2:ℕ) * qxDm30_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm30c9_0 := ixDm30c9 e s ν
  have hixDm30c10_0 := ixDm30c10 e s ν
  have hixDm30c11_0 := ixDm30c11 e s ν
  have hixDm30c12_0 := ixDm30c12 e s ν
  have hixDm30c13_0 := ixDm30c13 e s ν
  have hixDm30c14_0 := ixDm30c14 e s ν
  have hixDm30c15_0 := ixDm30c15 e s ν
  have hixDm30c16_0 := ixDm30c16 e s ν
  have hixDm30c17_0 := ixDm30c17 e s ν
  simp only [qxDm30R, qxDm30_0R, qxDm30_1R, qxDm30_2R]
  linear_combination (norm := poly_rfl) w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30c9_0
    + w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm30c10_0
    + w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm30c11_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm30c12_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm30c13_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm30c14_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30c15_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm30c16_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30c17_0
/-- The imaginary part of the step `xDm30`. -/
@[tmio M, powerlib_domain] private theorem axDm30i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν)) =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * qxDm30_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 8 * (fS9 s ν) ^ (2:ℕ) * qxDm30_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 16 * ν ^ (2:ℕ) * qxDm30_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm30c0_0 := ixDm30c0 e s ν
  have hixDm30c1_0 := ixDm30c1 e s ν
  have hixDm30c2_0 := ixDm30c2 e s ν
  have hixDm30c3_0 := ixDm30c3 e s ν
  have hixDm30c4_0 := ixDm30c4 e s ν
  have hixDm30c5_0 := ixDm30c5 e s ν
  have hixDm30c6_0 := ixDm30c6 e s ν
  have hixDm30c7_0 := ixDm30c7 e s ν
  have hixDm30c8_0 := ixDm30c8 e s ν
  simp only [qxDm30I, qxDm30_0I, qxDm30_1I, qxDm30_2I]
  linear_combination (norm := poly_rfl)
      w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30c0_0 + w ^ (3:ℕ) * c * β₂ * V ^
      (2:ℕ) * hixDm30c1_0
    + w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm30c2_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm30c3_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm30c4_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm30c5_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30c6_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm30c7_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm30c8_0
/-- The closed form of the step `xDm30` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm30 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_xDm30_0 x_xDm30_1 x_xDm30_2 : ℂ) (hX : X = (1:ℂ) * x_xDm30_0 + (1:ℂ) * x_xDm30_1 + (1:ℂ) *
    x_xDm30_2) (h_xDm30_0 : x_xDm30_0 * ((qxDm30_0D w c e s ν : ℝ) : ℂ) = ((qxDm30_0R w c e s ν α β
    γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxDm30_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_xDm30_1 : x_xDm30_1 * ((qxDm30_1D w c e s ν : ℝ) : ℂ) = ((qxDm30_1R w c e s ν α β γ α₂ β₂ γ₂
    α₃ k V : ℝ) : ℂ) + ((qxDm30_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xDm30_2 :
    x_xDm30_2 * ((qxDm30_2D w c e s ν : ℝ) : ℂ) = ((qxDm30_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) + ((qxDm30_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm30D w c e s ν : ℝ) : ℂ) = ((qxDm30R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm30I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fS1 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fS1 s ν) : ℝ) ≠ 0 := fS1_ne s hν
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm30r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm30i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm30D w c e s ν * ((fS1 s ν)) : ℝ) : ℂ) = (((1:ℝ) * (fS1 s ν) * (fS9 s ν) ^ (2:ℕ)
      * qxDm30_0D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qxDm30D, qxDm30_0D]; poly_rfl)
  push_cast at hD0
  have hD1 : ((qxDm30D w c e s ν * ((fS1 s ν)) : ℝ) : ℂ) = (((8:ℝ) * (fS9 s ν) ^ (2:ℕ) * qxDm30_1D
      w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qxDm30D, qxDm30_1D]; poly_rfl)
  push_cast at hD1
  have hD2 : ((qxDm30D w c e s ν * ((fS1 s ν)) : ℝ) : ℂ) = (((16:ℝ) * ν ^ (2:ℕ) * qxDm30_2D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qxDm30D, qxDm30_2D]; poly_rfl)
  push_cast at hD2
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_xDm30_0) * hD0 + ((1:ℂ) * ((fS1 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ)
      ^ (2:ℕ)) * h_xDm30_0 + ((1:ℂ) * x_xDm30_1) * hD1 + ((8:ℂ) * ((fS9 s ν : ℝ) : ℂ) ^ (2:ℕ)) *
      h_xDm30_1 + ((1:ℂ) * x_xDm30_2) * hD2 + ((16:ℂ) * ((ν : ℝ) : ℂ) ^ (2:ℕ)) * h_xDm30_2 - hr - I
      * hi
/-- Real part of the numerator of `xDm31_0`. -/
def qxDm31_0R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  -(pxDm30u0i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ))
  - pxDm30u0i1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  - pxDm30u0i2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  - pxDm30u0i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  - pxDm30u0i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  - pDm3pnr3 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  - pxDm30u0i6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  - pxDm30u0i7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  - pxDm30u0i8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xDm31_0`. -/
def qxDm31_0I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm30u0r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm30u0r1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm30u0r2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm30u0r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm30u0r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  - pDm3pni3 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm30u0r6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm30u0r7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm30u0r8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xDm31_0`. -/
def qxDm31_0D (_w _c _e s ν : ℝ) : ℝ := 34560 * ν ^ (7:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c0 (e s ν : ℝ) :
    (ν * pxDm30u0r0 e s ν =
      pDm3pnr0 e s ν * pr1r0 e s ν - pDm3pni0 e s ν * pr1i0 e s ν) := by
  simp only [pDm3pni0, pDm3pnr0, pr1i0, pr1r0, pxDm30u0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c1 (e s ν : ℝ) :
    (ν * pxDm30u0r1 e s ν =
      pDm3pnr1 e s ν * pr1r0 e s ν - pDm3pni1 e s ν * pr1i0 e s ν) := by
  simp only [pDm3pni1, pDm3pnr1, pr1i0, pr1r0, pxDm30u0r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c2 (e s ν : ℝ) :
    (ν * pxDm30u0r2 e s ν =
      pDm3pnr2 e s ν * pr1r0 e s ν - pDm3pni2 e s ν * pr1i0 e s ν) := by
  simp only [pDm3pni2, pDm3pnr2, pr1i0, pr1r0, pxDm30u0r2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c3 (e s ν : ℝ) :
    (ν * pxDm30u0r3 e s ν =
      pDm3pnr3 e s ν * pr1r0 e s ν - pDm3pni3 e s ν * pr1i0 e s ν) := by
  simp only [pDm3pni3, pDm3pnr3, pr1i0, pr1r0, pxDm30u0r3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c4 (e s ν : ℝ) :
    (ν * pxDm30u0r4 e s ν =
      pDm3pnr4 e s ν * pr1r0 e s ν - pDm3pni4 e s ν * pr1i0 e s ν) := by
  simp only [pDm3pni4, pDm3pnr4, pr1i0, pr1r0, pxDm30u0r4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c5 (e s ν : ℝ) :
    (-(ν * pDm3pni3 e s ν) =
      pDm3pnr5 e s ν * pr1r0 e s ν - pDm3pni5 e s ν * pr1i0 e s ν) := by
  simp only [pDm3pni3, pDm3pni5, pDm3pnr5, pr1i0, pr1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c6 (e s ν : ℝ) :
    (ν * pxDm30u0r6 e s ν =
      pDm3pnr6 e s ν * pr1r0 e s ν - pDm3pni6 e s ν * pr1i0 e s ν) := by
  simp only [pDm3pni6, pDm3pnr6, pr1i0, pr1r0, pxDm30u0r6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c7 (e s ν : ℝ) :
    (ν * pxDm30u0r7 e s ν =
      pDm3pnr7 e s ν * pr1r0 e s ν - pDm3pni7 e s ν * pr1i0 e s ν) := by
  simp only [pDm3pni7, pDm3pnr7, pr1i0, pr1r0, pxDm30u0r7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c8 (e s ν : ℝ) :
    (ν * pxDm30u0r8 e s ν =
      pDm3pnr8 e s ν * pr1r0 e s ν - pDm3pni8 e s ν * pr1i0 e s ν) := by
  simp only [pDm3pni8, pDm3pnr8, pr1i0, pr1r0, pxDm30u0r8]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c9 (e s ν : ℝ) :
    (-(ν * pxDm30u0i0 e s ν) =
      -(pDm3pnr0 e s ν * pr1i0 e s ν) - pDm3pni0 e s ν * pr1r0 e s ν) := by
  simp only [pDm3pni0, pDm3pnr0, pr1i0, pr1r0, pxDm30u0i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c10 (e s ν : ℝ) :
    (-(ν * pxDm30u0i1 e s ν) =
      -(pDm3pnr1 e s ν * pr1i0 e s ν) - pDm3pni1 e s ν * pr1r0 e s ν) := by
  simp only [pDm3pni1, pDm3pnr1, pr1i0, pr1r0, pxDm30u0i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c11 (e s ν : ℝ) :
    (-(ν * pxDm30u0i2 e s ν) =
      -(pDm3pnr2 e s ν * pr1i0 e s ν) - pDm3pni2 e s ν * pr1r0 e s ν) := by
  simp only [pDm3pni2, pDm3pnr2, pr1i0, pr1r0, pxDm30u0i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c12 (e s ν : ℝ) :
    (-(ν * pxDm30u0i3 e s ν) =
      -(pDm3pnr3 e s ν * pr1i0 e s ν) - pDm3pni3 e s ν * pr1r0 e s ν) := by
  simp only [pDm3pni3, pDm3pnr3, pr1i0, pr1r0, pxDm30u0i3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c13 (e s ν : ℝ) :
    (-(ν * pxDm30u0i4 e s ν) =
      -(pDm3pnr4 e s ν * pr1i0 e s ν) - pDm3pni4 e s ν * pr1r0 e s ν) := by
  simp only [pDm3pni4, pDm3pnr4, pr1i0, pr1r0, pxDm30u0i4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c14 (e s ν : ℝ) :
    (-(ν * pDm3pnr3 e s ν) =
      -(pDm3pnr5 e s ν * pr1i0 e s ν) - pDm3pni5 e s ν * pr1r0 e s ν) := by
  simp only [pDm3pni5, pDm3pnr3, pDm3pnr5, pr1i0, pr1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c15 (e s ν : ℝ) :
    (-(ν * pxDm30u0i6 e s ν) =
      -(pDm3pnr6 e s ν * pr1i0 e s ν) - pDm3pni6 e s ν * pr1r0 e s ν) := by
  simp only [pDm3pni6, pDm3pnr6, pr1i0, pr1r0, pxDm30u0i6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c16 (e s ν : ℝ) :
    (-(ν * pxDm30u0i7 e s ν) =
      -(pDm3pnr7 e s ν * pr1i0 e s ν) - pDm3pni7 e s ν * pr1r0 e s ν) := by
  simp only [pDm3pni7, pDm3pnr7, pr1i0, pr1r0, pxDm30u0i7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u0c17 (e s ν : ℝ) :
    (-(ν * pxDm30u0i8 e s ν) =
      -(pDm3pnr8 e s ν * pr1i0 e s ν) - pDm3pni8 e s ν * pr1r0 e s ν) := by
  simp only [pDm3pni8, pDm3pnr8, pr1i0, pr1r0, pxDm30u0i8]; poly_rfl
/-- The real part of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem axDm31u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm31_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (ν) =
      qDm3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qDm3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm31u0c9_0 := ixDm31u0c9 e s ν
  have hixDm31u0c10_0 := ixDm31u0c10 e s ν
  have hixDm31u0c11_0 := ixDm31u0c11 e s ν
  have hixDm31u0c12_0 := ixDm31u0c12 e s ν
  have hixDm31u0c13_0 := ixDm31u0c13 e s ν
  have hixDm31u0c14_0 := ixDm31u0c14 e s ν
  have hixDm31u0c15_0 := ixDm31u0c15 e s ν
  have hixDm31u0c16_0 := ixDm31u0c16 e s ν
  have hixDm31u0c17_0 := ixDm31u0c17 e s ν
  simp only [qDm3pI, qDm3pR, qr1I, qr1R, qxDm31_0R]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u0c9_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm31u0c10_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm31u0c11_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm31u0c12_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm31u0c13_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm31u0c14_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u0c15_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm31u0c16_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u0c17_0
/-- The imaginary part of the step `xDm31_0`. -/
@[tmio M, powerlib_domain] private theorem axDm31u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm31_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (ν) =
      qDm3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qDm3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm31u0c0_0 := ixDm31u0c0 e s ν
  have hixDm31u0c1_0 := ixDm31u0c1 e s ν
  have hixDm31u0c2_0 := ixDm31u0c2 e s ν
  have hixDm31u0c3_0 := ixDm31u0c3 e s ν
  have hixDm31u0c4_0 := ixDm31u0c4 e s ν
  have hixDm31u0c5_0 := ixDm31u0c5 e s ν
  have hixDm31u0c6_0 := ixDm31u0c6 e s ν
  have hixDm31u0c7_0 := ixDm31u0c7 e s ν
  have hixDm31u0c8_0 := ixDm31u0c8 e s ν
  simp only [qDm3pI, qDm3pR, qr1I, qr1R, qxDm31_0I]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u0c0_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm31u0c1_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm31u0c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm31u0c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm31u0c4_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm31u0c5_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u0c6_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm31u0c7_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u0c8_0
/-- The closed form of the step `xDm31_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm31u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_Dm3p x_r1 : ℂ) (hX : X = (1:ℂ) * x_Dm3p * x_r1) (h_Dm3p : x_Dm3p * ((qDm3pD w c e s ν : ℝ) :
    ℂ) = ((qDm3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3pI w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) * I) (h_r1 : x_r1 * ((qr1D w c e s ν : ℝ) : ℂ) = ((qr1R w c e s ν α β γ α₂ β₂ γ₂
    α₃ k V : ℝ) : ℂ) + ((qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm31_0D w c e s ν : ℝ) : ℂ) = ((qxDm31_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm31_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (ν : ℝ) ≠ 0 := hν
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm31u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm31u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm31_0D w c e s ν * (ν) : ℝ) : ℂ) = (((1:ℝ) * 1 * qDm3pD w c e s ν * qr1D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3pD, qr1D, qxDm31_0D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_Dm3p * x_r1) * hD0 + ((1:ℂ) * x_r1 * ((qr1D w c e s ν : ℝ) : ℂ)) *
      h_Dm3p + ((1:ℂ) * (((qDm3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3pI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_r1 - hr - I * hi + ((1:ℂ) * ((qDm3pI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- Real part of the numerator of `xDm31_1`. -/
def qxDm31_1R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm30u1i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm30u1i1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm30u1i2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm30u1i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm30u1i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxDm30u1i5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm30u1i6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm30u1i7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm30u1i8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xDm31_1`. -/
def qxDm31_1I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  -(pxDm30u1r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ))
  - pxDm30u1r1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  - pxDm30u1r2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  - pxDm30u1r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  - pxDm30u1r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  - pxDm30u1r5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  - pxDm30u1r6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  - pxDm30u1r7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  - pxDm30u1r8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xDm31_1`. -/
def qxDm31_1D (_w _c _e s ν : ℝ) : ℝ := 4320 * ν ^ (7:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c0 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxDm30u1r0 e s ν) =
      pDm3qnr0 e s ν * pr1r0 e s ν + pDm3qni0 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pDm3qni0, pDm3qnr0, pr1i0, pr1r0, pxDm30u1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c1 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxDm30u1r1 e s ν) =
      pDm3qnr1 e s ν * pr1r0 e s ν + pDm3qni1 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pDm3qni1, pDm3qnr1, pr1i0, pr1r0, pxDm30u1r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c2 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxDm30u1r2 e s ν) =
      pDm3qnr2 e s ν * pr1r0 e s ν + pDm3qni2 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pDm3qni2, pDm3qnr2, pr1i0, pr1r0, pxDm30u1r2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c3 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxDm30u1r3 e s ν) =
      pDm3qnr3 e s ν * pr1r0 e s ν + pDm3qni3 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pDm3qni3, pDm3qnr3, pr1i0, pr1r0, pxDm30u1r3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c4 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxDm30u1r4 e s ν) =
      pDm3qnr4 e s ν * pr1r0 e s ν + pDm3qni4 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pDm3qni4, pDm3qnr4, pr1i0, pr1r0, pxDm30u1r4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c5 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxDm30u1r5 e s ν) =
      pDm3qnr5 e s ν * pr1r0 e s ν + pDm3qni5 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pDm3qni5, pDm3qnr5, pr1i0, pr1r0, pxDm30u1r5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c6 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxDm30u1r6 e s ν) =
      pDm3qnr6 e s ν * pr1r0 e s ν + pDm3qni6 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pDm3qni6, pDm3qnr6, pr1i0, pr1r0, pxDm30u1r6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c7 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxDm30u1r7 e s ν) =
      pDm3qnr7 e s ν * pr1r0 e s ν + pDm3qni7 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pDm3qni7, pDm3qnr7, pr1i0, pr1r0, pxDm30u1r7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c8 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxDm30u1r8 e s ν) =
      pDm3qnr8 e s ν * pr1r0 e s ν + pDm3qni8 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pDm3qni8, pDm3qnr8, pr1i0, pr1r0, pxDm30u1r8]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c9 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxDm30u1i0 e s ν =
      pDm3qnr0 e s ν * pr1i0 e s ν - pDm3qni0 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pDm3qni0, pDm3qnr0, pr1i0, pr1r0, pxDm30u1i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c10 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxDm30u1i1 e s ν =
      pDm3qnr1 e s ν * pr1i0 e s ν - pDm3qni1 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pDm3qni1, pDm3qnr1, pr1i0, pr1r0, pxDm30u1i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c11 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxDm30u1i2 e s ν =
      pDm3qnr2 e s ν * pr1i0 e s ν - pDm3qni2 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pDm3qni2, pDm3qnr2, pr1i0, pr1r0, pxDm30u1i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c12 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxDm30u1i3 e s ν =
      pDm3qnr3 e s ν * pr1i0 e s ν - pDm3qni3 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pDm3qni3, pDm3qnr3, pr1i0, pr1r0, pxDm30u1i3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c13 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxDm30u1i4 e s ν =
      pDm3qnr4 e s ν * pr1i0 e s ν - pDm3qni4 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pDm3qni4, pDm3qnr4, pr1i0, pr1r0, pxDm30u1i4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c14 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxDm30u1i5 e s ν =
      pDm3qnr5 e s ν * pr1i0 e s ν - pDm3qni5 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pDm3qni5, pDm3qnr5, pr1i0, pr1r0, pxDm30u1i5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c15 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxDm30u1i6 e s ν =
      pDm3qnr6 e s ν * pr1i0 e s ν - pDm3qni6 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pDm3qni6, pDm3qnr6, pr1i0, pr1r0, pxDm30u1i6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c16 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxDm30u1i7 e s ν =
      pDm3qnr7 e s ν * pr1i0 e s ν - pDm3qni7 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pDm3qni7, pDm3qnr7, pr1i0, pr1r0, pxDm30u1i7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u1c17 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxDm30u1i8 e s ν =
      pDm3qnr8 e s ν * pr1i0 e s ν - pDm3qni8 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pDm3qni8, pDm3qnr8, pr1i0, pr1r0, pxDm30u1i8]; poly_rfl
/-- The real part of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem axDm31u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm31_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (ν * (fEN e ν)) =
      qDm3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qDm3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm31u1c9_0 := ixDm31u1c9 e s ν
  have hixDm31u1c10_0 := ixDm31u1c10 e s ν
  have hixDm31u1c11_0 := ixDm31u1c11 e s ν
  have hixDm31u1c12_0 := ixDm31u1c12 e s ν
  have hixDm31u1c13_0 := ixDm31u1c13 e s ν
  have hixDm31u1c14_0 := ixDm31u1c14 e s ν
  have hixDm31u1c15_0 := ixDm31u1c15 e s ν
  have hixDm31u1c16_0 := ixDm31u1c16 e s ν
  have hixDm31u1c17_0 := ixDm31u1c17 e s ν
  simp only [qDm3qI, qDm3qR, qr1I, qr1R, qxDm31_1R]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u1c9_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm31u1c10_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm31u1c11_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm31u1c12_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm31u1c13_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm31u1c14_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u1c15_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm31u1c16_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u1c17_0
/-- The imaginary part of the step `xDm31_1`. -/
@[tmio M, powerlib_domain] private theorem axDm31u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm31_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (ν * (fEN e ν)) =
      -(qDm3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
      + qDm3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm31u1c0_0 := ixDm31u1c0 e s ν
  have hixDm31u1c1_0 := ixDm31u1c1 e s ν
  have hixDm31u1c2_0 := ixDm31u1c2 e s ν
  have hixDm31u1c3_0 := ixDm31u1c3 e s ν
  have hixDm31u1c4_0 := ixDm31u1c4 e s ν
  have hixDm31u1c5_0 := ixDm31u1c5 e s ν
  have hixDm31u1c6_0 := ixDm31u1c6 e s ν
  have hixDm31u1c7_0 := ixDm31u1c7 e s ν
  have hixDm31u1c8_0 := ixDm31u1c8 e s ν
  simp only [qDm3qI, qDm3qR, qr1I, qr1R, qxDm31_1I]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u1c0_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm31u1c1_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm31u1c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm31u1c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm31u1c4_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm31u1c5_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u1c6_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm31u1c7_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u1c8_0
/-- The closed form of the step `xDm31_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm31u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_Dm3q x_r1 : ℂ) (hX : X = (1:ℂ) * x_Dm3q * star x_r1) (h_Dm3q : x_Dm3q * ((qDm3qD w c e s ν :
    ℝ) : ℂ) = ((qDm3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3qI w c e s ν α β γ α₂ β₂
    γ₂ α₃ k V : ℝ) : ℂ) * I) (h_r1 : x_r1 * ((qr1D w c e s ν : ℝ) : ℂ) = ((qr1R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm31_1D w c e s ν : ℝ) : ℂ) = ((qxDm31_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm31_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((ν : ℝ) : ℂ) * ((fEN e ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (ν * (fEN e ν) : ℝ) ≠ 0 := mul_ne_zero (hν) (fEN_ne e hν)
    exact_mod_cast h
  have hs_r1 := rep_star h_r1
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm31u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm31u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm31_1D w c e s ν * (ν * (fEN e ν)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qDm3qD w c e s ν *
      qr1D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3qD, qr1D, qxDm31_1D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_Dm3q * star x_r1) * hD0 + ((1:ℂ) * star x_r1 * ((qr1D w c e s ν :
      ℝ) : ℂ)) * h_Dm3q + ((1:ℂ) * (((qDm3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3qI w
      c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * hs_r1 - hr - I * hi + ((-1:ℂ) * ((qDm3qI w c
      e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1)
      * Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2i0 (e s ν : ℝ) : ℝ :=
  152 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν + 14760 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 195816 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 106040 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 1111968 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 280 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν
  + 38808 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 597480 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 1271464 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 1186560 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 862272 * e ^ (6:ℕ) * s * ν ^ (11:ℕ) - 72 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν
  + 25436 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 537804 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 2527428 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 3612668 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 1338336 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 376 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν
  - 7904 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 33672 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 1391168 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 5122624 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 4221936 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 1226880 * e ^ (4:ℕ) * s * ν ^ (13:ℕ)
  - 176 * e ^ (3:ℕ) * s ^ (14:ℕ) * ν - 10590 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  - 135450 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) - 261530 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 336018 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) + 491520 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 1315008 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) - 1204 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ)
  - 34032 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) - 338640 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 1273936 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ) - 1767468 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 317232 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) + 222912 * e ^ (2:ℕ) * s * ν ^ (15:ℕ)
  + 94 * e * s ^ (14:ℕ) * ν ^ (3:ℕ) - 1068 * e * s ^ (12:ℕ) * ν ^ (5:ℕ)
  - 45444 * e * s ^ (10:ℕ) * ν ^ (7:ℕ) - 162224 * e * s ^ (8:ℕ) * ν ^ (9:ℕ)
  - 438234 * e * s ^ (6:ℕ) * ν ^ (11:ℕ) - 1351908 * e * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 513216 * e * s ^ (2:ℕ) * ν ^ (15:ℕ) - 18 * s ^ (13:ℕ) * ν ^ (5:ℕ)
  + 2502 * s ^ (11:ℕ) * ν ^ (7:ℕ) + 12366 * s ^ (9:ℕ) * ν ^ (9:ℕ)
  - 200574 * s ^ (7:ℕ) * ν ^ (11:ℕ) - 946548 * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 736128 * s ^ (3:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2i1 (e s ν : ℝ) : ℝ :=
  630 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 15930 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 93690 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 13410 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 247320 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 155520 * e ^ (4:ℕ) * s * ν ^ (13:ℕ)
  + 1080 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) + 29880 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 230040 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) + 478440 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 380880 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) + 103680 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 270 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ) + 10080 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 131220 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ) + 716040 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 1543950 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ) + 1415880 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 466560 * e ^ (2:ℕ) * s * ν ^ (15:ℕ) - 180 * e * s ^ (14:ℕ) * ν ^ (3:ℕ)
  - 4320 * e * s ^ (12:ℕ) * ν ^ (5:ℕ) - 19080 * e * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 87840 * e * s ^ (8:ℕ) * ν ^ (9:ℕ) + 423900 * e * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 528480 * e * s ^ (4:ℕ) * ν ^ (13:ℕ) + 207360 * e * s ^ (2:ℕ) * ν ^ (15:ℕ)
  - 450 * s ^ (13:ℕ) * ν ^ (5:ℕ) - 13950 * s ^ (11:ℕ) * ν ^ (7:ℕ) - 136350 * s ^ (9:ℕ) * ν ^ (9:ℕ)
  - 491850 * s ^ (7:ℕ) * ν ^ (11:ℕ) - 628200 * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 259200 * s ^ (3:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2i2 (e s ν : ℝ) : ℝ :=
  152 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν + 14760 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 195816 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 106040 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 1111968 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 144 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν
  + 27000 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 426672 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 898200 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 1078416 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 540000 * e ^ (4:ℕ) * s * ν ^ (11:ℕ) - 168 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν
  + 7808 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 224496 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 1290624 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 1818872 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 226368 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 160 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν
  - 5844 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 29436 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 459428 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 2013612 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 1125216 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 113184 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  - 1356 * e * s ^ (12:ℕ) * ν ^ (3:ℕ) - 24636 * e * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 82188 * e * s ^ (8:ℕ) * ν ^ (7:ℕ) + 82092 * e * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 439944 * e * s ^ (4:ℕ) * ν ^ (11:ℕ) + 817344 * e * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 56 * s ^ (13:ℕ) * ν ^ (3:ℕ) - 1560 * s ^ (11:ℕ) * ν ^ (5:ℕ) - 43152 * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 146200 * s ^ (7:ℕ) * ν ^ (9:ℕ) + 81096 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  + 704160 * s ^ (3:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2i3 (e s ν : ℝ) : ℝ :=
  210 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 5310 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 31230 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 4470 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 82440 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 51840 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  + 180 * e * s ^ (12:ℕ) * ν ^ (3:ℕ) + 4980 * e * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 38340 * e * s ^ (8:ℕ) * ν ^ (7:ℕ) + 79740 * e * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 63480 * e * s ^ (4:ℕ) * ν ^ (11:ℕ) + 17280 * e * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 30 * s ^ (13:ℕ) * ν ^ (3:ℕ) - 330 * s ^ (11:ℕ) * ν ^ (5:ℕ) + 7110 * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 84210 * s ^ (7:ℕ) * ν ^ (9:ℕ) + 145920 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  + 69120 * s ^ (3:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2i4 (e s ν : ℝ) : ℝ :=
  -(152 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν) - 14760 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 195816 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 106040 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 1111968 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 114 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν
  - 17982 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 293742 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 821706 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 73656 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 619488 * e ^ (3:ℕ) * s * ν ^ (11:ℕ) + 73 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν
  + 575 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) - 46821 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 738755 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 2121352 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 911520 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 35 * e * s ^ (13:ℕ) * ν
  + 3495 * e * s ^ (11:ℕ) * ν ^ (3:ℕ) + 45759 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 8035 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) - 579318 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 839160 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) - 310176 * e * s * ν ^ (13:ℕ)
  - 128 * s ^ (12:ℕ) * ν ^ (3:ℕ) + 3468 * s ^ (10:ℕ) * ν ^ (5:ℕ) + 106116 * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 388804 * s ^ (6:ℕ) * ν ^ (9:ℕ) + 223212 * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 581472 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2i5 (e s ν : ℝ) : ℝ :=
  -(210 * e * s ^ (11:ℕ) * ν ^ (3:ℕ)) - 5310 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 31230 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) + 4470 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 82440 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) + 51840 * e * s * ν ^ (13:ℕ) + 30 * s ^ (12:ℕ) * ν ^ (3:ℕ)
  + 330 * s ^ (10:ℕ) * ν ^ (5:ℕ) - 7110 * s ^ (8:ℕ) * ν ^ (7:ℕ) - 84210 * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 145920 * s ^ (4:ℕ) * ν ^ (11:ℕ) - 69120 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2i6 (e s ν : ℝ) : ℝ :=
  38 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν + 3690 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 48954 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 26510 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 277992 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 2 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν
  + 3798 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 63966 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 131234 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 242568 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 54432 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) - 36 * e * s ^ (12:ℕ) * ν
  - 160 * e * s ^ (10:ℕ) * ν ^ (3:ℕ) + 13032 * e * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 138720 * e * s ^ (6:ℕ) * ν ^ (7:ℕ) + 177404 * e * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 207360 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) - 268 * s ^ (11:ℕ) * ν ^ (3:ℕ)
  - 1980 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 33996 * s ^ (7:ℕ) * ν ^ (7:ℕ) + 141980 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 152928 * s ^ (3:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2i7 (e s ν : ℝ) : ℝ :=
  -(76 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν) - 7380 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 97908 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 53020 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 555984 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 11 * e * s ^ (11:ℕ) * ν
  - 3087 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) - 61467 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 224221 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) - 17244 * e * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 148608 * e * s * ν ^ (11:ℕ) + 13 * s ^ (12:ℕ) * ν + 979 * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 4479 * s ^ (8:ℕ) * ν ^ (5:ℕ) - 126983 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 401792 * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 247104 * s ^ (2:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2i8 (e s ν : ℝ) : ℝ :=
  38 * e * s ^ (10:ℕ) * ν + 3690 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) + 48954 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 26510 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) - 277992 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) - 13 * s ^ (11:ℕ) * ν
  - 711 * s ^ (9:ℕ) * ν ^ (3:ℕ) - 2499 * s ^ (7:ℕ) * ν ^ (5:ℕ) + 92987 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 259812 * s ^ (3:ℕ) * ν ^ (9:ℕ) - 94176 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2r0 (e s ν : ℝ) : ℝ :=
  52 * e ^ (7:ℕ) * s ^ (11:ℕ) + 2844 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 9996 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 371948 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 1039248 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 376704 * e ^ (7:ℕ) * s * ν ^ (10:ℕ)
  + 156 * e ^ (6:ℕ) * s ^ (12:ℕ) + 9448 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 70848 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 694296 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 3136604 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 1343952 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 156 * e ^ (5:ℕ) * s ^ (13:ℕ) + 10897 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 145107 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 221391 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 1421987 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 3179988 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 1411776 * e ^ (5:ℕ) * s * ν ^ (12:ℕ) + 52 * e ^ (4:ℕ) * s ^ (14:ℕ)
  + 4599 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 114205 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 1037137 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 2580099 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 849964 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 25056 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 79 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ) + 25767 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 482847 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) + 2068861 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 3431214 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) + 3582072 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 466560 * e ^ (3:ℕ) * s * ν ^ (14:ℕ) - 227 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  - 5061 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 23925 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 172237 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 1284036 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 2437524 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 1085616 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  - 887 * e * s ^ (13:ℕ) * ν ^ (4:ℕ) - 13428 * e * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 5286 * e * s ^ (9:ℕ) * ν ^ (8:ℕ) - 9584 * e * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 190827 * e * s ^ (5:ℕ) * ν ^ (12:ℕ) + 733212 * e * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 388800 * e * s * ν ^ (16:ℕ) - 9 * s ^ (14:ℕ) * ν ^ (4:ℕ) - 54 * s ^ (12:ℕ) * ν ^ (6:ℕ)
  - 13392 * s ^ (10:ℕ) * ν ^ (8:ℕ) - 171702 * s ^ (8:ℕ) * ν ^ (10:ℕ)
  - 432999 * s ^ (6:ℕ) * ν ^ (12:ℕ) + 114156 * s ^ (4:ℕ) * ν ^ (14:ℕ)
  + 388800 * s ^ (2:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2r1 (e s ν : ℝ) : ℝ :=
  90 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 990 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 21330 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 252630 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 437760 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 207360 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 180 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ) + 3240 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 10800 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) - 317880 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 902340 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) - 909360 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 311040 * e ^ (3:ℕ) * s * ν ^ (14:ℕ) + 90 * e ^ (2:ℕ) * s ^ (14:ℕ) * ν ^ (2:ℕ)
  + 3240 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 39420 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 186120 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 266490 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 116640 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 900 * e * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 26640 * e * s ^ (11:ℕ) * ν ^ (6:ℕ) + 240840 * e * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 796320 * e * s ^ (7:ℕ) * ν ^ (10:ℕ) + 1283220 * e * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 1013040 * e * s ^ (3:ℕ) * ν ^ (14:ℕ) + 311040 * e * s * ν ^ (16:ℕ)
  - 90 * s ^ (14:ℕ) * ν ^ (4:ℕ) - 2250 * s ^ (12:ℕ) * ν ^ (6:ℕ) - 10530 * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 65250 * s ^ (8:ℕ) * ν ^ (10:ℕ) + 464580 * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 702000 * s ^ (4:ℕ) * ν ^ (14:ℕ) + 311040 * s ^ (2:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2r2 (e s ν : ℝ) : ℝ :=
  52 * e ^ (5:ℕ) * s ^ (11:ℕ) + 2844 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 9996 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 371948 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 1039248 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 376704 * e ^ (5:ℕ) * s * ν ^ (10:ℕ)
  + 104 * e ^ (4:ℕ) * s ^ (12:ℕ) + 6758 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 51762 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 503206 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 2318866 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 733752 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 52 * e ^ (3:ℕ) * s ^ (13:ℕ) + 4742 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 72762 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 194506 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 705670 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 1865448 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 514944 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) + 664 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  + 31886 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) + 389562 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 891538 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) - 436426 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 451224 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) - 164 * e * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 262 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) + 56634 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 363466 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) + 700594 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 673272 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) - 238464 * e * s * ν ^ (14:ℕ)
  - 628 * s ^ (12:ℕ) * ν ^ (4:ℕ) - 7164 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 45876 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 382028 * s ^ (6:ℕ) * ν ^ (10:ℕ) + 609552 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 238464 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2r3 (e s ν : ℝ) : ℝ :=
  30 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 330 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 7110 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 84210 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 145920 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 69120 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 30 * e * s ^ (13:ℕ) * ν ^ (2:ℕ) + 540 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 1800 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) - 52980 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 150390 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) - 151560 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 51840 * e * s * ν ^ (14:ℕ) + 210 * s ^ (12:ℕ) * ν ^ (4:ℕ) + 5310 * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 31230 * s ^ (8:ℕ) * ν ^ (8:ℕ) - 4470 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 82440 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 51840 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2r4 (e s ν : ℝ) : ℝ :=
  -(52 * e ^ (4:ℕ) * s ^ (11:ℕ)) - 2844 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 9996 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 371948 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 1039248 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 376704 * e ^ (4:ℕ) * s * ν ^ (10:ℕ)
  - 78 * e ^ (3:ℕ) * s ^ (12:ℕ) - 4800 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 42804 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 249240 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 1515282 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 1227960 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 26 * e ^ (2:ℕ) * s ^ (13:ℕ) - 1809 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 41079 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 333767 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 416619 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 1058076 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 661824 * e ^ (2:ℕ) * s * ν ^ (12:ℕ) + 123 * e * s ^ (12:ℕ) * ν ^ (2:ℕ)
  - 7541 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) - 180981 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 682503 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) - 723242 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 214056 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) + 9 * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 1852 * s ^ (11:ℕ) * ν ^ (4:ℕ) + 25506 * s ^ (9:ℕ) * ν ^ (6:ℕ) - 38064 * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 546179 * s ^ (5:ℕ) * ν ^ (10:ℕ) - 893988 * s ^ (3:ℕ) * ν ^ (12:ℕ) + 108864 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2r5 (e s ν : ℝ) : ℝ :=
  -(30 * e * s ^ (12:ℕ) * ν ^ (2:ℕ)) - 330 * e * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 7110 * e * s ^ (8:ℕ) * ν ^ (6:ℕ) + 84210 * e * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 145920 * e * s ^ (4:ℕ) * ν ^ (10:ℕ) + 69120 * e * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 210 * s ^ (11:ℕ) * ν ^ (4:ℕ) - 5310 * s ^ (9:ℕ) * ν ^ (6:ℕ) - 31230 * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 4470 * s ^ (5:ℕ) * ν ^ (10:ℕ) + 82440 * s ^ (3:ℕ) * ν ^ (12:ℕ) + 51840 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2r6 (e s ν : ℝ) : ℝ :=
  13 * e ^ (3:ℕ) * s ^ (11:ℕ) + 711 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 2499 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 92987 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 259812 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 94176 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  + 13 * e ^ (2:ℕ) * s ^ (12:ℕ) + 1017 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 8169 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 78029 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 375282 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 30888 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 283 * e * s ^ (11:ℕ) * ν ^ (2:ℕ) + 6489 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 32469 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) - 103733 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 349452 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 39744 * e * s * ν ^ (12:ℕ) - 23 * s ^ (12:ℕ) * ν ^ (2:ℕ)
  + 819 * s ^ (10:ℕ) * ν ^ (4:ℕ) + 17511 * s ^ (8:ℕ) * ν ^ (6:ℕ) + 11737 * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 224388 * s ^ (4:ℕ) * ν ^ (10:ℕ) + 39744 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2r7 (e s ν : ℝ) : ℝ :=
  -(26 * e ^ (2:ℕ) * s ^ (11:ℕ)) - 1422 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 4998 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 185974 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 519624 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 188352 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  - 13 * e * s ^ (12:ℕ) - 1055 * e * s ^ (10:ℕ) * ν ^ (2:ℕ) - 11859 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 29075 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) + 348772 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 308880 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 15 * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 4509 * s ^ (9:ℕ) * ν ^ (4:ℕ) - 66465 * s ^ (7:ℕ) * ν ^ (6:ℕ) - 38247 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 502380 * s ^ (3:ℕ) * ν ^ (10:ℕ) - 39744 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31u2r8 (e s ν : ℝ) : ℝ :=
  13 * e * s ^ (11:ℕ) + 711 * e * s ^ (9:ℕ) * ν ^ (2:ℕ) + 2499 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 92987 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) - 259812 * e * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 94176 * e * s * ν ^ (10:ℕ) + 38 * s ^ (10:ℕ) * ν ^ (2:ℕ) + 3690 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 48954 * s ^ (6:ℕ) * ν ^ (6:ℕ) + 26510 * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 277992 * s ^ (2:ℕ) * ν ^ (10:ℕ)
/-- Real part of the numerator of `xDm31_2`. -/
def qxDm31_2R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm31u2r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm31u2r1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm31u2r2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm31u2r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm31u2r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxDm31u2r5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm31u2r6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm31u2r7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm31u2r8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xDm31_2`. -/
def qxDm31_2I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm31u2i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm31u2i1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm31u2i2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm31u2i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm31u2i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxDm31u2i5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm31u2i6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm31u2i7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm31u2i8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xDm31_2`. -/
def qxDm31_2D (_w _c _e s ν : ℝ) : ℝ := 2160 * ν ^ (6:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c0 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2i0 e s ν =
      pDm3yi0 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yi0, pp1r0, pxDm31u2i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c1 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2i1 e s ν =
      pDm3yi1 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yi1, pp1r0, pxDm31u2i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c2 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2i2 e s ν =
      pDm3yi2 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yi2, pp1r0, pxDm31u2i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c3 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2i3 e s ν =
      pDm3yi3 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yi3, pp1r0, pxDm31u2i3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c4 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2i4 e s ν =
      pDm3yi4 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yi4, pp1r0, pxDm31u2i4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c5 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2i5 e s ν =
      pDm3yi5 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yi5, pp1r0, pxDm31u2i5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c6 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2i6 e s ν =
      pDm3yi6 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yi6, pp1r0, pxDm31u2i6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c7 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2i7 e s ν =
      pDm3yi7 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yi7, pp1r0, pxDm31u2i7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c8 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2i8 e s ν =
      pDm3yi8 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yi8, pp1r0, pxDm31u2i8]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c9 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2r0 e s ν =
      pDm3yr0 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yr0, pp1r0, pxDm31u2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c10 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2r1 e s ν =
      pDm3yr1 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yr1, pp1r0, pxDm31u2r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c11 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2r2 e s ν =
      pDm3yr2 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yr2, pp1r0, pxDm31u2r2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c12 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2r3 e s ν =
      pDm3yr3 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yr3, pp1r0, pxDm31u2r3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c13 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2r4 e s ν =
      pDm3yr4 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yr4, pp1r0, pxDm31u2r4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c14 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2r5 e s ν =
      pDm3yr5 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yr5, pp1r0, pxDm31u2r5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c15 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2r6 e s ν =
      pDm3yr6 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yr6, pp1r0, pxDm31u2r6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c16 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2r7 e s ν =
      pDm3yr7 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yr7, pp1r0, pxDm31u2r7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm31u2c17 (e s ν : ℝ) :
    ((fES e s) * pxDm31u2r8 e s ν =
      pDm3yr8 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm3yr8, pp1r0, pxDm31u2r8]; poly_rfl
/-- The real part of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem axDm31u2r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm31_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qDm3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qDm3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm31u2c9_0 := ixDm31u2c9 e s ν
  have hixDm31u2c10_0 := ixDm31u2c10 e s ν
  have hixDm31u2c11_0 := ixDm31u2c11 e s ν
  have hixDm31u2c12_0 := ixDm31u2c12 e s ν
  have hixDm31u2c13_0 := ixDm31u2c13 e s ν
  have hixDm31u2c14_0 := ixDm31u2c14 e s ν
  have hixDm31u2c15_0 := ixDm31u2c15 e s ν
  have hixDm31u2c16_0 := ixDm31u2c16 e s ν
  have hixDm31u2c17_0 := ixDm31u2c17 e s ν
  simp only [qDm3yI, qDm3yR, qp1I, qp1R, qxDm31_2R]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u2c9_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm31u2c10_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm31u2c11_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm31u2c12_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm31u2c13_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm31u2c14_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u2c15_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm31u2c16_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u2c17_0
/-- The imaginary part of the step `xDm31_2`. -/
@[tmio M, powerlib_domain] private theorem axDm31u2i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qDm3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qDm3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm31u2c0_0 := ixDm31u2c0 e s ν
  have hixDm31u2c1_0 := ixDm31u2c1 e s ν
  have hixDm31u2c2_0 := ixDm31u2c2 e s ν
  have hixDm31u2c3_0 := ixDm31u2c3 e s ν
  have hixDm31u2c4_0 := ixDm31u2c4 e s ν
  have hixDm31u2c5_0 := ixDm31u2c5 e s ν
  have hixDm31u2c6_0 := ixDm31u2c6 e s ν
  have hixDm31u2c7_0 := ixDm31u2c7 e s ν
  have hixDm31u2c8_0 := ixDm31u2c8 e s ν
  simp only [qDm3yI, qDm3yR, qp1I, qp1R, qxDm31_2I]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u2c0_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm31u2c1_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm31u2c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm31u2c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm31u2c4_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm31u2c5_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u2c6_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm31u2c7_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31u2c8_0
/-- The closed form of the step `xDm31_2` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm31u2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hes : e + s ≠ 0)
    (X x_Dm3y x_p1 : ℂ) (hX : X = (1:ℂ) * x_Dm3y * x_p1) (h_Dm3y : x_Dm3y * ((qDm3yD w c e s ν :
    ℝ) : ℂ) = ((qDm3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3yI w c e s ν α β γ α₂ β₂
    γ₂ α₃ k V : ℝ) : ℂ) * I) (h_p1 : x_p1 * ((qp1D w c e s ν : ℝ) : ℂ) = ((qp1R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qp1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm31_2D w c e s ν : ℝ) : ℂ) = ((qxDm31_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fES e s : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fES e s) : ℝ) ≠ 0 := fES_ne hes
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm31u2r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm31u2i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm31_2D w c e s ν * ((fES e s)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qDm3yD w c e s ν * qp1D
      w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3yD, qp1D, qxDm31_2D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_Dm3y * x_p1) * hD0 + ((1:ℂ) * x_p1 * ((qp1D w c e s ν : ℝ) : ℂ)) *
      h_Dm3y + ((1:ℂ) * (((qDm3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3yI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_p1 - hr - I * hi + ((1:ℂ) * ((qDm3yI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qp1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31i0 (e s ν : ℝ) : ℝ :=
  -(68 * e ^ (7:ℕ) * s ^ (10:ℕ)) - 1996 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 7236 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 362332 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 735632 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 308736 * e ^ (7:ℕ) * ν ^ (10:ℕ)
  - 136 * e ^ (6:ℕ) * s ^ (11:ℕ) - 4672 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 8352 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 806144 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 1862984 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 1003872 * e ^ (6:ℕ) * s * ν ^ (10:ℕ)
  - 68 * e ^ (5:ℕ) * s ^ (12:ℕ) - 3401 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 10819 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 475417 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 2080267 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 1076084 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 694080 * e ^ (5:ℕ) * ν ^ (12:ℕ) - 974 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 25754 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 91062 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 1596298 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 6096436 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 3569856 * e ^ (4:ℕ) * s * ν ^ (12:ℕ) - 249 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  - 16537 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) - 192537 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 33549 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 2243006 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 2741688 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) + 2263680 * e ^ (3:ℕ) * ν ^ (14:ℕ)
  - 2374 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 67198 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 666882 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) - 2488354 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 3389944 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 294048 * e ^ (2:ℕ) * s * ν ^ (14:ℕ)
  + 179 * e * s ^ (12:ℕ) * ν ^ (4:ℕ) - 2044 * e * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 78954 * e * s ^ (8:ℕ) * ν ^ (8:ℕ) - 170752 * e * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 151729 * e * s ^ (4:ℕ) * ν ^ (12:ℕ) - 933804 * e * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 160704 * e * ν ^ (16:ℕ) - 96 * s ^ (11:ℕ) * ν ^ (6:ℕ) + 2844 * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 1548 * s ^ (7:ℕ) * ν ^ (10:ℕ) - 525228 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 2070756 * s ^ (3:ℕ) * ν ^ (14:ℕ) - 1550016 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31i1 (e s ν : ℝ) : ℝ :=
  -(60 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)) - 660 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 14220 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 168420 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 291840 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 138240 * e ^ (4:ℕ) * s * ν ^ (12:ℕ)
  - 60 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) - 240 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 24840 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 230880 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 282900 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 26640 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 103680 * e ^ (3:ℕ) * ν ^ (14:ℕ) + 240 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 8640 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) + 105120 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 496320 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) + 710640 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 311040 * e ^ (2:ℕ) * s * ν ^ (14:ℕ) - 300 * e * s ^ (12:ℕ) * ν ^ (4:ℕ)
  - 6240 * e * s ^ (10:ℕ) * ν ^ (6:ℕ) - 3240 * e * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 404880 * e * s ^ (6:ℕ) * ν ^ (10:ℕ) + 1521780 * e * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 1845360 * e * s ^ (2:ℕ) * ν ^ (14:ℕ) + 725760 * e * ν ^ (16:ℕ) - 900 * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 27900 * s ^ (9:ℕ) * ν ^ (8:ℕ) - 272700 * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 983700 * s ^ (5:ℕ) * ν ^ (12:ℕ) - 1256400 * s ^ (3:ℕ) * ν ^ (14:ℕ) - 518400 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31i2 (e s ν : ℝ) : ℝ :=
  -(68 * e ^ (5:ℕ) * s ^ (10:ℕ)) - 1996 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 7236 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 362332 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 735632 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 308736 * e ^ (5:ℕ) * ν ^ (10:ℕ)
  - 68 * e ^ (4:ℕ) * s ^ (11:ℕ) - 2512 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 13176 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 585184 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 1155692 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 1487472 * e ^ (4:ℕ) * s * ν ^ (10:ℕ)
  - 678 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 1406 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 237606 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) + 1260858 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 628472 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 742464 * e ^ (3:ℕ) * ν ^ (12:ℕ)
  - 264 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) - 9964 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 40812 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 941148 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 3581876 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 1572816 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  - 2482 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) - 43686 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 129486 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) + 146702 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 326568 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) + 437184 * e * ν ^ (14:ℕ) + 92 * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 3420 * s ^ (9:ℕ) * ν ^ (6:ℕ) - 83364 * s ^ (7:ℕ) * ν ^ (8:ℕ) - 242500 * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 295272 * s ^ (3:ℕ) * ν ^ (12:ℕ) + 1494720 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31i3 (e s ν : ℝ) : ℝ :=
  -(20 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)) - 220 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 4740 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 56140 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 97280 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 46080 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  + 280 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) + 7080 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 41640 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) - 5960 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 109920 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) - 69120 * e * ν ^ (14:ℕ) - 60 * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 660 * s ^ (9:ℕ) * ν ^ (6:ℕ) + 14220 * s ^ (7:ℕ) * ν ^ (8:ℕ) + 168420 * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 291840 * s ^ (3:ℕ) * ν ^ (12:ℕ) + 138240 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31i4 (e s ν : ℝ) : ℝ :=
  68 * e ^ (4:ℕ) * s ^ (10:ℕ) + 1996 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 7236 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 362332 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 735632 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 308736 * e ^ (4:ℕ) * ν ^ (10:ℕ)
  + 68 * e ^ (3:ℕ) * s ^ (11:ℕ) + 2520 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 3744 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 327400 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 955812 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 64080 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  + 496 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 14624 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 88848 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 394688 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 1512544 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) + 339264 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  + 14 * e * s ^ (11:ℕ) * ν ^ (2:ℕ) + 5094 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 66822 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) - 133918 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 1205436 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) - 1355376 * e * s * ν ^ (12:ℕ)
  - 308 * s ^ (10:ℕ) * ν ^ (4:ℕ) + 5724 * s ^ (8:ℕ) * ν ^ (6:ℕ) + 193476 * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 647332 * s ^ (4:ℕ) * ν ^ (10:ℕ) + 326832 * s ^ (2:ℕ) * ν ^ (12:ℕ) - 478656 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31i5 (e s ν : ℝ) : ℝ :=
  20 * e * s ^ (11:ℕ) * ν ^ (2:ℕ) + 220 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 4740 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) - 56140 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 97280 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) - 46080 * e * s * ν ^ (12:ℕ) + 140 * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 3540 * s ^ (8:ℕ) * ν ^ (6:ℕ) + 20820 * s ^ (6:ℕ) * ν ^ (8:ℕ) - 2980 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 54960 * s ^ (2:ℕ) * ν ^ (12:ℕ) - 34560 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31i6 (e s ν : ℝ) : ℝ :=
  -(17 * e ^ (3:ℕ) * s ^ (10:ℕ)) - 499 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 1809 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 90583 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 183908 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 77184 * e ^ (3:ℕ) * ν ^ (10:ℕ)
  - 88 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 4500 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 91056 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 112100 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 492768 * e ^ (2:ℕ) * s * ν ^ (10:ℕ) - 65 * e * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 355 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) + 21825 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 230215 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) + 231140 * e * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 149760 * e * ν ^ (12:ℕ) - 496 * s ^ (9:ℕ) * ν ^ (4:ℕ) - 3060 * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 71112 * s ^ (5:ℕ) * ν ^ (8:ℕ) + 266060 * s ^ (3:ℕ) * ν ^ (10:ℕ) - 326016 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31i7 (e s ν : ℝ) : ℝ :=
  34 * e ^ (2:ℕ) * s ^ (10:ℕ) + 998 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 3618 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 181166 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 367816 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 154368 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  + 180 * e * s ^ (9:ℕ) * ν ^ (2:ℕ) - 540 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 53220 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) - 124260 * e * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 273840 * e * s * ν ^ (10:ℕ) + 24 * s ^ (10:ℕ) * ν ^ (2:ℕ) + 2008 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 11112 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 223896 * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 686336 * s ^ (2:ℕ) * ν ^ (10:ℕ) + 237888 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31i8 (e s ν : ℝ) : ℝ :=
  -(17 * e * s ^ (10:ℕ)) - 499 * e * s ^ (8:ℕ) * ν ^ (2:ℕ) + 1809 * e * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 90583 * e * s ^ (4:ℕ) * ν ^ (6:ℕ) + 183908 * e * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 77184 * e * ν ^ (10:ℕ) - 92 * s ^ (9:ℕ) * ν ^ (2:ℕ) - 3960 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 37836 * s ^ (5:ℕ) * ν ^ (6:ℕ) + 12160 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 218928 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31r0 (e s ν : ℝ) : ℝ :=
  368 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν + 15840 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 151344 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 48640 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 875712 * e ^ (7:ℕ) * s * ν ^ (9:ℕ) + 676 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν
  + 33580 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 348828 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 45500 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 2337104 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 97920 * e ^ (6:ℕ) * ν ^ (11:ℕ) + 248 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν
  + 19440 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 262884 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 431960 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 1566132 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 1927200 * e ^ (5:ℕ) * s * ν ^ (11:ℕ) - 60 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν
  + 2203 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 118993 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 1273989 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 2453839 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 1610492 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 2043072 * e ^ (4:ℕ) * ν ^ (13:ℕ)
  + 50 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 45802 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 845310 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 3145766 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 3761440 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 2970432 * e ^ (3:ℕ) * s * ν ^ (13:ℕ)
  - 453 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) - 10221 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 50541 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) + 313137 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 2389806 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) + 4448184 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 1202688 * e ^ (2:ℕ) * ν ^ (15:ℕ) - 1638 * e * s ^ (11:ℕ) * ν ^ (5:ℕ)
  - 22230 * e * s ^ (9:ℕ) * ν ^ (7:ℕ) + 32346 * e * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 111870 * e * s ^ (5:ℕ) * ν ^ (11:ℕ) - 273708 * e * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 704160 * e * s * ν ^ (15:ℕ) - 33 * s ^ (12:ℕ) * ν ^ (5:ℕ) - 588 * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 31194 * s ^ (8:ℕ) * ν ^ (9:ℕ) - 348144 * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 786333 * s ^ (4:ℕ) * ν ^ (13:ℕ) + 386532 * s ^ (2:ℕ) * ν ^ (15:ℕ) + 855360 * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31r1 (e s ν : ℝ) : ℝ :=
  420 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 10620 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 62460 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 8940 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 164880 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 103680 * e ^ (4:ℕ) * ν ^ (13:ℕ)
  + 480 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 11280 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 48240 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 177360 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 456720 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 241920 * e ^ (3:ℕ) * s * ν ^ (13:ℕ)
  + 60 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) + 1920 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 17640 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) + 18960 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 318660 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) - 632880 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 311040 * e ^ (2:ℕ) * ν ^ (15:ℕ) + 1680 * e * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 48480 * e * s ^ (9:ℕ) * ν ^ (7:ℕ) + 411840 * e * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 1134240 * e * s ^ (5:ℕ) * ν ^ (11:ℕ) + 1218480 * e * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 449280 * e * s * ν ^ (15:ℕ) - 180 * s ^ (12:ℕ) * ν ^ (5:ℕ) - 4500 * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 21060 * s ^ (8:ℕ) * ν ^ (9:ℕ) + 130500 * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 929160 * s ^ (4:ℕ) * ν ^ (13:ℕ) + 1404000 * s ^ (2:ℕ) * ν ^ (15:ℕ) + 622080 * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31r2 (e s ν : ℝ) : ℝ :=
  368 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν + 15840 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 151344 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 48640 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 875712 * e ^ (5:ℕ) * s * ν ^ (9:ℕ) + 352 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν
  + 19808 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 200256 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 289376 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 2173408 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 370368 * e ^ (4:ℕ) * ν ^ (11:ℕ) - 16 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν
  + 4860 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 85452 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 117620 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 1363836 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 1746480 * e ^ (3:ℕ) * s * ν ^ (11:ℕ) + 1098 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 56078 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 676854 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 1257834 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 1430152 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 1029312 * e ^ (2:ℕ) * ν ^ (13:ℕ) - 304 * e * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 460 * e * s ^ (9:ℕ) * ν ^ (5:ℕ) + 98988 * e * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 564740 * e * s ^ (5:ℕ) * ν ^ (9:ℕ) + 815716 * e * s ^ (3:ℕ) * ν ^ (11:ℕ)
  + 694800 * e * s * ν ^ (13:ℕ) - 1126 * s ^ (10:ℕ) * ν ^ (5:ℕ) - 10818 * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 116742 * s ^ (6:ℕ) * ν ^ (9:ℕ) + 795386 * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 1176984 * s ^ (2:ℕ) * ν ^ (13:ℕ) - 528768 * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31r3 (e s ν : ℝ) : ℝ :=
  140 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 3540 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 20820 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 2980 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 54960 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 34560 * e ^ (2:ℕ) * ν ^ (13:ℕ)
  + 40 * e * s ^ (11:ℕ) * ν ^ (3:ℕ) + 440 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 9480 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) - 112280 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 194560 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) - 92160 * e * s * ν ^ (13:ℕ)
  + 420 * s ^ (10:ℕ) * ν ^ (5:ℕ) + 10620 * s ^ (8:ℕ) * ν ^ (7:ℕ) + 62460 * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 8940 * s ^ (4:ℕ) * ν ^ (11:ℕ) - 164880 * s ^ (2:ℕ) * ν ^ (13:ℕ) - 103680 * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31r4 (e s ν : ℝ) : ℝ :=
  -(368 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν) - 15840 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 151344 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 48640 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 875712 * e ^ (4:ℕ) * s * ν ^ (9:ℕ) - 304 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν
  - 15792 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 178032 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 158416 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 800736 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 105408 * e ^ (3:ℕ) * ν ^ (11:ℕ) + 64 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν
  + 636 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 29388 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 412412 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 555876 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 1208976 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 432 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 8888 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) - 275424 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 838104 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) - 303008 * e * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 614592 * e * ν ^ (13:ℕ) + 10 * s ^ (11:ℕ) * ν ^ (3:ℕ) + 3578 * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 49530 * s ^ (7:ℕ) * ν ^ (7:ℕ) - 67586 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 854140 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 1086192 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31r5 (e s ν : ℝ) : ℝ :=
  -(140 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)) - 3540 * e * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 20820 * e * s ^ (6:ℕ) * ν ^ (7:ℕ) + 2980 * e * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 54960 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 34560 * e * ν ^ (13:ℕ) + 20 * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 220 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 4740 * s ^ (7:ℕ) * ν ^ (7:ℕ) - 56140 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 97280 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 46080 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31r6 (e s ν : ℝ) : ℝ :=
  92 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν + 3960 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 37836 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 12160 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 218928 * e ^ (3:ℕ) * s * ν ^ (9:ℕ) + 7 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν
  + 1509 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 12921 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 133313 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 502428 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 160704 * e ^ (2:ℕ) * ν ^ (11:ℕ) + 500 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 11520 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) + 57780 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 166120 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) - 385680 * e * s * ν ^ (11:ℕ) - 41 * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 1653 * s ^ (8:ℕ) * ν ^ (5:ℕ) + 32937 * s ^ (6:ℕ) * ν ^ (7:ℕ) + 6319 * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 455196 * s ^ (2:ℕ) * ν ^ (11:ℕ) + 88128 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31r7 (e s ν : ℝ) : ℝ :=
  -(184 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν) - 7920 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 75672 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 24320 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 437856 * e ^ (2:ℕ) * s * ν ^ (9:ℕ) + 10 * e * s ^ (10:ℕ) * ν
  - 1010 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) - 14730 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 42730 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) + 318520 * e * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 83520 * e * ν ^ (11:ℕ) - 4 * s ^ (9:ℕ) * ν ^ (3:ℕ) - 8460 * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 128892 * s ^ (5:ℕ) * ν ^ (7:ℕ) - 99940 * s ^ (3:ℕ) * ν ^ (9:ℕ) + 711696 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm31r8 (e s ν : ℝ) : ℝ :=
  92 * e * s ^ (9:ℕ) * ν + 3960 * e * s ^ (7:ℕ) * ν ^ (3:ℕ) + 37836 * e * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 12160 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 218928 * e * s * ν ^ (9:ℕ) - 17 * s ^ (10:ℕ) * ν
  - 499 * s ^ (8:ℕ) * ν ^ (3:ℕ) + 1809 * s ^ (6:ℕ) * ν ^ (5:ℕ) + 90583 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 183908 * s ^ (2:ℕ) * ν ^ (9:ℕ) - 77184 * ν ^ (11:ℕ)
/-- Real part of the numerator of `xDm31`. -/
def qxDm31R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm31r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm31r1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm31r2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm31r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm31r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxDm31r5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm31r6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm31r7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm31r8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xDm31`. -/
def qxDm31I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm31i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm31i1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm31i2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm31i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm31i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxDm31i5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm31i6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm31i7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm31i8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xDm31`. -/
def qxDm31D (_w _c _e s ν : ℝ) : ℝ := 3840 * ν ^ (7:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c0 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31i0 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0r0 e s ν - 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r0 e s ν
      + 16 * ν * pxDm31u2i0 e s ν) := by
  simp only [fS1, fS9, pxDm30u0r0, pxDm30u1r0, pxDm31i0, pxDm31u2i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c1 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31i1 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0r1 e s ν - 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r1 e s ν
      + 16 * ν * pxDm31u2i1 e s ν) := by
  simp only [fS1, fS9, pxDm30u0r1, pxDm30u1r1, pxDm31i1, pxDm31u2i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c2 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31i2 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0r2 e s ν - 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r2 e s ν
      + 16 * ν * pxDm31u2i2 e s ν) := by
  simp only [fS1, fS9, pxDm30u0r2, pxDm30u1r2, pxDm31i2, pxDm31u2i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c3 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31i3 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0r3 e s ν - 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r3 e s ν
      + 16 * ν * pxDm31u2i3 e s ν) := by
  simp only [fS1, fS9, pxDm30u0r3, pxDm30u1r3, pxDm31i3, pxDm31u2i3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c4 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31i4 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0r4 e s ν - 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r4 e s ν
      + 16 * ν * pxDm31u2i4 e s ν) := by
  simp only [fS1, fS9, pxDm30u0r4, pxDm30u1r4, pxDm31i4, pxDm31u2i4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c5 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31i5 e s ν =
      -((fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pDm3pni3 e s ν) - 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r5 e s ν
      + 16 * ν * pxDm31u2i5 e s ν) := by
  simp only [fS1, fS9, pDm3pni3, pxDm30u1r5, pxDm31i5, pxDm31u2i5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c6 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31i6 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0r6 e s ν - 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r6 e s ν
      + 16 * ν * pxDm31u2i6 e s ν) := by
  simp only [fS1, fS9, pxDm30u0r6, pxDm30u1r6, pxDm31i6, pxDm31u2i6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c7 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31i7 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0r7 e s ν - 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r7 e s ν
      + 16 * ν * pxDm31u2i7 e s ν) := by
  simp only [fS1, fS9, pxDm30u0r7, pxDm30u1r7, pxDm31i7, pxDm31u2i7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c8 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31i8 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0r8 e s ν - 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1r8 e s ν
      + 16 * ν * pxDm31u2i8 e s ν) := by
  simp only [fS1, fS9, pxDm30u0r8, pxDm30u1r8, pxDm31i8, pxDm31u2i8]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c9 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31r0 e s ν =
      -((fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0i0 e s ν)
      + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i0 e s ν + 16 * ν * pxDm31u2r0 e s ν) := by
  simp only [fS1, fS9, pxDm30u0i0, pxDm30u1i0, pxDm31r0, pxDm31u2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c10 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31r1 e s ν =
      -((fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0i1 e s ν)
      + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i1 e s ν + 16 * ν * pxDm31u2r1 e s ν) := by
  simp only [fS1, fS9, pxDm30u0i1, pxDm30u1i1, pxDm31r1, pxDm31u2r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c11 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31r2 e s ν =
      -((fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0i2 e s ν)
      + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i2 e s ν + 16 * ν * pxDm31u2r2 e s ν) := by
  simp only [fS1, fS9, pxDm30u0i2, pxDm30u1i2, pxDm31r2, pxDm31u2r2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c12 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31r3 e s ν =
      -((fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0i3 e s ν)
      + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i3 e s ν + 16 * ν * pxDm31u2r3 e s ν) := by
  simp only [fS1, fS9, pxDm30u0i3, pxDm30u1i3, pxDm31r3, pxDm31u2r3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c13 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31r4 e s ν =
      -((fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0i4 e s ν)
      + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i4 e s ν + 16 * ν * pxDm31u2r4 e s ν) := by
  simp only [fS1, fS9, pxDm30u0i4, pxDm30u1i4, pxDm31r4, pxDm31u2r4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c14 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31r5 e s ν =
      -((fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pDm3pnr3 e s ν) + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i5 e s ν
      + 16 * ν * pxDm31u2r5 e s ν) := by
  simp only [fS1, fS9, pDm3pnr3, pxDm30u1i5, pxDm31r5, pxDm31u2r5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c15 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31r6 e s ν =
      -((fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0i6 e s ν)
      + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i6 e s ν + 16 * ν * pxDm31u2r6 e s ν) := by
  simp only [fS1, fS9, pxDm30u0i6, pxDm30u1i6, pxDm31r6, pxDm31u2r6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c16 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31r7 e s ν =
      -((fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0i7 e s ν)
      + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i7 e s ν + 16 * ν * pxDm31u2r7 e s ν) := by
  simp only [fS1, fS9, pxDm30u0i7, pxDm30u1i7, pxDm31r7, pxDm31u2r7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem ixDm31c17 (e s ν : ℝ) :
    (9 * (fS1 s ν) * pxDm31r8 e s ν =
      -((fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm30u0i8 e s ν)
      + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm30u1i8 e s ν + 16 * ν * pxDm31u2r8 e s ν) := by
  simp only [fS1, fS9, pxDm30u0i8, pxDm30u1i8, pxDm31r8, pxDm31u2r8]; poly_rfl
/-- The real part of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem axDm31r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (9 * (fS1 s ν)) =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * qxDm31_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 8 * (fS9 s ν) ^ (2:ℕ) * qxDm31_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 16 * ν * qxDm31_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm31c9_0 := ixDm31c9 e s ν
  have hixDm31c10_0 := ixDm31c10 e s ν
  have hixDm31c11_0 := ixDm31c11 e s ν
  have hixDm31c12_0 := ixDm31c12 e s ν
  have hixDm31c13_0 := ixDm31c13 e s ν
  have hixDm31c14_0 := ixDm31c14 e s ν
  have hixDm31c15_0 := ixDm31c15 e s ν
  have hixDm31c16_0 := ixDm31c16 e s ν
  have hixDm31c17_0 := ixDm31c17 e s ν
  simp only [qxDm31R, qxDm31_0R, qxDm31_1R, qxDm31_2R]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31c9_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm31c10_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm31c11_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm31c12_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm31c13_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm31c14_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31c15_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm31c16_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31c17_0
/-- The imaginary part of the step `xDm31`. -/
@[tmio M, powerlib_domain] private theorem axDm31i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (9 * (fS1 s ν)) =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * qxDm31_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 8 * (fS9 s ν) ^ (2:ℕ) * qxDm31_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 16 * ν * qxDm31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm31c0_0 := ixDm31c0 e s ν
  have hixDm31c1_0 := ixDm31c1 e s ν
  have hixDm31c2_0 := ixDm31c2 e s ν
  have hixDm31c3_0 := ixDm31c3 e s ν
  have hixDm31c4_0 := ixDm31c4 e s ν
  have hixDm31c5_0 := ixDm31c5 e s ν
  have hixDm31c6_0 := ixDm31c6 e s ν
  have hixDm31c7_0 := ixDm31c7 e s ν
  have hixDm31c8_0 := ixDm31c8 e s ν
  simp only [qxDm31I, qxDm31_0I, qxDm31_1I, qxDm31_2I]
  linear_combination (norm := poly_rfl)
      w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31c0_0 + w ^ (2:ℕ) * c * β₂ * V ^
      (2:ℕ) * hixDm31c1_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm31c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm31c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm31c4_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm31c5_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31c6_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm31c7_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm31c8_0
/-- The closed form of the step `xDm31` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm31 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_xDm31_0 x_xDm31_1 x_xDm31_2 : ℂ) (hX : X = (1:ℂ) * x_xDm31_0 + (1:ℂ) * x_xDm31_1 + (1:ℂ) *
    x_xDm31_2) (h_xDm31_0 : x_xDm31_0 * ((qxDm31_0D w c e s ν : ℝ) : ℂ) = ((qxDm31_0R w c e s ν α β
    γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxDm31_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_xDm31_1 : x_xDm31_1 * ((qxDm31_1D w c e s ν : ℝ) : ℂ) = ((qxDm31_1R w c e s ν α β γ α₂ β₂ γ₂
    α₃ k V : ℝ) : ℂ) + ((qxDm31_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xDm31_2 :
    x_xDm31_2 * ((qxDm31_2D w c e s ν : ℝ) : ℂ) = ((qxDm31_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) + ((qxDm31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm31D w c e s ν : ℝ) : ℂ) = ((qxDm31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : ((9:ℂ) * ((fS1 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (9 * (fS1 s ν) : ℝ) ≠ 0 := mul_ne_zero ((by norm_num : (9:ℝ) ≠ 0)) (fS1_ne s hν)
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm31r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm31i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm31D w c e s ν * (9 * (fS1 s ν)) : ℝ) : ℂ) = (((1:ℝ) * (fS1 s ν) * (fS9 s ν) ^
      (2:ℕ) * qxDm31_0D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qxDm31D, qxDm31_0D]; poly_rfl)
  push_cast at hD0
  have hD1 : ((qxDm31D w c e s ν * (9 * (fS1 s ν)) : ℝ) : ℂ) = (((8:ℝ) * (fS9 s ν) ^ (2:ℕ) *
      qxDm31_1D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qxDm31D, qxDm31_1D]; poly_rfl)
  push_cast at hD1
  have hD2 : ((qxDm31D w c e s ν * (9 * (fS1 s ν)) : ℝ) : ℂ) = (((16:ℝ) * ν * qxDm31_2D w c e s ν :
      ℝ) : ℂ) :=
    congrArg _ (by simp only [qxDm31D, qxDm31_2D]; poly_rfl)
  push_cast at hD2
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_xDm31_0) * hD0 + ((1:ℂ) * ((fS1 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ)
      ^ (2:ℕ)) * h_xDm31_0 + ((1:ℂ) * x_xDm31_1) * hD1 + ((8:ℂ) * ((fS9 s ν : ℝ) : ℂ) ^ (2:ℕ)) *
      h_xDm31_1 + ((1:ℂ) * x_xDm31_2) * hD2 + ((16:ℂ) * ((ν : ℝ) : ℂ)) * h_xDm31_2 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0i0 (e s ν : ℝ) : ℝ :=
  -(368 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν) - 10144 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 42176 * e ^ (9:ℕ) * s * ν ^ (5:ℕ) - 632 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν
  - 21704 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) - 114784 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 61312 * e ^ (8:ℕ) * ν ^ (7:ℕ) + 312 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν
  - 1504 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) - 44324 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 83008 * e ^ (7:ℕ) * s * ν ^ (7:ℕ) + 1048 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν
  + 22420 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ) + 97128 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 47344 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ) + 28288 * e ^ (6:ℕ) * ν ^ (9:ℕ)
  + 472 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν + 13660 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 88440 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 141028 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 98176 * e ^ (5:ℕ) * s * ν ^ (9:ℕ) + 1700 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 31616 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 153636 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 209792 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 102272 * e ^ (4:ℕ) * ν ^ (11:ℕ)
  + 404 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 12884 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 89200 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 158452 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 138432 * e ^ (3:ℕ) * s * ν ^ (11:ℕ) + 796 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 6944 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 19792 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 34416 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 12672 * e ^ (2:ℕ) * ν ^ (13:ℕ)
  - 68 * e * s ^ (9:ℕ) * ν ^ (5:ℕ) - 464 * e * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 376 * e * s ^ (5:ℕ) * ν ^ (9:ℕ) - 16756 * e * s ^ (3:ℕ) * ν ^ (11:ℕ)
  - 576 * e * s * ν ^ (13:ℕ) + 144 * s ^ (8:ℕ) * ν ^ (7:ℕ) - 1620 * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 15012 * s ^ (4:ℕ) * ν ^ (11:ℕ) - 13248 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0i1 (e s ν : ℝ) : ℝ :=
  -(540 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)) - 9900 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 20880 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ) - 11520 * e ^ (6:ℕ) * ν ^ (9:ℕ)
  - 720 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 13680 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 36000 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 23040 * e ^ (5:ℕ) * s * ν ^ (9:ℕ)
  + 180 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 3420 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 10440 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 30240 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 23040 * e ^ (4:ℕ) * ν ^ (11:ℕ) + 360 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 7200 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) + 25560 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 41760 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 23040 * e ^ (3:ℕ) * s * ν ^ (11:ℕ)
  + 360 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 7740 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 35460 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) + 62640 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 34560 * e ^ (2:ℕ) * ν ^ (13:ℕ) + 360 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 7920 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) + 39240 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 77760 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) + 46080 * e * s * ν ^ (13:ℕ) + 180 * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 3780 * s ^ (6:ℕ) * ν ^ (9:ℕ) + 15120 * s ^ (4:ℕ) * ν ^ (11:ℕ) + 11520 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0i2 (e s ν : ℝ) : ℝ :=
  -(368 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν) - 10144 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 42176 * e ^ (7:ℕ) * s * ν ^ (5:ℕ) - 356 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν
  - 14628 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) - 85392 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 38720 * e ^ (6:ℕ) * ν ^ (7:ℕ) + 392 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν
  + 2936 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) - 24056 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 75200 * e ^ (5:ℕ) * s * ν ^ (7:ℕ) + 380 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν
  + 8524 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ) + 27688 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 58112 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ) - 29056 * e ^ (4:ℕ) * ν ^ (9:ℕ)
  + 1432 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 16696 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 17312 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 2048 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  + 328 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 9260 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 51956 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 52688 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 9664 * e ^ (2:ℕ) * ν ^ (11:ℕ) + 1040 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 13392 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) + 31224 * e * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 35072 * e * s * ν ^ (11:ℕ) - 52 * s ^ (8:ℕ) * ν ^ (5:ℕ) + 380 * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 9640 * s ^ (4:ℕ) * ν ^ (9:ℕ) + 25408 * s ^ (2:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0i3 (e s ν : ℝ) : ℝ :=
  -(180 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)) - 3300 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 6960 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ) - 3840 * e ^ (4:ℕ) * ν ^ (9:ℕ)
  - 120 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 2280 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 6000 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 3840 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  + 60 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 840 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 2340 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 6960 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 3840 * e ^ (2:ℕ) * ν ^ (11:ℕ) - 120 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 2280 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) - 6000 * e * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 3840 * e * s * ν ^ (11:ℕ) + 60 * s ^ (8:ℕ) * ν ^ (5:ℕ) + 1020 * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 960 * s ^ (4:ℕ) * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0i4 (e s ν : ℝ) : ℝ :=
  368 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν + 10144 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  + 42176 * e ^ (6:ℕ) * s * ν ^ (5:ℕ) + 500 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν
  + 15924 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) + 78480 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 30656 * e ^ (5:ℕ) * ν ^ (7:ℕ) - 104 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν
  + 1528 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) + 28448 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  + 26816 * e ^ (4:ℕ) * s * ν ^ (7:ℕ) - 236 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν
  - 4628 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ) - 7424 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 7008 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ) + 26240 * e ^ (3:ℕ) * ν ^ (9:ℕ)
  - 612 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 4188 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 7152 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 19776 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  - 236 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) - 5128 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 23348 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) - 71472 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) - 4416 * e * ν ^ (11:ℕ)
  - 508 * s ^ (7:ℕ) * ν ^ (5:ℕ) - 5348 * s ^ (5:ℕ) * ν ^ (7:ℕ) - 25456 * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 4416 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0i5 (e s ν : ℝ) : ℝ :=
  180 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ) + 3300 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 6960 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ) + 3840 * e ^ (3:ℕ) * ν ^ (9:ℕ)
  + 180 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 3300 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 6960 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 3840 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  + 180 * e * s ^ (6:ℕ) * ν ^ (5:ℕ) + 3300 * e * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 6960 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 3840 * e * ν ^ (11:ℕ) + 180 * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 3300 * s ^ (5:ℕ) * ν ^ (7:ℕ) + 6960 * s ^ (3:ℕ) * ν ^ (9:ℕ) + 3840 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0i6 (e s ν : ℝ) : ℝ :=
  -(92 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν) - 2536 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 10544 * e ^ (5:ℕ) * s * ν ^ (5:ℕ) - 20 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν
  - 1888 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) - 14000 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 4032 * e ^ (4:ℕ) * ν ^ (7:ℕ) + 72 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν
  + 788 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) - 4316 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 21232 * e ^ (3:ℕ) * s * ν ^ (7:ℕ) + 212 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 212 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 20656 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 4032 * e ^ (2:ℕ) * ν ^ (9:ℕ) + 72 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 880 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) - 1780 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 10688 * e * s * ν ^ (9:ℕ)
  + 232 * s ^ (6:ℕ) * ν ^ (5:ℕ) + 1676 * s ^ (4:ℕ) * ν ^ (7:ℕ) - 6656 * s ^ (2:ℕ) * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0i7 (e s ν : ℝ) : ℝ :=
  184 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν + 5072 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  + 21088 * e ^ (4:ℕ) * s * ν ^ (5:ℕ) + 112 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν
  + 4424 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) + 24544 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 4032 * e ^ (3:ℕ) * ν ^ (7:ℕ) - 72 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν
  - 464 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) + 8528 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  + 25120 * e ^ (2:ℕ) * s * ν ^ (7:ℕ) + 112 * e * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 4424 * e * s ^ (4:ℕ) * ν ^ (5:ℕ) + 24544 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) + 4032 * e * ν ^ (9:ℕ)
  - 72 * s ^ (7:ℕ) * ν ^ (3:ℕ) - 648 * s ^ (5:ℕ) * ν ^ (5:ℕ) + 3456 * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 4032 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0i8 (e s ν : ℝ) : ℝ :=
  -(92 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν) - 2536 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 10544 * e ^ (3:ℕ) * s * ν ^ (5:ℕ) - 92 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν
  - 2536 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) - 10544 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 92 * e * s ^ (5:ℕ) * ν ^ (3:ℕ) - 2536 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) - 10544 * e * s * ν ^ (7:ℕ)
  - 92 * s ^ (6:ℕ) * ν ^ (3:ℕ) - 2536 * s ^ (4:ℕ) * ν ^ (5:ℕ) - 10544 * s ^ (2:ℕ) * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0r0 (e s ν : ℝ) : ℝ :=
  -(164 * e ^ (9:ℕ) * s ^ (6:ℕ)) - 3716 * e ^ (9:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 9328 * e ^ (9:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 26624 * e ^ (9:ℕ) * ν ^ (6:ℕ)
  - 492 * e ^ (8:ℕ) * s ^ (7:ℕ) - 12532 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 56696 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 12256 * e ^ (8:ℕ) * s * ν ^ (6:ℕ)
  - 492 * e ^ (7:ℕ) * s ^ (8:ℕ) - 14533 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 102817 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 203708 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 74432 * e ^ (7:ℕ) * ν ^ (8:ℕ) - 164 * e ^ (6:ℕ) * s ^ (9:ℕ)
  - 6059 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 69207 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 251564 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 131552 * e ^ (6:ℕ) * s * ν ^ (8:ℕ)
  - 67 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 10714 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 90123 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 111652 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 64576 * e ^ (5:ℕ) * ν ^ (10:ℕ) + 275 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 3344 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 4455 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 85900 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 62176 * e ^ (4:ℕ) * s * ν ^ (10:ℕ)
  + 802 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 8015 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 22621 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 134508 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 62400 * e ^ (3:ℕ) * ν ^ (12:ℕ) + 502 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 9397 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 57863 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 140108 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 83040 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  + 377 * e * s ^ (8:ℕ) * ν ^ (6:ℕ) + 4360 * e * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 13643 * e * s ^ (4:ℕ) * ν ^ (10:ℕ) + 51780 * e * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 25920 * e * ν ^ (14:ℕ) + 63 * s ^ (9:ℕ) * ν ^ (6:ℕ) + 486 * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 5643 * s ^ (5:ℕ) * ν ^ (10:ℕ) + 31140 * s ^ (3:ℕ) * ν ^ (12:ℕ) + 25920 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0r1 (e s ν : ℝ) : ℝ :=
  -(180 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)) - 3060 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 2880 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 360 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 7200 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 25560 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 41760 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 23040 * e ^ (5:ℕ) * ν ^ (10:ℕ)
  - 180 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 4860 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 36360 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 77760 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 46080 * e ^ (4:ℕ) * s * ν ^ (10:ℕ) - 720 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 13680 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 36000 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 23040 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 540 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 10620 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 33120 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 23040 * e ^ (2:ℕ) * s * ν ^ (12:ℕ) - 360 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 6480 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) - 10440 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 18720 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) + 23040 * e * ν ^ (14:ℕ) + 180 * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 4140 * s ^ (7:ℕ) * ν ^ (8:ℕ) + 22680 * s ^ (5:ℕ) * ν ^ (10:ℕ) + 41760 * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 23040 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0r2 (e s ν : ℝ) : ℝ :=
  -(164 * e ^ (7:ℕ) * s ^ (6:ℕ)) - 3716 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 9328 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 26624 * e ^ (7:ℕ) * ν ^ (6:ℕ)
  - 328 * e ^ (6:ℕ) * s ^ (7:ℕ) - 8772 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 41436 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 592 * e ^ (6:ℕ) * s * ν ^ (6:ℕ)
  - 164 * e ^ (5:ℕ) * s ^ (8:ℕ) - 6046 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 52858 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 106456 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 10880 * e ^ (5:ℕ) * ν ^ (8:ℕ) - 886 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 23086 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 113648 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 42848 * e ^ (4:ℕ) * s * ν ^ (8:ℕ) + 104 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 2744 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 47264 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 97664 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 53248 * e ^ (3:ℕ) * ν ^ (10:ℕ)
  - 140 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 10136 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 67996 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 58000 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 268 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) + 3138 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 1878 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) - 536 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 15744 * e * ν ^ (12:ℕ)
  + 418 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 4178 * s ^ (5:ℕ) * ν ^ (8:ℕ) + 4216 * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 15744 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0r3 (e s ν : ℝ) : ℝ :=
  -(60 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)) - 1020 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 960 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 60 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 1200 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 4260 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 6960 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 3840 * e ^ (3:ℕ) * ν ^ (10:ℕ)
  - 240 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 4320 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 7920 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 3840 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  - 60 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) - 1200 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 4260 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) - 6960 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 3840 * e * ν ^ (12:ℕ)
  - 180 * s ^ (7:ℕ) * ν ^ (6:ℕ) - 3300 * s ^ (5:ℕ) * ν ^ (8:ℕ) - 6960 * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 3840 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0r4 (e s ν : ℝ) : ℝ :=
  164 * e ^ (6:ℕ) * s ^ (6:ℕ) + 3716 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  + 9328 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) - 26624 * e ^ (6:ℕ) * ν ^ (6:ℕ)
  + 328 * e ^ (5:ℕ) * s ^ (7:ℕ) + 8124 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 33012 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 7184 * e ^ (5:ℕ) * s * ν ^ (6:ℕ)
  + 164 * e ^ (4:ℕ) * s ^ (8:ℕ) + 5056 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 35884 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 49936 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 18944 * e ^ (4:ℕ) * ν ^ (8:ℕ) + 670 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 14918 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 46720 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 48672 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) + 22 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 3202 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 24708 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 50896 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 45568 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  + 342 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) + 6794 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 13708 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 55856 * e * s * ν ^ (10:ℕ) - 142 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 1690 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 7460 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 10288 * s ^ (2:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0r5 (e s ν : ℝ) : ℝ :=
  60 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 1020 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 960 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 60 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 1020 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 960 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 60 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) + 1020 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 960 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 60 * s ^ (8:ℕ) * ν ^ (4:ℕ) + 1020 * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 960 * s ^ (4:ℕ) * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0r6 (e s ν : ℝ) : ℝ :=
  -(41 * e ^ (5:ℕ) * s ^ (6:ℕ)) - 929 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 2332 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 6656 * e ^ (5:ℕ) * ν ^ (6:ℕ)
  - 41 * e ^ (4:ℕ) * s ^ (7:ℕ) - 1253 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 6544 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 2768 * e ^ (4:ℕ) * s * ν ^ (6:ℕ)
  - 334 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ) - 5422 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 12008 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) + 9280 * e ^ (3:ℕ) * ν ^ (8:ℕ)
  - 10 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 1534 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 12332 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 5392 * e ^ (2:ℕ) * s * ν ^ (8:ℕ)
  - 293 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) - 4493 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 9676 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) + 2624 * e * ν ^ (10:ℕ) + 31 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 281 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 5788 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 2624 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0r7 (e s ν : ℝ) : ℝ :=
  82 * e ^ (4:ℕ) * s ^ (6:ℕ) + 1858 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  + 4664 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) - 13312 * e ^ (4:ℕ) * ν ^ (6:ℕ)
  + 82 * e ^ (3:ℕ) * s ^ (7:ℕ) + 2182 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 8876 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 9424 * e ^ (3:ℕ) * s * ν ^ (6:ℕ)
  + 406 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ) + 6070 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 8552 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) - 13312 * e ^ (2:ℕ) * ν ^ (8:ℕ)
  + 82 * e * s ^ (7:ℕ) * ν ^ (2:ℕ) + 2182 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 8876 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 9424 * e * s * ν ^ (8:ℕ) + 324 * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 4212 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 3888 * s ^ (2:ℕ) * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u0r8 (e s ν : ℝ) : ℝ :=
  -(41 * e ^ (3:ℕ) * s ^ (6:ℕ)) - 929 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 2332 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 6656 * e ^ (3:ℕ) * ν ^ (6:ℕ)
  - 41 * e ^ (2:ℕ) * s ^ (7:ℕ) - 929 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 2332 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 6656 * e ^ (2:ℕ) * s * ν ^ (6:ℕ)
  - 41 * e * s ^ (6:ℕ) * ν ^ (2:ℕ) - 929 * e * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 2332 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) + 6656 * e * ν ^ (8:ℕ) - 41 * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 929 * s ^ (5:ℕ) * ν ^ (4:ℕ) - 2332 * s ^ (3:ℕ) * ν ^ (6:ℕ) + 6656 * s * ν ^ (8:ℕ)
/-- Real part of the numerator of `xDm32_0`. -/
def qxDm32_0R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm32u0r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm32u0r1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm32u0r2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm32u0r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm32u0r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxDm32u0r5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm32u0r6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm32u0r7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm32u0r8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xDm32_0`. -/
def qxDm32_0I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm32u0i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm32u0i1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm32u0i2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm32u0i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm32u0i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxDm32u0i5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm32u0i6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm32u0i7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm32u0i8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xDm32_0`. -/
def qxDm32_0D (_w c _e s ν : ℝ) : ℝ := 34560 * c * ν ^ (8:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^
    (2:ℕ) * (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c0 (e s ν : ℝ) :
    (pxDm32u0i0 e s ν =
      pDm3pnr0 e s ν * pr2r0 e s ν) := by
  simp only [pDm3pnr0, pr2r0, pxDm32u0i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c1 (e s ν : ℝ) :
    (pxDm32u0i1 e s ν =
      pDm3pnr1 e s ν * pr2r0 e s ν) := by
  simp only [pDm3pnr1, pr2r0, pxDm32u0i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c2 (e s ν : ℝ) :
    (pxDm32u0i2 e s ν =
      pDm3pnr2 e s ν * pr2r0 e s ν) := by
  simp only [pDm3pnr2, pr2r0, pxDm32u0i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c3 (e s ν : ℝ) :
    (pxDm32u0i3 e s ν =
      pDm3pnr3 e s ν * pr2r0 e s ν) := by
  simp only [pDm3pnr3, pr2r0, pxDm32u0i3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c4 (e s ν : ℝ) :
    (pxDm32u0i4 e s ν =
      pDm3pnr4 e s ν * pr2r0 e s ν) := by
  simp only [pDm3pnr4, pr2r0, pxDm32u0i4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c5 (e s ν : ℝ) :
    (pxDm32u0i5 e s ν =
      pDm3pnr5 e s ν * pr2r0 e s ν) := by
  simp only [pDm3pnr5, pr2r0, pxDm32u0i5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c6 (e s ν : ℝ) :
    (pxDm32u0i6 e s ν =
      pDm3pnr6 e s ν * pr2r0 e s ν) := by
  simp only [pDm3pnr6, pr2r0, pxDm32u0i6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c7 (e s ν : ℝ) :
    (pxDm32u0i7 e s ν =
      pDm3pnr7 e s ν * pr2r0 e s ν) := by
  simp only [pDm3pnr7, pr2r0, pxDm32u0i7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c8 (e s ν : ℝ) :
    (pxDm32u0i8 e s ν =
      pDm3pnr8 e s ν * pr2r0 e s ν) := by
  simp only [pDm3pnr8, pr2r0, pxDm32u0i8]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c9 (e s ν : ℝ) :
    (pxDm32u0r0 e s ν =
      -(pDm3pni0 e s ν * pr2r0 e s ν)) := by
  simp only [pDm3pni0, pr2r0, pxDm32u0r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c10 (e s ν : ℝ) :
    (pxDm32u0r1 e s ν =
      -(pDm3pni1 e s ν * pr2r0 e s ν)) := by
  simp only [pDm3pni1, pr2r0, pxDm32u0r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c11 (e s ν : ℝ) :
    (pxDm32u0r2 e s ν =
      -(pDm3pni2 e s ν * pr2r0 e s ν)) := by
  simp only [pDm3pni2, pr2r0, pxDm32u0r2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c12 (e s ν : ℝ) :
    (pxDm32u0r3 e s ν =
      -(pDm3pni3 e s ν * pr2r0 e s ν)) := by
  simp only [pDm3pni3, pr2r0, pxDm32u0r3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c13 (e s ν : ℝ) :
    (pxDm32u0r4 e s ν =
      -(pDm3pni4 e s ν * pr2r0 e s ν)) := by
  simp only [pDm3pni4, pr2r0, pxDm32u0r4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c14 (e s ν : ℝ) :
    (pxDm32u0r5 e s ν =
      -(pDm3pni5 e s ν * pr2r0 e s ν)) := by
  simp only [pDm3pni5, pr2r0, pxDm32u0r5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c15 (e s ν : ℝ) :
    (pxDm32u0r6 e s ν =
      -(pDm3pni6 e s ν * pr2r0 e s ν)) := by
  simp only [pDm3pni6, pr2r0, pxDm32u0r6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c16 (e s ν : ℝ) :
    (pxDm32u0r7 e s ν =
      -(pDm3pni7 e s ν * pr2r0 e s ν)) := by
  simp only [pDm3pni7, pr2r0, pxDm32u0r7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u0c17 (e s ν : ℝ) :
    (pxDm32u0r8 e s ν =
      -(pDm3pni8 e s ν * pr2r0 e s ν)) := by
  simp only [pDm3pni8, pr2r0, pxDm32u0r8]; poly_rfl
/-- The real part of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem axDm32u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qDm3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qDm3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm32u0c9_0 := ixDm32u0c9 e s ν
  have hixDm32u0c10_0 := ixDm32u0c10 e s ν
  have hixDm32u0c11_0 := ixDm32u0c11 e s ν
  have hixDm32u0c12_0 := ixDm32u0c12 e s ν
  have hixDm32u0c13_0 := ixDm32u0c13 e s ν
  have hixDm32u0c14_0 := ixDm32u0c14 e s ν
  have hixDm32u0c15_0 := ixDm32u0c15 e s ν
  have hixDm32u0c16_0 := ixDm32u0c16 e s ν
  have hixDm32u0c17_0 := ixDm32u0c17 e s ν
  simp only [qDm3pI, qDm3pR, qr2I, qr2R, qxDm32_0R]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u0c9_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm32u0c10_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm32u0c11_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm32u0c12_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm32u0c13_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm32u0c14_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u0c15_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm32u0c16_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u0c17_0
/-- The imaginary part of the step `xDm32_0`. -/
@[tmio M, powerlib_domain] private theorem axDm32u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qDm3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qDm3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm32u0c0_0 := ixDm32u0c0 e s ν
  have hixDm32u0c1_0 := ixDm32u0c1 e s ν
  have hixDm32u0c2_0 := ixDm32u0c2 e s ν
  have hixDm32u0c3_0 := ixDm32u0c3 e s ν
  have hixDm32u0c4_0 := ixDm32u0c4 e s ν
  have hixDm32u0c5_0 := ixDm32u0c5 e s ν
  have hixDm32u0c6_0 := ixDm32u0c6 e s ν
  have hixDm32u0c7_0 := ixDm32u0c7 e s ν
  have hixDm32u0c8_0 := ixDm32u0c8 e s ν
  simp only [qDm3pI, qDm3pR, qr2I, qr2R, qxDm32_0I]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u0c0_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm32u0c1_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm32u0c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm32u0c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm32u0c4_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm32u0c5_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u0c6_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm32u0c7_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u0c8_0
/-- The closed form of the step `xDm32_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm32u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_Dm3p x_r2 :
    ℂ) (hX : X = (1:ℂ) * x_Dm3p * x_r2) (h_Dm3p : x_Dm3p * ((qDm3pD w c e s ν : ℝ) : ℂ) = ((qDm3pR
    w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ)
    * I) (h_r2 : x_r2 * ((qr2D w c e s ν : ℝ) : ℂ) = ((qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    ℂ) + ((qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm32_0D w c e s ν : ℝ) : ℂ) = ((qxDm32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm32u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm32u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm32_0D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qDm3pD w c e s ν * qr2D w c
      e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3pD, qr2D, qxDm32_0D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_Dm3p * x_r2) * hD0 + ((1:ℂ) * x_r2 * ((qr2D w c e s ν : ℝ) : ℂ)) *
      h_Dm3p + ((1:ℂ) * (((qDm3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3pI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_r2 - hr - I * hi + ((1:ℂ) * ((qDm3pI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1i0 (e s ν : ℝ) : ℝ :=
  264 * e ^ (9:ℕ) * s ^ (7:ℕ) * ν + 5652 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 11052 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 26736 * e ^ (9:ℕ) * s * ν ^ (7:ℕ)
  + 644 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν + 15464 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 52788 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 11680 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 17248 * e ^ (8:ℕ) * ν ^ (9:ℕ) + 348 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν
  + 11253 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 72981 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 118320 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 15744 * e ^ (7:ℕ) * s * ν ^ (9:ℕ)
  - 180 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν - 1541 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 29299 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 154608 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 73360 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 6112 * e ^ (6:ℕ) * ν ^ (11:ℕ)
  - 148 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν - 3406 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 7038 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) + 47252 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 81944 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 63312 * e ^ (5:ℕ) * s * ν ^ (11:ℕ)
  - 585 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) - 8956 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 18115 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 50376 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 73328 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 29408 * e ^ (4:ℕ) * ν ^ (13:ℕ)
  - 161 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 4346 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 20724 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 25151 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 58304 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 7008 * e ^ (3:ℕ) * s * ν ^ (13:ℕ)
  - 495 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) - 7203 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 36216 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) - 75240 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 31584 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) + 6048 * e ^ (2:ℕ) * ν ^ (15:ℕ)
  - 13 * e * s ^ (11:ℕ) * ν ^ (5:ℕ) - 592 * e * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 2697 * e * s ^ (7:ℕ) * ν ^ (9:ℕ) - 5074 * e * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 32980 * e * s ^ (3:ℕ) * ν ^ (13:ℕ) - 13824 * e * s * ν ^ (15:ℕ) - 90 * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 432 * s ^ (8:ℕ) * ν ^ (9:ℕ) - 4266 * s ^ (6:ℕ) * ν ^ (11:ℕ) - 23796 * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 19872 * s ^ (2:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1i1 (e s ν : ℝ) : ℝ :=
  225 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 3870 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 4185 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 2340 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 2880 * e ^ (6:ℕ) * ν ^ (11:ℕ) + 360 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 6840 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) + 18360 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 17640 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 5760 * e ^ (5:ℕ) * s * ν ^ (11:ℕ)
  + 45 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 1620 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 16425 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 33930 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 24840 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 5760 * e ^ (4:ℕ) * ν ^ (13:ℕ)
  - 90 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 1350 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 2250 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 13950 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 16200 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 5760 * e ^ (3:ℕ) * s * ν ^ (13:ℕ)
  - 90 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) - 1575 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 1620 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) + 9765 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 18540 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) + 8640 * e ^ (2:ℕ) * ν ^ (15:ℕ)
  - 90 * e * s ^ (11:ℕ) * ν ^ (5:ℕ) - 1710 * e * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 4590 * e * s ^ (7:ℕ) * ν ^ (9:ℕ) - 4410 * e * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 1440 * e * s ^ (3:ℕ) * ν ^ (13:ℕ) - 135 * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 2970 * s ^ (8:ℕ) * ν ^ (9:ℕ) - 14175 * s ^ (6:ℕ) * ν ^ (11:ℕ) - 19980 * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 8640 * s ^ (2:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1i2 (e s ν : ℝ) : ℝ :=
  264 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν + 5652 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 11052 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 26736 * e ^ (7:ℕ) * s * ν ^ (7:ℕ)
  + 418 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν + 10594 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 38184 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 15032 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 10640 * e ^ (6:ℕ) * ν ^ (9:ℕ) + 44 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν
  + 3662 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 38262 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 66524 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 16720 * e ^ (5:ℕ) * s * ν ^ (9:ℕ)
  - 110 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν - 1458 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 13022 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 82354 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 10200 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 9184 * e ^ (4:ℕ) * ν ^ (11:ℕ)
  - 290 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 164 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 29598 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 58528 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 29056 * e ^ (3:ℕ) * s * ν ^ (11:ℕ) - 112 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 2388 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 986 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 42650 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) + 42816 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 1456 * e ^ (2:ℕ) * ν ^ (13:ℕ) - 334 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 3562 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) - 3012 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 3056 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) + 19040 * e * s * ν ^ (13:ℕ) - 2 * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 512 * s ^ (8:ℕ) * ν ^ (7:ℕ) - 3414 * s ^ (6:ℕ) * ν ^ (9:ℕ) - 1520 * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 17584 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1i3 (e s ν : ℝ) : ℝ :=
  75 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 1290 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 1395 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 780 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 960 * e ^ (4:ℕ) * ν ^ (11:ℕ) + 60 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 1140 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) + 3060 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 2940 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 960 * e ^ (3:ℕ) * s * ν ^ (11:ℕ)
  - 15 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) - 75 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 2955 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 5115 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 1140 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 960 * e ^ (2:ℕ) * ν ^ (13:ℕ)
  + 60 * e * s ^ (9:ℕ) * ν ^ (5:ℕ) + 1140 * e * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 3060 * e * s ^ (5:ℕ) * ν ^ (9:ℕ) + 2940 * e * s ^ (3:ℕ) * ν ^ (11:ℕ)
  + 960 * e * s * ν ^ (13:ℕ) - 15 * s ^ (10:ℕ) * ν ^ (5:ℕ) - 150 * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 1665 * s ^ (6:ℕ) * ν ^ (9:ℕ) + 3720 * s ^ (4:ℕ) * ν ^ (11:ℕ) + 1920 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1i4 (e s ν : ℝ) : ℝ :=
  -(264 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν) - 5652 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 11052 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 26736 * e ^ (6:ℕ) * s * ν ^ (7:ℕ)
  - 398 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν - 9794 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 38604 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 12968 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 16240 * e ^ (5:ℕ) * ν ^ (9:ℕ) - 4 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  - 2002 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 32982 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 93184 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 13600 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  + 130 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν + 2591 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 550 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 45131 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 45748 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 2528 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  + 455 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 7232 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 13161 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 21904 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 28288 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 4 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 1225 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 6330 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 2905 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) - 8300 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) - 6096 * e * ν ^ (13:ℕ)
  - 27 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 1518 * s ^ (7:ℕ) * ν ^ (7:ℕ) + 8901 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 17460 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 6096 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1i5 (e s ν : ℝ) : ℝ :=
  -(75 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)) - 1290 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 1395 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 780 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 960 * e ^ (3:ℕ) * ν ^ (11:ℕ) - 45 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 990 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 4725 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 6660 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) - 2880 * e ^ (2:ℕ) * s * ν ^ (11:ℕ)
  + 30 * e * s ^ (10:ℕ) * ν ^ (3:ℕ) + 375 * e * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 2040 * e * s ^ (6:ℕ) * ν ^ (7:ℕ) - 6045 * e * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 4620 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) - 960 * e * ν ^ (13:ℕ) + 75 * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 1290 * s ^ (7:ℕ) * ν ^ (7:ℕ) + 1395 * s ^ (5:ℕ) * ν ^ (9:ℕ) - 780 * s ^ (3:ℕ) * ν ^ (11:ℕ)
  - 960 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1i6 (e s ν : ℝ) : ℝ :=
  66 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν + 1413 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 2763 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 6684 * e ^ (5:ℕ) * s * ν ^ (7:ℕ)
  + 48 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν + 1431 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 5895 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 4596 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 1008 * e ^ (4:ℕ) * ν ^ (9:ℕ) - 18 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  + 33 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 4662 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 9423 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 11388 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 3 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 1548 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 10467 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 8292 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 1008 * e ^ (2:ℕ) * ν ^ (11:ℕ) - 18 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 33 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) + 3249 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 6660 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) - 4704 * e * s * ν ^ (11:ℕ) - 51 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 117 * s ^ (6:ℕ) * ν ^ (7:ℕ) + 4572 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 3696 * s ^ (2:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1i7 (e s ν : ℝ) : ℝ :=
  -(132 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν) - 2826 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 5526 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 13368 * e ^ (4:ℕ) * s * ν ^ (7:ℕ)
  - 86 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν - 2462 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 12000 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 4808 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 4816 * e ^ (3:ℕ) * ν ^ (9:ℕ) + 46 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  + 466 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 6708 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 27320 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 12208 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  + 112 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) + 166 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 9354 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) - 6608 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 2800 * e * ν ^ (11:ℕ)
  + 10 * s ^ (9:ℕ) * ν ^ (3:ℕ) + 400 * s ^ (7:ℕ) * ν ^ (5:ℕ) - 210 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 14000 * s ^ (3:ℕ) * ν ^ (9:ℕ) + 2800 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1i8 (e s ν : ℝ) : ℝ :=
  66 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν + 1413 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 2763 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 6684 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  + 38 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν + 1031 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 6105 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 9404 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 3808 * e ^ (2:ℕ) * ν ^ (9:ℕ) - 28 * e * s ^ (9:ℕ) * ν - 448 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 1929 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) + 13325 * e * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 2876 * e * s * ν ^ (9:ℕ) - 66 * s ^ (8:ℕ) * ν ^ (3:ℕ) - 1413 * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 2763 * s ^ (4:ℕ) * ν ^ (7:ℕ) + 6684 * s ^ (2:ℕ) * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1r0 (e s ν : ℝ) : ℝ :=
  56 * e ^ (9:ℕ) * s ^ (8:ℕ) + 764 * e ^ (9:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 6684 * e ^ (9:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 32176 * e ^ (9:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 7616 * e ^ (9:ℕ) * ν ^ (8:ℕ) + 168 * e ^ (8:ℕ) * s ^ (9:ℕ)
  + 3054 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 6156 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 78042 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 36600 * e ^ (8:ℕ) * s * ν ^ (8:ℕ)
  + 168 * e ^ (7:ℕ) * s ^ (10:ℕ) + 4360 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 20269 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 7683 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 84548 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 20288 * e ^ (7:ℕ) * ν ^ (10:ℕ)
  + 56 * e ^ (6:ℕ) * s ^ (11:ℕ) + 2564 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 32037 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 90467 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 19546 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 23784 * e ^ (6:ℕ) * s * ν ^ (10:ℕ)
  + 444 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 12713 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 66416 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) + 71655 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 29684 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 20224 * e ^ (5:ℕ) * ν ^ (12:ℕ)
  - 50 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 799 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 25104 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 108493 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 104350 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 36312 * e ^ (4:ℕ) * s * ν ^ (12:ℕ)
  + 249 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) + 9060 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 49026 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 62943 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 95748 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) + 16320 * e ^ (3:ℕ) * ν ^ (14:ℕ)
  - 133 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 1912 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 7632 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) - 2359 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 43730 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 32136 * e ^ (2:ℕ) * s * ν ^ (14:ℕ)
  - 27 * e * s ^ (10:ℕ) * ν ^ (6:ℕ) + 651 * e * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 2115 * e * s ^ (6:ℕ) * ν ^ (10:ℕ) - 9711 * e * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 13692 * e * s ^ (2:ℕ) * ν ^ (14:ℕ) + 8640 * e * ν ^ (16:ℕ) - 27 * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 315 * s ^ (9:ℕ) * ν ^ (8:ℕ) - 3753 * s ^ (7:ℕ) * ν ^ (10:ℕ) - 14229 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 2124 * s ^ (3:ℕ) * ν ^ (14:ℕ) + 8640 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1r1 (e s ν : ℝ) : ℝ :=
  45 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 450 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 4995 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 11160 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 5760 * e ^ (6:ℕ) * s * ν ^ (10:ℕ) + 90 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 1350 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 2250 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 13950 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 16200 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 5760 * e ^ (5:ℕ) * ν ^ (12:ℕ) + 45 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 1260 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 9585 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 15570 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 7200 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 360 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) + 6840 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 18360 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 17640 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 5760 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) + 315 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 6390 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 23355 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 28800 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 11520 * e ^ (2:ℕ) * s * ν ^ (14:ℕ)
  + 270 * e * s ^ (10:ℕ) * ν ^ (6:ℕ) + 5490 * e * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 20610 * e * s ^ (6:ℕ) * ν ^ (10:ℕ) + 31590 * e * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 21960 * e * s ^ (2:ℕ) * ν ^ (14:ℕ) + 5760 * e * ν ^ (16:ℕ) - 45 * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 900 * s ^ (9:ℕ) * ν ^ (8:ℕ) - 2745 * s ^ (7:ℕ) * ν ^ (10:ℕ) + 2790 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 10440 * s ^ (3:ℕ) * ν ^ (14:ℕ) + 5760 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1r2 (e s ν : ℝ) : ℝ :=
  56 * e ^ (7:ℕ) * s ^ (8:ℕ) + 764 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 6684 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 32176 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 7616 * e ^ (7:ℕ) * ν ^ (8:ℕ) + 112 * e ^ (6:ℕ) * s ^ (9:ℕ)
  + 2143 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 3828 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 58727 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 20468 * e ^ (6:ℕ) * s * ν ^ (8:ℕ)
  + 56 * e ^ (5:ℕ) * s ^ (10:ℕ) + 1914 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 12886 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 5476 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 67344 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 2240 * e ^ (5:ℕ) * ν ^ (10:ℕ)
  + 539 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 11492 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 30027 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 58126 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 28600 * e ^ (4:ℕ) * s * ν ^ (10:ℕ) + 4 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 1878 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 18728 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 16606 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 15480 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 15232 * e ^ (3:ℕ) * ν ^ (12:ℕ) + 364 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 9859 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 41568 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 18565 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 13508 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  - 52 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) + 20 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 6606 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) + 15398 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 19688 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) - 5376 * e * ν ^ (14:ℕ) - 63 * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 510 * s ^ (7:ℕ) * ν ^ (8:ℕ) + 7713 * s ^ (5:ℕ) * ν ^ (10:ℕ) + 17964 * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 5376 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1r3 (e s ν : ℝ) : ℝ :=
  15 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 150 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 1665 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 3720 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 1920 * e ^ (4:ℕ) * s * ν ^ (10:ℕ) + 15 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 225 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 375 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 2325 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 2700 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 960 * e ^ (3:ℕ) * ν ^ (12:ℕ) + 90 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 1440 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 270 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 4500 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 2880 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  + 15 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) + 225 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 375 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) - 2325 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 2700 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) - 960 * e * ν ^ (14:ℕ) + 75 * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 1290 * s ^ (7:ℕ) * ν ^ (8:ℕ) + 1395 * s ^ (5:ℕ) * ν ^ (10:ℕ) - 780 * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 960 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1r4 (e s ν : ℝ) : ℝ :=
  -(56 * e ^ (6:ℕ) * s ^ (8:ℕ)) - 764 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 6684 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 32176 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 7616 * e ^ (6:ℕ) * ν ^ (8:ℕ) - 112 * e ^ (5:ℕ) * s ^ (9:ℕ)
  - 2173 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 768 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 44057 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 41228 * e ^ (5:ℕ) * s * ν ^ (8:ℕ)
  - 56 * e ^ (4:ℕ) * s ^ (10:ℕ) - 1934 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 17406 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 24704 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 52864 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 13440 * e ^ (4:ℕ) * ν ^ (10:ℕ)
  - 444 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 11064 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 44838 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 21810 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 12408 * e ^ (3:ℕ) * s * ν ^ (10:ℕ) + 81 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 569 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 10375 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 42099 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 22852 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 8384 * e ^ (2:ℕ) * ν ^ (12:ℕ) + 154 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 1439 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) - 14016 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 23099 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) - 10676 * e * s * ν ^ (12:ℕ) + 11 * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 683 * s ^ (8:ℕ) * ν ^ (6:ℕ) + 2253 * s ^ (6:ℕ) * ν ^ (8:ℕ) - 1279 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 19060 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1r5 (e s ν : ℝ) : ℝ :=
  -(15 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)) - 150 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 1665 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 3720 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 1920 * e ^ (3:ℕ) * s * ν ^ (10:ℕ) - 15 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 300 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 915 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 930 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 3480 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 1920 * e ^ (2:ℕ) * ν ^ (12:ℕ) - 135 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 2430 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) - 4455 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 2160 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 15 * s ^ (10:ℕ) * ν ^ (4:ℕ) + 150 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 1665 * s ^ (6:ℕ) * ν ^ (8:ℕ) - 3720 * s ^ (4:ℕ) * ν ^ (10:ℕ) - 1920 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1r6 (e s ν : ℝ) : ℝ :=
  14 * e ^ (5:ℕ) * s ^ (8:ℕ) + 191 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 1671 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 8044 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 1904 * e ^ (5:ℕ) * ν ^ (8:ℕ) + 14 * e ^ (4:ℕ) * s ^ (9:ℕ)
  + 308 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 375 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 9853 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 1084 * e ^ (4:ℕ) * s * ν ^ (8:ℕ)
  + 127 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 1696 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 2019 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 16988 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 2800 * e ^ (3:ℕ) * ν ^ (10:ℕ) + 10 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 517 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 1086 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 15809 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 188 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 113 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) + 1505 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 348 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) - 8944 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 896 * e * ν ^ (12:ℕ)
  - 4 * s ^ (9:ℕ) * ν ^ (4:ℕ) + 209 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 1461 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 5956 * s ^ (3:ℕ) * ν ^ (10:ℕ) + 896 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1r7 (e s ν : ℝ) : ℝ :=
  -(28 * e ^ (4:ℕ) * s ^ (8:ℕ)) - 382 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 3342 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 16088 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 3808 * e ^ (4:ℕ) * ν ^ (8:ℕ) - 28 * e ^ (3:ℕ) * s ^ (9:ℕ)
  - 631 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 780 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 12371 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 12548 * e ^ (3:ℕ) * s * ν ^ (8:ℕ)
  - 241 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 4540 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 6639 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 28268 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 1792 * e ^ (2:ℕ) * ν ^ (10:ℕ) + 8 * e * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 433 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) - 4452 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 4577 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 8588 * e * s * ν ^ (10:ℕ) - 15 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 1530 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 7335 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 10380 * s ^ (2:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u1r8 (e s ν : ℝ) : ℝ :=
  14 * e ^ (3:ℕ) * s ^ (8:ℕ) + 191 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 1671 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 8044 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 1904 * e ^ (3:ℕ) * ν ^ (8:ℕ) + 14 * e ^ (2:ℕ) * s ^ (9:ℕ)
  + 323 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 1155 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 2518 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 11464 * e ^ (2:ℕ) * s * ν ^ (8:ℕ)
  + 118 * e * s ^ (8:ℕ) * ν ^ (2:ℕ) + 2635 * e * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 7197 * e * s ^ (4:ℕ) * ν ^ (6:ℕ) - 5324 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 1904 * e * ν ^ (10:ℕ)
  - 14 * s ^ (9:ℕ) * ν ^ (2:ℕ) - 191 * s ^ (7:ℕ) * ν ^ (4:ℕ) + 1671 * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 8044 * s ^ (3:ℕ) * ν ^ (8:ℕ) - 1904 * s * ν ^ (10:ℕ)
/-- Real part of the numerator of `xDm32_1`. -/
def qxDm32_1R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm32u1r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm32u1r1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm32u1r2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm32u1r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm32u1r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxDm32u1r5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm32u1r6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm32u1r7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm32u1r8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xDm32_1`. -/
def qxDm32_1I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm32u1i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm32u1i1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm32u1i2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm32u1i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm32u1i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxDm32u1i5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm32u1i6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm32u1i7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm32u1i8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xDm32_1`. -/
def qxDm32_1D (_w c _e s ν : ℝ) : ℝ := 4320 * c * ν ^ (8:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ)
    * (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c0 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1i0 e s ν =
      pDm3qnr0 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pDm3qnr0, pr2r0, pxDm32u1i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c1 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1i1 e s ν =
      pDm3qnr1 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pDm3qnr1, pr2r0, pxDm32u1i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c2 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1i2 e s ν =
      pDm3qnr2 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pDm3qnr2, pr2r0, pxDm32u1i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c3 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1i3 e s ν =
      pDm3qnr3 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pDm3qnr3, pr2r0, pxDm32u1i3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c4 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1i4 e s ν =
      pDm3qnr4 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pDm3qnr4, pr2r0, pxDm32u1i4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c5 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1i5 e s ν =
      pDm3qnr5 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pDm3qnr5, pr2r0, pxDm32u1i5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c6 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1i6 e s ν =
      pDm3qnr6 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pDm3qnr6, pr2r0, pxDm32u1i6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c7 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1i7 e s ν =
      pDm3qnr7 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pDm3qnr7, pr2r0, pxDm32u1i7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c8 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1i8 e s ν =
      pDm3qnr8 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pDm3qnr8, pr2r0, pxDm32u1i8]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c9 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1r0 e s ν =
      -(pDm3qni0 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pDm3qni0, pr2r0, pxDm32u1r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c10 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1r1 e s ν =
      -(pDm3qni1 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pDm3qni1, pr2r0, pxDm32u1r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c11 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1r2 e s ν =
      -(pDm3qni2 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pDm3qni2, pr2r0, pxDm32u1r2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c12 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1r3 e s ν =
      -(pDm3qni3 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pDm3qni3, pr2r0, pxDm32u1r3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c13 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1r4 e s ν =
      -(pDm3qni4 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pDm3qni4, pr2r0, pxDm32u1r4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c14 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1r5 e s ν =
      -(pDm3qni5 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pDm3qni5, pr2r0, pxDm32u1r5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c15 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1r6 e s ν =
      -(pDm3qni6 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pDm3qni6, pr2r0, pxDm32u1r6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c16 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1r7 e s ν =
      -(pDm3qni7 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pDm3qni7, pr2r0, pxDm32u1r7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u1c17 (e s ν : ℝ) :
    ((fEN e ν) * pxDm32u1r8 e s ν =
      -(pDm3qni8 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pDm3qni8, pr2r0, pxDm32u1r8]; poly_rfl
/-- The real part of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem axDm32u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fEN e ν)) =
      qDm3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qDm3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm32u1c9_0 := ixDm32u1c9 e s ν
  have hixDm32u1c10_0 := ixDm32u1c10 e s ν
  have hixDm32u1c11_0 := ixDm32u1c11 e s ν
  have hixDm32u1c12_0 := ixDm32u1c12 e s ν
  have hixDm32u1c13_0 := ixDm32u1c13 e s ν
  have hixDm32u1c14_0 := ixDm32u1c14 e s ν
  have hixDm32u1c15_0 := ixDm32u1c15 e s ν
  have hixDm32u1c16_0 := ixDm32u1c16 e s ν
  have hixDm32u1c17_0 := ixDm32u1c17 e s ν
  simp only [qDm3qI, qDm3qR, qr2I, qr2R, qxDm32_1R]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u1c9_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm32u1c10_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm32u1c11_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm32u1c12_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm32u1c13_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm32u1c14_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u1c15_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm32u1c16_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u1c17_0
/-- The imaginary part of the step `xDm32_1`. -/
@[tmio M, powerlib_domain] private theorem axDm32u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fEN e ν)) =
      -(qDm3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
      + qDm3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm32u1c0_0 := ixDm32u1c0 e s ν
  have hixDm32u1c1_0 := ixDm32u1c1 e s ν
  have hixDm32u1c2_0 := ixDm32u1c2 e s ν
  have hixDm32u1c3_0 := ixDm32u1c3 e s ν
  have hixDm32u1c4_0 := ixDm32u1c4 e s ν
  have hixDm32u1c5_0 := ixDm32u1c5 e s ν
  have hixDm32u1c6_0 := ixDm32u1c6 e s ν
  have hixDm32u1c7_0 := ixDm32u1c7 e s ν
  have hixDm32u1c8_0 := ixDm32u1c8 e s ν
  simp only [qDm3qI, qDm3qR, qr2I, qr2R, qxDm32_1I]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u1c0_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm32u1c1_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm32u1c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm32u1c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm32u1c4_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm32u1c5_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u1c6_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm32u1c7_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u1c8_0
/-- The closed form of the step `xDm32_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm32u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_Dm3q x_r2 : ℂ) (hX : X = (1:ℂ) * x_Dm3q * star x_r2) (h_Dm3q : x_Dm3q * ((qDm3qD w c e s ν :
    ℝ) : ℂ) = ((qDm3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3qI w c e s ν α β γ α₂ β₂
    γ₂ α₃ k V : ℝ) : ℂ) * I) (h_r2 : x_r2 * ((qr2D w c e s ν : ℝ) : ℂ) = ((qr2R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm32_1D w c e s ν : ℝ) : ℂ) = ((qxDm32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fEN e ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fEN e ν) : ℝ) ≠ 0 := fEN_ne e hν
    exact_mod_cast h
  have hs_r2 := rep_star h_r2
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm32u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm32u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm32_1D w c e s ν * ((fEN e ν)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qDm3qD w c e s ν * qr2D
      w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3qD, qr2D, qxDm32_1D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_Dm3q * star x_r2) * hD0 + ((1:ℂ) * star x_r2 * ((qr2D w c e s ν :
      ℝ) : ℂ)) * h_Dm3q + ((1:ℂ) * (((qDm3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3qI w
      c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * hs_r2 - hr - I * hi + ((-1:ℂ) * ((qDm3qI w c
      e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1)
      * Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2i0 (e s ν : ℝ) : ℝ :=
  -(152 * e ^ (9:ℕ) * s ^ (9:ℕ) * ν) - 14760 * e ^ (9:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 195816 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 106040 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 1111968 * e ^ (9:ℕ) * s * ν ^ (9:ℕ) - 280 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν
  - 38808 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 597480 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 1271464 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 1186560 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 862272 * e ^ (8:ℕ) * ν ^ (11:ℕ) + 72 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν
  - 25588 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 552564 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 2723244 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 3718708 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 226368 * e ^ (7:ℕ) * s * ν ^ (11:ℕ) + 376 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν
  + 7624 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) - 72480 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 1988648 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 6394088 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 3035376 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 364608 * e ^ (6:ℕ) * ν ^ (13:ℕ)
  + 176 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν + 10662 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 110014 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) - 276274 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 2863446 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) - 4104188 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  - 2653344 * e ^ (5:ℕ) * s * ν ^ (13:ℕ) + 1580 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  + 41936 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) + 304968 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 117232 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) - 3355156 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 3904704 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) - 1449792 * e ^ (4:ℕ) * ν ^ (15:ℕ)
  + 82 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ) + 11658 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 180894 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ) + 423754 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 102216 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ) + 860388 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ)
  - 801792 * e ^ (3:ℕ) * s * ν ^ (15:ℕ) + 1222 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ)
  + 31530 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ) + 326274 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  + 1474510 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ) + 2714016 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 1053360 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) - 222912 * e ^ (2:ℕ) * ν ^ (17:ℕ)
  - 94 * e * s ^ (13:ℕ) * ν ^ (5:ℕ) + 1068 * e * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 45444 * e * s ^ (9:ℕ) * ν ^ (9:ℕ) + 162224 * e * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 438234 * e * s ^ (5:ℕ) * ν ^ (13:ℕ) + 1351908 * e * s ^ (3:ℕ) * ν ^ (15:ℕ)
  + 513216 * e * s * ν ^ (17:ℕ) + 18 * s ^ (12:ℕ) * ν ^ (7:ℕ) - 2502 * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 12366 * s ^ (8:ℕ) * ν ^ (11:ℕ) + 200574 * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 946548 * s ^ (4:ℕ) * ν ^ (15:ℕ) + 736128 * s ^ (2:ℕ) * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2i1 (e s ν : ℝ) : ℝ :=
  -(630 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)) - 15930 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 93690 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 13410 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 247320 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 155520 * e ^ (6:ℕ) * ν ^ (13:ℕ)
  - 1080 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 29880 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 230040 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 478440 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 380880 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 103680 * e ^ (5:ℕ) * s * ν ^ (13:ℕ)
  - 270 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) - 10710 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 147150 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) - 809730 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 1530540 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) - 1168560 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 311040 * e ^ (4:ℕ) * ν ^ (15:ℕ) + 180 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ)
  + 3240 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) - 10800 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 317880 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ) - 902340 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 909360 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) - 311040 * e ^ (3:ℕ) * s * ν ^ (15:ℕ)
  + 180 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) + 3870 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 5130 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ) - 224190 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 915750 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ) - 1156680 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ)
  - 466560 * e ^ (2:ℕ) * ν ^ (17:ℕ) + 180 * e * s ^ (13:ℕ) * ν ^ (5:ℕ)
  + 4320 * e * s ^ (11:ℕ) * ν ^ (7:ℕ) + 19080 * e * s ^ (9:ℕ) * ν ^ (9:ℕ)
  - 87840 * e * s ^ (7:ℕ) * ν ^ (11:ℕ) - 423900 * e * s ^ (5:ℕ) * ν ^ (13:ℕ)
  - 528480 * e * s ^ (3:ℕ) * ν ^ (15:ℕ) - 207360 * e * s * ν ^ (17:ℕ)
  + 450 * s ^ (12:ℕ) * ν ^ (7:ℕ) + 13950 * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 136350 * s ^ (8:ℕ) * ν ^ (11:ℕ) + 491850 * s ^ (6:ℕ) * ν ^ (13:ℕ)
  + 628200 * s ^ (4:ℕ) * ν ^ (15:ℕ) + 259200 * s ^ (2:ℕ) * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2i2 (e s ν : ℝ) : ℝ :=
  -(152 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν) - 14760 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 195816 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 106040 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 1111968 * e ^ (7:ℕ) * s * ν ^ (9:ℕ) - 144 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν
  - 27000 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 426672 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 898200 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 1078416 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 540000 * e ^ (6:ℕ) * ν ^ (11:ℕ) + 168 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν
  - 7960 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 239256 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 1486440 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 1924912 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 885600 * e ^ (5:ℕ) * s * ν ^ (11:ℕ) + 160 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν
  + 5700 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 2436 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 886100 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 2911812 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 46800 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 426816 * e ^ (4:ℕ) * ν ^ (13:ℕ)
  + 1524 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 16828 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 142308 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 1372716 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 2258816 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 1043712 * e ^ (3:ℕ) * s * ν ^ (13:ℕ)
  + 104 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) + 7404 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 72588 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) - 313228 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 2094708 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) - 1829376 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 113184 * e ^ (2:ℕ) * ν ^ (15:ℕ) + 1356 * e * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 24636 * e * s ^ (9:ℕ) * ν ^ (7:ℕ) + 82188 * e * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 82092 * e * s ^ (5:ℕ) * ν ^ (11:ℕ) - 439944 * e * s ^ (3:ℕ) * ν ^ (13:ℕ)
  - 817344 * e * s * ν ^ (15:ℕ) - 56 * s ^ (12:ℕ) * ν ^ (5:ℕ) + 1560 * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 43152 * s ^ (8:ℕ) * ν ^ (9:ℕ) + 146200 * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 81096 * s ^ (4:ℕ) * ν ^ (13:ℕ) - 704160 * s ^ (2:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2i3 (e s ν : ℝ) : ℝ :=
  -(210 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)) - 5310 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 31230 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 4470 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 82440 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 51840 * e ^ (4:ℕ) * ν ^ (13:ℕ)
  - 180 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 4980 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 38340 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 79740 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 63480 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 17280 * e ^ (3:ℕ) * s * ν ^ (13:ℕ)
  + 30 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) + 120 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 12420 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) - 115440 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 141450 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) + 13320 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 51840 * e ^ (2:ℕ) * ν ^ (15:ℕ) - 180 * e * s ^ (11:ℕ) * ν ^ (5:ℕ)
  - 4980 * e * s ^ (9:ℕ) * ν ^ (7:ℕ) - 38340 * e * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 79740 * e * s ^ (5:ℕ) * ν ^ (11:ℕ) - 63480 * e * s ^ (3:ℕ) * ν ^ (13:ℕ)
  - 17280 * e * s * ν ^ (15:ℕ) + 30 * s ^ (12:ℕ) * ν ^ (5:ℕ) + 330 * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 7110 * s ^ (8:ℕ) * ν ^ (9:ℕ) - 84210 * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 145920 * s ^ (4:ℕ) * ν ^ (13:ℕ) - 69120 * s ^ (2:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2i4 (e s ν : ℝ) : ℝ :=
  152 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν + 14760 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 195816 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 106040 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 1111968 * e ^ (6:ℕ) * s * ν ^ (9:ℕ) + 114 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν
  + 17982 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 293742 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 821706 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 73656 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 619488 * e ^ (5:ℕ) * ν ^ (11:ℕ) - 73 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν
  - 423 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 61581 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 934571 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 2227392 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 200448 * e ^ (4:ℕ) * s * ν ^ (11:ℕ) - 35 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν
  - 3381 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) - 27777 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 301777 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 1401024 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 765504 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 309312 * e ^ (3:ℕ) * ν ^ (13:ℕ)
  + 55 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 4043 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 59295 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 349951 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 1898140 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 1492992 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  - 35 * e * s ^ (12:ℕ) * ν ^ (3:ℕ) - 3495 * e * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 45759 * e * s ^ (8:ℕ) * ν ^ (7:ℕ) + 8035 * e * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 579318 * e * s ^ (4:ℕ) * ν ^ (11:ℕ) + 839160 * e * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 310176 * e * ν ^ (15:ℕ) + 128 * s ^ (11:ℕ) * ν ^ (5:ℕ) - 3468 * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 106116 * s ^ (7:ℕ) * ν ^ (9:ℕ) - 388804 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 223212 * s ^ (3:ℕ) * ν ^ (13:ℕ) + 581472 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2i5 (e s ν : ℝ) : ℝ :=
  210 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 5310 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 31230 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 4470 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 82440 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 51840 * e ^ (3:ℕ) * ν ^ (13:ℕ)
  - 30 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 330 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 7110 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 84210 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 145920 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 69120 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  + 210 * e * s ^ (10:ℕ) * ν ^ (5:ℕ) + 5310 * e * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 31230 * e * s ^ (6:ℕ) * ν ^ (9:ℕ) - 4470 * e * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 82440 * e * s ^ (2:ℕ) * ν ^ (13:ℕ) - 51840 * e * ν ^ (15:ℕ) - 30 * s ^ (11:ℕ) * ν ^ (5:ℕ)
  - 330 * s ^ (9:ℕ) * ν ^ (7:ℕ) + 7110 * s ^ (7:ℕ) * ν ^ (9:ℕ) + 84210 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  + 145920 * s ^ (3:ℕ) * ν ^ (13:ℕ) + 69120 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2i6 (e s ν : ℝ) : ℝ :=
  -(38 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν) - 3690 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 48954 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 26510 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 277992 * e ^ (5:ℕ) * s * ν ^ (9:ℕ) - 2 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν
  - 3798 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 63966 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 131234 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 242568 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 54432 * e ^ (4:ℕ) * ν ^ (11:ℕ) + 36 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν
  + 122 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 16722 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 187674 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 203914 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 485352 * e ^ (3:ℕ) * s * ν ^ (11:ℕ) + 266 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 1818 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 97962 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 273214 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) + 395496 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 54432 * e ^ (2:ℕ) * ν ^ (13:ℕ) + 36 * e * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 160 * e * s ^ (9:ℕ) * ν ^ (5:ℕ) - 13032 * e * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 138720 * e * s ^ (5:ℕ) * ν ^ (9:ℕ) - 177404 * e * s ^ (3:ℕ) * ν ^ (11:ℕ)
  + 207360 * e * s * ν ^ (13:ℕ) + 268 * s ^ (10:ℕ) * ν ^ (5:ℕ) + 1980 * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 33996 * s ^ (6:ℕ) * ν ^ (9:ℕ) - 141980 * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 152928 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2i7 (e s ν : ℝ) : ℝ :=
  76 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν + 7380 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 97908 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 53020 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 555984 * e ^ (4:ℕ) * s * ν ^ (9:ℕ) - 11 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν
  + 3087 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 61467 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 224221 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 17244 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 148608 * e ^ (3:ℕ) * ν ^ (11:ℕ) - 13 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν
  - 903 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 2901 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 224891 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 454812 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 803088 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) - 11 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 3087 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 61467 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 224221 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) + 17244 * e * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 148608 * e * ν ^ (13:ℕ) - 13 * s ^ (11:ℕ) * ν ^ (3:ℕ) - 979 * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 4479 * s ^ (7:ℕ) * ν ^ (7:ℕ) + 126983 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 401792 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 247104 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2i8 (e s ν : ℝ) : ℝ :=
  -(38 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν) - 3690 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 48954 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 26510 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 277992 * e ^ (3:ℕ) * s * ν ^ (9:ℕ) + 13 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν
  + 711 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 2499 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 92987 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 259812 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 94176 * e ^ (2:ℕ) * ν ^ (11:ℕ) - 38 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 3690 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) - 48954 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 26510 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) + 277992 * e * s * ν ^ (11:ℕ) + 13 * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 711 * s ^ (8:ℕ) * ν ^ (5:ℕ) + 2499 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 92987 * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 259812 * s ^ (2:ℕ) * ν ^ (11:ℕ) + 94176 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2r0 (e s ν : ℝ) : ℝ :=
  -(52 * e ^ (9:ℕ) * s ^ (10:ℕ)) - 2844 * e ^ (9:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 9996 * e ^ (9:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 371948 * e ^ (9:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 1039248 * e ^ (9:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 376704 * e ^ (9:ℕ) * ν ^ (10:ℕ)
  - 156 * e ^ (8:ℕ) * s ^ (11:ℕ) - 9448 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 70848 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 694296 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 3136604 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 1343952 * e ^ (8:ℕ) * s * ν ^ (10:ℕ)
  - 156 * e ^ (7:ℕ) * s ^ (12:ℕ) - 10949 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 147951 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 231387 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 1793935 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 4219236 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 1035072 * e ^ (7:ℕ) * ν ^ (12:ℕ) - 52 * e ^ (6:ℕ) * s ^ (13:ℕ)
  - 4755 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) - 123653 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 1107985 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 1885803 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 2286640 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 1369008 * e ^ (6:ℕ) * s * ν ^ (12:ℕ)
  - 235 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) - 36664 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 627954 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 2290252 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 2009227 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 402084 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 945216 * e ^ (5:ℕ) * ν ^ (14:ℕ) + 175 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 462 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 90280 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 1209374 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) - 3864135 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 3287488 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 1060560 * e ^ (4:ℕ) * s * ν ^ (14:ℕ)
  + 808 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 12339 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 477561 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) - 2059277 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 3240387 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) - 4315284 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  - 855360 * e ^ (3:ℕ) * ν ^ (16:ℕ) + 236 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  + 5115 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) + 37317 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 535 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ) - 851037 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 2551680 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 1474416 * e ^ (2:ℕ) * s * ν ^ (16:ℕ)
  + 887 * e * s ^ (12:ℕ) * ν ^ (6:ℕ) + 13428 * e * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 5286 * e * s ^ (8:ℕ) * ν ^ (10:ℕ) + 9584 * e * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 190827 * e * s ^ (4:ℕ) * ν ^ (14:ℕ) - 733212 * e * s ^ (2:ℕ) * ν ^ (16:ℕ)
  - 388800 * e * ν ^ (18:ℕ) + 9 * s ^ (13:ℕ) * ν ^ (6:ℕ) + 54 * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 13392 * s ^ (9:ℕ) * ν ^ (10:ℕ) + 171702 * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 432999 * s ^ (5:ℕ) * ν ^ (14:ℕ) - 114156 * s ^ (3:ℕ) * ν ^ (16:ℕ) - 388800 * s * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2r1 (e s ν : ℝ) : ℝ :=
  -(90 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)) - 990 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 21330 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 252630 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 437760 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 207360 * e ^ (6:ℕ) * s * ν ^ (12:ℕ)
  - 180 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) - 3240 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 10800 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 317880 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 902340 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 909360 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 311040 * e ^ (5:ℕ) * ν ^ (14:ℕ) - 90 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  - 3330 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 40410 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 164790 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) - 13860 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 321120 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 207360 * e ^ (4:ℕ) * s * ν ^ (14:ℕ)
  - 1080 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) - 29880 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 230040 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) - 478440 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 380880 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) - 103680 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  - 990 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) - 28890 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 251370 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ) - 731070 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 818640 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) - 311040 * e ^ (2:ℕ) * s * ν ^ (16:ℕ)
  - 900 * e * s ^ (12:ℕ) * ν ^ (6:ℕ) - 26640 * e * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 240840 * e * s ^ (8:ℕ) * ν ^ (10:ℕ) - 796320 * e * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 1283220 * e * s ^ (4:ℕ) * ν ^ (14:ℕ) - 1013040 * e * s ^ (2:ℕ) * ν ^ (16:ℕ)
  - 311040 * e * ν ^ (18:ℕ) + 90 * s ^ (13:ℕ) * ν ^ (6:ℕ) + 2250 * s ^ (11:ℕ) * ν ^ (8:ℕ)
  + 10530 * s ^ (9:ℕ) * ν ^ (10:ℕ) - 65250 * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 464580 * s ^ (5:ℕ) * ν ^ (14:ℕ) - 702000 * s ^ (3:ℕ) * ν ^ (16:ℕ) - 311040 * s * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2r2 (e s ν : ℝ) : ℝ :=
  -(52 * e ^ (7:ℕ) * s ^ (10:ℕ)) - 2844 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 9996 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 371948 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 1039248 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 376704 * e ^ (7:ℕ) * ν ^ (10:ℕ)
  - 104 * e ^ (6:ℕ) * s ^ (11:ℕ) - 6758 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 51762 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 503206 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 2318866 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 733752 * e ^ (6:ℕ) * s * ν ^ (10:ℕ)
  - 52 * e ^ (5:ℕ) * s ^ (12:ℕ) - 4794 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 75606 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 204502 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 1077618 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 2904696 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 138240 * e ^ (5:ℕ) * ν ^ (12:ℕ) - 768 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 38644 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 441324 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 388332 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 2755292 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 1184976 * e ^ (4:ℕ) * s * ν ^ (12:ℕ) + 112 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  - 5004 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) - 129396 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 557972 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 5076 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 1192176 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) + 753408 * e ^ (3:ℕ) * ν ^ (14:ℕ)
  - 36 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 24722 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 435438 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) - 1273566 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 173126 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 689688 * e ^ (2:ℕ) * s * ν ^ (14:ℕ)
  + 164 * e * s ^ (12:ℕ) * ν ^ (4:ℕ) - 262 * e * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 56634 * e * s ^ (8:ℕ) * ν ^ (8:ℕ) - 363466 * e * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 700594 * e * s ^ (4:ℕ) * ν ^ (12:ℕ) - 673272 * e * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 238464 * e * ν ^ (16:ℕ) + 628 * s ^ (11:ℕ) * ν ^ (6:ℕ) + 7164 * s ^ (9:ℕ) * ν ^ (8:ℕ)
  - 45876 * s ^ (7:ℕ) * ν ^ (10:ℕ) - 382028 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 609552 * s ^ (3:ℕ) * ν ^ (14:ℕ) + 238464 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2r3 (e s ν : ℝ) : ℝ :=
  -(30 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)) - 330 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 7110 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 84210 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 145920 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 69120 * e ^ (4:ℕ) * s * ν ^ (12:ℕ)
  - 30 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) - 540 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 1800 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 52980 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 150390 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 151560 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 51840 * e ^ (3:ℕ) * ν ^ (14:ℕ) - 240 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 5640 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) - 24120 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 88680 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) + 228360 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 120960 * e ^ (2:ℕ) * s * ν ^ (14:ℕ) - 30 * e * s ^ (12:ℕ) * ν ^ (4:ℕ)
  - 540 * e * s ^ (10:ℕ) * ν ^ (6:ℕ) + 1800 * e * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 52980 * e * s ^ (6:ℕ) * ν ^ (10:ℕ) + 150390 * e * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 151560 * e * s ^ (2:ℕ) * ν ^ (14:ℕ) + 51840 * e * ν ^ (16:ℕ) - 210 * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 5310 * s ^ (9:ℕ) * ν ^ (8:ℕ) - 31230 * s ^ (7:ℕ) * ν ^ (10:ℕ) + 4470 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 82440 * s ^ (3:ℕ) * ν ^ (14:ℕ) + 51840 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2r4 (e s ν : ℝ) : ℝ :=
  52 * e ^ (6:ℕ) * s ^ (10:ℕ) + 2844 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 9996 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 371948 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 1039248 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 376704 * e ^ (6:ℕ) * ν ^ (10:ℕ)
  + 78 * e ^ (5:ℕ) * s ^ (11:ℕ) + 4800 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 42804 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 249240 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 1515282 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 1227960 * e ^ (5:ℕ) * s * ν ^ (10:ℕ)
  + 26 * e ^ (4:ℕ) * s ^ (12:ℕ) + 1861 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 43923 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 343763 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 44671 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 2097324 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 285120 * e ^ (4:ℕ) * ν ^ (12:ℕ) - 45 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 12341 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 223785 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 433263 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 792040 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 1013904 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) + 17 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  - 43 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) + 15573 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 371831 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 962798 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 164088 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) - 770688 * e ^ (2:ℕ) * ν ^ (14:ℕ)
  - 123 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) + 7541 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 180981 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) + 682503 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 723242 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) + 214056 * e * s * ν ^ (14:ℕ) - 9 * s ^ (12:ℕ) * ν ^ (4:ℕ)
  - 1852 * s ^ (10:ℕ) * ν ^ (6:ℕ) - 25506 * s ^ (8:ℕ) * ν ^ (8:ℕ) + 38064 * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 546179 * s ^ (4:ℕ) * ν ^ (12:ℕ) + 893988 * s ^ (2:ℕ) * ν ^ (14:ℕ) - 108864 * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2r5 (e s ν : ℝ) : ℝ :=
  30 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 330 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 7110 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 84210 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 145920 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 69120 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  + 210 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) + 5310 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 31230 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) - 4470 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 82440 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) - 51840 * e ^ (2:ℕ) * ν ^ (14:ℕ)
  + 30 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) + 330 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 7110 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) - 84210 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 145920 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) - 69120 * e * s * ν ^ (14:ℕ)
  + 210 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 5310 * s ^ (8:ℕ) * ν ^ (8:ℕ) + 31230 * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 4470 * s ^ (4:ℕ) * ν ^ (12:ℕ) - 82440 * s ^ (2:ℕ) * ν ^ (14:ℕ) - 51840 * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2r6 (e s ν : ℝ) : ℝ :=
  -(13 * e ^ (5:ℕ) * s ^ (10:ℕ)) - 711 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 2499 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 92987 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 259812 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 94176 * e ^ (5:ℕ) * ν ^ (10:ℕ)
  - 13 * e ^ (4:ℕ) * s ^ (11:ℕ) - 1017 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 8169 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 78029 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 375282 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 30888 * e ^ (4:ℕ) * s * ν ^ (10:ℕ)
  - 296 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) - 7200 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 34968 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) + 196720 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 609264 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 133920 * e ^ (3:ℕ) * ν ^ (12:ℕ)
  + 10 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) - 1836 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 25680 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 66292 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 599670 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 8856 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  - 283 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) - 6489 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 32469 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) + 103733 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 349452 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) - 39744 * e * ν ^ (14:ℕ) + 23 * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 819 * s ^ (9:ℕ) * ν ^ (6:ℕ) - 17511 * s ^ (7:ℕ) * ν ^ (8:ℕ) - 11737 * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 224388 * s ^ (3:ℕ) * ν ^ (12:ℕ) - 39744 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2r7 (e s ν : ℝ) : ℝ :=
  26 * e ^ (4:ℕ) * s ^ (10:ℕ) + 1422 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 4998 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 185974 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 519624 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 188352 * e ^ (4:ℕ) * ν ^ (10:ℕ)
  + 13 * e ^ (3:ℕ) * s ^ (11:ℕ) + 1055 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 11859 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 29075 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 348772 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 308880 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  + 41 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 5931 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 71463 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 147727 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 1022004 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) + 228096 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  + 13 * e * s ^ (11:ℕ) * ν ^ (2:ℕ) + 1055 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 11859 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) - 29075 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 348772 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) - 308880 * e * s * ν ^ (12:ℕ)
  + 15 * s ^ (10:ℕ) * ν ^ (4:ℕ) + 4509 * s ^ (8:ℕ) * ν ^ (6:ℕ) + 66465 * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 38247 * s ^ (4:ℕ) * ν ^ (10:ℕ) - 502380 * s ^ (2:ℕ) * ν ^ (12:ℕ) + 39744 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32u2r8 (e s ν : ℝ) : ℝ :=
  -(13 * e ^ (3:ℕ) * s ^ (10:ℕ)) - 711 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 2499 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 92987 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 259812 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 94176 * e ^ (3:ℕ) * ν ^ (10:ℕ)
  - 38 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 3690 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 48954 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 26510 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 277992 * e ^ (2:ℕ) * s * ν ^ (10:ℕ) - 13 * e * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 711 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) - 2499 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 92987 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) + 259812 * e * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 94176 * e * ν ^ (12:ℕ) - 38 * s ^ (9:ℕ) * ν ^ (4:ℕ) - 3690 * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 48954 * s ^ (5:ℕ) * ν ^ (8:ℕ) - 26510 * s ^ (3:ℕ) * ν ^ (10:ℕ) + 277992 * s * ν ^ (12:ℕ)
/-- Real part of the numerator of `xDm32_2`. -/
def qxDm32_2R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm32u2r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm32u2r1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm32u2r2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm32u2r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm32u2r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxDm32u2r5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm32u2r6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm32u2r7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm32u2r8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xDm32_2`. -/
def qxDm32_2I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm32u2i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm32u2i1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm32u2i2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm32u2i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm32u2i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxDm32u2i5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm32u2i6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm32u2i7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm32u2i8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xDm32_2`. -/
def qxDm32_2D (_w c _e s ν : ℝ) : ℝ := 2160 * c * ν ^ (6:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ)
    * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c0 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2i0 e s ν =
      pDm3yi0 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yi0, pr2r0, pxDm32u2i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c1 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2i1 e s ν =
      pDm3yi1 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yi1, pr2r0, pxDm32u2i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c2 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2i2 e s ν =
      pDm3yi2 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yi2, pr2r0, pxDm32u2i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c3 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2i3 e s ν =
      pDm3yi3 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yi3, pr2r0, pxDm32u2i3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c4 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2i4 e s ν =
      pDm3yi4 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yi4, pr2r0, pxDm32u2i4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c5 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2i5 e s ν =
      pDm3yi5 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yi5, pr2r0, pxDm32u2i5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c6 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2i6 e s ν =
      pDm3yi6 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yi6, pr2r0, pxDm32u2i6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c7 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2i7 e s ν =
      pDm3yi7 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yi7, pr2r0, pxDm32u2i7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c8 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2i8 e s ν =
      pDm3yi8 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yi8, pr2r0, pxDm32u2i8]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c9 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2r0 e s ν =
      pDm3yr0 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yr0, pr2r0, pxDm32u2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c10 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2r1 e s ν =
      pDm3yr1 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yr1, pr2r0, pxDm32u2r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c11 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2r2 e s ν =
      pDm3yr2 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yr2, pr2r0, pxDm32u2r2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c12 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2r3 e s ν =
      pDm3yr3 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yr3, pr2r0, pxDm32u2r3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c13 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2r4 e s ν =
      pDm3yr4 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yr4, pr2r0, pxDm32u2r4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c14 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2r5 e s ν =
      pDm3yr5 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yr5, pr2r0, pxDm32u2r5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c15 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2r6 e s ν =
      pDm3yr6 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yr6, pr2r0, pxDm32u2r6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c16 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2r7 e s ν =
      pDm3yr7 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yr7, pr2r0, pxDm32u2r7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem ixDm32u2c17 (e s ν : ℝ) :
    ((fES e s) * pxDm32u2r8 e s ν =
      pDm3yr8 e s ν * pr2r0 e s ν) := by
  simp only [fES, pDm3yr8, pr2r0, pxDm32u2r8]; poly_rfl
/-- The real part of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem axDm32u2r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm32_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qDm3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qDm3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm32u2c9_0 := ixDm32u2c9 e s ν
  have hixDm32u2c10_0 := ixDm32u2c10 e s ν
  have hixDm32u2c11_0 := ixDm32u2c11 e s ν
  have hixDm32u2c12_0 := ixDm32u2c12 e s ν
  have hixDm32u2c13_0 := ixDm32u2c13 e s ν
  have hixDm32u2c14_0 := ixDm32u2c14 e s ν
  have hixDm32u2c15_0 := ixDm32u2c15 e s ν
  have hixDm32u2c16_0 := ixDm32u2c16 e s ν
  have hixDm32u2c17_0 := ixDm32u2c17 e s ν
  simp only [qDm3yI, qDm3yR, qp2I, qp2R, qxDm32_2R]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u2c9_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm32u2c10_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm32u2c11_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm32u2c12_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm32u2c13_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm32u2c14_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u2c15_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm32u2c16_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u2c17_0
/-- The imaginary part of the step `xDm32_2`. -/
@[tmio M, powerlib_domain] private theorem axDm32u2i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm32_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qDm3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qDm3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm32u2c0_0 := ixDm32u2c0 e s ν
  have hixDm32u2c1_0 := ixDm32u2c1 e s ν
  have hixDm32u2c2_0 := ixDm32u2c2 e s ν
  have hixDm32u2c3_0 := ixDm32u2c3 e s ν
  have hixDm32u2c4_0 := ixDm32u2c4 e s ν
  have hixDm32u2c5_0 := ixDm32u2c5 e s ν
  have hixDm32u2c6_0 := ixDm32u2c6 e s ν
  have hixDm32u2c7_0 := ixDm32u2c7 e s ν
  have hixDm32u2c8_0 := ixDm32u2c8 e s ν
  simp only [qDm3yI, qDm3yR, qp2I, qp2R, qxDm32_2I]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u2c0_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm32u2c1_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm32u2c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm32u2c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm32u2c4_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm32u2c5_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u2c6_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm32u2c7_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32u2c8_0
/-- The closed form of the step `xDm32_2` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm32u2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hes : e + s ≠ 0)
    (X x_Dm3y x_p2 : ℂ) (hX : X = (1:ℂ) * x_Dm3y * x_p2) (h_Dm3y : x_Dm3y * ((qDm3yD w c e s ν :
    ℝ) : ℂ) = ((qDm3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3yI w c e s ν α β γ α₂ β₂
    γ₂ α₃ k V : ℝ) : ℂ) * I) (h_p2 : x_p2 * ((qp2D w c e s ν : ℝ) : ℂ) = ((qp2R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qp2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm32_2D w c e s ν : ℝ) : ℂ) = ((qxDm32_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm32_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fES e s : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fES e s) : ℝ) ≠ 0 := fES_ne hes
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm32u2r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm32u2i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm32_2D w c e s ν * ((fES e s)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qDm3yD w c e s ν * qp2D
      w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3yD, qp2D, qxDm32_2D]; poly_rfl)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_Dm3y * x_p2) * hD0 + ((1:ℂ) * x_p2 * ((qp2D w c e s ν : ℝ) : ℂ)) *
      h_Dm3y + ((1:ℂ) * (((qDm3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3yI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_p2 - hr - I * hi + ((1:ℂ) * ((qDm3yI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qp2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32i0 (e s ν : ℝ) : ℝ :=
  1744 * e ^ (9:ℕ) * s ^ (9:ℕ) * ν + 61920 * e ^ (9:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 503952 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 432320 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 2949696 * e ^ (9:ℕ) * s * ν ^ (9:ℕ) + 4520 * e ^ (8:ℕ) * s ^ (10:ℕ) * ν
  + 173736 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 1682040 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 1844888 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 4088160 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 2346624 * e ^ (8:ℕ) * ν ^ (11:ℕ) + 3096 * e ^ (7:ℕ) * s ^ (11:ℕ) * ν
  + 142616 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 1835748 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 7022208 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 7774556 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 143424 * e ^ (7:ℕ) * s * ν ^ (11:ℕ) - 392 * e ^ (6:ℕ) * s ^ (12:ℕ) * ν
  + 10492 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 634200 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 6860716 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 15516616 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 6068592 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 418176 * e ^ (6:ℕ) * ν ^ (13:ℕ)
  - 712 * e ^ (5:ℕ) * s ^ (13:ℕ) * ν - 22404 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ)
  - 54968 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) + 2184608 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 8933952 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) + 11167396 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  + 6524928 * e ^ (5:ℕ) * s * ν ^ (13:ℕ) - 2980 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  - 63712 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) - 156336 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 3423344 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) + 12662372 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 12250368 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) + 4143744 * e ^ (4:ℕ) * ν ^ (15:ℕ)
  - 884 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ) - 35196 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ)
  - 300228 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ) + 354352 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 1931808 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ) + 608244 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 2925504 * e ^ (3:ℕ) * s * ν ^ (15:ℕ) - 3164 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ)
  - 84120 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ) - 828588 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  - 3273200 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ) - 4501392 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 78480 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 1378944 * e ^ (2:ℕ) * ν ^ (17:ℕ)
  - 172 * e * s ^ (13:ℕ) * ν ^ (5:ℕ) - 9696 * e * s ^ (11:ℕ) * ν ^ (7:ℕ)
  - 104388 * e * s ^ (9:ℕ) * ν ^ (9:ℕ) - 56428 * e * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 483888 * e * s ^ (5:ℕ) * ν ^ (13:ℕ) - 2352276 * e * s ^ (3:ℕ) * ν ^ (15:ℕ)
  - 793152 * e * s * ν ^ (17:ℕ) - 576 * s ^ (12:ℕ) * ν ^ (7:ℕ) - 14436 * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 211788 * s ^ (8:ℕ) * ν ^ (11:ℕ) - 1517868 * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 3492036 * s ^ (4:ℕ) * ν ^ (15:ℕ) - 2172096 * s ^ (2:ℕ) * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32i1 (e s ν : ℝ) : ℝ :=
  1260 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 31860 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 187380 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 26820 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 494640 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 311040 * e ^ (6:ℕ) * ν ^ (13:ℕ)
  + 2160 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 59760 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 460080 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 956880 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 761760 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 207360 * e ^ (5:ℕ) * s * ν ^ (13:ℕ)
  + 540 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) + 21420 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 294300 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) + 1619460 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 3061080 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) + 2337120 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 622080 * e ^ (4:ℕ) * ν ^ (15:ℕ) - 360 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν ^ (3:ℕ)
  - 6480 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) + 21600 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 635760 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ) + 1804680 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  + 1818720 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) + 622080 * e ^ (3:ℕ) * s * ν ^ (15:ℕ)
  - 360 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (5:ℕ) - 7740 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 10260 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ) + 448380 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 1831500 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ) + 2313360 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ)
  + 933120 * e ^ (2:ℕ) * ν ^ (17:ℕ) - 360 * e * s ^ (13:ℕ) * ν ^ (5:ℕ)
  - 8640 * e * s ^ (11:ℕ) * ν ^ (7:ℕ) - 38160 * e * s ^ (9:ℕ) * ν ^ (9:ℕ)
  + 175680 * e * s ^ (7:ℕ) * ν ^ (11:ℕ) + 847800 * e * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 1056960 * e * s ^ (3:ℕ) * ν ^ (15:ℕ) + 414720 * e * s * ν ^ (17:ℕ)
  - 900 * s ^ (12:ℕ) * ν ^ (7:ℕ) - 27900 * s ^ (10:ℕ) * ν ^ (9:ℕ)
  - 272700 * s ^ (8:ℕ) * ν ^ (11:ℕ) - 983700 * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 1256400 * s ^ (4:ℕ) * ν ^ (15:ℕ) - 518400 * s ^ (2:ℕ) * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32i2 (e s ν : ℝ) : ℝ :=
  1744 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν + 61920 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 503952 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 432320 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 2949696 * e ^ (7:ℕ) * s * ν ^ (9:ℕ) + 2988 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν
  + 118260 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 1153044 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 1125180 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 3377232 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 1391040 * e ^ (6:ℕ) * ν ^ (11:ℕ) + 744 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν
  + 47960 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 757152 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 3619800 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 3264104 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 2756160 * e ^ (5:ℕ) * s * ν ^ (11:ℕ) - 500 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν
  - 8700 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 150108 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 2820700 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 5678904 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 1569600 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 1475712 * e ^ (4:ℕ) * ν ^ (13:ℕ)
  - 888 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 26104 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 744696 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 3702312 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 5279392 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 2294784 * e ^ (3:ℕ) * s * ν ^ (13:ℕ)
  - 568 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) - 17508 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 27996 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) + 1824356 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 5913636 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) + 3993552 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 84672 * e ^ (2:ℕ) * ν ^ (15:ℕ) - 1632 * e * s ^ (11:ℕ) * ν ^ (5:ℕ)
  - 20112 * e * s ^ (9:ℕ) * ν ^ (7:ℕ) + 49464 * e * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 586464 * e * s ^ (5:ℕ) * ν ^ (11:ℕ) + 1582968 * e * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 2101248 * e * s * ν ^ (15:ℕ) - 68 * s ^ (12:ℕ) * ν ^ (5:ℕ) - 5820 * s ^ (10:ℕ) * ν ^ (7:ℕ)
  - 59844 * s ^ (8:ℕ) * ν ^ (9:ℕ) + 156700 * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 1359912 * s ^ (4:ℕ) * ν ^ (13:ℕ) + 2185920 * s ^ (2:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32i3 (e s ν : ℝ) : ℝ :=
  420 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 10620 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 62460 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 8940 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 164880 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 103680 * e ^ (4:ℕ) * ν ^ (13:ℕ)
  + 360 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 9960 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 76680 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 159480 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 126960 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 34560 * e ^ (3:ℕ) * s * ν ^ (13:ℕ)
  - 60 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) - 240 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 24840 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) + 230880 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 282900 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) - 26640 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 103680 * e ^ (2:ℕ) * ν ^ (15:ℕ) + 360 * e * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 9960 * e * s ^ (9:ℕ) * ν ^ (7:ℕ) + 76680 * e * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 159480 * e * s ^ (5:ℕ) * ν ^ (11:ℕ) + 126960 * e * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 34560 * e * s * ν ^ (15:ℕ) - 60 * s ^ (12:ℕ) * ν ^ (5:ℕ) - 660 * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 14220 * s ^ (8:ℕ) * ν ^ (9:ℕ) + 168420 * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 291840 * s ^ (4:ℕ) * ν ^ (13:ℕ) + 138240 * s ^ (2:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32i4 (e s ν : ℝ) : ℝ :=
  -(1744 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν) - 61920 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 503952 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 432320 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 2949696 * e ^ (6:ℕ) * s * ν ^ (9:ℕ) - 2684 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν
  - 105732 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 1153092 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 3017516 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 946224 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 3094848 * e ^ (5:ℕ) * ν ^ (11:ℕ) - 136 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν
  - 18072 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 496248 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 4600456 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 11896416 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 9847872 * e ^ (4:ℕ) * s * ν ^ (11:ℕ) + 804 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν
  + 28972 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 259956 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 81396 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 2711864 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 10133568 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 4461696 * e ^ (3:ℕ) * ν ^ (13:ℕ)
  + 3028 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 105412 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 1124124 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 3713596 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 5610448 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 3955392 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  - 204 * e * s ^ (12:ℕ) * ν ^ (3:ℕ) + 408 * e * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 29160 * e * s ^ (8:ℕ) * ν ^ (7:ℕ) - 74616 * e * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 567732 * e * s ^ (4:ℕ) * ν ^ (11:ℕ) + 289008 * e * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 654912 * e * ν ^ (15:ℕ) - 724 * s ^ (11:ℕ) * ν ^ (5:ℕ) - 3972 * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 43428 * s ^ (7:ℕ) * ν ^ (9:ℕ) - 394876 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 629904 * s ^ (3:ℕ) * ν ^ (13:ℕ) + 4995648 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32i5 (e s ν : ℝ) : ℝ :=
  -(420 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)) - 10620 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 62460 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 8940 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 164880 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 103680 * e ^ (3:ℕ) * ν ^ (13:ℕ)
  - 180 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) - 7980 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 119340 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 664740 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 1002480 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 449280 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  + 240 * e * s ^ (12:ℕ) * ν ^ (3:ℕ) + 7260 * e * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 59940 * e * s ^ (8:ℕ) * ν ^ (7:ℕ) + 13380 * e * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 1265700 * e * s ^ (4:ℕ) * ν ^ (11:ℕ) - 2366640 * e * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 1140480 * e * ν ^ (15:ℕ) + 780 * s ^ (11:ℕ) * ν ^ (5:ℕ) + 26580 * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 301140 * s ^ (7:ℕ) * ν ^ (9:ℕ) + 1320540 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  + 1840080 * s ^ (3:ℕ) * ν ^ (13:ℕ) + 794880 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32i6 (e s ν : ℝ) : ℝ :=
  436 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν + 15480 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 125988 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 108080 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 737424 * e ^ (5:ℕ) * s * ν ^ (9:ℕ) + 364 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν
  + 15696 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 156012 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 101368 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 666576 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 108864 * e ^ (4:ℕ) * ν ^ (11:ℕ) - 72 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν
  + 476 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 49644 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 431508 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 85628 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 1333584 * e ^ (3:ℕ) * s * ν ^ (11:ℕ) + 188 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 19836 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 252084 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 224228 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 1153872 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 108864 * e ^ (2:ℕ) * ν ^ (13:ℕ) - 72 * e * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 40 * e * s ^ (9:ℕ) * ν ^ (5:ℕ) + 34164 * e * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 305520 * e * s ^ (5:ℕ) * ν ^ (9:ℕ) + 193708 * e * s ^ (3:ℕ) * ν ^ (11:ℕ)
  - 596160 * e * s * ν ^ (13:ℕ) - 176 * s ^ (10:ℕ) * ν ^ (5:ℕ) + 4140 * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 96072 * s ^ (6:ℕ) * ν ^ (9:ℕ) + 122860 * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 487296 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32i7 (e s ν : ℝ) : ℝ :=
  -(872 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν) - 30960 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 251976 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 216160 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 1474848 * e ^ (4:ℕ) * s * ν ^ (9:ℕ) - 576 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν
  - 25128 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 312048 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 1148904 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 828576 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 1069632 * e ^ (3:ℕ) * ν ^ (11:ℕ) + 296 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν
  + 8016 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 13368 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 714112 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 2586864 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 2903904 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 1008 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 22824 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 167904 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 440712 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) - 978912 * e * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 236736 * e * ν ^ (13:ℕ) + 8 * s ^ (11:ℕ) * ν ^ (3:ℕ) + 2408 * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 28344 * s ^ (7:ℕ) * ν ^ (7:ℕ) + 16664 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 251648 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 1812672 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32i8 (e s ν : ℝ) : ℝ :=
  436 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν + 15480 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 125988 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 108080 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 737424 * e ^ (3:ℕ) * s * ν ^ (9:ℕ) + 212 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν
  + 9432 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 156036 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 1047536 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 1495152 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 960768 * e ^ (2:ℕ) * ν ^ (11:ℕ) - 224 * e * s ^ (11:ℕ) * ν - 7484 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 64632 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) + 31828 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 1917856 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) + 5457456 * e * s * ν ^ (11:ℕ)
  - 620 * s ^ (10:ℕ) * ν ^ (3:ℕ) - 24264 * s ^ (8:ℕ) * ν ^ (5:ℕ) - 300540 * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 1378352 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 2186640 * s ^ (2:ℕ) * ν ^ (11:ℕ) + 1506816 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32r0 (e s ν : ℝ) : ℝ :=
  284 * e ^ (9:ℕ) * s ^ (10:ℕ) + 6228 * e ^ (9:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 55068 * e ^ (9:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 1361476 * e ^ (9:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 2309616 * e ^ (9:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 1064448 * e ^ (9:ℕ) * ν ^ (10:ℕ)
  + 852 * e ^ (8:ℕ) * s ^ (11:ℕ) + 23396 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 18684 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 3016692 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 8255368 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 3206304 * e ^ (8:ℕ) * s * ν ^ (10:ℕ)
  + 852 * e ^ (7:ℕ) * s ^ (12:ℕ) + 31843 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 264177 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 584691 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 7066865 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 11455452 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 2614464 * e ^ (7:ℕ) * ν ^ (12:ℕ) + 284 * e ^ (6:ℕ) * s ^ (13:ℕ)
  + 18285 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 366871 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 2473595 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 1175961 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 8741180 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 4163616 * e ^ (6:ℕ) * s * ν ^ (12:ℕ)
  + 3485 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 146408 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 1616358 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 3821444 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 1151909 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 2334852 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 3212352 * e ^ (5:ℕ) * ν ^ (14:ℕ) - 125 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 10686 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 366500 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 3372478 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 8138265 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 5609636 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 1524960 * e ^ (4:ℕ) * s * ν ^ (14:ℕ)
  + 2794 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 141723 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 1773357 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 5442589 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 8714349 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 10478988 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 1944000 * e ^ (3:ℕ) * ν ^ (16:ℕ) - 562 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 11175 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) - 43449 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 494135 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ) + 3796599 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 7747740 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 3959712 * e ^ (2:ℕ) * s * ν ^ (16:ℕ)
  + 161 * e * s ^ (12:ℕ) * ν ^ (6:ℕ) + 26874 * e * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 414948 * e * s ^ (8:ℕ) * ν ^ (10:ℕ) + 1091522 * e * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 1857051 * e * s ^ (4:ℕ) * ν ^ (14:ℕ) + 3668004 * e * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 1477440 * e * ν ^ (18:ℕ) - 153 * s ^ (13:ℕ) * ν ^ (6:ℕ) - 4428 * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 66474 * s ^ (9:ℕ) * ν ^ (10:ℕ) - 386064 * s ^ (7:ℕ) * ν ^ (12:ℕ)
  - 149013 * s ^ (5:ℕ) * ν ^ (14:ℕ) + 1652292 * s ^ (3:ℕ) * ν ^ (16:ℕ) + 1477440 * s * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32r1 (e s ν : ℝ) : ℝ :=
  180 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 1980 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 42660 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 505260 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 875520 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 414720 * e ^ (6:ℕ) * s * ν ^ (12:ℕ)
  + 360 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 6480 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 21600 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 635760 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 1804680 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 1818720 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 622080 * e ^ (5:ℕ) * ν ^ (14:ℕ) + 180 * e ^ (4:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 6660 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 80820 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 329580 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 27720 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 642240 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 414720 * e ^ (4:ℕ) * s * ν ^ (14:ℕ)
  + 2160 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ) + 59760 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 460080 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 956880 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 761760 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 207360 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 1980 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (6:ℕ) + 57780 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 502740 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ) + 1462140 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 1637280 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ) + 622080 * e ^ (2:ℕ) * s * ν ^ (16:ℕ)
  + 1800 * e * s ^ (12:ℕ) * ν ^ (6:ℕ) + 53280 * e * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 481680 * e * s ^ (8:ℕ) * ν ^ (10:ℕ) + 1592640 * e * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 2566440 * e * s ^ (4:ℕ) * ν ^ (14:ℕ) + 2026080 * e * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 622080 * e * ν ^ (18:ℕ) - 180 * s ^ (13:ℕ) * ν ^ (6:ℕ) - 4500 * s ^ (11:ℕ) * ν ^ (8:ℕ)
  - 21060 * s ^ (9:ℕ) * ν ^ (10:ℕ) + 130500 * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 929160 * s ^ (5:ℕ) * ν ^ (14:ℕ) + 1404000 * s ^ (3:ℕ) * ν ^ (16:ℕ) + 622080 * s * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32r2 (e s ν : ℝ) : ℝ :=
  284 * e ^ (7:ℕ) * s ^ (10:ℕ) + 6228 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 55068 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 1361476 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 2309616 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 1064448 * e ^ (7:ℕ) * ν ^ (10:ℕ)
  + 568 * e ^ (6:ℕ) * s ^ (11:ℕ) + 16036 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 14196 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 2129252 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 5744372 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 1571184 * e ^ (6:ℕ) * s * ν ^ (10:ℕ)
  + 284 * e ^ (5:ℕ) * s ^ (12:ℕ) + 13098 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 141222 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 21466 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 3983946 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 7065432 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 120960 * e ^ (5:ℕ) * ν ^ (12:ℕ) + 3426 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 113918 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 872118 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 1187046 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 8102944 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 3043872 * e ^ (4:ℕ) * s * ν ^ (12:ℕ) + 136 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  + 16488 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) + 237192 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 480184 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) - 1814832 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 4203072 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) - 2128896 * e ^ (3:ℕ) * ν ^ (14:ℕ)
  + 2772 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 115144 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 1202976 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 1988232 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 1518548 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) - 2416176 * e ^ (2:ℕ) * s * ν ^ (14:ℕ)
  - 148 * e * s ^ (12:ℕ) * ν ^ (4:ℕ) + 3674 * e * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 102198 * e * s ^ (8:ℕ) * ν ^ (8:ℕ) + 446582 * e * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 807638 * e * s ^ (4:ℕ) * ν ^ (12:ℕ) + 552744 * e * s ^ (2:ℕ) * ν ^ (14:ℕ)
  - 943488 * e * ν ^ (16:ℕ) - 86 * s ^ (11:ℕ) * ν ^ (6:ℕ) + 17262 * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 316662 * s ^ (7:ℕ) * ν ^ (10:ℕ) + 1046026 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 840024 * s ^ (3:ℕ) * ν ^ (14:ℕ) - 943488 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32r3 (e s ν : ℝ) : ℝ :=
  60 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 660 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 14220 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 168420 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 291840 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 138240 * e ^ (4:ℕ) * s * ν ^ (12:ℕ)
  + 60 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 1080 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 3600 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 105960 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 300780 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 303120 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 103680 * e ^ (3:ℕ) * ν ^ (14:ℕ) + 480 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 11280 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) + 48240 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 177360 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) - 456720 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 241920 * e ^ (2:ℕ) * s * ν ^ (14:ℕ) + 60 * e * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 1080 * e * s ^ (10:ℕ) * ν ^ (6:ℕ) - 3600 * e * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 105960 * e * s ^ (6:ℕ) * ν ^ (10:ℕ) - 300780 * e * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 303120 * e * s ^ (2:ℕ) * ν ^ (14:ℕ) - 103680 * e * ν ^ (16:ℕ) + 420 * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 10620 * s ^ (9:ℕ) * ν ^ (8:ℕ) + 62460 * s ^ (7:ℕ) * ν ^ (10:ℕ) - 8940 * s ^ (5:ℕ) * ν ^ (12:ℕ)
  - 164880 * s ^ (3:ℕ) * ν ^ (14:ℕ) - 103680 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32r4 (e s ν : ℝ) : ℝ :=
  -(284 * e ^ (6:ℕ) * s ^ (10:ℕ)) - 6228 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 55068 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 1361476 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 2309616 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 1064448 * e ^ (6:ℕ) * ν ^ (10:ℕ)
  - 568 * e ^ (5:ℕ) * s ^ (11:ℕ) - 17340 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 65364 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 1256060 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 5717532 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 6486480 * e ^ (5:ℕ) * s * ν ^ (10:ℕ)
  - 284 * e ^ (4:ℕ) * s ^ (12:ℕ) - 14664 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 261408 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 1747592 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 2235972 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 2872656 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 5681664 * e ^ (4:ℕ) * ν ^ (12:ℕ) - 2882 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 122638 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 1523046 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 6229514 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 12176272 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 4239648 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) + 670 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  + 19438 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) + 119022 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 492806 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) - 2807924 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 4385232 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) - 3207168 * e ^ (2:ℕ) * ν ^ (14:ℕ)
  + 1574 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) + 20414 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 57342 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) + 719402 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 675284 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) + 1031184 * e * s * ν ^ (14:ℕ)
  - 54 * s ^ (12:ℕ) * ν ^ (4:ℕ) + 2570 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 37674 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 750 * s ^ (6:ℕ) * ν ^ (10:ℕ) + 1051604 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 4528080 * s ^ (2:ℕ) * ν ^ (14:ℕ) - 1741824 * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32r5 (e s ν : ℝ) : ℝ :=
  -(60 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)) - 660 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 14220 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 168420 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 291840 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 138240 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  - 60 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) - 2340 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 28260 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 81420 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 327600 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 797760 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 414720 * e ^ (2:ℕ) * ν ^ (14:ℕ) - 1020 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 35220 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) - 406260 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 1816860 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) - 2550720 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 1105920 * e * s * ν ^ (14:ℕ) + 180 * s ^ (12:ℕ) * ν ^ (4:ℕ) + 5340 * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 42300 * s ^ (8:ℕ) * ν ^ (8:ℕ) - 5580 * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 947040 * s ^ (4:ℕ) * ν ^ (12:ℕ) - 1733760 * s ^ (2:ℕ) * ν ^ (14:ℕ) - 829440 * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32r6 (e s ν : ℝ) : ℝ :=
  71 * e ^ (5:ℕ) * s ^ (10:ℕ) + 1557 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 13767 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 340369 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 577404 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 266112 * e ^ (5:ℕ) * ν ^ (10:ℕ)
  + 71 * e ^ (4:ℕ) * s ^ (11:ℕ) + 2169 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 2427 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 310453 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 808344 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 15984 * e ^ (4:ℕ) * s * ν ^ (10:ℕ)
  + 682 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 14670 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 32406 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 702230 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 1334088 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) + 423360 * e ^ (3:ℕ) * ν ^ (12:ℕ)
  + 70 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 3942 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 13830 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 441374 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 1314900 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 173232 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  + 611 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) + 13113 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 46173 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) - 361861 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 756684 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) + 157248 * e * ν ^ (14:ℕ) - s ^ (11:ℕ) * ν ^ (4:ℕ)
  + 1773 * s ^ (9:ℕ) * ν ^ (6:ℕ) + 16257 * s ^ (7:ℕ) * ν ^ (8:ℕ) - 130921 * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 506556 * s ^ (3:ℕ) * ν ^ (12:ℕ) + 157248 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32r7 (e s ν : ℝ) : ℝ :=
  -(142 * e ^ (4:ℕ) * s ^ (10:ℕ)) - 3114 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 27534 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 680738 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 1154808 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 532224 * e ^ (4:ℕ) * ν ^ (10:ℕ)
  - 142 * e ^ (3:ℕ) * s ^ (11:ℕ) - 4990 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 34926 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 184310 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 1603268 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 2425680 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  - 1522 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) - 55062 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 549006 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 1196386 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 327672 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) + 1410048 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  + 146 * e * s ^ (11:ℕ) * ν ^ (2:ℕ) + 1490 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 18942 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) - 294490 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 1451404 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) - 140400 * e * s * ν ^ (12:ℕ)
  + 204 * s ^ (10:ℕ) * ν ^ (4:ℕ) - 3996 * s ^ (8:ℕ) * ν ^ (6:ℕ) - 96588 * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 287508 * s ^ (4:ℕ) * ν ^ (10:ℕ) - 1632816 * s ^ (2:ℕ) * ν ^ (12:ℕ) + 635904 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm32r8 (e s ν : ℝ) : ℝ :=
  71 * e ^ (3:ℕ) * s ^ (10:ℕ) + 1557 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 13767 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 340369 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 577404 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 266112 * e ^ (3:ℕ) * ν ^ (10:ℕ)
  + 71 * e ^ (2:ℕ) * s ^ (11:ℕ) + 2821 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 37353 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 126143 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 794924 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 2441664 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 903 * e * s ^ (10:ℕ) * ν ^ (2:ℕ) + 35253 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 442809 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) + 2085519 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 3104388 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 2201472 * e * ν ^ (12:ℕ) - 153 * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 5099 * s ^ (9:ℕ) * ν ^ (4:ℕ) - 42759 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 31983 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 1231012 * s ^ (3:ℕ) * ν ^ (10:ℕ) + 3753216 * s * ν ^ (12:ℕ)
/-- Real part of the numerator of `xDm32`. -/
def qxDm32R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm32r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm32r1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm32r2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm32r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm32r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxDm32r5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm32r6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm32r7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm32r8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xDm32`. -/
def qxDm32I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pxDm32i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm32i1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxDm32i2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxDm32i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxDm32i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxDm32i5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxDm32i6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxDm32i7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxDm32i8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xDm32`. -/
def qxDm32D (_w c _e s ν : ℝ) : ℝ := 34560 * c * ν ^ (8:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ)
    * (fS9 s ν) ^ (2:ℕ) * (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c0 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32i0 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0i0 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1i0 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2i0 e s ν) := by
  simp only [fS1, fS9, pxDm32i0, pxDm32u0i0, pxDm32u1i0, pxDm32u2i0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c1 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32i1 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0i1 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1i1 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2i1 e s ν) := by
  simp only [fS1, fS9, pxDm32i1, pxDm32u0i1, pxDm32u1i1, pxDm32u2i1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c2 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32i2 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0i2 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1i2 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2i2 e s ν) := by
  simp only [fS1, fS9, pxDm32i2, pxDm32u0i2, pxDm32u1i2, pxDm32u2i2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c3 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32i3 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0i3 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1i3 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2i3 e s ν) := by
  simp only [fS1, fS9, pxDm32i3, pxDm32u0i3, pxDm32u1i3, pxDm32u2i3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c4 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32i4 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0i4 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1i4 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2i4 e s ν) := by
  simp only [fS1, fS9, pxDm32i4, pxDm32u0i4, pxDm32u1i4, pxDm32u2i4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c5 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32i5 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0i5 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1i5 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2i5 e s ν) := by
  simp only [fS1, fS9, pxDm32i5, pxDm32u0i5, pxDm32u1i5, pxDm32u2i5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c6 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32i6 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0i6 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1i6 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2i6 e s ν) := by
  simp only [fS1, fS9, pxDm32i6, pxDm32u0i6, pxDm32u1i6, pxDm32u2i6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c7 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32i7 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0i7 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1i7 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2i7 e s ν) := by
  simp only [fS1, fS9, pxDm32i7, pxDm32u0i7, pxDm32u1i7, pxDm32u2i7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c8 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32i8 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0i8 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1i8 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2i8 e s ν) := by
  simp only [fS1, fS9, pxDm32i8, pxDm32u0i8, pxDm32u1i8, pxDm32u2i8]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c9 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32r0 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0r0 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1r0 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2r0 e s ν) := by
  simp only [fS1, fS9, pxDm32r0, pxDm32u0r0, pxDm32u1r0, pxDm32u2r0]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c10 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32r1 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0r1 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1r1 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2r1 e s ν) := by
  simp only [fS1, fS9, pxDm32r1, pxDm32u0r1, pxDm32u1r1, pxDm32u2r1]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c11 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32r2 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0r2 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1r2 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2r2 e s ν) := by
  simp only [fS1, fS9, pxDm32r2, pxDm32u0r2, pxDm32u1r2, pxDm32u2r2]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c12 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32r3 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0r3 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1r3 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2r3 e s ν) := by
  simp only [fS1, fS9, pxDm32r3, pxDm32u0r3, pxDm32u1r3, pxDm32u2r3]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c13 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32r4 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0r4 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1r4 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2r4 e s ν) := by
  simp only [fS1, fS9, pxDm32r4, pxDm32u0r4, pxDm32u1r4, pxDm32u2r4]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c14 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32r5 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0r5 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1r5 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2r5 e s ν) := by
  simp only [fS1, fS9, pxDm32r5, pxDm32u0r5, pxDm32u1r5, pxDm32u2r5]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c15 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32r6 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0r6 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1r6 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2r6 e s ν) := by
  simp only [fS1, fS9, pxDm32r6, pxDm32u0r6, pxDm32u1r6, pxDm32u2r6]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c16 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32r7 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0r7 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1r7 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2r7 e s ν) := by
  simp only [fS1, fS9, pxDm32r7, pxDm32u0r7, pxDm32u1r7, pxDm32u2r7]; poly_rfl
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem ixDm32c17 (e s ν : ℝ) :
    ((fS1 s ν) * pxDm32r8 e s ν =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * pxDm32u0r8 e s ν + 8 * (fS9 s ν) ^ (2:ℕ) * pxDm32u1r8 e s ν
      + 16 * ν ^ (2:ℕ) * pxDm32u2r8 e s ν) := by
  simp only [fS1, fS9, pxDm32r8, pxDm32u0r8, pxDm32u1r8, pxDm32u2r8]; poly_rfl
/-- The real part of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem axDm32r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν)) =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * qxDm32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 8 * (fS9 s ν) ^ (2:ℕ) * qxDm32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 16 * ν ^ (2:ℕ) * qxDm32_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm32c9_0 := ixDm32c9 e s ν
  have hixDm32c10_0 := ixDm32c10 e s ν
  have hixDm32c11_0 := ixDm32c11 e s ν
  have hixDm32c12_0 := ixDm32c12 e s ν
  have hixDm32c13_0 := ixDm32c13 e s ν
  have hixDm32c14_0 := ixDm32c14 e s ν
  have hixDm32c15_0 := ixDm32c15 e s ν
  have hixDm32c16_0 := ixDm32c16 e s ν
  have hixDm32c17_0 := ixDm32c17 e s ν
  simp only [qxDm32R, qxDm32_0R, qxDm32_1R, qxDm32_2R]
  linear_combination (norm := poly_rfl) w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32c9_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixDm32c10_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm32c11_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm32c12_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm32c13_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm32c14_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32c15_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm32c16_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32c17_0
/-- The imaginary part of the step `xDm32`. -/
@[tmio M, powerlib_domain] private theorem axDm32i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν)) =
      (fS1 s ν) * (fS9 s ν) ^ (2:ℕ) * qxDm32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 8 * (fS9 s ν) ^ (2:ℕ) * qxDm32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 16 * ν ^ (2:ℕ) * qxDm32_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm32c0_0 := ixDm32c0 e s ν
  have hixDm32c1_0 := ixDm32c1 e s ν
  have hixDm32c2_0 := ixDm32c2 e s ν
  have hixDm32c3_0 := ixDm32c3 e s ν
  have hixDm32c4_0 := ixDm32c4 e s ν
  have hixDm32c5_0 := ixDm32c5 e s ν
  have hixDm32c6_0 := ixDm32c6 e s ν
  have hixDm32c7_0 := ixDm32c7 e s ν
  have hixDm32c8_0 := ixDm32c8 e s ν
  simp only [qxDm32I, qxDm32_0I, qxDm32_1I, qxDm32_2I]
  linear_combination (norm := poly_rfl)
      w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32c0_0 + w ^ (2:ℕ) * c * β₂ * V ^
      (2:ℕ) * hixDm32c1_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixDm32c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixDm32c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixDm32c4_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixDm32c5_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32c6_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixDm32c7_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixDm32c8_0
/-- The closed form of the step `xDm32` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm32 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_xDm32_0 x_xDm32_1 x_xDm32_2 : ℂ) (hX : X = (1:ℂ) * x_xDm32_0 + (1:ℂ) * x_xDm32_1 + (1:ℂ) *
    x_xDm32_2) (h_xDm32_0 : x_xDm32_0 * ((qxDm32_0D w c e s ν : ℝ) : ℂ) = ((qxDm32_0R w c e s ν α β
    γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxDm32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_xDm32_1 : x_xDm32_1 * ((qxDm32_1D w c e s ν : ℝ) : ℂ) = ((qxDm32_1R w c e s ν α β γ α₂ β₂ γ₂
    α₃ k V : ℝ) : ℂ) + ((qxDm32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xDm32_2 :
    x_xDm32_2 * ((qxDm32_2D w c e s ν : ℝ) : ℂ) = ((qxDm32_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) + ((qxDm32_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm32D w c e s ν : ℝ) : ℂ) = ((qxDm32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fS1 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fS1 s ν) : ℝ) ≠ 0 := fS1_ne s hν
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm32r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm32i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm32D w c e s ν * ((fS1 s ν)) : ℝ) : ℂ) = (((1:ℝ) * (fS1 s ν) * (fS9 s ν) ^ (2:ℕ)
      * qxDm32_0D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qxDm32D, qxDm32_0D]; poly_rfl)
  push_cast at hD0
  have hD1 : ((qxDm32D w c e s ν * ((fS1 s ν)) : ℝ) : ℂ) = (((8:ℝ) * (fS9 s ν) ^ (2:ℕ) * qxDm32_1D
      w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qxDm32D, qxDm32_1D]; poly_rfl)
  push_cast at hD1
  have hD2 : ((qxDm32D w c e s ν * ((fS1 s ν)) : ℝ) : ℂ) = (((16:ℝ) * ν ^ (2:ℕ) * qxDm32_2D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qxDm32D, qxDm32_2D]; poly_rfl)
  push_cast at hD2
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination (norm := poly_rfl)
      ((1:ℂ) * x_xDm32_0) * hD0 + ((1:ℂ) * ((fS1 s ν : ℝ) : ℂ) * ((fS9 s ν : ℝ) : ℂ)
      ^ (2:ℕ)) * h_xDm32_0 + ((1:ℂ) * x_xDm32_1) * hD1 + ((8:ℂ) * ((fS9 s ν : ℝ) : ℂ) ^ (2:ℕ)) *
      h_xDm32_1 + ((1:ℂ) * x_xDm32_2) * hD2 + ((16:ℂ) * ((ν : ℝ) : ℂ) ^ (2:ℕ)) * h_xDm32_2 - hr - I
      * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u0i0 (e s ν : ℝ) : ℝ :=
  8 * e ^ (7:ℕ) * s ^ (8:ℕ) + 108 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 96 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 484 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 96 * e ^ (7:ℕ) * ν ^ (8:ℕ) + 16 * e ^ (6:ℕ) * s ^ (9:ℕ)
  + 272 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 204 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 2456 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 596 * e ^ (6:ℕ) * s * ν ^ (8:ℕ)
  + 8 * e ^ (5:ℕ) * s ^ (10:ℕ) + 225 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 1211 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 4261 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 2835 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 92 * e ^ (5:ℕ) * ν ^ (10:ℕ)
  + 90 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 1290 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 3162 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 3042 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 72 * e ^ (4:ℕ) * s * ν ^ (10:ℕ) + 29 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 339 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 1493 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 1357 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 456 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 400 * e ^ (3:ℕ) * ν ^ (12:ℕ) + 97 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 803 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 1449 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 4555 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 496 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  + 57 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) - 196 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 1014 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) + 4440 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 2287 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) + 588 * e * ν ^ (14:ℕ) - 13 * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 399 * s ^ (7:ℕ) * ν ^ (8:ℕ) + 321 * s ^ (5:ℕ) * ν ^ (10:ℕ) - 2383 * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 588 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u0i1 (e s ν : ℝ) : ℝ :=
  12 * e ^ (5:ℕ) * s ^ (8:ℕ) + 162 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 144 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 726 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 144 * e ^ (5:ℕ) * ν ^ (8:ℕ) + 12 * e ^ (4:ℕ) * s ^ (9:ℕ)
  + 284 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 72 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 1860 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 356 * e ^ (4:ℕ) * s * ν ^ (8:ℕ)
  + 161 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 157 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 1329 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 1145 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 148 * e ^ (3:ℕ) * ν ^ (10:ℕ) + 51 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 23 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 663 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 765 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 176 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  - 11 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) - 1127 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 2577 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) + 1447 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 260 * e * ν ^ (12:ℕ)
  + 23 * s ^ (9:ℕ) * ν ^ (4:ℕ) - 395 * s ^ (7:ℕ) * ν ^ (6:ℕ) - 543 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 1679 * s ^ (3:ℕ) * ν ^ (10:ℕ) - 212 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u0i2 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (4:ℕ) * s ^ (8:ℕ)) - 54 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 48 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 242 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 48 * e ^ (4:ℕ) * ν ^ (8:ℕ) - 4 * e ^ (3:ℕ) * s ^ (9:ℕ)
  - 54 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 180 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 866 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 228 * e ^ (3:ℕ) * s * ν ^ (8:ℕ)
  + 15 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 405 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 849 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 657 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 36 * e ^ (2:ℕ) * ν ^ (10:ℕ) + 3 * e * s ^ (9:ℕ) * ν ^ (2:ℕ) + 55 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 429 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) + 849 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) - 392 * e * s * ν ^ (10:ℕ)
  + 13 * s ^ (8:ℕ) * ν ^ (4:ℕ) + 537 * s ^ (6:ℕ) * ν ^ (6:ℕ) + 1167 * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 833 * s ^ (2:ℕ) * ν ^ (10:ℕ) - 36 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u0i3 (e s ν : ℝ) : ℝ :=
  4 * e ^ (3:ℕ) * s ^ (8:ℕ) + 54 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 48 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 242 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 48 * e ^ (3:ℕ) * ν ^ (8:ℕ) + 46 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 36 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 258 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 40 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) + 24 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 134 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 132 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 234 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) + 32 * e * ν ^ (10:ℕ) + 58 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 36 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 294 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 16 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u0i4 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (2:ℕ) * s ^ (8:ℕ)) - 54 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 48 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 242 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 48 * e ^ (2:ℕ) * ν ^ (8:ℕ) - 20 * e * s ^ (7:ℕ) * ν ^ (2:ℕ) - 60 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 12 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) + 52 * e * s * ν ^ (8:ℕ) - 11 * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 123 * s ^ (6:ℕ) * ν ^ (4:ℕ) - 177 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 235 * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 12 * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u0r0 (e s ν : ℝ) : ℝ :=
  -(20 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν) - 288 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 612 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 232 * e ^ (7:ℕ) * s * ν ^ (7:ℕ)
  - 61 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν - 1007 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 1875 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 1619 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 44 * e ^ (6:ℕ) * ν ^ (9:ℕ) - 62 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν
  - 1244 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 1194 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 5080 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 668 * e ^ (5:ℕ) * s * ν ^ (9:ℕ)
  - 21 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν - 711 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 93 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 4827 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 948 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 96 * e ^ (4:ℕ) * ν ^ (11:ℕ)
  - 233 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 629 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 117 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 1237 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 436 * e ^ (3:ℕ) * s * ν ^ (11:ℕ) - 47 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 798 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 274 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 3958 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 1179 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 52 * e ^ (2:ℕ) * ν ^ (13:ℕ) - 135 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 955 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) + 2211 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 3015 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) + 1912 * e * s * ν ^ (13:ℕ) + 10 * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 212 * s ^ (8:ℕ) * ν ^ (7:ℕ) - 186 * s ^ (6:ℕ) * ν ^ (9:ℕ) - 1304 * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 1964 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u0r1 (e s ν : ℝ) : ℝ :=
  -(30 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν) - 432 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 918 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 348 * e ^ (5:ℕ) * s * ν ^ (7:ℕ)
  - 49 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν - 903 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 1767 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 1187 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 84 * e ^ (4:ℕ) * ν ^ (9:ℕ) - 19 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 517 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 417 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 2177 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 208 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 61 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 109 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 693 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 527 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 4 * e ^ (2:ℕ) * ν ^ (11:ℕ) - 3 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) - 399 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 177 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) + 2511 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) - 876 * e * s * ν ^ (11:ℕ)
  - 172 * s ^ (8:ℕ) * ν ^ (5:ℕ) + 204 * s ^ (6:ℕ) * ν ^ (7:ℕ) + 1356 * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 1084 * s ^ (2:ℕ) * ν ^ (11:ℕ) - 48 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u0r2 (e s ν : ℝ) : ℝ :=
  10 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν + 144 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 306 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 116 * e ^ (4:ℕ) * s * ν ^ (7:ℕ)
  + 25 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν + 321 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 531 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 593 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 36 * e ^ (3:ℕ) * ν ^ (9:ℕ) + 15 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  + 177 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 3 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 1101 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 216 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  + 31 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) + 243 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 261 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) - 659 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 156 * e * ν ^ (11:ℕ)
  + 22 * s ^ (9:ℕ) * ν ^ (3:ℕ) + 276 * s ^ (7:ℕ) * ν ^ (5:ℕ) + 102 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 1424 * s ^ (3:ℕ) * ν ^ (9:ℕ) + 168 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u0r3 (e s ν : ℝ) : ℝ :=
  -(10 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν) - 144 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 306 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 116 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  - 6 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν - 148 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 294 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 168 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 32 * e ^ (2:ℕ) * ν ^ (9:ℕ) - 22 * e * s ^ (7:ℕ) * ν ^ (3:ℕ) - 144 * e * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 270 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) + 140 * e * s * ν ^ (9:ℕ) + 14 * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 68 * s ^ (6:ℕ) * ν ^ (5:ℕ) - 210 * s ^ (4:ℕ) * ν ^ (7:ℕ) + 176 * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 16 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pma31u0r4 (e s ν : ℝ) : ℝ :=
  10 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν + 144 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 306 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 116 * e ^ (2:ℕ) * s * ν ^ (7:ℕ)
  + 7 * e * s ^ (8:ℕ) * ν + 69 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) + 129 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 7 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) - 60 * e * ν ^ (9:ℕ) - 10 * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 84 * s ^ (5:ℕ) * ν ^ (5:ℕ) + 318 * s ^ (3:ℕ) * ν ^ (7:ℕ) - 64 * s * ν ^ (9:ℕ)
/-- Real part of the numerator of `ma31_0`. -/
def qma31_0R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u0r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u0r1 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u0r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pma31u0r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u0r4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `ma31_0`. -/
def qma31_0I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pma31u0i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u0i1 e s ν * w ^ (3:ℕ) * c * α * β * k * V ^ (2:ℕ)
  + pma31u0i2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * k * V ^ (2:ℕ)
  + pma31u0i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * k * V ^ (2:ℕ)
  + pma31u0i4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * k * V ^ (2:ℕ)
/-- Denominator of `ma31_0`. -/
def qma31_0D (_w _c _e s ν : ℝ) : ℝ := 864 * ν ^ (7:ℕ) * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `ma31_0`. -/
@[tmio M, powerlib_domain] theorem ima31u0c0 (e s ν : ℝ) :
    ((fS4 s ν) * pma31u0i0 e s ν =
      -(pz2r0 e s ν * pxDm10i0 e s ν) - pz2i0 e s ν * pxDm10r0 e s ν) := by
  simp only [fS4, pma31u0i0, pxDm10i0, pxDm10r0, pz2i0, pz2r0]; poly_rfl

end powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

end
