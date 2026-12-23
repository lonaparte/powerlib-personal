import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoChain01

/-! # The loaded one-axis machine: the chain of `harmG G 2` (2)

Continuation of `OneAxisFieldLoadedHarmonicTwoChain01` (the closed-form chain of
`harmG_two_loaded`, files `…Chain01` to `…Chain18`, in order): the steps from `mdm31_2` on.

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
* `HarmTwoChain.gDm3p`, `HarmTwoChain.gDm3q`, `HarmTwoChain.gDm3y` — the closed forms of these
  steps of the composition (one theorem `g…` per step, 37 steps in this file, from `mdm31_2` to
  `xDm12_0`).

Corrections.
None: an extension (closed forms of the steps of `harmG_two_loaded`).

Family and connection conclusions.
None: algebra of the response amplitudes of the machine; no family membership is stated.
-/

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

open Complex

/-- The real part of the step `mdm31_2`. -/
@[tmio M, powerlib_domain] private theorem amdm31u2r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmdm31_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qXsR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qXsI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himdm31u2c7_0 := imdm31u2c7 e s ν
  have himdm31u2c8_0 := imdm31u2c8 e s ν
  have himdm31u2c9_0 := imdm31u2c9 e s ν
  have himdm31u2c10_0 := imdm31u2c10 e s ν
  have himdm31u2c11_0 := imdm31u2c11 e s ν
  have himdm31u2c12_0 := imdm31u2c12 e s ν
  have himdm31u2c13_0 := imdm31u2c13 e s ν
  simp only [qXsI, qXsR, qmdm31_2R, qr0I, qr0R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * himdm31u2c7_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * himdm31u2c8_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * himdm31u2c9_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * himdm31u2c10_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * himdm31u2c11_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * himdm31u2c12_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * himdm31u2c13_0
/-- The imaginary part of the step `mdm31_2`. -/
@[tmio M, powerlib_domain] private theorem amdm31u2i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmdm31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qXsR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qXsI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himdm31u2c0_0 := imdm31u2c0 e s ν
  have himdm31u2c1_0 := imdm31u2c1 e s ν
  have himdm31u2c2_0 := imdm31u2c2 e s ν
  have himdm31u2c3_0 := imdm31u2c3 e s ν
  have himdm31u2c4_0 := imdm31u2c4 e s ν
  have himdm31u2c5_0 := imdm31u2c5 e s ν
  have himdm31u2c6_0 := imdm31u2c6 e s ν
  simp only [qXsI, qXsR, qmdm31_2I, qr0I, qr0R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * himdm31u2c0_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * himdm31u2c1_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * himdm31u2c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * himdm31u2c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * himdm31u2c4_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * himdm31u2c5_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * himdm31u2c6_0
/-- The closed form of the step `mdm31_2` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gmdm31u2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_Xs x_r0 :
    ℂ) (hX : X = (1/2:ℂ) * star x_Xs * x_r0) (h_Xs : x_Xs * ((qXsD w c e s ν : ℝ) : ℂ) = ((qXsR w c
    e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qXsI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_r0 : x_r0 * ((qr0D w c e s ν : ℝ) : ℂ) = ((qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qmdm31_2D w c e s ν : ℝ) : ℂ) = ((qmdm31_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qmdm31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hs_Xs := rep_star h_Xs
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (amdm31u2r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (amdm31u2i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qmdm31_2D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qXsD w c e s ν * qr0D w c e
      s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qXsD, qmdm31_2D, qr0D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * star x_Xs * x_r0) * hD0 + ((1:ℂ) * x_r0 * ((qr0D w c e s ν : ℝ) :
      ℂ)) * hs_Xs + ((1:ℂ) * (((qXsR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qXsI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_r0 - hr - I * hi + ((-1:ℂ) * ((qXsI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31u3i0 (e s ν : ℝ) : ℝ :=
  -(16 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν) + 32 * e ^ (6:ℕ) * ν ^ (3:ℕ) - 36 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν
  + 144 * e ^ (5:ℕ) * s * ν ^ (3:ℕ) - 24 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν
  + 96 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) + 192 * e ^ (4:ℕ) * ν ^ (5:ℕ)
  - 4 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν - 140 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  + 80 * e ^ (3:ℕ) * s * ν ^ (5:ℕ) - 128 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 112 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 160 * e ^ (2:ℕ) * ν ^ (7:ℕ)
  - 4 * e * s ^ (5:ℕ) * ν ^ (3:ℕ) - 104 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) - 64 * e * s * ν ^ (7:ℕ)
  - 104 * s ^ (4:ℕ) * ν ^ (5:ℕ) - 224 * s ^ (2:ℕ) * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31u3i1 (e s ν : ℝ) : ℝ :=
  60 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) + 960 * e ^ (3:ℕ) * s * ν ^ (5:ℕ)
  + 60 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) + 960 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 60 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) + 960 * e * s * ν ^ (7:ℕ) + 60 * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 960 * s ^ (2:ℕ) * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31u3i2 (e s ν : ℝ) : ℝ :=
  -(8 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν) + 16 * e ^ (4:ℕ) * ν ^ (3:ℕ) - 12 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν
  + 96 * e ^ (3:ℕ) * s * ν ^ (3:ℕ) - 4 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν
  + 72 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) + 16 * e ^ (2:ℕ) * ν ^ (5:ℕ)
  - 12 * e * s ^ (3:ℕ) * ν ^ (3:ℕ) + 96 * e * s * ν ^ (5:ℕ) - 4 * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 80 * s ^ (2:ℕ) * ν ^ (5:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31u3r0 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (6:ℕ) * s ^ (3:ℕ)) + 40 * e ^ (6:ℕ) * s * ν ^ (2:ℕ) - 4 * e ^ (5:ℕ) * s ^ (4:ℕ)
  + 112 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) - 64 * e ^ (5:ℕ) * ν ^ (4:ℕ)
  - 2 * e ^ (4:ℕ) * s ^ (5:ℕ) + 92 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ)
  + 112 * e ^ (4:ℕ) * s * ν ^ (4:ℕ) + 2 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  + 376 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 320 * e ^ (3:ℕ) * ν ^ (6:ℕ)
  - 18 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ) + 222 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ)
  + 456 * e ^ (2:ℕ) * s * ν ^ (6:ℕ) + 6 * e * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 264 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) + 384 * e * ν ^ (8:ℕ) - 16 * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 128 * s ^ (3:ℕ) * ν ^ (6:ℕ) + 384 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31u3r1 (e s ν : ℝ) : ℝ :=
  15 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) + 180 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  - 960 * e ^ (3:ℕ) * ν ^ (6:ℕ) + 15 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 180 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 960 * e ^ (2:ℕ) * s * ν ^ (6:ℕ)
  + 15 * e * s ^ (4:ℕ) * ν ^ (4:ℕ) + 180 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) - 960 * e * ν ^ (8:ℕ)
  + 15 * s ^ (5:ℕ) * ν ^ (4:ℕ) + 180 * s ^ (3:ℕ) * ν ^ (6:ℕ) - 960 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31u3r2 (e s ν : ℝ) : ℝ :=
  -(e ^ (4:ℕ) * s ^ (3:ℕ)) + 20 * e ^ (4:ℕ) * s * ν ^ (2:ℕ) - e ^ (3:ℕ) * s ^ (4:ℕ)
  + 52 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) - 64 * e ^ (3:ℕ) * ν ^ (4:ℕ)
  + 31 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) - 44 * e ^ (2:ℕ) * s * ν ^ (4:ℕ)
  - e * s ^ (4:ℕ) * ν ^ (2:ℕ) + 52 * e * s ^ (2:ℕ) * ν ^ (4:ℕ) - 64 * e * ν ^ (6:ℕ)
  + 32 * s ^ (3:ℕ) * ν ^ (4:ℕ) - 64 * s * ν ^ (6:ℕ)
/-- Real part of the numerator of `mdm31_3`. -/
def qmdm31_3R (w c e s ν α β γ _α₂ β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmdm31u3r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pmdm31u3r1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pmdm31u3r2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  - pw22r1 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `mdm31_3`. -/
def qmdm31_3I (w c e s ν α β γ _α₂ β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmdm31u3i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pmdm31u3i1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pmdm31u3i2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pw22i1 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
/-- Denominator of `mdm31_3`. -/
def qmdm31_3D (_w _c _e s ν : ℝ) : ℝ := 1080 * ν ^ (6:ℕ) * (fS4 s ν) ^ (2:ℕ) * (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31_3`. -/
@[tmio M, powerlib_domain] private theorem imdm31u3c0 (e s ν : ℝ) :
    (pmdm31u3i0 e s ν =
      pw20i0 e s ν * pr2r0 e s ν) := by
  simp only [pmdm31u3i0, pr2r0, pw20i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31_3`. -/
@[tmio M, powerlib_domain] private theorem imdm31u3c1 (e s ν : ℝ) :
    (pmdm31u3i1 e s ν =
      -(pXsi3 e s ν * pr2r0 e s ν)) := by
  simp only [pXsi3, pmdm31u3i1, pr2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31_3`. -/
@[tmio M, powerlib_domain] private theorem imdm31u3c2 (e s ν : ℝ) :
    (pmdm31u3i2 e s ν =
      pw20i1 e s ν * pr2r0 e s ν) := by
  simp only [pmdm31u3i2, pr2r0, pw20i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31_3`. -/
@[tmio M, powerlib_domain] private theorem imdm31u3c3 (e s ν : ℝ) :
    (pw22i1 e s ν =
      pw20i2 e s ν * pr2r0 e s ν) := by
  simp only [pr2r0, pw20i2, pw22i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31_3`. -/
@[tmio M, powerlib_domain] private theorem imdm31u3c4 (e s ν : ℝ) :
    (pmdm31u3r0 e s ν =
      -(pw20r0 e s ν * pr2r0 e s ν)) := by
  simp only [pmdm31u3r0, pr2r0, pw20r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31_3`. -/
@[tmio M, powerlib_domain] private theorem imdm31u3c5 (e s ν : ℝ) :
    (pmdm31u3r1 e s ν =
      pXsr3 e s ν * pr2r0 e s ν) := by
  simp only [pXsr3, pmdm31u3r1, pr2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31_3`. -/
@[tmio M, powerlib_domain] private theorem imdm31u3c6 (e s ν : ℝ) :
    (pmdm31u3r2 e s ν =
      -(pw20r1 e s ν * pr2r0 e s ν)) := by
  simp only [pmdm31u3r2, pr2r0, pw20r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31_3`. -/
@[tmio M, powerlib_domain] private theorem imdm31u3c7 (e s ν : ℝ) :
    (-(pw22r1 e s ν) =
      -(pw20r2 e s ν * pr2r0 e s ν)) := by
  simp only [pr2r0, pw20r2, pw22r1]; ring
/-- The real part of the step `mdm31_3`. -/
@[tmio M, powerlib_domain] private theorem amdm31u3r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmdm31_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (c) =
      qYsR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qYsI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himdm31u3c4_0 := imdm31u3c4 e s ν
  have himdm31u3c5_0 := imdm31u3c5 e s ν
  have himdm31u3c6_0 := imdm31u3c6 e s ν
  have himdm31u3c7_0 := imdm31u3c7 e s ν
  simp only [qYsI, qYsR, qmdm31_3R, qr2I, qr2R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * c * himdm31u3c4_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * c * himdm31u3c5_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * c * himdm31u3c6_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * c * himdm31u3c7_0
/-- The imaginary part of the step `mdm31_3`. -/
@[tmio M, powerlib_domain] private theorem amdm31u3i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmdm31_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (c) =
      qYsR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qYsI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himdm31u3c0_0 := imdm31u3c0 e s ν
  have himdm31u3c1_0 := imdm31u3c1 e s ν
  have himdm31u3c2_0 := imdm31u3c2 e s ν
  have himdm31u3c3_0 := imdm31u3c3 e s ν
  simp only [qYsI, qYsR, qmdm31_3I, qr2I, qr2R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * c * himdm31u3c0_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * c * himdm31u3c1_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * c * himdm31u3c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * c * himdm31u3c3_0
/-- The closed form of the step `mdm31_3` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gmdm31u3 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hc : c ≠ 0) (X
    x_Ys x_r2 : ℂ) (hX : X = (1/2:ℂ) * star x_Ys * x_r2) (h_Ys : x_Ys * ((qYsD w c e s ν : ℝ) : ℂ)
    = ((qYsR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qYsI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_r2 : x_r2 * ((qr2D w c e s ν : ℝ) : ℂ) = ((qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) + ((qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qmdm31_3D w c e s ν : ℝ) : ℂ) = ((qmdm31_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qmdm31_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((c : ℝ) : ℂ)) ≠ 0 := by
    have h : (c : ℝ) ≠ 0 := hc
    exact_mod_cast h
  have hs_Ys := rep_star h_Ys
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (amdm31u3r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (amdm31u3i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qmdm31_3D w c e s ν * (c) : ℝ) : ℂ) = (((2:ℝ) * 1 * qYsD w c e s ν * qr2D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qYsD, qmdm31_3D, qr2D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * star x_Ys * x_r2) * hD0 + ((1:ℂ) * x_r2 * ((qr2D w c e s ν : ℝ) :
      ℂ)) * hs_Ys + ((1:ℂ) * (((qYsR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qYsI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_r2 - hr - I * hi + ((-1:ℂ) * ((qYsI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31i0 (e s ν : ℝ) : ℝ :=
  116 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν + 4500 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 25392 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 11392 * e ^ (6:ℕ) * ν ^ (7:ℕ)
  + 56 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν + 5868 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 52068 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 46256 * e ^ (5:ℕ) * s * ν ^ (7:ℕ)
  - 236 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν - 3373 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 1425 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 55060 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 45248 * e ^ (4:ℕ) * ν ^ (9:ℕ) - 176 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 5422 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 39126 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 54320 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 36640 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 587 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 8997 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 40998 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 78008 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 21120 * e ^ (2:ℕ) * ν ^ (11:ℕ) + 94 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 1272 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) + 366 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 1612 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) - 13776 * e * s * ν ^ (11:ℕ) - 81 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 1242 * s ^ (6:ℕ) * ν ^ (7:ℕ) + 10287 * s ^ (4:ℕ) * ν ^ (9:ℕ) + 324 * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 8640 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31i1 (e s ν : ℝ) : ℝ :=
  360 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 6480 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 11880 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 5760 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  + 180 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 3960 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 18900 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 26640 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 11520 * e ^ (2:ℕ) * ν ^ (11:ℕ) - 180 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 3600 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) - 12420 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 14760 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) - 5760 * e * s * ν ^ (11:ℕ) - 180 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 3960 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 18900 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 26640 * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 11520 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31i2 (e s ν : ℝ) : ℝ :=
  116 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν + 4500 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 25392 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 11392 * e ^ (4:ℕ) * ν ^ (7:ℕ)
  - 44 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν + 2610 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 33702 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 31048 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  - 160 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν - 3136 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 8520 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 28448 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 17792 * e ^ (2:ℕ) * ν ^ (9:ℕ) - 800 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 10026 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) - 13602 * e * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 4376 * e * s * ν ^ (9:ℕ) + 56 * s ^ (8:ℕ) * ν ^ (3:ℕ) + 96 * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 6864 * s ^ (4:ℕ) * ν ^ (7:ℕ) - 18112 * s ^ (2:ℕ) * ν ^ (9:ℕ) + 4992 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31i3 (e s ν : ℝ) : ℝ :=
  120 * e * s ^ (7:ℕ) * ν ^ (3:ℕ) + 2160 * e * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 3960 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) + 1920 * e * s * ν ^ (9:ℕ) - 30 * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 420 * s ^ (6:ℕ) * ν ^ (5:ℕ) + 1170 * s ^ (4:ℕ) * ν ^ (7:ℕ) + 3480 * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 1920 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31i4 (e s ν : ℝ) : ℝ :=
  -(58 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν) - 2250 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 12696 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 5696 * e ^ (3:ℕ) * ν ^ (7:ℕ)
  - 23 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν - 765 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 5106 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 28664 * e ^ (2:ℕ) * s * ν ^ (7:ℕ)
  + 35 * e * s ^ (8:ℕ) * ν + 1017 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) + 7050 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 3224 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) - 10944 * e * ν ^ (9:ℕ) - 18 * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 8154 * s ^ (3:ℕ) * ν ^ (7:ℕ) + 8136 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31i5 (e s ν : ℝ) : ℝ :=
  29 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν + 1125 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 6348 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 2848 * e ^ (2:ℕ) * ν ^ (7:ℕ)
  - 36 * e * s ^ (7:ℕ) * ν - 162 * e * s ^ (5:ℕ) * ν ^ (3:ℕ) + 3834 * e * s ^ (3:ℕ) * ν ^ (5:ℕ)
  + 3960 * e * s * ν ^ (7:ℕ) - 169 * s ^ (6:ℕ) * ν ^ (3:ℕ) - 1305 * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 6132 * s ^ (2:ℕ) * ν ^ (7:ℕ) - 832 * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31i6 (e s ν : ℝ) : ℝ :=
  -(29 * e * s ^ (6:ℕ) * ν) - 1125 * e * s ^ (4:ℕ) * ν ^ (3:ℕ) - 6348 * e * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 2848 * e * ν ^ (7:ℕ) + 13 * s ^ (7:ℕ) * ν + 351 * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 798 * s ^ (3:ℕ) * ν ^ (5:ℕ) - 7640 * s * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31r0 (e s ν : ℝ) : ℝ :=
  52 * e ^ (6:ℕ) * s ^ (7:ℕ) + 1404 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 3192 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 30560 * e ^ (6:ℕ) * s * ν ^ (6:ℕ)
  + 104 * e ^ (5:ℕ) * s ^ (8:ℕ) + 3436 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 20244 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 9904 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 26816 * e ^ (5:ℕ) * ν ^ (8:ℕ) + 52 * e ^ (4:ℕ) * s ^ (9:ℕ)
  + 2277 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 25701 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 89464 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 57888 * e ^ (4:ℕ) * s * ν ^ (8:ℕ)
  + 18 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 4750 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 52596 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 74544 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 42880 * e ^ (3:ℕ) * ν ^ (10:ℕ) - 227 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 4111 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 20712 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 38504 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 2624 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  - 356 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) - 5436 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 13008 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) - 23552 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 576 * e * ν ^ (12:ℕ)
  - 9 * s ^ (9:ℕ) * ν ^ (4:ℕ) + 414 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 351 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 16776 * s ^ (3:ℕ) * ν ^ (10:ℕ) - 16704 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31r1 (e s ν : ℝ) : ℝ :=
  90 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 1260 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 3510 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 10440 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 5760 * e ^ (3:ℕ) * ν ^ (10:ℕ) + 90 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 1980 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 9450 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 13320 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 5760 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 450 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) + 9180 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 34290 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) + 42840 * e * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 17280 * e * ν ^ (12:ℕ) - 90 * s ^ (9:ℕ) * ν ^ (4:ℕ) - 1980 * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 9450 * s ^ (5:ℕ) * ν ^ (8:ℕ) - 13320 * s ^ (3:ℕ) * ν ^ (10:ℕ) - 5760 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31r2 (e s ν : ℝ) : ℝ :=
  52 * e ^ (4:ℕ) * s ^ (7:ℕ) + 1404 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 3192 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 30560 * e ^ (4:ℕ) * s * ν ^ (6:ℕ)
  + 52 * e ^ (3:ℕ) * s ^ (8:ℕ) + 2114 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 14982 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 4520 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 17440 * e ^ (3:ℕ) * ν ^ (8:ℕ) + 468 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 10116 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 47448 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 21600 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) - 164 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 1234 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 8826 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 16648 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) + 6752 * e * ν ^ (10:ℕ) - 340 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 3924 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 3048 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 16736 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31r3 (e s ν : ℝ) : ℝ :=
  30 * e * s ^ (8:ℕ) * ν ^ (2:ℕ) + 420 * e * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 1170 * e * s ^ (4:ℕ) * ν ^ (6:ℕ) - 3480 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 1920 * e * ν ^ (10:ℕ)
  + 120 * s ^ (7:ℕ) * ν ^ (4:ℕ) + 2160 * s ^ (5:ℕ) * ν ^ (6:ℕ) + 3960 * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 1920 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31r4 (e s ν : ℝ) : ℝ :=
  -(26 * e ^ (3:ℕ) * s ^ (7:ℕ)) - 702 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 1596 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 15280 * e ^ (3:ℕ) * s * ν ^ (6:ℕ)
  - 26 * e ^ (2:ℕ) * s ^ (8:ℕ) - 697 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 4791 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 16100 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 12320 * e ^ (2:ℕ) * ν ^ (8:ℕ) - 31 * e * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 1467 * e * s ^ (5:ℕ) * ν ^ (4:ℕ) - 14856 * e * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 21520 * e * s * ν ^ (8:ℕ) + 9 * s ^ (8:ℕ) * ν ^ (2:ℕ) + 378 * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 4509 * s ^ (4:ℕ) * ν ^ (6:ℕ) - 180 * s ^ (2:ℕ) * ν ^ (8:ℕ) - 4320 * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31r5 (e s ν : ℝ) : ℝ :=
  13 * e ^ (2:ℕ) * s ^ (7:ℕ) + 351 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 798 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 7640 * e ^ (2:ℕ) * s * ν ^ (6:ℕ)
  + 198 * e * s ^ (6:ℕ) * ν ^ (2:ℕ) + 2430 * e * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 216 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) - 2016 * e * ν ^ (8:ℕ) - 23 * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 189 * s ^ (5:ℕ) * ν ^ (4:ℕ) + 4632 * s ^ (3:ℕ) * ν ^ (6:ℕ) - 3680 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm31r6 (e s ν : ℝ) : ℝ :=
  -(13 * e * s ^ (7:ℕ)) - 351 * e * s ^ (5:ℕ) * ν ^ (2:ℕ) - 798 * e * s ^ (3:ℕ) * ν ^ (4:ℕ)
  + 7640 * e * s * ν ^ (6:ℕ) - 29 * s ^ (6:ℕ) * ν ^ (2:ℕ) - 1125 * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 6348 * s ^ (2:ℕ) * ν ^ (6:ℕ) + 2848 * ν ^ (8:ℕ)
/-- Real part of the numerator of `mdm31`. -/
def qmdm31R (w c e s ν α β γ α₂ β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmdm31r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pmdm31r1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pmdm31r2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pmdm31r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pmdm31r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pmdm31r5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pmdm31r6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `mdm31`. -/
def qmdm31I (w c e s ν α β γ α₂ β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmdm31i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pmdm31i1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pmdm31i2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pmdm31i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pmdm31i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pmdm31i5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pmdm31i6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
/-- Denominator of `mdm31`. -/
def qmdm31D (_w _c _e s ν : ℝ) : ℝ := 2160 * ν ^ (6:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31`. -/
@[tmio M, powerlib_domain] private theorem imdm31c0 (e s ν : ℝ) :
    (pmdm31i0 e s ν =
      15 * (fS16 s ν) * pmdm31u0i0 e s ν + 15 * (fS16 s ν) * pmdm31u1i0 e s ν
      + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u2i0 e s ν + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u3i0 e s ν) := by
  simp only [fS1, fS16, pmdm31i0, pmdm31u0i0, pmdm31u1i0, pmdm31u2i0, pmdm31u3i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31`. -/
@[tmio M, powerlib_domain] private theorem imdm31c1 (e s ν : ℝ) :
    (pmdm31i1 e s ν =
      2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u2i1 e s ν + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u3i1 e s ν) := by
  simp only [fS1, pmdm31i1, pmdm31u2i1, pmdm31u3i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31`. -/
@[tmio M, powerlib_domain] private theorem imdm31c2 (e s ν : ℝ) :
    (pmdm31i2 e s ν =
      15 * (fS16 s ν) * pmdm31u0i1 e s ν + 15 * (fS16 s ν) * pmdm31u1i1 e s ν
      + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u2i2 e s ν + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u3i2 e s ν) := by
  simp only [fS1, fS16, pmdm31i2, pmdm31u0i1, pmdm31u1i1, pmdm31u2i2, pmdm31u3i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31`. -/
@[tmio M, powerlib_domain] private theorem imdm31c3 (e s ν : ℝ) :
    (pmdm31i3 e s ν =
      2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u2i3 e s ν) := by
  simp only [fS1, pmdm31i3, pmdm31u2i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31`. -/
@[tmio M, powerlib_domain] private theorem imdm31c4 (e s ν : ℝ) :
    (pmdm31i4 e s ν =
      15 * (fS16 s ν) * pmdm31u0i2 e s ν + 15 * (fS16 s ν) * pmdm31u1i2 e s ν
      + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u2i4 e s ν + 2 * (fS1 s ν) ^ (2:ℕ) * pw22i1 e s ν) := by
  simp only [fS1, fS16, pmdm31i4, pmdm31u0i2, pmdm31u1i2, pmdm31u2i4, pw22i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31`. -/
@[tmio M, powerlib_domain] private theorem imdm31c5 (e s ν : ℝ) :
    (pmdm31i5 e s ν =
      15 * (fS16 s ν) * pmdm31u0i3 e s ν + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u2i5 e s ν) := by
  simp only [fS1, fS16, pmdm31i5, pmdm31u0i3, pmdm31u2i5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31`. -/
@[tmio M, powerlib_domain] private theorem imdm31c6 (e s ν : ℝ) :
    (pmdm31i6 e s ν =
      15 * (fS16 s ν) * pmdm31u0i4 e s ν + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u2i6 e s ν) := by
  simp only [fS1, fS16, pmdm31i6, pmdm31u0i4, pmdm31u2i6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31`. -/
@[tmio M, powerlib_domain] private theorem imdm31c7 (e s ν : ℝ) :
    (pmdm31r0 e s ν =
      15 * (fS16 s ν) * pmdm31u0r0 e s ν + 15 * (fS16 s ν) * pmdm31u1r0 e s ν
      + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u2r0 e s ν + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u3r0 e s ν) := by
  simp only [fS1, fS16, pmdm31r0, pmdm31u0r0, pmdm31u1r0, pmdm31u2r0, pmdm31u3r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31`. -/
@[tmio M, powerlib_domain] private theorem imdm31c8 (e s ν : ℝ) :
    (pmdm31r1 e s ν =
      2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u2r1 e s ν + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u3r1 e s ν) := by
  simp only [fS1, pmdm31r1, pmdm31u2r1, pmdm31u3r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31`. -/
@[tmio M, powerlib_domain] private theorem imdm31c9 (e s ν : ℝ) :
    (pmdm31r2 e s ν =
      15 * (fS16 s ν) * pmdm31u0r1 e s ν + 15 * (fS16 s ν) * pmdm31u1r1 e s ν
      + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u2r2 e s ν + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u3r2 e s ν) := by
  simp only [fS1, fS16, pmdm31r2, pmdm31u0r1, pmdm31u1r1, pmdm31u2r2, pmdm31u3r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31`. -/
@[tmio M, powerlib_domain] private theorem imdm31c10 (e s ν : ℝ) :
    (pmdm31r3 e s ν =
      2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u2r3 e s ν) := by
  simp only [fS1, pmdm31r3, pmdm31u2r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31`. -/
@[tmio M, powerlib_domain] private theorem imdm31c11 (e s ν : ℝ) :
    (pmdm31r4 e s ν =
      15 * (fS16 s ν) * pmdm31u0r2 e s ν + 15 * (fS16 s ν) * pmdm31u1r2 e s ν
      + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u2r4 e s ν - 2 * (fS1 s ν) ^ (2:ℕ) * pw22r1 e s ν) := by
  simp only [fS1, fS16, pmdm31r4, pmdm31u0r2, pmdm31u1r2, pmdm31u2r4, pw22r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31`. -/
@[tmio M, powerlib_domain] private theorem imdm31c12 (e s ν : ℝ) :
    (pmdm31r5 e s ν =
      15 * (fS16 s ν) * pmdm31u0r3 e s ν + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u2r5 e s ν) := by
  simp only [fS1, fS16, pmdm31r5, pmdm31u0r3, pmdm31u2r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm31`. -/
@[tmio M, powerlib_domain] private theorem imdm31c13 (e s ν : ℝ) :
    (pmdm31r6 e s ν =
      15 * (fS16 s ν) * pmdm31u0r4 e s ν + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm31u2r6 e s ν) := by
  simp only [fS1, fS16, pmdm31r6, pmdm31u0r4, pmdm31u2r6]; ring
/-- The real part of the step `mdm31`. -/
@[tmio M, powerlib_domain] private theorem amdm31r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmdm31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      15 * (fS16 s ν) * qmdm31_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 15 * (fS16 s ν) * qmdm31_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2 * (fS1 s ν) ^ (2:ℕ) * qmdm31_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2 * (fS1 s ν) ^ (2:ℕ) * qmdm31_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himdm31c7_0 := imdm31c7 e s ν
  have himdm31c8_0 := imdm31c8 e s ν
  have himdm31c9_0 := imdm31c9 e s ν
  have himdm31c10_0 := imdm31c10 e s ν
  have himdm31c11_0 := imdm31c11 e s ν
  have himdm31c12_0 := imdm31c12 e s ν
  have himdm31c13_0 := imdm31c13 e s ν
  simp only [qmdm31R, qmdm31_0R, qmdm31_1R, qmdm31_2R, qmdm31_3R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * himdm31c7_0 + w ^ (2:ℕ) * c * β₂ * V ^
      (2:ℕ) * himdm31c8_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * himdm31c9_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * himdm31c10_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * himdm31c11_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * himdm31c12_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * himdm31c13_0
/-- The imaginary part of the step `mdm31`. -/
@[tmio M, powerlib_domain] private theorem amdm31i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmdm31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      15 * (fS16 s ν) * qmdm31_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 15 * (fS16 s ν) * qmdm31_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2 * (fS1 s ν) ^ (2:ℕ) * qmdm31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2 * (fS1 s ν) ^ (2:ℕ) * qmdm31_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himdm31c0_0 := imdm31c0 e s ν
  have himdm31c1_0 := imdm31c1 e s ν
  have himdm31c2_0 := imdm31c2 e s ν
  have himdm31c3_0 := imdm31c3 e s ν
  have himdm31c4_0 := imdm31c4 e s ν
  have himdm31c5_0 := imdm31c5 e s ν
  have himdm31c6_0 := imdm31c6 e s ν
  simp only [qmdm31I, qmdm31_0I, qmdm31_1I, qmdm31_2I, qmdm31_3I]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * himdm31c0_0 + w ^ (2:ℕ) * c * β₂ * V ^
      (2:ℕ) * himdm31c1_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * himdm31c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * himdm31c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * himdm31c4_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * himdm31c5_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * himdm31c6_0
/-- The closed form of the step `mdm31` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gmdm31 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_mdm31_0
    x_mdm31_1 x_mdm31_2 x_mdm31_3 : ℂ) (hX : X = (1:ℂ) * x_mdm31_0 + (1:ℂ) * x_mdm31_1 + (1:ℂ) *
    x_mdm31_2 + (1:ℂ) * x_mdm31_3) (h_mdm31_0 : x_mdm31_0 * ((qmdm31_0D w c e s ν : ℝ) : ℂ) =
    ((qmdm31_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmdm31_0I w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) * I) (h_mdm31_1 : x_mdm31_1 * ((qmdm31_1D w c e s ν : ℝ) : ℂ) = ((qmdm31_1R w c e
    s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmdm31_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) *
    I) (h_mdm31_2 : x_mdm31_2 * ((qmdm31_2D w c e s ν : ℝ) : ℂ) = ((qmdm31_2R w c e s ν α β γ α₂ β₂
    γ₂ α₃ k V : ℝ) : ℂ) + ((qmdm31_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_mdm31_3 :
    x_mdm31_3 * ((qmdm31_3D w c e s ν : ℝ) : ℂ) = ((qmdm31_3R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) + ((qmdm31_3I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qmdm31D w c e s ν : ℝ) : ℂ) = ((qmdm31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qmdm31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (amdm31r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (amdm31i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qmdm31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((15:ℝ) * (fS16 s ν) * qmdm31_0D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmdm31D, qmdm31_0D]; ring)
  push_cast at hD0
  have hD1 : ((qmdm31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((15:ℝ) * (fS16 s ν) * qmdm31_1D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmdm31D, qmdm31_1D]; ring)
  push_cast at hD1
  have hD2 : ((qmdm31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((2:ℝ) * (fS1 s ν) ^ (2:ℕ) * qmdm31_2D w c
      e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmdm31D, qmdm31_2D]; ring)
  push_cast at hD2
  have hD3 : ((qmdm31D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((2:ℝ) * (fS1 s ν) ^ (2:ℕ) * qmdm31_3D w c
      e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmdm31D, qmdm31_3D]; ring)
  push_cast at hD3
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_mdm31_0) * hD0 + ((15:ℂ) * ((fS16 s ν : ℝ) : ℂ)) * h_mdm31_0 +
      ((1:ℂ) * x_mdm31_1) * hD1 + ((15:ℂ) * ((fS16 s ν : ℝ) : ℂ)) * h_mdm31_1 + ((1:ℂ) * x_mdm31_2)
      * hD2 + ((2:ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (2:ℕ)) * h_mdm31_2 + ((1:ℂ) * x_mdm31_3) * hD3 +
      ((2:ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (2:ℕ)) * h_mdm31_3 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm32u0i0 (e s ν : ℝ) : ℝ :=
  6 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν + 54 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  - 24 * e ^ (4:ℕ) * ν ^ (5:ℕ) + e ^ (3:ℕ) * s ^ (5:ℕ) * ν
  + 77 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) + 40 * e ^ (3:ℕ) * s * ν ^ (5:ℕ)
  - 5 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν - 10 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 31 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 36 * e ^ (2:ℕ) * ν ^ (7:ℕ)
  - 17 * e * s ^ (5:ℕ) * ν ^ (3:ℕ) - 13 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) - 32 * e * s * ν ^ (7:ℕ)
  + s ^ (6:ℕ) * ν ^ (3:ℕ) + 2 * s ^ (4:ℕ) * ν ^ (5:ℕ) - 59 * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 12 * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm32u0r0 (e s ν : ℝ) : ℝ :=
  2 * e ^ (4:ℕ) * s ^ (5:ℕ) + 10 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ)
  - 64 * e ^ (4:ℕ) * s * ν ^ (4:ℕ) + 2 * e ^ (3:ℕ) * s ^ (6:ℕ)
  + 33 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) - 33 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  - 28 * e ^ (3:ℕ) * ν ^ (6:ℕ) + 16 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 68 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 52 * e ^ (2:ℕ) * s * ν ^ (6:ℕ)
  - 4 * e * s ^ (6:ℕ) * ν ^ (2:ℕ) + 15 * e * s ^ (4:ℕ) * ν ^ (4:ℕ) + 3 * e * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 20 * e * ν ^ (8:ℕ) - 4 * s ^ (5:ℕ) * ν ^ (4:ℕ) - 32 * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 44 * s * ν ^ (8:ℕ)
/-- Real part of the numerator of `mdm32_0`. -/
def qmdm32_0R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmdm32u0r0 e s ν * w ^ (3:ℕ) * c * β * γ * V ^ (2:ℕ)
  + pmdm31u0r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * V ^ (2:ℕ)
  + pmdm31u0r4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `mdm32_0`. -/
def qmdm32_0I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmdm32u0i0 e s ν * w ^ (3:ℕ) * c * β * γ * V ^ (2:ℕ)
  + pmdm31u0i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * V ^ (2:ℕ)
  + pmdm31u0i4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `mdm32_0`. -/
def qmdm32_0D (_w _c _e s ν : ℝ) : ℝ := 144 * ν ^ (6:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm32_0`. -/
@[tmio M, powerlib_domain] private theorem imdm32u0c0 (e s ν : ℝ) :
    (pmdm32u0i0 e s ν =
      -(pu1i0 e s ν * pxCm10i0 e s ν) + pz0i0 e s ν * pxCm10r0 e s ν) := by
  simp only [pmdm32u0i0, pu1i0, pxCm10i0, pxCm10r0, pz0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm32_0`. -/
@[tmio M, powerlib_domain] private theorem imdm32u0c3 (e s ν : ℝ) :
    (pmdm32u0r0 e s ν =
      -(pu1i0 e s ν * pxCm10r0 e s ν) - pz0i0 e s ν * pxCm10i0 e s ν) := by
  simp only [pmdm32u0r0, pu1i0, pxCm10i0, pxCm10r0, pz0i0]; ring
/-- The real part of the step `mdm32_0`. -/
@[tmio M, powerlib_domain] private theorem amdm32u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmdm32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qZ1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himdm32u0c3_0 := imdm32u0c3 e s ν
  have himdm32u0c4_0 := imdm31u0c8 e s ν
  have himdm32u0c5_0 := imdm31u0c9 e s ν
  simp only [qZ1I, qZ1R, qmdm32_0R, qxCm10I, qxCm10R]
  linear_combination w ^ (3:ℕ) * c * β * γ * V ^ (2:ℕ) * himdm32u0c3_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * V ^ (2:ℕ) * himdm32u0c4_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * himdm32u0c5_0
/-- The imaginary part of the step `mdm32_0`. -/
@[tmio M, powerlib_domain] private theorem amdm32u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmdm32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qZ1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qxCm10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himdm32u0c0_0 := imdm32u0c0 e s ν
  have himdm32u0c1_0 := imdm31u0c3 e s ν
  have himdm32u0c2_0 := imdm31u0c4 e s ν
  simp only [qZ1I, qZ1R, qmdm32_0I, qxCm10I, qxCm10R]
  linear_combination w ^ (3:ℕ) * c * β * γ * V ^ (2:ℕ) * himdm32u0c0_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * V ^ (2:ℕ) * himdm32u0c1_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * himdm32u0c2_0
/-- The closed form of the step `mdm32_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gmdm32u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_Z1
    x_xCm10 : ℂ) (hX : X = (1/2:ℂ) * star x_Z1 * x_xCm10) (h_Z1 : x_Z1 * ((qZ1D w c e s ν : ℝ) : ℂ)
    = ((qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZ1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_xCm10 : x_xCm10 * ((qxCm10D w c e s ν : ℝ) : ℂ) = ((qxCm10R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxCm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qmdm32_0D w c e s ν : ℝ) : ℂ) = ((qmdm32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qmdm32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hs_Z1 := rep_star h_Z1
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (amdm32u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (amdm32u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qmdm32_0D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qZ1D w c e s ν * qxCm10D w c
      e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qZ1D, qmdm32_0D, qxCm10D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * star x_Z1 * x_xCm10) * hD0 + ((1:ℂ) * x_xCm10 * ((qxCm10D w c e s
      ν : ℝ) : ℂ)) * hs_Z1 + ((1:ℂ) * (((qZ1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qZ1I w
      c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_xCm10 - hr - I * hi + ((-1:ℂ) * ((qZ1I w c
      e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qxCm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) *
      1) * Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm32u1i0 (e s ν : ℝ) : ℝ :=
  -(16 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν) + 32 * e ^ (4:ℕ) * ν ^ (3:ℕ) - 18 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν
  + 72 * e ^ (3:ℕ) * s * ν ^ (3:ℕ) - 2 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν
  - 72 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) + 224 * e ^ (2:ℕ) * ν ^ (5:ℕ)
  - 126 * e * s ^ (3:ℕ) * ν ^ (3:ℕ) - 360 * e * s * ν ^ (5:ℕ) + 16 * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 128 * s ^ (2:ℕ) * ν ^ (5:ℕ) - 384 * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm32u1r0 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (4:ℕ) * s ^ (3:ℕ)) + 40 * e ^ (4:ℕ) * s * ν ^ (2:ℕ) - 2 * e ^ (3:ℕ) * s ^ (4:ℕ)
  + 56 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) - 32 * e ^ (3:ℕ) * ν ^ (4:ℕ)
  + 2 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) + 248 * e ^ (2:ℕ) * s * ν ^ (4:ℕ)
  - 20 * e * s ^ (4:ℕ) * ν ^ (2:ℕ) + 128 * e * s ^ (2:ℕ) * ν ^ (4:ℕ) + 544 * e * ν ^ (6:ℕ)
  - 104 * s ^ (3:ℕ) * ν ^ (4:ℕ) - 224 * s * ν ^ (6:ℕ)
/-- Real part of the numerator of `mdm32_1`. -/
def qmdm32_1R (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmdm32u1r0 e s ν * w ^ (3:ℕ) * c * β * γ * V ^ (2:ℕ)
  + pmdm31u2r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * V ^ (2:ℕ)
  + pmdm31u2r5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * V ^ (2:ℕ)
  + pmdm31u2r6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `mdm32_1`. -/
def qmdm32_1I (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmdm32u1i0 e s ν * w ^ (3:ℕ) * c * β * γ * V ^ (2:ℕ)
  + pmdm31u2i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * V ^ (2:ℕ)
  + pmdm31u2i5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * V ^ (2:ℕ)
  + pmdm31u2i6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `mdm32_1`. -/
def qmdm32_1D (_w _c _e s ν : ℝ) : ℝ := 1080 * ν ^ (6:ℕ) * (fS4 s ν) ^ (2:ℕ) * (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm32_1`. -/
@[tmio M, powerlib_domain] private theorem imdm32u1c0 (e s ν : ℝ) :
    (pmdm32u1i0 e s ν =
      pw20r0 e s ν * pu1r0 e s ν + pw20i0 e s ν * pr0r0 e s ν) := by
  simp only [pmdm32u1i0, pr0r0, pu1r0, pw20i0, pw20r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm32_1`. -/
@[tmio M, powerlib_domain] private theorem imdm32u1c4 (e s ν : ℝ) :
    (pmdm32u1r0 e s ν =
      -(pw20r0 e s ν * pr0r0 e s ν) + pw20i0 e s ν * pu1r0 e s ν) := by
  simp only [pmdm32u1r0, pr0r0, pu1r0, pw20i0, pw20r0]; ring
/-- The real part of the step `mdm32_1`. -/
@[tmio M, powerlib_domain] private theorem amdm32u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmdm32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qZsR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qZsI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himdm32u1c4_0 := imdm32u1c4 e s ν
  have himdm32u1c5_0 := imdm31u2c10 e s ν
  have himdm32u1c6_0 := imdm31u2c12 e s ν
  have himdm32u1c7_0 := imdm31u2c13 e s ν
  simp only [qZsI, qZsR, qmdm32_1R, qr0I, qr0R]
  linear_combination w ^ (3:ℕ) * c * β * γ * V ^ (2:ℕ) * himdm32u1c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * V ^ (2:ℕ) * himdm32u1c5_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * V ^ (2:ℕ) * himdm32u1c6_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * himdm32u1c7_0
/-- The imaginary part of the step `mdm32_1`. -/
@[tmio M, powerlib_domain] private theorem amdm32u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmdm32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qZsR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qZsI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himdm32u1c0_0 := imdm32u1c0 e s ν
  have himdm32u1c1_0 := imdm31u2c3 e s ν
  have himdm32u1c2_0 := imdm31u2c5 e s ν
  have himdm32u1c3_0 := imdm31u2c6 e s ν
  simp only [qZsI, qZsR, qmdm32_1I, qr0I, qr0R]
  linear_combination w ^ (3:ℕ) * c * β * γ * V ^ (2:ℕ) * himdm32u1c0_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * V ^ (2:ℕ) * himdm32u1c1_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * V ^ (2:ℕ) * himdm32u1c2_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * himdm32u1c3_0
/-- The closed form of the step `mdm32_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gmdm32u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_Zs x_r0 :
    ℂ) (hX : X = (1/2:ℂ) * star x_Zs * x_r0) (h_Zs : x_Zs * ((qZsD w c e s ν : ℝ) : ℂ) = ((qZsR w c
    e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qZsI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_r0 : x_r0 * ((qr0D w c e s ν : ℝ) : ℂ) = ((qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qmdm32_1D w c e s ν : ℝ) : ℂ) = ((qmdm32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qmdm32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hs_Zs := rep_star h_Zs
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (amdm32u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (amdm32u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qmdm32_1D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qZsD w c e s ν * qr0D w c e
      s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qZsD, qmdm32_1D, qr0D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1/2:ℂ) * star x_Zs * x_r0) * hD0 + ((1:ℂ) * x_r0 * ((qr0D w c e s ν : ℝ) :
      ℂ)) * hs_Zs + ((1:ℂ) * (((qZsR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qZsI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_r0 - hr - I * hi + ((-1:ℂ) * ((qZsI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm32i0 (e s ν : ℝ) : ℝ :=
  58 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν + 2250 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 12696 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 5696 * e ^ (4:ℕ) * ν ^ (7:ℕ)
  - 21 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν + 1467 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 19332 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 9744 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  - 79 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν - 1502 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 1779 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 8732 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 9088 * e ^ (2:ℕ) * ν ^ (9:ℕ) - 507 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 5499 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) - 5292 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 8400 * e * s * ν ^ (9:ℕ)
  + 47 * s ^ (8:ℕ) * ν ^ (3:ℕ) + 78 * s ^ (6:ℕ) * ν ^ (5:ℕ) - 1653 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 15772 * s ^ (2:ℕ) * ν ^ (9:ℕ) + 2112 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pmdm32r0 (e s ν : ℝ) : ℝ :=
  26 * e ^ (4:ℕ) * s ^ (7:ℕ) + 702 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 1596 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 15280 * e ^ (4:ℕ) * s * ν ^ (6:ℕ)
  + 26 * e ^ (3:ℕ) * s ^ (8:ℕ) + 1079 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 7581 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 8356 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 6784 * e ^ (3:ℕ) * ν ^ (8:ℕ) + 244 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 5364 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 18096 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 12976 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) - 100 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 559 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 5205 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 3452 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) + 5888 * e * ν ^ (10:ℕ) - 268 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 2304 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 8124 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 10112 * s * ν ^ (10:ℕ)
/-- Real part of the numerator of `mdm32`. -/
def qmdm32R (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmdm32r0 e s ν * w ^ (3:ℕ) * c * β * γ * V ^ (2:ℕ)
  + pmdm31r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * V ^ (2:ℕ)
  + pmdm31r5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * V ^ (2:ℕ)
  + pmdm31r6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `mdm32`. -/
def qmdm32I (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmdm32i0 e s ν * w ^ (3:ℕ) * c * β * γ * V ^ (2:ℕ)
  + pmdm31i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * V ^ (2:ℕ)
  + pmdm31i5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * V ^ (2:ℕ)
  + pmdm31i6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `mdm32`. -/
def qmdm32D (_w _c _e s ν : ℝ) : ℝ := 2160 * ν ^ (6:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm32`. -/
@[tmio M, powerlib_domain] private theorem imdm32c0 (e s ν : ℝ) :
    (pmdm32i0 e s ν =
      15 * (fS16 s ν) * pmdm32u0i0 e s ν + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm32u1i0 e s ν) := by
  simp only [fS1, fS16, pmdm32i0, pmdm32u0i0, pmdm32u1i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `mdm32`. -/
@[tmio M, powerlib_domain] private theorem imdm32c4 (e s ν : ℝ) :
    (pmdm32r0 e s ν =
      15 * (fS16 s ν) * pmdm32u0r0 e s ν + 2 * (fS1 s ν) ^ (2:ℕ) * pmdm32u1r0 e s ν) := by
  simp only [fS1, fS16, pmdm32r0, pmdm32u0r0, pmdm32u1r0]; ring
/-- The real part of the step `mdm32`. -/
@[tmio M, powerlib_domain] private theorem amdm32r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmdm32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      15 * (fS16 s ν) * qmdm32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2 * (fS1 s ν) ^ (2:ℕ) * qmdm32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himdm32c4_0 := imdm32c4 e s ν
  have himdm32c5_0 := imdm31c10 e s ν
  have himdm32c6_0 := imdm31c12 e s ν
  have himdm32c7_0 := imdm31c13 e s ν
  simp only [qmdm32R, qmdm32_0R, qmdm32_1R]
  linear_combination w ^ (3:ℕ) * c * β * γ * V ^ (2:ℕ) * himdm32c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * V ^ (2:ℕ) * himdm32c5_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * V ^ (2:ℕ) * himdm32c6_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * himdm32c7_0
/-- The imaginary part of the step `mdm32`. -/
@[tmio M, powerlib_domain] private theorem amdm32i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qmdm32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      15 * (fS16 s ν) * qmdm32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2 * (fS1 s ν) ^ (2:ℕ) * qmdm32_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have himdm32c0_0 := imdm32c0 e s ν
  have himdm32c1_0 := imdm31c3 e s ν
  have himdm32c2_0 := imdm31c5 e s ν
  have himdm32c3_0 := imdm31c6 e s ν
  simp only [qmdm32I, qmdm32_0I, qmdm32_1I]
  linear_combination w ^ (3:ℕ) * c * β * γ * V ^ (2:ℕ) * himdm32c0_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ₂ * V ^ (2:ℕ) * himdm32c1_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α * γ * V ^ (2:ℕ) * himdm32c2_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * himdm32c3_0
/-- The closed form of the step `mdm32` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gmdm32 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_mdm32_0
    x_mdm32_1 : ℂ) (hX : X = (1:ℂ) * x_mdm32_0 + (1:ℂ) * x_mdm32_1) (h_mdm32_0 : x_mdm32_0 *
    ((qmdm32_0D w c e s ν : ℝ) : ℂ) = ((qmdm32_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qmdm32_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_mdm32_1 : x_mdm32_1 * ((qmdm32_1D
    w c e s ν : ℝ) : ℂ) = ((qmdm32_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmdm32_1I w c e
    s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qmdm32D w c e s ν : ℝ) : ℂ) = ((qmdm32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qmdm32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (amdm32r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (amdm32i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qmdm32D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((15:ℝ) * (fS16 s ν) * qmdm32_0D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmdm32D, qmdm32_0D]; ring)
  push_cast at hD0
  have hD1 : ((qmdm32D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((2:ℝ) * (fS1 s ν) ^ (2:ℕ) * qmdm32_1D w c
      e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qmdm32D, qmdm32_1D]; ring)
  push_cast at hD1
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_mdm32_0) * hD0 + ((15:ℂ) * ((fS16 s ν : ℝ) : ℂ)) * h_mdm32_0 +
      ((1:ℂ) * x_mdm32_1) * hD1 + ((2:ℂ) * ((fS1 s ν : ℝ) : ℂ) ^ (2:ℕ)) * h_mdm32_1 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu0i0 (e s ν : ℝ) : ℝ :=
  -(52 * e ^ (6:ℕ) * s ^ (6:ℕ)) - 1468 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 6224 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 11392 * e ^ (6:ℕ) * ν ^ (6:ℕ)
  - 104 * e ^ (5:ℕ) * s ^ (7:ℕ) - 3388 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 22724 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 19440 * e ^ (5:ℕ) * s * ν ^ (6:ℕ)
  - 52 * e ^ (4:ℕ) * s ^ (8:ℕ) - 1989 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 20339 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 67700 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 45248 * e ^ (4:ℕ) * ν ^ (8:ℕ) + 158 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 514 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 13984 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 6240 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) + 227 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 4471 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 25238 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 54264 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 21120 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  + 262 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) + 3902 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 8740 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 13200 * e * s * ν ^ (10:ℕ) + 9 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 342 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 1251 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 7740 * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 8640 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu0i1 (e s ν : ℝ) : ℝ :=
  -(90 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)) - 1530 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 1440 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 90 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 2070 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 11340 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 20880 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 11520 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  - 270 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) - 5310 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 16560 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) - 11520 * e * s * ν ^ (10:ℕ) + 90 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 2070 * s ^ (6:ℕ) * ν ^ (6:ℕ) + 11340 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 20880 * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 11520 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu0i2 (e s ν : ℝ) : ℝ :=
  -(52 * e ^ (4:ℕ) * s ^ (6:ℕ)) - 1468 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 6224 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 11392 * e ^ (4:ℕ) * ν ^ (6:ℕ)
  - 52 * e ^ (3:ℕ) * s ^ (7:ℕ) - 2018 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 15574 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 13608 * e ^ (3:ℕ) * s * ν ^ (6:ℕ)
  - 308 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ) - 6672 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 32256 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) - 17792 * e ^ (2:ℕ) * ν ^ (8:ℕ)
  + 164 * e * s ^ (7:ℕ) * ν ^ (2:ℕ) + 1870 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 670 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 2376 * e * s * ν ^ (8:ℕ) + 284 * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 3544 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 6368 * s ^ (2:ℕ) * ν ^ (8:ℕ) - 4992 * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu0i3 (e s ν : ℝ) : ℝ :=
  -(30 * e * s ^ (7:ℕ) * ν ^ (2:ℕ)) - 510 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 480 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 90 * s ^ (6:ℕ) * ν ^ (4:ℕ) - 1650 * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 3480 * s ^ (2:ℕ) * ν ^ (8:ℕ) - 1920 * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu0i4 (e s ν : ℝ) : ℝ :=
  26 * e ^ (3:ℕ) * s ^ (6:ℕ) + 734 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  + 3112 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) - 5696 * e ^ (3:ℕ) * ν ^ (6:ℕ)
  + 26 * e ^ (2:ℕ) * s ^ (7:ℕ) + 694 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 4862 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 16344 * e ^ (2:ℕ) * s * ν ^ (6:ℕ)
  - 4 * e * s ^ (6:ℕ) * ν ^ (2:ℕ) + 454 * e * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 7352 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) + 10944 * e * ν ^ (8:ℕ) - 9 * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 351 * s ^ (5:ℕ) * ν ^ (4:ℕ) - 4158 * s ^ (3:ℕ) * ν ^ (6:ℕ) - 3816 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu0i5 (e s ν : ℝ) : ℝ :=
  -(13 * e ^ (2:ℕ) * s ^ (6:ℕ)) - 367 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 1556 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 2848 * e ^ (2:ℕ) * ν ^ (6:ℕ)
  - 162 * e * s ^ (5:ℕ) * ν ^ (2:ℕ) - 2106 * e * s ^ (3:ℕ) * ν ^ (4:ℕ) - 1944 * e * s * ν ^ (6:ℕ)
  + 23 * s ^ (6:ℕ) * ν ^ (2:ℕ) - 43 * s ^ (4:ℕ) * ν ^ (4:ℕ) - 3284 * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 832 * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu0i6 (e s ν : ℝ) : ℝ :=
  13 * e * s ^ (6:ℕ) + 367 * e * s ^ (4:ℕ) * ν ^ (2:ℕ) + 1556 * e * s ^ (2:ℕ) * ν ^ (4:ℕ)
  - 2848 * e * ν ^ (6:ℕ) + 16 * s ^ (5:ℕ) * ν ^ (2:ℕ) + 758 * s ^ (3:ℕ) * ν ^ (4:ℕ)
  + 4792 * s * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu0r0 (e s ν : ℝ) : ℝ :=
  64 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν + 3032 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  + 19168 * e ^ (6:ℕ) * s * ν ^ (5:ℕ) - 48 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν
  + 2480 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) + 29344 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 26816 * e ^ (5:ℕ) * ν ^ (7:ℕ) - 288 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν
  - 5362 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) - 21764 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 12640 * e ^ (4:ℕ) * s * ν ^ (7:ℕ) - 176 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν
  - 5264 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ) - 38612 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 68304 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ) - 42880 * e ^ (3:ℕ) * ν ^ (9:ℕ)
  - 360 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 4526 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 15760 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 23744 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  + 94 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) + 1534 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 4268 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) + 10352 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) - 576 * e * ν ^ (11:ℕ)
  - 72 * s ^ (7:ℕ) * ν ^ (5:ℕ) + 900 * s ^ (5:ℕ) * ν ^ (7:ℕ) + 9036 * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 8064 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu0r1 (e s ν : ℝ) : ℝ :=
  270 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ) + 4950 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 10440 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ) + 5760 * e ^ (3:ℕ) * ν ^ (9:ℕ)
  + 90 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 1890 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 7560 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 5760 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  - 180 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) - 3870 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 17730 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) - 31320 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) - 17280 * e * ν ^ (11:ℕ)
  - 90 * s ^ (7:ℕ) * ν ^ (5:ℕ) - 1890 * s ^ (5:ℕ) * ν ^ (7:ℕ) - 7560 * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 5760 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu0r2 (e s ν : ℝ) : ℝ :=
  64 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν + 3032 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  + 19168 * e ^ (4:ℕ) * s * ν ^ (5:ℕ) - 96 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν
  + 592 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) + 18128 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 17440 * e ^ (3:ℕ) * ν ^ (7:ℕ) - 160 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν
  - 3444 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) - 15192 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 3808 * e ^ (2:ℕ) * s * ν ^ (7:ℕ) - 636 * e * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 8156 * e * s ^ (4:ℕ) * ν ^ (5:ℕ) - 14272 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) - 6752 * e * ν ^ (9:ℕ)
  + 56 * s ^ (7:ℕ) * ν ^ (3:ℕ) + 380 * s ^ (5:ℕ) * ν ^ (5:ℕ) - 3320 * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 11744 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu0r3 (e s ν : ℝ) : ℝ :=
  90 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) + 1650 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 3480 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) + 1920 * e * ν ^ (9:ℕ) - 30 * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 510 * s ^ (5:ℕ) * ν ^ (5:ℕ) - 480 * s ^ (3:ℕ) * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu0r4 (e s ν : ℝ) : ℝ :=
  -(32 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν) - 1516 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 9584 * e ^ (3:ℕ) * s * ν ^ (5:ℕ) + 3 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν
  - 71 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) - 244 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 12320 * e ^ (2:ℕ) * ν ^ (7:ℕ) + 35 * e * s ^ (7:ℕ) * ν + 1013 * e * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 7504 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) + 10576 * e * s * ν ^ (7:ℕ) - 27 * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 351 * s ^ (4:ℕ) * ν ^ (5:ℕ) + 3996 * s ^ (2:ℕ) * ν ^ (7:ℕ) + 4320 * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu0r5 (e s ν : ℝ) : ℝ :=
  16 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν + 758 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  + 4792 * e ^ (2:ℕ) * s * ν ^ (5:ℕ) - 36 * e * s ^ (6:ℕ) * ν - 324 * e * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 1728 * e * s ^ (2:ℕ) * ν ^ (5:ℕ) + 2016 * e * ν ^ (7:ℕ) - 146 * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 1348 * s ^ (3:ℕ) * ν ^ (5:ℕ) + 2848 * s * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu0r6 (e s ν : ℝ) : ℝ :=
  -(16 * e * s ^ (5:ℕ) * ν) - 758 * e * s ^ (3:ℕ) * ν ^ (3:ℕ) - 4792 * e * s * ν ^ (5:ℕ)
  + 13 * s ^ (6:ℕ) * ν + 367 * s ^ (4:ℕ) * ν ^ (3:ℕ) + 1556 * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 2848 * ν ^ (7:ℕ)
/-- Real part of the numerator of `Dm3pn_0`. -/
def qDm3pn_0R (w c e s ν α β γ α₂ β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3pnu0r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3pnu0r1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pDm3pnu0r2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3pnu0r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pDm3pnu0r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3pnu0r5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3pnu0r6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `Dm3pn_0`. -/
def qDm3pn_0I (w c e s ν α β γ α₂ β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3pnu0i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3pnu0i1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pDm3pnu0i2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3pnu0i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pDm3pnu0i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3pnu0i5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3pnu0i6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
/-- Denominator of `Dm3pn_0`. -/
def qDm3pn_0D (_w _c _e s ν : ℝ) : ℝ := 4320 * ν ^ (7:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu0c0 (e s ν : ℝ) :
    ((fS1 s ν) * pDm3pnu0i0 e s ν =
      pu1r0 e s ν * pmdm31i0 e s ν + pu1i0 e s ν * pmdm31r0 e s ν) := by
  simp only [fS1, pDm3pnu0i0, pmdm31i0, pmdm31r0, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu0c1 (e s ν : ℝ) :
    ((fS1 s ν) * pDm3pnu0i1 e s ν =
      pu1r0 e s ν * pmdm31i1 e s ν + pu1i0 e s ν * pmdm31r1 e s ν) := by
  simp only [fS1, pDm3pnu0i1, pmdm31i1, pmdm31r1, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu0c2 (e s ν : ℝ) :
    ((fS1 s ν) * pDm3pnu0i2 e s ν =
      pu1r0 e s ν * pmdm31i2 e s ν + pu1i0 e s ν * pmdm31r2 e s ν) := by
  simp only [fS1, pDm3pnu0i2, pmdm31i2, pmdm31r2, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu0c3 (e s ν : ℝ) :
    ((fS1 s ν) * pDm3pnu0i3 e s ν =
      pu1r0 e s ν * pmdm31i3 e s ν + pu1i0 e s ν * pmdm31r3 e s ν) := by
  simp only [fS1, pDm3pnu0i3, pmdm31i3, pmdm31r3, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu0c4 (e s ν : ℝ) :
    ((fS1 s ν) * pDm3pnu0i4 e s ν =
      pu1r0 e s ν * pmdm31i4 e s ν + pu1i0 e s ν * pmdm31r4 e s ν) := by
  simp only [fS1, pDm3pnu0i4, pmdm31i4, pmdm31r4, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu0c5 (e s ν : ℝ) :
    ((fS1 s ν) * pDm3pnu0i5 e s ν =
      pu1r0 e s ν * pmdm31i5 e s ν + pu1i0 e s ν * pmdm31r5 e s ν) := by
  simp only [fS1, pDm3pnu0i5, pmdm31i5, pmdm31r5, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu0c6 (e s ν : ℝ) :
    ((fS1 s ν) * pDm3pnu0i6 e s ν =
      pu1r0 e s ν * pmdm31i6 e s ν + pu1i0 e s ν * pmdm31r6 e s ν) := by
  simp only [fS1, pDm3pnu0i6, pmdm31i6, pmdm31r6, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu0c7 (e s ν : ℝ) :
    ((fS1 s ν) * pDm3pnu0r0 e s ν =
      pu1r0 e s ν * pmdm31r0 e s ν - pu1i0 e s ν * pmdm31i0 e s ν) := by
  simp only [fS1, pDm3pnu0r0, pmdm31i0, pmdm31r0, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu0c8 (e s ν : ℝ) :
    ((fS1 s ν) * pDm3pnu0r1 e s ν =
      pu1r0 e s ν * pmdm31r1 e s ν - pu1i0 e s ν * pmdm31i1 e s ν) := by
  simp only [fS1, pDm3pnu0r1, pmdm31i1, pmdm31r1, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu0c9 (e s ν : ℝ) :
    ((fS1 s ν) * pDm3pnu0r2 e s ν =
      pu1r0 e s ν * pmdm31r2 e s ν - pu1i0 e s ν * pmdm31i2 e s ν) := by
  simp only [fS1, pDm3pnu0r2, pmdm31i2, pmdm31r2, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu0c10 (e s ν : ℝ) :
    ((fS1 s ν) * pDm3pnu0r3 e s ν =
      pu1r0 e s ν * pmdm31r3 e s ν - pu1i0 e s ν * pmdm31i3 e s ν) := by
  simp only [fS1, pDm3pnu0r3, pmdm31i3, pmdm31r3, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu0c11 (e s ν : ℝ) :
    ((fS1 s ν) * pDm3pnu0r4 e s ν =
      pu1r0 e s ν * pmdm31r4 e s ν - pu1i0 e s ν * pmdm31i4 e s ν) := by
  simp only [fS1, pDm3pnu0r4, pmdm31i4, pmdm31r4, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu0c12 (e s ν : ℝ) :
    ((fS1 s ν) * pDm3pnu0r5 e s ν =
      pu1r0 e s ν * pmdm31r5 e s ν - pu1i0 e s ν * pmdm31i5 e s ν) := by
  simp only [fS1, pDm3pnu0r5, pmdm31i5, pmdm31r5, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu0c13 (e s ν : ℝ) :
    ((fS1 s ν) * pDm3pnu0r6 e s ν =
      pu1r0 e s ν * pmdm31r6 e s ν - pu1i0 e s ν * pmdm31i6 e s ν) := by
  simp only [fS1, pDm3pnu0r6, pmdm31i6, pmdm31r6, pu1i0, pu1r0]; ring
/-- The real part of the step `Dm3pn_0`. -/
@[tmio M, powerlib_domain] private theorem aDm3pnu0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3pn_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν)) =
      qu1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qu1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3pnu0c7_0 := iDm3pnu0c7 e s ν
  have hiDm3pnu0c8_0 := iDm3pnu0c8 e s ν
  have hiDm3pnu0c9_0 := iDm3pnu0c9 e s ν
  have hiDm3pnu0c10_0 := iDm3pnu0c10 e s ν
  have hiDm3pnu0c11_0 := iDm3pnu0c11 e s ν
  have hiDm3pnu0c12_0 := iDm3pnu0c12 e s ν
  have hiDm3pnu0c13_0 := iDm3pnu0c13 e s ν
  simp only [qDm3pn_0R, qmdm31I, qmdm31R, qu1I, qu1R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnu0c7_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hiDm3pnu0c8_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3pnu0c9_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hiDm3pnu0c10_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3pnu0c11_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnu0c12_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3pnu0c13_0
/-- The imaginary part of the step `Dm3pn_0`. -/
@[tmio M, powerlib_domain] private theorem aDm3pnu0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3pn_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν)) =
      qu1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qu1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3pnu0c0_0 := iDm3pnu0c0 e s ν
  have hiDm3pnu0c1_0 := iDm3pnu0c1 e s ν
  have hiDm3pnu0c2_0 := iDm3pnu0c2 e s ν
  have hiDm3pnu0c3_0 := iDm3pnu0c3 e s ν
  have hiDm3pnu0c4_0 := iDm3pnu0c4 e s ν
  have hiDm3pnu0c5_0 := iDm3pnu0c5 e s ν
  have hiDm3pnu0c6_0 := iDm3pnu0c6 e s ν
  simp only [qDm3pn_0I, qmdm31I, qmdm31R, qu1I, qu1R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnu0c0_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hiDm3pnu0c1_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3pnu0c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hiDm3pnu0c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3pnu0c4_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnu0c5_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3pnu0c6_0
/-- The closed form of the step `Dm3pn_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gDm3pnu0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_u1 x_mdm31 : ℂ) (hX : X = (1:ℂ) * x_u1 * x_mdm31) (h_u1 : x_u1 * ((qu1D w c e s ν : ℝ) : ℂ) =
    ((qu1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qu1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_mdm31 : x_mdm31 * ((qmdm31D w c e s ν : ℝ) : ℂ) = ((qmdm31R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmdm31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qDm3pn_0D w c e s ν : ℝ) : ℂ) = ((qDm3pn_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qDm3pn_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fS1 s ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fS1 s ν) : ℝ) ≠ 0 := fS1_ne s hν
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aDm3pnu0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aDm3pnu0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qDm3pn_0D w c e s ν * ((fS1 s ν)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qu1D w c e s ν * qmdm31D
      w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3pn_0D, qmdm31D, qu1D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_u1 * x_mdm31) * hD0 + ((1:ℂ) * x_mdm31 * ((qmdm31D w c e s ν : ℝ) :
      ℂ)) * h_u1 + ((1:ℂ) * (((qu1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qu1I w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_mdm31 - hr - I * hi + ((1:ℂ) * ((qmdm31I w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qu1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu1i0 (e s ν : ℝ) : ℝ :=
  26 * e ^ (3:ℕ) * s ^ (6:ℕ) + 734 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  + 3112 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) - 5696 * e ^ (3:ℕ) * ν ^ (6:ℕ)
  + 26 * e ^ (2:ℕ) * s ^ (7:ℕ) + 1000 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 6500 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 6624 * e ^ (2:ℕ) * s * ν ^ (6:ℕ)
  + 186 * e * s ^ (6:ℕ) * ν ^ (2:ℕ) + 2528 * e * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 1808 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) + 8000 * e * ν ^ (8:ℕ) - 47 * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 299 * s ^ (5:ℕ) * ν ^ (4:ℕ) - 352 * s ^ (3:ℕ) * ν ^ (6:ℕ) + 8000 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu1i1 (_e s ν : ℝ) : ℝ :=
  30 * s ^ (7:ℕ) * ν ^ (2:ℕ) + 510 * s ^ (5:ℕ) * ν ^ (4:ℕ) + 480 * s ^ (3:ℕ) * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu1i2 (e s ν : ℝ) : ℝ :=
  13 * e * s ^ (6:ℕ) + 367 * e * s ^ (4:ℕ) * ν ^ (2:ℕ) + 1556 * e * s ^ (2:ℕ) * ν ^ (4:ℕ)
  - 2848 * e * ν ^ (6:ℕ) + 146 * s ^ (5:ℕ) * ν ^ (2:ℕ) + 1348 * s ^ (3:ℕ) * ν ^ (4:ℕ)
  - 2848 * s * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu1i3 (_e s ν : ℝ) : ℝ :=
  -(13 * s ^ (6:ℕ)) - 367 * s ^ (4:ℕ) * ν ^ (2:ℕ) - 1556 * s ^ (2:ℕ) * ν ^ (4:ℕ)
  + 2848 * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu1r0 (e s ν : ℝ) : ℝ :=
  -(32 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν) - 1516 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 9584 * e ^ (3:ℕ) * s * ν ^ (5:ℕ) + 21 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν
  - 1169 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) - 14428 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 1088 * e ^ (2:ℕ) * ν ^ (7:ℕ) + 53 * e * s ^ (7:ℕ) * ν + 667 * e * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 1024 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) + 10512 * e * s * ν ^ (7:ℕ) + 221 * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 2005 * s ^ (4:ℕ) * ν ^ (5:ℕ) + 7772 * s ^ (2:ℕ) * ν ^ (7:ℕ) - 2112 * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu1r1 (_e s ν : ℝ) : ℝ :=
  -(90 * s ^ (6:ℕ) * ν ^ (3:ℕ)) - 1650 * s ^ (4:ℕ) * ν ^ (5:ℕ) - 3480 * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 1920 * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu1r2 (e s ν : ℝ) : ℝ :=
  -(16 * e * s ^ (5:ℕ) * ν) - 758 * e * s ^ (3:ℕ) * ν ^ (3:ℕ) - 4792 * e * s * ν ^ (5:ℕ)
  + 23 * s ^ (6:ℕ) * ν - 43 * s ^ (4:ℕ) * ν ^ (3:ℕ) - 3284 * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 832 * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu1r3 (_e s ν : ℝ) : ℝ :=
  16 * s ^ (5:ℕ) * ν + 758 * s ^ (3:ℕ) * ν ^ (3:ℕ) + 4792 * s * ν ^ (5:ℕ)
/-- Real part of the numerator of `Dm3pn_1`. -/
def qDm3pn_1R (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3pnu1r0 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3pnu1r1 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pDm3pnu1r2 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3pnu1r3 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `Dm3pn_1`. -/
def qDm3pn_1I (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3pnu1i0 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3pnu1i1 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pDm3pnu1i2 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3pnu1i3 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `Dm3pn_1`. -/
def qDm3pn_1D (_w _c _e s ν : ℝ) : ℝ := 4320 * ν ^ (7:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu1c0 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) * pDm3pnu1i0 e s ν =
      pu2r0 e s ν * pmdm32i0 e s ν + pu2i0 e s ν * pmdm32r0 e s ν) := by
  simp only [fEN, fS1, pDm3pnu1i0, pmdm32i0, pmdm32r0, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu1c1 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) * pDm3pnu1i1 e s ν =
      pu2r0 e s ν * pmdm31i3 e s ν + pu2i0 e s ν * pmdm31r3 e s ν) := by
  simp only [fEN, fS1, pDm3pnu1i1, pmdm31i3, pmdm31r3, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu1c2 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) * pDm3pnu1i2 e s ν =
      pu2r0 e s ν * pmdm31i5 e s ν + pu2i0 e s ν * pmdm31r5 e s ν) := by
  simp only [fEN, fS1, pDm3pnu1i2, pmdm31i5, pmdm31r5, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu1c3 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) * pDm3pnu1i3 e s ν =
      pu2r0 e s ν * pmdm31i6 e s ν + pu2i0 e s ν * pmdm31r6 e s ν) := by
  simp only [fEN, fS1, pDm3pnu1i3, pmdm31i6, pmdm31r6, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu1c4 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) * pDm3pnu1r0 e s ν =
      pu2r0 e s ν * pmdm32r0 e s ν - pu2i0 e s ν * pmdm32i0 e s ν) := by
  simp only [fEN, fS1, pDm3pnu1r0, pmdm32i0, pmdm32r0, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu1c5 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) * pDm3pnu1r1 e s ν =
      pu2r0 e s ν * pmdm31r3 e s ν - pu2i0 e s ν * pmdm31i3 e s ν) := by
  simp only [fEN, fS1, pDm3pnu1r1, pmdm31i3, pmdm31r3, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu1c6 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) * pDm3pnu1r2 e s ν =
      pu2r0 e s ν * pmdm31r5 e s ν - pu2i0 e s ν * pmdm31i5 e s ν) := by
  simp only [fEN, fS1, pDm3pnu1r2, pmdm31i5, pmdm31r5, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu1c7 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) * pDm3pnu1r3 e s ν =
      pu2r0 e s ν * pmdm31r6 e s ν - pu2i0 e s ν * pmdm31i6 e s ν) := by
  simp only [fEN, fS1, pDm3pnu1r3, pmdm31i6, pmdm31r6, pu2i0, pu2r0]; ring
/-- The real part of the step `Dm3pn_1`. -/
@[tmio M, powerlib_domain] private theorem aDm3pnu1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3pn_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν) * (fEN e ν)) =
      qu2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qu2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3pnu1c4_0 := iDm3pnu1c4 e s ν
  have hiDm3pnu1c5_0 := iDm3pnu1c5 e s ν
  have hiDm3pnu1c6_0 := iDm3pnu1c6 e s ν
  have hiDm3pnu1c7_0 := iDm3pnu1c7 e s ν
  simp only [qDm3pn_1R, qmdm32I, qmdm32R, qu2I, qu2R]
  linear_combination w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3pnu1c4_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hiDm3pnu1c5_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3pnu1c6_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnu1c7_0
/-- The imaginary part of the step `Dm3pn_1`. -/
@[tmio M, powerlib_domain] private theorem aDm3pnu1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3pn_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν) * (fEN e ν)) =
      qu2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qu2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3pnu1c0_0 := iDm3pnu1c0 e s ν
  have hiDm3pnu1c1_0 := iDm3pnu1c1 e s ν
  have hiDm3pnu1c2_0 := iDm3pnu1c2 e s ν
  have hiDm3pnu1c3_0 := iDm3pnu1c3 e s ν
  simp only [qDm3pn_1I, qmdm32I, qmdm32R, qu2I, qu2R]
  linear_combination w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3pnu1c0_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hiDm3pnu1c1_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3pnu1c2_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnu1c3_0
/-- The closed form of the step `Dm3pn_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gDm3pnu1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_u2 x_mdm32 : ℂ) (hX : X = (1:ℂ) * x_u2 * x_mdm32) (h_u2 : x_u2 * ((qu2D w c e s ν : ℝ) : ℂ) =
    ((qu2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qu2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_mdm32 : x_mdm32 * ((qmdm32D w c e s ν : ℝ) : ℂ) = ((qmdm32R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmdm32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qDm3pn_1D w c e s ν : ℝ) : ℂ) = ((qDm3pn_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qDm3pn_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fS1 s ν : ℝ) : ℂ) * ((fEN e ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fS1 s ν) * (fEN e ν) : ℝ) ≠ 0 := mul_ne_zero (fS1_ne s hν) (fEN_ne e hν)
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aDm3pnu1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aDm3pnu1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qDm3pn_1D w c e s ν * ((fS1 s ν) * (fEN e ν)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qu2D w c e s
      ν * qmdm32D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3pn_1D, qmdm32D, qu2D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_u2 * x_mdm32) * hD0 + ((1:ℂ) * x_mdm32 * ((qmdm32D w c e s ν : ℝ) :
      ℂ)) * h_u2 + ((1:ℂ) * (((qu2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qu2I w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_mdm32 - hr - I * hi + ((1:ℂ) * ((qmdm32I w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qu2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu2i0 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (6:ℕ) * s ^ (2:ℕ)) + 16 * e ^ (6:ℕ) * ν ^ (2:ℕ) - 8 * e ^ (5:ℕ) * s ^ (3:ℕ)
  - 4 * e ^ (4:ℕ) * s ^ (4:ℕ) - 37 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 44 * e ^ (4:ℕ) * ν ^ (4:ℕ) - 22 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ)
  - 24 * e ^ (3:ℕ) * s * ν ^ (4:ℕ) - e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 6 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) - 24 * e ^ (2:ℕ) * ν ^ (6:ℕ)
  - 14 * e * s ^ (3:ℕ) * ν ^ (4:ℕ) - 24 * e * s * ν ^ (6:ℕ) + 3 * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 27 * s ^ (2:ℕ) * ν ^ (6:ℕ) + 36 * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu2i1 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (4:ℕ) * s ^ (2:ℕ)) + 16 * e ^ (4:ℕ) * ν ^ (2:ℕ) - 4 * e ^ (3:ℕ) * s ^ (3:ℕ)
  - 14 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) - 8 * e ^ (2:ℕ) * ν ^ (4:ℕ)
  - 4 * e * s ^ (3:ℕ) * ν ^ (2:ℕ) - 10 * s ^ (2:ℕ) * ν ^ (4:ℕ) - 24 * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu2i2 (e s ν : ℝ) : ℝ :=
  4 * e ^ (3:ℕ) * s ^ (2:ℕ) - 16 * e ^ (3:ℕ) * ν ^ (2:ℕ) + 4 * e ^ (2:ℕ) * s ^ (3:ℕ)
  + 8 * e * s ^ (2:ℕ) * ν ^ (2:ℕ) + 32 * e * ν ^ (4:ℕ) - 2 * s ^ (3:ℕ) * ν ^ (2:ℕ)
  + 8 * s * ν ^ (4:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu2i3 (e s ν : ℝ) : ℝ :=
  -(e ^ (2:ℕ) * s ^ (2:ℕ)) + 4 * e ^ (2:ℕ) * ν ^ (2:ℕ) - s ^ (2:ℕ) * ν ^ (2:ℕ) + 4 * ν ^ (4:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu2i4 (e s ν : ℝ) : ℝ :=
  2 * e * s ^ (2:ℕ) - 8 * e * ν ^ (2:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu2r0 (e s ν : ℝ) : ℝ :=
  16 * e ^ (6:ℕ) * s * ν + 24 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν + 32 * e ^ (5:ℕ) * ν ^ (3:ℕ)
  + 20 * e ^ (4:ℕ) * s * ν ^ (3:ℕ) - 8 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν
  - 4 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) - 16 * e ^ (3:ℕ) * ν ^ (5:ℕ)
  - 8 * e ^ (2:ℕ) * s * ν ^ (5:ℕ) - 8 * e * s ^ (4:ℕ) * ν ^ (3:ℕ) - 28 * e * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 48 * e * ν ^ (7:ℕ) - 12 * s * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu2r1 (e s ν : ℝ) : ℝ :=
  16 * e ^ (4:ℕ) * s * ν + 12 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν + 16 * e ^ (3:ℕ) * ν ^ (3:ℕ)
  - 4 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν + 8 * e ^ (2:ℕ) * s * ν ^ (3:ℕ) + 12 * e * s ^ (2:ℕ) * ν ^ (3:ℕ)
  + 16 * e * ν ^ (5:ℕ) - 4 * s ^ (3:ℕ) * ν ^ (3:ℕ) - 8 * s * ν ^ (5:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu2r2 (e s ν : ℝ) : ℝ :=
  -(16 * e ^ (3:ℕ) * s * ν) - 12 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν - 16 * e ^ (2:ℕ) * ν ^ (3:ℕ)
  + 4 * e * s ^ (3:ℕ) * ν + 16 * e * s * ν ^ (3:ℕ) + 8 * s ^ (2:ℕ) * ν ^ (3:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu2r3 (e s ν : ℝ) : ℝ :=
  4 * e ^ (2:ℕ) * s * ν + 4 * s * ν ^ (3:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnu2r4 (e s ν : ℝ) : ℝ :=
  -(8 * e * s * ν)
/-- Real part of the numerator of `Dm3pn_2`. -/
def qDm3pn_2R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3pnu2r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3pnu2r1 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3pnu2r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3pnu2r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3pnu2r4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pXsu1i1 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `Dm3pn_2`. -/
def qDm3pn_2I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3pnu2i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3pnu2i1 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3pnu2i2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3pnu2i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3pnu2i4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pXsu1r1 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `Dm3pn_2`. -/
def qDm3pn_2D (_w _c _e s ν : ℝ) : ℝ := 576 * ν ^ (7:ℕ) * (fS1 s ν) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu2c0 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) ^ (2:ℕ) * pDm3pnu2i0 e s ν =
      -(pb1r0 e s ν * pKpeqr0 e s ν) - pb1i0 e s ν * pKpeqi0 e s ν) := by
  simp only [fEN, fS1, pDm3pnu2i0, pKpeqi0, pKpeqr0, pb1i0, pb1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu2c1 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) ^ (2:ℕ) * pDm3pnu2i1 e s ν =
      -(pb1r0 e s ν * pKpeqr1 e s ν) - pb1r1 e s ν * pKpeqr0 e s ν - pb1i0 e s ν * pKpeqi1 e s ν
      - pb1i1 e s ν * pKpeqi0 e s ν) := by
  simp only [fEN, fS1, pDm3pnu2i1, pKpeqi0, pKpeqi1, pKpeqr0, pKpeqr1, pb1i0, pb1i1, pb1r0, pb1r1];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu2c2 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) ^ (2:ℕ) * pDm3pnu2i2 e s ν =
      -(pb1r0 e s ν * pKpequ1r0 e s ν) - pb1u1r0 e s ν * pKpeqr0 e s ν
      - pb1i0 e s ν * pKpequ1i0 e s ν - pb1u1i0 e s ν * pKpeqi0 e s ν) := by
  simp only [fEN, fS1, pDm3pnu2i2, pKpeqi0, pKpeqr0, pKpequ1i0, pKpequ1r0, pb1i0, pb1r0, pb1u1i0,
      pb1u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu2c3 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) ^ (2:ℕ) * pDm3pnu2i3 e s ν =
      -(pb1r1 e s ν * pKpeqr1 e s ν) - pb1i1 e s ν * pKpeqi1 e s ν) := by
  simp only [fEN, fS1, pDm3pnu2i3, pKpeqi1, pKpeqr1, pb1i1, pb1r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu2c4 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) ^ (2:ℕ) * pDm3pnu2i4 e s ν =
      -(pb1r1 e s ν * pKpequ1r0 e s ν) - pb1u1r0 e s ν * pKpeqr1 e s ν
      - pb1i1 e s ν * pKpequ1i0 e s ν - pb1u1i0 e s ν * pKpeqi1 e s ν) := by
  simp only [fEN, fS1, pDm3pnu2i4, pKpeqi1, pKpeqr1, pKpequ1i0, pKpequ1r0, pb1i1, pb1r1, pb1u1i0,
      pb1u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu2c5 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) ^ (2:ℕ) * pXsu1r1 e s ν =
      -(pb1u1r0 e s ν * pKpequ1r0 e s ν) - pb1u1i0 e s ν * pKpequ1i0 e s ν) := by
  simp only [fEN, fS1, pKpequ1i0, pKpequ1r0, pXsu1r1, pb1u1i0, pb1u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu2c6 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) ^ (2:ℕ) * pDm3pnu2r0 e s ν =
      -(pb1r0 e s ν * pKpeqi0 e s ν) + pb1i0 e s ν * pKpeqr0 e s ν) := by
  simp only [fEN, fS1, pDm3pnu2r0, pKpeqi0, pKpeqr0, pb1i0, pb1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu2c7 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) ^ (2:ℕ) * pDm3pnu2r1 e s ν =
      -(pb1r0 e s ν * pKpeqi1 e s ν) - pb1r1 e s ν * pKpeqi0 e s ν + pb1i0 e s ν * pKpeqr1 e s ν
      + pb1i1 e s ν * pKpeqr0 e s ν) := by
  simp only [fEN, fS1, pDm3pnu2r1, pKpeqi0, pKpeqi1, pKpeqr0, pKpeqr1, pb1i0, pb1i1, pb1r0, pb1r1];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu2c8 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) ^ (2:ℕ) * pDm3pnu2r2 e s ν =
      -(pb1r0 e s ν * pKpequ1i0 e s ν) - pb1u1r0 e s ν * pKpeqi0 e s ν
      + pb1i0 e s ν * pKpequ1r0 e s ν + pb1u1i0 e s ν * pKpeqr0 e s ν) := by
  simp only [fEN, fS1, pDm3pnu2r2, pKpeqi0, pKpeqr0, pKpequ1i0, pKpequ1r0, pb1i0, pb1r0, pb1u1i0,
      pb1u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu2c9 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) ^ (2:ℕ) * pDm3pnu2r3 e s ν =
      -(pb1r1 e s ν * pKpeqi1 e s ν) + pb1i1 e s ν * pKpeqr1 e s ν) := by
  simp only [fEN, fS1, pDm3pnu2r3, pKpeqi1, pKpeqr1, pb1i1, pb1r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu2c10 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) ^ (2:ℕ) * pDm3pnu2r4 e s ν =
      -(pb1r1 e s ν * pKpequ1i0 e s ν) - pb1u1r0 e s ν * pKpeqi1 e s ν
      + pb1i1 e s ν * pKpequ1r0 e s ν + pb1u1i0 e s ν * pKpeqr1 e s ν) := by
  simp only [fEN, fS1, pDm3pnu2r4, pKpeqi1, pKpeqr1, pKpequ1i0, pKpequ1r0, pb1i1, pb1r1, pb1u1i0,
      pb1u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnu2c11 (e s ν : ℝ) :
    ((fS1 s ν) * (fEN e ν) ^ (2:ℕ) * pXsu1i1 e s ν =
      -(pb1u1r0 e s ν * pKpequ1i0 e s ν) + pb1u1i0 e s ν * pKpequ1r0 e s ν) := by
  simp only [fEN, fS1, pKpequ1i0, pKpequ1r0, pXsu1i1, pb1u1i0, pb1u1r0]; ring
/-- The real part of the step `Dm3pn_2`. -/
@[tmio M, powerlib_domain] private theorem aDm3pnu2r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3pn_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν) * (fEN e ν) ^ (2:ℕ)) =
      -(qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qC3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
      - qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qC3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3pnu2c6_0 := iDm3pnu2c6 e s ν
  have hiDm3pnu2c7_0 := iDm3pnu2c7 e s ν
  have hiDm3pnu2c8_0 := iDm3pnu2c8 e s ν
  have hiDm3pnu2c9_0 := iDm3pnu2c9 e s ν
  have hiDm3pnu2c10_0 := iDm3pnu2c10 e s ν
  have hiDm3pnu2c11_0 := iDm3pnu2c11 e s ν
  simp only [qC3qI, qC3qR, qDm3pn_2R, qb1I, qb1R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnu2c6_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3pnu2c7_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3pnu2c8_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnu2c9_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3pnu2c10_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnu2c11_0
/-- The imaginary part of the step `Dm3pn_2`. -/
@[tmio M, powerlib_domain] private theorem aDm3pnu2i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3pn_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fS1 s ν) * (fEN e ν) ^ (2:ℕ)) =
      qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qC3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qC3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3pnu2c0_0 := iDm3pnu2c0 e s ν
  have hiDm3pnu2c1_0 := iDm3pnu2c1 e s ν
  have hiDm3pnu2c2_0 := iDm3pnu2c2 e s ν
  have hiDm3pnu2c3_0 := iDm3pnu2c3 e s ν
  have hiDm3pnu2c4_0 := iDm3pnu2c4 e s ν
  have hiDm3pnu2c5_0 := iDm3pnu2c5 e s ν
  simp only [qC3qI, qC3qR, qDm3pn_2I, qb1I, qb1R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnu2c0_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3pnu2c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3pnu2c2_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnu2c3_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3pnu2c4_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnu2c5_0
/-- The closed form of the step `Dm3pn_2` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gDm3pnu2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_b1 x_C3q : ℂ) (hX : X = (-1:ℂ) * x_b1 * star x_C3q) (h_b1 : x_b1 * ((qb1D w c e s ν : ℝ) : ℂ)
    = ((qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_C3q : x_C3q * ((qC3qD w c e s ν : ℝ) : ℂ) = ((qC3qR w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qC3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qDm3pn_2D w c e s ν : ℝ) : ℂ) = ((qDm3pn_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qDm3pn_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fS1 s ν : ℝ) : ℂ) * ((fEN e ν : ℝ) : ℂ) ^ (2:ℕ)) ≠ 0 := by
    have h : ((fS1 s ν) * (fEN e ν) ^ (2:ℕ) : ℝ) ≠ 0 := mul_ne_zero (fS1_ne s hν) (pow_ne_zero _
        (fEN_ne e hν))
    exact_mod_cast h
  have hs_C3q := rep_star h_C3q
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aDm3pnu2r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aDm3pnu2i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qDm3pn_2D w c e s ν * ((fS1 s ν) * (fEN e ν) ^ (2:ℕ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qb1D
      w c e s ν * qC3qD w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qC3qD, qDm3pn_2D, qb1D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((-1:ℂ) * x_b1 * star x_C3q) * hD0 + ((-1:ℂ) * star x_C3q * ((qC3qD w c e s
      ν : ℝ) : ℂ)) * h_b1 + ((-1:ℂ) * (((qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qb1I w
      c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * hs_C3q - hr - I * hi + ((1:ℂ) * ((qC3qI w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pni0 (e s ν : ℝ) : ℝ :=
  -(164 * e ^ (6:ℕ) * s ^ (6:ℕ)) - 3716 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 9328 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 26624 * e ^ (6:ℕ) * ν ^ (6:ℕ)
  - 328 * e ^ (5:ℕ) * s ^ (7:ℕ) - 8816 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 47368 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 38880 * e ^ (5:ℕ) * s * ν ^ (6:ℕ)
  - 164 * e ^ (4:ℕ) * s ^ (8:ℕ) - 5553 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 51733 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 155500 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 101056 * e ^ (4:ℕ) * ν ^ (8:ℕ) - 14 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 4942 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 39368 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 18240 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) + 439 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 8597 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 48346 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 100968 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 36480 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  + 314 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) + 3874 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 8000 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 20640 * e * s * ν ^ (10:ℕ) + 63 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 486 * s ^ (6:ℕ) * ν ^ (6:ℕ) + 5643 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 31140 * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 25920 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pni1 (e s ν : ℝ) : ℝ :=
  -(180 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)) - 3060 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 2880 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 180 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 4140 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 22680 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 41760 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 23040 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  - 540 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) - 10620 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 33120 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) - 23040 * e * s * ν ^ (10:ℕ) + 180 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 4140 * s ^ (6:ℕ) * ν ^ (6:ℕ) + 22680 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 41760 * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 23040 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pni2 (e s ν : ℝ) : ℝ :=
  -(164 * e ^ (4:ℕ) * s ^ (6:ℕ)) - 3716 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 9328 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 26624 * e ^ (4:ℕ) * ν ^ (6:ℕ)
  - 164 * e ^ (3:ℕ) * s ^ (7:ℕ) - 5056 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 32108 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 27216 * e ^ (3:ℕ) * s * ν ^ (6:ℕ)
  - 826 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ) - 17034 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 69912 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) - 37504 * e ^ (2:ℕ) * ν ^ (8:ℕ)
  + 268 * e * s ^ (7:ℕ) * ν ^ (2:ℕ) + 2720 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 2300 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 4752 * e * s * ν ^ (8:ℕ) + 418 * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 4178 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 4216 * s ^ (2:ℕ) * ν ^ (8:ℕ) - 15744 * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pni3 (e s ν : ℝ) : ℝ :=
  -(60 * e * s ^ (7:ℕ) * ν ^ (2:ℕ)) - 1020 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 960 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 180 * s ^ (6:ℕ) * ν ^ (4:ℕ) - 3300 * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 6960 * s ^ (2:ℕ) * ν ^ (8:ℕ) - 3840 * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pni4 (e s ν : ℝ) : ℝ :=
  164 * e ^ (3:ℕ) * s ^ (6:ℕ) + 3716 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  + 9328 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) - 26624 * e ^ (3:ℕ) * ν ^ (6:ℕ)
  + 164 * e ^ (2:ℕ) * s ^ (7:ℕ) + 4408 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 23684 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 19440 * e ^ (2:ℕ) * s * ν ^ (6:ℕ)
  + 484 * e * s ^ (6:ℕ) * ν ^ (2:ℕ) + 8484 * e * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 21168 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) + 45568 * e * ν ^ (8:ℕ) - 142 * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 1690 * s ^ (5:ℕ) * ν ^ (4:ℕ) - 7460 * s ^ (3:ℕ) * ν ^ (6:ℕ) + 10288 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pni5 (_e s ν : ℝ) : ℝ :=
  60 * s ^ (7:ℕ) * ν ^ (2:ℕ) + 1020 * s ^ (5:ℕ) * ν ^ (4:ℕ) + 960 * s ^ (3:ℕ) * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pni6 (e s ν : ℝ) : ℝ :=
  -(41 * e ^ (2:ℕ) * s ^ (6:ℕ)) - 929 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 2332 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 6656 * e ^ (2:ℕ) * ν ^ (6:ℕ)
  - 324 * e * s ^ (5:ℕ) * ν ^ (2:ℕ) - 4212 * e * s ^ (3:ℕ) * ν ^ (4:ℕ) - 3888 * e * s * ν ^ (6:ℕ)
  + 31 * s ^ (6:ℕ) * ν ^ (2:ℕ) - 281 * s ^ (4:ℕ) * ν ^ (4:ℕ) - 5788 * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 2624 * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pni7 (e s ν : ℝ) : ℝ :=
  82 * e * s ^ (6:ℕ) + 1858 * e * s ^ (4:ℕ) * ν ^ (2:ℕ) + 4664 * e * s ^ (2:ℕ) * ν ^ (4:ℕ)
  - 13312 * e * ν ^ (6:ℕ) + 324 * s ^ (5:ℕ) * ν ^ (2:ℕ) + 4212 * s ^ (3:ℕ) * ν ^ (4:ℕ)
  + 3888 * s * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pni8 (_e s ν : ℝ) : ℝ :=
  -(41 * s ^ (6:ℕ)) - 929 * s ^ (4:ℕ) * ν ^ (2:ℕ) - 2332 * s ^ (2:ℕ) * ν ^ (4:ℕ)
  + 6656 * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnr0 (e s ν : ℝ) : ℝ :=
  368 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν + 10144 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  + 42176 * e ^ (6:ℕ) * s * ν ^ (5:ℕ) + 264 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν
  + 11560 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) + 72608 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 61312 * e ^ (5:ℕ) * ν ^ (7:ℕ) - 576 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν
  - 10424 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) - 38428 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 20480 * e ^ (4:ℕ) * s * ν ^ (7:ℕ) - 472 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν
  - 12628 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ) - 80404 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 141648 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ) - 89600 * e ^ (3:ℕ) * ν ^ (9:ℕ)
  - 720 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 9172 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 33560 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 49408 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  + 68 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) + 608 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 1244 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) + 1744 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) - 12672 * e * ν ^ (11:ℕ)
  - 144 * s ^ (7:ℕ) * ν ^ (5:ℕ) + 1620 * s ^ (5:ℕ) * ν ^ (7:ℕ) + 15012 * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 13248 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnr1 (e s ν : ℝ) : ℝ :=
  540 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ) + 9900 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 20880 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ) + 11520 * e ^ (3:ℕ) * ν ^ (9:ℕ)
  + 180 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 3780 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 15120 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 11520 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  - 360 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) - 7740 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 35460 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) - 62640 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) - 34560 * e * ν ^ (11:ℕ)
  - 180 * s ^ (7:ℕ) * ν ^ (5:ℕ) - 3780 * s ^ (5:ℕ) * ν ^ (7:ℕ) - 15120 * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 11520 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnr2 (e s ν : ℝ) : ℝ :=
  368 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν + 10144 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  + 42176 * e ^ (4:ℕ) * s * ν ^ (5:ℕ) - 12 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν
  + 4484 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) + 43216 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 38720 * e ^ (3:ℕ) * ν ^ (7:ℕ) - 380 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν
  - 7788 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) - 29304 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 5696 * e ^ (2:ℕ) * s * ν ^ (7:ℕ) - 1092 * e * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 13012 * e * s ^ (4:ℕ) * ν ^ (5:ℕ) - 21584 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) - 9664 * e * ν ^ (9:ℕ)
  + 52 * s ^ (7:ℕ) * ν ^ (3:ℕ) - 380 * s ^ (5:ℕ) * ν ^ (5:ℕ) - 9640 * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 25408 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnr3 (e s ν : ℝ) : ℝ :=
  180 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) + 3300 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 6960 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) + 3840 * e * ν ^ (9:ℕ) - 60 * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 1020 * s ^ (5:ℕ) * ν ^ (5:ℕ) - 960 * s ^ (3:ℕ) * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnr4 (e s ν : ℝ) : ℝ :=
  -(368 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν) - 10144 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 42176 * e ^ (3:ℕ) * s * ν ^ (5:ℕ) - 132 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν
  - 5780 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) - 36304 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 30656 * e ^ (2:ℕ) * ν ^ (7:ℕ) + 236 * e * s ^ (7:ℕ) * ν + 4620 * e * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 18000 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) + 46016 * e * s * ν ^ (7:ℕ) + 508 * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 5348 * s ^ (4:ℕ) * ν ^ (5:ℕ) + 25456 * s ^ (2:ℕ) * ν ^ (7:ℕ) + 4416 * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnr5 (_e s ν : ℝ) : ℝ :=
  -(180 * s ^ (6:ℕ) * ν ^ (3:ℕ)) - 3300 * s ^ (4:ℕ) * ν ^ (5:ℕ) - 6960 * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 3840 * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnr6 (e s ν : ℝ) : ℝ :=
  92 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν + 2536 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  + 10544 * e ^ (2:ℕ) * s * ν ^ (5:ℕ) - 72 * e * s ^ (6:ℕ) * ν - 648 * e * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 3456 * e * s ^ (2:ℕ) * ν ^ (5:ℕ) + 4032 * e * ν ^ (7:ℕ) - 232 * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 1676 * s ^ (3:ℕ) * ν ^ (5:ℕ) + 6656 * s * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnr7 (e s ν : ℝ) : ℝ :=
  -(184 * e * s ^ (5:ℕ) * ν) - 5072 * e * s ^ (3:ℕ) * ν ^ (3:ℕ) - 21088 * e * s * ν ^ (5:ℕ)
  + 72 * s ^ (6:ℕ) * ν + 648 * s ^ (4:ℕ) * ν ^ (3:ℕ) - 3456 * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 4032 * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3pnr8 (_e s ν : ℝ) : ℝ :=
  92 * s ^ (5:ℕ) * ν + 2536 * s ^ (3:ℕ) * ν ^ (3:ℕ) + 10544 * s * ν ^ (5:ℕ)
/-- Real part of the numerator of `Dm3pn`. -/
def qDm3pnR (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3pnr0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3pnr1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pDm3pnr2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3pnr3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pDm3pnr4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3pnr5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pDm3pnr6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3pnr7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3pnr8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `Dm3pn`. -/
def qDm3pnI (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3pni0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3pni1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pDm3pni2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3pni3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pDm3pni4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3pni5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pDm3pni6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3pni7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3pni8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `Dm3pn`. -/
def qDm3pnD (_w _c _e s ν : ℝ) : ℝ := 8640 * ν ^ (7:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc0 (e s ν : ℝ) :
    (pDm3pni0 e s ν =
      2 * pDm3pnu0i0 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3pnu2i0 e s ν) := by
  simp only [fS1, fS16, pDm3pni0, pDm3pnu0i0, pDm3pnu2i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc1 (e s ν : ℝ) :
    (pDm3pni1 e s ν =
      2 * pDm3pnu0i1 e s ν) := by
  simp only [pDm3pni1, pDm3pnu0i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc2 (e s ν : ℝ) :
    (pDm3pni2 e s ν =
      2 * pDm3pnu0i2 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3pnu2i1 e s ν) := by
  simp only [fS1, fS16, pDm3pni2, pDm3pnu0i2, pDm3pnu2i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc3 (e s ν : ℝ) :
    (pDm3pni3 e s ν =
      2 * pDm3pnu0i3 e s ν) := by
  simp only [pDm3pni3, pDm3pnu0i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc4 (e s ν : ℝ) :
    (pDm3pni4 e s ν =
      2 * pDm3pnu0i4 e s ν + 2 * pDm3pnu1i0 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3pnu2i2 e s
          ν) := by
  simp only [fS1, fS16, pDm3pni4, pDm3pnu0i4, pDm3pnu1i0, pDm3pnu2i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc5 (e s ν : ℝ) :
    (pDm3pni5 e s ν =
      2 * pDm3pnu1i1 e s ν) := by
  simp only [pDm3pni5, pDm3pnu1i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc6 (e s ν : ℝ) :
    (pDm3pni6 e s ν =
      2 * pDm3pnu0i5 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3pnu2i3 e s ν) := by
  simp only [fS1, fS16, pDm3pni6, pDm3pnu0i5, pDm3pnu2i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc7 (e s ν : ℝ) :
    (pDm3pni7 e s ν =
      2 * pDm3pnu0i6 e s ν + 2 * pDm3pnu1i2 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3pnu2i4 e s
          ν) := by
  simp only [fS1, fS16, pDm3pni7, pDm3pnu0i6, pDm3pnu1i2, pDm3pnu2i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc8 (e s ν : ℝ) :
    (pDm3pni8 e s ν =
      2 * pDm3pnu1i3 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pXsu1r1 e s ν) := by
  simp only [fS1, fS16, pDm3pni8, pDm3pnu1i3, pXsu1r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc9 (e s ν : ℝ) :
    (pDm3pnr0 e s ν =
      2 * pDm3pnu0r0 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3pnu2r0 e s ν) := by
  simp only [fS1, fS16, pDm3pnr0, pDm3pnu0r0, pDm3pnu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc10 (e s ν : ℝ) :
    (pDm3pnr1 e s ν =
      2 * pDm3pnu0r1 e s ν) := by
  simp only [pDm3pnr1, pDm3pnu0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc11 (e s ν : ℝ) :
    (pDm3pnr2 e s ν =
      2 * pDm3pnu0r2 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3pnu2r1 e s ν) := by
  simp only [fS1, fS16, pDm3pnr2, pDm3pnu0r2, pDm3pnu2r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc12 (e s ν : ℝ) :
    (pDm3pnr3 e s ν =
      2 * pDm3pnu0r3 e s ν) := by
  simp only [pDm3pnr3, pDm3pnu0r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc13 (e s ν : ℝ) :
    (pDm3pnr4 e s ν =
      2 * pDm3pnu0r4 e s ν + 2 * pDm3pnu1r0 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3pnu2r2 e s
          ν) := by
  simp only [fS1, fS16, pDm3pnr4, pDm3pnu0r4, pDm3pnu1r0, pDm3pnu2r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc14 (e s ν : ℝ) :
    (pDm3pnr5 e s ν =
      2 * pDm3pnu1r1 e s ν) := by
  simp only [pDm3pnr5, pDm3pnu1r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc15 (e s ν : ℝ) :
    (pDm3pnr6 e s ν =
      2 * pDm3pnu0r5 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3pnu2r3 e s ν) := by
  simp only [fS1, fS16, pDm3pnr6, pDm3pnu0r5, pDm3pnu2r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc16 (e s ν : ℝ) :
    (pDm3pnr7 e s ν =
      2 * pDm3pnu0r6 e s ν + 2 * pDm3pnu1r2 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3pnu2r4 e s
          ν) := by
  simp only [fS1, fS16, pDm3pnr7, pDm3pnu0r6, pDm3pnu1r2, pDm3pnu2r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem iDm3pnc17 (e s ν : ℝ) :
    (pDm3pnr8 e s ν =
      2 * pDm3pnu1r3 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pXsu1i1 e s ν) := by
  simp only [fS1, fS16, pDm3pnr8, pDm3pnu1r3, pXsu1i1]; ring
/-- The real part of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem aDm3pnr (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3pnR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      2 * qDm3pn_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2 * qDm3pn_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 15 * (fS1 s ν) * (fS16 s ν) * qDm3pn_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3pnc9_0 := iDm3pnc9 e s ν
  have hiDm3pnc10_0 := iDm3pnc10 e s ν
  have hiDm3pnc11_0 := iDm3pnc11 e s ν
  have hiDm3pnc12_0 := iDm3pnc12 e s ν
  have hiDm3pnc13_0 := iDm3pnc13 e s ν
  have hiDm3pnc14_0 := iDm3pnc14 e s ν
  have hiDm3pnc15_0 := iDm3pnc15 e s ν
  have hiDm3pnc16_0 := iDm3pnc16 e s ν
  have hiDm3pnc17_0 := iDm3pnc17 e s ν
  simp only [qDm3pnR, qDm3pn_0R, qDm3pn_1R, qDm3pn_2R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnc9_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hiDm3pnc10_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3pnc11_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hiDm3pnc12_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3pnc13_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hiDm3pnc14_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnc15_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3pnc16_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnc17_0
/-- The imaginary part of the step `Dm3pn`. -/
@[tmio M, powerlib_domain] private theorem aDm3pni (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3pnI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      2 * qDm3pn_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2 * qDm3pn_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 15 * (fS1 s ν) * (fS16 s ν) * qDm3pn_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3pnc0_0 := iDm3pnc0 e s ν
  have hiDm3pnc1_0 := iDm3pnc1 e s ν
  have hiDm3pnc2_0 := iDm3pnc2 e s ν
  have hiDm3pnc3_0 := iDm3pnc3 e s ν
  have hiDm3pnc4_0 := iDm3pnc4 e s ν
  have hiDm3pnc5_0 := iDm3pnc5 e s ν
  have hiDm3pnc6_0 := iDm3pnc6 e s ν
  have hiDm3pnc7_0 := iDm3pnc7 e s ν
  have hiDm3pnc8_0 := iDm3pnc8 e s ν
  simp only [qDm3pnI, qDm3pn_0I, qDm3pn_1I, qDm3pn_2I]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnc0_0 + w ^ (2:ℕ) * c * β₂ * V ^
      (2:ℕ) * hiDm3pnc1_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3pnc2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hiDm3pnc3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3pnc4_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hiDm3pnc5_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnc6_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3pnc7_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3pnc8_0
/-- The closed form of the step `Dm3pn` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gDm3pn (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_Dm3pn_0
    x_Dm3pn_1 x_Dm3pn_2 : ℂ) (hX : X = (1:ℂ) * x_Dm3pn_0 + (1:ℂ) * x_Dm3pn_1 + (1:ℂ) * x_Dm3pn_2)
    (h_Dm3pn_0 : x_Dm3pn_0 * ((qDm3pn_0D w c e s ν : ℝ) : ℂ) = ((qDm3pn_0R w c e s ν α β γ α₂ β₂ γ₂
    α₃ k V : ℝ) : ℂ) + ((qDm3pn_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_Dm3pn_1 :
    x_Dm3pn_1 * ((qDm3pn_1D w c e s ν : ℝ) : ℂ) = ((qDm3pn_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) + ((qDm3pn_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_Dm3pn_2 : x_Dm3pn_2 *
    ((qDm3pn_2D w c e s ν : ℝ) : ℂ) = ((qDm3pn_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qDm3pn_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qDm3pnD w c e s ν : ℝ) : ℂ) = ((qDm3pnR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qDm3pnI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aDm3pnr w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aDm3pni w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qDm3pnD w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qDm3pn_0D w c e s ν : ℝ) :
      ℂ) :=
    congrArg _ (by simp only [qDm3pnD, qDm3pn_0D]; ring)
  push_cast at hD0
  have hD1 : ((qDm3pnD w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((2:ℝ) * 1 * qDm3pn_1D w c e s ν : ℝ) :
      ℂ) :=
    congrArg _ (by simp only [qDm3pnD, qDm3pn_1D]; ring)
  push_cast at hD1
  have hD2 : ((qDm3pnD w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((15:ℝ) * (fS1 s ν) * (fS16 s ν) *
      qDm3pn_2D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3pnD, qDm3pn_2D]; ring)
  push_cast at hD2
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_Dm3pn_0) * hD0 + ((2:ℂ)) * h_Dm3pn_0 + ((1:ℂ) * x_Dm3pn_1) * hD1 +
      ((2:ℂ)) * h_Dm3pn_1 + ((1:ℂ) * x_Dm3pn_2) * hD2 + ((15:ℂ) * ((fS1 s ν : ℝ) : ℂ) * ((fS16 s
      ν : ℝ) : ℂ)) * h_Dm3pn_2 - hr - I * hi
/-- Real part of the numerator of `Dm3p`. -/
def qDm3pR (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  -(pDm3pni0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ))
  - pDm3pni1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  - pDm3pni2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  - pDm3pni3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  - pDm3pni4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  - pDm3pni5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  - pDm3pni6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  - pDm3pni7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  - pDm3pni8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `Dm3p`. -/
def qDm3pI (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3pnr0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3pnr1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pDm3pnr2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3pnr3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pDm3pnr4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3pnr5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pDm3pnr6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3pnr7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3pnr8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `Dm3p`. -/
def qDm3pD (_w _c _e s ν : ℝ) : ℝ := 34560 * ν ^ (8:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS16 s ν)
/-- The closed form of the step `Dm3p` (a harmonic solve) of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gDm3p (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_Dm3pn : ℂ) (hX : X = x_Dm3pn / (I * (((-4:ℝ) * ν : ℝ) : ℂ))) (h_Dm3pn : x_Dm3pn * ((qDm3pnD w
    c e s ν : ℝ) : ℂ) = ((qDm3pnR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3pnI w c e s ν α
    β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qDm3pD w c e s ν : ℝ) : ℂ) = ((qDm3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qDm3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have h := divI_rep x_Dm3pn ((-4:ℝ) * ν) (qDm3pnD w c e s ν) (qDm3pnR w c e s ν α β γ α₂ β₂ γ₂ α₃
      k V) (qDm3pnI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V) (mul_ne_zero (by norm_num) hν) h_Dm3pn
  have hD : ((qDm3pD w c e s ν : ℝ) : ℂ) = (-1:ℂ) * ((((-4:ℝ) * ν * qDm3pnD w c e s ν) : ℝ) : ℂ) :=
      by
    simp only [qDm3pD, qDm3pnD]; push_cast; ring
  rw [hX, hD]
  simp only [qDm3pR, qDm3pI, qDm3pnR, qDm3pnI] at h ⊢
  push_cast at h ⊢
  linear_combination (-1:ℂ) * h
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu0i0 (e s ν : ℝ) : ℝ :=
  52 * e ^ (6:ℕ) * s ^ (8:ℕ) + 1288 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 1308 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 55952 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 11392 * e ^ (6:ℕ) * ν ^ (8:ℕ) + 104 * e ^ (5:ℕ) * s ^ (9:ℕ)
  + 3380 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 14376 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 61972 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 73072 * e ^ (5:ℕ) * s * ν ^ (8:ℕ)
  + 52 * e ^ (4:ℕ) * s ^ (10:ℕ) + 2513 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 29074 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 90889 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 2828 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 45248 * e ^ (4:ℕ) * ν ^ (10:ℕ)
  + 194 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 10172 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 91722 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 128864 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 79520 * e ^ (3:ℕ) * s * ν ^ (10:ℕ) - 227 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 3524 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 11715 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 2494 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 80632 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 21120 * e ^ (2:ℕ) * ν ^ (12:ℕ) - 450 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 6708 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) - 13374 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 25164 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 14352 * e * s * ν ^ (12:ℕ) - 9 * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 495 * s ^ (8:ℕ) * ν ^ (6:ℕ) - 891 * s ^ (6:ℕ) * ν ^ (8:ℕ) - 27063 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 17028 * s ^ (2:ℕ) * ν ^ (12:ℕ) + 8640 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu0i1 (e s ν : ℝ) : ℝ :=
  90 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 900 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 9990 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 22320 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 11520 * e ^ (3:ℕ) * s * ν ^ (10:ℕ) + 90 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 1800 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 5490 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 5580 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 20880 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 11520 * e ^ (2:ℕ) * ν ^ (12:ℕ) + 630 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 12780 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) + 46710 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 57600 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 23040 * e * s * ν ^ (12:ℕ) - 90 * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 1800 * s ^ (8:ℕ) * ν ^ (6:ℕ) - 5490 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 5580 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 20880 * s ^ (2:ℕ) * ν ^ (12:ℕ) + 11520 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu0i2 (e s ν : ℝ) : ℝ :=
  52 * e ^ (4:ℕ) * s ^ (8:ℕ) + 1288 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 1308 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 55952 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 11392 * e ^ (4:ℕ) * ν ^ (8:ℕ) + 52 * e ^ (3:ℕ) * s ^ (9:ℕ)
  + 2158 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 12372 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 38222 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 48488 * e ^ (3:ℕ) * s * ν ^ (8:ℕ)
  + 628 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 13252 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 55968 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 6848 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 17792 * e ^ (2:ℕ) * ν ^ (10:ℕ) - 164 * e * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 434 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) + 18852 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 30250 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 11128 * e * s * ν ^ (10:ℕ) - 396 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 4020 * s ^ (6:ℕ) * ν ^ (6:ℕ) + 3816 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 34848 * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 4992 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu0i3 (e s ν : ℝ) : ℝ :=
  30 * e * s ^ (9:ℕ) * ν ^ (2:ℕ) + 300 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 3330 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) - 7440 * e * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 3840 * e * s * ν ^ (10:ℕ) + 150 * s ^ (8:ℕ) * ν ^ (4:ℕ) + 2580 * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 2790 * s ^ (4:ℕ) * ν ^ (8:ℕ) - 1560 * s ^ (2:ℕ) * ν ^ (10:ℕ) - 1920 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu0i4 (e s ν : ℝ) : ℝ :=
  -(26 * e ^ (3:ℕ) * s ^ (8:ℕ)) - 644 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 654 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 27976 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 5696 * e ^ (3:ℕ) * ν ^ (8:ℕ) - 26 * e ^ (2:ℕ) * s ^ (9:ℕ)
  - 674 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 4026 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 10994 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 40984 * e ^ (2:ℕ) * s * ν ^ (8:ℕ)
  - 66 * e * s ^ (8:ℕ) * ν ^ (2:ℕ) - 2484 * e * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 21906 * e * s ^ (4:ℕ) * ν ^ (6:ℕ) - 24744 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) + 10944 * e * ν ^ (10:ℕ)
  + 9 * s ^ (9:ℕ) * ν ^ (2:ℕ) + 396 * s ^ (7:ℕ) * ν ^ (4:ℕ) + 4509 * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 8334 * s ^ (3:ℕ) * ν ^ (8:ℕ) - 12456 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu0i5 (e s ν : ℝ) : ℝ :=
  13 * e ^ (2:ℕ) * s ^ (8:ℕ) + 322 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 327 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 13988 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 2848 * e ^ (2:ℕ) * ν ^ (8:ℕ) + 234 * e * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 2592 * e * s ^ (5:ℕ) * ν ^ (4:ℕ) - 3618 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 5976 * e * s * ν ^ (8:ℕ)
  - 23 * s ^ (8:ℕ) * ν ^ (2:ℕ) + 358 * s ^ (6:ℕ) * ν ^ (4:ℕ) + 5937 * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 9812 * s ^ (2:ℕ) * ν ^ (8:ℕ) + 832 * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu0i6 (e s ν : ℝ) : ℝ :=
  -(13 * e * s ^ (8:ℕ)) - 322 * e * s ^ (6:ℕ) * ν ^ (2:ℕ) + 327 * e * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 13988 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) - 2848 * e * ν ^ (8:ℕ) - 42 * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 1476 * s ^ (5:ℕ) * ν ^ (4:ℕ) - 7146 * s ^ (3:ℕ) * ν ^ (6:ℕ) + 10488 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu0r0 (e s ν : ℝ) : ℝ :=
  -(168 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν) - 5904 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 28584 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 41952 * e ^ (6:ℕ) * s * ν ^ (7:ℕ)
  - 160 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν - 9304 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 72312 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 36352 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 26816 * e ^ (5:ℕ) * ν ^ (9:ℕ) + 184 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  + 1096 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 24276 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 144524 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 103136 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  + 176 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν + 5404 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 34376 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 1724 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 37904 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 42880 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  + 814 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 13108 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 61710 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 116512 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 18496 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) - 94 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 916 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 5070 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 11396 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) + 37328 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) - 576 * e * ν ^ (13:ℕ)
  + 90 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 1656 * s ^ (7:ℕ) * ν ^ (7:ℕ) - 10638 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 16452 * s ^ (3:ℕ) * ν ^ (11:ℕ) + 25344 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu0r1 (e s ν : ℝ) : ℝ :=
  -(450 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)) - 7740 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 8370 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 4680 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 5760 * e ^ (3:ℕ) * ν ^ (11:ℕ) - 270 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 5940 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 28350 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 39960 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) - 17280 * e ^ (2:ℕ) * s * ν ^ (11:ℕ)
  + 180 * e * s ^ (10:ℕ) * ν ^ (3:ℕ) + 3150 * e * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 3240 * e * s ^ (6:ℕ) * ν ^ (7:ℕ) - 19530 * e * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 37080 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) - 17280 * e * ν ^ (13:ℕ) + 270 * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 5940 * s ^ (7:ℕ) * ν ^ (7:ℕ) + 28350 * s ^ (5:ℕ) * ν ^ (9:ℕ) + 39960 * s ^ (3:ℕ) * ν ^ (11:ℕ)
  + 17280 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu0r2 (e s ν : ℝ) : ℝ :=
  -(168 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν) - 5904 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 28584 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 41952 * e ^ (4:ℕ) * s * ν ^ (7:ℕ)
  - 8 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν - 4724 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 48684 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 26528 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 17440 * e ^ (3:ℕ) * ν ^ (9:ℕ) + 160 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  + 2668 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 1596 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 75896 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 39392 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  + 964 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) + 11260 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 4776 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) - 12272 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) - 6752 * e * ν ^ (11:ℕ)
  - 56 * s ^ (9:ℕ) * ν ^ (3:ℕ) + 244 * s ^ (7:ℕ) * ν ^ (5:ℕ) + 10788 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 21160 * s ^ (3:ℕ) * ν ^ (9:ℕ) - 21728 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu0r3 (e s ν : ℝ) : ℝ :=
  -(150 * e * s ^ (8:ℕ) * ν ^ (3:ℕ)) - 2580 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 2790 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) + 1560 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 1920 * e * ν ^ (11:ℕ)
  + 30 * s ^ (9:ℕ) * ν ^ (3:ℕ) + 300 * s ^ (7:ℕ) * ν ^ (5:ℕ) - 3330 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 7440 * s ^ (3:ℕ) * ν ^ (9:ℕ) - 3840 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu0r4 (e s ν : ℝ) : ℝ :=
  84 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν + 2952 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 14292 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 20976 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  + 49 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν + 1462 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 9897 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 44764 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 12320 * e ^ (2:ℕ) * ν ^ (9:ℕ) - 35 * e * s ^ (9:ℕ) * ν - 986 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 5583 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) + 11632 * e * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 32464 * e * s * ν ^ (9:ℕ) + 9 * s ^ (8:ℕ) * ν ^ (3:ℕ) - 378 * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 12663 * s ^ (4:ℕ) * ν ^ (7:ℕ) - 7956 * s ^ (2:ℕ) * ν ^ (9:ℕ) + 4320 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu0r5 (e s ν : ℝ) : ℝ :=
  -(42 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν) - 1476 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 7146 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 10488 * e ^ (2:ℕ) * s * ν ^ (7:ℕ)
  + 36 * e * s ^ (8:ℕ) * ν - 36 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) - 6264 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 4176 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) + 2016 * e * ν ^ (9:ℕ) + 192 * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 1116 * s ^ (5:ℕ) * ν ^ (5:ℕ) - 10764 * s ^ (3:ℕ) * ν ^ (7:ℕ) + 4512 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu0r6 (e s ν : ℝ) : ℝ :=
  42 * e * s ^ (7:ℕ) * ν + 1476 * e * s ^ (5:ℕ) * ν ^ (3:ℕ) + 7146 * e * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 10488 * e * s * ν ^ (7:ℕ) - 13 * s ^ (8:ℕ) * ν - 322 * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 327 * s ^ (4:ℕ) * ν ^ (5:ℕ) + 13988 * s ^ (2:ℕ) * ν ^ (7:ℕ) - 2848 * ν ^ (9:ℕ)
/-- Real part of the numerator of `Dm3qn_0`. -/
def qDm3qn_0R (w c e s ν α β γ α₂ β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3qnu0r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3qnu0r1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pDm3qnu0r2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3qnu0r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pDm3qnu0r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3qnu0r5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3qnu0r6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `Dm3qn_0`. -/
def qDm3qn_0I (w c e s ν α β γ α₂ β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3qnu0i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3qnu0i1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pDm3qnu0i2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3qnu0i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pDm3qnu0i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3qnu0i5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3qnu0i6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
/-- Denominator of `Dm3qn_0`. -/
def qDm3qn_0D (_w _c _e s ν : ℝ) : ℝ := 4320 * ν ^ (7:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu0c0 (e s ν : ℝ) :
    (pDm3qnu0i0 e s ν =
      pu1r0 e s ν * pmdm31i0 e s ν - pu1i0 e s ν * pmdm31r0 e s ν) := by
  simp only [pDm3qnu0i0, pmdm31i0, pmdm31r0, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu0c1 (e s ν : ℝ) :
    (pDm3qnu0i1 e s ν =
      pu1r0 e s ν * pmdm31i1 e s ν - pu1i0 e s ν * pmdm31r1 e s ν) := by
  simp only [pDm3qnu0i1, pmdm31i1, pmdm31r1, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu0c2 (e s ν : ℝ) :
    (pDm3qnu0i2 e s ν =
      pu1r0 e s ν * pmdm31i2 e s ν - pu1i0 e s ν * pmdm31r2 e s ν) := by
  simp only [pDm3qnu0i2, pmdm31i2, pmdm31r2, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu0c3 (e s ν : ℝ) :
    (pDm3qnu0i3 e s ν =
      pu1r0 e s ν * pmdm31i3 e s ν - pu1i0 e s ν * pmdm31r3 e s ν) := by
  simp only [pDm3qnu0i3, pmdm31i3, pmdm31r3, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu0c4 (e s ν : ℝ) :
    (pDm3qnu0i4 e s ν =
      pu1r0 e s ν * pmdm31i4 e s ν - pu1i0 e s ν * pmdm31r4 e s ν) := by
  simp only [pDm3qnu0i4, pmdm31i4, pmdm31r4, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu0c5 (e s ν : ℝ) :
    (pDm3qnu0i5 e s ν =
      pu1r0 e s ν * pmdm31i5 e s ν - pu1i0 e s ν * pmdm31r5 e s ν) := by
  simp only [pDm3qnu0i5, pmdm31i5, pmdm31r5, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu0c6 (e s ν : ℝ) :
    (pDm3qnu0i6 e s ν =
      pu1r0 e s ν * pmdm31i6 e s ν - pu1i0 e s ν * pmdm31r6 e s ν) := by
  simp only [pDm3qnu0i6, pmdm31i6, pmdm31r6, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu0c7 (e s ν : ℝ) :
    (pDm3qnu0r0 e s ν =
      pu1r0 e s ν * pmdm31r0 e s ν + pu1i0 e s ν * pmdm31i0 e s ν) := by
  simp only [pDm3qnu0r0, pmdm31i0, pmdm31r0, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu0c8 (e s ν : ℝ) :
    (pDm3qnu0r1 e s ν =
      pu1r0 e s ν * pmdm31r1 e s ν + pu1i0 e s ν * pmdm31i1 e s ν) := by
  simp only [pDm3qnu0r1, pmdm31i1, pmdm31r1, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu0c9 (e s ν : ℝ) :
    (pDm3qnu0r2 e s ν =
      pu1r0 e s ν * pmdm31r2 e s ν + pu1i0 e s ν * pmdm31i2 e s ν) := by
  simp only [pDm3qnu0r2, pmdm31i2, pmdm31r2, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu0c10 (e s ν : ℝ) :
    (pDm3qnu0r3 e s ν =
      pu1r0 e s ν * pmdm31r3 e s ν + pu1i0 e s ν * pmdm31i3 e s ν) := by
  simp only [pDm3qnu0r3, pmdm31i3, pmdm31r3, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu0c11 (e s ν : ℝ) :
    (pDm3qnu0r4 e s ν =
      pu1r0 e s ν * pmdm31r4 e s ν + pu1i0 e s ν * pmdm31i4 e s ν) := by
  simp only [pDm3qnu0r4, pmdm31i4, pmdm31r4, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu0c12 (e s ν : ℝ) :
    (pDm3qnu0r5 e s ν =
      pu1r0 e s ν * pmdm31r5 e s ν + pu1i0 e s ν * pmdm31i5 e s ν) := by
  simp only [pDm3qnu0r5, pmdm31i5, pmdm31r5, pu1i0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu0c13 (e s ν : ℝ) :
    (pDm3qnu0r6 e s ν =
      pu1r0 e s ν * pmdm31r6 e s ν + pu1i0 e s ν * pmdm31i6 e s ν) := by
  simp only [pDm3qnu0r6, pmdm31i6, pmdm31r6, pu1i0, pu1r0]; ring
/-- The real part of the step `Dm3qn_0`. -/
@[tmio M, powerlib_domain] private theorem aDm3qnu0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3qn_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qu1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qu1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3qnu0c7_0 := iDm3qnu0c7 e s ν
  have hiDm3qnu0c8_0 := iDm3qnu0c8 e s ν
  have hiDm3qnu0c9_0 := iDm3qnu0c9 e s ν
  have hiDm3qnu0c10_0 := iDm3qnu0c10 e s ν
  have hiDm3qnu0c11_0 := iDm3qnu0c11 e s ν
  have hiDm3qnu0c12_0 := iDm3qnu0c12 e s ν
  have hiDm3qnu0c13_0 := iDm3qnu0c13 e s ν
  simp only [qDm3qn_0R, qmdm31I, qmdm31R, qu1I, qu1R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnu0c7_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hiDm3qnu0c8_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3qnu0c9_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hiDm3qnu0c10_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3qnu0c11_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnu0c12_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3qnu0c13_0
/-- The imaginary part of the step `Dm3qn_0`. -/
@[tmio M, powerlib_domain] private theorem aDm3qnu0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3qn_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qu1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qu1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3qnu0c0_0 := iDm3qnu0c0 e s ν
  have hiDm3qnu0c1_0 := iDm3qnu0c1 e s ν
  have hiDm3qnu0c2_0 := iDm3qnu0c2 e s ν
  have hiDm3qnu0c3_0 := iDm3qnu0c3 e s ν
  have hiDm3qnu0c4_0 := iDm3qnu0c4 e s ν
  have hiDm3qnu0c5_0 := iDm3qnu0c5 e s ν
  have hiDm3qnu0c6_0 := iDm3qnu0c6 e s ν
  simp only [qDm3qn_0I, qmdm31I, qmdm31R, qu1I, qu1R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnu0c0_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hiDm3qnu0c1_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3qnu0c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hiDm3qnu0c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3qnu0c4_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnu0c5_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3qnu0c6_0
/-- The closed form of the step `Dm3qn_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gDm3qnu0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_u1
    x_mdm31 : ℂ) (hX : X = (1:ℂ) * star x_u1 * x_mdm31) (h_u1 : x_u1 * ((qu1D w c e s ν : ℝ) : ℂ) =
    ((qu1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qu1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_mdm31 : x_mdm31 * ((qmdm31D w c e s ν : ℝ) : ℂ) = ((qmdm31R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmdm31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qDm3qn_0D w c e s ν : ℝ) : ℂ) = ((qDm3qn_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qDm3qn_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hs_u1 := rep_star h_u1
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aDm3qnu0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aDm3qnu0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qDm3qn_0D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qu1D w c e s ν * qmdm31D w c
      e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3qn_0D, qmdm31D, qu1D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * star x_u1 * x_mdm31) * hD0 + ((1:ℂ) * x_mdm31 * ((qmdm31D w c e s ν :
      ℝ) : ℂ)) * hs_u1 + ((1:ℂ) * (((qu1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qu1I w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_mdm31 - hr - I * hi + ((-1:ℂ) * ((qmdm31I w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qu1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu1i0 (e s ν : ℝ) : ℝ :=
  -(26 * e ^ (5:ℕ) * s ^ (8:ℕ)) - 644 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 654 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 27976 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 5696 * e ^ (5:ℕ) * ν ^ (8:ℕ) - 26 * e ^ (4:ℕ) * s ^ (9:ℕ)
  - 1184 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 9066 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 13396 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 37504 * e ^ (4:ℕ) * s * ν ^ (8:ℕ)
  - 328 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 9412 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 46788 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 5632 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 15872 * e ^ (3:ℕ) * ν ^ (10:ℕ) + 179 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 1310 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 14289 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 35572 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 36352 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 922 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) + 8440 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 6558 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) - 20936 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 3776 * e * ν ^ (12:ℕ)
  - 47 * s ^ (9:ℕ) * ν ^ (4:ℕ) + 190 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 3957 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 23896 * s ^ (3:ℕ) * ν ^ (10:ℕ) - 12224 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu1i1 (e s ν : ℝ) : ℝ :=
  -(30 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)) - 300 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 3330 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 7440 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 3840 * e ^ (2:ℕ) * s * ν ^ (10:ℕ) - 300 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 5160 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) - 5580 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 3120 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 3840 * e * ν ^ (12:ℕ) + 30 * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 300 * s ^ (7:ℕ) * ν ^ (6:ℕ) - 3330 * s ^ (5:ℕ) * ν ^ (8:ℕ) - 7440 * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 3840 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu1i2 (e s ν : ℝ) : ℝ :=
  -(13 * e ^ (3:ℕ) * s ^ (8:ℕ)) - 322 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 327 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 13988 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 2848 * e ^ (3:ℕ) * ν ^ (8:ℕ) - 276 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 4068 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 3528 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 16464 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) + 59 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 394 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) - 12201 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 5636 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) + 1184 * e * ν ^ (10:ℕ) + 192 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 1116 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 10764 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 4512 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu1i3 (e s ν : ℝ) : ℝ :=
  13 * e ^ (2:ℕ) * s ^ (8:ℕ) + 322 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 327 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 13988 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 2848 * e ^ (2:ℕ) * ν ^ (8:ℕ) + 84 * e * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 2952 * e * s ^ (5:ℕ) * ν ^ (4:ℕ) + 14292 * e * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 20976 * e * s * ν ^ (8:ℕ) - 13 * s ^ (8:ℕ) * ν ^ (2:ℕ) - 322 * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 327 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 13988 * s ^ (2:ℕ) * ν ^ (8:ℕ) - 2848 * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu1r0 (e s ν : ℝ) : ℝ :=
  84 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν + 2952 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 14292 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 20976 * e ^ (5:ℕ) * s * ν ^ (7:ℕ)
  - 21 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν + 1902 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 27567 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 29364 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 12480 * e ^ (4:ℕ) * ν ^ (9:ℕ) - 105 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 2358 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 2529 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 54516 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 38592 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 930 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 12924 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 19962 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 9192 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 14976 * e ^ (2:ℕ) * ν ^ (11:ℕ) + 147 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 138 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) - 14661 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 32640 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) - 2064 * e * s * ν ^ (11:ℕ) + 315 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 2382 * s ^ (6:ℕ) * ν ^ (7:ℕ) + 6471 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 25884 * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 2112 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu1r1 (e s ν : ℝ) : ℝ :=
  150 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 2580 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 2790 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 1560 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 1920 * e ^ (2:ℕ) * ν ^ (11:ℕ) - 60 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 600 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) + 6660 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 14880 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) + 7680 * e * s * ν ^ (11:ℕ) - 150 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 2580 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 2790 * s ^ (4:ℕ) * ν ^ (9:ℕ) + 1560 * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 1920 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu1r2 (e s ν : ℝ) : ℝ :=
  42 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν + 1476 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 7146 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 10488 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  - 49 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν - 286 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 6591 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 18164 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 4864 * e ^ (2:ℕ) * ν ^ (9:ℕ) - 426 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 3708 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) + 14382 * e * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 1464 * e * s * ν ^ (9:ℕ) + 23 * s ^ (8:ℕ) * ν ^ (3:ℕ) - 358 * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 5937 * s ^ (4:ℕ) * ν ^ (7:ℕ) + 9812 * s ^ (2:ℕ) * ν ^ (9:ℕ) - 832 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu1r3 (e s ν : ℝ) : ℝ :=
  -(42 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν) - 1476 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 7146 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 10488 * e ^ (2:ℕ) * s * ν ^ (7:ℕ)
  + 26 * e * s ^ (8:ℕ) * ν + 644 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) - 654 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 27976 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) + 5696 * e * ν ^ (9:ℕ) + 42 * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 1476 * s ^ (5:ℕ) * ν ^ (5:ℕ) + 7146 * s ^ (3:ℕ) * ν ^ (7:ℕ) - 10488 * s * ν ^ (9:ℕ)
/-- Real part of the numerator of `Dm3qn_1`. -/
def qDm3qn_1R (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3qnu1r0 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3qnu1r1 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pDm3qnu1r2 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3qnu1r3 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `Dm3qn_1`. -/
def qDm3qn_1I (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3qnu1i0 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3qnu1i1 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pDm3qnu1i2 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3qnu1i3 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `Dm3qn_1`. -/
def qDm3qn_1D (_w _c e s ν : ℝ) : ℝ := 4320 * ν ^ (7:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS16 s ν) * (fEN e ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu1c0 (e s ν : ℝ) :
    (pDm3qnu1i0 e s ν =
      pu2r0 e s ν * pmdm32i0 e s ν - pu2i0 e s ν * pmdm32r0 e s ν) := by
  simp only [pDm3qnu1i0, pmdm32i0, pmdm32r0, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu1c1 (e s ν : ℝ) :
    (pDm3qnu1i1 e s ν =
      pu2r0 e s ν * pmdm31i3 e s ν - pu2i0 e s ν * pmdm31r3 e s ν) := by
  simp only [pDm3qnu1i1, pmdm31i3, pmdm31r3, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu1c2 (e s ν : ℝ) :
    (pDm3qnu1i2 e s ν =
      pu2r0 e s ν * pmdm31i5 e s ν - pu2i0 e s ν * pmdm31r5 e s ν) := by
  simp only [pDm3qnu1i2, pmdm31i5, pmdm31r5, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu1c3 (e s ν : ℝ) :
    (pDm3qnu1i3 e s ν =
      pu2r0 e s ν * pmdm31i6 e s ν - pu2i0 e s ν * pmdm31r6 e s ν) := by
  simp only [pDm3qnu1i3, pmdm31i6, pmdm31r6, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu1c4 (e s ν : ℝ) :
    (pDm3qnu1r0 e s ν =
      pu2r0 e s ν * pmdm32r0 e s ν + pu2i0 e s ν * pmdm32i0 e s ν) := by
  simp only [pDm3qnu1r0, pmdm32i0, pmdm32r0, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu1c5 (e s ν : ℝ) :
    (pDm3qnu1r1 e s ν =
      pu2r0 e s ν * pmdm31r3 e s ν + pu2i0 e s ν * pmdm31i3 e s ν) := by
  simp only [pDm3qnu1r1, pmdm31i3, pmdm31r3, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu1c6 (e s ν : ℝ) :
    (pDm3qnu1r2 e s ν =
      pu2r0 e s ν * pmdm31r5 e s ν + pu2i0 e s ν * pmdm31i5 e s ν) := by
  simp only [pDm3qnu1r2, pmdm31i5, pmdm31r5, pu2i0, pu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu1c7 (e s ν : ℝ) :
    (pDm3qnu1r3 e s ν =
      pu2r0 e s ν * pmdm31r6 e s ν + pu2i0 e s ν * pmdm31i6 e s ν) := by
  simp only [pDm3qnu1r3, pmdm31i6, pmdm31r6, pu2i0, pu2r0]; ring
/-- The real part of the step `Dm3qn_1`. -/
@[tmio M, powerlib_domain] private theorem aDm3qnu1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3qn_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qu2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qu2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3qnu1c4_0 := iDm3qnu1c4 e s ν
  have hiDm3qnu1c5_0 := iDm3qnu1c5 e s ν
  have hiDm3qnu1c6_0 := iDm3qnu1c6 e s ν
  have hiDm3qnu1c7_0 := iDm3qnu1c7 e s ν
  simp only [qDm3qn_1R, qmdm32I, qmdm32R, qu2I, qu2R]
  linear_combination w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3qnu1c4_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hiDm3qnu1c5_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3qnu1c6_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnu1c7_0
/-- The imaginary part of the step `Dm3qn_1`. -/
@[tmio M, powerlib_domain] private theorem aDm3qnu1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3qn_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qu2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qu2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3qnu1c0_0 := iDm3qnu1c0 e s ν
  have hiDm3qnu1c1_0 := iDm3qnu1c1 e s ν
  have hiDm3qnu1c2_0 := iDm3qnu1c2 e s ν
  have hiDm3qnu1c3_0 := iDm3qnu1c3 e s ν
  simp only [qDm3qn_1I, qmdm32I, qmdm32R, qu2I, qu2R]
  linear_combination w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3qnu1c0_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hiDm3qnu1c1_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3qnu1c2_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnu1c3_0
/-- The closed form of the step `Dm3qn_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gDm3qnu1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_u2
    x_mdm32 : ℂ) (hX : X = (1:ℂ) * star x_u2 * x_mdm32) (h_u2 : x_u2 * ((qu2D w c e s ν : ℝ) : ℂ) =
    ((qu2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qu2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_mdm32 : x_mdm32 * ((qmdm32D w c e s ν : ℝ) : ℂ) = ((qmdm32R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmdm32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qDm3qn_1D w c e s ν : ℝ) : ℂ) = ((qDm3qn_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qDm3qn_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hs_u2 := rep_star h_u2
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aDm3qnu1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aDm3qnu1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qDm3qn_1D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qu2D w c e s ν * qmdm32D w c
      e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3qn_1D, qmdm32D, qu2D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * star x_u2 * x_mdm32) * hD0 + ((1:ℂ) * x_mdm32 * ((qmdm32D w c e s ν :
      ℝ) : ℂ)) * hs_u2 + ((1:ℂ) * (((qu2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) - ((qu2I w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_mdm32 - hr - I * hi + ((-1:ℂ) * ((qmdm32I w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qu2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu2i0 (e s ν : ℝ) : ℝ :=
  4 * e ^ (8:ℕ) * s ^ (4:ℕ) - 52 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) + 16 * e ^ (8:ℕ) * ν ^ (4:ℕ)
  + 8 * e ^ (7:ℕ) * s ^ (5:ℕ) - 56 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ)
  - 64 * e ^ (7:ℕ) * s * ν ^ (4:ℕ) + 4 * e ^ (6:ℕ) * s ^ (6:ℕ)
  + 37 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) - 85 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  - 28 * e ^ (6:ℕ) * ν ^ (6:ℕ) + 46 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 46 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 56 * e ^ (5:ℕ) * s * ν ^ (6:ℕ)
  + 5 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ) + 38 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) - 68 * e ^ (4:ℕ) * ν ^ (8:ℕ)
  + 68 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 76 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 80 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) - 2 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 19 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 49 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 12 * e ^ (2:ℕ) * ν ^ (10:ℕ) + 30 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) + 66 * e * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 72 * e * s * ν ^ (10:ℕ) - 3 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 24 * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 15 * s ^ (2:ℕ) * ν ^ (10:ℕ) + 36 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu2i1 (e s ν : ℝ) : ℝ :=
  4 * e ^ (6:ℕ) * s ^ (4:ℕ) - 52 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) + 16 * e ^ (6:ℕ) * ν ^ (4:ℕ)
  + 4 * e ^ (5:ℕ) * s ^ (5:ℕ) - 28 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ)
  - 32 * e ^ (5:ℕ) * s * ν ^ (4:ℕ) + 26 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  - 74 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 8 * e ^ (4:ℕ) * ν ^ (6:ℕ)
  + 8 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ) - 56 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ)
  - 64 * e ^ (3:ℕ) * s * ν ^ (6:ℕ) + 40 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 8 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) - 32 * e ^ (2:ℕ) * ν ^ (8:ℕ)
  + 4 * e * s ^ (5:ℕ) * ν ^ (4:ℕ) - 28 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 32 * e * s * ν ^ (8:ℕ)
  + 18 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 30 * s ^ (2:ℕ) * ν ^ (8:ℕ) - 24 * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu2i2 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (5:ℕ) * s ^ (4:ℕ)) + 52 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 16 * e ^ (5:ℕ) * ν ^ (4:ℕ) - 4 * e ^ (4:ℕ) * s ^ (5:ℕ) + 4 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ)
  + 80 * e ^ (4:ℕ) * s * ν ^ (4:ℕ) - 42 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  + 18 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 24 * e ^ (3:ℕ) * ν ^ (6:ℕ)
  - 12 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 24 * e ^ (2:ℕ) * s * ν ^ (6:ℕ)
  - 38 * e * s ^ (4:ℕ) * ν ^ (4:ℕ) - 34 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) + 40 * e * ν ^ (8:ℕ)
  + 4 * s ^ (5:ℕ) * ν ^ (4:ℕ) - 16 * s ^ (3:ℕ) * ν ^ (6:ℕ) - 56 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu2i3 (e s ν : ℝ) : ℝ :=
  e ^ (4:ℕ) * s ^ (4:ℕ) - 13 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) + 4 * e ^ (4:ℕ) * ν ^ (4:ℕ)
  + 2 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) - 26 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  + 8 * e ^ (2:ℕ) * ν ^ (6:ℕ) + s ^ (4:ℕ) * ν ^ (4:ℕ) - 13 * s ^ (2:ℕ) * ν ^ (6:ℕ) + 4 * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu2i4 (e s ν : ℝ) : ℝ :=
  -(2 * e ^ (3:ℕ) * s ^ (4:ℕ)) + 26 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 8 * e ^ (3:ℕ) * ν ^ (4:ℕ) - 12 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ)
  + 24 * e ^ (2:ℕ) * s * ν ^ (4:ℕ) - 2 * e * s ^ (4:ℕ) * ν ^ (2:ℕ)
  + 26 * e * s ^ (2:ℕ) * ν ^ (4:ℕ) - 8 * e * ν ^ (6:ℕ) - 12 * s ^ (3:ℕ) * ν ^ (4:ℕ)
  + 24 * s * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu2i5 (e s ν : ℝ) : ℝ :=
  e ^ (2:ℕ) * s ^ (4:ℕ) - 13 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) + 4 * e ^ (2:ℕ) * ν ^ (4:ℕ)
  + 12 * e * s ^ (3:ℕ) * ν ^ (2:ℕ) - 24 * e * s * ν ^ (4:ℕ) - s ^ (4:ℕ) * ν ^ (2:ℕ)
  + 13 * s ^ (2:ℕ) * ν ^ (4:ℕ) - 4 * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu2r0 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν) + 48 * e ^ (8:ℕ) * s * ν ^ (3:ℕ)
  - 40 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν - 8 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  + 32 * e ^ (7:ℕ) * ν ^ (5:ℕ) - 8 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν
  - 118 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) - 20 * e ^ (6:ℕ) * s * ν ^ (5:ℕ)
  + 8 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν - 88 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 44 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 16 * e ^ (5:ℕ) * ν ^ (7:ℕ)
  - 10 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ) - 98 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 124 * e ^ (4:ℕ) * s * ν ^ (7:ℕ) + 16 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 56 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 64 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 64 * e ^ (3:ℕ) * ν ^ (9:ℕ) + 4 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 62 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 4 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  + 8 * e * s ^ (6:ℕ) * ν ^ (5:ℕ) - 8 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) - 28 * e * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 48 * e * ν ^ (11:ℕ) + 6 * s ^ (5:ℕ) * ν ^ (7:ℕ) + 66 * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 60 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu2r1 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν) + 48 * e ^ (6:ℕ) * s * ν ^ (3:ℕ)
  - 20 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν - 4 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  + 16 * e ^ (5:ℕ) * ν ^ (5:ℕ) + 4 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν
  - 64 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) + 40 * e ^ (4:ℕ) * s * ν ^ (5:ℕ)
  - 40 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ) - 8 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ)
  + 32 * e ^ (3:ℕ) * ν ^ (7:ℕ) + 8 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 56 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 64 * e ^ (2:ℕ) * s * ν ^ (7:ℕ)
  - 20 * e * s ^ (4:ℕ) * ν ^ (5:ℕ) - 4 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) + 16 * e * ν ^ (9:ℕ)
  + 4 * s ^ (5:ℕ) * ν ^ (5:ℕ) - 16 * s ^ (3:ℕ) * ν ^ (7:ℕ) - 56 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu2r2 (e s ν : ℝ) : ℝ :=
  24 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν - 48 * e ^ (5:ℕ) * s * ν ^ (3:ℕ) + 16 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν
  + 56 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) - 32 * e ^ (4:ℕ) * ν ^ (5:ℕ)
  - 8 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν + 68 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ)
  + 40 * e ^ (3:ℕ) * s * ν ^ (5:ℕ) - 2 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 26 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 8 * e ^ (2:ℕ) * ν ^ (7:ℕ)
  - 8 * e * s ^ (5:ℕ) * ν ^ (3:ℕ) + 44 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) + 88 * e * s * ν ^ (7:ℕ)
  - 18 * s ^ (4:ℕ) * ν ^ (5:ℕ) - 30 * s ^ (2:ℕ) * ν ^ (7:ℕ) + 24 * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu2r3 (e s ν : ℝ) : ℝ :=
  -(6 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν) + 12 * e ^ (4:ℕ) * s * ν ^ (3:ℕ)
  - 12 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) + 24 * e ^ (2:ℕ) * s * ν ^ (5:ℕ)
  - 6 * s ^ (3:ℕ) * ν ^ (5:ℕ) + 12 * s * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu2r4 (e s ν : ℝ) : ℝ :=
  12 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν - 24 * e ^ (3:ℕ) * s * ν ^ (3:ℕ) - 2 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν
  + 26 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) - 8 * e ^ (2:ℕ) * ν ^ (5:ℕ)
  + 12 * e * s ^ (3:ℕ) * ν ^ (3:ℕ) - 24 * e * s * ν ^ (5:ℕ) - 2 * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 26 * s ^ (2:ℕ) * ν ^ (5:ℕ) - 8 * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnu2r5 (e s ν : ℝ) : ℝ :=
  -(6 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν) + 12 * e ^ (2:ℕ) * s * ν ^ (3:ℕ) + 2 * e * s ^ (4:ℕ) * ν
  - 26 * e * s ^ (2:ℕ) * ν ^ (3:ℕ) + 8 * e * ν ^ (5:ℕ) + 6 * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 12 * s * ν ^ (5:ℕ)
/-- Real part of the numerator of `Dm3qn_2`. -/
def qDm3qn_2R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3qnu2r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3qnu2r1 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3qnu2r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3qnu2r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3qnu2r4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3qnu2r5 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `Dm3qn_2`. -/
def qDm3qn_2I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3qnu2i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3qnu2i1 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3qnu2i2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3qnu2i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3qnu2i4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3qnu2i5 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `Dm3qn_2`. -/
def qDm3qn_2D (_w _c e s ν : ℝ) : ℝ := 288 * ν ^ (7:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fEN e ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu2c0 (e s ν : ℝ) :
    (pDm3qnu2i0 e s ν =
      -(pb1r0 e s ν * pKpepu0r0 e s ν) - pb1i0 e s ν * pKpepu0i0 e s ν) := by
  simp only [pDm3qnu2i0, pKpepu0i0, pKpepu0r0, pb1i0, pb1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu2c1 (e s ν : ℝ) :
    (pDm3qnu2i1 e s ν =
      -(pb1r0 e s ν * pKpepu0r1 e s ν) - pb1r1 e s ν * pKpepu0r0 e s ν
      - pb1i0 e s ν * pKpepu0i1 e s ν - pb1i1 e s ν * pKpepu0i0 e s ν) := by
  simp only [pDm3qnu2i1, pKpepu0i0, pKpepu0i1, pKpepu0r0, pKpepu0r1, pb1i0, pb1i1, pb1r0, pb1r1];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu2c2 (e s ν : ℝ) :
    (pDm3qnu2i2 e s ν =
      -(pb1r0 e s ν * pKpepu1r0 e s ν) - pb1u1r0 e s ν * pKpepu0r0 e s ν
      - pb1i0 e s ν * pKpepu1i0 e s ν - pb1u1i0 e s ν * pKpepu0i0 e s ν) := by
  simp only [pDm3qnu2i2, pKpepu0i0, pKpepu0r0, pKpepu1i0, pKpepu1r0, pb1i0, pb1r0, pb1u1i0,
      pb1u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu2c3 (e s ν : ℝ) :
    (pDm3qnu2i3 e s ν =
      -(pb1r1 e s ν * pKpepu0r1 e s ν) - pb1i1 e s ν * pKpepu0i1 e s ν) := by
  simp only [pDm3qnu2i3, pKpepu0i1, pKpepu0r1, pb1i1, pb1r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu2c4 (e s ν : ℝ) :
    (pDm3qnu2i4 e s ν =
      -(pb1r1 e s ν * pKpepu1r0 e s ν) - pb1u1r0 e s ν * pKpepu0r1 e s ν
      - pb1i1 e s ν * pKpepu1i0 e s ν - pb1u1i0 e s ν * pKpepu0i1 e s ν) := by
  simp only [pDm3qnu2i4, pKpepu0i1, pKpepu0r1, pKpepu1i0, pKpepu1r0, pb1i1, pb1r1, pb1u1i0,
      pb1u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu2c5 (e s ν : ℝ) :
    (pDm3qnu2i5 e s ν =
      -(pb1u1r0 e s ν * pKpepu1r0 e s ν) - pb1u1i0 e s ν * pKpepu1i0 e s ν) := by
  simp only [pDm3qnu2i5, pKpepu1i0, pKpepu1r0, pb1u1i0, pb1u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu2c6 (e s ν : ℝ) :
    (pDm3qnu2r0 e s ν =
      -(pb1r0 e s ν * pKpepu0i0 e s ν) + pb1i0 e s ν * pKpepu0r0 e s ν) := by
  simp only [pDm3qnu2r0, pKpepu0i0, pKpepu0r0, pb1i0, pb1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu2c7 (e s ν : ℝ) :
    (pDm3qnu2r1 e s ν =
      -(pb1r0 e s ν * pKpepu0i1 e s ν) - pb1r1 e s ν * pKpepu0i0 e s ν
      + pb1i0 e s ν * pKpepu0r1 e s ν + pb1i1 e s ν * pKpepu0r0 e s ν) := by
  simp only [pDm3qnu2r1, pKpepu0i0, pKpepu0i1, pKpepu0r0, pKpepu0r1, pb1i0, pb1i1, pb1r0, pb1r1];
      ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu2c8 (e s ν : ℝ) :
    (pDm3qnu2r2 e s ν =
      -(pb1r0 e s ν * pKpepu1i0 e s ν) - pb1u1r0 e s ν * pKpepu0i0 e s ν
      + pb1i0 e s ν * pKpepu1r0 e s ν + pb1u1i0 e s ν * pKpepu0r0 e s ν) := by
  simp only [pDm3qnu2r2, pKpepu0i0, pKpepu0r0, pKpepu1i0, pKpepu1r0, pb1i0, pb1r0, pb1u1i0,
      pb1u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu2c9 (e s ν : ℝ) :
    (pDm3qnu2r3 e s ν =
      -(pb1r1 e s ν * pKpepu0i1 e s ν) + pb1i1 e s ν * pKpepu0r1 e s ν) := by
  simp only [pDm3qnu2r3, pKpepu0i1, pKpepu0r1, pb1i1, pb1r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu2c10 (e s ν : ℝ) :
    (pDm3qnu2r4 e s ν =
      -(pb1r1 e s ν * pKpepu1i0 e s ν) - pb1u1r0 e s ν * pKpepu0i1 e s ν
      + pb1i1 e s ν * pKpepu1r0 e s ν + pb1u1i0 e s ν * pKpepu0r1 e s ν) := by
  simp only [pDm3qnu2r4, pKpepu0i1, pKpepu0r1, pKpepu1i0, pKpepu1r0, pb1i1, pb1r1, pb1u1i0,
      pb1u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnu2c11 (e s ν : ℝ) :
    (pDm3qnu2r5 e s ν =
      -(pb1u1r0 e s ν * pKpepu1i0 e s ν) + pb1u1i0 e s ν * pKpepu1r0 e s ν) := by
  simp only [pDm3qnu2r5, pKpepu1i0, pKpepu1r0, pb1u1i0, pb1u1r0]; ring
/-- The real part of the step `Dm3qn_2`. -/
@[tmio M, powerlib_domain] private theorem aDm3qnu2r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3qn_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      -(qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qC3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
      - qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qC3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3qnu2c6_0 := iDm3qnu2c6 e s ν
  have hiDm3qnu2c7_0 := iDm3qnu2c7 e s ν
  have hiDm3qnu2c8_0 := iDm3qnu2c8 e s ν
  have hiDm3qnu2c9_0 := iDm3qnu2c9 e s ν
  have hiDm3qnu2c10_0 := iDm3qnu2c10 e s ν
  have hiDm3qnu2c11_0 := iDm3qnu2c11 e s ν
  simp only [qC3pI, qC3pR, qDm3qn_2R, qb1I, qb1R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnu2c6_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3qnu2c7_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3qnu2c8_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnu2c9_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3qnu2c10_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnu2c11_0
/-- The imaginary part of the step `Dm3qn_2`. -/
@[tmio M, powerlib_domain] private theorem aDm3qnu2i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3qn_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qC3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qC3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3qnu2c0_0 := iDm3qnu2c0 e s ν
  have hiDm3qnu2c1_0 := iDm3qnu2c1 e s ν
  have hiDm3qnu2c2_0 := iDm3qnu2c2 e s ν
  have hiDm3qnu2c3_0 := iDm3qnu2c3 e s ν
  have hiDm3qnu2c4_0 := iDm3qnu2c4 e s ν
  have hiDm3qnu2c5_0 := iDm3qnu2c5 e s ν
  simp only [qC3pI, qC3pR, qDm3qn_2I, qb1I, qb1R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnu2c0_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3qnu2c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3qnu2c2_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnu2c3_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3qnu2c4_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnu2c5_0
/-- The closed form of the step `Dm3qn_2` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gDm3qnu2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_b1 x_C3p :
    ℂ) (hX : X = (-1:ℂ) * x_b1 * star x_C3p) (h_b1 : x_b1 * ((qb1D w c e s ν : ℝ) : ℂ) = ((qb1R w c
    e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)
    (h_C3p : x_C3p * ((qC3pD w c e s ν : ℝ) : ℂ) = ((qC3pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    ℂ) + ((qC3pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qDm3qn_2D w c e s ν : ℝ) : ℂ) = ((qDm3qn_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qDm3qn_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hs_C3p := rep_star h_C3p
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aDm3qnu2r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aDm3qnu2i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qDm3qn_2D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qb1D w c e s ν * qC3pD w c e
      s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qC3pD, qDm3qn_2D, qb1D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((-1:ℂ) * x_b1 * star x_C3p) * hD0 + ((-1:ℂ) * star x_C3p * ((qC3pD w c e s
      ν : ℝ) : ℂ)) * h_b1 + ((-1:ℂ) * (((qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qb1I w
      c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * hs_C3p - hr - I * hi + ((1:ℂ) * ((qC3pI w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qni0 (e s ν : ℝ) : ℝ :=
  56 * e ^ (8:ℕ) * s ^ (8:ℕ) + 764 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 6684 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 32176 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 7616 * e ^ (8:ℕ) * ν ^ (8:ℕ) + 112 * e ^ (7:ℕ) * s ^ (9:ℕ)
  + 2290 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 528 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 45866 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 44216 * e ^ (7:ℕ) * s * ν ^ (8:ℕ)
  + 56 * e ^ (6:ℕ) * s ^ (10:ℕ) + 2070 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 19741 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 38183 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 40332 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 20288 * e ^ (6:ℕ) * ν ^ (10:ℕ)
  + 494 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 12296 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 52284 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 20786 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 3496 * e ^ (5:ℕ) * s * ν ^ (10:ℕ) - 50 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 417 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 14132 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 50869 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 33180 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 20224 * e ^ (4:ℕ) * ν ^ (12:ℕ) + 382 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 10972 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 57624 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 71170 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 56536 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  - 133 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) - 1912 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 8598 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) - 8227 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 39212 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) + 16320 * e ^ (2:ℕ) * ν ^ (14:ℕ)
  + 966 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) + 5868 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 4518 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) + 15816 * e * s * ν ^ (14:ℕ) - 27 * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 315 * s ^ (8:ℕ) * ν ^ (8:ℕ) - 3753 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 14229 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 2124 * s ^ (2:ℕ) * ν ^ (14:ℕ) + 8640 * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qni1 (e s ν : ℝ) : ℝ :=
  45 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 450 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 4995 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 11160 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 5760 * e ^ (5:ℕ) * s * ν ^ (10:ℕ) + 45 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 900 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 2745 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 2790 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 10440 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 5760 * e ^ (4:ℕ) * ν ^ (12:ℕ) + 360 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 6840 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 18360 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 17640 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 5760 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  + 315 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) + 6390 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 23355 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) + 28800 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 11520 * e * s * ν ^ (14:ℕ) - 45 * s ^ (10:ℕ) * ν ^ (6:ℕ) - 900 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 2745 * s ^ (6:ℕ) * ν ^ (10:ℕ) + 2790 * s ^ (4:ℕ) * ν ^ (12:ℕ) + 10440 * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 5760 * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qni2 (e s ν : ℝ) : ℝ :=
  56 * e ^ (6:ℕ) * s ^ (8:ℕ) + 764 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 6684 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 32176 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 7616 * e ^ (6:ℕ) * ν ^ (8:ℕ) + 56 * e ^ (5:ℕ) * s ^ (9:ℕ)
  + 1379 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 2856 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 26551 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 28084 * e ^ (5:ℕ) * s * ν ^ (8:ℕ)
  + 535 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 10030 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 21075 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 39260 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 2240 * e ^ (4:ℕ) * ν ^ (10:ℕ) + 4 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 1462 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 8952 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 18866 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 26360 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  + 416 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 9776 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 35472 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 10880 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 15232 * e ^ (2:ℕ) * ν ^ (12:ℕ) - 52 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 83 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) + 6096 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 7685 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 1724 * e * s * ν ^ (12:ℕ) - 63 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 510 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 7713 * s ^ (4:ℕ) * ν ^ (10:ℕ) + 17964 * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 5376 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qni3 (e s ν : ℝ) : ℝ :=
  15 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 150 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 1665 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 3720 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 1920 * e ^ (3:ℕ) * s * ν ^ (10:ℕ) + 75 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 1290 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) + 1395 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 780 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 960 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  + 15 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) + 150 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 1665 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) - 3720 * e * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 1920 * e * s * ν ^ (12:ℕ) + 75 * s ^ (8:ℕ) * ν ^ (6:ℕ) + 1290 * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 1395 * s ^ (4:ℕ) * ν ^ (10:ℕ) - 780 * s ^ (2:ℕ) * ν ^ (12:ℕ) - 960 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qni4 (e s ν : ℝ) : ℝ :=
  -(56 * e ^ (5:ℕ) * s ^ (8:ℕ)) - 764 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 6684 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 32176 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 7616 * e ^ (5:ℕ) * ν ^ (8:ℕ) - 56 * e ^ (4:ℕ) * s ^ (9:ℕ)
  - 1409 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 5916 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 11881 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 48844 * e ^ (4:ℕ) * s * ν ^ (8:ℕ)
  - 525 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 11490 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 36585 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 4020 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 13440 * e ^ (3:ℕ) * ν ^ (10:ℕ) + 81 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 426 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 8253 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 25830 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 1032 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 143 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) - 2122 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 16269 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) - 21820 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 8384 * e * ν ^ (12:ℕ)
  + 11 * s ^ (9:ℕ) * ν ^ (4:ℕ) + 683 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 2253 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 1279 * s ^ (3:ℕ) * ν ^ (10:ℕ) - 19060 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qni5 (e s ν : ℝ) : ℝ :=
  -(15 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)) - 150 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 1665 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 3720 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 1920 * e ^ (2:ℕ) * s * ν ^ (10:ℕ) - 150 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 2580 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) - 2790 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 1560 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 1920 * e * ν ^ (12:ℕ) + 15 * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 150 * s ^ (7:ℕ) * ν ^ (6:ℕ) - 1665 * s ^ (5:ℕ) * ν ^ (8:ℕ) - 3720 * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 1920 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qni6 (e s ν : ℝ) : ℝ :=
  14 * e ^ (4:ℕ) * s ^ (8:ℕ) + 191 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 1671 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 8044 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 1904 * e ^ (4:ℕ) * ν ^ (8:ℕ) + 117 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 1296 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 1809 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 2988 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) + 10 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 400 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 210 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 14000 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 2800 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  + 117 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) + 1296 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 1809 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) - 2988 * e * s * ν ^ (10:ℕ) - 4 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 209 * s ^ (6:ℕ) * ν ^ (6:ℕ) + 1461 * s ^ (4:ℕ) * ν ^ (8:ℕ) - 5956 * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 896 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qni7 (e s ν : ℝ) : ℝ :=
  -(28 * e ^ (3:ℕ) * s ^ (8:ℕ)) - 382 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 3342 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 16088 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 3808 * e ^ (3:ℕ) * ν ^ (8:ℕ) - 249 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 4122 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 3717 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 16356 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) + 8 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 418 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) - 2922 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 11912 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 1792 * e * ν ^ (10:ℕ) - 15 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 1530 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 7335 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 10380 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qni8 (e s ν : ℝ) : ℝ :=
  14 * e ^ (2:ℕ) * s ^ (8:ℕ) + 191 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 1671 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 8044 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 1904 * e ^ (2:ℕ) * ν ^ (8:ℕ) + 132 * e * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 2826 * e * s ^ (5:ℕ) * ν ^ (4:ℕ) + 5526 * e * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 13368 * e * s * ν ^ (8:ℕ) - 14 * s ^ (8:ℕ) * ν ^ (2:ℕ) - 191 * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 1671 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 8044 * s ^ (2:ℕ) * ν ^ (8:ℕ) - 1904 * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnr0 (e s ν : ℝ) : ℝ :=
  -(264 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν) - 5652 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 11052 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 26736 * e ^ (8:ℕ) * s * ν ^ (7:ℕ)
  - 380 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν - 9812 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 41736 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 15056 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 17248 * e ^ (7:ℕ) * ν ^ (9:ℕ) + 32 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν
  - 1441 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 31245 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 103264 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 32992 * e ^ (6:ℕ) * s * ν ^ (9:ℕ)
  + 148 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν + 2982 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 1946 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 51344 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 40368 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 6112 * e ^ (5:ℕ) * ν ^ (11:ℕ)
  + 424 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 5092 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 4092 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 41576 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 57200 * e ^ (4:ℕ) * s * ν ^ (11:ℕ) + 161 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 3864 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 14023 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 8800 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 16128 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 29408 * e ^ (3:ℕ) * ν ^ (13:ℕ) + 482 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 6701 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 33951 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 74432 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 22400 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  + 13 * e * s ^ (10:ℕ) * ν ^ (5:ℕ) + 502 * e * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 2265 * e * s ^ (6:ℕ) * ν ^ (9:ℕ) + 808 * e * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 9184 * e * s ^ (2:ℕ) * ν ^ (13:ℕ) - 6048 * e * ν ^ (15:ℕ) + 90 * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 432 * s ^ (7:ℕ) * ν ^ (9:ℕ) + 4266 * s ^ (5:ℕ) * ν ^ (11:ℕ) + 23796 * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 19872 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnr1 (e s ν : ℝ) : ℝ :=
  -(225 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)) - 3870 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 4185 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 2340 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 2880 * e ^ (5:ℕ) * ν ^ (11:ℕ) - 135 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 2970 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 14175 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 19980 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) - 8640 * e ^ (4:ℕ) * s * ν ^ (11:ℕ)
  + 90 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 1350 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 2250 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 13950 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 16200 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 5760 * e ^ (3:ℕ) * ν ^ (13:ℕ)
  + 90 * e * s ^ (10:ℕ) * ν ^ (5:ℕ) + 1575 * e * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 1620 * e * s ^ (6:ℕ) * ν ^ (9:ℕ) - 9765 * e * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 18540 * e * s ^ (2:ℕ) * ν ^ (13:ℕ) - 8640 * e * ν ^ (15:ℕ) + 135 * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 2970 * s ^ (7:ℕ) * ν ^ (9:ℕ) + 14175 * s ^ (5:ℕ) * ν ^ (11:ℕ) + 19980 * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 8640 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnr2 (e s ν : ℝ) : ℝ :=
  -(264 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν) - 5652 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 11052 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 26736 * e ^ (6:ℕ) * s * ν ^ (7:ℕ)
  - 154 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν - 4942 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 27132 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 11704 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 10640 * e ^ (5:ℕ) * ν ^ (9:ℕ) + 110 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  + 1280 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 11130 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 54820 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 6080 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  + 178 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 1892 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 27534 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 16280 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 9184 * e ^ (3:ℕ) * ν ^ (11:ℕ) + 112 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 2056 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 2064 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 42248 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) - 38240 * e ^ (2:ℕ) * s * ν ^ (11:ℕ)
  + 332 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 3050 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 402 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) - 4576 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) - 1456 * e * ν ^ (13:ℕ)
  + 2 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 512 * s ^ (7:ℕ) * ν ^ (7:ℕ) + 3414 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 1520 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 17584 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnr3 (e s ν : ℝ) : ℝ :=
  -(75 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)) - 1290 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 1395 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 780 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 960 * e ^ (3:ℕ) * ν ^ (11:ℕ) + 15 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 150 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 1665 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 3720 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) - 1920 * e ^ (2:ℕ) * s * ν ^ (11:ℕ)
  - 75 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) - 1290 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 1395 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) + 780 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 960 * e * ν ^ (13:ℕ)
  + 15 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 150 * s ^ (7:ℕ) * ν ^ (7:ℕ) - 1665 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 3720 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 1920 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnr4 (e s ν : ℝ) : ℝ :=
  264 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν + 5652 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 11052 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 26736 * e ^ (5:ℕ) * s * ν ^ (7:ℕ)
  + 134 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν + 4142 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 27552 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 39704 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 16240 * e ^ (4:ℕ) * ν ^ (9:ℕ) - 130 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 2140 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 5430 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 53480 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 29840 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 451 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 5980 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 8349 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 15908 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 2528 * e ^ (2:ℕ) * ν ^ (11:ℕ) - 4 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 1252 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) - 4812 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 5996 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) + 25760 * e * s * ν ^ (11:ℕ) + 27 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 1518 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 8901 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 17460 * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 6096 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnr5 (e s ν : ℝ) : ℝ :=
  75 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 1290 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 1395 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 780 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 960 * e ^ (2:ℕ) * ν ^ (11:ℕ) - 30 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 300 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) + 3330 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 7440 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) + 3840 * e * s * ν ^ (11:ℕ) - 75 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 1290 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 1395 * s ^ (4:ℕ) * ν ^ (9:ℕ) + 780 * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 960 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnr6 (e s ν : ℝ) : ℝ :=
  -(66 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν) - 1413 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 2763 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 6684 * e ^ (4:ℕ) * s * ν ^ (7:ℕ)
  + 18 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν - 18 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 3132 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 2088 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 1008 * e ^ (3:ℕ) * ν ^ (9:ℕ) - 15 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 1530 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 7335 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 10380 * e ^ (2:ℕ) * s * ν ^ (9:ℕ) + 18 * e * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 18 * e * s ^ (6:ℕ) * ν ^ (5:ℕ) - 3132 * e * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 2088 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 1008 * e * ν ^ (11:ℕ) + 51 * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 117 * s ^ (5:ℕ) * ν ^ (7:ℕ) - 4572 * s ^ (3:ℕ) * ν ^ (9:ℕ) + 3696 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnr7 (e s ν : ℝ) : ℝ :=
  132 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν + 2826 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 5526 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 13368 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  - 46 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν - 364 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 6474 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 18176 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 4816 * e ^ (2:ℕ) * ν ^ (9:ℕ) - 102 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 234 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) + 9144 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 7392 * e * s * ν ^ (9:ℕ)
  - 10 * s ^ (8:ℕ) * ν ^ (3:ℕ) - 400 * s ^ (6:ℕ) * ν ^ (5:ℕ) + 210 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 14000 * s ^ (2:ℕ) * ν ^ (9:ℕ) - 2800 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3qnr8 (e s ν : ℝ) : ℝ :=
  -(66 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν) - 1413 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 2763 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 6684 * e ^ (2:ℕ) * s * ν ^ (7:ℕ)
  + 28 * e * s ^ (8:ℕ) * ν + 382 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) - 3342 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 16088 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) + 3808 * e * ν ^ (9:ℕ) + 66 * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 1413 * s ^ (5:ℕ) * ν ^ (5:ℕ) + 2763 * s ^ (3:ℕ) * ν ^ (7:ℕ) - 6684 * s * ν ^ (9:ℕ)
/-- Real part of the numerator of `Dm3qn`. -/
def qDm3qnR (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3qnr0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3qnr1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pDm3qnr2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3qnr3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pDm3qnr4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3qnr5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pDm3qnr6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3qnr7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3qnr8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `Dm3qn`. -/
def qDm3qnI (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3qni0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3qni1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pDm3qni2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3qni3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pDm3qni4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3qni5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pDm3qni6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3qni7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3qni8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `Dm3qn`. -/
def qDm3qnD (_w _c e s ν : ℝ) : ℝ := 2160 * ν ^ (7:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS16 s ν) * (fEN e ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc0 (e s ν : ℝ) :
    (2 * pDm3qni0 e s ν =
      (fEN e ν) * pDm3qnu0i0 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3qnu2i0 e s ν) := by
  simp only [fEN, fS1, fS16, pDm3qni0, pDm3qnu0i0, pDm3qnu2i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc1 (e s ν : ℝ) :
    (2 * pDm3qni1 e s ν =
      (fEN e ν) * pDm3qnu0i1 e s ν) := by
  simp only [fEN, pDm3qni1, pDm3qnu0i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc2 (e s ν : ℝ) :
    (2 * pDm3qni2 e s ν =
      (fEN e ν) * pDm3qnu0i2 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3qnu2i1 e s ν) := by
  simp only [fEN, fS1, fS16, pDm3qni2, pDm3qnu0i2, pDm3qnu2i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc3 (e s ν : ℝ) :
    (2 * pDm3qni3 e s ν =
      (fEN e ν) * pDm3qnu0i3 e s ν) := by
  simp only [fEN, pDm3qni3, pDm3qnu0i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc4 (e s ν : ℝ) :
    (2 * pDm3qni4 e s ν =
      (fEN e ν) * pDm3qnu0i4 e s ν + pDm3qnu1i0 e s ν
      + 15 * (fS1 s ν) * (fS16 s ν) * pDm3qnu2i2 e s ν) := by
  simp only [fEN, fS1, fS16, pDm3qni4, pDm3qnu0i4, pDm3qnu1i0, pDm3qnu2i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc5 (e s ν : ℝ) :
    (2 * pDm3qni5 e s ν =
      pDm3qnu1i1 e s ν) := by
  simp only [pDm3qni5, pDm3qnu1i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc6 (e s ν : ℝ) :
    (2 * pDm3qni6 e s ν =
      (fEN e ν) * pDm3qnu0i5 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3qnu2i3 e s ν) := by
  simp only [fEN, fS1, fS16, pDm3qni6, pDm3qnu0i5, pDm3qnu2i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc7 (e s ν : ℝ) :
    (2 * pDm3qni7 e s ν =
      (fEN e ν) * pDm3qnu0i6 e s ν + pDm3qnu1i2 e s ν
      + 15 * (fS1 s ν) * (fS16 s ν) * pDm3qnu2i4 e s ν) := by
  simp only [fEN, fS1, fS16, pDm3qni7, pDm3qnu0i6, pDm3qnu1i2, pDm3qnu2i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc8 (e s ν : ℝ) :
    (2 * pDm3qni8 e s ν =
      pDm3qnu1i3 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3qnu2i5 e s ν) := by
  simp only [fS1, fS16, pDm3qni8, pDm3qnu1i3, pDm3qnu2i5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc9 (e s ν : ℝ) :
    (2 * pDm3qnr0 e s ν =
      (fEN e ν) * pDm3qnu0r0 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3qnu2r0 e s ν) := by
  simp only [fEN, fS1, fS16, pDm3qnr0, pDm3qnu0r0, pDm3qnu2r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc10 (e s ν : ℝ) :
    (2 * pDm3qnr1 e s ν =
      (fEN e ν) * pDm3qnu0r1 e s ν) := by
  simp only [fEN, pDm3qnr1, pDm3qnu0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc11 (e s ν : ℝ) :
    (2 * pDm3qnr2 e s ν =
      (fEN e ν) * pDm3qnu0r2 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3qnu2r1 e s ν) := by
  simp only [fEN, fS1, fS16, pDm3qnr2, pDm3qnu0r2, pDm3qnu2r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc12 (e s ν : ℝ) :
    (2 * pDm3qnr3 e s ν =
      (fEN e ν) * pDm3qnu0r3 e s ν) := by
  simp only [fEN, pDm3qnr3, pDm3qnu0r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc13 (e s ν : ℝ) :
    (2 * pDm3qnr4 e s ν =
      (fEN e ν) * pDm3qnu0r4 e s ν + pDm3qnu1r0 e s ν
      + 15 * (fS1 s ν) * (fS16 s ν) * pDm3qnu2r2 e s ν) := by
  simp only [fEN, fS1, fS16, pDm3qnr4, pDm3qnu0r4, pDm3qnu1r0, pDm3qnu2r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc14 (e s ν : ℝ) :
    (2 * pDm3qnr5 e s ν =
      pDm3qnu1r1 e s ν) := by
  simp only [pDm3qnr5, pDm3qnu1r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc15 (e s ν : ℝ) :
    (2 * pDm3qnr6 e s ν =
      (fEN e ν) * pDm3qnu0r5 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3qnu2r3 e s ν) := by
  simp only [fEN, fS1, fS16, pDm3qnr6, pDm3qnu0r5, pDm3qnu2r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc16 (e s ν : ℝ) :
    (2 * pDm3qnr7 e s ν =
      (fEN e ν) * pDm3qnu0r6 e s ν + pDm3qnu1r2 e s ν
      + 15 * (fS1 s ν) * (fS16 s ν) * pDm3qnu2r4 e s ν) := by
  simp only [fEN, fS1, fS16, pDm3qnr7, pDm3qnu0r6, pDm3qnu1r2, pDm3qnu2r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem iDm3qnc17 (e s ν : ℝ) :
    (2 * pDm3qnr8 e s ν =
      pDm3qnu1r3 e s ν + 15 * (fS1 s ν) * (fS16 s ν) * pDm3qnu2r5 e s ν) := by
  simp only [fS1, fS16, pDm3qnr8, pDm3qnu1r3, pDm3qnu2r5]; ring
/-- The real part of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem aDm3qnr (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3qnR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2) =
      (fEN e ν) * qDm3qn_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qDm3qn_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 15 * (fS1 s ν) * (fS16 s ν) * qDm3qn_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3qnc9_0 := iDm3qnc9 e s ν
  have hiDm3qnc10_0 := iDm3qnc10 e s ν
  have hiDm3qnc11_0 := iDm3qnc11 e s ν
  have hiDm3qnc12_0 := iDm3qnc12 e s ν
  have hiDm3qnc13_0 := iDm3qnc13 e s ν
  have hiDm3qnc14_0 := iDm3qnc14 e s ν
  have hiDm3qnc15_0 := iDm3qnc15 e s ν
  have hiDm3qnc16_0 := iDm3qnc16 e s ν
  have hiDm3qnc17_0 := iDm3qnc17 e s ν
  simp only [qDm3qnR, qDm3qn_0R, qDm3qn_1R, qDm3qn_2R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnc9_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hiDm3qnc10_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3qnc11_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hiDm3qnc12_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3qnc13_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hiDm3qnc14_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnc15_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3qnc16_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnc17_0
/-- The imaginary part of the step `Dm3qn`. -/
@[tmio M, powerlib_domain] private theorem aDm3qni (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3qnI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (2) =
      (fEN e ν) * qDm3qn_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qDm3qn_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 15 * (fS1 s ν) * (fS16 s ν) * qDm3qn_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3qnc0_0 := iDm3qnc0 e s ν
  have hiDm3qnc1_0 := iDm3qnc1 e s ν
  have hiDm3qnc2_0 := iDm3qnc2 e s ν
  have hiDm3qnc3_0 := iDm3qnc3 e s ν
  have hiDm3qnc4_0 := iDm3qnc4 e s ν
  have hiDm3qnc5_0 := iDm3qnc5 e s ν
  have hiDm3qnc6_0 := iDm3qnc6 e s ν
  have hiDm3qnc7_0 := iDm3qnc7 e s ν
  have hiDm3qnc8_0 := iDm3qnc8 e s ν
  simp only [qDm3qnI, qDm3qn_0I, qDm3qn_1I, qDm3qn_2I]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnc0_0 + w ^ (2:ℕ) * c * β₂ * V ^
      (2:ℕ) * hiDm3qnc1_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3qnc2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hiDm3qnc3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3qnc4_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hiDm3qnc5_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnc6_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3qnc7_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3qnc8_0
/-- The closed form of the step `Dm3qn` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gDm3qn (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_Dm3qn_0
    x_Dm3qn_1 x_Dm3qn_2 : ℂ) (hX : X = (1:ℂ) * x_Dm3qn_0 + (1:ℂ) * x_Dm3qn_1 + (1:ℂ) * x_Dm3qn_2)
    (h_Dm3qn_0 : x_Dm3qn_0 * ((qDm3qn_0D w c e s ν : ℝ) : ℂ) = ((qDm3qn_0R w c e s ν α β γ α₂ β₂ γ₂
    α₃ k V : ℝ) : ℂ) + ((qDm3qn_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_Dm3qn_1 :
    x_Dm3qn_1 * ((qDm3qn_1D w c e s ν : ℝ) : ℂ) = ((qDm3qn_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) + ((qDm3qn_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_Dm3qn_2 : x_Dm3qn_2 *
    ((qDm3qn_2D w c e s ν : ℝ) : ℂ) = ((qDm3qn_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qDm3qn_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qDm3qnD w c e s ν : ℝ) : ℂ) = ((qDm3qnR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qDm3qnI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : ((2:ℂ)) ≠ 0 := by
    have h : (2 : ℝ) ≠ 0 := (by norm_num : (2:ℝ) ≠ 0)
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aDm3qnr w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aDm3qni w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qDm3qnD w c e s ν * (2) : ℝ) : ℂ) = (((1:ℝ) * (fEN e ν) * qDm3qn_0D w c e s ν : ℝ) :
      ℂ) :=
    congrArg _ (by simp only [qDm3qnD, qDm3qn_0D]; ring)
  push_cast at hD0
  have hD1 : ((qDm3qnD w c e s ν * (2) : ℝ) : ℂ) = (((1:ℝ) * 1 * qDm3qn_1D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3qnD, qDm3qn_1D]; ring)
  push_cast at hD1
  have hD2 : ((qDm3qnD w c e s ν * (2) : ℝ) : ℂ) = (((15:ℝ) * (fS1 s ν) * (fS16 s ν) * qDm3qn_2D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3qnD, qDm3qn_2D]; ring)
  push_cast at hD2
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_Dm3qn_0) * hD0 + ((1:ℂ) * ((fEN e ν : ℝ) : ℂ)) * h_Dm3qn_0 + ((1:ℂ)
      * x_Dm3qn_1) * hD1 + ((1:ℂ)) * h_Dm3qn_1 + ((1:ℂ) * x_Dm3qn_2) * hD2 + ((15:ℂ) * ((fS1 s ν :
      ℝ) : ℂ) * ((fS16 s ν : ℝ) : ℂ)) * h_Dm3qn_2 - hr - I * hi
/-- Real part of the numerator of `Dm3q`. -/
def qDm3qR (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  -(pDm3qni0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ))
  - pDm3qni1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  - pDm3qni2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  - pDm3qni3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  - pDm3qni4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  - pDm3qni5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  - pDm3qni6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  - pDm3qni7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  - pDm3qni8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `Dm3q`. -/
def qDm3qI (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3qnr0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3qnr1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pDm3qnr2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3qnr3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pDm3qnr4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3qnr5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pDm3qnr6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3qnr7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3qnr8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `Dm3q`. -/
def qDm3qD (_w _c e s ν : ℝ) : ℝ := 4320 * ν ^ (8:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS16 s ν) * (fEN e ν)
/-- The closed form of the step `Dm3q` (a harmonic solve) of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gDm3q (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_Dm3qn : ℂ) (hX : X = x_Dm3qn / (I * (((-2:ℝ) * ν : ℝ) : ℂ))) (h_Dm3qn : x_Dm3qn * ((qDm3qnD w
    c e s ν : ℝ) : ℂ) = ((qDm3qnR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3qnI w c e s ν α
    β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qDm3qD w c e s ν : ℝ) : ℂ) = ((qDm3qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qDm3qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have h := divI_rep x_Dm3qn ((-2:ℝ) * ν) (qDm3qnD w c e s ν) (qDm3qnR w c e s ν α β γ α₂ β₂ γ₂ α₃
      k V) (qDm3qnI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V) (mul_ne_zero (by norm_num) hν) h_Dm3qn
  have hD : ((qDm3qD w c e s ν : ℝ) : ℂ) = (-1:ℂ) * ((((-2:ℝ) * ν * qDm3qnD w c e s ν) : ℝ) : ℂ) :=
      by
    simp only [qDm3qD, qDm3qnD]; push_cast; ring
  rw [hX, hD]
  simp only [qDm3qR, qDm3qI, qDm3qnR, qDm3qnI] at h ⊢
  push_cast at h ⊢
  linear_combination (-1:ℂ) * h
/-- Real part of the numerator of `Dm3yn_0`. -/
def qDm3yn_0R (w c e s ν α β γ α₂ β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmdm31r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pmdm31r1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pmdm31r2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pmdm31r3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pmdm31r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pmdm31r5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pmdm31r6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `Dm3yn_0`. -/
def qDm3yn_0I (w c e s ν α β γ α₂ β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pmdm31i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pmdm31i1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pmdm31i2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pmdm31i3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pmdm31i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pmdm31i5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pmdm31i6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
/-- Denominator of `Dm3yn_0`. -/
def qDm3yn_0D (_w _c _e s ν : ℝ) : ℝ := 2160 * ν ^ (6:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS16 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu0c0 (e s ν : ℝ) :
    (pmdm31i0 e s ν =
      pl1r0 e s ν * pmdm31i0 e s ν) := by
  simp only [pl1r0, pmdm31i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu0c1 (e s ν : ℝ) :
    (pmdm31i1 e s ν =
      pl1r0 e s ν * pmdm31i1 e s ν) := by
  simp only [pl1r0, pmdm31i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu0c2 (e s ν : ℝ) :
    (pmdm31i2 e s ν =
      pl1r0 e s ν * pmdm31i2 e s ν) := by
  simp only [pl1r0, pmdm31i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu0c3 (e s ν : ℝ) :
    (pmdm31i3 e s ν =
      pl1r0 e s ν * pmdm31i3 e s ν) := by
  simp only [pl1r0, pmdm31i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu0c4 (e s ν : ℝ) :
    (pmdm31i4 e s ν =
      pl1r0 e s ν * pmdm31i4 e s ν) := by
  simp only [pl1r0, pmdm31i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu0c5 (e s ν : ℝ) :
    (pmdm31i5 e s ν =
      pl1r0 e s ν * pmdm31i5 e s ν) := by
  simp only [pl1r0, pmdm31i5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu0c6 (e s ν : ℝ) :
    (pmdm31i6 e s ν =
      pl1r0 e s ν * pmdm31i6 e s ν) := by
  simp only [pl1r0, pmdm31i6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu0c7 (e s ν : ℝ) :
    (pmdm31r0 e s ν =
      pl1r0 e s ν * pmdm31r0 e s ν) := by
  simp only [pl1r0, pmdm31r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu0c8 (e s ν : ℝ) :
    (pmdm31r1 e s ν =
      pl1r0 e s ν * pmdm31r1 e s ν) := by
  simp only [pl1r0, pmdm31r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu0c9 (e s ν : ℝ) :
    (pmdm31r2 e s ν =
      pl1r0 e s ν * pmdm31r2 e s ν) := by
  simp only [pl1r0, pmdm31r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu0c10 (e s ν : ℝ) :
    (pmdm31r3 e s ν =
      pl1r0 e s ν * pmdm31r3 e s ν) := by
  simp only [pl1r0, pmdm31r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu0c11 (e s ν : ℝ) :
    (pmdm31r4 e s ν =
      pl1r0 e s ν * pmdm31r4 e s ν) := by
  simp only [pl1r0, pmdm31r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu0c12 (e s ν : ℝ) :
    (pmdm31r5 e s ν =
      pl1r0 e s ν * pmdm31r5 e s ν) := by
  simp only [pl1r0, pmdm31r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_0`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu0c13 (e s ν : ℝ) :
    (pmdm31r6 e s ν =
      pl1r0 e s ν * pmdm31r6 e s ν) := by
  simp only [pl1r0, pmdm31r6]; ring
/-- The real part of the step `Dm3yn_0`. -/
@[tmio M, powerlib_domain] private theorem aDm3ynu0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3yn_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      ql1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - ql1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3ynu0c7_0 := iDm3ynu0c7 e s ν
  have hiDm3ynu0c8_0 := iDm3ynu0c8 e s ν
  have hiDm3ynu0c9_0 := iDm3ynu0c9 e s ν
  have hiDm3ynu0c10_0 := iDm3ynu0c10 e s ν
  have hiDm3ynu0c11_0 := iDm3ynu0c11 e s ν
  have hiDm3ynu0c12_0 := iDm3ynu0c12 e s ν
  have hiDm3ynu0c13_0 := iDm3ynu0c13 e s ν
  simp only [qDm3yn_0R, ql1I, ql1R, qmdm31I, qmdm31R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ynu0c7_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hiDm3ynu0c8_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3ynu0c9_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hiDm3ynu0c10_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3ynu0c11_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ynu0c12_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3ynu0c13_0
/-- The imaginary part of the step `Dm3yn_0`. -/
@[tmio M, powerlib_domain] private theorem aDm3ynu0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3yn_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      ql1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + ql1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm31R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3ynu0c0_0 := iDm3ynu0c0 e s ν
  have hiDm3ynu0c1_0 := iDm3ynu0c1 e s ν
  have hiDm3ynu0c2_0 := iDm3ynu0c2 e s ν
  have hiDm3ynu0c3_0 := iDm3ynu0c3 e s ν
  have hiDm3ynu0c4_0 := iDm3ynu0c4 e s ν
  have hiDm3ynu0c5_0 := iDm3ynu0c5 e s ν
  have hiDm3ynu0c6_0 := iDm3ynu0c6 e s ν
  simp only [qDm3yn_0I, ql1I, ql1R, qmdm31I, qmdm31R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ynu0c0_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hiDm3ynu0c1_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3ynu0c2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hiDm3ynu0c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3ynu0c4_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ynu0c5_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3ynu0c6_0
/-- The closed form of the step `Dm3yn_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gDm3ynu0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_l1
    x_mdm31 : ℂ) (hX : X = (1:ℂ) * x_l1 * x_mdm31) (h_l1 : x_l1 * ((ql1D w c e s ν : ℝ) : ℂ) =
    ((ql1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((ql1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_mdm31 : x_mdm31 * ((qmdm31D w c e s ν : ℝ) : ℂ) = ((qmdm31R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmdm31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qDm3yn_0D w c e s ν : ℝ) : ℂ) = ((qDm3yn_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qDm3yn_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aDm3ynu0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aDm3ynu0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qDm3yn_0D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * ql1D w c e s ν * qmdm31D w c
      e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3yn_0D, ql1D, qmdm31D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_l1 * x_mdm31) * hD0 + ((1:ℂ) * x_mdm31 * ((qmdm31D w c e s ν : ℝ) :
      ℂ)) * h_l1 + ((1:ℂ) * (((ql1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((ql1I w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_mdm31 - hr - I * hi + ((1:ℂ) * ((ql1I w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qmdm31I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- Real part of the numerator of `Dm3yn_1`. -/
def qDm3yn_1R (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  -(pmdm32r0 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ))
  - pmdm31r3 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  - pmdm31r5 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  - pmdm31r6 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `Dm3yn_1`. -/
def qDm3yn_1I (w c e s ν α β γ _α₂ _β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  -(pmdm32i0 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ))
  - pmdm31i3 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  - pmdm31i5 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  - pmdm31i6 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `Dm3yn_1`. -/
def qDm3yn_1D (_w _c e s ν : ℝ) : ℝ := 2160 * ν ^ (6:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS16 s ν) * (fES e s)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu1c0 (e s ν : ℝ) :
    (-(pmdm32i0 e s ν) =
      -(pl1r0 e s ν * pmdm32i0 e s ν)) := by
  simp only [pl1r0, pmdm32i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu1c1 (e s ν : ℝ) :
    (-(pmdm31i3 e s ν) =
      -(pl1r0 e s ν * pmdm31i3 e s ν)) := by
  simp only [pl1r0, pmdm31i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu1c2 (e s ν : ℝ) :
    (-(pmdm31i5 e s ν) =
      -(pl1r0 e s ν * pmdm31i5 e s ν)) := by
  simp only [pl1r0, pmdm31i5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu1c3 (e s ν : ℝ) :
    (-(pmdm31i6 e s ν) =
      -(pl1r0 e s ν * pmdm31i6 e s ν)) := by
  simp only [pl1r0, pmdm31i6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu1c4 (e s ν : ℝ) :
    (-(pmdm32r0 e s ν) =
      -(pl1r0 e s ν * pmdm32r0 e s ν)) := by
  simp only [pl1r0, pmdm32r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu1c5 (e s ν : ℝ) :
    (-(pmdm31r3 e s ν) =
      -(pl1r0 e s ν * pmdm31r3 e s ν)) := by
  simp only [pl1r0, pmdm31r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu1c6 (e s ν : ℝ) :
    (-(pmdm31r5 e s ν) =
      -(pl1r0 e s ν * pmdm31r5 e s ν)) := by
  simp only [pl1r0, pmdm31r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_1`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu1c7 (e s ν : ℝ) :
    (-(pmdm31r6 e s ν) =
      -(pl1r0 e s ν * pmdm31r6 e s ν)) := by
  simp only [pl1r0, pmdm31r6]; ring
/-- The real part of the step `Dm3yn_1`. -/
@[tmio M, powerlib_domain] private theorem aDm3ynu1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3yn_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      ql2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - ql2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3ynu1c4_0 := iDm3ynu1c4 e s ν
  have hiDm3ynu1c5_0 := iDm3ynu1c5 e s ν
  have hiDm3ynu1c6_0 := iDm3ynu1c6 e s ν
  have hiDm3ynu1c7_0 := iDm3ynu1c7 e s ν
  simp only [qDm3yn_1R, ql2I, ql2R, qmdm32I, qmdm32R]
  linear_combination w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3ynu1c4_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hiDm3ynu1c5_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3ynu1c6_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ynu1c7_0
/-- The imaginary part of the step `Dm3yn_1`. -/
@[tmio M, powerlib_domain] private theorem aDm3ynu1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3yn_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      ql2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + ql2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qmdm32R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3ynu1c0_0 := iDm3ynu1c0 e s ν
  have hiDm3ynu1c1_0 := iDm3ynu1c1 e s ν
  have hiDm3ynu1c2_0 := iDm3ynu1c2 e s ν
  have hiDm3ynu1c3_0 := iDm3ynu1c3 e s ν
  simp only [qDm3yn_1I, ql2I, ql2R, qmdm32I, qmdm32R]
  linear_combination w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3ynu1c0_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hiDm3ynu1c1_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3ynu1c2_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ynu1c3_0
/-- The closed form of the step `Dm3yn_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gDm3ynu1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_l2
    x_mdm32 : ℂ) (hX : X = (1:ℂ) * x_l2 * x_mdm32) (h_l2 : x_l2 * ((ql2D w c e s ν : ℝ) : ℂ) =
    ((ql2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((ql2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_mdm32 : x_mdm32 * ((qmdm32D w c e s ν : ℝ) : ℂ) = ((qmdm32R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qmdm32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qDm3yn_1D w c e s ν : ℝ) : ℂ) = ((qDm3yn_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qDm3yn_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aDm3ynu1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aDm3ynu1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qDm3yn_1D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * ql2D w c e s ν * qmdm32D w c
      e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3yn_1D, ql2D, qmdm32D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_l2 * x_mdm32) * hD0 + ((1:ℂ) * x_mdm32 * ((qmdm32D w c e s ν : ℝ) :
      ℂ)) * h_l2 + ((1:ℂ) * (((ql2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((ql2I w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_mdm32 - hr - I * hi + ((1:ℂ) * ((ql2I w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qmdm32I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynu2i0 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (7:ℕ) * s ^ (4:ℕ)) + 92 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 48 * e ^ (7:ℕ) * ν ^ (4:ℕ) - 12 * e ^ (6:ℕ) * s ^ (5:ℕ)
  + 212 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) + 80 * e ^ (6:ℕ) * s * ν ^ (4:ℕ)
  - 12 * e ^ (5:ℕ) * s ^ (6:ℕ) + 95 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  + 275 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 132 * e ^ (5:ℕ) * ν ^ (6:ℕ)
  - 4 * e ^ (4:ℕ) * s ^ (7:ℕ) - 79 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 173 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 140 * e ^ (4:ℕ) * s * ν ^ (6:ℕ)
  - 55 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ) + 23 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 30 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) + 72 * e ^ (3:ℕ) * ν ^ (8:ℕ)
  - e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 49 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 132 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 48 * e ^ (2:ℕ) * s * ν ^ (8:ℕ)
  - 43 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) - 76 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 213 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 108 * e * ν ^ (10:ℕ) + 3 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 18 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 93 * s ^ (3:ℕ) * ν ^ (8:ℕ) - 108 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynu2i1 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (5:ℕ) * s ^ (4:ℕ)) + 92 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ)
  - 48 * e ^ (5:ℕ) * ν ^ (4:ℕ) - 8 * e ^ (4:ℕ) * s ^ (5:ℕ)
  + 152 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ) + 16 * e ^ (4:ℕ) * s * ν ^ (4:ℕ)
  - 4 * e ^ (3:ℕ) * s ^ (6:ℕ) + 30 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ)
  + 130 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ) + 24 * e ^ (3:ℕ) * ν ^ (6:ℕ)
  - 34 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ) + 126 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ)
  + 88 * e ^ (2:ℕ) * s * ν ^ (6:ℕ) - 4 * e * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 34 * e * s ^ (4:ℕ) * ν ^ (4:ℕ) + 38 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) + 72 * e * ν ^ (8:ℕ)
  - 26 * s ^ (5:ℕ) * ν ^ (4:ℕ) - 26 * s ^ (3:ℕ) * ν ^ (6:ℕ) + 72 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynu2i2 (e s ν : ℝ) : ℝ :=
  4 * e ^ (4:ℕ) * s ^ (4:ℕ) - 92 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) + 48 * e ^ (4:ℕ) * ν ^ (4:ℕ)
  + 6 * e ^ (3:ℕ) * s ^ (5:ℕ) - 90 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ)
  - 96 * e ^ (3:ℕ) * s * ν ^ (4:ℕ) + 2 * e ^ (2:ℕ) * s ^ (6:ℕ)
  + 35 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (2:ℕ) - 123 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (4:ℕ)
  - 84 * e ^ (2:ℕ) * ν ^ (6:ℕ) + 33 * e * s ^ (5:ℕ) * ν ^ (2:ℕ) + 5 * e * s ^ (3:ℕ) * ν ^ (4:ℕ)
  - 28 * e * s * ν ^ (6:ℕ) - 3 * s ^ (6:ℕ) * ν ^ (2:ℕ) + 50 * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 89 * s ^ (2:ℕ) * ν ^ (6:ℕ) - 36 * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynu2i3 (e s ν : ℝ) : ℝ :=
  -(e ^ (3:ℕ) * s ^ (4:ℕ)) + 23 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) - 12 * e ^ (3:ℕ) * ν ^ (4:ℕ)
  - e ^ (2:ℕ) * s ^ (5:ℕ) + 23 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (2:ℕ)
  - 12 * e ^ (2:ℕ) * s * ν ^ (4:ℕ) - e * s ^ (4:ℕ) * ν ^ (2:ℕ) + 23 * e * s ^ (2:ℕ) * ν ^ (4:ℕ)
  - 12 * e * ν ^ (6:ℕ) - s ^ (5:ℕ) * ν ^ (2:ℕ) + 23 * s ^ (3:ℕ) * ν ^ (4:ℕ) - 12 * s * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynu2i4 (e s ν : ℝ) : ℝ :=
  2 * e ^ (2:ℕ) * s ^ (4:ℕ) - 46 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (2:ℕ) + 24 * e ^ (2:ℕ) * ν ^ (4:ℕ)
  + e * s ^ (5:ℕ) - 15 * e * s ^ (3:ℕ) * ν ^ (2:ℕ) - 16 * e * s * ν ^ (4:ℕ)
  + 9 * s ^ (4:ℕ) * ν ^ (2:ℕ) - 51 * s ^ (2:ℕ) * ν ^ (4:ℕ) + 12 * ν ^ (6:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynu2i5 (e s ν : ℝ) : ℝ :=
  -(e * s ^ (4:ℕ)) + 23 * e * s ^ (2:ℕ) * ν ^ (2:ℕ) - 12 * e * ν ^ (4:ℕ)
  - 8 * s ^ (3:ℕ) * ν ^ (2:ℕ) + 28 * s * ν ^ (4:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynu2r0 (e s ν : ℝ) : ℝ :=
  32 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν - 112 * e ^ (7:ℕ) * s * ν ^ (3:ℕ)
  + 88 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν - 152 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  - 96 * e ^ (6:ℕ) * ν ^ (5:ℕ) + 72 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν
  + 128 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) + 20 * e ^ (5:ℕ) * s * ν ^ (5:ℕ)
  + 8 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν + 276 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 208 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 48 * e ^ (4:ℕ) * ν ^ (7:ℕ)
  - 8 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν + 112 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 108 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 168 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  - 4 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ) + 68 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 252 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ) + 144 * e ^ (2:ℕ) * ν ^ (9:ℕ)
  - 8 * e * s ^ (7:ℕ) * ν ^ (3:ℕ) + 40 * e * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 12 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) + 36 * e * s * ν ^ (9:ℕ) - 12 * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 120 * s ^ (4:ℕ) * ν ^ (7:ℕ) - 108 * s ^ (2:ℕ) * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynu2r1 (e s ν : ℝ) : ℝ :=
  32 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν - 112 * e ^ (5:ℕ) * s * ν ^ (3:ℕ)
  + 60 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν - 132 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  - 48 * e ^ (4:ℕ) * ν ^ (5:ℕ) + 24 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν
  + 56 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) - 40 * e ^ (3:ℕ) * s * ν ^ (5:ℕ)
  - 4 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν + 104 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 12 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 48 * e ^ (2:ℕ) * ν ^ (7:ℕ)
  + 24 * e * s ^ (5:ℕ) * ν ^ (3:ℕ) + 24 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) + 72 * e * s * ν ^ (7:ℕ)
  - 4 * s ^ (6:ℕ) * ν ^ (3:ℕ) + 44 * s ^ (4:ℕ) * ν ^ (5:ℕ) + 120 * s ^ (2:ℕ) * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynu2r2 (e s ν : ℝ) : ℝ :=
  -(32 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν) + 112 * e ^ (4:ℕ) * s * ν ^ (3:ℕ)
  - 42 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν + 30 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ)
  + 72 * e ^ (3:ℕ) * ν ^ (5:ℕ) - 5 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν
  - 141 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (3:ℕ) - 64 * e ^ (2:ℕ) * s * ν ^ (5:ℕ)
  + 5 * e * s ^ (6:ℕ) * ν - 61 * e * s ^ (4:ℕ) * ν ^ (3:ℕ) - 90 * e * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 24 * e * ν ^ (7:ℕ) + 22 * s ^ (5:ℕ) * ν ^ (3:ℕ) - 14 * s ^ (3:ℕ) * ν ^ (5:ℕ)
  - 108 * s * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynu2r3 (e s ν : ℝ) : ℝ :=
  8 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν - 28 * e ^ (3:ℕ) * s * ν ^ (3:ℕ) + 8 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν
  - 28 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (3:ℕ) + 8 * e * s ^ (3:ℕ) * ν ^ (3:ℕ)
  - 28 * e * s * ν ^ (5:ℕ) + 8 * s ^ (4:ℕ) * ν ^ (3:ℕ) - 28 * s ^ (2:ℕ) * ν ^ (5:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynu2r4 (e s ν : ℝ) : ℝ :=
  -(16 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν) + 56 * e ^ (2:ℕ) * s * ν ^ (3:ℕ) - 7 * e * s ^ (4:ℕ) * ν
  + 5 * e * s ^ (2:ℕ) * ν ^ (3:ℕ) + 12 * e * ν ^ (5:ℕ) + s ^ (5:ℕ) * ν
  - 31 * s ^ (3:ℕ) * ν ^ (3:ℕ) + 40 * s * ν ^ (5:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynu2r5 (e s ν : ℝ) : ℝ :=
  8 * e * s ^ (3:ℕ) * ν - 28 * e * s * ν ^ (3:ℕ) - s ^ (4:ℕ) * ν + 23 * s ^ (2:ℕ) * ν ^ (3:ℕ)
  - 12 * ν ^ (5:ℕ)
/-- Real part of the numerator of `Dm3yn_2`. -/
def qDm3yn_2R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3ynu2r0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3ynu2r1 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3ynu2r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3ynu2r3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3ynu2r4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3ynu2r5 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `Dm3yn_2`. -/
def qDm3yn_2I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3ynu2i0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3ynu2i1 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3ynu2i2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3ynu2i3 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3ynu2i4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3ynu2i5 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `Dm3yn_2`. -/
def qDm3yn_2D (_w _c e s ν : ℝ) : ℝ := 72 * ν ^ (5:ℕ) * (fS1 s ν) ^ (2:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) * (fES e s)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu2c0 (e s ν : ℝ) :
    ((fEN e ν) * pDm3ynu2i0 e s ν =
      pb1r0 e s ν * pC3yi0 e s ν - pb1i0 e s ν * pC3yr0 e s ν) := by
  simp only [fEN, pC3yi0, pC3yr0, pDm3ynu2i0, pb1i0, pb1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu2c1 (e s ν : ℝ) :
    ((fEN e ν) * pDm3ynu2i1 e s ν =
      pb1r0 e s ν * pC3yi1 e s ν + pb1r1 e s ν * pC3yi0 e s ν - pb1i0 e s ν * pC3yr1 e s ν
      - pb1i1 e s ν * pC3yr0 e s ν) := by
  simp only [fEN, pC3yi0, pC3yi1, pC3yr0, pC3yr1, pDm3ynu2i1, pb1i0, pb1i1, pb1r0, pb1r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu2c2 (e s ν : ℝ) :
    ((fEN e ν) * pDm3ynu2i2 e s ν =
      pb1r0 e s ν * pC3yi2 e s ν + pb1u1r0 e s ν * pC3yi0 e s ν - pb1i0 e s ν * pC3yr2 e s ν
      - pb1u1i0 e s ν * pC3yr0 e s ν) := by
  simp only [fEN, pC3yi0, pC3yi2, pC3yr0, pC3yr2, pDm3ynu2i2, pb1i0, pb1r0, pb1u1i0, pb1u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu2c3 (e s ν : ℝ) :
    ((fEN e ν) * pDm3ynu2i3 e s ν =
      pb1r1 e s ν * pC3yi1 e s ν - pb1i1 e s ν * pC3yr1 e s ν) := by
  simp only [fEN, pC3yi1, pC3yr1, pDm3ynu2i3, pb1i1, pb1r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu2c4 (e s ν : ℝ) :
    ((fEN e ν) * pDm3ynu2i4 e s ν =
      pb1r1 e s ν * pC3yi2 e s ν + pb1u1r0 e s ν * pC3yi1 e s ν - pb1i1 e s ν * pC3yr2 e s ν
      - pb1u1i0 e s ν * pC3yr1 e s ν) := by
  simp only [fEN, pC3yi1, pC3yi2, pC3yr1, pC3yr2, pDm3ynu2i4, pb1i1, pb1r1, pb1u1i0, pb1u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu2c5 (e s ν : ℝ) :
    ((fEN e ν) * pDm3ynu2i5 e s ν =
      pb1u1r0 e s ν * pC3yi2 e s ν - pb1u1i0 e s ν * pC3yr2 e s ν) := by
  simp only [fEN, pC3yi2, pC3yr2, pDm3ynu2i5, pb1u1i0, pb1u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu2c6 (e s ν : ℝ) :
    ((fEN e ν) * pDm3ynu2r0 e s ν =
      -(pb1r0 e s ν * pC3yr0 e s ν) - pb1i0 e s ν * pC3yi0 e s ν) := by
  simp only [fEN, pC3yi0, pC3yr0, pDm3ynu2r0, pb1i0, pb1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu2c7 (e s ν : ℝ) :
    ((fEN e ν) * pDm3ynu2r1 e s ν =
      -(pb1r0 e s ν * pC3yr1 e s ν) - pb1r1 e s ν * pC3yr0 e s ν - pb1i0 e s ν * pC3yi1 e s ν
      - pb1i1 e s ν * pC3yi0 e s ν) := by
  simp only [fEN, pC3yi0, pC3yi1, pC3yr0, pC3yr1, pDm3ynu2r1, pb1i0, pb1i1, pb1r0, pb1r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu2c8 (e s ν : ℝ) :
    ((fEN e ν) * pDm3ynu2r2 e s ν =
      -(pb1r0 e s ν * pC3yr2 e s ν) - pb1u1r0 e s ν * pC3yr0 e s ν - pb1i0 e s ν * pC3yi2 e s ν
      - pb1u1i0 e s ν * pC3yi0 e s ν) := by
  simp only [fEN, pC3yi0, pC3yi2, pC3yr0, pC3yr2, pDm3ynu2r2, pb1i0, pb1r0, pb1u1i0, pb1u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu2c9 (e s ν : ℝ) :
    ((fEN e ν) * pDm3ynu2r3 e s ν =
      -(pb1r1 e s ν * pC3yr1 e s ν) - pb1i1 e s ν * pC3yi1 e s ν) := by
  simp only [fEN, pC3yi1, pC3yr1, pDm3ynu2r3, pb1i1, pb1r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu2c10 (e s ν : ℝ) :
    ((fEN e ν) * pDm3ynu2r4 e s ν =
      -(pb1r1 e s ν * pC3yr2 e s ν) - pb1u1r0 e s ν * pC3yr1 e s ν - pb1i1 e s ν * pC3yi2 e s ν
      - pb1u1i0 e s ν * pC3yi1 e s ν) := by
  simp only [fEN, pC3yi1, pC3yi2, pC3yr1, pC3yr2, pDm3ynu2r4, pb1i1, pb1r1, pb1u1i0, pb1u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn_2`. -/
@[tmio M, powerlib_domain] private theorem iDm3ynu2c11 (e s ν : ℝ) :
    ((fEN e ν) * pDm3ynu2r5 e s ν =
      -(pb1u1r0 e s ν * pC3yr2 e s ν) - pb1u1i0 e s ν * pC3yi2 e s ν) := by
  simp only [fEN, pC3yi2, pC3yr2, pDm3ynu2r5, pb1u1i0, pb1u1r0]; ring
/-- The real part of the step `Dm3yn_2`. -/
@[tmio M, powerlib_domain] private theorem aDm3ynu2r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3yn_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fEN e ν)) =
      -(qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qC3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
      - qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qC3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3ynu2c6_0 := iDm3ynu2c6 e s ν
  have hiDm3ynu2c7_0 := iDm3ynu2c7 e s ν
  have hiDm3ynu2c8_0 := iDm3ynu2c8 e s ν
  have hiDm3ynu2c9_0 := iDm3ynu2c9 e s ν
  have hiDm3ynu2c10_0 := iDm3ynu2c10 e s ν
  have hiDm3ynu2c11_0 := iDm3ynu2c11 e s ν
  simp only [qC3yI, qC3yR, qDm3yn_2R, qb1I, qb1R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ynu2c6_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3ynu2c7_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3ynu2c8_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ynu2c9_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3ynu2c10_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ynu2c11_0
/-- The imaginary part of the step `Dm3yn_2`. -/
@[tmio M, powerlib_domain] private theorem aDm3ynu2i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3yn_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fEN e ν)) =
      qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qC3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qC3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3ynu2c0_0 := iDm3ynu2c0 e s ν
  have hiDm3ynu2c1_0 := iDm3ynu2c1 e s ν
  have hiDm3ynu2c2_0 := iDm3ynu2c2 e s ν
  have hiDm3ynu2c3_0 := iDm3ynu2c3 e s ν
  have hiDm3ynu2c4_0 := iDm3ynu2c4 e s ν
  have hiDm3ynu2c5_0 := iDm3ynu2c5 e s ν
  simp only [qC3yI, qC3yR, qDm3yn_2I, qb1I, qb1R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ynu2c0_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3ynu2c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3ynu2c2_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ynu2c3_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3ynu2c4_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ynu2c5_0
/-- The closed form of the step `Dm3yn_2` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gDm3ynu2 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_b1 x_C3y : ℂ) (hX : X = (-1:ℂ) * x_b1 * star x_C3y) (h_b1 : x_b1 * ((qb1D w c e s ν : ℝ) : ℂ)
    = ((qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_C3y : x_C3y * ((qC3yD w c e s ν : ℝ) : ℂ) = ((qC3yR w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qC3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qDm3yn_2D w c e s ν : ℝ) : ℂ) = ((qDm3yn_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qDm3yn_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fEN e ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fEN e ν) : ℝ) ≠ 0 := fEN_ne e hν
    exact_mod_cast h
  have hs_C3y := rep_star h_C3y
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aDm3ynu2r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aDm3ynu2i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qDm3yn_2D w c e s ν * ((fEN e ν)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qb1D w c e s ν * qC3yD w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qC3yD, qDm3yn_2D, qb1D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((-1:ℂ) * x_b1 * star x_C3y) * hD0 + ((-1:ℂ) * star x_C3y * ((qC3yD w c e s
      ν : ℝ) : ℂ)) * h_b1 + ((-1:ℂ) * (((qb1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qb1I w
      c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * hs_C3y - hr - I * hi + ((1:ℂ) * ((qC3yI w c e
      s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qb1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yni0 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν) + 6264 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 109452 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 236816 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 125568 * e ^ (7:ℕ) * ν ^ (9:ℕ) - 188 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν
  + 12156 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 275532 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 874564 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 352176 * e ^ (6:ℕ) * s * ν ^ (9:ℕ)
  - 540 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν - 2395 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 124038 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 746913 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 1156412 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 470592 * e ^ (5:ℕ) * ν ^ (11:ℕ)
  - 532 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν - 16913 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 156726 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 309709 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 169708 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 144672 * e ^ (4:ℕ) * s * ν ^ (11:ℕ)
  - 176 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν - 9243 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 129564 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 543995 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 974610 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 1030632 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 155520 * e ^ (3:ℕ) * ν ^ (13:ℕ) - 523 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ)
  - 14142 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) - 139587 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 534364 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) - 810300 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  - 337104 * e ^ (2:ℕ) * s * ν ^ (13:ℕ) + 94 * e * s ^ (12:ℕ) * ν ^ (3:ℕ)
  + 747 * e * s ^ (10:ℕ) * ν ^ (5:ℕ) - 11883 * e * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 39419 * e * s ^ (6:ℕ) * ν ^ (9:ℕ) - 54711 * e * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 287028 * e * s ^ (2:ℕ) * ν ^ (13:ℕ) - 129600 * e * ν ^ (15:ℕ) + 9 * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 2583 * s ^ (9:ℕ) * ν ^ (7:ℕ) + 29295 * s ^ (7:ℕ) * ν ^ (9:ℕ) + 50877 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 105444 * s ^ (3:ℕ) * ν ^ (13:ℕ) - 129600 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yni1 (e s ν : ℝ) : ℝ :=
  360 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 9720 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 70200 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 112680 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 51840 * e ^ (4:ℕ) * s * ν ^ (11:ℕ) + 540 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 15300 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 124740 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 309420 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) + 303120 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 103680 * e ^ (3:ℕ) * ν ^ (13:ℕ) + 360 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 9720 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 70200 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 112680 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 51840 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  - 180 * e * s ^ (12:ℕ) * ν ^ (3:ℕ) - 5400 * e * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 50400 * e * s ^ (8:ℕ) * ν ^ (7:ℕ) - 181080 * e * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 335340 * e * s ^ (4:ℕ) * ν ^ (11:ℕ) - 303120 * e * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 103680 * e * ν ^ (15:ℕ) - 180 * s ^ (11:ℕ) * ν ^ (5:ℕ) - 5580 * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 54540 * s ^ (7:ℕ) * ν ^ (9:ℕ) - 196740 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 251280 * s ^ (3:ℕ) * ν ^ (13:ℕ) - 103680 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yni2 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν) + 6264 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 109452 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 236816 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 125568 * e ^ (5:ℕ) * ν ^ (9:ℕ) - 168 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  + 8238 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 197244 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 632622 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 184584 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  - 324 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν - 3502 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 37728 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 367554 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 627896 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 171648 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  - 160 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν - 6396 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 67530 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 101488 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 252390 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 162984 * e ^ (2:ℕ) * s * ν ^ (11:ℕ)
  - 864 * e * s ^ (10:ℕ) * ν ^ (3:ℕ) - 17646 * e * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 93276 * e * s ^ (6:ℕ) * ν ^ (7:ℕ) - 168822 * e * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 142440 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 79488 * e * ν ^ (13:ℕ) + 56 * s ^ (11:ℕ) * ν ^ (3:ℕ)
  - 180 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 20040 * s ^ (7:ℕ) * ν ^ (7:ℕ) - 103468 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 133776 * s ^ (3:ℕ) * ν ^ (11:ℕ) + 79488 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yni3 (e s ν : ℝ) : ℝ :=
  120 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 3240 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 23400 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 37560 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 17280 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 90 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 2550 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 20790 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 51570 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) + 50520 * e * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 17280 * e * ν ^ (13:ℕ) - 30 * s ^ (11:ℕ) * ν ^ (3:ℕ) - 690 * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 2610 * s ^ (7:ℕ) * ν ^ (7:ℕ) + 14010 * s ^ (5:ℕ) * ν ^ (9:ℕ) + 33240 * s ^ (3:ℕ) * ν ^ (11:ℕ)
  + 17280 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yni4 (e s ν : ℝ) : ℝ :=
  4 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν - 6264 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 109452 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 236816 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 125568 * e ^ (4:ℕ) * ν ^ (9:ℕ) + 120 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 4662 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 123372 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 459078 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 340488 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  + 151 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν + 4643 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 34629 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 49115 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 429460 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 220608 * e ^ (2:ℕ) * ν ^ (11:ℕ)
  + 35 * e * s ^ (11:ℕ) * ν + 2811 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) + 43083 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 147161 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) + 143742 * e * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 36888 * e * s * ν ^ (11:ℕ) - 155 * s ^ (10:ℕ) * ν ^ (3:ℕ) - 693 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 35835 * s ^ (6:ℕ) * ν ^ (7:ℕ) + 180481 * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 237420 * s ^ (2:ℕ) * ν ^ (11:ℕ) - 36288 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yni5 (e s ν : ℝ) : ℝ :=
  -(120 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)) - 3240 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 23400 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) - 37560 * e * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 17280 * e * s * ν ^ (11:ℕ) + 30 * s ^ (10:ℕ) * ν ^ (3:ℕ) + 690 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 2610 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 14010 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 33240 * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 17280 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yni6 (e s ν : ℝ) : ℝ :=
  -(e ^ (3:ℕ) * s ^ (8:ℕ) * ν) + 1566 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 27363 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 59204 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 31392 * e ^ (3:ℕ) * ν ^ (9:ℕ) - 37 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  + 1080 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 29739 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 97670 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 4248 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  - 36 * e * s ^ (10:ℕ) * ν - 685 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) - 270 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 43743 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) + 94916 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) - 13248 * e * ν ^ (11:ℕ)
  - 199 * s ^ (9:ℕ) * ν ^ (3:ℕ) - 2646 * s ^ (7:ℕ) * ν ^ (5:ℕ) + 5277 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 59276 * s ^ (3:ℕ) * ν ^ (9:ℕ) - 13248 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yni7 (e s ν : ℝ) : ℝ :=
  2 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν - 3132 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 54726 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 118408 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 62784 * e ^ (2:ℕ) * ν ^ (9:ℕ) + 50 * e * s ^ (9:ℕ) * ν - 372 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 22542 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) - 108568 * e * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 86448 * e * s * ν ^ (9:ℕ) + 13 * s ^ (10:ℕ) * ν + 907 * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 9843 * s ^ (6:ℕ) * ν ^ (5:ℕ) - 16175 * s ^ (4:ℕ) * ν ^ (7:ℕ) - 141476 * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 13248 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yni8 (e s ν : ℝ) : ℝ :=
  -(e * s ^ (8:ℕ) * ν) + 1566 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) + 27363 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 59204 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) - 31392 * e * ν ^ (9:ℕ) - 13 * s ^ (9:ℕ) * ν
  - 708 * s ^ (7:ℕ) * ν ^ (3:ℕ) - 7197 * s ^ (5:ℕ) * ν ^ (5:ℕ) + 10898 * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 82200 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynr0 (e s ν : ℝ) : ℝ :=
  52 * e ^ (7:ℕ) * s ^ (9:ℕ) + 2832 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 28788 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 43592 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 328800 * e ^ (7:ℕ) * s * ν ^ (8:ℕ) + 156 * e ^ (6:ℕ) * s ^ (10:ℕ)
  + 8884 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 107316 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 132300 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 512912 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 287424 * e ^ (6:ℕ) * ν ^ (10:ℕ) + 156 * e ^ (5:ℕ) * s ^ (11:ℕ)
  + 9277 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 137922 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 593505 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 818752 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 289248 * e ^ (5:ℕ) * s * ν ^ (10:ℕ) + 52 * e ^ (4:ℕ) * s ^ (12:ℕ)
  + 3003 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 63466 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 566959 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) + 1650972 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 1359088 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) + 408960 * e ^ (4:ℕ) * ν ^ (12:ℕ)
  - 449 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) - 1962 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 94155 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 436876 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 507384 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 490176 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  - 227 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) - 6630 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 66351 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 246524 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 319056 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 6624 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 74304 * e ^ (2:ℕ) * ν ^ (14:ℕ) - 605 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 11187 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) - 40935 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 127841 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) - 354960 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 127872 * e * s * ν ^ (14:ℕ) - 9 * s ^ (12:ℕ) * ν ^ (4:ℕ) - 27 * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 5643 * s ^ (8:ℕ) * ν ^ (8:ℕ) - 83817 * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 280368 * s ^ (4:ℕ) * ν ^ (12:ℕ) - 202176 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynr1 (e s ν : ℝ) : ℝ :=
  90 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 2070 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 7830 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 42030 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 99720 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 51840 * e ^ (4:ℕ) * ν ^ (12:ℕ)
  + 180 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 4860 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 35100 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 56340 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 25920 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 90 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  + 3240 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) + 40500 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 215280 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 477090 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 454680 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) + 155520 * e ^ (2:ℕ) * ν ^ (14:ℕ)
  + 360 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) + 10440 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 89640 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) + 253080 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 277200 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) + 103680 * e * s * ν ^ (14:ℕ)
  - 90 * s ^ (12:ℕ) * ν ^ (4:ℕ) - 2790 * s ^ (10:ℕ) * ν ^ (6:ℕ) - 27270 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 98370 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 125640 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 51840 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynr2 (e s ν : ℝ) : ℝ :=
  52 * e ^ (5:ℕ) * s ^ (9:ℕ) + 2832 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 28788 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 43592 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 328800 * e ^ (5:ℕ) * s * ν ^ (8:ℕ) + 104 * e ^ (4:ℕ) * s ^ (10:ℕ)
  + 6254 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 76476 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 88526 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 421000 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 180000 * e ^ (4:ℕ) * ν ^ (10:ℕ) + 52 * e ^ (3:ℕ) * s ^ (11:ℕ)
  + 3770 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 62256 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 307690 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 396992 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 18240 * e ^ (3:ℕ) * s * ν ^ (10:ℕ) + 184 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 12698 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 186972 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 587074 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 320744 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 37728 * e ^ (2:ℕ) * ν ^ (12:ℕ) - 164 * e * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 2330 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) + 3696 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 83638 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) + 194128 * e * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 245952 * e * s * ν ^ (12:ℕ) - 460 * s ^ (10:ℕ) * ν ^ (4:ℕ) - 7704 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 14244 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 71624 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 208224 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynr3 (e s ν : ℝ) : ℝ :=
  30 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 690 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 2610 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 14010 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 33240 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 17280 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  + 30 * e * s ^ (11:ℕ) * ν ^ (2:ℕ) + 810 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 5850 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) + 9390 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 4320 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 120 * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 3240 * s ^ (8:ℕ) * ν ^ (6:ℕ) + 23400 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 37560 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 17280 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynr4 (e s ν : ℝ) : ℝ :=
  -(52 * e ^ (4:ℕ) * s ^ (9:ℕ)) - 2832 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 28788 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 43592 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 328800 * e ^ (4:ℕ) * s * ν ^ (8:ℕ) - 78 * e ^ (3:ℕ) * s ^ (10:ℕ)
  - 4440 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 56790 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 120876 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 138048 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 206496 * e ^ (3:ℕ) * ν ^ (10:ℕ) - 26 * e ^ (2:ℕ) * s ^ (11:ℕ)
  - 1356 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 27150 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 229880 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 563964 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 230304 * e ^ (2:ℕ) * s * ν ^ (10:ℕ) + 228 * e * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 892 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) - 51732 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 241020 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) - 292016 * e * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 103392 * e * ν ^ (12:ℕ) + 9 * s ^ (11:ℕ) * ν ^ (2:ℕ) + 1387 * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 23427 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 69441 * s ^ (5:ℕ) * ν ^ (8:ℕ) - 4736 * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 181728 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynr5 (e s ν : ℝ) : ℝ :=
  -(30 * e * s ^ (10:ℕ) * ν ^ (2:ℕ)) - 690 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 2610 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) + 14010 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 33240 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 17280 * e * ν ^ (12:ℕ) - 120 * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 3240 * s ^ (7:ℕ) * ν ^ (6:ℕ) - 23400 * s ^ (5:ℕ) * ν ^ (8:ℕ) - 37560 * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 17280 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynr6 (e s ν : ℝ) : ℝ :=
  13 * e ^ (3:ℕ) * s ^ (9:ℕ) + 708 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 7197 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 10898 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 82200 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) + 13 * e ^ (2:ℕ) * s ^ (10:ℕ)
  + 906 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 11409 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 11188 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 82272 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 18144 * e ^ (2:ℕ) * ν ^ (10:ℕ) + 175 * e * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 4434 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) + 31659 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 27496 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) - 64704 * e * s * ν ^ (10:ℕ) - 23 * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 222 * s ^ (8:ℕ) * ν ^ (4:ℕ) + 9573 * s ^ (6:ℕ) * ν ^ (6:ℕ) + 27568 * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 46560 * s ^ (2:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynr7 (e s ν : ℝ) : ℝ :=
  -(26 * e ^ (2:ℕ) * s ^ (9:ℕ)) - 1416 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 14394 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 21796 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 164400 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) - 13 * e * s ^ (10:ℕ) - 905 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 12975 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) - 38551 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 23068 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) + 49536 * e * ν ^ (10:ℕ) + 24 * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 1788 * s ^ (7:ℕ) * ν ^ (4:ℕ) - 36936 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 86772 * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 77952 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3ynr8 (e s ν : ℝ) : ℝ :=
  13 * e * s ^ (9:ℕ) + 708 * e * s ^ (7:ℕ) * ν ^ (2:ℕ) + 7197 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 10898 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 82200 * e * s * ν ^ (8:ℕ) - s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 1566 * s ^ (6:ℕ) * ν ^ (4:ℕ) + 27363 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 59204 * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 31392 * ν ^ (10:ℕ)
/-- Real part of the numerator of `Dm3yn`. -/
def qDm3ynR (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3ynr0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3ynr1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pDm3ynr2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3ynr3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pDm3ynr4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3ynr5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pDm3ynr6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3ynr7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3ynr8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `Dm3yn`. -/
def qDm3ynI (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3yni0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3yni1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pDm3yni2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3yni3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pDm3yni4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3yni5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pDm3yni6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3yni7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3yni8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `Dm3yn`. -/
def qDm3ynD (_w _c e s ν : ℝ) : ℝ := 2160 * ν ^ (6:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) *
    (fS9 s ν) * (fS16 s ν) * (fES e s)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync0 (e s ν : ℝ) :
    (pDm3yni0 e s ν =
      (fS9 s ν) * (fES e s) * pmdm31i0 e s ν + 30 * ν * (fS1 s ν) * (fS16 s ν) * pDm3ynu2i0 e s
          ν) := by
  simp only [fES, fS1, fS16, fS9, pDm3yni0, pDm3ynu2i0, pmdm31i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync1 (e s ν : ℝ) :
    (pDm3yni1 e s ν =
      (fS9 s ν) * (fES e s) * pmdm31i1 e s ν) := by
  simp only [fES, fS9, pDm3yni1, pmdm31i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync2 (e s ν : ℝ) :
    (pDm3yni2 e s ν =
      (fS9 s ν) * (fES e s) * pmdm31i2 e s ν + 30 * ν * (fS1 s ν) * (fS16 s ν) * pDm3ynu2i1 e s
          ν) := by
  simp only [fES, fS1, fS16, fS9, pDm3yni2, pDm3ynu2i1, pmdm31i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync3 (e s ν : ℝ) :
    (pDm3yni3 e s ν =
      (fS9 s ν) * (fES e s) * pmdm31i3 e s ν) := by
  simp only [fES, fS9, pDm3yni3, pmdm31i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync4 (e s ν : ℝ) :
    (pDm3yni4 e s ν =
      (fS9 s ν) * (fES e s) * pmdm31i4 e s ν - (fS9 s ν) * pmdm32i0 e s ν
      + 30 * ν * (fS1 s ν) * (fS16 s ν) * pDm3ynu2i2 e s ν) := by
  simp only [fES, fS1, fS16, fS9, pDm3yni4, pDm3ynu2i2, pmdm31i4, pmdm32i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync5 (e s ν : ℝ) :
    (pDm3yni5 e s ν =
      -((fS9 s ν) * pmdm31i3 e s ν)) := by
  simp only [fS9, pDm3yni5, pmdm31i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync6 (e s ν : ℝ) :
    (pDm3yni6 e s ν =
      (fS9 s ν) * (fES e s) * pmdm31i5 e s ν + 30 * ν * (fS1 s ν) * (fS16 s ν) * pDm3ynu2i3 e s
          ν) := by
  simp only [fES, fS1, fS16, fS9, pDm3yni6, pDm3ynu2i3, pmdm31i5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync7 (e s ν : ℝ) :
    (pDm3yni7 e s ν =
      (fS9 s ν) * (fES e s) * pmdm31i6 e s ν - (fS9 s ν) * pmdm31i5 e s ν
      + 30 * ν * (fS1 s ν) * (fS16 s ν) * pDm3ynu2i4 e s ν) := by
  simp only [fES, fS1, fS16, fS9, pDm3yni7, pDm3ynu2i4, pmdm31i5, pmdm31i6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync8 (e s ν : ℝ) :
    (pDm3yni8 e s ν =
      -((fS9 s ν) * pmdm31i6 e s ν) + 30 * ν * (fS1 s ν) * (fS16 s ν) * pDm3ynu2i5 e s ν) := by
  simp only [fS1, fS16, fS9, pDm3yni8, pDm3ynu2i5, pmdm31i6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync9 (e s ν : ℝ) :
    (pDm3ynr0 e s ν =
      (fS9 s ν) * (fES e s) * pmdm31r0 e s ν + 30 * ν * (fS1 s ν) * (fS16 s ν) * pDm3ynu2r0 e s
          ν) := by
  simp only [fES, fS1, fS16, fS9, pDm3ynr0, pDm3ynu2r0, pmdm31r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync10 (e s ν : ℝ) :
    (pDm3ynr1 e s ν =
      (fS9 s ν) * (fES e s) * pmdm31r1 e s ν) := by
  simp only [fES, fS9, pDm3ynr1, pmdm31r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync11 (e s ν : ℝ) :
    (pDm3ynr2 e s ν =
      (fS9 s ν) * (fES e s) * pmdm31r2 e s ν + 30 * ν * (fS1 s ν) * (fS16 s ν) * pDm3ynu2r1 e s
          ν) := by
  simp only [fES, fS1, fS16, fS9, pDm3ynr2, pDm3ynu2r1, pmdm31r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync12 (e s ν : ℝ) :
    (pDm3ynr3 e s ν =
      (fS9 s ν) * (fES e s) * pmdm31r3 e s ν) := by
  simp only [fES, fS9, pDm3ynr3, pmdm31r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync13 (e s ν : ℝ) :
    (pDm3ynr4 e s ν =
      (fS9 s ν) * (fES e s) * pmdm31r4 e s ν - (fS9 s ν) * pmdm32r0 e s ν
      + 30 * ν * (fS1 s ν) * (fS16 s ν) * pDm3ynu2r2 e s ν) := by
  simp only [fES, fS1, fS16, fS9, pDm3ynr4, pDm3ynu2r2, pmdm31r4, pmdm32r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync14 (e s ν : ℝ) :
    (pDm3ynr5 e s ν =
      -((fS9 s ν) * pmdm31r3 e s ν)) := by
  simp only [fS9, pDm3ynr5, pmdm31r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync15 (e s ν : ℝ) :
    (pDm3ynr6 e s ν =
      (fS9 s ν) * (fES e s) * pmdm31r5 e s ν + 30 * ν * (fS1 s ν) * (fS16 s ν) * pDm3ynu2r3 e s
          ν) := by
  simp only [fES, fS1, fS16, fS9, pDm3ynr6, pDm3ynu2r3, pmdm31r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync16 (e s ν : ℝ) :
    (pDm3ynr7 e s ν =
      (fS9 s ν) * (fES e s) * pmdm31r6 e s ν - (fS9 s ν) * pmdm31r5 e s ν
      + 30 * ν * (fS1 s ν) * (fS16 s ν) * pDm3ynu2r4 e s ν) := by
  simp only [fES, fS1, fS16, fS9, pDm3ynr7, pDm3ynu2r4, pmdm31r5, pmdm31r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem iDm3ync17 (e s ν : ℝ) :
    (pDm3ynr8 e s ν =
      -((fS9 s ν) * pmdm31r6 e s ν) + 30 * ν * (fS1 s ν) * (fS16 s ν) * pDm3ynu2r5 e s ν) := by
  simp only [fS1, fS16, fS9, pDm3ynr8, pDm3ynu2r5, pmdm31r6]; ring
/-- The real part of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem aDm3ynr (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3ynR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      (fS9 s ν) * (fES e s) * qDm3yn_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + (fS9 s ν) * qDm3yn_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 30 * ν * (fS1 s ν) * (fS16 s ν) * qDm3yn_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3ync9_0 := iDm3ync9 e s ν
  have hiDm3ync10_0 := iDm3ync10 e s ν
  have hiDm3ync11_0 := iDm3ync11 e s ν
  have hiDm3ync12_0 := iDm3ync12 e s ν
  have hiDm3ync13_0 := iDm3ync13 e s ν
  have hiDm3ync14_0 := iDm3ync14 e s ν
  have hiDm3ync15_0 := iDm3ync15 e s ν
  have hiDm3ync16_0 := iDm3ync16 e s ν
  have hiDm3ync17_0 := iDm3ync17 e s ν
  simp only [qDm3ynR, qDm3yn_0R, qDm3yn_1R, qDm3yn_2R]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ync9_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hiDm3ync10_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3ync11_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hiDm3ync12_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3ync13_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hiDm3ync14_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ync15_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3ync16_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ync17_0
/-- The imaginary part of the step `Dm3yn`. -/
@[tmio M, powerlib_domain] private theorem aDm3yni (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3ynI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      (fS9 s ν) * (fES e s) * qDm3yn_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + (fS9 s ν) * qDm3yn_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 30 * ν * (fS1 s ν) * (fS16 s ν) * qDm3yn_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hiDm3ync0_0 := iDm3ync0 e s ν
  have hiDm3ync1_0 := iDm3ync1 e s ν
  have hiDm3ync2_0 := iDm3ync2 e s ν
  have hiDm3ync3_0 := iDm3ync3 e s ν
  have hiDm3ync4_0 := iDm3ync4 e s ν
  have hiDm3ync5_0 := iDm3ync5 e s ν
  have hiDm3ync6_0 := iDm3ync6 e s ν
  have hiDm3ync7_0 := iDm3ync7 e s ν
  have hiDm3ync8_0 := iDm3ync8 e s ν
  simp only [qDm3ynI, qDm3yn_0I, qDm3yn_1I, qDm3yn_2I]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ync0_0 + w ^ (2:ℕ) * c * β₂ * V ^
      (2:ℕ) * hiDm3ync1_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hiDm3ync2_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hiDm3ync3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hiDm3ync4_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hiDm3ync5_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ync6_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hiDm3ync7_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hiDm3ync8_0
/-- The closed form of the step `Dm3yn` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gDm3yn (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_Dm3yn_0
    x_Dm3yn_1 x_Dm3yn_2 : ℂ) (hX : X = (1:ℂ) * x_Dm3yn_0 + (1:ℂ) * x_Dm3yn_1 + (1:ℂ) * x_Dm3yn_2)
    (h_Dm3yn_0 : x_Dm3yn_0 * ((qDm3yn_0D w c e s ν : ℝ) : ℂ) = ((qDm3yn_0R w c e s ν α β γ α₂ β₂ γ₂
    α₃ k V : ℝ) : ℂ) + ((qDm3yn_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_Dm3yn_1 :
    x_Dm3yn_1 * ((qDm3yn_1D w c e s ν : ℝ) : ℂ) = ((qDm3yn_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) + ((qDm3yn_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_Dm3yn_2 : x_Dm3yn_2 *
    ((qDm3yn_2D w c e s ν : ℝ) : ℂ) = ((qDm3yn_2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qDm3yn_2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qDm3ynD w c e s ν : ℝ) : ℂ) = ((qDm3ynR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qDm3ynI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (aDm3ynr w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (aDm3yni w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qDm3ynD w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * (fS9 s ν) * (fES e s) * qDm3yn_0D
      w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3ynD, qDm3yn_0D]; ring)
  push_cast at hD0
  have hD1 : ((qDm3ynD w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * (fS9 s ν) * qDm3yn_1D w c e s ν :
      ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3ynD, qDm3yn_1D]; ring)
  push_cast at hD1
  have hD2 : ((qDm3ynD w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((30:ℝ) * ν * (fS1 s ν) * (fS16 s ν) *
      qDm3yn_2D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm3ynD, qDm3yn_2D]; ring)
  push_cast at hD2
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_Dm3yn_0) * hD0 + ((1:ℂ) * ((fS9 s ν : ℝ) : ℂ) * ((fES e s : ℝ) :
      ℂ)) * h_Dm3yn_0 + ((1:ℂ) * x_Dm3yn_1) * hD1 + ((1:ℂ) * ((fS9 s ν : ℝ) : ℂ)) * h_Dm3yn_1 +
      ((1:ℂ) * x_Dm3yn_2) * hD2 + ((30:ℂ) * ((ν : ℝ) : ℂ) * ((fS1 s ν : ℝ) : ℂ) * ((fS16 s ν : ℝ) :
      ℂ)) * h_Dm3yn_2 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yi0 (e s ν : ℝ) : ℝ :=
  152 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν + 14760 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 195816 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 106040 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 1111968 * e ^ (7:ℕ) * s * ν ^ (9:ℕ) + 280 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν
  + 38808 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 597480 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 1271464 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 1186560 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 862272 * e ^ (6:ℕ) * ν ^ (11:ℕ) - 72 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν
  + 25436 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 537804 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 2527428 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 3612668 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 1338336 * e ^ (5:ℕ) * s * ν ^ (11:ℕ) - 376 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν
  - 7904 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 33672 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 1391168 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 5122624 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 4221936 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 1226880 * e ^ (4:ℕ) * ν ^ (13:ℕ)
  - 176 * e ^ (3:ℕ) * s ^ (13:ℕ) * ν - 10590 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ)
  - 135450 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) - 261530 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 336018 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) + 491520 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  + 1315008 * e ^ (3:ℕ) * s * ν ^ (13:ℕ) - 1204 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  - 34032 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) - 338640 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 1273936 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) - 1767468 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 317232 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) + 222912 * e ^ (2:ℕ) * ν ^ (15:ℕ)
  + 94 * e * s ^ (13:ℕ) * ν ^ (3:ℕ) - 1068 * e * s ^ (11:ℕ) * ν ^ (5:ℕ)
  - 45444 * e * s ^ (9:ℕ) * ν ^ (7:ℕ) - 162224 * e * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 438234 * e * s ^ (5:ℕ) * ν ^ (11:ℕ) - 1351908 * e * s ^ (3:ℕ) * ν ^ (13:ℕ)
  - 513216 * e * s * ν ^ (15:ℕ) - 18 * s ^ (12:ℕ) * ν ^ (5:ℕ) + 2502 * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 12366 * s ^ (8:ℕ) * ν ^ (9:ℕ) - 200574 * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 946548 * s ^ (4:ℕ) * ν ^ (13:ℕ) - 736128 * s ^ (2:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yi1 (e s ν : ℝ) : ℝ :=
  630 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 15930 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 93690 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 13410 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 247320 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 155520 * e ^ (4:ℕ) * ν ^ (13:ℕ)
  + 1080 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 29880 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 230040 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 478440 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 380880 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 103680 * e ^ (3:ℕ) * s * ν ^ (13:ℕ)
  + 270 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) + 10080 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 131220 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) + 716040 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 1543950 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) + 1415880 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 466560 * e ^ (2:ℕ) * ν ^ (15:ℕ) - 180 * e * s ^ (13:ℕ) * ν ^ (3:ℕ)
  - 4320 * e * s ^ (11:ℕ) * ν ^ (5:ℕ) - 19080 * e * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 87840 * e * s ^ (7:ℕ) * ν ^ (9:ℕ) + 423900 * e * s ^ (5:ℕ) * ν ^ (11:ℕ)
  + 528480 * e * s ^ (3:ℕ) * ν ^ (13:ℕ) + 207360 * e * s * ν ^ (15:ℕ)
  - 450 * s ^ (12:ℕ) * ν ^ (5:ℕ) - 13950 * s ^ (10:ℕ) * ν ^ (7:ℕ) - 136350 * s ^ (8:ℕ) * ν ^ (9:ℕ)
  - 491850 * s ^ (6:ℕ) * ν ^ (11:ℕ) - 628200 * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 259200 * s ^ (2:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yi2 (e s ν : ℝ) : ℝ :=
  152 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν + 14760 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 195816 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 106040 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 1111968 * e ^ (5:ℕ) * s * ν ^ (9:ℕ) + 144 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν
  + 27000 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 426672 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 898200 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 1078416 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 540000 * e ^ (4:ℕ) * ν ^ (11:ℕ) - 168 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν
  + 7808 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 224496 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 1290624 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 1818872 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 226368 * e ^ (3:ℕ) * s * ν ^ (11:ℕ) - 160 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν
  - 5844 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) - 29436 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 459428 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 2013612 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 1125216 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 113184 * e ^ (2:ℕ) * ν ^ (13:ℕ)
  - 1356 * e * s ^ (11:ℕ) * ν ^ (3:ℕ) - 24636 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 82188 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) + 82092 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 439944 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) + 817344 * e * s * ν ^ (13:ℕ)
  + 56 * s ^ (12:ℕ) * ν ^ (3:ℕ) - 1560 * s ^ (10:ℕ) * ν ^ (5:ℕ) - 43152 * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 146200 * s ^ (6:ℕ) * ν ^ (9:ℕ) + 81096 * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 704160 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yi3 (e s ν : ℝ) : ℝ :=
  210 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 5310 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 31230 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 4470 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 82440 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 51840 * e ^ (2:ℕ) * ν ^ (13:ℕ)
  + 180 * e * s ^ (11:ℕ) * ν ^ (3:ℕ) + 4980 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 38340 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) + 79740 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 63480 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) + 17280 * e * s * ν ^ (13:ℕ) - 30 * s ^ (12:ℕ) * ν ^ (3:ℕ)
  - 330 * s ^ (10:ℕ) * ν ^ (5:ℕ) + 7110 * s ^ (8:ℕ) * ν ^ (7:ℕ) + 84210 * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 145920 * s ^ (4:ℕ) * ν ^ (11:ℕ) + 69120 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yi4 (e s ν : ℝ) : ℝ :=
  -(152 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν) - 14760 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 195816 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 106040 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 1111968 * e ^ (4:ℕ) * s * ν ^ (9:ℕ) - 114 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν
  - 17982 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 293742 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 821706 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 73656 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 619488 * e ^ (3:ℕ) * ν ^ (11:ℕ) + 73 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν
  + 575 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 46821 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 738755 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 2121352 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 911520 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 35 * e * s ^ (12:ℕ) * ν
  + 3495 * e * s ^ (10:ℕ) * ν ^ (3:ℕ) + 45759 * e * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 8035 * e * s ^ (6:ℕ) * ν ^ (7:ℕ) - 579318 * e * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 839160 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) - 310176 * e * ν ^ (13:ℕ) - 128 * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 3468 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 106116 * s ^ (7:ℕ) * ν ^ (7:ℕ) + 388804 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 223212 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 581472 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yi5 (e s ν : ℝ) : ℝ :=
  -(210 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)) - 5310 * e * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 31230 * e * s ^ (6:ℕ) * ν ^ (7:ℕ) + 4470 * e * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 82440 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 51840 * e * ν ^ (13:ℕ) + 30 * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 330 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 7110 * s ^ (7:ℕ) * ν ^ (7:ℕ) - 84210 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 145920 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 69120 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yi6 (e s ν : ℝ) : ℝ :=
  38 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν + 3690 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 48954 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 26510 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 277992 * e ^ (3:ℕ) * s * ν ^ (9:ℕ) + 2 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν
  + 3798 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 63966 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 131234 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 242568 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 54432 * e ^ (2:ℕ) * ν ^ (11:ℕ) - 36 * e * s ^ (11:ℕ) * ν - 160 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 13032 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) + 138720 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 177404 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) - 207360 * e * s * ν ^ (11:ℕ)
  - 268 * s ^ (10:ℕ) * ν ^ (3:ℕ) - 1980 * s ^ (8:ℕ) * ν ^ (5:ℕ) + 33996 * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 141980 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 152928 * s ^ (2:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yi7 (e s ν : ℝ) : ℝ :=
  -(76 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν) - 7380 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 97908 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 53020 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 555984 * e ^ (2:ℕ) * s * ν ^ (9:ℕ) + 11 * e * s ^ (10:ℕ) * ν
  - 3087 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) - 61467 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 224221 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) - 17244 * e * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 148608 * e * ν ^ (11:ℕ) + 13 * s ^ (11:ℕ) * ν + 979 * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 4479 * s ^ (7:ℕ) * ν ^ (5:ℕ) - 126983 * s ^ (5:ℕ) * ν ^ (7:ℕ) - 401792 * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 247104 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yi8 (e s ν : ℝ) : ℝ :=
  38 * e * s ^ (9:ℕ) * ν + 3690 * e * s ^ (7:ℕ) * ν ^ (3:ℕ) + 48954 * e * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 26510 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 277992 * e * s * ν ^ (9:ℕ) - 13 * s ^ (10:ℕ) * ν
  - 711 * s ^ (8:ℕ) * ν ^ (3:ℕ) - 2499 * s ^ (6:ℕ) * ν ^ (5:ℕ) + 92987 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 259812 * s ^ (2:ℕ) * ν ^ (9:ℕ) - 94176 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yr0 (e s ν : ℝ) : ℝ :=
  52 * e ^ (7:ℕ) * s ^ (10:ℕ) + 2844 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 9996 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 371948 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 1039248 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 376704 * e ^ (7:ℕ) * ν ^ (10:ℕ)
  + 156 * e ^ (6:ℕ) * s ^ (11:ℕ) + 9448 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 70848 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 694296 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 3136604 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 1343952 * e ^ (6:ℕ) * s * ν ^ (10:ℕ)
  + 156 * e ^ (5:ℕ) * s ^ (12:ℕ) + 10897 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 145107 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 221391 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 1421987 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 3179988 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 1411776 * e ^ (5:ℕ) * ν ^ (12:ℕ) + 52 * e ^ (4:ℕ) * s ^ (13:ℕ)
  + 4599 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 114205 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 1037137 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 2580099 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 849964 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 25056 * e ^ (4:ℕ) * s * ν ^ (12:ℕ)
  + 79 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 25767 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 482847 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 2068861 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 3431214 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 3582072 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 466560 * e ^ (3:ℕ) * ν ^ (14:ℕ) - 227 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  - 5061 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) - 23925 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 172237 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 1284036 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 2437524 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 1085616 * e ^ (2:ℕ) * s * ν ^ (14:ℕ)
  - 887 * e * s ^ (12:ℕ) * ν ^ (4:ℕ) - 13428 * e * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 5286 * e * s ^ (8:ℕ) * ν ^ (8:ℕ) - 9584 * e * s ^ (6:ℕ) * ν ^ (10:ℕ)
  - 190827 * e * s ^ (4:ℕ) * ν ^ (12:ℕ) + 733212 * e * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 388800 * e * ν ^ (16:ℕ) - 9 * s ^ (13:ℕ) * ν ^ (4:ℕ) - 54 * s ^ (11:ℕ) * ν ^ (6:ℕ)
  - 13392 * s ^ (9:ℕ) * ν ^ (8:ℕ) - 171702 * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 432999 * s ^ (5:ℕ) * ν ^ (12:ℕ) + 114156 * s ^ (3:ℕ) * ν ^ (14:ℕ) + 388800 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yr1 (e s ν : ℝ) : ℝ :=
  90 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 990 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 21330 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 252630 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 437760 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 207360 * e ^ (4:ℕ) * s * ν ^ (12:ℕ)
  + 180 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) + 3240 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 10800 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 317880 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 902340 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 909360 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 311040 * e ^ (3:ℕ) * ν ^ (14:ℕ) + 90 * e ^ (2:ℕ) * s ^ (13:ℕ) * ν ^ (2:ℕ)
  + 3240 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ) + 39420 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 186120 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 266490 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 116640 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 900 * e * s ^ (12:ℕ) * ν ^ (4:ℕ)
  + 26640 * e * s ^ (10:ℕ) * ν ^ (6:ℕ) + 240840 * e * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 796320 * e * s ^ (6:ℕ) * ν ^ (10:ℕ) + 1283220 * e * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 1013040 * e * s ^ (2:ℕ) * ν ^ (14:ℕ) + 311040 * e * ν ^ (16:ℕ) - 90 * s ^ (13:ℕ) * ν ^ (4:ℕ)
  - 2250 * s ^ (11:ℕ) * ν ^ (6:ℕ) - 10530 * s ^ (9:ℕ) * ν ^ (8:ℕ) + 65250 * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 464580 * s ^ (5:ℕ) * ν ^ (12:ℕ) + 702000 * s ^ (3:ℕ) * ν ^ (14:ℕ) + 311040 * s * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yr2 (e s ν : ℝ) : ℝ :=
  52 * e ^ (5:ℕ) * s ^ (10:ℕ) + 2844 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 9996 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 371948 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 1039248 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 376704 * e ^ (5:ℕ) * ν ^ (10:ℕ)
  + 104 * e ^ (4:ℕ) * s ^ (11:ℕ) + 6758 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 51762 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 503206 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 2318866 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 733752 * e ^ (4:ℕ) * s * ν ^ (10:ℕ)
  + 52 * e ^ (3:ℕ) * s ^ (12:ℕ) + 4742 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 72762 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 194506 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 705670 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 1865448 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 514944 * e ^ (3:ℕ) * ν ^ (12:ℕ) + 664 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 31886 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 389562 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 891538 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 436426 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 451224 * e ^ (2:ℕ) * s * ν ^ (12:ℕ) - 164 * e * s ^ (12:ℕ) * ν ^ (2:ℕ)
  + 262 * e * s ^ (10:ℕ) * ν ^ (4:ℕ) + 56634 * e * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 363466 * e * s ^ (6:ℕ) * ν ^ (8:ℕ) + 700594 * e * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 673272 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) - 238464 * e * ν ^ (14:ℕ) - 628 * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 7164 * s ^ (9:ℕ) * ν ^ (6:ℕ) + 45876 * s ^ (7:ℕ) * ν ^ (8:ℕ) + 382028 * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 609552 * s ^ (3:ℕ) * ν ^ (12:ℕ) - 238464 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yr3 (e s ν : ℝ) : ℝ :=
  30 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) + 330 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 7110 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 84210 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 145920 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 69120 * e ^ (2:ℕ) * s * ν ^ (12:ℕ)
  + 30 * e * s ^ (12:ℕ) * ν ^ (2:ℕ) + 540 * e * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 1800 * e * s ^ (8:ℕ) * ν ^ (6:ℕ) - 52980 * e * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 150390 * e * s ^ (4:ℕ) * ν ^ (10:ℕ) - 151560 * e * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 51840 * e * ν ^ (14:ℕ) + 210 * s ^ (11:ℕ) * ν ^ (4:ℕ) + 5310 * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 31230 * s ^ (7:ℕ) * ν ^ (8:ℕ) - 4470 * s ^ (5:ℕ) * ν ^ (10:ℕ) - 82440 * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 51840 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yr4 (e s ν : ℝ) : ℝ :=
  -(52 * e ^ (4:ℕ) * s ^ (10:ℕ)) - 2844 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 9996 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 371948 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 1039248 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 376704 * e ^ (4:ℕ) * ν ^ (10:ℕ)
  - 78 * e ^ (3:ℕ) * s ^ (11:ℕ) - 4800 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 42804 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 249240 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 1515282 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 1227960 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  - 26 * e ^ (2:ℕ) * s ^ (12:ℕ) - 1809 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 41079 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 333767 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 416619 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 1058076 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 661824 * e ^ (2:ℕ) * ν ^ (12:ℕ) + 123 * e * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 7541 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) - 180981 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 682503 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) - 723242 * e * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 214056 * e * s * ν ^ (12:ℕ) + 9 * s ^ (12:ℕ) * ν ^ (2:ℕ) + 1852 * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 25506 * s ^ (8:ℕ) * ν ^ (6:ℕ) - 38064 * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 546179 * s ^ (4:ℕ) * ν ^ (10:ℕ) - 893988 * s ^ (2:ℕ) * ν ^ (12:ℕ) + 108864 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yr5 (e s ν : ℝ) : ℝ :=
  -(30 * e * s ^ (11:ℕ) * ν ^ (2:ℕ)) - 330 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 7110 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) + 84210 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 145920 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 69120 * e * s * ν ^ (12:ℕ)
  - 210 * s ^ (10:ℕ) * ν ^ (4:ℕ) - 5310 * s ^ (8:ℕ) * ν ^ (6:ℕ) - 31230 * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 4470 * s ^ (4:ℕ) * ν ^ (10:ℕ) + 82440 * s ^ (2:ℕ) * ν ^ (12:ℕ) + 51840 * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yr6 (e s ν : ℝ) : ℝ :=
  13 * e ^ (3:ℕ) * s ^ (10:ℕ) + 711 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 2499 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 92987 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 259812 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 94176 * e ^ (3:ℕ) * ν ^ (10:ℕ)
  + 13 * e ^ (2:ℕ) * s ^ (11:ℕ) + 1017 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 8169 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 78029 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 375282 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 30888 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 283 * e * s ^ (10:ℕ) * ν ^ (2:ℕ) + 6489 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 32469 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) - 103733 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 349452 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 39744 * e * ν ^ (12:ℕ) - 23 * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 819 * s ^ (9:ℕ) * ν ^ (4:ℕ) + 17511 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 11737 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 224388 * s ^ (3:ℕ) * ν ^ (10:ℕ) + 39744 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yr7 (e s ν : ℝ) : ℝ :=
  -(26 * e ^ (2:ℕ) * s ^ (10:ℕ)) - 1422 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 4998 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 185974 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 519624 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 188352 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  - 13 * e * s ^ (11:ℕ) - 1055 * e * s ^ (9:ℕ) * ν ^ (2:ℕ) - 11859 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 29075 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) + 348772 * e * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 308880 * e * s * ν ^ (10:ℕ) - 15 * s ^ (10:ℕ) * ν ^ (2:ℕ) - 4509 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 66465 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 38247 * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 502380 * s ^ (2:ℕ) * ν ^ (10:ℕ) - 39744 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pDm3yr8 (e s ν : ℝ) : ℝ :=
  13 * e * s ^ (10:ℕ) + 711 * e * s ^ (8:ℕ) * ν ^ (2:ℕ) + 2499 * e * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 92987 * e * s ^ (4:ℕ) * ν ^ (6:ℕ) - 259812 * e * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 94176 * e * ν ^ (10:ℕ) + 38 * s ^ (9:ℕ) * ν ^ (2:ℕ) + 3690 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 48954 * s ^ (5:ℕ) * ν ^ (6:ℕ) + 26510 * s ^ (3:ℕ) * ν ^ (8:ℕ) - 277992 * s * ν ^ (10:ℕ)
/-- Real part of the numerator of `Dm3y`. -/
def qDm3yR (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3yr0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3yr1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pDm3yr2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3yr3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pDm3yr4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3yr5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pDm3yr6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3yr7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3yr8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `Dm3y`. -/
def qDm3yI (w c e s ν α β γ α₂ β₂ γ₂ _α₃ _k V : ℝ) : ℝ :=
  pDm3yi0 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3yi1 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pDm3yi2 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pDm3yi3 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pDm3yi4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pDm3yi5 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pDm3yi6 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pDm3yi7 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pDm3yi8 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `Dm3y`. -/
def qDm3yD (_w _c e s ν : ℝ) : ℝ := 2160 * ν ^ (6:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ) * (fS9
    s ν) ^ (2:ℕ) * (fS16 s ν) * (fES e s)
/-- Coefficient identities of the step `Dm3y`. -/
@[tmio M, powerlib_domain] private theorem iDm3yr (e s ν : ℝ) :
    (pDm3yr0 e s ν = s * pDm3ynr0 e s ν - 3 * ν * pDm3yni0 e s ν) ∧
    (pDm3yr1 e s ν = s * pDm3ynr1 e s ν - 3 * ν * pDm3yni1 e s ν) ∧
    (pDm3yr2 e s ν = s * pDm3ynr2 e s ν - 3 * ν * pDm3yni2 e s ν) ∧
    (pDm3yr3 e s ν = s * pDm3ynr3 e s ν - 3 * ν * pDm3yni3 e s ν) ∧
    (pDm3yr4 e s ν = s * pDm3ynr4 e s ν - 3 * ν * pDm3yni4 e s ν) ∧
    (pDm3yr5 e s ν = s * pDm3ynr5 e s ν - 3 * ν * pDm3yni5 e s ν) ∧
    (pDm3yr6 e s ν = s * pDm3ynr6 e s ν - 3 * ν * pDm3yni6 e s ν) ∧
    (pDm3yr7 e s ν = s * pDm3ynr7 e s ν - 3 * ν * pDm3yni7 e s ν) ∧
    (pDm3yr8 e s ν = s * pDm3ynr8 e s ν - 3 * ν * pDm3yni8 e s ν) :=
  ⟨by simp only [pDm3yni0, pDm3ynr0, pDm3yr0]; ring,
   by simp only [pDm3yni1, pDm3ynr1, pDm3yr1]; ring,
   by simp only [pDm3yni2, pDm3ynr2, pDm3yr2]; ring,
   by simp only [pDm3yni3, pDm3ynr3, pDm3yr3]; ring,
   by simp only [pDm3yni4, pDm3ynr4, pDm3yr4]; ring,
   by simp only [pDm3yni5, pDm3ynr5, pDm3yr5]; ring,
   by simp only [pDm3yni6, pDm3ynr6, pDm3yr6]; ring,
   by simp only [pDm3yni7, pDm3ynr7, pDm3yr7]; ring,
   by simp only [pDm3yni8, pDm3ynr8, pDm3yr8]; ring⟩
/-- The real part of the step `Dm3y`. -/
@[tmio M, powerlib_domain] private theorem aDm3yr (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V = s * qDm3ynR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V + (-3:ℝ) *
        ν * qDm3ynI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := iDm3yr e s ν
  simp only [qDm3yR, qDm3ynR, qDm3ynI]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * h0 + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * h1 +
      w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * h2 + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * h3 + w ^
      (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * h4 + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * h5 + w
      ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * h6 + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
      * h7 + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * h8
/-- Coefficient identities of the step `Dm3y`. -/
@[tmio M, powerlib_domain] private theorem iDm3yi (e s ν : ℝ) :
    (pDm3yi0 e s ν = s * pDm3yni0 e s ν + 3 * ν * pDm3ynr0 e s ν) ∧
    (pDm3yi1 e s ν = s * pDm3yni1 e s ν + 3 * ν * pDm3ynr1 e s ν) ∧
    (pDm3yi2 e s ν = s * pDm3yni2 e s ν + 3 * ν * pDm3ynr2 e s ν) ∧
    (pDm3yi3 e s ν = s * pDm3yni3 e s ν + 3 * ν * pDm3ynr3 e s ν) ∧
    (pDm3yi4 e s ν = s * pDm3yni4 e s ν + 3 * ν * pDm3ynr4 e s ν) ∧
    (pDm3yi5 e s ν = s * pDm3yni5 e s ν + 3 * ν * pDm3ynr5 e s ν) ∧
    (pDm3yi6 e s ν = s * pDm3yni6 e s ν + 3 * ν * pDm3ynr6 e s ν) ∧
    (pDm3yi7 e s ν = s * pDm3yni7 e s ν + 3 * ν * pDm3ynr7 e s ν) ∧
    (pDm3yi8 e s ν = s * pDm3yni8 e s ν + 3 * ν * pDm3ynr8 e s ν) :=
  ⟨by simp only [pDm3yi0, pDm3yni0, pDm3ynr0]; ring,
   by simp only [pDm3yi1, pDm3yni1, pDm3ynr1]; ring,
   by simp only [pDm3yi2, pDm3yni2, pDm3ynr2]; ring,
   by simp only [pDm3yi3, pDm3yni3, pDm3ynr3]; ring,
   by simp only [pDm3yi4, pDm3yni4, pDm3ynr4]; ring,
   by simp only [pDm3yi5, pDm3yni5, pDm3ynr5]; ring,
   by simp only [pDm3yi6, pDm3yni6, pDm3ynr6]; ring,
   by simp only [pDm3yi7, pDm3yni7, pDm3ynr7]; ring,
   by simp only [pDm3yi8, pDm3yni8, pDm3ynr8]; ring⟩
/-- The imaginary part of the step `Dm3y`. -/
@[tmio M, powerlib_domain] private theorem aDm3yi (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qDm3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V = s * qDm3ynI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V - (-3:ℝ) *
        ν * qDm3ynR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := iDm3yi e s ν
  simp only [qDm3yI, qDm3ynR, qDm3ynI]
  linear_combination w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * h0 + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * h1 +
      w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * h2 + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * h3 + w ^
      (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * h4 + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * h5 + w
      ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * h6 + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
      * h7 + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * h8
/-- The closed form of the step `Dm3y` (a harmonic solve) of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gDm3y (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_Dm3yn : ℂ) (hX : X = x_Dm3yn / (I * (((-3:ℝ) * ν : ℝ) : ℂ) + (s : ℂ))) (h_Dm3yn : x_Dm3yn *
    ((qDm3ynD w c e s ν : ℝ) : ℂ) = ((qDm3ynR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm3ynI
    w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qDm3yD w c e s ν : ℝ) : ℂ) = ((qDm3yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qDm3yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have h := divS_rep x_Dm3yn ((-3:ℝ) * ν) s (qDm3ynD w c e s ν) (qDm3ynR w c e s ν α β γ α₂ β₂ γ₂
      α₃ k V) (qDm3ynI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V) (mul_ne_zero (by norm_num) hν) h_Dm3yn
  have hD : ((qDm3yD w c e s ν : ℝ) : ℂ) = (((s ^ 2 + ((-3:ℝ) * ν) ^ 2) * qDm3ynD w c e s ν : ℝ) :
      ℂ) := by
    simp only [qDm3yD, qDm3ynD, fS9]; push_cast; ring
  rw [hX, hD, aDm3yr, aDm3yi]; exact h
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0i0 (e s ν : ℝ) : ℝ :=
  144 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) + 2016 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 7056 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) + 5184 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 144 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ) + 2016 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 7056 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ) + 5184 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 144 * e * s ^ (8:ℕ) * ν ^ (9:ℕ) + 2016 * e * s ^ (6:ℕ) * ν ^ (11:ℕ)
  + 7056 * e * s ^ (4:ℕ) * ν ^ (13:ℕ) + 5184 * e * s ^ (2:ℕ) * ν ^ (15:ℕ)
  + 144 * s ^ (9:ℕ) * ν ^ (9:ℕ) + 2016 * s ^ (7:ℕ) * ν ^ (11:ℕ) + 7056 * s ^ (5:ℕ) * ν ^ (13:ℕ)
  + 5184 * s ^ (3:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0i1 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν) - 272 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 1048 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 288 * e ^ (7:ℕ) * ν ^ (7:ℕ)
  - 60 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν - 716 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 2852 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 660 * e ^ (6:ℕ) * s * ν ^ (7:ℕ)
  - 48 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν - 614 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 2428 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 1002 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 432 * e ^ (5:ℕ) * ν ^ (9:ℕ) - 12 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  - 223 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 1027 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 1079 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 231 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  - 72 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 450 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 132 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 2302 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 1152 * e ^ (3:ℕ) * ν ^ (11:ℕ) - 19 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 73 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) + 369 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 3841 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 1242 * e ^ (2:ℕ) * s * ν ^ (11:ℕ)
  - 24 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 140 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 2288 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) + 252 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 432 * e * ν ^ (13:ℕ)
  - 7 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 90 * s ^ (7:ℕ) * ν ^ (7:ℕ) + 680 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 90 * s ^ (3:ℕ) * ν ^ (11:ℕ) + 351 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0i2 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)) - 264 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 456 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 216 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  - 32 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 352 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 608 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 288 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 8 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 64 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 112 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 384 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 216 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) - 32 * e * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 352 * e * s ^ (6:ℕ) * ν ^ (7:ℕ) - 608 * e * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 288 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) - 8 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 40 * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 376 * s ^ (5:ℕ) * ν ^ (9:ℕ) + 840 * s ^ (3:ℕ) * ν ^ (11:ℕ) + 432 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0i3 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν) - 272 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 1048 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 288 * e ^ (5:ℕ) * ν ^ (7:ℕ)
  - 28 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν - 340 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 1684 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 348 * e ^ (4:ℕ) * s * ν ^ (7:ℕ)
  - 4 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν - 80 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 684 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 232 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 72 * e ^ (3:ℕ) * ν ^ (9:ℕ) - 58 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 578 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 1142 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 366 * e ^ (2:ℕ) * s * ν ^ (9:ℕ) - 4 * e * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 56 * e * s ^ (6:ℕ) * ν ^ (5:ℕ) - 412 * e * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 1280 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 360 * e * ν ^ (11:ℕ) - 30 * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 238 * s ^ (5:ℕ) * ν ^ (7:ℕ) + 542 * s ^ (3:ℕ) * ν ^ (9:ℕ) - 18 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0i4 (e s ν : ℝ) : ℝ :=
  -(8 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)) - 88 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 152 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 72 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  - 8 * s ^ (7:ℕ) * ν ^ (5:ℕ) - 88 * s ^ (5:ℕ) * ν ^ (7:ℕ) - 152 * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 72 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0i5 (e s ν : ℝ) : ℝ :=
  24 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν + 272 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 1048 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 288 * e ^ (4:ℕ) * ν ^ (7:ℕ)
  + 16 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν + 168 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 928 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 264 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  - 8 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν - 140 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 440 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 780 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 216 * e ^ (2:ℕ) * ν ^ (9:ℕ) + 64 * e * s ^ (7:ℕ) * ν ^ (3:ℕ) + 648 * e * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 1552 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) + 456 * e * s * ν ^ (9:ℕ) + 24 * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 268 * s ^ (6:ℕ) * ν ^ (5:ℕ) + 824 * s ^ (4:ℕ) * ν ^ (7:ℕ) - 116 * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 72 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0i7 (e s ν : ℝ) : ℝ :=
  -(6 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν) - 68 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 262 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 72 * e ^ (3:ℕ) * ν ^ (7:ℕ)
  + e ^ (2:ℕ) * s ^ (7:ℕ) * ν + 9 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 129 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 9 * e ^ (2:ℕ) * s * ν ^ (7:ℕ)
  - 6 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) - 68 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 262 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) - 72 * e * ν ^ (9:ℕ) + s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 9 * s ^ (5:ℕ) * ν ^ (5:ℕ) - 129 * s ^ (3:ℕ) * ν ^ (7:ℕ) - 9 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0i8 (e s ν : ℝ) : ℝ :=
  12 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν + 136 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 524 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 144 * e ^ (2:ℕ) * ν ^ (7:ℕ) - 8 * e * s ^ (7:ℕ) * ν
  - 104 * e * s ^ (5:ℕ) * ν ^ (3:ℕ) - 120 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) - 24 * e * s * ν ^ (7:ℕ)
  - 12 * s ^ (6:ℕ) * ν ^ (3:ℕ) - 48 * s ^ (4:ℕ) * ν ^ (5:ℕ) + 292 * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 72 * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0i9 (e s ν : ℝ) : ℝ :=
  -(6 * e * s ^ (6:ℕ) * ν) - 68 * e * s ^ (4:ℕ) * ν ^ (3:ℕ) - 262 * e * s ^ (2:ℕ) * ν ^ (5:ℕ)
  - 72 * e * ν ^ (7:ℕ) + 7 * s ^ (7:ℕ) * ν + 95 * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 249 * s ^ (3:ℕ) * ν ^ (5:ℕ) + 33 * s * ν ^ (7:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0r0 (e s ν : ℝ) : ℝ :=
  144 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 2016 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 7056 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 5184 * e ^ (3:ℕ) * s * ν ^ (14:ℕ)
  + 144 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 2016 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 7056 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 5184 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 144 * e * s ^ (7:ℕ) * ν ^ (10:ℕ) + 2016 * e * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 7056 * e * s ^ (3:ℕ) * ν ^ (14:ℕ) + 5184 * e * s * ν ^ (16:ℕ) + 144 * s ^ (8:ℕ) * ν ^ (10:ℕ)
  + 2016 * s ^ (6:ℕ) * ν ^ (12:ℕ) + 7056 * s ^ (4:ℕ) * ν ^ (14:ℕ) + 5184 * s ^ (2:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0r1 (e s ν : ℝ) : ℝ :=
  -(28 * e ^ (7:ℕ) * s ^ (7:ℕ)) - 380 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 996 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 132 * e ^ (7:ℕ) * s * ν ^ (6:ℕ)
  - 56 * e ^ (6:ℕ) * s ^ (8:ℕ) - 784 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 2088 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 320 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 144 * e ^ (6:ℕ) * ν ^ (8:ℕ) - 28 * e ^ (5:ℕ) * s ^ (9:ℕ)
  - 395 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 699 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 2667 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 567 * e ^ (5:ℕ) * s * ν ^ (8:ℕ)
  - 42 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 212 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 1094 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 688 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 288 * e ^ (4:ℕ) * ν ^ (10:ℕ) - 51 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 561 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 79 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 1977 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 906 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  + 12 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 742 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 2888 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 450 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 432 * e ^ (2:ℕ) * ν ^ (12:ℕ) - 23 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 194 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) + 240 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 1686 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 207 * e * s * ν ^ (12:ℕ) - 2 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 170 * s ^ (6:ℕ) * ν ^ (8:ℕ) - 294 * s ^ (4:ℕ) * ν ^ (10:ℕ) + 558 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0r2 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)) - 264 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 456 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 216 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 24 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 256 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 368 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 64 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 72 * e ^ (3:ℕ) * s * ν ^ (10:ℕ) + 32 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 352 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) + 608 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 288 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 24 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 256 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) - 368 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 64 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 72 * e * s * ν ^ (12:ℕ) + 56 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 616 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 1064 * s ^ (4:ℕ) * ν ^ (10:ℕ) + 504 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0r3 (e s ν : ℝ) : ℝ :=
  -(28 * e ^ (5:ℕ) * s ^ (7:ℕ)) - 380 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 996 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 132 * e ^ (5:ℕ) * s * ν ^ (6:ℕ)
  - 28 * e ^ (4:ℕ) * s ^ (8:ℕ) - 428 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 1276 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 220 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 72 * e ^ (4:ℕ) * ν ^ (8:ℕ) - 42 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 194 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 730 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 114 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) - 36 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 424 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 700 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 16 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 72 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  - 14 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) + 186 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 1726 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 246 * e * s * ν ^ (10:ℕ) - 8 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 4 * s ^ (6:ℕ) * ν ^ (6:ℕ) + 576 * s ^ (4:ℕ) * ν ^ (8:ℕ) - 204 * s ^ (2:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0r4 (e s ν : ℝ) : ℝ :=
  -(8 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)) - 88 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 152 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 72 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 8 * s ^ (8:ℕ) * ν ^ (4:ℕ) - 88 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 152 * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 72 * s ^ (2:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0r5 (e s ν : ℝ) : ℝ :=
  28 * e ^ (4:ℕ) * s ^ (7:ℕ) + 380 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 996 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 132 * e ^ (4:ℕ) * s * ν ^ (6:ℕ)
  + 28 * e ^ (3:ℕ) * s ^ (8:ℕ) + 404 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 1180 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 364 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 72 * e ^ (3:ℕ) * ν ^ (8:ℕ) + 2 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 110 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 386 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 18 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) - 4 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 28 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) - 356 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 1348 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 504 * e * ν ^ (10:ℕ) + 22 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 10 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 758 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 42 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0r7 (e s ν : ℝ) : ℝ :=
  -(7 * e ^ (3:ℕ) * s ^ (7:ℕ)) - 95 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 249 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 33 * e ^ (3:ℕ) * s * ν ^ (6:ℕ)
  - 18 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ) - 116 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 30 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) - 7 * e * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 95 * e * s ^ (5:ℕ) * ν ^ (4:ℕ) - 249 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 33 * e * s * ν ^ (8:ℕ)
  - 18 * s ^ (6:ℕ) * ν ^ (4:ℕ) - 116 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 30 * s ^ (2:ℕ) * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0r8 (e s ν : ℝ) : ℝ :=
  14 * e ^ (2:ℕ) * s ^ (7:ℕ) + 190 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 498 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 66 * e ^ (2:ℕ) * s * ν ^ (6:ℕ)
  + 24 * e * s ^ (6:ℕ) * ν ^ (2:ℕ) + 184 * e * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 232 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) + 72 * e * ν ^ (8:ℕ) + 6 * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 86 * s ^ (5:ℕ) * ν ^ (4:ℕ) + 378 * s ^ (3:ℕ) * ν ^ (6:ℕ) + 42 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10u0r9 (e s ν : ℝ) : ℝ :=
  -(7 * e * s ^ (7:ℕ)) - 95 * e * s ^ (5:ℕ) * ν ^ (2:ℕ) - 249 * e * s ^ (3:ℕ) * ν ^ (4:ℕ)
  - 33 * e * s * ν ^ (6:ℕ) - 6 * s ^ (6:ℕ) * ν ^ (2:ℕ) - 68 * s ^ (4:ℕ) * ν ^ (4:ℕ)
  - 262 * s ^ (2:ℕ) * ν ^ (6:ℕ) - 72 * ν ^ (8:ℕ)
/-- Real part of the numerator of `xD10_0`. -/
def qxD10_0R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD10u0r0 e s ν * w * k ^ (2:ℕ) + pxD10u0r1 e s ν * w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD10u0r2 e s ν * w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxD10u0r3 e s ν * w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxD10u0r4 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxD10u0r5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pD1qnu0i4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxD10u0r7 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD10u0r8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxD10u0r9 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xD10_0`. -/
def qxD10_0I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD10u0i0 e s ν * w * k ^ (2:ℕ) + pxD10u0i1 e s ν * w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD10u0i2 e s ν * w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxD10u0i3 e s ν * w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxD10u0i4 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxD10u0i5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  - pD1qnu0r4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxD10u0i7 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD10u0i8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxD10u0i9 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xD10_0`. -/
def qxD10_0D (_w _c _e s ν : ℝ) : ℝ := 1152 * ν ^ (8:ℕ) * s * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) * (fS9
    s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c0 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0i0 e s ν =
      -(pD1qnr0 e s ν * pr0r0 e s ν) + pD1qni0 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pD1qni0, pD1qnr0, pr0r0, pu1r0, pxD10u0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c1 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0i1 e s ν =
      -(pD1qnr1 e s ν * pr0r0 e s ν) + pD1qni1 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pD1qni1, pD1qnr1, pr0r0, pu1r0, pxD10u0i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c2 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0i2 e s ν =
      -(pD1qnr2 e s ν * pr0r0 e s ν) + pD1qni2 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pD1qni2, pD1qnr2, pr0r0, pu1r0, pxD10u0i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c3 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0i3 e s ν =
      -(pD1qnr3 e s ν * pr0r0 e s ν) + pD1qni3 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pD1qni3, pD1qnr3, pr0r0, pu1r0, pxD10u0i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c4 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0i4 e s ν =
      -(pD1qnr4 e s ν * pr0r0 e s ν) + pD1qni4 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pD1qni4, pD1qnr4, pr0r0, pu1r0, pxD10u0i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c5 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0i5 e s ν =
      -(pD1qnr5 e s ν * pr0r0 e s ν) + pD1qni5 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pD1qni5, pD1qnr5, pr0r0, pu1r0, pxD10u0i5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c6 (e s ν : ℝ) :
    (-((fEN e ν) * pD1qnu0r4 e s ν) =
      -(pD1qnu1r1 e s ν * pr0r0 e s ν) + pD1qnu1i1 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pD1qnu0r4, pD1qnu1i1, pD1qnu1r1, pr0r0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c7 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0i7 e s ν =
      -(pD1qnr7 e s ν * pr0r0 e s ν) + pD1qni7 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pD1qni7, pD1qnr7, pr0r0, pu1r0, pxD10u0i7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c8 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0i8 e s ν =
      -(pD1qnr8 e s ν * pr0r0 e s ν) + pD1qni8 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pD1qni8, pD1qnr8, pr0r0, pu1r0, pxD10u0i8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c9 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0i9 e s ν =
      -(pD1qnr9 e s ν * pr0r0 e s ν) + pD1qni9 e s ν * pu1r0 e s ν) := by
  simp only [fEN, pD1qni9, pD1qnr9, pr0r0, pu1r0, pxD10u0i9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c10 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0r0 e s ν =
      pD1qnr0 e s ν * pu1r0 e s ν + pD1qni0 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pD1qni0, pD1qnr0, pr0r0, pu1r0, pxD10u0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c11 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0r1 e s ν =
      pD1qnr1 e s ν * pu1r0 e s ν + pD1qni1 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pD1qni1, pD1qnr1, pr0r0, pu1r0, pxD10u0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c12 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0r2 e s ν =
      pD1qnr2 e s ν * pu1r0 e s ν + pD1qni2 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pD1qni2, pD1qnr2, pr0r0, pu1r0, pxD10u0r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c13 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0r3 e s ν =
      pD1qnr3 e s ν * pu1r0 e s ν + pD1qni3 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pD1qni3, pD1qnr3, pr0r0, pu1r0, pxD10u0r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c14 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0r4 e s ν =
      pD1qnr4 e s ν * pu1r0 e s ν + pD1qni4 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pD1qni4, pD1qnr4, pr0r0, pu1r0, pxD10u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c15 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0r5 e s ν =
      pD1qnr5 e s ν * pu1r0 e s ν + pD1qni5 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pD1qni5, pD1qnr5, pr0r0, pu1r0, pxD10u0r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c16 (e s ν : ℝ) :
    ((fEN e ν) * pD1qnu0i4 e s ν =
      pD1qnu1r1 e s ν * pu1r0 e s ν + pD1qnu1i1 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pD1qnu0i4, pD1qnu1i1, pD1qnu1r1, pr0r0, pu1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c17 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0r7 e s ν =
      pD1qnr7 e s ν * pu1r0 e s ν + pD1qni7 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pD1qni7, pD1qnr7, pr0r0, pu1r0, pxD10u0r7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c18 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0r8 e s ν =
      pD1qnr8 e s ν * pu1r0 e s ν + pD1qni8 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pD1qni8, pD1qnr8, pr0r0, pu1r0, pxD10u0r8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem ixD10u0c19 (e s ν : ℝ) :
    ((fEN e ν) * pxD10u0r9 e s ν =
      pD1qnr9 e s ν * pu1r0 e s ν + pD1qni9 e s ν * pr0r0 e s ν) := by
  simp only [fEN, pD1qni9, pD1qnr9, pr0r0, pu1r0, pxD10u0r9]; ring
/-- The real part of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem axD10u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD10_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fEN e ν)) =
      qD1qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qD1qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD10u0c10_0 := ixD10u0c10 e s ν
  have hixD10u0c11_0 := ixD10u0c11 e s ν
  have hixD10u0c12_0 := ixD10u0c12 e s ν
  have hixD10u0c13_0 := ixD10u0c13 e s ν
  have hixD10u0c14_0 := ixD10u0c14 e s ν
  have hixD10u0c15_0 := ixD10u0c15 e s ν
  have hixD10u0c16_0 := ixD10u0c16 e s ν
  have hixD10u0c17_0 := ixD10u0c17 e s ν
  have hixD10u0c18_0 := ixD10u0c18 e s ν
  have hixD10u0c19_0 := ixD10u0c19 e s ν
  simp only [qD1qI, qD1qR, qr0I, qr0R, qxD10_0R]
  linear_combination w * k ^ (2:ℕ) * hixD10u0c10_0 + w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) *
      hixD10u0c11_0
    + w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD10u0c12_0
    + w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ) * hixD10u0c13_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD10u0c14_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD10u0c15_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD10u0c16_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD10u0c17_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD10u0c18_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD10u0c19_0
/-- The imaginary part of the step `xD10_0`. -/
@[tmio M, powerlib_domain] private theorem axD10u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD10_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fEN e ν)) =
      -(qD1qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
      + qD1qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD10u0c0_0 := ixD10u0c0 e s ν
  have hixD10u0c1_0 := ixD10u0c1 e s ν
  have hixD10u0c2_0 := ixD10u0c2 e s ν
  have hixD10u0c3_0 := ixD10u0c3 e s ν
  have hixD10u0c4_0 := ixD10u0c4 e s ν
  have hixD10u0c5_0 := ixD10u0c5 e s ν
  have hixD10u0c6_0 := ixD10u0c6 e s ν
  have hixD10u0c7_0 := ixD10u0c7 e s ν
  have hixD10u0c8_0 := ixD10u0c8 e s ν
  have hixD10u0c9_0 := ixD10u0c9 e s ν
  simp only [qD1qI, qD1qR, qr0I, qr0R, qxD10_0I]
  linear_combination w * k ^ (2:ℕ) * hixD10u0c0_0 + w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixD10u0c1_0
    + w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD10u0c2_0
    + w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ) * hixD10u0c3_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD10u0c4_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD10u0c5_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD10u0c6_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD10u0c7_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD10u0c8_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD10u0c9_0
/-- The closed form of the step `xD10_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD10u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_D1q x_r0 : ℂ) (hX : X = (1:ℂ) * x_D1q * star x_r0) (h_D1q : x_D1q * ((qD1qD w c e s ν : ℝ) :
    ℂ) = ((qD1qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD1qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) (h_r0 : x_r0 * ((qr0D w c e s ν : ℝ) : ℂ) = ((qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD10_0D w c e s ν : ℝ) : ℂ) = ((qxD10_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD10_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fEN e ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fEN e ν) : ℝ) ≠ 0 := fEN_ne e hν
    exact_mod_cast h
  have hs_r0 := rep_star h_r0
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD10u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD10u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD10_0D w c e s ν * ((fEN e ν)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qD1qD w c e s ν * qr0D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qD1qD, qr0D, qxD10_0D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_D1q * star x_r0) * hD0 + ((1:ℂ) * star x_r0 * ((qr0D w c e s ν :
      ℝ) : ℂ)) * h_D1q + ((1:ℂ) * (((qD1qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD1qI w c
      e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * hs_r0 - hr - I * hi + ((-1:ℂ) * ((qD1qI w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- Real part of the numerator of `xD10_1`. -/
def qxD10_1R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  -(pD1yr0 e s ν * w * k ^ (2:ℕ)) - pD1yr1 e s ν * w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  - pD1yr2 e s ν * w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ)
  - pD1yr3 e s ν * w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ)
  - pD1yr4 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  - pD1yr5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  - pa2u0i4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  - pD1yr7 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  - pD1yr8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  - pD1yr9 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xD10_1`. -/
def qxD10_1I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  -(pD1yi0 e s ν * w * k ^ (2:ℕ)) - pD1yi1 e s ν * w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  - pD1yi2 e s ν * w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ)
  - pD1yi3 e s ν * w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ)
  - pD1yi4 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  - pD1yi5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pa2u0r4 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  - pD1yi7 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  - pD1yi8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  - pD1yi9 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xD10_1`. -/
def qxD10_1D (_w _c _e s ν : ℝ) : ℝ := 288 * ν ^ (6:ℕ) * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s
    ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c0 (e s ν : ℝ) :
    (-((fES e s) * pD1yi0 e s ν) =
      pD1yi0 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yi0, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c1 (e s ν : ℝ) :
    (-((fES e s) * pD1yi1 e s ν) =
      pD1yi1 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yi1, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c2 (e s ν : ℝ) :
    (-((fES e s) * pD1yi2 e s ν) =
      pD1yi2 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yi2, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c3 (e s ν : ℝ) :
    (-((fES e s) * pD1yi3 e s ν) =
      pD1yi3 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yi3, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c4 (e s ν : ℝ) :
    (-((fES e s) * pD1yi4 e s ν) =
      pD1yi4 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yi4, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c5 (e s ν : ℝ) :
    (-((fES e s) * pD1yi5 e s ν) =
      pD1yi5 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yi5, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c6 (e s ν : ℝ) :
    ((fES e s) * pa2u0r4 e s ν =
      -(pa2u0r4 e s ν * pp0r0 e s ν)) := by
  simp only [fES, pa2u0r4, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c7 (e s ν : ℝ) :
    (-((fES e s) * pD1yi7 e s ν) =
      pD1yi7 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yi7, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c8 (e s ν : ℝ) :
    (-((fES e s) * pD1yi8 e s ν) =
      pD1yi8 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yi8, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c9 (e s ν : ℝ) :
    (-((fES e s) * pD1yi9 e s ν) =
      pD1yi9 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yi9, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c10 (e s ν : ℝ) :
    (-((fES e s) * pD1yr0 e s ν) =
      pD1yr0 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yr0, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c11 (e s ν : ℝ) :
    (-((fES e s) * pD1yr1 e s ν) =
      pD1yr1 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yr1, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c12 (e s ν : ℝ) :
    (-((fES e s) * pD1yr2 e s ν) =
      pD1yr2 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yr2, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c13 (e s ν : ℝ) :
    (-((fES e s) * pD1yr3 e s ν) =
      pD1yr3 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yr3, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c14 (e s ν : ℝ) :
    (-((fES e s) * pD1yr4 e s ν) =
      pD1yr4 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yr4, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c15 (e s ν : ℝ) :
    (-((fES e s) * pD1yr5 e s ν) =
      pD1yr5 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yr5, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c16 (e s ν : ℝ) :
    (-((fES e s) * pa2u0i4 e s ν) =
      pa2u0i4 e s ν * pp0r0 e s ν) := by
  simp only [fES, pa2u0i4, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c17 (e s ν : ℝ) :
    (-((fES e s) * pD1yr7 e s ν) =
      pD1yr7 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yr7, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c18 (e s ν : ℝ) :
    (-((fES e s) * pD1yr8 e s ν) =
      pD1yr8 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yr8, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem ixD10u1c19 (e s ν : ℝ) :
    (-((fES e s) * pD1yr9 e s ν) =
      pD1yr9 e s ν * pp0r0 e s ν) := by
  simp only [fES, pD1yr9, pp0r0]; ring
/-- The real part of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem axD10u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD10_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qD1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qD1yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD10u1c10_0 := ixD10u1c10 e s ν
  have hixD10u1c11_0 := ixD10u1c11 e s ν
  have hixD10u1c12_0 := ixD10u1c12 e s ν
  have hixD10u1c13_0 := ixD10u1c13 e s ν
  have hixD10u1c14_0 := ixD10u1c14 e s ν
  have hixD10u1c15_0 := ixD10u1c15 e s ν
  have hixD10u1c16_0 := ixD10u1c16 e s ν
  have hixD10u1c17_0 := ixD10u1c17 e s ν
  have hixD10u1c18_0 := ixD10u1c18 e s ν
  have hixD10u1c19_0 := ixD10u1c19 e s ν
  simp only [qD1yI, qD1yR, qp0I, qp0R, qxD10_1R]
  linear_combination w * k ^ (2:ℕ) * hixD10u1c10_0 + w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) *
      hixD10u1c11_0
    + w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD10u1c12_0
    + w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ) * hixD10u1c13_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD10u1c14_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD10u1c15_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD10u1c16_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD10u1c17_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD10u1c18_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD10u1c19_0
/-- The imaginary part of the step `xD10_1`. -/
@[tmio M, powerlib_domain] private theorem axD10u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD10_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qD1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qD1yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD10u1c0_0 := ixD10u1c0 e s ν
  have hixD10u1c1_0 := ixD10u1c1 e s ν
  have hixD10u1c2_0 := ixD10u1c2 e s ν
  have hixD10u1c3_0 := ixD10u1c3 e s ν
  have hixD10u1c4_0 := ixD10u1c4 e s ν
  have hixD10u1c5_0 := ixD10u1c5 e s ν
  have hixD10u1c6_0 := ixD10u1c6 e s ν
  have hixD10u1c7_0 := ixD10u1c7 e s ν
  have hixD10u1c8_0 := ixD10u1c8 e s ν
  have hixD10u1c9_0 := ixD10u1c9 e s ν
  simp only [qD1yI, qD1yR, qp0I, qp0R, qxD10_1I]
  linear_combination w * k ^ (2:ℕ) * hixD10u1c0_0 + w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixD10u1c1_0
    + w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD10u1c2_0
    + w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ) * hixD10u1c3_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD10u1c4_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD10u1c5_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD10u1c6_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD10u1c7_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD10u1c8_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD10u1c9_0
/-- The closed form of the step `xD10_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD10u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hes : e + s ≠ 0)
    (X x_D1y x_p0 : ℂ) (hX : X = (1:ℂ) * x_D1y * x_p0) (h_D1y : x_D1y * ((qD1yD w c e s ν : ℝ) : ℂ)
    = ((qD1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD1yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_p0 : x_p0 * ((qp0D w c e s ν : ℝ) : ℂ) = ((qp0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) + ((qp0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD10_1D w c e s ν : ℝ) : ℂ) = ((qxD10_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD10_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fES e s : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fES e s) : ℝ) ≠ 0 := fES_ne hes
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD10u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD10u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD10_1D w c e s ν * ((fES e s)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qD1yD w c e s ν * qp0D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qD1yD, qp0D, qxD10_1D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_D1y * x_p0) * hD0 + ((1:ℂ) * x_p0 * ((qp0D w c e s ν : ℝ) : ℂ)) *
      h_D1y + ((1:ℂ) * (((qD1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD1yI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_p0 - hr - I * hi + ((1:ℂ) * ((qD1yI w c e s ν α β γ α₂ β₂
      γ₂ α₃ k V : ℝ) : ℂ) * ((qp0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) * Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10i0 (e s ν : ℝ) : ℝ :=
  144 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ) + 3888 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  + 28656 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ) + 37008 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 98496 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 144 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 5040 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ) + 36720 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 10224 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ) - 332352 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ)
  + 41472 * e ^ (2:ℕ) * s * ν ^ (17:ℕ) + 1296 * e * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 7344 * e * s ^ (8:ℕ) * ν ^ (11:ℕ) - 73872 * e * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 302832 * e * s ^ (4:ℕ) * ν ^ (15:ℕ) + 108864 * e * s ^ (2:ℕ) * ν ^ (17:ℕ)
  + 144 * s ^ (11:ℕ) * ν ^ (9:ℕ) - 720 * s ^ (9:ℕ) * ν ^ (11:ℕ) - 26640 * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 68976 * s ^ (5:ℕ) * ν ^ (15:ℕ) + 67392 * s ^ (3:ℕ) * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10i1 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν) - 104 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 1240 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 2184 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 864 * e ^ (7:ℕ) * ν ^ (9:ℕ) - 60 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν
  - 136 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 5200 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 9032 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 3756 * e ^ (6:ℕ) * s * ν ^ (9:ℕ)
  - 48 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν + 106 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 7598 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 10382 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 1066 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 1872 * e ^ (5:ℕ) * ν ^ (11:ℕ)
  - 12 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν + 149 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 4110 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) + 916 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 8178 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) - 5145 * e ^ (4:ℕ) * s * ν ^ (11:ℕ)
  - 8 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 614 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 318 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 5454 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 6818 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) - 2304 * e ^ (3:ℕ) * ν ^ (13:ℕ)
  - 19 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 180 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 3272 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 2494 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 11813 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 6246 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  + 40 * e * s ^ (10:ℕ) * ν ^ (5:ℕ) + 1252 * e * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 3412 * e * s ^ (6:ℕ) * ν ^ (9:ℕ) - 7684 * e * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 2628 * e * s ^ (2:ℕ) * ν ^ (13:ℕ) + 432 * e * ν ^ (15:ℕ) - 7 * s ^ (11:ℕ) * ν ^ (5:ℕ)
  + 163 * s ^ (9:ℕ) * ν ^ (7:ℕ) - 398 * s ^ (7:ℕ) * ν ^ (9:ℕ) + 62 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  + 981 * s ^ (3:ℕ) * ν ^ (13:ℕ) + 351 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10i2 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)) - 192 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 336 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 1152 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 648 * e ^ (4:ℕ) * s * ν ^ (11:ℕ) - 32 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 128 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 1856 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 3968 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) + 2016 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 8 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 152 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 2352 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 2992 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 424 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 1224 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  + 32 * e * s ^ (10:ℕ) * ν ^ (5:ℕ) - 3264 * e * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 6400 * e * s ^ (4:ℕ) * ν ^ (11:ℕ) - 3168 * e * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 8 * s ^ (11:ℕ) * ν ^ (5:ℕ) - 208 * s ^ (9:ℕ) * ν ^ (7:ℕ) - 1424 * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 1824 * s ^ (5:ℕ) * ν ^ (11:ℕ) - 168 * s ^ (3:ℕ) * ν ^ (13:ℕ) + 432 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10i3 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν) - 104 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 1240 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 2184 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 864 * e ^ (5:ℕ) * ν ^ (9:ℕ) - 28 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  + 112 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 4728 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 7984 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 3396 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  - 4 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν + 300 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 5028 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 7292 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 1488 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 1080 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  + 38 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 1060 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 1080 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 5444 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 3342 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) - 4 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 68 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) - 1012 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 3164 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) - 1720 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 360 * e * ν ^ (13:ℕ)
  + 2 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 204 * s ^ (7:ℕ) * ν ^ (7:ℕ) - 1200 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 1012 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 18 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10i4 (e s ν : ℝ) : ℝ :=
  -(8 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)) - 64 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 112 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 384 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 216 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 64 * e * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 704 * e * s ^ (6:ℕ) * ν ^ (7:ℕ) + 1216 * e * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 576 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 24 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 256 * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 368 * s ^ (5:ℕ) * ν ^ (9:ℕ) + 64 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 72 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10i5 (e s ν : ℝ) : ℝ :=
  24 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν + 104 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 1240 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 2184 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 864 * e ^ (4:ℕ) * ν ^ (9:ℕ) + 16 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 208 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 4176 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 6640 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 2688 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 8 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν - 368 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 3448 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 3864 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 160 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 936 * e ^ (2:ℕ) * ν ^ (11:ℕ)
  + 44 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) + 420 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 2596 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) + 3852 * e * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 1632 * e * s * ν ^ (11:ℕ) + 24 * s ^ (10:ℕ) * ν ^ (3:ℕ) + 204 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 348 * s ^ (6:ℕ) * ν ^ (7:ℕ) + 508 * s ^ (4:ℕ) * ν ^ (9:ℕ) + 412 * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 72 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10i6 (e s ν : ℝ) : ℝ :=
  8 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) + 64 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) - 112 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 384 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) - 216 * e * s * ν ^ (11:ℕ) - 8 * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 128 * s ^ (8:ℕ) * ν ^ (5:ℕ) - 592 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 832 * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 360 * s ^ (2:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10i7 (e s ν : ℝ) : ℝ :=
  -(6 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν) - 26 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 310 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 546 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 216 * e ^ (3:ℕ) * ν ^ (9:ℕ) + e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  + 90 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 1064 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 1734 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 759 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  + 26 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) + 550 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 1078 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) + 482 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) - 72 * e * ν ^ (11:ℕ)
  + s ^ (9:ℕ) * ν ^ (3:ℕ) + 90 * s ^ (7:ℕ) * ν ^ (5:ℕ) + 296 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 198 * s ^ (3:ℕ) * ν ^ (9:ℕ) - 9 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10i8 (e s ν : ℝ) : ℝ :=
  12 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν + 52 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 620 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 1092 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 432 * e ^ (2:ℕ) * ν ^ (9:ℕ) - 8 * e * s ^ (9:ℕ) * ν - 228 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 1852 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) - 2796 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 1164 * e * s * ν ^ (9:ℕ)
  - 48 * s ^ (8:ℕ) * ν ^ (3:ℕ) - 584 * s ^ (6:ℕ) * ν ^ (5:ℕ) - 952 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 344 * s ^ (2:ℕ) * ν ^ (9:ℕ) + 72 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10i9 (e s ν : ℝ) : ℝ :=
  -(6 * e * s ^ (8:ℕ) * ν) - 26 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) + 310 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 546 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) + 216 * e * ν ^ (9:ℕ) + 7 * s ^ (9:ℕ) * ν
  + 138 * s ^ (7:ℕ) * ν ^ (3:ℕ) + 788 * s ^ (5:ℕ) * ν ^ (5:ℕ) + 1062 * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 405 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10r0 (e s ν : ℝ) : ℝ :=
  -(144 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)) + 1872 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 42768 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) + 125424 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 25920 * e ^ (3:ℕ) * s * ν ^ (16:ℕ) - 144 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 6480 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) + 98064 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 231408 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 191808 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 5616 * e * s ^ (9:ℕ) * ν ^ (10:ℕ) + 65232 * e * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 101520 * e * s ^ (5:ℕ) * ν ^ (14:ℕ) - 274320 * e * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 15552 * e * s * ν ^ (18:ℕ) + 1008 * s ^ (10:ℕ) * ν ^ (10:ℕ) + 9936 * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 4464 * s ^ (6:ℕ) * ν ^ (14:ℕ) - 108432 * s ^ (4:ℕ) * ν ^ (16:ℕ)
  + 15552 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10r1 (e s ν : ℝ) : ℝ :=
  -(28 * e ^ (7:ℕ) * s ^ (9:ℕ)) - 552 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 3152 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 4248 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 1620 * e ^ (7:ℕ) * s * ν ^ (8:ℕ) - 56 * e ^ (6:ℕ) * s ^ (10:ℕ)
  - 1272 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 8264 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 10680 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 2912 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 720 * e ^ (6:ℕ) * ν ^ (10:ℕ) - 28 * e ^ (5:ℕ) * s ^ (11:ℕ)
  - 855 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 6362 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 2748 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 7878 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 5091 * e ^ (5:ℕ) * s * ν ^ (10:ℕ) - 186 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 1898 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 3806 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 9458 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 2500 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 1440 * e ^ (4:ℕ) * ν ^ (12:ℕ) - 51 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 784 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 588 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 3742 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 5727 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 2130 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) - 168 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 938 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 7266 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 12338 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 2142 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 2160 * e ^ (2:ℕ) * ν ^ (14:ℕ) - 23 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 149 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) + 4646 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 5066 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) - 1983 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 2277 * e * s * ν ^ (14:ℕ) - 38 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 456 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 196 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 888 * s ^ (4:ℕ) * ν ^ (12:ℕ) - 198 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10r2 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)) - 384 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 1776 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 2496 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 1080 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 24 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 472 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 2672 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 3376 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 504 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 648 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) - 64 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 384 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 2304 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 5504 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 2880 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 24 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) - 88 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 1296 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) + 1104 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 1912 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) - 1656 * e * s * ν ^ (14:ℕ) + 24 * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 128 * s ^ (8:ℕ) * ν ^ (8:ℕ) - 1040 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 2368 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 1224 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10r3 (e s ν : ℝ) : ℝ :=
  -(28 * e ^ (5:ℕ) * s ^ (9:ℕ)) - 552 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 3152 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 4248 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 1620 * e ^ (5:ℕ) * s * ν ^ (8:ℕ) - 28 * e ^ (4:ℕ) * s ^ (10:ℕ)
  - 744 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 5352 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 6624 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 1052 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 936 * e ^ (4:ℕ) * ν ^ (10:ℕ) - 186 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 2068 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 736 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 6164 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 3546 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  - 36 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) - 500 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 996 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) + 2236 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 592 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 1368 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  - 94 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) - 364 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 720 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) - 2004 * e * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 1554 * e * s * ν ^ (12:ℕ) - 8 * s ^ (10:ℕ) * ν ^ (4:ℕ) - 12 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 204 * s ^ (6:ℕ) * ν ^ (8:ℕ) - 356 * s ^ (4:ℕ) * ν ^ (10:ℕ) - 564 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10r4 (e s ν : ℝ) : ℝ :=
  -(8 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)) - 128 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 592 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 832 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 360 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 32 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 320 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) - 256 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 320 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 288 * e * s * ν ^ (12:ℕ) - 8 * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 64 * s ^ (8:ℕ) * ν ^ (6:ℕ) + 112 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 384 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 216 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10r5 (e s ν : ℝ) : ℝ :=
  28 * e ^ (4:ℕ) * s ^ (9:ℕ) + 552 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 3152 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 4248 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 1620 * e ^ (4:ℕ) * s * ν ^ (8:ℕ) + 28 * e ^ (3:ℕ) * s ^ (10:ℕ)
  + 648 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 4184 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 4720 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 364 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 792 * e ^ (3:ℕ) * ν ^ (10:ℕ) + 74 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 544 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 2780 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 5872 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 2622 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  - 4 * e * s ^ (10:ℕ) * ν ^ (2:ℕ) + 52 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 284 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) + 1588 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 2296 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 936 * e * ν ^ (12:ℕ) + 74 * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 620 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 840 * s ^ (5:ℕ) * ν ^ (8:ℕ) + 372 * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 78 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10r6 (e s ν : ℝ) : ℝ :=
  8 * e * s ^ (10:ℕ) * ν ^ (2:ℕ) + 128 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 592 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) + 832 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 360 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 8 * s ^ (9:ℕ) * ν ^ (4:ℕ) + 64 * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 112 * s ^ (5:ℕ) * ν ^ (8:ℕ) - 384 * s ^ (3:ℕ) * ν ^ (10:ℕ) - 216 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10r7 (e s ν : ℝ) : ℝ :=
  -(7 * e ^ (3:ℕ) * s ^ (9:ℕ)) - 138 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 788 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 1062 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 405 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) - 54 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 610 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 642 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 202 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 288 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  - 7 * e * s ^ (9:ℕ) * ν ^ (2:ℕ) - 138 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 20 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) + 474 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 363 * e * s * ν ^ (10:ℕ)
  - 22 * s ^ (8:ℕ) * ν ^ (4:ℕ) - 34 * s ^ (6:ℕ) * ν ^ (6:ℕ) + 126 * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 138 * s ^ (2:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10r8 (e s ν : ℝ) : ℝ :=
  14 * e ^ (2:ℕ) * s ^ (9:ℕ) + 276 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 1576 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 2124 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 810 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) + 60 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 636 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 332 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 748 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 504 * e * ν ^ (10:ℕ) + 6 * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 48 * s ^ (7:ℕ) * ν ^ (4:ℕ) - 276 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 672 * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 354 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD10r9 (e s ν : ℝ) : ℝ :=
  -(7 * e * s ^ (9:ℕ)) - 138 * e * s ^ (7:ℕ) * ν ^ (2:ℕ) - 788 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 1062 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 405 * e * s * ν ^ (8:ℕ) - 6 * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 26 * s ^ (6:ℕ) * ν ^ (4:ℕ) + 310 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 546 * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 216 * ν ^ (10:ℕ)
/-- Real part of the numerator of `xD10`. -/
def qxD10R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD10r0 e s ν * w * k ^ (2:ℕ) + pxD10r1 e s ν * w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD10r2 e s ν * w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxD10r3 e s ν * w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxD10r4 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxD10r5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxD10r6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxD10r7 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD10r8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxD10r9 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xD10`. -/
def qxD10I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD10i0 e s ν * w * k ^ (2:ℕ) + pxD10i1 e s ν * w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD10i2 e s ν * w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxD10i3 e s ν * w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxD10i4 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxD10i5 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxD10i6 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxD10i7 e s ν * w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD10i8 e s ν * w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxD10i9 e s ν * w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xD10`. -/
def qxD10D (_w _c _e s ν : ℝ) : ℝ := 1152 * ν ^ (8:ℕ) * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s
    ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c0 (e s ν : ℝ) :
    (pxD10i0 e s ν =
      (fS1 s ν) * pxD10u0i0 e s ν - 4 * ν ^ (2:ℕ) * pD1yi0 e s ν) := by
  simp only [fS1, pD1yi0, pxD10i0, pxD10u0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c1 (e s ν : ℝ) :
    (pxD10i1 e s ν =
      (fS1 s ν) * pxD10u0i1 e s ν - 4 * ν ^ (2:ℕ) * pD1yi1 e s ν) := by
  simp only [fS1, pD1yi1, pxD10i1, pxD10u0i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c2 (e s ν : ℝ) :
    (pxD10i2 e s ν =
      (fS1 s ν) * pxD10u0i2 e s ν - 4 * ν ^ (2:ℕ) * pD1yi2 e s ν) := by
  simp only [fS1, pD1yi2, pxD10i2, pxD10u0i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c3 (e s ν : ℝ) :
    (pxD10i3 e s ν =
      (fS1 s ν) * pxD10u0i3 e s ν - 4 * ν ^ (2:ℕ) * pD1yi3 e s ν) := by
  simp only [fS1, pD1yi3, pxD10i3, pxD10u0i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c4 (e s ν : ℝ) :
    (pxD10i4 e s ν =
      (fS1 s ν) * pxD10u0i4 e s ν - 4 * ν ^ (2:ℕ) * pD1yi4 e s ν) := by
  simp only [fS1, pD1yi4, pxD10i4, pxD10u0i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c5 (e s ν : ℝ) :
    (pxD10i5 e s ν =
      (fS1 s ν) * pxD10u0i5 e s ν - 4 * ν ^ (2:ℕ) * pD1yi5 e s ν) := by
  simp only [fS1, pD1yi5, pxD10i5, pxD10u0i5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c6 (e s ν : ℝ) :
    (pxD10i6 e s ν =
      -((fS1 s ν) * pD1qnu0r4 e s ν) + 4 * ν ^ (2:ℕ) * pa2u0r4 e s ν) := by
  simp only [fS1, pD1qnu0r4, pa2u0r4, pxD10i6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c7 (e s ν : ℝ) :
    (pxD10i7 e s ν =
      (fS1 s ν) * pxD10u0i7 e s ν - 4 * ν ^ (2:ℕ) * pD1yi7 e s ν) := by
  simp only [fS1, pD1yi7, pxD10i7, pxD10u0i7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c8 (e s ν : ℝ) :
    (pxD10i8 e s ν =
      (fS1 s ν) * pxD10u0i8 e s ν - 4 * ν ^ (2:ℕ) * pD1yi8 e s ν) := by
  simp only [fS1, pD1yi8, pxD10i8, pxD10u0i8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c9 (e s ν : ℝ) :
    (pxD10i9 e s ν =
      (fS1 s ν) * pxD10u0i9 e s ν - 4 * ν ^ (2:ℕ) * pD1yi9 e s ν) := by
  simp only [fS1, pD1yi9, pxD10i9, pxD10u0i9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c10 (e s ν : ℝ) :
    (pxD10r0 e s ν =
      (fS1 s ν) * pxD10u0r0 e s ν - 4 * ν ^ (2:ℕ) * pD1yr0 e s ν) := by
  simp only [fS1, pD1yr0, pxD10r0, pxD10u0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c11 (e s ν : ℝ) :
    (pxD10r1 e s ν =
      (fS1 s ν) * pxD10u0r1 e s ν - 4 * ν ^ (2:ℕ) * pD1yr1 e s ν) := by
  simp only [fS1, pD1yr1, pxD10r1, pxD10u0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c12 (e s ν : ℝ) :
    (pxD10r2 e s ν =
      (fS1 s ν) * pxD10u0r2 e s ν - 4 * ν ^ (2:ℕ) * pD1yr2 e s ν) := by
  simp only [fS1, pD1yr2, pxD10r2, pxD10u0r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c13 (e s ν : ℝ) :
    (pxD10r3 e s ν =
      (fS1 s ν) * pxD10u0r3 e s ν - 4 * ν ^ (2:ℕ) * pD1yr3 e s ν) := by
  simp only [fS1, pD1yr3, pxD10r3, pxD10u0r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c14 (e s ν : ℝ) :
    (pxD10r4 e s ν =
      (fS1 s ν) * pxD10u0r4 e s ν - 4 * ν ^ (2:ℕ) * pD1yr4 e s ν) := by
  simp only [fS1, pD1yr4, pxD10r4, pxD10u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c15 (e s ν : ℝ) :
    (pxD10r5 e s ν =
      (fS1 s ν) * pxD10u0r5 e s ν - 4 * ν ^ (2:ℕ) * pD1yr5 e s ν) := by
  simp only [fS1, pD1yr5, pxD10r5, pxD10u0r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c16 (e s ν : ℝ) :
    (pxD10r6 e s ν =
      (fS1 s ν) * pD1qnu0i4 e s ν - 4 * ν ^ (2:ℕ) * pa2u0i4 e s ν) := by
  simp only [fS1, pD1qnu0i4, pa2u0i4, pxD10r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c17 (e s ν : ℝ) :
    (pxD10r7 e s ν =
      (fS1 s ν) * pxD10u0r7 e s ν - 4 * ν ^ (2:ℕ) * pD1yr7 e s ν) := by
  simp only [fS1, pD1yr7, pxD10r7, pxD10u0r7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c18 (e s ν : ℝ) :
    (pxD10r8 e s ν =
      (fS1 s ν) * pxD10u0r8 e s ν - 4 * ν ^ (2:ℕ) * pD1yr8 e s ν) := by
  simp only [fS1, pD1yr8, pxD10r8, pxD10u0r8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem ixD10c19 (e s ν : ℝ) :
    (pxD10r9 e s ν =
      (fS1 s ν) * pxD10u0r9 e s ν - 4 * ν ^ (2:ℕ) * pD1yr9 e s ν) := by
  simp only [fS1, pD1yr9, pxD10r9, pxD10u0r9]; ring
/-- The real part of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem axD10r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      (fS1 s ν) * qxD10_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 4 * ν ^ (2:ℕ) * qxD10_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD10c10_0 := ixD10c10 e s ν
  have hixD10c11_0 := ixD10c11 e s ν
  have hixD10c12_0 := ixD10c12 e s ν
  have hixD10c13_0 := ixD10c13 e s ν
  have hixD10c14_0 := ixD10c14 e s ν
  have hixD10c15_0 := ixD10c15 e s ν
  have hixD10c16_0 := ixD10c16 e s ν
  have hixD10c17_0 := ixD10c17 e s ν
  have hixD10c18_0 := ixD10c18 e s ν
  have hixD10c19_0 := ixD10c19 e s ν
  simp only [qxD10R, qxD10_0R, qxD10_1R]
  linear_combination w * k ^ (2:ℕ) * hixD10c10_0 + w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixD10c11_0
    + w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD10c12_0
    + w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ) * hixD10c13_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD10c14_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD10c15_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD10c16_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD10c17_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD10c18_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD10c19_0
/-- The imaginary part of the step `xD10`. -/
@[tmio M, powerlib_domain] private theorem axD10i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      (fS1 s ν) * qxD10_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 4 * ν ^ (2:ℕ) * qxD10_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD10c0_0 := ixD10c0 e s ν
  have hixD10c1_0 := ixD10c1 e s ν
  have hixD10c2_0 := ixD10c2 e s ν
  have hixD10c3_0 := ixD10c3 e s ν
  have hixD10c4_0 := ixD10c4 e s ν
  have hixD10c5_0 := ixD10c5 e s ν
  have hixD10c6_0 := ixD10c6 e s ν
  have hixD10c7_0 := ixD10c7 e s ν
  have hixD10c8_0 := ixD10c8 e s ν
  have hixD10c9_0 := ixD10c9 e s ν
  simp only [qxD10I, qxD10_0I, qxD10_1I]
  linear_combination w * k ^ (2:ℕ) * hixD10c0_0 + w ^ (3:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixD10c1_0
    + w ^ (3:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD10c2_0 + w ^ (4:ℕ) * c * α * β * V ^ (2:ℕ) * hixD10c3_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD10c4_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD10c5_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD10c6_0
    + w ^ (5:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD10c7_0
    + w ^ (5:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD10c8_0
    + w ^ (5:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD10c9_0
/-- The closed form of the step `xD10` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD10 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_xD10_0
    x_xD10_1 : ℂ) (hX : X = (1:ℂ) * x_xD10_0 + (1:ℂ) * x_xD10_1) (h_xD10_0 : x_xD10_0 * ((qxD10_0D
    w c e s ν : ℝ) : ℂ) = ((qxD10_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxD10_0I w c e s
    ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xD10_1 : x_xD10_1 * ((qxD10_1D w c e s ν : ℝ) : ℂ) =
    ((qxD10_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxD10_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) :
    X * ((qxD10D w c e s ν : ℝ) : ℂ) = ((qxD10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD10r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD10i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD10D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * (fS1 s ν) * qxD10_0D w c e s ν :
      ℝ) : ℂ) :=
    congrArg _ (by simp only [qxD10D, qxD10_0D]; ring)
  push_cast at hD0
  have hD1 : ((qxD10D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((4:ℝ) * ν ^ (2:ℕ) * qxD10_1D w c e s ν :
      ℝ) : ℂ) :=
    congrArg _ (by simp only [qxD10D, qxD10_1D]; ring)
  push_cast at hD1
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_xD10_0) * hD0 + ((1:ℂ) * ((fS1 s ν : ℝ) : ℂ)) * h_xD10_0 + ((1:ℂ) *
      x_xD10_1) * hD1 + ((4:ℂ) * ((ν : ℝ) : ℂ) ^ (2:ℕ)) * h_xD10_1 - hr - I * hi
/-- Real part of the numerator of `xD11_0`. -/
def qxD11_0R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD10u0i0 e s ν * k ^ (2:ℕ) + pxD10u0i1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD10u0i2 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxD10u0i3 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxD10u0i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxD10u0i5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  - pD1qnu0r4 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxD10u0i7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD10u0i8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxD10u0i9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xD11_0`. -/
def qxD11_0I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  -(pxD10u0r0 e s ν * k ^ (2:ℕ)) - pxD10u0r1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  - pxD10u0r2 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  - pxD10u0r3 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  - pxD10u0r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  - pxD10u0r5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  - pD1qnu0i4 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  - pxD10u0r7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  - pxD10u0r8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  - pxD10u0r9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xD11_0`. -/
def qxD11_0D (_w _c _e s ν : ℝ) : ℝ := 1152 * ν ^ (7:ℕ) * s * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) * (fS9
    s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c0 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxD10u0r0 e s ν) =
      -(pD1qnr0 e s ν * pr1r0 e s ν) - pD1qni0 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pD1qni0, pD1qnr0, pr1i0, pr1r0, pxD10u0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c1 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxD10u0r1 e s ν) =
      -(pD1qnr1 e s ν * pr1r0 e s ν) - pD1qni1 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pD1qni1, pD1qnr1, pr1i0, pr1r0, pxD10u0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c2 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxD10u0r2 e s ν) =
      -(pD1qnr2 e s ν * pr1r0 e s ν) - pD1qni2 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pD1qni2, pD1qnr2, pr1i0, pr1r0, pxD10u0r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c3 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxD10u0r3 e s ν) =
      -(pD1qnr3 e s ν * pr1r0 e s ν) - pD1qni3 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pD1qni3, pD1qnr3, pr1i0, pr1r0, pxD10u0r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c4 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxD10u0r4 e s ν) =
      -(pD1qnr4 e s ν * pr1r0 e s ν) - pD1qni4 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pD1qni4, pD1qnr4, pr1i0, pr1r0, pxD10u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c5 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxD10u0r5 e s ν) =
      -(pD1qnr5 e s ν * pr1r0 e s ν) - pD1qni5 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pD1qni5, pD1qnr5, pr1i0, pr1r0, pxD10u0r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c6 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pD1qnu0i4 e s ν) =
      -(pD1qnu1r1 e s ν * pr1r0 e s ν) - pD1qnu1i1 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pD1qnu0i4, pD1qnu1i1, pD1qnu1r1, pr1i0, pr1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c7 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxD10u0r7 e s ν) =
      -(pD1qnr7 e s ν * pr1r0 e s ν) - pD1qni7 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pD1qni7, pD1qnr7, pr1i0, pr1r0, pxD10u0r7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c8 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxD10u0r8 e s ν) =
      -(pD1qnr8 e s ν * pr1r0 e s ν) - pD1qni8 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pD1qni8, pD1qnr8, pr1i0, pr1r0, pxD10u0r8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c9 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pxD10u0r9 e s ν) =
      -(pD1qnr9 e s ν * pr1r0 e s ν) - pD1qni9 e s ν * pr1i0 e s ν) := by
  simp only [fEN, pD1qni9, pD1qnr9, pr1i0, pr1r0, pxD10u0r9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c10 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxD10u0i0 e s ν =
      -(pD1qnr0 e s ν * pr1i0 e s ν) + pD1qni0 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pD1qni0, pD1qnr0, pr1i0, pr1r0, pxD10u0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c11 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxD10u0i1 e s ν =
      -(pD1qnr1 e s ν * pr1i0 e s ν) + pD1qni1 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pD1qni1, pD1qnr1, pr1i0, pr1r0, pxD10u0i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c12 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxD10u0i2 e s ν =
      -(pD1qnr2 e s ν * pr1i0 e s ν) + pD1qni2 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pD1qni2, pD1qnr2, pr1i0, pr1r0, pxD10u0i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c13 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxD10u0i3 e s ν =
      -(pD1qnr3 e s ν * pr1i0 e s ν) + pD1qni3 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pD1qni3, pD1qnr3, pr1i0, pr1r0, pxD10u0i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c14 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxD10u0i4 e s ν =
      -(pD1qnr4 e s ν * pr1i0 e s ν) + pD1qni4 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pD1qni4, pD1qnr4, pr1i0, pr1r0, pxD10u0i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c15 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxD10u0i5 e s ν =
      -(pD1qnr5 e s ν * pr1i0 e s ν) + pD1qni5 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pD1qni5, pD1qnr5, pr1i0, pr1r0, pxD10u0i5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c16 (e s ν : ℝ) :
    (-(ν * (fEN e ν) * pD1qnu0r4 e s ν) =
      -(pD1qnu1r1 e s ν * pr1i0 e s ν) + pD1qnu1i1 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pD1qnu0r4, pD1qnu1i1, pD1qnu1r1, pr1i0, pr1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c17 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxD10u0i7 e s ν =
      -(pD1qnr7 e s ν * pr1i0 e s ν) + pD1qni7 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pD1qni7, pD1qnr7, pr1i0, pr1r0, pxD10u0i7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c18 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxD10u0i8 e s ν =
      -(pD1qnr8 e s ν * pr1i0 e s ν) + pD1qni8 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pD1qni8, pD1qnr8, pr1i0, pr1r0, pxD10u0i8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem ixD11u0c19 (e s ν : ℝ) :
    (ν * (fEN e ν) * pxD10u0i9 e s ν =
      -(pD1qnr9 e s ν * pr1i0 e s ν) + pD1qni9 e s ν * pr1r0 e s ν) := by
  simp only [fEN, pD1qni9, pD1qnr9, pr1i0, pr1r0, pxD10u0i9]; ring
/-- The real part of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem axD11u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD11_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (ν * (fEN e ν)) =
      qD1qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qD1qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD11u0c10_0 := ixD11u0c10 e s ν
  have hixD11u0c11_0 := ixD11u0c11 e s ν
  have hixD11u0c12_0 := ixD11u0c12 e s ν
  have hixD11u0c13_0 := ixD11u0c13 e s ν
  have hixD11u0c14_0 := ixD11u0c14 e s ν
  have hixD11u0c15_0 := ixD11u0c15 e s ν
  have hixD11u0c16_0 := ixD11u0c16 e s ν
  have hixD11u0c17_0 := ixD11u0c17 e s ν
  have hixD11u0c18_0 := ixD11u0c18 e s ν
  have hixD11u0c19_0 := ixD11u0c19 e s ν
  simp only [qD1qI, qD1qR, qr1I, qr1R, qxD11_0R]
  linear_combination k ^ (2:ℕ) * hixD11u0c10_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixD11u0c11_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD11u0c12_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixD11u0c13_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD11u0c14_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD11u0c15_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD11u0c16_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD11u0c17_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD11u0c18_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD11u0c19_0
/-- The imaginary part of the step `xD11_0`. -/
@[tmio M, powerlib_domain] private theorem axD11u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD11_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (ν * (fEN e ν)) =
      -(qD1qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
      + qD1qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD11u0c0_0 := ixD11u0c0 e s ν
  have hixD11u0c1_0 := ixD11u0c1 e s ν
  have hixD11u0c2_0 := ixD11u0c2 e s ν
  have hixD11u0c3_0 := ixD11u0c3 e s ν
  have hixD11u0c4_0 := ixD11u0c4 e s ν
  have hixD11u0c5_0 := ixD11u0c5 e s ν
  have hixD11u0c6_0 := ixD11u0c6 e s ν
  have hixD11u0c7_0 := ixD11u0c7 e s ν
  have hixD11u0c8_0 := ixD11u0c8 e s ν
  have hixD11u0c9_0 := ixD11u0c9 e s ν
  simp only [qD1qI, qD1qR, qr1I, qr1R, qxD11_0I]
  linear_combination k ^ (2:ℕ) * hixD11u0c0_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixD11u0c1_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD11u0c2_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixD11u0c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD11u0c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD11u0c5_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD11u0c6_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD11u0c7_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD11u0c8_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD11u0c9_0
/-- The closed form of the step `xD11_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD11u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_D1q x_r1 : ℂ) (hX : X = (1:ℂ) * x_D1q * star x_r1) (h_D1q : x_D1q * ((qD1qD w c e s ν : ℝ) :
    ℂ) = ((qD1qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD1qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) (h_r1 : x_r1 * ((qr1D w c e s ν : ℝ) : ℂ) = ((qr1R w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD11_0D w c e s ν : ℝ) : ℂ) = ((qxD11_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD11_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((ν : ℝ) : ℂ) * ((fEN e ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (ν * (fEN e ν) : ℝ) ≠ 0 := mul_ne_zero (hν) (fEN_ne e hν)
    exact_mod_cast h
  have hs_r1 := rep_star h_r1
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD11u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD11u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD11_0D w c e s ν * (ν * (fEN e ν)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qD1qD w c e s ν *
      qr1D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qD1qD, qr1D, qxD11_0D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_D1q * star x_r1) * hD0 + ((1:ℂ) * star x_r1 * ((qr1D w c e s ν :
      ℝ) : ℂ)) * h_D1q + ((1:ℂ) * (((qD1qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD1qI w c
      e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * hs_r1 - hr - I * hi + ((-1:ℂ) * ((qD1qI w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- Real part of the numerator of `xD11_1`. -/
def qxD11_1R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pD1yr0 e s ν * k ^ (2:ℕ) + pD1yr1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pD1yr2 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pD1yr3 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pD1yr4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pD1yr5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pa2u0i4 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pD1yr7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pD1yr8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pD1yr9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xD11_1`. -/
def qxD11_1I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pD1yi0 e s ν * k ^ (2:ℕ) + pD1yi1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pD1yi2 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pD1yi3 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pD1yi4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pD1yi5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  - pa2u0r4 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pD1yi7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pD1yi8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pD1yi9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xD11_1`. -/
def qxD11_1D (_w _c _e s ν : ℝ) : ℝ := 288 * ν ^ (6:ℕ) * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c0 (e s ν : ℝ) :
    (s * (fES e s) * pD1yi0 e s ν =
      pD1yi0 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yi0, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c1 (e s ν : ℝ) :
    (s * (fES e s) * pD1yi1 e s ν =
      pD1yi1 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yi1, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c2 (e s ν : ℝ) :
    (s * (fES e s) * pD1yi2 e s ν =
      pD1yi2 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yi2, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c3 (e s ν : ℝ) :
    (s * (fES e s) * pD1yi3 e s ν =
      pD1yi3 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yi3, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c4 (e s ν : ℝ) :
    (s * (fES e s) * pD1yi4 e s ν =
      pD1yi4 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yi4, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c5 (e s ν : ℝ) :
    (s * (fES e s) * pD1yi5 e s ν =
      pD1yi5 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yi5, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c6 (e s ν : ℝ) :
    (-(s * (fES e s) * pa2u0r4 e s ν) =
      -(pa2u0r4 e s ν * pp1r0 e s ν)) := by
  simp only [fES, pa2u0r4, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c7 (e s ν : ℝ) :
    (s * (fES e s) * pD1yi7 e s ν =
      pD1yi7 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yi7, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c8 (e s ν : ℝ) :
    (s * (fES e s) * pD1yi8 e s ν =
      pD1yi8 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yi8, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c9 (e s ν : ℝ) :
    (s * (fES e s) * pD1yi9 e s ν =
      pD1yi9 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yi9, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c10 (e s ν : ℝ) :
    (s * (fES e s) * pD1yr0 e s ν =
      pD1yr0 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yr0, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c11 (e s ν : ℝ) :
    (s * (fES e s) * pD1yr1 e s ν =
      pD1yr1 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yr1, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c12 (e s ν : ℝ) :
    (s * (fES e s) * pD1yr2 e s ν =
      pD1yr2 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yr2, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c13 (e s ν : ℝ) :
    (s * (fES e s) * pD1yr3 e s ν =
      pD1yr3 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yr3, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c14 (e s ν : ℝ) :
    (s * (fES e s) * pD1yr4 e s ν =
      pD1yr4 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yr4, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c15 (e s ν : ℝ) :
    (s * (fES e s) * pD1yr5 e s ν =
      pD1yr5 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yr5, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c16 (e s ν : ℝ) :
    (s * (fES e s) * pa2u0i4 e s ν =
      pa2u0i4 e s ν * pp1r0 e s ν) := by
  simp only [fES, pa2u0i4, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c17 (e s ν : ℝ) :
    (s * (fES e s) * pD1yr7 e s ν =
      pD1yr7 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yr7, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c18 (e s ν : ℝ) :
    (s * (fES e s) * pD1yr8 e s ν =
      pD1yr8 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yr8, pp1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem ixD11u1c19 (e s ν : ℝ) :
    (s * (fES e s) * pD1yr9 e s ν =
      pD1yr9 e s ν * pp1r0 e s ν) := by
  simp only [fES, pD1yr9, pp1r0]; ring
/-- The real part of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem axD11u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD11_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (s * (fES e s)) =
      qD1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qD1yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD11u1c10_0 := ixD11u1c10 e s ν
  have hixD11u1c11_0 := ixD11u1c11 e s ν
  have hixD11u1c12_0 := ixD11u1c12 e s ν
  have hixD11u1c13_0 := ixD11u1c13 e s ν
  have hixD11u1c14_0 := ixD11u1c14 e s ν
  have hixD11u1c15_0 := ixD11u1c15 e s ν
  have hixD11u1c16_0 := ixD11u1c16 e s ν
  have hixD11u1c17_0 := ixD11u1c17 e s ν
  have hixD11u1c18_0 := ixD11u1c18 e s ν
  have hixD11u1c19_0 := ixD11u1c19 e s ν
  simp only [qD1yI, qD1yR, qp1I, qp1R, qxD11_1R]
  linear_combination k ^ (2:ℕ) * hixD11u1c10_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixD11u1c11_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD11u1c12_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixD11u1c13_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD11u1c14_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD11u1c15_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD11u1c16_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD11u1c17_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD11u1c18_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD11u1c19_0
/-- The imaginary part of the step `xD11_1`. -/
@[tmio M, powerlib_domain] private theorem axD11u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD11_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (s * (fES e s)) =
      qD1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qD1yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD11u1c0_0 := ixD11u1c0 e s ν
  have hixD11u1c1_0 := ixD11u1c1 e s ν
  have hixD11u1c2_0 := ixD11u1c2 e s ν
  have hixD11u1c3_0 := ixD11u1c3 e s ν
  have hixD11u1c4_0 := ixD11u1c4 e s ν
  have hixD11u1c5_0 := ixD11u1c5 e s ν
  have hixD11u1c6_0 := ixD11u1c6 e s ν
  have hixD11u1c7_0 := ixD11u1c7 e s ν
  have hixD11u1c8_0 := ixD11u1c8 e s ν
  have hixD11u1c9_0 := ixD11u1c9 e s ν
  simp only [qD1yI, qD1yR, qp1I, qp1R, qxD11_1I]
  linear_combination k ^ (2:ℕ) * hixD11u1c0_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixD11u1c1_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD11u1c2_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixD11u1c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD11u1c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD11u1c5_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD11u1c6_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD11u1c7_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD11u1c8_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD11u1c9_0
/-- The closed form of the step `xD11_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD11u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hs : s ≠ 0)
    (hes : e + s ≠ 0) (X x_D1y x_p1 : ℂ) (hX : X = (1:ℂ) * x_D1y * x_p1) (h_D1y : x_D1y * ((qD1yD w
    c e s ν : ℝ) : ℂ) = ((qD1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD1yI w c e s ν α β γ
    α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_p1 : x_p1 * ((qp1D w c e s ν : ℝ) : ℂ) = ((qp1R w c e s ν α β
    γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qp1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD11_1D w c e s ν : ℝ) : ℂ) = ((qxD11_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD11_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((s : ℝ) : ℂ) * ((fES e s : ℝ) : ℂ)) ≠ 0 := by
    have h : (s * (fES e s) : ℝ) ≠ 0 := mul_ne_zero (hs) (fES_ne hes)
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD11u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD11u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD11_1D w c e s ν * (s * (fES e s)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qD1yD w c e s ν *
      qp1D w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qD1yD, qp1D, qxD11_1D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_D1y * x_p1) * hD0 + ((1:ℂ) * x_p1 * ((qp1D w c e s ν : ℝ) : ℂ)) *
      h_D1y + ((1:ℂ) * (((qD1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD1yI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_p1 - hr - I * hi + ((1:ℂ) * ((qD1yI w c e s ν α β γ α₂ β₂
      γ₂ α₃ k V : ℝ) : ℂ) * ((qp1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) * Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11i0 (e s ν : ℝ) : ℝ :=
  -(1872 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)) - 21744 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  - 33840 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) + 91440 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 5184 * e ^ (3:ℕ) * s * ν ^ (16:ℕ) - 3024 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 29808 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) + 13392 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 325296 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 46656 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  - 1152 * e * s ^ (11:ℕ) * ν ^ (8:ℕ) - 5328 * e * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 80784 * e * s ^ (7:ℕ) * ν ^ (12:ℕ) + 306000 * e * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 115920 * e * s ^ (3:ℕ) * ν ^ (16:ℕ) - 5184 * e * s * ν ^ (18:ℕ)
  + 2736 * s ^ (10:ℕ) * ν ^ (10:ℕ) + 33552 * s ^ (8:ℕ) * ν ^ (12:ℕ)
  + 72144 * s ^ (6:ℕ) * ν ^ (14:ℕ) - 74448 * s ^ (4:ℕ) * ν ^ (16:ℕ)
  - 5184 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11i1 (e s ν : ℝ) : ℝ :=
  28 * e ^ (7:ℕ) * s ^ (9:ℕ) + 216 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 1184 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 2392 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 1020 * e ^ (7:ℕ) * s * ν ^ (8:ℕ) + 56 * e ^ (6:ℕ) * s ^ (10:ℕ)
  + 200 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 5896 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 10776 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 4880 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 144 * e ^ (6:ℕ) * ν ^ (10:ℕ) + 28 * e ^ (5:ℕ) * s ^ (11:ℕ)
  - 345 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 9546 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 13776 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 2866 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 1737 * e ^ (5:ℕ) * s * ν ^ (10:ℕ) - 342 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 5106 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 1746 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 9082 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 6352 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 288 * e ^ (4:ℕ) * ν ^ (12:ℕ) - 13 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 524 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 640 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 5990 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 7389 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 2550 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) - 284 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 3730 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 3074 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 14458 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 8370 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 432 * e ^ (2:ℕ) * ν ^ (14:ℕ) - 41 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 919 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) + 5794 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 11670 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) + 4791 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 207 * e * s * ν ^ (14:ℕ) - 78 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 1000 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 652 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 984 * s ^ (4:ℕ) * ν ^ (12:ℕ) - 558 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11i2 (e s ν : ℝ) : ℝ :=
  24 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 192 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 336 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 1152 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 648 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) + 24 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 24 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 2192 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 4432 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 2312 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 72 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) - 256 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 2688 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 3456 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 128 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 1152 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 40 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) - 104 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 2928 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) + 5936 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 2872 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) - 72 * e * s * ν ^ (14:ℕ) + 104 * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 1088 * s ^ (8:ℕ) * ν ^ (8:ℕ) + 1360 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 128 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 504 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11i3 (e s ν : ℝ) : ℝ :=
  28 * e ^ (5:ℕ) * s ^ (9:ℕ) + 216 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 1184 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 2392 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 1020 * e ^ (5:ℕ) * s * ν ^ (8:ℕ) + 28 * e ^ (4:ℕ) * s ^ (10:ℕ)
  - 24 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 5048 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 8960 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 4036 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 72 * e ^ (4:ℕ) * ν ^ (10:ℕ) - 342 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 5556 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 8280 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 2028 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 1038 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  - 60 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) - 1236 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 484 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) + 4620 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 2888 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 72 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  - 114 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) + 372 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 2120 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) + 1388 * e * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 246 * e * s * ν ^ (12:ℕ) - 24 * s ^ (10:ℕ) * ν ^ (4:ℕ) - 60 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 924 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 1164 * s ^ (4:ℕ) * ν ^ (10:ℕ) + 204 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11i4 (e s ν : ℝ) : ℝ :=
  8 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 64 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 112 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 384 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 216 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 64 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 704 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) - 1216 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 576 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) - 24 * s ^ (10:ℕ) * ν ^ (4:ℕ) - 256 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 368 * s ^ (6:ℕ) * ν ^ (8:ℕ) - 64 * s ^ (4:ℕ) * ν ^ (10:ℕ) + 72 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11i5 (e s ν : ℝ) : ℝ :=
  -(28 * e ^ (4:ℕ) * s ^ (9:ℕ)) - 216 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 1184 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 2392 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 1020 * e ^ (4:ℕ) * s * ν ^ (8:ℕ) - 28 * e ^ (3:ℕ) * s ^ (10:ℕ)
  - 40 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 3688 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 6288 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 2516 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 72 * e ^ (3:ℕ) * ν ^ (10:ℕ) + 218 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 2976 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 3140 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 752 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 1134 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 24 * e * s ^ (10:ℕ) * ν ^ (2:ℕ) + 324 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 12 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) - 140 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 676 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 504 * e * ν ^ (12:ℕ) + 66 * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 732 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 968 * s ^ (5:ℕ) * ν ^ (8:ℕ) + 260 * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 42 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11i6 (e s ν : ℝ) : ℝ :=
  -(8 * e * s ^ (10:ℕ) * ν ^ (2:ℕ)) - 64 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 112 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) + 384 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 216 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 24 * s ^ (9:ℕ) * ν ^ (4:ℕ) + 256 * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 368 * s ^ (5:ℕ) * ν ^ (8:ℕ) + 64 * s ^ (3:ℕ) * ν ^ (10:ℕ) - 72 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11i7 (e s ν : ℝ) : ℝ :=
  7 * e ^ (3:ℕ) * s ^ (9:ℕ) + 54 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 296 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 598 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 255 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) - 62 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 1050 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 1786 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 798 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 25 * e * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 522 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) - 1064 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 534 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 33 * e * s * ν ^ (10:ℕ) - 62 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 282 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 250 * s ^ (4:ℕ) * ν ^ (8:ℕ) - 30 * s ^ (2:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11i8 (e s ν : ℝ) : ℝ :=
  -(14 * e ^ (2:ℕ) * s ^ (9:ℕ)) - 108 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 592 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 1196 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 510 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) + 92 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 1420 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 2236 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 836 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 72 * e * ν ^ (10:ℕ) + 30 * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 432 * s ^ (7:ℕ) * ν ^ (4:ℕ) + 732 * s ^ (5:ℕ) * ν ^ (6:ℕ) + 288 * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 42 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11i9 (e s ν : ℝ) : ℝ :=
  7 * e * s ^ (9:ℕ) + 54 * e * s ^ (7:ℕ) * ν ^ (2:ℕ) - 296 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 598 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 255 * e * s * ν ^ (8:ℕ) - 30 * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 370 * s ^ (6:ℕ) * ν ^ (4:ℕ) - 450 * s ^ (4:ℕ) * ν ^ (6:ℕ) - 38 * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 72 * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11r0 (e s ν : ℝ) : ℝ :=
  432 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ) + 2448 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  - 24624 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ) - 100944 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  + 36288 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 432 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  - 2160 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ) - 79920 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 206928 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ) + 202176 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ)
  - 5328 * e * s ^ (10:ℕ) * ν ^ (9:ℕ) - 60912 * e * s ^ (8:ℕ) * ν ^ (11:ℕ)
  - 83376 * e * s ^ (6:ℕ) * ν ^ (13:ℕ) + 298800 * e * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 5184 * e * s ^ (2:ℕ) * ν ^ (17:ℕ) - 720 * s ^ (11:ℕ) * ν ^ (9:ℕ)
  - 5616 * s ^ (9:ℕ) * ν ^ (11:ℕ) + 22608 * s ^ (7:ℕ) * ν ^ (13:ℕ)
  + 132912 * s ^ (5:ℕ) * ν ^ (15:ℕ) - 5184 * s ^ (3:ℕ) * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11r1 (e s ν : ℝ) : ℝ :=
  120 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν + 1480 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 1800 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 152 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 288 * e ^ (7:ℕ) * ν ^ (9:ℕ) + 372 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν
  + 4616 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 5344 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 136 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 1236 * e ^ (6:ℕ) * s * ν ^ (9:ℕ)
  + 384 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν + 4606 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 1674 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 6070 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 3090 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 432 * e ^ (5:ℕ) * ν ^ (11:ℕ)
  + 132 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν + 1409 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 4174 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 9000 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 2166 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 1383 * e ^ (4:ℕ) * s * ν ^ (11:ℕ)
  + 100 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) - 574 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 2162 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) - 410 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 2230 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 1152 * e ^ (3:ℕ) * ν ^ (13:ℕ)
  + 161 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 1600 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 3340 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 5690 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 2059 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 2970 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  - 92 * e * s ^ (10:ℕ) * ν ^ (5:ℕ) - 4484 * e * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 4084 * e * s ^ (6:ℕ) * ν ^ (9:ℕ) + 3044 * e * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 3168 * e * s ^ (2:ℕ) * ν ^ (13:ℕ) + 432 * e * ν ^ (15:ℕ) + 29 * s ^ (11:ℕ) * ν ^ (5:ℕ)
  - 205 * s ^ (9:ℕ) * ν ^ (7:ℕ) + 842 * s ^ (7:ℕ) * ν ^ (9:ℕ) + 1742 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  + 1017 * s ^ (3:ℕ) * ν ^ (13:ℕ) + 351 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11r2 (e s ν : ℝ) : ℝ :=
  72 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 768 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 1104 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 192 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 216 * e ^ (4:ℕ) * s * ν ^ (11:ℕ) + 160 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 1664 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 1984 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 384 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 864 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 88 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 696 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 1296 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 4112 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 1992 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 216 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  - 224 * e * s ^ (10:ℕ) * ν ^ (5:ℕ) - 2304 * e * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 2496 * e * s ^ (6:ℕ) * ν ^ (9:ℕ) + 1024 * e * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 1440 * e * s ^ (2:ℕ) * ν ^ (13:ℕ) + 24 * s ^ (11:ℕ) * ν ^ (5:ℕ) + 496 * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 3056 * s ^ (7:ℕ) * ν ^ (9:ℕ) + 5152 * s ^ (5:ℕ) * ν ^ (11:ℕ) + 3000 * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 432 * s * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11r3 (e s ν : ℝ) : ℝ :=
  120 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν + 1480 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 1800 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 152 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 288 * e ^ (5:ℕ) * ν ^ (9:ℕ) + 260 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  + 3280 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 3544 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 688 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 1212 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  + 140 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν + 1748 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 964 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 5772 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 3128 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 72 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  - 18 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 2756 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 4640 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 828 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 1074 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 76 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 476 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 2164 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 4844 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) + 3440 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 360 * e * ν ^ (13:ℕ)
  - 22 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 108 * s ^ (7:ℕ) * ν ^ (7:ℕ) + 1032 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 884 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 18 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11r4 (e s ν : ℝ) : ℝ :=
  24 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 256 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 368 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 64 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 72 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 32 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 320 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 256 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 320 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) - 288 * e * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 40 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 448 * s ^ (7:ℕ) * ν ^ (7:ℕ) - 848 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 512 * s ^ (3:ℕ) * ν ^ (11:ℕ) - 72 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11r5 (e s ν : ℝ) : ℝ :=
  -(120 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν) - 1480 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 1800 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 152 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 288 * e ^ (4:ℕ) * ν ^ (9:ℕ) - 200 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 2416 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 2080 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 1264 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 1128 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 80 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν - 800 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 1704 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 4248 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 1608 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 216 * e ^ (2:ℕ) * ν ^ (11:ℕ)
  - 20 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) + 44 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 1092 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) - 2140 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) - 984 * e * s * ν ^ (11:ℕ)
  - 28 * s ^ (10:ℕ) * ν ^ (3:ℕ) - 316 * s ^ (8:ℕ) * ν ^ (5:ℕ) - 516 * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 380 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 80 * s ^ (2:ℕ) * ν ^ (11:ℕ) + 72 * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11r6 (e s ν : ℝ) : ℝ :=
  -(24 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)) - 256 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 368 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) - 64 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) + 72 * e * s * ν ^ (11:ℕ)
  - 8 * s ^ (10:ℕ) * ν ^ (3:ℕ) - 64 * s ^ (8:ℕ) * ν ^ (5:ℕ) + 112 * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 384 * s ^ (4:ℕ) * ν ^ (9:ℕ) + 216 * s ^ (2:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11r7 (e s ν : ℝ) : ℝ :=
  30 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν + 370 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 450 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 38 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 72 * e ^ (3:ℕ) * ν ^ (9:ℕ) + 37 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  + 486 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 436 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 310 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 297 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  + 30 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) - 398 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 1086 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) - 730 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) - 72 * e * ν ^ (11:ℕ)
  + 5 * s ^ (9:ℕ) * ν ^ (3:ℕ) - 90 * s ^ (7:ℕ) * ν ^ (5:ℕ) - 332 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 246 * s ^ (3:ℕ) * ν ^ (9:ℕ) - 9 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11r8 (e s ν : ℝ) : ℝ :=
  -(60 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν) - 740 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 900 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 76 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 144 * e ^ (2:ℕ) * ν ^ (9:ℕ) - 44 * e * s ^ (9:ℕ) * ν - 540 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 140 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) + 908 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) + 552 * e * s * ν ^ (9:ℕ)
  + 32 * s ^ (8:ℕ) * ν ^ (3:ℕ) + 680 * s ^ (6:ℕ) * ν ^ (5:ℕ) + 1336 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 760 * s ^ (2:ℕ) * ν ^ (9:ℕ) + 72 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD11r9 (e s ν : ℝ) : ℝ :=
  30 * e * s ^ (8:ℕ) * ν + 370 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) + 450 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 38 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) - 72 * e * ν ^ (9:ℕ) + 7 * s ^ (9:ℕ) * ν
  + 54 * s ^ (7:ℕ) * ν ^ (3:ℕ) - 296 * s ^ (5:ℕ) * ν ^ (5:ℕ) - 598 * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 255 * s * ν ^ (9:ℕ)
/-- Real part of the numerator of `xD11`. -/
def qxD11R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD11r0 e s ν * k ^ (2:ℕ) + pxD11r1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD11r2 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxD11r3 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxD11r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxD11r5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxD11r6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxD11r7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD11r8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxD11r9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xD11`. -/
def qxD11I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD11i0 e s ν * k ^ (2:ℕ) + pxD11i1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD11i2 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxD11i3 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxD11i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxD11i5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxD11i6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxD11i7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD11i8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxD11i9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xD11`. -/
def qxD11D (_w _c _e s ν : ℝ) : ℝ := 1152 * ν ^ (7:ℕ) * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9 s
    ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c0 (e s ν : ℝ) :
    (pxD11i0 e s ν =
      -((fS1 s ν) * pxD10u0r0 e s ν) + 4 * ν * s * pD1yi0 e s ν) := by
  simp only [fS1, pD1yi0, pxD10u0r0, pxD11i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c1 (e s ν : ℝ) :
    (pxD11i1 e s ν =
      -((fS1 s ν) * pxD10u0r1 e s ν) + 4 * ν * s * pD1yi1 e s ν) := by
  simp only [fS1, pD1yi1, pxD10u0r1, pxD11i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c2 (e s ν : ℝ) :
    (pxD11i2 e s ν =
      -((fS1 s ν) * pxD10u0r2 e s ν) + 4 * ν * s * pD1yi2 e s ν) := by
  simp only [fS1, pD1yi2, pxD10u0r2, pxD11i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c3 (e s ν : ℝ) :
    (pxD11i3 e s ν =
      -((fS1 s ν) * pxD10u0r3 e s ν) + 4 * ν * s * pD1yi3 e s ν) := by
  simp only [fS1, pD1yi3, pxD10u0r3, pxD11i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c4 (e s ν : ℝ) :
    (pxD11i4 e s ν =
      -((fS1 s ν) * pxD10u0r4 e s ν) + 4 * ν * s * pD1yi4 e s ν) := by
  simp only [fS1, pD1yi4, pxD10u0r4, pxD11i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c5 (e s ν : ℝ) :
    (pxD11i5 e s ν =
      -((fS1 s ν) * pxD10u0r5 e s ν) + 4 * ν * s * pD1yi5 e s ν) := by
  simp only [fS1, pD1yi5, pxD10u0r5, pxD11i5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c6 (e s ν : ℝ) :
    (pxD11i6 e s ν =
      -((fS1 s ν) * pD1qnu0i4 e s ν) - 4 * ν * s * pa2u0r4 e s ν) := by
  simp only [fS1, pD1qnu0i4, pa2u0r4, pxD11i6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c7 (e s ν : ℝ) :
    (pxD11i7 e s ν =
      -((fS1 s ν) * pxD10u0r7 e s ν) + 4 * ν * s * pD1yi7 e s ν) := by
  simp only [fS1, pD1yi7, pxD10u0r7, pxD11i7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c8 (e s ν : ℝ) :
    (pxD11i8 e s ν =
      -((fS1 s ν) * pxD10u0r8 e s ν) + 4 * ν * s * pD1yi8 e s ν) := by
  simp only [fS1, pD1yi8, pxD10u0r8, pxD11i8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c9 (e s ν : ℝ) :
    (pxD11i9 e s ν =
      -((fS1 s ν) * pxD10u0r9 e s ν) + 4 * ν * s * pD1yi9 e s ν) := by
  simp only [fS1, pD1yi9, pxD10u0r9, pxD11i9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c10 (e s ν : ℝ) :
    (pxD11r0 e s ν =
      (fS1 s ν) * pxD10u0i0 e s ν + 4 * ν * s * pD1yr0 e s ν) := by
  simp only [fS1, pD1yr0, pxD10u0i0, pxD11r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c11 (e s ν : ℝ) :
    (pxD11r1 e s ν =
      (fS1 s ν) * pxD10u0i1 e s ν + 4 * ν * s * pD1yr1 e s ν) := by
  simp only [fS1, pD1yr1, pxD10u0i1, pxD11r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c12 (e s ν : ℝ) :
    (pxD11r2 e s ν =
      (fS1 s ν) * pxD10u0i2 e s ν + 4 * ν * s * pD1yr2 e s ν) := by
  simp only [fS1, pD1yr2, pxD10u0i2, pxD11r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c13 (e s ν : ℝ) :
    (pxD11r3 e s ν =
      (fS1 s ν) * pxD10u0i3 e s ν + 4 * ν * s * pD1yr3 e s ν) := by
  simp only [fS1, pD1yr3, pxD10u0i3, pxD11r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c14 (e s ν : ℝ) :
    (pxD11r4 e s ν =
      (fS1 s ν) * pxD10u0i4 e s ν + 4 * ν * s * pD1yr4 e s ν) := by
  simp only [fS1, pD1yr4, pxD10u0i4, pxD11r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c15 (e s ν : ℝ) :
    (pxD11r5 e s ν =
      (fS1 s ν) * pxD10u0i5 e s ν + 4 * ν * s * pD1yr5 e s ν) := by
  simp only [fS1, pD1yr5, pxD10u0i5, pxD11r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c16 (e s ν : ℝ) :
    (pxD11r6 e s ν =
      -((fS1 s ν) * pD1qnu0r4 e s ν) + 4 * ν * s * pa2u0i4 e s ν) := by
  simp only [fS1, pD1qnu0r4, pa2u0i4, pxD11r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c17 (e s ν : ℝ) :
    (pxD11r7 e s ν =
      (fS1 s ν) * pxD10u0i7 e s ν + 4 * ν * s * pD1yr7 e s ν) := by
  simp only [fS1, pD1yr7, pxD10u0i7, pxD11r7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c18 (e s ν : ℝ) :
    (pxD11r8 e s ν =
      (fS1 s ν) * pxD10u0i8 e s ν + 4 * ν * s * pD1yr8 e s ν) := by
  simp only [fS1, pD1yr8, pxD10u0i8, pxD11r8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem ixD11c19 (e s ν : ℝ) :
    (pxD11r9 e s ν =
      (fS1 s ν) * pxD10u0i9 e s ν + 4 * ν * s * pD1yr9 e s ν) := by
  simp only [fS1, pD1yr9, pxD10u0i9, pxD11r9]; ring
/-- The real part of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem axD11r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD11R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      (fS1 s ν) * qxD11_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 4 * ν * s * qxD11_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD11c10_0 := ixD11c10 e s ν
  have hixD11c11_0 := ixD11c11 e s ν
  have hixD11c12_0 := ixD11c12 e s ν
  have hixD11c13_0 := ixD11c13 e s ν
  have hixD11c14_0 := ixD11c14 e s ν
  have hixD11c15_0 := ixD11c15 e s ν
  have hixD11c16_0 := ixD11c16 e s ν
  have hixD11c17_0 := ixD11c17 e s ν
  have hixD11c18_0 := ixD11c18 e s ν
  have hixD11c19_0 := ixD11c19 e s ν
  simp only [qxD11R, qxD11_0R, qxD11_1R]
  linear_combination k ^ (2:ℕ) * hixD11c10_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixD11c11_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD11c12_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixD11c13_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD11c14_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD11c15_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD11c16_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD11c17_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD11c18_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD11c19_0
/-- The imaginary part of the step `xD11`. -/
@[tmio M, powerlib_domain] private theorem axD11i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD11I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      (fS1 s ν) * qxD11_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 4 * ν * s * qxD11_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD11c0_0 := ixD11c0 e s ν
  have hixD11c1_0 := ixD11c1 e s ν
  have hixD11c2_0 := ixD11c2 e s ν
  have hixD11c3_0 := ixD11c3 e s ν
  have hixD11c4_0 := ixD11c4 e s ν
  have hixD11c5_0 := ixD11c5 e s ν
  have hixD11c6_0 := ixD11c6 e s ν
  have hixD11c7_0 := ixD11c7 e s ν
  have hixD11c8_0 := ixD11c8 e s ν
  have hixD11c9_0 := ixD11c9 e s ν
  simp only [qxD11I, qxD11_0I, qxD11_1I]
  linear_combination k ^ (2:ℕ) * hixD11c0_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixD11c1_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD11c2_0 + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixD11c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD11c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD11c5_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD11c6_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD11c7_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD11c8_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD11c9_0
/-- The closed form of the step `xD11` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD11 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_xD11_0
    x_xD11_1 : ℂ) (hX : X = (1:ℂ) * x_xD11_0 + (1:ℂ) * x_xD11_1) (h_xD11_0 : x_xD11_0 * ((qxD11_0D
    w c e s ν : ℝ) : ℂ) = ((qxD11_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxD11_0I w c e s
    ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xD11_1 : x_xD11_1 * ((qxD11_1D w c e s ν : ℝ) : ℂ) =
    ((qxD11_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxD11_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) :
    X * ((qxD11D w c e s ν : ℝ) : ℂ) = ((qxD11R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD11I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD11r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD11i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD11D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * (fS1 s ν) * qxD11_0D w c e s ν :
      ℝ) : ℂ) :=
    congrArg _ (by simp only [qxD11D, qxD11_0D]; ring)
  push_cast at hD0
  have hD1 : ((qxD11D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((4:ℝ) * ν * s * qxD11_1D w c e s ν : ℝ) :
      ℂ) :=
    congrArg _ (by simp only [qxD11D, qxD11_1D]; ring)
  push_cast at hD1
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_xD11_0) * hD0 + ((1:ℂ) * ((fS1 s ν : ℝ) : ℂ)) * h_xD11_0 + ((1:ℂ) *
      x_xD11_1) * hD1 + ((4:ℂ) * ((ν : ℝ) : ℂ) * ((s : ℝ) : ℂ)) * h_xD11_1 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0i0 (e s ν : ℝ) : ℝ :=
  144 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) + 2016 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 7056 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) + 5184 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 288 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ) + 3888 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 12096 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ) + 3312 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ)
  - 5184 * e ^ (4:ℕ) * s * ν ^ (15:ℕ) + 144 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 1872 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ) + 5040 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 1872 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ) - 5184 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ)
  + 144 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ) + 1872 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  + 5040 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ) - 1872 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ)
  - 5184 * e ^ (2:ℕ) * s * ν ^ (17:ℕ) + 144 * e * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 1728 * e * s ^ (8:ℕ) * ν ^ (11:ℕ) + 3024 * e * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 8928 * e * s ^ (4:ℕ) * ν ^ (15:ℕ) - 10368 * e * s ^ (2:ℕ) * ν ^ (17:ℕ)
  - 144 * s ^ (9:ℕ) * ν ^ (11:ℕ) - 2016 * s ^ (7:ℕ) * ν ^ (13:ℕ) - 7056 * s ^ (5:ℕ) * ν ^ (15:ℕ)
  - 5184 * s ^ (3:ℕ) * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0i1 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (9:ℕ) * s ^ (6:ℕ) * ν) - 272 * e ^ (9:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 1048 * e ^ (9:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 288 * e ^ (9:ℕ) * ν ^ (7:ℕ)
  - 56 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν - 608 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 2904 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 816 * e ^ (8:ℕ) * s * ν ^ (7:ℕ)
  - 24 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν - 166 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 2196 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 154 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 288 * e ^ (7:ℕ) * ν ^ (9:ℕ) + 24 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν
  + 342 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 668 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 906 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 48 * e ^ (6:ℕ) * s * ν ^ (9:ℕ)
  + 16 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν + 142 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 566 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 2550 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 2654 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 1440 * e ^ (5:ℕ) * ν ^ (11:ℕ)
  + 2 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 250 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 514 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 4854 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 1776 * e ^ (4:ℕ) * s * ν ^ (11:ℕ) + 32 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 452 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 154 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 1264 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) + 1038 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 864 * e ^ (3:ℕ) * ν ^ (13:ℕ) - 20 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 318 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 160 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 2298 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) + 1008 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  + 16 * e * s ^ (10:ℕ) * ν ^ (5:ℕ) + 286 * e * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 270 * e * s ^ (6:ℕ) * ν ^ (9:ℕ) + 1890 * e * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 414 * e * s ^ (2:ℕ) * ν ^ (13:ℕ) + 2 * s ^ (9:ℕ) * ν ^ (7:ℕ) - 170 * s ^ (7:ℕ) * ν ^ (9:ℕ)
  + 294 * s ^ (5:ℕ) * ν ^ (11:ℕ) - 558 * s ^ (3:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0i2 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)) - 264 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 456 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 216 * e ^ (6:ℕ) * s * ν ^ (9:ℕ)
  - 32 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 352 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 608 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 288 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 8 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 104 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 328 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 376 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 144 * e ^ (4:ℕ) * s * ν ^ (11:ℕ) + 16 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 128 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 224 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 768 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 432 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 48 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) - 488 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 472 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) + 328 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  + 360 * e ^ (2:ℕ) * s * ν ^ (13:ℕ) + 16 * e * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 160 * e * s ^ (8:ℕ) * ν ^ (7:ℕ) + 128 * e * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 160 * e * s ^ (4:ℕ) * ν ^ (11:ℕ) - 144 * e * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 56 * s ^ (9:ℕ) * ν ^ (7:ℕ) - 616 * s ^ (7:ℕ) * ν ^ (9:ℕ) - 1064 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 504 * s ^ (3:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0i3 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν) - 272 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 1048 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 288 * e ^ (7:ℕ) * ν ^ (7:ℕ)
  - 24 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν - 232 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 1736 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 504 * e ^ (6:ℕ) * s * ν ^ (7:ℕ)
  + 24 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν + 388 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 96 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 204 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 24 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν + 332 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 208 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 1860 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 480 * e ^ (4:ℕ) * s * ν ^ (9:ℕ) + 16 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 16 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 1584 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 784 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 288 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  + 32 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 352 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 136 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 80 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 24 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) - 8 * e * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 428 * e * s ^ (6:ℕ) * ν ^ (7:ℕ) - 1760 * e * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 60 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 8 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 4 * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 576 * s ^ (5:ℕ) * ν ^ (9:ℕ) + 204 * s ^ (3:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0i4 (e s ν : ℝ) : ℝ :=
  -(8 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)) - 88 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 152 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 72 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  + 8 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 80 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 64 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 80 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 72 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 8 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 88 * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 152 * s ^ (5:ℕ) * ν ^ (9:ℕ) + 72 * s ^ (3:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0i5 (e s ν : ℝ) : ℝ :=
  24 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν + 272 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 1048 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 288 * e ^ (6:ℕ) * ν ^ (7:ℕ)
  + 12 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν + 60 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 980 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 420 * e ^ (5:ℕ) * s * ν ^ (7:ℕ)
  - 48 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν - 756 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 1688 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 1012 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 288 * e ^ (4:ℕ) * ν ^ (9:ℕ) - 36 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 482 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 862 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 794 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 186 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  + 90 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 1054 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 3118 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 1706 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 576 * e ^ (2:ℕ) * ν ^ (11:ℕ) + 28 * e * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 274 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) + 1190 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 1990 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) + 534 * e * s * ν ^ (11:ℕ) - 22 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 10 * s ^ (6:ℕ) * ν ^ (7:ℕ) + 758 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 42 * s ^ (2:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0i6 (e s ν : ℝ) : ℝ :=
  8 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 88 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 152 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 72 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 8 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 88 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 152 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 72 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 16 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) - 184 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 392 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) - 296 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) - 72 * e * s * ν ^ (11:ℕ)
  - 8 * s ^ (8:ℕ) * ν ^ (5:ℕ) - 88 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 152 * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 72 * s ^ (2:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0i7 (e s ν : ℝ) : ℝ :=
  -(6 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν) - 68 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 262 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 72 * e ^ (5:ℕ) * ν ^ (7:ℕ)
  + 2 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν + 36 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 142 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 48 * e ^ (4:ℕ) * s * ν ^ (7:ℕ)
  + 8 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν + 116 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 168 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 268 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 72 * e ^ (3:ℕ) * ν ^ (9:ℕ) + 20 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 152 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 172 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 48 * e ^ (2:ℕ) * s * ν ^ (9:ℕ) + 8 * e * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 122 * e * s ^ (6:ℕ) * ν ^ (5:ℕ) + 236 * e * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 6 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 18 * s ^ (7:ℕ) * ν ^ (5:ℕ) + 116 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 30 * s ^ (3:ℕ) * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0i8 (e s ν : ℝ) : ℝ :=
  12 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν + 136 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 524 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 144 * e ^ (4:ℕ) * ν ^ (7:ℕ)
  - 10 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν - 158 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 94 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 54 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  - 22 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν - 330 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 850 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 30 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 42 * e * s ^ (7:ℕ) * ν ^ (3:ℕ) - 318 * e * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 318 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 42 * e * s * ν ^ (9:ℕ) - 6 * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 86 * s ^ (6:ℕ) * ν ^ (5:ℕ) - 378 * s ^ (4:ℕ) * ν ^ (7:ℕ) - 42 * s ^ (2:ℕ) * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0i9 (e s ν : ℝ) : ℝ :=
  -(6 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν) - 68 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 262 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 72 * e ^ (3:ℕ) * ν ^ (7:ℕ)
  + 8 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν + 122 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 236 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 6 * e ^ (2:ℕ) * s * ν ^ (7:ℕ)
  + 14 * e * s ^ (8:ℕ) * ν + 196 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) + 566 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 328 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) + 72 * e * ν ^ (9:ℕ) + 6 * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 68 * s ^ (5:ℕ) * ν ^ (5:ℕ) + 262 * s ^ (3:ℕ) * ν ^ (7:ℕ) + 72 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0r0 (e s ν : ℝ) : ℝ :=
  144 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ) + 2016 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 7056 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ) + 5184 * e ^ (5:ℕ) * s * ν ^ (14:ℕ)
  + 432 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 6048 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 21168 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) + 15552 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 432 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) + 6192 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 23184 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) + 22608 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  + 5184 * e ^ (3:ℕ) * s * ν ^ (16:ℕ) + 144 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 2448 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) + 13104 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 26352 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) + 15552 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 432 * e * s ^ (9:ℕ) * ν ^ (10:ℕ) + 6048 * e * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 21168 * e * s ^ (5:ℕ) * ν ^ (14:ℕ) + 15552 * e * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 144 * s ^ (10:ℕ) * ν ^ (10:ℕ) + 2016 * s ^ (8:ℕ) * ν ^ (12:ℕ) + 7056 * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 5184 * s ^ (4:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0r1 (e s ν : ℝ) : ℝ :=
  -(28 * e ^ (9:ℕ) * s ^ (7:ℕ)) - 380 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 996 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 132 * e ^ (9:ℕ) * s * ν ^ (6:ℕ)
  - 84 * e ^ (8:ℕ) * s ^ (8:ℕ) - 1188 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 3356 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 860 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 144 * e ^ (8:ℕ) * ν ^ (8:ℕ) - 84 * e ^ (7:ℕ) * s ^ (9:ℕ)
  - 1263 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 3775 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 913 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 237 * e ^ (7:ℕ) * s * ν ^ (8:ℕ)
  - 28 * e ^ (6:ℕ) * s ^ (10:ℕ) - 545 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 2241 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 1519 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 221 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 144 * e ^ (6:ℕ) * ν ^ (10:ℕ)
  - 153 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 1610 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 2440 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 3370 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 1281 * e ^ (5:ℕ) * s * ν ^ (10:ℕ) - 63 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 844 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 814 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 6076 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 2989 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 720 * e ^ (4:ℕ) * ν ^ (12:ℕ) - 102 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 25 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 3629 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 4007 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 2169 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  - 42 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) - 293 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 919 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 4149 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 2259 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) + 432 * e ^ (2:ℕ) * ν ^ (14:ℕ)
  - 33 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) + 400 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 2674 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) + 720 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 783 * e * s * ν ^ (14:ℕ) - 7 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 90 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 680 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 90 * s ^ (4:ℕ) * ν ^ (12:ℕ) + 351 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0r2 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)) - 264 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 456 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 216 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 48 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 544 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 1088 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 736 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 144 * e ^ (5:ℕ) * s * ν ^ (10:ℕ) - 24 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 280 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 632 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 520 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 144 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 32 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 320 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 256 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 320 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 288 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) - 32 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 296 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 8 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 776 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 504 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  + 16 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) + 224 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 832 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) + 1056 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 432 * e * s * ν ^ (14:ℕ) - 8 * s ^ (10:ℕ) * ν ^ (6:ℕ) - 40 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 376 * s ^ (6:ℕ) * ν ^ (10:ℕ) + 840 * s ^ (4:ℕ) * ν ^ (12:ℕ) + 432 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0r3 (e s ν : ℝ) : ℝ :=
  -(28 * e ^ (7:ℕ) * s ^ (7:ℕ)) - 380 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 996 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 132 * e ^ (7:ℕ) * s * ν ^ (6:ℕ)
  - 56 * e ^ (6:ℕ) * s ^ (8:ℕ) - 832 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 2544 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 960 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 216 * e ^ (6:ℕ) * ν ^ (8:ℕ) - 28 * e ^ (5:ℕ) * s ^ (9:ℕ)
  - 522 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 2082 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 1782 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 450 * e ^ (5:ℕ) * s * ν ^ (8:ℕ)
  - 110 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 1038 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 2338 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 14 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 144 * e ^ (4:ℕ) * ν ^ (10:ℕ) - 40 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 576 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 1776 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 832 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 24 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  - 84 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 444 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 748 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 956 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 360 * e ^ (2:ℕ) * ν ^ (12:ℕ) - 12 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) - 82 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 74 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) + 1618 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 342 * e * s * ν ^ (12:ℕ)
  - 30 * s ^ (8:ℕ) * ν ^ (6:ℕ) - 238 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 542 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 18 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0r4 (e s ν : ℝ) : ℝ :=
  -(8 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)) - 88 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 152 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 72 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 8 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 96 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 240 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 224 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 72 * e ^ (3:ℕ) * s * ν ^ (10:ℕ) - 16 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 176 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 304 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 144 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 8 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 96 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) - 240 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 224 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) - 72 * e * s * ν ^ (12:ℕ) - 8 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 88 * s ^ (6:ℕ) * ν ^ (8:ℕ) - 152 * s ^ (4:ℕ) * ν ^ (10:ℕ) - 72 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0r5 (e s ν : ℝ) : ℝ :=
  28 * e ^ (6:ℕ) * s ^ (7:ℕ) + 380 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 996 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 132 * e ^ (6:ℕ) * s * ν ^ (6:ℕ)
  + 56 * e ^ (5:ℕ) * s ^ (8:ℕ) + 808 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 2448 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 1544 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 360 * e ^ (5:ℕ) * ν ^ (8:ℕ) + 28 * e ^ (4:ℕ) * s ^ (9:ℕ)
  + 446 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 1510 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 1954 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 606 * e ^ (4:ℕ) * s * ν ^ (8:ℕ)
  + 6 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 110 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 254 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 1882 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 720 * e ^ (3:ℕ) * ν ^ (10:ℕ) - 12 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 82 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 158 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 1334 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 222 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 110 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) + 906 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 1618 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) + 382 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 72 * e * ν ^ (12:ℕ)
  + 24 * s ^ (9:ℕ) * ν ^ (4:ℕ) + 268 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 824 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 116 * s ^ (3:ℕ) * ν ^ (10:ℕ) + 72 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0r6 (e s ν : ℝ) : ℝ :=
  8 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 88 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 152 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 72 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 8 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 104 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 328 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 376 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 144 * e ^ (2:ℕ) * s * ν ^ (10:ℕ) + 8 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 88 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) + 152 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 72 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 8 * s ^ (9:ℕ) * ν ^ (4:ℕ) - 88 * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 152 * s ^ (5:ℕ) * ν ^ (8:ℕ) - 72 * s ^ (3:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0r7 (e s ν : ℝ) : ℝ :=
  -(7 * e ^ (5:ℕ) * s ^ (7:ℕ)) - 95 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 249 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 33 * e ^ (5:ℕ) * s * ν ^ (6:ℕ)
  - 7 * e ^ (4:ℕ) * s ^ (8:ℕ) - 119 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 433 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 265 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 72 * e ^ (4:ℕ) * ν ^ (8:ℕ) - 30 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 270 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 610 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 114 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) - 6 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 110 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 562 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 274 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 72 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  - 23 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) - 175 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 361 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) - 81 * e * s * ν ^ (10:ℕ) + s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 9 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 129 * s ^ (4:ℕ) * ν ^ (8:ℕ) - 9 * s ^ (2:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0r8 (e s ν : ℝ) : ℝ :=
  14 * e ^ (4:ℕ) * s ^ (7:ℕ) + 190 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 498 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 66 * e ^ (4:ℕ) * s * ν ^ (6:ℕ)
  + 14 * e ^ (3:ℕ) * s ^ (8:ℕ) + 226 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 818 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 822 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 216 * e ^ (3:ℕ) * ν ^ (8:ℕ) + 34 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 302 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 1014 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 234 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) - 2 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 30 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 210 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 310 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) + 72 * e * ν ^ (10:ℕ) - 12 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 48 * s ^ (5:ℕ) * ν ^ (6:ℕ) + 292 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 72 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u0r9 (e s ν : ℝ) : ℝ :=
  -(7 * e ^ (3:ℕ) * s ^ (7:ℕ)) - 95 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 249 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 33 * e ^ (3:ℕ) * s * ν ^ (6:ℕ)
  - 7 * e ^ (2:ℕ) * s ^ (8:ℕ) - 107 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 385 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 557 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 144 * e ^ (2:ℕ) * ν ^ (8:ℕ) - 5 * e * s ^ (7:ℕ) * ν ^ (2:ℕ) - 41 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 275 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 111 * e * s * ν ^ (8:ℕ) + 7 * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 95 * s ^ (6:ℕ) * ν ^ (4:ℕ) + 249 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 33 * s ^ (2:ℕ) * ν ^ (8:ℕ)
/-- Real part of the numerator of `xD12_0`. -/
def qxD12_0R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD12u0r0 e s ν * k ^ (2:ℕ) + pxD12u0r1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD12u0r2 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxD12u0r3 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxD12u0r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxD12u0r5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxD12u0r6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxD12u0r7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD12u0r8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxD12u0r9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xD12_0`. -/
def qxD12_0I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD12u0i0 e s ν * k ^ (2:ℕ) + pxD12u0i1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD12u0i2 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxD12u0i3 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxD12u0i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxD12u0i5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxD12u0i6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxD12u0i7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD12u0i8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxD12u0i9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xD12_0`. -/
def qxD12_0D (_w c _e s ν : ℝ) : ℝ := 1152 * c * ν ^ (8:ℕ) * s * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) *
    (fS9 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c0 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0i0 e s ν =
      -(pD1qnr0 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pD1qnr0, pr2r0, pxD12u0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c1 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0i1 e s ν =
      -(pD1qnr1 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pD1qnr1, pr2r0, pxD12u0i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c2 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0i2 e s ν =
      -(pD1qnr2 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pD1qnr2, pr2r0, pxD12u0i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c3 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0i3 e s ν =
      -(pD1qnr3 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pD1qnr3, pr2r0, pxD12u0i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c4 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0i4 e s ν =
      -(pD1qnr4 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pD1qnr4, pr2r0, pxD12u0i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c5 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0i5 e s ν =
      -(pD1qnr5 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pD1qnr5, pr2r0, pxD12u0i5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c6 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0i6 e s ν =
      -(pD1qnu1r1 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pD1qnu1r1, pr2r0, pxD12u0i6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c7 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0i7 e s ν =
      -(pD1qnr7 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pD1qnr7, pr2r0, pxD12u0i7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c8 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0i8 e s ν =
      -(pD1qnr8 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pD1qnr8, pr2r0, pxD12u0i8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c9 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0i9 e s ν =
      -(pD1qnr9 e s ν * pr2r0 e s ν)) := by
  simp only [fEN, pD1qnr9, pr2r0, pxD12u0i9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c10 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0r0 e s ν =
      pD1qni0 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pD1qni0, pr2r0, pxD12u0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c11 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0r1 e s ν =
      pD1qni1 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pD1qni1, pr2r0, pxD12u0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c12 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0r2 e s ν =
      pD1qni2 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pD1qni2, pr2r0, pxD12u0r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c13 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0r3 e s ν =
      pD1qni3 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pD1qni3, pr2r0, pxD12u0r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c14 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0r4 e s ν =
      pD1qni4 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pD1qni4, pr2r0, pxD12u0r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c15 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0r5 e s ν =
      pD1qni5 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pD1qni5, pr2r0, pxD12u0r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c16 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0r6 e s ν =
      pD1qnu1i1 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pD1qnu1i1, pr2r0, pxD12u0r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c17 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0r7 e s ν =
      pD1qni7 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pD1qni7, pr2r0, pxD12u0r7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c18 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0r8 e s ν =
      pD1qni8 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pD1qni8, pr2r0, pxD12u0r8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem ixD12u0c19 (e s ν : ℝ) :
    ((fEN e ν) * pxD12u0r9 e s ν =
      pD1qni9 e s ν * pr2r0 e s ν) := by
  simp only [fEN, pD1qni9, pr2r0, pxD12u0r9]; ring
/-- The real part of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem axD12u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD12_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fEN e ν)) =
      qD1qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qD1qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD12u0c10_0 := ixD12u0c10 e s ν
  have hixD12u0c11_0 := ixD12u0c11 e s ν
  have hixD12u0c12_0 := ixD12u0c12 e s ν
  have hixD12u0c13_0 := ixD12u0c13 e s ν
  have hixD12u0c14_0 := ixD12u0c14 e s ν
  have hixD12u0c15_0 := ixD12u0c15 e s ν
  have hixD12u0c16_0 := ixD12u0c16 e s ν
  have hixD12u0c17_0 := ixD12u0c17 e s ν
  have hixD12u0c18_0 := ixD12u0c18 e s ν
  have hixD12u0c19_0 := ixD12u0c19 e s ν
  simp only [qD1qI, qD1qR, qr2I, qr2R, qxD12_0R]
  linear_combination k ^ (2:ℕ) * hixD12u0c10_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixD12u0c11_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD12u0c12_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixD12u0c13_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD12u0c14_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD12u0c15_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD12u0c16_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD12u0c17_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD12u0c18_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD12u0c19_0
/-- The imaginary part of the step `xD12_0`. -/
@[tmio M, powerlib_domain] private theorem axD12u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD12_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fEN e ν)) =
      -(qD1qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
      + qD1qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD12u0c0_0 := ixD12u0c0 e s ν
  have hixD12u0c1_0 := ixD12u0c1 e s ν
  have hixD12u0c2_0 := ixD12u0c2 e s ν
  have hixD12u0c3_0 := ixD12u0c3 e s ν
  have hixD12u0c4_0 := ixD12u0c4 e s ν
  have hixD12u0c5_0 := ixD12u0c5 e s ν
  have hixD12u0c6_0 := ixD12u0c6 e s ν
  have hixD12u0c7_0 := ixD12u0c7 e s ν
  have hixD12u0c8_0 := ixD12u0c8 e s ν
  have hixD12u0c9_0 := ixD12u0c9 e s ν
  simp only [qD1qI, qD1qR, qr2I, qr2R, qxD12_0I]
  linear_combination k ^ (2:ℕ) * hixD12u0c0_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixD12u0c1_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD12u0c2_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixD12u0c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD12u0c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD12u0c5_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD12u0c6_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD12u0c7_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD12u0c8_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD12u0c9_0
/-- The closed form of the step `xD12_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD12u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_D1q x_r2 : ℂ) (hX : X = (1:ℂ) * x_D1q * star x_r2) (h_D1q : x_D1q * ((qD1qD w c e s ν : ℝ) :
    ℂ) = ((qD1qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD1qI w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) (h_r2 : x_r2 * ((qr2D w c e s ν : ℝ) : ℂ) = ((qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) + ((qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD12_0D w c e s ν : ℝ) : ℂ) = ((qxD12_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD12_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fEN e ν : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fEN e ν) : ℝ) ≠ 0 := fEN_ne e hν
    exact_mod_cast h
  have hs_r2 := rep_star h_r2
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD12u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD12u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD12_0D w c e s ν * ((fEN e ν)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qD1qD w c e s ν * qr2D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qD1qD, qr2D, qxD12_0D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_D1q * star x_r2) * hD0 + ((1:ℂ) * star x_r2 * ((qr2D w c e s ν :
      ℝ) : ℂ)) * h_D1q + ((1:ℂ) * (((qD1qR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD1qI w c
      e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * hs_r2 - hr - I * hi + ((-1:ℂ) * ((qD1qI w c e s
      ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1i0 (e s ν : ℝ) : ℝ :=
  432 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) + 4896 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  + 6192 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) - 25920 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 720 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ) + 6912 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 5616 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ) - 84384 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ)
  + 10368 * e ^ (4:ℕ) * s * ν ^ (15:ℕ) + 288 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 1728 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ) - 15840 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 72576 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ) - 2016 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 25920 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ) - 68832 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ)
  + 10368 * e ^ (2:ℕ) * s * ν ^ (17:ℕ) + 288 * e * s ^ (10:ℕ) * ν ^ (9:ℕ)
  + 1296 * e * s ^ (8:ℕ) * ν ^ (11:ℕ) - 20736 * e * s ^ (6:ℕ) * ν ^ (13:ℕ)
  - 78768 * e * s ^ (4:ℕ) * ν ^ (15:ℕ) + 25920 * e * s ^ (2:ℕ) * ν ^ (17:ℕ)
  - 720 * s ^ (9:ℕ) * ν ^ (11:ℕ) - 8928 * s ^ (7:ℕ) * ν ^ (13:ℕ) - 20304 * s ^ (5:ℕ) * ν ^ (15:ℕ)
  + 15552 * s ^ (3:ℕ) * ν ^ (17:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1i1 (e s ν : ℝ) : ℝ :=
  48 * e ^ (9:ℕ) * s ^ (6:ℕ) * ν + 640 * e ^ (9:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 880 * e ^ (9:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 288 * e ^ (9:ℕ) * ν ^ (7:ℕ)
  + 160 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν + 2192 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 3136 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 1104 * e ^ (8:ℕ) * s * ν ^ (7:ℕ)
  + 192 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν + 2708 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 3592 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 788 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 288 * e ^ (7:ℕ) * ν ^ (9:ℕ) + 96 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν
  + 1500 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 2408 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 764 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 240 * e ^ (6:ℕ) * s * ν ^ (9:ℕ)
  + 16 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν + 476 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 2660 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 980 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 2660 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 1440 * e ^ (5:ℕ) * ν ^ (11:ℕ)
  + 164 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 2084 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 1460 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 6596 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 3216 * e ^ (4:ℕ) * s * ν ^ (11:ℕ) + 32 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 568 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 1460 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 4528 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 3396 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 864 * e ^ (3:ℕ) * ν ^ (13:ℕ) + 88 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 452 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) - 1808 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 4044 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 1872 * e ^ (2:ℕ) * s * ν ^ (13:ℕ)
  + 16 * e * s ^ (10:ℕ) * ν ^ (5:ℕ) + 284 * e * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 1460 * e * s ^ (6:ℕ) * ν ^ (9:ℕ) - 2556 * e * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 828 * e * s ^ (2:ℕ) * ν ^ (13:ℕ) + 20 * s ^ (9:ℕ) * ν ^ (7:ℕ) - 292 * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 132 * s ^ (5:ℕ) * ν ^ (11:ℕ) + 180 * s ^ (3:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1i2 (e s ν : ℝ) : ℝ :=
  24 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 264 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 456 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 216 * e ^ (6:ℕ) * s * ν ^ (9:ℕ)
  + 64 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 704 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 1216 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 576 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 56 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 600 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 888 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 200 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 144 * e ^ (4:ℕ) * s * ν ^ (11:ℕ) + 16 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 160 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 128 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 160 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 144 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 16 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) + 136 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 136 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) - 616 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  - 360 * e ^ (2:ℕ) * s * ν ^ (13:ℕ) + 16 * e * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 96 * e * s ^ (8:ℕ) * ν ^ (7:ℕ) - 576 * e * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 1376 * e * s ^ (4:ℕ) * ν ^ (11:ℕ) - 720 * e * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 40 * s ^ (9:ℕ) * ν ^ (7:ℕ) - 440 * s ^ (7:ℕ) * ν ^ (9:ℕ) - 760 * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 360 * s ^ (3:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1i3 (e s ν : ℝ) : ℝ :=
  48 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν + 640 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 880 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 288 * e ^ (7:ℕ) * ν ^ (7:ℕ)
  + 120 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν + 1688 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 2504 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 936 * e ^ (6:ℕ) * s * ν ^ (7:ℕ)
  + 96 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν + 1496 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 2576 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 1176 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 24 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν + 544 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 1848 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 1520 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 192 * e ^ (4:ℕ) * s * ν ^ (9:ℕ) + 128 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 1312 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 928 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 544 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 288 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  + 32 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 440 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 216 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 1368 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 744 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 32 * e * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 136 * e * s ^ (6:ℕ) * ν ^ (7:ℕ) - 1008 * e * s ^ (4:ℕ) * ν ^ (9:ℕ)
  - 840 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 8 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 16 * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 376 * s ^ (5:ℕ) * ν ^ (9:ℕ) - 384 * s ^ (3:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1i4 (e s ν : ℝ) : ℝ :=
  8 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 88 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 152 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 72 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  + 16 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 176 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 304 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 144 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 8 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 96 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 240 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 224 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 72 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 16 * e * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 176 * e * s ^ (6:ℕ) * ν ^ (7:ℕ) + 304 * e * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 144 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 8 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 88 * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 152 * s ^ (5:ℕ) * ν ^ (9:ℕ) + 72 * s ^ (3:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1i5 (e s ν : ℝ) : ℝ :=
  -(48 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν) - 640 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 880 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 288 * e ^ (6:ℕ) * ν ^ (7:ℕ)
  - 98 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν - 1318 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 1958 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 738 * e ^ (5:ℕ) * s * ν ^ (7:ℕ)
  - 55 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν - 765 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 1301 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 591 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 5 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν - 171 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 1219 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 1497 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 444 * e ^ (3:ℕ) * s * ν ^ (9:ℕ) - 77 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 903 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 711 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 403 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 288 * e ^ (2:ℕ) * ν ^ (11:ℕ)
  - 5 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) - 73 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 99 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) + 461 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) + 294 * e * s * ν ^ (11:ℕ)
  - 22 * s ^ (8:ℕ) * ν ^ (5:ℕ) - 186 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 50 * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 114 * s ^ (2:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1i6 (e s ν : ℝ) : ℝ :=
  -(8 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)) - 88 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 152 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 72 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 8 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 88 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 152 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 72 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 8 * e * s ^ (7:ℕ) * ν ^ (5:ℕ) - 88 * e * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 152 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) - 72 * e * s * ν ^ (11:ℕ) - 8 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 88 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 152 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 72 * s ^ (2:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1i7 (e s ν : ℝ) : ℝ :=
  12 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν + 160 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 220 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 72 * e ^ (5:ℕ) * ν ^ (7:ℕ)
  + 20 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν + 296 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 468 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 192 * e ^ (4:ℕ) * s * ν ^ (7:ℕ)
  + 8 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν + 168 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 512 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 424 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 72 * e ^ (3:ℕ) * ν ^ (9:ℕ) + 40 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 400 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 552 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  + 192 * e ^ (2:ℕ) * s * ν ^ (9:ℕ) + 8 * e * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 156 * e * s ^ (6:ℕ) * ν ^ (5:ℕ) + 352 * e * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 204 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 20 * s ^ (7:ℕ) * ν ^ (5:ℕ) + 104 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 84 * s ^ (3:ℕ) * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1i8 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν) - 320 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 440 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 144 * e ^ (4:ℕ) * ν ^ (7:ℕ)
  - 29 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν - 407 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 663 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 285 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  - 9 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν - 155 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 619 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 617 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 144 * e ^ (2:ℕ) * ν ^ (9:ℕ) - 29 * e * s ^ (7:ℕ) * ν ^ (3:ℕ) - 407 * e * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 663 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 285 * e * s * ν ^ (9:ℕ) - 9 * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 131 * s ^ (6:ℕ) * ν ^ (5:ℕ) - 299 * s ^ (4:ℕ) * ν ^ (7:ℕ) - 177 * s ^ (2:ℕ) * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1i9 (e s ν : ℝ) : ℝ :=
  12 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν + 160 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 220 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 72 * e ^ (3:ℕ) * ν ^ (7:ℕ)
  + 9 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν + 111 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 195 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 93 * e ^ (2:ℕ) * s * ν ^ (7:ℕ)
  + 12 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) + 160 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 220 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) + 72 * e * ν ^ (9:ℕ) + 9 * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 111 * s ^ (5:ℕ) * ν ^ (5:ℕ) + 195 * s ^ (3:ℕ) * ν ^ (7:ℕ) + 93 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1r0 (e s ν : ℝ) : ℝ :=
  -(72 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ)) - 72 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 8424 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) + 28296 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 7776 * e ^ (5:ℕ) * s * ν ^ (14:ℕ) - 72 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ)
  + 1080 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ) + 22248 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ)
  + 54792 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ) - 49248 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ)
  + 1296 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ) + 15696 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 31536 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) - 43344 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 5184 * e ^ (3:ℕ) * s * ν ^ (16:ℕ) + 144 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 3024 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) + 18864 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 24624 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 46656 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 1368 * e * s ^ (9:ℕ) * ν ^ (10:ℕ) + 15768 * e * s ^ (7:ℕ) * ν ^ (12:ℕ)
  + 23112 * e * s ^ (5:ℕ) * ν ^ (14:ℕ) - 71640 * e * s ^ (3:ℕ) * ν ^ (16:ℕ)
  + 2592 * e * s * ν ^ (18:ℕ) + 216 * s ^ (10:ℕ) * ν ^ (10:ℕ) + 1944 * s ^ (8:ℕ) * ν ^ (12:ℕ)
  - 3384 * s ^ (6:ℕ) * ν ^ (14:ℕ) - 30168 * s ^ (4:ℕ) * ν ^ (16:ℕ) + 2592 * s ^ (2:ℕ) * ν ^ (18:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1r1 (e s ν : ℝ) : ℝ :=
  -(36 * e ^ (9:ℕ) * s ^ (7:ℕ)) - 444 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 780 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 372 * e ^ (9:ℕ) * s * ν ^ (6:ℕ)
  - 108 * e ^ (8:ℕ) * s ^ (8:ℕ) - 1348 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 2228 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 844 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 144 * e ^ (8:ℕ) * ν ^ (8:ℕ) - 108 * e ^ (7:ℕ) * s ^ (9:ℕ)
  - 1353 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 1623 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 381 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 759 * e ^ (7:ℕ) * s * ν ^ (8:ℕ)
  - 36 * e ^ (6:ℕ) * s ^ (10:ℕ) - 519 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 617 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 35 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 25 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 144 * e ^ (6:ℕ) * ν ^ (10:ℕ)
  - 151 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 1304 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 718 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 1872 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 1437 * e ^ (5:ℕ) * s * ν ^ (10:ℕ) - 81 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 834 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 1640 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 4738 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 1625 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 720 * e ^ (4:ℕ) * ν ^ (12:ℕ) - 26 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  + 1163 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) + 2089 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 585 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 315 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  - 54 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) - 351 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 891 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 2187 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 567 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) - 432 * e ^ (2:ℕ) * ν ^ (14:ℕ)
  + 17 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) + 1150 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 1628 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) - 126 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 621 * e * s * ν ^ (14:ℕ) - 9 * s ^ (10:ℕ) * ν ^ (6:ℕ) + 72 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 18 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 288 * s ^ (4:ℕ) * ν ^ (12:ℕ) - 189 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1r2 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)) - 264 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 456 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 216 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 48 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 512 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 736 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 128 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 144 * e ^ (5:ℕ) * s * ν ^ (10:ℕ) - 24 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 216 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 72 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 696 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 432 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 32 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 352 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 608 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) - 288 * e ^ (3:ℕ) * s * ν ^ (12:ℕ)
  - 32 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) - 328 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 344 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 168 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 216 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) + 48 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  + 480 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) + 384 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  - 480 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) - 432 * e * s * ν ^ (14:ℕ) - 8 * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 136 * s ^ (8:ℕ) * ν ^ (8:ℕ) - 680 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 984 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  - 432 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1r3 (e s ν : ℝ) : ℝ :=
  -(36 * e ^ (7:ℕ) * s ^ (7:ℕ)) - 444 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 780 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 372 * e ^ (7:ℕ) * s * ν ^ (6:ℕ)
  - 72 * e ^ (6:ℕ) * s ^ (8:ℕ) - 912 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 1392 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 336 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 216 * e ^ (6:ℕ) * ν ^ (8:ℕ) - 36 * e ^ (5:ℕ) * s ^ (9:ℕ)
  - 494 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 394 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 550 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 486 * e ^ (5:ℕ) * s * ν ^ (8:ℕ)
  - 82 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 382 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 662 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 506 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 144 * e ^ (4:ℕ) * ν ^ (10:ℕ) - 56 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 592 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 608 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 336 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 408 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  - 12 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 436 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 548 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 260 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 360 * e ^ (2:ℕ) * ν ^ (12:ℕ) - 20 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 134 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) - 658 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  - 994 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) - 450 * e * s * ν ^ (12:ℕ) - 2 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 94 * s ^ (6:ℕ) * ν ^ (8:ℕ) - 182 * s ^ (4:ℕ) * ν ^ (10:ℕ) - 90 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1r4 (e s ν : ℝ) : ℝ :=
  -(8 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)) - 88 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 152 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 72 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 8 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 80 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 64 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 80 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 72 * e ^ (3:ℕ) * s * ν ^ (10:ℕ) - 8 * e * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 80 * e * s ^ (7:ℕ) * ν ^ (6:ℕ) - 64 * e * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 80 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 72 * e * s * ν ^ (12:ℕ) + 8 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 88 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 152 * s ^ (4:ℕ) * ν ^ (10:ℕ) + 72 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1r5 (e s ν : ℝ) : ℝ :=
  36 * e ^ (6:ℕ) * s ^ (7:ℕ) + 444 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 780 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 372 * e ^ (6:ℕ) * s * ν ^ (6:ℕ)
  + 54 * e ^ (5:ℕ) * s ^ (8:ℕ) + 650 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 794 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 18 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 216 * e ^ (5:ℕ) * ν ^ (8:ℕ) + 18 * e ^ (4:ℕ) * s ^ (9:ℕ)
  + 199 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 127 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 587 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 279 * e ^ (4:ℕ) * s * ν ^ (8:ℕ)
  + 75 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 817 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 1617 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 1019 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 144 * e ^ (3:ℕ) * ν ^ (10:ℕ) + 31 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 315 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 169 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 1095 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 642 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 21 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) + 167 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 823 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) + 1037 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) + 360 * e * ν ^ (12:ℕ)
  + 13 * s ^ (9:ℕ) * ν ^ (4:ℕ) + 152 * s ^ (7:ℕ) * ν ^ (6:ℕ) + 402 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 272 * s ^ (3:ℕ) * ν ^ (10:ℕ) + 9 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1r6 (e s ν : ℝ) : ℝ :=
  8 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 88 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 152 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 72 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 8 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 88 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 152 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 72 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  + 8 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) + 88 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 152 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) + 72 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 8 * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 88 * s ^ (5:ℕ) * ν ^ (8:ℕ) - 152 * s ^ (3:ℕ) * ν ^ (10:ℕ) - 72 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1r7 (e s ν : ℝ) : ℝ :=
  -(9 * e ^ (5:ℕ) * s ^ (7:ℕ)) - 111 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 195 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 93 * e ^ (5:ℕ) * s * ν ^ (6:ℕ)
  - 9 * e ^ (4:ℕ) * s ^ (8:ℕ) - 119 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 139 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 43 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 72 * e ^ (4:ℕ) * ν ^ (8:ℕ) - 18 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 30 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 6 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 6 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) - 10 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 94 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 86 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 70 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 72 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  - 9 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) + 81 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 189 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 99 * e * s * ν ^ (10:ℕ) - s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 25 * s ^ (6:ℕ) * ν ^ (6:ℕ) + 53 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 27 * s ^ (2:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1r8 (e s ν : ℝ) : ℝ :=
  18 * e ^ (4:ℕ) * s ^ (7:ℕ) + 222 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 390 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 186 * e ^ (4:ℕ) * s * ν ^ (6:ℕ)
  + 9 * e ^ (3:ℕ) * s ^ (8:ℕ) + 107 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 21 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 263 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 144 * e ^ (3:ℕ) * ν ^ (8:ℕ) + 7 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 37 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 117 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 87 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) + 9 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 107 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) - 21 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 263 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 144 * e * ν ^ (10:ℕ) - 11 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 185 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 273 * s ^ (3:ℕ) * ν ^ (8:ℕ) - 99 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12u1r9 (e s ν : ℝ) : ℝ :=
  -(9 * e ^ (3:ℕ) * s ^ (7:ℕ)) - 111 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 195 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 93 * e ^ (3:ℕ) * s * ν ^ (6:ℕ)
  + 12 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ) + 160 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 220 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) + 72 * e ^ (2:ℕ) * ν ^ (8:ℕ)
  - 9 * e * s ^ (7:ℕ) * ν ^ (2:ℕ) - 111 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 195 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 93 * e * s * ν ^ (8:ℕ) + 12 * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 160 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 220 * s ^ (2:ℕ) * ν ^ (8:ℕ) + 72 * ν ^ (10:ℕ)
/-- Real part of the numerator of `xD12_1`. -/
def qxD12_1R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD12u1r0 e s ν * k ^ (2:ℕ) + pxD12u1r1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD12u1r2 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxD12u1r3 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxD12u1r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxD12u1r5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxD12u1r6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxD12u1r7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD12u1r8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxD12u1r9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xD12_1`. -/
def qxD12_1I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD12u1i0 e s ν * k ^ (2:ℕ) + pxD12u1i1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD12u1i2 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxD12u1i3 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxD12u1i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxD12u1i5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxD12u1i6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxD12u1i7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD12u1i8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxD12u1i9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xD12_1`. -/
def qxD12_1D (_w c _e s ν : ℝ) : ℝ := 288 * c * ν ^ (6:ℕ) * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) *
    (fS9 s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c0 (e s ν : ℝ) :
    ((fES e s) * pxD12u1i0 e s ν =
      pD1yi0 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yi0, pr2r0, pxD12u1i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c1 (e s ν : ℝ) :
    ((fES e s) * pxD12u1i1 e s ν =
      pD1yi1 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yi1, pr2r0, pxD12u1i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c2 (e s ν : ℝ) :
    ((fES e s) * pxD12u1i2 e s ν =
      pD1yi2 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yi2, pr2r0, pxD12u1i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c3 (e s ν : ℝ) :
    ((fES e s) * pxD12u1i3 e s ν =
      pD1yi3 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yi3, pr2r0, pxD12u1i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c4 (e s ν : ℝ) :
    ((fES e s) * pxD12u1i4 e s ν =
      pD1yi4 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yi4, pr2r0, pxD12u1i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c5 (e s ν : ℝ) :
    ((fES e s) * pxD12u1i5 e s ν =
      pD1yi5 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yi5, pr2r0, pxD12u1i5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c6 (e s ν : ℝ) :
    ((fES e s) * pxD12u1i6 e s ν =
      -(pa2u0r4 e s ν * pr2r0 e s ν)) := by
  simp only [fES, pa2u0r4, pr2r0, pxD12u1i6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c7 (e s ν : ℝ) :
    ((fES e s) * pxD12u1i7 e s ν =
      pD1yi7 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yi7, pr2r0, pxD12u1i7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c8 (e s ν : ℝ) :
    ((fES e s) * pxD12u1i8 e s ν =
      pD1yi8 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yi8, pr2r0, pxD12u1i8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c9 (e s ν : ℝ) :
    ((fES e s) * pxD12u1i9 e s ν =
      pD1yi9 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yi9, pr2r0, pxD12u1i9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c10 (e s ν : ℝ) :
    ((fES e s) * pxD12u1r0 e s ν =
      pD1yr0 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yr0, pr2r0, pxD12u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c11 (e s ν : ℝ) :
    ((fES e s) * pxD12u1r1 e s ν =
      pD1yr1 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yr1, pr2r0, pxD12u1r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c12 (e s ν : ℝ) :
    ((fES e s) * pxD12u1r2 e s ν =
      pD1yr2 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yr2, pr2r0, pxD12u1r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c13 (e s ν : ℝ) :
    ((fES e s) * pxD12u1r3 e s ν =
      pD1yr3 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yr3, pr2r0, pxD12u1r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c14 (e s ν : ℝ) :
    ((fES e s) * pxD12u1r4 e s ν =
      pD1yr4 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yr4, pr2r0, pxD12u1r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c15 (e s ν : ℝ) :
    ((fES e s) * pxD12u1r5 e s ν =
      pD1yr5 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yr5, pr2r0, pxD12u1r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c16 (e s ν : ℝ) :
    ((fES e s) * pxD12u1r6 e s ν =
      pa2u0i4 e s ν * pr2r0 e s ν) := by
  simp only [fES, pa2u0i4, pr2r0, pxD12u1r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c17 (e s ν : ℝ) :
    ((fES e s) * pxD12u1r7 e s ν =
      pD1yr7 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yr7, pr2r0, pxD12u1r7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c18 (e s ν : ℝ) :
    ((fES e s) * pxD12u1r8 e s ν =
      pD1yr8 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yr8, pr2r0, pxD12u1r8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem ixD12u1c19 (e s ν : ℝ) :
    ((fES e s) * pxD12u1r9 e s ν =
      pD1yr9 e s ν * pr2r0 e s ν) := by
  simp only [fES, pD1yr9, pr2r0, pxD12u1r9]; ring
/-- The real part of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem axD12u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD12_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qD1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qD1yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD12u1c10_0 := ixD12u1c10 e s ν
  have hixD12u1c11_0 := ixD12u1c11 e s ν
  have hixD12u1c12_0 := ixD12u1c12 e s ν
  have hixD12u1c13_0 := ixD12u1c13 e s ν
  have hixD12u1c14_0 := ixD12u1c14 e s ν
  have hixD12u1c15_0 := ixD12u1c15 e s ν
  have hixD12u1c16_0 := ixD12u1c16 e s ν
  have hixD12u1c17_0 := ixD12u1c17 e s ν
  have hixD12u1c18_0 := ixD12u1c18 e s ν
  have hixD12u1c19_0 := ixD12u1c19 e s ν
  simp only [qD1yI, qD1yR, qp2I, qp2R, qxD12_1R]
  linear_combination k ^ (2:ℕ) * hixD12u1c10_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixD12u1c11_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD12u1c12_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixD12u1c13_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD12u1c14_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD12u1c15_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD12u1c16_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD12u1c17_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD12u1c18_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD12u1c19_0
/-- The imaginary part of the step `xD12_1`. -/
@[tmio M, powerlib_domain] private theorem axD12u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD12_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qD1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qD1yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD12u1c0_0 := ixD12u1c0 e s ν
  have hixD12u1c1_0 := ixD12u1c1 e s ν
  have hixD12u1c2_0 := ixD12u1c2 e s ν
  have hixD12u1c3_0 := ixD12u1c3 e s ν
  have hixD12u1c4_0 := ixD12u1c4 e s ν
  have hixD12u1c5_0 := ixD12u1c5 e s ν
  have hixD12u1c6_0 := ixD12u1c6 e s ν
  have hixD12u1c7_0 := ixD12u1c7 e s ν
  have hixD12u1c8_0 := ixD12u1c8 e s ν
  have hixD12u1c9_0 := ixD12u1c9 e s ν
  simp only [qD1yI, qD1yR, qp2I, qp2R, qxD12_1I]
  linear_combination k ^ (2:ℕ) * hixD12u1c0_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixD12u1c1_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD12u1c2_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixD12u1c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD12u1c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD12u1c5_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD12u1c6_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD12u1c7_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD12u1c8_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD12u1c9_0
/-- The closed form of the step `xD12_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD12u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hes : e + s ≠ 0)
    (X x_D1y x_p2 : ℂ) (hX : X = (1:ℂ) * x_D1y * x_p2) (h_D1y : x_D1y * ((qD1yD w c e s ν : ℝ) : ℂ)
    = ((qD1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD1yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V :
    ℝ) : ℂ) * I) (h_p2 : x_p2 * ((qp2D w c e s ν : ℝ) : ℂ) = ((qp2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) + ((qp2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxD12_1D w c e s ν : ℝ) : ℂ) = ((qxD12_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD12_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fES e s : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fES e s) : ℝ) ≠ 0 := fES_ne hes
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD12u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD12u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD12_1D w c e s ν * ((fES e s)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qD1yD w c e s ν * qp2D w
      c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qD1yD, qp2D, qxD12_1D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_D1y * x_p2) * hD0 + ((1:ℂ) * x_p2 * ((qp2D w c e s ν : ℝ) : ℂ)) *
      h_D1y + ((1:ℂ) * (((qD1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qD1yI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_p2 - hr - I * hi + ((1:ℂ) * ((qD1yI w c e s ν α β γ α₂ β₂
      γ₂ α₃ k V : ℝ) : ℂ) * ((qp2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) * Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12i0 (e s ν : ℝ) : ℝ :=
  144 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (7:ℕ) + 3888 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (9:ℕ)
  + 28656 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (11:ℕ) + 37008 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (13:ℕ)
  - 98496 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (15:ℕ) + 288 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (7:ℕ)
  + 7056 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (9:ℕ) + 43632 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 7056 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (13:ℕ) - 339408 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (15:ℕ)
  + 36288 * e ^ (4:ℕ) * s * ν ^ (17:ℕ) + 144 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (7:ℕ)
  + 3168 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (9:ℕ) + 13824 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (11:ℕ)
  - 60192 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (13:ℕ) - 297360 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (15:ℕ)
  - 5184 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (17:ℕ) + 144 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (9:ℕ)
  + 2016 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (11:ℕ) - 1152 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (13:ℕ)
  - 100512 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (15:ℕ) - 282384 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (17:ℕ)
  + 36288 * e ^ (2:ℕ) * s * ν ^ (19:ℕ) + 144 * e * s ^ (12:ℕ) * ν ^ (9:ℕ)
  + 3024 * e * s ^ (10:ℕ) * ν ^ (11:ℕ) + 9936 * e * s ^ (8:ℕ) * ν ^ (13:ℕ)
  - 88848 * e * s ^ (6:ℕ) * ν ^ (15:ℕ) - 334368 * e * s ^ (4:ℕ) * ν ^ (17:ℕ)
  + 93312 * e * s ^ (2:ℕ) * ν ^ (19:ℕ) - 144 * s ^ (11:ℕ) * ν ^ (11:ℕ)
  - 5040 * s ^ (9:ℕ) * ν ^ (13:ℕ) - 44784 * s ^ (7:ℕ) * ν ^ (15:ℕ)
  - 93456 * s ^ (5:ℕ) * ν ^ (17:ℕ) + 57024 * s ^ (3:ℕ) * ν ^ (19:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12i1 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (9:ℕ) * s ^ (8:ℕ) * ν) - 104 * e ^ (9:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 1240 * e ^ (9:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 2184 * e ^ (9:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 864 * e ^ (9:ℕ) * ν ^ (9:ℕ) - 56 * e ^ (8:ℕ) * s ^ (9:ℕ) * ν
  - 24 * e ^ (8:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 5256 * e ^ (8:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 8824 * e ^ (8:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 3600 * e ^ (8:ℕ) * s * ν ^ (9:ℕ)
  - 24 * e ^ (7:ℕ) * s ^ (10:ℕ) * ν + 578 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 8470 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 12326 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 3594 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 864 * e ^ (7:ℕ) * ν ^ (11:ℕ)
  + 24 * e ^ (6:ℕ) * s ^ (11:ℕ) * ν + 750 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  + 5674 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) + 8058 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 2102 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) - 1008 * e ^ (6:ℕ) * s * ν ^ (11:ℕ)
  + 16 * e ^ (5:ℕ) * s ^ (12:ℕ) * ν + 222 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 1480 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 7524 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 4024 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 6546 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 4320 * e ^ (5:ℕ) * ν ^ (13:ℕ) + 2 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 908 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) + 8072 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 1500 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) - 19754 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  - 11088 * e ^ (4:ℕ) * s * ν ^ (13:ℕ) + 32 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ)
  + 612 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ) + 2570 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ)
  - 4730 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ) - 15810 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 11682 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ) - 2592 * e ^ (3:ℕ) * ν ^ (15:ℕ)
  - 20 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) + 14 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 1330 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ) - 5094 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 12870 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) - 6480 * e ^ (2:ℕ) * s * ν ^ (15:ℕ)
  + 16 * e * s ^ (12:ℕ) * ν ^ (5:ℕ) + 366 * e * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 1692 * e * s ^ (8:ℕ) * ν ^ (9:ℕ) - 3680 * e * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 8748 * e * s ^ (4:ℕ) * ν ^ (13:ℕ) - 3726 * e * s ^ (2:ℕ) * ν ^ (15:ℕ)
  + 2 * s ^ (11:ℕ) * ν ^ (7:ℕ) - 88 * s ^ (9:ℕ) * ν ^ (9:ℕ) - 1044 * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 792 * s ^ (5:ℕ) * ν ^ (13:ℕ) + 162 * s ^ (3:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12i2 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)) - 192 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 336 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 1152 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 648 * e ^ (6:ℕ) * s * ν ^ (11:ℕ) - 32 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 128 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 1856 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 3968 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) + 2016 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 8 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ) + 336 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 2832 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ) + 4256 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 1320 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ) - 432 * e ^ (4:ℕ) * s * ν ^ (13:ℕ)
  + 16 * e ^ (3:ℕ) * s ^ (12:ℕ) * ν ^ (3:ℕ) + 208 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (5:ℕ)
  + 544 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (7:ℕ) - 480 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 1840 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (11:ℕ) - 1008 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (13:ℕ)
  - 48 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (5:ℕ) - 472 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (7:ℕ)
  - 416 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (9:ℕ) - 688 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (11:ℕ)
  - 1776 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (13:ℕ) - 1080 * e ^ (2:ℕ) * s * ν ^ (15:ℕ)
  + 16 * e * s ^ (12:ℕ) * ν ^ (5:ℕ) + 240 * e * s ^ (10:ℕ) * ν ^ (7:ℕ)
  + 672 * e * s ^ (8:ℕ) * ν ^ (9:ℕ) - 2336 * e * s ^ (6:ℕ) * ν ^ (11:ℕ)
  - 5808 * e * s ^ (4:ℕ) * ν ^ (13:ℕ) - 3024 * e * s ^ (2:ℕ) * ν ^ (15:ℕ)
  - 56 * s ^ (11:ℕ) * ν ^ (7:ℕ) - 832 * s ^ (9:ℕ) * ν ^ (9:ℕ) - 3440 * s ^ (7:ℕ) * ν ^ (11:ℕ)
  - 4608 * s ^ (5:ℕ) * ν ^ (13:ℕ) - 1944 * s ^ (3:ℕ) * ν ^ (15:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12i3 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (7:ℕ) * s ^ (8:ℕ) * ν) - 104 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 1240 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 2184 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 864 * e ^ (7:ℕ) * ν ^ (9:ℕ) - 24 * e ^ (6:ℕ) * s ^ (9:ℕ) * ν
  + 224 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 4784 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 7776 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 3240 * e ^ (6:ℕ) * s * ν ^ (9:ℕ)
  + 24 * e ^ (5:ℕ) * s ^ (10:ℕ) * ν + 796 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 6276 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 10004 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 4500 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 24 * e ^ (4:ℕ) * s ^ (11:ℕ) * ν
  + 452 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 2716 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 5740 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 3740 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 288 * e ^ (4:ℕ) * s * ν ^ (11:ℕ) + 16 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 512 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) + 3648 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 2912 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 1104 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 864 * e ^ (3:ℕ) * ν ^ (13:ℕ) + 32 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 512 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) + 1976 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  - 920 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) - 5368 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  - 2952 * e ^ (2:ℕ) * s * ν ^ (13:ℕ) - 8 * e * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 308 * e * s ^ (8:ℕ) * ν ^ (7:ℕ) - 2732 * e * s ^ (6:ℕ) * ν ^ (9:ℕ)
  - 5852 * e * s ^ (4:ℕ) * ν ^ (11:ℕ) - 3420 * e * s ^ (2:ℕ) * ν ^ (13:ℕ)
  + 8 * s ^ (11:ℕ) * ν ^ (5:ℕ) + 36 * s ^ (9:ℕ) * ν ^ (7:ℕ) - 516 * s ^ (7:ℕ) * ν ^ (9:ℕ)
  - 1876 * s ^ (5:ℕ) * ν ^ (11:ℕ) - 1332 * s ^ (3:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12i4 (e s ν : ℝ) : ℝ :=
  -(8 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)) - 64 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 112 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 384 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 216 * e ^ (4:ℕ) * s * ν ^ (11:ℕ) + 64 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 704 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 1216 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 576 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 8 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (3:ℕ)
  + 120 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (5:ℕ) + 528 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (7:ℕ)
  + 944 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (9:ℕ) + 744 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (11:ℕ)
  + 216 * e ^ (2:ℕ) * s * ν ^ (13:ℕ) + 64 * e * s ^ (8:ℕ) * ν ^ (7:ℕ)
  + 704 * e * s ^ (6:ℕ) * ν ^ (9:ℕ) + 1216 * e * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 576 * e * s ^ (2:ℕ) * ν ^ (13:ℕ) + 8 * s ^ (11:ℕ) * ν ^ (5:ℕ) + 128 * s ^ (9:ℕ) * ν ^ (7:ℕ)
  + 592 * s ^ (7:ℕ) * ν ^ (9:ℕ) + 832 * s ^ (5:ℕ) * ν ^ (11:ℕ) + 360 * s ^ (3:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12i5 (e s ν : ℝ) : ℝ :=
  24 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν + 104 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 1240 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 2184 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 864 * e ^ (6:ℕ) * ν ^ (9:ℕ) + 12 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν
  - 320 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 4232 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 6432 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 2532 * e ^ (5:ℕ) * s * ν ^ (9:ℕ)
  - 48 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν - 1024 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 5504 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 7904 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 3664 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 288 * e ^ (4:ℕ) * ν ^ (11:ℕ)
  - 36 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν - 538 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 2028 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 4944 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 5008 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) - 1590 * e ^ (3:ℕ) * s * ν ^ (11:ℕ)
  + 90 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ) + 836 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ)
  + 560 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ) + 1980 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ)
  + 3894 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ) + 1728 * e ^ (2:ℕ) * ν ^ (13:ℕ)
  + 28 * e * s ^ (11:ℕ) * ν ^ (3:ℕ) + 282 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 1172 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) + 3576 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 4368 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) + 1710 * e * s * ν ^ (13:ℕ) - 22 * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 100 * s ^ (8:ℕ) * ν ^ (7:ℕ) + 24 * s ^ (6:ℕ) * ν ^ (9:ℕ) + 516 * s ^ (4:ℕ) * ν ^ (11:ℕ)
  + 414 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12i6 (e s ν : ℝ) : ℝ :=
  8 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 64 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 112 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 384 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 216 * e ^ (3:ℕ) * s * ν ^ (11:ℕ) - 8 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 128 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (5:ℕ) - 592 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 832 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (9:ℕ) - 360 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (11:ℕ)
  - 16 * e * s ^ (11:ℕ) * ν ^ (3:ℕ) - 200 * e * s ^ (9:ℕ) * ν ^ (5:ℕ)
  - 608 * e * s ^ (7:ℕ) * ν ^ (7:ℕ) - 1040 * e * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 976 * e * s ^ (3:ℕ) * ν ^ (11:ℕ) - 360 * e * s * ν ^ (13:ℕ) - 8 * s ^ (10:ℕ) * ν ^ (5:ℕ)
  - 128 * s ^ (8:ℕ) * ν ^ (7:ℕ) - 592 * s ^ (6:ℕ) * ν ^ (9:ℕ) - 832 * s ^ (4:ℕ) * ν ^ (11:ℕ)
  - 360 * s ^ (2:ℕ) * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12i7 (e s ν : ℝ) : ℝ :=
  -(6 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν) - 26 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 310 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 546 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 216 * e ^ (5:ℕ) * ν ^ (9:ℕ) + 2 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  + 118 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 1078 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 1682 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 720 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  + 8 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν + 156 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 956 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 1948 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 1356 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 216 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  + 20 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) + 332 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 1580 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 1988 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 720 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 8 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 162 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 982 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 1638 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) + 810 * e * s ^ (2:ℕ) * ν ^ (11:ℕ)
  + 18 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 214 * s ^ (7:ℕ) * ν ^ (7:ℕ) + 502 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 306 * s ^ (3:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12i8 (e s ν : ℝ) : ℝ :=
  12 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν + 52 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 620 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 1092 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 432 * e ^ (4:ℕ) * ν ^ (9:ℕ) - 10 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν
  - 284 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 1880 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 2692 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 1086 * e ^ (3:ℕ) * s * ν ^ (9:ℕ)
  - 22 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν - 388 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 1800 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 3356 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 2498 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 576 * e ^ (2:ℕ) * ν ^ (11:ℕ)
  - 42 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) - 476 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 2264 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) - 3012 * e * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 1182 * e * s * ν ^ (11:ℕ) - 6 * s ^ (10:ℕ) * ν ^ (3:ℕ) - 128 * s ^ (8:ℕ) * ν ^ (5:ℕ)
  - 988 * s ^ (6:ℕ) * ν ^ (7:ℕ) - 1616 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 750 * s ^ (2:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12i9 (e s ν : ℝ) : ℝ :=
  -(6 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν) - 26 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 310 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 546 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 216 * e ^ (3:ℕ) * ν ^ (9:ℕ) + 8 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  + 166 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 802 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 1010 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 366 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  + 14 * e * s ^ (10:ℕ) * ν + 210 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) + 810 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 1534 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) + 1280 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 360 * e * ν ^ (11:ℕ)
  + 6 * s ^ (9:ℕ) * ν ^ (3:ℕ) + 110 * s ^ (7:ℕ) * ν ^ (5:ℕ) + 774 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 1114 * s ^ (3:ℕ) * ν ^ (9:ℕ) + 444 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12r0 (e s ν : ℝ) : ℝ :=
  -(144 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (8:ℕ)) + 1872 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 42768 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (12:ℕ) + 125424 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 25920 * e ^ (5:ℕ) * s * ν ^ (16:ℕ) + 144 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (8:ℕ)
  + 10800 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (10:ℕ) + 116208 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (12:ℕ)
  + 255888 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (14:ℕ) - 181440 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (16:ℕ)
  + 432 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (8:ℕ) + 11808 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (10:ℕ)
  + 92160 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (12:ℕ) + 171936 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (14:ℕ)
  - 145584 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (16:ℕ) - 15552 * e ^ (3:ℕ) * s * ν ^ (18:ℕ)
  + 144 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (8:ℕ) + 3168 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (10:ℕ)
  + 27648 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (12:ℕ) + 114912 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (14:ℕ)
  + 140400 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (16:ℕ) - 171072 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (18:ℕ)
  + 432 * e * s ^ (11:ℕ) * ν ^ (10:ℕ) + 11952 * e * s ^ (9:ℕ) * ν ^ (12:ℕ)
  + 90288 * e * s ^ (7:ℕ) * ν ^ (14:ℕ) + 129168 * e * s ^ (5:ℕ) * ν ^ (16:ℕ)
  - 271008 * e * s ^ (3:ℕ) * ν ^ (18:ℕ) + 10368 * e * s * ν ^ (20:ℕ)
  + 144 * s ^ (12:ℕ) * ν ^ (10:ℕ) + 3024 * s ^ (10:ℕ) * ν ^ (12:ℕ)
  + 16848 * s ^ (8:ℕ) * ν ^ (14:ℕ) - 1296 * s ^ (6:ℕ) * ν ^ (16:ℕ)
  - 115488 * s ^ (4:ℕ) * ν ^ (18:ℕ) + 10368 * s ^ (2:ℕ) * ν ^ (20:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12r1 (e s ν : ℝ) : ℝ :=
  -(28 * e ^ (9:ℕ) * s ^ (9:ℕ)) - 552 * e ^ (9:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 3152 * e ^ (9:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 4248 * e ^ (9:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 1620 * e ^ (9:ℕ) * s * ν ^ (8:ℕ) - 84 * e ^ (8:ℕ) * s ^ (10:ℕ)
  - 1704 * e ^ (8:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 9936 * e ^ (8:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 13128 * e ^ (8:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 4380 * e ^ (8:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 432 * e ^ (8:ℕ) * ν ^ (10:ℕ) - 84 * e ^ (7:ℕ) * s ^ (11:ℕ)
  - 1779 * e ^ (7:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 10450 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 11180 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 374 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 2799 * e ^ (7:ℕ) * s * ν ^ (10:ℕ) - 28 * e ^ (6:ℕ) * s ^ (12:ℕ)
  - 717 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) - 4862 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 6228 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 1158 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 465 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 432 * e ^ (6:ℕ) * ν ^ (12:ℕ)
  - 153 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ) - 2367 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 9266 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ) - 1942 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 12139 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ) + 7029 * e ^ (5:ℕ) * s * ν ^ (12:ℕ)
  - 63 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ) - 1231 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 4994 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 11822 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 28017 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 10209 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 2160 * e ^ (4:ℕ) * ν ^ (14:ℕ) - 102 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 181 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) + 8306 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 15992 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) + 8516 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  + 909 * e ^ (3:ℕ) * s * ν ^ (14:ℕ) - 42 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  - 551 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) - 778 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  + 8632 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) + 15156 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 4959 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) - 1296 * e ^ (2:ℕ) * ν ^ (16:ℕ)
  - 33 * e * s ^ (11:ℕ) * ν ^ (6:ℕ) + 435 * e * s ^ (9:ℕ) * ν ^ (8:ℕ)
  + 7674 * e * s ^ (7:ℕ) * ν ^ (10:ℕ) + 9906 * e * s ^ (5:ℕ) * ν ^ (12:ℕ)
  + 999 * e * s ^ (3:ℕ) * ν ^ (14:ℕ) - 1701 * e * s * ν ^ (16:ℕ) - 7 * s ^ (12:ℕ) * ν ^ (6:ℕ)
  + 47 * s ^ (10:ℕ) * ν ^ (8:ℕ) + 1058 * s ^ (8:ℕ) * ν ^ (10:ℕ) + 518 * s ^ (6:ℕ) * ν ^ (12:ℕ)
  - 891 * s ^ (4:ℕ) * ν ^ (14:ℕ) - 405 * s ^ (2:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12r2 (e s ν : ℝ) : ℝ :=
  -(24 * e ^ (6:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)) - 384 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 1776 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 2496 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 1080 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 48 * e ^ (5:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 784 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 3680 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 4768 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 1392 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 432 * e ^ (5:ℕ) * s * ν ^ (12:ℕ) - 24 * e ^ (4:ℕ) * s ^ (12:ℕ) * ν ^ (2:ℕ)
  - 400 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ) - 1776 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ)
  - 864 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ) + 2120 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 1584 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ) - 32 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 352 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (6:ℕ) - 704 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 1344 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (10:ℕ) - 1824 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 864 * e ^ (3:ℕ) * s * ν ^ (14:ℕ) - 32 * e ^ (2:ℕ) * s ^ (12:ℕ) * ν ^ (4:ℕ)
  - 456 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (6:ℕ) - 1600 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 592 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (10:ℕ) + 1952 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 1368 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (14:ℕ) + 16 * e * s ^ (11:ℕ) * ν ^ (6:ℕ)
  + 432 * e * s ^ (9:ℕ) * ν ^ (8:ℕ) + 2976 * e * s ^ (7:ℕ) * ν ^ (10:ℕ)
  + 3424 * e * s ^ (5:ℕ) * ν ^ (12:ℕ) - 432 * e * s ^ (3:ℕ) * ν ^ (14:ℕ)
  - 1296 * e * s * ν ^ (16:ℕ) - 8 * s ^ (12:ℕ) * ν ^ (6:ℕ) - 80 * s ^ (10:ℕ) * ν ^ (8:ℕ)
  - 208 * s ^ (8:ℕ) * ν ^ (10:ℕ) - 1504 * s ^ (6:ℕ) * ν ^ (12:ℕ) - 2664 * s ^ (4:ℕ) * ν ^ (14:ℕ)
  - 1296 * s ^ (2:ℕ) * ν ^ (16:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12r3 (e s ν : ℝ) : ℝ :=
  -(28 * e ^ (7:ℕ) * s ^ (9:ℕ)) - 552 * e ^ (7:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 3152 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 4248 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 1620 * e ^ (7:ℕ) * s * ν ^ (8:ℕ) - 56 * e ^ (6:ℕ) * s ^ (10:ℕ)
  - 1176 * e ^ (6:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 7024 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 9072 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 2520 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 648 * e ^ (6:ℕ) * ν ^ (10:ℕ) - 28 * e ^ (5:ℕ) * s ^ (11:ℕ)
  - 694 * e ^ (5:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 4580 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 5440 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 32 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 1494 * e ^ (5:ℕ) * s * ν ^ (10:ℕ) - 110 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  - 1476 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) - 4904 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 4972 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 1866 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 432 * e ^ (4:ℕ) * ν ^ (12:ℕ) - 40 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 840 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 4720 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 3376 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 2200 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 1656 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) - 84 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 576 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) + 2048 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 3896 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) + 276 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 1080 * e ^ (2:ℕ) * ν ^ (14:ℕ) - 12 * e * s ^ (11:ℕ) * ν ^ (4:ℕ)
  - 174 * e * s ^ (9:ℕ) * ν ^ (6:ℕ) - 692 * e * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 1088 * e * s ^ (5:ℕ) * ν ^ (10:ℕ) - 2016 * e * s ^ (3:ℕ) * ν ^ (12:ℕ)
  - 1458 * e * s * ν ^ (14:ℕ) - 30 * s ^ (10:ℕ) * ν ^ (6:ℕ) - 276 * s ^ (8:ℕ) * ν ^ (8:ℕ)
  - 72 * s ^ (6:ℕ) * ν ^ (10:ℕ) - 204 * s ^ (4:ℕ) * ν ^ (12:ℕ) - 378 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12r4 (e s ν : ℝ) : ℝ :=
  -(8 * e ^ (4:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)) - 128 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 592 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 832 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 360 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 8 * e ^ (3:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  - 136 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) - 656 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 720 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) + 24 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  + 216 * e ^ (3:ℕ) * s * ν ^ (12:ℕ) - 16 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (4:ℕ)
  - 192 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (6:ℕ) - 480 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (8:ℕ)
  - 448 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (10:ℕ) - 144 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 8 * e * s ^ (11:ℕ) * ν ^ (4:ℕ) - 136 * e * s ^ (9:ℕ) * ν ^ (6:ℕ)
  - 656 * e * s ^ (7:ℕ) * ν ^ (8:ℕ) - 720 * e * s ^ (5:ℕ) * ν ^ (10:ℕ)
  + 24 * e * s ^ (3:ℕ) * ν ^ (12:ℕ) + 216 * e * s * ν ^ (14:ℕ) - 8 * s ^ (10:ℕ) * ν ^ (6:ℕ)
  - 64 * s ^ (8:ℕ) * ν ^ (8:ℕ) + 112 * s ^ (6:ℕ) * ν ^ (10:ℕ) + 384 * s ^ (4:ℕ) * ν ^ (12:ℕ)
  + 216 * s ^ (2:ℕ) * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12r5 (e s ν : ℝ) : ℝ :=
  28 * e ^ (6:ℕ) * s ^ (9:ℕ) + 552 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 3152 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 4248 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 1620 * e ^ (6:ℕ) * s * ν ^ (8:ℕ) + 56 * e ^ (5:ℕ) * s ^ (10:ℕ)
  + 1080 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 5856 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 7168 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 1832 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 504 * e ^ (5:ℕ) * ν ^ (10:ℕ) + 28 * e ^ (4:ℕ) * s ^ (11:ℕ)
  + 546 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) + 2752 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 2956 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) + 212 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 510 * e ^ (4:ℕ) * s * ν ^ (10:ℕ) + 6 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 196 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 2904 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 4332 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) + 1474 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 144 * e ^ (3:ℕ) * ν ^ (12:ℕ) - 12 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 30 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 1020 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 2168 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 5936 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 2790 * e ^ (2:ℕ) * s * ν ^ (12:ℕ) + 110 * e * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 1100 * e * s ^ (8:ℕ) * ν ^ (6:ℕ) + 3192 * e * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 5292 * e * s ^ (4:ℕ) * ν ^ (10:ℕ) + 4602 * e * s ^ (2:ℕ) * ν ^ (12:ℕ) + 1512 * e * ν ^ (14:ℕ)
  + 24 * s ^ (11:ℕ) * ν ^ (4:ℕ) + 344 * s ^ (9:ℕ) * ν ^ (6:ℕ) + 1700 * s ^ (7:ℕ) * ν ^ (8:ℕ)
  + 2316 * s ^ (5:ℕ) * ν ^ (10:ℕ) + 1044 * s ^ (3:ℕ) * ν ^ (12:ℕ) + 108 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12r6 (e s ν : ℝ) : ℝ :=
  8 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 128 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 592 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) + 832 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 360 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) + 8 * e ^ (2:ℕ) * s ^ (11:ℕ) * ν ^ (2:ℕ)
  + 112 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (4:ℕ) + 400 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (6:ℕ)
  + 352 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (8:ℕ) - 88 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 144 * e ^ (2:ℕ) * s * ν ^ (12:ℕ) + 8 * e * s ^ (10:ℕ) * ν ^ (4:ℕ)
  + 128 * e * s ^ (8:ℕ) * ν ^ (6:ℕ) + 592 * e * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 832 * e * s ^ (4:ℕ) * ν ^ (10:ℕ) + 360 * e * s ^ (2:ℕ) * ν ^ (12:ℕ)
  - 8 * s ^ (11:ℕ) * ν ^ (4:ℕ) - 96 * s ^ (9:ℕ) * ν ^ (6:ℕ) - 272 * s ^ (7:ℕ) * ν ^ (8:ℕ)
  - 576 * s ^ (5:ℕ) * ν ^ (10:ℕ) - 680 * s ^ (3:ℕ) * ν ^ (12:ℕ) - 288 * s * ν ^ (14:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12r7 (e s ν : ℝ) : ℝ :=
  -(7 * e ^ (5:ℕ) * s ^ (9:ℕ)) - 138 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 788 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 1062 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 405 * e ^ (5:ℕ) * s * ν ^ (8:ℕ) - 7 * e ^ (4:ℕ) * s ^ (10:ℕ)
  - 162 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 1028 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 1254 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 165 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 216 * e ^ (4:ℕ) * ν ^ (10:ℕ) - 30 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 372 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 1000 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 748 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 90 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  - 6 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) - 156 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 1048 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 1180 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 66 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) + 216 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  - 23 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) - 234 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 212 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) + 314 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 315 * e * s * ν ^ (12:ℕ)
  + s ^ (10:ℕ) * ν ^ (4:ℕ) + 6 * s ^ (8:ℕ) * ν ^ (6:ℕ) - 20 * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 74 * s ^ (4:ℕ) * ν ^ (10:ℕ) + 99 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12r8 (e s ν : ℝ) : ℝ :=
  14 * e ^ (4:ℕ) * s ^ (9:ℕ) + 276 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 1576 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 2124 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 810 * e ^ (4:ℕ) * s * ν ^ (8:ℕ) + 14 * e ^ (3:ℕ) * s ^ (10:ℕ)
  + 276 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 1472 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 1556 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 14 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 360 * e ^ (3:ℕ) * ν ^ (10:ℕ) + 34 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 364 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) + 1464 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 1716 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 582 * e ^ (2:ℕ) * s * ν ^ (10:ℕ)
  - 2 * e * s ^ (10:ℕ) * ν ^ (2:ℕ) + 4 * e * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 608 * e * s ^ (6:ℕ) * ν ^ (6:ℕ) + 436 * e * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 670 * e * s ^ (2:ℕ) * ν ^ (10:ℕ) - 504 * e * ν ^ (12:ℕ) - 12 * s ^ (9:ℕ) * ν ^ (4:ℕ)
  - 104 * s ^ (7:ℕ) * ν ^ (6:ℕ) - 496 * s ^ (5:ℕ) * ν ^ (8:ℕ) - 728 * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 324 * s * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxD12r9 (e s ν : ℝ) : ℝ :=
  -(7 * e ^ (3:ℕ) * s ^ (9:ℕ)) - 138 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 788 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 1062 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 405 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) - 7 * e ^ (2:ℕ) * s ^ (10:ℕ)
  - 114 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 444 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 302 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 179 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 144 * e ^ (2:ℕ) * ν ^ (10:ℕ) - 5 * e * s ^ (9:ℕ) * ν ^ (2:ℕ) - 82 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 760 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) - 1166 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) - 483 * e * s * ν ^ (10:ℕ)
  + 7 * s ^ (10:ℕ) * ν ^ (2:ℕ) + 102 * s ^ (8:ℕ) * ν ^ (4:ℕ) + 392 * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 922 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 913 * s ^ (2:ℕ) * ν ^ (10:ℕ) + 288 * ν ^ (12:ℕ)
/-- Real part of the numerator of `xD12`. -/
def qxD12R (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD12r0 e s ν * k ^ (2:ℕ) + pxD12r1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD12r2 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxD12r3 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxD12r4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxD12r5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxD12r6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxD12r7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD12r8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxD12r9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Imaginary part of the numerator of `xD12`. -/
def qxD12I (w c e s ν α β γ α₂ β₂ γ₂ _α₃ k V : ℝ) : ℝ :=
  pxD12i0 e s ν * k ^ (2:ℕ) + pxD12i1 e s ν * w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD12i2 e s ν * w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ)
  + pxD12i3 e s ν * w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ)
  + pxD12i4 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ)
  + pxD12i5 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ)
  + pxD12i6 e s ν * w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ)
  + pxD12i7 e s ν * w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ)
  + pxD12i8 e s ν * w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ)
  + pxD12i9 e s ν * w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ)
/-- Denominator of `xD12`. -/
def qxD12D (_w c _e s ν : ℝ) : ℝ := 1152 * c * ν ^ (8:ℕ) * s * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) * (fS9
    s ν)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c0 (e s ν : ℝ) :
    (pxD12i0 e s ν =
      (fS1 s ν) * pxD12u0i0 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1i0 e s ν) := by
  simp only [fS1, pxD12i0, pxD12u0i0, pxD12u1i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c1 (e s ν : ℝ) :
    (pxD12i1 e s ν =
      (fS1 s ν) * pxD12u0i1 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1i1 e s ν) := by
  simp only [fS1, pxD12i1, pxD12u0i1, pxD12u1i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c2 (e s ν : ℝ) :
    (pxD12i2 e s ν =
      (fS1 s ν) * pxD12u0i2 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1i2 e s ν) := by
  simp only [fS1, pxD12i2, pxD12u0i2, pxD12u1i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c3 (e s ν : ℝ) :
    (pxD12i3 e s ν =
      (fS1 s ν) * pxD12u0i3 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1i3 e s ν) := by
  simp only [fS1, pxD12i3, pxD12u0i3, pxD12u1i3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c4 (e s ν : ℝ) :
    (pxD12i4 e s ν =
      (fS1 s ν) * pxD12u0i4 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1i4 e s ν) := by
  simp only [fS1, pxD12i4, pxD12u0i4, pxD12u1i4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c5 (e s ν : ℝ) :
    (pxD12i5 e s ν =
      (fS1 s ν) * pxD12u0i5 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1i5 e s ν) := by
  simp only [fS1, pxD12i5, pxD12u0i5, pxD12u1i5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c6 (e s ν : ℝ) :
    (pxD12i6 e s ν =
      (fS1 s ν) * pxD12u0i6 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1i6 e s ν) := by
  simp only [fS1, pxD12i6, pxD12u0i6, pxD12u1i6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c7 (e s ν : ℝ) :
    (pxD12i7 e s ν =
      (fS1 s ν) * pxD12u0i7 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1i7 e s ν) := by
  simp only [fS1, pxD12i7, pxD12u0i7, pxD12u1i7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c8 (e s ν : ℝ) :
    (pxD12i8 e s ν =
      (fS1 s ν) * pxD12u0i8 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1i8 e s ν) := by
  simp only [fS1, pxD12i8, pxD12u0i8, pxD12u1i8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c9 (e s ν : ℝ) :
    (pxD12i9 e s ν =
      (fS1 s ν) * pxD12u0i9 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1i9 e s ν) := by
  simp only [fS1, pxD12i9, pxD12u0i9, pxD12u1i9]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c10 (e s ν : ℝ) :
    (pxD12r0 e s ν =
      (fS1 s ν) * pxD12u0r0 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1r0 e s ν) := by
  simp only [fS1, pxD12r0, pxD12u0r0, pxD12u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c11 (e s ν : ℝ) :
    (pxD12r1 e s ν =
      (fS1 s ν) * pxD12u0r1 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1r1 e s ν) := by
  simp only [fS1, pxD12r1, pxD12u0r1, pxD12u1r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c12 (e s ν : ℝ) :
    (pxD12r2 e s ν =
      (fS1 s ν) * pxD12u0r2 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1r2 e s ν) := by
  simp only [fS1, pxD12r2, pxD12u0r2, pxD12u1r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c13 (e s ν : ℝ) :
    (pxD12r3 e s ν =
      (fS1 s ν) * pxD12u0r3 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1r3 e s ν) := by
  simp only [fS1, pxD12r3, pxD12u0r3, pxD12u1r3]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c14 (e s ν : ℝ) :
    (pxD12r4 e s ν =
      (fS1 s ν) * pxD12u0r4 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1r4 e s ν) := by
  simp only [fS1, pxD12r4, pxD12u0r4, pxD12u1r4]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c15 (e s ν : ℝ) :
    (pxD12r5 e s ν =
      (fS1 s ν) * pxD12u0r5 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1r5 e s ν) := by
  simp only [fS1, pxD12r5, pxD12u0r5, pxD12u1r5]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c16 (e s ν : ℝ) :
    (pxD12r6 e s ν =
      (fS1 s ν) * pxD12u0r6 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1r6 e s ν) := by
  simp only [fS1, pxD12r6, pxD12u0r6, pxD12u1r6]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c17 (e s ν : ℝ) :
    (pxD12r7 e s ν =
      (fS1 s ν) * pxD12u0r7 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1r7 e s ν) := by
  simp only [fS1, pxD12r7, pxD12u0r7, pxD12u1r7]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c18 (e s ν : ℝ) :
    (pxD12r8 e s ν =
      (fS1 s ν) * pxD12u0r8 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1r8 e s ν) := by
  simp only [fS1, pxD12r8, pxD12u0r8, pxD12u1r8]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem ixD12c19 (e s ν : ℝ) :
    (pxD12r9 e s ν =
      (fS1 s ν) * pxD12u0r9 e s ν + 4 * ν ^ (2:ℕ) * pxD12u1r9 e s ν) := by
  simp only [fS1, pxD12r9, pxD12u0r9, pxD12u1r9]; ring
/-- The real part of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem axD12r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      (fS1 s ν) * qxD12_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 4 * ν ^ (2:ℕ) * qxD12_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD12c10_0 := ixD12c10 e s ν
  have hixD12c11_0 := ixD12c11 e s ν
  have hixD12c12_0 := ixD12c12 e s ν
  have hixD12c13_0 := ixD12c13 e s ν
  have hixD12c14_0 := ixD12c14 e s ν
  have hixD12c15_0 := ixD12c15 e s ν
  have hixD12c16_0 := ixD12c16 e s ν
  have hixD12c17_0 := ixD12c17 e s ν
  have hixD12c18_0 := ixD12c18 e s ν
  have hixD12c19_0 := ixD12c19 e s ν
  simp only [qxD12R, qxD12_0R, qxD12_1R]
  linear_combination k ^ (2:ℕ) * hixD12c10_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixD12c11_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD12c12_0
    + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixD12c13_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD12c14_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD12c15_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD12c16_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD12c17_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD12c18_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD12c19_0
/-- The imaginary part of the step `xD12`. -/
@[tmio M, powerlib_domain] private theorem axD12i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxD12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      (fS1 s ν) * qxD12_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 4 * ν ^ (2:ℕ) * qxD12_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixD12c0_0 := ixD12c0 e s ν
  have hixD12c1_0 := ixD12c1 e s ν
  have hixD12c2_0 := ixD12c2 e s ν
  have hixD12c3_0 := ixD12c3 e s ν
  have hixD12c4_0 := ixD12c4 e s ν
  have hixD12c5_0 := ixD12c5 e s ν
  have hixD12c6_0 := ixD12c6 e s ν
  have hixD12c7_0 := ixD12c7 e s ν
  have hixD12c8_0 := ixD12c8 e s ν
  have hixD12c9_0 := ixD12c9 e s ν
  simp only [qxD12I, qxD12_0I, qxD12_1I]
  linear_combination k ^ (2:ℕ) * hixD12c0_0 + w ^ (2:ℕ) * β ^ (2:ℕ) * V ^ (2:ℕ) * hixD12c1_0
    + w ^ (2:ℕ) * c * β₂ * V ^ (2:ℕ) * hixD12c2_0 + w ^ (3:ℕ) * c * α * β * V ^ (2:ℕ) * hixD12c3_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * α₂ * V ^ (2:ℕ) * hixD12c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * β * γ * V ^ (2:ℕ) * hixD12c5_0
    + w ^ (3:ℕ) * c ^ (3:ℕ) * γ₂ * V ^ (2:ℕ) * hixD12c6_0
    + w ^ (4:ℕ) * c ^ (2:ℕ) * α ^ (2:ℕ) * V ^ (2:ℕ) * hixD12c7_0
    + w ^ (4:ℕ) * c ^ (3:ℕ) * α * γ * V ^ (2:ℕ) * hixD12c8_0
    + w ^ (4:ℕ) * c ^ (4:ℕ) * γ ^ (2:ℕ) * V ^ (2:ℕ) * hixD12c9_0
/-- The closed form of the step `xD12` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxD12 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_xD12_0
    x_xD12_1 : ℂ) (hX : X = (1:ℂ) * x_xD12_0 + (1:ℂ) * x_xD12_1) (h_xD12_0 : x_xD12_0 * ((qxD12_0D
    w c e s ν : ℝ) : ℂ) = ((qxD12_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxD12_0I w c e s
    ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xD12_1 : x_xD12_1 * ((qxD12_1D w c e s ν : ℝ) : ℂ) =
    ((qxD12_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxD12_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k
    V : ℝ) : ℂ) * I) :
    X * ((qxD12D w c e s ν : ℝ) : ℂ) = ((qxD12R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxD12I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axD12r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axD12i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxD12D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * (fS1 s ν) * qxD12_0D w c e s ν :
      ℝ) : ℂ) :=
    congrArg _ (by simp only [qxD12D, qxD12_0D]; ring)
  push_cast at hD0
  have hD1 : ((qxD12D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((4:ℝ) * ν ^ (2:ℕ) * qxD12_1D w c e s ν :
      ℝ) : ℂ) :=
    congrArg _ (by simp only [qxD12D, qxD12_1D]; ring)
  push_cast at hD1
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_xD12_0) * hD0 + ((1:ℂ) * ((fS1 s ν : ℝ) : ℂ)) * h_xD12_0 + ((1:ℂ) *
      x_xD12_1) * hD1 + ((4:ℂ) * ((ν : ℝ) : ℂ) ^ (2:ℕ)) * h_xD12_1 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm10u0i0 (e s ν : ℝ) : ℝ :=
  8 * e ^ (5:ℕ) * s ^ (7:ℕ) + 4 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 28 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 48 * e ^ (5:ℕ) * s * ν ^ (6:ℕ)
  + 8 * e ^ (4:ℕ) * s ^ (8:ℕ) + 34 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 120 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 170 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 248 * e ^ (4:ℕ) * ν ^ (8:ℕ) + 69 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 340 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 263 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 692 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) + 39 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 186 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) + 37 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 610 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 328 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  - 11 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) - 168 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 285 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 412 * e * s * ν ^ (10:ℕ) - 5 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 64 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 119 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 84 * s ^ (2:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm10u0i1 (e s ν : ℝ) : ℝ :=
  4 * e ^ (3:ℕ) * s ^ (7:ℕ) + 2 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 14 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 24 * e ^ (3:ℕ) * s * ν ^ (6:ℕ)
  + 6 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ) + 42 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ)
  + 48 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ) - 96 * e ^ (2:ℕ) * ν ^ (8:ℕ)
  + 24 * e * s ^ (7:ℕ) * ν ^ (2:ℕ) + 90 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 54 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) - 120 * e * s * ν ^ (8:ℕ) + 30 * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 98 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 64 * s ^ (2:ℕ) * ν ^ (8:ℕ) + 32 * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm10u0i2 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (2:ℕ) * s ^ (7:ℕ)) - 2 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 14 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 24 * e ^ (2:ℕ) * s * ν ^ (6:ℕ)
  - 26 * e * s ^ (4:ℕ) * ν ^ (4:ℕ) - 10 * e * s ^ (2:ℕ) * ν ^ (6:ℕ) + 88 * e * ν ^ (8:ℕ)
  - 11 * s ^ (7:ℕ) * ν ^ (2:ℕ) - 46 * s ^ (5:ℕ) * ν ^ (4:ℕ) - 83 * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 12 * s * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm10u0r0 (e s ν : ℝ) : ℝ :=
  -(36 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν) - 140 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 112 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 64 * e ^ (5:ℕ) * ν ^ (7:ℕ)
  - 41 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν - 198 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 165 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 316 * e ^ (4:ℕ) * s * ν ^ (7:ℕ)
  - 5 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν - 82 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 59 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 294 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 408 * e ^ (3:ℕ) * ν ^ (9:ℕ) + 7 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 188 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 277 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 732 * e ^ (2:ℕ) * s * ν ^ (9:ℕ) + 31 * e * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 170 * e * s ^ (6:ℕ) * ν ^ (5:ℕ) + 117 * e * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 458 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 104 * e * ν ^ (11:ℕ) - 24 * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 118 * s ^ (5:ℕ) * ν ^ (7:ℕ) - 134 * s ^ (3:ℕ) * ν ^ (9:ℕ) + 104 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm10u0r1 (e s ν : ℝ) : ℝ :=
  -(18 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν) - 70 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 56 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 32 * e ^ (3:ℕ) * ν ^ (7:ℕ)
  - 6 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν - 42 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 48 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 96 * e ^ (2:ℕ) * s * ν ^ (7:ℕ)
  - 42 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) - 126 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  - 72 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) - 96 * e * ν ^ (9:ℕ) + 14 * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 46 * s ^ (5:ℕ) * ν ^ (5:ℕ) + 20 * s ^ (3:ℕ) * ν ^ (7:ℕ) - 48 * s * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm10u0r2 (e s ν : ℝ) : ℝ :=
  18 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν + 70 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 56 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 32 * e ^ (2:ℕ) * ν ^ (7:ℕ) + 7 * e * s ^ (7:ℕ) * ν
  + 44 * e * s ^ (5:ℕ) * ν ^ (3:ℕ) + 97 * e * s ^ (3:ℕ) * ν ^ (5:ℕ) - 12 * e * s * ν ^ (7:ℕ)
  + 18 * s ^ (6:ℕ) * ν ^ (3:ℕ) + 44 * s ^ (4:ℕ) * ν ^ (5:ℕ) + 46 * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 56 * ν ^ (9:ℕ)
/-- Real part of the numerator of `xDm10_0`. -/
def qxDm10_0R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxDm10u0r0 e s ν * w ^ (2:ℕ) * β * k * V + pxDm10u0r1 e s ν * w ^ (3:ℕ) * c * α * k * V
  + pxDm10u0r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xDm10_0`. -/
def qxDm10_0I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxDm10u0i0 e s ν * w ^ (2:ℕ) * β * k * V + pxDm10u0i1 e s ν * w ^ (3:ℕ) * c * α * k * V
  + pxDm10u0i2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xDm10_0`. -/
def qxDm10_0D (_w _c _e s ν : ℝ) : ℝ := 144 * ν ^ (5:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm10u0c0 (e s ν : ℝ) :
    (pxDm10u0i0 e s ν =
      pDm1pnr0 e s ν * pr0r0 e s ν + pDm1pni0 e s ν * pu1r0 e s ν) := by
  simp only [pDm1pni0, pDm1pnr0, pr0r0, pu1r0, pxDm10u0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm10u0c1 (e s ν : ℝ) :
    (pxDm10u0i1 e s ν =
      pDm1pnr1 e s ν * pr0r0 e s ν + pDm1pni1 e s ν * pu1r0 e s ν) := by
  simp only [pDm1pni1, pDm1pnr1, pr0r0, pu1r0, pxDm10u0i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm10u0c2 (e s ν : ℝ) :
    (pxDm10u0i2 e s ν =
      pDm1pnr2 e s ν * pr0r0 e s ν + pDm1pni2 e s ν * pu1r0 e s ν) := by
  simp only [pDm1pni2, pDm1pnr2, pr0r0, pu1r0, pxDm10u0i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm10u0c3 (e s ν : ℝ) :
    (pxDm10u0r0 e s ν =
      pDm1pnr0 e s ν * pu1r0 e s ν - pDm1pni0 e s ν * pr0r0 e s ν) := by
  simp only [pDm1pni0, pDm1pnr0, pr0r0, pu1r0, pxDm10u0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm10u0c4 (e s ν : ℝ) :
    (pxDm10u0r1 e s ν =
      pDm1pnr1 e s ν * pu1r0 e s ν - pDm1pni1 e s ν * pr0r0 e s ν) := by
  simp only [pDm1pni1, pDm1pnr1, pr0r0, pu1r0, pxDm10u0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm10u0c5 (e s ν : ℝ) :
    (pxDm10u0r2 e s ν =
      pDm1pnr2 e s ν * pu1r0 e s ν - pDm1pni2 e s ν * pr0r0 e s ν) := by
  simp only [pDm1pni2, pDm1pnr2, pr0r0, pu1r0, pxDm10u0r2]; ring
/-- The real part of the step `xDm10_0`. -/
@[tmio M, powerlib_domain] private theorem axDm10u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm10_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qDm1pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qDm1pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm10u0c3_0 := ixDm10u0c3 e s ν
  have hixDm10u0c4_0 := ixDm10u0c4 e s ν
  have hixDm10u0c5_0 := ixDm10u0c5 e s ν
  simp only [qDm1pI, qDm1pR, qr0I, qr0R, qxDm10_0R]
  linear_combination w ^ (2:ℕ) * β * k * V * hixDm10u0c3_0 + w ^ (3:ℕ) * c * α * k * V *
      hixDm10u0c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm10u0c5_0
/-- The imaginary part of the step `xDm10_0`. -/
@[tmio M, powerlib_domain] private theorem axDm10u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm10_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qDm1pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qDm1pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm10u0c0_0 := ixDm10u0c0 e s ν
  have hixDm10u0c1_0 := ixDm10u0c1 e s ν
  have hixDm10u0c2_0 := ixDm10u0c2 e s ν
  simp only [qDm1pI, qDm1pR, qr0I, qr0R, qxDm10_0I]
  linear_combination w ^ (2:ℕ) * β * k * V * hixDm10u0c0_0 + w ^ (3:ℕ) * c * α * k * V *
      hixDm10u0c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm10u0c2_0
/-- The closed form of the step `xDm10_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm10u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_Dm1p x_r0 :
    ℂ) (hX : X = (1:ℂ) * x_Dm1p * x_r0) (h_Dm1p : x_Dm1p * ((qDm1pD w c e s ν : ℝ) : ℂ) = ((qDm1pR
    w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm1pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ)
    * I) (h_r0 : x_r0 * ((qr0D w c e s ν : ℝ) : ℂ) = ((qr0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    ℂ) + ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm10_0D w c e s ν : ℝ) : ℂ) = ((qxDm10_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm10_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm10u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm10u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm10_0D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qDm1pD w c e s ν * qr0D w c
      e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm1pD, qr0D, qxDm10_0D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_Dm1p * x_r0) * hD0 + ((1:ℂ) * x_r0 * ((qr0D w c e s ν : ℝ) : ℂ)) *
      h_Dm1p + ((1:ℂ) * (((qDm1pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm1pI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_r0 - hr - I * hi + ((1:ℂ) * ((qDm1pI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- Real part of the numerator of `xDm10_1`. -/
def qxDm10_1R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  -(pDm1yr0 e s ν * w ^ (2:ℕ) * β * k * V) - pDm1yr1 e s ν * w ^ (3:ℕ) * c * α * k * V
  - pDm1yr2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xDm10_1`. -/
def qxDm10_1I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  -(pDm1yi0 e s ν * w ^ (2:ℕ) * β * k * V) - pDm1yi1 e s ν * w ^ (3:ℕ) * c * α * k * V
  - pDm1yi2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xDm10_1`. -/
def qxDm10_1D (_w _c _e s ν : ℝ) : ℝ := 72 * ν ^ (3:ℕ) * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm10u1c0 (e s ν : ℝ) :
    (-((fES e s) * pDm1yi0 e s ν) =
      pDm1yi0 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm1yi0, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm10u1c1 (e s ν : ℝ) :
    (-((fES e s) * pDm1yi1 e s ν) =
      pDm1yi1 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm1yi1, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm10u1c2 (e s ν : ℝ) :
    (-((fES e s) * pDm1yi2 e s ν) =
      pDm1yi2 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm1yi2, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm10u1c3 (e s ν : ℝ) :
    (-((fES e s) * pDm1yr0 e s ν) =
      pDm1yr0 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm1yr0, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm10u1c4 (e s ν : ℝ) :
    (-((fES e s) * pDm1yr1 e s ν) =
      pDm1yr1 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm1yr1, pp0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm10u1c5 (e s ν : ℝ) :
    (-((fES e s) * pDm1yr2 e s ν) =
      pDm1yr2 e s ν * pp0r0 e s ν) := by
  simp only [fES, pDm1yr2, pp0r0]; ring
/-- The real part of the step `xDm10_1`. -/
@[tmio M, powerlib_domain] private theorem axDm10u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm10_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qDm1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qDm1yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm10u1c3_0 := ixDm10u1c3 e s ν
  have hixDm10u1c4_0 := ixDm10u1c4 e s ν
  have hixDm10u1c5_0 := ixDm10u1c5 e s ν
  simp only [qDm1yI, qDm1yR, qp0I, qp0R, qxDm10_1R]
  linear_combination w ^ (2:ℕ) * β * k * V * hixDm10u1c3_0 + w ^ (3:ℕ) * c * α * k * V *
      hixDm10u1c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm10u1c5_0
/-- The imaginary part of the step `xDm10_1`. -/
@[tmio M, powerlib_domain] private theorem axDm10u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm10_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qDm1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qDm1yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm10u1c0_0 := ixDm10u1c0 e s ν
  have hixDm10u1c1_0 := ixDm10u1c1 e s ν
  have hixDm10u1c2_0 := ixDm10u1c2 e s ν
  simp only [qDm1yI, qDm1yR, qp0I, qp0R, qxDm10_1I]
  linear_combination w ^ (2:ℕ) * β * k * V * hixDm10u1c0_0 + w ^ (3:ℕ) * c * α * k * V *
      hixDm10u1c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm10u1c2_0
/-- The closed form of the step `xDm10_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm10u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hes : e + s ≠ 0)
    (X x_Dm1y x_p0 : ℂ) (hX : X = (1:ℂ) * x_Dm1y * x_p0) (h_Dm1y : x_Dm1y * ((qDm1yD w c e s ν :
    ℝ) : ℂ) = ((qDm1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm1yI w c e s ν α β γ α₂ β₂
    γ₂ α₃ k V : ℝ) : ℂ) * I) (h_p0 : x_p0 * ((qp0D w c e s ν : ℝ) : ℂ) = ((qp0R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qp0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm10_1D w c e s ν : ℝ) : ℂ) = ((qxDm10_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm10_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fES e s : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fES e s) : ℝ) ≠ 0 := fES_ne hes
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm10u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm10u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm10_1D w c e s ν * ((fES e s)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qDm1yD w c e s ν * qp0D
      w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm1yD, qp0D, qxDm10_1D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_Dm1y * x_p0) * hD0 + ((1:ℂ) * x_p0 * ((qp0D w c e s ν : ℝ) : ℂ)) *
      h_Dm1y + ((1:ℂ) * (((qDm1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm1yI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_p0 - hr - I * hi + ((1:ℂ) * ((qDm1yI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qp0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm10i0 (e s ν : ℝ) : ℝ :=
  8 * e ^ (5:ℕ) * s ^ (9:ℕ) + 68 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 480 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 1708 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 560 * e ^ (5:ℕ) * s * ν ^ (8:ℕ) + 8 * e ^ (4:ℕ) * s ^ (10:ℕ)
  + 154 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 730 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 2890 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 874 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 296 * e ^ (4:ℕ) * ν ^ (10:ℕ) + 125 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 65 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 345 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 767 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 188 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  + 39 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 401 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 587 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 729 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 206 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) + 296 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  + 81 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) - 363 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 1053 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) + 1035 * e * s ^ (3:ℕ) * ν ^ (10:ℕ)
  - 948 * e * s * ν ^ (12:ℕ) - 5 * s ^ (10:ℕ) * ν ^ (4:ℕ) - 113 * s ^ (8:ℕ) * ν ^ (6:ℕ)
  + 129 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 721 * s ^ (4:ℕ) * ν ^ (10:ℕ) - 1244 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm10i1 (e s ν : ℝ) : ℝ :=
  4 * e ^ (3:ℕ) * s ^ (9:ℕ) + 34 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 240 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 854 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 280 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) + 34 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 260 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 846 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 376 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 64 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  + 24 * e * s ^ (9:ℕ) * ν ^ (2:ℕ) + 90 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  - 156 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) - 774 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 312 * e * s * ν ^ (10:ℕ)
  + 86 * s ^ (8:ℕ) * ν ^ (4:ℕ) - 100 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 714 * s ^ (4:ℕ) * ν ^ (8:ℕ)
  + 368 * s ^ (2:ℕ) * ν ^ (10:ℕ) + 32 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm10i2 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (2:ℕ) * s ^ (9:ℕ)) - 34 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 240 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 854 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 280 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) - 6 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 78 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 270 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 66 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 120 * e * ν ^ (10:ℕ) - 11 * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 143 * s ^ (7:ℕ) * ν ^ (4:ℕ) - 9 * s ^ (5:ℕ) * ν ^ (6:ℕ) + 871 * s ^ (3:ℕ) * ν ^ (8:ℕ)
  - 116 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm10r0 (e s ν : ℝ) : ℝ :=
  -(36 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν) - 504 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 804 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 1200 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 192 * e ^ (5:ℕ) * ν ^ (9:ℕ) - 41 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  - 911 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 1623 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 1915 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 76 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  - 5 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν - 447 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 1081 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) + 79 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 54 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) + 200 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  - 9 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 309 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 267 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) + 1941 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  + 1044 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) + 31 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  - 51 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 611 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 2323 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) - 570 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 392 * e * ν ^ (13:ℕ)
  - 4 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 242 * s ^ (7:ℕ) * ν ^ (7:ℕ) + 168 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 1414 * s ^ (3:ℕ) * ν ^ (11:ℕ) + 392 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm10r1 (e s ν : ℝ) : ℝ :=
  -(18 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν) - 252 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 402 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 600 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 96 * e ^ (3:ℕ) * ν ^ (9:ℕ) - 6 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  - 240 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 366 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 684 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 48 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  - 70 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) - 412 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 534 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) + 608 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) - 64 * e * ν ^ (11:ℕ)
  + 14 * s ^ (9:ℕ) * ν ^ (3:ℕ) - 184 * s ^ (7:ℕ) * ν ^ (5:ℕ) - 282 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 764 * s ^ (3:ℕ) * ν ^ (9:ℕ) - 16 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm10r2 (e s ν : ℝ) : ℝ :=
  18 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν + 252 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 402 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 600 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 96 * e ^ (2:ℕ) * ν ^ (9:ℕ) + 7 * e * s ^ (9:ℕ) * ν + 109 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 249 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) - 17 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 164 * e * s * ν ^ (9:ℕ)
  + 12 * s ^ (8:ℕ) * ν ^ (3:ℕ) + 330 * s ^ (6:ℕ) * ν ^ (5:ℕ) + 672 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 534 * s ^ (2:ℕ) * ν ^ (9:ℕ) - 24 * ν ^ (11:ℕ)
/-- Real part of the numerator of `xDm10`. -/
def qxDm10R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxDm10r0 e s ν * w ^ (2:ℕ) * β * k * V + pxDm10r1 e s ν * w ^ (3:ℕ) * c * α * k * V
  + pxDm10r2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xDm10`. -/
def qxDm10I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxDm10i0 e s ν * w ^ (2:ℕ) * β * k * V + pxDm10i1 e s ν * w ^ (3:ℕ) * c * α * k * V
  + pxDm10i2 e s ν * w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xDm10`. -/
def qxDm10D (_w _c _e s ν : ℝ) : ℝ := 144 * ν ^ (5:ℕ) * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10`. -/
@[tmio M, powerlib_domain] private theorem ixDm10c0 (e s ν : ℝ) :
    (pxDm10i0 e s ν =
      (fS1 s ν) * pxDm10u0i0 e s ν - 2 * ν ^ (2:ℕ) * pDm1yi0 e s ν) := by
  simp only [fS1, pDm1yi0, pxDm10i0, pxDm10u0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10`. -/
@[tmio M, powerlib_domain] private theorem ixDm10c1 (e s ν : ℝ) :
    (pxDm10i1 e s ν =
      (fS1 s ν) * pxDm10u0i1 e s ν - 2 * ν ^ (2:ℕ) * pDm1yi1 e s ν) := by
  simp only [fS1, pDm1yi1, pxDm10i1, pxDm10u0i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10`. -/
@[tmio M, powerlib_domain] private theorem ixDm10c2 (e s ν : ℝ) :
    (pxDm10i2 e s ν =
      (fS1 s ν) * pxDm10u0i2 e s ν - 2 * ν ^ (2:ℕ) * pDm1yi2 e s ν) := by
  simp only [fS1, pDm1yi2, pxDm10i2, pxDm10u0i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10`. -/
@[tmio M, powerlib_domain] private theorem ixDm10c3 (e s ν : ℝ) :
    (pxDm10r0 e s ν =
      (fS1 s ν) * pxDm10u0r0 e s ν - 2 * ν ^ (2:ℕ) * pDm1yr0 e s ν) := by
  simp only [fS1, pDm1yr0, pxDm10r0, pxDm10u0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10`. -/
@[tmio M, powerlib_domain] private theorem ixDm10c4 (e s ν : ℝ) :
    (pxDm10r1 e s ν =
      (fS1 s ν) * pxDm10u0r1 e s ν - 2 * ν ^ (2:ℕ) * pDm1yr1 e s ν) := by
  simp only [fS1, pDm1yr1, pxDm10r1, pxDm10u0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm10`. -/
@[tmio M, powerlib_domain] private theorem ixDm10c5 (e s ν : ℝ) :
    (pxDm10r2 e s ν =
      (fS1 s ν) * pxDm10u0r2 e s ν - 2 * ν ^ (2:ℕ) * pDm1yr2 e s ν) := by
  simp only [fS1, pDm1yr2, pxDm10r2, pxDm10u0r2]; ring
/-- The real part of the step `xDm10`. -/
@[tmio M, powerlib_domain] private theorem axDm10r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      (fS1 s ν) * qxDm10_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2 * ν ^ (2:ℕ) * qxDm10_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm10c3_0 := ixDm10c3 e s ν
  have hixDm10c4_0 := ixDm10c4 e s ν
  have hixDm10c5_0 := ixDm10c5 e s ν
  simp only [qxDm10R, qxDm10_0R, qxDm10_1R]
  linear_combination w ^ (2:ℕ) * β * k * V * hixDm10c3_0 + w ^ (3:ℕ) * c * α * k * V * hixDm10c4_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm10c5_0
/-- The imaginary part of the step `xDm10`. -/
@[tmio M, powerlib_domain] private theorem axDm10i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      (fS1 s ν) * qxDm10_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2 * ν ^ (2:ℕ) * qxDm10_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm10c0_0 := ixDm10c0 e s ν
  have hixDm10c1_0 := ixDm10c1 e s ν
  have hixDm10c2_0 := ixDm10c2 e s ν
  simp only [qxDm10I, qxDm10_0I, qxDm10_1I]
  linear_combination w ^ (2:ℕ) * β * k * V * hixDm10c0_0 + w ^ (3:ℕ) * c * α * k * V * hixDm10c1_0
    + w ^ (3:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm10c2_0
/-- The closed form of the step `xDm10` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm10 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_xDm10_0
    x_xDm10_1 : ℂ) (hX : X = (1:ℂ) * x_xDm10_0 + (1:ℂ) * x_xDm10_1) (h_xDm10_0 : x_xDm10_0 *
    ((qxDm10_0D w c e s ν : ℝ) : ℂ) = ((qxDm10_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qxDm10_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xDm10_1 : x_xDm10_1 * ((qxDm10_1D
    w c e s ν : ℝ) : ℂ) = ((qxDm10_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxDm10_1I w c e
    s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm10D w c e s ν : ℝ) : ℂ) = ((qxDm10R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm10I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm10r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm10i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm10D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * (fS1 s ν) * qxDm10_0D w c e s ν :
      ℝ) : ℂ) :=
    congrArg _ (by simp only [qxDm10D, qxDm10_0D]; ring)
  push_cast at hD0
  have hD1 : ((qxDm10D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((2:ℝ) * ν ^ (2:ℕ) * qxDm10_1D w c e s ν :
      ℝ) : ℂ) :=
    congrArg _ (by simp only [qxDm10D, qxDm10_1D]; ring)
  push_cast at hD1
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_xDm10_0) * hD0 + ((1:ℂ) * ((fS1 s ν : ℝ) : ℂ)) * h_xDm10_0 + ((1:ℂ)
      * x_xDm10_1) * hD1 + ((2:ℂ) * ((ν : ℝ) : ℂ) ^ (2:ℕ)) * h_xDm10_1 - hr - I * hi
/-- Real part of the numerator of `xDm11_0`. -/
def qxDm11_0R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  -(pxDm10u0i0 e s ν * w * β * k * V) - pxDm10u0i1 e s ν * w ^ (2:ℕ) * c * α * k * V
  - pxDm10u0i2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xDm11_0`. -/
def qxDm11_0I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxDm10u0r0 e s ν * w * β * k * V + pxDm10u0r1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxDm10u0r2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xDm11_0`. -/
def qxDm11_0D (_w _c _e s ν : ℝ) : ℝ := 144 * ν ^ (4:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm11u0c0 (e s ν : ℝ) :
    (ν * pxDm10u0r0 e s ν =
      pDm1pnr0 e s ν * pr1r0 e s ν - pDm1pni0 e s ν * pr1i0 e s ν) := by
  simp only [pDm1pni0, pDm1pnr0, pr1i0, pr1r0, pxDm10u0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm11u0c1 (e s ν : ℝ) :
    (ν * pxDm10u0r1 e s ν =
      pDm1pnr1 e s ν * pr1r0 e s ν - pDm1pni1 e s ν * pr1i0 e s ν) := by
  simp only [pDm1pni1, pDm1pnr1, pr1i0, pr1r0, pxDm10u0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm11u0c2 (e s ν : ℝ) :
    (ν * pxDm10u0r2 e s ν =
      pDm1pnr2 e s ν * pr1r0 e s ν - pDm1pni2 e s ν * pr1i0 e s ν) := by
  simp only [pDm1pni2, pDm1pnr2, pr1i0, pr1r0, pxDm10u0r2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm11u0c3 (e s ν : ℝ) :
    (-(ν * pxDm10u0i0 e s ν) =
      -(pDm1pnr0 e s ν * pr1i0 e s ν) - pDm1pni0 e s ν * pr1r0 e s ν) := by
  simp only [pDm1pni0, pDm1pnr0, pr1i0, pr1r0, pxDm10u0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm11u0c4 (e s ν : ℝ) :
    (-(ν * pxDm10u0i1 e s ν) =
      -(pDm1pnr1 e s ν * pr1i0 e s ν) - pDm1pni1 e s ν * pr1r0 e s ν) := by
  simp only [pDm1pni1, pDm1pnr1, pr1i0, pr1r0, pxDm10u0i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm11u0c5 (e s ν : ℝ) :
    (-(ν * pxDm10u0i2 e s ν) =
      -(pDm1pnr2 e s ν * pr1i0 e s ν) - pDm1pni2 e s ν * pr1r0 e s ν) := by
  simp only [pDm1pni2, pDm1pnr2, pr1i0, pr1r0, pxDm10u0i2]; ring
/-- The real part of the step `xDm11_0`. -/
@[tmio M, powerlib_domain] private theorem axDm11u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm11_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (ν) =
      qDm1pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qDm1pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm11u0c3_0 := ixDm11u0c3 e s ν
  have hixDm11u0c4_0 := ixDm11u0c4 e s ν
  have hixDm11u0c5_0 := ixDm11u0c5 e s ν
  simp only [qDm1pI, qDm1pR, qr1I, qr1R, qxDm11_0R]
  linear_combination w * β * k * V * hixDm11u0c3_0 + w ^ (2:ℕ) * c * α * k * V * hixDm11u0c4_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm11u0c5_0
/-- The imaginary part of the step `xDm11_0`. -/
@[tmio M, powerlib_domain] private theorem axDm11u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm11_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (ν) =
      qDm1pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qDm1pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm11u0c0_0 := ixDm11u0c0 e s ν
  have hixDm11u0c1_0 := ixDm11u0c1 e s ν
  have hixDm11u0c2_0 := ixDm11u0c2 e s ν
  simp only [qDm1pI, qDm1pR, qr1I, qr1R, qxDm11_0I]
  linear_combination w * β * k * V * hixDm11u0c0_0 + w ^ (2:ℕ) * c * α * k * V * hixDm11u0c1_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm11u0c2_0
/-- The closed form of the step `xDm11_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm11u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hν : ν ≠ 0) (X
    x_Dm1p x_r1 : ℂ) (hX : X = (1:ℂ) * x_Dm1p * x_r1) (h_Dm1p : x_Dm1p * ((qDm1pD w c e s ν : ℝ) :
    ℂ) = ((qDm1pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm1pI w c e s ν α β γ α₂ β₂ γ₂ α₃
    k V : ℝ) : ℂ) * I) (h_r1 : x_r1 * ((qr1D w c e s ν : ℝ) : ℂ) = ((qr1R w c e s ν α β γ α₂ β₂ γ₂
    α₃ k V : ℝ) : ℂ) + ((qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm11_0D w c e s ν : ℝ) : ℂ) = ((qxDm11_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm11_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((ν : ℝ) : ℂ)) ≠ 0 := by
    have h : (ν : ℝ) ≠ 0 := hν
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm11u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm11u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm11_0D w c e s ν * (ν) : ℝ) : ℂ) = (((1:ℝ) * 1 * qDm1pD w c e s ν * qr1D w c e s
      ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm1pD, qr1D, qxDm11_0D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_Dm1p * x_r1) * hD0 + ((1:ℂ) * x_r1 * ((qr1D w c e s ν : ℝ) : ℂ)) *
      h_Dm1p + ((1:ℂ) * (((qDm1pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm1pI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_r1 - hr - I * hi + ((1:ℂ) * ((qDm1pI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm11u1i0 (e s ν : ℝ) : ℝ :=
  -(28 * e ^ (5:ℕ) * s ^ (8:ℕ)) + 228 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 864 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 256 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 56 * e ^ (4:ℕ) * s ^ (9:ℕ) + 442 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 1590 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 476 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 272 * e ^ (4:ℕ) * s * ν ^ (8:ℕ) - 28 * e ^ (3:ℕ) * s ^ (10:ℕ)
  + 172 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 474 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 598 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 440 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 88 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ) - 182 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 78 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ) - 244 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 16 * e ^ (2:ℕ) * s * ν ^ (10:ℕ) - 46 * e * s ^ (10:ℕ) * ν ^ (2:ℕ)
  + 92 * e * s ^ (8:ℕ) * ν ^ (4:ℕ) + 300 * e * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 454 * e * s ^ (4:ℕ) * ν ^ (8:ℕ) + 680 * e * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 22 * s ^ (9:ℕ) * ν ^ (4:ℕ) - 156 * s ^ (7:ℕ) * ν ^ (6:ℕ) - 378 * s ^ (5:ℕ) * ν ^ (8:ℕ)
  + 664 * s ^ (3:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm11u1i1 (e s ν : ℝ) : ℝ :=
  -(14 * e ^ (3:ℕ) * s ^ (8:ℕ)) + 114 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 432 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 128 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 14 * e ^ (2:ℕ) * s ^ (9:ℕ) + 154 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 468 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 212 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 80 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) + 12 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 150 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 354 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 216 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 28 * s ^ (9:ℕ) * ν ^ (2:ℕ) + 114 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 438 * s ^ (5:ℕ) * ν ^ (6:ℕ) - 136 * s ^ (3:ℕ) * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm11u1i2 (e s ν : ℝ) : ℝ :=
  14 * e ^ (2:ℕ) * s ^ (8:ℕ) - 114 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 432 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 128 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 3 * e * s ^ (9:ℕ) - 52 * e * s ^ (7:ℕ) * ν ^ (2:ℕ) - 153 * e * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 6 * e * s ^ (3:ℕ) * ν ^ (6:ℕ) + 104 * e * s * ν ^ (8:ℕ) + 43 * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 60 * s ^ (6:ℕ) * ν ^ (4:ℕ) - 483 * s ^ (4:ℕ) * ν ^ (6:ℕ) + 52 * s ^ (2:ℕ) * ν ^ (8:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm11u1r0 (e s ν : ℝ) : ℝ :=
  164 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν + 276 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 624 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 128 * e ^ (5:ℕ) * s * ν ^ (7:ℕ)
  + 336 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν + 630 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 882 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 120 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 180 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν + 470 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  + 78 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) - 84 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 304 * e ^ (3:ℕ) * s * ν ^ (9:ℕ) + 8 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν
  + 252 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) + 366 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 1198 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 888 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 126 * e * s ^ (9:ℕ) * ν ^ (3:ℕ) - 162 * e * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 1332 * e * s ^ (5:ℕ) * ν ^ (7:ℕ) + 108 * e * s ^ (3:ℕ) * ν ^ (9:ℕ) - 144 * e * s * ν ^ (11:ℕ)
  - 10 * s ^ (10:ℕ) * ν ^ (3:ℕ) - 192 * s ^ (8:ℕ) * ν ^ (5:ℕ) - 210 * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 692 * s ^ (4:ℕ) * ν ^ (9:ℕ) - 144 * s ^ (2:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm11u1r1 (e s ν : ℝ) : ℝ :=
  82 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν + 138 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 312 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 64 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  + 96 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν + 138 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 318 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 72 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 14 * e * s ^ (9:ℕ) * ν + 122 * e * s ^ (7:ℕ) * ν ^ (3:ℕ) + 168 * e * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 388 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 16 * e * s * ν ^ (9:ℕ) + 122 * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 174 * s ^ (6:ℕ) * ν ^ (5:ℕ) - 396 * s ^ (4:ℕ) * ν ^ (7:ℕ) - 16 * s ^ (2:ℕ) * ν ^ (9:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm11u1r2 (e s ν : ℝ) : ℝ :=
  -(82 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν) - 138 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 312 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 64 * e ^ (2:ℕ) * s * ν ^ (7:ℕ)
  - 29 * e * s ^ (8:ℕ) * ν - 54 * e * s ^ (6:ℕ) * ν ^ (3:ℕ) + 51 * e * s ^ (4:ℕ) * ν ^ (5:ℕ)
  + 76 * e * s ^ (2:ℕ) * ν ^ (7:ℕ) + 3 * s ^ (9:ℕ) * ν - 134 * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 291 * s ^ (5:ℕ) * ν ^ (5:ℕ) + 318 * s ^ (3:ℕ) * ν ^ (7:ℕ) + 40 * s * ν ^ (9:ℕ)
/-- Real part of the numerator of `xDm11_1`. -/
def qxDm11_1R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxDm11u1r0 e s ν * w * β * k * V + pxDm11u1r1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxDm11u1r2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xDm11_1`. -/
def qxDm11_1I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxDm11u1i0 e s ν * w * β * k * V + pxDm11u1i1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxDm11u1i2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xDm11_1`. -/
def qxDm11_1D (_w _c _e s ν : ℝ) : ℝ := 72 * ν ^ (3:ℕ) * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm11u1c0 (e s ν : ℝ) :
    ((fES e s) * pxDm11u1i0 e s ν =
      pDm1yi0 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm1yi0, pp1r0, pxDm11u1i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm11u1c1 (e s ν : ℝ) :
    ((fES e s) * pxDm11u1i1 e s ν =
      pDm1yi1 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm1yi1, pp1r0, pxDm11u1i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm11u1c2 (e s ν : ℝ) :
    ((fES e s) * pxDm11u1i2 e s ν =
      pDm1yi2 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm1yi2, pp1r0, pxDm11u1i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm11u1c3 (e s ν : ℝ) :
    ((fES e s) * pxDm11u1r0 e s ν =
      pDm1yr0 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm1yr0, pp1r0, pxDm11u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm11u1c4 (e s ν : ℝ) :
    ((fES e s) * pxDm11u1r1 e s ν =
      pDm1yr1 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm1yr1, pp1r0, pxDm11u1r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11_1`. -/
@[tmio M, powerlib_domain] private theorem ixDm11u1c5 (e s ν : ℝ) :
    ((fES e s) * pxDm11u1r2 e s ν =
      pDm1yr2 e s ν * pp1r0 e s ν) := by
  simp only [fES, pDm1yr2, pp1r0, pxDm11u1r2]; ring
/-- The real part of the step `xDm11_1`. -/
@[tmio M, powerlib_domain] private theorem axDm11u1r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm11_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qDm1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qDm1yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm11u1c3_0 := ixDm11u1c3 e s ν
  have hixDm11u1c4_0 := ixDm11u1c4 e s ν
  have hixDm11u1c5_0 := ixDm11u1c5 e s ν
  simp only [qDm1yI, qDm1yR, qp1I, qp1R, qxDm11_1R]
  linear_combination w * β * k * V * hixDm11u1c3_0 + w ^ (2:ℕ) * c * α * k * V * hixDm11u1c4_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm11u1c5_0
/-- The imaginary part of the step `xDm11_1`. -/
@[tmio M, powerlib_domain] private theorem axDm11u1i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm11_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * ((fES e s)) =
      qDm1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qDm1yI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qp1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm11u1c0_0 := ixDm11u1c0 e s ν
  have hixDm11u1c1_0 := ixDm11u1c1 e s ν
  have hixDm11u1c2_0 := ixDm11u1c2 e s ν
  simp only [qDm1yI, qDm1yR, qp1I, qp1R, qxDm11_1I]
  linear_combination w * β * k * V * hixDm11u1c0_0 + w ^ (2:ℕ) * c * α * k * V * hixDm11u1c1_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm11u1c2_0
/-- The closed form of the step `xDm11_1` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm11u1 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) (hes : e + s ≠ 0)
    (X x_Dm1y x_p1 : ℂ) (hX : X = (1:ℂ) * x_Dm1y * x_p1) (h_Dm1y : x_Dm1y * ((qDm1yD w c e s ν :
    ℝ) : ℂ) = ((qDm1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm1yI w c e s ν α β γ α₂ β₂
    γ₂ α₃ k V : ℝ) : ℂ) * I) (h_p1 : x_p1 * ((qp1D w c e s ν : ℝ) : ℂ) = ((qp1R w c e s ν α β γ α₂
    β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qp1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm11_1D w c e s ν : ℝ) : ℂ) = ((qxDm11_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm11_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (((fES e s : ℝ) : ℂ)) ≠ 0 := by
    have h : ((fES e s) : ℝ) ≠ 0 := fES_ne hes
    exact_mod_cast h
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm11u1r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm11u1i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm11_1D w c e s ν * ((fES e s)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qDm1yD w c e s ν * qp1D
      w c e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm1yD, qp1D, qxDm11_1D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_Dm1y * x_p1) * hD0 + ((1:ℂ) * x_p1 * ((qp1D w c e s ν : ℝ) : ℂ)) *
      h_Dm1y + ((1:ℂ) * (((qDm1yR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm1yI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_p1 - hr - I * hi + ((1:ℂ) * ((qDm1yI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qp1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm11i0 (e s ν : ℝ) : ℝ :=
  -(92 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν) + 280 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 1476 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 560 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 64 * e ^ (5:ℕ) * ν ^ (9:ℕ) - 153 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  + 645 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 2817 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 801 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 228 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  - 61 * e ^ (3:ℕ) * s ^ (10:ℕ) * ν + 257 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 807 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ) - 961 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ)
  - 994 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ) - 408 * e ^ (3:ℕ) * ν ^ (11:ℕ)
  - 169 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ) - 169 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ)
  + 621 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ) - 943 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 700 * e ^ (2:ℕ) * s * ν ^ (11:ℕ) - 61 * e * s ^ (10:ℕ) * ν ^ (3:ℕ)
  + 385 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 887 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  - 1249 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) + 1006 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 104 * e * ν ^ (13:ℕ)
  + 20 * s ^ (9:ℕ) * ν ^ (5:ℕ) - 454 * s ^ (7:ℕ) * ν ^ (7:ℕ) - 1008 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  + 1298 * s ^ (3:ℕ) * ν ^ (11:ℕ) + 104 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm11i1 (e s ν : ℝ) : ℝ :=
  -(46 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν) + 140 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 738 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 280 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 32 * e ^ (3:ℕ) * ν ^ (9:ℕ) - 34 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν
  + 260 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) + 846 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 376 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 64 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  - 18 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) + 132 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 510 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) - 600 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) - 96 * e * ν ^ (11:ℕ)
  - 42 * s ^ (9:ℕ) * ν ^ (3:ℕ) + 288 * s ^ (7:ℕ) * ν ^ (5:ℕ) + 942 * s ^ (5:ℕ) * ν ^ (7:ℕ)
  - 300 * s ^ (3:ℕ) * ν ^ (9:ℕ) - 48 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm11i2 (e s ν : ℝ) : ℝ :=
  46 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν - 140 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 738 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 280 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 32 * e ^ (2:ℕ) * ν ^ (9:ℕ) + 13 * e * s ^ (9:ℕ) * ν - 53 * e * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 165 * e * s ^ (5:ℕ) * ν ^ (5:ℕ) + 97 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) + 196 * e * s * ν ^ (9:ℕ)
  + 104 * s ^ (8:ℕ) * ν ^ (3:ℕ) - 58 * s ^ (6:ℕ) * ν ^ (5:ℕ) - 876 * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 206 * s ^ (2:ℕ) * ν ^ (9:ℕ) + 56 * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm11r0 (e s ν : ℝ) : ℝ :=
  -(8 * e ^ (5:ℕ) * s ^ (9:ℕ)) + 316 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 576 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 1268 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 208 * e ^ (5:ℕ) * s * ν ^ (8:ℕ) - 8 * e ^ (4:ℕ) * s ^ (10:ℕ)
  + 630 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 1106 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 2054 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 318 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 248 * e ^ (4:ℕ) * ν ^ (10:ℕ) + 291 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 531 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 447 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 261 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) + 84 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  - 23 * e ^ (2:ℕ) * s ^ (10:ℕ) * ν ^ (2:ℕ) + 279 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 509 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ) - 1823 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 1494 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ) - 328 * e ^ (2:ℕ) * ν ^ (12:ℕ)
  + 263 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) - 145 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 2211 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) + 89 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) - 700 * e * s * ν ^ (12:ℕ)
  - 15 * s ^ (10:ℕ) * ν ^ (4:ℕ) - 315 * s ^ (8:ℕ) * ν ^ (6:ℕ) - 237 * s ^ (6:ℕ) * ν ^ (8:ℕ)
  + 1419 * s ^ (4:ℕ) * ν ^ (10:ℕ) - 372 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm11r1 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (3:ℕ) * s ^ (9:ℕ)) + 158 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 288 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 634 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 104 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) + 186 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 228 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 726 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 192 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 96 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  + 4 * e * s ^ (9:ℕ) * ν ^ (2:ℕ) + 130 * e * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 192 * e * s ^ (5:ℕ) * ν ^ (6:ℕ) - 710 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 88 * e * s * ν ^ (10:ℕ)
  + 214 * s ^ (8:ℕ) * ν ^ (4:ℕ) + 220 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 954 * s ^ (4:ℕ) * ν ^ (8:ℕ)
  - 128 * s ^ (2:ℕ) * ν ^ (10:ℕ) - 32 * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm11r2 (e s ν : ℝ) : ℝ :=
  4 * e ^ (2:ℕ) * s ^ (9:ℕ) - 158 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 288 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 634 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 104 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) - 58 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 82 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 138 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 74 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 88 * e * ν ^ (10:ℕ) + 17 * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 211 * s ^ (7:ℕ) * ν ^ (4:ℕ) - 453 * s ^ (5:ℕ) * ν ^ (6:ℕ) + 731 * s ^ (3:ℕ) * ν ^ (8:ℕ)
  + 92 * s * ν ^ (10:ℕ)
/-- Real part of the numerator of `xDm11`. -/
def qxDm11R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxDm11r0 e s ν * w * β * k * V + pxDm11r1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxDm11r2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xDm11`. -/
def qxDm11I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxDm11i0 e s ν * w * β * k * V + pxDm11i1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxDm11i2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xDm11`. -/
def qxDm11D (_w _c _e s ν : ℝ) : ℝ := 144 * ν ^ (4:ℕ) * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11`. -/
@[tmio M, powerlib_domain] private theorem ixDm11c0 (e s ν : ℝ) :
    (pxDm11i0 e s ν =
      (fS1 s ν) * pxDm10u0r0 e s ν + 2 * ν * pxDm11u1i0 e s ν) := by
  simp only [fS1, pxDm10u0r0, pxDm11i0, pxDm11u1i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11`. -/
@[tmio M, powerlib_domain] private theorem ixDm11c1 (e s ν : ℝ) :
    (pxDm11i1 e s ν =
      (fS1 s ν) * pxDm10u0r1 e s ν + 2 * ν * pxDm11u1i1 e s ν) := by
  simp only [fS1, pxDm10u0r1, pxDm11i1, pxDm11u1i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11`. -/
@[tmio M, powerlib_domain] private theorem ixDm11c2 (e s ν : ℝ) :
    (pxDm11i2 e s ν =
      (fS1 s ν) * pxDm10u0r2 e s ν + 2 * ν * pxDm11u1i2 e s ν) := by
  simp only [fS1, pxDm10u0r2, pxDm11i2, pxDm11u1i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11`. -/
@[tmio M, powerlib_domain] private theorem ixDm11c3 (e s ν : ℝ) :
    (pxDm11r0 e s ν =
      -((fS1 s ν) * pxDm10u0i0 e s ν) + 2 * ν * pxDm11u1r0 e s ν) := by
  simp only [fS1, pxDm10u0i0, pxDm11r0, pxDm11u1r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11`. -/
@[tmio M, powerlib_domain] private theorem ixDm11c4 (e s ν : ℝ) :
    (pxDm11r1 e s ν =
      -((fS1 s ν) * pxDm10u0i1 e s ν) + 2 * ν * pxDm11u1r1 e s ν) := by
  simp only [fS1, pxDm10u0i1, pxDm11r1, pxDm11u1r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm11`. -/
@[tmio M, powerlib_domain] private theorem ixDm11c5 (e s ν : ℝ) :
    (pxDm11r2 e s ν =
      -((fS1 s ν) * pxDm10u0i2 e s ν) + 2 * ν * pxDm11u1r2 e s ν) := by
  simp only [fS1, pxDm10u0i2, pxDm11r2, pxDm11u1r2]; ring
/-- The real part of the step `xDm11`. -/
@[tmio M, powerlib_domain] private theorem axDm11r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm11R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      (fS1 s ν) * qxDm11_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2 * ν * qxDm11_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm11c3_0 := ixDm11c3 e s ν
  have hixDm11c4_0 := ixDm11c4 e s ν
  have hixDm11c5_0 := ixDm11c5 e s ν
  simp only [qxDm11R, qxDm11_0R, qxDm11_1R]
  linear_combination w * β * k * V * hixDm11c3_0 + w ^ (2:ℕ) * c * α * k * V * hixDm11c4_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm11c5_0
/-- The imaginary part of the step `xDm11`. -/
@[tmio M, powerlib_domain] private theorem axDm11i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm11I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      (fS1 s ν) * qxDm11_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + 2 * ν * qxDm11_1I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm11c0_0 := ixDm11c0 e s ν
  have hixDm11c1_0 := ixDm11c1 e s ν
  have hixDm11c2_0 := ixDm11c2 e s ν
  simp only [qxDm11I, qxDm11_0I, qxDm11_1I]
  linear_combination w * β * k * V * hixDm11c0_0 + w ^ (2:ℕ) * c * α * k * V * hixDm11c1_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm11c2_0
/-- The closed form of the step `xDm11` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm11 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_xDm11_0
    x_xDm11_1 : ℂ) (hX : X = (1:ℂ) * x_xDm11_0 + (1:ℂ) * x_xDm11_1) (h_xDm11_0 : x_xDm11_0 *
    ((qxDm11_0D w c e s ν : ℝ) : ℂ) = ((qxDm11_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
    ((qxDm11_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) (h_xDm11_1 : x_xDm11_1 * ((qxDm11_1D
    w c e s ν : ℝ) : ℂ) = ((qxDm11_1R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qxDm11_1I w c e
    s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm11D w c e s ν : ℝ) : ℂ) = ((qxDm11R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm11I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm11r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm11i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm11D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * (fS1 s ν) * qxDm11_0D w c e s ν :
      ℝ) : ℂ) :=
    congrArg _ (by simp only [qxDm11D, qxDm11_0D]; ring)
  push_cast at hD0
  have hD1 : ((qxDm11D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((2:ℝ) * ν * qxDm11_1D w c e s ν : ℝ) :
      ℂ) :=
    congrArg _ (by simp only [qxDm11D, qxDm11_1D]; ring)
  push_cast at hD1
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_xDm11_0) * hD0 + ((1:ℂ) * ((fS1 s ν : ℝ) : ℂ)) * h_xDm11_0 + ((1:ℂ)
      * x_xDm11_1) * hD1 + ((2:ℂ) * ((ν : ℝ) : ℂ)) * h_xDm11_1 - hr - I * hi
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12u0i0 (e s ν : ℝ) : ℝ :=
  8 * e ^ (7:ℕ) * s ^ (7:ℕ) + 4 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 28 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 48 * e ^ (7:ℕ) * s * ν ^ (6:ℕ)
  + 16 * e ^ (6:ℕ) * s ^ (8:ℕ) + 2 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 48 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 106 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 184 * e ^ (6:ℕ) * ν ^ (8:ℕ) + 8 * e ^ (5:ℕ) * s ^ (9:ℕ)
  + 26 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) + 122 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  + 156 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) - 560 * e ^ (5:ℕ) * s * ν ^ (8:ℕ)
  + 62 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) + 246 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  + 76 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) - 692 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  - 80 * e ^ (4:ℕ) * ν ^ (10:ℕ) + 34 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  + 100 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 2 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 324 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 400 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  + 22 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 126 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  - 10 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 694 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  + 104 * e ^ (2:ℕ) * ν ^ (12:ℕ) + 26 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) + 82 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 120 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) - 508 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) + 208 * e * s * ν ^ (12:ℕ)
  - 24 * s ^ (8:ℕ) * ν ^ (6:ℕ) - 118 * s ^ (6:ℕ) * ν ^ (8:ℕ) - 134 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  + 104 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12u0i1 (e s ν : ℝ) : ℝ :=
  4 * e ^ (5:ℕ) * s ^ (7:ℕ) + 2 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 14 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 24 * e ^ (5:ℕ) * s * ν ^ (6:ℕ)
  + 4 * e ^ (4:ℕ) * s ^ (8:ℕ) - 10 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 42 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 16 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 64 * e ^ (4:ℕ) * ν ^ (8:ℕ) + 6 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 20 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 2 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 88 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) + 18 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 36 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 22 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 32 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) - 64 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  + 2 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) + 18 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 12 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) - 112 * e * s * ν ^ (10:ℕ) + 14 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  + 46 * s ^ (6:ℕ) * ν ^ (6:ℕ) + 20 * s ^ (4:ℕ) * ν ^ (8:ℕ) - 48 * s ^ (2:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12u0i2 (e s ν : ℝ) : ℝ :=
  -(4 * e ^ (4:ℕ) * s ^ (7:ℕ)) - 2 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 14 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 24 * e ^ (4:ℕ) * s * ν ^ (6:ℕ)
  - 4 * e ^ (3:ℕ) * s ^ (8:ℕ) + 16 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 58 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 22 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 56 * e ^ (3:ℕ) * ν ^ (8:ℕ) + 14 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 42 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 60 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 32 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) - 4 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 16 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 58 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 22 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) + 56 * e * ν ^ (10:ℕ) + 18 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 44 * s ^ (5:ℕ) * ν ^ (6:ℕ) + 46 * s ^ (3:ℕ) * ν ^ (8:ℕ) + 56 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12u0r0 (e s ν : ℝ) : ℝ :=
  -(36 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν) - 140 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 112 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 64 * e ^ (7:ℕ) * ν ^ (7:ℕ)
  - 85 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν - 342 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 249 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 332 * e ^ (6:ℕ) * s * ν ^ (7:ℕ)
  - 62 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν - 318 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 316 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 392 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 160 * e ^ (5:ℕ) * ν ^ (9:ℕ) - 13 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  - 178 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 331 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 138 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) - 200 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  - 70 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 168 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 94 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) + 112 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 224 * e ^ (3:ℕ) * ν ^ (11:ℕ) - 8 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 29 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) + 130 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 303 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) - 532 * e ^ (2:ℕ) * s * ν ^ (11:ℕ)
  - 8 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 114 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 270 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) - 392 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 5 * s ^ (9:ℕ) * ν ^ (5:ℕ)
  + 64 * s ^ (7:ℕ) * ν ^ (7:ℕ) + 119 * s ^ (5:ℕ) * ν ^ (9:ℕ) - 84 * s ^ (3:ℕ) * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12u0r1 (e s ν : ℝ) : ℝ :=
  -(18 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν) - 70 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 56 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 32 * e ^ (5:ℕ) * ν ^ (7:ℕ)
  - 28 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν - 114 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 90 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) + 104 * e ^ (4:ℕ) * s * ν ^ (7:ℕ)
  - 10 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν - 92 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 202 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 48 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 58 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 212 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 154 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 72 * e ^ (2:ℕ) * s * ν ^ (9:ℕ)
  - 10 * e * s ^ (8:ℕ) * ν ^ (3:ℕ) - 74 * e * s ^ (6:ℕ) * ν ^ (5:ℕ)
  - 132 * e * s ^ (4:ℕ) * ν ^ (7:ℕ) + 8 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) - 32 * e * ν ^ (11:ℕ)
  - 30 * s ^ (7:ℕ) * ν ^ (5:ℕ) - 98 * s ^ (5:ℕ) * ν ^ (7:ℕ) - 64 * s ^ (3:ℕ) * ν ^ (9:ℕ)
  - 32 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12u0r2 (e s ν : ℝ) : ℝ :=
  18 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν + 70 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 56 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 32 * e ^ (4:ℕ) * ν ^ (7:ℕ)
  + 29 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν + 116 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 139 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 20 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  + 11 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν + 64 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 153 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 68 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 32 * e ^ (2:ℕ) * ν ^ (9:ℕ) + 29 * e * s ^ (7:ℕ) * ν ^ (3:ℕ) + 116 * e * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 139 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 20 * e * s * ν ^ (9:ℕ) + 11 * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 46 * s ^ (6:ℕ) * ν ^ (5:ℕ) + 83 * s ^ (4:ℕ) * ν ^ (7:ℕ) + 12 * s ^ (2:ℕ) * ν ^ (9:ℕ)
/-- Real part of the numerator of `xDm12_0`. -/
def qxDm12_0R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxDm12u0r0 e s ν * w * β * k * V + pxDm12u0r1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxDm12u0r2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xDm12_0`. -/
def qxDm12_0I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxDm12u0i0 e s ν * w * β * k * V + pxDm12u0i1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxDm12u0i2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xDm12_0`. -/
def qxDm12_0D (_w c _e s ν : ℝ) : ℝ := 144 * c * ν ^ (5:ℕ) * (fS1 s ν) ^ (3:ℕ) * (fS4 s ν) ^ (2:ℕ)
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm12u0c0 (e s ν : ℝ) :
    (pxDm12u0i0 e s ν =
      pDm1pnr0 e s ν * pr2r0 e s ν) := by
  simp only [pDm1pnr0, pr2r0, pxDm12u0i0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm12u0c1 (e s ν : ℝ) :
    (pxDm12u0i1 e s ν =
      pDm1pnr1 e s ν * pr2r0 e s ν) := by
  simp only [pDm1pnr1, pr2r0, pxDm12u0i1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm12u0c2 (e s ν : ℝ) :
    (pxDm12u0i2 e s ν =
      pDm1pnr2 e s ν * pr2r0 e s ν) := by
  simp only [pDm1pnr2, pr2r0, pxDm12u0i2]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm12u0c3 (e s ν : ℝ) :
    (pxDm12u0r0 e s ν =
      -(pDm1pni0 e s ν * pr2r0 e s ν)) := by
  simp only [pDm1pni0, pr2r0, pxDm12u0r0]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm12u0c4 (e s ν : ℝ) :
    (pxDm12u0r1 e s ν =
      -(pDm1pni1 e s ν * pr2r0 e s ν)) := by
  simp only [pDm1pni1, pr2r0, pxDm12u0r1]; ring
set_option maxRecDepth 100000 in
/-- Coefficient identities of the step `xDm12_0`. -/
@[tmio M, powerlib_domain] private theorem ixDm12u0c5 (e s ν : ℝ) :
    (pxDm12u0r2 e s ν =
      -(pDm1pni2 e s ν * pr2r0 e s ν)) := by
  simp only [pDm1pni2, pr2r0, pxDm12u0r2]; ring
/-- The real part of the step `xDm12_0`. -/
@[tmio M, powerlib_domain] private theorem axDm12u0r (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm12_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qDm1pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      - qDm1pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm12u0c3_0 := ixDm12u0c3 e s ν
  have hixDm12u0c4_0 := ixDm12u0c4 e s ν
  have hixDm12u0c5_0 := ixDm12u0c5 e s ν
  simp only [qDm1pI, qDm1pR, qr2I, qr2R, qxDm12_0R]
  linear_combination w * β * k * V * hixDm12u0c3_0 + w ^ (2:ℕ) * c * α * k * V * hixDm12u0c4_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm12u0c5_0
/-- The imaginary part of the step `xDm12_0`. -/
@[tmio M, powerlib_domain] private theorem axDm12u0i (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    qxDm12_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * (1) =
      qDm1pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V
      + qDm1pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V * qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V := by
  have hixDm12u0c0_0 := ixDm12u0c0 e s ν
  have hixDm12u0c1_0 := ixDm12u0c1 e s ν
  have hixDm12u0c2_0 := ixDm12u0c2 e s ν
  simp only [qDm1pI, qDm1pR, qr2I, qr2R, qxDm12_0I]
  linear_combination w * β * k * V * hixDm12u0c0_0 + w ^ (2:ℕ) * c * α * k * V * hixDm12u0c1_0
    + w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V * hixDm12u0c2_0
/-- The closed form of the step `xDm12_0` of the composition of `harmG harmData 2`. -/
@[tmio M, powerlib_domain] theorem gxDm12u0 (w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ)  (X x_Dm1p x_r2 :
    ℂ) (hX : X = (1:ℂ) * x_Dm1p * x_r2) (h_Dm1p : x_Dm1p * ((qDm1pD w c e s ν : ℝ) : ℂ) = ((qDm1pR
    w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm1pI w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ)
    * I) (h_r2 : x_r2 * ((qr2D w c e s ν : ℝ) : ℂ) = ((qr2R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) :
    ℂ) + ((qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I) :
    X * ((qxDm12_0D w c e s ν : ℝ) : ℂ) = ((qxDm12_0R w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) +
        ((qxDm12_0I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I := by
  have hG : (1:ℂ) ≠ 0 := one_ne_zero
  have hr := congrArg (fun x : ℝ => (x : ℂ)) (axDm12u0r w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  have hi := congrArg (fun x : ℝ => (x : ℂ)) (axDm12u0i w c e s ν α β γ α₂ β₂ γ₂ α₃ k V)
  push_cast at hr hi
  have hD0 : ((qxDm12_0D w c e s ν * ((1:ℝ)) : ℝ) : ℂ) = (((1:ℝ) * 1 * qDm1pD w c e s ν * qr2D w c
      e s ν : ℝ) : ℂ) :=
    congrArg _ (by simp only [qDm1pD, qr2D, qxDm12_0D]; ring)
  push_cast at hD0
  rw [hX]; refine mul_right_cancel₀ hG ?_
  linear_combination ((1:ℂ) * x_Dm1p * x_r2) * hD0 + ((1:ℂ) * x_r2 * ((qr2D w c e s ν : ℝ) : ℂ)) *
      h_Dm1p + ((1:ℂ) * (((qDm1pR w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) + ((qDm1pI w c e s ν α
      β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * I)) * h_r2 - hr - I * hi + ((1:ℂ) * ((qDm1pI w c e s ν α β γ
      α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * ((qr2I w c e s ν α β γ α₂ β₂ γ₂ α₃ k V : ℝ) : ℂ) * 1) *
      Complex.I_sq
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12u1i0 (e s ν : ℝ) : ℝ :=
  28 * e ^ (7:ℕ) * s ^ (7:ℕ) - 228 * e ^ (7:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 864 * e ^ (7:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 256 * e ^ (7:ℕ) * s * ν ^ (6:ℕ)
  + 56 * e ^ (6:ℕ) * s ^ (8:ℕ) - 442 * e ^ (6:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 1590 * e ^ (6:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 476 * e ^ (6:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 272 * e ^ (6:ℕ) * ν ^ (8:ℕ) + 28 * e ^ (5:ℕ) * s ^ (9:ℕ)
  - 144 * e ^ (5:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ) - 702 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ)
  - 266 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ) + 696 * e ^ (5:ℕ) * s * ν ^ (8:ℕ)
  + 144 * e ^ (4:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ) - 260 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ)
  - 1668 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ) + 720 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ)
  + 256 * e ^ (4:ℕ) * ν ^ (10:ℕ) + 74 * e ^ (3:ℕ) * s ^ (9:ℕ) * ν ^ (2:ℕ)
  - 264 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (4:ℕ) - 774 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (6:ℕ)
  + 1052 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (8:ℕ) - 240 * e ^ (3:ℕ) * s * ν ^ (10:ℕ)
  + 66 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (4:ℕ) + 338 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (6:ℕ)
  + 300 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (8:ℕ) - 420 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (10:ℕ)
  - 16 * e ^ (2:ℕ) * ν ^ (12:ℕ) + 46 * e * s ^ (9:ℕ) * ν ^ (4:ℕ) - 92 * e * s ^ (7:ℕ) * ν ^ (6:ℕ)
  - 300 * e * s ^ (5:ℕ) * ν ^ (8:ℕ) + 454 * e * s ^ (3:ℕ) * ν ^ (10:ℕ) - 680 * e * s * ν ^ (12:ℕ)
  - 22 * s ^ (8:ℕ) * ν ^ (6:ℕ) + 156 * s ^ (6:ℕ) * ν ^ (8:ℕ) + 378 * s ^ (4:ℕ) * ν ^ (10:ℕ)
  - 664 * s ^ (2:ℕ) * ν ^ (12:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12u1i1 (e s ν : ℝ) : ℝ :=
  14 * e ^ (5:ℕ) * s ^ (7:ℕ) - 114 * e ^ (5:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  - 432 * e ^ (5:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) + 128 * e ^ (5:ℕ) * s * ν ^ (6:ℕ)
  + 14 * e ^ (4:ℕ) * s ^ (8:ℕ) - 154 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  - 468 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) + 212 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  + 80 * e ^ (4:ℕ) * ν ^ (8:ℕ) + 2 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  - 264 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) - 786 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  + 344 * e ^ (3:ℕ) * s * ν ^ (8:ℕ) + 42 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν ^ (2:ℕ)
  - 268 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (4:ℕ) - 906 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (6:ℕ)
  + 348 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (8:ℕ) + 80 * e ^ (2:ℕ) * ν ^ (10:ℕ)
  - 12 * e * s ^ (7:ℕ) * ν ^ (4:ℕ) - 150 * e * s ^ (5:ℕ) * ν ^ (6:ℕ)
  - 354 * e * s ^ (3:ℕ) * ν ^ (8:ℕ) + 216 * e * s * ν ^ (10:ℕ) + 28 * s ^ (8:ℕ) * ν ^ (4:ℕ)
  - 114 * s ^ (6:ℕ) * ν ^ (6:ℕ) - 438 * s ^ (4:ℕ) * ν ^ (8:ℕ) + 136 * s ^ (2:ℕ) * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12u1i2 (e s ν : ℝ) : ℝ :=
  -(14 * e ^ (4:ℕ) * s ^ (7:ℕ)) + 114 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (2:ℕ)
  + 432 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (4:ℕ) - 128 * e ^ (4:ℕ) * s * ν ^ (6:ℕ)
  - 3 * e ^ (3:ℕ) * s ^ (8:ℕ) + 52 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (2:ℕ)
  + 153 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (4:ℕ) - 6 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (6:ℕ)
  - 104 * e ^ (3:ℕ) * ν ^ (8:ℕ) - 57 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (2:ℕ)
  + 174 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (4:ℕ) + 915 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (6:ℕ)
  - 180 * e ^ (2:ℕ) * s * ν ^ (8:ℕ) - 3 * e * s ^ (8:ℕ) * ν ^ (2:ℕ)
  + 52 * e * s ^ (6:ℕ) * ν ^ (4:ℕ) + 153 * e * s ^ (4:ℕ) * ν ^ (6:ℕ)
  - 6 * e * s ^ (2:ℕ) * ν ^ (8:ℕ) - 104 * e * ν ^ (10:ℕ) - 43 * s ^ (7:ℕ) * ν ^ (4:ℕ)
  + 60 * s ^ (5:ℕ) * ν ^ (6:ℕ) + 483 * s ^ (3:ℕ) * ν ^ (8:ℕ) - 52 * s * ν ^ (10:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12u1r0 (e s ν : ℝ) : ℝ :=
  -(164 * e ^ (7:ℕ) * s ^ (6:ℕ) * ν) - 276 * e ^ (7:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 624 * e ^ (7:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 128 * e ^ (7:ℕ) * ν ^ (7:ℕ)
  - 336 * e ^ (6:ℕ) * s ^ (7:ℕ) * ν - 630 * e ^ (6:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 882 * e ^ (6:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 120 * e ^ (6:ℕ) * s * ν ^ (7:ℕ)
  - 180 * e ^ (5:ℕ) * s ^ (8:ℕ) * ν - 634 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 354 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 708 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 176 * e ^ (5:ℕ) * ν ^ (9:ℕ) - 8 * e ^ (4:ℕ) * s ^ (9:ℕ) * ν
  - 588 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ) - 996 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ)
  + 2080 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ) + 768 * e ^ (4:ℕ) * s * ν ^ (9:ℕ)
  - 306 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν ^ (3:ℕ) - 308 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (5:ℕ)
  + 1254 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (7:ℕ) - 24 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (9:ℕ)
  + 448 * e ^ (3:ℕ) * ν ^ (11:ℕ) + 2 * e ^ (2:ℕ) * s ^ (9:ℕ) * ν ^ (3:ℕ)
  - 60 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (5:ℕ) - 156 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (7:ℕ)
  + 506 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (9:ℕ) + 1032 * e ^ (2:ℕ) * s * ν ^ (11:ℕ)
  - 126 * e * s ^ (8:ℕ) * ν ^ (5:ℕ) + 162 * e * s ^ (6:ℕ) * ν ^ (7:ℕ)
  + 1332 * e * s ^ (4:ℕ) * ν ^ (9:ℕ) - 108 * e * s ^ (2:ℕ) * ν ^ (11:ℕ) + 144 * e * ν ^ (13:ℕ)
  + 10 * s ^ (9:ℕ) * ν ^ (5:ℕ) + 192 * s ^ (7:ℕ) * ν ^ (7:ℕ) + 210 * s ^ (5:ℕ) * ν ^ (9:ℕ)
  - 692 * s ^ (3:ℕ) * ν ^ (11:ℕ) + 144 * s * ν ^ (13:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12u1r1 (e s ν : ℝ) : ℝ :=
  -(82 * e ^ (5:ℕ) * s ^ (6:ℕ) * ν) - 138 * e ^ (5:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  + 312 * e ^ (5:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) - 64 * e ^ (5:ℕ) * ν ^ (7:ℕ)
  - 96 * e ^ (4:ℕ) * s ^ (7:ℕ) * ν - 138 * e ^ (4:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  + 318 * e ^ (4:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 72 * e ^ (4:ℕ) * s * ν ^ (7:ℕ)
  - 14 * e ^ (3:ℕ) * s ^ (8:ℕ) * ν - 204 * e ^ (3:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  - 306 * e ^ (3:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) + 700 * e ^ (3:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  - 48 * e ^ (3:ℕ) * ν ^ (9:ℕ) - 218 * e ^ (2:ℕ) * s ^ (7:ℕ) * ν ^ (3:ℕ)
  - 312 * e ^ (2:ℕ) * s ^ (5:ℕ) * ν ^ (5:ℕ) + 714 * e ^ (2:ℕ) * s ^ (3:ℕ) * ν ^ (7:ℕ)
  - 56 * e ^ (2:ℕ) * s * ν ^ (9:ℕ) - 14 * e * s ^ (8:ℕ) * ν ^ (3:ℕ)
  - 122 * e * s ^ (6:ℕ) * ν ^ (5:ℕ) - 168 * e * s ^ (4:ℕ) * ν ^ (7:ℕ)
  + 388 * e * s ^ (2:ℕ) * ν ^ (9:ℕ) + 16 * e * ν ^ (11:ℕ) - 122 * s ^ (7:ℕ) * ν ^ (5:ℕ)
  - 174 * s ^ (5:ℕ) * ν ^ (7:ℕ) + 396 * s ^ (3:ℕ) * ν ^ (9:ℕ) + 16 * s * ν ^ (11:ℕ)
/-- A coefficient polynomial of the closed form of `harmG harmData 2`. -/
def pxDm12u1r2 (e s ν : ℝ) : ℝ :=
  82 * e ^ (4:ℕ) * s ^ (6:ℕ) * ν + 138 * e ^ (4:ℕ) * s ^ (4:ℕ) * ν ^ (3:ℕ)
  - 312 * e ^ (4:ℕ) * s ^ (2:ℕ) * ν ^ (5:ℕ) + 64 * e ^ (4:ℕ) * ν ^ (7:ℕ)
  + 29 * e ^ (3:ℕ) * s ^ (7:ℕ) * ν + 54 * e ^ (3:ℕ) * s ^ (5:ℕ) * ν ^ (3:ℕ)
  - 51 * e ^ (3:ℕ) * s ^ (3:ℕ) * ν ^ (5:ℕ) - 76 * e ^ (3:ℕ) * s * ν ^ (7:ℕ)
  - 3 * e ^ (2:ℕ) * s ^ (8:ℕ) * ν + 216 * e ^ (2:ℕ) * s ^ (6:ℕ) * ν ^ (3:ℕ)
  + 429 * e ^ (2:ℕ) * s ^ (4:ℕ) * ν ^ (5:ℕ) - 630 * e ^ (2:ℕ) * s ^ (2:ℕ) * ν ^ (7:ℕ)
  + 24 * e ^ (2:ℕ) * ν ^ (9:ℕ) + 29 * e * s ^ (7:ℕ) * ν ^ (3:ℕ) + 54 * e * s ^ (5:ℕ) * ν ^ (5:ℕ)
  - 51 * e * s ^ (3:ℕ) * ν ^ (7:ℕ) - 76 * e * s * ν ^ (9:ℕ) - 3 * s ^ (8:ℕ) * ν ^ (3:ℕ)
  + 134 * s ^ (6:ℕ) * ν ^ (5:ℕ) + 291 * s ^ (4:ℕ) * ν ^ (7:ℕ) - 318 * s ^ (2:ℕ) * ν ^ (9:ℕ)
  - 40 * ν ^ (11:ℕ)
/-- Real part of the numerator of `xDm12_1`. -/
def qxDm12_1R (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxDm12u1r0 e s ν * w * β * k * V + pxDm12u1r1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxDm12u1r2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Imaginary part of the numerator of `xDm12_1`. -/
def qxDm12_1I (w c e s ν α β γ _α₂ _β₂ _γ₂ _α₃ k V : ℝ) : ℝ :=
  pxDm12u1i0 e s ν * w * β * k * V + pxDm12u1i1 e s ν * w ^ (2:ℕ) * c * α * k * V
  + pxDm12u1i2 e s ν * w ^ (2:ℕ) * c ^ (2:ℕ) * γ * k * V
/-- Denominator of `xDm12_1`. -/
def qxDm12_1D (_w c _e s ν : ℝ) : ℝ := 72 * c * ν ^ (3:ℕ) * (fS1 s ν) ^ (4:ℕ) * (fS4 s ν) ^ (2:ℕ)

end powerlib.Synchronous.OneAxisFieldPumped.HarmTwoChain

end
