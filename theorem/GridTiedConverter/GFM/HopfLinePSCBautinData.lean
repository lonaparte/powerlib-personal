import theorem.GridTiedConverter.GFM.HopfLinePSCCore

/-! # Hopf and fold points of power synchronization on a dynamic line: the Bautin form

Part `BautinData` of the proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`. Sections: the
Bautin form.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLinePSC`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLinePSCCore`.

Results
* `bautinG` — The coefficient `𝔊_P(κ, σ, w)` of the angle term in the PSC Bautin form.
* `bautinH` — The angle-free part `ℌ_P(κ, σ, w)` of the PSC Bautin form.
* `bautinForm` — **The Bautin form of power synchronization on the line**:
  `𝔅_P(κ, σ, w, t) = 𝔊_P t (t − 2a₁) + a₂ a₁² ℌ_P` with `a₁ = σ² + w² − 2σκ`, `a₂ = 2σ − κ`
  (`κ = K_p Q`, `σ = R/L`, `w = ω₀`, `t` the angle term `K_p (ω₀ P_ref − σ Q)`).
* `pcJ` — The Jacobian pattern of the rotated frame.
* `pcBil` — The second-derivative pattern.
* `pcTri` — The third-derivative pattern.
* `pcQC` — The right eigenvector.
* `pcLC` — The unnormalised left eigenvector.
* `pcCC` — The pairing `⟨p̃, q⟩ = 2BWO(j(2S − K) − O)`.
* `pcDC` — `det(2iω − J) = −3O²(2S − K + 2Oj)`.
* `pcRC` — `det J` times the solution of `J r = B(q, q̄)` (the adjugate applied to `B(q, q̄)`,
  reduced modulo the boundary relations).
* `pcSC` — `pcDC` times the solution of `(2iω − J) s = B(q, q)`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLinePSC`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.HopfLinePSCCore`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace PSC
open Complex Matrix Polynomial
open powerlib.Dynamics (State coord)
open powerlib.NormalForm.LyapunovCoefficient

/-! ## The Bautin form -/

/-- The coefficient `𝔊_P(κ, σ, w)` of the angle term in the PSC Bautin form. -/
def bautinG (κ σ w : ℝ) : ℝ :=
  -6 * κ ^ 4 * σ + 20 * κ ^ 3 * σ ^ 2 + 4 * κ ^ 3 * w ^ 2 - 35 * κ ^ 2 * σ ^ 3 -
    27 * κ ^ 2 * σ * w ^ 2 + 31 * κ * σ ^ 4 + 38 * κ * σ ^ 2 * w ^ 2 + 7 * κ * w ^ 4 -
    10 * σ ^ 5 - 16 * σ ^ 3 * w ^ 2 - 6 * σ * w ^ 4

/-- The angle-free part `ℌ_P(κ, σ, w)` of the PSC Bautin form. -/
def bautinH (κ σ w : ℝ) : ℝ :=
  -4 * κ ^ 4 + κ ^ 3 * σ + 7 * κ ^ 2 * σ ^ 2 + 3 * κ ^ 2 * w ^ 2 - 4 * κ * σ ^ 3 -
    8 * κ * σ * w ^ 2 + 4 * σ ^ 2 * w ^ 2 + 4 * w ^ 4

/-- **The Bautin form of power synchronization on the line**:
`𝔅_P(κ, σ, w, t) = 𝔊_P t (t − 2a₁) + a₂ a₁² ℌ_P` with `a₁ = σ² + w² − 2σκ`, `a₂ = 2σ − κ`
(`κ = K_p Q`, `σ = R/L`, `w = ω₀`, `t` the angle term `K_p (ω₀ P_ref − σ Q)`). -/
def bautinForm (κ σ w t : ℝ) : ℝ :=
  bautinG κ σ w * t * (t - 2 * (σ ^ 2 + w ^ 2 - 2 * σ * κ)) +
    (2 * σ - κ) * (σ ^ 2 + w ^ 2 - 2 * σ * κ) ^ 2 * bautinH κ σ w

/-! ## Exact algebra of the critical data

The Jacobian pattern of the rotated frame, the critical eigenvectors and the resolvent solutions
as polynomial vectors in complex atoms `G = K_p E`, `B = E/L`, `K = K_p Q`, `N = K_p P_ref`,
`S = σ`, `W = ω₀`, `O = ω` and a square root `j` of `−1`, under the boundary relations
`h1 : O² = S² + W² − 2SK`, `h2 : GBW = 2S(O² + K²)`; every identity is checked by
`linear_combination` with its polynomial certificate. -/


namespace Internal

/-- The Jacobian pattern of the rotated frame. -/
def pcJ (G B K S W : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![K, -G, 0; 0, -S, W; B, -W, -S]

/-- The second-derivative pattern. -/
def pcBil (G B N : ℂ) (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![N * (u 0 * v 0) - G * (u 0 * v 2 + u 2 * v 0), -B * (u 0 * v 0), 0]

/-- The third-derivative pattern. -/
def pcTri (G B K : ℂ) (u v z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![G * (u 0 * v 0 * z 1 + u 0 * v 1 * z 0 + u 1 * v 0 * z 0) - K * (u 0 * v 0 * z 0), 0,
    -B * (u 0 * v 0 * z 0)]

/-- The right eigenvector. -/
def pcQC (B S W O j : ℂ) : Fin 3 → ℂ :=
  ![(S + j * O) ^ 2 + W ^ 2, B * W, B * (S + j * O)]

/-- The unnormalised left eigenvector. -/
def pcLC (B K S W O j : ℂ) : Fin 3 → ℂ :=
  ![B * W, (S - j * O) * (-(j * O) - K), W * (-(j * O) - K)]

/-- The pairing `⟨p̃, q⟩ = 2BWO(j(2S − K) − O)`. -/
def pcCC (B K S W O j : ℂ) : ℂ := 2 * B * W * O * (j * (2 * S - K) - O)

/-- `det(2iω − J) = −3O²(2S − K + 2Oj)`. -/
def pcDC (K S O j : ℂ) : ℂ := -3 * O ^ 2 * (2 * S - K + 2 * O * j)

/-- `det J` times the solution of `J r = B(q, q̄)` (the adjugate applied to `B(q, q̄)`,
reduced modulo the boundary relations). -/
def pcRC (G B K N S W : ℂ) : Fin 3 → ℂ :=
  ![4 * G * B * K ^ (2:ℕ) * S ^ (3:ℕ) - 4 * G * B * K * S ^ (4:ℕ) + 8 * K ^ (3:ℕ) * S ^ (3:ℕ) * W +
    4 * K ^ (2:ℕ) * N * S ^ (4:ℕ) + 4 * K ^ (2:ℕ) * N * S ^ (2:ℕ) * W ^ (2:ℕ) -
    24 * K ^ (2:ℕ) * S ^ (4:ℕ) * W - 8 * K ^ (2:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) - 8 * K * N * S ^ (5:ℕ) -
    8 * K * N * S ^ (3:ℕ) * W ^ (2:ℕ) + 24 * K * S ^ (5:ℕ) * W + 24 * K * S ^ (3:ℕ) * W ^ (3:ℕ) +
    4 * N * S ^ (6:ℕ) + 8 * N * S ^ (4:ℕ) * W ^ (2:ℕ) + 4 * N * S ^ (2:ℕ) * W ^ (4:ℕ) -
    8 * S ^ (6:ℕ) * W - 16 * S ^ (4:ℕ) * W ^ (3:ℕ) - 8 * S ^ (2:ℕ) * W ^ (5:ℕ),
    12 * B * K ^ (3:ℕ) * S ^ (3:ℕ) + 4 * B * K ^ (2:ℕ) * N * S ^ (2:ℕ) * W -
    32 * B * K ^ (2:ℕ) * S ^ (4:ℕ) - 8 * B * K ^ (2:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) -
    8 * B * K * N * S ^ (3:ℕ) * W + 28 * B * K * S ^ (5:ℕ) + 28 * B * K * S ^ (3:ℕ) * W ^ (2:ℕ) +
    4 * B * N * S ^ (4:ℕ) * W + 4 * B * N * S ^ (2:ℕ) * W ^ (3:ℕ) - 8 * B * S ^ (6:ℕ) -
    16 * B * S ^ (4:ℕ) * W ^ (2:ℕ) - 8 * B * S ^ (2:ℕ) * W ^ (4:ℕ),
    4 * G * B ^ (2:ℕ) * K ^ (2:ℕ) * S ^ (2:ℕ) - 4 * G * B ^ (2:ℕ) * K * S ^ (3:ℕ) -
    4 * B * K ^ (3:ℕ) * S ^ (2:ℕ) * W + 4 * B * K ^ (2:ℕ) * N * S ^ (3:ℕ) +
    8 * B * K ^ (2:ℕ) * S ^ (3:ℕ) * W - 8 * B * K * N * S ^ (4:ℕ) - 4 * B * K * S ^ (4:ℕ) * W -
    4 * B * K * S ^ (2:ℕ) * W ^ (3:ℕ) + 4 * B * N * S ^ (5:ℕ) + 4 * B * N * S ^ (3:ℕ) * W ^ (2:ℕ)]

/-- `pcDC` times the solution of `(2iω − J) s = B(q, q)`. -/
def pcSC (G B K N S W O j : ℂ) : Fin 3 → ℂ :=
  ![-92 * G * B * K ^ (2:ℕ) * S ^ (3:ℕ) - 24 * G * B * K ^ (2:ℕ) * S ^ (2:ℕ) * O * j +
    44 * G * B * K * S ^ (4:ℕ) - 44 * G * B * K * S ^ (3:ℕ) * O * j + 20 * G * B * S ^ (4:ℕ) * O * j
    + 32 * K ^ (3:ℕ) * N * S ^ (3:ℕ) + 136 * K ^ (3:ℕ) * S ^ (3:ℕ) * W +
    24 * K ^ (3:ℕ) * S ^ (2:ℕ) * W * O * j + 116 * K ^ (2:ℕ) * N * S ^ (4:ℕ) +
    80 * K ^ (2:ℕ) * N * S ^ (3:ℕ) * O * j - 12 * K ^ (2:ℕ) * N * S ^ (2:ℕ) * W ^ (2:ℕ) -
    296 * K ^ (2:ℕ) * S ^ (4:ℕ) * W - 8 * K ^ (2:ℕ) * S ^ (3:ℕ) * W * O * j -
    24 * K ^ (2:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) - 88 * K * N * S ^ (5:ℕ) + 8 * K * N * S ^ (4:ℕ) * O * j
    - 88 * K * N * S ^ (3:ℕ) * W ^ (2:ℕ) - 24 * K * N * S ^ (2:ℕ) * W ^ (2:ℕ) * O * j +
    184 * K * S ^ (5:ℕ) * W - 56 * K * S ^ (4:ℕ) * W * O * j + 184 * K * S ^ (3:ℕ) * W ^ (3:ℕ) +
    24 * K * S ^ (2:ℕ) * W ^ (3:ℕ) * O * j + 12 * N * S ^ (6:ℕ) - 16 * N * S ^ (5:ℕ) * O * j +
    24 * N * S ^ (4:ℕ) * W ^ (2:ℕ) - 16 * N * S ^ (3:ℕ) * W ^ (2:ℕ) * O * j +
    12 * N * S ^ (2:ℕ) * W ^ (4:ℕ) - 24 * S ^ (6:ℕ) * W + 40 * S ^ (5:ℕ) * W * O * j -
    48 * S ^ (4:ℕ) * W ^ (3:ℕ) + 40 * S ^ (3:ℕ) * W ^ (3:ℕ) * O * j - 24 * S ^ (2:ℕ) * W ^ (5:ℕ),
    -20 * B * K ^ (3:ℕ) * S ^ (3:ℕ) + 4 * B * K ^ (2:ℕ) * N * S ^ (2:ℕ) * W -
    32 * B * K ^ (2:ℕ) * S ^ (4:ℕ) - 40 * B * K ^ (2:ℕ) * S ^ (3:ℕ) * O * j +
    8 * B * K ^ (2:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) + 8 * B * K * N * S ^ (3:ℕ) * W +
    8 * B * K * N * S ^ (2:ℕ) * W * O * j + 36 * B * K * S ^ (5:ℕ) + 16 * B * K * S ^ (4:ℕ) * O * j
    + 36 * B * K * S ^ (3:ℕ) * W ^ (2:ℕ) + 16 * B * K * S ^ (2:ℕ) * W ^ (2:ℕ) * O * j -
    4 * B * N * S ^ (4:ℕ) * W - 4 * B * N * S ^ (2:ℕ) * W ^ (3:ℕ) - 8 * B * S ^ (6:ℕ) -
    16 * B * S ^ (4:ℕ) * W ^ (2:ℕ) - 8 * B * S ^ (2:ℕ) * W ^ (4:ℕ),
    -12 * G * B ^ (2:ℕ) * K ^ (2:ℕ) * S ^ (2:ℕ) - 12 * G * B ^ (2:ℕ) * K * S ^ (3:ℕ) -
    20 * G * B ^ (2:ℕ) * K * S ^ (2:ℕ) * O * j + 8 * G * B ^ (2:ℕ) * S ^ (4:ℕ) +
    4 * G * B ^ (2:ℕ) * S ^ (3:ℕ) * O * j + 12 * B * K ^ (3:ℕ) * S ^ (2:ℕ) * W +
    36 * B * K ^ (2:ℕ) * N * S ^ (3:ℕ) + 8 * B * K ^ (2:ℕ) * N * S ^ (2:ℕ) * O * j +
    8 * B * K ^ (2:ℕ) * S ^ (3:ℕ) * W + 16 * B * K ^ (2:ℕ) * S ^ (2:ℕ) * W * O * j -
    8 * B * K * N * S ^ (4:ℕ) + 24 * B * K * N * S ^ (3:ℕ) * O * j -
    16 * B * K * N * S ^ (2:ℕ) * W ^ (2:ℕ) - 28 * B * K * S ^ (4:ℕ) * W -
    16 * B * K * S ^ (3:ℕ) * W * O * j + 4 * B * K * S ^ (2:ℕ) * W ^ (3:ℕ) - 4 * B * N * S ^ (5:ℕ) -
    8 * B * N * S ^ (4:ℕ) * O * j - 4 * B * N * S ^ (3:ℕ) * W ^ (2:ℕ) -
    8 * B * N * S ^ (2:ℕ) * W ^ (2:ℕ) * O * j + 16 * B * S ^ (5:ℕ) * W +
    8 * B * S ^ (4:ℕ) * W * O * j + 16 * B * S ^ (3:ℕ) * W ^ (3:ℕ) +
    8 * B * S ^ (2:ℕ) * W ^ (3:ℕ) * O * j]


end Internal
end PSC
end powerlib.GFM.Line
