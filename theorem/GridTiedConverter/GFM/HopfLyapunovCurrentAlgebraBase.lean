import theorem.GridTiedConverter.GFM.HopfLyapunovCurrentModel

/-! # Sub- and supercritical Hopf points of the VSM on a line, part `AlgebraBase`

Part `AlgebraBase` of the proof split of `theorem.GridTiedConverter.GFM.HopfLyapunovCurrent`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfLyapunovCurrent`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfLyapunovCurrentModel`.

Results
* `zkJ` — The Jacobian pattern of the rotated frame (`K = Q/M`).
* `zkBil` — The second-derivative pattern (`N = E i'_d/M = P_ref/M`).
* `zkTri` — The third-derivative pattern (`E i'_q/M = −K`).
* `zkQC` — The right eigenvector.
* `zkLC` — The unnormalised left eigenvector.
* `zkCC` — The pairing `⟨p̃, q⟩`.
* `zkDC` — `det(2iω − J)`.
* `zkRC` — `det J` times the solution of `J r = B(q, q̄)`.
* `zkSC` — `zkDC` times the solution of `(2iω − J) s = B(q, q)`.
* `zk_r` — identity `zkJ … = …`
* `zk_S` — theorem
* `zkRC_apply_zero` — theorem
* `zkRC_apply_three` — theorem
* `zkSC_apply_zero` — theorem
* `zkSC_apply_three` — theorem
* `zk_Y2p1` … `zk_Y3p2` (4 theorems; e.g. `zk_Y2p1`: theorem)
* `zk_Y2` … `zk_Y1` (3 theorems; e.g. `zk_Y2`: identity `pairing … = …`)
* `zk_right` — `zkJ A B D K S W *ᵥ zkQC A D K S W O j = (O * j) • zkQC A D K S W O j`
* `zk_left` — `(zkJ A B D K S W)ᵀ *ᵥ zkLC A D S W O j = (-(O * j)) • zkLC A D S W O j`
* `zk_norm` — `star (zkLC A D S W O j) ⬝ᵥ zkQC A D K S W O j = zkCC A D K S W O j`
* `zk_det2` — theorem
* `zk_star` — `star (zkQC A D K S W O j) = zkQC A D K S W (-O) j`
* `zk_det` — `(zkJ A B D K S W).det = A * B * W - K * (S ^ 2 + W ^ 2)`
* `zkZ` — The combination `Z` of the projection formula.
* `zk_re` — The real part of the combination of the projection formula.
* `zkZ_split` — `Z` is linear in the pairings: the split by the degree in `ν`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfLyapunovCurrent`; the model boundary is
  stated in `theorem.GridTiedConverter.GFM.HopfLyapunovCurrentModel`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSM
open Complex Matrix
open powerlib.Dynamics (State coord)
open powerlib.NormalForm.LyapunovCoefficient

/-! ## Exact algebra of the critical data

The Jacobian pattern of the rotated frame, the critical eigenvectors and the resolvent solutions
as polynomial vectors in complex atoms `A = a`, `B = b`, `D = d`, `S = σ`, `W = ω₀`, `O = ω`,
`K = κ`, `N = ν` (free) and a square root `j` of `−1`, under the relations
`h1 : D(S² + W² − O²) = 2S(K + O²)`, `h2 : ABW = K(S² + W²) + O²(S² + W² − O² + 2SD − K)`;
every identity is checked by `linear_combination` with its polynomial certificate (exponents
typed `ℕ` for elaboration). -/

/-- The Jacobian pattern of the rotated frame (`K = Q/M`). -/
def zkJ (A B D K S W : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0; K, -D, -A, 0; 0, 0, -S, W; B, 0, -W, -S]

/-- The second-derivative pattern (`N = E i'_d/M = P_ref/M`). -/
def zkBil (A B N : ℂ) (u v : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![0, -A * (u 0 * v 3 + u 3 * v 0) + N * (u 0 * v 0), -B * (u 0 * v 0), 0]

/-- The third-derivative pattern (`E i'_q/M = −K`). -/
def zkTri (A B K : ℂ) (u v z : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![0, A * (u 0 * v 0 * z 2 + u 0 * v 2 * z 0 + u 2 * v 0 * z 0) - K * (u 0 * v 0 * z 0), 0,
    -B * (u 0 * v 0 * z 0)]

/-- The right eigenvector. -/
def zkQC (A D K S W O j : ℂ) : Fin 4 → ℂ :=
  ![A * W, j * O * A * W, W * (K + O ^ 2 - j * O * D), (S + j * O) * (K + O ^ 2 - j * O * D)]

/-- The unnormalised left eigenvector. -/
def zkLC (A D S W O j : ℂ) : Fin 4 → ℂ :=
  ![(D - j * O) * -((S - j * O) ^ 2 + W ^ 2), -((S - j * O) ^ 2 + W ^ 2), A * (S - j * O), A * W]

/-- The pairing `⟨p̃, q⟩`. -/
def zkCC (A D K S W O j : ℂ) : ℂ :=
  2 * A * O * W * (O * (2 * S + D) - j * (S ^ 2 + W ^ 2 - 2 * O ^ 2 + 2 * S * D - K))

/-- `det(2iω − J)`. -/
def zkDC (D K S W O j : ℂ) : ℂ :=
  -3 * O ^ 2 * (S ^ 2 + W ^ 2 - 5 * O ^ 2 + 2 * S * D - K + 2 * O * (2 * S + D) * j)

/-- `det J` times the solution of `J r = B(q, q̄)`. -/
def zkRC (A D K N S W O : ℂ) : Fin 4 → ℂ :=
  ![2 * A ^ (2:ℕ) * D * W ^ (3:ℕ) * O ^ (2:ℕ) + A ^ (2:ℕ) * S ^ (3:ℕ) * W * O ^ (2:ℕ) + A ^ (2:ℕ) *
    S ^ (3:ℕ) * W * K - A ^ (2:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) * N + A ^ (2:ℕ) * S * W ^ (3:ℕ) *
    O ^ (2:ℕ) + A ^ (2:ℕ) * S * W ^ (3:ℕ) * K + A ^ (2:ℕ) * S * W * O ^ (4:ℕ) + A ^ (2:ℕ) * S * W *
    O ^ (2:ℕ) * K - A ^ (2:ℕ) * W ^ (4:ℕ) * N, 0, 4 * A * D ^ (2:ℕ) * S * W * O ^ (4:ℕ) - 2 * A * D
    * S * W ^ (2:ℕ) * O ^ (2:ℕ) * N - 4 * A * D * W ^ (3:ℕ) * O ^ (4:ℕ) - 2 * A * D * W ^ (3:ℕ) *
    O ^ (2:ℕ) * K + 4 * A * D * W * O ^ (6:ℕ) + 2 * A * D * W * O ^ (4:ℕ) * K + 2 * A * S ^ (3:ℕ) *
    W * O ^ (4:ℕ) + 3 * A * S ^ (3:ℕ) * W * O ^ (2:ℕ) * K + A * S ^ (3:ℕ) * W * K ^ (2:ℕ) - A *
    S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * N - A * S ^ (2:ℕ) * W ^ (2:ℕ) * K * N + 2 * A * S *
    W ^ (3:ℕ) * O ^ (4:ℕ) + 3 * A * S * W ^ (3:ℕ) * O ^ (2:ℕ) * K + A * S * W ^ (3:ℕ) * K ^ (2:ℕ) +
    10 * A * S * W * O ^ (6:ℕ) + 17 * A * S * W * O ^ (4:ℕ) * K + 7 * A * S * W * O ^ (2:ℕ) *
    K ^ (2:ℕ) - A * W ^ (4:ℕ) * O ^ (2:ℕ) * N - A * W ^ (4:ℕ) * K * N + A * W ^ (2:ℕ) * O ^ (4:ℕ) *
    N + A * W ^ (2:ℕ) * O ^ (2:ℕ) * K * N, -4 * A * D * S * W ^ (2:ℕ) * O ^ (4:ℕ) - 2 * A * D * S *
    W ^ (2:ℕ) * O ^ (2:ℕ) * K + 4 * A * D * S * O ^ (6:ℕ) + 4 * A * D * S * O ^ (4:ℕ) * K + 2 * A *
    D * W ^ (3:ℕ) * O ^ (2:ℕ) * N - 2 * A * D * W * O ^ (4:ℕ) * N + A * S ^ (4:ℕ) * O ^ (4:ℕ) + 2 *
    A * S ^ (4:ℕ) * O ^ (2:ℕ) * K + A * S ^ (4:ℕ) * K ^ (2:ℕ) - A * S ^ (3:ℕ) * W * O ^ (2:ℕ) * N -
    A * S ^ (3:ℕ) * W * K * N + A * S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * K + A * S ^ (2:ℕ) *
    W ^ (2:ℕ) * K ^ (2:ℕ) + 4 * A * S ^ (2:ℕ) * O ^ (6:ℕ) + 8 * A * S ^ (2:ℕ) * O ^ (4:ℕ) * K + 4 *
    A * S ^ (2:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ) - A * S * W ^ (3:ℕ) * O ^ (2:ℕ) * N - A * S * W ^ (3:ℕ) *
    K * N - 3 * A * S * W * O ^ (4:ℕ) * N - 3 * A * S * W * O ^ (2:ℕ) * K * N - A * W ^ (4:ℕ) *
    O ^ (4:ℕ) - A * W ^ (4:ℕ) * O ^ (2:ℕ) * K + 2 * A * W ^ (2:ℕ) * O ^ (6:ℕ) + 3 * A * W ^ (2:ℕ) *
    O ^ (4:ℕ) * K + A * W ^ (2:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ) - A * O ^ (8:ℕ) - 2 * A * O ^ (6:ℕ) * K -
    A * O ^ (4:ℕ) * K ^ (2:ℕ)]

/-- `zkDC` times the solution of `(2iω − J) s = B(q, q)`. -/
def zkSC (A D K N S W O j : ℂ) : Fin 4 → ℂ :=
  ![-10 * A ^ (2:ℕ) * D * S * W * O ^ (3:ℕ) * j + 6 * A ^ (2:ℕ) * D * W ^ (3:ℕ) * O ^ (2:ℕ) -
    A ^ (2:ℕ) * S ^ (3:ℕ) * W * O ^ (2:ℕ) - A ^ (2:ℕ) * S ^ (3:ℕ) * W * K + A ^ (2:ℕ) * S ^ (2:ℕ) *
    W ^ (2:ℕ) * N - 4 * A ^ (2:ℕ) * S ^ (2:ℕ) * W * O ^ (3:ℕ) * j - 4 * A ^ (2:ℕ) * S ^ (2:ℕ) * W *
    O * K * j - A ^ (2:ℕ) * S * W ^ (3:ℕ) * O ^ (2:ℕ) - A ^ (2:ℕ) * S * W ^ (3:ℕ) * K + 4 *
    A ^ (2:ℕ) * S * W ^ (2:ℕ) * O * N * j - A ^ (2:ℕ) * S * W * O ^ (4:ℕ) - A ^ (2:ℕ) * S * W *
    O ^ (2:ℕ) * K + A ^ (2:ℕ) * W ^ (4:ℕ) * N - 4 * A ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * N + 6 *
    A ^ (2:ℕ) * W * O ^ (5:ℕ) * j + 6 * A ^ (2:ℕ) * W * O ^ (3:ℕ) * K * j, 20 * A ^ (2:ℕ) * D * S *
    W * O ^ (4:ℕ) + 12 * A ^ (2:ℕ) * D * W ^ (3:ℕ) * O ^ (3:ℕ) * j - 2 * A ^ (2:ℕ) * S ^ (3:ℕ) * W *
    O ^ (3:ℕ) * j - 2 * A ^ (2:ℕ) * S ^ (3:ℕ) * W * O * K * j + 2 * A ^ (2:ℕ) * S ^ (2:ℕ) *
    W ^ (2:ℕ) * O * N * j + 8 * A ^ (2:ℕ) * S ^ (2:ℕ) * W * O ^ (4:ℕ) + 8 * A ^ (2:ℕ) * S ^ (2:ℕ) *
    W * O ^ (2:ℕ) * K - 2 * A ^ (2:ℕ) * S * W ^ (3:ℕ) * O ^ (3:ℕ) * j - 2 * A ^ (2:ℕ) * S *
    W ^ (3:ℕ) * O * K * j - 8 * A ^ (2:ℕ) * S * W ^ (2:ℕ) * O ^ (2:ℕ) * N - 2 * A ^ (2:ℕ) * S * W *
    O ^ (5:ℕ) * j - 2 * A ^ (2:ℕ) * S * W * O ^ (3:ℕ) * K * j + 2 * A ^ (2:ℕ) * W ^ (4:ℕ) * O * N *
    j - 8 * A ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (3:ℕ) * N * j - 12 * A ^ (2:ℕ) * W * O ^ (6:ℕ) - 12 *
    A ^ (2:ℕ) * W * O ^ (4:ℕ) * K, 4 * A * D ^ (2:ℕ) * S * W * O ^ (4:ℕ) + 2 * A * D * S * W ^ (2:ℕ)
    * O ^ (2:ℕ) * N + 12 * A * D * S * W * O ^ (5:ℕ) * j - 4 * A * D * W ^ (3:ℕ) * O ^ (4:ℕ) + 2 * A
    * D * W ^ (3:ℕ) * O ^ (2:ℕ) * K + 4 * A * D * W * O ^ (6:ℕ) - 2 * A * D * W * O ^ (4:ℕ) * K + 2
    * A * S ^ (3:ℕ) * W * O ^ (4:ℕ) + A * S ^ (3:ℕ) * W * O ^ (2:ℕ) * K - A * S ^ (3:ℕ) * W *
    K ^ (2:ℕ) + A * S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * N + A * S ^ (2:ℕ) * W ^ (2:ℕ) * K * N + 6 *
    A * S ^ (2:ℕ) * W * O ^ (5:ℕ) * j + 6 * A * S ^ (2:ℕ) * W * O ^ (3:ℕ) * K * j + 2 * A * S *
    W ^ (3:ℕ) * O ^ (4:ℕ) + A * S * W ^ (3:ℕ) * O ^ (2:ℕ) * K - A * S * W ^ (3:ℕ) * K ^ (2:ℕ) + 10 *
    A * S * W * O ^ (6:ℕ) + 11 * A * S * W * O ^ (4:ℕ) * K + A * S * W * O ^ (2:ℕ) * K ^ (2:ℕ) + A *
    W ^ (4:ℕ) * O ^ (2:ℕ) * N + A * W ^ (4:ℕ) * K * N + 6 * A * W ^ (3:ℕ) * O ^ (5:ℕ) * j + 6 * A *
    W ^ (3:ℕ) * O ^ (3:ℕ) * K * j - A * W ^ (2:ℕ) * O ^ (4:ℕ) * N - A * W ^ (2:ℕ) * O ^ (2:ℕ) * K *
    N - 6 * A * W * O ^ (7:ℕ) * j - 6 * A * W * O ^ (5:ℕ) * K * j, -4 * A * D ^ (2:ℕ) * S *
    O ^ (5:ℕ) * j + 8 * A * D ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (4:ℕ) - 8 * A * D ^ (2:ℕ) * O ^ (6:ℕ) - 4 *
    A * D * S * W ^ (2:ℕ) * O ^ (4:ℕ) + 2 * A * D * S * W ^ (2:ℕ) * O ^ (2:ℕ) * K + 4 * A * D * S *
    W * O ^ (3:ℕ) * N * j - 12 * A * D * S * O ^ (6:ℕ) - 12 * A * D * S * O ^ (4:ℕ) * K - 2 * A * D
    * W ^ (3:ℕ) * O ^ (2:ℕ) * N + 4 * A * D * W ^ (2:ℕ) * O ^ (5:ℕ) * j + 4 * A * D * W ^ (2:ℕ) *
    O ^ (3:ℕ) * K * j + 2 * A * D * W * O ^ (4:ℕ) * N - 4 * A * D * O ^ (7:ℕ) * j - 4 * A * D *
    O ^ (5:ℕ) * K * j - A * S ^ (4:ℕ) * O ^ (4:ℕ) - 2 * A * S ^ (4:ℕ) * O ^ (2:ℕ) * K - A *
    S ^ (4:ℕ) * K ^ (2:ℕ) + A * S ^ (3:ℕ) * W * O ^ (2:ℕ) * N + A * S ^ (3:ℕ) * W * K * N - 2 * A *
    S ^ (3:ℕ) * O ^ (5:ℕ) * j - 4 * A * S ^ (3:ℕ) * O ^ (3:ℕ) * K * j - 2 * A * S ^ (3:ℕ) * O *
    K ^ (2:ℕ) * j - 4 * A * S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (4:ℕ) - 5 * A * S ^ (2:ℕ) * W ^ (2:ℕ) *
    O ^ (2:ℕ) * K - A * S ^ (2:ℕ) * W ^ (2:ℕ) * K ^ (2:ℕ) + 2 * A * S ^ (2:ℕ) * W * O ^ (3:ℕ) * N *
    j + 2 * A * S ^ (2:ℕ) * W * O * K * N * j - 8 * A * S ^ (2:ℕ) * O ^ (6:ℕ) - 16 * A * S ^ (2:ℕ) *
    O ^ (4:ℕ) * K - 8 * A * S ^ (2:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ) + A * S * W ^ (3:ℕ) * O ^ (2:ℕ) * N +
    A * S * W ^ (3:ℕ) * K * N - 2 * A * S * W ^ (2:ℕ) * O ^ (5:ℕ) * j - 4 * A * S * W ^ (2:ℕ) *
    O ^ (3:ℕ) * K * j - 2 * A * S * W ^ (2:ℕ) * O * K ^ (2:ℕ) * j + 3 * A * S * W * O ^ (4:ℕ) * N +
    3 * A * S * W * O ^ (2:ℕ) * K * N - 10 * A * S * O ^ (7:ℕ) * j - 20 * A * S * O ^ (5:ℕ) * K * j
    - 10 * A * S * O ^ (3:ℕ) * K ^ (2:ℕ) * j - 3 * A * W ^ (4:ℕ) * O ^ (4:ℕ) - 3 * A * W ^ (4:ℕ) *
    O ^ (2:ℕ) * K + 2 * A * W ^ (3:ℕ) * O ^ (3:ℕ) * N * j + 2 * A * W ^ (3:ℕ) * O * K * N * j + 6 *
    A * W ^ (2:ℕ) * O ^ (6:ℕ) + 9 * A * W ^ (2:ℕ) * O ^ (4:ℕ) * K + 3 * A * W ^ (2:ℕ) * O ^ (2:ℕ) *
    K ^ (2:ℕ) - 2 * A * W * O ^ (5:ℕ) * N * j - 2 * A * W * O ^ (3:ℕ) * K * N * j - 3 * A *
    O ^ (8:ℕ) - 6 * A * O ^ (6:ℕ) * K - 3 * A * O ^ (4:ℕ) * K ^ (2:ℕ)]

@[tmio M, powerlib_domain] theorem zk_r {A B D S W O K N j : ℂ}
    (hj : j ^ 2 = -1) (h1 : D * (S ^ 2 + W ^ 2 - O ^ 2) = 2 * S * (K + O ^ 2))
    (h2 : A * B * W = K * (S ^ 2 + W ^ 2) + O ^ 2 * (S ^ 2 + W ^ 2 - O ^ 2 + 2 * S * D - K)) :
    zkJ A B D K S W *ᵥ zkRC A D K N S W O =
      (A * B * W - K * (S ^ 2 + W ^ 2)) •
        zkBil A B N (zkQC A D K S W O j) (zkQC A D K S W (-O) j) := by
  ext k
  fin_cases k <;> simp only [zkJ, zkRC, zkBil, zkQC, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.vecHead, Matrix.empty_val', Matrix.cons_val_fin_one, Pi.smul_apply,
      smul_eq_mul]
  · ring
  · linear_combination (-2 * A ^ (2:ℕ) * D * W * O ^ (2:ℕ) * j ^ (2:ℕ) + 2 * A ^ (2:ℕ) * S * W *
      O ^ (2:ℕ) + 2 * A ^ (2:ℕ) * S * W * K - A ^ (2:ℕ) * W ^ (2:ℕ) * N) * h2 + (-2 * A ^ (2:ℕ) * W
      * O ^ (4:ℕ) * j ^ (2:ℕ) + 4 * A ^ (2:ℕ) * W * O ^ (4:ℕ) + 4 * A ^ (2:ℕ) * W * O ^ (2:ℕ) * K) *
      h1 + (-4 * A ^ (2:ℕ) * D ^ (2:ℕ) * S * W * O ^ (4:ℕ) + 2 * A ^ (2:ℕ) * D * W * O ^ (4:ℕ) * K -
      4 * A ^ (2:ℕ) * S * W * O ^ (6:ℕ) - 4 * A ^ (2:ℕ) * S * W * O ^ (4:ℕ) * K) * hj
  · linear_combination (A ^ (2:ℕ) * B * W ^ (2:ℕ) + 2 * A * D * S * W * O ^ (2:ℕ) + A * S ^ (2:ℕ) *
      W * O ^ (2:ℕ) + A * W ^ (3:ℕ) * O ^ (2:ℕ) - A * W * O ^ (4:ℕ) - A * W * O ^ (2:ℕ) * K) * h2 +
      (4 * A * S * W * O ^ (4:ℕ) + 2 * A * S * W * O ^ (2:ℕ) * K + 2 * A * W ^ (2:ℕ) * O ^ (2:ℕ) *
      N) * h1
  · linear_combination (2 * A * D * W ^ (2:ℕ) * O ^ (2:ℕ) + A * S ^ (3:ℕ) * O ^ (2:ℕ) + A *
      S ^ (3:ℕ) * K - A * S ^ (2:ℕ) * W * N + A * S * W ^ (2:ℕ) * O ^ (2:ℕ) + A * S * W ^ (2:ℕ) * K
      + A * S * O ^ (4:ℕ) + A * S * O ^ (2:ℕ) * K - A * W ^ (3:ℕ) * N) * h2 + (2 * A * S ^ (2:ℕ) *
      O ^ (4:ℕ) + 2 * A * S ^ (2:ℕ) * O ^ (2:ℕ) * K - 2 * A * S * W * O ^ (2:ℕ) * N + 6 * A *
      W ^ (2:ℕ) * O ^ (4:ℕ) + 4 * A * W ^ (2:ℕ) * O ^ (2:ℕ) * K) * h1

@[tmio M, powerlib_domain] theorem zk_S {A B D S W O K N j : ℂ}
    (hj : j ^ 2 = -1) (h1 : D * (S ^ 2 + W ^ 2 - O ^ 2) = 2 * S * (K + O ^ 2))
    (h2 : A * B * W = K * (S ^ 2 + W ^ 2) + O ^ 2 * (S ^ 2 + W ^ 2 - O ^ 2 + 2 * S * D - K)) :
    ((2 * O * j) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - zkJ A B D K S W) *ᵥ zkSC A D K N S W O j =
      zkDC D K S W O j • zkBil A B N (zkQC A D K S W O j) (zkQC A D K S W O j) := by
  ext k
  fin_cases k <;> simp only [zkJ, zkSC, zkBil, zkQC, zkDC, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.vecHead, Matrix.empty_val',
      Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
  · linear_combination (-20 * A ^ (2:ℕ) * D * S * W * O ^ (4:ℕ) - 8 * A ^ (2:ℕ) * S ^ (2:ℕ) * W *
      O ^ (4:ℕ) - 8 * A ^ (2:ℕ) * S ^ (2:ℕ) * W * O ^ (2:ℕ) * K + 8 * A ^ (2:ℕ) * S * W ^ (2:ℕ) *
      O ^ (2:ℕ) * N + 12 * A ^ (2:ℕ) * W * O ^ (6:ℕ) + 12 * A ^ (2:ℕ) * W * O ^ (4:ℕ) * K) * hj
  · linear_combination (12 * A ^ (2:ℕ) * D * W * O ^ (3:ℕ) * j + 4 * A ^ (2:ℕ) * S * W * O ^ (3:ℕ) *
      j - 2 * A ^ (2:ℕ) * S * W * O * K * j + 2 * A ^ (2:ℕ) * W ^ (2:ℕ) * O * N * j + 30 * A ^ (2:ℕ)
      * W * O ^ (4:ℕ) * j ^ (2:ℕ) - 4 * A ^ (2:ℕ) * W * O ^ (4:ℕ) - 4 * A ^ (2:ℕ) * W * O ^ (2:ℕ) *
      K) * h1 + (24 * A ^ (2:ℕ) * D ^ (2:ℕ) * S * W * O ^ (4:ℕ) + 12 * A ^ (2:ℕ) * D ^ (2:ℕ) * W *
      O ^ (5:ℕ) * j + 24 * A ^ (2:ℕ) * D * S * W * O ^ (5:ℕ) * j - 12 * A ^ (2:ℕ) * D * W *
      O ^ (6:ℕ) - 18 * A ^ (2:ℕ) * D * W * O ^ (4:ℕ) * K - 4 * A ^ (2:ℕ) * S ^ (3:ℕ) * W * O ^ (4:ℕ)
      - 4 * A ^ (2:ℕ) * S ^ (3:ℕ) * W * O ^ (2:ℕ) * K + 4 * A ^ (2:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) *
      O ^ (2:ℕ) * N - 4 * A ^ (2:ℕ) * S * W ^ (3:ℕ) * O ^ (4:ℕ) - 4 * A ^ (2:ℕ) * S * W ^ (3:ℕ) *
      O ^ (2:ℕ) * K + 32 * A ^ (2:ℕ) * S * W * O ^ (6:ℕ) + 32 * A ^ (2:ℕ) * S * W * O ^ (4:ℕ) * K +
      4 * A ^ (2:ℕ) * W ^ (4:ℕ) * O ^ (2:ℕ) * N - 16 * A ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (4:ℕ) * N) * hj
  · linear_combination (-6 * A * D * S * W * O ^ (2:ℕ) - 6 * A * D * W * O ^ (3:ℕ) * j - 3 * A *
      S ^ (2:ℕ) * W * O ^ (2:ℕ) - 12 * A * S * W * O ^ (3:ℕ) * j - 3 * A * W ^ (3:ℕ) * O ^ (2:ℕ) +
      15 * A * W * O ^ (4:ℕ) + 3 * A * W * O ^ (2:ℕ) * K) * h2 + (-8 * A * D * W * O ^ (4:ℕ) - 12 *
      A * S * W * O ^ (4:ℕ) - 6 * A * S * W * O ^ (2:ℕ) * K + 2 * A * W ^ (2:ℕ) * O ^ (2:ℕ) * N - 18
      * A * W * O ^ (5:ℕ) * j - 6 * A * W * O ^ (3:ℕ) * K * j) * h1 + (24 * A * D * S * W *
      O ^ (6:ℕ) + 12 * A * S ^ (2:ℕ) * W * O ^ (6:ℕ) + 12 * A * S ^ (2:ℕ) * W * O ^ (4:ℕ) * K + 12 *
      A * W ^ (3:ℕ) * O ^ (6:ℕ) + 12 * A * W ^ (3:ℕ) * O ^ (4:ℕ) * K - 12 * A * W * O ^ (8:ℕ) - 12 *
      A * W * O ^ (6:ℕ) * K) * hj
  · linear_combination (10 * A * D * S * O ^ (3:ℕ) * j - 6 * A * D * W ^ (2:ℕ) * O ^ (2:ℕ) + A *
      S ^ (3:ℕ) * O ^ (2:ℕ) + A * S ^ (3:ℕ) * K - A * S ^ (2:ℕ) * W * N + 4 * A * S ^ (2:ℕ) *
      O ^ (3:ℕ) * j + 4 * A * S ^ (2:ℕ) * O * K * j + A * S * W ^ (2:ℕ) * O ^ (2:ℕ) + A * S *
      W ^ (2:ℕ) * K - 4 * A * S * W * O * N * j + A * S * O ^ (4:ℕ) + A * S * O ^ (2:ℕ) * K - A *
      W ^ (3:ℕ) * N + 4 * A * W * O ^ (2:ℕ) * N - 6 * A * O ^ (5:ℕ) * j - 6 * A * O ^ (3:ℕ) * K * j)
      * h2 + (16 * A * D * O ^ (5:ℕ) * j + 2 * A * S ^ (2:ℕ) * O ^ (4:ℕ) + 2 * A * S ^ (2:ℕ) *
      O ^ (2:ℕ) * K - 2 * A * S * W * O ^ (2:ℕ) * N + 18 * A * S * O ^ (5:ℕ) * j + 18 * A * S *
      O ^ (3:ℕ) * K * j - 10 * A * W ^ (2:ℕ) * O ^ (4:ℕ) - 4 * A * W ^ (2:ℕ) * O ^ (2:ℕ) * K - 4 * A
      * W * O ^ (3:ℕ) * N * j - 8 * A * O ^ (6:ℕ) - 8 * A * O ^ (4:ℕ) * K) * h1 + (-8 * A *
      D ^ (2:ℕ) * S * O ^ (6:ℕ) + 8 * A * D * S * W * O ^ (4:ℕ) * N + 8 * A * D * W ^ (2:ℕ) *
      O ^ (6:ℕ) + 8 * A * D * W ^ (2:ℕ) * O ^ (4:ℕ) * K - 8 * A * D * O ^ (8:ℕ) - 8 * A * D *
      O ^ (6:ℕ) * K - 4 * A * S ^ (3:ℕ) * O ^ (6:ℕ) - 8 * A * S ^ (3:ℕ) * O ^ (4:ℕ) * K - 4 * A *
      S ^ (3:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ) + 4 * A * S ^ (2:ℕ) * W * O ^ (4:ℕ) * N + 4 * A * S ^ (2:ℕ)
      * W * O ^ (2:ℕ) * K * N - 4 * A * S * W ^ (2:ℕ) * O ^ (6:ℕ) - 8 * A * S * W ^ (2:ℕ) *
      O ^ (4:ℕ) * K - 4 * A * S * W ^ (2:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ) - 20 * A * S * O ^ (8:ℕ) - 40 *
      A * S * O ^ (6:ℕ) * K - 20 * A * S * O ^ (4:ℕ) * K ^ (2:ℕ) + 4 * A * W ^ (3:ℕ) * O ^ (4:ℕ) * N
      + 4 * A * W ^ (3:ℕ) * O ^ (2:ℕ) * K * N - 4 * A * W * O ^ (6:ℕ) * N - 4 * A * W * O ^ (4:ℕ) *
      K * N) * hj

@[tmio M, powerlib_domain] theorem zkRC_apply_zero {A D K N S W O : ℂ} :
    zkRC A D K N S W O 0 = 2 * A ^ (2:ℕ) * D * W ^ (3:ℕ) * O ^ (2:ℕ) + A ^ (2:ℕ) * S ^ (3:ℕ) * W *
        O ^ (2:ℕ) + A ^ (2:ℕ) * S ^ (3:ℕ) * W * K - A ^ (2:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) * N +
        A ^ (2:ℕ) * S * W ^ (3:ℕ) * O ^ (2:ℕ) + A ^ (2:ℕ) * S * W ^ (3:ℕ) * K + A ^ (2:ℕ) * S * W *
        O ^ (4:ℕ) + A ^ (2:ℕ) * S * W * O ^ (2:ℕ) * K - A ^ (2:ℕ) * W ^ (4:ℕ) * N := by
  rw [zkRC]
  simp only [Matrix.cons_val_zero]

@[tmio M, powerlib_domain] theorem zkRC_apply_three {A D K N S W O : ℂ} :
    zkRC A D K N S W O 3 = -4 * A * D * S * W ^ (2:ℕ) * O ^ (4:ℕ) - 2 * A * D * S * W ^ (2:ℕ) *
        O ^ (2:ℕ) * K + 4 * A * D * S * O ^ (6:ℕ) + 4 * A * D * S * O ^ (4:ℕ) * K + 2 * A * D *
        W ^ (3:ℕ) * O ^ (2:ℕ) * N - 2 * A * D * W * O ^ (4:ℕ) * N + A * S ^ (4:ℕ) * O ^ (4:ℕ) + 2 *
        A * S ^ (4:ℕ) * O ^ (2:ℕ) * K + A * S ^ (4:ℕ) * K ^ (2:ℕ) - A * S ^ (3:ℕ) * W * O ^ (2:ℕ) *
        N - A * S ^ (3:ℕ) * W * K * N + A * S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * K + A * S ^ (2:ℕ) *
        W ^ (2:ℕ) * K ^ (2:ℕ) + 4 * A * S ^ (2:ℕ) * O ^ (6:ℕ) + 8 * A * S ^ (2:ℕ) * O ^ (4:ℕ) * K +
        4 * A * S ^ (2:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ) - A * S * W ^ (3:ℕ) * O ^ (2:ℕ) * N - A * S *
        W ^ (3:ℕ) * K * N - 3 * A * S * W * O ^ (4:ℕ) * N - 3 * A * S * W * O ^ (2:ℕ) * K * N - A *
        W ^ (4:ℕ) * O ^ (4:ℕ) - A * W ^ (4:ℕ) * O ^ (2:ℕ) * K + 2 * A * W ^ (2:ℕ) * O ^ (6:ℕ) + 3 *
        A * W ^ (2:ℕ) * O ^ (4:ℕ) * K + A * W ^ (2:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ) - A * O ^ (8:ℕ) - 2 *
        A * O ^ (6:ℕ) * K - A * O ^ (4:ℕ) * K ^ (2:ℕ) := by
  rw [zkRC]
  simp only [Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]

@[tmio M, powerlib_domain] theorem zkSC_apply_zero {A D K N S W O j : ℂ} :
    zkSC A D K N S W O j 0 = -10 * A ^ (2:ℕ) * D * S * W * O ^ (3:ℕ) * j + 6 * A ^ (2:ℕ) * D *
        W ^ (3:ℕ) * O ^ (2:ℕ) - A ^ (2:ℕ) * S ^ (3:ℕ) * W * O ^ (2:ℕ) - A ^ (2:ℕ) * S ^ (3:ℕ) * W *
        K + A ^ (2:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) * N - 4 * A ^ (2:ℕ) * S ^ (2:ℕ) * W * O ^ (3:ℕ) * j -
        4 * A ^ (2:ℕ) * S ^ (2:ℕ) * W * O * K * j - A ^ (2:ℕ) * S * W ^ (3:ℕ) * O ^ (2:ℕ) -
        A ^ (2:ℕ) * S * W ^ (3:ℕ) * K + 4 * A ^ (2:ℕ) * S * W ^ (2:ℕ) * O * N * j - A ^ (2:ℕ) * S *
        W * O ^ (4:ℕ) - A ^ (2:ℕ) * S * W * O ^ (2:ℕ) * K + A ^ (2:ℕ) * W ^ (4:ℕ) * N - 4 *
        A ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * N + 6 * A ^ (2:ℕ) * W * O ^ (5:ℕ) * j + 6 * A ^ (2:ℕ) *
        W * O ^ (3:ℕ) * K * j := by
  rw [zkSC]
  simp only [Matrix.cons_val_zero]

@[tmio M, powerlib_domain] theorem zkSC_apply_three {A D K N S W O j : ℂ} :
    zkSC A D K N S W O j 3 = -4 * A * D ^ (2:ℕ) * S * O ^ (5:ℕ) * j + 8 * A * D ^ (2:ℕ) * W ^ (2:ℕ)
        * O ^ (4:ℕ) - 8 * A * D ^ (2:ℕ) * O ^ (6:ℕ) - 4 * A * D * S * W ^ (2:ℕ) * O ^ (4:ℕ) + 2 * A
        * D * S * W ^ (2:ℕ) * O ^ (2:ℕ) * K + 4 * A * D * S * W * O ^ (3:ℕ) * N * j - 12 * A * D * S
        * O ^ (6:ℕ) - 12 * A * D * S * O ^ (4:ℕ) * K - 2 * A * D * W ^ (3:ℕ) * O ^ (2:ℕ) * N + 4 * A
        * D * W ^ (2:ℕ) * O ^ (5:ℕ) * j + 4 * A * D * W ^ (2:ℕ) * O ^ (3:ℕ) * K * j + 2 * A * D * W
        * O ^ (4:ℕ) * N - 4 * A * D * O ^ (7:ℕ) * j - 4 * A * D * O ^ (5:ℕ) * K * j - A * S ^ (4:ℕ)
        * O ^ (4:ℕ) - 2 * A * S ^ (4:ℕ) * O ^ (2:ℕ) * K - A * S ^ (4:ℕ) * K ^ (2:ℕ) + A * S ^ (3:ℕ)
        * W * O ^ (2:ℕ) * N + A * S ^ (3:ℕ) * W * K * N - 2 * A * S ^ (3:ℕ) * O ^ (5:ℕ) * j - 4 * A
        * S ^ (3:ℕ) * O ^ (3:ℕ) * K * j - 2 * A * S ^ (3:ℕ) * O * K ^ (2:ℕ) * j - 4 * A * S ^ (2:ℕ)
        * W ^ (2:ℕ) * O ^ (4:ℕ) - 5 * A * S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * K - A * S ^ (2:ℕ) *
        W ^ (2:ℕ) * K ^ (2:ℕ) + 2 * A * S ^ (2:ℕ) * W * O ^ (3:ℕ) * N * j + 2 * A * S ^ (2:ℕ) * W *
        O * K * N * j - 8 * A * S ^ (2:ℕ) * O ^ (6:ℕ) - 16 * A * S ^ (2:ℕ) * O ^ (4:ℕ) * K - 8 * A *
        S ^ (2:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ) + A * S * W ^ (3:ℕ) * O ^ (2:ℕ) * N + A * S * W ^ (3:ℕ) *
        K * N - 2 * A * S * W ^ (2:ℕ) * O ^ (5:ℕ) * j - 4 * A * S * W ^ (2:ℕ) * O ^ (3:ℕ) * K * j -
        2 * A * S * W ^ (2:ℕ) * O * K ^ (2:ℕ) * j + 3 * A * S * W * O ^ (4:ℕ) * N + 3 * A * S * W *
        O ^ (2:ℕ) * K * N - 10 * A * S * O ^ (7:ℕ) * j - 20 * A * S * O ^ (5:ℕ) * K * j - 10 * A * S
        * O ^ (3:ℕ) * K ^ (2:ℕ) * j - 3 * A * W ^ (4:ℕ) * O ^ (4:ℕ) - 3 * A * W ^ (4:ℕ) * O ^ (2:ℕ)
        * K + 2 * A * W ^ (3:ℕ) * O ^ (3:ℕ) * N * j + 2 * A * W ^ (3:ℕ) * O * K * N * j + 6 * A *
        W ^ (2:ℕ) * O ^ (6:ℕ) + 9 * A * W ^ (2:ℕ) * O ^ (4:ℕ) * K + 3 * A * W ^ (2:ℕ) * O ^ (2:ℕ) *
        K ^ (2:ℕ) - 2 * A * W * O ^ (5:ℕ) * N * j - 2 * A * W * O ^ (3:ℕ) * K * N * j - 3 * A *
        O ^ (8:ℕ) - 6 * A * O ^ (6:ℕ) * K - 3 * A * O ^ (4:ℕ) * K ^ (2:ℕ) := by
  rw [zkSC]
  simp only [Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]

@[tmio M, powerlib_domain] theorem zk_Y2p1 {A B D S W O K N j : ℂ}
    (hS : starRingEnd ℂ S = S) (hW : starRingEnd ℂ W = W) (hO : starRingEnd ℂ O = O)
    (hjc : starRingEnd ℂ j = -j) (hj : j ^ 2 = -1)
    (h1 : D * (S ^ 2 + W ^ 2 - O ^ 2) = 2 * S * (K + O ^ 2)) :
    starRingEnd ℂ ((zkLC A D S W O j) 1) *
        (zkBil A B N (zkQC A D K S W O j) (zkRC A D K N S W O)) 1 =
      (-4 * A ^ (3:ℕ) * D ^ (2:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) + 4 * A ^ (3:ℕ) * D ^ (2:ℕ) * W ^ (3:ℕ) *
        O ^ (6:ℕ) + 4 * A ^ (3:ℕ) * D * S * W ^ (3:ℕ) * O ^ (6:ℕ) + 4 * A ^ (3:ℕ) * D * S *
        W ^ (3:ℕ) * O ^ (4:ℕ) * K + 4 * A ^ (3:ℕ) * D * S * W * O ^ (8:ℕ) + 4 * A ^ (3:ℕ) * D * S *
        W * O ^ (6:ℕ) * K + 2 * A ^ (3:ℕ) * D * W ^ (4:ℕ) * O ^ (4:ℕ) * N - 2 * A ^ (3:ℕ) * D *
        W ^ (2:ℕ) * O ^ (6:ℕ) * N + 2 * A ^ (3:ℕ) * S ^ (6:ℕ) * W * O ^ (4:ℕ) + 4 * A ^ (3:ℕ) *
        S ^ (6:ℕ) * W * O ^ (2:ℕ) * K + 2 * A ^ (3:ℕ) * S ^ (6:ℕ) * W * K ^ (2:ℕ) - 3 * A ^ (3:ℕ) *
        S ^ (5:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * N - 3 * A ^ (3:ℕ) * S ^ (5:ℕ) * W ^ (2:ℕ) * K * N + 3 *
        A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) + 7 * A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) *
        O ^ (2:ℕ) * K + 4 * A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) * K ^ (2:ℕ) + A ^ (3:ℕ) * S ^ (4:ℕ) *
        W ^ (3:ℕ) * N ^ (2:ℕ) + 7 * A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (6:ℕ) + 14 * A ^ (3:ℕ) *
        S ^ (4:ℕ) * W * O ^ (4:ℕ) * K + 7 * A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (2:ℕ) * K ^ (2:ℕ) - 6 *
        A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (4:ℕ) * O ^ (2:ℕ) * N - 6 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (4:ℕ) *
        K * N - 5 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (4:ℕ) * N - 5 * A ^ (3:ℕ) * S ^ (3:ℕ) *
        W ^ (2:ℕ) * O ^ (2:ℕ) * K * N + 2 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (5:ℕ) * O ^ (2:ℕ) * K + 2 *
        A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (5:ℕ) * K ^ (2:ℕ) + 2 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (5:ℕ) *
        N ^ (2:ℕ) + 2 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (6:ℕ) + 6 * A ^ (3:ℕ) * S ^ (2:ℕ) *
        W ^ (3:ℕ) * O ^ (4:ℕ) * K + 4 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ) -
        A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) * N ^ (2:ℕ) + 10 * A ^ (3:ℕ) * S ^ (2:ℕ) * W *
        O ^ (8:ℕ) + 20 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (6:ℕ) * K + 10 * A ^ (3:ℕ) * S ^ (2:ℕ) * W
        * O ^ (4:ℕ) * K ^ (2:ℕ) - 3 * A ^ (3:ℕ) * S * W ^ (6:ℕ) * O ^ (2:ℕ) * N - 3 * A ^ (3:ℕ) * S
        * W ^ (6:ℕ) * K * N - A ^ (3:ℕ) * S * W ^ (4:ℕ) * O ^ (4:ℕ) * N - A ^ (3:ℕ) * S * W ^ (4:ℕ)
        * O ^ (2:ℕ) * K * N - 4 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (6:ℕ) * N - 4 * A ^ (3:ℕ) * S *
        W ^ (2:ℕ) * O ^ (4:ℕ) * K * N - A ^ (3:ℕ) * W ^ (7:ℕ) * O ^ (4:ℕ) - A ^ (3:ℕ) * W ^ (7:ℕ) *
        O ^ (2:ℕ) * K + A ^ (3:ℕ) * W ^ (7:ℕ) * N ^ (2:ℕ) + 3 * A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (6:ℕ) +
        4 * A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) * K + A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ) -
        A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (2:ℕ) * N ^ (2:ℕ) - 3 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (8:ℕ) - 5 *
        A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (6:ℕ) * K - 2 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) * K ^ (2:ℕ) +
        A ^ (3:ℕ) * W * O ^ (10:ℕ) + 2 * A ^ (3:ℕ) * W * O ^ (8:ℕ) * K + A ^ (3:ℕ) * W * O ^ (6:ℕ) *
        K ^ (2:ℕ)) + (4 * A ^ (3:ℕ) * D ^ (2:ℕ) * S * W ^ (3:ℕ) * O ^ (5:ℕ) - 6 * A ^ (3:ℕ) * D * S
        * W ^ (2:ℕ) * O ^ (5:ℕ) * N + 8 * A ^ (3:ℕ) * D * W ^ (5:ℕ) * O ^ (5:ℕ) + 4 * A ^ (3:ℕ) * D
        * W ^ (5:ℕ) * O ^ (3:ℕ) * K - 20 * A ^ (3:ℕ) * D * W ^ (3:ℕ) * O ^ (7:ℕ) - 16 * A ^ (3:ℕ) *
        D * W ^ (3:ℕ) * O ^ (5:ℕ) * K + 12 * A ^ (3:ℕ) * D * W * O ^ (9:ℕ) + 12 * A ^ (3:ℕ) * D * W
        * O ^ (7:ℕ) * K + 3 * A ^ (3:ℕ) * S ^ (5:ℕ) * W * O ^ (5:ℕ) + 6 * A ^ (3:ℕ) * S ^ (5:ℕ) * W
        * O ^ (3:ℕ) * K + 3 * A ^ (3:ℕ) * S ^ (5:ℕ) * W * O * K ^ (2:ℕ) - 5 * A ^ (3:ℕ) * S ^ (4:ℕ)
        * W ^ (2:ℕ) * O ^ (3:ℕ) * N - 5 * A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (2:ℕ) * O * K * N + 2 *
        A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (5:ℕ) + 6 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) *
        O ^ (3:ℕ) * K + 4 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) * O * K ^ (2:ℕ) + 2 * A ^ (3:ℕ) *
        S ^ (3:ℕ) * W ^ (3:ℕ) * O * N ^ (2:ℕ) + 12 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (7:ℕ) + 24 *
        A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (5:ℕ) * K + 12 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (3:ℕ) *
        K ^ (2:ℕ) - 6 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (4:ℕ) * O ^ (3:ℕ) * N - 6 * A ^ (3:ℕ) *
        S ^ (2:ℕ) * W ^ (4:ℕ) * O * K * N - 11 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (5:ℕ) * N -
        11 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (3:ℕ) * K * N - A ^ (3:ℕ) * S * W ^ (5:ℕ) *
        O ^ (5:ℕ) + A ^ (3:ℕ) * S * W ^ (5:ℕ) * O * K ^ (2:ℕ) + 2 * A ^ (3:ℕ) * S * W ^ (5:ℕ) * O *
        N ^ (2:ℕ) - 8 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (7:ℕ) - 10 * A ^ (3:ℕ) * S * W ^ (3:ℕ) *
        O ^ (5:ℕ) * K - 2 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (3:ℕ) * K ^ (2:ℕ) + 21 * A ^ (3:ℕ) * S *
        W * O ^ (9:ℕ) + 42 * A ^ (3:ℕ) * S * W * O ^ (7:ℕ) * K + 21 * A ^ (3:ℕ) * S * W * O ^ (5:ℕ)
        * K ^ (2:ℕ) - A ^ (3:ℕ) * W ^ (6:ℕ) * O ^ (3:ℕ) * N - A ^ (3:ℕ) * W ^ (6:ℕ) * O * K * N +
        A ^ (3:ℕ) * W ^ (4:ℕ) * O ^ (5:ℕ) * N + A ^ (3:ℕ) * W ^ (4:ℕ) * O ^ (3:ℕ) * K * N) * j := by
  simp only [zkLC, zkBil, zkQC, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.vecHead, Matrix.cons_val_fin_one, map_mul,
      map_add, map_sub, map_neg, map_pow, hS, hW, hO, hjc]
  rw [zkRC_apply_zero, zkRC_apply_three]
  linear_combination (-2 * A ^ (3:ℕ) * D * S * W ^ (3:ℕ) * O ^ (3:ℕ) * j - 6 * A ^ (3:ℕ) * D *
      W ^ (3:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ) - A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (3:ℕ) * j - A ^ (3:ℕ) *
      S ^ (4:ℕ) * W * O * K * j + A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (2:ℕ) * O * N * j - 3 * A ^ (3:ℕ) *
      S ^ (3:ℕ) * W * O ^ (4:ℕ) * j ^ (2:ℕ) - 3 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (2:ℕ) * K *
      j ^ (2:ℕ) - A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (3:ℕ) * j - A ^ (3:ℕ) * S ^ (2:ℕ) *
      W ^ (3:ℕ) * O * K * j + 3 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * N * j ^ (2:ℕ) - 3
      * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (5:ℕ) * j ^ (3:ℕ) - 2 * A ^ (3:ℕ) * S ^ (2:ℕ) * W *
      O ^ (5:ℕ) * j - 3 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (3:ℕ) * K * j ^ (3:ℕ) - 2 * A ^ (3:ℕ) *
      S ^ (2:ℕ) * W * O ^ (3:ℕ) * K * j + A ^ (3:ℕ) * S * W ^ (4:ℕ) * O * N * j - A ^ (3:ℕ) * S *
      W ^ (3:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ) - 2 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (4:ℕ) - A ^ (3:ℕ) * S
      * W ^ (3:ℕ) * O ^ (2:ℕ) * K * j ^ (2:ℕ) + 3 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (3:ℕ) * N *
      j ^ (3:ℕ) + A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (3:ℕ) * N * j - A ^ (3:ℕ) * S * W * O ^ (6:ℕ) *
      j ^ (4:ℕ) - 6 * A ^ (3:ℕ) * S * W * O ^ (6:ℕ) * j ^ (2:ℕ) + 4 * A ^ (3:ℕ) * S * W * O ^ (6:ℕ)
      - A ^ (3:ℕ) * S * W * O ^ (4:ℕ) * K * j ^ (4:ℕ) - 6 * A ^ (3:ℕ) * S * W * O ^ (4:ℕ) * K *
      j ^ (2:ℕ) + 4 * A ^ (3:ℕ) * S * W * O ^ (4:ℕ) * K + A ^ (3:ℕ) * W ^ (4:ℕ) * O ^ (2:ℕ) * N *
      j ^ (2:ℕ) - 6 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (5:ℕ) * j - 2 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (3:ℕ)
      * K * j + A ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (4:ℕ) * N * j ^ (4:ℕ) + 3 * A ^ (3:ℕ) * W ^ (2:ℕ) *
      O ^ (4:ℕ) * N * j ^ (2:ℕ) - 2 * A ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (4:ℕ) * N - 6 * A ^ (3:ℕ) * W *
      O ^ (7:ℕ) * j ^ (3:ℕ) + 6 * A ^ (3:ℕ) * W * O ^ (7:ℕ) * j - 6 * A ^ (3:ℕ) * W * O ^ (5:ℕ) * K
      * j ^ (3:ℕ) + 6 * A ^ (3:ℕ) * W * O ^ (5:ℕ) * K * j) * h1 + (-6 * A ^ (3:ℕ) * D ^ (2:ℕ) * S *
      W ^ (3:ℕ) * O ^ (5:ℕ) * j + 4 * A ^ (3:ℕ) * D ^ (2:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) - 2 * A ^ (3:ℕ)
      * D ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (6:ℕ) * j ^ (2:ℕ) - 4 * A ^ (3:ℕ) * D ^ (2:ℕ) * W ^ (3:ℕ) *
      O ^ (6:ℕ) - 6 * A ^ (3:ℕ) * D * S * W ^ (3:ℕ) * O ^ (6:ℕ) - 4 * A ^ (3:ℕ) * D * S * W ^ (3:ℕ)
      * O ^ (4:ℕ) * K + 3 * A ^ (3:ℕ) * D * S * W ^ (2:ℕ) * O ^ (5:ℕ) * N * j - 2 * A ^ (3:ℕ) * D *
      S * W * O ^ (8:ℕ) * j ^ (2:ℕ) - 2 * A ^ (3:ℕ) * D * S * W * O ^ (6:ℕ) * K * j ^ (2:ℕ) - 2 *
      A ^ (3:ℕ) * D * W ^ (4:ℕ) * O ^ (4:ℕ) * N + 8 * A ^ (3:ℕ) * D * W ^ (3:ℕ) * O ^ (7:ℕ) * j + 8
      * A ^ (3:ℕ) * D * W ^ (3:ℕ) * O ^ (5:ℕ) * K * j + A ^ (3:ℕ) * D * W ^ (2:ℕ) * O ^ (6:ℕ) * N *
      j ^ (2:ℕ) - 6 * A ^ (3:ℕ) * D * W * O ^ (9:ℕ) * j - 6 * A ^ (3:ℕ) * D * W * O ^ (7:ℕ) * K * j
      - 2 * A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (6:ℕ) - 4 * A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (4:ℕ) * K -
      2 * A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (2:ℕ) * K ^ (2:ℕ) + A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (2:ℕ) *
      O ^ (4:ℕ) * N + A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * K * N - 5 * A ^ (3:ℕ) *
      S ^ (3:ℕ) * W * O ^ (7:ℕ) * j - 10 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (5:ℕ) * K * j - 5 *
      A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (3:ℕ) * K ^ (2:ℕ) * j + A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) *
      O ^ (6:ℕ) + 3 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) * K + 2 * A ^ (3:ℕ) * S ^ (2:ℕ)
      * W ^ (3:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ) + A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) *
      N ^ (2:ℕ) + 5 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (5:ℕ) * N * j + 5 * A ^ (3:ℕ) *
      S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (3:ℕ) * K * N * j - 2 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (8:ℕ) *
      j ^ (2:ℕ) - 3 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (8:ℕ) - 4 * A ^ (3:ℕ) * S ^ (2:ℕ) * W *
      O ^ (6:ℕ) * K * j ^ (2:ℕ) - 6 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (6:ℕ) * K - 2 * A ^ (3:ℕ) *
      S ^ (2:ℕ) * W * O ^ (4:ℕ) * K ^ (2:ℕ) * j ^ (2:ℕ) - 3 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (4:ℕ)
      * K ^ (2:ℕ) - 3 * A ^ (3:ℕ) * S * W ^ (4:ℕ) * O ^ (4:ℕ) * N - 3 * A ^ (3:ℕ) * S * W ^ (4:ℕ) *
      O ^ (2:ℕ) * K * N + A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (7:ℕ) * j + 2 * A ^ (3:ℕ) * S * W ^ (3:ℕ)
      * O ^ (5:ℕ) * K * j + A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (3:ℕ) * K ^ (2:ℕ) * j + 2 * A ^ (3:ℕ) *
      S * W ^ (2:ℕ) * O ^ (6:ℕ) * N * j ^ (2:ℕ) + 2 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (4:ℕ) * K * N
      * j ^ (2:ℕ) - 11 * A ^ (3:ℕ) * S * W * O ^ (9:ℕ) * j - 22 * A ^ (3:ℕ) * S * W * O ^ (7:ℕ) * K
      * j - 11 * A ^ (3:ℕ) * S * W * O ^ (5:ℕ) * K ^ (2:ℕ) * j - A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (6:ℕ) -
      A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) * K + A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (2:ℕ) * N ^ (2:ℕ) -
      A ^ (3:ℕ) * W ^ (4:ℕ) * O ^ (5:ℕ) * N * j - A ^ (3:ℕ) * W ^ (4:ℕ) * O ^ (3:ℕ) * K * N * j + 2
      * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (8:ℕ) + 3 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (6:ℕ) * K + A ^ (3:ℕ) *
      W ^ (3:ℕ) * O ^ (4:ℕ) * K ^ (2:ℕ) - A ^ (3:ℕ) * W * O ^ (10:ℕ) - 2 * A ^ (3:ℕ) * W * O ^ (8:ℕ)
      * K - A ^ (3:ℕ) * W * O ^ (6:ℕ) * K ^ (2:ℕ)) * hj

@[tmio M, powerlib_domain] theorem zk_Y2p2 {A B D S W O K N j : ℂ}
    (hA : starRingEnd ℂ A = A) (hS : starRingEnd ℂ S = S) (hO : starRingEnd ℂ O = O)
    (hjc : starRingEnd ℂ j = -j) (h1 : D * (S ^ 2 + W ^ 2 - O ^ 2) = 2 * S * (K + O ^ 2))
    (h2 : A * B * W = K * (S ^ 2 + W ^ 2) + O ^ 2 * (S ^ 2 + W ^ 2 - O ^ 2 + 2 * S * D - K)) :
    starRingEnd ℂ ((zkLC A D S W O j) 2) *
        (zkBil A B N (zkQC A D K S W O j) (zkRC A D K N S W O)) 2 =
      (4 * A ^ (3:ℕ) * D ^ (2:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) - 4 * A ^ (3:ℕ) * D ^ (2:ℕ) * W ^ (3:ℕ) *
        O ^ (6:ℕ) - 4 * A ^ (3:ℕ) * D * S * W ^ (3:ℕ) * O ^ (6:ℕ) - 4 * A ^ (3:ℕ) * D * S *
        W ^ (3:ℕ) * O ^ (4:ℕ) * K - 4 * A ^ (3:ℕ) * D * S * W * O ^ (8:ℕ) - 4 * A ^ (3:ℕ) * D * S *
        W * O ^ (6:ℕ) * K - 2 * A ^ (3:ℕ) * D * W ^ (4:ℕ) * O ^ (4:ℕ) * N + 2 * A ^ (3:ℕ) * D *
        W ^ (2:ℕ) * O ^ (6:ℕ) * N - A ^ (3:ℕ) * S ^ (6:ℕ) * W * O ^ (4:ℕ) - 2 * A ^ (3:ℕ) *
        S ^ (6:ℕ) * W * O ^ (2:ℕ) * K - A ^ (3:ℕ) * S ^ (6:ℕ) * W * K ^ (2:ℕ) + A ^ (3:ℕ) *
        S ^ (5:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * N + A ^ (3:ℕ) * S ^ (5:ℕ) * W ^ (2:ℕ) * K * N - 2 *
        A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) - 4 * A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) *
        O ^ (2:ℕ) * K - 2 * A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) * K ^ (2:ℕ) - 4 * A ^ (3:ℕ) *
        S ^ (4:ℕ) * W * O ^ (6:ℕ) - 8 * A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (4:ℕ) * K - 4 * A ^ (3:ℕ) *
        S ^ (4:ℕ) * W * O ^ (2:ℕ) * K ^ (2:ℕ) + 2 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (4:ℕ) * O ^ (2:ℕ) *
        N + 2 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (4:ℕ) * K * N + 3 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (2:ℕ) *
        O ^ (4:ℕ) * N + 3 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * K * N - A ^ (3:ℕ) *
        S ^ (2:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) - 2 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (5:ℕ) * O ^ (2:ℕ) * K -
        A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (5:ℕ) * K ^ (2:ℕ) - 4 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) *
        O ^ (6:ℕ) - 8 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) * K - 4 * A ^ (3:ℕ) *
        S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ) - 7 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (8:ℕ) -
        14 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (6:ℕ) * K - 7 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (4:ℕ) *
        K ^ (2:ℕ) + A ^ (3:ℕ) * S * W ^ (6:ℕ) * O ^ (2:ℕ) * N + A ^ (3:ℕ) * S * W ^ (6:ℕ) * K * N -
        A ^ (3:ℕ) * S * W ^ (4:ℕ) * O ^ (4:ℕ) * N - A ^ (3:ℕ) * S * W ^ (4:ℕ) * O ^ (2:ℕ) * K * N +
        4 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (6:ℕ) * N + 4 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (4:ℕ) *
        K * N) + (-4 * A ^ (3:ℕ) * D ^ (2:ℕ) * S * W ^ (3:ℕ) * O ^ (5:ℕ) + 2 * A ^ (3:ℕ) * D * S *
        W ^ (2:ℕ) * O ^ (5:ℕ) * N + 4 * A ^ (3:ℕ) * D * W ^ (3:ℕ) * O ^ (7:ℕ) + 4 * A ^ (3:ℕ) * D *
        W ^ (3:ℕ) * O ^ (5:ℕ) * K - 4 * A ^ (3:ℕ) * D * W * O ^ (9:ℕ) - 4 * A ^ (3:ℕ) * D * W *
        O ^ (7:ℕ) * K - A ^ (3:ℕ) * S ^ (5:ℕ) * W * O ^ (5:ℕ) - 2 * A ^ (3:ℕ) * S ^ (5:ℕ) * W *
        O ^ (3:ℕ) * K - A ^ (3:ℕ) * S ^ (5:ℕ) * W * O * K ^ (2:ℕ) + A ^ (3:ℕ) * S ^ (4:ℕ) *
        W ^ (2:ℕ) * O ^ (3:ℕ) * N + A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (2:ℕ) * O * K * N - 2 * A ^ (3:ℕ) *
        S ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (5:ℕ) - 4 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (3:ℕ) * K -
        2 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) * O * K ^ (2:ℕ) - 4 * A ^ (3:ℕ) * S ^ (3:ℕ) * W *
        O ^ (7:ℕ) - 8 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (5:ℕ) * K - 4 * A ^ (3:ℕ) * S ^ (3:ℕ) * W *
        O ^ (3:ℕ) * K ^ (2:ℕ) + 2 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (4:ℕ) * O ^ (3:ℕ) * N + 2 *
        A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (4:ℕ) * O * K * N + 3 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) *
        O ^ (5:ℕ) * N + 3 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (3:ℕ) * K * N - A ^ (3:ℕ) * S *
        W ^ (5:ℕ) * O ^ (5:ℕ) - 2 * A ^ (3:ℕ) * S * W ^ (5:ℕ) * O ^ (3:ℕ) * K - A ^ (3:ℕ) * S *
        W ^ (5:ℕ) * O * K ^ (2:ℕ) - 4 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (7:ℕ) - 8 * A ^ (3:ℕ) * S *
        W ^ (3:ℕ) * O ^ (5:ℕ) * K - 4 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (3:ℕ) * K ^ (2:ℕ) - 7 *
        A ^ (3:ℕ) * S * W * O ^ (9:ℕ) - 14 * A ^ (3:ℕ) * S * W * O ^ (7:ℕ) * K - 7 * A ^ (3:ℕ) * S *
        W * O ^ (5:ℕ) * K ^ (2:ℕ) + A ^ (3:ℕ) * W ^ (6:ℕ) * O ^ (3:ℕ) * N + A ^ (3:ℕ) * W ^ (6:ℕ) *
        O * K * N - A ^ (3:ℕ) * W ^ (4:ℕ) * O ^ (5:ℕ) * N - A ^ (3:ℕ) * W ^ (4:ℕ) * O ^ (3:ℕ) * K *
        N) * j := by
  simp only [zkLC, zkBil, zkQC, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.vecHead, Matrix.cons_val_fin_one, map_mul,
      map_sub, hA, hS, hO, hjc]
  rw [zkRC_apply_zero]
  linear_combination (-2 * A ^ (3:ℕ) * D * S * W ^ (3:ℕ) * O ^ (2:ℕ) - 2 * A ^ (3:ℕ) * D * W ^ (3:ℕ)
      * O ^ (3:ℕ) * j - A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (2:ℕ) - A ^ (3:ℕ) * S ^ (4:ℕ) * W * K +
      A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (2:ℕ) * N - A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (3:ℕ) * j - A ^ (3:ℕ)
      * S ^ (3:ℕ) * W * O * K * j - A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) - A ^ (3:ℕ) *
      S ^ (2:ℕ) * W ^ (3:ℕ) * K + A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) * O * N * j - A ^ (3:ℕ) *
      S ^ (2:ℕ) * W * O ^ (4:ℕ) - A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (2:ℕ) * K + A ^ (3:ℕ) * S *
      W ^ (4:ℕ) * N - A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (3:ℕ) * j - A ^ (3:ℕ) * S * W ^ (3:ℕ) * O * K
      * j - A ^ (3:ℕ) * S * W * O ^ (5:ℕ) * j - A ^ (3:ℕ) * S * W * O ^ (3:ℕ) * K * j + A ^ (3:ℕ) *
      W ^ (4:ℕ) * O * N * j) * h2 + (-4 * A ^ (3:ℕ) * D * W ^ (3:ℕ) * O ^ (4:ℕ) - 2 * A ^ (3:ℕ) *
      S ^ (3:ℕ) * W * O ^ (4:ℕ) - 2 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (2:ℕ) * K + 2 * A ^ (3:ℕ) *
      S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * N - 2 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (5:ℕ) * j - 2 *
      A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (3:ℕ) * K * j - 2 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (4:ℕ) - 2
      * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (2:ℕ) * K + 2 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (3:ℕ) * N *
      j - 4 * A ^ (3:ℕ) * S * W * O ^ (6:ℕ) - 4 * A ^ (3:ℕ) * S * W * O ^ (4:ℕ) * K - 2 * A ^ (3:ℕ)
      * W ^ (3:ℕ) * O ^ (5:ℕ) * j - 2 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (3:ℕ) * K * j + 2 * A ^ (3:ℕ) *
      W ^ (2:ℕ) * O ^ (4:ℕ) * N - 4 * A ^ (3:ℕ) * W * O ^ (7:ℕ) * j - 4 * A ^ (3:ℕ) * W * O ^ (5:ℕ)
      * K * j) * h1

@[tmio M, powerlib_domain] theorem zk_Y2 {A B D S W O K N j : ℂ}
    (hA : starRingEnd ℂ A = A) (hS : starRingEnd ℂ S = S) (hW : starRingEnd ℂ W = W)
    (hO : starRingEnd ℂ O = O) (hjc : starRingEnd ℂ j = -j) (hj : j ^ 2 = -1)
    (h1 : D * (S ^ 2 + W ^ 2 - O ^ 2) = 2 * S * (K + O ^ 2))
    (h2 : A * B * W = K * (S ^ 2 + W ^ 2) + O ^ 2 * (S ^ 2 + W ^ 2 - O ^ 2 + 2 * S * D - K)) :
    pairing (zkLC A D S W O j) (zkBil A B N (zkQC A D K S W O j) (zkRC A D K N S W O)) =
      (A ^ (3:ℕ) * S ^ (6:ℕ) * W * O ^ (4:ℕ) + 2 * A ^ (3:ℕ) * S ^ (6:ℕ) * W * O ^ (2:ℕ) * K +
        A ^ (3:ℕ) * S ^ (6:ℕ) * W * K ^ (2:ℕ) - 2 * A ^ (3:ℕ) * S ^ (5:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) *
        N - 2 * A ^ (3:ℕ) * S ^ (5:ℕ) * W ^ (2:ℕ) * K * N + A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) *
        O ^ (4:ℕ) + 3 * A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) * K + 2 * A ^ (3:ℕ) *
        S ^ (4:ℕ) * W ^ (3:ℕ) * K ^ (2:ℕ) + A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) * N ^ (2:ℕ) + 3 *
        A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (6:ℕ) + 6 * A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (4:ℕ) * K + 3 *
        A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (2:ℕ) * K ^ (2:ℕ) - 4 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (4:ℕ) *
        O ^ (2:ℕ) * N - 4 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (4:ℕ) * K * N - 2 * A ^ (3:ℕ) * S ^ (3:ℕ) *
        W ^ (2:ℕ) * O ^ (4:ℕ) * N - 2 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * K * N -
        A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) + A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (5:ℕ) *
        K ^ (2:ℕ) + 2 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (5:ℕ) * N ^ (2:ℕ) - 2 * A ^ (3:ℕ) * S ^ (2:ℕ) *
        W ^ (3:ℕ) * O ^ (6:ℕ) - 2 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) * K - A ^ (3:ℕ) *
        S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) * N ^ (2:ℕ) + 3 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (8:ℕ) +
        6 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (6:ℕ) * K + 3 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (4:ℕ) *
        K ^ (2:ℕ) - 2 * A ^ (3:ℕ) * S * W ^ (6:ℕ) * O ^ (2:ℕ) * N - 2 * A ^ (3:ℕ) * S * W ^ (6:ℕ) *
        K * N - 2 * A ^ (3:ℕ) * S * W ^ (4:ℕ) * O ^ (4:ℕ) * N - 2 * A ^ (3:ℕ) * S * W ^ (4:ℕ) *
        O ^ (2:ℕ) * K * N - A ^ (3:ℕ) * W ^ (7:ℕ) * O ^ (4:ℕ) - A ^ (3:ℕ) * W ^ (7:ℕ) * O ^ (2:ℕ) *
        K + A ^ (3:ℕ) * W ^ (7:ℕ) * N ^ (2:ℕ) + 3 * A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (6:ℕ) + 4 *
        A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) * K + A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ) -
        A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (2:ℕ) * N ^ (2:ℕ) - 3 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (8:ℕ) - 5 *
        A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (6:ℕ) * K - 2 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) * K ^ (2:ℕ) +
        A ^ (3:ℕ) * W * O ^ (10:ℕ) + 2 * A ^ (3:ℕ) * W * O ^ (8:ℕ) * K + A ^ (3:ℕ) * W * O ^ (6:ℕ) *
        K ^ (2:ℕ)) + (-4 * A ^ (3:ℕ) * D * S * W ^ (2:ℕ) * O ^ (5:ℕ) * N + 8 * A ^ (3:ℕ) * D *
        W ^ (5:ℕ) * O ^ (5:ℕ) + 4 * A ^ (3:ℕ) * D * W ^ (5:ℕ) * O ^ (3:ℕ) * K - 16 * A ^ (3:ℕ) * D *
        W ^ (3:ℕ) * O ^ (7:ℕ) - 12 * A ^ (3:ℕ) * D * W ^ (3:ℕ) * O ^ (5:ℕ) * K + 8 * A ^ (3:ℕ) * D *
        W * O ^ (9:ℕ) + 8 * A ^ (3:ℕ) * D * W * O ^ (7:ℕ) * K + 2 * A ^ (3:ℕ) * S ^ (5:ℕ) * W *
        O ^ (5:ℕ) + 4 * A ^ (3:ℕ) * S ^ (5:ℕ) * W * O ^ (3:ℕ) * K + 2 * A ^ (3:ℕ) * S ^ (5:ℕ) * W *
        O * K ^ (2:ℕ) - 4 * A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (2:ℕ) * O ^ (3:ℕ) * N - 4 * A ^ (3:ℕ) *
        S ^ (4:ℕ) * W ^ (2:ℕ) * O * K * N + 2 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (3:ℕ) * K +
        2 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) * O * K ^ (2:ℕ) + 2 * A ^ (3:ℕ) * S ^ (3:ℕ) *
        W ^ (3:ℕ) * O * N ^ (2:ℕ) + 8 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (7:ℕ) + 16 * A ^ (3:ℕ) *
        S ^ (3:ℕ) * W * O ^ (5:ℕ) * K + 8 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (3:ℕ) * K ^ (2:ℕ) - 4 *
        A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (4:ℕ) * O ^ (3:ℕ) * N - 4 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (4:ℕ) *
        O * K * N - 8 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (5:ℕ) * N - 8 * A ^ (3:ℕ) *
        S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (3:ℕ) * K * N - 2 * A ^ (3:ℕ) * S * W ^ (5:ℕ) * O ^ (5:ℕ) - 2 *
        A ^ (3:ℕ) * S * W ^ (5:ℕ) * O ^ (3:ℕ) * K + 2 * A ^ (3:ℕ) * S * W ^ (5:ℕ) * O * N ^ (2:ℕ) -
        12 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (7:ℕ) - 18 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (5:ℕ) * K
        - 6 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (3:ℕ) * K ^ (2:ℕ) + 14 * A ^ (3:ℕ) * S * W * O ^ (9:ℕ)
        + 28 * A ^ (3:ℕ) * S * W * O ^ (7:ℕ) * K + 14 * A ^ (3:ℕ) * S * W * O ^ (5:ℕ) * K ^ (2:ℕ)) *
        j := by
  rw [pairing_apply, Fin.sum_univ_four, zk_Y2p1 hS hW hO hjc hj h1, zk_Y2p2 hA hS hO hjc h1 h2]
  have e0 : (zkBil A B N (zkQC A D K S W O j) (zkRC A D K N S W O)) 0 = 0 := rfl
  have e3 : (zkBil A B N (zkQC A D K S W O j) (zkRC A D K N S W O)) 3 = 0 := rfl
  rw [e0, e3]
  ring

@[tmio M, powerlib_domain] theorem zk_Y3p1 {A B D S W O K N j : ℂ}
    (hS : starRingEnd ℂ S = S) (hW : starRingEnd ℂ W = W) (hO : starRingEnd ℂ O = O)
    (hjc : starRingEnd ℂ j = -j) (hj : j ^ 2 = -1)
    (h1 : D * (S ^ 2 + W ^ 2 - O ^ 2) = 2 * S * (K + O ^ 2)) :
    starRingEnd ℂ ((zkLC A D S W O j) 1) *
        (zkBil A B N (zkQC A D K S W (-O) j) (zkSC A D K N S W O j)) 1 =
      (12 * A ^ (3:ℕ) * D ^ (2:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) - 40 * A ^ (3:ℕ) * D ^ (2:ℕ) * W ^ (3:ℕ) *
        O ^ (6:ℕ) + 28 * A ^ (3:ℕ) * D ^ (2:ℕ) * W * O ^ (8:ℕ) - 44 * A ^ (3:ℕ) * D * S * W ^ (3:ℕ)
        * O ^ (6:ℕ) - 44 * A ^ (3:ℕ) * D * S * W ^ (3:ℕ) * O ^ (4:ℕ) * K + 88 * A ^ (3:ℕ) * D * S *
        W * O ^ (8:ℕ) + 88 * A ^ (3:ℕ) * D * S * W * O ^ (6:ℕ) * K + 30 * A ^ (3:ℕ) * D * W ^ (4:ℕ)
        * O ^ (4:ℕ) * N - 30 * A ^ (3:ℕ) * D * W ^ (2:ℕ) * O ^ (6:ℕ) * N - 2 * A ^ (3:ℕ) * S ^ (6:ℕ)
        * W * O ^ (4:ℕ) - 4 * A ^ (3:ℕ) * S ^ (6:ℕ) * W * O ^ (2:ℕ) * K - 2 * A ^ (3:ℕ) * S ^ (6:ℕ)
        * W * K ^ (2:ℕ) + 3 * A ^ (3:ℕ) * S ^ (5:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * N + 3 * A ^ (3:ℕ) *
        S ^ (5:ℕ) * W ^ (2:ℕ) * K * N - 7 * A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) - 11 *
        A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) * K - 4 * A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) *
        K ^ (2:ℕ) - A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) * N ^ (2:ℕ) + 9 * A ^ (3:ℕ) * S ^ (4:ℕ) * W *
        O ^ (6:ℕ) + 18 * A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (4:ℕ) * K + 9 * A ^ (3:ℕ) * S ^ (4:ℕ) * W *
        O ^ (2:ℕ) * K ^ (2:ℕ) + 6 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (4:ℕ) * O ^ (2:ℕ) * N + 6 *
        A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (4:ℕ) * K * N - 27 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (2:ℕ) *
        O ^ (4:ℕ) * N - 27 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * K * N - 8 * A ^ (3:ℕ) *
        S ^ (2:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) - 10 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (5:ℕ) * O ^ (2:ℕ) * K -
        2 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (5:ℕ) * K ^ (2:ℕ) - 2 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (5:ℕ) *
        N ^ (2:ℕ) + 2 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (6:ℕ) + 10 * A ^ (3:ℕ) * S ^ (2:ℕ) *
        W ^ (3:ℕ) * O ^ (4:ℕ) * K + 8 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ) +
        13 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) * N ^ (2:ℕ) + 68 * A ^ (3:ℕ) * S ^ (2:ℕ)
        * W * O ^ (8:ℕ) + 136 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (6:ℕ) * K + 68 * A ^ (3:ℕ) *
        S ^ (2:ℕ) * W * O ^ (4:ℕ) * K ^ (2:ℕ) + 3 * A ^ (3:ℕ) * S * W ^ (6:ℕ) * O ^ (2:ℕ) * N + 3 *
        A ^ (3:ℕ) * S * W ^ (6:ℕ) * K * N - 15 * A ^ (3:ℕ) * S * W ^ (4:ℕ) * O ^ (4:ℕ) * N - 15 *
        A ^ (3:ℕ) * S * W ^ (4:ℕ) * O ^ (2:ℕ) * K * N - 60 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (6:ℕ) *
        N - 60 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (4:ℕ) * K * N - 3 * A ^ (3:ℕ) * W ^ (7:ℕ) *
        O ^ (4:ℕ) - 3 * A ^ (3:ℕ) * W ^ (7:ℕ) * O ^ (2:ℕ) * K - A ^ (3:ℕ) * W ^ (7:ℕ) * N ^ (2:ℕ) +
        9 * A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (6:ℕ) + 12 * A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) * K + 3 *
        A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ) + 5 * A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (2:ℕ) *
        N ^ (2:ℕ) - 3 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (8:ℕ) - 3 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (6:ℕ) *
        K - 4 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) * N ^ (2:ℕ) - 3 * A ^ (3:ℕ) * W * O ^ (10:ℕ) - 6 *
        A ^ (3:ℕ) * W * O ^ (8:ℕ) * K - 3 * A ^ (3:ℕ) * W * O ^ (6:ℕ) * K ^ (2:ℕ)) + (8 * A ^ (3:ℕ)
        * D ^ (2:ℕ) * S * W ^ (3:ℕ) * O ^ (5:ℕ) + 4 * A ^ (3:ℕ) * D ^ (2:ℕ) * S * W * O ^ (7:ℕ) - 8
        * A ^ (3:ℕ) * D * S * W ^ (4:ℕ) * O ^ (3:ℕ) * N - 10 * A ^ (3:ℕ) * D * S * W ^ (2:ℕ) *
        O ^ (5:ℕ) * N - 8 * A ^ (3:ℕ) * D * W ^ (5:ℕ) * O ^ (5:ℕ) - 20 * A ^ (3:ℕ) * D * W ^ (5:ℕ) *
        O ^ (3:ℕ) * K + 48 * A ^ (3:ℕ) * D * W ^ (3:ℕ) * O ^ (7:ℕ) + 60 * A ^ (3:ℕ) * D * W ^ (3:ℕ)
        * O ^ (5:ℕ) * K - 40 * A ^ (3:ℕ) * D * W * O ^ (9:ℕ) - 40 * A ^ (3:ℕ) * D * W * O ^ (7:ℕ) *
        K - 11 * A ^ (3:ℕ) * S ^ (5:ℕ) * W * O ^ (5:ℕ) - 22 * A ^ (3:ℕ) * S ^ (5:ℕ) * W * O ^ (3:ℕ)
        * K - 11 * A ^ (3:ℕ) * S ^ (5:ℕ) * W * O * K ^ (2:ℕ) + 17 * A ^ (3:ℕ) * S ^ (4:ℕ) *
        W ^ (2:ℕ) * O ^ (3:ℕ) * N + 17 * A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (2:ℕ) * O * K * N - 18 *
        A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (5:ℕ) - 30 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) *
        O ^ (3:ℕ) * K - 12 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) * O * K ^ (2:ℕ) - 6 * A ^ (3:ℕ) *
        S ^ (3:ℕ) * W ^ (3:ℕ) * O * N ^ (2:ℕ) - 42 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (7:ℕ) - 84 *
        A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (5:ℕ) * K - 42 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (3:ℕ) *
        K ^ (2:ℕ) + 18 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (4:ℕ) * O ^ (3:ℕ) * N + 18 * A ^ (3:ℕ) *
        S ^ (2:ℕ) * W ^ (4:ℕ) * O * K * N + 11 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (5:ℕ) * N +
        11 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (3:ℕ) * K * N - 7 * A ^ (3:ℕ) * S * W ^ (5:ℕ) *
        O ^ (5:ℕ) - 8 * A ^ (3:ℕ) * S * W ^ (5:ℕ) * O ^ (3:ℕ) * K - A ^ (3:ℕ) * S * W ^ (5:ℕ) * O *
        K ^ (2:ℕ) - 6 * A ^ (3:ℕ) * S * W ^ (5:ℕ) * O * N ^ (2:ℕ) + 22 * A ^ (3:ℕ) * S * W ^ (3:ℕ) *
        O ^ (7:ℕ) + 62 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (5:ℕ) * K + 40 * A ^ (3:ℕ) * S * W ^ (3:ℕ)
        * O ^ (3:ℕ) * K ^ (2:ℕ) + 12 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (3:ℕ) * N ^ (2:ℕ) - 67 *
        A ^ (3:ℕ) * S * W * O ^ (9:ℕ) - 134 * A ^ (3:ℕ) * S * W * O ^ (7:ℕ) * K - 67 * A ^ (3:ℕ) * S
        * W * O ^ (5:ℕ) * K ^ (2:ℕ) + A ^ (3:ℕ) * W ^ (6:ℕ) * O ^ (3:ℕ) * N + A ^ (3:ℕ) * W ^ (6:ℕ)
        * O * K * N - 5 * A ^ (3:ℕ) * W ^ (4:ℕ) * O ^ (5:ℕ) * N - 5 * A ^ (3:ℕ) * W ^ (4:ℕ) *
        O ^ (3:ℕ) * K * N + 4 * A ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (7:ℕ) * N + 4 * A ^ (3:ℕ) * W ^ (2:ℕ) *
        O ^ (5:ℕ) * K * N) * j := by
  simp only [zkLC, zkBil, zkQC, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.vecHead, Matrix.cons_val_fin_one, map_mul,
      map_add, map_sub, map_neg, map_pow, hS, hW, hO, hjc]
  rw [zkSC_apply_zero, zkSC_apply_three]
  linear_combination (-10 * A ^ (3:ℕ) * D * S ^ (2:ℕ) * W * O ^ (4:ℕ) * j ^ (2:ℕ) + 6 * A ^ (3:ℕ) *
      D * S * W ^ (3:ℕ) * O ^ (3:ℕ) * j - 10 * A ^ (3:ℕ) * D * S * W * O ^ (5:ℕ) * j ^ (3:ℕ) - 4 *
      A ^ (3:ℕ) * D * S * W * O ^ (5:ℕ) * j + 6 * A ^ (3:ℕ) * D * W ^ (3:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ)
      + 8 * A ^ (3:ℕ) * D * W ^ (3:ℕ) * O ^ (4:ℕ) + 10 * A ^ (3:ℕ) * D * W * O ^ (6:ℕ) * j ^ (4:ℕ) -
      18 * A ^ (3:ℕ) * D * W * O ^ (6:ℕ) * j ^ (2:ℕ) - 8 * A ^ (3:ℕ) * D * W * O ^ (6:ℕ) - A ^ (3:ℕ)
      * S ^ (4:ℕ) * W * O ^ (3:ℕ) * j - A ^ (3:ℕ) * S ^ (4:ℕ) * W * O * K * j + A ^ (3:ℕ) *
      S ^ (3:ℕ) * W ^ (2:ℕ) * O * N * j - 5 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (4:ℕ) * j ^ (2:ℕ) - 5
      * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (2:ℕ) * K * j ^ (2:ℕ) - A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) *
      O ^ (3:ℕ) * j - A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O * K * j + 5 * A ^ (3:ℕ) * S ^ (2:ℕ) *
      W ^ (2:ℕ) * O ^ (2:ℕ) * N * j ^ (2:ℕ) - 3 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (5:ℕ) * j ^ (3:ℕ)
      - 12 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (5:ℕ) * j - 3 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (3:ℕ) *
      K * j ^ (3:ℕ) - 12 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (3:ℕ) * K * j + A ^ (3:ℕ) * S * W ^ (4:ℕ)
      * O * N * j + A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (4:ℕ) * j ^ (2:ℕ) + 2 * A ^ (3:ℕ) * S *
      W ^ (3:ℕ) * O ^ (4:ℕ) + A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (2:ℕ) * K * j ^ (2:ℕ) + 8 * A ^ (3:ℕ)
      * S * W ^ (3:ℕ) * O ^ (2:ℕ) * K + 3 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (3:ℕ) * N * j ^ (3:ℕ) +
      11 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (3:ℕ) * N * j + 5 * A ^ (3:ℕ) * S * W * O ^ (6:ℕ) *
      j ^ (4:ℕ) - 30 * A ^ (3:ℕ) * S * W * O ^ (6:ℕ) * j ^ (2:ℕ) - 12 * A ^ (3:ℕ) * S * W *
      O ^ (6:ℕ) + 5 * A ^ (3:ℕ) * S * W * O ^ (4:ℕ) * K * j ^ (4:ℕ) - 30 * A ^ (3:ℕ) * S * W *
      O ^ (4:ℕ) * K * j ^ (2:ℕ) - 12 * A ^ (3:ℕ) * S * W * O ^ (4:ℕ) * K - A ^ (3:ℕ) * W ^ (4:ℕ) *
      O ^ (2:ℕ) * N * j ^ (2:ℕ) - 8 * A ^ (3:ℕ) * W ^ (4:ℕ) * O ^ (2:ℕ) * N + 8 * A ^ (3:ℕ) *
      W ^ (3:ℕ) * O ^ (5:ℕ) * j ^ (3:ℕ) + 14 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (5:ℕ) * j + 8 * A ^ (3:ℕ)
      * W ^ (3:ℕ) * O ^ (3:ℕ) * K * j ^ (3:ℕ) + 26 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (3:ℕ) * K * j - 5 *
      A ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (4:ℕ) * N * j ^ (4:ℕ) + 29 * A ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (4:ℕ) * N
      * j ^ (2:ℕ) + 2 * A ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (4:ℕ) * N + 4 * A ^ (3:ℕ) * W * O ^ (7:ℕ) *
      j ^ (5:ℕ) - 6 * A ^ (3:ℕ) * W * O ^ (7:ℕ) * j ^ (3:ℕ) - 48 * A ^ (3:ℕ) * W * O ^ (7:ℕ) * j + 4
      * A ^ (3:ℕ) * W * O ^ (5:ℕ) * K * j ^ (5:ℕ) - 6 * A ^ (3:ℕ) * W * O ^ (5:ℕ) * K * j ^ (3:ℕ) -
      48 * A ^ (3:ℕ) * W * O ^ (5:ℕ) * K * j) * h1 + (14 * A ^ (3:ℕ) * D ^ (2:ℕ) * S * W ^ (3:ℕ) *
      O ^ (5:ℕ) * j + 10 * A ^ (3:ℕ) * D ^ (2:ℕ) * S * W * O ^ (7:ℕ) * j ^ (3:ℕ) - 24 * A ^ (3:ℕ) *
      D ^ (2:ℕ) * S * W * O ^ (7:ℕ) * j - 12 * A ^ (3:ℕ) * D ^ (2:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) - 16 *
      A ^ (3:ℕ) * D ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (6:ℕ) * j ^ (2:ℕ) + 48 * A ^ (3:ℕ) * D ^ (2:ℕ) *
      W ^ (3:ℕ) * O ^ (6:ℕ) + 10 * A ^ (3:ℕ) * D ^ (2:ℕ) * W * O ^ (8:ℕ) * j ^ (2:ℕ) - 36 *
      A ^ (3:ℕ) * D ^ (2:ℕ) * W * O ^ (8:ℕ) - 8 * A ^ (3:ℕ) * D * S * W ^ (4:ℕ) * O ^ (3:ℕ) * N * j
      - 4 * A ^ (3:ℕ) * D * S * W ^ (3:ℕ) * O ^ (6:ℕ) * j ^ (2:ℕ) + 62 * A ^ (3:ℕ) * D * S *
      W ^ (3:ℕ) * O ^ (6:ℕ) - 4 * A ^ (3:ℕ) * D * S * W ^ (3:ℕ) * O ^ (4:ℕ) * K * j ^ (2:ℕ) + 68 *
      A ^ (3:ℕ) * D * S * W ^ (3:ℕ) * O ^ (4:ℕ) * K - 4 * A ^ (3:ℕ) * D * S * W ^ (2:ℕ) * O ^ (5:ℕ)
      * N * j ^ (3:ℕ) + 25 * A ^ (3:ℕ) * D * S * W ^ (2:ℕ) * O ^ (5:ℕ) * N * j + 30 * A ^ (3:ℕ) * D
      * S * W * O ^ (8:ℕ) * j ^ (2:ℕ) - 116 * A ^ (3:ℕ) * D * S * W * O ^ (8:ℕ) + 30 * A ^ (3:ℕ) * D
      * S * W * O ^ (6:ℕ) * K * j ^ (2:ℕ) - 116 * A ^ (3:ℕ) * D * S * W * O ^ (6:ℕ) * K - 8 *
      A ^ (3:ℕ) * D * W ^ (5:ℕ) * O ^ (5:ℕ) * j - 8 * A ^ (3:ℕ) * D * W ^ (5:ℕ) * O ^ (3:ℕ) * K * j
      + 4 * A ^ (3:ℕ) * D * W ^ (4:ℕ) * O ^ (4:ℕ) * N * j ^ (2:ℕ) - 38 * A ^ (3:ℕ) * D * W ^ (4:ℕ) *
      O ^ (4:ℕ) * N - 4 * A ^ (3:ℕ) * D * W ^ (3:ℕ) * O ^ (7:ℕ) * j ^ (3:ℕ) + 10 * A ^ (3:ℕ) * D *
      W ^ (3:ℕ) * O ^ (7:ℕ) * j - 4 * A ^ (3:ℕ) * D * W ^ (3:ℕ) * O ^ (5:ℕ) * K * j ^ (3:ℕ) + 10 *
      A ^ (3:ℕ) * D * W ^ (3:ℕ) * O ^ (5:ℕ) * K * j - A ^ (3:ℕ) * D * W ^ (2:ℕ) * O ^ (6:ℕ) * N *
      j ^ (2:ℕ) + 32 * A ^ (3:ℕ) * D * W ^ (2:ℕ) * O ^ (6:ℕ) * N - 2 * A ^ (3:ℕ) * D * W * O ^ (9:ℕ)
      * j ^ (3:ℕ) - 8 * A ^ (3:ℕ) * D * W * O ^ (9:ℕ) * j - 2 * A ^ (3:ℕ) * D * W * O ^ (7:ℕ) * K *
      j ^ (3:ℕ) - 8 * A ^ (3:ℕ) * D * W * O ^ (7:ℕ) * K * j - 18 * A ^ (3:ℕ) * S ^ (4:ℕ) * W *
      O ^ (6:ℕ) - 36 * A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (4:ℕ) * K - 18 * A ^ (3:ℕ) * S ^ (4:ℕ) * W *
      O ^ (2:ℕ) * K ^ (2:ℕ) + 27 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (4:ℕ) * N + 27 *
      A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * K * N - 3 * A ^ (3:ℕ) * S ^ (3:ℕ) * W *
      O ^ (7:ℕ) * j - 6 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (5:ℕ) * K * j - 3 * A ^ (3:ℕ) * S ^ (3:ℕ)
      * W * O ^ (3:ℕ) * K ^ (2:ℕ) * j - A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (6:ℕ) + A ^ (3:ℕ) *
      S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) * K + 2 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) *
      K ^ (2:ℕ) - 9 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) * N ^ (2:ℕ) + 7 * A ^ (3:ℕ) *
      S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (5:ℕ) * N * j + 7 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (3:ℕ)
      * K * N * j + 14 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (8:ℕ) * j ^ (2:ℕ) - 95 * A ^ (3:ℕ) *
      S ^ (2:ℕ) * W * O ^ (8:ℕ) + 28 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (6:ℕ) * K * j ^ (2:ℕ) - 190 *
      A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (6:ℕ) * K + 14 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (4:ℕ) *
      K ^ (2:ℕ) * j ^ (2:ℕ) - 95 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (4:ℕ) * K ^ (2:ℕ) - A ^ (3:ℕ) * S
      * W ^ (4:ℕ) * O ^ (4:ℕ) * N - A ^ (3:ℕ) * S * W ^ (4:ℕ) * O ^ (2:ℕ) * K * N + 15 * A ^ (3:ℕ) *
      S * W ^ (3:ℕ) * O ^ (7:ℕ) * j + 30 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (5:ℕ) * K * j + 15 *
      A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (3:ℕ) * K ^ (2:ℕ) * j - 4 * A ^ (3:ℕ) * S * W ^ (3:ℕ) *
      O ^ (3:ℕ) * N ^ (2:ℕ) * j - 14 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (6:ℕ) * N * j ^ (2:ℕ) + 64 *
      A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (6:ℕ) * N - 14 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (4:ℕ) * K * N
      * j ^ (2:ℕ) + 64 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (4:ℕ) * K * N + 8 * A ^ (3:ℕ) * S * W *
      O ^ (9:ℕ) * j ^ (3:ℕ) - 35 * A ^ (3:ℕ) * S * W * O ^ (9:ℕ) * j + 16 * A ^ (3:ℕ) * S * W *
      O ^ (7:ℕ) * K * j ^ (3:ℕ) - 70 * A ^ (3:ℕ) * S * W * O ^ (7:ℕ) * K * j + 8 * A ^ (3:ℕ) * S * W
      * O ^ (5:ℕ) * K ^ (2:ℕ) * j ^ (3:ℕ) - 35 * A ^ (3:ℕ) * S * W * O ^ (5:ℕ) * K ^ (2:ℕ) * j - 3 *
      A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (6:ℕ) - 3 * A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) * K - A ^ (3:ℕ) *
      W ^ (5:ℕ) * O ^ (2:ℕ) * N ^ (2:ℕ) + A ^ (3:ℕ) * W ^ (4:ℕ) * O ^ (5:ℕ) * N * j + A ^ (3:ℕ) *
      W ^ (4:ℕ) * O ^ (3:ℕ) * K * N * j - 3 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (6:ℕ) * K - 3 * A ^ (3:ℕ)
      * W ^ (3:ℕ) * O ^ (4:ℕ) * K ^ (2:ℕ) + 4 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) * N ^ (2:ℕ) - 4 *
      A ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (7:ℕ) * N * j - 4 * A ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (5:ℕ) * K * N * j
      - 6 * A ^ (3:ℕ) * W * O ^ (10:ℕ) * j ^ (2:ℕ) + 3 * A ^ (3:ℕ) * W * O ^ (10:ℕ) - 12 * A ^ (3:ℕ)
      * W * O ^ (8:ℕ) * K * j ^ (2:ℕ) + 6 * A ^ (3:ℕ) * W * O ^ (8:ℕ) * K - 6 * A ^ (3:ℕ) * W *
      O ^ (6:ℕ) * K ^ (2:ℕ) * j ^ (2:ℕ) + 3 * A ^ (3:ℕ) * W * O ^ (6:ℕ) * K ^ (2:ℕ)) * hj

@[tmio M, powerlib_domain] theorem zk_Y3p2 {A B D S W O K N j : ℂ}
    (hA : starRingEnd ℂ A = A) (hS : starRingEnd ℂ S = S) (hO : starRingEnd ℂ O = O)
    (hjc : starRingEnd ℂ j = -j) (hj : j ^ 2 = -1)
    (h1 : D * (S ^ 2 + W ^ 2 - O ^ 2) = 2 * S * (K + O ^ 2))
    (h2 : A * B * W = K * (S ^ 2 + W ^ 2) + O ^ 2 * (S ^ 2 + W ^ 2 - O ^ 2 + 2 * S * D - K)) :
    starRingEnd ℂ ((zkLC A D S W O j) 2) *
        (zkBil A B N (zkQC A D K S W (-O) j) (zkSC A D K N S W O j)) 2 =
      (12 * A ^ (3:ℕ) * D ^ (2:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) + 8 * A ^ (3:ℕ) * D ^ (2:ℕ) * W ^ (3:ℕ) *
        O ^ (6:ℕ) - 20 * A ^ (3:ℕ) * D ^ (2:ℕ) * W * O ^ (8:ℕ) - 20 * A ^ (3:ℕ) * D * S * W ^ (3:ℕ)
        * O ^ (6:ℕ) - 20 * A ^ (3:ℕ) * D * S * W ^ (3:ℕ) * O ^ (4:ℕ) * K - 32 * A ^ (3:ℕ) * D * S *
        W * O ^ (8:ℕ) - 32 * A ^ (3:ℕ) * D * S * W * O ^ (6:ℕ) * K - 14 * A ^ (3:ℕ) * D * W ^ (4:ℕ)
        * O ^ (4:ℕ) * N + 14 * A ^ (3:ℕ) * D * W ^ (2:ℕ) * O ^ (6:ℕ) * N + A ^ (3:ℕ) * S ^ (6:ℕ) * W
        * O ^ (4:ℕ) + 2 * A ^ (3:ℕ) * S ^ (6:ℕ) * W * O ^ (2:ℕ) * K + A ^ (3:ℕ) * S ^ (6:ℕ) * W *
        K ^ (2:ℕ) - A ^ (3:ℕ) * S ^ (5:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * N - A ^ (3:ℕ) * S ^ (5:ℕ) *
        W ^ (2:ℕ) * K * N + 2 * A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) + 4 * A ^ (3:ℕ) *
        S ^ (4:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) * K + 2 * A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) * K ^ (2:ℕ) -
        2 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (4:ℕ) * O ^ (2:ℕ) * N - 2 * A ^ (3:ℕ) * S ^ (3:ℕ) *
        W ^ (4:ℕ) * K * N + 5 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (4:ℕ) * N + 5 * A ^ (3:ℕ) *
        S ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * K * N + A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) +
        2 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (5:ℕ) * O ^ (2:ℕ) * K + A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (5:ℕ) *
        K ^ (2:ℕ) - 16 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (6:ℕ) - 32 * A ^ (3:ℕ) * S ^ (2:ℕ)
        * W ^ (3:ℕ) * O ^ (4:ℕ) * K - 16 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ)
        - 19 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (8:ℕ) - 38 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (6:ℕ) *
        K - 19 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (4:ℕ) * K ^ (2:ℕ) - A ^ (3:ℕ) * S * W ^ (6:ℕ) *
        O ^ (2:ℕ) * N - A ^ (3:ℕ) * S * W ^ (6:ℕ) * K * N + 9 * A ^ (3:ℕ) * S * W ^ (4:ℕ) *
        O ^ (4:ℕ) * N + 9 * A ^ (3:ℕ) * S * W ^ (4:ℕ) * O ^ (2:ℕ) * K * N + 20 * A ^ (3:ℕ) * S *
        W ^ (2:ℕ) * O ^ (6:ℕ) * N + 20 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (4:ℕ) * K * N + 6 *
        A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (8:ℕ) + 12 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (6:ℕ) * K + 6 *
        A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) * K ^ (2:ℕ) - 6 * A ^ (3:ℕ) * W * O ^ (10:ℕ) - 12 *
        A ^ (3:ℕ) * W * O ^ (8:ℕ) * K - 6 * A ^ (3:ℕ) * W * O ^ (6:ℕ) * K ^ (2:ℕ)) + (-32 *
        A ^ (3:ℕ) * D ^ (2:ℕ) * S * W ^ (3:ℕ) * O ^ (5:ℕ) + 20 * A ^ (3:ℕ) * D ^ (2:ℕ) * S * W *
        O ^ (7:ℕ) + 8 * A ^ (3:ℕ) * D * S * W ^ (4:ℕ) * O ^ (3:ℕ) * N - 2 * A ^ (3:ℕ) * D * S *
        W ^ (2:ℕ) * O ^ (5:ℕ) * N + 8 * A ^ (3:ℕ) * D * W ^ (5:ℕ) * O ^ (5:ℕ) + 8 * A ^ (3:ℕ) * D *
        W ^ (5:ℕ) * O ^ (3:ℕ) * K - 48 * A ^ (3:ℕ) * D * W ^ (3:ℕ) * O ^ (7:ℕ) - 48 * A ^ (3:ℕ) * D
        * W ^ (3:ℕ) * O ^ (5:ℕ) * K + 40 * A ^ (3:ℕ) * D * W * O ^ (9:ℕ) + 40 * A ^ (3:ℕ) * D * W *
        O ^ (7:ℕ) * K + 5 * A ^ (3:ℕ) * S ^ (5:ℕ) * W * O ^ (5:ℕ) + 10 * A ^ (3:ℕ) * S ^ (5:ℕ) * W *
        O ^ (3:ℕ) * K + 5 * A ^ (3:ℕ) * S ^ (5:ℕ) * W * O * K ^ (2:ℕ) - 5 * A ^ (3:ℕ) * S ^ (4:ℕ) *
        W ^ (2:ℕ) * O ^ (3:ℕ) * N - 5 * A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (2:ℕ) * O * K * N + 6 *
        A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (5:ℕ) + 12 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) *
        O ^ (3:ℕ) * K + 6 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) * O * K ^ (2:ℕ) + 30 * A ^ (3:ℕ) *
        S ^ (3:ℕ) * W * O ^ (7:ℕ) + 60 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (5:ℕ) * K + 30 * A ^ (3:ℕ)
        * S ^ (3:ℕ) * W * O ^ (3:ℕ) * K ^ (2:ℕ) - 6 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (4:ℕ) * O ^ (3:ℕ)
        * N - 6 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (4:ℕ) * O * K * N - 11 * A ^ (3:ℕ) * S ^ (2:ℕ) *
        W ^ (2:ℕ) * O ^ (5:ℕ) * N - 11 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (3:ℕ) * K * N +
        A ^ (3:ℕ) * S * W ^ (5:ℕ) * O ^ (5:ℕ) + 2 * A ^ (3:ℕ) * S * W ^ (5:ℕ) * O ^ (3:ℕ) * K +
        A ^ (3:ℕ) * S * W ^ (5:ℕ) * O * K ^ (2:ℕ) - 34 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (7:ℕ) - 68
        * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (5:ℕ) * K - 34 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (3:ℕ) *
        K ^ (2:ℕ) + 85 * A ^ (3:ℕ) * S * W * O ^ (9:ℕ) + 170 * A ^ (3:ℕ) * S * W * O ^ (7:ℕ) * K +
        85 * A ^ (3:ℕ) * S * W * O ^ (5:ℕ) * K ^ (2:ℕ) - A ^ (3:ℕ) * W ^ (6:ℕ) * O ^ (3:ℕ) * N -
        A ^ (3:ℕ) * W ^ (6:ℕ) * O * K * N + 5 * A ^ (3:ℕ) * W ^ (4:ℕ) * O ^ (5:ℕ) * N + 5 *
        A ^ (3:ℕ) * W ^ (4:ℕ) * O ^ (3:ℕ) * K * N - 4 * A ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (7:ℕ) * N - 4 *
        A ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (5:ℕ) * K * N) * j := by
  simp only [zkLC, zkBil, zkQC, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.vecHead, Matrix.cons_val_fin_one, map_mul,
      map_sub, hA, hS, hO, hjc]
  rw [zkSC_apply_zero]
  linear_combination (10 * A ^ (3:ℕ) * D * S ^ (2:ℕ) * W * O ^ (3:ℕ) * j - 6 * A ^ (3:ℕ) * D * S *
      W ^ (3:ℕ) * O ^ (2:ℕ) + 10 * A ^ (3:ℕ) * D * S * W * O ^ (4:ℕ) * j ^ (2:ℕ) - 6 * A ^ (3:ℕ) * D
      * W ^ (3:ℕ) * O ^ (3:ℕ) * j + A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (2:ℕ) + A ^ (3:ℕ) * S ^ (4:ℕ) *
      W * K - A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (2:ℕ) * N + 5 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (3:ℕ) * j
      + 5 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O * K * j + A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) +
      A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * K - 5 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) * O * N * j + 4
      * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (4:ℕ) * j ^ (2:ℕ) + A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (4:ℕ) +
      4 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (2:ℕ) * K * j ^ (2:ℕ) + A ^ (3:ℕ) * S ^ (2:ℕ) * W *
      O ^ (2:ℕ) * K - A ^ (3:ℕ) * S * W ^ (4:ℕ) * N + A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (3:ℕ) * j +
      A ^ (3:ℕ) * S * W ^ (3:ℕ) * O * K * j - 4 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (2:ℕ) * N *
      j ^ (2:ℕ) + 4 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (2:ℕ) * N - 5 * A ^ (3:ℕ) * S * W * O ^ (5:ℕ)
      * j - 5 * A ^ (3:ℕ) * S * W * O ^ (3:ℕ) * K * j - A ^ (3:ℕ) * W ^ (4:ℕ) * O * N * j + 4 *
      A ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (3:ℕ) * N * j - 6 * A ^ (3:ℕ) * W * O ^ (6:ℕ) * j ^ (2:ℕ) - 6 *
      A ^ (3:ℕ) * W * O ^ (4:ℕ) * K * j ^ (2:ℕ)) * h2 + (20 * A ^ (3:ℕ) * D * S * W * O ^ (5:ℕ) * j
      - 12 * A ^ (3:ℕ) * D * W ^ (3:ℕ) * O ^ (4:ℕ) + 20 * A ^ (3:ℕ) * D * W * O ^ (6:ℕ) * j ^ (2:ℕ)
      + 2 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (4:ℕ) + 2 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (2:ℕ) * K -
      2 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * N + 20 * A ^ (3:ℕ) * S ^ (2:ℕ) * W *
      O ^ (5:ℕ) * j + 20 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (3:ℕ) * K * j - 6 * A ^ (3:ℕ) * S *
      W ^ (3:ℕ) * O ^ (4:ℕ) - 6 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (2:ℕ) * K - 10 * A ^ (3:ℕ) * S *
      W ^ (2:ℕ) * O ^ (3:ℕ) * N * j + 18 * A ^ (3:ℕ) * S * W * O ^ (6:ℕ) * j ^ (2:ℕ) + 4 * A ^ (3:ℕ)
      * S * W * O ^ (6:ℕ) + 18 * A ^ (3:ℕ) * S * W * O ^ (4:ℕ) * K * j ^ (2:ℕ) + 4 * A ^ (3:ℕ) * S *
      W * O ^ (4:ℕ) * K - 14 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (5:ℕ) * j - 14 * A ^ (3:ℕ) * W ^ (3:ℕ) *
      O ^ (3:ℕ) * K * j - 8 * A ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (4:ℕ) * N * j ^ (2:ℕ) + 6 * A ^ (3:ℕ) *
      W ^ (2:ℕ) * O ^ (4:ℕ) * N + 40 * A ^ (3:ℕ) * W * O ^ (7:ℕ) * j + 40 * A ^ (3:ℕ) * W *
      O ^ (5:ℕ) * K * j) * h1 + (-20 * A ^ (3:ℕ) * D ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (6:ℕ) + 20 *
      A ^ (3:ℕ) * D ^ (2:ℕ) * W * O ^ (8:ℕ) - 8 * A ^ (3:ℕ) * D * S * W ^ (3:ℕ) * O ^ (6:ℕ) - 8 *
      A ^ (3:ℕ) * D * S * W ^ (3:ℕ) * O ^ (4:ℕ) * K + 36 * A ^ (3:ℕ) * D * S * W * O ^ (8:ℕ) + 36 *
      A ^ (3:ℕ) * D * S * W * O ^ (6:ℕ) * K + 8 * A ^ (3:ℕ) * D * W ^ (4:ℕ) * O ^ (4:ℕ) * N - 8 *
      A ^ (3:ℕ) * D * W ^ (2:ℕ) * O ^ (6:ℕ) * N + 4 * A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (6:ℕ) + 8 *
      A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (4:ℕ) * K + 4 * A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (2:ℕ) *
      K ^ (2:ℕ) - 4 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (4:ℕ) * N - 4 * A ^ (3:ℕ) * S ^ (3:ℕ)
      * W ^ (2:ℕ) * O ^ (2:ℕ) * K * N + 4 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (6:ℕ) + 8 *
      A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) * K + 4 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) *
      O ^ (2:ℕ) * K ^ (2:ℕ) + 26 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (8:ℕ) + 52 * A ^ (3:ℕ) *
      S ^ (2:ℕ) * W * O ^ (6:ℕ) * K + 26 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (4:ℕ) * K ^ (2:ℕ) - 4 *
      A ^ (3:ℕ) * S * W ^ (4:ℕ) * O ^ (4:ℕ) * N - 4 * A ^ (3:ℕ) * S * W ^ (4:ℕ) * O ^ (2:ℕ) * K * N
      - 12 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (6:ℕ) * N - 12 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (4:ℕ)
      * K * N - 6 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (8:ℕ) - 12 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (6:ℕ) * K -
      6 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) * K ^ (2:ℕ) + 6 * A ^ (3:ℕ) * W * O ^ (10:ℕ) + 12 *
      A ^ (3:ℕ) * W * O ^ (8:ℕ) * K + 6 * A ^ (3:ℕ) * W * O ^ (6:ℕ) * K ^ (2:ℕ)) * hj

@[tmio M, powerlib_domain] theorem zk_Y3 {A B D S W O K N j : ℂ}
    (hA : starRingEnd ℂ A = A) (hS : starRingEnd ℂ S = S) (hW : starRingEnd ℂ W = W)
    (hO : starRingEnd ℂ O = O) (hjc : starRingEnd ℂ j = -j) (hj : j ^ 2 = -1)
    (h1 : D * (S ^ 2 + W ^ 2 - O ^ 2) = 2 * S * (K + O ^ 2))
    (h2 : A * B * W = K * (S ^ 2 + W ^ 2) + O ^ 2 * (S ^ 2 + W ^ 2 - O ^ 2 + 2 * S * D - K)) :
    pairing (zkLC A D S W O j) (zkBil A B N (zkQC A D K S W (-O) j) (zkSC A D K N S W O j)) =
      (24 * A ^ (3:ℕ) * D ^ (2:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) - 32 * A ^ (3:ℕ) * D ^ (2:ℕ) * W ^ (3:ℕ) *
        O ^ (6:ℕ) + 8 * A ^ (3:ℕ) * D ^ (2:ℕ) * W * O ^ (8:ℕ) - 64 * A ^ (3:ℕ) * D * S * W ^ (3:ℕ) *
        O ^ (6:ℕ) - 64 * A ^ (3:ℕ) * D * S * W ^ (3:ℕ) * O ^ (4:ℕ) * K + 56 * A ^ (3:ℕ) * D * S * W
        * O ^ (8:ℕ) + 56 * A ^ (3:ℕ) * D * S * W * O ^ (6:ℕ) * K + 16 * A ^ (3:ℕ) * D * W ^ (4:ℕ) *
        O ^ (4:ℕ) * N - 16 * A ^ (3:ℕ) * D * W ^ (2:ℕ) * O ^ (6:ℕ) * N - A ^ (3:ℕ) * S ^ (6:ℕ) * W *
        O ^ (4:ℕ) - 2 * A ^ (3:ℕ) * S ^ (6:ℕ) * W * O ^ (2:ℕ) * K - A ^ (3:ℕ) * S ^ (6:ℕ) * W *
        K ^ (2:ℕ) + 2 * A ^ (3:ℕ) * S ^ (5:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * N + 2 * A ^ (3:ℕ) *
        S ^ (5:ℕ) * W ^ (2:ℕ) * K * N - 5 * A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) - 7 *
        A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) * K - 2 * A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) *
        K ^ (2:ℕ) - A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (3:ℕ) * N ^ (2:ℕ) + 9 * A ^ (3:ℕ) * S ^ (4:ℕ) * W *
        O ^ (6:ℕ) + 18 * A ^ (3:ℕ) * S ^ (4:ℕ) * W * O ^ (4:ℕ) * K + 9 * A ^ (3:ℕ) * S ^ (4:ℕ) * W *
        O ^ (2:ℕ) * K ^ (2:ℕ) + 4 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (4:ℕ) * O ^ (2:ℕ) * N + 4 *
        A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (4:ℕ) * K * N - 22 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (2:ℕ) *
        O ^ (4:ℕ) * N - 22 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (2:ℕ) * O ^ (2:ℕ) * K * N - 7 * A ^ (3:ℕ) *
        S ^ (2:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) - 8 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (5:ℕ) * O ^ (2:ℕ) * K -
        A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (5:ℕ) * K ^ (2:ℕ) - 2 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (5:ℕ) *
        N ^ (2:ℕ) - 14 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (6:ℕ) - 22 * A ^ (3:ℕ) * S ^ (2:ℕ)
        * W ^ (3:ℕ) * O ^ (4:ℕ) * K - 8 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ)
        + 13 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) * N ^ (2:ℕ) + 49 * A ^ (3:ℕ) *
        S ^ (2:ℕ) * W * O ^ (8:ℕ) + 98 * A ^ (3:ℕ) * S ^ (2:ℕ) * W * O ^ (6:ℕ) * K + 49 * A ^ (3:ℕ)
        * S ^ (2:ℕ) * W * O ^ (4:ℕ) * K ^ (2:ℕ) + 2 * A ^ (3:ℕ) * S * W ^ (6:ℕ) * O ^ (2:ℕ) * N + 2
        * A ^ (3:ℕ) * S * W ^ (6:ℕ) * K * N - 6 * A ^ (3:ℕ) * S * W ^ (4:ℕ) * O ^ (4:ℕ) * N - 6 *
        A ^ (3:ℕ) * S * W ^ (4:ℕ) * O ^ (2:ℕ) * K * N - 40 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (6:ℕ) *
        N - 40 * A ^ (3:ℕ) * S * W ^ (2:ℕ) * O ^ (4:ℕ) * K * N - 3 * A ^ (3:ℕ) * W ^ (7:ℕ) *
        O ^ (4:ℕ) - 3 * A ^ (3:ℕ) * W ^ (7:ℕ) * O ^ (2:ℕ) * K - A ^ (3:ℕ) * W ^ (7:ℕ) * N ^ (2:ℕ) +
        9 * A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (6:ℕ) + 12 * A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (4:ℕ) * K + 3 *
        A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (2:ℕ) * K ^ (2:ℕ) + 5 * A ^ (3:ℕ) * W ^ (5:ℕ) * O ^ (2:ℕ) *
        N ^ (2:ℕ) + 3 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (8:ℕ) + 9 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (6:ℕ) *
        K + 6 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) * K ^ (2:ℕ) - 4 * A ^ (3:ℕ) * W ^ (3:ℕ) *
        O ^ (4:ℕ) * N ^ (2:ℕ) - 9 * A ^ (3:ℕ) * W * O ^ (10:ℕ) - 18 * A ^ (3:ℕ) * W * O ^ (8:ℕ) * K
        - 9 * A ^ (3:ℕ) * W * O ^ (6:ℕ) * K ^ (2:ℕ)) + (-24 * A ^ (3:ℕ) * D ^ (2:ℕ) * S * W ^ (3:ℕ)
        * O ^ (5:ℕ) + 24 * A ^ (3:ℕ) * D ^ (2:ℕ) * S * W * O ^ (7:ℕ) - 12 * A ^ (3:ℕ) * D * S *
        W ^ (2:ℕ) * O ^ (5:ℕ) * N - 12 * A ^ (3:ℕ) * D * W ^ (5:ℕ) * O ^ (3:ℕ) * K + 12 * A ^ (3:ℕ)
        * D * W ^ (3:ℕ) * O ^ (5:ℕ) * K - 6 * A ^ (3:ℕ) * S ^ (5:ℕ) * W * O ^ (5:ℕ) - 12 * A ^ (3:ℕ)
        * S ^ (5:ℕ) * W * O ^ (3:ℕ) * K - 6 * A ^ (3:ℕ) * S ^ (5:ℕ) * W * O * K ^ (2:ℕ) + 12 *
        A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (2:ℕ) * O ^ (3:ℕ) * N + 12 * A ^ (3:ℕ) * S ^ (4:ℕ) * W ^ (2:ℕ) *
        O * K * N - 12 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (5:ℕ) - 18 * A ^ (3:ℕ) * S ^ (3:ℕ)
        * W ^ (3:ℕ) * O ^ (3:ℕ) * K - 6 * A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) * O * K ^ (2:ℕ) - 6 *
        A ^ (3:ℕ) * S ^ (3:ℕ) * W ^ (3:ℕ) * O * N ^ (2:ℕ) - 12 * A ^ (3:ℕ) * S ^ (3:ℕ) * W *
        O ^ (7:ℕ) - 24 * A ^ (3:ℕ) * S ^ (3:ℕ) * W * O ^ (5:ℕ) * K - 12 * A ^ (3:ℕ) * S ^ (3:ℕ) * W
        * O ^ (3:ℕ) * K ^ (2:ℕ) + 12 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (4:ℕ) * O ^ (3:ℕ) * N + 12 *
        A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (4:ℕ) * O * K * N - 6 * A ^ (3:ℕ) * S * W ^ (5:ℕ) * O ^ (5:ℕ) -
        6 * A ^ (3:ℕ) * S * W ^ (5:ℕ) * O ^ (3:ℕ) * K - 6 * A ^ (3:ℕ) * S * W ^ (5:ℕ) * O *
        N ^ (2:ℕ) - 12 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (7:ℕ) - 6 * A ^ (3:ℕ) * S * W ^ (3:ℕ) *
        O ^ (5:ℕ) * K + 6 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (3:ℕ) * K ^ (2:ℕ) + 12 * A ^ (3:ℕ) * S *
        W ^ (3:ℕ) * O ^ (3:ℕ) * N ^ (2:ℕ) + 18 * A ^ (3:ℕ) * S * W * O ^ (9:ℕ) + 36 * A ^ (3:ℕ) * S
        * W * O ^ (7:ℕ) * K + 18 * A ^ (3:ℕ) * S * W * O ^ (5:ℕ) * K ^ (2:ℕ)) * j := by
  rw [pairing_apply, Fin.sum_univ_four, zk_Y3p1 hS hW hO hjc hj h1, zk_Y3p2 hA hS hO hjc hj h1 h2]
  have e0 : (zkBil A B N (zkQC A D K S W (-O) j) (zkSC A D K N S W O j)) 0 = 0 := rfl
  have e3 : (zkBil A B N (zkQC A D K S W (-O) j) (zkSC A D K N S W O j)) 3 = 0 := rfl
  rw [e0, e3]
  ring

@[tmio M, powerlib_domain] theorem zk_right {A B D S W O K j : ℂ}
    (hj : j ^ 2 = -1) (h1 : D * (S ^ 2 + W ^ 2 - O ^ 2) = 2 * S * (K + O ^ 2))
    (h2 : A * B * W = K * (S ^ 2 + W ^ 2) + O ^ 2 * (S ^ 2 + W ^ 2 - O ^ 2 + 2 * S * D - K)) :
    zkJ A B D K S W *ᵥ zkQC A D K S W O j = (O * j) • zkQC A D K S W O j := by
  ext k
  fin_cases k <;> simp only [zkJ, zkQC, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.vecHead, Matrix.empty_val', Matrix.cons_val_fin_one, Pi.smul_apply,
      smul_eq_mul]
  · ring
  · linear_combination (-A * W * O ^ (2:ℕ)) * hj
  · ring
  · linear_combination (1) * h2 + (O * j) * h1 + (2 * D * S * O ^ (2:ℕ) + D * O ^ (3:ℕ) * j -
      O ^ (4:ℕ) - O ^ (2:ℕ) * K) * hj

@[tmio M, powerlib_domain] theorem zk_left {A B D S W O K j : ℂ}
    (hj : j ^ 2 = -1) (h1 : D * (S ^ 2 + W ^ 2 - O ^ 2) = 2 * S * (K + O ^ 2))
    (h2 : A * B * W = K * (S ^ 2 + W ^ 2) + O ^ 2 * (S ^ 2 + W ^ 2 - O ^ 2 + 2 * S * D - K)) :
    (zkJ A B D K S W)ᵀ *ᵥ zkLC A D S W O j = (-(O * j)) • zkLC A D S W O j := by
  ext k
  fin_cases k <;> simp only [zkJ, zkLC, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.vecHead, Matrix.empty_val', Matrix.cons_val_fin_one, Pi.smul_apply,
      smul_eq_mul, Matrix.transpose_apply]
  · linear_combination (1) * h2 + (-O * j) * h1 + (2 * D * S * O ^ (2:ℕ) - D * O ^ (3:ℕ) * j +
      S ^ (2:ℕ) * O ^ (2:ℕ) - 2 * S * O ^ (3:ℕ) * j + W ^ (2:ℕ) * O ^ (2:ℕ) + O ^ (4:ℕ) * j ^ (2:ℕ)
      - O ^ (4:ℕ) - O ^ (2:ℕ) * K) * hj
  · ring
  · ring
  · ring

@[tmio M, powerlib_domain] theorem zk_norm {A D S W O K j : ℂ}
    (hA : starRingEnd ℂ A = A) (hD : starRingEnd ℂ D = D) (hS : starRingEnd ℂ S = S)
    (hW : starRingEnd ℂ W = W) (hO : starRingEnd ℂ O = O) (hjc : starRingEnd ℂ j = -j) (hj : j ^ 2
        = -1)
    (h1 : D * (S ^ 2 + W ^ 2 - O ^ 2) = 2 * S * (K + O ^ 2)) :
    star (zkLC A D S W O j) ⬝ᵥ zkQC A D K S W O j = zkCC A D K S W O j := by
  simp only [Pi.star_apply, RCLike.star_def, zkLC, zkQC, zkCC, dotProduct, Fin.sum_univ_four,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.vecHead, Matrix.cons_val_fin_one, map_mul,
      map_add, map_sub, map_neg, map_pow, hA, hD, hS, hW, hO, hjc]
  linear_combination (-A * W) * h1 + (-3 * A * D * W * O ^ (2:ℕ) - 4 * A * S * W * O ^ (2:ℕ) - 2 * A
      * W * O ^ (3:ℕ) * j) * hj

@[tmio M, powerlib_domain] theorem zk_det2 {A B D S W O K j : ℂ}
    (hj : j ^ 2 = -1) (h1 : D * (S ^ 2 + W ^ 2 - O ^ 2) = 2 * S * (K + O ^ 2))
    (h2 : A * B * W = K * (S ^ 2 + W ^ 2) + O ^ 2 * (S ^ 2 + W ^ 2 - O ^ 2 + 2 * S * D - K)) :
    ((2 * O * j) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - zkJ A B D K S W).det = zkDC D K S W O j := by
  simp only [Criteria.det_fin_four, zkJ, zkDC, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.vecHead, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
  linear_combination (1) * h2 + (2 * O * j) * h1 + (8 * D * S * O ^ (2:ℕ) + 8 * D * O ^ (3:ℕ) * j +
      4 * S ^ (2:ℕ) * O ^ (2:ℕ) + 16 * S * O ^ (3:ℕ) * j + 4 * W ^ (2:ℕ) * O ^ (2:ℕ) + 16 *
      O ^ (4:ℕ) * j ^ (2:ℕ) - 16 * O ^ (4:ℕ) - 4 * O ^ (2:ℕ) * K) * hj

@[tmio M, powerlib_domain] theorem zk_Y1 {A B D S W O K j : ℂ}
    (hA : starRingEnd ℂ A = A) (hD : starRingEnd ℂ D = D) (hS : starRingEnd ℂ S = S)
    (hW : starRingEnd ℂ W = W) (hO : starRingEnd ℂ O = O) (hjc : starRingEnd ℂ j = -j) (hj : j ^ 2
        = -1)
    (h1 : D * (S ^ 2 + W ^ 2 - O ^ 2) = 2 * S * (K + O ^ 2))
    (h2 : A * B * W = K * (S ^ 2 + W ^ 2) + O ^ 2 * (S ^ 2 + W ^ 2 - O ^ 2 + 2 * S * D - K)) :
    pairing (zkLC A D S W O j) (zkTri A B K (zkQC A D K S W O j) (zkQC A D K S W O j) (zkQC A D K S
        W (-O) j)) =
      (-4 * A ^ (3:ℕ) * D * S * W ^ (3:ℕ) * O ^ (2:ℕ) - 4 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) *
        O ^ (2:ℕ) - 3 * A ^ (3:ℕ) * S ^ (2:ℕ) * W ^ (3:ℕ) * K - 4 * A ^ (3:ℕ) * W ^ (5:ℕ) *
        O ^ (2:ℕ) - 3 * A ^ (3:ℕ) * W ^ (5:ℕ) * K + 4 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) + 3 *
        A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) * K) + (-4 * A ^ (3:ℕ) * S * W ^ (3:ℕ) * O ^ (3:ℕ) - 2 *
        A ^ (3:ℕ) * S * W ^ (3:ℕ) * O * K) * j := by
  simp only [pairing_apply, zkLC, zkTri, zkQC, Fin.sum_univ_four, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.vecHead, Matrix.cons_val_fin_one, map_mul, map_add, map_sub,
      map_neg, map_pow, hA, hD, hS, hW, hO, hjc]
  linear_combination (-A ^ (3:ℕ) * W ^ (3:ℕ)) * h2 + (A ^ (3:ℕ) * W ^ (3:ℕ) * O * j) * h1 + (2 *
      A ^ (3:ℕ) * D * S * W ^ (3:ℕ) * O ^ (2:ℕ) + A ^ (3:ℕ) * D * W ^ (3:ℕ) * O ^ (3:ℕ) * j - 3 *
      A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (4:ℕ) - 2 * A ^ (3:ℕ) * W ^ (3:ℕ) * O ^ (2:ℕ) * K) * hj

@[tmio M, powerlib_domain] theorem zk_star {A D K S W O j : ℂ}
    (hA : starRingEnd ℂ A = A) (hD : starRingEnd ℂ D = D) (hK : starRingEnd ℂ K = K)
    (hS : starRingEnd ℂ S = S) (hW : starRingEnd ℂ W = W) (hO : starRingEnd ℂ O = O)
    (hjc : starRingEnd ℂ j = -j) :
    star (zkQC A D K S W O j) = zkQC A D K S W (-O) j := by
  ext k
  fin_cases k <;> simp only [Pi.star_apply, RCLike.star_def, zkQC, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.vecHead, Matrix.cons_val_fin_one, map_mul,
      map_add, map_sub, map_pow, hA, hD, hK, hS, hW, hO, hjc] <;> ring

@[tmio M, powerlib_domain] theorem zk_det {A B D K S W : ℂ} :
    (zkJ A B D K S W).det = A * B * W - K * (S ^ 2 + W ^ 2) := by
  simp only [Criteria.det_fin_four, zkJ, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.vecHead, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- The combination `Z` of the projection formula. -/
def zkZ (cr ci dr di y1r y1i y2r y2i y3r y3i b : ℝ) : ℝ :=
  (b * (dr * y1r - di * y1i) - 2 * (dr * y2r - di * y2i) + b * y3r) * (cr * dr - ci * di) +
    (b * (dr * y1i + di * y1r) - 2 * (dr * y2i + di * y2r) + b * y3i) * (cr * di + ci * dr)

/-- The real part of the combination of the projection formula. -/
@[tmio M, powerlib_domain] theorem zk_re (cr ci dr di y1r y1i y2r y2i y3r y3i b : ℝ)
    (hb : b ≠ 0) (hc : cr ^ 2 + ci ^ 2 ≠ 0) (hd : dr ^ 2 + di ^ 2 ≠ 0) :
    (((cr : ℂ) + ci * I)⁻¹ * ((y1r : ℂ) + y1i * I) -
        2 * ((b : ℂ)⁻¹ * (((cr : ℂ) + ci * I)⁻¹ * ((y2r : ℂ) + y2i * I))) +
        ((dr : ℂ) + di * I)⁻¹ * (((cr : ℂ) + ci * I)⁻¹ * ((y3r : ℂ) + y3i * I))).re =
      zkZ cr ci dr di y1r y1i y2r y2i y3r y3i b /
        (b * ((cr ^ 2 + ci ^ 2) * (dr ^ 2 + di ^ 2))) := by
  unfold zkZ
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.inv_re, Complex.inv_im,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.normSq_apply, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul,
      sub_zero, zero_add, add_zero, mul_one, neg_zero, zero_div]
  have hc' : cr * cr + ci * ci ≠ 0 := by rw [← sq, ← sq]; exact hc
  have hd' : dr * dr + di * di ≠ 0 := by rw [← sq, ← sq]; exact hd
  have hb' : b * b + 0 * 0 ≠ 0 := by simpa using mul_ne_zero hb hb
  field_simp
  ring

/-- `Z` is linear in the pairings: the split by the degree in `ν`. -/
@[tmio M, powerlib_domain] theorem zkZ_split
    (cr ci dr di y1r y1i u0 u1 u2 v0 v1 v2 x0 x1 x2 z0 z1 z2 ν b : ℝ) :
    zkZ cr ci dr di y1r y1i (u0 + ν * u1 + ν ^ 2 * u2) (v0 + ν * v1 + ν ^ 2 * v2)
        (x0 + ν * x1 + ν ^ 2 * x2) (z0 + ν * z1 + ν ^ 2 * z2) b =
      zkZ cr ci dr di y1r y1i u0 v0 x0 z0 b + ν * zkZ cr ci dr di 0 0 u1 v1 x1 z1 b +
        ν ^ 2 * zkZ cr ci dr di 0 0 u2 v2 x2 z2 b := by
  unfold zkZ
  ring

end VSM
end powerlib.GFM.Line
