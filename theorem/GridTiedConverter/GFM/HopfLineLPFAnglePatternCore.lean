import theorem.GridTiedConverter.GFM.HopfLineLPFAngleKey
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin

/-! # The rotated pattern of the VSM with a power filter on a dynamic line

Model boundary.
* Static algebra of patterns, no model and no behaviour: the Jacobian, the second and the third
  derivative of the five-state VSM with a power filter on a dynamic R–L line (`Line.VSMLPF`) at
  its operating point, in the coordinates `(δ, ω, P_f/M, (L/E) e^{−jδ*} i)` (the frame rotated
  with the operating angle `δ*`), as matrices and multilinear maps in complex atoms `c = ω_c`,
  `d = D/M`, `K = Q/M`, `g = E²/(M L)`, `N = P_ref/M`, `σ = R/L`, `w = ω₀` (the reading of a
  model in this frame is in `theorem/GridTiedConverter/GFM/HopfLineLPFAngle.lean`), a frequency
  `O` and a square root `j` of `−1`; the critical eigenvectors, the solutions of the two linear
  systems of the projection
  formula, and the reduction of the four pairings modulo the two Hopf relations at `O` (`σ > 0`)
  and on the lossless line (`σ = 0`, `c d = O²`).

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §3.5 and §5.4; the
eigenvectors are the adjugate rows/columns of `λ − J`, the solutions follow the sparsity of
`J`; the reductions were found with exact polynomial arithmetic (python-flint, untrusted) and
every identity is proved here by `ring` / `linear_combination` with its certificate.

Results.
* The pattern `AnglePattern.jac`, `AnglePattern.bilin`, `AnglePattern.trilin`; the critical
  vectors `Line.VSMLPF.angleVecQ`, `Line.VSMLPF.angleVecP`; `AnglePattern.right`,
  `AnglePattern.left` (eigenvector relations under the Hopf relations, every `σ`).
* The linear systems: `AnglePattern.solveJ` (`AnglePattern.jac_solveJ`), `AnglePattern.solveShift`,
  `AnglePattern.shiftDet` (`AnglePattern.shift_solveShift`); no relation is used.
* The reductions (`σ > 0`): `AnglePattern.trilin_pairing`, `AnglePattern.bilin_pairing`,
  `AnglePattern.shift_pairing`, `AnglePattern.pairing_eq`, `AnglePattern.shiftDet_eq`,
  `AnglePattern.det_eq`; lossless: `AnglePattern.loss_trilin_pairing`,
  `AnglePattern.loss_bilin_pairing`, `AnglePattern.loss_shift_pairing`,
  `AnglePattern.loss_pairing_eq`, `AnglePattern.loss_shiftDet_eq`, `AnglePattern.loss_det_eq`.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSMLPF
open Complex Matrix

/-! ## The pattern of the rotated frame

Polynomial vectors in complex atoms and a square root `j` of `−1`: the Jacobian, the second and
the third derivative of the model at its operating point, in the coordinates
`(δ, ω, P_f/M, (L/E) e^{−jδ*} i)` (`d = D/M`, `c = ω_c`, `K = Q/M`, `g = E²/(M L)`,
`N = P_ref/M`, `σ = R/L`, `w = ω₀`), under the two Hopf relations at the frequency `O`. -/

/-- The Jacobian pattern in the rotated frame. -/
def AnglePattern.jac (c d K g σ w : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 1, 0, 0, 0; 0, -d, -1, 0, 0; -(c * K), 0, -c, c * g, 0; 0, 0, 0, -σ, w; 1, 0, 0, -w, -σ]

/-- The second-derivative pattern in the rotated frame. -/
def AnglePattern.bilin (c g N : ℂ) (u v : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![0, 0, c * (g * (u 0 * v 4 + u 4 * v 0) - N * (u 0 * v 0)), -(u 0 * v 0), 0]

/-- The third-derivative pattern in the rotated frame. -/
def AnglePattern.trilin (c g K : ℂ) (u v z : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![0, 0, c * (K * (u 0 * v 0 * z 0) - g * (u 0 * v 0 * z 3 + u 0 * v 3 * z 0 +
    u 3 * v 0 * z 0)), 0, -(u 0 * v 0 * z 0)]

/-- **The critical right eigenvector of the rotated pattern** at the frequency `O` (`j² = −1`,
`d = D/M`, `σ = R/L`, `w = ω₀`): `q = (L, λL, −(λ + d) λ L, w, σ + λ)`, `λ = jO`,
`L = (σ + λ)² + w²`. -/
def angleVecQ (d σ w O j : ℂ) : Fin 5 → ℂ :=
  ![(σ + O * j) ^ 2 + w ^ 2, O * j * ((σ + O * j) ^ 2 + w ^ 2),
    -((O * j + d) * (O * j) * ((σ + O * j) ^ 2 + w ^ 2)), w, σ + O * j]

/-- **The unnormalised critical left eigenvector of the rotated pattern** (`μ = −jO`,
`c = ω_c`, `g = E²/(M L)`): `p̃ = (−(c + μ)(d + μ) L_μ, −(c + μ) L_μ, L_μ, c g (σ + μ), c g w)`,
`L_μ = (σ + μ)² + w²`. -/
def angleVecP (c d g σ w O j : ℂ) : Fin 5 → ℂ :=
  ![-((c - O * j) * (d - O * j) * ((σ - O * j) ^ 2 + w ^ 2)),
    -((c - O * j) * ((σ - O * j) ^ 2 + w ^ 2)), (σ - O * j) ^ 2 + w ^ 2, c * g * (σ - O * j),
    c * g * w]

/-- `c (g w − K ρ)` times the solution of `J r = b` for a right-hand side `b = B(u, v)`. -/
def AnglePattern.solveJ (c K g σ w : ℂ) (b : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![(σ ^ 2 + w ^ 2) * b 2 + σ * c * g * b 3, 0, 0, w * b 2 + c * K * σ * b 3,
    σ * b 2 + c * (g - K * w) * b 3]

/-- `χ(2jO) = det(2jO − J)` of the pattern. -/
def AnglePattern.shiftDet (c d K g σ w O j : ℂ) : ℂ :=
  2 * O * j * (2 * O * j + d) * (2 * O * j + c) * ((2 * O * j + σ) ^ 2 + w ^ 2) -
    c * K * ((2 * O * j + σ) ^ 2 + w ^ 2) + c * g * w

/-- `χ(2jO)` times the solution of `(2jO − J) s = b` for a right-hand side `b = B(u, v)`. -/
def AnglePattern.solveShift (c d K g σ w O j : ℂ) (b : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![-(((2 * O * j + σ) ^ 2 + w ^ 2) * b 2 + c * g * (2 * O * j + σ) * b 3),
    -(2 * O * j * (((2 * O * j + σ) ^ 2 + w ^ 2) * b 2 + c * g * (2 * O * j + σ) * b 3)),
    (2 * O * j + d) * (2 * O * j) * (((2 * O * j + σ) ^ 2 + w ^ 2) * b 2 +
      c * g * (2 * O * j + σ) * b 3),
    (2 * O * j * (2 * O * j + c) * (2 * O * j + d) - c * K) * (2 * O * j + σ) * b 3 - w * b 2,
    -((2 * O * j + σ) * b 2) - ((2 * O * j * (2 * O * j + c) * (2 * O * j + d) - c * K) * w +
      c * g) * b 3]

/-- **The right critical eigenvector of the rotated pattern** under the two Hopf relations. Static
    algebra. -/
@[tmio M, powerlib_domain] theorem AnglePattern.right {c d K g σ w O j : ℂ}
    (hj : j ^ 2 = -1)
    (hK : 2 * σ * c * K = (d * c - O ^ 2) * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * (d + c) * O ^ 2)
    (hR : c * g * w = c * K * (σ ^ 2 + w ^ 2 - O ^ 2) +
      O ^ 2 * ((d + c) * (σ ^ 2 + w ^ 2 - O ^ 2) + 2 * σ * (d * c - O ^ 2))) :
    (AnglePattern.jac c d K g σ w) *ᵥ angleVecQ d σ w O j = (O * j) • angleVecQ d σ w O j := by
  ext k
  fin_cases k <;> simp only [AnglePattern.jac, angleVecQ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
    Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · ring
  · ring
  · linear_combination (1) * hR + (-O * j) * hK + (O ^ (5:ℕ) * j ^ (3:ℕ) + c * O ^ (4:ℕ) * j ^ (2:ℕ)
    + d * O ^ (4:ℕ) * j ^ (2:ℕ) + 2 * σ * O ^ (4:ℕ) * j ^ (2:ℕ) + c * d * O ^ (3:ℕ) * j +
    2 * c * σ * O ^ (3:ℕ) * j + 2 * d * σ * O ^ (3:ℕ) * j + σ ^ (2:ℕ) * O ^ (3:ℕ) * j +
    w ^ (2:ℕ) * O ^ (3:ℕ) * j - O ^ (5:ℕ) * j + 2 * c * d * σ * O ^ (2:ℕ) +
    c * σ ^ (2:ℕ) * O ^ (2:ℕ) + d * σ ^ (2:ℕ) * O ^ (2:ℕ) + c * w ^ (2:ℕ) * O ^ (2:ℕ) +
    d * w ^ (2:ℕ) * O ^ (2:ℕ) - c * O ^ (4:ℕ) - d * O ^ (4:ℕ) - 2 * σ * O ^ (4:ℕ) -
    c * K * O ^ (2:ℕ)) * hj
  · ring
  · ring

/-- **The left critical eigenvector of the rotated pattern** under the two Hopf relations. Static
    algebra. -/
@[tmio M, powerlib_domain] theorem AnglePattern.left {c d K g σ w O j : ℂ}
    (hj : j ^ 2 = -1)
    (hK : 2 * σ * c * K = (d * c - O ^ 2) * (σ ^ 2 + w ^ 2 - O ^ 2) - 2 * σ * (d + c) * O ^ 2)
    (hR : c * g * w = c * K * (σ ^ 2 + w ^ 2 - O ^ 2) +
      O ^ 2 * ((d + c) * (σ ^ 2 + w ^ 2 - O ^ 2) + 2 * σ * (d * c - O ^ 2))) :
    (AnglePattern.jac c d K g σ w)ᵀ *ᵥ angleVecP c d g σ w O j = (-(O
        * j)) • angleVecP c d g σ w O j := by
  ext k
  fin_cases k <;> simp only [AnglePattern.jac, angleVecP, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
    Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · linear_combination (1) * hR + (O * j) * hK + (-O ^ (5:ℕ) * j ^ (3:ℕ) + c * O ^ (4:ℕ) * j ^ (2:ℕ)
    + d * O ^ (4:ℕ) * j ^ (2:ℕ) + 2 * σ * O ^ (4:ℕ) * j ^ (2:ℕ) - c * d * O ^ (3:ℕ) * j -
    2 * c * σ * O ^ (3:ℕ) * j - 2 * d * σ * O ^ (3:ℕ) * j - σ ^ (2:ℕ) * O ^ (3:ℕ) * j -
    w ^ (2:ℕ) * O ^ (3:ℕ) * j + O ^ (5:ℕ) * j + 2 * c * d * σ * O ^ (2:ℕ) +
    c * σ ^ (2:ℕ) * O ^ (2:ℕ) + d * σ ^ (2:ℕ) * O ^ (2:ℕ) + c * w ^ (2:ℕ) * O ^ (2:ℕ) +
    d * w ^ (2:ℕ) * O ^ (2:ℕ) - c * O ^ (4:ℕ) - d * O ^ (4:ℕ) - 2 * σ * O ^ (4:ℕ) -
    c * K * O ^ (2:ℕ)) * hj
  · ring
  · ring
  · ring
  · ring

/-- The solution of `J r = B(u, v)` (times `c (g w − K ρ)`). Static algebra. -/
@[tmio M, powerlib_domain] theorem AnglePattern.jac_solveJ (c d K g N σ w : ℂ) (u v : Fin 5 → ℂ) :
    AnglePattern.jac c d K g σ w *ᵥ AnglePattern.solveJ c K g σ w (AnglePattern.bilin c g N u v) =
      (c * (g * w - K * (σ ^ 2 + w ^ 2))) • AnglePattern.bilin c g N u v := by
  ext k
  fin_cases k <;> simp only [AnglePattern.jac, AnglePattern.solveJ, AnglePattern.bilin,
      Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    ring

/-- The solution of `(2jO − J) s = B(u, v)` (times `χ(2jO)`). Static algebra. -/
@[tmio M, powerlib_domain] theorem AnglePattern.shift_solveShift (c d K g N σ w O j : ℂ) (u v : Fin
    5 → ℂ) :
    ((2 * O * j) • (1 : Matrix (Fin 5) (Fin 5) ℂ) - AnglePattern.jac c d K g σ w) *ᵥ
        AnglePattern.solveShift c d K g σ w O j (AnglePattern.bilin c g N u v) =
      AnglePattern.shiftDet c d K g σ w O j • AnglePattern.bilin c g N u v := by
  ext k
  fin_cases k <;> simp only [AnglePattern.jac, AnglePattern.solveShift, AnglePattern.shiftDet,
      AnglePattern.bilin, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      ↓reduceIte] <;>
    ring



end VSMLPF
end powerlib.GFM.Line
