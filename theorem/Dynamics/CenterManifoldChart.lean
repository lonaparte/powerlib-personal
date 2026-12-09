import Mathlib.Analysis.Complex.Exponential
import theorem.Dynamics.CenterManifoldDefs
import theorem.Dynamics.Degenerate.WeakFocus
import theorem.Dynamics.CoordinateBigO

/-! # Polynomial candidate graphs read in a chart (foundation)

The tools for checking a polynomial approximate centre manifold `φ = H ∘ π` of a field with
trigonometric nonlinearities: the invariance defect and its order read in the chart `ι`, `π` of
the centre subspace, the partial derivatives of a planar polynomial, the sixth-order Taylor
remainders of `cos` and `sin` at `0`, and the weight-five truncations of `cos` and `sin` of a sum
of pieces of weights one to four.

Scope.
* Generic: normed spaces `E`, `F` (the applications take `E = State n`, `F = State 2`), a chart
  `ι : F → E`, `π : E → F` of `range P` (`IsChart`), a candidate `φ(x) = H(π x)` with `H`
  differentiable at the chart point; planar polynomials as lists of monomials (`poly3`,
  `dpoly3` of `theorem/Dynamics/Degenerate/WeakFocus.lean`); real `sin` and `cos`; pieces as
  real functions on any type with a filter and a size `s → 0`. No model.

Source: Carr, *Applications of Centre Manifold Theory* (1981), §2.5 (the invariance defect of a
candidate graph); Mathlib's `Complex.exp_bound` (the remainder of the exponential series, read at
`x i` for the real and imaginary parts); `Dynamics.isBigO_mul_pow`, `Dynamics.isBigO_comp_pow`
(`theorem/Dynamics/Calculus.lean`) for the products of pieces.

Results.
* `IsChart.isOrder_of_isBigO`: `G ∘ ι = O(‖y‖^k)` at `0` gives `G = O(‖u‖^k)` on `range P`.
* `invarianceDefect_comp_chart`: for `φ = H ∘ π`, the invariance defect at `ι y` is
  `DH(y) (chart field of φ at y) − normalField(ι y)`.
* `Degenerate.dxTerm`, `Degenerate.dyTerm` (the monomials of the two partial derivatives) and
  `Degenerate.dpoly3_eq_partials` (`dpoly3` in the plane as `∂ₓp · dx + ∂ᵧp · dy`).
* The terms `y ↦ poly3 L y₀ y₁ 0 • w` of a polynomial graph `H` over a chart:
  `Degenerate.hasFDerivAt_poly3_smul` (their derivative is `dpoly3 L y₀ y₁ 0 v₀ v₁ 0 • w`) and
  `Degenerate.contDiff_poly3_smul_comp` (composed with chart coordinates `π` they are `C¹`).
* Polynomial graphs `Degenerate.polyGraph T` (`H(y) = Σⱼ pⱼ(y₀, y₁) wⱼ`), `polyGraph_nil`,
  `polyGraph_cons`, `hasFDerivAt_polyGraph`, `contDiff_polyGraph_comp`, `isBigO_polyGraph`
  (weight `≥ k` gives `O(‖y‖^k)`), `polyGraph_zero`, `map_polyGraph`, and
  **`Degenerate.polyGraph_data`**: `φ = R ∘ H ∘ π` with terms of weight at least two and
  `P R wⱼ = 0` is a `C¹` graph with `φ(0) = 0`, `Dφ(0) = 0`, `P φ = 0` (the hypotheses on the
  approximate centre manifold of the second-coefficient laws).
* `abs_cos_sub_taylor_le`, `abs_sin_sub_taylor_le` (`|x| ≤ 1`: the remainders of
  `1 − x²/2 + x⁴/24` and `x − x³/6 + x⁵/120` are at most `(7/4320)|x|⁶`),
  `cos_sub_taylor_isBigO`, `sin_sub_taylor5_isBigO` (both remainders are `O(x⁶)` at `0`).
* The weight-five truncations of the trigonometric nonlinearities on a polynomial graph:
  `IsWeightPieces` (pieces `p₁, …, p₄` of weights one to four along a filter, measured by a
  vanishing size `s`; `IsWeightPieces.sum`, `.tail2`, `.tail3`), the truncations `cosLow`,
  `sinLow`, `cosMulLow`, `sinMulLow`, `sqLow` (the parts of weight at most five of `C₄(u) − 1`,
  `S₅(u) − u`, `(C₄(u) − 1) x`, `S₅(u) x`, `x²` in the pieces of `u` and `x`), and
  `cos_sub_cosLow_isBigO`, `sin_sub_sinLow_isBigO`, `cos_mul_sub_cosMulLow_isBigO`,
  `sin_mul_sub_sinMulLow_isBigO`, `sq_sub_sqLow_isBigO` (`cos u − 1`, `sin u − u`,
  `(cos u − 1) x`, `sin u · x`, `x²` minus their truncations are `O(s⁶)`). Every Bautin point of
  `theorem/GridTiedConverter/GFM/` (`HopfBautinPoint.lean` … `QVDroopVirtualBautin.lean`) reads
  its chart field through them.
-/

noncomputable section

namespace powerlib.Dynamics

open Filter Topology Asymptotics

/-! ## Sixth-order Taylor remainders of `cos` and `sin` -/

open Complex in
@[tmio T, powerlib_foundation] private theorem exp_I_sub_taylor (x : ℝ) :
    exp (x * I) - ∑ m ∈ Finset.range 6, ((x : ℂ) * I) ^ m / (m.factorial : ℂ) =
      ((Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24) : ℝ) : ℂ) +
        ((Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120) : ℝ) : ℂ) * I := by
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, mul_pow]
  push_cast
  simp only [h3, I_sq, pow_zero, pow_one]
  ring

open Complex in
@[tmio T, powerlib_foundation] private theorem norm_taylor_le {x : ℝ} (hx : |x| ≤ 1) :
    ‖((Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24) : ℝ) : ℂ) +
        ((Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120) : ℝ) : ℂ) * I‖ ≤ |x| ^ 6 * (7 / 4320) := by
  have hn : ‖(x : ℂ) * I‖ ≤ 1 := by simpa using hx
  have h := Complex.exp_bound hn (n := 6) (by norm_num)
  rw [exp_I_sub_taylor] at h
  have hn' : ‖(x : ℂ) * I‖ = |x| := by simp
  rw [hn'] at h
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]

/-- `|cos x − (1 − x²/2 + x⁴/24)| ≤ (7/4320)|x|⁶` for `|x| ≤ 1`. -/
@[tmio T, powerlib_foundation] theorem abs_cos_sub_taylor_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ |x| ^ 6 * (7 / 4320) := by
  set a : ℝ := Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)
  set b : ℝ := Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)
  have hre : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
  calc |a| = |((a : ℂ) + (b : ℂ) * Complex.I).re| := by rw [hre]
    _ ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
    _ ≤ |x| ^ 6 * (7 / 4320) := norm_taylor_le hx

/-- `|sin x − (x − x³/6 + x⁵/120)| ≤ (7/4320)|x|⁶` for `|x| ≤ 1`. -/
@[tmio T, powerlib_foundation] theorem abs_sin_sub_taylor_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 6 * (7 / 4320) := by
  set a : ℝ := Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)
  set b : ℝ := Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)
  have him : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
  calc |b| = |((a : ℂ) + (b : ℂ) * Complex.I).im| := by rw [him]
    _ ≤ ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
    _ ≤ |x| ^ 6 * (7 / 4320) := norm_taylor_le hx

/-- `cos x − (1 − x²/2 + x⁴/24) = O(x⁶)` at `0`. -/
@[tmio T, powerlib_foundation] theorem cos_sub_taylor_isBigO :
    (fun x : ℝ => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)) =O[𝓝 0] fun x => x ^ 6 := by
  refine IsBigO.of_bound (7 / 4320) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, mul_comm]
  exact abs_cos_sub_taylor_le hx.le

/-- `sin x − (x − x³/6 + x⁵/120) = O(x⁶)` at `0`. -/
@[tmio T, powerlib_foundation] theorem sin_sub_taylor5_isBigO :
    (fun x : ℝ => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)) =O[𝓝 0] fun x => x ^ 6 := by
  refine IsBigO.of_bound (7 / 4320) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, mul_comm]
  exact abs_sin_sub_taylor_le hx.le

/-! ## Weight-five truncations of `cos` and `sin` of a sum of pieces -/

section Pieces

variable {α : Type*} {l : Filter α} {s : α → ℝ} {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : α → ℝ}

/-- **Pieces of weights one to four** along `l`, measured by `s`: `p₁ = O(s)`, `p₂ = O(s²)`,
`p₃ = O(s³)`, `p₄ = O(s⁴)` (the homogeneous parts of degrees one to four of a polynomial graph
over a chart, `s = ‖y‖`). -/
structure IsWeightPieces (l : Filter α) (s : α → ℝ) (p₁ p₂ p₃ p₄ : α → ℝ) : Prop where
  /-- The piece of weight one. -/
  o1 : p₁ =O[l] fun x => s x ^ 1
  /-- The piece of weight two. -/
  o2 : p₂ =O[l] fun x => s x ^ 2
  /-- The piece of weight three. -/
  o3 : p₃ =O[l] fun x => s x ^ 3
  /-- The piece of weight four. -/
  o4 : p₄ =O[l] fun x => s x ^ 4

/-- The tail `p₃ + p₄` of weight-pieces is `O(s³)`. -/
@[tmio T, powerlib_foundation] theorem IsWeightPieces.tail3 (h : IsWeightPieces l s p₁ p₂ p₃ p₄)
    (hs : Tendsto s l (𝓝 0)) : (fun x => p₃ x + p₄ x) =O[l] fun x => s x ^ 3 :=
  h.o3.add (h.o4.trans (isBigO_pow_of_tendsto hs (by norm_num)))

/-- The tail `p₂ + p₃ + p₄` of weight-pieces is `O(s²)`. -/
@[tmio T, powerlib_foundation] theorem IsWeightPieces.tail2 (h : IsWeightPieces l s p₁ p₂ p₃ p₄)
    (hs : Tendsto s l (𝓝 0)) : (fun x => p₂ x + p₃ x + p₄ x) =O[l] fun x => s x ^ 2 :=
  (h.o2.add (h.o3.trans (isBigO_pow_of_tendsto hs (by norm_num)))).add
    (h.o4.trans (isBigO_pow_of_tendsto hs (by norm_num)))

/-- The sum `p₁ + p₂ + p₃ + p₄` of weight-pieces is `O(s)`. -/
@[tmio T, powerlib_foundation] theorem IsWeightPieces.sum (h : IsWeightPieces l s p₁ p₂ p₃ p₄)
    (hs : Tendsto s l (𝓝 0)) : (fun x => p₁ x + p₂ x + p₃ x + p₄ x) =O[l] fun x => s x ^ 1 :=
  ((h.o1.add (h.o2.trans (isBigO_pow_of_tendsto hs (by norm_num)))).add
    (h.o3.trans (isBigO_pow_of_tendsto hs (by norm_num)))).add
    (h.o4.trans (isBigO_pow_of_tendsto hs (by norm_num)))

/-- The weight-five part of `C₄(u) − 1` (`C₄(u) = 1 − u²/2 + u⁴/24`) in the pieces
`u = l₀ + a₂ + a₃ + a₄` (`aₖ` of weight `k`, `l₀` of weight one). -/
def cosLow (l0 a2 a3 a4 : ℝ) : ℝ :=
  -(l0 ^ 2 + 2 * l0 * a2 + 2 * l0 * a3 + 2 * l0 * a4 + a2 ^ 2 + 2 * a2 * a3) / 2 +
    (l0 ^ 4 + 4 * l0 ^ 3 * a2) / 24

/-- The weight-five part of `S₅(u) − u` (`S₅(u) = u − u³/6 + u⁵/120`) in the pieces
`u = l₀ + a₂ + a₃ + a₄`. -/
def sinLow (l0 a2 a3 : ℝ) : ℝ :=
  -(l0 ^ 3 + 3 * l0 ^ 2 * a2 + 3 * l0 ^ 2 * a3 + 3 * l0 * a2 ^ 2) / 6 + l0 ^ 5 / 120

/-- The weight-five part of `(C₄(u) − 1) x` in the pieces `u = l₀ + a₂ + a₃ + a₄`,
`x = l + c₂ + c₃ + c₄`. -/
def cosMulLow (l0 a2 a3 l c2 c3 : ℝ) : ℝ :=
  -((l0 ^ 2 + 2 * l0 * a2 + 2 * l0 * a3 + a2 ^ 2) * l + (l0 ^ 2 + 2 * l0 * a2) * c2 +
    l0 ^ 2 * c3) / 2 + l0 ^ 4 * l / 24

/-- The weight-five part of `S₅(u) x` in the pieces `u = l₀ + a₂ + a₃ + a₄`,
`x = l + c₂ + c₃ + c₄`. -/
def sinMulLow (l0 a2 a3 a4 l c2 c3 c4 : ℝ) : ℝ :=
  (l0 * l + l0 * c2 + a2 * l + l0 * c3 + a2 * c2 + a3 * l + l0 * c4 + a2 * c3 + a3 * c2 +
    a4 * l) - ((l0 ^ 3 + 3 * l0 ^ 2 * a2) * l + l0 ^ 3 * c2) / 6

/-- The weight-five part of `x²` in the pieces `x = l + c₂ + c₃ + c₄`. -/
def sqLow (l c2 c3 c4 : ℝ) : ℝ :=
  l ^ 2 + 2 * l * c2 + 2 * l * c3 + 2 * l * c4 + c2 ^ 2 + 2 * c2 * c3

/-- **`cos` of a sum of pieces minus its weight-five part**: for pieces `u = p₁ + … + p₄` of
weights one to four along `l` (`s → 0`), `cos u − 1 − cosLow(p₁, p₂, p₃, p₄) = O(s⁶)` (the
sixth-order Taylor remainder of `cos` and the products of pieces of weight at least six). -/
@[tmio T, powerlib_foundation] theorem cos_sub_cosLow_isBigO (hs : Tendsto s l (𝓝 0))
    (hu : IsWeightPieces l s p₁ p₂ p₃ p₄) :
    (fun x => Real.cos (p₁ x + p₂ x + p₃ x + p₄ x) - 1 - cosLow (p₁ x) (p₂ x) (p₃ x) (p₄ x))
      =O[l] fun x => s x ^ 6 := by
  have h1 := (hu.sum hs).congr_right fun _ => pow_one _
  have hc := isBigO_comp_pow cos_sub_taylor_isBigO (h1.trans_tendsto hs) h1
  have hp : (fun x => 1 - (p₁ x + p₂ x + p₃ x + p₄ x) ^ 2 / 2 + (p₁ x + p₂ x + p₃ x + p₄ x) ^ 4 / 24
      - 1 - cosLow (p₁ x) (p₂ x) (p₃ x) (p₄ x)) =O[l] fun x => s x ^ 6 := by
    refine (((((((isBigO_mul_pow (k := 6) hs hu.o2 hu.o4 (by norm_num)).const_mul_left (-1)).add
      ((isBigO_mul_pow (k := 6) hs (hu.tail3 hs) (hu.tail3 hs) (by norm_num)).const_mul_left (-1 /
      2))).add ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 3) hs (isBigO_mul_pow (k := 2) hs
      hu.o1 hu.o1 (by norm_num)) hu.o1 (by norm_num)) (hu.tail3 hs) (by norm_num)).const_mul_left (1
      / 6))).add ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 4) hs (isBigO_mul_pow (k := 2)
      hs hu.o1 hu.o1 (by norm_num)) (hu.tail2 hs) (by norm_num)) (hu.tail2 hs) (by
      norm_num)).const_mul_left (1 / 4))).add ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 5)
      hs (isBigO_mul_pow (k := 3) hs hu.o1 (hu.tail2 hs) (by norm_num)) (hu.tail2 hs) (by norm_num))
      (hu.tail2 hs) (by norm_num)).const_mul_left (1 / 6))).add ((isBigO_mul_pow (k := 6) hs
      (isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 4) hs (hu.tail2 hs) (hu.tail2 hs) (by
      norm_num)) (hu.tail2 hs) (by norm_num)) (hu.tail2 hs) (by norm_num)).const_mul_left (1 /
      24))).congr_left fun x => ?_
    simp only [cosLow]
    ring
  exact (hc.add hp).congr_left fun x => by ring

/-- **`sin` of a sum of pieces minus its weight-five part**: for pieces `u = p₁ + … + p₄` of
weights one to four along `l` (`s → 0`), `sin u − u − sinLow(p₁, p₂, p₃) = O(s⁶)`. -/
@[tmio T, powerlib_foundation] theorem sin_sub_sinLow_isBigO (hs : Tendsto s l (𝓝 0))
    (hu : IsWeightPieces l s p₁ p₂ p₃ p₄) :
    (fun x => Real.sin (p₁ x + p₂ x + p₃ x + p₄ x) - (p₁ x + p₂ x + p₃ x + p₄ x) -
      sinLow (p₁ x) (p₂ x) (p₃ x)) =O[l] fun x => s x ^ 6 := by
  have h1 := (hu.sum hs).congr_right fun _ => pow_one _
  have hn := isBigO_comp_pow sin_sub_taylor5_isBigO (h1.trans_tendsto hs) h1
  have hp : (fun x => (p₁ x + p₂ x + p₃ x + p₄ x) - (p₁ x + p₂ x + p₃ x + p₄ x) ^ 3 / 6 +
      (p₁ x + p₂ x + p₃ x + p₄ x) ^ 5 / 120 - (p₁ x + p₂ x + p₃ x + p₄ x) -
      sinLow (p₁ x) (p₂ x) (p₃ x)) =O[l] fun x => s x ^ 6 := by
    refine (((((((((((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 2) hs hu.o1 hu.o1 (by
      norm_num)) hu.o4 (by norm_num)).const_mul_left (-1 / 2)).add ((isBigO_mul_pow (k := 6) hs
      (isBigO_mul_pow (k := 3) hs hu.o1 hu.o2 (by norm_num)) hu.o3 (by norm_num)).const_mul_left
      (-1))).add ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 3) hs hu.o1 hu.o2 (by norm_num))
      hu.o4 (by norm_num)).const_mul_left (-1))).add ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow
      (k := 4) hs hu.o1 (hu.tail3 hs) (by norm_num)) (hu.tail3 hs) (by norm_num)).const_mul_left (-1
      / 2))).add ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 4) hs (hu.tail2 hs) (hu.tail2
      hs) (by norm_num)) (hu.tail2 hs) (by norm_num)).const_mul_left (-1 / 6))).add ((isBigO_mul_pow
      (k := 6) hs (isBigO_mul_pow (k := 5) hs (isBigO_mul_pow (k := 4) hs (isBigO_mul_pow (k := 3)
      hs (hu.tail2 hs) (hu.sum hs) (by norm_num)) (hu.sum hs) (by norm_num)) (hu.sum hs) (by
      norm_num)) (hu.sum hs) (by norm_num)).const_mul_left (1 / 120))).add ((isBigO_mul_pow (k := 6)
      hs (isBigO_mul_pow (k := 5) hs (isBigO_mul_pow (k := 4) hs (isBigO_mul_pow (k := 3) hs
      (hu.tail2 hs) (hu.sum hs) (by norm_num)) (hu.sum hs) (by norm_num)) (hu.sum hs) (by norm_num))
      hu.o1 (by norm_num)).const_mul_left (1 / 120))).add ((isBigO_mul_pow (k := 6) hs
      (isBigO_mul_pow (k := 5) hs (isBigO_mul_pow (k := 4) hs (isBigO_mul_pow (k := 3) hs (hu.tail2
      hs) (hu.sum hs) (by norm_num)) (hu.sum hs) (by norm_num)) hu.o1 (by norm_num)) hu.o1 (by
      norm_num)).const_mul_left (1 / 120))).add ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow
      (k := 5) hs (isBigO_mul_pow (k := 4) hs (isBigO_mul_pow (k := 3) hs (hu.tail2 hs) (hu.sum hs)
      (by norm_num)) hu.o1 (by norm_num)) hu.o1 (by norm_num)) hu.o1 (by norm_num)).const_mul_left
      (1 / 120))).add ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 5) hs (isBigO_mul_pow
      (k := 4) hs (isBigO_mul_pow (k := 3) hs (hu.tail2 hs) hu.o1 (by norm_num)) hu.o1 (by
      norm_num)) hu.o1 (by norm_num)) hu.o1 (by norm_num)).const_mul_left (1 / 120))).congr_left fun
      x => ?_
    simp only [sinLow]
    ring
  exact (hn.add hp).congr_left fun x => by ring

/-- **`(cos u − 1) x` minus its weight-five part**: for pieces `u = p₁ + … + p₄` and
`x = q₁ + … + q₄` of weights one to four along `l` (`s → 0`),
`(cos u − 1) x − cosMulLow(p₁, p₂, p₃, q₁, q₂, q₃) = O(s⁶)`. -/
@[tmio T, powerlib_foundation] theorem cos_mul_sub_cosMulLow_isBigO (hs : Tendsto s l (𝓝 0))
    (hu : IsWeightPieces l s p₁ p₂ p₃ p₄) (hx : IsWeightPieces l s q₁ q₂ q₃ q₄) :
    (fun x => (Real.cos (p₁ x + p₂ x + p₃ x + p₄ x) - 1) * (q₁ x + q₂ x + q₃ x + q₄ x) -
      cosMulLow (p₁ x) (p₂ x) (p₃ x) (q₁ x) (q₂ x) (q₃ x)) =O[l] fun x => s x ^ 6 := by
  have h1 := (hu.sum hs).congr_right fun _ => pow_one _
  have hc := isBigO_mul_pow (k := 6) hs (isBigO_comp_pow cos_sub_taylor_isBigO
    (h1.trans_tendsto hs) h1) (hx.sum hs) (by norm_num)
  have hp : (fun x => (1 - (p₁ x + p₂ x + p₃ x + p₄ x) ^ 2 / 2 +
      (p₁ x + p₂ x + p₃ x + p₄ x) ^ 4 / 24 - 1) * (q₁ x + q₂ x + q₃ x + q₄ x) -
      cosMulLow (p₁ x) (p₂ x) (p₃ x) (q₁ x) (q₂ x) (q₃ x)) =O[l] fun x => s x ^ 6 := by
    refine ((((((((((((((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 5) hs hu.o1 hu.o4 (by
      norm_num)) (hx.sum hs) (by norm_num)).const_mul_left (-1)).add ((isBigO_mul_pow (k := 6) hs
      (isBigO_mul_pow (k := 5) hs hu.o2 hu.o3 (by norm_num)) (hx.sum hs) (by
      norm_num)).const_mul_left (-1))).add ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 6) hs
      hu.o2 hu.o4 (by norm_num)) (hx.sum hs) (by norm_num)).const_mul_left (-1))).add
      ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 6) hs (hu.tail3 hs) (hu.tail3 hs) (by
      norm_num)) (hx.sum hs) (by norm_num)).const_mul_left (-1 / 2))).add ((isBigO_mul_pow (k := 6)
      hs (isBigO_mul_pow (k := 2) hs hu.o1 hu.o1 (by norm_num)) hx.o4 (by norm_num)).const_mul_left
      (-1 / 2))).add ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 3) hs hu.o1 hu.o2 (by
      norm_num)) (hx.tail3 hs) (by norm_num)).const_mul_left (-1))).add ((isBigO_mul_pow (k := 6) hs
      (isBigO_mul_pow (k := 4) hs hu.o1 hu.o3 (by norm_num)) (hx.tail2 hs) (by
      norm_num)).const_mul_left (-1))).add ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 4) hs
      hu.o2 hu.o2 (by norm_num)) (hx.tail2 hs) (by norm_num)).const_mul_left (-1 / 2))).add
      ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 5) hs (isBigO_mul_pow (k := 4) hs
      (isBigO_mul_pow (k := 3) hs (hu.tail2 hs) (hu.sum hs) (by norm_num)) (hu.sum hs) (by
      norm_num)) (hu.sum hs) (by norm_num)) (hx.sum hs) (by norm_num)).const_mul_left (1 / 24))).add
      ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 5) hs (isBigO_mul_pow (k := 4) hs
      (isBigO_mul_pow (k := 3) hs (hu.tail2 hs) (hu.sum hs) (by norm_num)) (hu.sum hs) (by
      norm_num)) hu.o1 (by norm_num)) (hx.sum hs) (by norm_num)).const_mul_left (1 / 24))).add
      ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 5) hs (isBigO_mul_pow (k := 4) hs
      (isBigO_mul_pow (k := 3) hs (hu.tail2 hs) (hu.sum hs) (by norm_num)) hu.o1 (by norm_num))
      hu.o1 (by norm_num)) (hx.sum hs) (by norm_num)).const_mul_left (1 / 24))).add ((isBigO_mul_pow
      (k := 6) hs (isBigO_mul_pow (k := 5) hs (isBigO_mul_pow (k := 4) hs (isBigO_mul_pow (k := 3)
      hs (hu.tail2 hs) hu.o1 (by norm_num)) hu.o1 (by norm_num)) hu.o1 (by norm_num)) (hx.sum hs)
      (by norm_num)).const_mul_left (1 / 24))).add ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow
      (k := 4) hs (isBigO_mul_pow (k := 3) hs (isBigO_mul_pow (k := 2) hs hu.o1 hu.o1 (by norm_num))
      hu.o1 (by norm_num)) hu.o1 (by norm_num)) (hx.tail2 hs) (by norm_num)).const_mul_left (1 /
      24))).congr_left fun x => ?_
    simp only [cosMulLow]
    ring
  exact (hc.add hp).congr_left fun x => by ring

/-- **`sin u · x` minus its weight-five part**: for pieces `u = p₁ + … + p₄` and
`x = q₁ + … + q₄` of weights one to four along `l` (`s → 0`),
`sin u · x − sinMulLow(p₁, …, p₄, q₁, …, q₄) = O(s⁶)`. -/
@[tmio T, powerlib_foundation] theorem sin_mul_sub_sinMulLow_isBigO (hs : Tendsto s l (𝓝 0))
    (hu : IsWeightPieces l s p₁ p₂ p₃ p₄) (hx : IsWeightPieces l s q₁ q₂ q₃ q₄) :
    (fun x => Real.sin (p₁ x + p₂ x + p₃ x + p₄ x) * (q₁ x + q₂ x + q₃ x + q₄ x) -
      sinMulLow (p₁ x) (p₂ x) (p₃ x) (p₄ x) (q₁ x) (q₂ x) (q₃ x) (q₄ x)) =O[l]
      fun x => s x ^ 6 := by
  have h1 := (hu.sum hs).congr_right fun _ => pow_one _
  have hn := isBigO_mul_pow (k := 6) hs (isBigO_comp_pow sin_sub_taylor5_isBigO
    (h1.trans_tendsto hs) h1) (hx.sum hs) (by norm_num)
  have hp : (fun x => ((p₁ x + p₂ x + p₃ x + p₄ x) - (p₁ x + p₂ x + p₃ x + p₄ x) ^ 3 / 6 +
      (p₁ x + p₂ x + p₃ x + p₄ x) ^ 5 / 120) * (q₁ x + q₂ x + q₃ x + q₄ x) -
      sinMulLow (p₁ x) (p₂ x) (p₃ x) (p₄ x) (q₁ x) (q₂ x) (q₃ x) (q₄ x)) =O[l]
      fun x => s x ^ 6 := by
    refine ((((((((((isBigO_mul_pow (k := 6) hs hu.o2 hx.o4 (by norm_num)).const_mul_left (1)).add
      ((isBigO_mul_pow (k := 6) hs hu.o3 (hx.tail3 hs) (by norm_num)).const_mul_left (1))).add
      ((isBigO_mul_pow (k := 6) hs hu.o4 (hx.tail2 hs) (by norm_num)).const_mul_left (1))).add
      ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 5) hs (isBigO_mul_pow (k := 2) hs hu.o1
      hu.o1 (by norm_num)) (hu.tail3 hs) (by norm_num)) (hx.sum hs) (by norm_num)).const_mul_left
      (-1 / 2))).add ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 5) hs (isBigO_mul_pow
      (k := 3) hs hu.o1 (hu.tail2 hs) (by norm_num)) (hu.tail2 hs) (by norm_num)) (hx.sum hs) (by
      norm_num)).const_mul_left (-1 / 2))).add ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 6)
      hs (isBigO_mul_pow (k := 4) hs (hu.tail2 hs) (hu.tail2 hs) (by norm_num)) (hu.tail2 hs) (by
      norm_num)) (hx.sum hs) (by norm_num)).const_mul_left (-1 / 6))).add ((isBigO_mul_pow (k := 6)
      hs (isBigO_mul_pow (k := 3) hs (isBigO_mul_pow (k := 2) hs hu.o1 hu.o1 (by norm_num)) hu.o1
      (by norm_num)) (hx.tail3 hs) (by norm_num)).const_mul_left (-1 / 6))).add ((isBigO_mul_pow
      (k := 6) hs (isBigO_mul_pow (k := 4) hs (isBigO_mul_pow (k := 2) hs hu.o1 hu.o1 (by norm_num))
      hu.o2 (by norm_num)) (hx.tail2 hs) (by norm_num)).const_mul_left (-1 / 2))).add
      ((isBigO_mul_pow (k := 6) hs (isBigO_mul_pow (k := 5) hs (isBigO_mul_pow (k := 4) hs
      (isBigO_mul_pow (k := 3) hs (isBigO_mul_pow (k := 2) hs (hu.sum hs) (hu.sum hs) (by norm_num))
      (hu.sum hs) (by norm_num)) (hu.sum hs) (by norm_num)) (hu.sum hs) (by norm_num)) (hx.sum hs)
      (by norm_num)).const_mul_left (1 / 120))).congr_left fun x => ?_
    simp only [sinMulLow]
    ring
  exact (hn.add hp).congr_left fun x => by ring

/-- **The square of a sum of pieces minus its weight-five part**: for pieces `x = q₁ + … + q₄`
of weights one to four along `l` (`s → 0`), `x² − sqLow(q₁, …, q₄) = O(s⁶)`. -/
@[tmio T, powerlib_foundation] theorem sq_sub_sqLow_isBigO (hs : Tendsto s l (𝓝 0))
    (hx : IsWeightPieces l s q₁ q₂ q₃ q₄) :
    (fun x => (q₁ x + q₂ x + q₃ x + q₄ x) * (q₁ x + q₂ x + q₃ x + q₄ x) -
      sqLow (q₁ x) (q₂ x) (q₃ x) (q₄ x)) =O[l] fun x => s x ^ 6 := by
  refine (((isBigO_mul_pow (k := 6) hs hx.o2 hx.o4 (by norm_num)).const_mul_left (2)).add
    ((isBigO_mul_pow (k := 6) hs (hx.tail3 hs) (hx.tail3 hs) (by norm_num)).const_mul_left
    (1))).congr_left fun x => ?_
  simp only [sqLow]
  ring

end Pieces

/-! ## Partial derivatives of planar polynomials -/

namespace Degenerate

/-- The monomial of `∂ₐ` of `κ aⁱ bʲ cᵏ`. -/
def dxTerm (t : ℝ × ℕ × ℕ × ℕ) : ℝ × ℕ × ℕ × ℕ := (t.1 * t.2.1, t.2.1 - 1, t.2.2.1, t.2.2.2)

/-- The monomial of `∂_b` of `κ aⁱ bʲ cᵏ`. -/
def dyTerm (t : ℝ × ℕ × ℕ × ℕ) : ℝ × ℕ × ℕ × ℕ := (t.1 * t.2.2.1, t.2.1, t.2.2.1 - 1, t.2.2.2)

/-- **`dpoly3` with `dc = 0` is `∂ₐp · da + ∂_b p · db`.** -/
@[tmio T, powerlib_foundation] theorem dpoly3_eq_partials (l : List (ℝ × ℕ × ℕ × ℕ))
    (a b c da db : ℝ) :
    dpoly3 l a b c da db 0 = poly3 (l.map dxTerm) a b c * da + poly3 (l.map dyTerm) a b c * db := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [dpoly3_cons, List.map_cons, poly3_cons, ih, dxTerm, dyTerm]
    ring

section Graph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **A planar polynomial along a fixed vector**: `y ↦ poly3 L y₀ y₁ 0 • w` has at every `y` the
derivative `v ↦ dpoly3 L y₀ y₁ 0 v₀ v₁ 0 • w` (a term of a polynomial graph over a chart). -/
@[tmio T, powerlib_foundation] theorem hasFDerivAt_poly3_smul (L : List (ℝ × ℕ × ℕ × ℕ)) (w : E)
    (y : State 2) :
    ∃ D : State 2 →L[ℝ] E, HasFDerivAt (fun z : State 2 => poly3 L (z 0) (z 1) 0 • w) D y ∧
      ∀ v, D v = dpoly3 L (y 0) (y 1) 0 (v 0) (v 1) 0 • w := by
  obtain ⟨D, h, hv⟩ := hasFDerivAt_poly3 L (Dynamics.coord 0) (Dynamics.coord 1) 0 y
  refine ⟨D.smulRight w, ?_, fun v => by simp [hv]⟩
  have e : (fun z : State 2 => poly3 L (z 0) (z 1) 0 • w) = fun z => poly3 L
      (Dynamics.coord 0 z) (Dynamics.coord 1 z) ((0 : State 2 →L[ℝ] ℝ) z) • w := by
    funext z; simp
  rw [e]
  exact h.smul_const w

/-- **A planar polynomial of chart coordinates along a fixed vector is `C¹`**:
`x ↦ poly3 L (π x)₀ (π x)₁ 0 • w` for a continuous linear `π`. -/
@[tmio T, powerlib_foundation] theorem contDiff_poly3_smul_comp (L : List (ℝ × ℕ × ℕ × ℕ))
    (π : F →L[ℝ] State 2) (w : E) : ContDiff ℝ 1 (fun x => poly3 L (π x 0) (π x 1) 0 • w) := by
  have h := contDiff_poly3 L ((Dynamics.coord 0).comp π) ((Dynamics.coord 1).comp π) 0 (k := 1)
  have e : (fun x => poly3 L (π x 0) (π x 1) 0 • w) = fun x => poly3 L
      ((Dynamics.coord 0).comp π x) ((Dynamics.coord 1).comp π x) ((0 : F →L[ℝ] ℝ) x) • w := by
    funext x; simp
  rw [e]
  exact h.smul contDiff_const

/-- **A planar polynomial graph** `H(y) = Σⱼ pⱼ(y₀, y₁) wⱼ` over the terms `(Lⱼ, wⱼ)` of `T`
(`pⱼ = poly3 Lⱼ · · 0`), a candidate graph over a two-dimensional chart. -/
def polyGraph (T : List (List (ℝ × ℕ × ℕ × ℕ) × E)) (y : State 2) : E :=
  (T.map fun t => poly3 t.1 (y 0) (y 1) 0 • t.2).sum

/-- The empty polynomial graph is `0`. -/
@[tmio T, simp, powerlib_foundation] theorem polyGraph_nil (y : State 2) :
    polyGraph ([] : List (List (ℝ × ℕ × ℕ × ℕ) × E)) y = 0 := rfl

/-- A polynomial graph is its first term plus the graph of the remaining terms. -/
@[tmio T, simp, powerlib_foundation] theorem polyGraph_cons (t : List (ℝ × ℕ × ℕ × ℕ) × E)
    (T : List (List (ℝ × ℕ × ℕ × ℕ) × E)) (y : State 2) :
    polyGraph (t :: T) y = poly3 t.1 (y 0) (y 1) 0 • t.2 + polyGraph T y := by
  simp [polyGraph]

/-- The derivative of a polynomial graph: `DH(y) v = Σⱼ dpoly3 Lⱼ y₀ y₁ 0 v₀ v₁ 0 • wⱼ`. -/
@[tmio T, powerlib_foundation] theorem hasFDerivAt_polyGraph
    (T : List (List (ℝ × ℕ × ℕ × ℕ) × E)) (y : State 2) :
    ∃ D : State 2 →L[ℝ] E, HasFDerivAt (polyGraph T) D y ∧
      ∀ v, D v = (T.map fun t => dpoly3 t.1 (y 0) (y 1) 0 (v 0) (v 1) 0 • t.2).sum := by
  induction T with
  | nil =>
    refine ⟨0, ?_, fun v => by simp⟩
    rw [show polyGraph ([] : List (List (ℝ × ℕ × ℕ × ℕ) × E)) = fun _ => 0 from rfl]
    exact hasFDerivAt_const 0 y
  | cons t T ih =>
    obtain ⟨D₁, h₁, hv₁⟩ := hasFDerivAt_poly3_smul t.1 t.2 y
    obtain ⟨D₂, h₂, hv₂⟩ := ih
    refine ⟨D₁ + D₂, ?_, fun v => by simp [hv₁, hv₂]⟩
    have e : polyGraph (t :: T) = fun z => poly3 t.1 (z 0) (z 1) 0 • t.2 + polyGraph T z := by
      funext z; simp
    rw [e]
    exact h₁.add h₂

/-- A polynomial graph of chart coordinates is `C¹`. -/
@[tmio T, powerlib_foundation] theorem contDiff_polyGraph_comp
    (T : List (List (ℝ × ℕ × ℕ × ℕ) × E)) (π : F →L[ℝ] State 2) :
    ContDiff ℝ 1 (fun x => polyGraph T (π x)) := by
  induction T with
  | nil => simpa using contDiff_const (c := (0 : E))
  | cons t T ih =>
    simp only [polyGraph_cons]
    exact (contDiff_poly3_smul_comp t.1 π t.2).add ih

/-- A polynomial graph whose terms have weight at least `k` is `O(‖y‖^k)` at `0`
(`isBigO_poly3_two`). -/
@[tmio T, powerlib_foundation] theorem isBigO_polyGraph (T : List (List (ℝ × ℕ × ℕ × ℕ) × E))
    {k : ℕ} (hT : ∀ t ∈ T, ∀ c ∈ t.1, k ≤ c.2.1 + c.2.2.1 + 2 * c.2.2.2) :
    polyGraph T =O[𝓝 0] fun y => ‖y‖ ^ k := by
  induction T with
  | nil => exact (isBigO_zero _ _).congr_left fun y => rfl
  | cons t T ih =>
    have h1 : (fun y : State 2 => poly3 t.1 (y 0) (y 1) 0 • t.2) =O[𝓝 0] fun y => ‖y‖ ^ k :=
      (IsBigO.of_bound ‖t.2‖ (Eventually.of_forall fun y => by
        rw [norm_smul, mul_comm])).trans (isBigO_poly3_two t.1 (hT t (by simp)))
    exact (h1.add (ih fun t' ht' => hT t' (by simp [ht']))).congr_left fun y => by simp

/-- A polynomial graph whose terms have weight at least two vanishes at `0` with derivative `0`. -/
@[tmio T, powerlib_foundation] theorem polyGraph_zero (T : List (List (ℝ × ℕ × ℕ × ℕ) × E))
    (hT : ∀ t ∈ T, ∀ c ∈ t.1, 2 ≤ c.2.1 + c.2.2.1 + 2 * c.2.2.2) :
    polyGraph T 0 = 0 ∧ HasFDerivAt (polyGraph T) (0 : State 2 →L[ℝ] E) 0 := by
  have h' : polyGraph T =O[𝓝 0] fun y => ‖y - 0‖ ^ 2 := by simpa using isBigO_polyGraph T hT
  exact ⟨h'.eq_zero_of_norm_pow two_ne_zero, h'.hasFDerivAt one_lt_two⟩

/-- A linear map vanishing on the vectors `wⱼ` vanishes on the polynomial graph. -/
@[tmio T, powerlib_foundation] theorem map_polyGraph (T : List (List (ℝ × ℕ × ℕ × ℕ) × E))
    (π : E →L[ℝ] F) (hT : ∀ t ∈ T, π t.2 = 0) (y : State 2) : π (polyGraph T y) = 0 := by
  induction T with
  | nil => simp [polyGraph]
  | cons t T ih =>
    rw [polyGraph_cons, map_add, map_smul, hT t (by simp), smul_zero, zero_add,
      ih fun t' ht' => hT t' (by simp [ht'])]

/-- **A polynomial graph over a chart is a candidate centre manifold**: if every term of `T` has
weight at least two and `P (R wⱼ) = 0`, then `φ x = R H(π x)` (`H = polyGraph T`, `R` linear) is
`C¹`, `φ(0) = 0`, `Dφ(0) = 0` and `P φ = 0`. -/
@[tmio T, powerlib_foundation] theorem polyGraph_data (T : List (List (ℝ × ℕ × ℕ × ℕ) × E))
    (hT : ∀ t ∈ T, ∀ c ∈ t.1, 2 ≤ c.2.1 + c.2.2.1 + 2 * c.2.2.2) (R : E →L[ℝ] E)
    (π : E →L[ℝ] State 2) (P : E →L[ℝ] E) (hP : ∀ t ∈ T, P (R t.2) = 0) {φ : E → E}
    (hφ : ∀ x, φ x = R (polyGraph T (π x))) :
    ContDiffAt ℝ 1 φ 0 ∧ φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧ ∀ x, P (φ x) = 0 := by
  obtain rfl : φ = fun x => R (polyGraph T (π x)) := funext hφ
  obtain ⟨h0, hd⟩ := polyGraph_zero T hT
  refine ⟨(R.contDiff.comp (contDiff_polyGraph_comp T π)).contDiffAt, by simp [h0], ?_,
    fun x => ?_⟩
  · have h := R.hasFDerivAt.comp (0 : E) ((π.map_zero ▸ hd).comp (0 : E) π.hasFDerivAt)
    simpa using (show HasFDerivAt (fun x => R (polyGraph T (π x))) _ 0 from h).fderiv
  · rw [← ContinuousLinearMap.comp_apply]
    exact map_polyGraph T (P.comp R) (fun t ht => hP t ht) (π x)

end Graph

end Degenerate

/-! ## Candidate graphs read in a chart -/

namespace CenterManifold

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] {P : E →L[ℝ] E} {ι : F →L[ℝ] E} {π : E →L[ℝ] F}

/-- **The order of a map on `range P` read in a chart.** If `G(ι y) = O(‖y‖^k)` at `0`, then
`G(u) = O(‖u‖^k)` as `u → 0` in `range P`. -/
@[tmio T, powerlib_foundation] theorem IsChart.isOrder_of_isBigO (hc : IsChart P ι π) {G : E → V}
    {k : ℕ} (h : (fun y => G (ι y)) =O[𝓝 0] fun y => ‖y‖ ^ k) : IsOrder P G k := by
  rw [isOrder_natCast_iff]
  have hπ : Tendsto π (𝓝[Set.range P] 0) (𝓝 0) := by
    simpa using (π.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 := h.comp_tendsto hπ
  have h2 : (fun u : E => ‖π u‖ ^ k) =O[𝓝[Set.range P] 0] fun u => ‖u‖ ^ k := by
    refine IsBigO.of_bound (‖π‖ ^ k) (Eventually.of_forall fun u => ?_)
    simp only [norm_pow, norm_norm]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (π.le_opNorm u) k
  refine (h1.trans h2).congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [self_mem_nhdsWithin] with u hu
  obtain ⟨v, rfl⟩ := hu
  simp only [Function.comp_apply, hc.ι_π, hc.idem]

variable {A : E →L[ℝ] E} {f : E → E}

/-- **The invariance defect of `φ = H ∘ π` at a chart point**:
`Dφ(ι y)(reducedField) − normalField = DH(y)(chartField y) − normalField`. -/
@[tmio T, powerlib_foundation] theorem invarianceDefect_comp_chart (hc : IsChart P ι π)
    {H : F → E} {y : F} (hH : DifferentiableAt ℝ H y) :
    invarianceDefect A P f (fun x => H (π x)) (ι y) =
      fderiv ℝ H y (chartField A f (fun x => H (π x)) ι π y) -
        normalField A P f (fun x => H (π x)) (ι y) := by
  have hH' : DifferentiableAt ℝ H (π (ι y)) := by rwa [hc.left_inv]
  have hd : fderiv ℝ (fun x => H (π x)) (ι y) = (fderiv ℝ H (π (ι y))).comp π := by
    have h := fderiv_comp (ι y) hH' π.differentiableAt
    rwa [ContinuousLinearMap.fderiv] at h
  rw [invarianceDefect, hd, ContinuousLinearMap.comp_apply, hc.left_inv]
  congr 2
  simp only [reducedField, chartField, map_add, hc.π_proj]

end CenterManifold

end powerlib.Dynamics
