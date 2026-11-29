import theorem.Periodic.BoundaryRateCycles
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # The boundary-rate cycles: their multipliers and their solutions on `[0, ∞)`

`theorem/Periodic/BoundaryRateCycles.lean` proves, for the polynomial fields
`ż = (z₀ − z₁ − z₀ s, z₀ + z₁ − z₁ s, −a z₂ + c z₃, −a z₃)` of `ℝ⁴` (`cycleField a c`) and the
cycle `γ(t) = (cos t, sin t, 0, 0)`, that the cycle attracts at every rate `λ < a` and at the rate
`a` exactly when `c = 0`. Its Scope left two things open: the multipliers were only stated, and the
solutions were not shown to exist. This module computes the multipliers and constructs the
solutions.

* **The multipliers** (`cycleJac`, `hasFDerivAt_cycleField`, `variationalMatrix_cycleField`,
  `cycleFund`, `hasDerivAt_cycleFund`, `monodromy_cycleField`). Along `γ` the Jacobian is
  `[[−2 cos²t, −1 − sin 2t], [1 − sin 2t, −2 sin²t]] ⊕ [[−a, c], [0, −a]]`, the fundamental matrix
  `Y(t) = R(t) diag(e^{−2t}, 1) ⊕ e^{−at} [[1, ct], [0, 1]]` (`R(t)` the rotation by `t`), and the
  monodromy `M = Y(2π) = diag(e^{−4π}, 1) ⊕ e^{−2πa} [[1, 2πc], [0, 1]]` (`cycleMonodromy`).
  `χ_M = (X − e^{−4π}) (X − 1) (X − e^{−2πa})²` (`charpoly_cycleMonodromy`), the spectrum is
  `{e^{−4π}, 1, e^{−2πa}}` (`mem_spectrum_cycleMonodromy`), `1` is simple for `a > 0`
  (`multipliers_cycleMonodromy`), and `e^{−2πa}` is semisimple exactly when `c = 0`
  (`semisimple_cycleMonodromy_iff`: for `c ≠ 0`, `(M − e^{−2πa})² e₃ = 0` but
  `(M − e^{−2πa}) e₃ = 2πc e^{−2πa} e₂`), a Jordan block for `c ≠ 0`.
* **The solutions** (`radialFactor`, `hasDerivAt_radialFactor`, `cycleSolution`,
  `exists_solution_cycleField`). From every `ξ ∈ ℝ⁴` the explicit curve
  `(ρ(t) R(t) (ξ₀, ξ₁), e^{−at} (ξ₂ + c t ξ₃), e^{−at} ξ₃)`,
  `ρ(t) = (s₀ + (1 − s₀) e^{−2t})^{−1/2}`, `s₀ = ξ₀² + ξ₁²`, solves the field on `[0, ∞)`
  (`ρ̇ = ρ (1 − ρ² s₀)`, the logistic law of `s = ρ² s₀`; the denominator is positive for `t ≥ 0`).
  So the rate theorems of `theorem/Periodic/BoundaryRateCycles.lean` concern solutions that exist.
* **The theorem** `cycleField_boundaryRate`: existence, the monodromy, the multiplier bounds, and
  "the rate `a` is attained ⇔ the multipliers of modulus `e^{−2πa}` are semisimple ⇔ `c = 0`" —
  the criterion of `theorem/Periodic/AndronovWittBoundaryRate.lean` confirmed on these fields
  (which are polynomial, hence also covered by
  `AndronovWittBoundaryRateLocal.andronov_witt_boundaryRate_local`).

Scope.
* `ℝ⁴ = Fin 4 → ℝ` with the sup norm, the multipliers over `ℂ` (`Matrix.map (algebraMap ℝ ℂ)`),
  solutions on `[0, ∞)` (Mathlib `IsIntegralCurveOn`); `0 < a ≤ 2` where the multipliers are
  compared with `e^{−2πa}` or the rates are used, any `a`, `c` for the monodromy and the solutions.
* Generic mathematics; no model family.

Source: the open items of `theorem/Periodic/BoundaryRateCycles.lean` (Scope: "The multipliers
stated above are not computed here …"; "Existence of the solutions on `[0, ∞)` is not proved");
Hirsch, Smale and Devaney, *Differential Equations, Dynamical Systems, and an Introduction to
Chaos*, Ch. 8 and 10 (planar systems in polar coordinates, the logistic equation); the Jordan block
`e^{tJ} = e^{−at} [[1, ct], [0, 1]]`; Floquet theory (the monodromy `Φ(T, 0)` of the
variational equation, `theorem/Periodic/Transition.lean`).

Results.
* `contDiff_cycleField`, `cycleJac`, `hasFDerivAt_cycleField`, `variationalMatrix_cycleField`,
  `cycleFund`, `hasDerivAt_cycleFund`, `cycleMonodromy`, `monodromy_cycleField` — the monodromy.
* `isUpperTriangular_cycleMonodromy`, `charpoly_cycleMonodromy`, `mem_spectrum_cycleMonodromy`,
  `multipliers_cycleMonodromy`, `semisimple_cycleMonodromy_iff` — the multipliers.
* `radialFactor`, `radialFactor_den_pos`, `hasDerivAt_radialFactor`, `cycleSolution`,
  `exists_solution_cycleField` — the solutions.
* **The theorem** `cycleField_boundaryRate`.

Corrections.
None: the multipliers stated in `theorem/Periodic/BoundaryRateCycles.lean` (`1`, `e^{−4π}` and
`e^{−2πa}` double, a Jordan block iff `c ≠ 0`) are confirmed.

Family and connection conclusions.
None: static evidence on explicit autonomous ODEs.
-/

noncomputable section
namespace powerlib.Periodic.BoundaryRateCyclesMultipliers

open Set Matrix Function Filter Topology Polynomial
open scoped Matrix.Norms.Operator
open BoundaryRateCycles

/-! ## The variational equation along the cycle -/

@[tmio T, powerlib_foundation] theorem contDiff_cycleField (a c : ℝ) :
    ContDiff ℝ 1 (cycleField a c) := by
  have h0 : ContDiff ℝ 1 fun z : Fin 4 → ℝ => z 0 := contDiff_apply ℝ ℝ 0
  have h1 : ContDiff ℝ 1 fun z : Fin 4 → ℝ => z 1 := contDiff_apply ℝ ℝ 1
  have h2 : ContDiff ℝ 1 fun z : Fin 4 → ℝ => z 2 := contDiff_apply ℝ ℝ 2
  have h3 : ContDiff ℝ 1 fun z : Fin 4 → ℝ => z 3 := contDiff_apply ℝ ℝ 3
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (h0.sub h1).sub (h0.mul ((h0.pow 2).add (h1.pow 2)))
  · exact (h0.add h1).sub (h1.mul ((h0.pow 2).add (h1.pow 2)))
  · exact (contDiff_const.mul h2).add (contDiff_const.mul h3)
  · exact contDiff_const.mul h3

/-- The Jacobian of `cycleField a c` along the cycle `γ(t) = (cos t, sin t, 0, 0)`. -/
def cycleJac (a c t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-2 * Real.cos t ^ 2, -1 - 2 * Real.cos t * Real.sin t, 0, 0;
    1 - 2 * Real.cos t * Real.sin t, -2 * Real.sin t ^ 2, 0, 0; 0, 0, -a, c; 0, 0, 0, -a]

@[tmio T, powerlib_foundation] theorem hasFDerivAt_cycleField (a c t : ℝ) :
    HasFDerivAt (cycleField a c) (Matrix.toLin' (cycleJac a c t)).toContinuousLinearMap
      (cycle t) := by
  have p0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) (cycle t)
  have p1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) (cycle t)
  have p2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) (cycle t)
  have p3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) (cycle t)
  refine hasFDerivAt_pi'.2 fun i => ?_
  fin_cases i
  · have h := (p0.sub p1).sub (p0.mul ((p0.pow 2).add (p1.pow 2)))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [cycleJac, cycle, dotProduct, Fin.sum_univ_four]
    ring
  · have h := (p0.add p1).sub (p1.mul ((p0.pow 2).add (p1.pow 2)))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [cycleJac, cycle, dotProduct, Fin.sum_univ_four]
    ring
  · have h := (p2.const_mul (-a)).add (p3.const_mul c)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [cycleJac, dotProduct, Fin.sum_univ_four]
  · have h := p3.const_mul (-a)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [cycleJac, dotProduct, Fin.sum_univ_four]

@[tmio T, powerlib_foundation] theorem variationalMatrix_cycleField (a c t : ℝ) :
    variationalMatrix (cycleField a c) cycle t = cycleJac a c t := by
  rw [variationalMatrix, (hasFDerivAt_cycleField a c t).fderiv]
  exact LinearMap.toMatrix'_toLin' _

/-- The fundamental matrix `Y(t) = R(t) diag(e^{−2t}, 1) ⊕ e^{−at} [[1, ct], [0, 1]]`. -/
def cycleFund (a c t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.exp (-(2 * t)) * Real.cos t, -Real.sin t, 0, 0;
    Real.exp (-(2 * t)) * Real.sin t, Real.cos t, 0, 0;
    0, 0, Real.exp (-(a * t)), c * t * Real.exp (-(a * t)); 0, 0, 0, Real.exp (-(a * t))]

@[tmio T, powerlib_foundation] theorem hasDerivAt_cycleFund (a c t : ℝ) :
    HasDerivAt (cycleFund a c) (cycleJac a c t * cycleFund a c t) t := by
  have hE : ∀ b : ℝ, HasDerivAt (fun s => Real.exp (-(b * s))) (-b * Real.exp (-(b * t))) t :=
    fun b => (((hasDerivAt_id' t).const_mul b).neg.exp).congr_deriv (by simp; ring)
  have h1 := Real.cos_sq_add_sin_sq t
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [cycleFund, cycleJac, Matrix.mul_apply, Fin.sum_univ_four]
  · refine ((hE 2).mul (Real.hasDerivAt_cos t)).congr_deriv ?_
    linear_combination (2 * Real.exp (-(2 * t)) * Real.cos t) * h1
  · refine (Real.hasDerivAt_sin t).neg.congr_deriv ?_
    ring
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t 0
  · refine ((hE 2).mul (Real.hasDerivAt_sin t)).congr_deriv ?_
    linear_combination (2 * Real.exp (-(2 * t)) * Real.sin t) * h1
  · refine (Real.hasDerivAt_cos t).congr_deriv ?_
    ring
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t 0
  · exact (hE a).congr_deriv (by ring)
  · refine (((hasDerivAt_id' t).const_mul c).mul (hE a)).congr_deriv ?_
    ring
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t 0
  · exact (hE a).congr_deriv (by ring)

/-- The monodromy matrix `diag(e^{−4π}, 1) ⊕ e^{−2πa} [[1, 2πc], [0, 1]]`. -/
def cycleMonodromy (a c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.exp (-(2 * (2 * Real.pi))), 0, 0, 0; 0, 1, 0, 0;
    0, 0, Real.exp (-(a * (2 * Real.pi))), c * (2 * Real.pi) * Real.exp (-(a * (2 * Real.pi)));
    0, 0, 0, Real.exp (-(a * (2 * Real.pi)))]

/-- **The monodromy of the cycle.** `M = Y(2π) = diag(e^{−4π}, 1) ⊕ e^{−2πa} [[1, 2πc], [0, 1]]`. -/
@[tmio T, powerlib_foundation] theorem monodromy_cycleField (a c : ℝ) :
    monodromy (variationalMatrix (cycleField a c) cycle) (2 * Real.pi) 0 = cycleMonodromy a c := by
  have hA : variationalMatrix (cycleField a c) cycle = cycleJac a c :=
    funext fun t => variationalMatrix_cycleField a c t
  have hAc : Continuous (cycleJac a c) := by
    rw [← hA]
    exact variationalMatrix_continuous (contDiff_cycleField a c)
      (continuous_iff_continuousAt.2 fun t => (hasDerivAt_cycle a c t).continuousAt)
  have hAp : Periodic (cycleJac a c) (2 * Real.pi) := by
    rw [← hA]; exact variationalMatrix_periodic cycle_periodic
  obtain ⟨M, hM⟩ := exists_bound_of_periodic hAc hAp (by positivity)
  have hY : IsIntegralCurveOn (cycleFund a c) (matField (cycleJac a c)) (Ici 0) :=
    fun t _ => (hasDerivAt_cycleFund a c t).hasDerivWithinAt
  have h := transition_unique hAc hM hY (2 * Real.pi) (by positivity)
  have h0 : cycleFund a c 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cycleFund]
  rw [h0, mul_one] at h
  rw [hA, monodromy, zero_add, ← h]
  ext i j; fin_cases i <;> fin_cases j <;> simp [cycleFund, cycleMonodromy]

/-! ## The multipliers -/

@[tmio T, powerlib_foundation] theorem isUpperTriangular_cycleMonodromy (a c : ℝ) :
    ((cycleMonodromy a c).map (algebraMap ℝ ℂ)).IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [cycleMonodromy] at hij ⊢

/-- **The characteristic polynomial.** `χ_M = (X − e^{−4π}) (X − 1) (X − e^{−2πa})²`. -/
@[tmio T, powerlib_foundation] theorem charpoly_cycleMonodromy (a c : ℝ) :
    (cycleMonodromy a c).charpoly = (X - C (Real.exp (-(2 * (2 * Real.pi))))) * (X - C 1) *
      (X - C (Real.exp (-(a * (2 * Real.pi))))) * (X - C (Real.exp (-(a * (2 * Real.pi))))) := by
  have hU : (cycleMonodromy a c).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [cycleMonodromy] at hij ⊢
  rw [charpoly_of_isUpperTriangular _ hU, Fin.prod_univ_four]
  simp [cycleMonodromy]

/-- **The spectrum of the complexified monodromy**: `{e^{−4π}, 1, e^{−2πa}}`. -/
@[tmio T, powerlib_foundation] theorem mem_spectrum_cycleMonodromy (a c : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((cycleMonodromy a c).map (algebraMap ℝ ℂ)) ↔
      μ = (Real.exp (-(2 * (2 * Real.pi))) : ℂ) ∨ μ = 1 ∨
        μ = (Real.exp (-(a * (2 * Real.pi))) : ℂ) := by
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_of_isUpperTriangular _
    (isUpperTriangular_cycleMonodromy a c), Fin.prod_univ_four]
  simp only [IsRoot, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
  simp [cycleMonodromy]
  tauto

/-- **The trivial multiplier is simple and the others have modulus `≤ e^{−2πa}`** (`0 < a ≤ 2`). -/
@[tmio T, powerlib_foundation] theorem multipliers_cycleMonodromy {a : ℝ} (ha0 : 0 < a)
    (ha2 : a ≤ 2) (c : ℝ) :
    (cycleMonodromy a c).charpoly.rootMultiplicity 1 = 1 ∧
      ∀ μ ∈ spectrum ℂ ((cycleMonodromy a c).map (algebraMap ℝ ℂ)), μ ≠ 1 →
        ‖μ‖ ≤ Real.exp (-(a * (2 * Real.pi))) := by
  have hπ := Real.pi_pos
  have he1 : Real.exp (-(2 * (2 * Real.pi))) ≠ 1 := by
    rw [Ne, Real.exp_eq_one_iff]; nlinarith
  have he2 : Real.exp (-(a * (2 * Real.pi))) ≠ 1 := by
    rw [Ne, Real.exp_eq_one_iff]; nlinarith
  refine ⟨?_, fun μ hμ hμ1 => ?_⟩
  · classical
    have hne : ∀ y : ℝ, (X - C y) ≠ 0 := fun y => X_sub_C_ne_zero y
    rw [charpoly_cycleMonodromy, rootMultiplicity_mul
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)) (hne _)),
      rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)),
      rootMultiplicity_mul (mul_ne_zero (hne _) (hne _))]
    simp only [rootMultiplicity_X_sub_C]
    simp [he1.symm, he2.symm]
  · rcases (mem_spectrum_cycleMonodromy a c μ).1 hμ with rfl | rfl | rfl
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by nlinarith)
    · exact absurd rfl hμ1
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- **A Jordan block exactly for `c ≠ 0`.** For `0 < a ≤ 2` every multiplier of modulus `e^{−2πa}`
is semisimple, `ker (M − μ)² = ker (M − μ)` over `ℂ`, exactly when `c = 0`; for `c ≠ 0` the vector
`e₃` has `(M − e^{−2πa})² e₃ = 0` and `(M − e^{−2πa}) e₃ = 2πc e^{−2πa} e₂ ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem semisimple_cycleMonodromy_iff (a c : ℝ) :
    (∀ μ ∈ spectrum ℂ ((cycleMonodromy a c).map (algebraMap ℝ ℂ)),
      ‖μ‖ = Real.exp (-(a * (2 * Real.pi))) → ∀ v : Fin 4 → ℂ,
        ((cycleMonodromy a c).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
        ((cycleMonodromy a c).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0) ↔ c = 0 := by
  have hπ := Real.pi_pos
  set E := Real.exp (-(a * (2 * Real.pi))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  constructor
  · intro h
    by_contra hc
    have hEmem : (E : ℂ) ∈ spectrum ℂ ((cycleMonodromy a c).map (algebraMap ℝ ℂ)) :=
      (mem_spectrum_cycleMonodromy a c _).2 (Or.inr (Or.inr rfl))
    have hnorm : ‖(E : ℂ)‖ = E := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE0]
    set N := (cycleMonodromy a c).map (algebraMap ℝ ℂ) - (E : ℂ) • 1 with hN
    have h1 : N *ᵥ Pi.single 3 1 = ![0, 0, ((c * (2 * Real.pi) * E : ℝ) : ℂ), 0] := by
      funext i
      fin_cases i <;> simp [hN, cycleMonodromy, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.sub_apply, Matrix.one_apply, hE]
    have h2 : N *ᵥ ![0, 0, ((c * (2 * Real.pi) * E : ℝ) : ℂ), 0] = 0 := by
      funext i
      fin_cases i <;> simp [hN, cycleMonodromy, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.sub_apply, Matrix.one_apply, hE]
    have h3 := h (E : ℂ) hEmem hnorm (Pi.single 3 1) (by
      rw [← hN, pow_two, ← Matrix.mulVec_mulVec, h1, h2])
    rw [← hN, h1] at h3
    have h4 := congrFun h3 2
    simp only [Matrix.cons_val, Pi.zero_apply, Complex.ofReal_eq_zero] at h4
    have : c * (2 * Real.pi) * E ≠ 0 := by positivity
    exact this h4
  · rintro rfl μ _ _ v hv
    have hdiag : (cycleMonodromy a 0).map (algebraMap ℝ ℂ) - μ • 1 =
        diagonal ![(Real.exp (-(2 * (2 * Real.pi))) : ℂ) - μ, 1 - μ, (E : ℂ) - μ, (E : ℂ) - μ] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [cycleMonodromy, Matrix.sub_apply, hE]
    rw [hdiag] at hv ⊢
    rw [diagonal_pow] at hv
    funext i
    have hi := congrFun hv i
    rw [mulVec_diagonal] at hi ⊢
    simp only [Pi.pow_apply, Pi.zero_apply] at hi ⊢
    rcases mul_eq_zero.1 hi with h1 | h1
    · rw [pow_eq_zero_iff two_ne_zero] at h1; rw [h1, zero_mul]
    · rw [h1, mul_zero]

/-! ## Existence of the solutions on `[0, ∞)` -/

/-- The radial factor `ρ(t) = (s₀ + (1 − s₀) e^{−2t})^{−1/2}` of the solution from a point with
`z₀² + z₁² = s₀`. -/
def radialFactor (s₀ t : ℝ) : ℝ := (Real.sqrt (s₀ + (1 - s₀) * Real.exp (-(2 * t))))⁻¹

@[tmio T, powerlib_foundation] theorem radialFactor_den_pos {s₀ t : ℝ} (hs : 0 ≤ s₀)
    (ht : 0 ≤ t) : 0 < s₀ + (1 - s₀) * Real.exp (-(2 * t)) := by
  have he0 := Real.exp_pos (-(2 * t))
  have he1 : Real.exp (-(2 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith

/-- `ρ̇ = ρ (1 − ρ² s₀)`, so `w(t) = ρ(t) R(t) (z₀, z₁)` solves `ẇ = (1 + J) w − |w|² w`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_radialFactor {s₀ t : ℝ} (hs : 0 ≤ s₀)
    (ht : 0 ≤ t) :
    HasDerivAt (radialFactor s₀) (radialFactor s₀ t * (1 - radialFactor s₀ t ^ 2 * s₀)) t := by
  set D := s₀ + (1 - s₀) * Real.exp (-(2 * t)) with hD
  have hD0 : 0 < D := radialFactor_den_pos hs ht
  have hDd : HasDerivAt (fun r => s₀ + (1 - s₀) * Real.exp (-(2 * r)))
      ((1 - s₀) * (-2 * Real.exp (-(2 * t)))) t :=
    ((((hasDerivAt_id' t).const_mul 2).neg.exp).congr_deriv (by simp; ring)).const_mul (1 - s₀)
      |>.const_add s₀
  have hsq := hDd.sqrt hD0.ne'
  have hr0 : 0 < Real.sqrt D := Real.sqrt_pos.2 hD0
  have hinv := hsq.inv hr0.ne'
  refine hinv.congr_deriv ?_
  have hr2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0.le
  simp only [radialFactor, ← hD]
  field_simp
  linear_combination (-1 : ℝ) * hr2 + (-1 : ℝ) * hD

/-- The explicit solution from `ξ`: `ρ(t) R(t) (ξ₀, ξ₁)` on the plane and
`e^{−at} (ξ₂ + c t ξ₃, ξ₃)` on the linear block. -/
def cycleSolution (a c : ℝ) (ξ : Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  ![radialFactor (ξ 0 ^ 2 + ξ 1 ^ 2) t * (ξ 0 * Real.cos t - ξ 1 * Real.sin t),
    radialFactor (ξ 0 ^ 2 + ξ 1 ^ 2) t * (ξ 0 * Real.sin t + ξ 1 * Real.cos t),
    Real.exp (-(a * t)) * (ξ 2 + c * t * ξ 3), Real.exp (-(a * t)) * ξ 3]

/-- **Every point starts a solution on `[0, ∞)`.** The explicit solution `cycleSolution` of
`cycleField a c` exists for all `t ≥ 0` from every initial point (the planar part follows the
logistic law `s(t) = s₀/(s₀ + (1 − s₀) e^{−2t})` and turns with unit speed). -/
@[tmio T, powerlib_foundation] theorem exists_solution_cycleField (a c : ℝ) (ξ : Fin 4 → ℝ) :
    ∃ x : ℝ → Fin 4 → ℝ, x 0 = ξ ∧ IsIntegralCurveOn x (fun _ => cycleField a c) (Ici 0) := by
  set s₀ := ξ 0 ^ 2 + ξ 1 ^ 2 with hs₀
  have hs : 0 ≤ s₀ := by positivity
  refine ⟨cycleSolution a c ξ, ?_, fun t ht => ?_⟩
  · have hρ0 : radialFactor s₀ 0 = 1 := by simp [radialFactor]
    funext i
    fin_cases i <;> simp [cycleSolution, ← hs₀, hρ0]
  · have ht0 : 0 ≤ t := ht
    have hρ := hasDerivAt_radialFactor hs ht0
    have hE : HasDerivAt (fun s => Real.exp (-(a * s))) (-a * Real.exp (-(a * t))) t :=
      (((hasDerivAt_id' t).const_mul a).neg.exp).congr_deriv (by simp; ring)
    have h1 := Real.cos_sq_add_sin_sq t
    refine HasDerivAt.hasDerivWithinAt (hasDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · simp only [cycleSolution, cycleField, Fin.zero_eta, Matrix.cons_val_zero,
        Matrix.cons_val_one, ← hs₀]
      have h := hρ.mul (((hasDerivAt_const t (ξ 0)).mul (Real.hasDerivAt_cos t)).sub
        ((hasDerivAt_const t (ξ 1)).mul (Real.hasDerivAt_sin t)))
      refine h.congr_deriv ?_
      simp only [Pi.mul_apply, Pi.sub_apply]
      linear_combination (radialFactor s₀ t ^ 3 * (ξ 0 * Real.cos t - ξ 1 * Real.sin t) *
        (ξ 0 ^ 2 + ξ 1 ^ 2)) * h1 +
        (-(radialFactor s₀ t ^ 3 * (ξ 0 * Real.cos t - ξ 1 * Real.sin t))) * hs₀
    · simp only [cycleSolution, cycleField, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, ← hs₀]
      have h := hρ.mul (((hasDerivAt_const t (ξ 0)).mul (Real.hasDerivAt_sin t)).add
        ((hasDerivAt_const t (ξ 1)).mul (Real.hasDerivAt_cos t)))
      refine h.congr_deriv ?_
      simp only [Pi.mul_apply, Pi.add_apply]
      linear_combination (radialFactor s₀ t ^ 3 * (ξ 0 * Real.sin t + ξ 1 * Real.cos t) *
        (ξ 0 ^ 2 + ξ 1 ^ 2)) * h1 +
        (-(radialFactor s₀ t ^ 3 * (ξ 0 * Real.sin t + ξ 1 * Real.cos t))) * hs₀
    · simp only [cycleSolution, cycleField]
      simp
      have h := hE.mul ((hasDerivAt_const t (ξ 2)).add
        (((hasDerivAt_id' t).const_mul c).mul (hasDerivAt_const t (ξ 3))))
      refine h.congr_deriv ?_
      simp only [Pi.mul_apply, Pi.add_apply]
      ring
    · simp [cycleSolution, cycleField]
      exact (hE.mul (hasDerivAt_const t (ξ 3))).congr_deriv (by ring)

/-! ## The theorem -/

/-- **The boundary-rate cycles, with their multipliers and their solutions.** For `0 < a ≤ 2` and
every `c`: every point of `ℝ⁴` starts a solution of `cycleField a c` on `[0, ∞)`
(`exists_solution_cycleField`, so the rate theorems of `theorem/Periodic/BoundaryRateCycles.lean`
are about actual solutions); the monodromy of the cycle is
`diag(e^{−4π}, 1) ⊕ e^{−2πa} [[1, 2πc], [0, 1]]`, its trivial multiplier is simple and the others
have modulus `≤ e^{−2πa}`; and the cycle attracts at the rate `a` (in orbital distance, from a
ball about `γ(0)`) exactly when the multipliers of modulus `e^{−2πa}` are semisimple, exactly when
`c = 0`: the criterion of `AndronovWittBoundaryRate.andronov_witt_boundaryRate`, here for a
polynomial field, read off the explicit multipliers. -/
@[tmio T, powerlib_foundation] theorem cycleField_boundaryRate {a : ℝ} (ha0 : 0 < a)
    (ha2 : a ≤ 2) (c : ℝ) :
    (∀ ξ : Fin 4 → ℝ, ∃ x : ℝ → Fin 4 → ℝ, x 0 = ξ ∧
      IsIntegralCurveOn x (fun _ => cycleField a c) (Ici 0)) ∧
    monodromy (variationalMatrix (cycleField a c) cycle) (2 * Real.pi) 0 = cycleMonodromy a c ∧
    (cycleMonodromy a c).charpoly.rootMultiplicity 1 = 1 ∧
    (∀ μ ∈ spectrum ℂ ((cycleMonodromy a c).map (algebraMap ℝ ℂ)), μ ≠ 1 →
      ‖μ‖ ≤ Real.exp (-(a * (2 * Real.pi)))) ∧
    ((∃ δ C : ℝ, 0 < δ ∧ ∀ x : ℝ → Fin 4 → ℝ,
      IsIntegralCurveOn x (fun _ => cycleField a c) (Ici 0) → ‖x 0 - cycle 0‖ < δ →
        ∀ t, 0 ≤ t → Metric.infDist (x t) (range cycle) ≤
          C * Real.exp (-(a * t)) * ‖x 0 - cycle 0‖) ↔
      ∀ μ ∈ spectrum ℂ ((cycleMonodromy a c).map (algebraMap ℝ ℂ)),
        ‖μ‖ = Real.exp (-(a * (2 * Real.pi))) → ∀ v : Fin 4 → ℂ,
          ((cycleMonodromy a c).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
          ((cycleMonodromy a c).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0) ∧
    ((∀ μ ∈ spectrum ℂ ((cycleMonodromy a c).map (algebraMap ℝ ℂ)),
        ‖μ‖ = Real.exp (-(a * (2 * Real.pi))) → ∀ v : Fin 4 → ℂ,
          ((cycleMonodromy a c).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
          ((cycleMonodromy a c).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0) ↔ c = 0) := by
  obtain ⟨h1, hle⟩ := multipliers_cycleMonodromy ha0 ha2 c
  refine ⟨exists_solution_cycleField a c, monodromy_cycleField a c, h1, hle, ?_,
    semisimple_cycleMonodromy_iff a c⟩
  rw [semisimple_cycleMonodromy_iff]
  constructor
  · intro h
    by_contra hc
    exact not_rate_cycleField hc h
  · rintro rfl
    obtain ⟨δ, C, hδ, -, h⟩ := semisimple_boundaryRate ha2
    refine ⟨δ, C, hδ, fun x hx hx0 t ht => ?_⟩
    obtain ⟨θ, hθ⟩ := h x hx hx0
    calc Metric.infDist (x t) (range cycle) ≤ dist (x t) (cycle (t + θ)) :=
          Metric.infDist_le_dist_of_mem (mem_range_self _)
      _ = ‖x t - cycle (t + θ)‖ := dist_eq_norm _ _
      _ ≤ _ := hθ t ht

end powerlib.Periodic.BoundaryRateCyclesMultipliers
