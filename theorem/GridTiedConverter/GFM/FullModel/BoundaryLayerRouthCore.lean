import theorem.GridTiedConverter.GFM.FullModel.BoundaryLayer
import theorem.Criteria.Bilharz

/-! # The 13-state grid-forming converter: the boundary layer decided symbolically

Model boundary.
The ten-state fast block `fastBlock δ` of
`theorem/GridTiedConverter/GFM/FullModel/BoundaryLayer.lean` (filter current, capacitor voltage,
line current, current- and voltage-loop integrators, dq, linearized in the fast states; the
real form of the complex `5 × 5` matrix `fastMatrix δ`). Continuous time, constant matrices.
Every parameter value with `L_f, C_f, L_g ≠ 0`: any feed-forward `k_ff`, decoupling `k_dv`,
virtual impedance `Z_v = R_v + jX_v`, any signs of the gains and resistances. The normalized
parameters are `k_p = K_pc/L_f`, `k_i = K_ic/L_f`, `ρ = R_f/L_f` (current loop), `r = R_g/L_g`,
`w = ω₀`, `c = 1/(C_f L_g)` (filter and line), `P = K_pv/C_f`, `e = 1 − k_dv`, `q = K_iv/C_f`
(voltage loop), `κ = (1 − k_ff)/(C_f L_g)`, `r_v = R_v/L_g`, `x_v = X_v/L_g`. Excluded: the
expansion of `Δ₆, Δ₈, Δ₁₀` for the general design (below; the ideal design and the pole–zero
sub-family are expanded in the modules named there), and everything excluded by the full-order
model.

Source: GFM counterpart study, full-order model note (t5: "fast block Hurwitz only numerically");
the complex Routh–Hurwitz criterion of H. Bilharz, *Z. Angew. Math. Mech.* 24 (1944), in
determinant form (`theorem/Criteria/Bilharz.lean`), the Routh table of `χ χ̄`
(`theorem/Criteria/RouthTable.lean`, `theorem/Criteria/RouthComplex.lean`). The characteristic
polynomial, its normalized coefficients and the factorizations below were derived by exact
computer algebra (symbolic determinant, fraction-free elimination over `ℤ[parameters]`,
factorization; discovery evidence) and are checked here by `ring`.

Results.
* **The characteristic polynomial for symbolic parameters** (`Params.charDet_fastMatrix`):
  `det(s − fastMatrix 0) = s⁵ + a₄ s⁴ + … + a₀ = (k_p s + k_i) χ_v(s) +
  s²(s + ρ)((s + jω₀)(s + Z_g/L_g) + 1/(C_f L_g))`, `χ_v` the voltage-level cubic
  (`Params.det_voltageMatrix`), with the coefficients `Params.fastCoeff`; in the normalized
  parameters `Params.fastCoeff_eq` (`FastLevel.coeffs`, explicit polynomial real and imaginary
  parts).
* **Exact decision for every parameter value**: `Params.spectrallyStable_fastBlock_iff_fastDelta`,
  the boundary layer is spectrally stable at an angle iff its five Bilharz determinants
  `Params.fastDelta k` (`Criteria.quinticBilharz2 … 10` of the coefficients) are positive;
  explicitly `Params.fastDelta_zero` (`Δ₂ = (K_pc + R_f)/L_f + R_g/L_g`), `Params.fastDelta_one`
  (`Δ₄ = FastLevel.delta4`, 42 terms) and
  `Params.spectrallyStable_fastBlock_iff_explicit`. The remaining three are explicit
  polynomials of the ten coefficient parts (`Criteria.BilharzPoly.quintic6`, `quintic8`,
  `quintic10`: 28, 181 and 549 terms); expanded in the normalized parameters they are irreducible
  over `ℚ` with 1256 terms (`Δ₆`, general design; not expanded here). In the ideal design
  `k_ff = k_dv = 1`, `Z_v = 0` they are the explicit polynomials of 398, 2922 and `k_i q` times
  7215 terms, kernel-checked by the reflective identity check of
  `theorem/Dynamics/PolyIdentity.lean`: `Params.fastDelta_two_ideal`,
  `Params.fastDelta_three_ideal`, `Params.spectrallyStable_fastBlock_iff_ideal`
  (`theorem/GridTiedConverter/GFM/FullModel/BoundaryLayerIdeal.lean`) and
  `Params.fastDelta_four_ideal`, `Params.spectrallyStable_fastBlock_iff_ideal_explicit`
  (`theorem/GridTiedConverter/GFM/FullModel/BoundaryLayerIdealDelta10.lean`); none of them has a
  sign law of its own (143, 1285 and 3277 negative coefficients). On the pole–zero sub-family
  `K_ic/K_pc = R_f/L_f` (every design) the characteristic polynomial factors through `s + R_f/L_f`
  and the decision is that of a quartic with determinants of 2, 17, `k_p` times 302 and `k_p² q`
  times 2619 terms; in the ideal design `Δ₄ = (k_p + r) G` with the explicit bound `G > 0` on the
  voltage-loop integral gain (`Params.spectrallyStable_fastBlock_iff_pz`,
  `Params.spectrallyStable_fastBlock_iff_pz_explicit`,
  `Params.spectrallyStable_fastBlock_iff_pz_ideal`,
  `theorem/GridTiedConverter/GFM/FullModel/BoundaryLayerPoleZero.lean`).
  Computer algebra (not formalized) shows the time-scale structure in the
  ideal design: with the current loop of `currentScaled (1/t)` the leading coefficients in `t` of
  `Δ₂, Δ₄` are `k_p + ρ` and `k_i (k_p + ρ)²`, and that of `Δ_{2k+4}` is `(k_p + ρ)² k_i^{2k+1}`
  times the voltage-level determinant `Δ_{2k}` — the exact form of
  `Params.exists_muStar_spectrallyStable_fastBlock`.
* The voltage level in normalized parameters (`VoltageLevel.delta4`, `VoltageLevel.lineTerm`,
  `VoltageLevel.cross`, `VoltageLevel.third`): `Params.voltage_routh_eq`, the second Routh–Hurwitz
  condition is `VoltageLevel.delta4` (21 terms) and the third `complexCubicDet a₂ a₁ a₀ = q (Δ₄ L +
  q ((P − r_v)² (r + r_v) q − G))` with `L = P|z_t|² + e w (r x_v − r_v w) + κ (r + r_v)`
  (`z_t = r + r_v + j(w + x_v)`) and `G` (42 terms);
  `Params.spectrallyStable_voltageMatrix_iff_normalized`.
* The decision at fixed gains through the Routh table of `χ χ̄`: `Params.charpoly_fastBlock`,
  `Params.spectrallyStable_fastBlock_iff_routhColumn_of_det`.
* Checks, read from the symbolic decision: `blWitness_fastDelta` (`Δ₂ = 21/10`, `Δ₄ = −2257/1000`
  at the witness of `BoundaryLayer.lean`, in agreement with its eigenvalue `1 + 3j`).
* **The exact stability threshold of the witness family** `blWitness.currentScaled μ`
  (`blWitness_currentScaled_threshold`): there is `μ_c ∈ (100/581, 5/29)` with
  `blThresholdPoly (1/μ_c) = 0` (an explicit integer polynomial of degree 11, `μ_c ≈ 0.172306`)
  such that for every `μ > 0` the boundary layer is stable iff `μ < μ_c`. Proof: with `t = 1/μ`
  the five determinants are explicit polynomials of `t` (`(11t + 10)/10`, `R₄/1000`,
  `t R₆/450000`, `t² R₈/12656250`, `128 t⁵ R/31640625`), signed on intervals with rational
  endpoints by exact certificates: Bernstein coefficients on `(0, 1/5]`, `[1/5, 99/40]`,
  `[99/40, 19/4]`, `[19/4, 107/20]`, Taylor coefficients on `[29/5, ∞)`, and the monotonicity
  of `R` on `[107/20, ∞)` (a divided difference with positive coefficients); the root by the
  intermediate value theorem. Its instance `blWitness_currentScaled_spectrallyStable`
  (`μ = 1/10 < μ_c`).
-/

noncomputable section
namespace powerlib.GFM.FullModel
open Complex Polynomial
open scoped ComplexConjugate
open powerlib.SingularPerturbation (realify)

namespace Params

variable (p : Params)

/-- The characteristic polynomial of the fast block is `χ χ̄`, `χ` that of the complex fast
matrix (`Criteria.charpoly_realify`). -/
@[tmio M, powerlib_domain] theorem charpoly_fastBlock (δ : ℝ) :
    (p.fastBlock δ).charpoly.map (algebraMap ℝ ℂ) =
      (p.fastMatrix δ).charpoly * (p.fastMatrix δ).charpoly.map (starRingEnd ℂ) := by
  rw [fastBlock_eq_realify]
  exact Criteria.charpoly_realify _

/-- The decision through a rational coefficient list of `det(s − M) · conj det(s̄ − M)`,
`M = fastMatrix 0`. -/
@[tmio M, powerlib_domain] theorem spectrallyStable_fastBlock_iff_routhColumn_of_det (δ : ℝ)
    {a : ℚ} (ha : 0 < a) (l : List ℚ)
    (h : ∀ s : ℂ, aeval s (Criteria.ofList ((a :: l).map (Rat.castHom ℝ))) =
      (Matrix.scalar (Fin 5) s - p.fastMatrix 0).det *
        conj (Matrix.scalar (Fin 5) (conj s) - p.fastMatrix 0).det) :
    Linear.SpectrallyStable (p.fastBlock δ) ↔
      ∀ c ∈ Criteria.routhColumn l.length (a :: l), 0 < c := by
  rw [p.spectrallyStable_fastBlock_iff, fastBlock_eq_realify]
  exact Criteria.spectrallyStable_realify_iff_routhColumn_of_det_rat _ ha l h

/-! ### The characteristic polynomial for symbolic parameters -/

/-- The coefficients `a₀, …, a₄` of `det(s − fastMatrix 0) = s⁵ + a₄ s⁴ + … + a₀`: with the
voltage-level coefficients `v₂, v₁, v₀` (`voltageA2`, `voltageA1`, `voltageA0`),
`a₄ = (K_pc + R_f)/L_f + Z_g/L_g + jω₀`, `a₃ = k_p v₂ + k_i + jω₀ Z_g/L_g + 1/(C_f L_g) +
ρ (Z_g/L_g + jω₀)`, `a₂ = k_p v₁ + k_i v₂ + ρ (jω₀ Z_g/L_g + 1/(C_f L_g))`, `a₁ = k_p v₀ + k_i v₁`,
`a₀ = k_i v₀`. -/
def fastCoeff : Fin 5 → ℂ :=
  ![((p.Kic / p.Lf : ℝ) : ℂ) * p.voltageA0,
    ((p.Kpc / p.Lf : ℝ) : ℂ) * p.voltageA0 + ((p.Kic / p.Lf : ℝ) : ℂ) * p.voltageA1,
    ((p.Kpc / p.Lf : ℝ) : ℂ) * p.voltageA1 + ((p.Kic / p.Lf : ℝ) : ℂ) * p.voltageA2 +
      ((p.Rf / p.Lf : ℝ) : ℂ) * (p.ω0 * I * (p.Zg / p.Lg) + ((1 / (p.Cf * p.Lg) : ℝ) : ℂ)),
    ((p.Kpc / p.Lf : ℝ) : ℂ) * p.voltageA2 + ((p.Kic / p.Lf : ℝ) : ℂ) + p.ω0 * I * (p.Zg / p.Lg) +
      ((1 / (p.Cf * p.Lg) : ℝ) : ℂ) + ((p.Rf / p.Lf : ℝ) : ℂ) * (p.Zg / p.Lg + p.ω0 * I),
    (((p.Kpc + p.Rf) / p.Lf : ℝ) : ℂ) + p.Zg / p.Lg + p.ω0 * I]

/-- **The characteristic polynomial of the fast matrix** for symbolic parameters
(`L_f, C_f, L_g ≠ 0`): `det(s − fastMatrix 0) = s⁵ + a₄ s⁴ + a₃ s³ + a₂ s² + a₁ s + a₀`. -/
@[tmio M, powerlib_domain] theorem charDet_fastMatrix (hLf : p.Lf ≠ 0) (hCf : p.Cf ≠ 0)
    (hLg : p.Lg ≠ 0) (s : ℂ) :
    (Matrix.scalar (Fin 5) s - p.fastMatrix 0).det =
      s ^ 5 + p.fastCoeff 4 * s ^ 4 + p.fastCoeff 3 * s ^ 3 + p.fastCoeff 2 * s ^ 2 +
        p.fastCoeff 1 * s + p.fastCoeff 0 := by
  have h0 : ej 0 = 1 := by simp [ej]
  have hLf' : (p.Lf : ℂ) ≠ 0 := by exact_mod_cast hLf
  have hCf' : (p.Cf : ℂ) ≠ 0 := by exact_mod_cast hCf
  have hLg' : (p.Lg : ℂ) ≠ 0 := by exact_mod_cast hLg
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_unique, Fin.sum_univ_zero]
  simp [Matrix.submatrix, Fin.succAbove, Fin.lt_def, fastMatrix, h0, fastCoeff, voltageA2,
    voltageA1, voltageA0, Zt, Bf, Matrix.scalar_apply, Matrix.diagonal_apply]
  field_simp
  ring

/-- The five Bilharz determinants `Δ₂, Δ₄, Δ₆, Δ₈, Δ₁₀` of the fast block: those of the monic
quintic `det(s − fastMatrix 0)` (`Criteria.quinticBilharz2` … `quinticBilharz10`). -/
def fastDelta : Fin 5 → ℝ :=
  ![Criteria.quinticBilharz2 (p.fastCoeff 4) (p.fastCoeff 3) (p.fastCoeff 2) (p.fastCoeff 1)
      (p.fastCoeff 0),
    Criteria.quinticBilharz4 (p.fastCoeff 4) (p.fastCoeff 3) (p.fastCoeff 2) (p.fastCoeff 1)
      (p.fastCoeff 0),
    Criteria.quinticBilharz6 (p.fastCoeff 4) (p.fastCoeff 3) (p.fastCoeff 2) (p.fastCoeff 1)
      (p.fastCoeff 0),
    Criteria.quinticBilharz8 (p.fastCoeff 4) (p.fastCoeff 3) (p.fastCoeff 2) (p.fastCoeff 1)
      (p.fastCoeff 0),
    Criteria.quinticBilharz10 (p.fastCoeff 4) (p.fastCoeff 3) (p.fastCoeff 2) (p.fastCoeff 1)
      (p.fastCoeff 0)]

/-- **The boundary layer, exactly, for every parameter value** (`L_f, C_f, L_g ≠ 0`): the fast
block is spectrally stable at the angle `δ` iff its five Bilharz determinants are positive
(`Criteria.complexQuintic_roots_re_neg_iff`). -/
@[tmio M, powerlib_domain] theorem spectrallyStable_fastBlock_iff_fastDelta (hLf : p.Lf ≠ 0)
    (hCf : p.Cf ≠ 0) (hLg : p.Lg ≠ 0) (δ : ℝ) :
    Linear.SpectrallyStable (p.fastBlock δ) ↔ ∀ k, 0 < p.fastDelta k := by
  rw [p.spectrallyStable_fastBlock_iff, fastBlock_eq_realify,
    Criteria.spectrallyStable_realify_iff_charpoly]
  simp only [Matrix.eval_charpoly, p.charDet_fastMatrix hLf hCf hLg]
  rw [Criteria.complexQuintic_roots_re_neg_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp [fastDelta]

end Params

/-! ### The coefficients and the first two determinants in normalized parameters -/

namespace FastLevel

/-- The coefficients `a₀, …, a₄` of the fast characteristic polynomial in the normalized
parameters `k_p, k_i, ρ, r, w, c, P, e, q, κ, r_v, x_v` (real and imaginary parts). -/
def coeffs (kp ki ρ r w c P e q κ rv xv : ℝ) : Fin 5 → ℂ :=
  ![⟨ki * r * q + ki * q * rv, ki * w * q + ki * q * xv⟩,
    ⟨-ki * w ^ 2 * e + kp * r * q + kp * q * rv + ki * r * P + ki * P * rv + ki * q + ki * κ,
      ki * r * w * e + kp * w * q + kp * q * xv + ki * w * P + ki * P * xv⟩,
    ⟨-kp * w ^ 2 * e + kp * r * P + kp * P * rv - ρ * w ^ 2 + kp * q + kp * κ + ki * r + ki * P +
        ρ * c,
      kp * r * w * e + kp * w * P + kp * P * xv + ki * w * e + ρ * r * w + ki * w⟩,
    ⟨kp * r + kp * P + ρ * r - w ^ 2 + ki + c, kp * w * e + kp * w + 2 * ρ * w + r * w⟩,
    ⟨kp + ρ + r, 2 * w⟩]

/-- The second Bilharz determinant `Δ₄` of the fast block in the normalized parameters
(42 terms; it does not depend on `x_v`). -/
def delta4 (kp ki ρ r w c P e q κ rv _xv : ℝ) : ℝ :=
  -kp ^ 2 * w ^ 2 * e ^ 2 + kp ^ 2 * w ^ 2 * e - kp * ρ * w ^ 2 * e + kp * r * w ^ 2 * e
  + kp ^ 3 * r + kp ^ 3 * P + 3 * kp ^ 2 * ρ * r + 2 * kp ^ 2 * ρ * P + 2 * kp ^ 2 * r ^ 2
  + kp ^ 2 * r * P - kp ^ 2 * P * rv + 3 * kp * ρ ^ 2 * r + kp * ρ ^ 2 * P
  + 4 * kp * ρ * r ^ 2 + kp * ρ * r * P + kp * ρ * w ^ 2 - kp * ρ * P * rv + kp * r ^ 3
  - kp * r * P * rv + ρ ^ 3 * r + 2 * ρ ^ 2 * r ^ 2 + ρ * r ^ 3 + ρ * r * w ^ 2
  + kp ^ 2 * ki + kp ^ 2 * c - kp ^ 2 * q - kp ^ 2 * κ + 2 * kp * ki * ρ + kp * ki * r
  - kp * ki * P + kp * ρ * c - kp * ρ * q - kp * ρ * κ + 2 * kp * r * c - kp * r * q
  - kp * r * κ + ki * ρ ^ 2 + ki * ρ * r - ki * ρ * P - ki * r * P + ρ * r * c
  + r ^ 2 * c

end FastLevel

namespace Params

variable (p : Params)

/-- **The coefficients in normalized parameters** (`L_f, C_f, L_g ≠ 0`). -/
@[tmio M, powerlib_domain] theorem fastCoeff_eq (hLf : p.Lf ≠ 0) (hCf : p.Cf ≠ 0)
    (hLg : p.Lg ≠ 0) :
    p.fastCoeff = FastLevel.coeffs (p.Kpc / p.Lf) (p.Kic / p.Lf) (p.Rf / p.Lf) (p.Rg / p.Lg) p.ω0
      (1 / (p.Cf * p.Lg)) (p.Kpv / p.Cf) (1 - p.kdv) (p.Kiv / p.Cf)
      ((1 - p.kff) / (p.Cf * p.Lg)) (p.Rv / p.Lg) (p.Xv / p.Lg) := by
  obtain ⟨r2, i2, r1, i1, r0, i0⟩ := p.voltageA_parts hCf hLg
  have zr : (p.Zg / p.Lg).re = p.Rg / p.Lg := by rw [Complex.div_ofReal_re, Zg_eq]; simp
  have zi : (p.Zg / p.Lg).im = p.ω0 := by
    rw [Complex.div_ofReal_im, Zg_eq]; simp; field_simp
  funext k
  fin_cases k <;> apply Complex.ext <;>
    simp [fastCoeff, FastLevel.coeffs, Complex.mul_re, Complex.mul_im, r2, i2, r1, i1, r0, i0,
      zr, zi] <;> field_simp <;> ring

/-- `Δ₂ = Re a₄ = (K_pc + R_f)/L_f + R_g/L_g`, for every parameter value. -/
@[tmio M, powerlib_domain] theorem fastDelta_zero (hLf : p.Lf ≠ 0) (hCf : p.Cf ≠ 0)
    (hLg : p.Lg ≠ 0) : p.fastDelta 0 = (p.Kpc + p.Rf) / p.Lf + p.Rg / p.Lg := by
  simp only [fastDelta, p.fastCoeff_eq hLf hCf hLg]
  simp [FastLevel.coeffs, Criteria.quinticBilharz2, Criteria.BilharzPoly.quintic2]
  ring

/-- `Δ₄` in the normalized parameters, for every parameter value. -/
@[tmio M, powerlib_domain] theorem fastDelta_one (hLf : p.Lf ≠ 0) (hCf : p.Cf ≠ 0)
    (hLg : p.Lg ≠ 0) :
    p.fastDelta 1 = FastLevel.delta4 (p.Kpc / p.Lf) (p.Kic / p.Lf) (p.Rf / p.Lf) (p.Rg / p.Lg)
      p.ω0 (1 / (p.Cf * p.Lg)) (p.Kpv / p.Cf) (1 - p.kdv) (p.Kiv / p.Cf)
      ((1 - p.kff) / (p.Cf * p.Lg)) (p.Rv / p.Lg) (p.Xv / p.Lg) := by
  simp only [fastDelta, p.fastCoeff_eq hLf hCf hLg]
  simp [FastLevel.coeffs, Criteria.quinticBilharz4, Criteria.BilharzPoly.quintic4,
    FastLevel.delta4]
  ring

/-- **The boundary layer with the first two conditions explicit** (`L_f, C_f, L_g ≠ 0`, every
parameter value): spectrally stable iff `(K_pc + R_f)/L_f + R_g/L_g > 0`,
`FastLevel.delta4 > 0` and the remaining Bilharz determinants `Δ₆, Δ₈, Δ₁₀` are positive. -/
@[tmio M, powerlib_domain] theorem spectrallyStable_fastBlock_iff_explicit (hLf : p.Lf ≠ 0)
    (hCf : p.Cf ≠ 0) (hLg : p.Lg ≠ 0) (δ : ℝ) :
    Linear.SpectrallyStable (p.fastBlock δ) ↔
      0 < (p.Kpc + p.Rf) / p.Lf + p.Rg / p.Lg ∧
        0 < FastLevel.delta4 (p.Kpc / p.Lf) (p.Kic / p.Lf) (p.Rf / p.Lf) (p.Rg / p.Lg) p.ω0
          (1 / (p.Cf * p.Lg)) (p.Kpv / p.Cf) (1 - p.kdv) (p.Kiv / p.Cf)
          ((1 - p.kff) / (p.Cf * p.Lg)) (p.Rv / p.Lg) (p.Xv / p.Lg) ∧
        0 < p.fastDelta 2 ∧ 0 < p.fastDelta 3 ∧ 0 < p.fastDelta 4 := by
  rw [p.spectrallyStable_fastBlock_iff_fastDelta hLf hCf hLg, ← p.fastDelta_zero hLf hCf hLg,
    ← p.fastDelta_one hLf hCf hLg, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  rfl

end Params

/-! ### The voltage level in normalized parameters -/

namespace VoltageLevel

/-- The second Routh–Hurwitz condition of the voltage level in the normalized parameters
`r, w, P, e, q, κ, r_v, x_v` (21 terms). -/
def delta4 (r w P e q κ rv xv : ℝ) : ℝ :=
  r * w ^ 2 * P * e ^ 2 - 2 * r * w ^ 2 * P * e - r * w * P * e * xv + w * P ^ 2 * e * xv
  + r ^ 3 * P + 2 * r ^ 2 * P ^ 2 + r ^ 2 * P * rv + r * w ^ 2 * P + r * w * P * xv + r * P ^ 3
  + 2 * r * P ^ 2 * rv - w * P ^ 2 * xv + P ^ 3 * rv - P ^ 2 * xv ^ 2 + r ^ 2 * κ + r * P * q
  + 2 * r * P * κ - r * q * rv + P ^ 2 * q + P ^ 2 * κ - P * q * rv

/-- `L = P |z_t|² + e w (r x_v − r_v w) + κ (r + r_v)`, `z_t = (r + r_v) + j (w + x_v)`. -/
def lineTerm (r w P e _q κ rv xv : ℝ) : ℝ :=
  P * ((r + rv) ^ 2 + (w + xv) ^ 2) + e * w * (r * xv - rv * w) + κ * (r + rv)

/-- The cross term `G` of the third condition (42 terms). -/
def cross (r w P e _q κ rv xv : ℝ) : ℝ :=
  r * w ^ 2 * P * e ^ 2 * rv + w ^ 2 * P * e ^ 2 * rv ^ 2 - 2 * r ^ 2 * w * P * e * xv
  - 2 * r * w ^ 2 * P ^ 2 * e - 3 * r * w * P ^ 2 * e * xv - 3 * r * w * P * e * rv * xv
  - 2 * w ^ 2 * P ^ 2 * e * rv - 3 * w * P ^ 2 * e * rv * xv - w * P * e * rv ^ 2 * xv
  - r ^ 3 * P ^ 2 + r ^ 3 * P * rv + r ^ 3 * xv ^ 2 + 4 * r ^ 2 * w * P * xv
  - 2 * r ^ 2 * w * rv * xv - r ^ 2 * P ^ 3 - r ^ 2 * P ^ 2 * rv + 2 * r ^ 2 * P * rv ^ 2
  + 5 * r ^ 2 * P * xv ^ 2 + 3 * r * w ^ 2 * P ^ 2 - 3 * r * w ^ 2 * P * rv + r * w ^ 2 * rv ^ 2
  + 9 * r * w * P ^ 2 * xv - 3 * r * w * P * rv * xv - 2 * r * P ^ 3 * rv + r * P ^ 2 * rv ^ 2
  + 6 * r * P ^ 2 * xv ^ 2 + r * P * rv ^ 3 + 2 * r * P * rv * xv ^ 2 + w ^ 2 * P ^ 3
  + 2 * w * P ^ 3 * xv + 3 * w * P ^ 2 * rv * xv - w * P * rv ^ 2 * xv - P ^ 3 * rv ^ 2
  + P ^ 3 * xv ^ 2 + P ^ 2 * rv ^ 3 + 3 * P ^ 2 * rv * xv ^ 2 - r ^ 2 * P * κ
  + r ^ 2 * κ * rv - r * P ^ 2 * κ + r * κ * rv ^ 2 - P ^ 2 * κ * rv + P * κ * rv ^ 2

/-- The third condition `q (Δ₄ L + q ((P − r_v)² (r + r_v) q − G))`. -/
def third (r w P e q κ rv xv : ℝ) : ℝ :=
  q * (delta4 r w P e q κ rv xv * lineTerm r w P e q κ rv xv +
    q * ((P - rv) ^ 2 * (r + rv) * q - cross r w P e q κ rv xv))

end VoltageLevel

namespace Params

variable (p : Params)

/-- **The Routh–Hurwitz conditions of the voltage level in normalized parameters**
(`C_f, L_g ≠ 0`, every `k_ff`, `k_dv`, `Z_v`): with `r = R_g/L_g`, `w = ω₀`, `P = K_pv/C_f`,
`e = 1 − k_dv`, `q = K_iv/C_f`, `κ = (1 − k_ff)/(C_f L_g)`, `r_v = R_v/L_g`, `x_v = X_v/L_g`, the
second condition is `VoltageLevel.delta4` and `complexCubicDet a₂ a₁ a₀ = VoltageLevel.third`. -/
@[tmio M, powerlib_domain] theorem voltage_routh_eq (hCf : p.Cf ≠ 0) (hLg : p.Lg ≠ 0) :
    p.voltageA2.re * (p.voltageA1.re * p.voltageA2.re + p.voltageA1.im * p.voltageA2.im -
        p.voltageA0.re) - p.voltageA1.im ^ 2 =
      VoltageLevel.delta4 (p.Rg / p.Lg) p.ω0 (p.Kpv / p.Cf) (1 - p.kdv) (p.Kiv / p.Cf)
        ((1 - p.kff) / (p.Cf * p.Lg)) (p.Rv / p.Lg) (p.Xv / p.Lg) ∧
      Criteria.complexCubicDet p.voltageA2 p.voltageA1 p.voltageA0 =
        VoltageLevel.third (p.Rg / p.Lg) p.ω0 (p.Kpv / p.Cf) (1 - p.kdv) (p.Kiv / p.Cf)
          ((1 - p.kff) / (p.Cf * p.Lg)) (p.Rv / p.Lg) (p.Xv / p.Lg) := by
  obtain ⟨r2, i2, r1, i1, r0, i0⟩ := p.voltageA_parts hCf hLg
  refine ⟨?_, ?_⟩
  · rw [r2, i2, r1, i1, r0]
    simp only [VoltageLevel.delta4]
    field_simp
    ring
  · rw [Criteria.complexCubicDet, r2, i2, r1, i1, r0, i0]
    simp only [VoltageLevel.third, VoltageLevel.delta4, VoltageLevel.lineTerm, VoltageLevel.cross]
    field_simp
    ring

/-- **The voltage level, exactly, in normalized parameters** (`C_f, L_g ≠ 0`, every `k_ff`,
`k_dv`, `Z_v`): its real form is spectrally stable iff `r + P > 0`, `VoltageLevel.delta4 > 0` and
`VoltageLevel.third > 0`. -/
@[tmio M, powerlib_domain] theorem spectrallyStable_voltageMatrix_iff_normalized (hCf : p.Cf ≠ 0)
    (hLg : p.Lg ≠ 0) :
    Linear.SpectrallyStable (realify p.voltageMatrix) ↔
      0 < p.Rg / p.Lg + p.Kpv / p.Cf ∧
        0 < VoltageLevel.delta4 (p.Rg / p.Lg) p.ω0 (p.Kpv / p.Cf) (1 - p.kdv) (p.Kiv / p.Cf)
          ((1 - p.kff) / (p.Cf * p.Lg)) (p.Rv / p.Lg) (p.Xv / p.Lg) ∧
        0 < VoltageLevel.third (p.Rg / p.Lg) p.ω0 (p.Kpv / p.Cf) (1 - p.kdv) (p.Kiv / p.Cf)
          ((1 - p.kff) / (p.Cf * p.Lg)) (p.Rv / p.Lg) (p.Xv / p.Lg) := by
  obtain ⟨e4, e6⟩ := p.voltage_routh_eq hCf hLg
  rw [p.spectrallyStable_voltageMatrix_iff_routh hCf hLg, ← e4, ← e6,
    (p.voltageA_parts hCf hLg).1]

end Params

end powerlib.GFM.FullModel
