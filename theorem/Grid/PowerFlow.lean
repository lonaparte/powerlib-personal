import theorem.Attributes
import dependencies.Mathlib
import theorem.PowerSystem.Network.WeightedLaplacian
import theorem.Passive.Series

/-! # Power flow: the lossless injection map, two-bus line powers, the decoupling rotation

Static model algebra: the lossless active-power injection map of a network, and identities and
derivatives of the complex power `S̄ = V̄ Ī*` carried by one line between two voltage phasors.
No model family is defined and no behavioural sentence is stated.

Model boundary.
* Network: lossless lines, constant voltage magnitudes absorbed into `bᵢⱼ = VᵢVⱼ/Xᵢⱼ`, active
  power only.
* One line: source `E ∠ δ` through a series RLC branch `Z : Passive.SeriesRLC` evaluated at
  `s = jω`, `Z(jω) = R + jX` with `X = Z.reactance ω` and `|Z|² = Z.absSq ω`
  (`Passive.SeriesRLC.impedance_jω`), into `V ∠ 0`; the converter-side and grid-side identities
  use a lossless branch (`R = 0`) from `V e^{jθ}` to `V_g` (export current
  `Ī = (V e^{jθ} − V_g)/(jX)`).
* Phasor (steady-state) level: no line or machine dynamics.

Source: work-sync `theory/T-droop-control.md` §1.2, §1.5;
`theory/T-power-synchronization-control.md` §1.1; the injection map as in
`theory/T-synchronization-manifold.md` §1.7 and `theory/T-local-frequency.md` §1.2–§1.5.

Results.
* `powerInjection`: the lossless injections `Pᵢ(θ) = ∑ⱼ bᵢⱼ sin(θᵢ − θⱼ)`, linear in the
  couplings (`powerInjection_sub`); its Jacobian is the weighted Laplacian
  (`theorem/PowerSystem/Network/WeightedLaplacian.lean`) of the linearization
  weights `flowWeights b θ = bᵢⱼ cos(θᵢ − θⱼ)` (`hasFDerivAt_powerInjection`). Used by the networked
  swing equations (`theorem/PowerSystem/Network/Swing/`) and the frequency divider
  (`theorem/PowerSystem/Network/FrequencyDivider.lean`).
* `linePower_RX`, `linePower`: the power exported from the source `E ∠ δ` through `R + jX`
  (for a branch, `Z(jω) = R + jX`) into `V ∠ 0`;
  its active and reactive parts `lineP`, `lineQ` and their partial derivatives at `δ = 0`,
  `E = V` (`lineP_deriv_delta`, `lineP_deriv_E`, `lineQ_deriv_delta`, `lineQ_deriv_E`).
* `rotation_diagonalizes`: the rotation `R(β)`, `β = π/2 − θ_l` (`cos θ_l = R/|Z|`,
  `sin θ_l = X/|Z|`), diagonalizes that Jacobian; inductive line (`θ_l = π/2`): `R(β) = I`
  (`rotation_inductive`, classical P–f / Q–V droop); resistive line (`θ_l = 0`):
  `(P̂, Q̂) = (−Q, P)` (`rotation_resistive`, inverse droop).
* Lossless line (`R = 0`): the converter-side power `S̄ = V̄_conv Ī*`, `P = V V_g sin θ / X`,
  `Q_conv = (V² − V V_g cos θ)/X` (`converterSide_power`), and the power received at the grid
  bus `S̄_g = V̄_g Ī*`, `Q_g = (V V_g cos θ − V_g²)/X` (`gridSide_power`).
* The rotated droop of `theorem/GridTiedConverter/GFM/DroopAlgebra.lean` and the reactive-power
  correction of `theorem/GridTiedConverter/GFM/PSC.lean` refer to these identities.
-/

noncomputable section
namespace powerlib.Grid
open powerlib.Network

/-! ## Linearized power flow -/

section Injection

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lossless active-power injections `Pᵢ(θ) = ∑ⱼ bᵢⱼ sin(θᵢ - θⱼ)` (voltage magnitudes,
held constant, are absorbed into `bᵢⱼ = VᵢVⱼ/Xᵢⱼ`). -/
def powerInjection (b : Matrix ι ι ℝ) (θ : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, b i j * Real.sin (θ i - θ j)

omit [DecidableEq ι] in
/-- The injections are linear in the couplings: `P(A, θ) − P(B, θ) = P(A − B, θ)`. -/
@[tmio M, powerlib_domain] theorem powerInjection_sub (A B : Matrix ι ι ℝ) (θ : ι → ℝ) (i : ι) :
    powerInjection A θ i - powerInjection B θ i = powerInjection (A - B) θ i := by
  simp only [powerInjection, ← Finset.sum_sub_distrib, Matrix.sub_apply, sub_mul]

/-- Linearization weights `bᵢⱼ cos(θᵢ⁰ - θⱼ⁰)`. -/
def flowWeights (b : Matrix ι ι ℝ) (θ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => b i j * Real.cos (θ i - θ j)

/-- The Jacobian of the lossless power-flow map is the weighted Laplacian of
`bᵢⱼ cos(θᵢ - θⱼ)`. -/
@[tmio M, powerlib_domain] theorem hasFDerivAt_powerInjection (b : Matrix ι ι ℝ) (θ : ι → ℝ) :
    HasFDerivAt (powerInjection b)
      (Matrix.toLin' (laplacian (flowWeights b θ))).toContinuousLinearMap θ := by
  rw [hasFDerivAt_pi']
  intro i
  have hterm : ∀ j ∈ (Finset.univ : Finset ι), HasFDerivAt
      (fun φ : ι → ℝ => b i j * Real.sin (φ i - φ j))
      ((b i j * Real.cos (θ i - θ j)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j)) θ := by
    intro j _
    have hd := ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) i θ).sub
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) j θ)).sin.const_mul (b i j)
    convert hd using 1
    ext v
    simp [smul_eq_mul]
    ring
  convert HasFDerivAt.fun_sum hterm using 1
  · rfl
  · ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, laplacian_mulVec_apply,
      flowWeights, of_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub, Pi.sub_apply,
      smul_eq_mul]

end Injection

/-! ## Two-bus line power and the decoupling rotation -/

section LinePower

open Complex

/-- Export power from `E ∠ δ` through the impedance `R + jX` (`R² + X² ≠ 0`) into `V ∠ 0`, from
`S̄ = Ē Ī*`. -/
@[tmio M, powerlib_domain] theorem linePower_RX (E V δ R X : ℝ) (hZ : R ^ 2 + X ^ 2 ≠ 0) :
    (E : ℂ) * exp (δ * I) *
        (starRingEnd ℂ) (((E : ℂ) * exp (δ * I) - (V : ℂ)) / ((R : ℂ) + (X : ℂ) * I)) =
      (((R * (E ^ 2 - E * V * Real.cos δ) + X * E * V * Real.sin δ) / (R ^ 2 + X ^ 2) : ℝ) :
          ℂ) +
        (((X * (E ^ 2 - E * V * Real.cos δ) - R * E * V * Real.sin δ) / (R ^ 2 + X ^ 2) : ℝ) :
          ℂ) * I := by
  have hZ' : R * R + X * X ≠ 0 := by simpa [sq] using hZ
  have hsc := Real.sin_sq_add_cos_sq δ
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, Complex.normSq_apply, mul_zero, zero_mul,
      sub_zero, add_zero, zero_add, mul_one] <;>
    field_simp
  · linear_combination (E ^ 2 * R) * hsc
  · linear_combination (E ^ 2 * X) * hsc

/-- Export power from `E ∠ δ` through the branch `Z(jω) = R + jX` into `V ∠ 0`, from
`S̄ = Ē Ī*` (`linePower_RX` at `R = Z.R`, `X = Z.reactance ω`). -/
@[tmio M, powerlib_domain] theorem linePower (E V δ ω : ℝ) (Z : Passive.SeriesRLC)
    (hZ : Z.absSq ω ≠ 0) :
    (E : ℂ) * exp (δ * I) *
        (starRingEnd ℂ) (((E : ℂ) * exp (δ * I) - (V : ℂ)) / Z.impedance (ω * I)) =
      (((Z.R * (E ^ 2 - E * V * Real.cos δ) + Z.reactance ω * E * V * Real.sin δ) /
          Z.absSq ω : ℝ) : ℂ) +
        (((Z.reactance ω * (E ^ 2 - E * V * Real.cos δ) - Z.R * E * V * Real.sin δ) /
          Z.absSq ω : ℝ) : ℂ) * I := by
  rw [Passive.SeriesRLC.impedance_jω]
  exact linePower_RX E V δ Z.R (Z.reactance ω) hZ

/-- Active line power `P(δ, E)` through `Z(jω)`. -/
def lineP (V : ℝ) (Z : Passive.SeriesRLC) (ω δ E : ℝ) : ℝ :=
  (Z.R * (E ^ 2 - E * V * Real.cos δ) + Z.reactance ω * E * V * Real.sin δ) / Z.absSq ω

/-- Reactive line power `Q(δ, E)` through `Z(jω)`. -/
def lineQ (V : ℝ) (Z : Passive.SeriesRLC) (ω δ E : ℝ) : ℝ :=
  (Z.reactance ω * (E ^ 2 - E * V * Real.cos δ) - Z.R * E * V * Real.sin δ) / Z.absSq ω

@[tmio M, powerlib_domain] theorem lineP_deriv_delta (V ω : ℝ) (Z : Passive.SeriesRLC) :
    HasDerivAt (fun δ => lineP V Z ω δ V) (Z.reactance ω * V ^ 2 / Z.absSq ω) 0 := by
  have h := ((((Real.hasDerivAt_cos 0).const_mul (V * V)).const_sub (V ^ 2)).const_mul Z.R).add
    ((Real.hasDerivAt_sin 0).const_mul (Z.reactance ω * V * V)) |>.div_const (Z.absSq ω)
  convert h using 1
  · funext δ; simp only [lineP, Pi.add_apply]
  · simp; ring

@[tmio M, powerlib_domain] theorem lineP_deriv_E (V ω : ℝ) (Z : Passive.SeriesRLC) :
    HasDerivAt (fun E => lineP V Z ω 0 E) (Z.R * V / Z.absSq ω) V := by
  have h := ((((hasDerivAt_id V).pow 2).sub ((hasDerivAt_id V).mul_const V)).const_mul Z.R)
    |>.div_const (Z.absSq ω)
  convert h using 1
  · funext E; simp [lineP]
  · simp; ring

@[tmio M, powerlib_domain] theorem lineQ_deriv_delta (V ω : ℝ) (Z : Passive.SeriesRLC) :
    HasDerivAt (fun δ => lineQ V Z ω δ V) (-(Z.R * V ^ 2) / Z.absSq ω) 0 := by
  have h := ((((Real.hasDerivAt_cos 0).const_mul (V * V)).const_sub (V ^ 2)).const_mul
    (Z.reactance ω)).sub ((Real.hasDerivAt_sin 0).const_mul (Z.R * V * V)) |>.div_const
    (Z.absSq ω)
  convert h using 1
  · funext δ; simp only [lineQ, Pi.sub_apply]
  · simp; ring

@[tmio M, powerlib_domain] theorem lineQ_deriv_E (V ω : ℝ) (Z : Passive.SeriesRLC) :
    HasDerivAt (fun E => lineQ V Z ω 0 E) (Z.reactance ω * V / Z.absSq ω) V := by
  have h := ((((hasDerivAt_id V).pow 2).sub ((hasDerivAt_id V).mul_const V)).const_mul
    (Z.reactance ω)) |>.div_const (Z.absSq ω)
  convert h using 1
  · funext E; simp [lineQ]
  · simp; ring

/-- The rotation `R(β)`, `β = π/2 − θ_l` with `cos θ_l = R/|Z|`, `sin θ_l = X/|Z|`
(`X = Z.reactance ω`), diagonalizes the line Jacobian `[[X V², R V], [−R V², X V]] / |Z|²`:
`R(β) J = (V/|Z|) diag(V, 1)`. -/
@[tmio M, powerlib_domain] theorem rotation_diagonalizes {V ω : ℝ} {Z : Passive.SeriesRLC}
    {z θl : ℝ} (hz : 0 < z) (hz2 : z ^ 2 = Z.absSq ω) (hc : Real.cos θl = Z.R / z)
    (hs : Real.sin θl = Z.reactance ω / z) :
    !![Real.cos (Real.pi / 2 - θl), -Real.sin (Real.pi / 2 - θl);
        Real.sin (Real.pi / 2 - θl), Real.cos (Real.pi / 2 - θl)] *
      !![Z.reactance ω * V ^ 2 / Z.absSq ω, Z.R * V / Z.absSq ω;
        -(Z.R * V ^ 2) / Z.absSq ω, Z.reactance ω * V / Z.absSq ω] =
      !![V / z * V, 0; 0, V / z] := by
  simp only [Passive.SeriesRLC.absSq] at hz2 ⊢
  generalize Z.R = R at hz2 hc ⊢
  generalize Z.reactance ω = X at hz2 hs ⊢
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, hc, hs, ← hz2]
  have hz' := hz.ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  · linear_combination (-V ^ 2) * hz2
  · ring
  · ring
  · linear_combination (-V) * hz2

/-- Inductive line (`θ_l = π/2`): the rotation is the identity (classical P–f / Q–V droop). -/
@[tmio T, powerlib_foundation] theorem rotation_inductive :
    !![Real.cos (Real.pi / 2 - Real.pi / 2), -Real.sin (Real.pi / 2 - Real.pi / 2);
        Real.sin (Real.pi / 2 - Real.pi / 2), Real.cos (Real.pi / 2 - Real.pi / 2)] =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Resistive line (`θ_l = 0`): `(P̂, Q̂) = R(π/2)(P, Q) = (−Q, P)` (inverse droop). -/
@[tmio T, powerlib_foundation] theorem rotation_resistive (P Q : ℝ) :
    Matrix.mulVec !![Real.cos (Real.pi / 2 - 0), -Real.sin (Real.pi / 2 - 0);
        Real.sin (Real.pi / 2 - 0), Real.cos (Real.pi / 2 - 0)] ![P, Q] = ![-Q, P] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end LinePower

/-! ## Converter-side and grid-side power over a reactance -/

/-- Converter-side complex power `S̄ = V̄_conv Ī*`, `Ī = (V e^{jθ} − V_g)/Z(jω)` with a lossless
branch `Z(jω) = jX` (export current): `P = V V_g sin θ / X`, `Q_conv = (V² − V V_g cos θ)/X`; the
line power `linePower` at `R = 0`. -/
@[tmio M, powerlib_domain] theorem converterSide_power (V Vg θ ω : ℝ) (Z : Passive.SeriesRLC)
    (hR : Z.R = 0) (hX : Z.reactance ω ≠ 0) :
    (V : ℂ) * Complex.exp (θ * Complex.I) *
        (starRingEnd ℂ) (((V : ℂ) * Complex.exp (θ * Complex.I) - (Vg : ℂ)) /
          Z.impedance (ω * Complex.I)) =
      ((V * Vg * Real.sin θ / Z.reactance ω : ℝ) : ℂ) +
        ((V ^ 2 - V * Vg * Real.cos θ) / Z.reactance ω : ℝ) * Complex.I := by
  have hA : Z.absSq ω = Z.reactance ω ^ 2 := by simp [Passive.SeriesRLC.absSq, hR]
  have e1 : (0 * (V ^ 2 - V * Vg * Real.cos θ) + Z.reactance ω * V * Vg * Real.sin θ) /
      Z.reactance ω ^ 2 = V * Vg * Real.sin θ / Z.reactance ω := by field_simp; ring
  have e2 : (Z.reactance ω * (V ^ 2 - V * Vg * Real.cos θ) - 0 * V * Vg * Real.sin θ) /
      Z.reactance ω ^ 2 = (V ^ 2 - V * Vg * Real.cos θ) / Z.reactance ω := by field_simp; ring
  rw [linePower V Vg θ ω Z (by rw [hA]; exact pow_ne_zero 2 hX), hA, hR, e1, e2]

/-- Grid-side received complex power `S̄_g = V̄_g Ī*` over a lossless branch `Z(jω) = jX`:
`P = V V_g sin θ / X`, `Q_g = (V V_g cos θ − V_g²)/X` (the note's `Q₀`). -/
@[tmio M, powerlib_domain] theorem gridSide_power (V Vg θ ω : ℝ) (Z : Passive.SeriesRLC)
    (hR : Z.R = 0) (hX : Z.reactance ω ≠ 0) :
    (Vg : ℂ) * (starRingEnd ℂ) (((V : ℂ) * Complex.exp (θ * Complex.I) - (Vg : ℂ)) /
          Z.impedance (ω * Complex.I)) =
      ((V * Vg * Real.sin θ / Z.reactance ω : ℝ) : ℂ) +
        ((V * Vg * Real.cos θ - Vg ^ 2) / Z.reactance ω : ℝ) * Complex.I := by
  rw [Passive.SeriesRLC.impedance_jω, hR, Complex.ofReal_zero, zero_add]
  generalize Z.reactance ω = X at hX ⊢
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, Complex.normSq_apply] <;>
    field_simp <;> ring

end powerlib.Grid
