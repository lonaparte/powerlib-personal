import theorem.WPT.CurrentLimits

/-! # Output-power limit of the lossy resonant link with two active bridges

The exact largest real power the secondary bridge of a lossy series–series resonant link can
absorb when both coils are driven by bridges of bounded fundamental voltage, `‖V_k‖ ≤ ρ_k`. With
both coils tuned the secondary current is `I₂ = (R₁V₂ − jωM V₁)/Δ`, `Δ = R₁R₂ + (ωM)²`
(`CurrentLimits.currents_eq`), so the output power is
`−Re(V₂ Ī₂) = (ωM Im(V₂ V̄₁) − R₁‖V₂‖²)/Δ`. The best relative phase puts `V₂` in quadrature with
`V₁` (ahead by `sgn(ωM)·90°`), and for `v = ‖V₂‖ ≤ ρ₂` the output is at most
`(|ωM|ρ₁v − R₁v²)/Δ`, a concave parabola in `v` with vertex `v₀ = |ωM|ρ₁/(2R₁)`.

Physical reading: the secondary bridge voltage that maximizes the delivered power is
`v₀ = |ωM|ρ₁/(2R₁)` when the bridge can reach it (`|ωM|ρ₁ < 2R₁ρ₂`: the secondary is matched to
the primary loss); the largest power is then `(ωM)²ρ₁²/(4R₁Δ)`, independent of `ρ₂`, and the
efficiency there is `(ωM)²/(2(2R₁R₂ + (ωM)²)) ≤ 1/2`. Otherwise (`2R₁ρ₂ ≤ |ωM|ρ₁`) it is the full
`ρ₂`, with the largest power `(|ωM|ρ₁ρ₂ − R₁ρ₂²)/Δ`. Past `v₀` the loss `R₁‖V₂‖²/Δ` that the
secondary bridge drives into the windings by itself grows faster than the transferred term
`|ωM|ρ₁‖V₂‖/Δ`, so the output falls.

The limit is proved once for any tuning (any reactances `X₁`, `X₂`): with the branch impedances
`Z_k = R_k + jX_k` and the complex determinant `Δc = Z₁Z₂ + (ωM)² ≠ 0` the currents are
`I₁ = (Z₂V₁ − jωM V₂)/Δc`, `I₂ = (Z₁V₂ − jωM V₁)/Δc`, and the output power is
`−Re(V₂ Ī₂) = −κ‖V₂‖² − ωM Re(j V₂ V̄₁/conj Δc)`, where `κ = Re(Z₁/Δc)
= ((R₁² + X₁²)R₂ + (ωM)²R₁)/‖Δc‖²` is the conductance the secondary bridge sees with the primary
bridge at zero voltage. Hence `−Re(V₂ Ī₂) ≤ |ωM|‖V₁‖‖V₂‖/‖Δc‖ − κ‖V₂‖²`; with `κ > 0` the
exact largest output power is `|ωM|ρ₁v⋆/‖Δc‖ − κv⋆²`, `v⋆ = min(ρ₂, |ωM|ρ₁/(2‖Δc‖κ))`,
attained at `V₁ = ρ₁`, `V₂ = j v⋆ sgn(ωM) conj(Δc)/‖Δc‖`. Detuning replaces the transfer gain
`|ωM|/Δ` by `|ωM|/‖Δc‖` (larger or smaller: `‖Δc‖ < Δ` is possible when `X₁X₂ > 0`) and the
self-loss coefficient `R₁/Δ` by `κ`, and turns the best phase of the secondary bridge by
`−arg Δc`; at resonance (`Δc = Δ`, `κ = R₁/Δ`) it is the resonant limit above.

Model boundary.
* The coil pair `w : Passive.Coupled` (boundary of `theorem/Passive/Coupled.lean`) at one angular
  frequency, RMS phasors in sinusoidal steady state: both ports driven by the fundamental voltage
  phasors `V₁`, `V₂` of the two bridges, port currents `I₁`, `I₂` into the dotted terminals
  (`CurrentLimits.Driven`, the two-port equations of the impedance matrix at `jω`); the boundary
  of `theorem/WPT/CurrentLimits.lean`.
* Fundamental-harmonic approximation: the harmonics of the bridge voltages and their currents are
  not part of this model. The bridge constraint is the bound `‖V_k‖ ≤ ρ_k` on the fundamental;
  dead time, zero-voltage-switching conditions, device current and thermal ratings, capacitor
  voltage ratings, core saturation and the DC-link dynamics are not modelled. The output power is
  the fundamental real power `−Re(V₂ Ī₂)` absorbed by the secondary bridge; bridge losses are not
  modelled.
* Detuned link: any reactances, `Δc ≠ 0` (which holds when `R₁ > 0`, `R₂ ≥ 0`, `ωM ≠ 0`), and
  for the exact limit `κ > 0` (which holds under the same conditions), `ωM ≠ 0` and
  `ρ₁, ρ₂ ≥ 0`; the reactances are those of the windings and their series capacitors at the
  operating frequency, which is not varied.
* Resonant tuning `X₁(ω) = X₂(ω) = 0`, a lossy primary winding `R₁ > 0` and
  `Δ = R₁R₂ + (ωM)² > 0` (which holds when `R₂ ≥ 0` and `ωM ≠ 0`); attainment uses `ωM ≠ 0` and
  `ρ₁, ρ₂ ≥ 0`, the vertex efficiency `R₂ ≥ 0` and `ρ₁ > 0`. A lossless primary, `R₁ = 0`, is not
  covered here (it is in `theorem/WPT/LossyDesign.lean`; with `R₂ = 0` as well it is the gyrator
  of `theorem/WPT/CurrentLimits.lean`).

Source: the fundamental-harmonic analysis of the series–series resonant link driven by two active
bridges, maximized over the magnitude and phase of the secondary bridge phasor; the resonant-link
currents `CurrentLimits.currents_eq` and `CurrentLimits.driven_currents` and the driven two-port
`CurrentLimits.Driven` of `theorem/WPT/CurrentLimits.lean`, the impedance matrix of
`theorem/Passive/Coupled.lean` and the two-port equations of `theorem/Grid/TwoPort.lean`.

Results.
* `optimalVoltage` (`v⋆ = min(ρ₂, |ωM|ρ₁/(2R₁))`), `quadraturePhasor` (the secondary bridge
  phasor `j v sgn(ωM)` in quadrature with a real primary phasor), `optimalPhasor` (the
  quadrature phasor `V₂ = j v⋆ sgn(ωM)`), `norm_quadraturePhasor` (`‖j v sgn(ωM)‖ = |v|`),
  `outputLimit` (`(|ωM|ρ₁ρ₂ − R₁ρ₂²)/Δ` if `2R₁ρ₂ ≤ |ωM|ρ₁`, else `(ωM)²ρ₁²/(4R₁Δ)`).
* `outputPower_eq` (`−Re(V₂ Ī₂) = (ωM Im(V₂ V̄₁) − R₁‖V₂‖²)/Δ` on the resonant link),
  `outputLimit_eq` (`outputLimit = (|ωM|ρ₁v⋆ − R₁v⋆²)/Δ`).
* Any tuning: `complexDeterminant` (`Δc = Z₁Z₂ + (ωM)²`), `secondaryConductance`
  (`κ = Re(Z₁/Δc)`), `detunedVoltage` (`v⋆`), `detunedPhasor`
  (`V₂ = j v⋆ sgn(ωM) conj(Δc)/‖Δc‖`), `detunedLimit` (`|ωM|ρ₁v⋆/‖Δc‖ − κv⋆²`);
  `complexDeterminant_of_tuned` (`Δc = Δ` at resonance), `detunedCurrents_eq`
  (`I₁ = (Z₂V₁ − jωM V₂)/Δc`, `I₂ = (Z₁V₂ − jωM V₁)/Δc`), `driven_detunedCurrents` (these solve
  the equations), `secondaryConductance_eq` (`κ = ((R₁² + X₁²)R₂ + (ωM)²R₁)/‖Δc‖²`),
  `complexDeterminant_ne_zero`, `secondaryConductance_pos` (`Δc ≠ 0` and `κ > 0` for `R₁ > 0`,
  `R₂ ≥ 0`, `ωM ≠ 0`), `detunedOutputPower_eq` (`−Re(V₂ Ī₂) = −κ‖V₂‖² −
  ωM Re(j V₂ V̄₁/conj Δc)`), `detunedOutputPower_le_quadratic` (`−Re(V₂ Ī₂) ≤
  |ωM|‖V₁‖‖V₂‖/‖Δc‖ − κ‖V₂‖²`), `detunedOutputPower_le` (every admissible operating point
  delivers at most `detunedLimit`), `detunedOutputPower_optimum` (`V₁ = ρ₁`, `V₂ = detunedPhasor`
  deliver `detunedLimit`), `isGreatest_detunedOutputPower` (`detunedLimit` is the greatest output
  power), `secondaryConductance_of_tuned` (`κ = R₁/Δ` at resonance), `detunedLimit_of_tuned` (at
  resonance `detunedLimit = outputLimit`).
* Resonant link, as the tuned instance: `outputPower_le` (every admissible operating point has
  `−Re(V₂ Ī₂) ≤ outputLimit`), `isGreatest_outputPower` (`outputLimit` is the greatest output
  power of the admissible operating points), `outputPower_optimum` (the bridge phasors `V₁ = ρ₁`,
  `V₂ = j v⋆ sgn(ωM)` deliver `(|ωM|ρ₁v⋆ − R₁v⋆²)/Δ`).
* `inputPower_at_optimum` (at the optimum `Re(V₁ Ī₁) = ρ₁(R₂ρ₁ + |ωM|v⋆)/Δ`),
  `efficiency_at_optimum` (`−Re(V₂ Ī₂)/Re(V₁ Ī₁) = (|ωM|ρ₁v⋆ − R₁v⋆²)/(ρ₁(R₂ρ₁ + |ωM|v⋆))`),
  `efficiency_at_vertex` (when `|ωM|ρ₁ < 2R₁ρ₂` the efficiency at the optimum is
  `(ωM)²/(2(2R₁R₂ + (ωM)²))`, at most `1/2`).

Corrections.
* The resonant limit (`outputPower_le`, `isGreatest_outputPower`) was proved separately from the
  limit at any tuning of `theorem/WPT/LossyDesign.lean`; the detuned section moved here
  (namespace `LossyDesign` → `LossyLimits`, with `norm_quadraturePhasor`) and the resonant
  statements are its instances; `exists_outputPower_eq` (the attainment half of
  `isGreatest_outputPower`, no other user) was deleted.
-/

noncomputable section

namespace powerlib.WPT.LossyLimits

open Complex ComplexConjugate CurrentLimits

variable (w : Passive.Coupled) (ω : ℝ)

/-- The secondary bridge voltage of largest output power, `v⋆ = min(ρ₂, |ωM|ρ₁/(2R₁))`. -/
def optimalVoltage (ρ₁ ρ₂ : ℝ) : ℝ := min ρ₂ (|ω * w.M| * ρ₁ / (2 * w.primary.R))

/-- The secondary bridge phasor of magnitude `v` in quadrature with a real primary phasor,
ahead by `sgn(ωM)·90°`: `V₂ = j v sgn(ωM)`. -/
def quadraturePhasor (v : ℝ) : ℂ := I * ((v * (ω * w.M / |ω * w.M|) : ℝ) : ℂ)

/-- The secondary bridge phasor of largest output power, `V₂ = j v⋆ sgn(ωM)`: the quadrature
phasor of magnitude `v⋆`. -/
def optimalPhasor (ρ₁ ρ₂ : ℝ) : ℂ := quadraturePhasor w ω (optimalVoltage w ω ρ₁ ρ₂)

/-- The quadrature phasor has magnitude `|v|`: `‖j v sgn(ωM)‖ = |v|` (`ωM ≠ 0`). -/
@[tmio M, powerlib_domain] theorem norm_quadraturePhasor (v : ℝ) (hm : ω * w.M ≠ 0) :
    ‖quadraturePhasor w ω v‖ = |v| := by
  have hma : 0 < |ω * w.M| := abs_pos.mpr hm
  rw [quadraturePhasor, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_div, abs_abs, div_self hma.ne', mul_one]

/-- The largest output power of the lossy resonant link: `(|ωM|ρ₁ρ₂ − R₁ρ₂²)/Δ` when the
secondary bridge cannot exceed the vertex `|ωM|ρ₁/(2R₁)` (`2R₁ρ₂ ≤ |ωM|ρ₁`), else
`(ωM)²ρ₁²/(4R₁Δ)`. -/
def outputLimit (ρ₁ ρ₂ : ℝ) : ℝ :=
  if 2 * w.primary.R * ρ₂ ≤ |ω * w.M| * ρ₁ then
    (|ω * w.M| * ρ₁ * ρ₂ - w.primary.R * ρ₂ ^ 2) / determinant w ω
  else (ω * w.M) ^ 2 * ρ₁ ^ 2 / (4 * w.primary.R * determinant w ω)

/-- The output power of the resonant link, `−Re(V₂ Ī₂) = (ωM Im(V₂ V̄₁) − R₁‖V₂‖²)/Δ`. -/
@[tmio M, powerlib_domain] theorem outputPower_eq {V₁ V₂ I₁ I₂ : ℂ}
    (hX₁ : w.primary.reactance ω = 0) (hX₂ : w.secondary.reactance ω = 0)
    (hΔ : determinant w ω ≠ 0) (h : Driven w ω V₁ V₂ I₁ I₂) :
    -(V₂ * conj I₂).re =
      (ω * w.M * (V₂ * conj V₁).im - w.primary.R * ‖V₂‖ ^ 2) / determinant w ω := by
  rw [(currents_eq w ω hX₁ hX₂ hΔ h).2, map_div₀, Complex.conj_ofReal, mul_div_assoc',
    Complex.div_ofReal_re, ← neg_div, Complex.sq_norm]
  congr 1
  simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

/-- The limit in terms of the optimal secondary voltage `v⋆`:
`outputLimit = (|ωM|ρ₁v⋆ − R₁v⋆²)/Δ`. -/
@[tmio M, powerlib_domain] theorem outputLimit_eq {ρ₁ ρ₂ : ℝ} (hR₁ : 0 < w.primary.R) :
    outputLimit w ω ρ₁ ρ₂ =
      (|ω * w.M| * ρ₁ * optimalVoltage w ω ρ₁ ρ₂ -
        w.primary.R * optimalVoltage w ω ρ₁ ρ₂ ^ 2) / determinant w ω := by
  unfold outputLimit optimalVoltage
  split_ifs with hc
  · rw [min_eq_left ((le_div_iff₀ (by positivity)).2 (by linarith))]
  · rw [min_eq_right ((div_le_iff₀ (by positivity)).2 (by linarith)), ← div_div]
    congr 1
    field_simp
    rw [sq_abs]
    ring

/-! ## The link at any tuning -/

/-- The complex determinant `Δc = Z₁Z₂ + (ωM)²` of the link at any tuning, with the branch
impedances `Z_k = R_k + jX_k(ω)`. -/
def complexDeterminant : ℂ :=
  (w.primary.R + w.primary.reactance ω * I) * (w.secondary.R + w.secondary.reactance ω * I) +
    ((ω * w.M : ℝ) : ℂ) ^ 2

/-- The conductance `κ = Re(Z₁/Δc)` the secondary bridge sees with the primary bridge at zero
voltage. -/
def secondaryConductance : ℝ :=
  ((w.primary.R + w.primary.reactance ω * I) / complexDeterminant w ω).re

/-- The secondary bridge voltage of largest output power of the detuned link,
`v⋆ = min(ρ₂, |ωM|ρ₁/(2‖Δc‖κ))`. -/
def detunedVoltage (ρ₁ ρ₂ : ℝ) : ℝ :=
  min ρ₂ (|ω * w.M| * ρ₁ / (2 * ‖complexDeterminant w ω‖ * secondaryConductance w ω))

/-- The secondary bridge phasor of largest output power of the detuned link,
`V₂ = j v⋆ sgn(ωM) conj(Δc)/‖Δc‖`. -/
def detunedPhasor (ρ₁ ρ₂ : ℝ) : ℂ :=
  quadraturePhasor w ω (detunedVoltage w ω ρ₁ ρ₂) * conj (complexDeterminant w ω) /
    (‖complexDeterminant w ω‖ : ℂ)

/-- The largest output power of the detuned link, `|ωM|ρ₁v⋆/‖Δc‖ − κv⋆²`. -/
def detunedLimit (ρ₁ ρ₂ : ℝ) : ℝ :=
  |ω * w.M| * ρ₁ * detunedVoltage w ω ρ₁ ρ₂ / ‖complexDeterminant w ω‖ -
    secondaryConductance w ω * detunedVoltage w ω ρ₁ ρ₂ ^ 2

/-- At resonance the complex determinant is the real one: `Δc = R₁R₂ + (ωM)² = Δ`. -/
@[tmio M, powerlib_domain] theorem complexDeterminant_of_tuned
    (hX₁ : w.primary.reactance ω = 0) (hX₂ : w.secondary.reactance ω = 0) :
    complexDeterminant w ω = (determinant w ω : ℂ) := by
  rw [complexDeterminant, hX₁, hX₂, determinant]
  push_cast
  ring

/-- The currents of the link at any tuning: `I₁ = (Z₂V₁ − jωM V₂)/Δc`,
`I₂ = (Z₁V₂ − jωM V₁)/Δc`. -/
@[tmio M, powerlib_domain] theorem detunedCurrents_eq {V₁ V₂ I₁ I₂ : ℂ}
    (hΔ : complexDeterminant w ω ≠ 0) (h : Driven w ω V₁ V₂ I₁ I₂) :
    I₁ = ((w.secondary.R + w.secondary.reactance ω * I) * V₁ - ((ω * w.M : ℝ) : ℂ) * I * V₂) /
        complexDeterminant w ω ∧
      I₂ = ((w.primary.R + w.primary.reactance ω * I) * V₂ - ((ω * w.M : ℝ) : ℂ) * I * V₁) /
        complexDeterminant w ω := by
  obtain ⟨h1, h2⟩ := (driven_iff w ω V₁ V₂ I₁ I₂).mp h
  constructor
  · rw [eq_div_iff hΔ, complexDeterminant]
    linear_combination (-((w.secondary.R : ℂ) + w.secondary.reactance ω * I)) * h1 +
      (((ω * w.M : ℝ) : ℂ) * I) * h2 + (((ω * w.M : ℝ) : ℂ) ^ 2 * I₁) * I_sq
  · rw [eq_div_iff hΔ, complexDeterminant]
    linear_combination (((ω * w.M : ℝ) : ℂ) * I) * h1 +
      (-((w.primary.R : ℂ) + w.primary.reactance ω * I)) * h2 +
      (((ω * w.M : ℝ) : ℂ) ^ 2 * I₂) * I_sq

/-- The currents `(Z₂V₁ − jωM V₂)/Δc`, `(Z₁V₂ − jωM V₁)/Δc` solve the link at any tuning. -/
@[tmio M, powerlib_domain] theorem driven_detunedCurrents (V₁ V₂ : ℂ)
    (hΔ : complexDeterminant w ω ≠ 0) :
    Driven w ω V₁ V₂
      (((w.secondary.R + w.secondary.reactance ω * I) * V₁ - ((ω * w.M : ℝ) : ℂ) * I * V₂) /
        complexDeterminant w ω)
      (((w.primary.R + w.primary.reactance ω * I) * V₂ - ((ω * w.M : ℝ) : ℂ) * I * V₁) /
        complexDeterminant w ω) := by
  rw [driven_iff]
  constructor
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, eq_div_iff hΔ, complexDeterminant]
    linear_combination (((ω * w.M : ℝ) : ℂ) ^ 2 * V₁) * I_sq
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, eq_div_iff hΔ, complexDeterminant]
    linear_combination (((ω * w.M : ℝ) : ℂ) ^ 2 * V₂) * I_sq

/-- `Re(Z₁ conj Δc) = (R₁² + X₁²)R₂ + (ωM)²R₁`. -/
@[tmio M, powerlib_domain] private theorem re_mul_conj_complexDeterminant :
    (((w.primary.R : ℂ) + w.primary.reactance ω * I) * conj (complexDeterminant w ω)).re =
      (w.primary.R ^ 2 + w.primary.reactance ω ^ 2) * w.secondary.R +
        (ω * w.M) ^ 2 * w.primary.R := by
  simp only [complexDeterminant, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, sq]
  ring

/-- The secondary conductance in closed form: `κ = ((R₁² + X₁²)R₂ + (ωM)²R₁)/‖Δc‖²`. -/
@[tmio M, powerlib_domain] theorem secondaryConductance_eq :
    secondaryConductance w ω =
      ((w.primary.R ^ 2 + w.primary.reactance ω ^ 2) * w.secondary.R +
        (ω * w.M) ^ 2 * w.primary.R) / normSq (complexDeterminant w ω) := by
  rw [← re_mul_conj_complexDeterminant, secondaryConductance, Complex.div_re, ← add_div]
  congr 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- With a lossy primary, `R₁ > 0`, a nonnegative secondary resistance and `ωM ≠ 0`, the link is
nonsingular at every tuning: `Δc ≠ 0`. -/
@[tmio M, powerlib_domain] theorem complexDeterminant_ne_zero (hR₁ : 0 < w.primary.R)
    (hR₂ : 0 ≤ w.secondary.R) (hm : ω * w.M ≠ 0) : complexDeterminant w ω ≠ 0 := by
  intro h0
  have e := re_mul_conj_complexDeterminant w ω
  rw [h0, map_zero, mul_zero, Complex.zero_re] at e
  have : 0 < (w.primary.R ^ 2 + w.primary.reactance ω ^ 2) * w.secondary.R +
      (ω * w.M) ^ 2 * w.primary.R := by positivity
  linarith

/-- With `R₁ > 0`, `R₂ ≥ 0` and `ωM ≠ 0` the secondary conductance is positive at every
tuning. -/
@[tmio M, powerlib_domain] theorem secondaryConductance_pos (hR₁ : 0 < w.primary.R)
    (hR₂ : 0 ≤ w.secondary.R) (hm : ω * w.M ≠ 0) : 0 < secondaryConductance w ω := by
  rw [secondaryConductance_eq]
  exact div_pos (by positivity)
    (Complex.normSq_pos.mpr (complexDeterminant_ne_zero w ω hR₁ hR₂ hm))

/-- The output power of the link at any tuning:
`−Re(V₂ Ī₂) = −κ‖V₂‖² − ωM Re(j V₂ V̄₁/conj Δc)`. -/
@[tmio M, powerlib_domain] theorem detunedOutputPower_eq {V₁ V₂ I₁ I₂ : ℂ}
    (hΔ : complexDeterminant w ω ≠ 0) (h : Driven w ω V₁ V₂ I₁ I₂) :
    -(V₂ * conj I₂).re = -(secondaryConductance w ω * ‖V₂‖ ^ 2) -
      ω * w.M * (I * V₂ * conj V₁ / conj (complexDeterminant w ω)).re := by
  have hΔ' : conj (complexDeterminant w ω) ≠ 0 := (map_ne_zero _).mpr hΔ
  have e : V₂ * conj I₂ =
      conj (((w.primary.R : ℂ) + w.primary.reactance ω * I) / complexDeterminant w ω) *
          (V₂ * conj V₂) +
        ((ω * w.M : ℝ) : ℂ) * (I * V₂ * conj V₁ / conj (complexDeterminant w ω)) := by
    rw [(detunedCurrents_eq w ω hΔ h).2, map_div₀, map_div₀]
    field_simp
    simp only [map_sub, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [e, Complex.add_re, Complex.mul_conj, Complex.re_mul_ofReal, Complex.conj_re,
    Complex.re_ofReal_mul, ← Complex.sq_norm, secondaryConductance]
  ring

/-- At any tuning the output power is at most
`−Re(V₂ Ī₂) ≤ |ωM|‖V₁‖‖V₂‖/‖Δc‖ − κ‖V₂‖²`. -/
@[tmio M, powerlib_domain] theorem detunedOutputPower_le_quadratic {V₁ V₂ I₁ I₂ : ℂ}
    (hΔ : complexDeterminant w ω ≠ 0) (h : Driven w ω V₁ V₂ I₁ I₂) :
    -(V₂ * conj I₂).re ≤ |ω * w.M| * ‖V₁‖ * ‖V₂‖ / ‖complexDeterminant w ω‖ -
      secondaryConductance w ω * ‖V₂‖ ^ 2 := by
  rw [detunedOutputPower_eq w ω hΔ h]
  set x := I * V₂ * conj V₁ / conj (complexDeterminant w ω)
  have hx : -(ω * w.M * x.re) ≤ |ω * w.M| * ‖V₁‖ * ‖V₂‖ / ‖complexDeterminant w ω‖ :=
    calc -(ω * w.M * x.re) ≤ |ω * w.M * x.re| := neg_le_abs _
      _ = |ω * w.M| * |x.re| := abs_mul _ _
      _ ≤ |ω * w.M| * ‖x‖ := by gcongr; exact Complex.abs_re_le_norm _
      _ = |ω * w.M| * ‖V₁‖ * ‖V₂‖ / ‖complexDeterminant w ω‖ := by
        rw [norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_conj, Complex.norm_conj]
        ring
  linarith

/-- The concave parabola `a v − k v²` on `v ≤ ρ` is largest at `min(ρ, a/(2k))`. -/
@[tmio T, powerlib_foundation] private theorem le_parabola_max {a k ρ v : ℝ} (hk : 0 < k)
    (hv : v ≤ ρ) :
    a * v - k * v ^ 2 ≤ a * min ρ (a / (2 * k)) - k * min ρ (a / (2 * k)) ^ 2 := by
  rcases le_total ρ (a / (2 * k)) with hc | hc
  · rw [min_eq_left hc]
    have h2 : 2 * k * ρ ≤ a := by rwa [le_div_iff₀ (by positivity), mul_comm] at hc
    have h3 : 0 ≤ a - k * (ρ + v) := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hv) h3]
  · rw [min_eq_right hc]
    have hat : a = 2 * k * (a / (2 * k)) := by field_simp
    set t := a / (2 * k)
    rw [hat]
    nlinarith [mul_nonneg hk.le (sq_nonneg (t - v))]

/-- Every admissible operating point of the link at any tuning with `κ > 0` delivers at most
`−Re(V₂ Ī₂) ≤ detunedLimit w ω ρ₁ ρ₂`. -/
@[tmio M, powerlib_domain] theorem detunedOutputPower_le {V₁ V₂ I₁ I₂ : ℂ} {ρ₁ ρ₂ : ℝ}
    (hΔ : complexDeterminant w ω ≠ 0) (hκ : 0 < secondaryConductance w ω)
    (h : Driven w ω V₁ V₂ I₁ I₂) (h₁ : ‖V₁‖ ≤ ρ₁) (h₂ : ‖V₂‖ ≤ ρ₂) :
    -(V₂ * conj I₂).re ≤ detunedLimit w ω ρ₁ ρ₂ := by
  have hq := detunedOutputPower_le_quadratic w ω hΔ h
  have hD : 0 < ‖complexDeterminant w ω‖ := norm_pos_iff.mpr hΔ
  set a := |ω * w.M| * ρ₁ / ‖complexDeterminant w ω‖
  have hv : |ω * w.M| * ‖V₁‖ * ‖V₂‖ / ‖complexDeterminant w ω‖ ≤ a * ‖V₂‖ := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hD.le
    have := mul_le_mul_of_nonneg_left h₁ (abs_nonneg (ω * w.M))
    nlinarith [norm_nonneg V₂]
  have hpar := le_parabola_max (a := a) hκ h₂
  have hvs : detunedVoltage w ω ρ₁ ρ₂ = min ρ₂ (a / (2 * secondaryConductance w ω)) := by
    rw [detunedVoltage, div_div]
    ring_nf
  have hlim : detunedLimit w ω ρ₁ ρ₂ = a * detunedVoltage w ω ρ₁ ρ₂ -
      secondaryConductance w ω * detunedVoltage w ω ρ₁ ρ₂ ^ 2 := by
    rw [detunedLimit, div_mul_eq_mul_div]
  rw [hlim, hvs]
  linarith

@[tmio M, powerlib_domain] private theorem norm_detunedPhasor {ρ₁ ρ₂ : ℝ}
    (hΔ : complexDeterminant w ω ≠ 0) (hm : ω * w.M ≠ 0) :
    ‖detunedPhasor w ω ρ₁ ρ₂‖ = |detunedVoltage w ω ρ₁ ρ₂| := by
  have hD : 0 < ‖complexDeterminant w ω‖ := norm_pos_iff.mpr hΔ
  rw [detunedPhasor, norm_div, norm_mul, norm_quadraturePhasor w ω _ hm, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD, mul_div_assoc, div_self hD.ne', mul_one]

/-- The detuned optimum delivers the limit: with `ωM ≠ 0` the bridge phasors `V₁ = ρ₁`,
`V₂ = j v⋆ sgn(ωM) conj(Δc)/‖Δc‖` deliver `−Re(V₂ Ī₂) = detunedLimit`. -/
@[tmio M, powerlib_domain] theorem detunedOutputPower_optimum {I₁ I₂ : ℂ} {ρ₁ ρ₂ : ℝ}
    (hΔ : complexDeterminant w ω ≠ 0) (hm : ω * w.M ≠ 0)
    (h : Driven w ω ρ₁ (detunedPhasor w ω ρ₁ ρ₂) I₁ I₂) :
    -(detunedPhasor w ω ρ₁ ρ₂ * conj I₂).re = detunedLimit w ω ρ₁ ρ₂ := by
  have hΔ' : conj (complexDeterminant w ω) ≠ 0 := (map_ne_zero _).mpr hΔ
  have hs : ω * w.M * (ω * w.M / |ω * w.M|) = |ω * w.M| := by
    rw [← mul_div_assoc, ← abs_mul_abs_self, mul_self_div_self]
  have hx : I * detunedPhasor w ω ρ₁ ρ₂ * conj (ρ₁ : ℂ) / conj (complexDeterminant w ω) =
      ((-(ρ₁ * detunedVoltage w ω ρ₁ ρ₂ * (ω * w.M / |ω * w.M|)) /
        ‖complexDeterminant w ω‖ : ℝ) : ℂ) := by
    rw [div_eq_iff hΔ', detunedPhasor, quadraturePhasor, Complex.conj_ofReal]
    push_cast
    linear_combination ((detunedVoltage w ω ρ₁ ρ₂ : ℂ) * ((ω : ℂ) * w.M / (|ω * w.M| : ℝ)) *
      conj (complexDeterminant w ω) * ρ₁ / ‖complexDeterminant w ω‖) * I_sq
  rw [detunedOutputPower_eq w ω hΔ h, hx, Complex.ofReal_re, norm_detunedPhasor w ω hΔ hm,
    sq_abs, detunedLimit]
  linear_combination (ρ₁ * detunedVoltage w ω ρ₁ ρ₂ / ‖complexDeterminant w ω‖) * hs

/-- The exact largest output power of the link at any tuning: with `Δc ≠ 0`, `κ > 0` and
`ωM ≠ 0`, `detunedLimit w ω ρ₁ ρ₂` is the greatest `−Re(V₂ Ī₂)` over all operating points with
`‖V₁‖ ≤ ρ₁`, `‖V₂‖ ≤ ρ₂`. -/
@[tmio M, powerlib_domain] theorem isGreatest_detunedOutputPower {ρ₁ ρ₂ : ℝ}
    (hΔ : complexDeterminant w ω ≠ 0) (hκ : 0 < secondaryConductance w ω) (hm : ω * w.M ≠ 0)
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    IsGreatest {P : ℝ | ∃ V₁ V₂ I₁ I₂ : ℂ, ‖V₁‖ ≤ ρ₁ ∧ ‖V₂‖ ≤ ρ₂ ∧ Driven w ω V₁ V₂ I₁ I₂ ∧
        P = -(V₂ * conj I₂).re} (detunedLimit w ω ρ₁ ρ₂) := by
  constructor
  · have hd := driven_detunedCurrents w ω (ρ₁ : ℂ) (detunedPhasor w ω ρ₁ ρ₂) hΔ
    have hD : 0 < ‖complexDeterminant w ω‖ := norm_pos_iff.mpr hΔ
    have hv0 : 0 ≤ detunedVoltage w ω ρ₁ ρ₂ :=
      le_min hρ₂ (div_nonneg (mul_nonneg (abs_nonneg _) hρ₁) (by positivity))
    refine ⟨ρ₁, detunedPhasor w ω ρ₁ ρ₂, _, _, ?_, ?_, hd,
      (detunedOutputPower_optimum w ω hΔ hm hd).symm⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ₁]
    · rw [norm_detunedPhasor w ω hΔ hm, abs_of_nonneg hv0]
      exact min_le_left _ _
  · rintro P ⟨V₁, V₂, I₁, I₂, h₁, h₂, h, rfl⟩
    exact detunedOutputPower_le w ω hΔ hκ h h₁ h₂

/-- At resonance the secondary conductance is `κ = R₁/Δ`. -/
@[tmio M, powerlib_domain] theorem secondaryConductance_of_tuned
    (hX₁ : w.primary.reactance ω = 0) (hX₂ : w.secondary.reactance ω = 0) :
    secondaryConductance w ω = w.primary.R / determinant w ω := by
  rw [secondaryConductance, complexDeterminant_of_tuned w ω hX₁ hX₂, hX₁, Complex.ofReal_zero,
    zero_mul, add_zero, Complex.div_ofReal_re, Complex.ofReal_re]

/-- Consistency with the resonant link: at resonance, with `R₁ > 0` and `Δ > 0`, the detuned limit
is the resonant limit, `detunedLimit = outputLimit` (there `Δc = Δ` and `κ = R₁/Δ`). -/
@[tmio M, powerlib_domain] theorem detunedLimit_of_tuned {ρ₁ ρ₂ : ℝ}
    (hX₁ : w.primary.reactance ω = 0) (hX₂ : w.secondary.reactance ω = 0)
    (hR₁ : 0 < w.primary.R) (hΔ : 0 < determinant w ω) :
    detunedLimit w ω ρ₁ ρ₂ = outputLimit w ω ρ₁ ρ₂ := by
  have hc := complexDeterminant_of_tuned w ω hX₁ hX₂
  have hn : ‖complexDeterminant w ω‖ = determinant w ω := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
  have hκ := secondaryConductance_of_tuned w ω hX₁ hX₂
  have hv : detunedVoltage w ω ρ₁ ρ₂ = optimalVoltage w ω ρ₁ ρ₂ := by
    rw [detunedVoltage, optimalVoltage, hn, hκ]
    congr 1
    field_simp
  rw [outputLimit_eq w ω hR₁, detunedLimit, hn, hκ, hv]
  ring

/-! ## The resonant limit: the tuned instance -/

/-- Every admissible operating point of the lossy resonant link delivers at most
`outputLimit`: `−Re(V₂ Ī₂) ≤ outputLimit w ω ρ₁ ρ₂` (`detunedOutputPower_le` at resonance,
`detunedLimit_of_tuned`). -/
@[tmio M, powerlib_domain] theorem outputPower_le {V₁ V₂ I₁ I₂ : ℂ} {ρ₁ ρ₂ : ℝ}
    (hX₁ : w.primary.reactance ω = 0) (hX₂ : w.secondary.reactance ω = 0)
    (hR₁ : 0 < w.primary.R) (hΔ : 0 < determinant w ω) (h : Driven w ω V₁ V₂ I₁ I₂)
    (h₁ : ‖V₁‖ ≤ ρ₁) (h₂ : ‖V₂‖ ≤ ρ₂) :
    -(V₂ * conj I₂).re ≤ outputLimit w ω ρ₁ ρ₂ := by
  rw [← detunedLimit_of_tuned w ω hX₁ hX₂ hR₁ hΔ]
  exact detunedOutputPower_le w ω
    (by rw [complexDeterminant_of_tuned w ω hX₁ hX₂]; exact_mod_cast hΔ.ne')
    (by rw [secondaryConductance_of_tuned w ω hX₁ hX₂]; exact div_pos hR₁ hΔ) h h₁ h₂

/-- The exact largest output power of the lossy resonant link: `outputLimit w ω ρ₁ ρ₂` is the
greatest `−Re(V₂ Ī₂)` over all operating points with `‖V₁‖ ≤ ρ₁`, `‖V₂‖ ≤ ρ₂`
(`isGreatest_detunedOutputPower` at resonance, `detunedLimit_of_tuned`). -/
@[tmio M, powerlib_domain] theorem isGreatest_outputPower {ρ₁ ρ₂ : ℝ}
    (hX₁ : w.primary.reactance ω = 0) (hX₂ : w.secondary.reactance ω = 0)
    (hR₁ : 0 < w.primary.R) (hΔ : 0 < determinant w ω) (hm : ω * w.M ≠ 0)
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    IsGreatest {P : ℝ | ∃ V₁ V₂ I₁ I₂ : ℂ, ‖V₁‖ ≤ ρ₁ ∧ ‖V₂‖ ≤ ρ₂ ∧ Driven w ω V₁ V₂ I₁ I₂ ∧
        P = -(V₂ * conj I₂).re} (outputLimit w ω ρ₁ ρ₂) := by
  rw [← detunedLimit_of_tuned w ω hX₁ hX₂ hR₁ hΔ]
  exact isGreatest_detunedOutputPower w ω
    (by rw [complexDeterminant_of_tuned w ω hX₁ hX₂]; exact_mod_cast hΔ.ne')
    (by rw [secondaryConductance_of_tuned w ω hX₁ hX₂]; exact div_pos hR₁ hΔ) hm hρ₁ hρ₂

/-- The output power at the optimum `V₁ = ρ₁`, `V₂ = j v⋆ sgn(ωM)`:
`−Re(V₂ Ī₂) = (|ωM|ρ₁v⋆ − R₁v⋆²)/Δ`. -/
@[tmio M, powerlib_domain] theorem outputPower_optimum {I₁ I₂ : ℂ} {ρ₁ ρ₂ : ℝ}
    (hX₁ : w.primary.reactance ω = 0) (hX₂ : w.secondary.reactance ω = 0)
    (hΔ : determinant w ω ≠ 0) (hm : ω * w.M ≠ 0)
    (h : Driven w ω ρ₁ (optimalPhasor w ω ρ₁ ρ₂) I₁ I₂) :
    -(optimalPhasor w ω ρ₁ ρ₂ * conj I₂).re =
      (|ω * w.M| * ρ₁ * optimalVoltage w ω ρ₁ ρ₂ -
        w.primary.R * optimalVoltage w ω ρ₁ ρ₂ ^ 2) / determinant w ω := by
  rw [outputPower_eq w ω hX₁ hX₂ hΔ h]
  set m := ω * w.M
  set v := optimalVoltage w ω ρ₁ ρ₂
  have hs : m * (m / |m|) = |m| := by
    rw [← mul_div_assoc, ← abs_mul_abs_self, mul_self_div_self]
  have hs2 : (m / |m|) ^ 2 = 1 := by
    rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hm)]
  have him : m * (optimalPhasor w ω ρ₁ ρ₂ * conj (ρ₁ : ℂ)).im = |m| * ρ₁ * v := by
    simp only [optimalPhasor, quadraturePhasor, Complex.conj_ofReal, Complex.mul_im,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (v * ρ₁) * hs
  have hn : ‖optimalPhasor w ω ρ₁ ρ₂‖ ^ 2 = v ^ 2 := by
    rw [optimalPhasor, quadraturePhasor, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, mul_pow, hs2, mul_one]
  rw [him, hn]

/-- The input power at the optimum `V₁ = ρ₁`, `V₂ = j v⋆ sgn(ωM)`: the primary current is the
real `(R₂ρ₁ + |ωM|v⋆)/Δ`, so `Re(V₁ Ī₁) = ρ₁(R₂ρ₁ + |ωM|v⋆)/Δ`. -/
@[tmio M, powerlib_domain] theorem inputPower_at_optimum {I₁ I₂ : ℂ} {ρ₁ ρ₂ : ℝ}
    (hX₁ : w.primary.reactance ω = 0) (hX₂ : w.secondary.reactance ω = 0)
    (hΔ : determinant w ω ≠ 0) (h : Driven w ω ρ₁ (optimalPhasor w ω ρ₁ ρ₂) I₁ I₂) :
    ((ρ₁ : ℂ) * conj I₁).re =
      ρ₁ * (w.secondary.R * ρ₁ + |ω * w.M| * optimalVoltage w ω ρ₁ ρ₂) / determinant w ω := by
  rw [(currents_eq w ω hX₁ hX₂ hΔ h).1, map_div₀, Complex.conj_ofReal, mul_div_assoc',
    Complex.div_ofReal_re]
  congr 1
  set m := ω * w.M
  set v := optimalVoltage w ω ρ₁ ρ₂
  have hs : m * (m / |m|) = |m| := by
    rw [← mul_div_assoc, ← abs_mul_abs_self, mul_self_div_self]
  simp only [optimalPhasor, quadraturePhasor, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  linear_combination (ρ₁ * v) * hs

/-- The efficiency at the optimum:
`−Re(V₂ Ī₂)/Re(V₁ Ī₁) = (|ωM|ρ₁v⋆ − R₁v⋆²)/(ρ₁(R₂ρ₁ + |ωM|v⋆))`. -/
@[tmio M, powerlib_domain] theorem efficiency_at_optimum {I₁ I₂ : ℂ} {ρ₁ ρ₂ : ℝ}
    (hX₁ : w.primary.reactance ω = 0) (hX₂ : w.secondary.reactance ω = 0)
    (hΔ : determinant w ω ≠ 0) (hm : ω * w.M ≠ 0)
    (h : Driven w ω ρ₁ (optimalPhasor w ω ρ₁ ρ₂) I₁ I₂) :
    -(optimalPhasor w ω ρ₁ ρ₂ * conj I₂).re / ((ρ₁ : ℂ) * conj I₁).re =
      (|ω * w.M| * ρ₁ * optimalVoltage w ω ρ₁ ρ₂ - w.primary.R * optimalVoltage w ω ρ₁ ρ₂ ^ 2) /
        (ρ₁ * (w.secondary.R * ρ₁ + |ω * w.M| * optimalVoltage w ω ρ₁ ρ₂)) := by
  rw [outputPower_optimum w ω hX₁ hX₂ hΔ hm h, inputPower_at_optimum w ω hX₁ hX₂ hΔ h,
    div_div_div_cancel_right₀ hΔ]

/-- When the secondary bridge reaches the vertex, `|ωM|ρ₁ < 2R₁ρ₂`, the efficiency at the optimum is
`(ωM)²/(2(2R₁R₂ + (ωM)²))`, at most `1/2`. -/
@[tmio M, powerlib_domain] theorem efficiency_at_vertex {I₁ I₂ : ℂ} {ρ₁ ρ₂ : ℝ}
    (hX₁ : w.primary.reactance ω = 0) (hX₂ : w.secondary.reactance ω = 0)
    (hR₁ : 0 < w.primary.R) (hR₂ : 0 ≤ w.secondary.R) (hm : ω * w.M ≠ 0) (hρ₁ : 0 < ρ₁)
    (hc : |ω * w.M| * ρ₁ < 2 * w.primary.R * ρ₂)
    (h : Driven w ω ρ₁ (optimalPhasor w ω ρ₁ ρ₂) I₁ I₂) :
    -(optimalPhasor w ω ρ₁ ρ₂ * conj I₂).re / ((ρ₁ : ℂ) * conj I₁).re =
        (ω * w.M) ^ 2 / (2 * (2 * w.primary.R * w.secondary.R + (ω * w.M) ^ 2)) ∧
      (ω * w.M) ^ 2 / (2 * (2 * w.primary.R * w.secondary.R + (ω * w.M) ^ 2)) ≤ 1 / 2 := by
  have hm2 : 0 < (ω * w.M) ^ 2 := by positivity
  have hΔ : 0 < determinant w ω := by
    unfold determinant
    positivity
  have hD : 0 < 2 * w.primary.R * w.secondary.R + (ω * w.M) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [efficiency_at_optimum w ω hX₁ hX₂ hΔ.ne' hm h, optimalVoltage,
      min_eq_right ((div_le_iff₀ (by positivity)).2 (by linarith)), ← sq_abs (ω * w.M)]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    ring
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hR₁.le hR₂]

end powerlib.WPT.LossyLimits
