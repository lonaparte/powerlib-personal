import theorem.ParametricResonance.CombinationSignature
import theorem.GridTiedConverter.GFL.Parametric.AngleModulation
import theorem.GridTiedConverter.GFM.DroopPump

/-! # Parametric signature of converter tongue modes: half-integer content and rule P½

The rule P½ of `LTI.FrequencyExclusion` and the tongue statement
`ParametricResonance.CombinationSignature.tongue_signature` applied to two converter models of the
base: the grid-following converter with PLL and dc-voltage loop under a grid-angle modulation
(`GFL.Parametric.AngleModulation`), whose variational system along a periodic trajectory is
`η̇ = J_p(γ(t)) η`, and the grid-forming droop core (`GFM.DroopPump`), whose variational system
along a trajectory is `η̇ = J(K(t)) η` with the pumped synchronizing stiffness `K(t) = P'(Ψ(t))`.
For a tongue multiplier `μ ≤ −1` the variational mode carries half-integer content, and the record
is classified parametric: it is not reproduced by any Hurwitz LTI model (for instance the stable
small-signal model `A₀`) with any `T`-periodic injection.

Model boundary.
* GFL: the four-state model of `GFL.Parametric.AngleModulation` (`jac` is `J_p`), a continuous
  `T`-periodic trajectory `γ` with `v_dc ≠ 0` (for instance the forced response `orbit_angle`,
  which assumes `A₀` Hurwitz).
* GFM: the droop core `GFM.DroopCore` with Jacobian `jacobian K 0` (`jacAt`), a continuous
  `T`-periodic stiffness `K(t)`; network dynamics, inner loops and limits excluded as in the base.
* The real multiplier `μ ≤ −1` with a real eigenvector, a hypothesis of the statements here, holds
  for the forced orbits inside the 2:1 tongue (`TongueRealMultiplier.orbit_real_multiplier`,
  `smooth_orbit_real_multiplier_vec`, `orbit_phasor_port_real_multiplier`); the converter
  instances without the hypothesis are `ConverterTongueMultiplier.gfl_chart_real_multiplier`,
  `gfl_grid_tongue_mode`, `droop_voltage_tongue_mode`.
* Records are the variational modes themselves; no measured record (Rules §2a).

Source: IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.1, §3.4–§3.5;
ENTSO-E/WindEurope Technical Group on Forced Oscillations, Report (2026) (converter-driven
oscillations); the models and sources of `GFL.Parametric.AngleModulation` (KTH slides, 2026-11-27)
and `GFM.DroopPump` (report `GFM_five_unified_A0A1_Gamma`, 2026-11-07, §3).

Results.
* `continuous_gfl_jac` — `t ↦ J_p(γ(t))` is continuous along a continuous trajectory with
  `v_dc ≠ 0`.
* `gfl_tongue_signature` — GFL tongue mode: nonzero half-integer coefficient, no integer one, not
  reproduced by any Hurwitz LTI model `ẋ = A' x + B u` (in particular `A₀` when it is Hurwitz)
  with a `T`-periodic `u` and state growth at most `e^{ρt}`.
* `droop_tongue_signature` — the same for the droop pump of the GFM droop core and every Hurwitz
  LTI model (in particular the frozen core `J(K₀)`).

The module sits with the classification rules of `PowerSystem/ForcedOscillation` (the layer table
registers no module directly under `theorem/GridTiedConverter`).

Corrections.
None.
-/

noncomputable section
namespace powerlib.ForcedOscillation.ConverterSignature

open Matrix Set Function
open powerlib.Periodic (monodromy transition)
open powerlib.SpecialFunctions.PeriodicWaves (coeff)
open powerlib.ParametricResonance.CombinationSignature (tongue_signature tongue_not_hurwitz)

variable {T : ℝ}

/-! ## Grid-following converter: PLL and dc-voltage loop under a grid-angle modulation -/

/-- The GFL Jacobian `J_p` along a continuous trajectory with `v_dc ≠ 0` is continuous in time. -/
@[tmio M, powerlib_domain] theorem continuous_gfl_jac (p : GFL.Parametric.AngleModulation.Params)
    {γ : ℝ → Fin 4 → ℝ} (hγ : Continuous γ) (hdc : ∀ t, γ t 2 ≠ 0) :
    Continuous fun t => p.jac (γ t) := by
  have h0 : Continuous fun t => γ t 0 := (continuous_apply 0).comp hγ
  have h2 : Continuous fun t => γ t 2 := (continuous_apply 2).comp hγ
  have h3 : Continuous fun t => γ t 3 := (continuous_apply 3).comp hγ
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [GFL.Parametric.AngleModulation.Params.jac, GFL.Parametric.AngleModulation.Params.idv,
      Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.tail_cons] <;>
    fun_prop (disch := first | exact hdc | exact fun x => pow_ne_zero _ (hdc x) | exact hdc _ |
      exact pow_ne_zero _ (hdc _))

/-- **GFL tongue mode: half-integer content, rule P½ verdict.** Let `γ` be a continuous
`T`-periodic trajectory of the GFL converter of `GFL.Parametric.AngleModulation` with `v_dc ≠ 0`
(for instance its forced periodic response `orbit_angle` to the grid-angle modulation), and let the
variational system `η̇ = J_p(γ(t)) η` have a tongue multiplier `μ ≤ −1` with real eigenvector
`w ≠ 0`; `ρ = ln(−μ)/T`. Then the variational mode `η(t) = Φ(t, 0) w`
* has a nonzero half-integer coefficient of `e^{−ρt} η` over `[0, 2T]` and no integer one;
* is not reproduced by any LTI model `ẋ = A' x + B u`, `η = C x + D u` with a Hurwitz state
  matrix `A'` of any dimension (for instance the nominal small-signal model `A₀` when it is
  Hurwitz, as in the base's orbit statements), a continuous `T`-periodic injection `u` and state
  growth at most `e^{ρt}`; more generally every LTI explanation has an eigenvalue on
  `ρ + i(ℤ + ½)Ω` (`CombinationSignature.tongue_signature`). -/
@[tmio M, powerlib_domain] theorem gfl_tongue_signature {κ : Type*} [Fintype κ] {n : ℕ}
    (p : GFL.Parametric.AngleModulation.Params) {γ : ℝ → Fin 4 → ℝ} (hγ : Continuous γ)
    (hγT : Periodic γ T) (hdc : ∀ t, γ t 2 ≠ 0) (hT : 0 < T) {μ : ℝ} (hμ : μ ≤ -1)
    {w : Fin 4 → ℝ} (hw0 : w ≠ 0)
    (hw : monodromy (fun t => p.jac (γ t)) T 0 *ᵥ w = μ • w) :
    (∃ (i : Fin 4) (k : ℤ), coeff (mul_pos two_pos hT)
      (fun t => Real.exp (-(Real.log (-μ) / T * t)) *
        (transition (fun t => p.jac (γ t)) t 0 *ᵥ w) i) (2 * k + 1) ≠ 0) ∧
    (∀ (i : Fin 4) (m : ℤ), Even m → coeff (mul_pos two_pos hT)
      (fun t => Real.exp (-(Real.log (-μ) / T * t)) *
        (transition (fun t => p.jac (γ t)) t 0 *ᵥ w) i) m = 0) ∧
    ∀ (A' : Matrix (Fin n) (Fin n) ℝ), LinearSystems.IsHurwitz A' →
      ∀ (B : Matrix (Fin n) κ ℝ) (C : Matrix (Fin 4) (Fin n) ℝ) (D : Matrix (Fin 4) κ ℝ)
      (x : ℝ → Fin n → ℝ) (u : ℝ → κ → ℝ) (K : ℝ), ContinuousOn u (Ici 0) →
      (∀ t, 0 ≤ t → u (t + T) = u t) →
      (∀ t, 0 ≤ t → HasDerivAt x (A' *ᵥ x t + B *ᵥ u t) t) →
      (∀ t, 0 ≤ t → ‖Real.exp (-(Real.log (-μ) / T * t)) • x t‖ ≤ K) →
      ¬ ∀ t, 0 ≤ t → transition (fun t => p.jac (γ t)) t 0 *ᵥ w = C *ᵥ x t + D *ᵥ u t := by
  have hA := continuous_gfl_jac p hγ hdc
  have hP : Periodic (fun t => p.jac (γ t)) T := fun t => by simp only [hγT t]
  obtain ⟨h₁, h₂, -⟩ := tongue_signature (ι := Fin 4) (κ := κ) hA hP hT hμ hw0 hw
  exact ⟨h₁, h₂, fun A' hA' B C D x u K hu huT hx hK =>
    tongue_not_hurwitz hA hP hT hμ hw0 hw hA' B C D hu huT hx hK⟩

/-! ## Grid-forming converter: droop core with a modulated synchronizing stiffness -/

/-- **GFM droop-pump tongue mode: half-integer content, rule P½ verdict.** For the droop core of
`GFM.DroopPump` along a trajectory on which the synchronizing stiffness `K(t) = P'(Ψ(t))` is
continuous and `T`-periodic (the droop pump: a grid-angle modulation of period `T` modulates
`P'(δ − θ)`), let the variational system `η̇ = J(K(t)) η` (`DroopCore.jacobian (K t) 0`, the
`jacAt` of the core) have a tongue multiplier `μ ≤ −1` with real eigenvector `w ≠ 0`. Then the
variational mode has a nonzero half-integer coefficient of `e^{−ρt} η` over `[0, 2T]`, none at
integer indices, and no LTI model with a Hurwitz state matrix (for instance the frozen core
`J(K₀)`), a continuous `T`-periodic injection and state growth at most `e^{ρt}` reproduces it. -/
@[tmio M, powerlib_domain] theorem droop_tongue_signature {κ : Type*} [Fintype κ] {n : ℕ}
    (d : GFM.DroopCore) {K : ℝ → ℝ} (hK : Continuous K) (hKT : Periodic K T) (hT : 0 < T)
    {μ : ℝ} (hμ : μ ≤ -1) {w : Fin 3 → ℝ} (hw0 : w ≠ 0)
    (hw : monodromy (fun t => d.jacobian (K t) 0) T 0 *ᵥ w = μ • w) :
    (∃ (i : Fin 3) (k : ℤ), coeff (mul_pos two_pos hT)
      (fun t => Real.exp (-(Real.log (-μ) / T * t)) *
        (transition (fun t => d.jacobian (K t) 0) t 0 *ᵥ w) i) (2 * k + 1) ≠ 0) ∧
    (∀ (i : Fin 3) (m : ℤ), Even m → coeff (mul_pos two_pos hT)
      (fun t => Real.exp (-(Real.log (-μ) / T * t)) *
        (transition (fun t => d.jacobian (K t) 0) t 0 *ᵥ w) i) m = 0) ∧
    ∀ (A' : Matrix (Fin n) (Fin n) ℝ), LinearSystems.IsHurwitz A' →
      ∀ (B : Matrix (Fin n) κ ℝ) (C : Matrix (Fin 3) (Fin n) ℝ) (D : Matrix (Fin 3) κ ℝ)
      (x : ℝ → Fin n → ℝ) (u : ℝ → κ → ℝ) (K' : ℝ), ContinuousOn u (Ici 0) →
      (∀ t, 0 ≤ t → u (t + T) = u t) →
      (∀ t, 0 ≤ t → HasDerivAt x (A' *ᵥ x t + B *ᵥ u t) t) →
      (∀ t, 0 ≤ t → ‖Real.exp (-(Real.log (-μ) / T * t)) • x t‖ ≤ K') →
      ¬ ∀ t, 0 ≤ t → transition (fun t => d.jacobian (K t) 0) t 0 *ᵥ w = C *ᵥ x t + D *ᵥ u t := by
  have hA : Continuous fun t => d.jacobian (K t) 0 := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [GFM.DroopCore.jacobian] <;> fun_prop
  have hP : Periodic (fun t => d.jacobian (K t) 0) T := fun t => by simp only [hKT t]
  obtain ⟨h₁, h₂, -⟩ := tongue_signature (ι := Fin 3) (κ := κ) hA hP hT hμ hw0 hw
  exact ⟨h₁, h₂, fun A' hA' B C D x u K' hu huT hx hK =>
    tongue_not_hurwitz hA hP hT hμ hw0 hw hA' B C D hu huT hx hK⟩

end powerlib.ForcedOscillation.ConverterSignature
