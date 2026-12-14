import theorem.ParametricResonance.SemisimpleVerdict
import theorem.ParametricResonance.Meissner

/-! # Combination resonance of two pumped oscillators: the Floquet verdict at first order

## Title
The averaging step of `DifferenceCombination` for the two oscillators themselves: for
`q̈ᵢ + ωᵢ² qᵢ + εκ cos(Ωt) qⱼ = 0` (`i ≠ j`) the compressed first-order monodromy at the double
multiplier `e = e^{iω₁T}` (`T = 2π/Ω`) is `eT` times the slow-flow matrix — `diffSlow` at
`Ω = ω₁ − ω₂`, `sumSlow` at `Ω = ω₁ + ω₂` — so the slow-flow verdicts are the Floquet verdicts
of the full system to first order in `ε`: no first-order growth at the difference combination,
first-order growth at the sum combination.

## Scope
* The system: the state `((q₁, q̇₁), (q₂, q̇₂))` on `Fin 2 ⊕ Fin 2`, `ẋ = (A₀ + εA₁(t)) x` with
  `A₀ = pairA ω₁ ω₂ = diag(oscMatrix 0 ω₁², oscMatrix 0 ω₂²)` (undamped) and
  `A₁(t) = pairA₁ κ Ω t = −κ cos(Ωt)` times the cross pattern `q₂ → q̇₁`, `q₁ → q̇₂`; no `ε²`
  remainder. Real `ωᵢ`, `κ`, the exact pump frequency `Ω = ω₁ ∓ ω₂` (no detuning, `σ = 0`).
* The multiplier: `e = e^{iω₁T}` is a double eigenvalue of `e^{TA₀}` exactly when `2ω₁/Ω ∉ ℤ`
  (stated as `∀ n : ℤ, 2ω₁ ≠ nΩ`); the right and left mode blocks `V = pairV`, `W = pairW` are
  explicit. The conclusions concern the multipliers in a ball around `e` (the conjugate ball
  around `ē` is the mirror image), for all sufficiently small `ε > 0`.
* First order only (`SemisimpleVerdict`): on the difference side the conclusion is
  `|μ| ≤ 1 + εη` for every `η > 0`, i.e. `|μ| − 1 = o(ε)`, which does not by itself decide
  stability; on the sum side `|μ| ≥ 1 + εT√((κ/4)²/(ω₁ω₂))/2`, which does.
* Generic linear-systems mathematics; no model family, no measured record (Rules §2a).

## Source
Wave-14 brief H3b, item 1 (wave-14 report H3, item 3: "the concrete two-oscillator instance is
missing"); V. A. Yakubovich and V. M. Starzhinskii, *Linear Differential Equations with Periodic
Coefficients* (1975), Ch. III–IV (combination resonance, Krein's theorem, the first-order
monodromy); A. H. Nayfeh and D. T. Mook, *Nonlinear Oscillations* (1979), §5.4; IEEE PES TR-110
"Forced Oscillations in Power Systems" (2023) §3.5; ENTSO-E/WindEurope Technical Group on Forced
Oscillations Report (2026) (frequency coupling `f ± f_pump`); `Meissner.exp_oscMatrix`,
`MultiplierRates.firstTerm`, `SemisimpleVerdict.definite_no_first_order_growth`,
`SemisimpleVerdict.semisimple_first_order_unstable`, `DifferenceCombination.diffSlow_conserves`,
`DifferenceCombination.sum_resonance`.

## Results
* `pairA`, `pairA₁`, `crossPattern`, `pairV`, `pairW`, `modePhase` — the system and its modes.
* `expS_pairA` — `e^{tA₀} = diag(R(ω₁, ω₁t), R(ω₂, ω₂t))` (closed form).
* `pair_double_multiplier` — `λ₁ − λ₂ = Ω`, `2λ₁/Ω ∉ ℤ`: `e = e^{iλ₁T}` is a semisimple
  eigenvalue of `e^{TA₀}` of multiplicity `2` on the unit circle, `e^{TA₀}V = eV`,
  `W e^{TA₀} = eW`, `WV = I`.
* `difference_compressed` — `W S₁ V = eT · diffSlow 0 (κ/4) ω₁ ω₂` at `Ω = ω₁ − ω₂`.
* `sum_compressed` — `W S₁ V = eT · sumSlow 0 (κ/4) ω₁ ω₂` at `Ω = ω₁ + ω₂` (modes `(a₁, ā₂)`).
* `difference_no_first_order_growth` — `0 < ω₂ < ω₁`, `Ω = ω₁ − ω₂`: every multiplier near
  `e` has `|μ| ≤ 1 + εη` for all small `ε` (any `η > 0`).
* `sum_first_order_unstable` — `ω₁, ω₂ > 0`, `κ ≠ 0`, `Ω = ω₁ + ω₂`: a multiplier with
  `|μ| ≥ 1 + εT√((κ/4)²/(ω₁ω₂))/2 > 1` for all small `ε`.

## Corrections
Closes the "Not done" item of `SemisimpleVerdict` and the open averaging step of
`DifferenceCombination` at `σ = 0`: the slow flows `diffSlow`, `sumSlow` are derived from the
oscillators (they are `(eT)⁻¹ W S₁ V`), not assumed.

## Family and connection conclusions
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.CombinationOscillators

open Matrix Complex Set Filter Topology Polynomial Metric Real
open scoped Matrix.Norms.Operator ComplexOrder
open powerlib.Periodic (oscMatrix)
open BlockAveraging (expS)
open Meissner (rot)
open MultiplierRates (firstTerm)


/-- The two uncoupled oscillators `q̈ᵢ + ωᵢ² qᵢ = 0` in the state `((q₁, q̇₁), (q₂, q̇₂))`:
`A₀ = diag(oscMatrix 0 ω₁², oscMatrix 0 ω₂²)`. -/
def pairA (ω₁ ω₂ : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks (oscMatrix 0 (ω₁ ^ 2)) 0 0 (oscMatrix 0 (ω₂ ^ 2))

@[tmio T, powerlib_foundation]
private theorem expS_osc {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    expS (oscMatrix 0 (ω ^ 2)) t = rot ω (ω * t) := by
  have hs : Meissner.shear 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Meissner.shear]
  rw [BlockAveraging.expS, Meissner.exp_oscMatrix (c := 0) (by ring) hω, neg_zero, hs]
  simp

/-- **The uncoupled flow in closed form.** For `ω₁, ω₂ ≠ 0`,
`e^{tA₀} = diag(R(ω₁, ω₁t), R(ω₂, ω₂t))` with `R(ω, θ) = [[cos θ, sin θ/ω], [−ω sin θ, cos θ]]`
(`Meissner.rot`, from `Meissner.exp_oscMatrix` blockwise). -/
@[tmio T, powerlib_foundation]
theorem expS_pairA {ω₁ ω₂ : ℝ} (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) (t : ℝ) :
    expS (pairA ω₁ ω₂) t = fromBlocks (rot ω₁ (ω₁ * t)) 0 0 (rot ω₂ (ω₂ * t)) := by
  refine (ForcedOrbit.eq_expS_of_hasDerivAt (B := pairA ω₁ ω₂)
    (Yf := fun t => fromBlocks (rot ω₁ (ω₁ * t)) 0 0 (rot ω₂ (ω₂ * t))) (fun t => ?_) ?_ t).symm
  · have h := BlockAveraging.blkDiag.hasFDerivAt.comp_hasDerivAt t
      ((BlockAveraging.hasDerivAt_expS (oscMatrix 0 (ω₁ ^ 2)) t).prodMk
        (BlockAveraging.hasDerivAt_expS (oscMatrix 0 (ω₂ ^ 2)) t))
    have e1 : (⇑BlockAveraging.blkDiag ∘ fun x => (expS (oscMatrix 0 (ω₁ ^ 2)) x,
        expS (oscMatrix 0 (ω₂ ^ 2)) x)) = fun t => fromBlocks (rot ω₁ (ω₁ * t)) 0 0
          (rot ω₂ (ω₂ * t)) := by
      funext r; simp [BlockAveraging.blkDiag_apply, expS_osc h₁, expS_osc h₂]
    rw [e1] at h
    refine h.congr_deriv ?_
    show fromBlocks _ 0 0 _ = _
    simp [expS_osc h₁, expS_osc h₂, pairA, fromBlocks_multiply]
  · ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [rot]

/-- The complex mode vectors `(1, iλ₁, 0, 0)` and `(0, 0, 1, iλ₂)` (columns); with `λᵢ = ±ωᵢ`
they are eigenvectors of `A₀` for `iλᵢ`, the modes `qᵢ = aᵢ e^{iλᵢt}`. -/
def pairV (l₁ l₂ : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ :=
  fromRows !![1, 0; (l₁ : ℂ) * I, 0] !![0, 1; 0, (l₂ : ℂ) * I]

/-- The dual rows `(1/2, −i/(2λ₁), 0, 0)` and `(0, 0, 1/2, −i/(2λ₂))`: `pairW · pairV = I`. -/
def pairW (l₁ l₂ : ℝ) : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromCols !![1 / 2, -I / (2 * l₁); 0, 0] !![0, 0; 1 / 2, -I / (2 * l₂)]

/-- The mode phases `diag(e^{iλ₁t}, e^{iλ₂t})`. -/
def modePhase (l₁ l₂ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![cexp ((l₁ * t : ℝ) * I), cexp ((l₂ * t : ℝ) * I)]

/-- The cross-coupling pattern: the entry `q₂ → q̇₁` and the entry `q₁ → q̇₂`. -/
def crossPattern : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks 0 !![0, 0; 1, 0] !![0, 0; 1, 0] 0

@[tmio T, powerlib_foundation]
private theorem expS_pairV {l₁ l₂ : ℝ} (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (t : ℝ) :
    (expS (pairA l₁ l₂) t).map (algebraMap ℝ ℂ) * pairV l₁ l₂ =
      pairV l₁ l₂ * modePhase l₁ l₂ t := by
  have h₁' : (l₁ : ℂ) ≠ 0 := by exact_mod_cast h₁
  have h₂' : (l₂ : ℂ) ≠ 0 := by exact_mod_cast h₂
  rw [expS_pairA h₁ h₂]
  ext i j
  rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, pairV, modePhase, rot,
      Complex.exp_mul_I] <;> field_simp <;> ring_nf <;> simp [Complex.I_sq]

@[tmio T, powerlib_foundation]
private theorem pairW_expS {l₁ l₂ : ℝ} (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (t : ℝ) :
    pairW l₁ l₂ * (expS (pairA l₁ l₂) t).map (algebraMap ℝ ℂ) =
      modePhase l₁ l₂ t * pairW l₁ l₂ := by
  have h₁' : (l₁ : ℂ) ≠ 0 := by exact_mod_cast h₁
  have h₂' : (l₂ : ℂ) ≠ 0 := by exact_mod_cast h₂
  rw [expS_pairA h₁ h₂]
  ext i j
  rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, pairW, modePhase, rot,
      Complex.exp_mul_I] <;> field_simp <;> ring_nf <;> simp [Complex.I_sq]

@[tmio T, powerlib_foundation]
private theorem pairW_pairV {l₁ l₂ : ℝ} (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) :
    pairW l₁ l₂ * pairV l₁ l₂ = 1 := by
  have h₁' : (l₁ : ℂ) ≠ 0 := by exact_mod_cast h₁
  have h₂' : (l₂ : ℂ) ≠ 0 := by exact_mod_cast h₂
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, pairW, pairV] <;>
    field_simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

@[tmio T, powerlib_foundation]
private theorem pairW_cross {l₁ l₂ : ℝ} :
    pairW l₁ l₂ * crossPattern.map (algebraMap ℝ ℂ) * pairV l₁ l₂ =
      !![0, -I / (2 * l₁); -I / (2 * l₂), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, pairW, pairV, crossPattern]

@[tmio T, powerlib_foundation]
private theorem integral_cos_mul_cexp {Ω c T : ℝ} (hc : c = Ω ∨ c = -Ω) (hΩ : Ω ≠ 0)
    (hT : Ω * T = 2 * π) :
    ∫ s in (0 : ℝ)..T, (Real.cos (Ω * s) : ℂ) * cexp ((c * s : ℝ) * I) = T / 2 := by
  have hc0 : (2 * c * I : ℂ) ≠ 0 := by
    have : c ≠ 0 := by rcases hc with h | h <;> simp [h, hΩ]
    simp [this, I_ne_zero]
  have hpt : ∀ s : ℝ, (Real.cos (Ω * s) : ℂ) * cexp ((c * s : ℝ) * I) =
      1 / 2 + 1 / 2 * cexp ((2 * c * I) * s) := fun s => by
    have hcos : Real.cos (Ω * s) = Real.cos (c * s) := by
      rcases hc with h | h <;> simp [h, neg_mul, Real.cos_neg]
    rw [hcos, Complex.ofReal_cos]
    have h2 := Complex.two_cos ((c * s : ℝ) : ℂ)
    have hm : cexp (-((c * s : ℝ) : ℂ) * I) * cexp (((c * s : ℝ) : ℂ) * I) = 1 := by
      rw [← Complex.exp_add]; ring_nf; simp
    have hsq : cexp (((c * s : ℝ) : ℂ) * I) * cexp (((c * s : ℝ) : ℂ) * I) =
        cexp ((2 * c * I) * s) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    linear_combination (1 / 2 * cexp (((c * s : ℝ) : ℂ) * I)) * h2 + 1 / 2 * hm + 1 / 2 * hsq
  simp_rw [hpt]
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (by exact (Continuous.intervalIntegrable (by fun_prop) _ _)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_exp_mul_complex hc0]
  have h1 : cexp (2 * c * I * T) = 1 := by
    rw [Complex.exp_eq_one_iff]
    rcases hc with h | h
    · refine ⟨2, ?_⟩
      have : (c : ℂ) * T = 2 * π := by rw [h]; exact_mod_cast hT
      linear_combination (2 * I) * this
    · refine ⟨-2, ?_⟩
      have : (c : ℂ) * T = -(2 * π) := by
        have hT' : (Ω : ℂ) * T = 2 * π := by exact_mod_cast hT
        rw [h]; push_cast; linear_combination (-1 : ℂ) * hT'
      push_cast
      linear_combination (2 * I) * this
  rw [h1]
  simp
  ring

/-- The pump term `A₁(t) = −κ cos(Ωt) · crossPattern`: with it `ẋ = (A₀ + εA₁(t)) x` is
`q̈ᵢ + ωᵢ² qᵢ + εκ cos(Ωt) qⱼ = 0` (`i ≠ j`), the system of `DifferenceCombination`. -/
def pairA₁ (κ Ω t : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  (-(κ * Real.cos (Ω * t))) • crossPattern

@[tmio T, powerlib_foundation]
private theorem continuous_pairA₁ (κ Ω : ℝ) : Continuous (pairA₁ κ Ω) := by
  unfold pairA₁; fun_prop

@[tmio T, powerlib_foundation]
private theorem integral_entry {a b l Ω κ T : ℝ} (hab : b - a = Ω ∨ b - a = -Ω) (hΩ : Ω ≠ 0)
    (hT : Ω * T = 2 * π) :
    ∫ s in (0 : ℝ)..T, ((-(κ * Real.cos (Ω * s)) : ℝ) : ℂ) *
        (cexp ((a * (T - s) : ℝ) * I) * (-I / (2 * l)) * cexp ((b * s : ℝ) * I)) =
      cexp ((a * T : ℝ) * I) * T * (((κ / (4 * l)) : ℝ) * I) := by
  have hpt : ∀ s : ℝ, ((-(κ * Real.cos (Ω * s)) : ℝ) : ℂ) *
      (cexp ((a * (T - s) : ℝ) * I) * (-I / (2 * l)) * cexp ((b * s : ℝ) * I)) =
      (κ * I / (2 * l) * cexp ((a * T : ℝ) * I)) *
        ((Real.cos (Ω * s) : ℂ) * cexp (((b - a) * s : ℝ) * I)) := fun s => by
    have he : cexp ((a * (T - s) : ℝ) * I) * cexp ((b * s : ℝ) * I) =
        cexp ((a * T : ℝ) * I) * cexp (((b - a) * s : ℝ) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; push_cast; ring_nf
    push_cast at he ⊢
    linear_combination ((κ : ℂ) * Complex.cos (Ω * s) * I / (2 * l)) * he
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul,
    integral_cos_mul_cexp (Ω := Ω) (c := b - a) hab hΩ hT]
  push_cast
  ring

@[tmio T, powerlib_foundation]
private theorem pairW_firstTerm {l₁ l₂ Ω κ : ℝ} (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (hΩ : l₁ - l₂ = Ω)
    (hΩ0 : Ω ≠ 0) :
    pairW l₁ l₂ * (MultiplierRates.firstTerm (pairA l₁ l₂) (pairA₁ κ Ω) (2 * π / Ω)).map
        (algebraMap ℝ ℂ) * pairV l₁ l₂ =
      (cexp ((l₁ * (2 * π / Ω) : ℝ) * I) * ((2 * π / Ω : ℝ) : ℂ)) •
        !![0, ((κ / (4 * l₁) : ℝ) : ℂ) * I; ((κ / (4 * l₂) : ℝ) : ℂ) * I, 0] := by
  set T := 2 * π / Ω with hTdef
  have hT : Ω * T = 2 * π := by rw [hTdef]; field_simp
  have he₂ : cexp ((l₂ * T : ℝ) * I) = cexp ((l₁ * T : ℝ) * I) := by
    have h : ((l₂ * T : ℝ) : ℂ) * I = ((l₁ * T : ℝ) : ℂ) * I + ((-1 : ℤ) : ℂ) * (2 * π * I) := by
      have : l₂ * T = l₁ * T - 2 * π := by rw [← hT, ← hΩ]; ring
      rw [this]; push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  set A := pairA l₁ l₂
  set A₁ := pairA₁ κ Ω
  have hint : ∀ i j, (pairW l₁ l₂ * (MultiplierRates.firstTerm A A₁ T).map (algebraMap ℝ ℂ) *
      pairV l₁ l₂) i j = ∫ s in (0 : ℝ)..T, (pairW l₁ l₂ * (expS A (T - s) * A₁ s *
        expS A s).map (algebraMap ℝ ℂ) * pairV l₁ l₂) i j := by
    intro i j
    let L : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun M => (pairW l₁ l₂ * M.map (algebraMap ℝ ℂ) * pairV l₁ l₂) i j
        map_add' := fun M N => by simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M => by
          have : (c • M).map (algebraMap ℝ ℂ) = (c : ℂ) • M.map (algebraMap ℝ ℂ) := by
            ext; simp
          rw [this, Matrix.mul_smul, Matrix.smul_mul]; simp [Complex.real_smul] }
    have hc : Continuous fun s => expS A (T - s) * A₁ s * expS A s :=
      (((BlockAveraging.continuous_expS A).comp (continuous_const.sub continuous_id)).mul
        (continuous_pairA₁ κ Ω)).mul (BlockAveraging.continuous_expS A)
    have h := L.intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 T)
    exact h.symm
  have hpt : ∀ s, pairW l₁ l₂ * (expS A (T - s) * A₁ s * expS A s).map (algebraMap ℝ ℂ) *
      pairV l₁ l₂ = (((-(κ * Real.cos (Ω * s))) : ℝ) : ℂ) •
        (modePhase l₁ l₂ (T - s) * !![0, -I / (2 * l₁); -I / (2 * l₂), 0] * modePhase l₁ l₂ s) := by
    intro s
    have hA₁ : (A₁ s).map (algebraMap ℝ ℂ) =
        (((-(κ * Real.cos (Ω * s))) : ℝ) : ℂ) • crossPattern.map (algebraMap ℝ ℂ) := by
      ext; simp [A₁, pairA₁]
    rw [Matrix.map_mul, Matrix.map_mul, hA₁, ← pairW_cross]
    simp only [Matrix.mul_assoc]
    rw [expS_pairV h₁ h₂]
    simp only [← Matrix.mul_assoc]
    rw [pairW_expS h₁ h₂]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  ext i j
  rw [hint]
  simp_rw [hpt]
  fin_cases i <;> fin_cases j <;>
    simp only [modePhase, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      mul_zero, zero_mul, intervalIntegral.integral_zero]
  · exact integral_entry (Or.inr (by linarith)) hΩ0 hT
  · rw [integral_entry (Or.inl (by linarith)) hΩ0 hT, he₂]

@[tmio T, powerlib_foundation]
private theorem charpoly_rot {l : ℝ} (hl : l ≠ 0) (θ : ℝ) :
    ((rot l θ).map (algebraMap ℝ ℂ)).charpoly =
      (X - C (cexp ((θ : ℂ) * I))) * (X - C (cexp (-(θ : ℂ) * I))) := by
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  rw [Matrix.charpoly_fin_two]
  have htr : ((rot l θ).map (algebraMap ℝ ℂ)).trace =
      cexp ((θ : ℂ) * I) + cexp (-(θ : ℂ) * I) := by
    rw [← Complex.two_cos, Matrix.trace_fin_two]; simp [rot]; ring
  have hdet : ((rot l θ).map (algebraMap ℝ ℂ)).det =
      cexp ((θ : ℂ) * I) * cexp (-(θ : ℂ) * I) := by
    rw [← Complex.exp_add, show (θ : ℂ) * I + -(θ : ℂ) * I = 0 by ring, Complex.exp_zero,
      Matrix.det_fin_two]
    simp [rot]
    field_simp
    have := Complex.sin_sq_add_cos_sq (θ : ℂ)
    linear_combination this
  rw [htr, hdet, map_add, map_mul]
  ring

@[tmio T, powerlib_foundation]
private theorem cexp_period {l₁ l₂ Ω : ℝ} (hΩ : l₁ - l₂ = Ω) (hΩ0 : Ω ≠ 0) :
    cexp ((l₂ * (2 * π / Ω) : ℝ) * I) = cexp ((l₁ * (2 * π / Ω) : ℝ) * I) ∧
      cexp (-((l₂ * (2 * π / Ω) : ℝ) : ℂ) * I) = cexp (-((l₁ * (2 * π / Ω) : ℝ) : ℂ) * I) := by
  have hT : l₂ * (2 * π / Ω) = l₁ * (2 * π / Ω) - 2 * π := by
    rw [← hΩ] at hΩ0 ⊢; field_simp; ring
  rw [hT]
  constructor
  · rw [show (((l₁ * (2 * π / Ω) - 2 * π : ℝ)) : ℂ) * I = ((l₁ * (2 * π / Ω) : ℝ) : ℂ) * I +
      ((-1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [show -(((l₁ * (2 * π / Ω) - 2 * π : ℝ)) : ℂ) * I = -((l₁ * (2 * π / Ω) : ℝ) : ℂ) * I +
      ((1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **A double semisimple multiplier on the unit circle.** Let `λ₁, λ₂ ≠ 0`, `λ₁ − λ₂ = Ω ≠ 0`,
`T = 2π/Ω`, and `2λ₁ ≠ nΩ` for every integer `n` (`2λ₁/Ω ∉ ℤ`). Then `e = e^{iλ₁T} = e^{iλ₂T}`
satisfies `e^{TA₀} V = eV`, `W e^{TA₀} = eW`, `W V = I` (`V = pairV λ₁ λ₂`, `W = pairW λ₁ λ₂`),
`e` is a root of multiplicity exactly `2` of the characteristic polynomial of `e^{TA₀}`, and
`|e| = 1`. With `λᵢ = ωᵢ` this is the difference combination `Ω = ω₁ − ω₂`; with `λ₁ = ω₁`,
`λ₂ = −ω₂` the sum combination `Ω = ω₁ + ω₂` (`A₀` depends on `λᵢ²` only). -/
@[tmio T, powerlib_foundation]
theorem pair_double_multiplier {l₁ l₂ Ω : ℝ} (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (hΩ : l₁ - l₂ = Ω)
    (hΩ0 : Ω ≠ 0) (hnr : ∀ n : ℤ, 2 * l₁ ≠ n * Ω) :
    (expS (pairA l₁ l₂) (2 * π / Ω)).map (algebraMap ℝ ℂ) * pairV l₁ l₂ =
        cexp ((l₁ * (2 * π / Ω) : ℝ) * I) • pairV l₁ l₂ ∧
      pairW l₁ l₂ * (expS (pairA l₁ l₂) (2 * π / Ω)).map (algebraMap ℝ ℂ) =
        cexp ((l₁ * (2 * π / Ω) : ℝ) * I) • pairW l₁ l₂ ∧
      pairW l₁ l₂ * pairV l₁ l₂ = 1 ∧
      ((expS (pairA l₁ l₂) (2 * π / Ω)).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity
        (cexp ((l₁ * (2 * π / Ω) : ℝ) * I)) = 2 ∧
      ‖cexp ((l₁ * (2 * π / Ω) : ℝ) * I)‖ = 1 := by
  set T := 2 * π / Ω with hTdef
  set e := cexp ((l₁ * T : ℝ) * I) with he
  obtain ⟨he₂, he₂'⟩ := cexp_period hΩ hΩ0
  rw [← hTdef] at he₂ he₂'
  have he₂c : cexp (l₂ * T * I) = cexp (l₁ * T * I) := by push_cast at he₂; exact he₂
  have hph : modePhase l₁ l₂ T = e • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [modePhase, he₂c, he]
  have hne : e ≠ cexp (-((l₁ * T : ℝ) : ℂ) * I) := by
    intro h
    have h1 : cexp (2 * ((l₁ * T : ℝ) : ℂ) * I) = 1 := by
      rw [show 2 * ((l₁ * T : ℝ) : ℂ) * I = ((l₁ * T : ℝ) : ℂ) * I - -((l₁ * T : ℝ) : ℂ) * I by
        ring, Complex.exp_sub, ← he, h, div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    apply hnr n
    have hre : 2 * (l₁ * T) = n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    rw [hTdef] at hre
    field_simp at hre
    linarith
  refine ⟨?_, ?_, pairW_pairV h₁ h₂, ?_, Complex.norm_exp_ofReal_mul_I _⟩
  · rw [expS_pairV h₁ h₂, hph, Matrix.mul_smul, Matrix.mul_one]
  · rw [pairW_expS h₁ h₂, hph, Matrix.smul_mul, Matrix.one_mul]
  · rw [expS_pairA h₁ h₂, Matrix.fromBlocks_map,
      show (0 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) = 0 by ext; simp,
      Matrix.charpoly_fromBlocks_zero₁₂, charpoly_rot h₁,
      charpoly_rot h₂, he₂, he₂', ← he]
    have hmon : ∀ a b : ℂ, ((X - C a) * (X - C b)).Monic := fun a b =>
      (monic_X_sub_C a).mul (monic_X_sub_C b)
    rw [rootMultiplicity_mul ((hmon _ _).mul (hmon _ _)).ne_zero,
      rootMultiplicity_mul (hmon _ _).ne_zero, rootMultiplicity_X_sub_C_self,
      rootMultiplicity_X_sub_C]
    simp only [hne, ite_false]

@[tmio T, powerlib_foundation]
private theorem pairA_neg (ω₁ ω₂ : ℝ) : pairA ω₁ (-ω₂) = pairA ω₁ ω₂ := by simp [pairA]

/-- **The compressed first-order monodromy is the difference-type slow flow.** For
`ω₁, ω₂ ≠ 0`, `ω₁ ≠ ω₂`, `Ω = ω₁ − ω₂`, `T = 2π/Ω` and `e = e^{iω₁T}`:
`W S₁ V = eT · diffSlow 0 (κ/4) ω₁ ω₂`, where `S₁ = firstTerm A₀ A₁ T` is the first-order
monodromy term (`MultiplierRates.monodromy_first_order`). -/
@[tmio T, powerlib_foundation]
theorem difference_compressed {ω₁ ω₂ κ : ℝ} (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) (h₁₂ : ω₁ ≠ ω₂) :
    pairW ω₁ ω₂ * (firstTerm (pairA ω₁ ω₂) (pairA₁ κ (ω₁ - ω₂)) (2 * π / (ω₁ - ω₂))).map
        (algebraMap ℝ ℂ) * pairV ω₁ ω₂ =
      (cexp ((ω₁ * (2 * π / (ω₁ - ω₂)) : ℝ) * I) * ((2 * π / (ω₁ - ω₂) : ℝ) : ℂ)) •
        DifferenceCombination.diffSlow 0 (κ / 4) ω₁ ω₂ := by
  rw [pairW_firstTerm h₁ h₂ rfl (sub_ne_zero.2 h₁₂)]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [DifferenceCombination.diffSlow] <;> ring

/-- **The compressed first-order monodromy is the sum-type slow flow.** For `ω₁, ω₂ ≠ 0`,
`ω₁ + ω₂ ≠ 0`, `Ω = ω₁ + ω₂`, `T = 2π/Ω`, `e = e^{iω₁T}` and the modes `(a₁, ā₂)`
(`V = pairV ω₁ (−ω₂)`, `W = pairW ω₁ (−ω₂)`): `W S₁ V = eT · sumSlow 0 (κ/4) ω₁ ω₂`. -/
@[tmio T, powerlib_foundation]
theorem sum_compressed {ω₁ ω₂ κ : ℝ} (h₁ : ω₁ ≠ 0) (h₂ : ω₂ ≠ 0) (h₁₂ : ω₁ + ω₂ ≠ 0) :
    pairW ω₁ (-ω₂) * (firstTerm (pairA ω₁ ω₂) (pairA₁ κ (ω₁ + ω₂)) (2 * π / (ω₁ + ω₂))).map
        (algebraMap ℝ ℂ) * pairV ω₁ (-ω₂) =
      (cexp ((ω₁ * (2 * π / (ω₁ + ω₂)) : ℝ) * I) * ((2 * π / (ω₁ + ω₂) : ℝ) : ℂ)) •
        DifferenceCombination.sumSlow 0 (κ / 4) ω₁ ω₂ := by
  rw [← pairA_neg, pairW_firstTerm h₁ (neg_ne_zero.2 h₂) (sub_neg_eq_add ω₁ ω₂) h₁₂]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [DifferenceCombination.sumSlow] <;> ring

/-- **Difference combination: no first-order growth of the full system.** For the oscillators
`q̈ᵢ + ωᵢ² qᵢ + εκ cos(Ωt) qⱼ = 0` with `0 < ω₂ < ω₁`, `Ω = ω₁ − ω₂`, `T = 2π/Ω` and
`2ω₁/Ω ∉ ℤ`: there is `ρ > 0` such that for every `η > 0` and all small `ε > 0` every Floquet
multiplier `μ` of the full system in `B(e^{iω₁T}, ρ)` has `|μ| ≤ 1 + εη`. The slow flow
`diffSlow` conserves the definite form `diag(ω₁, ω₂)`
(`SemisimpleVerdict.definite_no_first_order_growth`). -/
@[tmio T, powerlib_foundation]
theorem difference_no_first_order_growth {ω₁ ω₂ κ : ℝ} (h₂ : 0 < ω₂) (h₁₂ : ω₂ < ω₁)
    (hnr : ∀ n : ℤ, 2 * ω₁ ≠ n * (ω₁ - ω₂)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => pairA ω₁ ω₂ + ε • pairA₁ κ (ω₁ - ω₂) t)
        (2 * π / (ω₁ - ω₂)) 0).map (algebraMap ℝ ℂ)),
        μ ∈ ball (cexp ((ω₁ * (2 * π / (ω₁ - ω₂)) : ℝ) * I)) ρ → ‖μ‖ ≤ 1 + ε * η := by
  have h₁ : 0 < ω₁ := h₂.trans h₁₂
  have hΩ : 0 < ω₁ - ω₂ := sub_pos.2 h₁₂
  obtain ⟨hEV, hWE, hWV, hmult, he⟩ := pair_double_multiplier h₁.ne' h₂.ne' rfl hΩ.ne' hnr
  set e := cexp ((ω₁ * (2 * π / (ω₁ - ω₂)) : ℝ) * I)
  set T := 2 * π / (ω₁ - ω₂) with hTdef
  have hee : star e * e = 1 := by
    rw [Complex.star_def, Complex.conj_mul', he]; simp
  have hH : (DifferenceCombination.energyForm ω₁ ω₂).PosDef := by
    unfold DifferenceCombination.energyForm
    rw [posDef_diagonal_iff]
    intro i
    fin_cases i <;> simpa using Complex.zero_lt_real.mpr ‹_›
  have hS : (star e • (pairW ω₁ ω₂ * (firstTerm (pairA ω₁ ω₂) (pairA₁ κ (ω₁ - ω₂)) T).map
      (algebraMap ℝ ℂ) * pairV ω₁ ω₂))ᴴ * DifferenceCombination.energyForm ω₁ ω₂ +
      DifferenceCombination.energyForm ω₁ ω₂ * (star e • (pairW ω₁ ω₂ * (firstTerm (pairA ω₁ ω₂)
        (pairA₁ κ (ω₁ - ω₂)) T).map (algebraMap ℝ ℂ) * pairV ω₁ ω₂)) = 0 := by
    rw [difference_compressed h₁.ne' h₂.ne' h₁₂.ne', smul_smul, ← mul_assoc, hee, one_mul,
      conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, ← smul_add,
      DifferenceCombination.diffSlow_conserves 0 (κ / 4) h₁.ne' h₂.ne', smul_zero]
  have h := SemisimpleVerdict.definite_no_first_order_growth (R := fun _ _ => 0) (CR := 0)
    (continuous_pairA₁ κ (ω₁ - ω₂)) (by positivity) one_pos (fun _ _ _ => continuous_const)
    (fun _ _ _ _ _ => by simp) hEV hWE hWV (by rw [hmult, Fintype.card_fin]) he hH hS
  simpa only [smul_zero, add_zero] using h

/-- **Sum combination: first-order growth of the full system.** For the oscillators
`q̈ᵢ + ωᵢ² qᵢ + εκ cos(Ωt) qⱼ = 0` with `ω₁, ω₂ > 0`, `κ ≠ 0`, `Ω = ω₁ + ω₂`, `T = 2π/Ω` and
`2ω₁/Ω ∉ ℤ`: for all small `ε > 0` the full system has a Floquet multiplier `μ` with
`|μ| ≥ 1 + εT√((κ/4)²/(ω₁ω₂))/2 > 1` — Floquet instability at first order in `ε`
(`DifferenceCombination.sum_resonance`, `SemisimpleVerdict.semisimple_first_order_unstable`). -/
@[tmio T, powerlib_foundation]
theorem sum_first_order_unstable {ω₁ ω₂ κ : ℝ} (h₁ : 0 < ω₁) (h₂ : 0 < ω₂) (hκ : κ ≠ 0)
    (hnr : ∀ n : ℤ, 2 * ω₁ ≠ n * (ω₁ + ω₂)) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∃ μ ∈ spectrum ℂ ((Periodic.monodromy
      (fun t => pairA ω₁ ω₂ + ε • pairA₁ κ (ω₁ + ω₂) t) (2 * π / (ω₁ + ω₂)) 0).map
        (algebraMap ℝ ℂ)),
        1 + ε * (2 * π / (ω₁ + ω₂) * √((κ / 4) ^ 2 / (ω₁ * ω₂))) / 2 ≤ ‖μ‖ := by
  have hΩ : 0 < ω₁ + ω₂ := by linarith
  obtain ⟨hEV, hWE, hWV, hmult, he⟩ := pair_double_multiplier h₁.ne' (neg_ne_zero.2 h₂.ne')
    (sub_neg_eq_add ω₁ ω₂) hΩ.ne' hnr
  rw [pairA_neg] at hEV hWE hmult
  set e := cexp ((ω₁ * (2 * π / (ω₁ + ω₂)) : ℝ) * I)
  set T := 2 * π / (ω₁ + ω₂) with hTdef
  have hee : star e * e = 1 := by
    rw [Complex.star_def, Complex.conj_mul', he]; simp
  have hres : (0 : ℝ) ^ 2 / 4 < (κ / 4) ^ 2 / (ω₁ * ω₂) := by
    have : 0 < (κ / 4) ^ 2 := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    positivity
  obtain ⟨hν0, hv, hSv⟩ := DifferenceCombination.sum_resonance h₁ h₂ hres
  set νs := √((κ / 4) ^ 2 / (ω₁ * ω₂) - 0 ^ 2 / 4) with hνs
  have hνs' : νs = √((κ / 4) ^ 2 / (ω₁ * ω₂)) := by rw [hνs]; norm_num
  set v := ![(((κ / 4) / ω₁ : ℝ) : ℂ) * I, ((0 / 2 : ℝ) : ℂ) * I + (νs : ℂ)]
  have hmem : e * T * νs ∈ spectrum ℂ (pairW ω₁ (-ω₂) * (firstTerm (pairA ω₁ ω₂)
      (pairA₁ κ (ω₁ + ω₂)) T).map (algebraMap ℝ ℂ) * pairV ω₁ (-ω₂)) := by
    rw [sum_compressed h₁.ne' h₂.ne' hΩ.ne', Matrix.mem_spectrum_iff_isRoot_charpoly, IsRoot,
      Matrix.eval_charpoly]
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hSv, smul_smul, sub_eq_zero]
    ext i
    simp only [Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    rfl
  have hpos : 0 < (star e * (e * T * νs)).re := by
    rw [← mul_assoc, ← mul_assoc, hee, one_mul]
    have : 0 < T * νs := by positivity
    exact_mod_cast this
  have h := SemisimpleVerdict.semisimple_first_order_unstable (R := fun _ _ => 0) (CR := 0)
    (continuous_pairA₁ κ (ω₁ + ω₂)) (by positivity) one_pos (fun _ _ _ => continuous_const)
    (fun _ _ _ _ _ => by simp) hEV hWE hWV (by rw [hmult, Fintype.card_fin]) he hmem hpos
  have hre : (star e * (e * T * νs)).re = T * √((κ / 4) ^ 2 / (ω₁ * ω₂)) := by
    rw [← mul_assoc, ← mul_assoc, hee, one_mul, ← hνs']
    exact_mod_cast rfl
  simpa only [smul_zero, add_zero, hre] using h

end powerlib.ParametricResonance.CombinationOscillators
