import dependencies.Mathlib
import theorem.Attributes
import theorem.ParametricResonance.ModeMeterConsistency
import theorem.Stochastic.GaussianNoiseFamily

/-! # The Floquet mode meter on Brownian ambient data

`ModeMeter.tendstoInMeasure_ywEst_stroboscopic` (consistency of the stroboscopic Yule–Walker mode
meter on a periodic linear SDE) assumes joint Gaussianity of the initial state and the noise,
Brownian second moments and zero correlation of the initial state with the noise. With
`theorem/Stochastic/GaussianNoiseFamily.lean` these follow from primitive hypotheses: the noise
is a vector of independent pre-Brownian motions and the initial state a Gaussian vector
independent of it. This module states the consistency theorem in that form.

Scope.
* The periodic linear SDE `dx = A(t) x dt + B dβ` of `theorem/Stochastic/StroboscopicChain.lean`
  in pathwise integral form, `A` continuous and `T`-periodic, driven by Mathlib pre-Brownian
  motions `β_j` (`IsPreBrownianReal`, read on `ℝ` as `β_j(max u 0)`) with continuous paths,
  measurable marginals and mutually independent paths; `Q_w = 1` (other noise intensities enter
  through `B`).
* The initial state is a measurable Gaussian vector independent of the noise (a deterministic
  initial state is a degenerate Gaussian vector; `Strobo.isGaussianProcess_noiseFamily_const`).
* Generic mathematics; no model.
* The hypotheses on the noise and the solution are satisfiable: with the constructed Brownian
  family and pathwise solution only the conditions on `A`, `ℓ`, `μ` remain
  (`tendstoInMeasure_ywEst_brownianFamily`,
  `theorem/ParametricResonance/ModeMeterConstructed.lean`).

Source: the ambient mode-meter setting of IEEE PES TR-110 "Forced Oscillations in Power Systems"
(2023) §2.1, eqs. (2-12), (2-14), and of the ENTSO-E/WindEurope Technical Group on Forced
Oscillations Report (2026); Brockwell and Davis, *Time Series: Theory and Methods*, §8.1
(Yule–Walker estimation of an AR(1)).

Results.
* `tendstoInMeasure_ywEst_preBrownian` — the Yule–Walker mode meter `μ̂_N` on the stroboscopic
  samples of the SDE converges in probability to the Floquet multiplier `μ` (`ℓᵀ M = μ ℓᵀ`,
  `|μ| < 1`, `ℓᵀ Q ℓ > 0`).
-/

noncomputable section
namespace powerlib.ParametricResonance.ModeMeter

open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal
open powerlib.Periodic (monodromy)
open powerlib.Stochastic.Strobo (stroboCov isGaussianProcess_noiseFamily_preBrownian
  moments_preBrownian integral_mul_preBrownian)
open powerlib.Estimation.YuleWalker (ywEst)

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Consistency of the stroboscopic Yule–Walker mode meter, Brownian noise.** Let `x` solve the
`T`-periodic linear SDE `dx = A(t) x dt + B dβ` pathwise, driven by Mathlib pre-Brownian motions
`β_j` (on `ℝ≥0`, read on `ℝ` as `β_j(max u 0)`) with continuous paths, measurable marginals and
mutually independent paths, and let the initial state `x(0)` be a measurable Gaussian vector
independent of the noise. If `ℓᵀ M = μ ℓᵀ` for the monodromy matrix `M = Φ(T, 0)` with `|μ| < 1`
and `ℓᵀ Q ℓ > 0` (`Q = stroboCov A B 1 T`), the Yule–Walker estimate from the stroboscopic mode
samples `z_k = ℓ ⬝ x(kT)` converges in probability to `μ`. -/
@[tmio T, powerlib_foundation] theorem tendstoInMeasure_ywEst_preBrownian
    {A : ℝ → Matrix X X ℝ} {T : ℝ} (hA : Continuous A) (hP : Function.Periodic A T) (hT : 0 < T)
    (B : Matrix X ι ℝ) {β : ι → ℝ≥0 → Ω → ℝ} (hβ : ∀ j, IsPreBrownianReal (β j) P)
    (hind : iIndepFun (fun j ω t => β j t ω) P) (hβc : ∀ j ω, Continuous fun t => β j t ω)
    (hβm : ∀ j t, Measurable (β j t)) {x : ℝ → Ω → X → ℝ}
    (hxc : ∀ ω, ContinuousOn (fun t => x t ω) (Ici 0))
    (hsol : ∀ ω t, 0 ≤ t → x t ω = x 0 ω + (∫ s in (0 : ℝ)..t, A s *ᵥ x s ω) +
      B *ᵥ fun j => β j t.toNNReal ω - β j (0 : ℝ).toNNReal ω)
    (hx0m : ∀ i, Measurable fun ω => x 0 ω i) (hx0 : HasGaussianLaw (x 0) P)
    (hx0β : IndepFun (x 0) (fun ω (p : ι × ℝ≥0) => β p.1 p.2 ω) P) {ℓ : X → ℝ} {μ : ℝ}
    (hℓ : ℓ ᵥ* monodromy A T 0 = μ • ℓ) (hμ : |μ| < 1)
    (hq : 0 < ℓ ⬝ᵥ (stroboCov A B 1 T *ᵥ ℓ)) :
    TendstoInMeasure P (fun N ω => ywEst (fun k => ℓ ⬝ᵥ x (k * T) ω) N) atTop
      (fun _ => μ) := by
  have : IsProbabilityMeasure P := hx0.isProbabilityMeasure
  obtain ⟨hmean, hQ⟩ := moments_preBrownian hβ hind
  exact tendstoInMeasure_ywEst_stroboscopic (W := fun j u => β j u.toNNReal) hA hP hT B
    (fun j ω => (hβc j ω).comp continuous_real_toNNReal) (fun j u => hβm j _) hQ
    (fun j u _ => hmean j u) hxc hsol hx0m
    (isGaussianProcess_noiseFamily_preBrownian hβ hind hx0 hx0β)
    (fun i j u _ => integral_mul_preBrownian hβ hx0 hx0β i j u) hℓ hμ hq

end powerlib.ParametricResonance.ModeMeter
