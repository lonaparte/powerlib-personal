import dependencies.Mathlib
import theorem.Attributes
import theorem.ParametricResonance.ModeMeterBrownian
import theorem.Stochastic.BrownianInstances

/-! # The Floquet mode meter on constructed Brownian ambient data

`ModeMeter.tendstoInMeasure_ywEst_preBrownian` (consistency of the stroboscopic Yule–Walker mode
meter on a periodic linear SDE) takes as hypotheses a family of independent pre-Brownian motions
with continuous paths and measurable marginals, a Gaussian initial state independent of it, and
a pathwise solution of the SDE. All of these are constructed in the library: the Lévy–Ciesielski
family `Schauder.brownianFamily` (`theorem/Stochastic/BrownianConstruction.lean`) and the
pathwise solution `Schauder.pathSol` (`theorem/Stochastic/BrownianInstances.lean`). This module
states the consistency theorem with only the hypotheses on the periodic system and the observed
mode left.

Scope.
* The periodic linear SDE `dx = A(t) x dt + B dβ`, `A` continuous and `T`-periodic, driven by
  the constructed independent Brownian motions `β_j` (`j ∈ ι`, finite) on
  `Π j, Coeff` with `Measure.infinitePi fun _ => coeffLaw`, read on `ℝ` as `β_j(max u 0)`;
  `Q_w = 1` (other intensities enter through `B`).
* The state is the pathwise solution `pathSol` from a deterministic initial state `x₀`.
* Generic mathematics; no model, no measured record (Rules §2a).

Source: the ambient mode-meter setting of IEEE PES TR-110 "Forced Oscillations in Power Systems"
(2023) §2.1, eqs. (2-12), (2-14), and of the ENTSO-E/WindEurope Technical Group on Forced
Oscillations Report (2026); Brockwell and Davis, *Time Series: Theory and Methods*, §8.1
(Yule–Walker estimation of an AR(1)); I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic
Calculus* (1991) §2.3 (existence of Brownian motion).

Results.
* `tendstoInMeasure_ywEst_brownianFamily` — the Yule–Walker mode meter `μ̂_N` on the stroboscopic
  samples `z_k = ℓ ⬝ x(kT)` of the constructed SDE solution converges in probability to the
  Floquet multiplier `μ` (`ℓᵀ M = μ ℓᵀ`, `|μ| < 1`, `ℓᵀ Q ℓ > 0`), with no hypothesis on the
  noise or on the solution.
-/

noncomputable section
namespace powerlib.ParametricResonance.ModeMeter

open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal
open powerlib.Periodic (monodromy)
open powerlib.Stochastic.Strobo (stroboCov)
open powerlib.Estimation.YuleWalker (ywEst)
open powerlib.Stochastic.Schauder (Coeff coeffLaw brownianFamily pathSol pathSol_zero
  pathSol_integral_eq continuous_pathSol isBrownianReal_brownianFamily iIndepFun_brownianFamily
  continuous_brownianFamily measurable_brownianFamily)

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- **Consistency of the stroboscopic Yule–Walker mode meter, constructed Brownian noise.** Let
`A` be continuous and `T`-periodic, and let `x = pathSol A B x₀ β` be the pathwise solution of
`dx = A(t) x dt + B dβ` from the deterministic state `x₀`, driven by the constructed independent
Brownian motions `β_j = brownianFamily j`. If `ℓᵀ M = μ ℓᵀ` for the monodromy matrix
`M = Φ(T, 0)` with `|μ| < 1` and `ℓᵀ Q ℓ > 0` (`Q = stroboCov A B 1 T`), the Yule–Walker
estimate from the stroboscopic mode samples `z_k = ℓ ⬝ x(kT)` converges in probability to `μ`. -/
@[tmio T, powerlib_foundation] theorem tendstoInMeasure_ywEst_brownianFamily
    {A : ℝ → Matrix X X ℝ} {T : ℝ} (hA : Continuous A) (hP : Function.Periodic A T) (hT : 0 < T)
    (B : Matrix X ι ℝ) (x₀ : X → ℝ) {ℓ : X → ℝ} {μ : ℝ}
    (hℓ : ℓ ᵥ* monodromy A T 0 = μ • ℓ) (hμ : |μ| < 1)
    (hq : 0 < ℓ ⬝ᵥ (stroboCov A B 1 T *ᵥ ℓ)) :
    TendstoInMeasure (Measure.infinitePi fun _ : ι => coeffLaw)
      (fun N ω => ywEst (fun k => ℓ ⬝ᵥ
        pathSol A B x₀ (fun j u => brownianFamily j u.toNNReal ω) (k * T)) N) atTop
      (fun _ => μ) := by
  set P : Measure (ι → Coeff) := Measure.infinitePi fun _ : ι => coeffLaw
  have hw : ∀ (ω : ι → Coeff) j, Continuous fun u : ℝ => brownianFamily j u.toNNReal ω :=
    fun ω j => (continuous_brownianFamily j ω).comp continuous_real_toNNReal
  have h0 : (fun ω : ι → Coeff =>
      pathSol A B x₀ (fun j u => brownianFamily j u.toNNReal ω) 0) = fun _ => x₀ :=
    funext fun ω => pathSol_zero A B x₀ _
  have hx0 : HasGaussianLaw (fun ω : ι → Coeff =>
      pathSol A B x₀ (fun j u => brownianFamily j u.toNNReal ω) 0) P := by
    rw [h0]
    refine ⟨aemeasurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul]
    infer_instance
  refine tendstoInMeasure_ywEst_preBrownian hA hP hT B
    (fun j => (isBrownianReal_brownianFamily j).1) iIndepFun_brownianFamily
    continuous_brownianFamily measurable_brownianFamily
    (fun ω => (continuous_pathSol hA B x₀ (hw ω)).continuousOn)
    (fun ω t _ => pathSol_integral_eq hA B x₀ (hw ω) t)
    (fun i => by simp only [pathSol_zero]; exact measurable_const) hx0
    (by rw [h0]; exact indepFun_const_left _ _) hℓ hμ hq

end powerlib.ParametricResonance.ModeMeter
