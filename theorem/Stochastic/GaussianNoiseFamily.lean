import dependencies.Mathlib
import theorem.Attributes
import theorem.Stochastic.StroboscopicIndependence
import Mathlib.Probability.BrownianMotion.Basic

/-! # Gaussian noise families from independent channels

The Gaussian and independence results for the stroboscopic chain
(`theorem/Stochastic/StroboscopicIndependence.lean`) and the consistency of the mode meter
(`theorem/ParametricResonance/ModeMeterConsistency.lean`) assume that the initial state and the
noise values form one Gaussian process (`noiseFamily x₀ W`), together with Brownian second
moments and zero correlation with the initial state. This module derives these hypotheses from
primitive ones: Gaussian (in particular pre-Brownian) noise channels with mutually independent
paths and a Gaussian or deterministic initial state independent of the noise.

Scope.
* Finitely many channels `W_j : ℝ → Ω → ℝ`; independence is that of the path-valued maps
  `ω ↦ (u ↦ W_j(u, ω))` (product σ-algebra on `ℝ → ℝ`), and of `x₀` from the joint path
  `ω ↦ ((j, u) ↦ W_j(u, ω))`.
* Mathlib pre-Brownian motions (`IsPreBrownianReal`) live on `ℝ≥0`; they are read on `ℝ` as
  `W_j(u) = β_j(max u 0)` (`Real.toNNReal`), which is all the stroboscopic chain uses (`u ≥ 0`).
  The existence of such channels (a construction of Brownian motion) is not part of this
  module; it is `Schauder.isBrownianReal_brownianFamily` and `Schauder.iIndepFun_brownianFamily`
  (`theorem/Stochastic/BrownianConstruction.lean`).
* Generic mathematics; no model.

Source: the ambient excitation of IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023)
§2.1, eqs. (2-12), (2-14), and of the ENTSO-E/WindEurope Technical Group on Forced Oscillations
Report (2026); I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus* (1991) §2.1
(independent Brownian motions, Gaussian processes).

Results.
* `isGaussianProcess_prod_of_iIndepFun` — independent Gaussian processes are jointly Gaussian.
* `isGaussianProcess_sumElim_of_indepFun` — a Gaussian vector independent of a Gaussian process
  is jointly Gaussian with it.
* `isGaussianProcess_noiseFamily`, `isGaussianProcess_noiseFamily_const` — `noiseFamily x₀ W` is
  a Gaussian process for independent Gaussian channels and a Gaussian (independent) or
  deterministic initial state.
* `isGaussianProcess_noiseFamily_preBrownian`, `moments_preBrownian`, `integral_mul_preBrownian`
  — for independent pre-Brownian channels: the Gaussian family, `E W_j(u) = 0`,
  `E[W_j(u) W_l(v)] = δ_{jl} min(u, v)`, and `E[x₀_i W_j(u)] = 0`.
* `iIndepFun_initInnov_preBrownian` — `x₀, ξ_0, ξ_1, …` are mutually independent for Brownian
  noise and a Gaussian initial state independent of it.

Corrections.
* `StroboscopicIndependence`, `ModeMeterConsistency` (joint Gaussianity of the initial state and
  the noise is a hypothesis): it holds for independent pre-Brownian channels and a Gaussian or
  deterministic initial state independent of them.
-/

noncomputable section
namespace powerlib.Stochastic.Strobo

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Independent Gaussian processes are jointly Gaussian.** If `Z_a`, `a ∈ κ` (finitely many),
are Gaussian processes on a common time set and their paths are mutually independent, the joint
process `(a, t) ↦ Z_a(t)` is a Gaussian process. -/
@[tmio T, powerlib_foundation] theorem isGaussianProcess_prod_of_iIndepFun {κ T : Type*}
    [Fintype κ] {Z : κ → T → Ω → ℝ} (hZ : ∀ a, IsGaussianProcess (Z a) P)
    (hind : iIndepFun (fun a ω t => Z a t ω) P) :
    IsGaussianProcess (fun p : κ × T => Z p.1 p.2) P := by
  classical
  refine ⟨fun I => ?_⟩
  set U : Finset T := I.image Prod.snd with hU
  have hblk : HasGaussianLaw (fun ω a => U.restrict (Z a · ω)) P :=
    iIndepFun.hasGaussianLaw (X := fun a ω => U.restrict (Z a · ω))
      (fun a => (hZ a).hasGaussianLaw U)
      (hind.comp (fun _ f => U.restrict f) fun _ => Finset.measurable_restrict U)
  let K : (κ → U → ℝ) →L[ℝ] I → ℝ :=
    { toFun x p := x p.1.1 ⟨p.1.2, Finset.mem_image_of_mem _ p.2⟩
      map_add' x y := by ext; simp
      map_smul' c x := by ext; simp }
  have h : (fun ω => I.restrict (fun p : κ × T => Z p.1 p.2 ω)) =
      K ∘ fun ω a => U.restrict (Z a · ω) := by
    ext ω p
    rfl
  rw [h]
  exact hblk.map K

/-- **A Gaussian vector independent of a Gaussian process is jointly Gaussian with it.** If
`x₀` is a Gaussian vector on `ℝ^X` and `Y` a Gaussian process whose path is independent of
`x₀`, the family `(x₀_i)_{i ∈ X} ⊕ (Y_s)_s` is a Gaussian process. -/
@[tmio T, powerlib_foundation] theorem isGaussianProcess_sumElim_of_indepFun {X S : Type*}
    [Fintype X] {x₀ : Ω → X → ℝ} {Y : S → Ω → ℝ} (hx₀ : HasGaussianLaw x₀ P)
    (hY : IsGaussianProcess Y P) (hind : IndepFun x₀ (fun ω s => Y s ω) P) :
    IsGaussianProcess (Sum.elim (fun i ω => x₀ ω i) Y) P := by
  classical
  refine ⟨fun I => ?_⟩
  set U : Finset S := I.preimage Sum.inr Sum.inr_injective.injOn with hU
  have hpair : HasGaussianLaw (fun ω => (x₀ ω, U.restrict (Y · ω))) P :=
    IndepFun.hasGaussianLaw hx₀ (hY.hasGaussianLaw U)
      (hind.comp measurable_id (Finset.measurable_restrict U))
  let ext : (U → ℝ) →ₗ[ℝ] S → ℝ :=
    { toFun g s := if h : s ∈ U then g ⟨s, h⟩ else 0
      map_add' g g' := by ext s; by_cases h : s ∈ U <;> simp [h]
      map_smul' c g := by ext s; by_cases h : s ∈ U <;> simp [h] }
  let K₀ : ((X → ℝ) × (U → ℝ)) →ₗ[ℝ] I → ℝ :=
    { toFun z p := Sum.elim z.1 (ext z.2) p.1
      map_add' z z' := by ext ⟨p, hp⟩; rcases p with i | s <;> simp
      map_smul' c z := by ext ⟨p, hp⟩; rcases p with i | s <;> simp }
  let K : ((X → ℝ) × (U → ℝ)) →L[ℝ] I → ℝ := LinearMap.toContinuousLinearMap K₀
  have h : (fun ω => I.restrict (Sum.elim (fun i ω => x₀ ω i) Y · ω)) =
      K ∘ fun ω => (x₀ ω, U.restrict (Y · ω)) := by
    ext ω ⟨p, hp⟩
    rcases p with i | s
    · rfl
    · have hs : s ∈ U := by simpa [hU] using hp
      simp [K, K₀, ext, hs]
  rw [h]
  exact hpair.map K

section NoiseFamily

variable {X ι : Type*} [Fintype X] [Fintype ι]

/-- **The noise family is Gaussian from primitive hypotheses.** Gaussian noise channels
`W_j` with mutually independent paths, and a Gaussian initial state `x₀` independent of the
noise: `noiseFamily x₀ W` is a Gaussian process (the hypothesis of `isGaussianProcess_initInnov`,
`iIndepFun_initInnov` and `ModeMeter.tendstoInMeasure_ywEst_stroboscopic`). -/
@[tmio T, powerlib_foundation] theorem isGaussianProcess_noiseFamily {x₀ : Ω → X → ℝ}
    {W : ι → ℝ → Ω → ℝ} (hW : ∀ j, IsGaussianProcess (W j) P)
    (hWind : iIndepFun (fun j ω u => W j u ω) P) (hx₀ : HasGaussianLaw x₀ P)
    (hx₀W : IndepFun x₀ (fun ω (p : ι × ℝ) => W p.1 p.2 ω) P) :
    IsGaussianProcess (noiseFamily x₀ W) P :=
  isGaussianProcess_sumElim_of_indepFun hx₀ (isGaussianProcess_prod_of_iIndepFun hW hWind) hx₀W

/-- **Deterministic initial state.** Gaussian channels with independent paths and a fixed
initial state `c`: `noiseFamily (fun _ => c) W` is a Gaussian process. -/
@[tmio T, powerlib_foundation] theorem isGaussianProcess_noiseFamily_const
    [IsProbabilityMeasure P] (c : X → ℝ) {W : ι → ℝ → Ω → ℝ}
    (hW : ∀ j, IsGaussianProcess (W j) P) (hWind : iIndepFun (fun j ω u => W j u ω) P) :
    IsGaussianProcess (noiseFamily (fun _ => c) W) P := by
  refine isGaussianProcess_noiseFamily hW hWind ?_ (indepFun_const_left c _)
  have : P.map (fun _ : Ω => c) = Measure.dirac c := by
    rw [Measure.map_const, measure_univ, one_smul]
  have : IsGaussian (P.map fun _ : Ω => c) := by rw [this]; infer_instance
  exact IsGaussian.hasGaussianLaw aemeasurable_const

/-- **Independent pre-Brownian channels.** Mathlib pre-Brownian motions `β_j` on `ℝ≥0` with
mutually independent paths, read on `ℝ` as `W_j(u) = β_j(max u 0)`, and a Gaussian initial state
independent of them: `noiseFamily x₀ W` is a Gaussian process. -/
@[tmio T, powerlib_foundation] theorem isGaussianProcess_noiseFamily_preBrownian
    {x₀ : Ω → X → ℝ} {β : ι → ℝ≥0 → Ω → ℝ} (hβ : ∀ j, IsPreBrownianReal (β j) P)
    (hind : iIndepFun (fun j ω t => β j t ω) P) (hx₀ : HasGaussianLaw x₀ P)
    (hx₀β : IndepFun x₀ (fun ω (p : ι × ℝ≥0) => β p.1 p.2 ω) P) :
    IsGaussianProcess (noiseFamily x₀ fun j u => β j u.toNNReal) P := by
  refine isGaussianProcess_noiseFamily (fun j => (hβ j).isGaussianProcess.comp_right _)
    ?_ hx₀ ?_
  · exact hind.comp (fun _ (f : ℝ≥0 → ℝ) (u : ℝ) => f u.toNNReal) fun _ => by fun_prop
  · exact hx₀β.comp measurable_id
      (show Measurable fun (g : ι × ℝ≥0 → ℝ) (p : ι × ℝ) => g (p.1, p.2.toNNReal) by fun_prop)

omit [Fintype ι] in
/-- **Brownian second moments of independent pre-Brownian channels.** For `W_j(u) = β_j(max u 0)`
as above: `E W_j(u) = 0` and `E[W_j(u) W_l(v)] = δ_{jl} min(u, v)` for `u, v ≥ 0` (the noise
hypotheses of `StroboscopicChain` with `Q_w = 1`). -/
@[tmio T, powerlib_foundation] theorem moments_preBrownian [DecidableEq ι]
    {β : ι → ℝ≥0 → Ω → ℝ} (hβ : ∀ j, IsPreBrownianReal (β j) P)
    (hind : iIndepFun (fun j ω t => β j t ω) P) :
    (∀ j (u : ℝ), ∫ ω, β j u.toNNReal ω ∂P = 0) ∧
      ∀ j l u v, 0 ≤ u → 0 ≤ v →
        ∫ ω, β j u.toNNReal ω * β l v.toNNReal ω ∂P = (1 : Matrix ι ι ℝ) j l * min u v := by
  refine ⟨fun j u => (hβ j).integral_eval _, fun j l u v hu hv => ?_⟩
  have := (hβ j).isGaussianProcess.isProbabilityMeasure
  by_cases hjl : j = l
  · subst hjl
    have hL2 := fun t => ((hβ j).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    have hc := (hβ j).covariance_eval u.toNNReal v.toNNReal
    rw [covariance_eq_sub (hL2 _) (hL2 _), (hβ j).integral_eval, (hβ j).integral_eval,
      mul_zero, sub_zero] at hc
    rw [Matrix.one_apply_eq, one_mul]
    simp only [Pi.mul_apply] at hc
    rw [hc, NNReal.coe_min, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hv]
  · rw [Matrix.one_apply_ne hjl, zero_mul]
    have hI : IndepFun (β j u.toNNReal) (β l v.toNNReal) P :=
      (hind.indepFun hjl).comp (measurable_pi_apply u.toNNReal) (measurable_pi_apply v.toNNReal)
    rw [hI.integral_fun_mul_eq_mul_integral ((hβ j).aemeasurable _).aestronglyMeasurable
      ((hβ l).aemeasurable _).aestronglyMeasurable, (hβ j).integral_eval, zero_mul]

omit [Fintype X] [Fintype ι] in
/-- **An initial state independent of the channels is uncorrelated with them.** -/
@[tmio T, powerlib_foundation] theorem integral_mul_preBrownian {x₀ : Ω → X → ℝ}
    {β : ι → ℝ≥0 → Ω → ℝ} (hβ : ∀ j, IsPreBrownianReal (β j) P) (hx₀ : HasGaussianLaw x₀ P)
    (hx₀β : IndepFun x₀ (fun ω (p : ι × ℝ≥0) => β p.1 p.2 ω) P) (i : X) (j : ι) (u : ℝ) :
    ∫ ω, x₀ ω i * β j u.toNNReal ω ∂P = 0 := by
  have hI : IndepFun (fun ω => x₀ ω i) (β j u.toNNReal) P :=
    hx₀β.comp (measurable_pi_apply i) (measurable_pi_apply (j, u.toNNReal))
  rw [hI.integral_fun_mul_eq_mul_integral (hx₀.eval i).aemeasurable.aestronglyMeasurable
    ((hβ j).aemeasurable _).aestronglyMeasurable, (hβ j).integral_eval, mul_zero]

/-- **Independent Gaussian innovations from Brownian noise.** For the stroboscopic chain of
`ẋ = A(t) x + B β̇` driven by pre-Brownian channels `β_j` with continuous paths, measurable
marginals and mutually independent paths (read on `ℝ` as `β_j(max u 0)`), and a Gaussian
initial state `x₀` independent of them, the initial state and the innovations
`x₀, ξ_0, ξ_1, …` are mutually independent (`iIndepFun_initInnov` with `Q_w = 1`). -/
@[tmio T, powerlib_foundation] theorem iIndepFun_initInnov_preBrownian [DecidableEq X]
    [DecidableEq ι] {A : ℝ → Matrix X X ℝ} (hA : Continuous A) (B : Matrix X ι ℝ) {T : ℝ}
    (hT : 0 ≤ T) {β : ι → ℝ≥0 → Ω → ℝ} (hβ : ∀ j, IsPreBrownianReal (β j) P)
    (hind : iIndepFun (fun j ω t => β j t ω) P) (hβc : ∀ j ω, Continuous fun t => β j t ω)
    (hβm : ∀ j t, Measurable (β j t)) {x₀ : Ω → X → ℝ} (hx₀ : HasGaussianLaw x₀ P)
    (hx₀β : IndepFun x₀ (fun ω (p : ι × ℝ≥0) => β p.1 p.2 ω) P) :
    iIndepFun (initInnov x₀ fun k ω => stroboNoise A B T (fun j u => β j u.toNNReal ω) k) P := by
  obtain ⟨hmean, hQ⟩ := moments_preBrownian hβ hind
  exact iIndepFun_initInnov (W := fun j u => β j u.toNNReal) (Qw := 1) hA B hT
    (fun j ω => (hβc j ω).comp continuous_real_toNNReal) (fun j u => hβm j _) hQ
    (fun j u _ => hmean j u) (isGaussianProcess_noiseFamily_preBrownian hβ hind hx₀ hx₀β)
    (fun i j u _ => integral_mul_preBrownian hβ hx₀ hx₀β i j u)

end NoiseFamily

end powerlib.Stochastic.Strobo
