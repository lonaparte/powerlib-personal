import dependencies.Mathlib
import theorem.Attributes
import theorem.Stochastic.BrownianConstruction
import theorem.Stochastic.LinearSDE
import theorem.Periodic.ForcedRegime

/-! # Hypothesis-free instances of the Brownian-noise results

The Wiener-integral and linear-SDE results of the library take independent Brownian motions as
hypotheses (Mathlib's `IsPreBrownianReal`, continuous paths, measurable marginals, pairwise or
mutual independence). The Lévy–Ciesielski family `Schauder.brownianFamily`
(`theorem/Stochastic/BrownianConstruction.lean`) satisfies all of them, so these results hold
for a constructed noise with no hypothesis on the noise left. For time-varying linear SDEs the
library also takes a pathwise solution of the integral equation as a hypothesis; `pathSol`
constructs one along every continuous noise path.

Scope.
* The noise is `brownianFamily` on `Π j, Coeff` with the product measure
  `Measure.infinitePi fun _ => coeffLaw`, read on `ℝ` as `u ↦ β_j(max u 0)` (`Real.toNNReal`), as
  in `theorem/Stochastic/WienerIntegral.lean` and `theorem/Stochastic/LinearSDE.lean`.
* `pathSol`: the integral equation `x(t) = x(0) + ∫₀ᵗ A(s) x(s) ds + B (w(t) − w(0))` of
  `dx = A(t) x dt + B dw` for continuous `A` and continuous noise paths `w_j`, solved by
  `x = y + B (w − w(0))` with `y` the forced response of `ẏ = A(t) y + A(t) B (w(t) − w(0))`,
  `y(0) = x₀` (LeanForControl's `forcedResponse`). Deterministic, path by path; all `t ∈ ℝ`.
* Generic mathematics; no model, no measured record (Rules §2a).

Source: I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed. (1991)
§2.3 (existence of Brownian motion), §5.6 (linear equations with additive noise, solved path by
path); the ambient-noise setting of IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023)
§2.1, eqs. (2-12), (2-14), and §3.6.1, eq. (3-33).

Results.
* `indepFun_brownianFamily` — distinct members of the family are independent at all times;
  `isBrownianType_brownianFamily` — the family is noise of Brownian type with `Q = 1`.
* `covariance_wienerIntegral_brownianFamily` — the Wiener isometry
  `Cov(∫₀ᵗ f dB_k, ∫₀ˢ g dB_l) = δ_kl ∫₀^{min(t, s)} f g` for the constructed noise.
* `sdeSol_brownianFamily`, `tendsto_covariance_sdeSol_brownianFamily` — mean, covariance
  `e^{(t−s)A} Σ(s)` and the stationary autocovariance of the constant-coefficient linear SDE
  driven by the constructed noise.
* `pathSol`, `pathSol_zero`, `continuous_pathSol`, `pathSol_integral_eq` — **existence** of a
  continuous pathwise solution of `x(t) = x(0) + ∫₀ᵗ A(s) x(s) ds + B (w(t) − w(0))` for
  continuous `A` (time-varying, e.g. periodic) and continuous noise paths.

Corrections.
* `WienerIntegral`, `LinearSDE`, `StroboscopicChain`, `ModeMeterBrownian` (Brownian noise and a
  pathwise solution enter as hypotheses): both exist; the hypotheses are discharged here and in
  `theorem/ParametricResonance/ModeMeterConstructed.lean`.
-/

noncomputable section
namespace powerlib.Stochastic.Schauder

open MeasureTheory ProbabilityTheory Filter Matrix NormedSpace
open scoped NNReal Topology
open powerlib.Stochastic.Wiener (wienerIntegral)
open powerlib.Stochastic.LinearSDE (sdeSol detSol gramian sdeSol_brownian
  tendsto_covariance_sdeSol_brownian)

variable {ι : Type*}

/-- **Pairwise independence of the constructed family**: for `k ≠ l` and all times `s, t`,
`β_k(s)` and `β_l(t)` are independent. -/
@[tmio T, powerlib_foundation] theorem indepFun_brownianFamily {k l : ι} (hkl : k ≠ l)
    (s t : ℝ≥0) : IndepFun (brownianFamily k s) (brownianFamily l t)
      (Measure.infinitePi fun _ : ι => coeffLaw) :=
  (iIndepFun_brownianFamily.indepFun hkl).comp (measurable_pi_apply s) (measurable_pi_apply t)

/-- **The constructed family is noise of Brownian type** with `Q = 1`. -/
@[tmio T, powerlib_foundation] theorem isBrownianType_brownianFamily [DecidableEq ι] :
    Wiener.IsBrownianType (fun k (u : ℝ) ω => brownianFamily k u.toNNReal ω) 1
      (Measure.infinitePi fun _ : ι => coeffLaw) :=
  Wiener.isBrownianType_brownian_of_iIndepFun (fun k => (isBrownianReal_brownianFamily k).1)
    iIndepFun_brownianFamily continuous_brownianFamily measurable_brownianFamily

/-- **Wiener isometry for the constructed Brownian motions**: for `C¹` integrands `f, g` and
`t, s ≥ 0`, `Cov(∫₀ᵗ f dβ_k, ∫₀ˢ g dβ_l) = δ_kl ∫₀^{min(t, s)} f(r) g(r) dr`. -/
@[tmio T, powerlib_foundation] theorem covariance_wienerIntegral_brownianFamily [DecidableEq ι]
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (k l : ι) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    cov[fun ω => wienerIntegral f (fun u => brownianFamily k u.toNNReal ω) t,
      fun ω => wienerIntegral g (fun u => brownianFamily l u.toNNReal ω) s;
      Measure.infinitePi fun _ : ι => coeffLaw] =
      (1 : Matrix ι ι ℝ) k l * ∫ r in (0 : ℝ)..min t s, f r * g r :=
  Wiener.covariance_wienerIntegral isBrownianType_brownianFamily hf hg k l ht hs

/-- **The linear SDE driven by the constructed noise**: for `0 ≤ s ≤ t`, deterministic `x₀`, `f`,
`E x(t) = e^{tA}x₀ + ∫₀ᵗ e^{(t−s)A} f(s) ds` and `Cov(x_i(t), x_j(s)) = (e^{(t−s)A} Σ(s))_{ij}`
with `Σ(s) = ∫₀ˢ e^{uA} B Bᵀ e^{uAᵀ} du`. -/
@[tmio T, powerlib_foundation] theorem sdeSol_brownianFamily [Fintype ι] [DecidableEq ι] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) ι ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i j : Fin n) :
    ∫ ω, sdeSol A f B x₀ (fun k u => brownianFamily k u.toNNReal ω) t i
        ∂(Measure.infinitePi fun _ : ι => coeffLaw) = detSol A f x₀ t i ∧
    cov[fun ω => sdeSol A f B x₀ (fun k u => brownianFamily k u.toNNReal ω) t i,
      fun ω => sdeSol A f B x₀ (fun k u => brownianFamily k u.toNNReal ω) s j;
      Measure.infinitePi fun _ : ι => coeffLaw] =
      (exp ((t - s) • A) * gramian A (B * Bᵀ) s) i j :=
  sdeSol_brownian A f B x₀ (fun k => (isBrownianReal_brownianFamily k).1)
    (fun _ _ hkl s t => indepFun_brownianFamily hkl s t) continuous_brownianFamily
    measurable_brownianFamily hs hst i j

/-- **Stationary autocovariance under the constructed noise**: for Hurwitz `A` there is a positive
semidefinite solution `Σ∞` of `A Σ∞ + Σ∞ Aᵀ + B Bᵀ = 0` with
`Cov(x_i(s + τ), x_j(s)) → (e^{τA} Σ∞)_{ij}` as `s → ∞`, for every lag `τ ≥ 0`. -/
@[tmio T, powerlib_foundation] theorem tendsto_covariance_sdeSol_brownianFamily {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : LinearSystems.IsHurwitz A)
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ Pinf : Matrix (Fin n) (Fin n) ℝ, Lyapunov.SolvesCovLyapunov A Pinf (B * Bᵀ) ∧
      Pinf.PosSemidef ∧ ∀ τ, 0 ≤ τ → ∀ i j : Fin n,
        Tendsto (fun s => cov[fun ω => sdeSol A f B x₀
            (fun k u => brownianFamily k u.toNNReal ω) (s + τ) i,
          fun ω => sdeSol A f B x₀ (fun k u => brownianFamily k u.toNNReal ω) s j;
          Measure.infinitePi fun _ : Fin m => coeffLaw]) atTop
          (𝓝 ((exp (τ • A) * Pinf) i j)) :=
  tendsto_covariance_sdeSol_brownian hA f B x₀ (fun k => (isBrownianReal_brownianFamily k).1)
    (fun _ _ hkl s t => indepFun_brownianFamily hkl s t) continuous_brownianFamily
    measurable_brownianFamily

/-! ## Pathwise solutions of time-varying linear SDEs -/

variable {X : Type*} [Fintype X] [DecidableEq X] [Fintype ι]

/-- **Pathwise solution** of `dx = A(t) x dt + B dw` from `x(0) = x₀` along noise paths `w`:
`x(t) = y(t) + B (w(t) − w(0))`, `y` the forced response of `ẏ = A(t) y + A(t) B (w(t) − w(0))`
from `y(0) = x₀`. -/
def pathSol (A : ℝ → Matrix X X ℝ) (B : Matrix X ι ℝ) (x₀ : X → ℝ) (w : ι → ℝ → ℝ) (t : ℝ) :
    X → ℝ :=
  LinearSystems.forcedResponse A (fun _ => (1 : Matrix X X ℝ))
      (fun s => A s *ᵥ (B *ᵥ fun j => w j s - w j 0)) 0 x₀ t +
    B *ᵥ fun j => w j t - w j 0

/-- The pathwise solution starts at `x₀`. -/
@[tmio T, powerlib_foundation] theorem pathSol_zero (A : ℝ → Matrix X X ℝ) (B : Matrix X ι ℝ)
    (x₀ : X → ℝ) (w : ι → ℝ → ℝ) : pathSol A B x₀ w 0 = x₀ := by
  have h : LinearSystems.forcedResponse A (fun _ => (1 : Matrix X X ℝ))
      (fun s => A s *ᵥ (B *ᵥ fun j => w j s - w j 0)) 0 x₀ 0 = x₀ :=
    LinearSystems.variationOfConstants_self 0 _
  have e : (fun j => w j 0 - w j 0) = (0 : ι → ℝ) := funext fun j => sub_self _
  unfold pathSol
  rw [h, e, Matrix.mulVec_zero, add_zero]

/-- The forced part of `pathSol` solves `ẏ = A(t) (y + B (w(t) − w(0)))`. -/
@[tmio T, powerlib_foundation] private theorem hasDerivAt_pathSol_forced {A : ℝ → Matrix X X ℝ}
    (hA : Continuous A) (B : Matrix X ι ℝ) (x₀ : X → ℝ) {w : ι → ℝ → ℝ}
    (hw : ∀ j, Continuous (w j)) (t : ℝ) :
    HasDerivAt (LinearSystems.forcedResponse A (fun _ => (1 : Matrix X X ℝ))
      (fun s => A s *ᵥ (B *ᵥ fun j => w j s - w j 0)) 0 x₀)
      (A t *ᵥ pathSol A B x₀ w t) t := by
  have hf : Continuous fun s => A s *ᵥ (B *ᵥ fun j => w j s - w j 0) :=
    hA.matrix_mulVec (continuous_const.matrix_mulVec
      (continuous_pi fun j => (hw j).sub continuous_const))
  have h := Periodic.hasDerivAt_forcedResponse hA hf 0 x₀ t
  rw [← Matrix.mulVec_add] at h
  exact h

/-- The pathwise solution is continuous in time. -/
@[tmio T, powerlib_foundation] theorem continuous_pathSol {A : ℝ → Matrix X X ℝ}
    (hA : Continuous A) (B : Matrix X ι ℝ) (x₀ : X → ℝ) {w : ι → ℝ → ℝ}
    (hw : ∀ j, Continuous (w j)) : Continuous (pathSol A B x₀ w) := by
  have hy : Continuous (LinearSystems.forcedResponse A (fun _ => (1 : Matrix X X ℝ))
      (fun s => A s *ᵥ (B *ᵥ fun j => w j s - w j 0)) 0 x₀) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_pathSol_forced hA B x₀ hw t).continuousAt
  unfold pathSol
  exact hy.add (continuous_const.matrix_mulVec
    (continuous_pi fun j => (hw j).sub continuous_const))

/-- **Existence of a pathwise solution**: for continuous `A` and continuous noise paths,
`x = pathSol A B x₀ w` is continuous and solves
`x(t) = x(0) + ∫₀ᵗ A(s) x(s) ds + B (w(t) − w(0))` for every `t`. -/
@[tmio T, powerlib_foundation] theorem pathSol_integral_eq {A : ℝ → Matrix X X ℝ}
    (hA : Continuous A) (B : Matrix X ι ℝ) (x₀ : X → ℝ) {w : ι → ℝ → ℝ}
    (hw : ∀ j, Continuous (w j)) (t : ℝ) :
    pathSol A B x₀ w t = pathSol A B x₀ w 0 + (∫ s in (0 : ℝ)..t, A s *ᵥ pathSol A B x₀ w s) +
      B *ᵥ fun j => w j t - w j 0 := by
  have hcont : Continuous fun s => A s *ᵥ pathSol A B x₀ w s :=
    hA.matrix_mulVec (continuous_pathSol hA B x₀ hw)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_pathSol_forced hA B x₀ hw s) (hcont.intervalIntegrable 0 t)
  have h0 : LinearSystems.forcedResponse A (fun _ => (1 : Matrix X X ℝ))
      (fun s => A s *ᵥ (B *ᵥ fun j => w j s - w j 0)) 0 x₀ 0 = x₀ :=
    LinearSystems.variationOfConstants_self 0 _
  rw [pathSol_zero, hftc, h0]
  simp only [pathSol]
  abel

end powerlib.Stochastic.Schauder
