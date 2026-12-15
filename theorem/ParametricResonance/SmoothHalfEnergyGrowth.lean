import theorem.ParametricResonance.TongueRealMultiplier
import theorem.ParametricResonance.MixedSignature
import theorem.ParametricResonance.ForcedOrbitCriticalMultipliers

/-! # The smooth-field unstable side of the half-integer signature

`PeriodDoubledRecord.smooth_orbit_halfEnergy_decay` is the stable side for a `C³` field `F(x, w)`
driven by `w₀ + εd(t)`: below the 2:1 tongue the forced orbit carries no half-integer content and
the half-integer energy of every nearby solution decays exponentially. This file is the unstable
side. Inside the tongue (`|λ₁| < |g/2|` in the first-order averaging test) the variational
equation along the forced orbit has a real multiplier `μ < −1`
(`TongueRealMultiplier.smooth_orbit_real_multiplier_vec`); the field has a Lipschitz derivative on
a ball (`ForcedOrbit.exists_lipschitz_ball`), hence the two-point remainder
`‖G(t, y + e) − G(t, y + e') − J(t)(e − e')‖ ≤ L max(‖e‖, ‖e'‖) ‖e − e'‖` on a tube around the
orbit (`two_point_remainder`); and the Chetaev argument
`MixedSignature.halfEnergy_growth_of_real_multiplier` gives: the orbit has zero half-integer
energy, while every solution started at `y(s) + θv` (`v` the real eigenvector of `μ`) has
half-integer energy `≥ c θ² b^{2k}` over the window `[s + kT, s + (k + 2)T]` for every
`b < |μ|` (exponential growth for `b > 1`) as long as it stays in the tube, and it leaves the
tube for every `θ ≠ 0` (`MixedSignature.escape_of_real_multiplier`).

Model boundary.
* The hypotheses of `TongueRealMultiplier.smooth_orbit_real_multiplier_vec`: `F : ℝ^X × W → ℝ^X`
  `C³` at an equilibrium `q₀`, drive `w₀ + εd(t)` with `d` continuous and `T`-periodic,
  `T = 2π/(2Ω)`, harmonic first-order data `β`, `G`, real modal coordinates of `∂ₓF(q₀)` with the
  pair `±jΩ` and `ρ(e^{TA_s}) < 1`, state perturbation `εA₀'`, inside the tongue
  `|u A₀' r|² < |u A₁ r̄/2|²`; deviation coordinates `x = state − x₀`.
* The conclusions hold for all small `ε > 0` and every `T`-periodic solution `y` with
  `‖y‖ ≤ cε` (the forced orbit, which exists); `μ`, `v`, the constants and the tube radius
  depend on `ε` and `y`.
* The first-order boundary `|λ₁| = |g/2|` (section `Boundary`): the hypotheses of
  `ForcedOrbitCritical.smooth_orbit_boundary_multipliers` (`C⁴` field, scalar drive
  `w₀ + εV̂ cos ωt`, `T = 2π/ω`, `σ = −Re λ₁ > 0`) and `Δ < 0` (`Δ = orbitMixed …`); the critical
  multiplier `μ_c = −1 + (Δ/(2σ))ε² + O(ε³)` is then real and below `−1`, and the same
  composition with `smJ` in place of `smJV` gives the growth and the escape. For `Δ > 0` the
  orbit is stable (`ForcedOrbitSecond.smooth_orbit_boundary_floquet`); `Δ = 0` is not covered.

Source: wave-13 brief, item 9; wave-14 brief H3, item 1; wave-12 report D8 ("Not done"); IEEE
PES TR-110 "Forced Oscillations in Power Systems" (2023), §3.2 (start-up of a sub-synchronous
half-frequency oscillation); ENTSO-E/WindEurope Technical Group on Forced Oscillations Report
(2026), §1.1; technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07) §2.2; N. G. Chetaev,
*The Stability of Motion* (1961) (instability theorem);
`MixedSignature.halfEnergy_growth_of_real_multiplier`;
`ForcedOrbitCritical.smooth_orbit_boundary_multipliers`.

Results.
* `two_point_remainder` — a map with an `K`-Lipschitz derivative on a ball has
  `‖G(a + h) − G(a + h') − DG(a)(h − h')‖ ≤ K max(‖h‖, ‖h'‖) ‖h − h'‖`.
* `smooth_orbit_halfEnergy_growth` — inside the tongue: zero half-integer energy on the orbit,
  `≥ c θ² b^{2k}` on nearby solutions along the unstable direction.
* `smooth_orbit_halfEnergy_escape` — every such solution with `θ ≠ 0` leaves a fixed tube.
* `smooth_boundary_halfEnergy_growth`, `smooth_boundary_halfEnergy_escape` — the same on the
  first-order boundary with `Δ < 0`, with the real multiplier `μ < −1`,
  `|μ − (−1 + (Δ/(2σ))ε²)| ≤ Kε³`.

Corrections.
None: an extension (the unstable side of `PeriodDoubledRecord.smooth_orbit_halfEnergy_decay`).

Family and connection conclusions.
None: static evidence on smooth periodically forced ODEs (local instability, signature growth).
-/

noncomputable section
namespace powerlib.ParametricResonance.SmoothHalfEnergy

open Complex Matrix Set Filter Topology Metric
open scoped Matrix.Norms.Operator
open Transform (complexSymm)
open TwoToOne (modReal)
open BlockAveraging (expS physLeft physRight)
open ForcedOrbit (harm smMwV matX DxC smDx smJV matX_mulVec norm_prod_zero)
open MixedSignature (halfEnergyVec halfEnergy_periodic)

section Lipschitz

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **Two-point Taylor remainder from a Lipschitz derivative.** If `G` has derivative
`fderiv G` on the closed ball `B(q₀, R)`, `K`-Lipschitz there, and the ball of radius
`max(‖h‖, ‖h'‖)` about `a` lies in it, then
`‖G(a + h) − G(a + h') − DG(a)(h − h')‖ ≤ K max(‖h‖, ‖h'‖) ‖h − h'‖`. -/
@[tmio T, powerlib_foundation] theorem two_point_remainder {G : P → V} {q0 : P} {R K : ℝ}
    (hK : 0 ≤ K) (hd : ∀ q ∈ closedBall q0 R, HasFDerivAt G (fderiv ℝ G q) q)
    (hl : ∀ q ∈ closedBall q0 R, ∀ q' ∈ closedBall q0 R,
      ‖fderiv ℝ G q - fderiv ℝ G q'‖ ≤ K * ‖q - q'‖)
    {a h h' : P} (hsub : closedBall a (max ‖h‖ ‖h'‖) ⊆ closedBall q0 R) :
    ‖G (a + h) - G (a + h') - fderiv ℝ G a (h - h')‖ ≤ K * max ‖h‖ ‖h'‖ * ‖h - h'‖ := by
  set m := max ‖h‖ ‖h'‖ with hm
  have ha : a ∈ closedBall q0 R := hsub (mem_closedBall_self (le_max_of_le_left (norm_nonneg h)))
  have hmem : ∀ k : P, ‖k‖ ≤ m → a + k ∈ closedBall a m := fun k hk => by
    simpa [mem_closedBall, dist_eq_norm] using hk
  have h1 := (convex_closedBall a m).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := G) (φ := fderiv ℝ G a) (C := K * m)
    (fun q hq => (hd q (hsub hq)).hasFDerivWithinAt)
    (fun q hq => (hl q (hsub hq) a ha).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hq) hK))
    (hmem h' (le_max_right _ _)) (hmem h (le_max_left _ _))
  rwa [add_sub_add_left_eq_sub] at h1

end Lipschitz

section Smooth

variable {X W : Type*} [Fintype X] [DecidableEq X] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The two-point remainder of the driven smooth field along small periodic solutions: for a
`C²` field there are `ρ > 0`, `L ≥ 0` such that for all small `ε > 0` and every `y` with
`‖y‖ ≤ cε`, on the `ρ`-tube about `y` the field
`G_ε(t, v) = F(x₀ + v, w₀ + εd(t)) + εA₀' v` has the two-point remainder with constant `L`
relative to `J(t) = smJV F q₀ d A₀' ε t (y t)`. -/
@[tmio T, powerlib_foundation] private theorem smooth_tube_remainder
    {F : (X → ℝ) × W → X → ℝ} {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 2 F q0) {d : ℝ → W}
    {a c : ℝ} (ha : ∀ t, ‖d t‖ ≤ a) (A0' : Matrix X X ℝ) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 ≤ L ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
      (∀ t, ‖y t‖ ≤ c * ε) → ∀ t (e e' : X → ℝ), ‖e‖ ≤ ρ → ‖e'‖ ≤ ρ →
        ‖(F (q0.1 + (y t + e), q0.2 + ε • d t) + ε • (A0' *ᵥ (y t + e))) -
          (F (q0.1 + (y t + e'), q0.2 + ε • d t) + ε • (A0' *ᵥ (y t + e'))) -
          smJV F q0 d A0' ε t (y t) *ᵥ (e - e')‖ ≤ L * max ‖e‖ ‖e'‖ * ‖e - e'‖ := by
  obtain ⟨R, KL, hR, hKL, hdR, hl⟩ := ForcedOrbit.exists_lipschitz_ball hF
  refine ⟨R / 3, KL, by positivity, hKL, ?_⟩
  have hlim : Tendsto (fun ε : ℝ => (c * ε, ε * a)) (𝓝[>] 0) (𝓝 (0, 0)) := by
    have h0 := ((by fun_prop : Continuous fun ε : ℝ => (c * ε, ε * a))).tendsto 0
    simp only [mul_zero, zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), p.1 < R / 3 ∧ p.2 < R / 3 :=
    ((continuous_fst.tendsto _).eventually (gt_mem_nhds (by positivity))).and
      ((continuous_snd.tendsto _).eventually (gt_mem_nhds (by positivity)))
  filter_upwards [hlim.eventually hopen, self_mem_nhdsWithin] with ε ⟨hcR, haR⟩ hε y hy t e e'
    he he'
  have hε0 : (0 : ℝ) ≤ ε := le_of_lt hε
  set b : (X → ℝ) × W := (q0.1 + y t, q0.2 + ε • d t) with hbdef
  have hb : ‖b - q0‖ ≤ R / 3 := by
    rw [hbdef, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left]
    refine max_le ((hy t).trans hcR.le) ?_
    rw [norm_smul, Real.norm_of_nonneg hε0]
    have := mul_le_mul_of_nonneg_left (ha t) hε0
    linarith
  have hsub : closedBall b (max ‖((e, (0 : W)) : (X → ℝ) × W)‖
      ‖((e', (0 : W)) : (X → ℝ) × W)‖) ⊆ closedBall q0 R := by
    intro q hq
    rw [mem_closedBall, dist_eq_norm] at hq ⊢
    rw [norm_prod_zero, norm_prod_zero] at hq
    have hmx : max ‖e‖ ‖e'‖ ≤ R / 3 := max_le he he'
    have := norm_sub_le_norm_sub_add_norm_sub q b q0
    linarith
  have h := two_point_remainder hKL hdR hl hsub
  rw [norm_prod_zero, norm_prod_zero] at h
  have hdiff : ((e, (0 : W)) : (X → ℝ) × W) - (e', 0) = (e - e', 0) := by ext <;> simp
  rw [hdiff, norm_prod_zero] at h
  have e1 : ∀ k : X → ℝ, ((q0.1 + (y t + k), q0.2 + ε • d t) : (X → ℝ) × W) = b + (k, 0) :=
    fun k => by rw [hbdef]; ext <;> simp [add_assoc]
  have e2 : smJV F q0 d A0' ε t (y t) *ᵥ (e - e') =
      fderiv ℝ F b (e - e', 0) + ε • (A0' *ᵥ (e - e')) := by
    rw [smJV, Matrix.add_mulVec, Matrix.smul_mulVec, matX_mulVec]
  rw [e1, e1, e2]
  convert h using 2
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, smul_add, smul_sub]
  abel

/-- The data of the unstable side: inside the tongue, for all small `ε > 0`, every small
periodic solution `y` has a continuous periodic variational matrix, a real multiplier
`μ < −1` in the spectrum of its monodromy, and the two-point remainder on a tube. -/
@[tmio T, powerlib_foundation] private theorem smooth_tongue_data
    {F : (X → ℝ) × W → X → ℝ} {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0)
    {Ω : ℝ} (hΩ : 0 < Ω) {d : ℝ → W} (hd : Continuous d)
    (hdp : ∀ t, d (t + 2 * Real.pi / (2 * Ω)) = d t) {β : X → ℂ} {G : Matrix X X ℂ}
    (hβ : ∀ t, fderiv ℝ F q0 (0, d t) = harm β (2 * Ω) t)
    (hG : ∀ t, smMwV F q0 (d t) = modReal G (2 * Ω) t) {r u : X → ℂ}
    (hmod : ∃ (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧ Q * matX F q0 * P = fromBlocks (complexSymm 0 Ω) 0 0 As ∧
      physLeft Q = u ∧ physRight P = r ∧
      spectralRadius ℂ ((expS As (2 * Real.pi / (2 * Ω))).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ} (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = β)
    (A0' : Matrix X X ℝ)
    (hg : ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2 <
      ‖u ⬝ᵥ ((DxC (smDx F q0) z + G) *ᵥ star r) / 2‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) ∧
      ∃ ρ L : ℝ, 0 < ρ ∧ 0 ≤ L ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) →
        Continuous (fun t => smJV F q0 d A0' ε t (y t)) ∧
          Function.Periodic (fun t => smJV F q0 d A0' ε t (y t)) (2 * Real.pi / (2 * Ω)) ∧
          (∀ t (e e' : X → ℝ), ‖e‖ ≤ ρ → ‖e'‖ ≤ ρ →
            ‖(F (q0.1 + (y t + e), q0.2 + ε • d t) + ε • (A0' *ᵥ (y t + e))) -
              (F (q0.1 + (y t + e'), q0.2 + ε • d t) + ε • (A0' *ᵥ (y t + e'))) -
              smJV F q0 d A0' ε t (y t) *ᵥ (e - e')‖ ≤ L * max ‖e‖ ‖e'‖ * ‖e - e'‖) ∧
          ∃ μ : ℝ, μ < -1 ∧ (μ : ℂ) ∈ spectrum ℂ ((Periodic.monodromy
            (fun t => smJV F q0 d A0' ε t (y t)) (2 * Real.pi / (2 * Ω)) 0).map
              (algebraMap ℝ ℂ)) := by
  obtain ⟨c, hc, hex, hmul⟩ := TongueRealMultiplier.smooth_orbit_real_multiplier_vec hF hF0 hΩ hd
    hdp hβ hG hmod hz A0' hg
  obtain ⟨a, ha⟩ := Periodic.exists_bound_of_periodic hd hdp (by positivity)
  obtain ⟨ρ, L, hρ, hL, hrem⟩ := smooth_tube_remainder (c := c)
    (hF.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) ha A0'
  refine ⟨c, hc, hex, ρ, L, hρ, hL, ?_⟩
  filter_upwards [hmul, hrem] with ε hε hεr y hyp hyb hyd
  obtain ⟨hJc, hJp, μ, hμ, w, hw, hMw⟩ := hε y hyp hyb hyd
  refine ⟨hJc, hJp, hεr y hyb, μ, hμ, BlockAveraging.mem_spectrum_of_det ?_⟩
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMw, sub_self]

/-- **Smooth field, unstable side: growth of the half-integer energy inside the tongue.** Under
the hypotheses of `TongueRealMultiplier.smooth_orbit_real_multiplier_vec` (a `C³` field `F` at an
equilibrium, drive `w₀ + εd(t)`, `T = 2π/(2Ω)`, inside the 2:1 tongue), for all small `ε > 0`
the forced orbit `y` exists, and every `T`-periodic solution `y` with `‖y‖ ≤ cε` carries no
half-integer content, while the variational monodromy has a real multiplier `μ < −1` such that
for every `0 ≤ b < |μ|` and every start time `s` there are a real eigenvector `v ≠ 0` (at `s`),
`c', C`, and a tube radius `η > 0` with: every solution `x` of the driven system with
`x(s) = y(s) + θv` staying in the `η`-tube on `[s, s + (n + 2)T]` has
`halfEnergyVec T x s ≤ Cθ²` and `c'θ² b^{2k} ≤ halfEnergyVec T x (s + kT)` for `k ≤ n`. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_halfEnergy_growth
    {F : (X → ℝ) × W → X → ℝ} {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0)
    {Ω : ℝ} (hΩ : 0 < Ω) {d : ℝ → W} (hd : Continuous d)
    (hdp : ∀ t, d (t + 2 * Real.pi / (2 * Ω)) = d t) {β : X → ℂ} {G : Matrix X X ℂ}
    (hβ : ∀ t, fderiv ℝ F q0 (0, d t) = harm β (2 * Ω) t)
    (hG : ∀ t, smMwV F q0 (d t) = modReal G (2 * Ω) t) {r u : X → ℂ}
    (hmod : ∃ (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧ Q * matX F q0 * P = fromBlocks (complexSymm 0 Ω) 0 0 As ∧
      physLeft Q = u ∧ physRight P = r ∧
      spectralRadius ℂ ((expS As (2 * Real.pi / (2 * Ω))).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ} (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = β)
    (A0' : Matrix X X ℝ)
    (hg : ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2 <
      ‖u ⬝ᵥ ((DxC (smDx F q0) z + G) *ᵥ star r) / 2‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) →
        (∀ s, halfEnergyVec (2 * Real.pi / (2 * Ω)) y s = 0) ∧
        ∃ μ : ℝ, μ < -1 ∧ ∀ b : ℝ, 0 ≤ b → b < |μ| → ∀ s : ℝ, ∃ v : X → ℝ, v ≠ 0 ∧
          Periodic.monodromy (fun t => smJV F q0 d A0' ε t (y t)) (2 * Real.pi / (2 * Ω)) s *ᵥ v =
            μ • v ∧
          ∃ c' C η : ℝ, 0 < c' ∧ 0 ≤ C ∧ 0 < η ∧ ∀ (θ : ℝ) (n : ℕ) (x : ℝ → X → ℝ),
            x s = y s + θ • v →
            IsIntegralCurveOn x (fun t v => F (q0.1 + v, q0.2 + ε • d t) + ε • (A0' *ᵥ v))
              (Icc s (s + (n + 2) * (2 * Real.pi / (2 * Ω)))) →
            (∀ t ∈ Icc s (s + (n + 2) * (2 * Real.pi / (2 * Ω))), ‖x t - y t‖ ≤ η) →
            halfEnergyVec (2 * Real.pi / (2 * Ω)) x s ≤ C * θ ^ 2 ∧
              ∀ k ≤ n, c' * θ ^ 2 * b ^ (2 * k) ≤
                halfEnergyVec (2 * Real.pi / (2 * Ω)) x (s + k * (2 * Real.pi / (2 * Ω))) := by
  obtain ⟨c, hc, hex, ρ, L, hρ, hL, hdat⟩ := smooth_tongue_data hF hF0 hΩ hd hdp hβ hG hmod hz
    A0' hg
  refine ⟨c, hc, hex, ?_⟩
  have hT : 0 < 2 * Real.pi / (2 * Ω) := by positivity
  filter_upwards [hdat] with ε hε y hyp hyb hyd
  obtain ⟨hJc, hJp, hR, μ, hμ, hμs⟩ := hε y hyp hyb hyd
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hyd t).continuousAt
  refine ⟨fun s => (halfEnergy_periodic hT hyc hyp s).1, μ, hμ, fun b hb hbμ s => ?_⟩
  obtain ⟨v, hv, hDv, c', C, η, hc', hC, hη, -, hgr⟩ :=
    MixedSignature.halfEnergy_growth_of_real_multiplier
      (G := fun t v => F (q0.1 + v, q0.2 + ε • d t) + ε • (A0' *ᵥ v)) hT hJc hJp
      (fun t v => by simp only [hdp t]) hyd hyp hρ hL hR hμs (by linarith) hb hbμ s
  exact ⟨v, hv, hDv, c', C, η, hc', hC, hη, hgr⟩

/-- **Smooth field, unstable side: escape from every neighbourhood.** Under the hypotheses of
`smooth_orbit_halfEnergy_growth`, for all small `ε > 0` and every `T`-periodic solution `y` with
`‖y‖ ≤ cε` there are a real multiplier `μ < −1` of the variational monodromy and, for every
start time `s`, a real eigenvector `v ≠ 0` and a tube radius `η > 0` such that every solution of
the driven system started at `y(s) + θv` with `θ ≠ 0` (arbitrarily close to the orbit) leaves
the `η`-tube about `y`. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_halfEnergy_escape
    {F : (X → ℝ) × W → X → ℝ} {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0)
    {Ω : ℝ} (hΩ : 0 < Ω) {d : ℝ → W} (hd : Continuous d)
    (hdp : ∀ t, d (t + 2 * Real.pi / (2 * Ω)) = d t) {β : X → ℂ} {G : Matrix X X ℂ}
    (hβ : ∀ t, fderiv ℝ F q0 (0, d t) = harm β (2 * Ω) t)
    (hG : ∀ t, smMwV F q0 (d t) = modReal G (2 * Ω) t) {r u : X → ℂ}
    (hmod : ∃ (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧ Q * matX F q0 * P = fromBlocks (complexSymm 0 Ω) 0 0 As ∧
      physLeft Q = u ∧ physRight P = r ∧
      spectralRadius ℂ ((expS As (2 * Real.pi / (2 * Ω))).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ} (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = β)
    (A0' : Matrix X X ℝ)
    (hg : ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2 <
      ‖u ⬝ᵥ ((DxC (smDx F q0) z + G) *ᵥ star r) / 2‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) →
        ∃ μ : ℝ, μ < -1 ∧ ∀ s : ℝ, ∃ v : X → ℝ, v ≠ 0 ∧
          Periodic.monodromy (fun t => smJV F q0 d A0' ε t (y t)) (2 * Real.pi / (2 * Ω)) s *ᵥ v =
            μ • v ∧
          ∃ η : ℝ, 0 < η ∧ ∀ θ : ℝ, θ ≠ 0 → ∀ x : ℝ → X → ℝ, x s = y s + θ • v →
            IsIntegralCurveOn x (fun t v => F (q0.1 + v, q0.2 + ε • d t) + ε • (A0' *ᵥ v))
              (Ici s) →
            ∃ t, s ≤ t ∧ η < ‖x t - y t‖ := by
  obtain ⟨c, hc, hex, ρ, L, hρ, hL, hdat⟩ := smooth_tongue_data hF hF0 hΩ hd hdp hβ hG hmod hz
    A0' hg
  refine ⟨c, hc, hex, ?_⟩
  have hT : 0 < 2 * Real.pi / (2 * Ω) := by positivity
  filter_upwards [hdat] with ε hε y hyp hyb hyd
  obtain ⟨hJc, hJp, hR, μ, hμ, hμs⟩ := hε y hyp hyb hyd
  refine ⟨μ, hμ, fun s => ?_⟩
  have h1 : 1 < |μ| := by rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨v, hv, hDv, η, hη, -, hesc⟩ := MixedSignature.escape_of_real_multiplier
    (G := fun t v => F (q0.1 + v, q0.2 + ε • d t) + ε • (A0' *ᵥ v)) hT hJc hJp
    (fun t v => by simp only [hdp t]) hyd hyp hρ hL hR hμs h1 s
  exact ⟨v, hv, hDv, η, hη, hesc⟩

end Smooth

section Boundary

variable {X : Type*} [Fintype X] [DecidableEq X]

open ForcedOrbit (smJ smA1)
open ForcedOrbitSecond (orbitMixed smH2 smB2)

/-- The data of the unstable side on the first-order boundary: under the hypotheses of
`ForcedOrbitCritical.smooth_orbit_boundary_multipliers` with `Δ < 0`, for all small `ε > 0` every
small periodic solution `y` has a continuous periodic variational matrix `smJ`, the two-point
remainder on a tube, and a real multiplier `μ_c < −1` with
`|μ_c − (−1 + (Δ/(2σ)) ε²)| ≤ K ε³` in the spectrum of its monodromy. -/
@[tmio T, powerlib_foundation] private theorem smooth_boundary_data {Y : Type*} [Fintype Y]
    [DecidableEq Y] {F : (X → ℝ) × ℝ → X → ℝ} {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 4 F q0)
    (hF0 : F q0 = 0) {Vh ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (As : Matrix Y Y ℝ) (hA0 : Q * matX F q0 * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As)
    (hsr : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ) {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + 2 * Real.pi / ω) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (matX F q0 *ᵥ y₂ t + smH2 F q0 Vh ω A0' z t) t)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hbd : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      ‖physLeft Q ⬝ᵥ (smA1 F q0 Vh z *ᵥ star (physRight P)) / 2‖ ^ 2)
    (hΔ : orbitMixed P Q As ω A0' (smA1 F q0 Vh z)
      (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) < 0) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
          ε • (A0' *ᵥ y t)) t) ∧
      ∃ ρ L K : ℝ, 0 < ρ ∧ 0 ≤ L ∧ 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / ω) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
          ε • (A0' *ᵥ y t)) t) →
        Continuous (fun t => smJ F q0 Vh ω A0' ε t (y t)) ∧
          Function.Periodic (fun t => smJ F q0 Vh ω A0' ε t (y t)) (2 * Real.pi / ω) ∧
          (∀ t (e e' : X → ℝ), ‖e‖ ≤ ρ → ‖e'‖ ≤ ρ →
            ‖(F (q0.1 + (y t + e), q0.2 + ε * (Vh * Real.cos (ω * t))) +
                ε • (A0' *ᵥ (y t + e))) -
              (F (q0.1 + (y t + e'), q0.2 + ε * (Vh * Real.cos (ω * t))) +
                ε • (A0' *ᵥ (y t + e'))) -
              smJ F q0 Vh ω A0' ε t (y t) *ᵥ (e - e')‖ ≤ L * max ‖e‖ ‖e'‖ * ‖e - e'‖) ∧
          ∃ μ : ℝ, μ < -1 ∧
            |μ - (-1 + orbitMixed P Q As ω A0' (smA1 F q0 Vh z)
                (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) /
              (2 * -(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re) * ε ^ 2)| ≤
              K * ε ^ 3 ∧
            (μ : ℂ) ∈ spectrum ℂ ((Periodic.monodromy (fun t => smJ F q0 Vh ω A0' ε t (y t))
              (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)) := by
  obtain ⟨c, hc, hex, r, K, hr, hK, hmul⟩ :=
    ForcedOrbitCritical.smooth_orbit_boundary_multipliers hF hF0 hω hPQ hQP As hA0 hsr hz A0'
      h₂yp h₂d hs hbd
  obtain ⟨K1, ρJ, ε0, KJ, KD, hK1, hρJ, hε0, hKJ, hKD, hNc, hN0, hNL, hDx, hJc, hJ1⟩ :=
    ForcedOrbit.smooth_estimates (hF.of_le (by norm_num)) hF0 Vh ω A0'
  obtain ⟨ρ, L, hρ, hL, hrem⟩ := smooth_tube_remainder (c := c)
    (d := fun t => Vh * Real.cos (ω * t)) (a := |Vh|) (hF.of_le (by norm_num)) (fun t => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg Vh) (Real.abs_cos_le_one _)) A0'
  obtain ⟨-, hdp, -, -⟩ := ForcedOrbit.cos_drive F q0 Vh hω.ne'
  set Δ := orbitMixed P Q As ω A0' (smA1 F q0 Vh z)
    (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) with hΔdef
  set σ := -(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re with hσdef
  have hσ : 0 < σ := by rw [hσdef]; linarith
  have hk : Δ / (2 * σ) < 0 := div_neg_of_neg_of_pos hΔ (by linarith)
  refine ⟨c, hc, hex, ρ, L, K, hρ, hL, hK, ?_⟩
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), K * ε < -(Δ / (2 * σ)) ∧ c * ε < ρJ ∧ ε < ε0 := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    have t1 : Tendsto (fun ε : ℝ => K * ε) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul K
    have t2 : Tendsto (fun ε : ℝ => c * ε) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul c
    exact (t1.eventually (gt_mem_nhds (by linarith))).and
      ((t2.eventually (gt_mem_nhds hρJ)).and (gt_mem_nhds hε0))
  filter_upwards [hmul, hrem, hsmall, self_mem_nhdsWithin] with ε hε hεr ⟨h1, h2, h3⟩ hεp y hyp
    hyb hyd
  obtain ⟨⟨μc, -, hμc, -, -, hμe, -⟩, -, -⟩ := hε y hyp hyb hyd
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hyd t).continuousAt
  have hJ : Continuous (fun t => smJ F q0 Vh ω A0' ε t (y t)) :=
    (hJc ε hεp.le h3.le).comp_continuous (continuous_id.prodMk hyc) fun t =>
      ⟨mem_univ _, mem_closedBall_zero_iff.2 ((hyb t).trans h2.le)⟩
  refine ⟨hJ, TongueRealMultiplier.smJV_periodic F q0 (d := fun t => Vh * Real.cos (ω * t)) hdp
    A0' ε hyp, hεr y hyb, μc, ?_, hμe, hμc⟩
  have hε2 : 0 < ε ^ 2 := pow_pos hεp 2
  have e1 : K * ε ^ 3 = ε ^ 2 * (K * ε) := by ring
  have e2 := mul_lt_mul_of_pos_left h1 hε2
  have e3 := (abs_le.1 hμe).2
  nlinarith

/-- **Smooth field on the first-order boundary, unstable side: growth of the half-integer
energy.** Under the hypotheses of `ForcedOrbitCritical.smooth_orbit_boundary_multipliers` (a `C⁴`
field at an equilibrium, scalar drive `w₀ + εV̂ cos ωt`, `T = 2π/ω`, the first-order boundary
`|λ₁| = |g/2|`, `σ = −Re λ₁ > 0`) and `Δ < 0` (`Δ = orbitMixed …`, the quantity deciding
`ForcedOrbitSecond.smooth_orbit_boundary_floquet`), for all small `ε > 0` the forced orbit exists
and every `T`-periodic solution `y` with `‖y‖ ≤ cε` carries no half-integer content, while the
variational monodromy along it has a real multiplier `μ < −1`, `|μ − (−1 + (Δ/(2σ)) ε²)| ≤ Kε³`,
such that for every `0 ≤ b < |μ|` and every start time `s` there are a real eigenvector `v ≠ 0`
(at `s`), `c', C` and a tube radius `η > 0` with: every solution `x` with `x(s) = y(s) + θv`
staying in the `η`-tube on `[s, s + (n + 2)T]` has `halfEnergyVec T x s ≤ Cθ²` and
`c'θ² b^{2k} ≤ halfEnergyVec T x (s + kT)` for `k ≤ n`. -/
@[tmio T, powerlib_foundation] theorem smooth_boundary_halfEnergy_growth {Y : Type*}
    [Fintype Y] [DecidableEq Y] {F : (X → ℝ) × ℝ → X → ℝ} {q0 : (X → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 4 F q0) (hF0 : F q0 = 0) {Vh ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (As : Matrix Y Y ℝ) (hA0 : Q * matX F q0 * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As)
    (hsr : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ) {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + 2 * Real.pi / ω) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (matX F q0 *ᵥ y₂ t + smH2 F q0 Vh ω A0' z t) t)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hbd : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      ‖physLeft Q ⬝ᵥ (smA1 F q0 Vh z *ᵥ star (physRight P)) / 2‖ ^ 2)
    (hΔ : orbitMixed P Q As ω A0' (smA1 F q0 Vh z)
      (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) < 0) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
          ε • (A0' *ᵥ y t)) t) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / ω) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
          ε • (A0' *ᵥ y t)) t) →
        (∀ s, halfEnergyVec (2 * Real.pi / ω) y s = 0) ∧
        ∃ μ : ℝ, μ < -1 ∧
          |μ - (-1 + orbitMixed P Q As ω A0' (smA1 F q0 Vh z)
              (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) /
            (2 * -(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re) * ε ^ 2)| ≤
            K * ε ^ 3 ∧
          ∀ b : ℝ, 0 ≤ b → b < |μ| → ∀ s : ℝ, ∃ v : X → ℝ, v ≠ 0 ∧
            Periodic.monodromy (fun t => smJ F q0 Vh ω A0' ε t (y t)) (2 * Real.pi / ω) s *ᵥ v =
              μ • v ∧
            ∃ c' C η : ℝ, 0 < c' ∧ 0 ≤ C ∧ 0 < η ∧ ∀ (θ : ℝ) (n : ℕ) (x : ℝ → X → ℝ),
              x s = y s + θ • v →
              IsIntegralCurveOn x
                (fun t v => F (q0.1 + v, q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ v))
                (Icc s (s + (n + 2) * (2 * Real.pi / ω))) →
              (∀ t ∈ Icc s (s + (n + 2) * (2 * Real.pi / ω)), ‖x t - y t‖ ≤ η) →
              halfEnergyVec (2 * Real.pi / ω) x s ≤ C * θ ^ 2 ∧
                ∀ k ≤ n, c' * θ ^ 2 * b ^ (2 * k) ≤
                  halfEnergyVec (2 * Real.pi / ω) x (s + k * (2 * Real.pi / ω)) := by
  obtain ⟨c, hc, hex, ρ, L, K, hρ, hL, hK, hdat⟩ := smooth_boundary_data hF hF0 hω hPQ hQP As
    hA0 hsr hz A0' h₂yp h₂d hs hbd hΔ
  obtain ⟨-, hdp, -, -⟩ := ForcedOrbit.cos_drive F q0 Vh hω.ne'
  refine ⟨c, hc, hex, K, hK, ?_⟩
  have hT : 0 < 2 * Real.pi / ω := by positivity
  filter_upwards [hdat] with ε hε y hyp hyb hyd
  obtain ⟨hJc, hJp, hR, μ, hμ, hμe, hμs⟩ := hε y hyp hyb hyd
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hyd t).continuousAt
  refine ⟨fun s => (halfEnergy_periodic hT hyc hyp s).1, μ, hμ, hμe, fun b hb hbμ s => ?_⟩
  obtain ⟨v, hv, hDv, c', C, η, hc', hC, hη, -, hgr⟩ :=
    MixedSignature.halfEnergy_growth_of_real_multiplier
      (G := fun t v => F (q0.1 + v, q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ v)) hT
      hJc hJp (fun t v => by simp only [hdp t]) hyd hyp hρ hL hR hμs (by linarith) hb hbμ s
  exact ⟨v, hv, hDv, c', C, η, hc', hC, hη, hgr⟩

/-- **Smooth field on the first-order boundary, unstable side: escape from every
neighbourhood.** Under the hypotheses of `smooth_boundary_halfEnergy_growth` (`Δ < 0`), for all
small `ε > 0` and every `T`-periodic solution `y` with `‖y‖ ≤ cε` there are a real multiplier
`μ < −1` of the variational monodromy and, for every start time `s`, a real eigenvector `v ≠ 0`
and a tube radius `η > 0` such that every solution started at `y(s) + θv` with `θ ≠ 0` leaves
the `η`-tube about `y`. -/
@[tmio T, powerlib_foundation] theorem smooth_boundary_halfEnergy_escape {Y : Type*}
    [Fintype Y] [DecidableEq Y] {F : (X → ℝ) × ℝ → X → ℝ} {q0 : (X → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 4 F q0) (hF0 : F q0 = 0) {Vh ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (As : Matrix Y Y ℝ) (hA0 : Q * matX F q0 * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As)
    (hsr : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ) {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + 2 * Real.pi / ω) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (matX F q0 *ᵥ y₂ t + smH2 F q0 Vh ω A0' z t) t)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hbd : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 =
      ‖physLeft Q ⬝ᵥ (smA1 F q0 Vh z *ᵥ star (physRight P)) / 2‖ ^ 2)
    (hΔ : orbitMixed P Q As ω A0' (smA1 F q0 Vh z)
      (fun t => smDx F q0 (y₂ t) + smB2 F q0 Vh ω z t) < 0) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
          ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / ω) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
          ε • (A0' *ᵥ y t)) t) →
        ∃ μ : ℝ, μ < -1 ∧ ∀ s : ℝ, ∃ v : X → ℝ, v ≠ 0 ∧
          Periodic.monodromy (fun t => smJ F q0 Vh ω A0' ε t (y t)) (2 * Real.pi / ω) s *ᵥ v =
            μ • v ∧
          ∃ η : ℝ, 0 < η ∧ ∀ θ : ℝ, θ ≠ 0 → ∀ x : ℝ → X → ℝ, x s = y s + θ • v →
            IsIntegralCurveOn x
              (fun t v => F (q0.1 + v, q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ v))
              (Ici s) →
            ∃ t, s ≤ t ∧ η < ‖x t - y t‖ := by
  obtain ⟨c, hc, hex, ρ, L, K, hρ, hL, -, hdat⟩ := smooth_boundary_data hF hF0 hω hPQ hQP As
    hA0 hsr hz A0' h₂yp h₂d hs hbd hΔ
  obtain ⟨-, hdp, -, -⟩ := ForcedOrbit.cos_drive F q0 Vh hω.ne'
  refine ⟨c, hc, hex, ?_⟩
  have hT : 0 < 2 * Real.pi / ω := by positivity
  filter_upwards [hdat] with ε hε y hyp hyb hyd
  obtain ⟨hJc, hJp, hR, μ, hμ, -, hμs⟩ := hε y hyp hyb hyd
  refine ⟨μ, hμ, fun s => ?_⟩
  have h1 : 1 < |μ| := by rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨v, hv, hDv, η, hη, -, hesc⟩ := MixedSignature.escape_of_real_multiplier
    (G := fun t v => F (q0.1 + v, q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ v)) hT hJc
    hJp (fun t v => by simp only [hdp t]) hyd hyp hρ hL hR hμs h1 s
  exact ⟨v, hv, hDv, η, hη, hesc⟩

end Boundary

end powerlib.ParametricResonance.SmoothHalfEnergy
