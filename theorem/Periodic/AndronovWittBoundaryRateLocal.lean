import theorem.Periodic.AndronovWittBoundaryRate

/-! # The boundary rate: along the whole orbit, explicit, without a global Lipschitz bound

`theorem/Periodic/AndronovWittBoundaryRate.lean` decides the rate `λ > 0` of a nonconstant
`T`-periodic orbit `x_*` of `ẋ = f(x)` from the section point `p = x_*(0)`: for `f` differentiable,
globally Lipschitz, with Lipschitz derivative, the orbit attracts with asymptotic phase at the
rate `λ` exactly when the Poincaré Jacobian `DΠ(p) = sectionMatrix M f(p)` is power bounded at
`e^{−λT}`, i.e. when `1` is a simple multiplier, every other multiplier has modulus `≤ e^{−λT}`
and those of modulus `e^{−λT}` are semisimple. This module extends it from the section point to
the whole orbit, states its constants, and removes the global Lipschitz bounds.

* **From every point of the orbit** (`uniform_of_section`, `infDist_of_uniform`). A Lipschitz
  phase at the section point gives one from every point `x_*(σ)`: `Θ_σ = Θ₀ ∘` the flow over the
  time `T − (σ mod T)`, which is `e^{KT}`-Lipschitz (the argument of
  `AndronovWittRate.asymptoticPhase_rate`, here for any rate `λ ≥ 0` given at the section point),
  and the phase from every point gives `dist(x(t), x_*(ℝ)) ≤ C e^{−λt} dist(x(0), x_*(ℝ))` (the
  argument of `AndronovWittRate.infDist_orbit_rate`). At the boundary rate:
  `asymptoticPhase_boundaryRate`, `infDist_orbit_boundaryRate`, and the criterion in these forms,
  `boundaryRate_iff_uniform`.
* **Explicit constants** (`asymptoticPhase_boundaryRate_explicit`). From `x_*(0)` the radius is
  `δ = min(r/(2M₀ + 1), q(1 − q)/(4c₃M₀² + 1))`, `r = T/(2(W + 1))`, `q = e^{−λT}`
  (`boundaryRadius`), the phase is `C_θ`-Lipschitz on the ball of radius `δ`,
  `C_θ = 2M₀W/(1 − q)` (`boundaryPhaseGain`), and the gain is
  `C = e^{3KT/2} (2M₀ + B C_θ) e^{λ(T + 2C_θδ)}`, `B = ‖f(p)‖ e^{KT}` (`boundaryGain`), where
  `W = Σᵢ |wᵢ|` (`boundaryWeight`), `c₂ = AndronovWittQuantitative.curvature K L₂ T ‖f(p)‖ W` and
  `c₃ = c₂ + K W e^{3KT/2}`. The Lipschitz bound comes from the two-point remainder
  `‖F(ξ) − F(ξ') − D(ξ − ξ')‖ ≤ c₃ s ‖ξ − ξ'‖` of the time-shift map
  (`norm_poincareMap_sub_sub_le`), which makes the differences contract at the rate `q`
  (`norm_iterate_sub_iterate_le_of_norm_pow_le`). From every point `x_*(σ)` the phase is
  `C_θ e^{KT}`-Lipschitz on the ball of radius `δ e^{−KT}`
  (`asymptoticPhase_boundaryRate_uniform_explicit`).
* **Without a global Lipschitz bound** (`uniform_of_localField`, `decay_localField`). A field `f`
  of class `C¹` agrees within distance `1` of the orbit with the globally Lipschitz cut-off field
  `f̃ = f ∘ ψ_R` of `theorem/Periodic/LocalField.lean`, which has the same orbit and the same
  monodromy. A uniform asymptotic phase of `f̃` is one of `f`, and the solutions of `f` near the
  orbit exist for all forward time: those of `f̃` stay within `C δ < 1` of the orbit, where
  `f̃ = f`, and solutions of `f` are unique. Conversely orbital decay of the solutions of `f` (with
  existence) is orbital decay of those of `f̃`. For `f` of class `C¹` with `Df` locally Lipschitz
  (for instance `f` of class `C²`) the derivative `Df̃(x) = Df(ψ_R(x)) Dψ_R(x)` is globally
  Lipschitz (`exists_lipschitzWith_fderiv_localField`: `Df` is Lipschitz and bounded on the
  compact range of `ψ_R`, and `ψ_R`, `Dψ_R` are Lipschitz and bounded), so `f̃` satisfies the
  hypotheses of `theorem/Periodic/AndronovWittBoundaryRate.lean`.
* **The theorems.** `andronov_witt_rate_local`: every rate `λ < −log ρ/T` for `f` of class `C¹`
  (existence, uniform Lipschitz phase, orbital decay; the localization of
  `AndronovWittRate.andronov_witt_rate`). `asymptoticPhase_boundaryRate_local` (sufficiency, `f`
  of class `C¹` with locally Lipschitz `Df`), `norm_sectionMatrix_pow_le_of_decay_local`
  (necessity, `f` of class `C¹`), `norm_sectionMatrix_pow_le_of_decay_Icc` (necessity without
  an existence hypothesis: decay on finite intervals gives existence and the power bound;
  `decay_localField_Icc` keeps a solution of `f̃` in the ball where `f̃ = f` by a first-exit
  argument), `norm_pow_le_iff_multipliers` (the power bound in the
  multipliers, locally Lipschitz `Df`), and the criterion `andronov_witt_boundaryRate_local`: for
  `f` of class `C¹` with locally Lipschitz `Df` and `λ > 0` the orbit attracts at the
  rate `λ` (with asymptotic phase, or in orbital distance, the solutions near `x_*(0)` existing)
  exactly when `1` is simple and the multipliers of modulus `≥ e^{−λT}` other than `1` have
  modulus `e^{−λT}` and are semisimple.
* **`C¹` is not enough at the boundary.** For a field that is only `C¹` the sufficiency fails at
  the boundary rate, even with simple multipliers and a global Lipschitz bound
  (`theorem/Periodic/BoundaryRateC1.lean`), as for maps
  (`theorem/Map/ExactRateCounterexample.lean`).

Scope.
* As in `theorem/Periodic/AndronovWittBoundaryRate.lean`: `ẋ = f(x)` on `ℝ^{Fin n}` with the sup
  norm, solutions on `[0, ∞)` (Mathlib `IsIntegralCurveOn`), `x_*` a global `T`-periodic solution
  (`T > 0`, not necessarily minimal), `f(x_*(0)) ≠ 0` where the multipliers or the necessity are
  used; orbital distance `Metric.infDist` to the range of `x_*`.
* The uniform forms (`uniform_of_section`, `asymptoticPhase_boundaryRate`,
  `infDist_orbit_boundaryRate`, `boundaryRate_iff_uniform`) assume `f` globally `K`-Lipschitz
  (and, at the boundary, differentiable with Lipschitz derivative). The local forms assume only
  `f` of class `C¹` with locally Lipschitz `Df` (sufficiency, criterion; this covers `C²`) or
  `C¹` (necessity, rates below `−log ρ/T`). `norm_sectionMatrix_pow_le_of_decay_local` assumes
  that the solutions from the ball about `x_*(0)` exist (sufficiency proves it);
  `norm_sectionMatrix_pow_le_of_decay_Icc` assumes instead the decay of the solutions on finite
  intervals `[0, τ]` and proves existence. The decay of the solutions that exist on `[0, ∞)` alone
  does not suffice (`theorem/Periodic/BoundaryRateBlowUp.lean`).
* The constants are explicit for the phase, its Lipschitz constant and the rate from `x_*(0)`
  (`asymptoticPhase_boundaryRate_explicit`) and for the radius and the Lipschitz constant of the
  phase from every point (`asymptoticPhase_boundaryRate_uniform_explicit`). The gain from every
  point (through the speed bound of `AndronovWitt.exists_speed_bound`), the constants of
  `asymptoticPhase_boundaryRate` (through the adapted norm of
  `AndronovWittRate.exists_contraction_of_spectrum`) and the localized constants (through the
  cut-off) are not.
* Generic mathematics; no model family.

Source: A. A. Andronov and A. A. Witt, "Zur Stabilität nach Liapounoff", Phys. Z. Sowjetunion 4
(1933); Coddington and Levinson, *Theory of Ordinary Differential Equations*, Ch. 13 §2 (orbital
asymptotic stability with asymptotic phase); the localization by a smooth cut-off of
`theorem/Periodic/LocalField.lean`; the open items of
`theorem/Periodic/AndronovWittBoundaryRate.lean` (Scope: "Fields without a global Lipschitz bound
(cut off as in `theorem/Periodic/LocalField.lean`) are not treated"; "The uniform version from
every point `x_*(σ)` of the orbit and the orbital-distance form from the whole orbit … are not
repeated"; "The constants of sufficiency are explicit in the proof … but not stated") and of
`theorem/Periodic/AndronovWittRate.lean` (Scope: "The localization to fields without a global
Lipschitz bound … is not repeated here").

Results.
* `uniform_of_section`, `infDist_of_uniform` — from the section point to the whole orbit.
* `asymptoticPhase_boundaryRate`, `infDist_orbit_boundaryRate`, `boundaryRate_iff_uniform` — the
  boundary rate uniformly along the orbit and in orbital distance.
* `iterate_sub_iterate_eq_add_sum`, `norm_iterate_sub_iterate_le_of_norm_pow_le`,
  `norm_poincareMap_sub_sub_le` — the two-point bounds.
* `boundaryWeight`, `boundaryRadius`, `boundaryPhaseGain`, `boundaryGain`, `boundaryRadius_pos`,
  `asymptoticPhase_boundaryRate_explicit`, `asymptoticPhase_boundaryRate_uniform_explicit` — the
  explicit constants from `x_*(0)` and the explicit Lipschitz phase from every point.
* `exists_lipschitzWith_fderiv_localField`, `uniform_of_localField`, `decay_localField`,
  `decay_localField_Icc` — the localization.
* `andronov_witt_rate_local` — every rate below `−log ρ/T`, `f` of class `C¹`;
  `andronov_witt_local` — the Andronov–Witt theorem at some rate, `f` of class `C¹`.
* `asymptoticPhase_boundaryRate_local`, `norm_sectionMatrix_pow_le_of_decay_local`,
  `norm_sectionMatrix_pow_le_of_decay_Icc`, `norm_pow_le_iff_multipliers`, **the theorem**
  `andronov_witt_boundaryRate_local` — the boundary rate for `f` of class `C¹` with locally
  Lipschitz `Df`.

Corrections.
None: the extensions that `theorem/Periodic/AndronovWittBoundaryRate.lean` and
`theorem/Periodic/AndronovWittRate.lean` left open.

Family and connection conclusions.
None: static evidence on autonomous ODEs (orbital stability of a periodic orbit at a given rate).
-/

noncomputable section
namespace powerlib.Periodic.AndronovWittBoundaryRateLocal

open Set Matrix Function Filter Topology
open scoped Matrix.Norms.Operator
open FlowDerivative FlipOrbit PoincareSection

variable {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ} {K L₂ : NNReal}

/-! ## From the section point to every point of the orbit -/

/-- **From the section point to every point of the orbit.** Let `x_*` be a `T`-periodic solution
of `ẋ = f(x)`, `f` globally `K`-Lipschitz, and let the solutions from the ball
`‖x(0) − x_*(0)‖ < δ₀` have a phase `Θ₀(x(0))`, `Θ₀` `L₀`-Lipschitz on the ball, `Θ₀(x_*(0)) = 0`,
with `‖x(t) − x_*(t + Θ₀(x(0)))‖ ≤ C₀ e^{−λt} ‖x(0) − x_*(0)‖`, `λ ≥ 0`. Then the same holds
uniformly from every point `x_*(σ)`, with the explicit radius `δ₀ e^{−KT}` and Lipschitz
constant `L₀ e^{KT}`: there is `C ≥ 0` and for every `σ` a phase `Θ_σ`, `Θ_σ(x_*(σ)) = 0`,
`L₀ e^{KT}`-Lipschitz on the ball `‖ξ − x_*(σ)‖ < δ₀ e^{−KT}`, with
`‖x(t) − x_*(t + σ + Θ_σ(x(0)))‖ ≤ C e^{−λt} ‖x(0) − x_*(σ)‖` (`Θ_σ = Θ₀ ∘` the flow over the
time `T − (σ mod T)`, which is `e^{KT}`-Lipschitz). -/
@[tmio T, powerlib_foundation] theorem uniform_of_section (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) {lam : ℝ} (hlam : 0 ≤ lam) {δ₀ C₀ L₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hC₀ : 0 ≤ C₀) (hL₀ : 0 ≤ L₀)
    (hsec : ∃ Θ : (Fin n → ℝ) → ℝ, Θ (xs 0) = 0 ∧
      (∀ ξ ξ', ‖ξ - xs 0‖ < δ₀ → ‖ξ' - xs 0‖ < δ₀ → |Θ ξ - Θ ξ'| ≤ L₀ * ‖ξ - ξ'‖) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ₀ →
        ∀ t, 0 ≤ t → ‖x t - xs (t + Θ (x 0))‖ ≤ C₀ * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, ∃ Θ : (Fin n → ℝ) → ℝ, Θ (xs σ) = 0 ∧
      (∀ ξ ξ', ‖ξ - xs σ‖ < δ₀ / Real.exp (K * T) → ‖ξ' - xs σ‖ < δ₀ / Real.exp (K * T) →
        |Θ ξ - Θ ξ'| ≤ L₀ * Real.exp (K * T) * ‖ξ - ξ'‖) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
        ‖x 0 - xs σ‖ < δ₀ / Real.exp (K * T) →
        ∀ t, 0 ≤ t → ‖x t - xs (t + σ + Θ (x 0))‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs σ‖ := by
  obtain ⟨Θ₀, hΘ₀p, hΘ₀L, hmain⟩ := hsec
  obtain ⟨B, hB0, hB⟩ := AndronovWitt.exists_speed_bound hfK.continuous hxs hT hper
  set E := Real.exp (K * T) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg K.2 hT.le)
  have hE0 : 0 < E := by linarith
  set F := Real.exp (lam * T) with hF
  have hF1 : 1 ≤ F := Real.one_le_exp (mul_nonneg hlam hT.le)
  set hGc : Continuous (uncurry fun _ : ℝ => f) := hfK.continuous.comp continuous_snd
  set fl := flow (G := fun _ => f) hGc (fun _ => hfK) 0 with hfl
  have hflI : ∀ ξ, IsIntegralCurveOn (fl ξ) (fun _ => f) (Ici 0) :=
    fun ξ => flow_solution hGc (fun _ => hfK) 0 ξ
  have hfl0 : ∀ ξ, fl ξ 0 = ξ := fun ξ => flow_start hGc (fun _ => hfK) 0 ξ
  refine ⟨(C₀ + 1 + B * L₀) * E * F, by positivity, fun σ => ?_⟩
  -- the phase of `σ` in `[0, T)`
  set σ' := toIcoMod hT 0 σ with hσ'
  have hσ'I : σ' ∈ Ico 0 T := by simpa using toIcoMod_mem_Ico hT 0 σ
  have hshift : ∀ a, xs (a + σ) = xs (a + σ') := fun a => by
    have h := toIcoMod_add_toIcoDiv_zsmul hT 0 σ
    rw [← h, ← add_assoc]
    exact (hper.zsmul _) _
  have hσσ' : xs σ = xs σ' := by have := hshift 0; rwa [zero_add, zero_add] at this
  set u := T - σ' with hu
  have hu0 : 0 < u := by have := hσ'I.2; linarith
  have huT : u ≤ T := by have := hσ'I.1; linarith
  have hxs' : ∀ a b : ℝ, IsIntegralCurveOn (fun r => xs (r + σ')) (fun _ => f) (Icc a b) :=
    fun _ _ r _ => ((hxs (r + σ')).comp_add_const r σ').hasDerivWithinAt
  -- the flow over `[0, u]` is `E`-Lipschitz and takes `x_*(σ)` to `x_*(0)`
  have hflL : ∀ ξ ξ', ‖fl ξ u - fl ξ' u‖ ≤ E * ‖ξ - ξ'‖ := fun ξ ξ' => by
    have h := dist_le_of_isIntegralCurveOn_Icc (fun _ => hfK)
      ((hflI ξ).mono fun q hq => mem_Ici.2 hq.1) ((hflI ξ').mono fun q hq => mem_Ici.2 hq.1)
      u ⟨hu0.le, le_rfl⟩
    rw [dist_eq_norm, dist_eq_norm, hfl0, hfl0, sub_zero] at h
    rw [mul_comm E]
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left huT K.2
  have hflσ : fl (xs σ) u = xs 0 := by
    have h := flow_eq hGc (fun _ => hfK) (ξ := xs σ) (β := fun r => xs (r + σ')) (by
      simp only [zero_add]; exact hσσ'.symm) (hxs' 0 u) u ⟨hu0.le, le_rfl⟩
    rw [hfl, ← h, hu, sub_add_cancel, show xs T = xs 0 by simpa using hper 0]
  set Θ : (Fin n → ℝ) → ℝ := fun ξ => Θ₀ (fl ξ u) with hΘ
  have hnear : ∀ ξ, ‖ξ - xs σ‖ < δ₀ / E → ‖fl ξ u - xs 0‖ < δ₀ := fun ξ hξ => by
    rw [← hflσ]
    calc ‖fl ξ u - fl (xs σ) u‖ ≤ E * ‖ξ - xs σ‖ := hflL _ _
      _ < E * (δ₀ / E) := mul_lt_mul_of_pos_left hξ hE0
      _ = δ₀ := by field_simp
  have hΘL : ∀ ξ ξ', ‖ξ - xs σ‖ < δ₀ / E → ‖ξ' - xs σ‖ < δ₀ / E →
      |Θ ξ - Θ ξ'| ≤ L₀ * E * ‖ξ - ξ'‖ := fun ξ ξ' hξ hξ' => by
    refine (hΘ₀L _ _ (hnear ξ hξ) (hnear ξ' hξ')).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hflL ξ ξ') hL₀
  have hΘσ : Θ (xs σ) = 0 := by rw [hΘ]; simp only; rw [hflσ]; exact hΘ₀p
  refine ⟨Θ, hΘσ, hΘL, fun x hx hx0 t ht => ?_⟩
  set d₀ := ‖x 0 - xs σ‖ with hd₀
  have hd0 : 0 ≤ d₀ := norm_nonneg _
  have hθ : |Θ (x 0)| ≤ L₀ * E * d₀ := by
    have h := hΘL (x 0) (xs σ) hx0 (by simpa using div_pos hδ₀ hE0)
    rwa [hΘσ, sub_zero] at h
  -- up to the time `u` the solution follows `x_*(· + σ')`
  have hfollow : ∀ r ∈ Icc 0 u, ‖x r - xs (r + σ')‖ ≤ E * d₀ := fun r hr => by
    have h := dist_le_of_isIntegralCurveOn_Icc (fun _ => hfK)
      (hx.mono fun q hq => mem_Ici.2 hq.1) (hxs' 0 u) r hr
    rw [dist_eq_norm, dist_eq_norm, zero_add, ← hσσ', sub_zero] at h
    rw [mul_comm] at h
    refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hd0)
    exact mul_le_mul_of_nonneg_left (hr.2.trans huT) K.2
  -- from the time `u` on, the phase of `asymptoticPhase_rate_of_section`
  set y : ℝ → Fin n → ℝ := fun r => x (r + u) with hy
  have hyI : IsIntegralCurveOn y (fun _ => f) (Ici 0) :=
    (FlipOrbitUniform.isIntegralCurveOn_shift (fun _ => rfl) hx).mono
      (Ici_subset_Ici.2 (by linarith))
  have hxu : x u = fl (x 0) u :=
    flow_eq hGc (fun _ => hfK) rfl (hx.mono fun q hq => mem_Ici.2 hq.1) u ⟨hu0.le, le_rfl⟩
  have hy0 : y 0 = fl (x 0) u := by simp only [hy, zero_add]; exact hxu
  have hy0' : ‖y 0 - xs 0‖ ≤ E * d₀ := by
    rw [hy0, ← hflσ]; exact hflL _ _
  have hΘy : Θ (x 0) = Θ₀ (y 0) := by rw [hy0]
  obtain hyθ := hmain y hyI (by rw [hy0]; exact hnear _ hx0)
  have hphase : xs (t + σ + Θ (x 0)) = xs (t + Θ (x 0) + σ') := by
    rw [show t + σ + Θ (x 0) = (t + Θ (x 0)) + σ by ring, hshift]
  rw [hphase]
  rcases le_or_gt u t with hut | htu
  · -- after the time `u`
    have h := hyθ (t - u) (by linarith)
    simp only [hy, sub_add_cancel] at h
    rw [← hΘy] at h
    have hper' : xs (t - u + Θ (x 0)) = xs (t + Θ (x 0) + σ') := by
      rw [hu, show t - (T - σ') + Θ (x 0) = (t + Θ (x 0) + σ') - T by ring]
      exact hper.sub_eq _
    rw [hper'] at h
    refine h.trans ?_
    have hexp : Real.exp (-(lam * (t - u))) ≤ F * Real.exp (-(lam * t)) := by
      rw [hF, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have hy0'' : ‖x (0 + u) - xs 0‖ ≤ E * d₀ := by simpa [hy] using hy0'
    calc C₀ * Real.exp (-(lam * (t - u))) * ‖x (0 + u) - xs 0‖
        ≤ C₀ * (F * Real.exp (-(lam * t))) * (E * d₀) := by
          have := Real.exp_pos (-(lam * (t - u)))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hexp hC₀) hy0'' (norm_nonneg _)
            (by positivity)
      _ = C₀ * E * F * Real.exp (-(lam * t)) * d₀ := by ring
      _ ≤ (C₀ + 1 + B * L₀) * E * F * Real.exp (-(lam * t)) * d₀ := by
          have h1 : C₀ ≤ C₀ + 1 + B * L₀ := by nlinarith [mul_nonneg hB0 hL₀]
          have h2 : 0 ≤ E * F * Real.exp (-(lam * t)) * d₀ := by positivity
          nlinarith
  · -- before the time `u`
    have h1 := hfollow t ⟨ht, htu.le⟩
    have h2 : ‖xs (t + σ') - xs (t + Θ (x 0) + σ')‖ ≤ B * |Θ (x 0)| := by
      refine (hB _ _).trans_eq ?_
      congr 1
      rw [show t + σ' - (t + Θ (x 0) + σ') = -Θ (x 0) by ring, abs_neg]
    have hexp : 1 ≤ F * Real.exp (-(lam * t)) := by
      rw [hF, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc ‖x t - xs (t + Θ (x 0) + σ')‖
        = ‖(x t - xs (t + σ')) + (xs (t + σ') - xs (t + Θ (x 0) + σ'))‖ := by abel_nf
      _ ≤ ‖x t - xs (t + σ')‖ + ‖xs (t + σ') - xs (t + Θ (x 0) + σ')‖ := norm_add_le _ _
      _ ≤ E * d₀ + B * (L₀ * E * d₀) :=
          add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left hθ hB0))
      _ = (1 + B * L₀) * E * d₀ * 1 := by ring
      _ ≤ (1 + B * L₀) * E * d₀ * (F * Real.exp (-(lam * t))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (1 + B * L₀) * E * F * Real.exp (-(lam * t)) * d₀ := by ring
      _ ≤ (C₀ + 1 + B * L₀) * E * F * Real.exp (-(lam * t)) * d₀ := by
          have h2 : 0 ≤ E * F * Real.exp (-(lam * t)) * d₀ := by positivity
          nlinarith


/-- **Orbital decay from a uniform asymptotic phase.** If every solution starting within `δ₀` of
a point `x_*(σ)` of the orbit satisfies `‖x(t) − x_*(t + σ + Θ_σ(x(0)))‖ ≤ C₀ e^{−λt}
‖x(0) − x_*(σ)‖` (the conclusion of `asymptoticPhase_boundaryRate`), then every solution starting
within `δ₀` of the orbit satisfies `dist(x(t), x_*(ℝ)) ≤ C₀ e^{−λt} dist(x(0), x_*(ℝ))`. No
hypothesis on `f` is needed. -/
@[tmio T, powerlib_foundation] theorem infDist_of_uniform {xs : ℝ → Fin n → ℝ} {lam : ℝ}
    (huni : ∃ δ C L : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ L ∧ ∀ σ : ℝ, ∃ Θ : (Fin n → ℝ) → ℝ, Θ (xs σ) = 0 ∧
      (∀ ξ ξ', ‖ξ - xs σ‖ < δ → ‖ξ' - xs σ‖ < δ → |Θ ξ - Θ ξ'| ≤ L * ‖ξ - ξ'‖) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs σ‖ < δ →
        ∀ t, 0 ≤ t → ‖x t - xs (t + σ + Θ (x 0))‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs σ‖) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : ℝ → Fin n → ℝ,
      IsIntegralCurveOn x (fun _ => f) (Ici 0) → Metric.infDist (x 0) (range xs) < δ →
      ∀ t, 0 ≤ t → Metric.infDist (x t) (range xs) ≤
        C * Real.exp (-(lam * t)) * Metric.infDist (x 0) (range xs) := by
  obtain ⟨δ, C, L, hδ, hC, _, hph⟩ := huni
  refine ⟨δ, C, hδ, hC, fun x hx hx0 t ht => ?_⟩
  set D := Metric.infDist (x 0) (range xs) with hD
  set c := C * Real.exp (-(lam * t)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hne' : (range xs).Nonempty := range_nonempty xs
  have key : ∀ η, 0 < η → D + η < δ → Metric.infDist (x t) (range xs) ≤ c * (D + η) := by
    intro η hη hδη
    obtain ⟨_, ⟨σ, rfl⟩, hσ⟩ := (Metric.infDist_lt_iff hne').1
      (show D < D + η by linarith)
    rw [dist_eq_norm] at hσ
    obtain ⟨Θ, -, -, hΘ⟩ := hph σ
    calc Metric.infDist (x t) (range xs) ≤ dist (x t) (xs (t + σ + Θ (x 0))) :=
          Metric.infDist_le_dist_of_mem (mem_range_self _)
      _ = ‖x t - xs (t + σ + Θ (x 0))‖ := dist_eq_norm _ _
      _ ≤ c * ‖x 0 - xs σ‖ := hΘ x hx (hσ.trans hδη) t ht
      _ ≤ c * (D + η) := mul_le_mul_of_nonneg_left hσ.le hc0
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := min (ε / (c + 1)) ((δ - D) / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by linarith)
  have hη1 : η ≤ ε / (c + 1) := min_le_left _ _
  have hη2 : D + η < δ := by have := min_le_right (ε / (c + 1)) ((δ - D) / 2); linarith
  have h := key η hη0 hη2
  have hcη : c * η ≤ ε := by
    calc c * η ≤ (c + 1) * η := by nlinarith
      _ ≤ (c + 1) * (ε / (c + 1)) := mul_le_mul_of_nonneg_left hη1 (by positivity)
      _ = ε := by field_simp
  linarith [mul_add c D η]

/-! ## The boundary rate from every point of the orbit -/

/-- **The boundary rate uniformly along the orbit.** Let `x_*` be a `T`-periodic solution of
`ẋ = f(x)`, `f` differentiable and globally `K`-Lipschitz with `L₂`-Lipschitz derivative, and let
the Poincaré Jacobian satisfy `‖DΠ(p)ᵏ‖ ≤ M₀ e^{−λkT}`, `λ > 0` (`p = x_*(0)`,
`DΠ(p) = sectionMatrix M f(p)`). Then there are `δ > 0`, `C, L ≥ 0` and for every point `x_*(σ)`
a phase `Θ_σ`, `Θ_σ(x_*(σ)) = 0`, `L`-Lipschitz on the ball `‖ξ − x_*(σ)‖ < δ`, with
`‖x(t) − x_*(t + σ + Θ_σ(x(0)))‖ ≤ C e^{−λt} ‖x(0) − x_*(σ)‖` for every solution from that
ball. -/
@[tmio T, powerlib_foundation] theorem asymptoticPhase_boundaryRate (hfd : Differentiable ℝ f)
    (hfK : LipschitzWith K f) (hL : LipschitzWith L₂ (fderiv ℝ f)) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    {lam M₀ : ℝ} (hlam : 0 < lam)
    (hpow : ∀ k : ℕ, ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
      M₀ * Real.exp (-(lam * T)) ^ k) :
    ∃ δ C L : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ L ∧ ∀ σ : ℝ, ∃ Θ : (Fin n → ℝ) → ℝ, Θ (xs σ) = 0 ∧
      (∀ ξ ξ', ‖ξ - xs σ‖ < δ → ‖ξ' - xs σ‖ < δ → |Θ ξ - Θ ξ'| ≤ L * ‖ξ - ξ'‖) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs σ‖ < δ →
        ∀ t, 0 ≤ t → ‖x t - xs (t + σ + Θ (x 0))‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs σ‖ :=
  by
  obtain ⟨δ₀, C₀, L₀, hδ₀, hC₀, hL₀, hsec⟩ :=
    AndronovWittBoundaryRate.asymptoticPhase_lipschitz_of_norm_pow_le hfd hfK hL hxs hT hper
      hlam hpow
  obtain ⟨C, hC, h⟩ := uniform_of_section hfK hxs hT hper hlam.le hδ₀ hC₀ hL₀ hsec
  exact ⟨_, C, _, div_pos hδ₀ (Real.exp_pos _), hC, mul_nonneg hL₀ (Real.exp_pos _).le, h⟩

/-- **Orbital exponential stability at the boundary rate.** Under the hypotheses of
`asymptoticPhase_boundaryRate`, every solution with `dist(x(0), x_*(ℝ)) < δ` satisfies
`dist(x(t), x_*(ℝ)) ≤ C e^{−λt} dist(x(0), x_*(ℝ))`. -/
@[tmio T, powerlib_foundation] theorem infDist_orbit_boundaryRate (hfd : Differentiable ℝ f)
    (hfK : LipschitzWith K f) (hL : LipschitzWith L₂ (fderiv ℝ f)) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    {lam M₀ : ℝ} (hlam : 0 < lam)
    (hpow : ∀ k : ℕ, ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
      M₀ * Real.exp (-(lam * T)) ^ k) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : ℝ → Fin n → ℝ,
      IsIntegralCurveOn x (fun _ => f) (Ici 0) → Metric.infDist (x 0) (range xs) < δ →
      ∀ t, 0 ≤ t → Metric.infDist (x t) (range xs) ≤
        C * Real.exp (-(lam * t)) * Metric.infDist (x 0) (range xs) :=
  infDist_of_uniform (asymptoticPhase_boundaryRate hfd hfK hL hxs hT hper hlam hpow)

/-- **The boundary-rate criterion in the uniform and orbital forms.** Under the hypotheses of
`AndronovWittBoundaryRate.boundaryRate_iff` (`f(x_*(0)) ≠ 0`, `λ > 0`), each of the following is
equivalent to `‖DΠ(p)ᵏ‖ ≤ M₀ e^{−λkT}` for some `M₀` and all `k`: (a) the asymptotic phase at the
rate `λ`, Lipschitz and uniform from every point `x_*(σ)` of the orbit (the conclusion of
`asymptoticPhase_boundaryRate`); (b) `dist(x(t), x_*(ℝ)) ≤ C e^{−λt} dist(x(0), x_*(ℝ))` for
every solution starting within `δ` of the orbit. -/
@[tmio T, powerlib_foundation] theorem boundaryRate_iff_uniform (hfd : Differentiable ℝ f)
    (hfK : LipschitzWith K f) (hL : LipschitzWith L₂ (fderiv ℝ f)) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (hne : f (xs 0) ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    ((∃ δ C L : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ L ∧ ∀ σ : ℝ, ∃ Θ : (Fin n → ℝ) → ℝ, Θ (xs σ) = 0 ∧
      (∀ ξ ξ', ‖ξ - xs σ‖ < δ → ‖ξ' - xs σ‖ < δ → |Θ ξ - Θ ξ'| ≤ L * ‖ξ - ξ'‖) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs σ‖ < δ →
        ∀ t, 0 ≤ t → ‖x t - xs (t + σ + Θ (x 0))‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs σ‖) ↔
      ∃ M₀ : ℝ, ∀ k : ℕ,
        ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
          M₀ * Real.exp (-(lam * T)) ^ k) ∧
    ((∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : ℝ → Fin n → ℝ,
      IsIntegralCurveOn x (fun _ => f) (Ici 0) → Metric.infDist (x 0) (range xs) < δ →
      ∀ t, 0 ≤ t → Metric.infDist (x t) (range xs) ≤
        C * Real.exp (-(lam * t)) * Metric.infDist (x 0) (range xs)) ↔
      ∃ M₀ : ℝ, ∀ k : ℕ,
        ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
          M₀ * Real.exp (-(lam * T)) ^ k) := by
  have hf : ContDiff ℝ 1 f := contDiff_one_iff_fderiv.2 ⟨hfd, hL.continuous⟩
  have hnec : ∀ {δ C : ℝ}, 0 < δ → (∀ x : ℝ → Fin n → ℝ,
      IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range xs) ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) →
      ∃ M₀ : ℝ, ∀ k : ℕ,
        ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
          M₀ * Real.exp (-(lam * T)) ^ k := fun hδ hdec =>
    ⟨_, AndronovWittBoundaryRate.norm_sectionMatrix_pow_le_of_decay hf hfK hxs hT hper hne hδ
      hdec⟩
  refine ⟨⟨fun ⟨δ, C, L, hδ, hC, hL0, h⟩ => ?_, fun ⟨M₀, hM₀⟩ =>
      asymptoticPhase_boundaryRate hfd hfK hL hxs hT hper hlam hM₀⟩,
    ⟨fun ⟨δ, C, hδ, hC, h⟩ => ?_, fun ⟨M₀, hM₀⟩ =>
      infDist_orbit_boundaryRate hfd hfK hL hxs hT hper hlam hM₀⟩⟩
  · obtain ⟨Θ, -, -, hΘ⟩ := h 0
    refine hnec hδ (C := C) fun x hx hx0 t ht => ?_
    calc Metric.infDist (x t) (range xs) ≤ dist (x t) (xs (t + 0 + Θ (x 0))) :=
          Metric.infDist_le_dist_of_mem (mem_range_self _)
      _ = ‖x t - xs (t + 0 + Θ (x 0))‖ := dist_eq_norm _ _
      _ ≤ _ := hΘ x hx hx0 t ht
  · refine hnec hδ (C := C) fun x hx hx0 t ht => ?_
    have hD : Metric.infDist (x 0) (range xs) ≤ ‖x 0 - xs 0‖ := by
      calc Metric.infDist (x 0) (range xs) ≤ dist (x 0) (xs 0) :=
            Metric.infDist_le_dist_of_mem (mem_range_self _)
        _ = ‖x 0 - xs 0‖ := dist_eq_norm _ _
    exact (h x hx (hD.trans_lt hx0) t ht).trans
      (mul_le_mul_of_nonneg_left hD (by positivity))

/-! ## Two-point bounds of the time-shift map -/

/-- **Variation of constants for the differences of a map.** For every `F`, `D`,
`Fᵏ(ξ) − Fᵏ(ξ') = Dᵏ (ξ − ξ') + Σ_{j<k} D^{k−1−j} (F(Fʲ ξ) − F(Fʲ ξ') − D (Fʲ ξ − Fʲ ξ'))`. -/
@[tmio T, powerlib_foundation] theorem iterate_sub_iterate_eq_add_sum
    (F : (Fin n → ℝ) → Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) (ξ ξ' : Fin n → ℝ) (k : ℕ) :
    F^[k] ξ - F^[k] ξ' = D ^ k *ᵥ (ξ - ξ') + ∑ j ∈ Finset.range k,
      D ^ (k - 1 - j) *ᵥ (F (F^[j] ξ) - F (F^[j] ξ') - D *ᵥ (F^[j] ξ - F^[j] ξ')) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Finset.sum_range_succ,
      show k + 1 - 1 - k = 0 by omega, pow_zero, Matrix.one_mulVec]
    have hsum : ∑ j ∈ Finset.range k, D ^ (k + 1 - 1 - j) *ᵥ
          (F (F^[j] ξ) - F (F^[j] ξ') - D *ᵥ (F^[j] ξ - F^[j] ξ')) =
        D *ᵥ ∑ j ∈ Finset.range k, D ^ (k - 1 - j) *ᵥ
          (F (F^[j] ξ) - F (F^[j] ξ') - D *ᵥ (F^[j] ξ - F^[j] ξ')) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      congr 2
      have := Finset.mem_range.1 hj
      omega
    rw [hsum, pow_succ', ← Matrix.mulVec_mulVec, ← add_assoc, ← Matrix.mulVec_add, ← ih]
    abel

/-- **Contraction of differences at the rate `ρ` of a power-bounded linear part.** Let `F(p) = p`
and let `F` have the two-point remainder `‖F ξ − F ξ' − D (ξ − ξ')‖ ≤ c s ‖ξ − ξ'‖` for
`‖ξ − p‖, ‖ξ' − p‖ ≤ s ≤ r`, and let `‖Dᵏ‖ ≤ M ρᵏ` for all `k`, `0 < ρ < 1`, `M ≥ 0`. If
`2Mδ ≤ r` and `4cM²δ ≤ ρ (1 − ρ)`, any `ξ, ξ'` with `‖ξ − p‖, ‖ξ' − p‖ ≤ δ` satisfy
`‖Fᵏ ξ − Fᵏ ξ'‖ ≤ 2M ρᵏ ‖ξ − ξ'‖` for all `k` (the two-point form of
`Map.norm_iterate_sub_le_of_norm_pow_le`). -/
@[tmio T, powerlib_foundation] theorem norm_iterate_sub_iterate_le_of_norm_pow_le
    {F : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    {r c M ρ δ : ℝ} (hc : 0 ≤ c) (hFp : F p = p)
    (hrem : ∀ ξ ξ' s, ‖ξ - p‖ ≤ s → ‖ξ' - p‖ ≤ s → s ≤ r →
      ‖F ξ - F ξ' - D *ᵥ (ξ - ξ')‖ ≤ c * s * ‖ξ - ξ'‖)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hM : 0 ≤ M) (hpow : ∀ k : ℕ, ‖D ^ k‖ ≤ M * ρ ^ k)
    (hδr : 2 * M * δ ≤ r) (hδc : 4 * c * M ^ 2 * δ ≤ ρ * (1 - ρ)) {ξ ξ' : Fin n → ℝ}
    (hξ : ‖ξ - p‖ ≤ δ) (hξ' : ‖ξ' - p‖ ≤ δ) (k : ℕ) :
    ‖F^[k] ξ - F^[k] ξ'‖ ≤ 2 * M * ρ ^ k * ‖ξ - ξ'‖ := by
  have hrem₁ : ∀ ζ, ‖ζ - p‖ ≤ r → ‖F ζ - p - D *ᵥ (ζ - p)‖ ≤ c * ‖ζ - p‖ ^ 2 := fun ζ hζ => by
    have h := hrem ζ p ‖ζ - p‖ le_rfl (by simp) hζ
    rw [hFp] at h
    exact h.trans_eq (by ring)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hξ
  have horb : ∀ ζ, ‖ζ - p‖ ≤ δ → ∀ j : ℕ, ‖F^[j] ζ - p‖ ≤ 2 * M * ρ ^ j * δ := fun ζ hζ j =>
    (Map.norm_iterate_sub_le_of_norm_pow_le hc hrem₁ hρ0 hρ1 hM hpow hδr hδc hζ j).trans
      (mul_le_mul_of_nonneg_left hζ (by positivity))
  set d := ‖ξ - ξ'‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have hR : ∀ j ∈ Finset.range k,
      ‖F (F^[j] ξ) - F (F^[j] ξ') - D *ᵥ (F^[j] ξ - F^[j] ξ')‖ ≤
        c * (2 * M * ρ ^ j * δ) * (2 * M * ρ ^ j * d) := fun j hj => by
    have hjk := ih j (Finset.mem_range.1 hj)
    have hρj : ρ ^ j ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have hs : 2 * M * ρ ^ j * δ ≤ r := by
      refine le_trans ?_ hδr
      have : 2 * M * ρ ^ j ≤ 2 * M := by nlinarith
      nlinarith
    refine (hrem _ _ _ (horb ξ hξ j) (horb ξ' hξ' j) hs).trans ?_
    exact mul_le_mul_of_nonneg_left hjk (mul_nonneg hc (by positivity))
  set S := ∑ j ∈ Finset.range k, ρ ^ (k - 1 - j) * (ρ ^ j) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
  have hρS : ρ * S ≤ ρ ^ k / (1 - ρ) := by
    have e : ρ * S = ρ ^ k * ∑ j ∈ Finset.range k, ρ ^ j := by
      rw [hS, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [← pow_mul, ← mul_assoc, ← pow_succ', ← pow_add, ← pow_add]
      congr 1
      omega
    rw [e, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0.le k)
    rw [← tsum_geometric_of_lt_one hρ0.le hρ1]
    exact Summable.sum_le_tsum _ (fun j _ => pow_nonneg hρ0.le j)
      (summable_geometric_of_lt_one hρ0.le hρ1)
  have hsum : ‖∑ j ∈ Finset.range k, D ^ (k - 1 - j) *ᵥ
      (F (F^[j] ξ) - F (F^[j] ξ') - D *ᵥ (F^[j] ξ - F^[j] ξ'))‖ ≤
        4 * c * M ^ 3 * δ * d * S := by
    refine (norm_sum_le _ _).trans ?_
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
    calc ‖D ^ (k - 1 - j)‖ * ‖F (F^[j] ξ) - F (F^[j] ξ') - D *ᵥ (F^[j] ξ - F^[j] ξ')‖
        ≤ (M * ρ ^ (k - 1 - j)) * (c * (2 * M * ρ ^ j * δ) * (2 * M * ρ ^ j * d)) :=
          mul_le_mul (hpow _) (hR j hj) (norm_nonneg _) (by positivity)
      _ = 4 * c * M ^ 3 * δ * d * (ρ ^ (k - 1 - j) * (ρ ^ j) ^ 2) := by ring
  have hnl : 4 * c * M ^ 3 * δ * d * S ≤ M * ρ ^ k * d := by
    have hpos : 0 < ρ * (1 - ρ) := mul_pos hρ0 h1ρ
    have h1 : (1 - ρ) * (ρ * S) ≤ ρ ^ k := by
      have := mul_le_mul_of_nonneg_left hρS h1ρ.le
      rwa [mul_div_cancel₀ _ h1ρ.ne'] at this
    have h3 : (4 * c * M ^ 3 * δ * d * S) * (ρ * (1 - ρ)) ≤
        (M * ρ ^ k * d) * (ρ * (1 - ρ)) := by
      calc (4 * c * M ^ 3 * δ * d * S) * (ρ * (1 - ρ))
          = (4 * c * M ^ 3 * δ * d) * ((1 - ρ) * (ρ * S)) := by ring
        _ ≤ (4 * c * M ^ 3 * δ * d) * ρ ^ k := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (4 * c * M ^ 2 * δ) * (M * ρ ^ k * d) := by ring
        _ ≤ (ρ * (1 - ρ)) * (M * ρ ^ k * d) :=
            mul_le_mul_of_nonneg_right hδc (by positivity)
        _ = (M * ρ ^ k * d) * (ρ * (1 - ρ)) := by ring
    exact le_of_mul_le_mul_right h3 hpos
  rw [iterate_sub_iterate_eq_add_sum F D ξ ξ' k]
  calc _ ≤ ‖D ^ k *ᵥ (ξ - ξ')‖ + ‖∑ j ∈ Finset.range k, D ^ (k - 1 - j) *ᵥ
        (F (F^[j] ξ) - F (F^[j] ξ') - D *ᵥ (F^[j] ξ - F^[j] ξ'))‖ := norm_add_le _ _
    _ ≤ M * ρ ^ k * d + M * ρ ^ k * d := by
        refine add_le_add ((Matrix.linfty_opNorm_mulVec _ _).trans ?_) (hsum.trans hnl)
        exact mul_le_mul_of_nonneg_right (hpow k) hd0
    _ = 2 * M * ρ ^ k * d := by ring

open AndronovWittQuantitative in
/-- **Two-point remainder of the time-shift map, with explicit constants.** Let
`F(ξ) = x(τ(ξ); ξ)` with `τ(ξ) = T − w ⬝ (ξ − p)`, `p = x_*(0)`, as in
`AndronovWittQuantitative.step_bounds`. If `‖ξ − p‖, ‖ξ' − p‖ ≤ s` and `W s ≤ T/2`,
`W ≥ ∑ᵢ |wᵢ|`, then `‖F(ξ) − F(ξ') − D(ξ − ξ')‖ ≤ c₃ s ‖ξ − ξ'‖` for the deflated monodromy
`D = M − f(p) wᵀ`, with `c₃ = c₂ + K W e^{3KT/2}`, `c₂ = curvature`: the first-variation
remainder at the time `T` (`FlowDerivative.norm_sub_sub_transition_le`), the shift of `ξ` from
`τ(ξ')` to `τ(ξ)`, and the shift of the difference of the two solutions from `T` to `τ(ξ')`. -/
@[tmio T, powerlib_foundation] theorem norm_poincareMap_sub_sub_le (hfd : Differentiable ℝ f)
    (hfK : LipschitzWith K f) (hL : LipschitzWith L₂ (fderiv ℝ f)) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (w : Fin n → ℝ) {W : ℝ} (hW : ∑ i, |w i| ≤ W) {ξ ξ' : Fin n → ℝ} {s : ℝ}
    (hξ : ‖ξ - xs 0‖ ≤ s) (hξ' : ‖ξ' - xs 0‖ ≤ s) (hs : W * s ≤ T / 2) :
    ‖poincareMap hfK (returnTime T w (xs 0)) ξ - poincareMap hfK (returnTime T w (xs 0)) ξ' -
        (monodromy (variationalMatrix f xs) T 0 - vecMulVec (f (xs 0)) w) *ᵥ (ξ - ξ')‖ ≤
      (curvature K L₂ T ‖f (xs 0)‖ W + K * W * Real.exp (K * (3 * T / 2))) * s * ‖ξ - ξ'‖ := by
  have hf : ContDiff ℝ 1 f := contDiff_one_iff_fderiv.2 ⟨hfd, hL.continuous⟩
  have hxc : Continuous xs := continuous_iff_continuousAt.2 fun t => (hxs t).continuousAt
  set p := xs 0 with hp
  set v := f p with hv
  set d := ξ - ξ' with hd
  set τ := returnTime T w p with hτdef
  set B := speed K T ‖v‖ with hB
  set E := Real.exp (K * (3 * T / 2)) with hE
  have hB0 : 0 ≤ B := by rw [hB, speed]; positivity
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun i _ => abs_nonneg _).trans hW
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hξ
  have hGc : Continuous (uncurry fun _ : ℝ => f) := hfK.continuous.comp continuous_snd
  set φ := flow (G := fun _ => f) hGc (fun _ => hfK) 0 ξ with hφdef
  set φ' := flow (G := fun _ => f) hGc (fun _ => hfK) 0 ξ' with hφ'def
  have hφ : IsIntegralCurveOn φ (fun _ => f) (Ici 0) := flow_solution _ _ 0 ξ
  have hφ' : IsIntegralCurveOn φ' (fun _ => f) (Ici 0) := flow_solution _ _ 0 ξ'
  have hφ0 : φ 0 = ξ := flow_start _ _ 0 ξ
  have hφ'0 : φ' 0 = ξ' := flow_start _ _ 0 ξ'
  have hFξ : poincareMap hfK τ ξ = φ (τ ξ) := rfl
  have hFξ' : poincareMap hfK τ ξ' = φ' (τ ξ') := rfl
  have hτb : ∀ ζ, ‖ζ - p‖ ≤ s → |τ ζ - T| ≤ W * s := fun ζ hζ => by
    have e : τ ζ - T = -(w ⬝ᵥ (ζ - p)) := by simp only [hτdef, returnTime]; ring
    rw [e, abs_neg]
    exact (abs_dotProduct_le_sum_abs_mul_norm w _).trans (mul_le_mul hW hζ (norm_nonneg _) hW0)
  have hτd : τ ξ - τ ξ' = -(w ⬝ᵥ d) := by
    simp only [hτdef, returnTime, hd, dotProduct_sub]; ring
  have hτdb : |τ ξ - τ ξ'| ≤ W * ‖d‖ := by
    rw [hτd, abs_neg]
    exact (abs_dotProduct_le_sum_abs_mul_norm w d).trans
      (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
  have h1 := abs_le.1 (hτb ξ hξ)
  have h2 := abs_le.1 (hτb ξ' hξ')
  have hxsI : ∀ a b : ℝ, IsIntegralCurveOn xs (fun _ => f) (Icc a b) :=
    fun _ _ r _ => (hxs r).hasDerivWithinAt
  -- separation from the orbit and between the two solutions up to `3T/2`
  have hsep : ∀ r, 0 ≤ r → r ≤ 3 * T / 2 → ‖φ r - xs r‖ ≤ E * s := by
    intro r hr0 hr
    have h := dist_le_of_isIntegralCurveOn_Icc (fun _ => hfK) (hφ.mono Icc_subset_Ici_self)
      (hxsI 0 r) r ⟨hr0, le_rfl⟩
    rw [dist_eq_norm, dist_eq_norm, hφ0, sub_zero] at h
    calc ‖φ r - xs r‖ ≤ ‖ξ - p‖ * Real.exp (K * r) := h
      _ ≤ s * E :=
          mul_le_mul hξ (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr K.2)) (by positivity)
            hs0
      _ = E * s := mul_comm _ _
  have hsep' : ∀ r, 0 ≤ r → r ≤ 3 * T / 2 → ‖φ r - φ' r‖ ≤ E * ‖d‖ := by
    intro r hr0 hr
    have h := dist_le_of_isIntegralCurveOn_Icc (fun _ => hfK) (hφ.mono Icc_subset_Ici_self)
      (hφ'.mono Icc_subset_Ici_self) r ⟨hr0, le_rfl⟩
    rw [dist_eq_norm, dist_eq_norm, hφ0, hφ'0, sub_zero] at h
    calc ‖φ r - φ' r‖ ≤ ‖d‖ * Real.exp (K * r) := h
      _ ≤ ‖d‖ * E :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr K.2))
            (norm_nonneg _)
      _ = E * ‖d‖ := mul_comm _ _
  have hspeed : ∀ a b, ‖xs a - xs b‖ ≤ B * |a - b| := norm_sub_le_speed hfd hfK hxs hT hper
  have hpT : xs T = p := by simpa using hper 0
  -- the first-variation remainder at the time `T`
  have hA := variationalMatrix_continuous hf hxc
  have hZ : ‖φ T - φ' T - monodromy (variationalMatrix f xs) T 0 *ᵥ d‖ ≤
      L₂ * T * Real.exp (3 * (K * T)) * s * ‖d‖ := by
    have hEK : 0 ≤ Real.exp (K * T) := (Real.exp_pos _).le
    have h := norm_sub_sub_transition_le (G := fun _ => f) (fun _ x => hfd x) (fun _ => hfK) hA
      hT.le (x₀ := xs) (x₁ := φ) (x₂ := φ') (fun r _ v => variationalMatrix_mulVec r v)
      (hxsI 0 T) (hφ.mono Icc_subset_Ici_self) (hφ'.mono Icc_subset_Ici_self)
      (ρ := s * Real.exp (K * T)) (η := L₂ * (s * Real.exp (K * T)))
      (fun r _ ζ hζ => (hL.norm_sub_le ζ (xs r)).trans (mul_le_mul_of_nonneg_left hζ L₂.2))
      (by rw [hφ0, sub_zero]; exact mul_le_mul_of_nonneg_right hξ hEK)
      (by rw [hφ'0, sub_zero]; exact mul_le_mul_of_nonneg_right hξ' hEK)
    rw [hφ0, hφ'0, sub_zero] at h
    rw [monodromy, zero_add]
    refine h.trans_eq ?_
    rw [show 3 * (K * T) = K * T + 2 * (K * T) by ring, Real.exp_add]
    ring
  -- the times between `τ(ξ')` and `τ(ξ)` or `T`
  have hsub0 : uIcc (τ ξ') (τ ξ) ⊆ Icc (T - W * s) (T + W * s) :=
    uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hsub1 : uIcc T (τ ξ') ⊆ Icc (T - W * s) (T + W * s) :=
    uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hmem : ∀ r ∈ Icc (T - W * s) (T + W * s), r ∈ Ici (0 : ℝ) ∧ r ≤ 3 * T / 2 ∧
      |r - T| ≤ W * s := fun r hr =>
    ⟨mem_Ici.2 (by linarith [hr.1]), by linarith [hr.2], abs_le.2 ⟨by linarith [hr.1],
      by linarith [hr.2]⟩⟩
  have hIci : Icc (T - W * s) (T + W * s) ⊆ Ici 0 := fun r hr => (hmem r hr).1
  -- the time-shift remainder
  have hX : ‖φ (τ ξ) - φ (τ ξ') - (τ ξ - τ ξ') • v‖ ≤ K * growth K T ‖v‖ W * s * (W * ‖d‖) := by
    have hder : ∀ r ∈ uIcc (τ ξ') (τ ξ), HasDerivWithinAt (fun r => φ r - r • v)
        (f (φ r) - (1 : ℝ) • v) (uIcc (τ ξ') (τ ξ)) r := fun r hr =>
      ((hφ r (hIci (hsub0 hr))).mono (hsub0.trans hIci)).sub
        ((hasDerivAt_id r).smul_const v).hasDerivWithinAt
    have hbd : ∀ r ∈ uIcc (τ ξ') (τ ξ), ‖f (φ r) - (1 : ℝ) • v‖ ≤ K * growth K T ‖v‖ W * s :=
      fun r hr => by
        obtain ⟨hr0, hr1, hrT⟩ := hmem r (hsub0 hr)
        rw [one_smul, hv]
        calc ‖f (φ r) - f p‖ ≤ K * ‖φ r - p‖ := hfK.norm_sub_le _ _
          _ ≤ K * (growth K T ‖v‖ W * s) := by
              refine mul_le_mul_of_nonneg_left ?_ K.2
              calc ‖φ r - p‖ = ‖(φ r - xs r) + (xs r - xs T)‖ := by rw [hpT]; abel_nf
                _ ≤ ‖φ r - xs r‖ + ‖xs r - xs T‖ := norm_add_le _ _
                _ ≤ E * s + B * |r - T| := add_le_add (hsep _ hr0 hr1) (hspeed _ _)
                _ ≤ E * s + B * (W * s) := by
                    have := mul_le_mul_of_nonneg_left hrT hB0; linarith
                _ = growth K T ‖v‖ W * s := by rw [growth, ← hB, ← hE]; ring
          _ = K * growth K T ‖v‖ W * s := by ring
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_uIcc _ _)
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs] at h
    have hK0 : 0 ≤ K * growth K T ‖v‖ W * s := by
      have : 0 ≤ growth K T ‖v‖ W := by rw [growth]; positivity
      positivity
    calc ‖φ (τ ξ) - φ (τ ξ') - (τ ξ - τ ξ') • v‖ =
          ‖(φ (τ ξ) - τ ξ • v) - (φ (τ ξ') - τ ξ' • v)‖ := by rw [sub_smul]; abel_nf
      _ ≤ _ := h
      _ ≤ _ := mul_le_mul_of_nonneg_left hτdb hK0
  -- the difference of the two solutions between `T` and `τ(ξ')`
  have hY : ‖(φ (τ ξ') - φ' (τ ξ')) - (φ T - φ' T)‖ ≤ K * E * ‖d‖ * (W * s) := by
    have hder : ∀ r ∈ uIcc T (τ ξ'), HasDerivWithinAt (fun r => φ r - φ' r)
        (f (φ r) - f (φ' r)) (uIcc T (τ ξ')) r := fun r hr =>
      ((hφ r (hIci (hsub1 hr))).mono (hsub1.trans hIci)).sub
        ((hφ' r (hIci (hsub1 hr))).mono (hsub1.trans hIci))
    have hbd : ∀ r ∈ uIcc T (τ ξ'), ‖f (φ r) - f (φ' r)‖ ≤ K * E * ‖d‖ := fun r hr => by
      obtain ⟨hr0, hr1, -⟩ := hmem r (hsub1 hr)
      calc ‖f (φ r) - f (φ' r)‖ ≤ K * ‖φ r - φ' r‖ := hfK.norm_sub_le _ _
        _ ≤ K * (E * ‖d‖) := mul_le_mul_of_nonneg_left (hsep' r hr0 hr1) K.2
        _ = K * E * ‖d‖ := by ring
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_uIcc _ _)
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (abs_le.2 ⟨by linarith, by linarith⟩)
  have key : poincareMap hfK τ ξ - poincareMap hfK τ ξ' -
      (monodromy (variationalMatrix f xs) T 0 - vecMulVec v w) *ᵥ d =
      (φ T - φ' T - monodromy (variationalMatrix f xs) T 0 *ᵥ d) +
        (φ (τ ξ) - φ (τ ξ') - (τ ξ - τ ξ') • v) + ((φ (τ ξ') - φ' (τ ξ')) - (φ T - φ' T)) := by
    rw [hFξ, hFξ', hτd, sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul, neg_smul]
    abel
  rw [key]
  calc _ ≤ ‖φ T - φ' T - monodromy (variationalMatrix f xs) T 0 *ᵥ d‖ +
        ‖φ (τ ξ) - φ (τ ξ') - (τ ξ - τ ξ') • v‖ + ‖(φ (τ ξ') - φ' (τ ξ')) - (φ T - φ' T)‖ :=
        norm_add₃_le
    _ ≤ L₂ * T * Real.exp (3 * (K * T)) * s * ‖d‖ +
        K * growth K T ‖v‖ W * s * (W * ‖d‖) + K * E * ‖d‖ * (W * s) :=
        add_le_add (add_le_add hZ hX) hY
    _ = _ := by rw [curvature]; ring

/-! ## Explicit constants at the section point -/

/-- The weight `W = Σᵢ |wᵢ|` of the explicit return time `τ(ξ) = T − w ⬝ (ξ − p)` of the boundary
rate, `w = Mᵀ f(p)/|f(p)|²` (`p = x_*(0)`, `M` the monodromy). -/
def boundaryWeight (f : (Fin n → ℝ) → Fin n → ℝ) (xs : ℝ → Fin n → ℝ) (T : ℝ) : ℝ :=
  ∑ i, |((f (xs 0) ⬝ᵥ f (xs 0))⁻¹ • (f (xs 0) ᵥ* monodromy (variationalMatrix f xs) T 0)) i|

/-- The radius `δ = min(r/(2M₀ + 1), q(1 − q)/(4c₃M₀² + 1))`, `r = T/(2(W + 1))`, `q = e^{−λT}`,
`c₃ = c₂ + K W e^{3KT/2}`, `c₂ = AndronovWittQuantitative.curvature K L₂ T V W` (`c₃` bounds the
two-point remainder of `norm_poincareMap_sub_sub_le`). -/
def boundaryRadius (K L₂ T V W lam M₀ : ℝ) : ℝ :=
  min (T / (2 * (W + 1)) / (2 * M₀ + 1))
    (Real.exp (-(lam * T)) * (1 - Real.exp (-(lam * T))) /
      (4 * (AndronovWittQuantitative.curvature K L₂ T V W + K * W * Real.exp (K * (3 * T / 2))) *
        M₀ ^ 2 + 1))

/-- The phase gain `C_θ = 2 M₀ W/(1 − e^{−λT})`. -/
def boundaryPhaseGain (T W lam M₀ : ℝ) : ℝ := W * (2 * M₀) / (1 - Real.exp (-(lam * T)))

/-- The gain `C = e^{3KT/2} (2M₀ + B C_θ) e^{λ(T + 2 C_θ δ)}`, `B = V e^{KT}`
(`AndronovWittQuantitative.speed`), `δ = boundaryRadius`. -/
def boundaryGain (K L₂ T V W lam M₀ : ℝ) : ℝ :=
  Real.exp (K * (3 * T / 2)) *
    (2 * M₀ + AndronovWittQuantitative.speed K T V * boundaryPhaseGain T W lam M₀) *
    Real.exp (lam * (T + 2 * boundaryPhaseGain T W lam M₀ * boundaryRadius K L₂ T V W lam M₀))

@[tmio T, powerlib_foundation] theorem boundaryRadius_pos {K L₂ T V W lam M₀ : ℝ} (hK : 0 ≤ K)
    (hL₂ : 0 ≤ L₂) (hT : 0 < T) (hV : 0 ≤ V) (hW : 0 ≤ W) (hlam : 0 < lam) (hM₀ : 0 ≤ M₀) :
    0 < boundaryRadius K L₂ T V W lam M₀ := by
  have hq0 : 0 < Real.exp (-(lam * T)) := Real.exp_pos _
  have hq1 : Real.exp (-(lam * T)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h1q : 0 < 1 - Real.exp (-(lam * T)) := by linarith
  have hc₂ : 0 ≤ AndronovWittQuantitative.curvature K L₂ T V W := by
    rw [AndronovWittQuantitative.curvature, AndronovWittQuantitative.growth,
      AndronovWittQuantitative.speed]
    positivity
  have hc₃ : 0 ≤ AndronovWittQuantitative.curvature K L₂ T V W +
      K * W * Real.exp (K * (3 * T / 2)) := by positivity
  exact lt_min (by positivity) (by positivity)

/-- **The boundary rate with explicit constants, from `x_*(0)`.** Let `x_*` be a `T`-periodic
solution of `ẋ = f(x)`, `f` differentiable and globally `K`-Lipschitz with `L₂`-Lipschitz
derivative, `V = ‖f(x_*(0))‖`, `W = boundaryWeight`, and let `‖DΠ(p)ᵏ‖ ≤ M₀ e^{−λkT}` for all
`k` (`M₀ ≥ 0`, `λ > 0`). Then the phase `Θ(ξ) = −Σ_j (τ(Fʲ ξ) − T)` has `Θ(p) = 0`, is
`C_θ`-Lipschitz on the closed ball `‖ξ − p‖ ≤ δ`, `δ = boundaryRadius K L₂ T V W λ M₀`,
`C_θ = boundaryPhaseGain` (the differences contract, `‖Fᵏ ξ − Fᵏ ξ'‖ ≤ 2M₀ e^{−λkT} ‖ξ − ξ'‖`,
by `norm_iterate_sub_iterate_le_of_norm_pow_le` and `norm_poincareMap_sub_sub_le`), and every
solution `x` on `[0, ∞)` with `‖x(0) − p‖ ≤ δ` satisfies
`‖x(t) − x_*(t + Θ(x(0)))‖ ≤ C e^{−λt} ‖x(0) − p‖` for all `t ≥ 0` (`C = boundaryGain`). -/
@[tmio T, powerlib_foundation] theorem asymptoticPhase_boundaryRate_explicit
    (hfd : Differentiable ℝ f) (hfK : LipschitzWith K f) (hL : LipschitzWith L₂ (fderiv ℝ f))
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) {lam M₀ : ℝ} (hlam : 0 < lam) (hM₀ : 0 ≤ M₀)
    (hpow : ∀ k : ℕ, ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
      M₀ * Real.exp (-(lam * T)) ^ k) :
    ∃ Θ : (Fin n → ℝ) → ℝ, Θ (xs 0) = 0 ∧
      (∀ ξ ξ', ‖ξ - xs 0‖ ≤ boundaryRadius K L₂ T ‖f (xs 0)‖ (boundaryWeight f xs T) lam M₀ →
        ‖ξ' - xs 0‖ ≤ boundaryRadius K L₂ T ‖f (xs 0)‖ (boundaryWeight f xs T) lam M₀ →
        |Θ ξ - Θ ξ'| ≤ boundaryPhaseGain T (boundaryWeight f xs T) lam M₀ * ‖ξ - ξ'‖) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
        ‖x 0 - xs 0‖ ≤ boundaryRadius K L₂ T ‖f (xs 0)‖ (boundaryWeight f xs T) lam M₀ →
        ∀ t, 0 ≤ t → ‖x t - xs (t + Θ (x 0))‖ ≤
          boundaryGain K L₂ T ‖f (xs 0)‖ (boundaryWeight f xs T) lam M₀ *
            Real.exp (-(lam * t)) * ‖x 0 - xs 0‖ := by
  set p := xs 0 with hp
  set v := f p with hv
  set M := monodromy (variationalMatrix f xs) T 0 with hM
  set w : Fin n → ℝ := (v ⬝ᵥ v)⁻¹ • (v ᵥ* M) with hw
  set W := ∑ i, |w i| with hW
  have hWdef : boundaryWeight f xs T = W := rfl
  rw [hWdef]
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => abs_nonneg _
  set S := sectionMatrix M v with hS
  have hSD : M - vecMulVec v w = S := rfl
  set τ := AndronovWittQuantitative.returnTime T w p with hτ
  set F := poincareMap hfK τ with hF
  set q := Real.exp (-(lam * T)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h1q : 0 < 1 - q := by linarith
  set c₂ := AndronovWittQuantitative.curvature K L₂ T ‖v‖ W with hc₂
  have hc₂0 : 0 ≤ c₂ := by
    rw [hc₂, AndronovWittQuantitative.curvature, AndronovWittQuantitative.growth,
      AndronovWittQuantitative.speed]
    have := K.2; have := L₂.2
    positivity
  set c₃ := c₂ + K * W * Real.exp (K * (3 * T / 2)) with hc₃
  have hc₂₃ : c₂ ≤ c₃ := le_add_of_nonneg_right (by positivity)
  have hc₃0 : 0 ≤ c₃ := hc₂0.trans hc₂₃
  set r := T / (2 * (W + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hWr : W * r ≤ T / 2 := by
    rw [hr, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hstep : ∀ ξ, ‖ξ - p‖ ≤ r → |τ ξ - T| ≤ W * ‖ξ - p‖ ∧
      ‖F ξ - p - S *ᵥ (ξ - p)‖ ≤ c₂ * ‖ξ - p‖ ^ 2 := fun ξ hξ => by
    have h := AndronovWittQuantitative.step_bounds hfd hfK hL hxs hT hper w (W := W) le_rfl
      (ξ := ξ) ((mul_le_mul_of_nonneg_left hξ hW0).trans hWr)
    exact ⟨h.1, by rw [← hSD]; exact h.2.2⟩
  have hFp : F p = p := (Map.hasFDerivAt_of_norm_sub_le_sq hr0 fun ξ hξ => (hstep ξ hξ).2).1
  have hrem : ∀ ξ ξ' s, ‖ξ - p‖ ≤ s → ‖ξ' - p‖ ≤ s → s ≤ r →
      ‖F ξ - F ξ' - S *ᵥ (ξ - ξ')‖ ≤ c₃ * s * ‖ξ - ξ'‖ := fun ξ ξ' s hξ hξ' hs => by
    rw [← hSD]
    exact norm_poincareMap_sub_sub_le hfd hfK hL hxs hT hper w le_rfl hξ hξ'
      ((mul_le_mul_of_nonneg_left hs hW0).trans hWr)
  set δ₁ := boundaryRadius K L₂ T ‖v‖ W lam M₀ with hδ₁
  have hδ₁' : δ₁ = min (r / (2 * M₀ + 1)) (q * (1 - q) / (4 * c₃ * M₀ ^ 2 + 1)) := rfl
  have hδ₁0 : 0 < δ₁ :=
    boundaryRadius_pos K.2 L₂.2 hT (norm_nonneg _) hW0 hlam hM₀
  have hδr : 2 * M₀ * δ₁ ≤ r := by
    have h1 : δ₁ ≤ r / (2 * M₀ + 1) := by rw [hδ₁']; exact min_le_left _ _
    have h2 : (2 * M₀ + 1) * δ₁ ≤ r := by rwa [le_div_iff₀' (by positivity)] at h1
    nlinarith
  have hδc₃ : 4 * c₃ * M₀ ^ 2 * δ₁ ≤ q * (1 - q) := by
    have h1 : δ₁ ≤ q * (1 - q) / (4 * c₃ * M₀ ^ 2 + 1) := by rw [hδ₁']; exact min_le_right _ _
    have h2 : (4 * c₃ * M₀ ^ 2 + 1) * δ₁ ≤ q * (1 - q) := by
      rwa [le_div_iff₀' (by positivity)] at h1
    nlinarith
  have hδc : 4 * c₂ * M₀ ^ 2 * δ₁ ≤ q * (1 - q) := by
    refine le_trans ?_ hδc₃
    have := mul_le_mul_of_nonneg_right hc₂₃ (by positivity : (0 : ℝ) ≤ 4 * M₀ ^ 2 * δ₁)
    nlinarith
  have hdecay : ∀ ξ, ‖ξ - p‖ ≤ δ₁ → ∀ k : ℕ, ‖F^[k] ξ - p‖ ≤ 2 * M₀ * q ^ k * ‖ξ - p‖ :=
    fun ξ hξ k => Map.norm_iterate_sub_le_of_norm_pow_le hc₂0 (fun ξ hξ => (hstep ξ hξ).2) hq0
      hq1 hM₀ hpow hδr hδc hξ k
  have hτL : ∀ ξ, ‖ξ - p‖ ≤ δ₁ → ∀ k : ℕ, |τ (F^[k] ξ) - T| ≤ W * ‖F^[k] ξ - p‖ :=
    fun ξ hξ k => by
      refine (hstep _ ?_).1
      refine (hdecay ξ hξ k).trans (le_trans ?_ hδr)
      have h1 : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have h2 : 2 * M₀ * q ^ k ≤ 2 * M₀ := by nlinarith
      calc 2 * M₀ * q ^ k * ‖ξ - p‖ ≤ 2 * M₀ * ‖ξ - p‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ ≤ 2 * M₀ * δ₁ := mul_le_mul_of_nonneg_left hξ (by positivity)
  -- the phase
  set Θ : (Fin n → ℝ) → ℝ := fun ξ => -∑' j : ℕ, (τ (F^[j] ξ) - T) with hΘ
  have hsum : ∀ ξ, ‖ξ - p‖ ≤ δ₁ → Summable fun j : ℕ => τ (F^[j] ξ) - T := fun ξ hξ =>
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left (W * (2 * M₀ * ‖ξ - p‖)))
      fun j => by
        rw [Real.norm_eq_abs]
        refine (hτL ξ hξ j).trans ?_
        calc W * ‖F^[j] ξ - p‖ ≤ W * (2 * M₀ * q ^ j * ‖ξ - p‖) :=
              mul_le_mul_of_nonneg_left (hdecay ξ hξ j) hW0
          _ = W * (2 * M₀ * ‖ξ - p‖) * q ^ j := by ring
  have hΘp : Θ p = 0 := by
    simp [hΘ, Function.iterate_fixed hFp, hτ, AndronovWittQuantitative.returnTime]
  have hΘL : ∀ ξ ξ', ‖ξ - p‖ ≤ δ₁ → ‖ξ' - p‖ ≤ δ₁ →
      |Θ ξ - Θ ξ'| ≤ boundaryPhaseGain T W lam M₀ * ‖ξ - ξ'‖ := fun ξ ξ' hξ hξ' => by
    have e : Θ ξ - Θ ξ' = ∑' j : ℕ, (τ (F^[j] ξ') - τ (F^[j] ξ)) := by
      rw [show (fun j : ℕ => τ (F^[j] ξ') - τ (F^[j] ξ)) =
        fun j => (τ (F^[j] ξ') - T) - (τ (F^[j] ξ) - T) from funext fun j => by ring]
      rw [(hsum ξ' hξ').tsum_sub (hsum ξ hξ)]; simp only [hΘ]; ring
    rw [e]
    have hg : HasSum (fun j : ℕ => W * (2 * M₀) * ‖ξ - ξ'‖ * q ^ j)
        (W * (2 * M₀) * ‖ξ - ξ'‖ * (1 - q)⁻¹) :=
      (hasSum_geometric_of_lt_one hq0.le hq1).mul_left _
    have h := tsum_of_norm_bounded (f := fun j : ℕ => τ (F^[j] ξ') - τ (F^[j] ξ)) hg
      fun j => by
        rw [Real.norm_eq_abs]
        have hτd : τ (F^[j] ξ') - τ (F^[j] ξ) = w ⬝ᵥ (F^[j] ξ - F^[j] ξ') := by
          simp only [hτ, AndronovWittQuantitative.returnTime, dotProduct_sub]; ring
        rw [hτd]
        refine (AndronovWittQuantitative.abs_dotProduct_le_sum_abs_mul_norm w _).trans ?_
        have hc := norm_iterate_sub_iterate_le_of_norm_pow_le hc₃0 hFp hrem hq0 hq1 hM₀ hpow
          hδr hδc₃ hξ hξ' j
        calc W * ‖F^[j] ξ - F^[j] ξ'‖ ≤ W * (2 * M₀ * q ^ j * ‖ξ - ξ'‖) :=
              mul_le_mul_of_nonneg_left hc hW0
          _ = W * (2 * M₀) * ‖ξ - ξ'‖ * q ^ j := by ring
    rw [Real.norm_eq_abs] at h
    calc _ ≤ _ := h
      _ = boundaryPhaseGain T W lam M₀ * ‖ξ - ξ'‖ := by
          rw [boundaryPhaseGain, ← hq]; field_simp
  refine ⟨Θ, hΘp, hΘL, fun x hx hx0 t ht => ?_⟩
  -- the rate
  set d := ‖x 0 - p‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hsmall : W * (2 * M₀) * d ≤ T / 2 := by
    calc W * (2 * M₀) * d ≤ W * (2 * M₀ * δ₁) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hx0 (by positivity)) hW0
      _ ≤ W * r := mul_le_mul_of_nonneg_left hδr hW0
      _ ≤ T / 2 := hWr
  have hB0 : 0 ≤ AndronovWittQuantitative.speed K T ‖v‖ := by
    rw [AndronovWittQuantitative.speed]; positivity
  obtain ⟨-, hrate⟩ := AndronovWittBoundaryRate.asymptoticPhase_of_samples_rate hfK hxs hT hper
    hB0 (AndronovWittQuantitative.norm_sub_le_speed hfd hfK hxs hT hper) τ hx hlam
    (by positivity : (0 : ℝ) ≤ 2 * M₀) hW0 hd0 hx0 hsmall
    (fun k => by have := hdecay (x 0) hx0 k; rwa [mul_assoc (2 * M₀)] at this ⊢) (hτL (x 0) hx0)
  have e : t + Θ (x 0) = t - ∑' j : ℕ, (τ (F^[j] (x 0)) - T) := by
    simp only [hΘ]; ring
  rw [e]
  exact hrate t ht

/-- **The boundary rate with an explicit Lipschitz phase from every point of the orbit.** Under
the hypotheses of `asymptoticPhase_boundaryRate_explicit`, with `δ = boundaryRadius` and
`C_θ = boundaryPhaseGain`, there is `C ≥ 0` such that from every point `x_*(σ)` of the orbit
there is a phase `Θ_σ`, `Θ_σ(x_*(σ)) = 0`, `C_θ e^{KT}`-Lipschitz on the ball
`‖ξ − x_*(σ)‖ < δ e^{−KT}`, with `‖x(t) − x_*(t + σ + Θ_σ(x(0)))‖ ≤ C e^{−λt} ‖x(0) − x_*(σ)‖`
for every solution `x` on `[0, ∞)` from that ball and all `t ≥ 0` (`uniform_of_section`). -/
@[tmio T, powerlib_foundation] theorem asymptoticPhase_boundaryRate_uniform_explicit
    (hfd : Differentiable ℝ f) (hfK : LipschitzWith K f) (hL : LipschitzWith L₂ (fderiv ℝ f))
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) {lam M₀ : ℝ} (hlam : 0 < lam) (hM₀ : 0 ≤ M₀)
    (hpow : ∀ k : ℕ, ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
      M₀ * Real.exp (-(lam * T)) ^ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, ∃ Θ : (Fin n → ℝ) → ℝ, Θ (xs σ) = 0 ∧
      (∀ ξ ξ', ‖ξ - xs σ‖ <
          boundaryRadius K L₂ T ‖f (xs 0)‖ (boundaryWeight f xs T) lam M₀ / Real.exp (K * T) →
        ‖ξ' - xs σ‖ <
          boundaryRadius K L₂ T ‖f (xs 0)‖ (boundaryWeight f xs T) lam M₀ / Real.exp (K * T) →
        |Θ ξ - Θ ξ'| ≤
          boundaryPhaseGain T (boundaryWeight f xs T) lam M₀ * Real.exp (K * T) * ‖ξ - ξ'‖) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs σ‖ <
          boundaryRadius K L₂ T ‖f (xs 0)‖ (boundaryWeight f xs T) lam M₀ / Real.exp (K * T) →
        ∀ t, 0 ≤ t → ‖x t - xs (t + σ + Θ (x 0))‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs σ‖ := by
  obtain ⟨Θ, hΘp, hΘL, hrate⟩ :=
    asymptoticPhase_boundaryRate_explicit hfd hfK hL hxs hT hper hlam hM₀ hpow
  have hW0 : 0 ≤ boundaryWeight f xs T := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hq1 : Real.exp (-(lam * T)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h1q : 0 < 1 - Real.exp (-(lam * T)) := by linarith
  have hθ0 : 0 ≤ boundaryPhaseGain T (boundaryWeight f xs T) lam M₀ := by
    rw [boundaryPhaseGain]; positivity
  have hC0 : 0 ≤ boundaryGain K L₂ T ‖f (xs 0)‖ (boundaryWeight f xs T) lam M₀ := by
    rw [boundaryGain, AndronovWittQuantitative.speed]; positivity
  exact uniform_of_section hfK hxs hT hper hlam.le
    (boundaryRadius_pos K.2 L₂.2 hT (norm_nonneg _) hW0 hlam hM₀) hC0 hθ0
    ⟨Θ, hΘp, fun ξ ξ' hξ hξ' => hΘL ξ ξ' hξ.le hξ'.le, fun x hx hx0 => hrate x hx hx0.le⟩

/-! ## Fields without a global Lipschitz bound -/

/-- **The localized field has a Lipschitz derivative when `Df` is locally Lipschitz.** For `f`
of class `C¹` with `Df` locally Lipschitz (for instance `f` of class `C²`) the localized field
`f̃ = f ∘ ψ_R` (`LocalField.localField`) has `Df̃(x) = Df(ψ_R(x)) Dψ_R(x)`: `ψ_R` takes values in
the compact ball of radius `max R 1 + 1`, where `Df` is Lipschitz and bounded, and `ψ_R`, `Dψ_R`
are Lipschitz and bounded (smooth with compact support), so `Df̃` is globally Lipschitz. -/
@[tmio T, powerlib_foundation] theorem exists_lipschitzWith_fderiv_localField
    (hf : ContDiff ℝ 1 f) (hDf : LocallyLipschitz (fderiv ℝ f)) (R : ℝ) :
    ∃ L : NNReal, LipschitzWith L (fderiv ℝ (LocalField.localField (fun _ => f) R 0)) := by
  set ψ := LocalField.cutoff (X := Fin n) R with hψ
  set B := Metric.closedBall (0 : Fin n → ℝ) (max R 1 + 1) with hB
  have hψB : ∀ x, ψ x ∈ B := fun x => by
    rw [hB, Metric.mem_closedBall, dist_zero_right]; exact LocalField.norm_cutoff_le R x
  have hBc : IsCompact B := isCompact_closedBall _ _
  obtain ⟨L₁, hL₁⟩ := (hDf.locallyLipschitzOn (s := B)).exists_lipschitzOnWith_of_compact hBc
  obtain ⟨M₁, hM₁⟩ := hBc.exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨M₃, hM₃⟩ := LocalField.exists_bound_fderiv_cutoff (X := Fin n) R
  have hcs : HasCompactSupport ψ := (LocalField.bump (X := Fin n) R).hasCompactSupport.smul_right
  obtain ⟨Lψ, hLψ⟩ :=
    (LocalField.contDiff_cutoff (X := Fin n) R 1).lipschitzWith_of_hasCompactSupport hcs one_ne_zero
  obtain ⟨L₃, hL₃⟩ := ((LocalField.contDiff_cutoff (X := Fin n) R 2).fderiv_right
    (m := 1) (by norm_num)).lipschitzWith_of_hasCompactSupport (hcs.fderiv ℝ) one_ne_zero
  have hGd : ∀ (t : ℝ) x, DifferentiableAt ℝ ((fun _ : ℝ => f) t) x :=
    fun _ x => (hf.differentiable one_ne_zero) x
  have hD := LocalField.fderiv_localField hGd R 0
  set c := L₁ * Lψ * max M₃ 0 + max M₁ 0 * L₃ with hc
  refine ⟨c.toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, hD, hD, Real.coe_toNNReal _ (by positivity)]
  set A := fderiv ℝ f (ψ x)
  set A' := fderiv ℝ f (ψ y)
  set D := fderiv ℝ ψ x
  set D' := fderiv ℝ ψ y
  have e : A.comp D - A'.comp D' = (A - A').comp D + A'.comp (D - D') := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
  have hA : ‖A - A'‖ ≤ L₁ * Lψ * dist x y := by
    rw [← dist_eq_norm, mul_assoc]
    refine (hL₁.dist_le_mul _ (hψB x) _ (hψB y)).trans ?_
    exact mul_le_mul_of_nonneg_left (hLψ.dist_le_mul x y) L₁.2
  have hD' : ‖D - D'‖ ≤ L₃ * dist x y := by rw [← dist_eq_norm]; exact hL₃.dist_le_mul x y
  have hAn : ‖A'‖ ≤ max M₁ 0 := (hM₁ _ (hψB y)).trans (le_max_left _ _)
  have hDn : ‖D‖ ≤ max M₃ 0 := (hM₃ x).trans (le_max_left _ _)
  rw [e]
  calc ‖(A - A').comp D + A'.comp (D - D')‖ ≤ ‖A - A'‖ * ‖D‖ + ‖A'‖ * ‖D - D'‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _))
    _ ≤ L₁ * Lψ * dist x y * max M₃ 0 + max M₁ 0 * (L₃ * dist x y) := by
        gcongr
    _ = c * dist x y := by rw [hc]; ring

/-- **Localization of a uniform asymptotic phase.** Let `f` be of class `C¹` (no global
Lipschitz bound) and `f̃` a globally Lipschitz field equal to `f` on the ball `‖y‖ ≤ R`, which
contains every point within distance `1` of the orbit `x_*(ℝ)`. If the solutions of `f̃` have the
uniform asymptotic phase at a rate `λ ≥ 0` (as `asymptoticPhase_boundaryRate` concludes, constants
`δ, C, L`), then every point within `δ' = min(δ, 1/(C + 1))` of the orbit starts a solution of `f`
on `[0, ∞)`, and the solutions of `f` have the same uniform asymptotic phase with the constants
`δ', C, L`: a solution of `f̃` from there stays within distance `C δ' < 1` of the orbit, where
`f̃ = f`, and by uniqueness every solution of `f` from there is the solution of `f̃`. -/
@[tmio T, powerlib_foundation] theorem uniform_of_localField (hf : ContDiff ℝ 1 f)
    {xs : ℝ → Fin n → ℝ} {fl : (Fin n → ℝ) → Fin n → ℝ} {K' : NNReal} (hflK : LipschitzWith K' fl)
    {R : ℝ} (hR1 : ∀ (y : Fin n → ℝ) σ, ‖y - xs σ‖ ≤ 1 → ‖y‖ ≤ R)
    (hflf : ∀ y : Fin n → ℝ, ‖y‖ ≤ R → fl y = f y) {lam : ℝ} (hlam : 0 ≤ lam)
    (huni : ∃ δ C L : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ L ∧ ∀ σ : ℝ, ∃ Θ : (Fin n → ℝ) → ℝ, Θ (xs σ) = 0 ∧
      (∀ ξ ξ', ‖ξ - xs σ‖ < δ → ‖ξ' - xs σ‖ < δ → |Θ ξ - Θ ξ'| ≤ L * ‖ξ - ξ'‖) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => fl) (Ici 0) → ‖x 0 - xs σ‖ < δ →
        ∀ t, 0 ≤ t → ‖x t - xs (t + σ + Θ (x 0))‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs σ‖) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ ξ : Fin n → ℝ, Metric.infDist ξ (range xs) < δ →
      ∃ x : ℝ → Fin n → ℝ, x 0 = ξ ∧ IsIntegralCurveOn x (fun _ => f) (Ici 0)) ∧
    ∃ δ C L : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ L ∧ ∀ σ : ℝ, ∃ Θ : (Fin n → ℝ) → ℝ, Θ (xs σ) = 0 ∧
      (∀ ξ ξ', ‖ξ - xs σ‖ < δ → ‖ξ' - xs σ‖ < δ → |Θ ξ - Θ ξ'| ≤ L * ‖ξ - ξ'‖) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs σ‖ < δ →
        ∀ t, 0 ≤ t → ‖x t - xs (t + σ + Θ (x 0))‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs σ‖ := by
  obtain ⟨δ, C, L, hδ, hC, hL0, hph⟩ := huni
  have hGd : ∀ (t : ℝ) x, DifferentiableAt ℝ ((fun _ : ℝ => f) t) x :=
    fun _ x => (hf.differentiable one_ne_zero) x
  have hD : Continuous fun q : ℝ × (Fin n → ℝ) => fderiv ℝ ((fun _ : ℝ => f) q.1) q.2 :=
    (hf.continuous_fderiv one_ne_zero).comp continuous_snd
  have hGc : Continuous (uncurry fun _ : ℝ => fl) := hflK.continuous.comp continuous_snd
  set δ' := min δ (1 / (C + 1)) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by positivity)
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hδC : C * δ' < 1 := by
    calc C * δ' ≤ C * (1 / (C + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  -- a solution of `f̃` from near the orbit stays in the ball where `f̃ = f`
  have hstay : ∀ (σ : ℝ) (y : ℝ → Fin n → ℝ), IsIntegralCurveOn y (fun _ => fl) (Ici 0) →
      ‖y 0 - xs σ‖ < δ' → ∀ t, 0 ≤ t → ‖y t‖ ≤ R := fun σ y hy hy0 t ht => by
    obtain ⟨Θ, -, -, hΘ⟩ := hph σ
    refine hR1 _ (t + σ + Θ (y 0)) ((hΘ y hy (hy0.trans_le hδ'δ) t ht).trans ?_)
    have he : Real.exp (-(lam * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc C * Real.exp (-(lam * t)) * ‖y 0 - xs σ‖ ≤ C * 1 * δ' := by gcongr
      _ ≤ 1 := by linarith
  have hfsol : ∀ y : ℝ → Fin n → ℝ, IsIntegralCurveOn y (fun _ => fl) (Ici 0) →
      (∀ t, 0 ≤ t → ‖y t‖ ≤ R) → IsIntegralCurveOn y (fun _ => f) (Ici 0) :=
    fun y hy hR t ht => by
      have h : HasDerivWithinAt y (fl (y t)) (Ici 0) t := hy t ht
      show HasDerivWithinAt y (f (y t)) (Ici 0) t
      rwa [hflf _ (hR t ht)] at h
  set fw : (Fin n → ℝ) → ℝ → Fin n → ℝ := fun ξ =>
    flow (G := fun _ => fl) hGc (fun _ => hflK) 0 ξ with hfw
  have hfwI : ∀ ξ, IsIntegralCurveOn (fw ξ) (fun _ => fl) (Ici 0) :=
    fun ξ => flow_solution hGc (fun _ => hflK) 0 ξ
  have hfw0 : ∀ ξ, fw ξ 0 = ξ := fun ξ => flow_start hGc (fun _ => hflK) 0 ξ
  -- every solution of `f` from near `x_*(σ)` is a solution of `f̃`
  have hsol : ∀ (σ : ℝ) (x : ℝ → Fin n → ℝ), IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      ‖x 0 - xs σ‖ < δ' → IsIntegralCurveOn x (fun _ => fl) (Ici 0) := fun σ x hx hx0 => by
    have hyR := hstay σ (fw (x 0)) (hfwI _) (by rw [hfw0]; exact hx0)
    have hyf := hfsol _ (hfwI _) hyR
    have hxy : ∀ t, 0 ≤ t → x t = fw (x 0) t := fun t ht =>
      LocalField.eqOn_of_isIntegralCurveOn_Icc_of_fderiv hGd hD (hx.mono Icc_subset_Ici_self)
        (hyf.mono Icc_subset_Ici_self) (hfw0 _).symm ⟨ht, le_rfl⟩
    intro t ht
    have h : HasDerivWithinAt x (f (x t)) (Ici 0) t := hx t ht
    show HasDerivWithinAt x (fl (x t)) (Ici 0) t
    rwa [hflf (x t) (by rw [hxy t ht]; exact hyR t ht)]
  refine ⟨⟨δ', hδ'0, fun ξ hξ => ?_⟩, ⟨δ', C, L, hδ'0, hC, hL0, fun σ => ?_⟩⟩
  · obtain ⟨_, ⟨σ, rfl⟩, hσ⟩ := (Metric.infDist_lt_iff (range_nonempty xs)).1 hξ
    rw [dist_eq_norm] at hσ
    exact ⟨fw ξ, hfw0 ξ, hfsol _ (hfwI ξ) (hstay σ _ (hfwI ξ) (by rw [hfw0]; exact hσ))⟩
  · obtain ⟨Θ, hΘ0, hΘL, hΘ⟩ := hph σ
    exact ⟨Θ, hΘ0, fun ξ ξ' hξ hξ' => hΘL ξ ξ' (hξ.trans_le hδ'δ) (hξ'.trans_le hδ'δ),
      fun x hx hx0 t ht => hΘ x (hsol σ x hx hx0) (hx0.trans_le hδ'δ) t ht⟩

/-- **Localization of orbital decay.** Let `f̃` be a globally Lipschitz field equal to `f` on
the ball `‖y‖ ≤ R`, which contains every point within distance `1` of the orbit, and `λ ≥ 0`. If
every point of the ball `‖ξ − x_*(0)‖ < δ` starts a solution of `f` on `[0, ∞)` and these
solutions satisfy `dist(x(t), x_*(ℝ)) ≤ C e^{−λt} ‖x(0) − x_*(0)‖`, then the solutions of `f̃`
from the ball of radius `δ' = min(δ, 1/(|C| + 1))` satisfy the same bound (each is the solution
of `f` from its initial point, which stays within distance `1` of the orbit, where `f̃ = f`). -/
@[tmio T, powerlib_foundation] theorem decay_localField {xs : ℝ → Fin n → ℝ}
    {fl : (Fin n → ℝ) → Fin n → ℝ} {K' : NNReal} (hflK : LipschitzWith K' fl)
    {R : ℝ} (hR1 : ∀ (y : Fin n → ℝ) σ, ‖y - xs σ‖ ≤ 1 → ‖y‖ ≤ R)
    (hflf : ∀ y : Fin n → ℝ, ‖y‖ ≤ R → fl y = f y) {lam δ C : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ)
    (hex : ∀ ξ : Fin n → ℝ, ‖ξ - xs 0‖ < δ →
      ∃ x : ℝ → Fin n → ℝ, x 0 = ξ ∧ IsIntegralCurveOn x (fun _ => f) (Ici 0))
    (hdec : ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      ‖x 0 - xs 0‖ < δ → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range xs) ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => fl) (Ici 0) →
      ‖x 0 - xs 0‖ < δ' → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range xs) ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖ := by
  set δ' := min δ (1 / (|C| + 1)) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by positivity)
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hδC : |C| * δ' < 1 := by
    calc |C| * δ' ≤ |C| * (1 / (|C| + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C)
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  refine ⟨δ', hδ'0, fun y hy hy0 t ht => ?_⟩
  obtain ⟨x, hx0, hx⟩ := hex (y 0) (hy0.trans_le hδ'δ)
  have hx0' : ‖x 0 - xs 0‖ < δ' := by rw [hx0]; exact hy0
  -- the solution of `f` stays within distance `1` of the orbit, where `f̃ = f`
  have hR : ∀ s, 0 ≤ s → ‖x s‖ ≤ R := fun s hs => by
    have h1 := hdec x hx (hx0'.trans_le hδ'δ) s hs
    have he : Real.exp (-(lam * s)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 : C * Real.exp (-(lam * s)) * ‖x 0 - xs 0‖ < 1 := by
      calc C * Real.exp (-(lam * s)) * ‖x 0 - xs 0‖ ≤ |C| * 1 * δ' := by
            refine mul_le_mul (mul_le_mul (le_abs_self C) he (Real.exp_pos _).le (abs_nonneg C))
              hx0'.le (norm_nonneg _) (by positivity)
        _ < 1 := by linarith
    obtain ⟨_, ⟨σ, rfl⟩, hσ⟩ := (Metric.infDist_lt_iff (range_nonempty xs)).1 (h1.trans_lt h2)
    rw [dist_eq_norm] at hσ
    exact hR1 _ σ hσ.le
  have hxl : IsIntegralCurveOn x (fun _ => fl) (Ici 0) := fun s hs => by
    have h : HasDerivWithinAt x (f (x s)) (Ici 0) s := hx s hs
    show HasDerivWithinAt x (fl (x s)) (Ici 0) s
    rwa [hflf _ (hR s hs)]
  have hxy : x t = y t :=
    eqOn_of_isIntegralCurveOn_Icc (fun _ => hflK) (hxl.mono Icc_subset_Ici_self)
      (hy.mono Icc_subset_Ici_self) hx0 ⟨ht, le_rfl⟩
  rw [← hxy, ← hx0]
  exact hdec x hx (hx0'.trans_le hδ'δ) t ht

/-! ## Every rate below `−log ρ/T` without a global Lipschitz bound -/

/-- **The Andronov–Witt theorem at the optimal rate for a `C¹` field without a global Lipschitz
bound.** Let `x_*` be a nonconstant `T`-periodic orbit of `ẋ = f(x)`, `f` of class `C¹`, whose
trivial multiplier `1` is simple and whose other multipliers have modulus `< e^{−λT}`, `λ > 0`.
Then every point within `δ` of the orbit starts a solution on `[0, ∞)`, the solutions have the
asymptotic phase at the rate `λ`, Lipschitz and uniform from every point `x_*(σ)` (the conclusion
of `AndronovWittRate.asymptoticPhase_rate`), and the orbit attracts at the rate `λ` in orbital
distance. -/
@[tmio T, powerlib_foundation] theorem andronov_witt_rate_local (hf : ContDiff ℝ 1 f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    (h1 : (monodromy (variationalMatrix f xs) T 0).charpoly.rootMultiplicity 1 = 1)
    (hμ : ∀ μ ∈ spectrum ℂ ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ)),
      μ ≠ 1 → ‖μ‖ < Real.exp (-(lam * T))) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ ξ : Fin n → ℝ, Metric.infDist ξ (range xs) < δ →
      ∃ x : ℝ → Fin n → ℝ, x 0 = ξ ∧ IsIntegralCurveOn x (fun _ => f) (Ici 0)) ∧
    (∃ δ C L : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ L ∧ ∀ σ : ℝ, ∃ Θ : (Fin n → ℝ) → ℝ, Θ (xs σ) = 0 ∧
      (∀ ξ ξ', ‖ξ - xs σ‖ < δ → ‖ξ' - xs σ‖ < δ → |Θ ξ - Θ ξ'| ≤ L * ‖ξ - ξ'‖) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs σ‖ < δ →
        ∀ t, 0 ≤ t → ‖x t - xs (t + σ + Θ (x 0))‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs σ‖) ∧
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : ℝ → Fin n → ℝ,
      IsIntegralCurveOn x (fun _ => f) (Ici 0) → Metric.infDist (x 0) (range xs) < δ →
      ∀ t, 0 ≤ t → Metric.infDist (x t) (range xs) ≤
        C * Real.exp (-(lam * t)) * Metric.infDist (x 0) (range xs) := by
  obtain ⟨R, K', hflK, hR1, hflf, hxsl, hvar⟩ := AndronovWitt.orbit_localField hf hxs hT hper
  set fl := LocalField.localField (fun _ => f) R 0 with hfl
  have hfl1 : ContDiff ℝ 1 fl := LocalField.contDiff_localField (G := fun _ => f) hf
  have hfp : fl (xs 0) = f (xs 0) := hflf _ (hR1 _ 0 (by simp))
  have hnel : fl (xs 0) ≠ 0 := by rwa [hfp]
  have hρ : ∀ μ ∈ spectrum ℂ ((sectionMatrix (monodromy (variationalMatrix fl xs) T 0)
      (fl (xs 0))).map (algebraMap ℝ ℂ)), ‖μ‖ < Real.exp (-(lam * T)) := by
    rw [hvar, hfp]
    exact AndronovWittRate.spectrum_sectionMatrix_lt hf hxs hT hper hne (Real.exp_pos _) h1 hμ
  obtain ⟨hex, hun⟩ := uniform_of_localField hf hflK hR1 hflf hlam.le
    (AndronovWittRate.asymptoticPhase_rate hfl1 hflK hxsl hT hper hnel hlam hρ)
  exact ⟨hex, hun, infDist_of_uniform hun⟩

/-- **The Andronov–Witt theorem for a `C¹` field without a global Lipschitz bound.** If the
trivial multiplier `1` of a nonconstant `T`-periodic orbit of `ẋ = f(x)` (`f` of class `C¹`) is
simple and every other multiplier lies strictly inside the unit circle, there are `δ > 0`,
`C ≥ 0`, `λ > 0` such that every point within `δ` of the orbit starts a solution on `[0, ∞)`,
every solution starting within `δ` of `x_*(σ)` has an asymptotic phase `θ`,
`|θ| ≤ C ‖x(0) − x_*(σ)‖`, with `‖x(t) − x_*(t + σ + θ)‖ ≤ C e^{−λt} ‖x(0) − x_*(σ)‖`, and every
solution starting within `δ` of the orbit satisfies
`dist(x(t), x_*(ℝ)) ≤ C e^{−λt} dist(x(0), x_*(ℝ))`. `andronov_witt_rate_local` at a rate `λ`
below the nontrivial multipliers (`AndronovWittRate.exists_rate_of_multipliers`). -/
@[tmio T, powerlib_foundation] theorem andronov_witt_local (hf : ContDiff ℝ 1 f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0)
    (h1 : (monodromy (variationalMatrix f xs) T 0).charpoly.rootMultiplicity 1 = 1)
    (hμ : ∀ μ ∈ spectrum ℂ ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ)),
      μ ≠ 1 → ‖μ‖ < 1) :
    ∃ δ C lam : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < lam ∧
      (∀ ξ : Fin n → ℝ, Metric.infDist ξ (range xs) < δ →
        ∃ x : ℝ → Fin n → ℝ, x 0 = ξ ∧ IsIntegralCurveOn x (fun _ => f) (Ici 0)) ∧
      (∀ (σ : ℝ) (x : ℝ → Fin n → ℝ), IsIntegralCurveOn x (fun _ => f) (Ici 0) →
        ‖x 0 - xs σ‖ < δ → ∃ θ : ℝ, |θ| ≤ C * ‖x 0 - xs σ‖ ∧
          ∀ t, 0 ≤ t → ‖x t - xs (t + σ + θ)‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs σ‖) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
        Metric.infDist (x 0) (range xs) < δ → ∀ t, 0 ≤ t → Metric.infDist (x t) (range xs) ≤
          C * Real.exp (-(lam * t)) * Metric.infDist (x 0) (range xs) := by
  obtain ⟨lam, hlam, hμ'⟩ := AndronovWittRate.exists_rate_of_multipliers hT hμ
  obtain ⟨⟨δ₁, hδ₁, hex⟩, ⟨δ₂, C₂, L₂, hδ₂, hC₂, hL₂, hph⟩, δ₃, C₃, hδ₃, hC₃, hd⟩ :=
    andronov_witt_rate_local hf hxs hT hper hne hlam h1 hμ'
  set δ := min δ₁ (min δ₂ δ₃) with hδ
  set C := max (max C₂ L₂) C₃ with hC
  have hδ1 : δ ≤ δ₁ := min_le_left _ _
  have hδ2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, C, lam, lt_min hδ₁ (lt_min hδ₂ hδ₃), le_max_of_le_right hC₃, hlam,
    fun ξ hξ => hex ξ (hξ.trans_le hδ1), fun σ x hx hx0 => ?_, fun x hx hx0 t ht => ?_⟩
  · obtain ⟨Θ, hΘ0, hΘL, hΘ⟩ := hph σ
    have hx0' := hx0.trans_le hδ2
    refine ⟨Θ (x 0), ?_, fun t ht => (hΘ x hx hx0' t ht).trans ?_⟩
    · have h := hΘL (x 0) (xs σ) hx0' (by simpa using hδ₂)
      rw [hΘ0, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _))
    · gcongr
      exact (le_max_left _ _).trans (le_max_left _ _)
  · refine (hd x hx (hx0.trans_le hδ3) t ht).trans ?_
    gcongr
    · exact Metric.infDist_nonneg
    · exact le_max_right _ _

/-! ## The boundary rate without a global Lipschitz bound -/

/-- **Sufficiency at the boundary rate without a global Lipschitz bound.** Let `x_*` be a
`T`-periodic solution of `ẋ = f(x)`, `f` of class `C¹` with locally Lipschitz derivative (for
instance `f` of class `C²`), and let the Poincaré Jacobian
satisfy `‖DΠ(p)ᵏ‖ ≤ M₀ e^{−λkT}`, `λ > 0`. Then every point within `δ` of the orbit starts a
solution on `[0, ∞)`, the solutions have the asymptotic phase at the rate `λ`, Lipschitz and
uniform from every point `x_*(σ)`, and the orbit attracts at the rate `λ` in orbital distance. -/
@[tmio T, powerlib_foundation] theorem asymptoticPhase_boundaryRate_local (hf : ContDiff ℝ 1 f)
    (hDf : LocallyLipschitz (fderiv ℝ f)) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) {lam M₀ : ℝ} (hlam : 0 < lam)
    (hpow : ∀ k : ℕ, ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
      M₀ * Real.exp (-(lam * T)) ^ k) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ ξ : Fin n → ℝ, Metric.infDist ξ (range xs) < δ →
      ∃ x : ℝ → Fin n → ℝ, x 0 = ξ ∧ IsIntegralCurveOn x (fun _ => f) (Ici 0)) ∧
    (∃ δ C L : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ L ∧ ∀ σ : ℝ, ∃ Θ : (Fin n → ℝ) → ℝ, Θ (xs σ) = 0 ∧
      (∀ ξ ξ', ‖ξ - xs σ‖ < δ → ‖ξ' - xs σ‖ < δ → |Θ ξ - Θ ξ'| ≤ L * ‖ξ - ξ'‖) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs σ‖ < δ →
        ∀ t, 0 ≤ t → ‖x t - xs (t + σ + Θ (x 0))‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs σ‖) ∧
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : ℝ → Fin n → ℝ,
      IsIntegralCurveOn x (fun _ => f) (Ici 0) → Metric.infDist (x 0) (range xs) < δ →
      ∀ t, 0 ≤ t → Metric.infDist (x t) (range xs) ≤
        C * Real.exp (-(lam * t)) * Metric.infDist (x 0) (range xs) := by
  obtain ⟨R, K', hflK, hR1, hflf, hxsl, hvar⟩ := AndronovWitt.orbit_localField hf hxs hT hper
  set fl := LocalField.localField (fun _ => f) R 0 with hfl
  have hfl1 : ContDiff ℝ 1 fl := LocalField.contDiff_localField (G := fun _ => f) hf
  obtain ⟨L₂', hL₂'⟩ := exists_lipschitzWith_fderiv_localField hf hDf R
  have hfp : fl (xs 0) = f (xs 0) := hflf _ (hR1 _ 0 (by simp))
  have hpow' : ∀ k : ℕ,
      ‖(sectionMatrix (monodromy (variationalMatrix fl xs) T 0) (fl (xs 0))) ^ k‖ ≤
        M₀ * Real.exp (-(lam * T)) ^ k := by
    rw [hvar, hfp]; exact hpow
  obtain ⟨hex, hun⟩ := uniform_of_localField hf hflK hR1 hflf hlam.le
    (asymptoticPhase_boundaryRate (hfl1.differentiable one_ne_zero) hflK hL₂' hxsl hT hper hlam
      hpow')
  exact ⟨hex, hun, infDist_of_uniform hun⟩

/-- **Necessity at the boundary rate for a `C¹` field without a global Lipschitz bound.** Let
`x_*` be a nonconstant `T`-periodic orbit of `ẋ = f(x)`, `f` of class `C¹`, `λ ≥ 0`. If every point
of the ball `‖ξ − x_*(0)‖ < δ` starts a solution on `[0, ∞)` and these solutions satisfy
`dist(x(t), x_*(ℝ)) ≤ C e^{−λt} ‖x(0) − x_*(0)‖`, then `‖DΠ(p)ᵏ‖ ≤ M₀ e^{−λkT}` for some `M₀`
and all `k`. -/
@[tmio T, powerlib_foundation] theorem norm_sectionMatrix_pow_le_of_decay_local
    (hf : ContDiff ℝ 1 f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ}
    (hT : 0 < T) (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {lam δ C : ℝ} (hlam : 0 ≤ lam)
    (hδ : 0 < δ)
    (hex : ∀ ξ : Fin n → ℝ, ‖ξ - xs 0‖ < δ →
      ∃ x : ℝ → Fin n → ℝ, x 0 = ξ ∧ IsIntegralCurveOn x (fun _ => f) (Ici 0))
    (hdec : ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      ‖x 0 - xs 0‖ < δ → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range xs) ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) :
    ∃ M₀ : ℝ, ∀ k : ℕ,
      ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
        M₀ * Real.exp (-(lam * T)) ^ k := by
  obtain ⟨R, K', hflK, hR1, hflf, hxsl, hvar⟩ := AndronovWitt.orbit_localField hf hxs hT hper
  set fl := LocalField.localField (fun _ => f) R 0 with hfl
  have hfl1 : ContDiff ℝ 1 fl := LocalField.contDiff_localField (G := fun _ => f) hf
  have hfp : fl (xs 0) = f (xs 0) := hflf _ (hR1 _ 0 (by simp))
  have hnel : fl (xs 0) ≠ 0 := by rwa [hfp]
  obtain ⟨δ', hδ', hdec'⟩ := decay_localField hflK hR1 hflf hlam hδ hex hdec
  have h := fun k => AndronovWittBoundaryRate.norm_sectionMatrix_pow_le_of_decay hfl1 hflK hxsl hT
    hper hnel hδ' hdec' k
  rw [hvar, hfp] at h
  exact ⟨_, h⟩

/-- **Localization of orbital decay on finite intervals.** Let `f̃` be a globally Lipschitz field
equal to `f` on the ball `‖y‖ ≤ R`, which contains every point within distance `1` of the orbit,
and `λ ≥ 0`. If every solution `x` of `f` on an interval `[0, τ]` with `‖x(0) − x_*(0)‖ < δ`
satisfies `dist(x(t), x_*(ℝ)) ≤ C e^{−λt} ‖x(0) − x_*(0)‖` on `[0, τ]`, then every solution `y`
of `f̃` on `[0, ∞)` from the ball of radius `δ' = min(δ, 1/(|C| + 1))` stays in the ball
`‖y‖ ≤ R` and satisfies the same bound for all `t ≥ 0`. Proof: at the first time `τ` with
`dist(y(τ), x_*(ℝ)) ≥ 1`, `y` solves `f` on `[0, t]` for every `t < τ`, so the distance is
`≤ |C| δ' < 1` there and, by continuity, at `τ`. -/
@[tmio T, powerlib_foundation] theorem decay_localField_Icc {xs : ℝ → Fin n → ℝ}
    {fl : (Fin n → ℝ) → Fin n → ℝ} {R : ℝ} (hR1 : ∀ (y : Fin n → ℝ) σ, ‖y - xs σ‖ ≤ 1 → ‖y‖ ≤ R)
    (hflf : ∀ y : Fin n → ℝ, ‖y‖ ≤ R → fl y = f y) {lam δ C : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ)
    (hdec : ∀ τ : ℝ, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Icc 0 τ) →
      ‖x 0 - xs 0‖ < δ → ∀ t ∈ Icc 0 τ,
        Metric.infDist (x t) (range xs) ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ y : ℝ → Fin n → ℝ, IsIntegralCurveOn y (fun _ => fl) (Ici 0) →
      ‖y 0 - xs 0‖ < δ' → (∀ t, 0 ≤ t → ‖y t‖ ≤ R) ∧ ∀ t, 0 ≤ t →
        Metric.infDist (y t) (range xs) ≤ C * Real.exp (-(lam * t)) * ‖y 0 - xs 0‖ := by
  set δ' := min δ (1 / (|C| + 1)) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by positivity)
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hδ'1 : δ' ≤ 1 := (min_le_right _ _).trans
    (by rw [div_le_one (by positivity)]; linarith [abs_nonneg C])
  have hδC : |C| * δ' < 1 := by
    calc |C| * δ' ≤ |C| * (1 / (|C| + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C)
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  refine ⟨δ', hδ'0, fun y hy hy0 => ?_⟩
  set S := range xs with hS
  set g : ℝ → ℝ := fun t => Metric.infDist (y t) S with hg
  have hyc : ContinuousOn y (Ici 0) := fun t ht => (hy t ht).continuousWithinAt
  have hgc : ContinuousOn g (Ici 0) :=
    (Metric.continuous_infDist_pt S).comp_continuousOn hyc
  -- a point closer than `1` to the orbit lies in the ball where `f̃ = f`
  have hball : ∀ t, g t < 1 → ‖y t‖ ≤ R := fun t ht => by
    obtain ⟨_, ⟨σ, rfl⟩, hσ⟩ := (Metric.infDist_lt_iff (range_nonempty xs)).1 ht
    rw [dist_eq_norm] at hσ
    exact hR1 _ σ hσ.le
  -- on an interval where `y` stays in that ball it solves `f`
  have hsol : ∀ τ, (∀ u ∈ Icc 0 τ, ‖y u‖ ≤ R) → IsIntegralCurveOn y (fun _ => f) (Icc 0 τ) :=
    fun τ hR u hu => by
      have h : HasDerivWithinAt y (fl (y u)) (Ici 0) u := hy u hu.1
      rw [hflf _ (hR u hu)] at h
      exact h.mono Icc_subset_Ici_self
  have hbound : ∀ t, 0 ≤ t → C * Real.exp (-(lam * t)) * ‖y 0 - xs 0‖ ≤ |C| * δ' := fun t ht => by
    have he : Real.exp (-(lam * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc C * Real.exp (-(lam * t)) * ‖y 0 - xs 0‖ ≤ |C| * 1 * δ' :=
          mul_le_mul (mul_le_mul (le_abs_self C) he (Real.exp_pos _).le (abs_nonneg C))
            hy0.le (norm_nonneg _) (by positivity)
      _ = |C| * δ' := by ring
  -- `y` stays closer than `1` to the orbit
  have hlt : ∀ t, 0 ≤ t → g t < 1 := by
    by_contra hcon
    push Not at hcon
    set E := Ici (0 : ℝ) ∩ g ⁻¹' Ici 1 with hE
    have hEc : IsClosed E := hgc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    have hEne : E.Nonempty := by
      obtain ⟨t, ht, h1⟩ := hcon
      exact ⟨t, ht, h1⟩
    have hEb : BddBelow E := ⟨0, fun t ht => ht.1⟩
    set τ := sInf E with hτ
    have hτE : τ ∈ E := hEc.csInf_mem hEne hEb
    have hg0 : g 0 < 1 := by
      calc g 0 ≤ dist (y 0) (xs 0) := Metric.infDist_le_dist_of_mem (mem_range_self _)
        _ = ‖y 0 - xs 0‖ := dist_eq_norm _ _
        _ < 1 := hy0.trans_le hδ'1
    have hτ0 : 0 < τ := lt_of_le_of_ne hτE.1 fun h => by
      have h1 : 1 ≤ g τ := hτE.2
      rw [← h] at h1
      linarith
    have hbelow : ∀ u ∈ Ico 0 τ, g u < 1 := fun u hu => by
      by_contra h
      exact not_le.2 hu.2 (csInf_le hEb ⟨hu.1, not_lt.1 h⟩)
    have hleC : ∀ u ∈ Ico 0 τ, g u ≤ |C| * δ' := fun u hu => by
      have hR : ∀ v ∈ Icc 0 u, ‖y v‖ ≤ R := fun v hv =>
        hball v (hbelow v ⟨hv.1, hv.2.trans_lt hu.2⟩)
      exact (hdec u y (hsol u hR) (hy0.trans_le hδ'δ) u ⟨hu.1, le_rfl⟩).trans (hbound u hu.1)
    have hcl : Icc 0 τ ⊆ Icc 0 τ ∩ g ⁻¹' Iic (|C| * δ') := by
      intro u hu
      rw [← closure_Ico hτ0.ne] at hu
      have hsub : Ico 0 τ ⊆ Icc 0 τ ∩ g ⁻¹' Iic (|C| * δ') :=
        fun u hu => ⟨Ico_subset_Icc_self hu, hleC u hu⟩
      exact closure_minimal hsub ((hgc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic) hu
    have h1 : g τ ≤ |C| * δ' := (hcl ⟨hτ0.le, le_rfl⟩).2
    have h2 : 1 ≤ g τ := hτE.2
    linarith
  have hR : ∀ t, 0 ≤ t → ‖y t‖ ≤ R := fun t ht => hball t (hlt t ht)
  exact ⟨hR, fun t ht => hdec t y (hsol t fun u hu => hR u hu.1) (hy0.trans_le hδ'δ) t
    ⟨ht, le_rfl⟩⟩

/-- **Necessity at the boundary rate without assuming existence.** Let `x_*` be a nonconstant
`T`-periodic orbit of `ẋ = f(x)`, `f` of class `C¹`, `λ ≥ 0`. If every solution `x` on an interval
`[0, τ]` with `‖x(0) − x_*(0)‖ < δ` satisfies `dist(x(t), x_*(ℝ)) ≤ C e^{−λt} ‖x(0) − x_*(0)‖` on
`[0, τ]` (no solution is assumed to exist on `[0, ∞)`), then every point of a ball about `x_*(0)`
starts a solution on `[0, ∞)` and `‖DΠ(p)ᵏ‖ ≤ M₀ e^{−λkT}` for some `M₀` and all `k`. The decay
cannot be asked of the solutions on `[0, ∞)` only: `theorem/Periodic/BoundaryRateBlowUp.lean`
(`BoundaryRateBlowUp.not_necessity_without_existence`). -/
@[tmio T, powerlib_foundation] theorem norm_sectionMatrix_pow_le_of_decay_Icc
    (hf : ContDiff ℝ 1 f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ}
    (hT : 0 < T) (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {lam δ C : ℝ} (hlam : 0 ≤ lam)
    (hδ : 0 < δ)
    (hdec : ∀ τ : ℝ, ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Icc 0 τ) →
      ‖x 0 - xs 0‖ < δ → ∀ t ∈ Icc 0 τ,
        Metric.infDist (x t) (range xs) ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) :
    (∃ δ' : ℝ, 0 < δ' ∧ ∀ ξ : Fin n → ℝ, ‖ξ - xs 0‖ < δ' →
      ∃ x : ℝ → Fin n → ℝ, x 0 = ξ ∧ IsIntegralCurveOn x (fun _ => f) (Ici 0)) ∧
    ∃ M₀ : ℝ, ∀ k : ℕ,
      ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
        M₀ * Real.exp (-(lam * T)) ^ k := by
  obtain ⟨R, K', hflK, hR1, hflf, hxsl, hvar⟩ := AndronovWitt.orbit_localField hf hxs hT hper
  set fl := LocalField.localField (fun _ => f) R 0 with hfl
  have hfl1 : ContDiff ℝ 1 fl := LocalField.contDiff_localField (G := fun _ => f) hf
  have hfp : fl (xs 0) = f (xs 0) := hflf _ (hR1 _ 0 (by simp))
  have hnel : fl (xs 0) ≠ 0 := by rwa [hfp]
  obtain ⟨δ', hδ', hloc⟩ := decay_localField_Icc hR1 hflf hlam hδ hdec
  have hGc : Continuous (uncurry fun _ : ℝ => fl) := hflK.continuous.comp continuous_snd
  refine ⟨⟨δ', hδ', fun ξ hξ => ?_⟩, ?_⟩
  · set y := flow (G := fun _ => fl) hGc (fun _ => hflK) 0 ξ
    have hy : IsIntegralCurveOn y (fun _ => fl) (Ici 0) := flow_solution hGc (fun _ => hflK) 0 ξ
    have hy0 : y 0 = ξ := flow_start hGc (fun _ => hflK) 0 ξ
    have hR := (hloc y hy (by rw [hy0]; exact hξ)).1
    refine ⟨y, hy0, fun t ht => ?_⟩
    have h : HasDerivWithinAt y (fl (y t)) (Ici 0) t := hy t ht
    rwa [hflf _ (hR t ht)] at h
  · have h := fun k => AndronovWittBoundaryRate.norm_sectionMatrix_pow_le_of_decay hfl1 hflK hxsl
      hT hper hnel hδ' (fun y hy hy0 => (hloc y hy hy0).2) k
    rw [hvar, hfp] at h
    exact ⟨_, h⟩

/-- **The power bound in the multipliers.** For a nonconstant `T`-periodic orbit of a field of
class `C¹` with locally Lipschitz derivative and `λ > 0`, `‖DΠ(p)ᵏ‖ ≤ M₀ e^{−λkT}` for some `M₀`
and all `k` exactly when `1` is a simple multiplier, every other multiplier has modulus
`≤ e^{−λT}`, and those of modulus `e^{−λT}` are semisimple (read on the localized field, which
has the same monodromy, from `AndronovWittBoundaryRate.boundaryRate_iff` and
`AndronovWittBoundaryRate.andronov_witt_boundaryRate`). -/
@[tmio T, powerlib_foundation] theorem norm_pow_le_iff_multipliers (hf : ContDiff ℝ 1 f)
    (hDf : LocallyLipschitz (fderiv ℝ f)) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    (∃ M₀ : ℝ, ∀ k : ℕ,
      ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
        M₀ * Real.exp (-(lam * T)) ^ k) ↔
      (monodromy (variationalMatrix f xs) T 0).charpoly.rootMultiplicity 1 = 1 ∧
        (∀ μ ∈ spectrum ℂ ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ)),
          μ ≠ 1 → ‖μ‖ ≤ Real.exp (-(lam * T))) ∧
        ∀ μ ∈ spectrum ℂ ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ)),
          ‖μ‖ = Real.exp (-(lam * T)) → ∀ v : Fin n → ℂ,
            ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v =
              0 →
            ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0 := by
  obtain ⟨R, K', hflK, hR1, hflf, hxsl, hvar⟩ := AndronovWitt.orbit_localField hf hxs hT hper
  set fl := LocalField.localField (fun _ => f) R 0 with hfl
  have hfl1 : ContDiff ℝ 1 fl := LocalField.contDiff_localField (G := fun _ => f) hf
  have hfld : Differentiable ℝ fl := hfl1.differentiable one_ne_zero
  obtain ⟨L₂', hL₂'⟩ := exists_lipschitzWith_fderiv_localField hf hDf R
  have hfp : fl (xs 0) = f (xs 0) := hflf _ (hR1 _ 0 (by simp))
  have hnel : fl (xs 0) ≠ 0 := by rwa [hfp]
  have h1 := (AndronovWittBoundaryRate.boundaryRate_iff hfld hflK hL₂' hxsl hT hper hnel hlam).1
  have h2 := AndronovWittBoundaryRate.andronov_witt_boundaryRate hfld hflK hL₂' hxsl hT hper hnel
    hlam
  rw [hvar, hfp] at h1
  rw [hvar] at h2
  exact h1.symm.trans h2

/-- **The Andronov–Witt theorem at every rate without a global Lipschitz bound.** Let `x_*` be a
nonconstant `T`-periodic orbit of `ẋ = f(x)`, `f` of class `C¹` with locally Lipschitz
derivative (for instance `f` of class `C²`), and
`λ > 0`. Each of the following is equivalent to: `1` is a simple multiplier, every other
multiplier has modulus `≤ e^{−λT}`, and those of modulus `e^{−λT}` are semisimple. (a) For some
`δ > 0`, `C ≥ 0` every point of the ball `‖ξ − x_*(0)‖ < δ` starts a solution on `[0, ∞)`, and
every such solution has a phase `θ`, `|θ| ≤ C ‖x(0) − x_*(0)‖`, with
`‖x(t) − x_*(t + θ)‖ ≤ C e^{−λt} ‖x(0) − x_*(0)‖`; (b) for some `δ > 0`, `C` every point of that
ball starts a solution on `[0, ∞)`, and every such solution has
`dist(x(t), x_*(ℝ)) ≤ C e^{−λt} ‖x(0) − x_*(0)‖`. At `λ = −log ρ/T` the rate is attained exactly
when the multipliers of modulus `ρ` are semisimple. -/
@[tmio T, powerlib_foundation] theorem andronov_witt_boundaryRate_local (hf : ContDiff ℝ 1 f)
    (hDf : LocallyLipschitz (fderiv ℝ f)) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    ((∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ (∀ ξ : Fin n → ℝ, ‖ξ - xs 0‖ < δ →
        ∃ x : ℝ → Fin n → ℝ, x 0 = ξ ∧ IsIntegralCurveOn x (fun _ => f) (Ici 0)) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ →
        ∃ θ : ℝ, |θ| ≤ C * ‖x 0 - xs 0‖ ∧
          ∀ t, 0 ≤ t → ‖x t - xs (t + θ)‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) ↔
      (monodromy (variationalMatrix f xs) T 0).charpoly.rootMultiplicity 1 = 1 ∧
        (∀ μ ∈ spectrum ℂ ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ)),
          μ ≠ 1 → ‖μ‖ ≤ Real.exp (-(lam * T))) ∧
        ∀ μ ∈ spectrum ℂ ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ)),
          ‖μ‖ = Real.exp (-(lam * T)) → ∀ v : Fin n → ℂ,
            ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v =
              0 →
            ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0) ∧
    ((∃ δ C : ℝ, 0 < δ ∧ (∀ ξ : Fin n → ℝ, ‖ξ - xs 0‖ < δ →
        ∃ x : ℝ → Fin n → ℝ, x 0 = ξ ∧ IsIntegralCurveOn x (fun _ => f) (Ici 0)) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ →
        ∀ t, 0 ≤ t →
          Metric.infDist (x t) (range xs) ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) ↔
      (monodromy (variationalMatrix f xs) T 0).charpoly.rootMultiplicity 1 = 1 ∧
        (∀ μ ∈ spectrum ℂ ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ)),
          μ ≠ 1 → ‖μ‖ ≤ Real.exp (-(lam * T))) ∧
        ∀ μ ∈ spectrum ℂ ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ)),
          ‖μ‖ = Real.exp (-(lam * T)) → ∀ v : Fin n → ℂ,
            ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v =
              0 →
            ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0) := by
  rw [← norm_pow_le_iff_multipliers hf hDf hxs hT hper hne hlam]
  -- (a) gives (b)
  have hab : (∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ (∀ ξ : Fin n → ℝ, ‖ξ - xs 0‖ < δ →
        ∃ x : ℝ → Fin n → ℝ, x 0 = ξ ∧ IsIntegralCurveOn x (fun _ => f) (Ici 0)) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ →
        ∃ θ : ℝ, |θ| ≤ C * ‖x 0 - xs 0‖ ∧
          ∀ t, 0 ≤ t → ‖x t - xs (t + θ)‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) →
      ∃ δ C : ℝ, 0 < δ ∧ (∀ ξ : Fin n → ℝ, ‖ξ - xs 0‖ < δ →
        ∃ x : ℝ → Fin n → ℝ, x 0 = ξ ∧ IsIntegralCurveOn x (fun _ => f) (Ici 0)) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ →
        ∀ t, 0 ≤ t →
          Metric.infDist (x t) (range xs) ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖ := by
    rintro ⟨δ, C, hδ, -, hex, h⟩
    refine ⟨δ, C, hδ, hex, fun x hx hx0 t ht => ?_⟩
    obtain ⟨θ, -, hθ⟩ := h x hx hx0
    calc Metric.infDist (x t) (range xs) ≤ dist (x t) (xs (t + θ)) :=
          Metric.infDist_le_dist_of_mem (mem_range_self _)
      _ = ‖x t - xs (t + θ)‖ := dist_eq_norm _ _
      _ ≤ _ := hθ t ht
  -- (b) gives the power bound
  have hbp : (∃ δ C : ℝ, 0 < δ ∧ (∀ ξ : Fin n → ℝ, ‖ξ - xs 0‖ < δ →
        ∃ x : ℝ → Fin n → ℝ, x 0 = ξ ∧ IsIntegralCurveOn x (fun _ => f) (Ici 0)) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ →
        ∀ t, 0 ≤ t →
          Metric.infDist (x t) (range xs) ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) →
      ∃ M₀ : ℝ, ∀ k : ℕ,
        ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
          M₀ * Real.exp (-(lam * T)) ^ k := fun ⟨δ, C, hδ, hex, h⟩ =>
    norm_sectionMatrix_pow_le_of_decay_local hf hxs hT hper hne hlam.le hδ hex h
  -- the power bound gives (a)
  have hpa : (∃ M₀ : ℝ, ∀ k : ℕ,
        ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
          M₀ * Real.exp (-(lam * T)) ^ k) →
      ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ (∀ ξ : Fin n → ℝ, ‖ξ - xs 0‖ < δ →
        ∃ x : ℝ → Fin n → ℝ, x 0 = ξ ∧ IsIntegralCurveOn x (fun _ => f) (Ici 0)) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ →
        ∃ θ : ℝ, |θ| ≤ C * ‖x 0 - xs 0‖ ∧
          ∀ t, 0 ≤ t → ‖x t - xs (t + θ)‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖ := by
    rintro ⟨M₀, hM₀⟩
    obtain ⟨⟨δ₁, hδ₁, hex⟩, ⟨δ₂, C, L, hδ₂, hC, hL0, hph⟩, -⟩ :=
      asymptoticPhase_boundaryRate_local hf hDf hxs hT hper hlam hM₀
    obtain ⟨Θ, hΘ0, hΘL, hΘ⟩ := hph 0
    refine ⟨min δ₁ δ₂, max C L, lt_min hδ₁ hδ₂, le_max_of_le_left hC, fun ξ hξ => ?_,
      fun x hx hx0 => ⟨Θ (x 0), ?_, fun t ht => ?_⟩⟩
    · refine hex ξ (lt_of_le_of_lt ?_ (hξ.trans_le (min_le_left _ _)))
      calc Metric.infDist ξ (range xs) ≤ dist ξ (xs 0) :=
            Metric.infDist_le_dist_of_mem (mem_range_self _)
        _ = ‖ξ - xs 0‖ := dist_eq_norm _ _
    · have h := hΘL (x 0) (xs 0) (hx0.trans_le (min_le_right _ _)) (by simpa using hδ₂)
      rw [hΘ0, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · have h := hΘ x hx (hx0.trans_le (min_le_right _ _)) t ht
      rw [add_zero] at h
      refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.exp_pos _).le) (norm_nonneg _))
  exact ⟨⟨fun h => hbp (hab h), hpa⟩, ⟨hbp, fun h => hab (hpa h)⟩⟩

end powerlib.Periodic.AndronovWittBoundaryRateLocal
