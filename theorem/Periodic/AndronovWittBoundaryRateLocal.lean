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
  `δ = min(r/(2M₀ + 1), q(1 − q)/(4c₂M₀² + 1))`, `r = T/(2(W + 1))`, `q = e^{−λT}`
  (`boundaryRadius`), the phase gain `C_θ = 2M₀W/(1 − q)` (`boundaryPhaseGain`) and the gain
  `C = e^{3KT/2} (2M₀ + B C_θ) e^{λ(T + 2C_θδ)}`, `B = ‖f(p)‖ e^{KT}` (`boundaryGain`), where
  `W = Σᵢ |wᵢ|` (`boundaryWeight`) and `c₂ = AndronovWittQuantitative.curvature K L₂ T ‖f(p)‖ W`.
* **Without a global Lipschitz bound** (`uniform_of_localField`, `decay_localField`). A field `f`
  of class `C¹` agrees within distance `1` of the orbit with the globally Lipschitz cut-off field
  `f̃ = f ∘ ψ_R` of `theorem/Periodic/LocalField.lean`, which has the same orbit and the same
  monodromy. A uniform asymptotic phase of `f̃` is one of `f`, and the solutions of `f` near the
  orbit exist for all forward time: those of `f̃` stay within `C δ < 1` of the orbit, where
  `f̃ = f`, and solutions of `f` are unique. Conversely orbital decay of the solutions of `f` (with
  existence) is orbital decay of those of `f̃`. For `f` of class `C²` the derivative of `f̃` is of
  class `C¹` with compact support, hence Lipschitz (`exists_lipschitzWith_fderiv_localField`), so
  `f̃` satisfies the hypotheses of `theorem/Periodic/AndronovWittBoundaryRate.lean`.
* **The theorems.** `andronov_witt_rate_local`: every rate `λ < −log ρ/T` for `f` of class `C¹`
  (existence, uniform Lipschitz phase, orbital decay; the localization of
  `AndronovWittRate.andronov_witt_rate`). `asymptoticPhase_boundaryRate_local` (sufficiency, `f`
  of class `C²`), `norm_sectionMatrix_pow_le_of_decay_local` (necessity, `f` of class `C¹`),
  `norm_pow_le_iff_multipliers` (the power bound in the multipliers, `C²`), and the criterion
  `andronov_witt_boundaryRate_local`: for `f` of class `C²` and `λ > 0` the orbit attracts at the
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
  `f` of class `C²` (sufficiency, criterion) or `C¹` (necessity, rates below `−log ρ/T`); the
  necessity assumes that the solutions from the ball about `x_*(0)` exist (sufficiency proves it).
* The constants are explicit for the phase and the rate from `x_*(0)`
  (`asymptoticPhase_boundaryRate_explicit`); the Lipschitz constant of the phase, the uniform
  constants and the localized constants are not (the Lipschitz radius comes from the adapted norm
  of `AndronovWittRate.exists_contraction_of_spectrum`, the localization radius from the cut-off).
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
* `boundaryWeight`, `boundaryRadius`, `boundaryPhaseGain`, `boundaryGain`, `boundaryRadius_pos`,
  `asymptoticPhase_boundaryRate_explicit` — the explicit constants from `x_*(0)`.
* `exists_lipschitzWith_fderiv_localField`, `uniform_of_localField`, `decay_localField` — the
  localization.
* `andronov_witt_rate_local` — every rate below `−log ρ/T`, `f` of class `C¹`.
* `asymptoticPhase_boundaryRate_local`, `norm_sectionMatrix_pow_le_of_decay_local`,
  `norm_pow_le_iff_multipliers`, **the theorem** `andronov_witt_boundaryRate_local` — the
  boundary rate for `f` of class `C²`.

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

/-- The orbit of a `T`-periodic solution of a Lipschitz field is a Lipschitz function of time. -/
@[tmio T, powerlib_foundation] private theorem exists_bound_orbit' (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) : ∃ B : ℝ, 0 ≤ B ∧ ∀ a b, ‖xs a - xs b‖ ≤ B * |a - b| := by
  have hxc : Continuous xs := continuous_iff_continuousAt.2 fun t => (hxs t).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hfK.continuous.comp hxc).continuousOn
  have hL : LipschitzWith (Real.toNNReal B) xs :=
    lipschitzWith_of_nnnorm_deriv_le (fun t => (hxs t).differentiableAt) fun t => by
      obtain ⟨y, hy, hty⟩ := hper.exists_mem_Ico₀ hT t
      rw [(hxs t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal', hty]
      exact (hB y (Ico_subset_Icc_self hy)).trans (le_max_left _ _)
  refine ⟨Real.toNNReal B, (Real.toNNReal B).2, fun a b => ?_⟩
  have h := hL.dist_le_mul a b
  rwa [dist_eq_norm, Real.dist_eq] at h

/-! ## From the section point to every point of the orbit -/

/-- **From the section point to every point of the orbit.** Let `x_*` be a `T`-periodic solution
of `ẋ = f(x)`, `f` globally `K`-Lipschitz, and let the solutions from the ball
`‖x(0) − x_*(0)‖ < δ₀` have a phase `Θ₀(x(0))`, `Θ₀` `L₀`-Lipschitz on the ball, `Θ₀(x_*(0)) = 0`,
with `‖x(t) − x_*(t + Θ₀(x(0)))‖ ≤ C₀ e^{−λt} ‖x(0) − x_*(0)‖`, `λ ≥ 0`. Then the same holds
uniformly from every point `x_*(σ)`: there are `δ > 0`, `C, L ≥ 0` and for every `σ` a phase
`Θ_σ`, `Θ_σ(x_*(σ)) = 0`, `L`-Lipschitz on the ball `‖ξ − x_*(σ)‖ < δ`, with
`‖x(t) − x_*(t + σ + Θ_σ(x(0)))‖ ≤ C e^{−λt} ‖x(0) − x_*(σ)‖` (`Θ_σ = Θ₀ ∘` the flow over the
time `T − (σ mod T)`, which is `e^{KT}`-Lipschitz; `δ = δ₀ e^{−KT}`). -/
@[tmio T, powerlib_foundation] theorem uniform_of_section (hfK : LipschitzWith K f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) {lam : ℝ} (hlam : 0 ≤ lam)
    (hsec : ∃ δ C L : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ L ∧ ∃ Θ : (Fin n → ℝ) → ℝ, Θ (xs 0) = 0 ∧
      (∀ ξ ξ', ‖ξ - xs 0‖ < δ → ‖ξ' - xs 0‖ < δ → |Θ ξ - Θ ξ'| ≤ L * ‖ξ - ξ'‖) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ →
        ∀ t, 0 ≤ t → ‖x t - xs (t + Θ (x 0))‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) :
    ∃ δ C L : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ L ∧ ∀ σ : ℝ, ∃ Θ : (Fin n → ℝ) → ℝ, Θ (xs σ) = 0 ∧
      (∀ ξ ξ', ‖ξ - xs σ‖ < δ → ‖ξ' - xs σ‖ < δ → |Θ ξ - Θ ξ'| ≤ L * ‖ξ - ξ'‖) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs σ‖ < δ →
        ∀ t, 0 ≤ t → ‖x t - xs (t + σ + Θ (x 0))‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs σ‖ := by
  obtain ⟨δ₀, C₀, L₀, hδ₀, hC₀, hL₀, Θ₀, hΘ₀p, hΘ₀L, hmain⟩ := hsec
  obtain ⟨B, hB0, hB⟩ := exists_bound_orbit' hfK hxs hT hper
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
  refine ⟨δ₀ / E, (C₀ + 1 + B * L₀) * E * F, L₀ * E, div_pos hδ₀ hE0, by positivity,
    by positivity, fun σ => ?_⟩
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
‖x(0) − x_*(σ)‖` (the conclusion of `uniform_of_section`), then every solution starting within
`δ₀` of the orbit satisfies `dist(x(t), x_*(ℝ)) ≤ C₀ e^{−λt} dist(x(0), x_*(ℝ))`. No hypothesis
on `f` is needed. -/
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
  uniform_of_section hfK hxs hT hper hlam.le
    (AndronovWittBoundaryRate.asymptoticPhase_lipschitz_of_norm_pow_le hfd hfK hL hxs hT hper
      hlam hpow)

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

/-! ## Explicit constants at the section point -/

/-- The weight `W = Σᵢ |wᵢ|` of the explicit return time `τ(ξ) = T − w ⬝ (ξ − p)` of the boundary
rate, `w = Mᵀ f(p)/|f(p)|²` (`p = x_*(0)`, `M` the monodromy). -/
def boundaryWeight (f : (Fin n → ℝ) → Fin n → ℝ) (xs : ℝ → Fin n → ℝ) (T : ℝ) : ℝ :=
  ∑ i, |((f (xs 0) ⬝ᵥ f (xs 0))⁻¹ • (f (xs 0) ᵥ* monodromy (variationalMatrix f xs) T 0)) i|

/-- The radius `δ = min(r/(2M₀ + 1), q(1 − q)/(4c₂M₀² + 1))`, `r = T/(2(W + 1))`, `q = e^{−λT}`,
`c₂ = AndronovWittQuantitative.curvature K L₂ T V W`. -/
def boundaryRadius (K L₂ T V W lam M₀ : ℝ) : ℝ :=
  min (T / (2 * (W + 1)) / (2 * M₀ + 1))
    (Real.exp (-(lam * T)) * (1 - Real.exp (-(lam * T))) /
      (4 * AndronovWittQuantitative.curvature K L₂ T V W * M₀ ^ 2 + 1))

/-- The phase gain `C_θ = 2 M₀ W/(1 − e^{−λT})`. -/
def boundaryPhaseGain (T W lam M₀ : ℝ) : ℝ := W * (2 * M₀) / (1 - Real.exp (-(lam * T)))

/-- The gain `C = e^{3KT/2} (2M₀ + B C_θ) e^{λ(T + 2 C_θ δ)}`, `B = V e^{KT}`
(`AndronovWittQuantitative.speed`), `δ = boundaryRadius`. -/
def boundaryGain (K L₂ T V W lam M₀ : ℝ) : ℝ :=
  Real.exp (K * (3 * T / 2)) *
    (2 * M₀ + AndronovWittQuantitative.speed K T V * boundaryPhaseGain T W lam M₀) *
    Real.exp (lam * (T + 2 * boundaryPhaseGain T W lam M₀ * boundaryRadius K L₂ T V W lam M₀))

/-- The speed of the orbit is at most `V e^{KT}`, `V = ‖f(x_*(0))‖` (Grönwall for the velocity
`d/dt f(x_*(t)) = Df(x_*(t)) f(x_*(t))` on one period). -/
@[tmio T, powerlib_foundation] private theorem norm_sub_le_speed' (hfd : Differentiable ℝ f)
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Periodic xs T) (a b : ℝ) :
    ‖xs a - xs b‖ ≤ AndronovWittQuantitative.speed K T ‖f (xs 0)‖ * |a - b| := by
  have hz : ∀ r, HasDerivAt (fun r => f (xs r)) (fderiv ℝ f (xs r) (f (xs r))) r := fun r =>
    (hfd (xs r)).hasFDerivAt.comp_hasDerivAt r (hxs r)
  have hb := norm_le_of_hasDerivWithinAt (w := fun r => f (xs r)) (s := 0) (t := T) K.2 le_rfl
    (fun r _ => (hz r).hasDerivWithinAt)
    (fun r _ => by
      calc ‖fderiv ℝ f (xs r) (f (xs r))‖ ≤ ‖fderiv ℝ f (xs r)‖ * ‖f (xs r)‖ :=
            (fderiv ℝ f (xs r)).le_opNorm _
        _ ≤ K * ‖f (xs r)‖ :=
            mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hfK) (norm_nonneg _)
        _ = K * ‖f (xs r)‖ + 0 := (add_zero _).symm)
    le_rfl
  have hvel : ∀ t, ‖f (xs t)‖ ≤ AndronovWittQuantitative.speed K T ‖f (xs 0)‖ := fun t => by
    obtain ⟨y, hy, hty⟩ := hper.exists_mem_Ico₀ hT t
    rw [hty]
    have h := hb y (Ico_subset_Icc_self hy)
    simp only [zero_mul, add_zero, sub_zero] at h
    exact h
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (fun t _ => (hxs t).hasDerivWithinAt) (fun t _ => hvel t) convex_univ (mem_univ b)
    (mem_univ a)
  rwa [Real.norm_eq_abs] at h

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
  exact lt_min (by positivity) (by positivity)

/-- **The boundary rate with explicit constants, from `x_*(0)`.** Let `x_*` be a `T`-periodic
solution of `ẋ = f(x)`, `f` differentiable and globally `K`-Lipschitz with `L₂`-Lipschitz
derivative, `V = ‖f(x_*(0))‖`, `W = boundaryWeight`, and let `‖DΠ(p)ᵏ‖ ≤ M₀ e^{−λkT}` for all
`k` (`M₀ ≥ 0`, `λ > 0`). Then every solution `x` on `[0, ∞)` with `‖x(0) − p‖ ≤ δ`,
`δ = boundaryRadius K L₂ T V W λ M₀`, has a phase `θ`, `|θ| ≤ C_θ ‖x(0) − p‖`
(`C_θ = boundaryPhaseGain`), with `‖x(t) − x_*(t + θ)‖ ≤ C e^{−λt} ‖x(0) − p‖` for all `t ≥ 0`
(`C = boundaryGain`): the constants of the proof of
`AndronovWittBoundaryRate.asymptoticPhase_lipschitz_of_norm_pow_le`, stated. -/
@[tmio T, powerlib_foundation] theorem asymptoticPhase_boundaryRate_explicit
    (hfd : Differentiable ℝ f) (hfK : LipschitzWith K f) (hL : LipschitzWith L₂ (fderiv ℝ f))
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) {lam M₀ : ℝ} (hlam : 0 < lam) (hM₀ : 0 ≤ M₀)
    (hpow : ∀ k : ℕ, ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
      M₀ * Real.exp (-(lam * T)) ^ k)
    {x : ℝ → Fin n → ℝ} (hx : IsIntegralCurveOn x (fun _ => f) (Ici 0))
    (hx0 : ‖x 0 - xs 0‖ ≤ boundaryRadius K L₂ T ‖f (xs 0)‖ (boundaryWeight f xs T) lam M₀) :
    ∃ θ : ℝ, |θ| ≤ boundaryPhaseGain T (boundaryWeight f xs T) lam M₀ * ‖x 0 - xs 0‖ ∧
      ∀ t, 0 ≤ t → ‖x t - xs (t + θ)‖ ≤
        boundaryGain K L₂ T ‖f (xs 0)‖ (boundaryWeight f xs T) lam M₀ * Real.exp (-(lam * t)) *
          ‖x 0 - xs 0‖ := by
  set p := xs 0 with hp
  set v := f p with hv
  set M := monodromy (variationalMatrix f xs) T 0 with hM
  set w : Fin n → ℝ := (v ⬝ᵥ v)⁻¹ • (v ᵥ* M) with hw
  set W := ∑ i, |w i| with hW
  have hWdef : boundaryWeight f xs T = W := rfl
  rw [hWdef] at hx0 ⊢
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
  set δ₁ := boundaryRadius K L₂ T ‖v‖ W lam M₀ with hδ₁
  have hδ₁' : δ₁ = min (r / (2 * M₀ + 1)) (q * (1 - q) / (4 * c₂ * M₀ ^ 2 + 1)) := rfl
  have hδr : 2 * M₀ * δ₁ ≤ r := by
    have h1 : δ₁ ≤ r / (2 * M₀ + 1) := by rw [hδ₁']; exact min_le_left _ _
    have h2 : (2 * M₀ + 1) * δ₁ ≤ r := by rwa [le_div_iff₀' (by positivity)] at h1
    have : 0 ≤ δ₁ := (norm_nonneg _).trans hx0
    nlinarith
  have hδc : 4 * c₂ * M₀ ^ 2 * δ₁ ≤ q * (1 - q) := by
    have h1 : δ₁ ≤ q * (1 - q) / (4 * c₂ * M₀ ^ 2 + 1) := by rw [hδ₁']; exact min_le_right _ _
    have h2 : (4 * c₂ * M₀ ^ 2 + 1) * δ₁ ≤ q * (1 - q) := by
      rwa [le_div_iff₀' (by positivity)] at h1
    have : 0 ≤ δ₁ := (norm_nonneg _).trans hx0
    nlinarith
  have hdecay : ∀ k : ℕ, ‖F^[k] (x 0) - p‖ ≤ 2 * M₀ * q ^ k * ‖x 0 - p‖ := fun k =>
    Map.norm_iterate_sub_le_of_norm_pow_le hc₂0 (fun ξ hξ => (hstep ξ hξ).2) hq0 hq1 hM₀ hpow
      hδr hδc hx0 k
  have hτL : ∀ k : ℕ, |τ (F^[k] (x 0)) - T| ≤ W * ‖F^[k] (x 0) - p‖ := fun k => by
    refine (hstep _ ?_).1
    refine (hdecay k).trans (le_trans ?_ hδr)
    have h1 : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have h2 : 2 * M₀ * q ^ k ≤ 2 * M₀ := by nlinarith
    calc 2 * M₀ * q ^ k * ‖x 0 - p‖ ≤ 2 * M₀ * ‖x 0 - p‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ 2 * M₀ * δ₁ := mul_le_mul_of_nonneg_left hx0 (by positivity)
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
  obtain ⟨hθ, hrate⟩ := AndronovWittBoundaryRate.asymptoticPhase_of_samples_rate hfK hxs hT hper
    hB0 (norm_sub_le_speed' hfd hfK hxs hT hper) τ hx hlam (by positivity : (0 : ℝ) ≤ 2 * M₀)
    hW0 hd0 hx0 hsmall (fun k => by have := hdecay k; rwa [mul_assoc (2 * M₀)] at this ⊢) hτL
  refine ⟨-∑' j : ℕ, (τ (F^[j] (x 0)) - T), ?_, fun t ht => ?_⟩
  · rw [abs_neg]
    exact hθ
  · rw [← sub_eq_add_neg]
    exact hrate t ht

/-! ## Fields without a global Lipschitz bound -/

/-- **The localized field of a `C²` field has a Lipschitz derivative.** For `f` of class `C²` the
localized field `f̃ = f ∘ ψ_R` (`LocalField.localField`) is constant outside the support of the
bump, so its derivative is of class `C¹` with compact support, hence globally Lipschitz. -/
@[tmio T, powerlib_foundation] theorem exists_lipschitzWith_fderiv_localField
    (hf : ContDiff ℝ 2 f) (R : ℝ) :
    ∃ L : NNReal, LipschitzWith L (fderiv ℝ (LocalField.localField (fun _ => f) R 0)) := by
  set fl := LocalField.localField (fun _ : ℝ => f) R 0 with hfl
  have hfl2 : ContDiff ℝ 2 fl := LocalField.contDiff_localField (G := fun _ => f) hf
  have hd1 : ContDiff ℝ 1 (fderiv ℝ fl) := hfl2.fderiv_right (by norm_num)
  have hGd : ∀ (t : ℝ) x, DifferentiableAt ℝ ((fun _ : ℝ => f) t) x :=
    fun _ x => (hf.differentiable (by norm_num)) x
  have hsupp : support (fderiv ℝ fl) ⊆
      tsupport (fderiv ℝ (LocalField.cutoff (X := Fin n) R)) := by
    intro x hx
    apply subset_tsupport
    intro h0
    apply hx
    rw [hfl, LocalField.fderiv_localField hGd R 0 x, h0]
    exact ContinuousLinearMap.comp_zero _
  have hcs0 : HasCompactSupport (LocalField.cutoff (X := Fin n) R) :=
    (LocalField.bump (X := Fin n) R).hasCompactSupport.smul_right
  have hcs : HasCompactSupport (fderiv ℝ fl) := (hcs0.fderiv ℝ).mono' hsupp
  exact hd1.lipschitzWith_of_hasCompactSupport hcs (by norm_num)

/-- The localized field of a periodic orbit: a radius `R` beyond the tube of radius `1` about the
orbit, where `f̃ = f`; `f̃` is globally Lipschitz, has `x_*` as a solution and the same
variational matrix along it. -/
@[tmio T, powerlib_foundation] private theorem orbit_localField (hf : ContDiff ℝ 1 f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) :
    ∃ R : ℝ, ∃ K' : NNReal, LipschitzWith K' (LocalField.localField (fun _ => f) R 0) ∧
      (∀ (y : Fin n → ℝ) σ, ‖y - xs σ‖ ≤ 1 → ‖y‖ ≤ R) ∧
      (∀ y : Fin n → ℝ, ‖y‖ ≤ R → LocalField.localField (fun _ => f) R 0 y = f y) ∧
      (∀ t, HasDerivAt xs (LocalField.localField (fun _ => f) R 0 (xs t)) t) ∧
      variationalMatrix (LocalField.localField (fun _ => f) R 0) xs = variationalMatrix f xs := by
  have hxc : Continuous xs := continuous_iff_continuousAt.2 fun t => (hxs t).continuousAt
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1
    (hper.compact_of_continuous hT.ne' hxc).isBounded
  set R := B + 2 with hR
  have hGd : ∀ (t : ℝ) x, DifferentiableAt ℝ ((fun _ : ℝ => f) t) x :=
    fun _ x => (hf.differentiable one_ne_zero) x
  have hD : Continuous fun q : ℝ × (Fin n → ℝ) => fderiv ℝ ((fun _ : ℝ => f) q.1) q.2 :=
    (hf.continuous_fderiv one_ne_zero).comp continuous_snd
  obtain ⟨K', hK'⟩ := LocalField.exists_lipschitzWith_localField hGd hD hT
    (G := fun _ => f) (fun _ => rfl) R
  have hxsR : ∀ t, ‖xs t‖ < R := fun t => by
    have := hB (xs t) (mem_range_self t); rw [hR]; linarith
  refine ⟨R, K', hK' 0, fun y σ hy => ?_, fun y hy => LocalField.localField_eq hy, fun t => ?_,
    ?_⟩
  · have := hB (xs σ) (mem_range_self σ)
    calc ‖y‖ = ‖xs σ + (y - xs σ)‖ := by rw [add_sub_cancel]
      _ ≤ ‖xs σ‖ + ‖y - xs σ‖ := norm_add_le _ _
      _ ≤ R := by rw [hR]; linarith
  · rw [LocalField.localField_eq (hxsR t).le]; exact hxs t
  · funext t
    simp only [variationalMatrix]
    rw [LocalField.fderiv_localField_eq (G := fun _ => f) (hxsR t)]

/-- **Localization of a uniform asymptotic phase.** Let `f` be of class `C¹` (no global
Lipschitz bound) and `f̃` a globally Lipschitz field equal to `f` on the ball `‖y‖ ≤ R`, which
contains every point within distance `1` of the orbit `x_*(ℝ)`. If the solutions of `f̃` have the
uniform asymptotic phase at a rate `λ ≥ 0` (the conclusion of `uniform_of_section`, constants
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
  obtain ⟨R, K', hflK, hR1, hflf, hxsl, hvar⟩ := orbit_localField hf hxs hT hper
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

/-! ## The boundary rate without a global Lipschitz bound -/

/-- **Sufficiency at the boundary rate for a `C²` field without a global Lipschitz bound.** Let
`x_*` be a `T`-periodic solution of `ẋ = f(x)`, `f` of class `C²`, and let the Poincaré Jacobian
satisfy `‖DΠ(p)ᵏ‖ ≤ M₀ e^{−λkT}`, `λ > 0`. Then every point within `δ` of the orbit starts a
solution on `[0, ∞)`, the solutions have the asymptotic phase at the rate `λ`, Lipschitz and
uniform from every point `x_*(σ)`, and the orbit attracts at the rate `λ` in orbital distance. -/
@[tmio T, powerlib_foundation] theorem asymptoticPhase_boundaryRate_local (hf : ContDiff ℝ 2 f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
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
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  obtain ⟨R, K', hflK, hR1, hflf, hxsl, hvar⟩ := orbit_localField hf1 hxs hT hper
  set fl := LocalField.localField (fun _ => f) R 0 with hfl
  have hfl2 : ContDiff ℝ 2 fl := LocalField.contDiff_localField (G := fun _ => f) hf
  obtain ⟨L₂', hL₂'⟩ := exists_lipschitzWith_fderiv_localField hf R
  have hfp : fl (xs 0) = f (xs 0) := hflf _ (hR1 _ 0 (by simp))
  have hpow' : ∀ k : ℕ,
      ‖(sectionMatrix (monodromy (variationalMatrix fl xs) T 0) (fl (xs 0))) ^ k‖ ≤
        M₀ * Real.exp (-(lam * T)) ^ k := by
    rw [hvar, hfp]; exact hpow
  obtain ⟨hex, hun⟩ := uniform_of_localField hf1 hflK hR1 hflf hlam.le
    (asymptoticPhase_boundaryRate (hfl2.differentiable (by norm_num)) hflK hL₂' hxsl hT hper hlam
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
  obtain ⟨R, K', hflK, hR1, hflf, hxsl, hvar⟩ := orbit_localField hf hxs hT hper
  set fl := LocalField.localField (fun _ => f) R 0 with hfl
  have hfl1 : ContDiff ℝ 1 fl := LocalField.contDiff_localField (G := fun _ => f) hf
  have hfp : fl (xs 0) = f (xs 0) := hflf _ (hR1 _ 0 (by simp))
  have hnel : fl (xs 0) ≠ 0 := by rwa [hfp]
  obtain ⟨δ', hδ', hdec'⟩ := decay_localField hflK hR1 hflf hlam hδ hex hdec
  have h := fun k => AndronovWittBoundaryRate.norm_sectionMatrix_pow_le_of_decay hfl1 hflK hxsl hT
    hper hnel hδ' hdec' k
  rw [hvar, hfp] at h
  exact ⟨_, h⟩

/-- **The power bound in the multipliers, for a `C²` field.** For a nonconstant `T`-periodic orbit
of a field of class `C²` and `λ > 0`, `‖DΠ(p)ᵏ‖ ≤ M₀ e^{−λkT}` for some `M₀` and all `k` exactly
when `1` is a simple multiplier, every other multiplier has modulus `≤ e^{−λT}`, and those of
modulus `e^{−λT}` are semisimple (read on the localized field, which has the same monodromy,
from `AndronovWittBoundaryRate.boundaryRate_iff` and
`AndronovWittBoundaryRate.andronov_witt_boundaryRate`). -/
@[tmio T, powerlib_foundation] theorem norm_pow_le_iff_multipliers (hf : ContDiff ℝ 2 f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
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
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  obtain ⟨R, K', hflK, hR1, hflf, hxsl, hvar⟩ := orbit_localField hf1 hxs hT hper
  set fl := LocalField.localField (fun _ => f) R 0 with hfl
  have hfl2 : ContDiff ℝ 2 fl := LocalField.contDiff_localField (G := fun _ => f) hf
  have hfld : Differentiable ℝ fl := hfl2.differentiable (by norm_num)
  obtain ⟨L₂', hL₂'⟩ := exists_lipschitzWith_fderiv_localField hf R
  have hfp : fl (xs 0) = f (xs 0) := hflf _ (hR1 _ 0 (by simp))
  have hnel : fl (xs 0) ≠ 0 := by rwa [hfp]
  have h1 := (AndronovWittBoundaryRate.boundaryRate_iff hfld hflK hL₂' hxsl hT hper hnel hlam).1
  have h2 := AndronovWittBoundaryRate.andronov_witt_boundaryRate hfld hflK hL₂' hxsl hT hper hnel
    hlam
  rw [hvar, hfp] at h1
  rw [hvar] at h2
  exact h1.symm.trans h2

/-- **The Andronov–Witt theorem at every rate for a `C²` field without a global Lipschitz
bound.** Let `x_*` be a nonconstant `T`-periodic orbit of `ẋ = f(x)`, `f` of class `C²`, and
`λ > 0`. Each of the following is equivalent to: `1` is a simple multiplier, every other
multiplier has modulus `≤ e^{−λT}`, and those of modulus `e^{−λT}` are semisimple. (a) For some
`δ > 0`, `C ≥ 0` every point of the ball `‖ξ − x_*(0)‖ < δ` starts a solution on `[0, ∞)`, and
every such solution has a phase `θ`, `|θ| ≤ C ‖x(0) − x_*(0)‖`, with
`‖x(t) − x_*(t + θ)‖ ≤ C e^{−λt} ‖x(0) − x_*(0)‖`; (b) for some `δ > 0`, `C` every point of that
ball starts a solution on `[0, ∞)`, and every such solution has
`dist(x(t), x_*(ℝ)) ≤ C e^{−λt} ‖x(0) − x_*(0)‖`. At `λ = −log ρ/T` the rate is attained exactly
when the multipliers of modulus `ρ` are semisimple. -/
@[tmio T, powerlib_foundation] theorem andronov_witt_boundaryRate_local (hf : ContDiff ℝ 2 f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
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
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  rw [← norm_pow_le_iff_multipliers hf hxs hT hper hne hlam]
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
    norm_sectionMatrix_pow_le_of_decay_local hf1 hxs hT hper hne hlam.le hδ hex h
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
      asymptoticPhase_boundaryRate_local hf hxs hT hper hlam hM₀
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
