import theorem.Map.StrongResonanceFastCurveSmooth
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Strong resonance `1:4`: higher regularity of the fast curve in the rectified class

`theorem/Map/StrongResonanceFastCurveSmooth.lean` proves that the fast curve `φ` of
`resonance14_fast_curve` is `C¹` up to `0`. This module proves `Cⁿ` regularity, `n ≥ 1`, when the
coordinate `U` rectifies the fast set, shows that one derivative is lost at `0`, and collects the
generic tools used for the general remainder (`StrongResonanceFastCurveChart`,
`StrongResonanceFastCurveGeneral`, `StrongResonanceFastCurveGeneralC2`).

* **Generic calculus.** `contDiff_intervalIntegral_param`: parametric interval integrals of `Cⁿ`
  integrands are `Cⁿ` (`n : ℕ∞`, proper parameter space). `contDiff_div_fst`: Hadamard division
  `f (r, u) = r • g (r, u)` with `g = ∫₀¹ ∂ᵣ f (t r, u) dt` of class `Cⁿ` when `f` is `Cⁿ⁺¹` and
  `f (0, ·) = 0`; `contDiff_div_fst_of_bound`: the quotient loses one order of vanishing.
  `contDiffAt_of_implicit`, `contDiffAt_of_unique_zero`: the scalar implicit function theorem in
  `Cᵐ` form (from `ContDiffAt.implicitFunction`).
* **Fibre equations over a parabolic base.** `parabolic_comparison` (a function with
  `A · W ∘ ρ ≤ W`, `0 ≤ A ≤ 1 − c r²`, `ρ r ≥ r − K r³`, bounded below, is `≥ 0`: `∑ rⱼ² = ∞`
  along orbits), `parabolic_bound` (bounded solutions of `S = A · S ∘ ρ + B`, `|B| ≤ C r^{k+2}`,
  satisfy `|S| ≤ (C/c) rᵏ`), `parabolic_limit` (`S → β/c` when `A = 1 − c r² + o(r²)`,
  `B = β r² + o(r²)`), `parabolic_limit_pow` (`S / rᵏ → β / (b + a k)` over the base
  `ρ = r − a r³ + o(r³)`): the non-resonant coefficients of an invariant graph.
* **The rectified class** (**`resonance14_fast_curve_contDiff_rectified`**): with `U − cplx` of
  class `Cⁿ⁺¹` and `U` rectifying the fast set along `ζ` (points with `Im (ζ̄ U y) = 0 <
  Re (ζ̄ U y)` near `0` are fast), `φ` is `Cⁿ` on `(−r₁, r₁)`, `Cⁿ⁺¹` on `(0, r₁)`, and
  `r |τ − φ r| ≤ 2 |Im (ζ̄ U (r ζ (1 + iτ)))| ≤ 4 r |τ − φ r|`.
  `resonance14_fast_curve_smooth_rectified`
  is the `C^∞` case. `fast_of_line_invariant`: the rectification holds when `U ∘ F = nf14 ∘ U`
  and `nf14` keeps the fast lines `{η w⁴ ≥ 0}`.
* **The loss is needed** (**`resonance14_fast_curve_loss`**): for each `k ≥ 1` a shear
  `U = cplx + i g (Re cplx x)`, `g u = −u^{k+3/2}`, `F = U⁻¹ ∘ nf14 ∘ U` satisfies every hypothesis
  with `n = k`, and every `φ` describing the fast set is `r^{k+1/2}` near `0`: not `Cᵏ⁺¹` on any
  `[0, r₂)`.

Scope.
* The setting of `resonance14_fast_curve` (`ℓ₁ < 0`, `|d| = |c₁|`, `Λ > 0`). The rectified class
  needs the extra hypothesis that `U` straightens the fast set; without it see
  `theorem/Map/StrongResonanceFastCurveGeneralC2.lean` (general remainder, `C²`).
* `Cᴺ` (`F` of class `C^{N+4}`) and `C^∞` with a general (non-rectifying) remainder:
  `theorem/Map/StrongResonanceFastCurveGeneralSmooth.lean` and
  `theorem/Map/StrongResonanceFastCurveGeneralSmoothInterval.lean`. Not proved: the sharp loss
  of derivatives in that generality.
* Generic; nothing here describes a physical system (foundation).

Source: wave-17 brief K2 (higher regularity of the fast curve); Hirsch, Pugh and Shub,
*Invariant Manifolds*, Lecture Notes in Math. 583 (1977), the `Cʳ` section theorem;
Baldomá, Fontich and Martín, *Invariant manifolds of parabolic fixed points* I, II, J. Differential
Equations 268 (2020); Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §9.5.4.

Results.
* `contDiff_intervalIntegral_param_nat` (private), `contDiff_intervalIntegral_param`.
* `contDiffAt_of_implicit`, `contDiffAt_of_unique_zero` — scalar implicit function theorem.
* `contDiff_div_fst`, `contDiff_div_fst_of_bound` — Hadamard division by a coordinate.
* `sum_sq_tendsto` (private), `parabolic_comparison`, `parabolic_bound`, `parabolic_limit`,
  `ratio_pow_expand` (private), `parabolic_limit_pow` — fibre equations over a parabolic base.
* **`resonance14_fast_curve_contDiff_rectified`**, **`resonance14_fast_curve_smooth_rectified`**,
  `fast_of_line_invariant` — the rectified class.
* `rpow_sub_one_le`, `descPochhammer_eval_pos` (private), **`resonance14_fast_curve_loss`** —
  the loss of one derivative at `0`.

Corrections.
None: an extension of `theorem/Map/StrongResonanceFastCurveSmooth.lean`.

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Asymptotics
open scoped ContDiff

namespace powerlib.Map.StrongResonanceFastCurveHigher

open Filter Topology MeasureTheory ComplexConjugate StrongResonanceBoundary StrongResonanceFastCurve

universe u

/-! ### Parametric integrals and the scalar implicit function theorem -/

/-- `Cⁿ` integrands give `Cⁿ` parametric interval integrals, `n : ℕ` (induction step of
`contDiff_intervalIntegral_param`). -/
@[tmio T, powerlib_foundation] private theorem contDiff_intervalIntegral_param_nat {H : Type u}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H] :
    ∀ (n : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {f : H × ℝ → E}, ContDiff ℝ n f → ∀ a b : ℝ,
      ContDiff ℝ n (fun x => ∫ t in a..b, f (x, t)) := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ f hf a b
    simp only [Nat.cast_zero, contDiff_zero] at hf ⊢
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => f (x, t)) hf a b
  | succ n ih =>
    intro E _ _ _ f hf a b
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    have hdf : Differentiable ℝ f := hf1.differentiable_one
    set F' : H × ℝ → H →L[ℝ] E :=
      fun p => (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ H ℝ) with hF'
    have hF'c : ContDiff ℝ n F' :=
      (hf.fderiv_right (m := n) (by push_cast; exact le_rfl)).clm_comp contDiff_const
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨fun x => ∫ t in a..b, F' (x, t), ih hF'c a b,
      fun x₀ => ?_⟩
    have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.uIcc a b) :=
      (isCompact_closedBall x₀ 1).prod isCompact_uIcc
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'c.continuous.continuousOn
    have hdiff : ∀ x t, HasFDerivAt (fun x => f (x, t)) (F' (x, t)) x := fun x t =>
      (hdf (x, t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
    have hcx : ∀ x : H, Continuous fun t : ℝ => (x, t) := fun x =>
      Continuous.prodMk continuous_const continuous_id
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
      (F := fun x t => f (x, t)) (F' := fun x t => F' (x, t)) (bound := fun _ => M)
      (Metric.closedBall_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x => (hf.continuous.comp (hcx x)).aestronglyMeasurable
    · exact (hf.continuous.comp (hcx x₀)).intervalIntegrable a b
    · exact (hF'c.continuous.comp (hcx x₀)).aestronglyMeasurable
    · exact Eventually.of_forall fun t ht x hx => hM (x, t) ⟨hx, Set.uIoc_subset_uIcc ht⟩
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t _ x _ => hdiff x t

/-- **Parametric interval integrals of `Cⁿ` integrands are `Cⁿ`** (`n : ℕ∞`, `H` proper):
`x ↦ ∫ t in a..b, f (x, t)`. Differentiation under the integral sign
(`intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`), the bound coming from
compactness of `closedBall x₀ 1 × [a, b]`, and induction on `n`. -/
@[tmio T, powerlib_foundation] theorem contDiff_intervalIntegral_param {H E : Type u}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : H × ℝ → E} {n : ℕ∞} (hf : ContDiff ℝ n f)
    (a b : ℝ) : ContDiff ℝ n (fun x => ∫ t in a..b, f (x, t)) :=
  contDiff_iff_forall_nat_le.2 fun m hm =>
    contDiff_intervalIntegral_param_nat m (hf.of_le (by exact_mod_cast hm)) a b

/-- **Scalar implicit function theorem, `Cᵐ` form.** If `Φ : ℝ × ℝ → ℝ` is `Cᵐ` at
`(r₀, ψ r₀)` (`m ≥ 1`), `∂ᵤΦ (r₀, ψ r₀) ≠ 0`, `ψ` is continuous at `r₀` and `Φ (r, ψ r)` is
constant near `r₀`, then `ψ` is `Cᵐ` at `r₀`: it coincides near `r₀` with the implicit function
of `ContDiffAt.implicitFunction`. -/
@[tmio T, powerlib_foundation] theorem contDiffAt_of_implicit {Φ : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ}
    {r₀ : ℝ} {m : ℕ∞} (hm : 1 ≤ m) (hΦ : ContDiffAt ℝ m Φ (r₀, ψ r₀))
    (hd : deriv (fun u => Φ (r₀, u)) (ψ r₀) ≠ 0) (hψ : ContinuousAt ψ r₀)
    (hconst : ∀ᶠ r in 𝓝 r₀, Φ (r, ψ r) = Φ (r₀, ψ r₀)) : ContDiffAt ℝ m ψ r₀ := by
  have pn : (m : WithTop ℕ∞) ≠ 0 := by
    intro h; have : m = 0 := by exact_mod_cast h
    rw [this] at hm; exact absurd hm (by norm_num)
  have hdiff : DifferentiableAt ℝ Φ (r₀, ψ r₀) := hΦ.differentiableAt pn
  -- the partial derivative in `u` is `fderiv Φ ∘L inr`
  have hpart : (fderiv ℝ Φ (r₀, ψ r₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
      deriv (fun u => Φ (r₀, u)) (ψ r₀) := by
    have h : HasDerivAt (fun u => Φ (r₀, u))
        ((fderiv ℝ Φ (r₀, ψ r₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1) (ψ r₀) :=
      (hdiff.hasFDerivAt.comp (ψ r₀) (hasFDerivAt_prodMk_right r₀ (ψ r₀))).hasDerivAt
    exact h.deriv.symm
  set L := fderiv ℝ Φ (r₀, ψ r₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ with hL
  set d := deriv (fun u => Φ (r₀, u)) (ψ r₀)
  have hLd : L = d • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [← hpart]
  have hd0 : d ≠ 0 := hd
  have if₂ : L.IsInvertible := by
    rw [hLd]
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      ?_ ?_ <;> ext <;> simp [hd0]
  have hΦm : ContDiffAt ℝ (m : WithTop ℕ∞) Φ (r₀, ψ r₀) := hΦ
  set ψ' := hΦm.implicitFunction pn if₂ with hψ'
  have hψ'c : ContDiffAt ℝ (m : WithTop ℕ∞) ψ' r₀ := hΦm.contDiffAt_implicitFunction pn if₂
  have hiff := hΦm.eventually_apply_eq_iff_implicitFunction pn if₂
  have hpt : Tendsto (fun r => (r, ψ r)) (𝓝 r₀) (𝓝 (r₀, ψ r₀)) :=
    (continuousAt_id.prodMk hψ).tendsto
  have heq : ψ' =ᶠ[𝓝 r₀] ψ := by
    filter_upwards [hpt.eventually hiff, hconst] with r h1 h2
    exact h1.1 h2
  exact hψ'c.congr_of_eventuallyEq heq.symm

/-- **Implicit function theorem with uniqueness of zeros.** If `Φ` is `Cᵐ` at `(r₀, ψ r₀)`
(`m ≥ 1`), `Φ (r₀, ψ r₀) = 0`, `∂ᵤΦ (r₀, ψ r₀) ≠ 0`, `ψ r₀ ∈ W` with `W` open, and near `r₀`
every zero of `Φ (r, ·)` in `W` is `ψ r`, then `ψ` is `Cᵐ` at `r₀` (no continuity of `ψ`
assumed: the implicit function takes values in `W` near `r₀`). -/
@[tmio T, powerlib_foundation] theorem contDiffAt_of_unique_zero {Φ : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ}
    {r₀ : ℝ} {m : ℕ∞} {W : Set ℝ} (hm : 1 ≤ m) (hΦ : ContDiffAt ℝ m Φ (r₀, ψ r₀))
    (h0 : Φ (r₀, ψ r₀) = 0) (hd : deriv (fun u => Φ (r₀, u)) (ψ r₀) ≠ 0) (hW : IsOpen W)
    (hψW : ψ r₀ ∈ W) (huniq : ∀ᶠ r in 𝓝 r₀, ∀ u ∈ W, Φ (r, u) = 0 → u = ψ r) :
    ContDiffAt ℝ m ψ r₀ := by
  have pn : (m : WithTop ℕ∞) ≠ 0 := by
    intro h; have : m = 0 := by exact_mod_cast h
    rw [this] at hm; exact absurd hm (by norm_num)
  have hdiff : DifferentiableAt ℝ Φ (r₀, ψ r₀) := hΦ.differentiableAt pn
  have hpart : (fderiv ℝ Φ (r₀, ψ r₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
      deriv (fun u => Φ (r₀, u)) (ψ r₀) := by
    have h : HasDerivAt (fun u => Φ (r₀, u))
        ((fderiv ℝ Φ (r₀, ψ r₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1) (ψ r₀) :=
      (hdiff.hasFDerivAt.comp (ψ r₀) (hasFDerivAt_prodMk_right r₀ (ψ r₀))).hasDerivAt
    exact h.deriv.symm
  set L := fderiv ℝ Φ (r₀, ψ r₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ with hL
  set d := deriv (fun u => Φ (r₀, u)) (ψ r₀)
  have hLd : L = d • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [← hpart]
  have hd0 : d ≠ 0 := hd
  have if₂ : L.IsInvertible := by
    rw [hLd]
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      ?_ ?_ <;> ext <;> simp [hd0]
  have hΦm : ContDiffAt ℝ (m : WithTop ℕ∞) Φ (r₀, ψ r₀) := hΦ
  set ψ' := hΦm.implicitFunction pn if₂ with hψ'
  have hψ'c : ContDiffAt ℝ (m : WithTop ℕ∞) ψ' r₀ := hΦm.contDiffAt_implicitFunction pn if₂
  have happ := hΦm.eventually_apply_implicitFunction pn if₂
  have hself : ψ' r₀ = ψ r₀ := hΦm.implicitFunction_apply_self pn if₂
  have hcont : ∀ᶠ r in 𝓝 r₀, ψ' r ∈ W := by
    have := hψ'c.continuousAt.tendsto
    rw [hself] at this
    exact this.eventually (hW.mem_nhds hψW)
  have heq : ψ' =ᶠ[𝓝 r₀] ψ := by
    filter_upwards [happ, hcont, huniq] with r h1 h2 h3
    exact h3 (ψ' r) h2 (by rw [h1, h0])
  exact hψ'c.congr_of_eventuallyEq heq.symm

/-! ### Hadamard division -/

/-- **Hadamard division by the first coordinate.** If `f : ℝ × ℝ → E` is `Cⁿ⁺¹` and
`f (0, u) = 0` for every `u`, then `f (r, u) = r • g (r, u)` with
`g (r, u) = ∫₀¹ ∂ᵣ f (t r, u) dt` of class `Cⁿ`. -/
@[tmio T, powerlib_foundation] theorem contDiff_div_fst {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ × ℝ → E} {n : ℕ∞}
    (hf : ContDiff ℝ (n + 1) f) (h0 : ∀ u, f (0, u) = 0) :
    ∃ g : ℝ × ℝ → E, ContDiff ℝ n g ∧ ∀ p : ℝ × ℝ, f p = p.1 • g p := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_add_self)
  have hdf : Differentiable ℝ f := hf1.differentiable_one
  set g : ℝ × ℝ → E := fun p => ∫ t in (0:ℝ)..1, fderiv ℝ f (t * p.1, p.2) (1, 0) with hg
  refine ⟨g, ?_, fun p => ?_⟩
  · have hD : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right le_rfl
    have hI : ContDiff ℝ n (fun q : (ℝ × ℝ) × ℝ => fderiv ℝ f (q.2 * q.1.1, q.1.2) (1, 0)) :=
      (hD.comp ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk
        (contDiff_snd.comp contDiff_fst))).clm_apply contDiff_const
    exact contDiff_intervalIntegral_param hI 0 1
  · obtain ⟨r, u⟩ := p
    have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t => f (t * r, u))
        (r • fderiv ℝ f (t * r, u) (1, 0)) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => (t * r, u)) ((r, 0) : ℝ × ℝ) t := by
        have := ((hasDerivAt_id t).mul_const r).prodMk (hasDerivAt_const t u)
        simpa using this
      have h2 := (hdf (t * r, u)).hasFDerivAt.comp_hasDerivAt t h1
      exact h2.congr_deriv (by
        rw [show ((r, 0) : ℝ × ℝ) = r • ((1, 0) : ℝ × ℝ) by simp, map_smul])
    have hint : IntervalIntegrable (fun t => r • fderiv ℝ f (t * r, u) (1, 0)) volume 0 1 := by
      apply Continuous.intervalIntegrable
      exact continuous_const.smul (((hf.continuous_fderiv (by simp)).comp
        ((continuous_id.mul continuous_const).prodMk continuous_const)).clm_apply
        continuous_const)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [one_mul, zero_mul, h0, sub_zero] at this
    simp only [hg]
    rw [← this, intervalIntegral.integral_smul]

/-- **The quotient loses one order of vanishing.** If `f = r • g` with `g` continuous and
`‖f (r, u)‖ ≤ C |r|ʲ⁺¹` near `r = 0`, then `‖g (r, u)‖ ≤ C |r|ʲ` near `r = 0` (at `r = 0` by
continuity). -/
@[tmio T, powerlib_foundation] theorem contDiff_div_fst_of_bound {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ × ℝ → E} (hg : Continuous g)
    (hfg : ∀ p : ℝ × ℝ, f p = p.1 • g p) (j : ℕ) (u C : ℝ)
    (h : ∀ᶠ r in 𝓝 (0:ℝ), ‖f (r, u)‖ ≤ C * |r| ^ (j + 1)) :
    ∀ᶠ r in 𝓝 (0:ℝ), ‖g (r, u)‖ ≤ C * |r| ^ j := by
  have hne : ∀ᶠ r in 𝓝[≠] (0:ℝ), ‖g (r, u)‖ ≤ C * |r| ^ j := by
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with r hr hr0
    have hr0' : 0 < |r| := abs_pos.2 hr0
    rw [hfg, norm_smul, Real.norm_eq_abs, pow_succ] at hr
    have : |r| * ‖g (r, u)‖ ≤ |r| * (C * |r| ^ j) := by linarith
    exact le_of_mul_le_mul_left this hr0'
  have hzero : ‖g (0, u)‖ ≤ C * |(0:ℝ)| ^ j := by
    have hc : Tendsto (fun r : ℝ => ‖g (r, u)‖) (𝓝[≠] 0) (𝓝 ‖g (0, u)‖) :=
      ((hg.comp (Continuous.prodMk continuous_id continuous_const)).norm.tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hb : Tendsto (fun r : ℝ => C * |r| ^ j) (𝓝[≠] 0) (𝓝 (C * |(0:ℝ)| ^ j)) :=
      ((continuous_const.mul (continuous_abs.pow j)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hc hb hne
  rw [eventually_nhdsWithin_iff] at hne
  filter_upwards [hne] with r hr
  by_cases hr0 : r = 0
  · subst hr0; exact hzero
  · exact hr hr0

/-! ### Fibre equations over a parabolic base -/

/-- Along an orbit of a base map with `ρ r ≥ r − K r³` (`K η² ≤ 1/2`) inside `(0, η)`, the sum
of the squared radii is unbounded (`1/r²` grows at most linearly). -/
@[tmio T, powerlib_foundation] private theorem sum_sq_tendsto {ρ : ℝ → ℝ} {η K : ℝ}
    (hK : 0 ≤ K) (hKη : K * η ^ 2 ≤ 1 / 2)
    (hρ : ∀ r ∈ Set.Ioo 0 η, ρ r ∈ Set.Ioo 0 η ∧ r - K * r ^ 3 ≤ ρ r) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Set.Ioo 0 η) (M : ℝ) :
    ∃ j : ℕ, M ≤ ∑ i ∈ Finset.range j, (ρ^[i] r₀) ^ 2 := by
  have horb : ∀ i, ρ^[i] r₀ ∈ Set.Ioo 0 η := by
    intro i; induction i with
    | zero => exact hr₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hρ _ ih).1
  set s₀ := 1 / r₀ ^ 2 with hs₀
  have hs₀p : 0 < s₀ := by rw [hs₀]; have := hr₀.1; positivity
  -- `1 / rᵢ² ≤ s₀ + 6 K i`
  have hinv : ∀ i : ℕ, 1 / (ρ^[i] r₀) ^ 2 ≤ s₀ + 6 * K * i := by
    intro i; induction i with
    | zero => simp [hs₀]
    | succ i ih =>
      set r := ρ^[i] r₀
      have hr := horb i
      have hr' := horb (i + 1)
      rw [Function.iterate_succ_apply'] at hr' ⊢
      obtain ⟨-, hlow⟩ := hρ r hr
      set x := K * r ^ 2 with hx
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 / 2 := by
        have : r ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hr.1.le hr.2.le 2
        calc x = K * r ^ 2 := rfl
          _ ≤ K * η ^ 2 := mul_le_mul_of_nonneg_left this hK
          _ ≤ 1 / 2 := hKη
      have hpos : 0 < r * (1 - x) := mul_pos hr.1 (by linarith)
      have hlow' : r * (1 - x) ≤ ρ r := by rw [hx]; nlinarith [hlow]
      have hsq : (r * (1 - x)) ^ 2 ≤ (ρ r) ^ 2 := pow_le_pow_left₀ hpos.le hlow' 2
      have hpoly : 1 ≤ (1 + 6 * x) * (1 - x) ^ 2 := by
        have := mul_nonneg (mul_nonneg hx0 (by linarith : (0:ℝ) ≤ 1 - 2 * x))
          (by linarith : (0:ℝ) ≤ 4 - 3 * x)
        nlinarith
      have hr2 : 0 < r ^ 2 := by have := hr.1; positivity
      have hρ2 : 0 < (ρ r) ^ 2 := by have := hr'.1; positivity
      have key : 1 / (ρ r) ^ 2 ≤ (1 + 6 * x) / r ^ 2 := by
        rw [div_le_div_iff₀ hρ2 hr2]
        nlinarith [hsq, hpoly]
      have : (1 + 6 * x) / r ^ 2 = 1 / r ^ 2 + 6 * K := by
        have hr0 : r ≠ 0 := ne_of_gt hr.1
        rw [hx]; field_simp
      push_cast
      linarith
  -- comparison with the harmonic series
  set M' := s₀ + 6 * K with hM'
  have hM'p : 0 < M' := by rw [hM']; positivity
  have hterm : ∀ i : ℕ, 1 / M' * (1 / ((i : ℝ) + 1)) ≤ (ρ^[i] r₀) ^ 2 := by
    intro i
    have hr := (horb i).1
    have h1 := hinv i
    have hr2 : 0 < (ρ^[i] r₀) ^ 2 := by positivity
    have h2 : s₀ + 6 * K * i ≤ M' * (i + 1) := by
      rw [hM']; nlinarith [hs₀p, hK, (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    have h3 : 1 / (ρ^[i] r₀) ^ 2 ≤ M' * (i + 1) := h1.trans h2
    rw [div_le_iff₀ hr2] at h3
    rw [one_div_mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hharm := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨j, hj⟩ := (hharm.eventually (eventually_ge_atTop (M * M'))).exists
  refine ⟨j, ?_⟩
  calc M = 1 / M' * (M * M') := by field_simp
    _ ≤ 1 / M' * ∑ i ∈ Finset.range j, (1 / ((i : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
    _ = ∑ i ∈ Finset.range j, 1 / M' * (1 / ((i : ℝ) + 1)) := by rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i

/-- **Comparison along a parabolic base.** Let `ρ` map `(0, η)` into itself with
`ρ r ≥ r − K r³` (`K ≥ 0`, `K η² ≤ 1/2`), `0 ≤ A ≤ 1 − c r²` (`c > 0`), `W` bounded below and
`A · W ∘ ρ ≤ W` on `(0, η)`. Then `W ≥ 0` on `(0, η)`: a negative value would grow by the factor
`1 + c rⱼ²` at each step of the orbit, and `∑ rⱼ² = ∞`. -/
@[tmio T, powerlib_foundation] theorem parabolic_comparison {ρ A W : ℝ → ℝ} {η K c : ℝ}
    (hK : 0 ≤ K) (hKη : K * η ^ 2 ≤ 1 / 2) (hc : 0 < c)
    (hρ : ∀ r ∈ Set.Ioo 0 η, ρ r ∈ Set.Ioo 0 η ∧ r - K * r ^ 3 ≤ ρ r)
    (hA : ∀ r ∈ Set.Ioo 0 η, 0 ≤ A r ∧ A r ≤ 1 - c * r ^ 2)
    (hW : ∃ B, ∀ r ∈ Set.Ioo 0 η, -B ≤ W r)
    (hAW : ∀ r ∈ Set.Ioo 0 η, A r * W (ρ r) ≤ W r) : ∀ r ∈ Set.Ioo 0 η, 0 ≤ W r := by
  intro r₀ hr₀
  by_contra hneg
  push Not at hneg
  obtain ⟨B, hB⟩ := hW
  have horb : ∀ i, ρ^[i] r₀ ∈ Set.Ioo 0 η := by
    intro i; induction i with
    | zero => exact hr₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hρ _ ih).1
  -- one step
  have hstep : ∀ r ∈ Set.Ioo 0 η, W r < 0 → W (ρ r) ≤ W r * (1 + c * r ^ 2) := by
    intro r hr hWr
    obtain ⟨hA0, hA1⟩ := hA r hr
    have hAW' := hAW r hr
    have hle : A r * (1 + c * r ^ 2) ≤ 1 := by
      have : (1 - c * r ^ 2) * (1 + c * r ^ 2) ≤ 1 := by nlinarith [sq_nonneg (c * r ^ 2)]
      have h2 : 0 ≤ 1 + c * r ^ 2 := by positivity
      nlinarith
    by_contra hcon
    push Not at hcon
    have hApos : 0 < A r := by
      rcases eq_or_lt_of_le hA0 with h | h
      · rw [← h, zero_mul] at hAW'; linarith
      · exact h
    have : A r * (W r * (1 + c * r ^ 2)) < A r * W (ρ r) := mul_lt_mul_of_pos_left hcon hApos
    nlinarith
  -- along the orbit
  have hgrow : ∀ j : ℕ, W (ρ^[j] r₀) ≤ W r₀ * (1 + c * ∑ i ∈ Finset.range j, (ρ^[i] r₀) ^ 2) := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      set S := ∑ i ∈ Finset.range j, (ρ^[i] r₀) ^ 2
      have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hneg' : W (ρ^[j] r₀) < 0 := by
        have : W r₀ * (1 + c * S) ≤ W r₀ := by nlinarith [mul_nonneg hc.le hS]
        linarith
      have h1 := hstep _ (horb j) hneg'
      rw [Function.iterate_succ_apply', Finset.sum_range_succ]
      have ht : 0 ≤ c * (ρ^[j] r₀) ^ 2 := by positivity
      have h2 : W (ρ^[j] r₀) * (1 + c * (ρ^[j] r₀) ^ 2) ≤
          W r₀ * (1 + c * S) * (1 + c * (ρ^[j] r₀) ^ 2) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have h3 : W r₀ * (1 + c * S) * (1 + c * (ρ^[j] r₀) ^ 2) ≤
          W r₀ * (1 + c * (S + (ρ^[j] r₀) ^ 2)) := by
        nlinarith [mul_nonneg (mul_nonneg hc.le hS) ht]
      linarith
  obtain ⟨j, hj⟩ := sum_sq_tendsto hK hKη hρ hr₀ ((B / (-W r₀) + 1) / c)
  have h1 := hgrow j
  have h2 := hB _ (horb j)
  have hcS : B / (-W r₀) + 1 ≤ c * ∑ i ∈ Finset.range j, (ρ^[i] r₀) ^ 2 := by
    rw [div_le_iff₀ hc] at hj; linarith
  have hWn : 0 < -W r₀ := by linarith
  have : W r₀ * (1 + c * ∑ i ∈ Finset.range j, (ρ^[i] r₀) ^ 2) < -B := by
    have hW0 : W r₀ ≠ 0 := ne_of_lt hneg
    have h3 : (B / (-W r₀) + 1) * (-W r₀) = B + -W r₀ := by field_simp; ring
    nlinarith
  linarith

/-- **Bounded solutions of the fibre equation inherit the order of the source.** If `ρ` maps
`(0, η)` into itself with `r − K r³ ≤ ρ r ≤ r`, `0 ≤ A ≤ 1 − c r²`, and the bounded `S` solves
`S r = A r · S (ρ r) + B r` with `|B r| ≤ C r^{k+2}`, then `|S r| ≤ (C / c) r^k` on `(0, η)`. -/
@[tmio T, powerlib_foundation] theorem parabolic_bound {ρ A B S : ℝ → ℝ} {η K c C : ℝ} {k : ℕ}
    (hK : 0 ≤ K) (hKη : K * η ^ 2 ≤ 1 / 2) (hc : 0 < c) (hC : 0 ≤ C)
    (hρ : ∀ r ∈ Set.Ioo 0 η, ρ r ∈ Set.Ioo 0 η ∧ r - K * r ^ 3 ≤ ρ r ∧ ρ r ≤ r)
    (hA : ∀ r ∈ Set.Ioo 0 η, 0 ≤ A r ∧ A r ≤ 1 - c * r ^ 2)
    (hS : ∃ M, ∀ r ∈ Set.Ioo 0 η, |S r| ≤ M)
    (hB : ∀ r ∈ Set.Ioo 0 η, |B r| ≤ C * r ^ (k + 2))
    (heq : ∀ r ∈ Set.Ioo 0 η, S r = A r * S (ρ r) + B r) :
    ∀ r ∈ Set.Ioo 0 η, |S r| ≤ C / c * r ^ k := by
  have hW := parabolic_comparison (W := fun r => C / c * r ^ k - |S r|) hK hKη hc
    (fun r hr => ⟨(hρ r hr).1, (hρ r hr).2.1⟩) hA
    (by
      obtain ⟨M, hM⟩ := hS
      refine ⟨M, fun r hr => ?_⟩
      have h1 := hM r hr
      have h2 : 0 ≤ C / c * r ^ k := by have := hr.1; positivity
      linarith)
    (fun r hr => by
      obtain ⟨hρI, -, hρr⟩ := hρ r hr
      obtain ⟨hA0, hA1⟩ := hA r hr
      have hpow : (ρ r) ^ k ≤ r ^ k := pow_le_pow_left₀ hρI.1.le hρr k
      have hS' : |S r| ≤ A r * |S (ρ r)| + |B r| := by
        rw [heq r hr]
        calc |A r * S (ρ r) + B r| ≤ |A r * S (ρ r)| + |B r| := abs_add_le _ _
          _ = A r * |S (ρ r)| + |B r| := by rw [abs_mul, abs_of_nonneg hA0]
      have hBr := hB r hr
      have hCc : 0 ≤ C / c := div_nonneg hC hc.le
      have hk : C / c * (1 - c * r ^ 2) * r ^ k = C / c * r ^ k - C * r ^ (k + 2) := by
        field_simp; ring
      have h1 : A r * (C / c * (ρ r) ^ k) ≤ (1 - c * r ^ 2) * (C / c * r ^ k) := by
        have hρk : 0 ≤ (ρ r) ^ k := pow_nonneg hρI.1.le k
        calc A r * (C / c * (ρ r) ^ k) ≤ A r * (C / c * r ^ k) := by gcongr
          _ ≤ (1 - c * r ^ 2) * (C / c * r ^ k) := by
            apply mul_le_mul_of_nonneg_right hA1; have := hr.1; positivity
      show A r * (C / c * (ρ r) ^ k - |S (ρ r)|) ≤ C / c * r ^ k - |S r|
      nlinarith)
  intro r hr
  have := hW r hr
  linarith

/-- **Limit of a bounded solution.** If moreover `A = 1 − c r² + o(r²)` and `B = β r² + o(r²)`
at `0⁺` (`c > 0`), the bounded solution `S` of `S = A · S ∘ ρ + B` tends to `β / c` at `0⁺`
(apply `parabolic_bound` with `k = 0` to `S − β / c` on short intervals). -/
@[tmio T, powerlib_foundation] theorem parabolic_limit {ρ A B S : ℝ → ℝ} {η K c β : ℝ}
    (hη : 0 < η) (hK : 0 ≤ K) (hKη : K * η ^ 2 ≤ 1 / 2) (hc : 0 < c)
    (hρ : ∀ r ∈ Set.Ioo 0 η, ρ r ∈ Set.Ioo 0 η ∧ r - K * r ^ 3 ≤ ρ r ∧ ρ r ≤ r)
    (hA0 : ∀ r ∈ Set.Ioo 0 η, 0 ≤ A r)
    (hA : (fun r => A r - (1 - c * r ^ 2)) =o[𝓝[>] 0] fun r => r ^ 2)
    (hB : (fun r => B r - β * r ^ 2) =o[𝓝[>] 0] fun r => r ^ 2)
    (hS : ∃ M, ∀ r ∈ Set.Ioo 0 η, |S r| ≤ M)
    (heq : ∀ r ∈ Set.Ioo 0 η, S r = A r * S (ρ r) + B r) :
    Tendsto S (𝓝[>] 0) (𝓝 (β / c)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- the source of `T = S − β / c` is `o(r²)`
  set ε' := ε * c / 4 with hε'
  have hε'p : 0 < ε' := by rw [hε']; positivity
  have hA' := hA.def (show 0 < c / 2 by positivity)
  have hBt := (hB.add (hA.const_mul_left (β / c))).def hε'p
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), r < η ∧ |A r - (1 - c * r ^ 2)| ≤ c / 2 * r ^ 2 ∧
      |B r - β * r ^ 2 + β / c * (A r - (1 - c * r ^ 2))| ≤ ε' * r ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hη), hA', hBt] with r h1 h2 h3
    simp only [Real.norm_eq_abs, abs_pow, sq_abs] at h2 h3
    exact ⟨h1, by simpa [abs_of_nonneg (sq_nonneg r)] using h2, by simpa using h3⟩
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  set δ₁ := min δ η with hδ₁
  have hδ₁p : 0 < δ₁ := lt_min hδ hη
  have hin : ∀ r ∈ Set.Ioo 0 δ₁, r ∈ Set.Ioo 0 η := fun r hr =>
    ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  have hprop : ∀ r ∈ Set.Ioo 0 δ₁, |A r - (1 - c * r ^ 2)| ≤ c / 2 * r ^ 2 ∧
      |B r - β * r ^ 2 + β / c * (A r - (1 - c * r ^ 2))| ≤ ε' * r ^ 2 := fun r hr =>
    (hsub ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩).2
  obtain ⟨M, hM⟩ := hS
  have hbd := parabolic_bound (ρ := ρ) (A := A) (S := fun r => S r - β / c)
    (B := fun r => B r - β * r ^ 2 + β / c * (A r - (1 - c * r ^ 2))) (η := δ₁) (K := K)
    (c := c / 2) (C := ε') (k := 0) hK
    (by
      have : δ₁ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hδ₁p.le (min_le_right _ _) 2
      nlinarith)
    (by positivity) hε'p.le
    (fun r hr => by
      obtain ⟨h1, h2, h3⟩ := hρ r (hin r hr)
      exact ⟨⟨h1.1, h3.trans_lt hr.2⟩, h2, h3⟩)
    (fun r hr => by
      refine ⟨hA0 r (hin r hr), ?_⟩
      have := (abs_le.1 (hprop r hr).1).2
      linarith)
    ⟨M + |β / c|, fun r hr => by
      have := hM r (hin r hr)
      calc |S r - β / c| ≤ |S r| + |β / c| := abs_sub _ _
        _ ≤ M + |β / c| := by linarith⟩
    (fun r hr => by simpa using (hprop r hr).2)
    (fun r hr => by
      rw [heq r (hin r hr)]
      field_simp
      ring)
  refine ⟨δ₁, hδ₁p, fun r hr hrd => ?_⟩
  have hr' : r ∈ Set.Ioo 0 δ₁ := ⟨hr, by simpa [abs_of_pos (show (0:ℝ) < r from hr)] using hrd⟩
  have := hbd r hr'
  rw [Real.dist_eq]
  simp only [pow_zero, mul_one] at this
  calc |S r - β / c| ≤ ε' / (c / 2) := this
    _ = ε / 2 := by rw [hε']; field_simp; ring
    _ < ε := by linarith

/-- `(ρ / r)ᵏ = 1 − k a r² + o(r²)` when `ρ / r = 1 − a r² + o(r²)`. -/
@[tmio T, powerlib_foundation] private theorem ratio_pow_expand {q : ℝ → ℝ} {a : ℝ}
    (hq : (fun r => q r - (1 - a * r ^ 2)) =o[𝓝[>] 0] fun r => r ^ 2) :
    ∀ k : ℕ, (fun r => q r ^ k - (1 - k * a * r ^ 2)) =o[𝓝[>] 0] fun r => r ^ 2 := by
  have hr2 : (fun r : ℝ => r ^ 2) =O[𝓝[>] 0] fun _ => (1:ℝ) := by
    have : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_pow 2).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    exact this.isBigO_one ℝ
  have hr4 : (fun r : ℝ => r ^ 2 * r ^ 2) =o[𝓝[>] 0] fun r => r ^ 2 := by
    have h0 : (fun r : ℝ => r ^ 2) =o[𝓝[>] 0] fun _ => (1:ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      have := ((continuous_pow 2).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    simpa using h0.mul_isBigO (Asymptotics.isBigO_refl (fun r : ℝ => r ^ 2) _)
  have hqO : q =O[𝓝[>] 0] fun _ => (1:ℝ) := by
    have h1 : (fun r => 1 - a * r ^ 2) =O[𝓝[>] 0] fun _ => (1:ℝ) :=
      (Asymptotics.isBigO_const_const 1 one_ne_zero _).sub (hr2.const_mul_left a)
    have := (hq.isBigO.trans hr2).add h1
    simpa using this
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (fun r => q r ^ (k + 1) - (1 - ((k + 1 : ℕ) : ℝ) * a * r ^ 2)) =
        fun r => (q r ^ k - (1 - k * a * r ^ 2)) * q r +
          (q r - (1 - a * r ^ 2)) * (1 - k * a * r ^ 2) + (k * a ^ 2) * (r ^ 2 * r ^ 2) := by
      funext r; push_cast; ring
    rw [e]
    have h1 : (fun r => 1 - k * a * r ^ 2) =O[𝓝[>] 0] fun _ => (1:ℝ) :=
      (Asymptotics.isBigO_const_const 1 one_ne_zero _).sub (hr2.const_mul_left _)
    have p1 := (ih.mul_isBigO hqO).congr (fun _ => rfl) (fun _ => mul_one _)
    have p2 := (hq.mul_isBigO h1).congr (fun _ => rfl) (fun _ => mul_one _)
    exact (p1.add p2).add (hr4.const_mul_left (k * a ^ 2))

/-- **The limit of `S / rᵏ`.** If the base is `ρ = r − a r³ + o(r³)`, `A = 1 − b r² + o(r²)`
and `B = β r^{k+2} + o(r^{k+2})` (with `c = b + a k > 0`), then the bounded solution `S` of
`S = A · S ∘ ρ + B` satisfies `S r / rᵏ → β / (b + a k)` at `0⁺`: the non-resonant coefficient.
`T = S / rᵏ` solves `T = A (ρ / r)ᵏ · T ∘ ρ + B / rᵏ` with `A (ρ / r)ᵏ = 1 − (b + a k) r² + o(r²)`
(`parabolic_bound` gives `|S| ≤ C rᵏ`, so `T` is bounded, then `parabolic_limit`). -/
@[tmio T, powerlib_foundation] theorem parabolic_limit_pow {ρ A B S : ℝ → ℝ} {η K a b β : ℝ}
    {k : ℕ} (hη : 0 < η) (hK : 0 ≤ K) (hKη : K * η ^ 2 ≤ 1 / 2) (hb : 0 < b)
    (hc : 0 < b + a * k)
    (hρ : ∀ r ∈ Set.Ioo 0 η, ρ r ∈ Set.Ioo 0 η ∧ r - K * r ^ 3 ≤ ρ r ∧ ρ r ≤ r)
    (hρa : (fun r => ρ r - (r - a * r ^ 3)) =o[𝓝[>] 0] fun r => r ^ 3)
    (hA0 : ∀ r ∈ Set.Ioo 0 η, 0 ≤ A r)
    (hA : (fun r => A r - (1 - b * r ^ 2)) =o[𝓝[>] 0] fun r => r ^ 2)
    (hB : (fun r => B r - β * r ^ (k + 2)) =o[𝓝[>] 0] fun r => r ^ (k + 2))
    (hS : ∃ M, ∀ r ∈ Set.Ioo 0 η, |S r| ≤ M)
    (heq : ∀ r ∈ Set.Ioo 0 η, S r = A r * S (ρ r) + B r) :
    Tendsto (fun r => S r / r ^ k) (𝓝[>] 0) (𝓝 (β / (b + a * k))) := by
  -- a short interval with `A ≤ 1 − (b/2) r²` and `|B| ≤ (|β| + 1) r^{k+2}`
  have hA' := hA.def (show 0 < b / 2 by positivity)
  have hB' := hB.def one_pos
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), |A r - (1 - b * r ^ 2)| ≤ b / 2 * r ^ 2 ∧
      |B r - β * r ^ (k + 2)| ≤ 1 * r ^ (k + 2) := by
    filter_upwards [hA', hB', self_mem_nhdsWithin] with r h1 h2 hr
    have hr0 : (0:ℝ) < r := hr
    simp only [Real.norm_eq_abs] at h1 h2
    rw [abs_of_pos (pow_pos hr0 2)] at h1
    rw [abs_of_pos (pow_pos hr0 (k + 2))] at h2
    exact ⟨h1, h2⟩
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  set δ₁ := min δ η with hδ₁
  have hδ₁p : 0 < δ₁ := lt_min hδ hη
  have hin : ∀ r ∈ Set.Ioo 0 δ₁, r ∈ Set.Ioo 0 η := fun r hr =>
    ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  have hprop : ∀ r ∈ Set.Ioo 0 δ₁, |A r - (1 - b * r ^ 2)| ≤ b / 2 * r ^ 2 ∧
      |B r - β * r ^ (k + 2)| ≤ 1 * r ^ (k + 2) := fun r hr =>
    hsub ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hKδ : K * δ₁ ^ 2 ≤ 1 / 2 := by
    have : δ₁ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hδ₁p.le (min_le_right _ _) 2
    nlinarith
  have hρδ : ∀ r ∈ Set.Ioo 0 δ₁, ρ r ∈ Set.Ioo 0 δ₁ ∧ r - K * r ^ 3 ≤ ρ r ∧ ρ r ≤ r :=
    fun r hr => by
      obtain ⟨h1, h2, h3⟩ := hρ r (hin r hr)
      exact ⟨⟨h1.1, h3.trans_lt hr.2⟩, h2, h3⟩
  obtain ⟨M, hM⟩ := hS
  have hbd := parabolic_bound (S := S) (B := B) (η := δ₁) (c := b / 2) (C := |β| + 1) (k := k)
    hK hKδ (by positivity) (by positivity) hρδ
    (fun r hr => ⟨hA0 r (hin r hr), by have := (abs_le.1 (hprop r hr).1).2; linarith⟩)
    ⟨M, fun r hr => hM r (hin r hr)⟩
    (fun r hr => by
      have h1 := (hprop r hr).2
      have h2 : |β * r ^ (k + 2)| = |β| * r ^ (k + 2) := by
        rw [abs_mul, abs_of_pos (pow_pos hr.1 _)]
      calc |B r| ≤ |B r - β * r ^ (k + 2)| + |β * r ^ (k + 2)| := by
            have := abs_sub_abs_le_abs_sub (B r) (β * r ^ (k + 2)); linarith
        _ ≤ (|β| + 1) * r ^ (k + 2) := by rw [h2]; linarith)
    (fun r hr => heq r (hin r hr))
  -- the rescaled equation
  have hq : (fun r => ρ r / r - (1 - a * r ^ 2)) =o[𝓝[>] 0] fun r => r ^ 2 := by
    have h1 := (Asymptotics.isBigO_refl (fun r : ℝ => r⁻¹) (𝓝[>] 0)).mul_isLittleO hρa
    refine h1.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have : (r : ℝ) ≠ 0 := ne_of_gt hr
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have : (r : ℝ) ≠ 0 := ne_of_gt hr
      field_simp
  have hqk := ratio_pow_expand hq k
  have hAt : (fun r => A r * (ρ r / r) ^ k - (1 - (b + a * k) * r ^ 2)) =o[𝓝[>] 0]
      fun r => r ^ 2 := by
    have hr2 : (fun r : ℝ => r ^ 2) =O[𝓝[>] 0] fun _ => (1:ℝ) := by
      have : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have := ((continuous_pow 2).tendsto (0:ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using this
      exact this.isBigO_one ℝ
    have hr4 : (fun r : ℝ => r ^ 2 * r ^ 2) =o[𝓝[>] 0] fun r => r ^ 2 := by
      have h0 : (fun r : ℝ => r ^ 2) =o[𝓝[>] 0] fun _ => (1:ℝ) := by
        rw [Asymptotics.isLittleO_one_iff]
        have := ((continuous_pow 2).tendsto (0:ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using this
      simpa using h0.mul_isBigO (Asymptotics.isBigO_refl (fun r : ℝ => r ^ 2) _)
    have hqkO : (fun r => (ρ r / r) ^ k) =O[𝓝[>] 0] fun _ => (1:ℝ) := by
      have h1 : (fun r => 1 - (k : ℝ) * a * r ^ 2) =O[𝓝[>] 0] fun _ => (1:ℝ) :=
        (Asymptotics.isBigO_const_const 1 one_ne_zero _).sub (hr2.const_mul_left _)
      simpa using (hqk.isBigO.trans hr2).add h1
    have e : (fun r => A r * (ρ r / r) ^ k - (1 - (b + a * k) * r ^ 2)) =
        fun r => (A r - (1 - b * r ^ 2)) * (ρ r / r) ^ k +
          ((ρ r / r) ^ k - (1 - k * a * r ^ 2)) + (-b) * (r ^ 2 * ((ρ r / r) ^ k - 1)) := by
      funext r; ring
    rw [e]
    have h3 : (fun r => r ^ 2 * ((ρ r / r) ^ k - 1)) =o[𝓝[>] 0] fun r => r ^ 2 := by
      have hk1 : (fun r => (ρ r / r) ^ k - 1) =o[𝓝[>] 0] fun _ => (1:ℝ) := by
        have e2 : (fun r => (ρ r / r) ^ k - 1) =
            fun r => ((ρ r / r) ^ k - (1 - k * a * r ^ 2)) + (-(k * a)) * r ^ 2 := by
          funext r; ring
        rw [e2]
        have h0 : (fun r : ℝ => r ^ 2) =o[𝓝[>] 0] fun _ => (1:ℝ) := by
          rw [Asymptotics.isLittleO_one_iff]
          have := ((continuous_pow 2).tendsto (0:ℝ)).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi 0))
          simpa using this
        exact (hqk.trans_isBigO hr2).add (h0.const_mul_left _)
      exact ((Asymptotics.isBigO_refl (fun r : ℝ => r ^ 2) (𝓝[>] 0)).mul_isLittleO hk1).congr
        (fun _ => rfl) (fun _ => mul_one _)
    have p1 := (hA.mul_isBigO hqkO).congr (fun _ => rfl) (fun _ => mul_one _)
    exact (p1.add hqk).add (h3.const_mul_left (-b))
  have hBt : (fun r => B r / r ^ k - β * r ^ 2) =o[𝓝[>] 0] fun r => r ^ 2 := by
    have h1 := (Asymptotics.isBigO_refl (fun r : ℝ => (r ^ k)⁻¹) (𝓝[>] 0)).mul_isLittleO hB
    refine h1.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have : (r : ℝ) ≠ 0 := ne_of_gt hr
      field_simp; ring
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have : (r : ℝ) ≠ 0 := ne_of_gt hr
      field_simp; ring
  exact parabolic_limit (ρ := ρ) (A := fun r => A r * (ρ r / r) ^ k) (B := fun r => B r / r ^ k)
    (S := fun r => S r / r ^ k) (η := δ₁) hδ₁p hK hKδ hc hρδ
    (fun r hr => mul_nonneg (hA0 r (hin r hr)) (pow_nonneg (div_nonneg
      (hρδ r hr).1.1.le hr.1.le) k))
    hAt hBt
    ⟨(|β| + 1) / (b / 2), fun r hr => by
      have h1 := hbd r hr
      rw [abs_div, abs_of_pos (pow_pos hr.1 k), div_le_iff₀ (pow_pos hr.1 k)]
      exact h1⟩
    (fun r hr => by
      have hr0 : r ≠ 0 := ne_of_gt hr.1
      have hρ0 : ρ r ≠ 0 := ne_of_gt (hρδ r hr).1.1
      rw [heq r (hin r hr), add_div, div_pow]
      congr 1
      field_simp)

/-! ### The rectified class -/

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **The rectified class: `φ` is `Cⁿ` up to `0` and `Cⁿ⁺¹` inside.** In the setting of
`resonance14_fast_curve`, let `U − cplx` be of class `Cⁿ⁺¹` (`1 ≤ n ≤ ∞`) and let the
coordinate `U` rectify the fast set along the fast direction `ζ`: points `y` near `0` with
`Im (ζ̄ U y) = 0 < Re (ζ̄ U y)` are fast. Then there are `r₁ > 0` and `φ` with `φ 0 = 0`, `φ` of
class `Cⁿ` on `(−r₁, r₁)` (hence on `[0, r₁)`) and `Cⁿ⁺¹` on `(0, r₁)`, describing the fast set
on `(0, r₁)`, and `r |τ − φ r| ≤ 2 |Im (ζ̄ U (r ζ (1 + iτ)))| ≤ 4 r |τ − φ r|`: the jet of `φ` at
`0` is fixed by the jet of `U`. Proof: `Im (ζ̄ U (r ζ (1 + iτ))) = r Φ (r, τ)` with
`Φ (r, τ) = τ + g (r, τ)`, `g` of class `Cⁿ`, `g (0, ·) = 0` (one Hadamard division of the
second-order remainder); `∂τΦ ∈ (1/2, 3/2)` near `{0} × [−1, 1]`, so `Φ (r, ·)` has exactly one
zero `φ r`, and the implicit function theorem (`contDiffAt_of_unique_zero`) at every point. -/
@[tmio T, powerlib_foundation] theorem resonance14_fast_curve_contDiff_rectified
    {F : ℝ² → ℝ²} {U : ℝ² → ℂ} {μ c d c₂ e₁ e₀ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (hUx : (fun x => U x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2)
    (hD : (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) =O[𝓝 0] fun x => ‖x‖ ^ 6)
    (hFx : F =O[𝓝 0] fun x => ‖x‖)
    (hl : (conj μ * c).re < 0) (hdc : ‖d‖ = ‖c‖) (hΛ : 0 < r14BoundaryCoeff c d c₂ e₁ e₀)
    (hFc : Continuous F) (hUc : Continuous U)
    (hDL : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U (F x') - nf14 μ c d c₂ e₁ e₀ (U x')) - (U (F x) - nf14 μ c d c₂ e₁ e₀ (U x))‖ ≤
        K * max ‖x‖ ‖x'‖ ^ 5 * ‖U x' - U x‖)
    (hUL : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ ≤ K * max ‖x‖ ‖x'‖ * ‖x' - x‖)
    {n : ℕ∞} (hn : 1 ≤ n) (hV : ContDiff ℝ (n + 1) (fun x => U x - Map.cplx x))
    (ζ : ℂ) (hζ : μ ^ 2 * conj c / d * ζ ^ 4 = 1)
    (hrect : ∃ ε > 0, ∀ y : ℝ², ‖y‖ < ε → (conj ζ * U y).im = 0 → 0 < (conj ζ * U y).re →
      ∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
        lam * quartic (-c / d) (U (F^[j] y))) :
    ∃ r₁ > 0, ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ ContDiffOn ℝ n φ (Set.Ioo (-r₁) r₁) ∧
      ContDiffOn ℝ (n + 1) φ (Set.Ioo 0 r₁) ∧
      (∀ r ∈ Set.Ioo 0 r₁, φ r ∈ Set.Icc (-1 : ℝ) 1 ∧
        ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
          ((∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) ≤
            lam * quartic (-c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))))) ↔
            τ = φ r)) ∧
      ∀ r ∈ Set.Ioo 0 r₁, ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
        r * |τ - φ r| ≤
          2 * |(conj ζ * U (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))).im| ∧
        2 * |(conj ζ * U (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))).im| ≤
          4 * r * |τ - φ r| := by
  obtain ⟨r₀, hr₀, hcurve⟩ := resonance14_fast_curve hμ h4 hUx hD hFx hl hdc hΛ hFc hUc hDL hUL
  obtain ⟨φ₀, -, -, -, -, -, -, hφchar⟩ := hcurve ζ hζ
  have hc0 : c ≠ 0 := fun h => by rw [h, mul_zero, Complex.zero_re] at hl; exact lt_irrefl _ hl
  have hζn : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ
    have hηn : ‖μ ^ 2 * conj c / d‖ = 1 := by
      rw [norm_div, norm_mul, norm_pow, hμ, Complex.norm_conj, hdc, one_pow, one_mul,
        div_self (norm_ne_zero_iff.2 hc0)]
    rw [norm_mul, hηn, one_mul, norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  have hζζ : conj ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζn]; norm_num
  set V : ℝ² → ℂ := fun x => U x - Map.cplx x with hVdef
  -- the segment map and `f`
  set P : ℝ × ℝ → ℝ² := fun p => Map.ofCplx ((p.1 : ℂ) * ζ * (1 + (p.2 : ℂ) * Complex.I))
    with hP
  have hPc : ContDiff ℝ ⊤ P := by
    have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (p.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    exact Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.comp
      ((h1.mul contDiff_const).mul (contDiff_const.add (h2.mul contDiff_const)))
  set f : ℝ × ℝ → ℝ := fun p => (conj ζ * V (P p)).im with hf
  have hfc : ContDiff ℝ (n + 1) f :=
    Complex.imCLM.contDiff.comp (contDiff_const.mul (hV.comp (hPc.of_le le_top)))
  have hV0 : V 0 = 0 := by
    obtain ⟨K, hK⟩ := hUx.bound
    have := hK.self_of_nhds
    simpa using this
  have hP0 : ∀ τ, P (0, τ) = 0 := fun τ => by simp [hP, Map.ofCplx]
  have hf0 : ∀ τ, f (0, τ) = 0 := fun τ => by simp [hf, hP0, hV0]
  have hPn : ∀ r τ : ℝ, ‖P (r, τ)‖ = |r| * ‖(1 : ℂ) + (τ : ℂ) * Complex.I‖ := fun r τ => by
    rw [hP, Map.norm_ofCplx, norm_mul, norm_mul, Complex.norm_real, hζn, mul_one,
      Real.norm_eq_abs]
  obtain ⟨K₀, hK₀⟩ := hUx.bound
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1 hK₀
  have hVb : ∀ x : ℝ², ‖x‖ < ε₀ → ‖V x‖ ≤ K₀ * ‖x‖ ^ 2 := fun x hx => by
    have := hball (show dist x 0 < ε₀ by simpa using hx)
    simpa using this
  -- one division: `f = r g`
  have e1 : (n + 1 : WithTop ℕ∞) = ((n : ℕ∞) : WithTop ℕ∞) + 1 := rfl
  obtain ⟨g, hgc, hfg⟩ := contDiff_div_fst hfc hf0
  have hfg' : ∀ r τ : ℝ, f (r, τ) = r * g (r, τ) := fun r τ => by simpa using hfg (r, τ)
  -- `g (0, ·) = 0`
  have hw2 : ∀ τ : ℝ, ‖(1 : ℂ) + (τ : ℂ) * Complex.I‖ ≤ 1 + |τ| := fun τ => by
    calc _ ≤ ‖(1 : ℂ)‖ + ‖(τ : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 1 + |τ| := by simp
  have hg0 : ∀ τ, g (0, τ) = 0 := by
    intro τ
    set w := ‖(1 : ℂ) + (τ : ℂ) * Complex.I‖
    have hb : ∀ᶠ r in 𝓝 (0:ℝ), ‖f (r, τ)‖ ≤ K₀ * w ^ 2 * |r| ^ (1 + 1) := by
      have hlim : Tendsto (fun r : ℝ => |r| * w) (𝓝 0) (𝓝 (|(0:ℝ)| * w)) :=
        (continuous_abs.mul continuous_const).tendsto 0
      simp only [abs_zero, zero_mul] at hlim
      filter_upwards [hlim.eventually (gt_mem_nhds hε₀)] with r hr
      have h1 := hVb (P (r, τ)) (by rw [hPn]; exact hr)
      have h2 : ‖f (r, τ)‖ ≤ ‖V (P (r, τ))‖ := by
        simp only [hf, Real.norm_eq_abs]
        calc |(conj ζ * V (P (r, τ))).im| ≤ ‖conj ζ * V (P (r, τ))‖ := Complex.abs_im_le_norm _
          _ = ‖V (P (r, τ))‖ := by rw [norm_mul, Complex.norm_conj, hζn, one_mul]
      rw [hPn] at h1
      calc ‖f (r, τ)‖ ≤ K₀ * (|r| * w) ^ 2 := h2.trans h1
        _ = K₀ * w ^ 2 * |r| ^ (1 + 1) := by ring
    have := (contDiff_div_fst_of_bound hgc.continuous hfg 1 τ _ hb).self_of_nhds
    simpa using this
  -- the defining function
  set Φ : ℝ × ℝ → ℝ := fun p => p.2 + g p with hΦ
  have hΦc : ContDiff ℝ n Φ := contDiff_snd.add hgc
  have hIm : ∀ r τ : ℝ, (conj ζ * U (P (r, τ))).im = r * Φ (r, τ) := by
    intro r τ
    have hU : U (P (r, τ)) = (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I) + V (P (r, τ)) := by
      simp only [hVdef, hP, Map.cplx_ofCplx]; ring
    have e : conj ζ * U (P (r, τ)) = (r : ℂ) * (1 + (τ : ℂ) * Complex.I) +
        conj ζ * V (P (r, τ)) := by
      rw [hU]; linear_combination (r : ℂ) * (1 + (τ : ℂ) * Complex.I) * hζζ
    have hfi : (conj ζ * V (P (r, τ))).im = r * g (r, τ) := hfg' r τ
    rw [e, Complex.add_im, hfi]
    simp [hΦ]; ring
  have hRe : ∀ r τ : ℝ, r - ‖V (P (r, τ))‖ ≤ (conj ζ * U (P (r, τ))).re := by
    intro r τ
    have hU : U (P (r, τ)) = (r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I) + V (P (r, τ)) := by
      simp only [hVdef, hP, Map.cplx_ofCplx]; ring
    have e : conj ζ * U (P (r, τ)) = (r : ℂ) * (1 + (τ : ℂ) * Complex.I) +
        conj ζ * V (P (r, τ)) := by
      rw [hU]; linear_combination (r : ℂ) * (1 + (τ : ℂ) * Complex.I) * hζζ
    rw [e, Complex.add_re]
    have h1 : -‖V (P (r, τ))‖ ≤ (conj ζ * V (P (r, τ))).re := by
      have := Complex.abs_re_le_norm (conj ζ * V (P (r, τ)))
      rw [norm_mul, Complex.norm_conj, hζn, one_mul] at this
      linarith [neg_abs_le (conj ζ * V (P (r, τ))).re]
    have h2 : ((r : ℂ) * (1 + (τ : ℂ) * Complex.I)).re = r := by simp
    linarith
  -- the `τ`-derivative of `g`
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by
    intro h; have : n = 0 := by exact_mod_cast h
    rw [this] at hn; exact absurd hn (by norm_num)
  have hgd : Differentiable ℝ g := hgc.differentiable hn0
  set G₂ : ℝ × ℝ → ℝ := fun p => fderiv ℝ g p (0, 1) with hG₂
  have hG₂c : Continuous G₂ :=
    (hgc.continuous_fderiv hn0).clm_apply continuous_const
  have hgτ : ∀ r τ : ℝ, HasDerivAt (fun τ => g (r, τ)) (G₂ (r, τ)) τ := by
    intro r τ
    have h := (hgd (r, τ)).hasFDerivAt.comp τ (hasFDerivAt_prodMk_right r τ)
    exact h.hasDerivAt
  have hG₂0 : ∀ τ, G₂ (0, τ) = 0 := by
    intro τ
    have h1 := hgτ 0 τ
    have hfun : (fun τ => g (0, τ)) = fun _ => (0:ℝ) := funext hg0
    rw [hfun] at h1
    exact h1.unique (hasDerivAt_const τ 0)
  -- a tube around `{0} × [−1, 1]`
  obtain ⟨uS, vS, huo, hvo, hu0, hvI, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:ℝ))) (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    (n := {p : ℝ × ℝ | |G₂ p| < 1 / 2 ∧ |g p| < 1 / 4})
    (((continuous_abs.comp hG₂c).isOpen_preimage _ isOpen_Iio).inter
      ((continuous_abs.comp hgc.continuous).isOpen_preimage _ isOpen_Iio))
    (by
      rintro ⟨r, τ⟩ ⟨hr, -⟩
      rw [Set.mem_singleton_iff] at hr
      subst hr
      simp [hG₂0, hg0])
  obtain ⟨δ₀, hδ₀, hδball⟩ := Metric.isOpen_iff.1 huo 0 (hu0 rfl)
  have htube : ∀ r τ : ℝ, |r| < δ₀ → τ ∈ Set.Icc (-1 : ℝ) 1 →
      |G₂ (r, τ)| < 1 / 2 ∧ |g (r, τ)| < 1 / 4 := by
    intro r τ hr hτ
    exact huv ⟨hδball (by simpa using hr), hvI hτ⟩
  -- monotonicity of `Φ (r, ·)` with slopes in `[1/2, 3/2]`
  have hslope : ∀ r : ℝ, |r| < δ₀ → ∀ τ ∈ Set.Icc (-1 : ℝ) 1, ∀ τ' ∈ Set.Icc (-1 : ℝ) 1,
      τ' ≤ τ → (τ - τ') / 2 ≤ Φ (r, τ) - Φ (r, τ') ∧ Φ (r, τ) - Φ (r, τ') ≤ 3 / 2 * (τ - τ') := by
    intro r hr τ hτ τ' hτ' hle
    have hcont : ContinuousOn (fun t => Φ (r, t)) (Set.Icc (-1) 1) :=
      (hΦc.continuous.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn
    have hder : ∀ t ∈ interior (Set.Icc (-1 : ℝ) 1),
        HasDerivWithinAt (fun t => Φ (r, t)) (1 + G₂ (r, t)) (interior (Set.Icc (-1) 1)) t :=
      fun t _ => ((hasDerivAt_id t).add (hgτ r t)).hasDerivWithinAt
    have hint : ∀ t ∈ interior (Set.Icc (-1 : ℝ) 1), |G₂ (r, t)| < 1 / 2 := fun t ht =>
      (htube r t hr (interior_subset ht)).1
    have m1 : MonotoneOn (fun t => Φ (r, t) - t / 2) (Set.Icc (-1) 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (hcont.sub (continuousOn_id.div_const 2)) (f' := fun t => 1 + G₂ (r, t) - 1 / 2)
        (fun t ht => (hder t ht).sub ((hasDerivAt_id t).div_const 2).hasDerivWithinAt) ?_
      intro t ht; have := (abs_lt.1 (hint t ht)).1; linarith
    have m2 : MonotoneOn (fun t => 3 / 2 * t - Φ (r, t)) (Set.Icc (-1) 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        ((continuousOn_id.const_smul (3 / 2 : ℝ)).sub hcont)
        (f' := fun t => 3 / 2 - (1 + G₂ (r, t)))
        (fun t ht => (((hasDerivAt_id t).const_mul (3 / 2)).hasDerivWithinAt).sub (hder t ht)
          |>.congr_deriv (by simp)) ?_
      intro t ht; have := (abs_lt.1 (hint t ht)).2; linarith
    have h1 := m1 hτ' hτ hle
    have h2 := m2 hτ' hτ hle
    simp only at h1 h2
    constructor <;> linarith
  have hsep : ∀ r : ℝ, |r| < δ₀ → ∀ τ ∈ Set.Icc (-1 : ℝ) 1, ∀ τ' ∈ Set.Icc (-1 : ℝ) 1,
      |τ - τ'| / 2 ≤ |Φ (r, τ) - Φ (r, τ')| ∧ |Φ (r, τ) - Φ (r, τ')| ≤ 3 / 2 * |τ - τ'| := by
    intro r hr τ hτ τ' hτ'
    rcases le_total τ' τ with hle | hle
    · obtain ⟨h1, h2⟩ := hslope r hr τ hτ τ' hτ' hle
      rw [abs_of_nonneg (by linarith : 0 ≤ τ - τ'), abs_of_nonneg (by linarith)]
      exact ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := hslope r hr τ' hτ' τ hτ hle
      rw [abs_of_nonpos (by linarith : τ - τ' ≤ 0), abs_of_nonpos (by linarith)]
      constructor <;> linarith
  -- the zero
  have hzero : ∀ r : ℝ, |r| < δ₀ → ∃ τ ∈ Set.Icc (-1 : ℝ) 1, Φ (r, τ) = 0 := by
    intro r hr
    have hcont : ContinuousOn (fun t => Φ (r, t)) (Set.Icc (-1) 1) :=
      (hΦc.continuous.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn
    have hm1 : Φ (r, -1) ≤ 0 := by
      have := (abs_lt.1 (htube r (-1) hr (by norm_num)).2).2; simp only [hΦ]; linarith
    have hp1 : 0 ≤ Φ (r, 1) := by
      have := (abs_lt.1 (htube r 1 hr (by norm_num)).2).1; simp only [hΦ]; linarith
    obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc (by norm_num) hcont ⟨hm1, hp1⟩
    exact ⟨τ, hτ, hτ0⟩
  set φ : ℝ → ℝ := fun r => if h : |r| < δ₀ then Classical.choose (hzero r h) else 0 with hφdef
  have hφspec : ∀ r : ℝ, |r| < δ₀ → φ r ∈ Set.Icc (-1 : ℝ) 1 ∧ Φ (r, φ r) = 0 := by
    intro r hr
    simp only [hφdef, hr, ↓reduceDIte]
    exact Classical.choose_spec (hzero r hr)
  have huniq : ∀ r : ℝ, |r| < δ₀ → ∀ τ ∈ Set.Icc (-1 : ℝ) 1, Φ (r, τ) = 0 → τ = φ r := by
    intro r hr τ hτ h0
    obtain ⟨hφI, hφ0⟩ := hφspec r hr
    have := (hsep r hr τ hτ (φ r) hφI).1
    rw [h0, hφ0, sub_zero, abs_zero] at this
    have : |τ - φ r| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    linarith [abs_eq_zero.1 this]
  have hφIoo : ∀ r : ℝ, |r| < δ₀ → φ r ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro r hr
    obtain ⟨hφI, hφ0⟩ := hφspec r hr
    refine ⟨lt_of_le_of_ne hφI.1 fun h => ?_, lt_of_le_of_ne hφI.2 fun h => ?_⟩
    · have := (abs_lt.1 (htube r (-1) hr (by norm_num)).2).2
      rw [← h] at hφ0; simp only [hΦ] at hφ0; linarith
    · have := (abs_lt.1 (htube r 1 hr (by norm_num)).2).1
      rw [h] at hφ0; simp only [hΦ] at hφ0; linarith
  have hφ0 : φ 0 = 0 := by
    have h := huniq 0 (by simpa using hδ₀) 0 (by norm_num) (by simp [hΦ, hg0])
    exact h.symm
  have hderΦ : ∀ r τ : ℝ, deriv (fun u => Φ (r, u)) τ = 1 + G₂ (r, τ) := fun r τ =>
    ((hasDerivAt_id τ).add (hgτ r τ)).deriv
  -- smoothness on `(−δ₀, δ₀)`
  have hsm : ∀ r₀ : ℝ, |r₀| < δ₀ → ContDiffAt ℝ n φ r₀ := by
    intro r₀ hr₀'
    refine contDiffAt_of_unique_zero (W := Set.Ioo (-1) 1) hn hΦc.contDiffAt
      (hφspec r₀ hr₀').2 ?_ isOpen_Ioo (hφIoo r₀ hr₀') ?_
    · rw [hderΦ]
      have := (abs_lt.1 (htube r₀ (φ r₀) hr₀' (hφspec r₀ hr₀').1).1).1
      linarith
    · have : ∀ᶠ r in 𝓝 r₀, |r| < δ₀ :=
        (continuous_abs.tendsto r₀).eventually (gt_mem_nhds hr₀')
      filter_upwards [this] with r hr u hu h0
      exact huniq r hr u ⟨hu.1.le, hu.2.le⟩ h0
  -- `Cⁿ⁺¹` away from `0`
  set Ψ : ℝ × ℝ → ℝ := fun p => p.1 * p.2 + f p with hΨ
  have hΨc : ContDiff ℝ (n + 1) Ψ := (contDiff_fst.mul contDiff_snd).add hfc
  have hΨΦ : ∀ r τ : ℝ, Ψ (r, τ) = r * Φ (r, τ) := fun r τ => by
    simp only [hΨ, hΦ, hfg']; ring
  have hsm1 : ∀ r₀ : ℝ, 0 < r₀ → r₀ < δ₀ → ContDiffAt ℝ (n + 1) φ r₀ := by
    intro r₀ hr₀p hr₀δ
    have hr₀' : |r₀| < δ₀ := by rwa [abs_of_pos hr₀p]
    have := contDiffAt_of_unique_zero (m := n + 1) (W := Set.Ioo (-1) 1) (by
        exact le_add_left le_rfl) hΨc.contDiffAt
      (by rw [hΨΦ, (hφspec r₀ hr₀').2, mul_zero]) ?_ isOpen_Ioo (hφIoo r₀ hr₀') ?_
    · exact_mod_cast this
    · have hd : HasDerivAt (fun u => Ψ (r₀, u)) (r₀ * (1 + G₂ (r₀, φ r₀))) (φ r₀) := by
        have h := ((hasDerivAt_id (φ r₀)).add (hgτ r₀ (φ r₀))).const_mul r₀
        refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
        simp only [hΨΦ, hΦ]; rfl
      rw [hd.deriv]
      have := (abs_lt.1 (htube r₀ (φ r₀) hr₀' (hφspec r₀ hr₀').1).1).1
      exact mul_ne_zero (ne_of_gt hr₀p) (by linarith)
    · have : ∀ᶠ r in 𝓝 r₀, 0 < r ∧ |r| < δ₀ := by
        filter_upwards [lt_mem_nhds hr₀p, (continuous_abs.tendsto r₀).eventually
          (gt_mem_nhds hr₀')] with r h1 h2
        exact ⟨h1, h2⟩
      filter_upwards [this] with r hr u hu h0
      rw [hΨΦ] at h0
      exact huniq r hr.2 u ⟨hu.1.le, hu.2.le⟩
        ((mul_eq_zero.1 h0).resolve_left (ne_of_gt hr.1))
  -- the radius
  obtain ⟨ε, hε, hrectε⟩ := hrect
  set r₃ := min (ε / 2) (min (ε₀ / 2) (1 / (8 * |K₀| + 1))) with hr₃
  have hr₃p : 0 < r₃ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set r₁ := min δ₀ (min r₀ r₃) with hr₁
  have hr₁p : 0 < r₁ := lt_min hδ₀ (lt_min hr₀ hr₃p)
  have hr₁δ : r₁ ≤ δ₀ := min_le_left _ _
  have hr₁0 : r₁ ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁3 : r₁ ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  -- on `(0, r₁)` the zero is the fast point
  have hsmall : ∀ r ∈ Set.Ioo 0 r₁, ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
      ‖P (r, τ)‖ < ε ∧ ‖P (r, τ)‖ < ε₀ ∧ 0 < (conj ζ * U (P (r, τ))).re := by
    intro r hr τ hτ
    have hτ1 : |τ| ≤ 1 := abs_le.2 hτ
    have hPr : ‖P (r, τ)‖ ≤ 2 * r := by
      rw [hPn, abs_of_pos hr.1]
      nlinarith [hw2 τ, hr.1]
    have hr3 : r < r₃ := hr.2.trans_le hr₁3
    have h1 : 2 * r < ε := by have := hr3.trans_le (min_le_left _ _); linarith
    have h2 : 2 * r < ε₀ := by
      have := hr3.trans_le ((min_le_right _ _).trans (min_le_left _ _)); linarith
    refine ⟨hPr.trans_lt h1, hPr.trans_lt h2, ?_⟩
    have hVb' := hVb (P (r, τ)) (hPr.trans_lt h2)
    have h3 : r * (8 * |K₀| + 1) < 1 := by
      have := hr3.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rwa [lt_div_iff₀ (by positivity)] at this
    have h4 : ‖V (P (r, τ))‖ < r := by
      have hK : K₀ * ‖P (r, τ)‖ ^ 2 ≤ |K₀| * (2 * r) ^ 2 := by
        have : ‖P (r, τ)‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hPr 2
        nlinarith [le_abs_self K₀, abs_nonneg K₀, sq_nonneg (‖P (r, τ)‖)]
      nlinarith [hr.1, abs_nonneg K₀]
    linarith [hRe r τ]
  have hfast_eq : ∀ r ∈ Set.Ioo 0 r₁, φ r = φ₀ r := by
    intro r hr
    have hrδ : |r| < δ₀ := by rw [abs_of_pos hr.1]; exact hr.2.trans_le hr₁δ
    obtain ⟨hφI, hφz⟩ := hφspec r hrδ
    obtain ⟨hn1, -, hre⟩ := hsmall r hr (φ r) hφI
    have him : (conj ζ * U (P (r, φ r))).im = 0 := by rw [hIm, hφz, mul_zero]
    have hfast := hrectε _ hn1 him hre
    exact ((hφchar r ⟨hr.1, hr.2.trans_le hr₁0⟩).2 (φ r) hφI).1 hfast
  refine ⟨r₁, hr₁p, φ, hφ0, fun x hx => ?_, fun x hx => ?_, fun r hr => ?_, fun r hr τ hτ => ?_⟩
  · have : |x| < δ₀ := by
      rw [abs_lt]; exact ⟨by linarith [hx.1, hr₁δ], hx.2.trans_le hr₁δ⟩
    exact (hsm x this).contDiffWithinAt
  · exact (hsm1 x hx.1 (hx.2.trans_le hr₁δ)).contDiffWithinAt
  · rw [hfast_eq r hr]; exact hφchar r ⟨hr.1, hr.2.trans_le hr₁0⟩
  · have hrδ : |r| < δ₀ := by rw [abs_of_pos hr.1]; exact hr.2.trans_le hr₁δ
    obtain ⟨hφI, hφz⟩ := hφspec r hrδ
    obtain ⟨h1, h2⟩ := hsep r hrδ τ hτ (φ r) hφI
    rw [hφz, sub_zero] at h1 h2
    have e : |(conj ζ * U (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))).im| =
        r * |Φ (r, τ)| := by
      rw [show Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)) = P (r, τ) from rfl, hIm,
        abs_mul, abs_of_pos hr.1]
    rw [e]
    constructor <;> nlinarith [hr.1, abs_nonneg (τ - φ r)]

/-- **A checkable sufficient condition for the rectification hypothesis.** If `U ∘ F = nf14 ∘ U`
exactly and `nf14` keeps the fast lines `𝓛 = {w : η w⁴ ∈ [0, ∞)}` (`η = μ² c̄ / d`,
`|d| = |c| ≠ 0`), then every `y` with `Im (ζ̄ U y) = 0 < Re (ζ̄ U y)` (`η ζ⁴ = 1`) is fast: its
`U`-orbit stays on `𝓛`, where the quartic form `|w|⁴ − Re (η w⁴)` vanishes. -/
@[tmio T, powerlib_foundation] theorem fast_of_line_invariant {F : ℝ² → ℝ²} {U : ℝ² → ℂ}
    {μ c d c₂ e₁ e₀ : ℂ} (hμ : ‖μ‖ = 1) (hc : c ≠ 0) (hdc : ‖d‖ = ‖c‖)
    (hconj : ∀ x, U (F x) = nf14 μ c d c₂ e₁ e₀ (U x))
    (hline : ∀ w : ℂ, (μ ^ 2 * conj c / d * w ^ 4).im = 0 → 0 ≤ (μ ^ 2 * conj c / d * w ^ 4).re →
      (μ ^ 2 * conj c / d * nf14 μ c d c₂ e₁ e₀ w ^ 4).im = 0 ∧
        0 ≤ (μ ^ 2 * conj c / d * nf14 μ c d c₂ e₁ e₀ w ^ 4).re)
    {ζ : ℂ} (hζ : μ ^ 2 * conj c / d * ζ ^ 4 = 1) (y : ℝ²)
    (him : (conj ζ * U y).im = 0) (hre : 0 < (conj ζ * U y).re) :
    ∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
      lam * quartic (-c / d) (U (F^[j] y)) := by
  set η := μ ^ 2 * conj c / d with hη
  have hηn : ‖η‖ = 1 := by
    rw [hη, norm_div, norm_mul, norm_pow, hμ, Complex.norm_conj, hdc, one_pow, one_mul,
      div_self (norm_ne_zero_iff.2 hc)]
  have hγn : ‖-c / d‖ = 1 := by
    rw [norm_div, norm_neg, hdc, div_self (norm_ne_zero_iff.2 hc)]
  have hζn : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ
    rw [norm_mul, hηn, one_mul, norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  have hζζ : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζn]; norm_num
  -- the orbit stays on the fast lines
  set s := (conj ζ * U y).re with hsdef
  have hU0 : U y = ζ * (s : ℂ) := by
    have e : conj ζ * U y = (s : ℂ) := by
      apply Complex.ext <;> simp [hsdef, him]
    rw [← e, ← mul_assoc, hζζ, one_mul]
  have hL : ∀ j : ℕ, (η * U (F^[j] y) ^ 4).im = 0 ∧ 0 ≤ (η * U (F^[j] y) ^ 4).re := by
    intro j
    induction j with
    | zero =>
      simp only [Function.iterate_zero, id]
      have hs4 : η * U y ^ 4 = ((s ^ 4 : ℝ) : ℂ) := by
        rw [hU0, mul_pow, ← mul_assoc, hζ, one_mul]; push_cast; ring
      rw [hs4, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, by positivity⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply', hconj]
      exact hline _ ih.1 ih.2
  intro lam hlam
  refine Eventually.of_forall fun j => ?_
  obtain ⟨h1, h2⟩ := hL j
  set w := U (F^[j] y)
  have hq0 : quartic η w = 0 := by
    have hnorm : ‖η * w ^ 4‖ = ‖w‖ ^ 4 := by rw [norm_mul, hηn, one_mul, norm_pow]
    have : (η * w ^ 4).re = ‖η * w ^ 4‖ := by
      rw [← Complex.abs_re_eq_norm.2 h1, abs_of_nonneg h2]
    unfold quartic; rw [this, hnorm]; ring
  have hq1 : 0 ≤ quartic (-c / d) w := by
    unfold quartic
    have h := Complex.re_le_norm (-c / d * w ^ 4)
    rw [norm_mul, hγn, one_mul, norm_pow] at h
    linarith
  rw [hq0]
  exact mul_nonneg hlam.le hq1

/-- **The `C^∞` corollary in the rectified class.** With `U − cplx` of class `C^∞`, the curve `φ`
of `resonance14_fast_curve_contDiff_rectified` is `C^∞` on `(−r₁, r₁)`. -/
@[tmio T, powerlib_foundation] theorem resonance14_fast_curve_smooth_rectified
    {F : ℝ² → ℝ²} {U : ℝ² → ℂ} {μ c d c₂ e₁ e₀ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (hUx : (fun x => U x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2)
    (hD : (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) =O[𝓝 0] fun x => ‖x‖ ^ 6)
    (hFx : F =O[𝓝 0] fun x => ‖x‖)
    (hl : (conj μ * c).re < 0) (hdc : ‖d‖ = ‖c‖) (hΛ : 0 < r14BoundaryCoeff c d c₂ e₁ e₀)
    (hFc : Continuous F) (hUc : Continuous U)
    (hDL : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U (F x') - nf14 μ c d c₂ e₁ e₀ (U x')) - (U (F x) - nf14 μ c d c₂ e₁ e₀ (U x))‖ ≤
        K * max ‖x‖ ‖x'‖ ^ 5 * ‖U x' - U x‖)
    (hUL : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ ≤ K * max ‖x‖ ‖x'‖ * ‖x' - x‖)
    (hV : ContDiff ℝ ∞ (fun x => U x - Map.cplx x))
    (ζ : ℂ) (hζ : μ ^ 2 * conj c / d * ζ ^ 4 = 1)
    (hrect : ∃ ε > 0, ∀ y : ℝ², ‖y‖ < ε → (conj ζ * U y).im = 0 → 0 < (conj ζ * U y).re →
      ∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d) (U (F^[j] y)) ≤
        lam * quartic (-c / d) (U (F^[j] y))) :
    ∃ r₁ > 0, ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ ContDiffOn ℝ ∞ φ (Set.Ioo (-r₁) r₁) ∧
      ∀ r ∈ Set.Ioo 0 r₁, φ r ∈ Set.Icc (-1 : ℝ) 1 ∧
        ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
          ((∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic (μ ^ 2 * conj c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) ≤
            lam * quartic (-c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))))) ↔
            τ = φ r) := by
  have hV' : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) (fun x => U x - Map.cplx x) := by
    simpa using hV
  obtain ⟨r₁, hr₁, φ, hφ0, hφc, -, hchar, -⟩ := resonance14_fast_curve_contDiff_rectified hμ h4
    hUx hD hFx hl hdc hΛ hFc hUc hDL hUL (n := ⊤) le_top hV' ζ hζ hrect
  exact ⟨r₁, hr₁, φ, hφ0, hφc, hchar⟩

/-- `|u|^{p−1} ≤ |u|` for `|u| ≤ 1`, `p ≥ 2`. -/
@[tmio T, powerlib_foundation] private theorem rpow_sub_one_le {u p : ℝ} (hu : |u| ≤ 1)
    (hp : 2 ≤ p) : |u| ^ (p - 1) ≤ |u| := by
  rcases eq_or_lt_of_le (abs_nonneg u) with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith)]
  · calc |u| ^ (p - 1) ≤ |u| ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hpos hu (by linarith)
      _ = |u| := Real.rpow_one _

/-- The falling factorial `∏_{j<m} (q − j)` is positive for `q > m − 1`. -/
@[tmio T, powerlib_foundation] private theorem descPochhammer_eval_pos {q : ℝ} :
    ∀ m : ℕ, (m : ℝ) - 1 < q → 0 < (descPochhammer ℝ m).eval q := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hq
    rw [descPochhammer_succ_right, Polynomial.eval_mul]
    push_cast at hq
    have h1 := ih (by linarith)
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
    exact mul_pos h1 (by linarith)

/-- **The loss of one derivative at `0` is needed.** For every `k ≥ 1` the shear
`U = cplx + i g (Re cplx x)`, `g u = −u^{k+3/2}`, and `F = U⁻¹ ∘ nf14 ∘ U` (`μ = 1`,
`c₁ = d = c₂ = −1`, `e₁ = e₀ = 0`) satisfy all hypotheses of `resonance14_fast_curve` and of
`resonance14_fast_curve_contDiff_rectified` with `n = k` (`U − cplx` and `F` of class `Cᵏ⁺¹`, the
remainder `0`, `U` rectifies the fast set along `ζ = 1`), while every `φ` describing the fast set
is `r^{k+1/2}` near `0`, which is `Cᵏ` but not `Cᵏ⁺¹` on any `[0, r₂)`: its `(k+1)`-st
derivative is a nonzero multiple of `r^{−1/2}`. In the interior there is no loss. -/
@[tmio T, powerlib_foundation] theorem resonance14_fast_curve_loss (k : ℕ) (hk : 1 ≤ k) :
    ∃ (F : ℝ² → ℝ²) (U : ℝ² → ℂ), (conj (1 : ℂ) * -1).re < 0 ∧
      0 < r14BoundaryCoeff (-1) (-1) (-1) 0 0 ∧
      (fun x => U x - Map.cplx x) =O[𝓝 0] (fun x => ‖x‖ ^ 2) ∧
      (∀ x, U (F x) = nf14 1 (-1) (-1) (-1) 0 0 (U x)) ∧
      F =O[𝓝 0] (fun x => ‖x‖) ∧ Continuous F ∧ Continuous U ∧
      ContDiff ℝ (k + 1) F ∧ ContDiff ℝ (k + 1) (fun x => U x - Map.cplx x) ∧
      (∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
        ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ ≤ K * max ‖x‖ ‖x'‖ * ‖x' - x‖) ∧
      (∀ y : ℝ², (conj (1 : ℂ) * U y).im = 0 →
        ∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic ((1 : ℂ) ^ 2 * conj (-1 : ℂ) / (-1))
          (U (F^[j] y)) ≤ lam * quartic (-(-1 : ℂ) / (-1)) (U (F^[j] y))) ∧
      ∀ r₁ : ℝ, 0 < r₁ → ∀ φ : ℝ → ℝ, (∀ r ∈ Set.Ioo (0 : ℝ) r₁, ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
        ((∀ lam > 0, ∀ᶠ j : ℕ in atTop, quartic ((1 : ℂ) ^ 2 * conj (-1 : ℂ) / (-1))
            (U (F^[j] (Map.ofCplx ((r : ℂ) * 1 * (1 + (τ : ℂ) * Complex.I))))) ≤
          lam * quartic (-(-1 : ℂ) / (-1))
            (U (F^[j] (Map.ofCplx ((r : ℂ) * 1 * (1 + (τ : ℂ) * Complex.I)))))) ↔ τ = φ r)) →
        (∃ ε > 0, ∀ r ∈ Set.Ioo 0 ε, φ r = r ^ ((k : ℝ) + 1 / 2)) ∧
          ∀ r₂ > 0, ¬ ContDiffOn ℝ (k + 1) φ (Set.Ico 0 r₂) := by
  set p : ℝ := (k : ℝ) + 3 / 2 with hp
  have hp2 : 2 ≤ p := by have : (1:ℝ) ≤ k := by exact_mod_cast hk
                         rw [hp]; linarith
  set g : ℝ → ℝ := fun u => -(u ^ p) with hg
  have hgsq : ∀ u : ℝ, |u| ≤ 1 → |g u| ≤ u ^ 2 := fun u hu => by
    simp only [hg, abs_neg]
    refine (Real.abs_rpow_le_abs_rpow u p).trans ?_
    calc |u| ^ p ≤ |u| ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg u) hu (by norm_num) hp2
      _ = u ^ 2 := by rw [Real.rpow_two, sq_abs]
  have hgd : ∀ u, HasDerivAt g (-(p * u ^ (p - 1))) u := fun u =>
    (Real.hasDerivAt_rpow_const (Or.inr (by linarith))).neg
  have hg'b : ∀ u : ℝ, |u| ≤ 1 → |-(p * u ^ (p - 1))| ≤ p * |u| := fun u hu => by
    rw [abs_neg, abs_mul, abs_of_pos (by linarith : (0:ℝ) < p)]
    exact mul_le_mul_of_nonneg_left ((Real.abs_rpow_le_abs_rpow u _).trans
      (rpow_sub_one_le hu hp2)) (by linarith)
  have hgC : ContDiff ℝ (k + 1) g := by
    have := (Real.contDiff_rpow_const_of_le (p := p) (n := k + 1) (by
      push_cast; rw [hp]; linarith)).neg
    exact_mod_cast this
  have hglip : ∀ u u' : ℝ, |u| ≤ 1 → |u'| ≤ 1 →
      |g u' - g u| ≤ p * max |u| |u'| * |u' - u| := by
    intro u u' hu hu'
    set m := max |u| |u'| with hm
    have hm1 : m ≤ 1 := max_le hu hu'
    have hs : ∀ v ∈ Set.Icc (-m) m, ‖-(p * v ^ (p - 1))‖ ≤ p * m := fun v hv => by
      rw [Real.norm_eq_abs]
      have hv' : |v| ≤ m := abs_le.2 ⟨hv.1, hv.2⟩
      exact (hg'b v (hv'.trans hm1)).trans (mul_le_mul_of_nonneg_left hv' (by linarith))
    have hu1 : u ∈ Set.Icc (-m) m := abs_le.1 (le_max_left _ _)
    have hu2 : u' ∈ Set.Icc (-m) m := abs_le.1 (le_max_right _ _)
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (hgd v).hasDerivWithinAt) hs (convex_Icc _ _) hu1 hu2
    simpa [Real.norm_eq_abs] using this
  have hcplx : ∀ x : ℝ², Map.cplx x = Complex.orthonormalBasisOneI.repr.symm x := fun x => by
    unfold Map.cplx; simp
  have hcd : ContDiff ℝ ⊤ (fun x : ℝ² => Map.cplx x) := by
    rw [show (fun x : ℝ² => Map.cplx x) = fun x => Complex.orthonormalBasisOneI.repr.symm x from
      funext hcplx]
    exact Complex.orthonormalBasisOneI.repr.symm.contDiff
  -- the shear and the map
  set U : ℝ² → ℂ := fun x => Map.cplx x + (g (Map.cplx x).re : ℂ) * Complex.I with hU
  set V : ℂ → ℝ² := fun w => Map.ofCplx (w - (g w.re : ℂ) * Complex.I) with hV
  set N : ℂ → ℂ := fun w => nf14 1 (-1) (-1) (-1) 0 0 w with hN
  set F : ℝ² → ℝ² := fun x => V (N (U x)) with hF
  have hUV : ∀ w, U (V w) = w := fun w => by
    simp only [hU, hV, Map.cplx_ofCplx]
    have : (w - (g w.re : ℂ) * Complex.I).re = w.re := by simp
    rw [this]; ring
  have hUF : ∀ x, U (F x) = N (U x) := fun x => hUV _
  have hgre : ContDiff ℝ (k + 1) (fun w : ℂ => ((g w.re : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hgC.comp Complex.reCLM.contDiff)
  have hUc1 : ContDiff ℝ (k + 1) (fun x => U x - Map.cplx x) := by
    have : (fun x => U x - Map.cplx x) = fun x => (g (Map.cplx x).re : ℂ) * Complex.I := by
      funext x; simp only [hU]; ring
    rw [this]
    exact (hgre.comp (hcd.of_le le_top)).mul contDiff_const
  have hU1 : ContDiff ℝ (k + 1) U := by
    have : U = fun x => Map.cplx x + (U x - Map.cplx x) := by funext x; ring
    rw [this]; exact (hcd.of_le le_top).add hUc1
  have hV1 : ContDiff ℝ (k + 1) V := by
    have : V = fun w => Complex.orthonormalBasisOneI.repr (w - (g w.re : ℂ) * Complex.I) := by
      funext w; rfl
    rw [this]
    exact Complex.orthonormalBasisOneI.repr.contDiff.comp
      (contDiff_id.sub (hgre.mul contDiff_const))
  have hNe : ∀ w : ℂ, N w = w - w ^ 2 * conj w - conj w ^ 3 - w ^ 3 * conj w ^ 2 := fun w => by
    simp only [hN, nf14]; ring
  have hN1 : ContDiff ℝ (k + 1) N := by
    have hcj : ContDiff ℝ (k + 1) (fun w : ℂ => conj w) := Complex.conjCLE.contDiff
    rw [show N = fun w => w - w ^ 2 * conj w - conj w ^ 3 - w ^ 3 * conj w ^ 2 from funext hNe]
    exact ((contDiff_id.sub ((contDiff_id.pow 2).mul hcj)).sub (hcj.pow 3)).sub
      ((contDiff_id.pow 3).mul (hcj.pow 2))
  have hF1 : ContDiff ℝ (k + 1) F := hV1.comp (hN1.comp hU1)
  have hUcx : ∀ x, U x - Map.cplx x = (g (Map.cplx x).re : ℂ) * Complex.I := fun x => by
    simp only [hU]; ring
  have hre : ∀ x : ℝ², |(Map.cplx x).re| ≤ ‖x‖ := fun x =>
    (Complex.abs_re_le_norm _).trans_eq (Map.norm_cplx x)
  have hNr : ∀ t : ℝ, N t = ((t - 2 * t ^ 3 - t ^ 5 : ℝ) : ℂ) := fun t => by
    simp only [hN, nf14, Complex.conj_ofReal]; push_cast; ring
  have hiter : ∀ x : ℝ², ∀ t : ℝ, U x = t → ∀ j : ℕ, ∃ s : ℝ, U (F^[j] x) = s := by
    intro x t hx j
    induction j with
    | zero => exact ⟨t, by simpa using hx⟩
    | succ j ih =>
      obtain ⟨s, hs⟩ := ih
      refine ⟨s - 2 * s ^ 3 - s ^ 5, ?_⟩
      rw [Function.iterate_succ_apply', hUF, hs, hNr]
  have hrI : ∀ u : ℝ, ‖(u : ℂ) * Complex.I‖ = |u| := fun u => by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsq : ∀ (u : ℝ) (a : ℝ), |u| ≤ a → u ^ 2 ≤ a ^ 2 := fun u a hua => by
    rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hua 2
  have hUn : ∀ x : ℝ², ‖x‖ ≤ 1 → ‖U x‖ ≤ ‖x‖ + ‖x‖ ^ 2 := fun x hx => by
    have h1 := norm_add_le (Map.cplx x) ((g (Map.cplx x).re : ℂ) * Complex.I)
    rw [Map.norm_cplx, hrI] at h1
    have h2 := (hgsq (Map.cplx x).re ((hre x).trans hx)).trans (hsq _ _ (hre x))
    simp only [hU]; linarith
  have hVn : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖V w‖ ≤ ‖w‖ + ‖w‖ ^ 2 := fun w hw => by
    have h1 := norm_sub_le w ((g w.re : ℂ) * Complex.I)
    rw [hrI] at h1
    have h2 := (hgsq w.re ((Complex.abs_re_le_norm w).trans hw)).trans
      (hsq _ _ (Complex.abs_re_le_norm w))
    simp only [hV, Map.norm_ofCplx]; linarith
  have hNn : ∀ w : ℂ, ‖N w‖ ≤ ‖w‖ + 2 * ‖w‖ ^ 3 + ‖w‖ ^ 5 := fun w => by
    rw [hNe]
    have h1 := norm_sub_le (w - w ^ 2 * conj w - conj w ^ 3) (w ^ 3 * conj w ^ 2)
    have h2 := norm_sub_le (w - w ^ 2 * conj w) (conj w ^ 3)
    have h3 := norm_sub_le w (w ^ 2 * conj w)
    simp only [norm_mul, norm_pow, Complex.norm_conj] at h1 h2 h3
    have e3 : ‖w‖ ^ 2 * ‖w‖ = ‖w‖ ^ 3 := by ring
    have e5 : ‖w‖ ^ 3 * ‖w‖ ^ 2 = ‖w‖ ^ 5 := by ring
    linarith
  have hsmall : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t + t ^ 2 ≤ 2 * t ∧ t + 2 * t ^ 3 + t ^ 5 ≤ 4 * t :=
    fun t h0 h1 => by
      have a2 := pow_le_of_le_one h0 h1 (two_ne_zero)
      have a3 := pow_le_of_le_one h0 h1 (by norm_num : (3 : ℕ) ≠ 0)
      have a5 := pow_le_of_le_one h0 h1 (by norm_num : (5 : ℕ) ≠ 0)
      constructor <;> linarith
  have hUx : (fun x => U x - Map.cplx x) =O[𝓝 0] (fun x => ‖x‖ ^ 2) := by
    refine Asymptotics.IsBigO.of_bound 1 (Metric.eventually_nhds_iff.2 ⟨1, one_pos,
      fun x hx => ?_⟩)
    rw [dist_zero_right] at hx
    rw [hUcx, hrI, one_mul, norm_pow, norm_norm]
    exact (hgsq _ ((hre x).trans hx.le)).trans (hsq _ _ (hre x))
  have hFx : F =O[𝓝 0] (fun x => ‖x‖) := by
    refine Asymptotics.IsBigO.of_bound 16 (Metric.eventually_nhds_iff.2 ⟨1 / 8, by norm_num,
      fun x hx => ?_⟩)
    rw [dist_zero_right] at hx
    rw [Real.norm_eq_abs, abs_norm]
    have a0 := norm_nonneg x
    have hb := (hUn x (by linarith)).trans (hsmall _ a0 (by linarith)).1
    have hb1 : ‖U x‖ ≤ 1 := by linarith
    have hc := (hNn (U x)).trans (hsmall _ (norm_nonneg _) hb1).2
    have hc1 : ‖N (U x)‖ ≤ 1 := by linarith
    have hd := (hVn (N (U x)) hc1).trans (hsmall _ (norm_nonneg _) hc1).1
    show ‖V (N (U x))‖ ≤ 16 * ‖x‖
    linarith
  -- real points are fast
  have hfastR : ∀ y : ℝ², (U y).im = 0 → ∀ lam > 0, ∀ᶠ j : ℕ in atTop,
      quartic ((1 : ℂ) ^ 2 * conj (-1 : ℂ) / (-1)) (U (F^[j] y)) ≤
        lam * quartic (-(-1 : ℂ) / (-1)) (U (F^[j] y)) := by
    intro y hy lam hlam
    refine Eventually.of_forall fun j => ?_
    have hst : U y = ((U y).re : ℂ) := by
      apply Complex.ext <;> simp [hy]
    obtain ⟨s, hs⟩ := hiter _ _ hst j
    rw [hs]
    have e1 : ((1 : ℂ) ^ 2 * conj (-1 : ℂ) / (-1)) = 1 := by simp
    have e2 : (-(-1 : ℂ) / (-1)) = -1 := by norm_num
    rw [e1, e2]
    unfold quartic
    rw [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, one_mul,
      Complex.ofReal_re, neg_one_mul, Complex.neg_re, Complex.ofReal_re, pow_abs]
    have : 0 ≤ s ^ 4 := by positivity
    rw [abs_of_nonneg this]
    nlinarith
  -- the fast curve `r^{k+1/2}`
  set q : ℝ := (k : ℝ) + 1 / 2 with hq
  have hq0 : 0 < q := by rw [hq]; positivity
  have hpq : p = q + 1 := by rw [hp, hq]; ring
  have hcurve : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (U (Map.ofCplx ((r : ℂ) * 1 * (1 + ((r ^ q : ℝ) : ℂ) * Complex.I)))).im = 0 := by
    intro r hr
    simp only [hU, Map.cplx_ofCplx]
    have hre' : ((r : ℂ) * 1 * (1 + ((r ^ q : ℝ) : ℂ) * Complex.I)).re = r := by simp
    rw [hre']
    have e : r ^ p = r * r ^ q := by
      rw [hpq, Real.rpow_add hr.1, Real.rpow_one]; ring
    simp only [hg, e]
    simp
  have hqI : ∀ r ∈ Set.Ioo (0 : ℝ) 1, r ^ q ∈ Set.Icc (-1 : ℝ) 1 := fun r hr => by
    have h0 : 0 ≤ r ^ q := Real.rpow_nonneg hr.1.le q
    have h1 : r ^ q ≤ 1 := Real.rpow_le_one hr.1.le hr.2.le hq0.le
    exact ⟨by linarith, h1⟩
  refine ⟨F, U, by simp, by unfold r14BoundaryCoeff; norm_num, hUx, hUF, hFx, hF1.continuous,
    hU1.continuous, hF1, hUc1, ⟨p, 1, one_pos, fun x x' hx hx' => ?_⟩,
    fun y hy => hfastR y (by simpa using hy), ?_⟩
  · rw [hUcx, hUcx, ← sub_mul, ← Complex.ofReal_sub, hrI]
    have hu : |(Map.cplx x).re| ≤ 1 := (hre x).trans hx.le
    have hu' : |(Map.cplx x').re| ≤ 1 := (hre x').trans hx'.le
    refine (hglip _ _ hu hu').trans ?_
    have hd : |(Map.cplx x').re - (Map.cplx x).re| ≤ ‖x' - x‖ := by
      rw [← Complex.sub_re, ← Map.cplx_sub]; exact hre _
    have hm : max |(Map.cplx x).re| |(Map.cplx x').re| ≤ max ‖x‖ ‖x'‖ :=
      max_le_max (hre x) (hre x')
    have := mul_le_mul hm hd (abs_nonneg _) (by positivity)
    have hp0 : 0 ≤ p := by linarith
    nlinarith
  -- every `φ` describing `𝓕` is `r^q` near `0`, and is not `Cᵏ⁺¹` up to `0`
  intro r₁ hr₁ φ hφ
  set ε := min r₁ 1 with hε
  have hε0 : 0 < ε := lt_min hr₁ one_pos
  have hφeq : ∀ r ∈ Set.Ioo 0 ε, φ r = r ^ q := fun r hr => by
    have hr1 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
    exact ((hφ r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩ (r ^ q) (hqI r hr1)).1
      (hfastR _ (hcurve r hr1))).symm
  refine ⟨⟨ε, hε0, hφeq⟩, fun r₂ hr₂ hcd2 => ?_⟩
  -- the `(k+1)`-st derivative within `[0, r₂)` would be continuous at `0`
  set D := iteratedDerivWithin (k + 1) φ (Set.Ico 0 r₂) with hD
  have hDc : ContinuousOn D (Set.Ico 0 r₂) :=
    hcd2.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Ico 0 r₂)
  have hD0 := hDc 0 ⟨le_rfl, hr₂⟩
  -- on `(0, min ε r₂)`, `D r = c r^{−1/2}`
  set c := (descPochhammer ℝ (k + 1)).eval q with hc
  have hcpos : 0 < c := descPochhammer_eval_pos (k + 1) (by push_cast; rw [hq]; linarith)
  have hDval : ∀ r ∈ Set.Ioo 0 (min ε r₂), D r = c * r ^ (-(1 / 2 : ℝ)) := by
    intro r hr
    have hrI : r ∈ Set.Ico 0 r₂ := ⟨hr.1.le, hr.2.trans_le (min_le_right _ _)⟩
    have hnhds : Set.Ico 0 r₂ ∈ 𝓝 r := Ico_mem_nhds hr.1 (hr.2.trans_le (min_le_right _ _))
    have hca : ContDiffAt ℝ (k + 1) φ r := hcd2.contDiffAt hnhds
    rw [hD, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico 0 r₂) hca hrI]
    have hev : φ =ᶠ[𝓝 r] fun x => x ^ q := by
      filter_upwards [Ioo_mem_nhds hr.1 (hr.2.trans_le (min_le_left _ _))] with x hx
      exact hφeq x hx
    rw [hev.iteratedDeriv_eq, iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
    congr 1
    rw [hq]; push_cast; ring_nf
  -- but `r^{−1/2} → ∞`
  have hlim : Tendsto (fun r : ℝ => c * r ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 2 : ℝ) < 0)).const_mul_atTop hcpos
  have hlim' : Tendsto D (𝓝[>] 0) atTop := by
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε0 hr₂)] with r hr
    exact (hDval r hr).symm
  have hbd : Tendsto D (𝓝[>] 0) (𝓝 (D 0)) :=
    hD0.tendsto.mono_left (nhdsWithin_le_of_mem (Ico_mem_nhdsGT hr₂))
  exact not_tendsto_atTop_of_tendsto_nhds hbd hlim'

end powerlib.Map.StrongResonanceFastCurveHigher
