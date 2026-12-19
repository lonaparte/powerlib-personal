import dependencies.Mathlib
import dependencies.LeanForControl
import theorem.Attributes

/-! # Two-sided global solutions of a globally Lipschitz non-autonomous ODE

Scope.
* `ẋ = f(t, x)` on a real Banach space `E`, `f` jointly continuous and `K`-Lipschitz in `x`
  uniformly in `t`. From every initial time `τ` and state `x₀` there is a solution defined on all
  of `ℝ` (forward and backward in time), differentiable at every `t`. Uniqueness is not restated
  here (Mathlib's `ODE_solution_unique_univ`).
* Generic dynamical-systems foundation on an arbitrary Banach space, no model family.

Source: LeanForControl's `exists_isIntegralCurveOn_Ici` (forward solutions on `[τ, ∞)`), applied
forward and to the time-reversed field `s ↦ −f(−s, ·)`; Hale, *Ordinary Differential Equations*,
§I.3 (global existence under a global Lipschitz bound). Moved here from
`theorem/ParametricResonance/DuffingMathieu.lean` (`exists_global_solution`, initial time `0`)
and `theorem/PowerSystem/Synchronous/SubharmonicOrbit.lean` (private `exists_solution_from`,
initial time `τ`), wave-14 brief H5m, item 1.

Results.
* `exists_global_solution` — a continuous field, Lipschitz in the state uniformly in time, has,
  from every initial time `τ` and state `x₀`, a solution `x` on `ℝ` with `x τ = x₀` and
  `ẋ(t) = f(t, x(t))` for every `t ∈ ℝ`.

Corrections.
None.
-/

noncomputable section
namespace powerlib.Dynamics

open Set Filter Topology

/-- **Global solutions.** A continuous field `f(t, x)` that is `K`-Lipschitz in `x` uniformly in
`t` has, from every initial time `τ` and state `x₀`, a solution defined for all `t ∈ ℝ`
(LeanForControl's `exists_isIntegralCurveOn_Ici` forward, and for the reversed field
backward). -/
@[tmio T, powerlib_foundation] theorem exists_global_solution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E → E} {K : NNReal}
    (hc : Continuous (Function.uncurry f)) (hl : ∀ t, LipschitzWith K (f t)) (τ : ℝ) (x₀ : E) :
    ∃ x : ℝ → E, x τ = x₀ ∧ ∀ t, HasDerivAt x (f t (x t)) t := by
  -- the field shifted to the initial time `0`
  set g : ℝ → E → E := fun s y => f (s + τ) y with hg
  have hgc0 : Continuous (Function.uncurry g) :=
    hc.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
  have hgl0 : ∀ s, LipschitzWith K (g s) := fun s => hl (s + τ)
  obtain ⟨α, hα0, hα, -⟩ := exists_isIntegralCurveOn_Ici hgc0 hgl0 0 x₀
  have hgc : Continuous (Function.uncurry fun s x => -g (-s) x) :=
    (hgc0.comp (continuous_fst.neg.prodMk continuous_snd)).neg
  have hgl : ∀ s, LipschitzWith K (fun x => -g (-s) x) := fun s => (hgl0 (-s)).neg
  obtain ⟨β, hβ0, hβ, -⟩ := exists_isIntegralCurveOn_Ici hgc hgl 0 x₀
  set x : ℝ → E := fun t => if 0 ≤ t then α t else β (-t) with hx
  have hxα : EqOn x α (Ici 0) := fun s hs => by simp [hx, mem_Ici.mp hs]
  have hxβ : EqOn x (fun s => β (-s)) (Iic 0) := by
    intro s hs
    rcases (mem_Iic.mp hs).lt_or_eq with h | h
    · simp [hx, not_le.mpr h]
    · subst h; simp [hx, hα0, hβ0]
  -- the backward solution read forward in time
  have hback : ∀ s ∈ Iic (0 : ℝ),
      HasDerivWithinAt (fun s => β (-s)) (g s (β (-s))) (Iic 0) s := by
    intro s hs
    have h1 := hβ (-s) (by simpa using hs)
    have h2 := h1.scomp s (hasDerivAt_neg s).hasDerivWithinAt
      (fun u hu => by simpa using (mem_Iic.mp hu))
    simpa [Function.comp_def] using h2
  have hx' : ∀ t, HasDerivAt x (g t (x t)) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have h := (hback t ht.le).hasDerivAt (Iic_mem_nhds ht)
      have heq : x =ᶠ[𝓝 t] fun s => β (-s) :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds ht) fun s hs => by
          simp [hx, not_le.mpr (mem_Iio.mp hs)]
      rw [show x t = β (-t) by simp [hx, not_le.mpr ht]]
      exact h.congr_of_eventuallyEq heq
    · have hr : HasDerivWithinAt x (g 0 (x 0)) (Ici 0) 0 := by
        have := (hα 0 self_mem_Ici).congr hxα (hxα self_mem_Ici)
        rwa [show α 0 = x 0 from (hxα self_mem_Ici).symm] at this
      have hl' : HasDerivWithinAt x (g 0 (x 0)) (Iic 0) 0 := by
        have := (hback 0 self_mem_Iic).congr hxβ (hxβ self_mem_Iic)
        rwa [show β (-0) = x 0 from (hxβ self_mem_Iic).symm] at this
      have := hl'.union hr
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · have h := (hα t ht.le).hasDerivAt (Ici_mem_nhds ht)
      have heq : x =ᶠ[𝓝 t] α :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs => by
          simp [hx, le_of_lt (mem_Ioi.mp hs)]
      rw [show x t = α t by simp [hx, ht.le]]
      exact h.congr_of_eventuallyEq heq
  -- shifted back to the initial time `τ`
  refine ⟨fun t => x (t - τ), by simp [hx, hα0], fun t => ?_⟩
  have h := (hx' (t - τ)).comp_sub_const t τ
  simpa [hg, sub_add_cancel] using h
