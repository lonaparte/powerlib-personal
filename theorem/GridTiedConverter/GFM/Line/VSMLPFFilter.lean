import theorem.GridTiedConverter.GFM.Line.VSMLPFCore

/-! # The VSM with a power filter on a dynamic line, part `Filter`

Part `Filter` of the proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`. Sections: the power
filter as a second time scale (reduced three-state model).

Source: proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.

Results
* `filter_charPoly_values` — **Filter limits**: for `p(s) = M det(sI − J)` of the three-state VSM +
  power filter at angle `δ`, `K = K₀ cos δ`: `p(−ω_c) = ω_c K`, `p(−D/M) = ω_c K` and
  `p(−(ω_c + D/M)) = ω_c (K − D ω_c − D²/M)`.
* `filter_real_root` — **Real root of the reduced model on the stable side**: for `M, D, ω_c > 0`,
  `K > 0` and `K < D ω_c + D²/M`, the characteristic polynomial of the three-state VSM + power
  filter has a real root `λ ∈ (−(ω_c + D/M), −max(ω_c, D/M))`, and the complementary quadratic
  `s² + b s + c` has `0 < b < min(ω_c, D/M)` (the real-part sum `−b` of the slow pair lies in
  `(−min(ω_c, D/M), 0)`).

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.
-/

noncomputable section
namespace powerlib.GFM.Line
open powerlib.Dynamics (State)
open Set

/-! ## The power filter as a second time scale (reduced three-state model) -/

/-- **Filter limits**: for `p(s) = M det(sI − J)` of the three-state VSM + power filter at angle
`δ`, `K = K₀ cos δ`: `p(−ω_c) = ω_c K`, `p(−D/M) = ω_c K` and
`p(−(ω_c + D/M)) = ω_c (K − D ω_c − D²/M)`. -/
@[tmio M, powerlib_domain] theorem filter_charPoly_values (g : powerlib.GFM.VSMLPF)
    (hM : g.M ≠ 0) (δ : ℝ) :
    (g.M : ℂ) * (Linear.characteristicMatrix (g.jacobian δ) (-(g.ωc : ℂ))).det =
        ((g.ωc * (g.K0 * Real.cos δ) : ℝ) : ℂ) ∧
      (g.M : ℂ) * (Linear.characteristicMatrix (g.jacobian δ) (-((g.D / g.M : ℝ) : ℂ))).det =
        ((g.ωc * (g.K0 * Real.cos δ) : ℝ) : ℂ) ∧
      (g.M : ℂ) * (Linear.characteristicMatrix (g.jacobian δ)
          (-((g.ωc + g.D / g.M : ℝ) : ℂ))).det =
        ((g.ωc * (g.K0 * Real.cos δ - g.D * g.ωc - g.D ^ 2 / g.M) : ℝ) : ℂ) := by
  have hM' : (g.M : ℂ) ≠ 0 := by exact_mod_cast hM
  refine ⟨?_, ?_, ?_⟩ <;> rw [g.characteristic_polynomial hM] <;> push_cast <;> field_simp <;>
    ring

/-- **Real root of the reduced model on the stable side**: for `M, D, ω_c > 0`, `K > 0` and
`K < D ω_c + D²/M`, the characteristic polynomial of the three-state VSM + power filter has a
real root `λ ∈ (−(ω_c + D/M), −max(ω_c, D/M))`, and the complementary quadratic
`s² + b s + c` has `0 < b < min(ω_c, D/M)` (the real-part sum `−b` of the slow pair lies in
`(−min(ω_c, D/M), 0)`). -/
@[tmio M, powerlib_domain] theorem filter_real_root (g : powerlib.GFM.VSMLPF) (hM : 0 < g.M)
    (hD : 0 < g.D) (hω : 0 < g.ωc) (δ : ℝ) (hK : 0 < g.K0 * Real.cos δ)
    (hs : g.K0 * Real.cos δ < g.D * g.ωc + g.D ^ 2 / g.M) :
    ∃ l : ℝ, l ∈ Ioo (-(g.ωc + g.D / g.M)) (-max g.ωc (g.D / g.M)) ∧
      ∃ b c : ℝ, 0 < b ∧ b < min g.ωc (g.D / g.M) ∧
        ∀ s : ℂ, (Linear.characteristicMatrix (g.jacobian δ) s).det =
          (s - l) * (s ^ 2 + (b : ℂ) * s + (c : ℂ)) := by
  set K := g.K0 * Real.cos δ with hKdef
  set a2 := g.D / g.M + g.ωc
  set a1 := g.D * g.ωc / g.M
  set a0 := g.ωc * K / g.M
  have hmonic : ∀ s : ℂ, (Linear.characteristicMatrix (g.jacobian δ) s).det =
      s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ) := by
    intro s
    have h := g.characteristic_polynomial hM.ne' δ s
    have hM' : (g.M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    apply mul_left_cancel₀ hM'
    rw [h]; simp only [a2, a1, a0, hKdef]; push_cast; field_simp
  set f : ℝ → ℝ := fun x => x ^ 3 + a2 * x ^ 2 + a1 * x + a0 with hf
  have hDM : 0 < g.D / g.M := div_pos hD hM
  have hlo : f (-(g.ωc + g.D / g.M)) < 0 := by
    have e : f (-(g.ωc + g.D / g.M)) = g.ωc * (K - g.D * g.ωc - g.D ^ 2 / g.M) / g.M := by
      simp only [hf, a2, a1, a0]; field_simp; ring
    rw [e]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hω (by linarith)) hM
  have hhi : 0 < f (-max g.ωc (g.D / g.M)) := by
    have e1 : f (-g.ωc) = g.ωc * K / g.M := by simp only [hf, a2, a1, a0]; field_simp; ring
    have e2 : f (-(g.D / g.M)) = g.ωc * K / g.M := by
      simp only [hf, a2, a1, a0]; field_simp; ring
    rcases le_total g.ωc (g.D / g.M) with h | h
    · rw [max_eq_right h, e2]; positivity
    · rw [max_eq_left h, e1]; positivity
  have hab : -(g.ωc + g.D / g.M) ≤ -max g.ωc (g.D / g.M) := by
    rcases le_total g.ωc (g.D / g.M) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hcont : ContinuousOn f (Icc (-(g.ωc + g.D / g.M)) (-max g.ωc (g.D / g.M))) := by
    apply Continuous.continuousOn; simp only [hf]; fun_prop
  obtain ⟨l, hl, hfl⟩ := intermediate_value_Ioo hab hcont ⟨hlo, hhi⟩
  refine ⟨l, hl, a2 + l, a1 + l * a2 + l ^ 2, ?_, ?_, fun s => ?_⟩
  · have := hl.1; simp only [a2]; linarith
  · have := hl.2
    rcases le_total g.ωc (g.D / g.M) with h | h
    · rw [max_eq_right h] at this; rw [min_eq_left h]; simp only [a2]; linarith
    · rw [max_eq_left h] at this; rw [min_eq_right h]; simp only [a2]; linarith
  · rw [hmonic, Criteria.cubic_factor_of_root hfl s]

end powerlib.GFM.Line
