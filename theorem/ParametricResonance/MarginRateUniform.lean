import theorem.ParametricResonance.MarginRate

/-! # Uniform block estimates of the monodromy and the margin rate of the full core at fixed `ε`

`BlockAveraging.monodromy_blocks` writes the monodromy of the `n`-state core
`ẋ = (A₀ + ε(Re{A₁ e^{jωt}} + B) + ε²R_ε(t))x` (`BlockAveraging.fullN`) in blocks
`P = −(I + εT M_slow) + O(ε²)`, `Q, R = O(ε)`, `S = e^{TA_s} + O(ε)` with an existential
constant. Its proof only uses a bound `M` on the standard form and a bound `M_G` on the frame
remainder; here the constant is shown to be uniform over every compact set of first-order
matrices `A₁` (`monodromy_blocks_uniform`, from `monodromy_blocks_of_frame_uniform`, the indexed
form of `BlockAveraging.monodromy_blocks_of_frame`). With the uniformity of
`BlockMargin.block_margin` in the slow matrix, the margin expansion
`margin(μ_c) = εT(α₀ − w(r)) + O(ε²)` of a weakened core (`c ↦ c − r c_e`) holds with one constant
for all `r` in a neighbourhood of `0` (`averagingN_margin_expansion_uniform`), and the exact
margin at fixed `ε` has the slow-flow rate `T Re(c_e c̄)/w` as a secant rate:
`(m(ε, r) − m(ε, 0))/(εr) → T Re(c_e c̄)/w` as `ε, r → 0` with `ε/|r| → 0`
(`averagingN_margin_secant_rate`).

Scope.
* Generic: the core of `MarginRate.averagingN_margin_rate` (`fullN`, a continuous bounded `O(ε²)`
  remainder independent of `r`, `ρ(e^{TA_s}) < 1`, `Δ² < |c|²`), with the family of first-order
  matrices `A(r)` continuous in `r` (so that `{A(r) : |r| ≤ r₀}` is compact).
* The exact margin at fixed `ε` is `1 − |μ_c|` for any critical multiplier `μ_c` (real, of
  maximal modulus); the statements hold for every choice of critical multipliers.
* What is proved is a secant rate in the regime `ε ≤ κ|r|`, `|r| ≤ ρ`. The uniform `O(ε²)`
  bound does not control the `r`-derivative of the remainder. The Duhamel derivative of the
  monodromy (`Periodic.hasDerivAt_transition_param`), the derivative of a simple multiplier
  (`Semisimple.hasDerivAt_simple_eigenvalue`) and the resulting pointwise derivative of the exact
  margin at fixed `ε` for a simple critical multiplier
  (`MarginDerivative.fullN_hasDerivAt_margin`) are in
  `theorem/ParametricResonance/MarginDerivative.lean`; its comparison with the slow-flow rate up
  to `O(ε²)` uniformly in `r`, `m'(ε, r) = −εT w'(r) + O(ε²)`, is
  `MarginDerivativeUniform.fullN_margin_derivative_uniform` (the critical multiplier is negative
  and simple, with eigenvectors `w v ≠ 0`; no hypothesis at it).

Source: wave-13 brief, items 4 and 8; `BlockAveraging.monodromy_blocks_of_frame`,
`BlockAveraging.monodromy_blocks`, `BlockMargin.block_margin`, `MarginRate.averagingN_margin_rate`,
`EarlyWarning.margin_sensitivity`; J. A. Sanders, F. Verhulst, J. Murdock, *Averaging Methods in
Nonlinear Dynamical Systems* (2007), ch. 2 (first-order averaging with uniform constants); IEEE PES
TR-110 "Forced Oscillations in Power Systems" (2023), §3.3 (energy-based source location).

Results.
* `monodromy_blocks_of_frame_uniform` — block estimates with one constant for a family of
  standard forms with common bounds `M`, `M_G` and common `E`.
* `monodromy_blocks_uniform` — `monodromy_blocks` with one constant for all `A₁` in a compact set.
* `averagingN_margin_expansion_uniform` — `|margin(μ_c) − εT(α₀ − w(r))| ≤ Kε²` for all
  `|r| ≤ r₀` and all `0 < ε ≤ ε₀`.
* `averagingN_margin_secant_rate` — the secant rate of the exact margin at fixed `ε`.

Corrections.
* `MarginRate` (only the iterated limit `ε → 0`, then `r → 0`): the `O(ε²)` constant is uniform
  in `r`, and the exact margin at fixed `ε` has the slow-flow rate as its secant rate for
  `ε ≪ |r| ≪ 1`; the pointwise `r`-derivative at fixed `ε` exists for a simple critical
  multiplier (`MarginDerivative`), and it equals `−εT w'(r) + O(ε²)` uniformly in `r`
  (`MarginDerivativeUniform`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section

namespace powerlib.ParametricResonance.BlockAveraging

open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator
open TwoToOne (modReal left right)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **Block estimates of the monodromy from a frame change, uniform over a family.** For a family
`p ↦ (A_p, F_p, G_p, M_{s,p})` with the hypotheses of `monodromy_blocks_of_frame` and common
bounds `‖F_p‖ ≤ M`, `‖G_{p,ε}‖ ≤ M_G` and a common `E`, one constant `C` gives, for every `p` and
`0 < ε ≤ min(1, ε₁)`, `Φ_{A_p,ε}(T) = [[P, Q], [R, S]]` with `‖P + I + εT M_{s,p}‖ ≤ Cε²`,
`‖Q‖, ‖R‖ ≤ Cε`, `‖S − E‖ ≤ Cε`. -/
@[tmio T, powerlib_foundation] theorem monodromy_blocks_of_frame_uniform {ι : Type*}
    {A : ι → ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {F : ι → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {G : ι → ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {T M MG ε1 : ℝ} (hT : 0 < T)
    (hF : ∀ p, Continuous (F p)) (hM0 : 0 ≤ M) (hM : ∀ p t, ‖F p t‖ ≤ M) (hMG0 : 0 ≤ MG)
    (hG : ∀ p ε, 0 < ε → ε ≤ ε1 → Continuous (G p ε) ∧ ∀ t, ‖G p ε t‖ ≤ MG)
    {Ms : ι → Matrix (Fin 2) (Fin 2) ℝ}
    (h11 : ∀ p, (T⁻¹ • ∫ t in (0 : ℝ)..T, F p t).toBlocks₁₁ = Ms p) (E : Matrix Y Y ℝ)
    (hframe : ∀ p ε, 0 < ε → ε ≤ ε1 → Periodic.monodromy (A p ε) T 0 =
      fromBlocks (-1) 0 0 E * Periodic.monodromy (fun t => ε • (F p t + ε • G p ε t)) T 0) :
    ∃ C, 0 ≤ C ∧ ∀ p ε, 0 < ε → ε ≤ 1 → ε ≤ ε1 → ∃ (P : Matrix (Fin 2) (Fin 2) ℝ)
      (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      Periodic.monodromy (A p ε) T 0 = fromBlocks P Q R S ∧
      ‖P + 1 + (ε * T) • Ms p‖ ≤ C * ε ^ 2 ∧
      ‖Q‖ ≤ C * ε ∧ ‖R‖ ≤ C * ε ∧ ‖S - E‖ ≤ C * ε := by
  set K := (M + MG) * T * ((M + MG) * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ *
    Real.exp ((M + MG) * T))) + T * MG with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set C0 := T * M + K with hC0
  have hC00 : 0 ≤ C0 := by positivity
  set e := ‖E‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  have hCC : C0 ≤ C0 * (1 + e) := le_mul_of_one_le_right hC00 (by linarith)
  have hCe : e * C0 ≤ C0 * (1 + e) := by
    rw [mul_comm e C0]; exact mul_le_mul_of_nonneg_left (by linarith) hC00
  refine ⟨C0 * (1 + e), by positivity, fun p ε hε hε1 hεε1 => ?_⟩
  set Fbar := T⁻¹ • ∫ t in (0 : ℝ)..T, F p t with hFbar
  have havg : ∫ t in (0 : ℝ)..T, F p t = T • Fbar := by
    rw [hFbar, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
  have hFb : ‖Fbar‖ ≤ M := norm_average_le hT (hM p)
  have h11p : Fbar.toBlocks₁₁ = Ms p := h11 p
  obtain ⟨hGc, hGb⟩ := hG p ε hε hεε1
  have hexp := Averaging.monodromy_expansion_pert (hF p) hGc (hM p) hGb hM0 hMG0 hT.le havg hε.le
    hε1
  set Φz := Periodic.monodromy (fun t => ε • (F p t + ε • G p ε t)) T 0 with hΦz
  set R2 := Φz - 1 - (ε * T) • Fbar with hR2
  have hR2n : ‖R2‖ ≤ K * ε ^ 2 := by
    rw [hR2, hΦz]
    refine hexp.trans (le_of_eq ?_)
    rw [hK]; ring
  have hΦzR : Φz = 1 + (ε * T) • Fbar + R2 := by rw [hR2]; abel
  have hmono : Periodic.monodromy (A p ε) T 0 = fromBlocks (-Φz.toBlocks₁₁)
      (-Φz.toBlocks₁₂) (E * Φz.toBlocks₂₁) (E * Φz.toBlocks₂₂) := by
    rw [hframe p ε hε hεε1, ← hΦz]
    conv_lhs => rw [← fromBlocks_toBlocks Φz]
    rw [fromBlocks_multiply]
    simp
  obtain ⟨b11, b12, b21, b22⟩ := norm_toBlocks_le R2
  obtain ⟨f11, f12, f21, f22⟩ := norm_toBlocks_le Fbar
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have h12 : Φz.toBlocks₁₂ = (ε * T) • Fbar.toBlocks₁₂ + R2.toBlocks₁₂ := by
    rw [hΦzR]; ext i j; simp [Matrix.toBlocks₁₂]
  have h21 : Φz.toBlocks₂₁ = (ε * T) • Fbar.toBlocks₂₁ + R2.toBlocks₂₁ := by
    rw [hΦzR]; ext i j; simp [Matrix.toBlocks₂₁]
  have h22 : Φz.toBlocks₂₂ = 1 + ((ε * T) • Fbar.toBlocks₂₂ + R2.toBlocks₂₂) := by
    rw [hΦzR]; ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply, add_assoc]
  have h11' : -Φz.toBlocks₁₁ + 1 + (ε * T) • Ms p = -R2.toBlocks₁₁ := by
    rw [hΦzR, ← h11p]
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]; ring
  have hblk : ∀ (Fb Rb : ℝ), Fb ≤ M → Rb ≤ K * ε ^ 2 → ε * T * Fb + Rb ≤ (T * M + K) * ε := by
    intro Fb Rb hFb' hRb
    have h1 : ε * T * Fb ≤ ε * T * M := by
      have : 0 ≤ ε * T := by positivity
      exact mul_le_mul_of_nonneg_left hFb' this
    have h2 : K * ε ^ 2 ≤ K * ε := mul_le_mul_of_nonneg_left hε2 hK0
    nlinarith
  have hoff : ∀ (Fb : Matrix Y (Fin 2) ℝ) (Rb : Matrix Y (Fin 2) ℝ), ‖Fb‖ ≤ M →
      ‖Rb‖ ≤ K * ε ^ 2 → ‖E * ((ε * T) • Fb + Rb)‖ ≤ C0 * (1 + e) * ε := by
    intro Fb Rb hFb' hRb
    refine (linfty_opNorm_mul _ _).trans ?_
    have h : ‖(ε * T) • Fb + Rb‖ ≤ (T * M + K) * ε := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact hblk _ _ hFb' hRb
    calc ‖E‖ * ‖(ε * T) • Fb + Rb‖ ≤ e * (C0 * ε) := mul_le_mul_of_nonneg_left h he0
      _ = e * C0 * ε := by ring
      _ ≤ C0 * (1 + e) * ε := mul_le_mul_of_nonneg_right hCe hε.le
  have hdiag : ‖E * ((ε * T) • Fbar.toBlocks₂₂ + R2.toBlocks₂₂)‖ ≤ C0 * (1 + e) * ε := by
    refine (linfty_opNorm_mul _ _).trans ?_
    have h : ‖(ε * T) • Fbar.toBlocks₂₂ + R2.toBlocks₂₂‖ ≤ (T * M + K) * ε := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact hblk _ _ (f22.trans hFb) (b22.trans hR2n)
    calc ‖E‖ * ‖(ε * T) • Fbar.toBlocks₂₂ + R2.toBlocks₂₂‖ ≤ e * (C0 * ε) :=
          mul_le_mul_of_nonneg_left h he0
      _ = e * C0 * ε := by ring
      _ ≤ C0 * (1 + e) * ε := mul_le_mul_of_nonneg_right hCe hε.le
  refine ⟨_, _, _, _, hmono, ?_, ?_, ?_, ?_⟩
  · rw [h11', norm_neg]
    refine b11.trans (hR2n.trans ?_)
    have h1 : K * ε ^ 2 ≤ C0 * ε ^ 2 :=
      mul_le_mul_of_nonneg_right (by rw [hC0]; exact le_add_of_nonneg_left (mul_nonneg hT.le hM0))
        (sq_nonneg ε)
    exact h1.trans (mul_le_mul_of_nonneg_right hCC (sq_nonneg ε))
  · rw [h12, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (hblk _ _ (f12.trans hFb) (b12.trans hR2n)).trans
      (mul_le_mul_of_nonneg_right hCC hε.le)
  · rw [h21]; exact hoff _ _ (f21.trans hFb) (b21.trans hR2n)
  · rw [h22, Matrix.mul_add, Matrix.mul_one, add_sub_cancel_left]; exact hdiag

/-- **The standard form is bounded uniformly over a compact set of first-order matrices.** -/
@[tmio T, powerlib_foundation] theorem exists_bound_Fzc_uniform (s d ω : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (As : Matrix Y Y ℝ) {𝒦 : Set (Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)} (h𝒦 : IsCompact 𝒦)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ A ∈ 𝒦, ∀ t, ‖Fzc s d ω T As A B t‖ ≤ M := by
  have hmod : Continuous fun x : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ × ℝ => modReal x.1 ω x.2 := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [TwoToOne.modReal, NormalForm.pumpRe]
    have h : Continuous fun x : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ × ℝ => x.1 i j :=
      (continuous_apply_apply i j).comp continuous_fst
    fun_prop
  have hcont : Continuous fun x : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ × ℝ =>
      Fz s d ω As x.1 B x.2 := by
    unfold Fz
    exact continuous_const.add ((((continuous_psiInv ω As).comp continuous_snd).mul
      (hmod.add continuous_const)).mul ((continuous_psi ω As).comp continuous_snd))
  obtain ⟨M, hM⟩ := (h𝒦.prod (isCompact_Icc (a := (0 : ℝ)) (b := T))).exists_bound_of_continuousOn
    hcont.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun A hA t =>
    (hM (A, clampT T t) ⟨hA, clampT_mem hT t⟩).trans (le_max_left _ _)⟩

/-- **The block estimates of the monodromy, uniform over a compact set of first-order
matrices.** In the setting of `monodromy_blocks`, for every compact set `𝒦` of complex
first-order matrices `A₁` there is one `C` such that for every `A₁ ∈ 𝒦` and
`0 < ε ≤ min(1, ε₁)`: `Φ(T) = [[P, Q], [R, S]]` with `‖P + I + εT M_slow(A₁)‖ ≤ Cε²`,
`‖Q‖, ‖R‖ ≤ Cε`, `‖S − e^{TA_s}‖ ≤ Cε`, `T = 2π/ω`. -/
@[tmio T, powerlib_foundation] theorem monodromy_blocks_uniform (s d : ℝ) {ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) {𝒦 : Set (Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)} (h𝒦 : IsCompact 𝒦)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    {ε1 CR : ℝ} (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) :
    ∃ C, 0 ≤ C ∧ ∀ A ∈ 𝒦, ∀ ε, 0 < ε → ε ≤ 1 → ε ≤ ε1 → ∃ (P : Matrix (Fin 2) (Fin 2) ℝ)
      (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      Periodic.monodromy (fullN s d ω As A B Rm ε) (2 * Real.pi / ω) 0 = fromBlocks P Q R S ∧
      ‖P + 1 + (ε * (2 * Real.pi / ω)) • slowFlowMatrix (s - shiftRe B) (d - shiftIm B)
          (Element.pump A.toBlocks₁₁ left right / 2)‖ ≤ C * ε ^ 2 ∧
      ‖Q‖ ≤ C * ε ∧ ‖R‖ ≤ C * ε ∧ ‖S - expS As (2 * Real.pi / ω)‖ ≤ C * ε := by
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨M, hM0, hM⟩ := exists_bound_Fzc_uniform s d ω hT.le As h𝒦 B
  obtain ⟨CP, hCP0, hCP⟩ := exists_bound_psi ω As T
  have hpsiT : Psi ω As T = fromBlocks (-1) 0 0 (expS As T) := psi_period hω.ne' As
  obtain ⟨C, hC, h⟩ := monodromy_blocks_of_frame_uniform (ι := 𝒦)
    (A := fun p ε => fullN s d ω As p.1 B Rm ε) (F := fun p => Fzc s d ω T As p.1 B)
    (G := fun _ => Gzc ω T As Rm) hT (fun p => continuous_Fzc s d ω T As p.1 B) hM0
    (fun p t => hM p.1 p.2 t) (MG := CP * max CR 0 * CP) (by positivity)
    (fun p ε hε hεε1 => ⟨continuous_Gzc ω T As Rm ε (hRc ε hε hεε1), fun t =>
      bound_Gzc ω As Rm hT.le hCP (fun t => (hRb ε hε hεε1 t).trans (le_max_left _ _)) t⟩)
    (fun p => average_toBlocks₁₁ s d hω As p.1 B) (expS As T) (fun p ε hε hεε1 => by
      simp only [Periodic.monodromy, zero_add]
      rw [transition_fullN s d ω hT.le As p.1 B Rm ε (hRc ε hε hεε1), hpsiT])
  exact ⟨C, hC, fun A hA => h ⟨A, hA⟩⟩

end powerlib.ParametricResonance.BlockAveraging

namespace powerlib.ParametricResonance.MarginRate

open Complex Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Margin (margin margin_ofReal)
open TwoToOne (left right)
open BlockAveraging (expS fullN shiftRe shiftIm)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The margin expansion of a weakened core, uniform in the weakening.** In the setting of
`averagingN_margin_rate`, with the first-order matrices `A(r)` continuous in `r` and pump
coefficient `c − r c_e`, `Δ² < |c|²`: there are `r₀, ε₀ > 0` and `K` such that for all
`|r| ≤ r₀` and `0 < ε ≤ ε₀` the monodromy of the core has a real critical multiplier `μ_c`
(every multiplier of modulus `≤ |μ_c|`) with `|margin(μ_c) − εT(α₀ − w(r))| ≤ Kε²`,
`w(r) = √(|c − r c_e|² − Δ²)`, `T = 2π/ω`. -/
@[tmio T, powerlib_foundation] theorem averagingN_margin_expansion_uniform {s d ω : ℝ}
    (hω : 0 < ω) (As : Matrix Y Y ℝ) (A : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hA : Continuous A) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) {c cₑ : ℂ}
    (hpump : ∀ r : ℝ, Element.pump (A r).toBlocks₁₁ left right / 2 = c - (r : ℂ) * cₑ)
    (hsplit : (d - shiftIm B) ^ 2 < ‖c‖ ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∃ r₀ > 0, ∃ ε₀ > 0, ∃ K, 0 ≤ K ∧ ∀ r, |r| ≤ r₀ → ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ μc : ℝ, (μc : ℂ) ∈ spectrum ℂ
        ((Periodic.monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ)) ∧
      (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω)
        0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ |μc|) ∧
      |margin μc - ε * (2 * Real.pi / ω * (s - shiftRe B -
          Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - (d - shiftIm B) ^ 2)))| ≤ K * ε ^ 2 := by
  set α₀ := s - shiftRe B with hα₀
  set Δ := d - shiftIm B with hΔ
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  -- a neighbourhood of `r = 0` on which the slow exponents stay separated by `γ`
  set γ := ‖c‖ - |Δ| with hγ
  have hγ0 : 0 < γ := by
    have h1 : |Δ| < ‖c‖ := by
      rw [← abs_norm]; exact sq_lt_sq.1 hsplit
    linarith
  set r₀ := γ / (2 * (‖cₑ‖ + 1)) with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have hwr : ∀ r : ℝ, |r| ≤ r₀ → γ ^ 2 / 4 ≤ ‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2 := by
    intro r hr
    have h1 : |r| * ‖cₑ‖ ≤ γ / 2 := by
      calc |r| * ‖cₑ‖ ≤ r₀ * (‖cₑ‖ + 1) :=
            mul_le_mul hr (by linarith) (norm_nonneg _) hr₀0.le
        _ = γ / 2 := by rw [hr₀]; field_simp
    have h2 : ‖c‖ - |r| * ‖cₑ‖ ≤ ‖c - (r : ℂ) * cₑ‖ := by
      have := norm_sub_norm_le c ((r : ℂ) * cₑ)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    have h3 : |Δ| + γ / 2 ≤ ‖c - (r : ℂ) * cₑ‖ := by linarith
    have h4 : (|Δ| + γ / 2) ^ 2 ≤ ‖c - (r : ℂ) * cₑ‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    have h5 : Δ ^ 2 = |Δ| ^ 2 := (sq_abs Δ).symm
    nlinarith [abs_nonneg Δ]
  -- the slow matrices and exponents are bounded on `[−r₀, r₀]`
  have hMc : Continuous fun r : ℝ => slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [slowFlowMatrix] <;> fun_prop
  have hfc : Continuous fun r : ℝ => ‖slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)‖ +
      |-α₀ + Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2)| := by
    refine hMc.norm.add ?_
    fun_prop
  obtain ⟨Bd, hBd⟩ := (isCompact_Icc (a := -r₀) (b := r₀)).exists_bound_of_continuousOn
    hfc.continuousOn
  set Bm := max Bd 0 with hBm
  have hBm0 : 0 ≤ Bm := le_max_right _ _
  have hbnd : ∀ r : ℝ, |r| ≤ r₀ → ‖slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)‖ ≤ Bm ∧
      |-α₀ + Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2)| ≤ Bm := by
    intro r hr
    have h := (hBd r (abs_le.1 hr)).trans (le_max_left Bd 0)
    rw [Real.norm_of_nonneg (by positivity)] at h
    exact ⟨by linarith [abs_nonneg (-α₀ + Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2))],
      by linarith [norm_nonneg (slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ))]⟩
  -- uniform block estimates over the compact set `A([−r₀, r₀])`
  obtain ⟨C, hC, hblk⟩ := BlockAveraging.monodromy_blocks_uniform s d hω As
    ((isCompact_Icc (a := -r₀) (b := r₀)).image hA) B Rm hRc hRb
  obtain ⟨K, hK, h⟩ := BlockMargin.block_margin (Y := Y) hT hρ (B := Bm) (g := γ) hBm0 hγ0 hC
  obtain ⟨u, hu0, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((h.and (Ioo_mem_nhdsGT one_pos)).and (Ioo_mem_nhdsGT hε1))
  have hu0' : (0 : ℝ) < u := hu0
  refine ⟨r₀, hr₀0, u / 2, by positivity, K, hK, fun r hr ε hε hεu => ?_⟩
  obtain ⟨⟨hε', ⟨_, hεo⟩⟩, ⟨_, hεe⟩⟩ := hu ⟨hε, by linarith⟩
  obtain ⟨P, Q, R, S, heq, hP, hQ, hR, hS⟩ :=
    hblk (A r) ⟨r, abs_le.1 hr, rfl⟩ ε hε hεo.le hεe.le
  rw [hpump] at hP
  set w := Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2) with hw
  have hw2 : w ^ 2 = ‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2 :=
    Real.sq_sqrt (by nlinarith [hwr r hr])
  have hwγ : γ / 2 ≤ w := by
    rw [hw]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [hwr r hr]
  have htr := trace_slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)
  have hdet := det_slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)
  have hroot : (-α₀ + w) ^ 2 - (slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)).trace * (-α₀ + w) +
      (slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)).det = 0 := by
    rw [htr, hdet]; linear_combination hw2
  obtain ⟨μc, hμc, hcrit, -, hm⟩ := hε' (slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)) (-α₀ + w)
    (hbnd r hr).1 (hbnd r hr).2 hroot (by rw [htr]; linarith) P Q R S hP hQ hR hS
  rw [heq]
  refine ⟨μc, hμc, hcrit, ?_⟩
  have e : margin μc - ε * (T * (α₀ - w)) = margin μc + ε * T * (-α₀ + w) := by ring
  rw [e]
  exact hm

/-- **The margin rate of the full core at fixed `ε`, as a secant rate.** In the setting of
`averagingN_margin_expansion_uniform`, let `w = √(|c|² − Δ²)` and `T = 2π/ω`. For every `η > 0`
there are `ρ, κ > 0` such that for `0 < |r| ≤ ρ`, `0 < ε ≤ κ|r|` and any critical multipliers
`μ₀` of the core at `(ε, 0)` and `μ_r` at `(ε, r)` (real, every multiplier of modulus at most
theirs): `|(margin(μ_r) − margin(μ₀))/(εr) − T Re(c_e c̄)/w| ≤ η`. The exact margin at fixed `ε`
changes with the weakening `r` at `ε` times the slow-flow rate, up to `η`, for `ε ≪ |r| ≪ 1`. -/
@[tmio T, powerlib_foundation] theorem averagingN_margin_secant_rate {s d ω : ℝ}
    (hω : 0 < ω) (As : Matrix Y Y ℝ) (A : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (hA : Continuous A) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) {c cₑ : ℂ}
    (hpump : ∀ r : ℝ, Element.pump (A r).toBlocks₁₁ left right / 2 = c - (r : ℂ) * cₑ)
    (hsplit : (d - shiftIm B) ^ 2 < ‖c‖ ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∃ κ > 0, ∀ r ε : ℝ, r ≠ 0 → |r| ≤ ρ → 0 < ε → ε ≤ κ * |r| → ∀ μ₀ μr : ℝ,
      (μ₀ : ℂ) ∈ spectrum ℂ
        ((Periodic.monodromy (fullN s d ω As (A 0) B Rm ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ)) →
      (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fullN s d ω As (A 0) B Rm ε) (2 * Real.pi / ω)
        0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ |μ₀|) →
      (μr : ℂ) ∈ spectrum ℂ
        ((Periodic.monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ)) →
      (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fullN s d ω As (A r) B Rm ε) (2 * Real.pi / ω)
        0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ |μr|) →
      |(margin μr - margin μ₀) / (ε * r) - 2 * Real.pi / ω * ((cₑ * (starRingEnd ℂ) c).re /
        Real.sqrt (‖c‖ ^ 2 - (d - shiftIm B) ^ 2))| ≤ η := by
  set T := 2 * Real.pi / ω with hTdef
  set f : ℝ → ℝ := fun r => T * (s - shiftRe B -
    Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - (d - shiftIm B) ^ 2)) with hf
  set rate := T * ((cₑ * (starRingEnd ℂ) c).re / Real.sqrt (‖c‖ ^ 2 - (d - shiftIm B) ^ 2))
    with hrate
  obtain ⟨r₀, hr₀, ε₀, hε₀, K, hK, hunif⟩ := averagingN_margin_expansion_uniform hω As A hA B
    Rm hε1 hRc hRb hpump hsplit hρ
  have hder : HasDerivAt f rate 0 := slowCoefficient_hasDerivAt
    (Real.sqrt_pos.mpr (by linarith)) (Real.sq_sqrt (by linarith))
  obtain ⟨δ₁, hδ₁, hslope⟩ := Metric.tendsto_nhdsWithin_nhds.1
    (hasDerivAt_iff_tendsto_slope.1 hder) (η / 2) (by positivity)
  set ρ := min r₀ (δ₁ / 2) with hρdef
  have hρ0 : 0 < ρ := lt_min hr₀ (by positivity)
  set κ := min (ε₀ / ρ) (η / (4 * (K + 1))) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  refine ⟨ρ, hρ0, κ, hκ0, fun r ε hr0 hr hε hεr μ₀ μr h0 hc0 hr' hcr => ?_⟩
  have hrpos : 0 < |r| := abs_pos.2 hr0
  have hεε₀ : ε ≤ ε₀ := by
    calc ε ≤ κ * |r| := hεr
      _ ≤ ε₀ / ρ * ρ := mul_le_mul (min_le_left _ _) hr (abs_nonneg r) (by positivity)
      _ = ε₀ := by field_simp
  -- the margins of any two critical multipliers agree
  have hsame : ∀ (x y : ℝ) (Mx : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ), (x : ℂ) ∈ spectrum ℂ Mx →
      (∀ μ ∈ spectrum ℂ Mx, ‖μ‖ ≤ |x|) → (y : ℂ) ∈ spectrum ℂ Mx →
      (∀ μ ∈ spectrum ℂ Mx, ‖μ‖ ≤ |y|) → margin x = margin y := by
    intro x y Mx hx hxc hy hyc
    have h1 := hxc _ hy
    have h2 := hyc _ hx
    rw [Complex.norm_real, Real.norm_eq_abs] at h1 h2
    rw [margin_ofReal, margin_ofReal, le_antisymm h2 h1]
  obtain ⟨m0, hm0, hm0c, he0⟩ := hunif 0 (by simp; exact hr₀.le) ε hε hεε₀
  obtain ⟨m1, hm1, hm1c, he1⟩ := hunif r (hr.trans (min_le_left _ _)) ε hε hεε₀
  rw [hsame μ₀ m0 _ h0 hc0 hm0 hm0c, hsame μr m1 _ hr' hcr hm1 hm1c]
  have hf0 : ε * f 0 = ε * (T * (s - shiftRe B -
      Real.sqrt (‖c - ((0 : ℝ) : ℂ) * cₑ‖ ^ 2 - (d - shiftIm B) ^ 2))) := rfl
  -- the slope of the first-order coefficient
  have hsl : |(f r - f 0) / r - rate| ≤ η / 2 := by
    have hmem : r ∈ ({0}ᶜ : Set ℝ) := hr0
    have hd : dist r 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero]
      exact hr.trans_lt ((min_le_right _ _).trans_lt (by linarith))
    have := hslope hmem hd
    rw [Real.dist_eq, slope_def_field, sub_zero] at this
    exact this.le
  -- the remainders
  set e0 := margin m0 - ε * f 0 with he0def
  set e1 := margin m1 - ε * f r with he1def
  have hsplit' : (margin m1 - margin m0) / (ε * r) - rate =
      ((f r - f 0) / r - rate) + (e1 - e0) / (ε * r) := by
    rw [he0def, he1def]
    field_simp
    ring
  have hrem : |(e1 - e0) / (ε * r)| ≤ η / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hε, div_le_iff₀ (by positivity)]
    have h1 : |e1 - e0| ≤ 2 * K * ε ^ 2 := by
      have := abs_sub e1 e0
      linarith [he0, he1]
    have h2 : ε ≤ η / (4 * (K + 1)) * |r| :=
      hεr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg r))
    have h3 : 2 * K * ε ≤ η / 2 * |r| := by
      have h4 : 2 * K * ε ≤ 2 * K * (η / (4 * (K + 1)) * |r|) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 2 * K * (η / (4 * (K + 1)) * |r|) ≤ η / 2 * |r| := by
        rw [show 2 * K * (η / (4 * (K + 1)) * |r|) = (K / (K + 1)) * (η / 2 * |r|) by
          field_simp; ring]
        have : K / (K + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        have : 0 ≤ η / 2 * |r| := by positivity
        nlinarith
      linarith
    calc |e1 - e0| ≤ 2 * K * ε ^ 2 := h1
      _ = (2 * K * ε) * ε := by ring
      _ ≤ (η / 2 * |r|) * ε := mul_le_mul_of_nonneg_right h3 hε.le
      _ = η / 2 * (ε * |r|) := by ring
  rw [hsplit']
  calc |((f r - f 0) / r - rate) + (e1 - e0) / (ε * r)|
      ≤ |(f r - f 0) / r - rate| + |(e1 - e0) / (ε * r)| := abs_add_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add hsl hrem
    _ = η := by ring

end powerlib.ParametricResonance.MarginRate
