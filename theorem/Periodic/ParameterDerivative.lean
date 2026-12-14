import theorem.Stochastic.StroboscopicChain
import theorem.Periodic.Persistence

/-! # The parameter derivative of the transition matrix (Duhamel formula)

For two continuous state matrices the transition matrices differ by the variation-of-constants
(Duhamel) integral `Φ_B(t, s) − Φ_A(t, s) = ∫ₛᵗ Φ_B(t, τ) (B(τ) − A(τ)) Φ_A(τ, s) dτ`
(`transition_sub_eq_integral`: `τ ↦ Φ_B(t, τ) Φ_A(τ, s)` has derivative
`−Φ_B(t, τ)(B − A)(τ)Φ_A(τ, s)`). For a family `A(r, t)` differentiable in the parameter `r`
uniformly in time, the transition matrix is differentiable in `r` with
`∂_r Φ_r(t, s) = ∫ₛᵗ Φ_r(t, τ) ∂_rA(r, τ) Φ_r(τ, s) dτ` (`hasDerivAt_transition_param`), and it is
`C¹` in `r` when `∂_rA` is continuous in `r` uniformly in time (`contDiff_transition_param`). With
`t = T`, `s = 0` and a `T`-periodic family this is the parameter derivative of the monodromy
`∂_r Φ(T) = ∫₀ᵀ Φ(T, τ) ∂_rA(τ) Φ(τ, 0) dτ`.

Scope.
* Generic: real state matrices on a finite index type with the operator `L∞` norm; the
  transition matrix of `theorem/Periodic/Transition.lean`; forward times `s ≤ t`.
* The family `A(ρ, ·)` is continuous in time for every `ρ`; at the point `r`, `A(r, ·)` and the
  derivative `A'(·)` are bounded, and the difference quotient converges uniformly in time:
  `‖A(r + h, τ) − A(r, τ) − h A'(τ)‖ ≤ η|h|` for all `τ` and all small `h` (every `η > 0`). This
  holds for every family `A(r, t) = Σ_k f_k(r) G_k(t)` with differentiable `f_k` and bounded
  `G_k`, for instance a pump amplitude entering through `Re{A₁(r) e^{jωt}}`.
* No model family.

Source: the variation-of-constants formula and differentiable dependence of solutions of linear
ODEs on parameters (Hartman, *Ordinary Differential Equations*, Ch. V, Thm. 3.1; Coddington–
Levinson, *Theory of Ordinary Differential Equations*, Ch. 1, §7); wave-14 brief H4, item 1;
`theorem/ParametricResonance/MarginRateUniform.lean` (Scope: "the Duhamel formula for `∂_r Φ` …
is not in the library"); `Strobo.hasDerivAt_transition_right`, `Dynamics.stm_hasDerivAt`,
`Periodic.norm_transition_le`, `Periodic.norm_transition_sub_le`.

Results.
* `transition_sub_eq_integral` — the Duhamel identity for two continuous state matrices.
* `hasDerivAt_transition_param` — `∂_r Φ_r(t, s) = ∫ₛᵗ Φ_r(t, τ) A'(τ) Φ_r(τ, s) dτ`.
* `contDiff_transition_param` — `r ↦ Φ_r(t, s)` is `C¹`.
* `norm_duhamel_sub_le` — the Duhamel compression `∫ Φ F Φ` is Lipschitz in the state matrix.

Family and connection conclusions.
None: static evidence on linear time-varying systems.
-/

noncomputable section

namespace powerlib.Periodic

open Set Filter Topology Asymptotics
open scoped Matrix.Norms.Operator Interval

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The Duhamel identity.** For continuous state matrices `A`, `B`:
`Φ_B(t, s) − Φ_A(t, s) = ∫ₛᵗ Φ_B(t, τ) (B(τ) − A(τ)) Φ_A(τ, s) dτ` (the derivative of
`τ ↦ Φ_B(t, τ) Φ_A(τ, s)` is `−Φ_B(t, τ)(B − A)(τ)Φ_A(τ, s)`). -/
@[tmio T, powerlib_foundation] theorem transition_sub_eq_integral {A B : ℝ → Matrix X X ℝ}
    (hA : Continuous A) (hB : Continuous B) (t s : ℝ) :
    transition B t s - transition A t s =
      ∫ τ in s..t, transition B t τ * (B τ - A τ) * transition A τ s := by
  have hcA : Continuous fun τ => transition A τ s :=
    continuous_iff_continuousAt.2 fun τ => (Dynamics.stm_hasDerivAt hA τ s).continuousAt
  have hcB : Continuous fun τ => transition B t τ :=
    Stochastic.Strobo.continuous_transition_right hB t
  have hg : ∀ τ ∈ uIcc s t, HasDerivAt (fun τ => transition B t τ * transition A τ s)
      (-(transition B t τ * (B τ - A τ) * transition A τ s)) τ := by
    intro τ _
    have h := (Stochastic.Strobo.hasDerivAt_transition_right hB t τ).mul
      (Dynamics.stm_hasDerivAt hA τ s)
    refine h.congr_deriv ?_
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.neg_mul]
    abel
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hg
    (((hcB.mul (hB.sub hA)).mul hcA).neg.intervalIntegrable s t)
  rw [intervalIntegral.integral_neg] at h
  simp only [LinearSystems.stateTransitionMatrix_self, Matrix.one_mul, Matrix.mul_one] at h
  rw [← neg_neg (∫ τ in s..t, transition B t τ * (B τ - A τ) * transition A τ s), h]
  abel

/-- Pointwise form of the Duhamel remainder: for `‖Φ‖ ≤ G` on both transitions,
`‖B − A − hA'‖ ≤ a`, `‖Φ_B(t, τ) − Φ_A(t, τ)‖ ≤ b` and `‖A'‖ ≤ M'`, the integrand of
`Φ_B − Φ_A − h ∂_rΦ` is bounded by `G a G + |h| b M' G`. -/
@[tmio T, powerlib_foundation] private theorem norm_duhamel_integrand_le
    {PB PA' QA B A A' : Matrix X X ℝ} {h G a b M' : ℝ} (hPB : ‖PB‖ ≤ G) (hQA : ‖QA‖ ≤ G)
    (hPA' : ‖PB - PA'‖ ≤ b) (hBA : ‖B - A - h • A'‖ ≤ a) (hA' : ‖A'‖ ≤ M') (hG : 0 ≤ G)
    (hM' : 0 ≤ M') :
    ‖PB * (B - A) * QA - h • (PA' * A' * QA)‖ ≤ G * a * G + |h| * b * M' * G := by
  have e : PB * (B - A) * QA - h • (PA' * A' * QA) =
      PB * (B - A - h • A') * QA + h • ((PB - PA') * A' * QA) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul ((norm_mul_le _ _).trans ?_) hQA (norm_nonneg _) (by
      exact mul_nonneg (hG) ((norm_nonneg _).trans hBA))
    exact mul_le_mul hPB hBA (norm_nonneg _) hG
  · rw [norm_smul, Real.norm_eq_abs, mul_assoc |h|, mul_assoc |h|]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
    refine (norm_mul_le _ _).trans ?_
    have hb0 : 0 ≤ b := (norm_nonneg _).trans hPA'
    refine (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hPA' hA' (norm_nonneg _) hb0))
      hQA (norm_nonneg _) (mul_nonneg hb0 hM')).trans_eq ?_
    ring

/-- **The parameter derivative of the transition matrix (Duhamel formula).** Let `A(ρ, ·)` be
continuous for every `ρ`, `A'` continuous, `‖A(r, τ)‖ ≤ M`, `‖A'(τ)‖ ≤ M'`, and let the
difference quotient converge uniformly in time:
`‖A(r + h, τ) − A(r, τ) − h A'(τ)‖ ≤ η|h|` for all `τ` and all small `h`, for every `η > 0`.
Then for `s ≤ t` the map `ρ ↦ Φ_ρ(t, s)` is differentiable at `r` with
`∂_r Φ_r(t, s) = ∫ₛᵗ Φ_r(t, τ) A'(τ) Φ_r(τ, s) dτ` (the Duhamel identity
`transition_sub_eq_integral` and the Grönwall estimate `norm_transition_sub_le`). -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_transition_param
    {A : ℝ → ℝ → Matrix X X ℝ} {A' : ℝ → Matrix X X ℝ} {r M M' : ℝ}
    (hA : ∀ ρ, Continuous (A ρ)) (hA' : Continuous A') (hM : ∀ τ, ‖A r τ‖ ≤ M)
    (hM' : ∀ τ, ‖A' τ‖ ≤ M')
    (hd : ∀ η > 0, ∀ᶠ h in 𝓝 (0 : ℝ), ∀ τ, ‖A (r + h) τ - A r τ - h • A' τ‖ ≤ η * |h|)
    {s t : ℝ} (hst : s ≤ t) :
    HasDerivAt (fun ρ => transition (A ρ) t s)
      (∫ τ in s..t, transition (A r) t τ * A' τ * transition (A r) τ s) r := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  set L := t - s with hL
  have hL0 : 0 ≤ L := sub_nonneg.2 hst
  set I1 := ‖(1 : Matrix X X ℝ)‖ with hI1
  set Kb := M + (M' + 1) with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  set G := I1 * Real.exp (Kb * L) with hG
  have hG0 : 0 ≤ G := by positivity
  set H := L * I1 * Real.exp ((Kb + Kb) * L) with hH
  have hH0 : 0 ≤ H := by positivity
  have hΦ : ∀ {B : ℝ → Matrix X X ℝ}, (∀ τ, ‖B τ‖ ≤ Kb) → ∀ σ τ, s ≤ σ → σ ≤ τ → τ ≤ t →
      ‖transition B τ σ‖ ≤ G := by
    intro B hB σ τ h1 h2 h3
    refine (norm_transition_le hB h2).trans ?_
    rw [Real.coe_toNNReal _ hKb0, hG]
    gcongr
    linarith
  refine hasDerivAt_iff_isLittleO_nhds_zero.2 (isLittleO_iff.2 fun c hc => ?_)
  set η := c / (2 * (L * G * G + 1)) with hη
  have hη0 : 0 < η := by positivity
  set δ := c / (2 * ((M' + 1) * H * M' * G * L + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [hd η hη0, hd 1 one_pos, Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos hδ0)]
    with h hh h1 hhb
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_min_iff] at hhb
  set B := A (r + h) with hBdef
  set A0 := A r with hA0def
  have hBA : ∀ τ, ‖B τ - A0 τ‖ ≤ |h| * (M' + 1) := by
    intro τ
    have e : B τ - A0 τ = (B τ - A0 τ - h • A' τ) + h • A' τ := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [h1 τ, hM' τ, abs_nonneg h]
  have hBb : ∀ τ, ‖B τ‖ ≤ Kb := by
    intro τ
    have e : B τ = A0 τ + (B τ - A0 τ) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    nlinarith [hM τ, hBA τ, abs_nonneg h]
  have hA0b : ∀ τ, ‖A0 τ‖ ≤ Kb := fun τ => (hM τ).trans (by linarith)
  have hcA : Continuous fun τ => transition A0 τ s :=
    continuous_iff_continuousAt.2 fun τ => (Dynamics.stm_hasDerivAt (hA r) τ s).continuousAt
  have hcB : Continuous fun τ => transition B t τ :=
    Stochastic.Strobo.continuous_transition_right (hA (r + h)) t
  have hcA' : Continuous fun τ => transition A0 t τ :=
    Stochastic.Strobo.continuous_transition_right (hA r) t
  show ‖transition B t s - transition A0 t s -
      h • ∫ τ in s..t, transition A0 t τ * A' τ * transition A0 τ s‖ ≤ c * ‖h‖
  rw [transition_sub_eq_integral (hA r) (hA (r + h)), ← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_sub
      (f := fun τ => transition B t τ * (B τ - A0 τ) * transition A0 τ s)
      (g := fun τ => h • (transition A0 t τ * A' τ * transition A0 τ s))
      (((hcB.mul ((hA (r + h)).sub (hA r))).mul hcA).intervalIntegrable s t)
      ((((hcA'.mul hA').mul hcA).const_smul h).intervalIntegrable s t)]
  set C := G * (η * |h|) * G + |h| * (|h| * (M' + 1) * H) * M' * G with hC
  have hpt : ∀ τ ∈ Ι s t, ‖transition B t τ * (B τ - A0 τ) * transition A0 τ s -
      h • (transition A0 t τ * A' τ * transition A0 τ s)‖ ≤ C := by
    intro τ hτ
    rw [uIoc_of_le hst] at hτ
    have hsub := norm_transition_sub_le (hA (r + h)) (hA r) hBb hA0b hBA hτ.2
    have hsub' : ‖transition B t τ - transition A0 t τ‖ ≤ |h| * (M' + 1) * H := by
      refine hsub.trans ?_
      rw [hH]
      have h2 : t - τ ≤ L := by rw [hL]; linarith [hτ.1]
      have h3 : 0 ≤ t - τ := by linarith [hτ.2]
      have h4 : Real.exp ((Kb + Kb) * (t - τ)) ≤ Real.exp ((Kb + Kb) * L) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 (by positivity))
      have h5 : 0 ≤ |h| * (M' + 1) := by positivity
      calc |h| * (M' + 1) * (t - τ) * I1 * Real.exp ((Kb + Kb) * (t - τ))
          = |h| * (M' + 1) * ((t - τ) * I1 * Real.exp ((Kb + Kb) * (t - τ))) := by ring
        _ ≤ |h| * (M' + 1) * (L * I1 * Real.exp ((Kb + Kb) * L)) := by gcongr
    exact norm_duhamel_integrand_le (hΦ hBb τ t hτ.1.le hτ.2 le_rfl)
      (hΦ hA0b s τ le_rfl hτ.1.le hτ.2) hsub' (hh τ) (hM' τ) hG0 hM'0
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
  rw [abs_of_nonneg hL0, Real.norm_eq_abs]
  have hab : 0 ≤ |h| := abs_nonneg h
  have k1 : G * (η * |h|) * G * L ≤ c / 2 * |h| := by
    have : G * G * L * η ≤ c / 2 := by
      rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg (mul_nonneg hG0 hG0) hL0]
    nlinarith
  have k2 : |h| * (|h| * (M' + 1) * H) * M' * G * L ≤ c / 2 * |h| := by
    have hP : 0 ≤ (M' + 1) * H * M' * G * L := by positivity
    have : |h| * ((M' + 1) * H * M' * G * L) ≤ c / 2 := by
      calc |h| * ((M' + 1) * H * M' * G * L) ≤ δ * ((M' + 1) * H * M' * G * L) :=
            mul_le_mul_of_nonneg_right hhb.2.le hP
        _ ≤ c / 2 := by
          rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    nlinarith
  calc C * L = G * (η * |h|) * G * L + |h| * (|h| * (M' + 1) * H) * M' * G * L := by ring
    _ ≤ c / 2 * |h| + c / 2 * |h| := add_le_add k1 k2
    _ = c * |h| := by ring

/-- Product estimate `‖X'Y'Z' − XYZ‖ ≤ x b c + a y c + a b z` for `‖X' − X‖ ≤ x`,
`‖Y' − Y‖ ≤ y`, `‖Z' − Z‖ ≤ z`, `‖X‖ ≤ a`, `‖Y'‖ ≤ b`, `‖Z'‖ ≤ c`, `‖Y‖ ≤ b`. -/
@[tmio T, powerlib_foundation] private theorem norm_mul_mul_sub_le
    {X' Y' Z' X₀ Y₀ Z₀ : Matrix X X ℝ} {x y z a b c : ℝ} (hx : ‖X' - X₀‖ ≤ x)
    (hy : ‖Y' - Y₀‖ ≤ y) (hz : ‖Z' - Z₀‖ ≤ z) (ha : ‖X₀‖ ≤ a) (hb : ‖Y'‖ ≤ b) (hb₀ : ‖Y₀‖ ≤ b)
    (hc : ‖Z'‖ ≤ c) :
    ‖X' * Y' * Z' - X₀ * Y₀ * Z₀‖ ≤ x * b * c + a * y * c + a * b * z := by
  have e : X' * Y' * Z' - X₀ * Y₀ * Z₀ =
      (X' - X₀) * Y' * Z' + X₀ * (Y' - Y₀) * Z' + X₀ * Y₀ * (Z' - Z₀) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hx0 : 0 ≤ x := (norm_nonneg _).trans hx
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hx hb (norm_nonneg _) hx0)) hc (norm_nonneg _) (by positivity))
  · exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul ha hy (norm_nonneg _) ha0)) hc (norm_nonneg _)
      (mul_nonneg ha0 ((norm_nonneg _).trans hy)))
  · exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul ha hb₀ (norm_nonneg _) ha0)) hz (norm_nonneg _) (by positivity))

/-- **`C¹` dependence of the transition matrix on a parameter.** If for every `ρ` the matrices
`A(ρ, ·)` and `A'(ρ, ·)` are continuous and bounded, the difference quotient of `A` converges to
`A'` uniformly in time (`‖A(ρ + h, τ) − A(ρ, τ) − h A'(ρ, τ)‖ ≤ η|h|` for small `h`) and `A'` is
continuous in `ρ` uniformly in time, then `ρ ↦ Φ_ρ(t, s)` is `C¹` for `s ≤ t`, with derivative
`∫ₛᵗ Φ_ρ(t, τ) A'(ρ, τ) Φ_ρ(τ, s) dτ` (`hasDerivAt_transition_param`). -/
@[tmio T, powerlib_foundation] theorem contDiff_transition_param {A A' : ℝ → ℝ → Matrix X X ℝ}
    (hA : ∀ ρ, Continuous (A ρ)) (hA' : ∀ ρ, Continuous (A' ρ))
    (hM : ∀ ρ, ∃ M, ∀ τ, ‖A ρ τ‖ ≤ M) (hM' : ∀ ρ, ∃ M', ∀ τ, ‖A' ρ τ‖ ≤ M')
    (hd : ∀ ρ, ∀ η > 0, ∀ᶠ h in 𝓝 (0 : ℝ), ∀ τ,
      ‖A (ρ + h) τ - A ρ τ - h • A' ρ τ‖ ≤ η * |h|)
    (hc : ∀ ρ, ∀ η > 0, ∀ᶠ ρ' in 𝓝 ρ, ∀ τ, ‖A' ρ' τ - A' ρ τ‖ ≤ η) {s t : ℝ} (hst : s ≤ t) :
    ContDiff ℝ 1 (fun ρ => transition (A ρ) t s) := by
  set D : ℝ → Matrix X X ℝ := fun ρ =>
    ∫ τ in s..t, transition (A ρ) t τ * A' ρ τ * transition (A ρ) τ s with hDdef
  have hder : ∀ ρ, HasDerivAt (fun ρ => transition (A ρ) t s) (D ρ) ρ := fun ρ => by
    obtain ⟨M, hMρ⟩ := hM ρ
    obtain ⟨M', hM'ρ⟩ := hM' ρ
    exact hasDerivAt_transition_param hA (hA' ρ) hMρ hM'ρ (hd ρ) hst
  refine contDiff_one_iff_deriv.2 ⟨fun ρ => (hder ρ).differentiableAt, ?_⟩
  refine Continuous.congr (f := D) ?_ fun ρ => ((hder ρ).deriv).symm
  refine continuous_iff_continuousAt.2 fun ρ => Metric.tendsto_nhds.2 fun c hc0 => ?_
  obtain ⟨M, hMρ⟩ := hM ρ
  obtain ⟨M', hM'ρ⟩ := hM' ρ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hMρ 0)
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM'ρ 0)
  set L := t - s with hL
  have hL0 : 0 ≤ L := sub_nonneg.2 hst
  set I1 := ‖(1 : Matrix X X ℝ)‖ with hI1
  set Kb := M + (M' + 1) with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  set G := I1 * Real.exp (Kb * L) with hG
  have hG0 : 0 ≤ G := by positivity
  set H := L * I1 * Real.exp ((Kb + Kb) * L) with hH
  have hH0 : 0 ≤ H := by positivity
  have hΦ : ∀ {B : ℝ → Matrix X X ℝ}, (∀ τ, ‖B τ‖ ≤ Kb) → ∀ σ τ, s ≤ σ → σ ≤ τ → τ ≤ t →
      ‖transition B τ σ‖ ≤ G := by
    intro B hB σ τ h1 h2 h3
    refine (norm_transition_le hB h2).trans ?_
    rw [Real.coe_toNNReal _ hKb0, hG]
    gcongr
    linarith
  -- the constants: `‖D ρ' − D ρ‖ ≤ L (2 κ (M' + 1) H G + G η G)` with `κ = |ρ' − ρ|(M' + 1)`
  set W := L * (2 * (M' + 1) * H * (M' + 1) * G) with hW
  have hW0 : 0 ≤ W := by positivity
  set η := c / (4 * (L * G * G + 1)) with hη
  have hη0 : 0 < η := by positivity
  set δ := c / (4 * (W + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hshift : Tendsto (fun ρ' : ℝ => ρ' - ρ) (𝓝 ρ) (𝓝 0) := by
    simpa using (continuous_sub_right ρ).tendsto ρ
  filter_upwards [hshift.eventually (hd ρ 1 one_pos), hc ρ η hη0, hc ρ 1 one_pos,
    Metric.ball_mem_nhds ρ (lt_min one_pos hδ0)] with ρ' h1 hcη hc1 hball
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hball
  simp only [add_sub_cancel] at h1
  set κ := |ρ' - ρ| * (M' + 1) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hBA : ∀ τ, ‖A ρ' τ - A ρ τ‖ ≤ κ := by
    intro τ
    have e : A ρ' τ - A ρ τ = (A ρ' τ - A ρ τ - (ρ' - ρ) • A' ρ τ) + (ρ' - ρ) • A' ρ τ := by
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hκ]
    nlinarith [h1 τ, hM'ρ τ, abs_nonneg (ρ' - ρ)]
  have hBb : ∀ τ, ‖A ρ' τ‖ ≤ Kb := by
    intro τ
    have e : A ρ' τ = A ρ τ + (A ρ' τ - A ρ τ) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have : κ ≤ M' + 1 := by
      rw [hκ]; nlinarith [hball.1, abs_nonneg (ρ' - ρ)]
    linarith [hMρ τ, hBA τ]
  have hAb : ∀ τ, ‖A ρ τ‖ ≤ Kb := fun τ => (hMρ τ).trans (by linarith)
  have hA'b : ∀ τ, ‖A' ρ' τ‖ ≤ M' + 1 := by
    intro τ
    have e : A' ρ' τ = A' ρ τ + (A' ρ' τ - A' ρ τ) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (hM'ρ τ) (hc1 τ))
  have hA'b0 : ∀ τ, ‖A' ρ τ‖ ≤ M' + 1 := fun τ => (hM'ρ τ).trans (by linarith)
  have hsub : ∀ σ τ, s ≤ σ → σ ≤ τ → τ ≤ t →
      ‖transition (A ρ') τ σ - transition (A ρ) τ σ‖ ≤ κ * H := by
    intro σ τ h1 h2 h3
    refine (norm_transition_sub_le (hA ρ') (hA ρ) hBb hAb hBA h2).trans ?_
    have h4 : τ - σ ≤ L := by rw [hL]; linarith
    have h5 : 0 ≤ τ - σ := by linarith
    have h6 : Real.exp ((Kb + Kb) * (τ - σ)) ≤ Real.exp ((Kb + Kb) * L) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h4 (by positivity))
    calc κ * (τ - σ) * I1 * Real.exp ((Kb + Kb) * (τ - σ))
        = κ * ((τ - σ) * I1 * Real.exp ((Kb + Kb) * (τ - σ))) := by ring
      _ ≤ κ * (L * I1 * Real.exp ((Kb + Kb) * L)) := by gcongr
  have hcont : ∀ ρ₁, Continuous fun τ =>
      transition (A ρ₁) t τ * A' ρ₁ τ * transition (A ρ₁) τ s := fun ρ₁ =>
    ((Stochastic.Strobo.continuous_transition_right (hA ρ₁) t).mul (hA' ρ₁)).mul
      (continuous_iff_continuousAt.2 fun τ =>
        (Dynamics.stm_hasDerivAt (hA ρ₁) τ s).continuousAt)
  rw [dist_eq_norm, hDdef]
  dsimp only
  rw [← intervalIntegral.integral_sub
    (f := fun τ => transition (A ρ') t τ * A' ρ' τ * transition (A ρ') τ s)
    (g := fun τ => transition (A ρ) t τ * A' ρ τ * transition (A ρ) τ s)
    ((hcont ρ').intervalIntegrable s t) ((hcont ρ).intervalIntegrable s t)]
  set C := κ * H * (M' + 1) * G + G * η * G + G * (M' + 1) * (κ * H) with hC
  have hpt : ∀ τ ∈ Ι s t, ‖transition (A ρ') t τ * A' ρ' τ * transition (A ρ') τ s -
      transition (A ρ) t τ * A' ρ τ * transition (A ρ) τ s‖ ≤ C := by
    intro τ hτ
    rw [uIoc_of_le hst] at hτ
    exact norm_mul_mul_sub_le (hsub τ t hτ.1.le hτ.2 le_rfl) (hcη τ)
      (hsub s τ le_rfl hτ.1.le hτ.2) (hΦ hAb τ t hτ.1.le hτ.2 le_rfl) (hA'b τ) (hA'b0 τ)
      (hΦ hBb s τ le_rfl hτ.1.le hτ.2)
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const hpt) ?_
  rw [abs_of_nonneg hL0]
  have hκδ : κ < δ * (M' + 1) := by
    rw [hκ]; exact mul_lt_mul_of_pos_right hball.2 (by positivity)
  have k1 : (κ * H * (M' + 1) * G + G * (M' + 1) * (κ * H)) * L ≤ δ * W := by
    have e : (κ * H * (M' + 1) * G + G * (M' + 1) * (κ * H)) * L =
        κ * (L * (2 * H * (M' + 1) * G)) := by ring
    rw [e]
    calc κ * (L * (2 * H * (M' + 1) * G)) ≤ δ * (M' + 1) * (L * (2 * H * (M' + 1) * G)) :=
          mul_le_mul_of_nonneg_right hκδ.le (by positivity)
      _ = δ * W := by rw [hW]; ring
  have k2 : δ * W ≤ c / 4 := by
    rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have k3 : G * η * G * L ≤ c / 4 := by
    have e : G * η * G * L = η * (L * G * G) := by ring
    rw [e, hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (mul_nonneg hL0 hG0) hG0]
  calc C * L = (κ * H * (M' + 1) * G + G * (M' + 1) * (κ * H)) * L + G * η * G * L := by
        rw [hC]; ring
    _ ≤ c / 4 + c / 4 := add_le_add (k1.trans k2) k3
    _ < c := by linarith

/-- **Continuity of the Duhamel compression in the state matrix.** For continuous state matrices
`A`, `B` with `‖A‖ ≤ M_A`, `‖B‖ ≤ M_B`, `‖A − B‖ ≤ η`, a continuous `F` with `‖F‖ ≤ M_F` and
`s ≤ t`, the compressions `∫ₛᵗ Φ(t, τ) F(τ) Φ(τ, s) dτ` along `A` and along `B` differ by at most
`2 η M_F (t − s)² ‖I‖² e^{2(M_A + M_B)(t − s)}` (`norm_transition_sub_le`, `norm_transition_le`).
With `F = ∂_rA` these are the parameter derivatives of `hasDerivAt_transition_param`: the
derivative of the transition matrix is Lipschitz in the state matrix. -/
@[tmio T, powerlib_foundation] theorem norm_duhamel_sub_le {A B F : ℝ → Matrix X X ℝ}
    {MA MB MF η : ℝ} (hA : Continuous A) (hB : Continuous B) (hF : Continuous F)
    (hMA : ∀ τ, ‖A τ‖ ≤ MA) (hMB : ∀ τ, ‖B τ‖ ≤ MB) (hMF : ∀ τ, ‖F τ‖ ≤ MF)
    (hη : ∀ τ, ‖A τ - B τ‖ ≤ η) {s t : ℝ} (hst : s ≤ t) :
    ‖(∫ τ in s..t, transition A t τ * F τ * transition A τ s) -
        ∫ τ in s..t, transition B t τ * F τ * transition B τ s‖ ≤
      2 * η * MF * (t - s) ^ 2 * ‖(1 : Matrix X X ℝ)‖ ^ 2 *
        Real.exp (2 * (MA + MB) * (t - s)) := by
  have hMA0 : 0 ≤ MA := (norm_nonneg _).trans (hMA 0)
  have hMB0 : 0 ≤ MB := (norm_nonneg _).trans (hMB 0)
  have hMF0 : 0 ≤ MF := (norm_nonneg _).trans (hMF 0)
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0)
  set L := t - s with hL
  have hL0 : 0 ≤ L := sub_nonneg.2 hst
  set I1 := ‖(1 : Matrix X X ℝ)‖ with hI1
  set G := I1 * Real.exp ((MA + MB) * L) with hG
  have hG0 : 0 ≤ G := by positivity
  set D := η * L * G with hD
  have hD0 : 0 ≤ D := by positivity
  have hAb : ∀ τ, ‖A τ‖ ≤ MA + MB := fun τ => (hMA τ).trans (by linarith)
  have hBb : ∀ τ, ‖B τ‖ ≤ MA + MB := fun τ => (hMB τ).trans (by linarith)
  have hΦ : ∀ {C : ℝ → Matrix X X ℝ}, (∀ τ, ‖C τ‖ ≤ MA + MB) → ∀ σ τ, s ≤ σ → σ ≤ τ → τ ≤ t →
      ‖transition C τ σ‖ ≤ G := by
    intro C hC σ τ h1 h2 h3
    refine (norm_transition_le hC h2).trans ?_
    rw [Real.coe_toNNReal _ (by positivity), hG]
    gcongr
    linarith
  have hsub : ∀ σ τ, s ≤ σ → σ ≤ τ → τ ≤ t → ‖transition A τ σ - transition B τ σ‖ ≤ D := by
    intro σ τ h1 h2 h3
    refine (norm_transition_sub_le hA hB hMA hMB hη h2).trans ?_
    rw [hD, hG]
    have h4 : τ - σ ≤ L := by rw [hL]; linarith
    have h5 : 0 ≤ τ - σ := by linarith
    calc η * (τ - σ) * I1 * Real.exp ((MA + MB) * (τ - σ))
        ≤ η * L * I1 * Real.exp ((MA + MB) * L) := by gcongr
      _ = η * L * (I1 * Real.exp ((MA + MB) * L)) := by ring
  have hcA : Continuous fun τ => transition A τ s :=
    continuous_iff_continuousAt.2 fun τ => (Dynamics.stm_hasDerivAt hA τ s).continuousAt
  have hcB : Continuous fun τ => transition B τ s :=
    continuous_iff_continuousAt.2 fun τ => (Dynamics.stm_hasDerivAt hB τ s).continuousAt
  have hcA' : Continuous fun τ => transition A t τ :=
    Stochastic.Strobo.continuous_transition_right hA t
  have hcB' : Continuous fun τ => transition B t τ :=
    Stochastic.Strobo.continuous_transition_right hB t
  rw [← intervalIntegral.integral_sub
    (f := fun τ => transition A t τ * F τ * transition A τ s)
    (g := fun τ => transition B t τ * F τ * transition B τ s)
    (((hcA'.mul hF).mul hcA).intervalIntegrable s t)
    (((hcB'.mul hF).mul hcB).intervalIntegrable s t)]
  have hpt : ∀ τ ∈ Ι s t, ‖transition A t τ * F τ * transition A τ s -
      transition B t τ * F τ * transition B τ s‖ ≤ D * MF * G + G * 0 * G + G * MF * D := by
    intro τ hτ
    rw [uIoc_of_le hst] at hτ
    exact norm_mul_mul_sub_le (hsub τ t hτ.1.le hτ.2 le_rfl) (by rw [sub_self, norm_zero])
      (hsub s τ le_rfl hτ.1.le hτ.2) (hΦ hBb τ t hτ.1.le hτ.2 le_rfl) (hMF τ) (hMF τ)
      (hΦ hAb s τ le_rfl hτ.1.le hτ.2)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans (le_of_eq ?_)
  rw [abs_of_nonneg hL0, hD, hG, mul_zero, zero_mul, add_zero]
  have e : Real.exp (2 * (MA + MB) * L) = Real.exp ((MA + MB) * L) * Real.exp ((MA + MB) * L) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  ring

end powerlib.Periodic
