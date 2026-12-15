import theorem.ParametricResonance.Combination
import theorem.Criteria.ComplexQuadratic

/-! # The general 2×2 combination slow flow: eigenvalues, tongue, stability boundary and tip

Exact statements **inside the first-order slow flow** of the principal, sum and difference
resonances: the slow-flow matrix `M` (G10), its eigenvalues, the undamped tongue, the damped
stability boundary (G11), the tongue tip (G12) with the pump efficiency `η = cos(arg K/2)` and the
tip detuning `Δ*`, and the rotating frames that turn the resonant modal equations into `ż = M z`.
None of this is a Floquet statement about the periodic system.

Model boundary.
* Slow flow (G10): `M = [[−σ_l − jΔ/2, ε c₁/2], [ε c₂/2, −σ_m + jΔ/2]]` (`slowMatrix`) with real
  damping rates `σ_l`, `σ_m`, real detuning `Δ = ω_p − ω₀`, real amplitude `ε` and arbitrary
  complex `c₁`, `c₂`; `K = c₁ c₂`, `k = ε²K/4`. The characteristic function is
  `p(μ) = (μ + σ_l + jΔ/2)(μ + σ_m − jΔ/2) − k` (`charFun`); "Hurwitz" means that every root of
  `p` (every eigenvalue of `M`, `slowMatrix_eigen_iff`) has negative real part. Every statement
  about `p` holds for an arbitrary complex `k`, so it also serves the mode-cluster eigenvalues `κ`
  in place of `K`.
* Proposition 1 (`prop:slow`) is the multiple-scales derivation. Its algebraic content is
  formalized here: once the non-resonant terms are dropped, the resonant modal pair is exactly the
  autonomous flow `ż = M z` in the rotating frame of the table (`sum_frame_iff`, `diff_frame_iff`,
  from the generic `pair_frame_iff`, `hasDerivAt_frame_iff`), with `(c₁, c₂)` the coupling
  coefficients of `Combination.lean`: principal `(g_mm, ḡ_mm)`, sum `(g_lm, conj g_ml)`, difference
  `(h_lm, h̃_ml)`; then `c₁ c₂` is `|g_mm|²` (`sumK_self`), `K⁺_lm` (`sumK`, by definition) and
  `K⁻_lm` (`diffK`, by definition). The principal row is the sum row with `l = m` and `b = ā`, where
  the frame gives `β = ᾱ`. Not formalized here: the averaging step itself (that the non-resonant
  terms, and the statement "no resonance ⇒ `ȧ_m = −σ_m a_m`", change the Floquet exponents only at
  higher order). The Floquet-level justification of the sum and difference slow flows is
  `CombinationAveraging`, with pump detuning `CombinationDetuned` and the undamped difference
  resonance `KreinStrongStability`, `KreinGroups` (any number of modes; the undamped sum
  resonance outside its tongue); the principal case is the existing rigorous theory
  `theorem/ParametricResonance/BlockAveraging.lean` and `TwoToOneAveraging.lean`.
* Principal case: the existing real slow flow `slowFlowSystem σ Δ (ε g/2)` of `SlowFlow.lean` is the
  case `σ_l = σ_m = σ`, `c₂ = conj c₁` of `M` in conjugate coordinates with detuning `2Δ`
  (`slowMatrix_principal_mulVec`), and has the same characteristic polynomial
  (`charFun_principal`); its threshold `slowFlow_threshold_iff` is not restated.
* No model family, no numerical values: the source's numerical checks (Appendix B: tip thresholds
  and `Δ*` against Floquet, `η` values) are numerical evidence of the source and are not used.

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05) §3
Proposition 1 (`prop:slow`, (G10) and its table), §4 Proposition 2 (`prop:tongue`: (a)–(d), (G11),
(G12)) with its proof in Appendix A, and the text after it (`η ∈ [0, 1]`); it restates
Chikmagalur & Bamieh, arXiv:2406.11117v1, Appendix A (multiple scales, eqs. (54), (73)–(82)) and
Theorem 1 (eqs. (14), (30)), here for general damping and complex `K`.

Results.
* Definitions: `slowMatrix` (`M`, (G10)), `charFun` (`p`), `disc` (`w`), `boundaryLHS` (`L`, the
  left side of (G11)), `tipEps`, `efficiency`, `tipDetuning` ((G12)).
* (a) `slowMatrix_eigen_iff` — `μ` is an eigenvalue of `M` iff `p(μ) = 0` with `k = ε² c₁c₂/4`;
  `charFun_eq_zero_iff_sq` — `p(μ) = 0 ↔ (μ + σ̄)² = w`, `w = ((d + jΔ)/2)² + k` (`disc`),
  `σ̄ = (σ_l + σ_m)/2`, `d = σ_l − σ_m`; `charFun_eq_zero_iff` — the roots are
  `μ± = −σ̄ ± w^{1/2}` (principal square root).
* (b) Undamped: `charFun_undamped_iff` (`μ² = (ε²K − Δ²)/4`), `exists_sq_eq_re_pos_iff` (a square
  root with positive real part exists iff the radicand is off `(−∞, 0]`), `undamped_unstable_iff`
  (unstable iff `ε²K − Δ² ∉ (−∞, 0]`), `undamped_unstable_iff_real` (real `K`: unstable iff
  `|Δ| < |ε| √K`; for `K ≤ 0` never), `undamped_re_eq_zero` (real `K ≤ 0`: every root has
  `Re μ = 0`), `unstable_im_eq_zero` (real `K`: an unstable root is real),
  `undamped_unstable_of_im_ne_zero` (non-real `K`, `ε ≠ 0`: unstable for every `Δ`).
* (c) Damped: `charFun_hurwitz_iff_disc` — Hurwitz iff `σ_l + σ_m > 0` and
  `(|w| + Re w)/2 < σ̄²` (`(|w| + Re w)/2 = (Re w^{1/2})²`); `charFun_hurwitz_iff_boundary` —
  Hurwitz iff `σ_l + σ_m > 0` and `Re k < L`, `L = σ_lσ_m + Δ²/4 − ((Im k + dΔ/2)/(σ_l + σ_m))²`
  (`boundaryLHS`, the left side of (G11)): the stable side of (G11) is `L > Re k`;
  `charFun_imag_root_iff` — a root on the imaginary axis exists iff (G11) `L = Re k` holds;
  `charFun_unstable_iff` — for `σ_l + σ_m > 0` a root with `Re μ > 0` exists iff `L < Re k`;
  `disc_boundary_iff` — for `σ_l + σ_m > 0` the two boundaries agree:
  `(|w| + Re w)/2 = σ̄² ↔ L = Re k`.
* (d) Tip: `tipEps` (`ε_tip = 2√(2σ_lσ_m/(|K| + Re K))`), `efficiency` (`η = cos(arg K/2)`),
  `tipDetuning` (`Δ* = (σ_l − σ_m) tan(arg K/2)`). `charFun_hurwitz_of_sq_mul_lt` —
  `σ_l, σ_m > 0` and `ε²(|K| + Re K) < 8σ_lσ_m` give Hurwitz for every `Δ`; hence
  `charFun_hurwitz_of_abs_lt_tipEps` (`|ε| < ε_tip`) and `charFun_hurwitz_of_norm_add_re_eq_zero`
  (`|K| + Re K = 0`, i.e. `K = 0` or negative real: Hurwitz for every `ε`);
  `charFun_unstable_at_tipDetuning` — `|ε| > ε_tip` gives a root with `Re μ > 0` at `Δ = Δ*`;
  `charFun_tip` — at `|ε| = ε_tip`, `Δ*` is on (G11) and every other `Δ` is Hurwitz (the tongue
  tip). Closed forms: `tipEps_eq` (`ε_tip = 2√(σ_lσ_m)/(√|K| η)`), `tipDetuning_eq`
  (`Δ* = d Im K/(|K| + Re K)`), `two_mul_norm_mul_efficiency_sq` (`2|K|η² = |K| + Re K`, i.e.
  `(1 + cos φ)/2 = cos²(φ/2)`), `efficiency_mem` (`η ∈ [0, 1]`), `efficiency_eq_one_iff`
  (`η = 1 ↔ K` real `≥ 0`), `efficiency_eq_zero_iff` (`η = 0 ↔ K` real `< 0`).
* Principal reduction: `charFun_principal`, `slowMatrix_principal_mulVec`, `tipEps_principal`
  (`σ_l = σ_m = σ`, `K = |g|²`: `ε_tip = 2σ/|g|`, which is `slowFlow_threshold_iff` at `Δ = 0`).
* Proposition 1: `hasDerivAt_frame_iff`, `pair_frame_iff`, `sum_frame_iff`, `diff_frame_iff`.

Corrections.
* (a), (b) hold as stated (for `ε < 0` read `|ε|`); "`K < 0`: no tongue" extends to `K = 0`
  (`undamped_re_eq_zero` for real `K ≤ 0`).
* (c) The source gives only the boundary `L = Re k`. Precisely: it is the set where `M` has an
  eigenvalue on the imaginary axis (`σ_l + σ_m ≠ 0`); the stable side is `L > Re k` (with
  `σ_l + σ_m > 0`) and the unstable side `L < Re k`. Stability also needs `σ_l + σ_m > 0`, which the
  boundary formula does not show.
* (d) "Minimizing over `Δ`" is made precise as three statements: below `ε_tip` stable for every
  `Δ`; above `ε_tip` unstable at `Δ*`; at `ε_tip` the boundary touches only `Δ*`. They need
  `σ_l, σ_m > 0` (the source's damped case) and `|K| + Re K > 0`; for `|K| + Re K = 0` (`ε_tip`
  undefined, `η = 0` or `K = 0`) the slow flow is Hurwitz for all `ε`. `η = 1` holds iff `K` is
  real and nonnegative: with Mathlib's `arg 0 = 0` this includes `K = 0` (no pump), where
  "positive real" of the source must read "nonnegative real".

Family and connection conclusions.
* No model family and no connection: algebra and calculus of a constant `2 × 2` complex linear
  flow (foundation). Model statements (the paper's `K⁺ > 0`, `K⁻ < 0`, Theorem 1 along
  `ω_p = Ω_l + Ω_m + aε`) instantiate these theorems in later stages.
-/

noncomputable section
namespace powerlib.ParametricResonance.Combination

open Matrix Complex ComplexConjugate

/-! ## The slow-flow matrix and its characteristic function (Proposition 2 (a)) -/

/-- Slow-flow matrix (G10) `M = [[−σ_l − jΔ/2, ε c₁/2], [ε c₂/2, −σ_m + jΔ/2]]`. -/
def slowMatrix (σl σm Δ ε : ℝ) (c₁ c₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(σl : ℂ) - Δ * I / 2, ε * c₁ / 2; ε * c₂ / 2, -(σm : ℂ) + Δ * I / 2]

/-- Characteristic function `p(μ) = (μ + σ_l + jΔ/2)(μ + σ_m − jΔ/2) − k`. -/
def charFun (σl σm Δ : ℝ) (k μ : ℂ) : ℂ :=
  (μ + σl + Δ * I / 2) * (μ + σm - Δ * I / 2) - k

/-- `w = ((d + jΔ)/2)² + k` with `d = σ_l − σ_m`. -/
def disc (σl σm Δ : ℝ) (k : ℂ) : ℂ :=
  (((σl - σm : ℝ) : ℂ) + Δ * I) ^ 2 / 4 + k

/-- Left side `L` of the stability boundary (G11):
`σ_lσ_m + Δ²/4 − ((Im k + dΔ/2)/(σ_l + σ_m))²`. -/
def boundaryLHS (σl σm Δ : ℝ) (k : ℂ) : ℝ :=
  σl * σm + Δ ^ 2 / 4 - ((k.im + (σl - σm) * Δ / 2) / (σl + σm)) ^ 2

/-- (a) The eigenvalues of `M` are the roots of `p` with `k = ε² c₁c₂/4`. -/
@[tmio T, powerlib_foundation] theorem slowMatrix_eigen_iff (σl σm Δ ε : ℝ) (c₁ c₂ μ : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ slowMatrix σl σm Δ ε c₁ c₂ *ᵥ v = μ • v) ↔
      charFun σl σm Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * (c₁ * c₂)) μ = 0 := by
  have key : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - slowMatrix σl σm Δ ε c₁ c₂).det =
      charFun σl σm Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * (c₁ * c₂)) μ := by
    simp [Matrix.det_fin_two, slowMatrix, charFun]
    ring
  rw [← key, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

/-- (a) `p(μ) = 0 ↔ (μ + σ̄)² = w`. -/
@[tmio T, powerlib_foundation] theorem charFun_eq_zero_iff_sq (σl σm Δ : ℝ) (k μ : ℂ) :
    charFun σl σm Δ k μ = 0 ↔ (μ + (((σl + σm) / 2 : ℝ) : ℂ)) ^ 2 = disc σl σm Δ k := by
  unfold charFun disc
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- (a) The roots are `μ± = −σ̄ ± w^{1/2}`. -/
@[tmio T, powerlib_foundation] theorem charFun_eq_zero_iff (σl σm Δ : ℝ) (k μ : ℂ) :
    charFun σl σm Δ k μ = 0 ↔
      μ = -(((σl + σm) / 2 : ℝ) : ℂ) + disc σl σm Δ k ^ (2⁻¹ : ℂ) ∨
        μ = -(((σl + σm) / 2 : ℝ) : ℂ) - disc σl σm Δ k ^ (2⁻¹ : ℂ) := by
  rw [charFun_eq_zero_iff_sq]
  set s := disc σl σm Δ k ^ (2⁻¹ : ℂ) with hsdef
  have hs : s ^ 2 = disc σl σm Δ k := Complex.cpow_ofNat_inv_pow _ 2
  rw [← hs, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h

/-! ## Proposition 2 (c): the damped slow flow -/

/-- (c) Hurwitz iff `σ_l + σ_m > 0` and `(|w| + Re w)/2 < σ̄²`. -/
@[tmio T, powerlib_foundation] theorem charFun_hurwitz_iff_disc (σl σm Δ : ℝ) (k : ℂ) :
    (∀ μ, charFun σl σm Δ k μ = 0 → μ.re < 0) ↔
      0 < σl + σm ∧ (‖disc σl σm Δ k‖ + (disc σl σm Δ k).re) / 2 < ((σl + σm) / 2) ^ 2 := by
  set w := disc σl σm Δ k with hw
  have hre : (w ^ (2⁻¹ : ℂ)).re = √((‖w‖ + w.re) / 2) := Complex.cpow_inv_two_re w
  have hsq := Real.sqrt_nonneg ((‖w‖ + w.re) / 2)
  constructor
  · intro h
    have h1 := h _ ((charFun_eq_zero_iff σl σm Δ k _).mpr (Or.inl rfl))
    rw [add_re, neg_re, ofReal_re, hre] at h1
    have ha : 0 < (σl + σm) / 2 := by linarith
    exact ⟨by linarith, (Real.sqrt_lt' ha).mp (by linarith)⟩
  · rintro ⟨hs, hX⟩ μ hμ
    have ha : 0 < (σl + σm) / 2 := by linarith
    have h2 := (Real.sqrt_lt' ha).mpr hX
    rcases (charFun_eq_zero_iff σl σm Δ k μ).mp hμ with rfl | rfl
    · rw [add_re, neg_re, ofReal_re, hre]; linarith
    · rw [sub_re, neg_re, ofReal_re, hre]; linarith

/-- Clearing the denominator of (G11). -/
@[tmio T, powerlib_foundation] private theorem sq_mul_boundaryLHS {σl σm : ℝ} (hs : σl + σm ≠ 0)
    (Δ : ℝ) (k : ℂ) :
    (σl + σm) ^ 2 * (boundaryLHS σl σm Δ k - k.re) =
      (σl + σm) ^ 2 * (σl * σm + Δ ^ 2 / 4 - k.re) - (k.im + (σl - σm) * Δ / 2) ^ 2 := by
  unfold boundaryLHS
  field_simp
  ring

/-- (c) Hurwitz iff `σ_l + σ_m > 0` and `Re k < L` (the stable side of (G11)). -/
@[tmio T, powerlib_foundation] theorem charFun_hurwitz_iff_boundary (σl σm Δ : ℝ) (k : ℂ) :
    (∀ μ, charFun σl σm Δ k μ = 0 → μ.re < 0) ↔ 0 < σl + σm ∧ k.re < boundaryLHS σl σm Δ k := by
  have hp : ∀ μ, charFun σl σm Δ k μ =
      μ ^ 2 + ((σl + σm : ℝ) : ℂ) * μ + (((σl : ℂ) + Δ * I / 2) * ((σm : ℂ) - Δ * I / 2) - k) :=
    fun μ => by unfold charFun; push_cast; ring
  have hβre : (((σl : ℂ) + Δ * I / 2) * ((σm : ℂ) - Δ * I / 2) - k).re =
      σl * σm + Δ ^ 2 / 4 - k.re := by
    simp [Complex.mul_re]
    ring
  have hβim : (((σl : ℂ) + Δ * I / 2) * ((σm : ℂ) - Δ * I / 2) - k).im =
      -(k.im + (σl - σm) * Δ / 2) := by
    simp [Complex.mul_im]
    ring
  simp_rw [hp]
  rw [Criteria.complexQuadratic_roots_re_neg_iff, hβre, hβim, ofReal_re, ofReal_im, mul_zero,
    zero_mul, add_zero]
  refine and_congr_right fun hs => ?_
  have h := sq_mul_boundaryLHS hs.ne' Δ k
  have hs2 : 0 < (σl + σm) ^ 2 := by positivity
  constructor
  · intro H
    by_contra hc
    push Not at hc
    nlinarith
  · intro H
    nlinarith

/-- (c) A root on the imaginary axis exists iff (G11) `L = Re k` holds. -/
@[tmio T, powerlib_foundation] theorem charFun_imag_root_iff {σl σm : ℝ} (hs : σl + σm ≠ 0)
    (Δ : ℝ) (k : ℂ) :
    (∃ y : ℝ, charFun σl σm Δ k (y * I) = 0) ↔ boundaryLHS σl σm Δ k = k.re := by
  have key : ∀ y : ℝ, charFun σl σm Δ k (y * I) = 0 ↔
      σl * σm - y ^ 2 + Δ ^ 2 / 4 = k.re ∧ (σl + σm) * y - (σl - σm) * Δ / 2 = k.im := by
    intro y
    rw [Complex.ext_iff]
    simp [charFun, Complex.mul_re, Complex.mul_im]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  simp_rw [key]
  constructor
  · rintro ⟨y, h1, h2⟩
    have hy : y = (k.im + (σl - σm) * Δ / 2) / (σl + σm) := by
      field_simp
      linarith
    unfold boundaryLHS
    rw [← hy]
    linarith
  · intro h
    refine ⟨(k.im + (σl - σm) * Δ / 2) / (σl + σm), ?_, ?_⟩
    · unfold boundaryLHS at h
      linarith
    · field_simp
      ring

/-- (c) For `σ_l + σ_m > 0`, a root with `Re μ > 0` exists iff `L < Re k`. -/
@[tmio T, powerlib_foundation] theorem charFun_unstable_iff {σl σm : ℝ} (hs : 0 < σl + σm)
    (Δ : ℝ) (k : ℂ) :
    (∃ μ, charFun σl σm Δ k μ = 0 ∧ 0 < μ.re) ↔ boundaryLHS σl σm Δ k < k.re := by
  have hH := charFun_hurwitz_iff_boundary σl σm Δ k
  have hI := charFun_imag_root_iff hs.ne' Δ k
  have hpair : ∀ x μ, charFun σl σm Δ k x - charFun σl σm Δ k μ =
      (x - μ) * (x + μ + ((σl + σm : ℝ) : ℂ)) := fun x μ => by unfold charFun; push_cast; ring
  constructor
  · rintro ⟨μ, hμ, hpos⟩
    rcases lt_trichotomy (boundaryLHS σl σm Δ k) k.re with hlt | heq | hgt
    · exact hlt
    · exfalso
      obtain ⟨y, hy⟩ := hI.mpr heq
      have h := hpair (y * I) μ
      rw [hy, hμ, sub_zero, eq_comm, mul_eq_zero] at h
      rcases h with h | h
      · have := congrArg re h
        simp at this
        linarith
      · have := congrArg re h
        simp at this
        linarith
    · exact absurd (hH.mpr ⟨hs, hgt⟩ μ hμ) (not_lt.mpr hpos.le)
  · intro hlt
    by_contra hno
    push Not at hno
    have hnot : ¬ (∀ μ, charFun σl σm Δ k μ = 0 → μ.re < 0) := fun h => by
      have := (hH.mp h).2
      linarith
    push Not at hnot
    obtain ⟨μ, hμ, hre⟩ := hnot
    have hμ0 : μ.re = 0 := le_antisymm (hno μ hμ) hre
    have hμI : (μ.im : ℂ) * I = μ := by
      apply Complex.ext <;> simp [hμ0]
    have := hI.mp ⟨μ.im, by rw [hμI]; exact hμ⟩
    linarith

/-- For `a > 0`: `(|w| + Re w)/2` compares with `a²` as `(Im w)²` with `4a²(a² − Re w)`. -/
@[tmio T, powerlib_foundation] private theorem half_norm_add_re_eq_iff {a : ℝ} (ha : 0 < a)
    (w : ℂ) : (‖w‖ + w.re) / 2 = a ^ 2 ↔ w.im ^ 2 = 4 * a ^ 2 * (a ^ 2 - w.re) := by
  have hN : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hN0 := norm_nonneg w
  constructor
  · intro h
    have : ‖w‖ = 2 * a ^ 2 - w.re := by linarith
    rw [this] at hN
    nlinarith
  · intro h
    have h1 : 0 ≤ a ^ 2 - w.re := by
      by_contra hc
      push Not at hc
      nlinarith [sq_nonneg w.im, pow_pos ha 2]
    have h2 : ‖w‖ ^ 2 = (2 * a ^ 2 - w.re) ^ 2 := by rw [hN]; nlinarith
    have h3 : ‖w‖ = 2 * a ^ 2 - w.re :=
      (sq_eq_sq₀ hN0 (by nlinarith [pow_pos ha 2])).mp h2
    linarith

/-- (c) For `σ_l + σ_m > 0` the two forms of the boundary agree:
`(|w| + Re w)/2 = σ̄² ↔ L = Re k`. -/
@[tmio T, powerlib_foundation] theorem disc_boundary_iff {σl σm : ℝ} (hs : 0 < σl + σm)
    (Δ : ℝ) (k : ℂ) :
    (‖disc σl σm Δ k‖ + (disc σl σm Δ k).re) / 2 = ((σl + σm) / 2) ^ 2 ↔
      boundaryLHS σl σm Δ k = k.re := by
  rw [half_norm_add_re_eq_iff (by linarith : 0 < (σl + σm) / 2)]
  have h := sq_mul_boundaryLHS hs.ne' Δ k
  have hs2 : 0 < (σl + σm) ^ 2 := by positivity
  have hre : (disc σl σm Δ k).re = (σl - σm) ^ 2 / 4 - Δ ^ 2 / 4 + k.re := by
    simp [disc, sq, Complex.mul_re]
    ring
  have him : (disc σl σm Δ k).im = (σl - σm) * Δ / 2 + k.im := by
    simp [disc, sq, Complex.mul_im]
    ring
  rw [hre, him]
  constructor
  · intro H
    have : (σl + σm) ^ 2 * (boundaryLHS σl σm Δ k - k.re) = 0 := by rw [h]; nlinarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hs2.ne'
    · linarith
  · intro H
    have : (σl + σm) ^ 2 * (boundaryLHS σl σm Δ k - k.re) = 0 := by rw [H, sub_self, mul_zero]
    rw [h] at this
    nlinarith

/-! ## Proposition 2 (b): the undamped slow flow -/

/-- A square root with positive real part exists iff the radicand is off the ray `(−∞, 0]`. -/
@[tmio T, powerlib_foundation] theorem exists_sq_eq_re_pos_iff (z : ℂ) :
    (∃ μ : ℂ, μ ^ 2 = z ∧ 0 < μ.re) ↔ z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  constructor
  · rintro ⟨μ, rfl, hμ⟩
    by_cases him : μ.im = 0
    · left
      simp [sq, him]
      positivity
    · right
      simp only [sq, mul_im]
      intro h
      have : 2 * μ.re * μ.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · norm_num at h''
        · linarith
      · exact him h'
  · intro hz
    obtain ⟨ν, hν⟩ := IsAlgClosed.exists_eq_mul_self z
    rcases lt_trichotomy ν.re 0 with h | h | h
    · exact ⟨-ν, by rw [hν]; ring, by simp; linarith⟩
    · exfalso
      rw [hν] at hz
      simp [mul_re, mul_im, h] at hz
      nlinarith [sq_nonneg ν.im]
    · exact ⟨ν, by rw [hν]; ring, h⟩

/-- (b) Undamped (`σ_l = σ_m = 0`): `p(μ) = 0 ↔ μ² = (ε²K − Δ²)/4`. -/
@[tmio T, powerlib_foundation] theorem charFun_undamped_iff (Δ ε : ℝ) (K μ : ℂ) :
    charFun 0 0 Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * K) μ = 0 ↔ μ ^ 2 = ((ε : ℂ) ^ 2 * K - Δ ^ 2) / 4 := by
  unfold charFun
  push_cast
  constructor <;> intro h
  · linear_combination h + (Δ : ℂ) ^ 2 / 4 * I_sq
  · linear_combination h - (Δ : ℂ) ^ 2 / 4 * I_sq

/-- (b) Undamped: some root has `Re μ > 0` iff `ε²K − Δ² ∉ (−∞, 0]`. -/
@[tmio T, powerlib_foundation] theorem undamped_unstable_iff (Δ ε : ℝ) (K : ℂ) :
    (∃ μ, charFun 0 0 Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * K) μ = 0 ∧ 0 < μ.re) ↔
      (ε : ℂ) ^ 2 * K - Δ ^ 2 ∈ slitPlane := by
  simp_rw [charFun_undamped_iff]
  rw [exists_sq_eq_re_pos_iff, mem_slitPlane_iff, mem_slitPlane_iff, Complex.div_ofNat_re,
    Complex.div_ofNat_im]
  constructor <;> rintro (h | h)
  · left; linarith
  · right; intro h'; exact h (by rw [h']; norm_num)
  · left; linarith
  · right; intro h'; exact h (by linarith)

/-- (b) Undamped, real `K`: unstable iff `|Δ| < |ε| √K` (the tongue for `K > 0`; never for
`K ≤ 0`). -/
@[tmio T, powerlib_foundation] theorem undamped_unstable_iff_real (Δ ε κ : ℝ) :
    (∃ μ, charFun 0 0 Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * κ) μ = 0 ∧ 0 < μ.re) ↔ |Δ| < |ε| * √κ := by
  rw [undamped_unstable_iff,
    show (ε : ℂ) ^ 2 * κ - Δ ^ 2 = ((ε ^ 2 * κ - Δ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ofReal_mem_slitPlane]
  rcases le_or_gt κ 0 with hκ | hκ
  · rw [Real.sqrt_eq_zero'.mpr hκ, mul_zero]
    constructor
    · intro h
      nlinarith [sq_nonneg ε, sq_nonneg Δ]
    · intro h
      linarith [abs_nonneg Δ]
  · rw [show |ε| * √κ = √(ε ^ 2 * κ) by rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq_eq_abs],
      Real.lt_sqrt (abs_nonneg Δ), sq_abs]
    constructor <;> intro h <;> linarith

/-- (b) Undamped, real `K ≤ 0`: every root lies on the imaginary axis. -/
@[tmio T, powerlib_foundation] theorem undamped_re_eq_zero (Δ ε : ℝ) {κ : ℝ} (hκ : κ ≤ 0)
    {μ : ℂ} (h : charFun 0 0 Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * κ) μ = 0) : μ.re = 0 := by
  rw [charFun_undamped_iff,
    show ((ε : ℂ) ^ 2 * κ - Δ ^ 2) / 4 = (((ε ^ 2 * κ - Δ ^ 2) / 4 : ℝ) : ℂ) by push_cast; ring]
    at h
  have hre := congrArg re h
  have him := congrArg im h
  simp only [sq, mul_re, mul_im, ofReal_re, ofReal_im] at hre him
  by_contra hne
  have h0 : μ.im = 0 := by
    have : μ.re * (2 * μ.im) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hne
    · linarith
  rw [h0] at hre
  have : 0 < μ.re * μ.re := mul_self_pos.mpr hne
  nlinarith [sq_nonneg ε, sq_nonneg Δ]

/-- In the undamped slow flow with real `K` an unstable root is real: `Re μ > 0 ⇒ Im μ = 0`. -/
@[tmio T, powerlib_foundation] theorem unstable_im_eq_zero {Δ ε κ : ℝ} {μ : ℂ}
    (h : charFun 0 0 Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * κ) μ = 0) (hre : 0 < μ.re) : μ.im = 0 := by
  rw [charFun_undamped_iff] at h
  have him := congrArg Complex.im h
  simp only [sq, mul_im] at him
  norm_num at him
  have h2 : μ.re * μ.im = 0 := by linear_combination him / 2
  exact (mul_eq_zero.mp h2).resolve_left hre.ne'

/-- (b) Undamped, non-real `K`: unstable for every `ε ≠ 0` and every `Δ`. -/
@[tmio T, powerlib_foundation] theorem undamped_unstable_of_im_ne_zero {ε : ℝ} (hε : ε ≠ 0)
    {K : ℂ} (hK : K.im ≠ 0) (Δ : ℝ) :
    ∃ μ, charFun 0 0 Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * K) μ = 0 ∧ 0 < μ.re := by
  rw [undamped_unstable_iff, mem_slitPlane_iff]
  right
  have : ((ε : ℂ) ^ 2 * K - (Δ : ℂ) ^ 2).im = ε ^ 2 * K.im := by
    simp [sq, mul_im]
  rw [this]
  exact mul_ne_zero (pow_ne_zero 2 hε) hK

/-! ## Proposition 2 (d): the tongue tip -/

/-- Tongue-tip threshold (G12) `ε_tip = 2 √(2σ_lσ_m/(|K| + Re K))`. -/
def tipEps (σl σm : ℝ) (K : ℂ) : ℝ := 2 * √(2 * σl * σm / (‖K‖ + K.re))

/-- Pump efficiency `η = cos(arg K/2)`. -/
def efficiency (K : ℂ) : ℝ := Real.cos (arg K / 2)

/-- Tip detuning (G12) `Δ* = (σ_l − σ_m) tan(arg K/2)`. -/
def tipDetuning (σl σm : ℝ) (K : ℂ) : ℝ := (σl - σm) * Real.tan (arg K / 2)

/-- `2|K|η² = |K| + Re K`, i.e. `(1 + cos φ)/2 = cos²(φ/2)`. -/
@[tmio T, powerlib_foundation] theorem two_mul_norm_mul_efficiency_sq (K : ℂ) :
    2 * ‖K‖ * efficiency K ^ 2 = ‖K‖ + K.re := by
  rw [efficiency, Real.cos_sq, show 2 * (arg K / 2) = arg K by ring, ← Complex.norm_mul_cos_arg]
  ring

/-- `η ∈ [0, 1]`. -/
@[tmio T, powerlib_foundation] theorem efficiency_mem (K : ℂ) : efficiency K ∈ Set.Icc 0 1 :=
  ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [neg_pi_lt_arg K], by linarith [arg_le_pi K]⟩,
    Real.cos_le_one _⟩

/-- `η = 1` iff `K` is real and nonnegative. -/
@[tmio T, powerlib_foundation] theorem efficiency_eq_one_iff (K : ℂ) :
    efficiency K = 1 ↔ 0 ≤ K.re ∧ K.im = 0 := by
  rw [efficiency, Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [neg_pi_lt_arg K, Real.pi_pos]) (by linarith [arg_le_pi K, Real.pi_pos]),
    ← arg_eq_zero_iff]
  constructor <;> intro h <;> linarith

/-- `η = 0` iff `K` is real and negative. -/
@[tmio T, powerlib_foundation] theorem efficiency_eq_zero_iff (K : ℂ) :
    efficiency K = 0 ↔ K.re < 0 ∧ K.im = 0 := by
  rw [← arg_eq_pi_iff, efficiency]
  constructor
  · intro h
    by_contra hne
    have hlt : arg K < Real.pi := lt_of_le_of_ne (arg_le_pi K) hne
    have := Real.cos_pos_of_mem_Ioo (x := arg K / 2) ⟨by linarith [neg_pi_lt_arg K], by linarith⟩
    linarith
  · intro h
    rw [h, Real.cos_pi_div_two]

/-- `|K| + Re K > 0` forces `|K| > 0` and `η > 0`. -/
@[tmio T, powerlib_foundation] private theorem norm_pos_efficiency_pos {K : ℂ}
    (hA : 0 < ‖K‖ + K.re) : 0 < ‖K‖ ∧ 0 < efficiency K := by
  have hN : 0 < ‖K‖ := by linarith [Complex.re_le_norm K]
  refine ⟨hN, lt_of_le_of_ne (efficiency_mem K).1 fun h => ?_⟩
  have := two_mul_norm_mul_efficiency_sq K
  rw [← h] at this
  linarith

/-- Second closed form of (G12): `ε_tip = 2√(σ_lσ_m)/(√|K| η)`. -/
@[tmio T, powerlib_foundation] theorem tipEps_eq {σl σm : ℝ} (hP : 0 ≤ σl * σm) {K : ℂ}
    (hA : 0 < ‖K‖ + K.re) :
    tipEps σl σm K = 2 * √(σl * σm) / (√‖K‖ * efficiency K) := by
  obtain ⟨hN, hη⟩ := norm_pos_efficiency_pos hA
  rw [tipEps, ← two_mul_norm_mul_efficiency_sq,
    show 2 * σl * σm / (2 * ‖K‖ * efficiency K ^ 2) = σl * σm / (‖K‖ * efficiency K ^ 2) by
      field_simp,
    Real.sqrt_div hP, Real.sqrt_mul hN.le, Real.sqrt_sq hη.le]
  ring

/-- Algebraic form of the tip detuning: `Δ* = (σ_l − σ_m) Im K/(|K| + Re K)`. -/
@[tmio T, powerlib_foundation] theorem tipDetuning_eq (σl σm : ℝ) {K : ℂ}
    (hA : 0 < ‖K‖ + K.re) :
    tipDetuning σl σm K = (σl - σm) * K.im / (‖K‖ + K.re) := by
  obtain ⟨hN, hη⟩ := norm_pos_efficiency_pos hA
  have him : K.im = ‖K‖ * (2 * Real.sin (arg K / 2) * Real.cos (arg K / 2)) := by
    rw [← Real.sin_two_mul, show 2 * (arg K / 2) = arg K by ring, Complex.norm_mul_sin_arg]
  rw [tipDetuning, Real.tan_eq_sin_div_cos, him, ← two_mul_norm_mul_efficiency_sq, efficiency]
  unfold efficiency at hη
  field_simp

/-- The key identity behind the tip: with `P = σ_lσ_m`, `s = σ_l + σ_m`, `d = σ_l − σ_m`,
`k = tK`, `4P s² (L − Re k) = (2PΔ − t Im K d)² + s² (2P − t(|K| + Re K))(2P + t(|K| − Re K))`. -/
@[tmio T, powerlib_foundation] private theorem tip_identity {σl σm : ℝ} (hs : σl + σm ≠ 0)
    (Δ t : ℝ) (K : ℂ) :
    4 * (σl * σm) * ((σl + σm) ^ 2 * (boundaryLHS σl σm Δ ((t : ℂ) * K) - ((t : ℂ) * K).re)) =
      (2 * (σl * σm) * Δ - t * K.im * (σl - σm)) ^ 2 +
        (σl + σm) ^ 2 * (2 * (σl * σm) - t * (‖K‖ + K.re)) *
          (2 * (σl * σm) + t * (‖K‖ - K.re)) := by
  have hK : ‖K‖ ^ 2 = K.re ^ 2 + K.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [sq_mul_boundaryLHS hs, re_ofReal_mul, im_ofReal_mul]
  linear_combination (σl + σm) ^ 2 * t ^ 2 * hK

/-- The identity at the tip detuning: with `A = |K| + Re K` and `A Δ = d Im K`,
`A² s² (L − Re k) = −(tA − 2P)((A²s² + d²(Im K)²)/2 + t (Im K)² A)`. -/
@[tmio T, powerlib_foundation] private theorem tip_identity_at {σl σm : ℝ} (hs : σl + σm ≠ 0)
    {Δ t : ℝ} {K : ℂ} (hΔ : (‖K‖ + K.re) * Δ = (σl - σm) * K.im) :
    (‖K‖ + K.re) ^ 2 *
        ((σl + σm) ^ 2 * (boundaryLHS σl σm Δ ((t : ℂ) * K) - ((t : ℂ) * K).re)) =
      -(t * (‖K‖ + K.re) - 2 * (σl * σm)) *
        (((‖K‖ + K.re) ^ 2 * (σl + σm) ^ 2 + (σl - σm) ^ 2 * K.im ^ 2) / 2 +
          t * K.im ^ 2 * (‖K‖ + K.re)) := by
  have hK : ‖K‖ ^ 2 = K.re ^ 2 + K.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [sq_mul_boundaryLHS hs, re_ofReal_mul, im_ofReal_mul]
  linear_combination
    (σl * σm * ((‖K‖ + K.re) * Δ + (σl - σm) * K.im) -
        (‖K‖ + K.re) * (t * K.im) * (σl - σm)) * hΔ +
      (t * (‖K‖ + K.re) * (σl + σm) ^ 2 / 2) * hK

/-- `ε_tip² = 8σ_lσ_m/(|K| + Re K)`. -/
@[tmio T, powerlib_foundation] private theorem tipEps_sq {σl σm : ℝ} (hP : 0 ≤ σl * σm) {K : ℂ}
    (hA : 0 < ‖K‖ + K.re) : tipEps σl σm K ^ 2 = 8 * (σl * σm) / (‖K‖ + K.re) := by
  rw [tipEps, mul_pow, Real.sq_sqrt (by rw [mul_assoc]; positivity)]
  ring

/-- (d) `σ_l, σ_m > 0` and `ε²(|K| + Re K) < 8σ_lσ_m`: Hurwitz for every detuning. -/
@[tmio T, powerlib_foundation] theorem charFun_hurwitz_of_sq_mul_lt {σl σm : ℝ} (hl : 0 < σl)
    (hm : 0 < σm) {ε : ℝ} {K : ℂ} (h : ε ^ 2 * (‖K‖ + K.re) < 8 * (σl * σm)) (Δ : ℝ) :
    ∀ μ, charFun σl σm Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * K) μ = 0 → μ.re < 0 := by
  have hs : 0 < σl + σm := by linarith
  rw [charFun_hurwitz_iff_boundary]
  refine ⟨hs, ?_⟩
  have hid := tip_identity hs.ne' Δ (ε ^ 2 / 4) K
  have hP : 0 < σl * σm := mul_pos hl hm
  have hB : 0 ≤ ‖K‖ - K.re := sub_nonneg.mpr (Complex.re_le_norm K)
  have h1 : 0 < 2 * (σl * σm) - ε ^ 2 / 4 * (‖K‖ + K.re) := by linarith
  have h2 : 0 < 2 * (σl * σm) + ε ^ 2 / 4 * (‖K‖ - K.re) := by positivity
  have hs2 : 0 < (σl + σm) ^ 2 := by positivity
  have hpos : 0 < 4 * (σl * σm) * ((σl + σm) ^ 2 *
      (boundaryLHS σl σm Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * K) - (((ε ^ 2 / 4 : ℝ) : ℂ) * K).re)) := by
    rw [hid]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos hs2 h1) h2)
  have := (mul_pos_iff_of_pos_left (by positivity)).mp hpos
  have := (mul_pos_iff_of_pos_left hs2).mp this
  linarith

/-- (d) Below the tip, `|ε| < ε_tip`: Hurwitz for every detuning. -/
@[tmio T, powerlib_foundation] theorem charFun_hurwitz_of_abs_lt_tipEps {σl σm : ℝ} (hl : 0 < σl)
    (hm : 0 < σm) {K : ℂ} (hA : 0 < ‖K‖ + K.re) {ε : ℝ} (hε : |ε| < tipEps σl σm K) (Δ : ℝ) :
    ∀ μ, charFun σl σm Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * K) μ = 0 → μ.re < 0 := by
  refine charFun_hurwitz_of_sq_mul_lt hl hm ?_ Δ
  have hP : 0 ≤ σl * σm := (mul_pos hl hm).le
  have htip : 0 ≤ tipEps σl σm K := by unfold tipEps; positivity
  have hsq : ε ^ 2 < tipEps σl σm K ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg htip]
    exact hε
  rw [tipEps_sq hP hA, lt_div_iff₀ hA] at hsq
  exact hsq

/-- (d) `|K| + Re K = 0` (`K = 0` or negative real): Hurwitz for every amplitude and detuning. -/
@[tmio T, powerlib_foundation] theorem charFun_hurwitz_of_norm_add_re_eq_zero {σl σm : ℝ}
    (hl : 0 < σl) (hm : 0 < σm) {K : ℂ} (hA : ‖K‖ + K.re = 0) (ε Δ : ℝ) :
    ∀ μ, charFun σl σm Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * K) μ = 0 → μ.re < 0 :=
  charFun_hurwitz_of_sq_mul_lt hl hm (by rw [hA, mul_zero]; positivity) Δ

/-- (d) Above the tip, `|ε| > ε_tip`: at `Δ = Δ*` some root has `Re μ > 0`. -/
@[tmio T, powerlib_foundation] theorem charFun_unstable_at_tipDetuning {σl σm : ℝ} (hl : 0 < σl)
    (hm : 0 < σm) {K : ℂ} (hA : 0 < ‖K‖ + K.re) {ε : ℝ} (hε : tipEps σl σm K < |ε|) :
    ∃ μ, charFun σl σm (tipDetuning σl σm K) (((ε ^ 2 / 4 : ℝ) : ℂ) * K) μ = 0 ∧ 0 < μ.re := by
  have hs : 0 < σl + σm := by linarith
  have hP : 0 < σl * σm := mul_pos hl hm
  rw [charFun_unstable_iff hs]
  have hΔ : (‖K‖ + K.re) * tipDetuning σl σm K = (σl - σm) * K.im := by
    rw [tipDetuning_eq _ _ hA]
    field_simp
  have hid := tip_identity_at (t := ε ^ 2 / 4) hs.ne' hΔ
  have htip : 0 ≤ tipEps σl σm K := by unfold tipEps; positivity
  have hsq : tipEps σl σm K ^ 2 < ε ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg htip]
    exact hε
  rw [tipEps_sq hP.le hA, div_lt_iff₀ hA] at hsq
  have h1 : 0 < ε ^ 2 / 4 * (‖K‖ + K.re) - 2 * (σl * σm) := by linarith
  have hs2 : 0 < (σl + σm) ^ 2 := by positivity
  have hX : 0 < ((‖K‖ + K.re) ^ 2 * (σl + σm) ^ 2 + (σl - σm) ^ 2 * K.im ^ 2) / 2 +
      ε ^ 2 / 4 * K.im ^ 2 * (‖K‖ + K.re) := by positivity
  have hneg : (‖K‖ + K.re) ^ 2 * ((σl + σm) ^ 2 * (boundaryLHS σl σm (tipDetuning σl σm K)
      (((ε ^ 2 / 4 : ℝ) : ℂ) * K) - (((ε ^ 2 / 4 : ℝ) : ℂ) * K).re)) < 0 := by
    rw [hid]
    nlinarith
  by_contra hc
  push Not at hc
  have h3 : 0 ≤ (σl + σm) ^ 2 * (boundaryLHS σl σm (tipDetuning σl σm K)
      (((ε ^ 2 / 4 : ℝ) : ℂ) * K) - (((ε ^ 2 / 4 : ℝ) : ℂ) * K).re) :=
    mul_nonneg hs2.le (by linarith)
  linarith [mul_nonneg (sq_nonneg (‖K‖ + K.re)) h3]

/-- (d) At the tip, `|ε| = ε_tip`: `Δ*` lies on the boundary (G11) and every other detuning is
Hurwitz. -/
@[tmio T, powerlib_foundation] theorem charFun_tip {σl σm : ℝ} (hl : 0 < σl) (hm : 0 < σm)
    {K : ℂ} (hA : 0 < ‖K‖ + K.re) {ε : ℝ} (hε : |ε| = tipEps σl σm K) :
    boundaryLHS σl σm (tipDetuning σl σm K) (((ε ^ 2 / 4 : ℝ) : ℂ) * K) =
        (((ε ^ 2 / 4 : ℝ) : ℂ) * K).re ∧
      ∀ Δ, Δ ≠ tipDetuning σl σm K →
        ∀ μ, charFun σl σm Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * K) μ = 0 → μ.re < 0 := by
  have hs : 0 < σl + σm := by linarith
  have hP : 0 < σl * σm := mul_pos hl hm
  have hsq : ε ^ 2 = tipEps σl σm K ^ 2 := by rw [← sq_abs, hε]
  rw [tipEps_sq hP.le hA] at hsq
  have ht : ε ^ 2 / 4 * (‖K‖ + K.re) = 2 * (σl * σm) := by
    rw [hsq]
    field_simp
    ring
  have hs2 : 0 < (σl + σm) ^ 2 := by positivity
  refine ⟨?_, fun Δ hΔ => ?_⟩
  · have hΔ : (‖K‖ + K.re) * tipDetuning σl σm K = (σl - σm) * K.im := by
      rw [tipDetuning_eq _ _ hA]
      field_simp
    have hid := tip_identity_at (t := ε ^ 2 / 4) hs.ne' hΔ
    rw [ht, sub_self, neg_zero, zero_mul] at hid
    have hA2 : (‖K‖ + K.re) ^ 2 ≠ 0 := by positivity
    rcases mul_eq_zero.mp hid with h | h
    · exact absurd h hA2
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hs2.ne'
      · linarith
  · rw [charFun_hurwitz_iff_boundary]
    refine ⟨hs, ?_⟩
    have hid := tip_identity hs.ne' Δ (ε ^ 2 / 4) K
    rw [ht, sub_self, mul_zero, zero_mul, add_zero] at hid
    have hne : 2 * (σl * σm) * Δ - ε ^ 2 / 4 * K.im * (σl - σm) ≠ 0 := by
      intro h0
      apply hΔ
      rw [tipDetuning_eq _ _ hA, eq_div_iff hA.ne']
      have h4 : 2 * (σl * σm) * (Δ * (‖K‖ + K.re) - (σl - σm) * K.im) = 0 := by
        linear_combination (‖K‖ + K.re) * h0 + ((σl - σm) * K.im) * ht
      rcases mul_eq_zero.mp h4 with h5 | h5
      · linarith
      · linarith
    have hpos := pow_pos (abs_pos.mpr hne) 2
    rw [sq_abs, ← hid] at hpos
    have := (mul_pos_iff_of_pos_left (by positivity)).mp hpos
    have := (mul_pos_iff_of_pos_left hs2).mp this
    linarith

/-! ## Principal reduction -/

/-- The principal slow flow is `M` with `σ_l = σ_m = σ`, `c₂ = conj c₁`, detuning `2Δ`, in the
conjugate coordinates `(A, Ā)`: the first row is `slowFlowField σ Δ (ε g/2)`, the second its
conjugate. -/
@[tmio T, powerlib_foundation] theorem slowMatrix_principal_mulVec (σ Δ ε : ℝ) (g A : ℂ) :
    slowMatrix σ σ (2 * Δ) ε g (conj g) *ᵥ ![A, conj A] =
      ![slowFlowField σ Δ ((ε : ℂ) * g / 2) A, conj (slowFlowField σ Δ ((ε : ℂ) * g / 2) A)] := by
  funext i
  fin_cases i
  · simp only [slowMatrix, slowFlowField, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.isValue]
    push_cast
    ring
  · simp [slowMatrix, slowFlowField, mulVec, dotProduct, Fin.sum_univ_two, map_ofNat]
    ring

/-- The principal `M` has the characteristic polynomial of the real slow-flow matrix
`slowFlowMatrix σ Δ (ε g/2)` of `SlowFlow.lean`. -/
@[tmio T, powerlib_foundation] theorem charFun_principal (σ Δ ε : ℝ) (g μ : ℂ) :
    charFun σ σ (2 * Δ) (((ε ^ 2 / 4 : ℝ) : ℂ) * (g * conj g)) μ =
      (Linear.characteristicMatrix (slowFlowMatrix σ Δ ((ε : ℂ) * g / 2)) μ).det := by
  have hn : ‖(ε : ℂ) * g / 2‖ ^ 2 = ε ^ 2 * ‖g‖ ^ 2 / 4 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_two, div_pow,
      mul_pow, sq_abs]
    ring
  rw [det_characteristicMatrix_slowFlow, hn, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold charFun
  push_cast
  linear_combination (-(Δ : ℂ) ^ 2) * I_sq

/-- Principal tip: `σ_l = σ_m = σ`, `K = g ḡ = |g|²` give `ε_tip = 2σ/|g|` (at `Δ* = 0`, the
threshold `ε |g| < 2σ` of `slowFlow_threshold_iff`). -/
@[tmio T, powerlib_foundation] theorem tipEps_principal {σ : ℝ} (hσ : 0 ≤ σ) {g : ℂ}
    (hg : g ≠ 0) : tipEps σ σ (g * conj g) = 2 * σ / ‖g‖ := by
  have hN : 0 < ‖g‖ := norm_pos_iff.mpr hg
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, tipEps, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Complex.ofReal_re,
    show 2 * σ * σ / (‖g‖ ^ 2 + ‖g‖ ^ 2) = (σ / ‖g‖) ^ 2 by field_simp; ring,
    Real.sqrt_sq (by positivity)]
  ring

/-! ## Proposition 1: the rotating frames of the three resonances -/

/-- Rotating frame of one amplitude: `ẋ = λ x + f` at `t` iff `z = e^{−ct} x` has
`ż = (λ − c) z + e^{−ct} f` at `t`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_frame_iff {x : ℝ → ℂ} {lam c f : ℂ} {t : ℝ} :
    HasDerivAt x (lam * x t + f) t ↔
      HasDerivAt (fun s : ℝ => exp (-(↑s * c)) * x s)
        ((lam - c) * (exp (-(↑t * c)) * x t) + exp (-(↑t * c)) * f) t := by
  have he : ∀ (a : ℂ) (s : ℝ), HasDerivAt (fun s : ℝ => exp (↑s * a)) (a * exp (↑s * a)) s := by
    intro a s
    have h := (((hasDerivAt_id (s : ℂ)).mul_const a).cexp).comp_ofReal
    simpa [mul_comm] using h
  have hneg : ∀ s : ℝ, exp (-(↑s * c)) = exp (↑s * -c) := fun s => by rw [mul_neg]
  have hinv : exp (↑t * c) * exp (↑t * -c) = 1 := by
    rw [← Complex.exp_add, mul_neg, add_neg_cancel, Complex.exp_zero]
  simp only [hneg]
  constructor
  · intro hx
    convert (he (-c) t).mul hx using 1
    ring
  · intro hz
    have hx : ((fun s : ℝ => exp (↑s * c)) * fun s : ℝ => exp (↑s * -c) * x s) = x := by
      funext s
      rw [Pi.mul_apply, ← mul_assoc, ← Complex.exp_add, mul_neg, add_neg_cancel, Complex.exp_zero,
        one_mul]
    have h2 := (he c t).mul hz
    rw [hx] at h2
    convert h2 using 1
    linear_combination (-(lam * x t + f)) * hinv

/-- Rotating frame of a resonant pair: `ȧ = λ₁ a + p e^{(c₁−c₂)t} b`, `ḃ = λ₂ b + q e^{(c₂−c₁)t} a`
iff `z = (e^{−c₁t} a, e^{−c₂t} b)` solves `ż = [[λ₁ − c₁, p], [q, λ₂ − c₂]] z`. -/
@[tmio T, powerlib_foundation] theorem pair_frame_iff {a b : ℝ → ℂ} {lam₁ lam₂ c₁ c₂ p q : ℂ} :
    ((∀ t : ℝ, HasDerivAt a (lam₁ * a t + p * exp (↑t * (c₁ - c₂)) * b t) t) ∧
        ∀ t : ℝ, HasDerivAt b (lam₂ * b t + q * exp (↑t * (c₂ - c₁)) * a t) t) ↔
      ∀ t : ℝ, HasDerivAt (fun s : ℝ => ![exp (-(↑s * c₁)) * a s, exp (-(↑s * c₂)) * b s])
        (!![lam₁ - c₁, p; q, lam₂ - c₂] *ᵥ
          ![exp (-(↑t * c₁)) * a t, exp (-(↑t * c₂)) * b t]) t := by
  have e1 : ∀ t : ℝ, exp (-(↑t * c₁)) * (p * exp (↑t * (c₁ - c₂)) * b t) =
      p * (exp (-(↑t * c₂)) * b t) := fun t => by
    have : exp (-(↑t * c₁)) * exp (↑t * (c₁ - c₂)) = exp (-(↑t * c₂)) := by
      rw [← Complex.exp_add]
      ring_nf
    linear_combination (p * b t) * this
  have e2 : ∀ t : ℝ, exp (-(↑t * c₂)) * (q * exp (↑t * (c₂ - c₁)) * a t) =
      q * (exp (-(↑t * c₁)) * a t) := fun t => by
    have : exp (-(↑t * c₂)) * exp (↑t * (c₂ - c₁)) = exp (-(↑t * c₁)) := by
      rw [← Complex.exp_add]
      ring_nf
    linear_combination (q * a t) * this
  have h0 : ∀ t : ℝ, HasDerivAt a (lam₁ * a t + p * exp (↑t * (c₁ - c₂)) * b t) t ↔
      HasDerivAt (fun s : ℝ => exp (-(↑s * c₁)) * a s)
        ((lam₁ - c₁) * (exp (-(↑t * c₁)) * a t) + p * (exp (-(↑t * c₂)) * b t)) t := fun t => by
    rw [hasDerivAt_frame_iff, e1]
  have h1 : ∀ t : ℝ, HasDerivAt b (lam₂ * b t + q * exp (↑t * (c₂ - c₁)) * a t) t ↔
      HasDerivAt (fun s : ℝ => exp (-(↑s * c₂)) * b s)
        (q * (exp (-(↑t * c₁)) * a t) + (lam₂ - c₂) * (exp (-(↑t * c₂)) * b t)) t := fun t => by
    rw [hasDerivAt_frame_iff, e2, add_comm (q * _)]
  simp_rw [h0, h1, hasDerivAt_pi, Fin.forall_fin_two]
  simp [mulVec, dotProduct, Fin.sum_univ_two, forall_and]

/-- Proposition 1, sum resonance `ω_p = Ω_l + Ω_m + Δ`: with `a = a_l`, `b = ā_m` and the resonant
terms `(ε c₁/2) e^{jω_p t} ā_m`, `(ε c₂/2) e^{−jω_p t} a_l` (`c₁ = g_lm`, `c₂ = conj g_ml`), the
frame `a_l = α e^{j(Ω_l + Δ/2)t}`, `ā_m = β e^{−j(Ω_m + Δ/2)t}` gives `(α, β)' = M (α, β)`. -/
@[tmio T, powerlib_foundation] theorem sum_frame_iff (σl σm Ωl Ωm Δ ε : ℝ) (c₁ c₂ : ℂ)
    (a b : ℝ → ℂ) :
    ((∀ t : ℝ, HasDerivAt a ((-(σl : ℂ) + Ωl * I) * a t +
          ε * c₁ / 2 * exp (↑t * (((Ωl + Ωm + Δ : ℝ) : ℂ) * I)) * b t) t) ∧
        ∀ t : ℝ, HasDerivAt b ((-(σm : ℂ) - Ωm * I) * b t +
          ε * c₂ / 2 * exp (-(↑t * (((Ωl + Ωm + Δ : ℝ) : ℂ) * I))) * a t) t) ↔
      ∀ t : ℝ, HasDerivAt (fun s : ℝ => ![exp (-(↑s * (((Ωl + Δ / 2 : ℝ) : ℂ) * I))) * a s,
          exp (↑s * (((Ωm + Δ / 2 : ℝ) : ℂ) * I)) * b s])
        (slowMatrix σl σm Δ ε c₁ c₂ *ᵥ ![exp (-(↑t * (((Ωl + Δ / 2 : ℝ) : ℂ) * I))) * a t,
          exp (↑t * (((Ωm + Δ / 2 : ℝ) : ℂ) * I)) * b t]) t := by
  have hM : !![(-(σl : ℂ) + Ωl * I) - ((Ωl + Δ / 2 : ℝ) : ℂ) * I, (ε : ℂ) * c₁ / 2;
      (ε : ℂ) * c₂ / 2, (-(σm : ℂ) - Ωm * I) - -(((Ωm + Δ / 2 : ℝ) : ℂ) * I)] =
      slowMatrix σl σm Δ ε c₁ c₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [slowMatrix] <;> ring
  have h1 : ∀ t : ℝ, exp (↑t * (((Ωl + Δ / 2 : ℝ) : ℂ) * I - -(((Ωm + Δ / 2 : ℝ) : ℂ) * I))) =
      exp (↑t * (((Ωl + Ωm + Δ : ℝ) : ℂ) * I)) := fun t => by
    congr 1
    push_cast
    ring
  have h2 : ∀ t : ℝ, exp (↑t * (-(((Ωm + Δ / 2 : ℝ) : ℂ) * I) - ((Ωl + Δ / 2 : ℝ) : ℂ) * I)) =
      exp (-(↑t * (((Ωl + Ωm + Δ : ℝ) : ℂ) * I))) := fun t => by
    congr 1
    push_cast
    ring
  have h3 : ∀ s : ℝ, exp (-(↑s * -(((Ωm + Δ / 2 : ℝ) : ℂ) * I))) =
      exp (↑s * (((Ωm + Δ / 2 : ℝ) : ℂ) * I)) := fun s => by rw [mul_neg, neg_neg]
  have := pair_frame_iff (a := a) (b := b) (lam₁ := -(σl : ℂ) + Ωl * I)
    (lam₂ := -(σm : ℂ) - Ωm * I) (c₁ := ((Ωl + Δ / 2 : ℝ) : ℂ) * I)
    (c₂ := -(((Ωm + Δ / 2 : ℝ) : ℂ) * I)) (p := (ε : ℂ) * c₁ / 2) (q := (ε : ℂ) * c₂ / 2)
  simp only [h1, h2, h3, hM] at this
  exact this

/-- Proposition 1, difference resonance `ω_p = Ω_l − Ω_m + Δ`: with `a = a_l`, `b = a_m` and the
resonant terms `(ε c₁/2) e^{jω_p t} a_m`, `(ε c₂/2) e^{−jω_p t} a_l` (`c₁ = h_lm`, `c₂ = h̃_ml`),
the frame `a_l = α e^{j(Ω_l + Δ/2)t}`, `a_m = β e^{j(Ω_m − Δ/2)t}` gives `(α, β)' = M (α, β)`. -/
@[tmio T, powerlib_foundation] theorem diff_frame_iff (σl σm Ωl Ωm Δ ε : ℝ) (c₁ c₂ : ℂ)
    (a b : ℝ → ℂ) :
    ((∀ t : ℝ, HasDerivAt a ((-(σl : ℂ) + Ωl * I) * a t +
          ε * c₁ / 2 * exp (↑t * (((Ωl - Ωm + Δ : ℝ) : ℂ) * I)) * b t) t) ∧
        ∀ t : ℝ, HasDerivAt b ((-(σm : ℂ) + Ωm * I) * b t +
          ε * c₂ / 2 * exp (-(↑t * (((Ωl - Ωm + Δ : ℝ) : ℂ) * I))) * a t) t) ↔
      ∀ t : ℝ, HasDerivAt (fun s : ℝ => ![exp (-(↑s * (((Ωl + Δ / 2 : ℝ) : ℂ) * I))) * a s,
          exp (-(↑s * (((Ωm - Δ / 2 : ℝ) : ℂ) * I))) * b s])
        (slowMatrix σl σm Δ ε c₁ c₂ *ᵥ ![exp (-(↑t * (((Ωl + Δ / 2 : ℝ) : ℂ) * I))) * a t,
          exp (-(↑t * (((Ωm - Δ / 2 : ℝ) : ℂ) * I))) * b t]) t := by
  have hM : !![(-(σl : ℂ) + Ωl * I) - ((Ωl + Δ / 2 : ℝ) : ℂ) * I, (ε : ℂ) * c₁ / 2;
      (ε : ℂ) * c₂ / 2, (-(σm : ℂ) + Ωm * I) - ((Ωm - Δ / 2 : ℝ) : ℂ) * I] =
      slowMatrix σl σm Δ ε c₁ c₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [slowMatrix] <;> ring
  have h1 : ∀ t : ℝ, exp (↑t * (((Ωl + Δ / 2 : ℝ) : ℂ) * I - ((Ωm - Δ / 2 : ℝ) : ℂ) * I)) =
      exp (↑t * (((Ωl - Ωm + Δ : ℝ) : ℂ) * I)) := fun t => by
    congr 1
    push_cast
    ring
  have h2 : ∀ t : ℝ, exp (↑t * (((Ωm - Δ / 2 : ℝ) : ℂ) * I - ((Ωl + Δ / 2 : ℝ) : ℂ) * I)) =
      exp (-(↑t * (((Ωl - Ωm + Δ : ℝ) : ℂ) * I))) := fun t => by
    congr 1
    push_cast
    ring
  have := pair_frame_iff (a := a) (b := b) (lam₁ := -(σl : ℂ) + Ωl * I)
    (lam₂ := -(σm : ℂ) + Ωm * I) (c₁ := ((Ωl + Δ / 2 : ℝ) : ℂ) * I)
    (c₂ := ((Ωm - Δ / 2 : ℝ) : ℂ) * I) (p := (ε : ℂ) * c₁ / 2) (q := (ε : ℂ) * c₂ / 2)
  simp only [h1, h2, hM] at this
  exact this

end powerlib.ParametricResonance.Combination
