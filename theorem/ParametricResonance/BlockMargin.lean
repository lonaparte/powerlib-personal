import theorem.ParametricResonance.BlockDecoupling
import theorem.ParametricResonance.Margin

/-! # The margin of the critical multiplier in the block averaging setting

`Margin.nf_flip_margin` proves two-sided bounds `margin(μ_c) ≍ δ` for the exact monodromy of the
resonant normal form, `δ = σ² + Δ² − |c|²` the distance to the tongue boundary. This file proves
the same two-sided comparison, to first order in `ε`, for the general block monodromy of the
averaging chain (`BlockAveraging`, `BlockBoundary`, `BlockCriticalExponent`):
`Φ = [[P, Q], [R, S]]` with `P = −(I + εT M_s) + O(ε²)`, `Q, R = O(ε)`, `S = E + O(ε)`,
`ρ(E) < 1`, outside the tongue with real slow-flow exponents.

For a real eigenvalue `λ` of `M_s` that is the larger, simple one (`2λ ≥ tr M_s + g`, `g > 0`):
* `block_margin`: for all small `ε > 0`, `Φ` has a real multiplier `μ_c` with
  `|μ_c − (−1 − εTλ)| ≤ Kε²`, every multiplier has modulus `≤ |μ_c|` (`μ_c` is the critical
  multiplier), and `|margin(μ_c) + εTλ| ≤ Kε²`. `K` is uniform over all `M_s`, `λ` with
  `‖M_s‖ ≤ B`, `|λ| ≤ B`, gap `≥ g`, and all blocks with the given constants.
* `block_margin_two_sided`: if moreover `det M_s > 0 > tr M_s` (stable, outside the tongue), then
  `εT det M_s/|tr M_s| − Kε² ≤ margin(μ_c) ≤ 2εT det M_s/|tr M_s| + Kε²`.
* `averagingN_margin_expansion`: the `n`-state core of `BlockAveraging.averagingN_unstable` with
  real, distinct slow-flow exponents `Δ² < |g/2|²` (`α₀ = s − a`, `Δ = d − b`): the critical
  multiplier of the full monodromy satisfies `|margin(μ_c) − εT(α₀ − w)| ≤ Kε²`,
  `w = √(|g/2|² − Δ²)`, `T = 2π/ω`; with one `K` for a continuous family `A(r)` of weakened
  cores, pump `c − r c_e`, and all `|r| ≤ r₀` (`averagingN_margin_expansion_uniform`). Outside
  the tongue, `α₀ > 0` and `|g/2|² < α₀² + Δ²`, this gives `averagingN_margin`:
  `εT δ/(2α₀) − Kε² ≤ margin(μ_c) ≤ εT δ/α₀ + Kε²`, `δ = α₀² + Δ² − |g/2|²`
  (`det` of the slow-flow matrix).

The proof decouples `Φ` by the Riccati equation (`BlockDecoupling.riccati_eventually`,
`BlockDecoupling.spectrum_decoupled`): `σ(Φ) = σ(P − QX) ∪ σ(S + XQ)`. The `2 × 2` block
`N = P − QX = −(I + εT M_s) + O(ε²)` has `det((−1 − εa)I − N) = ε² d(a)` with
`d(a) = (a − Tλ)(a − T(tr M_s − λ)) + O(ε)` (`BlockAveraging.schur_estimate` with an empty
stable block); `d` changes sign across `a = Tλ ± Lε`, which locates a real root `μ_c` within
`Lε²` of `−1 − εTλ` (intermediate value theorem). The other root `tr N − μ_c` is smaller in
modulus by the gap, and the eigenvalues of `S + XQ` satisfy `|μ|ⁿ ≤ θ < 1`
(`BlockBoundary.stable_block_data`).

Scope.
* Generic: real block matrices on `Fin 2 ⊕ Y` with the operator `L∞` norm, `ρ(E) < 1` for the
  complexified `E`, `T > 0`; for all sufficiently small `ε > 0` with an existential `K` (it depends
  on `T, B, g, C` and, through the Riccati and stable-block constants, on `E`; the leading
  coefficients `T det M_s/|tr M_s|`, `2T det M_s/|tr M_s|` are explicit).
* The regime of real, distinct slow-flow exponents (`Δ² < |g/2|²`), the one of
  `Margin.nf_flip_margin`; at the double exponent (`Δ² = |g/2|²`) the gap closes and the `O(ε²)`
  error is not uniform.
* The `n`-state core (`fullN`) with any continuous bounded `O(ε²)` remainder; not instantiated at
  the forced-orbit and converter levels here.

Source: wave-13 brief, item 3 (margin beyond the normal form); `Margin.nf_flip_margin`
(the normal-form statement this generalizes); Yakubovich–Starzhinskii, *Linear Differential
Equations with Periodic Coefficients*, Ch. VI; Stewart–Sun, *Matrix Perturbation Theory*, Ch. V
(Riccati decoupling); `BlockAveraging.schur_estimate`, `BlockAveraging.monodromy_blocks`.

Results.
* `block_margin` — location of the critical multiplier and of its margin to `O(ε²)`.
* `block_margin_two_sided` — `margin(μ_c) ≍ εT det M_s` with explicit two-sided constants.
* `slow_family_bounds` — the weakened slow flow `M_slow(α₀, Δ, c − r c_e)` near `r = 0`: bounded,
  with its larger exponent a root kept `γ = |c| − |Δ|` above the other one.
* `averagingN_margin_expansion_uniform` — a weakened core `A(r)` (pump `c − r c_e`, `A`
  continuous): `|margin(μ_c) − εT(α₀ − w(r))| ≤ Kε²` for all `|r| ≤ r₀`, `0 < ε ≤ ε₀`
  (`BlockAveraging.monodromy_blocks_uniform`).
* `averagingN_margin_expansion` — the `n`-state core: `|margin(μ_c) − εT(α₀ − w)| ≤ Kε²` for the
  critical multiplier (the case `r = 0`, `c_e = 0`).
* `averagingN_margin` — outside the tongue: `margin(μ_c) ≍ εTδ`, `δ` the distance to the tongue
  boundary in the slow-flow parameters.

Corrections.
None.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.BlockMargin

open Complex Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Margin (margin margin_ofReal)

section Block

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

set_option maxHeartbeats 1000000 in
/-- **The critical multiplier and its margin in the block setting.** Let `T > 0`, `ρ(E) < 1`,
`B ≥ 0`, `g > 0`, `C ≥ 0`. There is `K ≥ 0` such that for all small `ε > 0`, every real `2 × 2`
matrix `M_s` and real `λ` with `‖M_s‖ ≤ B`, `|λ| ≤ B`, `λ² − tr M_s λ + det M_s = 0` and
`2λ ≥ tr M_s + g` (the larger, simple eigenvalue), and every block matrix with
`‖P + I + εT M_s‖ ≤ Cε²`, `‖Q‖, ‖R‖ ≤ Cε`, `‖S − E‖ ≤ Cε`: there is a real multiplier `μ_c` with
every multiplier of modulus `≤ |μ_c|`, `|μ_c − (−1 − εTλ)| ≤ Kε²` and
`|margin(μ_c) + εTλ| ≤ Kε²`. -/
@[tmio T, powerlib_foundation] theorem block_margin {T : ℝ} (hT : 0 < T) {E : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) {B g C : ℝ} (hB : 0 ≤ B) (hg : 0 < g)
    (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Ms : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ),
      ‖Ms‖ ≤ B → |lam| ≤ B → lam ^ 2 - Ms.trace * lam + Ms.det = 0 →
      Ms.trace + g ≤ 2 * lam →
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • Ms‖ ≤ C * ε ^ 2 → ‖Q‖ ≤ C * ε → ‖R‖ ≤ C * ε → ‖S - E‖ ≤ C * ε →
      ∃ μc : ℝ, (μc : ℂ) ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)) ∧
        (∀ μ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ |μc|) ∧
        |μc - (-1 - ε * T * lam)| ≤ K * ε ^ 2 ∧ |margin μc + ε * T * lam| ≤ K * ε ^ 2 := by
  obtain ⟨κ, ε₀, hκ, hε₀, -, hric⟩ := BlockDecoupling.riccati_eventually (Z := Fin 2) hρ
    (a := T * B + C) (q := C) (b := C) (s := C) (by positivity) hC hC hC
  obtain ⟨n, θ, σ', η, hθ, -, hη, hstab⟩ := BlockBoundary.stable_block_data hρ
  obtain ⟨C₂, hC₂⟩ : ∃ x, x = C + 2 * κ * C * C := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  obtain ⟨D, hD⟩ : ∃ x, x = C₂ + C₂ ^ 2 / (1 / 2) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨α, hα⟩ : ∃ x, x = 2 * (T * B) + 1 := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  obtain ⟨G, hG⟩ : ∃ x, x = 4 * α * D + 2 * D ^ 2 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨L, hL⟩ : ∃ x, x = 2 * G / (T * g) + 1 := ⟨_, rfl⟩
  have hTg : 0 < T * g := mul_pos hT hg
  have hL0 : 0 < L := by rw [hL]; positivity
  have hLG : G < L * (T * g / 2) := by
    have e : L * (T * g / 2) = G + T * g / 2 := by rw [hL]; field_simp
    rw [e]; linarith
  refine ⟨L, hL0.le, ?_⟩
  have ev : ∀ c d : ℝ, 0 < d → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * c < d := by
    intro c d hd
    filter_upwards [Ioo_mem_nhdsGT (show 0 < d / (|c| + 1) by positivity)] with ε ⟨h0, h1⟩
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [le_abs_self c, abs_nonneg c]
  filter_upwards [ev 1 1 one_pos, ev 1 ε₀ hε₀, ev L 1 one_pos, ev L (T * g / 2) (by positivity),
    ev (T * B + 1) (1 / 2) (by norm_num), ev C₂ η hη, ev (2 * C₂ + 2 * L) (T * g) hTg,
    ev (T * (2 * B) + 2 * C₂) 2 two_pos, ev (n * (T * B + L)) (1 - θ) (by linarith),
    ev (T * B + L) 1 one_pos, self_mem_nhdsWithin] with ε hε1 hεε₀ hL1 hLg hεa hεη hcrit htr
    hst hcz hε
  rw [mul_one] at hε1 hεε₀
  have hε : 0 < ε := hε
  have hεsq : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε1.le two_ne_zero
  intro Ms lam hMs hlam hroot hgap P Q R S hP hQ hR hS
  -- decoupling
  have hP1 : ‖P + 1‖ ≤ (T * B + C) * ε := by
    have e : P + 1 = (P + 1 + (ε * T) • Ms) - (ε * T) • Ms := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : C * ε ^ 2 ≤ C * ε := mul_le_mul_of_nonneg_left hεsq hC
    have h2 : ε * T * ‖Ms‖ ≤ ε * T * B := mul_le_mul_of_nonneg_left hMs (by positivity)
    linarith
  obtain ⟨-, -, X, hX, hXn⟩ := hric ε hε hεε₀.le P Q R S hP1 hQ hR hS
  have hQX : ‖Q * X‖ ≤ C * ε * (2 * κ * C * ε) :=
    (linfty_opNorm_mul _ _).trans (mul_le_mul hQ hXn (norm_nonneg _) (by positivity))
  have hXQ : ‖X * Q‖ ≤ 2 * κ * C * ε * (C * ε) :=
    (linfty_opNorm_mul _ _).trans (mul_le_mul hXn hQ (norm_nonneg _) (by positivity))
  obtain ⟨N, hNdef⟩ : ∃ N, N = P - Q * X := ⟨_, rfl⟩
  have hN : ‖N + 1 + (ε * T) • Ms‖ ≤ C₂ * ε ^ 2 := by
    have e : N + 1 + (ε * T) • Ms = (P + 1 + (ε * T) • Ms) - Q * X := by rw [hNdef]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [hC₂]; linarith
  -- the characteristic function of the critical block
  have hred : ∀ μ : ℝ, (μ • (1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ) -
      fromBlocks N 0 0 0).det = (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - N).det := by
    intro μ
    have e : μ • (1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ) - fromBlocks N 0 0 0 =
        fromBlocks (μ • 1 - N) 0 0 (μ • 1 - 0) := by
      rw [← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
      simp [sub_eq_add_neg]
    rw [e, det_fromBlocks_zero₂₁]
    simp
  have key : ∀ a : ℝ, |a| ≤ T * B + 1 → ∃ dd,
      ((-1 - ε * a) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - N).det = ε ^ 2 * dd ∧
      |dd - (a - T * lam) * (a - T * (Ms.trace - lam))| ≤ G * ε := by
    intro a ha
    have hS0 : ‖(0 : Matrix (Fin 0) (Fin 0) ℝ)‖ + 1 / 2 ≤ |-1 - ε * a| := by
      rw [norm_zero, zero_add]
      have h1 : |ε * a| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hε]
        have := mul_le_mul_of_nonneg_left ha hε.le
        linarith
      rw [abs_le] at h1
      rw [le_abs]
      right
      linarith [h1.1]
    have hαij : ∀ i j, |(T • Ms - a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| ≤ α := by
      intro i j
      have h1 := (LTI.abs_entry_le_norm Ms i j).trans hMs
      have h2 : |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
        rw [Matrix.one_apply]; split_ifs <;> simp
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have h3 := abs_sub (T * Ms i j) (a * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
      rw [abs_mul, abs_mul, abs_of_pos hT] at h3
      have h4 : T * |Ms i j| ≤ T * B := mul_le_mul_of_nonneg_left h1 hT.le
      have h5 : |a| * |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ (T * B + 1) * 1 :=
        mul_le_mul ha h2 (abs_nonneg _) (by positivity)
      rw [hα]
      linarith
    obtain ⟨dd, hd, hdb⟩ := BlockAveraging.schur_estimate (Y := Fin 0) (T := T) (a := a)
      (C := C₂) (δ := 1 / 2) (α := α) hε (by norm_num) (Ms := Ms) (P := N) (Q := 0) (R := 0)
      (S := 0) hN (by rw [norm_zero]; positivity) (by rw [norm_zero]; positivity) hS0 hC₂0 hαij
    refine ⟨dd, ?_, ?_⟩
    · rw [← hred, hd]
      simp
    · have e : a ^ 2 - a * T * Ms.trace + T ^ 2 * Ms.det =
          (a - T * lam) * (a - T * (Ms.trace - lam)) := by
        linear_combination T ^ 2 * hroot
      rw [← e]
      refine hdb.trans ?_
      rw [← hD, hG]
      have h1 : (D * ε) ^ 2 ≤ D ^ 2 * ε := by
        calc (D * ε) ^ 2 = D ^ 2 * ε ^ 2 := by ring
          _ ≤ D ^ 2 * ε := mul_le_mul_of_nonneg_left hεsq (by positivity)
      have h2 : 4 * α * (D * ε) = 4 * α * D * ε := by ring
      linarith
  -- the sign change across `a = Tλ ± Lε`
  have hTlam : |T * lam| ≤ T * B := by
    rw [abs_mul, abs_of_pos hT]; exact mul_le_mul_of_nonneg_left hlam hT.le
  have hLe : |L * ε| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; linarith
  obtain ⟨dp, hdp, hdpb⟩ := key (T * lam + L * ε)
    ((abs_add_le _ _).trans (by linarith))
  obtain ⟨dm, hdm, hdmb⟩ := key (T * lam - L * ε)
    ((abs_sub _ _).trans (by linarith))
  have hu : T * g ≤ T * (2 * lam - Ms.trace) := mul_le_mul_of_nonneg_left (by linarith) hT.le
  have hdp0 : 0 < dp := by
    have e : (T * lam + L * ε - T * lam) * (T * lam + L * ε - T * (Ms.trace - lam)) =
        L * (T * (2 * lam - Ms.trace) + L * ε) * ε := by ring
    rw [e] at hdpb
    have h1 := (abs_le.mp hdpb).1
    have h2 : G < L * (T * (2 * lam - Ms.trace) + L * ε) := by
      have : L * (T * g / 2) ≤ L * (T * (2 * lam - Ms.trace) + L * ε) :=
        mul_le_mul_of_nonneg_left (by linarith [mul_pos hL0 hε]) hL0.le
      linarith
    have h3 := mul_lt_mul_of_pos_right h2 hε
    linarith
  have hdm0 : dm < 0 := by
    have e : (T * lam - L * ε - T * lam) * (T * lam - L * ε - T * (Ms.trace - lam)) =
        -(L * (T * (2 * lam - Ms.trace) - L * ε) * ε) := by ring
    rw [e] at hdmb
    have h1 := (abs_le.mp hdmb).2
    have h2 : G < L * (T * (2 * lam - Ms.trace) - L * ε) := by
      have : L * (T * g / 2) ≤ L * (T * (2 * lam - Ms.trace) - L * ε) :=
        mul_le_mul_of_nonneg_left (by linarith) hL0.le
      linarith
    have h3 := mul_lt_mul_of_pos_right h2 hε
    linarith
  set f := fun μ : ℝ => (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - N).det with hf
  have hxy : -1 - ε * (T * lam + L * ε) ≤ -1 - ε * (T * lam - L * ε) := by
    have : 0 ≤ L * ε * ε := by positivity
    linarith
  have hneg : f (-1 - ε * (T * lam + L * ε)) * f (-1 - ε * (T * lam - L * ε)) < 0 := by
    simp only [hf]
    rw [hdp, hdm]
    have e : ε ^ 2 * dp * (ε ^ 2 * dm) = (ε ^ 2) ^ 2 * (dp * dm) := by ring
    rw [e]
    exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hdp0 hdm0)
  obtain ⟨z, hz, hz0⟩ := BlockAveraging.exists_zero_of_mul_neg hxy
    (BlockAveraging.continuous_det_sub N).continuousOn hneg
  have hzloc : |z - (-1 - ε * T * lam)| ≤ L * ε ^ 2 := by
    have h1 := hz.1
    have h2 := hz.2
    rw [abs_le]
    constructor <;> linarith
  have hz0' : (z • (1 : Matrix (Fin 2) (Fin 2) ℝ) - N).det = 0 := hz0
  -- `z < 0`
  have hzneg : z < 0 := by
    have h1 := (abs_le.mp hzloc).2
    have h2 := (abs_le.mp hTlam).1
    have h3 : ε * (ε * L) ≤ ε * 1 := mul_le_mul_of_nonneg_left hL1.le hε.le
    have h4 : ε * -(T * B) ≤ ε * (T * lam) := mul_le_mul_of_nonneg_left h2 hε.le
    linarith
  have habsz : |z| = -z := abs_of_neg hzneg
  -- the critical block: its spectrum is `{z, tr N − z}`
  have hNent : ∀ i j, |N i j - (-(1 : Matrix (Fin 2) (Fin 2) ℝ) i j - ε * T * Ms i j)| ≤
      C₂ * ε ^ 2 := by
    intro i j
    have h := (LTI.abs_entry_le_norm (N + 1 + (ε * T) • Ms) i j).trans hN
    have e : (N + 1 + (ε * T) • Ms) i j =
        N i j - (-(1 : Matrix (Fin 2) (Fin 2) ℝ) i j - ε * T * Ms i j) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rwa [e] at h
  have htrN : |N 0 0 + N 1 1 - (-2 - ε * T * Ms.trace)| ≤ 2 * C₂ * ε ^ 2 := by
    have h0 := hNent 0 0
    have h1 := hNent 1 1
    simp only [Matrix.one_apply_eq] at h0 h1
    rw [Matrix.trace_fin_two]
    have e : N 0 0 + N 1 1 - (-2 - ε * T * (Ms 0 0 + Ms 1 1)) =
        (N 0 0 - (-1 - ε * T * Ms 0 0)) + (N 1 1 - (-1 - ε * T * Ms 1 1)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  have htrMs : |Ms.trace| ≤ 2 * B := by
    rw [Matrix.trace_fin_two]
    refine (abs_add_le _ _).trans ?_
    linarith [(LTI.abs_entry_le_norm Ms 0 0).trans hMs, (LTI.abs_entry_le_norm Ms 1 1).trans hMs]
  have hNspec : ∀ μ ∈ spectrum ℂ (N.map (algebraMap ℝ ℂ)),
      μ = z ∨ μ = ((N 0 0 + N 1 1 - z : ℝ) : ℂ) := by
    intro μ hμ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, Matrix.det_fin_two] at hμ
    rw [Matrix.det_fin_two] at hz0'
    simp at hμ hz0'
    have hz2 : ((z - N 0 0) * (z - N 1 1) - N 0 1 * N 1 0 : ℝ) = 0 := by
      linear_combination hz0'
    have hz2c : ((z : ℂ) - N 0 0) * ((z : ℂ) - N 1 1) - (N 0 1 : ℂ) * (N 1 0 : ℂ) = 0 := by
      exact_mod_cast hz2
    have : (μ - z) * (μ - ((N 0 0 + N 1 1 - z : ℝ) : ℂ)) = 0 := by
      push_cast
      linear_combination hμ - hz2c
    rcases mul_eq_zero.mp this with h | h
    · left; exact sub_eq_zero.mp h
    · right; exact sub_eq_zero.mp h
  have hother : |N 0 0 + N 1 1 - z| ≤ -z := by
    have h1 := abs_le.mp htrN
    have h2 := abs_le.mp hzloc
    have h3 := abs_le.mp htrMs
    rw [abs_le]
    constructor
    · -- `2z ≤ t`
      have h4 : ε * (T * g) ≤ ε * (T * (2 * lam - Ms.trace)) :=
        mul_le_mul_of_nonneg_left hu hε.le
      have h5 : ε * (ε * (2 * C₂ + 2 * L)) < ε * (T * g) := mul_lt_mul_of_pos_left hcrit hε
      linarith
    · -- `t ≤ 0`
      have h4 := mul_le_mul_of_nonneg_left h3.1 (show 0 ≤ ε * T by positivity)
      have h5 : 2 * C₂ * ε ^ 2 ≤ 2 * C₂ * ε := mul_le_mul_of_nonneg_left hεsq (by positivity)
      linarith
  -- the stable block
  have hSXQ : ‖S + X * Q - E‖ ≤ η := by
    have e : S + X * Q - E = (S - E) + X * Q := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 : 2 * κ * C * ε * (C * ε) ≤ 2 * κ * C * C * ε := by
      have : 2 * κ * C * ε * (C * ε) = 2 * κ * C * C * ε * ε := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) hε1.le
    have h2 : ε * C₂ = C * ε + 2 * κ * C * C * ε := by rw [hC₂]; ring
    linarith
  obtain ⟨hn, -⟩ := hstab _ hSXQ
  have hstabspec : ∀ μ ∈ spectrum ℂ ((S + X * Q).map (algebraMap ℝ ℂ)), ‖μ‖ ^ n ≤ θ := by
    intro μ hμ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not] at hμ
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
    set A := (S + X * Q).map (algebraMap ℝ ℂ) with hA
    have hAv : A *ᵥ v = μ • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
      exact hv.symm
    have hpow : ∀ k : ℕ, A ^ k *ᵥ v = μ ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
          mul_comm]
    have hAn : A ^ n = ((S + X * Q) ^ n).map (algebraMap ℝ ℂ) := by
      rw [hA, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow]
    have h1 := linfty_opNorm_mulVec (A ^ n) v
    rw [hpow, hAn, LTI.norm_map_algebraMap, norm_smul, norm_pow] at h1
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    exact le_of_mul_le_mul_right (h1.trans (mul_le_mul_of_nonneg_right hn hv.le)) hv
  -- conclusion
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · rw [hNdef] at hz0'
    rw [BlockDecoupling.spectrum_decoupled P Q R S hX]
    left
    exact BlockAveraging.mem_spectrum_of_det hz0'
  · intro μ hμ
    rw [BlockDecoupling.spectrum_decoupled P Q R S hX, ← hNdef] at hμ
    rw [habsz]
    rcases hμ with hμ | hμ
    · rcases hNspec μ hμ with h | h
      · rw [h, Complex.norm_real, Real.norm_eq_abs, habsz]
      · rw [h, Complex.norm_real, Real.norm_eq_abs]; exact hother
    · have h1 := hstabspec μ hμ
      by_contra hlt
      push Not at hlt
      have hz1 : 1 - ε * (T * B + L) ≤ -z := by
        have h2 := (abs_le.mp hzloc).2
        have h3 := (abs_le.mp hTlam).2
        have h4 : ε * L * ε ≤ ε * L * 1 :=
          mul_le_mul_of_nonneg_left hε1.le (by positivity)
        have h5 : ε * -(T * B) ≤ ε * (T * lam) :=
          mul_le_mul_of_nonneg_left (abs_le.mp hTlam).1 hε.le
        linarith
      have h2 : -2 ≤ -(ε * (T * B + L)) := by linarith
      have h3 := one_add_mul_le_pow h2 n
      have h4 : (1 + -(ε * (T * B + L))) ^ n ≤ (-z) ^ n :=
        pow_le_pow_left₀ (by linarith) (by linarith) n
      have h5 : (-z) ^ n ≤ ‖μ‖ ^ n := pow_le_pow_left₀ (by linarith) hlt.le n
      have h6 : (n : ℝ) * -(ε * (T * B + L)) = -(ε * (n * (T * B + L))) := by ring
      rw [h6] at h3
      linarith
  · exact hzloc
  · rw [margin_ofReal, habsz]
    have e : 1 - -z + ε * T * lam = z - (-1 - ε * T * lam) := by ring
    rw [e]
    exact hzloc

/-- **Two-sided margin bounds, `margin(μ_c) ≍ εT det M_s`.** Under the hypotheses of
`block_margin`, if moreover `det M_s > 0 > tr M_s` (stable slow flow, outside the tongue), then
the critical multiplier satisfies
`εT det M_s/|tr M_s| − Kε² ≤ margin(μ_c) ≤ 2εT det M_s/|tr M_s| + Kε²`: the margin is comparable
with the distance `det M_s` to the boundary `det M_s = 0`, with the explicit constants
`T/|tr M_s|` and `2T/|tr M_s|`. -/
@[tmio T, powerlib_foundation] theorem block_margin_two_sided {T : ℝ} (hT : 0 < T)
    {E : Matrix Y Y ℝ} (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) {B g C : ℝ}
    (hB : 0 ≤ B) (hg : 0 < g) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (Ms : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ),
      ‖Ms‖ ≤ B → |lam| ≤ B → lam ^ 2 - Ms.trace * lam + Ms.det = 0 →
      Ms.trace + g ≤ 2 * lam → 0 < Ms.det → Ms.trace < 0 →
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • Ms‖ ≤ C * ε ^ 2 → ‖Q‖ ≤ C * ε → ‖R‖ ≤ C * ε → ‖S - E‖ ≤ C * ε →
      ∃ μc : ℝ, (μc : ℂ) ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)) ∧
        (∀ μ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ |μc|) ∧
        ε * T * Ms.det / |Ms.trace| - K * ε ^ 2 ≤ margin μc ∧
        margin μc ≤ 2 * ε * T * Ms.det / |Ms.trace| + K * ε ^ 2 := by
  obtain ⟨K, hK, h⟩ := block_margin (Y := Y) hT hρ hB hg hC
  refine ⟨K, hK, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with ε hε hε0
  have hε0 : 0 < ε := hε0
  intro Ms lam hMs hlam hroot hgap hdet htr P Q R S hP hQ hR hS
  obtain ⟨μc, hμc, hcrit, -, hm⟩ := hε Ms lam hMs hlam hroot hgap P Q R S hP hQ hR hS
  refine ⟨μc, hμc, hcrit, ?_⟩
  have hlam0 : lam < 0 := by
    by_contra h0
    push Not at h0
    have := mul_nonneg h0 (by linarith : 0 ≤ -Ms.trace)
    nlinarith [sq_nonneg lam]
  have habs : |Ms.trace| = -Ms.trace := abs_of_neg htr
  rw [habs]
  have hτ : 0 < -Ms.trace := by linarith
  have hm' := abs_le.mp hm
  have hεT : 0 < ε * T := mul_pos hε0 hT
  -- `det/|τ| ≤ −λ ≤ 2 det/|τ|`
  have hlo : ε * T * Ms.det / -Ms.trace ≤ -(ε * T * lam) := by
    rw [div_le_iff₀ hτ]
    have : Ms.det ≤ -lam * -Ms.trace := by nlinarith [sq_nonneg lam]
    have := mul_le_mul_of_nonneg_left this hεT.le
    linarith
  have hhi : -(ε * T * lam) ≤ 2 * ε * T * Ms.det / -Ms.trace := by
    rw [le_div_iff₀ hτ]
    have : -lam * -Ms.trace ≤ 2 * Ms.det := by
      have := mul_nonpos_of_nonpos_of_nonneg hlam0.le (by linarith : 0 ≤ 2 * lam - Ms.trace)
      nlinarith
    have := mul_le_mul_of_nonneg_left this hεT.le
    linarith
  constructor <;> linarith [hm'.1, hm'.2]

end Block

/-! ## The `n`-state core outside the tongue -/

section Core

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

open TwoToOne (left right)
open BlockAveraging (expS fullN shiftRe shiftIm)

/-- **The weakened slow flow near `r = 0`.** For `Δ² < |c|²` and `γ = |c| − |Δ| > 0` there are
`r₀ > 0` and `B ≥ 0` such that for all `|r| ≤ r₀` the slow matrix
`M(r) = M_slow(α₀, Δ, c − r c_e)` and its larger exponent `λ(r) = −α₀ + √(|c − r c_e|² − Δ²)`
satisfy `Δ² < |c − r c_e|²`, `‖M(r)‖ ≤ B`, `|λ(r)| ≤ B`, `λ(r)² − tr M(r) λ(r) + det M(r) = 0` and
`tr M(r) + γ ≤ 2λ(r)` (the two exponents stay `γ` apart). -/
@[tmio T, powerlib_foundation] theorem slow_family_bounds (α₀ Δ : ℝ) {c : ℂ} (cₑ : ℂ)
    (hsplit : Δ ^ 2 < ‖c‖ ^ 2) :
    0 < ‖c‖ - |Δ| ∧ ∃ r₀ > 0, ∃ Bm, 0 ≤ Bm ∧ ∀ r : ℝ, |r| ≤ r₀ →
      Δ ^ 2 < ‖c - (r : ℂ) * cₑ‖ ^ 2 ∧
      ‖slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)‖ ≤ Bm ∧
      |-α₀ + Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2)| ≤ Bm ∧
      (-α₀ + Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2)) ^ 2 -
          (slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)).trace *
            (-α₀ + Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2)) +
          (slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)).det = 0 ∧
      (slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)).trace + (‖c‖ - |Δ|) ≤
        2 * (-α₀ + Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2)) := by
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
  refine ⟨hγ0, r₀, hr₀0, Bm, hBm0, fun r hr => ?_⟩
  set w := Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2) with hw
  have hw2 : w ^ 2 = ‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2 :=
    Real.sq_sqrt (by nlinarith [hwr r hr])
  have hwγ : γ / 2 ≤ w := by
    rw [hw]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [hwr r hr]
  have htr := trace_slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)
  have hdet := det_slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)
  refine ⟨by nlinarith [hwr r hr, mul_pos hγ0 hγ0], (hbnd r hr).1, (hbnd r hr).2, ?_,
    by rw [htr]; linarith⟩
  rw [htr, hdet]; linear_combination hw2

/-- **The margin expansion of a weakened core, uniform in the weakening.** In the setting of
`averagingN_margin_expansion`, with the first-order matrices `A(r)` continuous in `r` and pump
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
  obtain ⟨hγ0, r₀, hr₀0, Bm, hBm0, hfam⟩ := slow_family_bounds α₀ Δ cₑ hsplit
  set γ := ‖c‖ - |Δ| with hγ
  -- uniform block estimates over the compact set `A([−r₀, r₀])`
  obtain ⟨C, hC, hblk⟩ := BlockAveraging.monodromy_blocks_uniform s d hω As
    ((isCompact_Icc (a := -r₀) (b := r₀)).image hA) B Rm hRc hRb
  obtain ⟨K, hK, h⟩ := block_margin (Y := Y) hT hρ (B := Bm) (g := γ) hBm0 hγ0 hC
  obtain ⟨u, hu0, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((h.and (Ioo_mem_nhdsGT one_pos)).and (Ioo_mem_nhdsGT hε1))
  have hu0' : (0 : ℝ) < u := hu0
  refine ⟨r₀, hr₀0, u / 2, by positivity, K, hK, fun r hr ε hε hεu => ?_⟩
  obtain ⟨⟨hε', ⟨_, hεo⟩⟩, ⟨_, hεe⟩⟩ := hu ⟨hε, by linarith⟩
  obtain ⟨P, Q, R, S, heq, hP, hQ, hR, hS⟩ :=
    hblk (A r) ⟨r, abs_le.1 hr, rfl⟩ ε hε hεo.le hεe.le
  rw [hpump] at hP
  obtain ⟨-, hMB, hlB, hroot, hgap⟩ := hfam r hr
  set w := Real.sqrt (‖c - (r : ℂ) * cₑ‖ ^ 2 - Δ ^ 2) with hw
  obtain ⟨μc, hμc, hcrit, -, hm⟩ := hε' (slowFlowMatrix α₀ Δ (c - (r : ℂ) * cₑ)) (-α₀ + w)
    hMB hlB hroot hgap P Q R S hP hQ hR hS
  rw [heq]
  refine ⟨μc, hμc, hcrit, ?_⟩
  have e : margin μc - ε * (T * (α₀ - w)) = margin μc + ε * T * (-α₀ + w) := by ring
  rw [e]
  exact hm

/-- **The margin of the `n`-state core to first order in `ε`.** In the setting of
`BlockAveraging.averagingN_unstable`, with `α₀ = s − a`, `Δ = d − b`, `c = g/2` the pump
coefficient and real, distinct slow-flow exponents `Δ² < |c|²` (inside or outside the tongue),
`w = √(|c|² − Δ²)`, `T = 2π/ω`: there is `K` such that for all small `ε > 0` the monodromy of
`fullN` has a real multiplier `μ_c` with every multiplier of modulus `≤ |μ_c|` and
`|margin(μ_c) − εT(α₀ − w)| ≤ Kε²`. -/
@[tmio T, powerlib_foundation] theorem averagingN_margin_expansion {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR)
    (hsplit : (d - shiftIm B) ^ 2 < ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μc : ℝ, (μc : ℂ) ∈ spectrum ℂ
      ((Periodic.monodromy (fullN s d ω As A B Rm ε) (2 * Real.pi / ω) 0).map
        (algebraMap ℝ ℂ)) ∧
      (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fullN s d ω As A B Rm ε) (2 * Real.pi / ω) 0).map
        (algebraMap ℝ ℂ)), ‖μ‖ ≤ |μc|) ∧
      |margin μc - ε * (2 * Real.pi / ω * (s - shiftRe B -
          Real.sqrt (‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2 - (d - shiftIm B) ^ 2)))| ≤
        K * ε ^ 2 := by
  obtain ⟨r₀, hr₀, ε₀, hε₀, K, hK, h⟩ := averagingN_margin_expansion_uniform hω As (fun _ => A)
    continuous_const B Rm hε1 hRc hRb (c := Element.pump A.toBlocks₁₁ left right / 2) (cₑ := 0)
    (fun _ => by simp) hsplit hρ
  refine ⟨K, hK, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε ⟨hε0, hεε₀⟩
  simpa using h 0 (by simpa using hr₀.le) ε hε0 hεε₀

/-- **The margin of the `n`-state core outside the tongue.** In the setting of
`BlockAveraging.averagingN_unstable`, write `α₀ = s − a`, `Δ = d − b` (`a, b` the shift of `B`),
`c = g/2` the pump coefficient, and suppose real, stable, distinct slow-flow exponents:
`0 < α₀`, `Δ² < |c|² < α₀² + Δ²`. With `δ = α₀² + Δ² − |c|² > 0` (the distance to the tongue
boundary `|c|² = α₀² + Δ²`) and `T = 2π/ω` there is `K` such that for all small `ε > 0` the
monodromy of `fullN s d ω A_s A B R ε` has a real multiplier `μ_c` with every multiplier of modulus
`≤ |μ_c|` and `εTδ/(2α₀) − Kε² ≤ margin(μ_c) ≤ εTδ/α₀ + Kε²` (from
`averagingN_margin_expansion`: `α₀ − w = δ/(α₀ + w)` with `0 < w < α₀`). -/
@[tmio T, powerlib_foundation] theorem averagingN_margin {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR)
    (hα : 0 < s - shiftRe B)
    (hsplit : (d - shiftIm B) ^ 2 < ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hout : ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2 <
      (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μc : ℝ, (μc : ℂ) ∈ spectrum ℂ
      ((Periodic.monodromy (fullN s d ω As A B Rm ε) (2 * Real.pi / ω) 0).map
        (algebraMap ℝ ℂ)) ∧
      (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fullN s d ω As A B Rm ε) (2 * Real.pi / ω) 0).map
        (algebraMap ℝ ℂ)), ‖μ‖ ≤ |μc|) ∧
      ε * (2 * Real.pi / ω) * ((s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 -
          ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2) / (2 * (s - shiftRe B)) - K * ε ^ 2 ≤
        margin μc ∧
      margin μc ≤ ε * (2 * Real.pi / ω) * ((s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 -
          ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2) / (s - shiftRe B) + K * ε ^ 2 := by
  obtain ⟨K, hK, h⟩ := averagingN_margin_expansion hω As A B Rm hε1 hRc hRb hsplit hρ
  refine ⟨K, hK, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with ε hε hε0
  have hε0 : 0 < ε := hε0
  obtain ⟨μc, hμc, hcrit, hm⟩ := hε
  refine ⟨μc, hμc, hcrit, ?_⟩
  set α₀ := s - shiftRe B
  set Δ := d - shiftIm B
  set c := Element.pump A.toBlocks₁₁ left right / 2
  set T := 2 * Real.pi / ω
  set w := Real.sqrt (‖c‖ ^ 2 - Δ ^ 2) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hc2 : ‖c‖ ^ 2 = w ^ 2 + Δ ^ 2 := by rw [hw, Real.sq_sqrt (by linarith)]; ring
  have hwα : w < α₀ := by nlinarith
  have hεT : 0 < ε * T := mul_pos hε0 (by positivity)
  have hm' := abs_le.mp hm
  have hlo : ε * T * (α₀ ^ 2 + Δ ^ 2 - ‖c‖ ^ 2) / (2 * α₀) ≤ ε * (T * (α₀ - w)) := by
    rw [div_le_iff₀ (by positivity), hc2]
    nlinarith [mul_nonneg hεT.le (sq_nonneg (α₀ - w))]
  have hhi : ε * (T * (α₀ - w)) ≤ ε * T * (α₀ ^ 2 + Δ ^ 2 - ‖c‖ ^ 2) / α₀ := by
    rw [le_div_iff₀ hα, hc2]
    nlinarith [mul_nonneg (mul_nonneg hεT.le hw0) (sub_nonneg.2 hwα.le)]
  constructor <;> linarith [hm'.1, hm'.2]

end Core

end powerlib.ParametricResonance.BlockMargin
