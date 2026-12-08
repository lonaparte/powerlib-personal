import theorem.ParametricResonance.SecondOrderAveraging

/-! # The Floquet exponent of a simple non-resonant mode at second order

`SecondOrderAveraging` decides Floquet stability at a two-mode cluster through
`Data.cluster_reduce`, which reduces the monodromy to any cluster of modes sharing one multiplier.
This module takes the `1 × 1` cluster. A mode `m` whose multiplier `e^{Tλ_m}` no other mode
shares keeps a Floquet multiplier `e^{T(λ_m + εM̂_mm + ε²N̂_mm)} + O(ε³)`: its Floquet exponent is
`λ_m + εM̂_mm + ε²N̂_mm + O(ε³)` (mod `jω`). For a Mathieu-type system `M̂_mm = 0` and
`N̂_mm = s₂(m)`, the second-order shift of `SecondOrderShift`.

Model boundary.
* Modal form of `SecondOrderAveraging.Data` on `ι = Unit ⊕ Z` (the mode `m = inl ()`), `ω > 0`,
  `T = 2π/ω`; `R` is any remainder with `‖R(t)‖ ≤ C_R` on `[0, T]`, `X` any fundamental matrix
  with `X(0) = I`. Non-resonance: `e^{Tλ_z} ≠ e^{Tλ_m}` for every other mode; the multiplier need
  not lie on the unit circle.
* Proved: `X(T)` has a multiplier within `K_μ ε³` of `e^{T(λ_m + εM̂_mm + ε²N̂_mm)}`, and every
  multiplier within a fixed `r > 0` of `e^{Tλ_m}` is within `K_μ ε³` of it, with `K_μ`, `r`
  independent of `ε`, `R` and `X` (`Data.simple_mode`); the same with explicit constants at one
  `ε` (`Data.simple_of`). The statement is about the multiplier; no logarithm is taken.
* Mathieu type (`pump lam 0 Ã B̃ ω ∅ f₂ n`): the prediction is `e^{T(λ_m + ε²s₂(m))}`
  (`Data.simple_mode_mathieu`). For a general forced orbit `M̂_mm = A'_mm` (`pump_Mhat_diag`) and
  `N̂_mm = s₂(m) + δ(m) + N̄_mm` (`pump_Nhat_diag`); the physical system and the forced orbit of a
  smooth field are in `SecondOrderOrbit` (`physJ_simple`, `orbit_simple`).

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05) §1.3 (the
second-order shift `s₂(m)` of a mode, "`A₁` 部分"); `gfm5_scripts/frame.py` `analyse_pair`.

Results.
* `norm_exp_sub_quad_le` (`|e^x − 1 − x − x²/2| ≤ |x|³` for `|x| ≤ 1`).
* `Data.simple_of`, `Data.simple_mode`, `Data.simple_mode_mathieu`.

Corrections.
* None for the Mathieu type: the source's exponent `λ_m + ε²s₂(m)` holds up to `O(ε³)`
  (`Data.simple_mode_mathieu`). For a general forced orbit the shift is `N̂_mm`, not `s₂(m)`
  (`SecondOrderAveraging` Corrections).

Family and connection conclusions.
* None: generic statements about a modulated linear system in modal coordinates; no model family.
-/
noncomputable section
namespace powerlib.ParametricResonance.SecondOrderAveraging

open Matrix Complex Filter Topology Set
open scoped Matrix.Norms.Operator

/-- The quadratic Taylor polynomial of `exp` is within `|x|³` of it for `|x| ≤ 1`
(`Complex.exp_bound`). -/
@[tmio T, powerlib_foundation] theorem norm_exp_sub_quad_le {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖cexp x - (1 + x + x ^ 2 / 2)‖ ≤ ‖x‖ ^ 3 := by
  have h := Complex.exp_bound hx (n := 3) (by norm_num)
  have e1 : ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℂ) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [e1] at h
  refine h.trans ?_
  norm_num [Nat.factorial]
  nlinarith [pow_nonneg (norm_nonneg x) 3]

namespace Data

variable {α β : Type*}

section Simple

variable {Z : Type*} [Fintype Z] [DecidableEq Z] (e : Data (Unit ⊕ Z) α β)

/-- **A simple non-resonant mode at one `ε`, with explicit constants.** The step of
`simple_mode` at a fixed `ε`: the mode `m = inl ()` with `c = e^{Tλ_m}`, the others
`|c − e^{Tλ_z}| ≥ d₀`; the hypotheses of `cluster_reduce`; `ε < 1/(2Tb + 1)` and
`ε < d₀/(4K + 2‖E_z‖q₀ + 1)` (`q₀ = Tb + T²b²/2`). Then `X` has a multiplier within
`(4K + |c|(Tb)³)ε³` of `e^{T(λ_m + εM̂_mm + ε²N̂_mm)}`, and so has every multiplier within
`d₀/2` of `c` (`cluster_reduce` for the `1 × 1` cluster; `pseudo_eig`, `rest_lower`;
`norm_exp_sub_quad_le`). -/
@[tmio T, powerlib_foundation] theorem simple_of (hω : 0 < e.ω) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hd₀z : ∀ z, d₀ ≤ ‖cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl ())) -
      cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖)
    {ε K b : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hBn : ‖e.slow ε‖ ≤ ε * b) (hC : ‖e.nearId ε 0 - 1‖ ≤ 1 / 2)
    (hεR : 6 * d₀⁻¹ * (ε * (2 * K + (2 * Real.pi / e.ω * b + (2 * Real.pi / e.ω) ^ 2 * b ^ 2 / 2) *
      (‖cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl ()))‖ +
        ‖diagonal fun z => cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖))) ≤ 1)
    (hεT : ε < 1 / (2 * (2 * Real.pi / e.ω) * b + 1))
    (hεd : ε < d₀ / (4 * K +
      2 * ‖diagonal fun z => cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖ *
        (2 * Real.pi / e.ω * b + (2 * Real.pi / e.ω) ^ 2 * b ^ 2 / 2) + 1))
    {X : Matrix (Unit ⊕ Z) (Unit ⊕ Z) ℂ}
    (hm : ‖X * e.nearId ε 0 - e.nearId ε 0 *
      NormedSpace.exp ((2 * Real.pi / e.ω) • diagonal e.lam) * e.flow2 ε (2 * Real.pi / e.ω)‖ ≤
        K * ε ^ 3) :
    (∃ (μ : ℂ) (v : Unit ⊕ Z → ℂ), v ≠ 0 ∧ X *ᵥ v = μ • v ∧
      ‖μ - cexp ((2 * Real.pi / e.ω : ℝ) * (e.lam (Sum.inl ()) +
        ε * e.Mhat (Sum.inl ()) (Sum.inl ()) + ε ^ 2 * e.Nhat (Sum.inl ()) (Sum.inl ())))‖ ≤
        (4 * K + ‖cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl ()))‖ *
          (2 * Real.pi / e.ω * b) ^ 3) * ε ^ 3) ∧
    ∀ (μ : ℂ) (v : Unit ⊕ Z → ℂ), v ≠ 0 → X *ᵥ v = μ • v →
      ‖μ - cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl ()))‖ ≤ d₀ / 2 →
      ‖μ - cexp ((2 * Real.pi / e.ω : ℝ) * (e.lam (Sum.inl ()) +
        ε * e.Mhat (Sum.inl ()) (Sum.inl ()) + ε ^ 2 * e.Nhat (Sum.inl ()) (Sum.inl ())))‖ ≤
        (4 * K + ‖cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl ()))‖ *
          (2 * Real.pi / e.ω * b) ^ 3) * ε ^ 3 := by
  set T := 2 * Real.pi / e.ω with hT
  have hT0 : 0 < T := by positivity
  have hTn : ‖(T : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_of_nonneg hT0.le]
  set c := cexp ((T : ℂ) * e.lam (Sum.inl ())) with hcdef
  have hc : ∀ i : Unit, cexp ((T : ℂ) * e.lam (Sum.inl i)) = c := fun _ => rfl
  set q₀ := T * b + T ^ 2 * b ^ 2 / 2 with hq₀
  set Ez := diagonal fun z => cexp ((T : ℂ) * e.lam (Sum.inr z)) with hEz
  set En := ‖Ez‖ with hEn
  have hEn0 : 0 ≤ En := norm_nonneg _
  have hε3 : ε ^ 3 ≤ ε := pow_le_of_le_one hε0.le hε1 (by norm_num)
  -- the predicted multiplier
  set ζ := (ε : ℂ) * e.Mhat (Sum.inl ()) (Sum.inl ()) +
    (ε : ℂ) ^ 2 * e.Nhat (Sum.inl ()) (Sum.inl ()) with hζ
  set B₁ := (e.slow ε).toBlocks₁₁
  have hB₁ : ∀ i j : Unit, B₁ i j = ζ := fun i j => by
    show (e.slow ε).toBlocks₁₁ i j = ζ
    simp [slow, toBlocks₁₁, hζ]
  have hζn : ‖ζ‖ ≤ ε * b := by
    rw [← hB₁ () ()]
    exact (LTI.entry_le_opNorm _ _ _).trans ((BlockAveraging.norm_toBlocks_le _).1.trans hBn)
  have hTζ : ‖(T : ℂ) * ζ‖ ≤ T * b * ε := by
    rw [norm_mul, hTn]
    have := mul_le_mul_of_nonneg_left hζn hT0.le
    linarith
  have hTb : T * b * ε ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hεT
    linarith
  set D₁ := c • (1 + (T : ℂ) • B₁ + ((T : ℂ) ^ 2 / 2) • (B₁ * B₁)) with hD₁
  have hD₁e : D₁ () () = c * (1 + (T : ℂ) * ζ + ((T : ℂ) * ζ) ^ 2 / 2) := by
    simp only [hD₁, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, hB₁, smul_eq_mul,
      Matrix.one_apply_eq, Finset.univ_unique, Finset.sum_singleton]
    ring
  have hpred : ‖c * (1 + (T : ℂ) * ζ + ((T : ℂ) * ζ) ^ 2 / 2) - cexp ((T : ℂ) *
      (e.lam (Sum.inl ()) + ζ))‖ ≤ ‖c‖ * (T * b) ^ 3 * ε ^ 3 := by
    rw [mul_add (T : ℂ) (e.lam (Sum.inl ())) ζ, Complex.exp_add, ← hcdef, ← mul_sub, norm_mul,
      norm_sub_rev]
    have h1 := norm_exp_sub_quad_le (hTζ.trans (hTb.trans (by norm_num)))
    have h2 : ‖(T : ℂ) * ζ‖ ^ 3 ≤ (T * b * ε) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hTζ 3
    calc _ ≤ ‖c‖ * ‖(T : ℂ) * ζ‖ ^ 3 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ ‖c‖ * (T * b * ε) ^ 3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = _ := by ring
  have hgoal : ∀ μ : ℂ, ‖μ - D₁ () ()‖ ≤ 4 * (K * ε ^ 3) →
      ‖μ - cexp ((T : ℂ) * (e.lam (Sum.inl ()) + ζ))‖ ≤ (4 * K + ‖c‖ * (T * b) ^ 3) * ε ^ 3 :=
    fun μ hμ => by
      rw [hD₁e] at hμ
      have := norm_sub_le_norm_sub_add_norm_sub μ (c * (1 + (T : ℂ) * ζ + ((T : ℂ) * ζ) ^ 2 / 2))
        (cexp ((T : ℂ) * (e.lam (Sum.inl ()) + ζ)))
      linarith
  have hζe : (e.lam (Sum.inl ()) + (ε : ℂ) * e.Mhat (Sum.inl ()) (Sum.inl ()) +
      (ε : ℂ) ^ 2 * e.Nhat (Sum.inl ()) (Sum.inl ())) = e.lam (Sum.inl ()) + ζ := by
    rw [hζ]; ring
  simp only [hζe]
  refine ⟨?_, fun μ v hv hμv hμc => ?_⟩
  · obtain ⟨P', hP', hlift, -⟩ := e.cluster_reduce hω hc hd₀ hd₀z hε0.le hε1 hK hb hBn hC hεR hm
    have hu : P' *ᵥ (fun _ => 1) = P' () () • (fun _ : Unit => (1 : ℂ)) := by
      ext i; simp [mulVec, dotProduct]
    obtain ⟨v, hv, hXv⟩ := hlift (P' () ()) (fun _ => 1)
      (fun h => one_ne_zero (congrFun h ())) hu
    exact ⟨P' () (), v, hv, hXv, hgoal _ ((LTI.entry_le_opNorm (P' - D₁) () ()).trans hP')⟩
  · -- every multiplier near `c`
    rw [Matrix.mul_assoc (e.nearId ε 0)] at hm
    obtain ⟨w, hw, -, hwb⟩ := pseudo_eig hC hm hv hμv
    rw [e.monodromy_fromBlocks hω.ne' hc (fun z h => by
      have := hd₀z z; rw [h, sub_self, norm_zero] at this; linarith) ε,
      sub_fromBlocks_mulVec] at hwb
    set B₂ := (e.slow ε).toBlocks₂₂
    set η := 2 * (K * ε ^ 3) with hη
    have hη0 : 0 ≤ η := by positivity
    have hcl := (norm_comp_le _).1.trans hwb
    have hrs := (norm_comp_le _).2.trans hwb
    rw [Sum.elim_comp_inl] at hcl
    rw [Sum.elim_comp_inr] at hrs
    rcases norm_le_blocks w with hwl | hwr
    · have hwl0 : 0 < ‖w ∘ Sum.inl‖ := lt_of_lt_of_le (norm_pos_iff.2 hw) hwl
      have hsm : (μ • (1 : Matrix Unit Unit ℂ) - D₁) *ᵥ (w ∘ Sum.inl) =
          (μ - D₁ () ()) • (w ∘ Sum.inl) := by
        ext i; simp [mulVec, dotProduct, sub_mul]
      rw [hsm, norm_smul] at hcl
      have h1 : ‖μ - D₁ () ()‖ * ‖w ∘ Sum.inl‖ ≤ η * ‖w ∘ Sum.inl‖ :=
        hcl.trans (mul_le_mul_of_nonneg_left hwl hη0)
      refine hgoal μ ((le_of_mul_le_mul_right h1 hwl0).trans ?_)
      rw [hη]
      linarith [mul_nonneg hK (pow_nonneg hε0.le 3)]
    · exfalso
      have hB₂ : ‖B₂‖ ≤ ε * b := (BlockAveraging.norm_toBlocks_le _).2.2.2.trans hBn
      have hQ₂ : ‖(T : ℂ) • B₂ + ((T : ℂ) ^ 2 / 2) • (B₂ * B₂)‖ ≤ ε * q₀ :=
        norm_quadPart_eps hT0.le hε0.le hε1 hB₂
      have hμe : ∀ z, d₀ / 2 ≤ ‖μ - cexp ((T : ℂ) * e.lam (Sum.inr z))‖ := fun z => by
        have h1 := norm_sub_le_norm_sub_add_norm_sub c μ (cexp ((T : ℂ) * e.lam (Sum.inr z)))
        rw [norm_sub_rev c μ] at h1
        linarith [hd₀z z]
      have hez : ∀ z, ‖cexp ((T : ℂ) * e.lam (Sum.inr z))‖ ≤ En := fun z => by
        have := LTI.entry_le_opNorm Ez z z
        rwa [hEz, diagonal_apply_eq] at this
      have hr := rest_lower (e := fun z => cexp ((T : ℂ) * e.lam (Sum.inr z))) (by positivity)
        hμe hEn0 hez hQ₂ (w ∘ Sum.inr)
      rw [← add_assoc] at hr
      have hwr0 : 0 < ‖w ∘ Sum.inr‖ := lt_of_lt_of_le (norm_pos_iff.2 hw) hwr
      have h1 : (d₀ / 2 - En * (ε * q₀)) * ‖w ∘ Sum.inr‖ ≤ η * ‖w ∘ Sum.inr‖ :=
        hr.trans (hrs.trans (mul_le_mul_of_nonneg_left hwr hη0))
      have h2 : η < d₀ / 2 - En * (ε * q₀) := by
        rw [lt_div_iff₀ (by positivity)] at hεd
        have : K * ε ^ 3 ≤ K * ε := mul_le_mul_of_nonneg_left hε3 hK
        rw [hη]
        linarith
      have := mul_lt_mul_of_pos_right h2 hwr0
      linarith

/-- **The Floquet exponent of a simple non-resonant mode.** Let the mode `m = inl ()` have the
multiplier `c = e^{Tλ_m}`, `T = 2π/ω`, shared by no other mode (`e^{Tλ_z} ≠ c`). There are `K_μ`
and `r > 0` such that for all small `ε > 0`, every bounded `ε³`-remainder `R` and every
fundamental matrix `X` of `ẋ = (Λ + εM + ε²N + ε³R) x`: `X(T)` has a multiplier within `K_μ ε³`
of `e^{T(λ_m + εM̂_mm + ε²N̂_mm)}`, and every multiplier within `r` of `c` is within `K_μ ε³` of
it. With `M̂_mm = 0` the Floquet exponent is `λ_m + ε²N̂_mm + O(ε³)` (`monodromy_second`,
`simple_of`). -/
@[tmio T, powerlib_foundation] theorem simple_mode (hω : 0 < e.ω)
    (hnr : ∀ z, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z)) ≠
      cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl ()))) (CR : ℝ) :
    ∃ Kμ r : ℝ, 0 < r ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ R : ℝ → Matrix (Unit ⊕ Z) (Unit ⊕ Z) ℂ,
      (∀ t ∈ Icc 0 (2 * Real.pi / e.ω), ‖R t‖ ≤ CR) →
      ∀ X : ℝ → Matrix (Unit ⊕ Z) (Unit ⊕ Z) ℂ, X 0 = 1 →
      (∀ t, HasDerivAt X (e.sys ε R t * X t) t) →
      (∃ (μ : ℂ) (v : Unit ⊕ Z → ℂ), v ≠ 0 ∧ X (2 * Real.pi / e.ω) *ᵥ v = μ • v ∧
        ‖μ - cexp ((2 * Real.pi / e.ω : ℝ) * (e.lam (Sum.inl ()) +
          ε * e.Mhat (Sum.inl ()) (Sum.inl ()) + ε ^ 2 * e.Nhat (Sum.inl ()) (Sum.inl ())))‖ ≤
          Kμ * ε ^ 3) ∧
      ∀ (μ : ℂ) (v : Unit ⊕ Z → ℂ), v ≠ 0 → X (2 * Real.pi / e.ω) *ᵥ v = μ • v →
        ‖μ - cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl ()))‖ ≤ r →
        ‖μ - cexp ((2 * Real.pi / e.ω : ℝ) * (e.lam (Sum.inl ()) +
          ε * e.Mhat (Sum.inl ()) (Sum.inl ()) + ε ^ 2 * e.Nhat (Sum.inl ()) (Sum.inl ())))‖ ≤
          Kμ * ε ^ 3 := by
  set T := 2 * Real.pi / e.ω with hT
  have hT0 : 0 < T := by positivity
  obtain ⟨Km, hKm⟩ := e.monodromy_second hω CR
  obtain ⟨d₀, hd₀, hd₀z⟩ := exists_gap_ne hnr
  set b := ‖e.Mhat‖ + ‖e.Nhat‖ with hb
  have hb0 : 0 ≤ b := add_nonneg (norm_nonneg _) (norm_nonneg _)
  set w0 := ‖e.W 0‖ + ‖e.V 0‖ + ‖e.W 0‖ * ‖e.V 0‖ with hw0
  have hw00 : 0 ≤ w0 := add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  set q₀ := T * b + T ^ 2 * b ^ 2 / 2 with hq₀
  have hq₀0 : 0 ≤ q₀ := add_nonneg (mul_nonneg hT0.le hb0)
    (div_nonneg (mul_nonneg (sq_nonneg T) (sq_nonneg b)) zero_le_two)
  set K := |Km| with hK
  have hK0 : 0 ≤ K := abs_nonneg _
  set c := cexp ((T : ℂ) * e.lam (Sum.inl ())) with hcdef
  set En := ‖diagonal fun z => cexp ((T : ℂ) * e.lam (Sum.inr z))‖ with hEn
  have hEn0 : 0 ≤ En := norm_nonneg _
  set g := 2 * K + q₀ * (‖c‖ + En) with hg
  have hg0 : 0 ≤ g := add_nonneg (mul_nonneg zero_le_two hK0)
    (mul_nonneg hq₀0 (add_nonneg (norm_nonneg _) hEn0))
  clear_value w0
  refine ⟨4 * K + ‖c‖ * (T * b) ^ 3, d₀ / 2, half_pos hd₀, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * w0 + 1) by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * T * b + 1) by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (6 * d₀⁻¹ * g + 1) by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < d₀ / (4 * K + 2 * En * q₀ + 1) by positivity)]
    with ε ⟨hε0, hε1⟩ ⟨_, hεC⟩ ⟨_, hεT⟩ ⟨_, hεR⟩ ⟨_, hεd⟩
  intro R hR X hX0 hX
  have hm := (hKm ε hε0.le hε1.le R hR X hX0 hX).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self Km).trans_eq hK.symm) (by positivity))
  have hεR' : 6 * d₀⁻¹ * (ε * g) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hεR
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (inv_nonneg.2 hd₀.le)) hg0]
  exact e.simple_of hω hd₀ hd₀z hε0 hε1.le hK0 hb0 (e.norm_slow_le hε0.le hε1.le)
    (e.nearId_half hε0.le hε1.le hw0.ge hεC) hεR' hεT hεd hm

/-- **Mathieu type: a simple mode has the exponent `λ_m + ε²s₂(m) + O(ε³)`.** For the modal
system `pump lam 0 Ã B̃ ω ∅ f₂ n` (`ẋ = (Λ + ε(Ã e^{jωt} + B̃ e^{−jωt})/2 + ε³R) x`) and a mode
`m = inl ()` whose multiplier `e^{Tλ_m}` no other mode shares, `X(T)` has a multiplier within
`K_μ ε³` of `e^{T(λ_m + ε²s₂(m))}`, and every multiplier within `r` of `e^{Tλ_m}` is within
`K_μ ε³` of it: `s₂(m)` of `SecondOrderShift` is the second-order exponent shift of the mode
(`simple_mode`, `pump_Mhat_diag`, `pump_Nhat_diag_mathieu`). -/
@[tmio T, powerlib_foundation] theorem simple_mode_mathieu (lam : Unit ⊕ Z → ℂ)
    (At Bt : Matrix (Unit ⊕ Z) (Unit ⊕ Z) ℂ) {ω : ℝ} (hω : 0 < ω) (f₂ : β → ℤ)
    (n : β → Matrix (Unit ⊕ Z) (Unit ⊕ Z) ℂ)
    (hnr : ∀ z, cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inr z)) ≠
      cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inl ()))) (CR : ℝ) :
    ∃ Kμ r : ℝ, 0 < r ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ R : ℝ → Matrix (Unit ⊕ Z) (Unit ⊕ Z) ℂ,
      (∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖R t‖ ≤ CR) →
      ∀ X : ℝ → Matrix (Unit ⊕ Z) (Unit ⊕ Z) ℂ, X 0 = 1 →
      (∀ t, HasDerivAt X ((pump lam 0 At Bt ω ∅ f₂ n).sys ε R t * X t) t) →
      (∃ (μ : ℂ) (v : Unit ⊕ Z → ℂ), v ≠ 0 ∧ X (2 * Real.pi / ω) *ᵥ v = μ • v ∧
        ‖μ - cexp ((2 * Real.pi / ω : ℝ) * (lam (Sum.inl ()) + ε ^ 2 *
          SecondOrderShift.s2 lam At Bt ω (resSet lam ((ω : ℂ) * I)) (Sum.inl ())))‖ ≤
          Kμ * ε ^ 3) ∧
      ∀ (μ : ℂ) (v : Unit ⊕ Z → ℂ), v ≠ 0 → X (2 * Real.pi / ω) *ᵥ v = μ • v →
        ‖μ - cexp ((2 * Real.pi / ω : ℝ) * lam (Sum.inl ()))‖ ≤ r →
        ‖μ - cexp ((2 * Real.pi / ω : ℝ) * (lam (Sum.inl ()) + ε ^ 2 *
          SecondOrderShift.s2 lam At Bt ω (resSet lam ((ω : ℂ) * I)) (Sum.inl ())))‖ ≤
          Kμ * ε ^ 3 := by
  obtain ⟨Kμ, r, hr, h⟩ := (pump lam 0 At Bt ω (∅ : Finset β) f₂ n).simple_mode hω hnr CR
  refine ⟨Kμ, r, hr, ?_⟩
  have hM := pump_Mhat_diag lam 0 At Bt hω.ne' (∅ : Finset β) f₂ n (Sum.inl ())
  have hN := pump_Nhat_diag_mathieu lam At Bt hω.ne' f₂ n (Sum.inl ())
  rw [hM, hN] at h
  simp only [Matrix.zero_apply, mul_zero, add_zero] at h
  exact h

end Simple

end Data

end powerlib.ParametricResonance.SecondOrderAveraging
