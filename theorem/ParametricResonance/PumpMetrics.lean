import theorem.ParametricResonance.AnglePump
import theorem.Modal.Participation

/-! # Pump metrics of the five-types document: efficiency, cancellation index, participation
and row shares

The metrics of §1.3 of the five-types document as exact statements: the pump efficiency
`η = cos(arg K/2)` (`η ≡ 1` for the principal resonance, `0 < η < 1` exactly for non-real `K`),
the cancellation index `C = Σ_ik |Γ_ik|/|g|` of the element contributions (`C ≥ 1`, `C = 1` iff
there is no cancellation, `C = 1` for one modulated element, the Mathieu type), its invariance
under a change of units, the participation share of a group of states, and the full row share of
rows that carry the whole modulation.

Model boundary.
* Generic: any finite index type `ι`, any complex `A₁`, rows `u` and columns `r`, with the
  conventions of `Element` (`g = u A₁ r̄`, `Γ_ik = u_i (A₁)_ik r̄_k`). `C` is stated for `g ≠ 0`
  (for `g = 0` the source's `C` is infinite; Lean's division gives `0`).
* Participation: a diagonalisable `A` given by `Modal.ModalBasis`; the share of the states `S` in
  mode `i` is `Σ_{k∈S} |p_ki| / Σ_k |p_ki|`, `p_ki = v_ki ψ_ki`, as `metrics.py` computes the GFM
  participation.
* Units: a change of units is a real diagonal similarity `(T A₁ T⁻¹, u T⁻¹, T r)`.
* Numerical evidence of the source, not provable here: tables `tab:principal` and `tab:combo`
  (`arg K`, `η`, `ε₁`, `ε_F`, `χ`, `C`, the exchange part `|Ã₁,mm|/|g|`, the largest
  non-resonant loop gain, `κ`/`κ_bal`, GFM participation, GFM row share) and the bands of
  conclusion 4 (`C ≲ 2` ⇒ `χ ≤ 0.002`, error `≤ 0.1%`; `C = 4.9`, `11.0` with `χ = 0.012`,
  `0.272`), which the source itself calls empirical. `κ` is the per-mode eigenvalue condition
  number `‖l_i‖‖r_i‖` of `frame.py`; it changes with the units (that is what `κ_bal` removes) and
  is left numerical. Proved instead: `C ≥ 1` and its equality case, the invariance of `C`, of the
  participation shares, and (existing) of `g`, `K` and the thresholds under units, and the
  structural facts behind conclusions 3 and 6.

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05) §1.3 (指标:
`η`, "主共振 `η ≡ 1`", `C`, `κ`, participation, GFM row share), §2 conclusion 2 (units),
conclusion 3 (the modulation sits on the machine that owns the mode), conclusion 4 (`C`),
conclusion 6 item 1 (Mathieu type, `C = 1.0`), §5 steps 1, 2 and 4; `gfm5_scripts/metrics.py`
and `frame.py` for the definitions.

Results.
* Efficiency: `efficiency_mem_Ioo_iff` (`0 < η < 1 ↔ Im K ≠ 0`), `efficiency_sumK_self`
  (principal resonance, `K = |g|²`: `η = 1`).
* Cancellation index: `norm_sum_eq_sum_norm_iff` (equality in the triangle inequality for a
  finite complex sum: every nonzero term has the phase of the sum), `cancelIndex`,
  `one_le_cancelIndex` (`C ≥ 1`), `cancelIndex_eq_one_iff` (`C = 1` iff every nonzero `Γ_ik`
  has the phase of `g`), `cancelIndex_single` (one modulated element: `C = 1`).
* Units (conclusion 2, §5 step 4): `contribution_diagonal` (every `Γ_ik` is invariant under a
  real diagonal similarity), `cancelIndex_diagonal`; `g`, `K±` and hence the thresholds
  `2σ/|g|`, `2√(σ_lσ_m)/(√|K|η)` are invariant under any real similarity by the existing
  `Element.pump_similar`, `Combination.sumK_similar`, `Combination.diffK_similar`.
* Mathieu type (conclusion 6 item 1): `mathieu_type` — the stiffness pump of the damped Mathieu
  oscillator modulates one off-diagonal element: `C = 1`, `K = (Ω²h/(2Ω_m))² > 0`.
* Participation (conclusion 1, §5 step 1): `partShare`, `partShare_add_compl`, `partShare_mem`,
  `partShare_scale` (invariant under diagonal state scaling, `Modal.ModalBasis.scale_pf`).
* Row share (conclusion 3): `rowShare_eq_one` — if `u_i (A₁)_ik = 0` outside the rows `S`, the
  rows `S` carry all of `g` (`AnglePump.rowShare`).

Corrections.
* None in the formulas. Precision added: (i) `C` needs `g ≠ 0`; "`C = 1` 表示 `g` 由同相的元素贡献叠加
  而成" holds exactly with "同相" read as "every nonzero contribution has the phase of `g`"
  (`cancelIndex_eq_one_iff`). (ii) "主共振 `η ≡ 1`" holds because `K = g ḡ = |g|² ≥ 0`
  (`efficiency_sumK_self`); `η ∉ {0, 1}` is equivalent to a non-real `K`. (iii) The bands of
  conclusion 4 are not consequences of `C`: `C` is determined by the first-order contributions,
  `χ` by the second-order coefficient (its `A₁` part is the shift `s₂`,
  `SecondOrderShift.s2`, `SecondOrderShift.meanSecond_diag`; the full diagonal `s₂ + δ + N̄`
  is `SecondOrderAveraging.pump_Nhat_diag`); the only structural bound is `C ≥ 1`. (iv) The
  Mathieu-type statement "real positive `K` and `C = 1`" is proved for the principal resonance
  of one modulated stiffness element (`h ≠ 0`), the case of matching S and VSG S in the source.

Family and connection conclusions.
* No engineering model family and no connection: generic statements about the coefficients
  `g`, `K`, the participation factors and the row parts of any modulated linear system. The five
  converter models enter through `FiveTypes.gfm_gfl_rowPart` and
  `theorem/GridTiedConverter/GFM/FiveTypesConclusions.lean`.
-/

noncomputable section
namespace powerlib.ParametricResonance.PumpMetrics

open Matrix Complex ComplexConjugate
open Combination (sumK efficiency)
open Element (contribution pump)
open AnglePump (rowPart rowShare)

/-! ## Efficiency -/

/-- `0 < η < 1` iff `K` is not real: `η ∈ {0, 1}` exactly for real `K`
(`Combination.efficiency_eq_one_iff`, `Combination.efficiency_eq_zero_iff`). -/
@[tmio T, powerlib_foundation] theorem efficiency_mem_Ioo_iff (K : ℂ) :
    efficiency K ∈ Set.Ioo 0 1 ↔ K.im ≠ 0 := by
  obtain ⟨h0, h1⟩ := Combination.efficiency_mem K
  constructor
  · rintro ⟨hl, hr⟩ him
    rcases le_or_gt 0 K.re with hre | hre
    · exact hr.ne ((Combination.efficiency_eq_one_iff K).mpr ⟨hre, him⟩)
    · exact hl.ne' ((Combination.efficiency_eq_zero_iff K).mpr ⟨hre, him⟩)
  · intro him
    exact ⟨lt_of_le_of_ne h0 fun h => him ((Combination.efficiency_eq_zero_iff K).mp h.symm).2,
      lt_of_le_of_ne h1 fun h => him ((Combination.efficiency_eq_one_iff K).mp h).2⟩

variable {ι : Type*} [Fintype ι]

/-- **Principal resonance: `η ≡ 1`.** `K = g ḡ = |g|²` (`Combination.sumK_self`). -/
@[tmio T, powerlib_foundation] theorem efficiency_sumK_self (A₁ : Matrix ι ι ℂ) (u r : ι → ℂ) :
    efficiency (sumK A₁ u r u r) = 1 := by
  rw [Combination.efficiency_eq_one_iff, Combination.sumK_self, ofReal_re, ofReal_im]
  exact ⟨by positivity, rfl⟩

/-! ## Cancellation index -/

/-- **Equality in the triangle inequality for a finite complex sum.** `‖Σ x_i‖ = Σ ‖x_i‖` iff
every nonzero term has the phase of the sum. -/
@[tmio T, powerlib_foundation] theorem norm_sum_eq_sum_norm_iff {α : Type*} (s : Finset α)
    (x : α → ℂ) :
    ‖∑ i ∈ s, x i‖ = ∑ i ∈ s, ‖x i‖ ↔ ∀ i ∈ s, x i = 0 ∨ arg (x i) = arg (∑ j ∈ s, x j) := by
  set S := ∑ j ∈ s, x j with hS
  constructor
  · intro h i hi
    by_cases hS0 : S = 0
    · left
      have hz : ∑ j ∈ s, ‖x j‖ = 0 := by rw [← h, hS0, norm_zero]
      exact norm_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => norm_nonneg (x j)).mp hz i hi)
    · have hN : 0 < ‖S‖ := norm_pos_iff.mpr hS0
      have ht : ∀ j ∈ s, 0 ≤ ‖x j‖ * ‖S‖ - (x j * conj S).re := by
        intro j _
        have := Complex.re_le_norm (x j * conj S)
        rw [norm_mul, Complex.norm_conj] at this
        linarith
      have hsum : ∑ j ∈ s, (‖x j‖ * ‖S‖ - (x j * conj S).re) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← h, ← Complex.re_sum, ← Finset.sum_mul,
          ← hS, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_re]
        ring
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg ht).mp hsum i hi
      have hre : (x i * conj S).re = ‖x i * conj S‖ := by
        rw [norm_mul, Complex.norm_conj]
        linarith
      have him : (x i * conj S).im = 0 :=
        Complex.abs_re_eq_norm.mp (by rw [abs_of_nonneg (hre ▸ norm_nonneg _), hre])
      have hreal : x i * conj S = ((‖x i‖ * ‖S‖ : ℝ) : ℂ) := by
        apply Complex.ext
        · rw [ofReal_re]
          linarith
        · rw [ofReal_im, him]
      have hx : x i = ((‖x i‖ / ‖S‖ : ℝ) : ℂ) * S := by
        have hS2 : conj S * S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul']
          push_cast
          ring
        have hNc : ((‖S‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hN.ne'
        have e : x i * ((‖S‖ ^ 2 : ℝ) : ℂ) = ((‖x i‖ * ‖S‖ : ℝ) : ℂ) * S := by
          rw [← hS2, ← mul_assoc, hreal]
        push_cast at e ⊢
        rw [div_mul_eq_mul_div, eq_div_iff hNc]
        refine mul_right_cancel₀ hNc ?_
        linear_combination e
      by_cases hxi : x i = 0
      · exact Or.inl hxi
      · right
        rw [hx, Complex.arg_real_mul S (div_pos (norm_pos_iff.mpr hxi) hN)]
  · intro h
    have hx : ∀ i ∈ s, x i = ((‖x i‖ : ℝ) : ℂ) * exp (arg S * I) := by
      intro i hi
      rcases h i hi with h0 | harg
      · simp [h0]
      · conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (x i)]
        rw [harg]
    have hS' : S = ((∑ j ∈ s, ‖x j‖ : ℝ) : ℂ) * exp (arg S * I) := by
      conv_lhs => rw [hS, Finset.sum_congr rfl hx]
      rw [← Finset.sum_mul, ofReal_sum]
    conv_lhs => rw [hS']
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg (x j))]

/-- Cancellation index `C = Σ_{i,k} |Γ_ik|/|g|` of the element contributions
`Γ_ik = u_i (A₁)_ik r̄_k` (`Element.contribution`) of `g = u A₁ r̄`. -/
def cancelIndex (A₁ : Matrix ι ι ℂ) (u r : ι → ℂ) : ℝ :=
  (∑ i, ∑ k, ‖contribution A₁ u r i k‖) / ‖pump A₁ u r‖

/-- `g` as one sum over the element pairs. -/
@[tmio T, powerlib_foundation] private theorem pump_eq_sum_pairs (A₁ : Matrix ι ι ℂ)
    (u r : ι → ℂ) : pump A₁ u r = ∑ p : ι × ι, contribution A₁ u r p.1 p.2 := by
  rw [← Element.sum_contribution, Fintype.sum_prod_type']

/-- **`C ≥ 1`** (triangle inequality), for `g ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem one_le_cancelIndex {A₁ : Matrix ι ι ℂ} {u r : ι → ℂ}
    (hg : pump A₁ u r ≠ 0) : 1 ≤ cancelIndex A₁ u r := by
  rw [cancelIndex, one_le_div (norm_pos_iff.mpr hg), ← Element.sum_contribution]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)

/-- **`C = 1` iff no cancellation**: every nonzero contribution `Γ_ik` has the phase of `g`
(`g ≠ 0`). -/
@[tmio T, powerlib_foundation] theorem cancelIndex_eq_one_iff {A₁ : Matrix ι ι ℂ}
    {u r : ι → ℂ} (hg : pump A₁ u r ≠ 0) :
    cancelIndex A₁ u r = 1 ↔
      ∀ i k, contribution A₁ u r i k = 0 ∨ arg (contribution A₁ u r i k) = arg (pump A₁ u r) := by
  rw [cancelIndex, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hg), ← Fintype.sum_prod_type',
    pump_eq_sum_pairs]
  rw [eq_comm, norm_sum_eq_sum_norm_iff]
  constructor
  · intro h i k
    exact h (i, k) (Finset.mem_univ _)
  · intro h p _
    exact h p.1 p.2

/-- **One modulated element gives `C = 1`.** If `(A₁)_{i₀k₀}` is the only nonzero entry and
`g ≠ 0`, then `g = Γ_{i₀k₀}` and `C = 1`. -/
@[tmio T, powerlib_foundation] theorem cancelIndex_single {A₁ : Matrix ι ι ℂ} {i₀ k₀ : ι}
    (hA : ∀ i k, (i, k) ≠ (i₀, k₀) → A₁ i k = 0) {u r : ι → ℂ} (hg : pump A₁ u r ≠ 0) :
    cancelIndex A₁ u r = 1 := by
  have hz : ∀ p : ι × ι, p ≠ (i₀, k₀) → contribution A₁ u r p.1 p.2 = 0 := by
    intro p hp
    simp [contribution, hA p.1 p.2 hp]
  have hg' : pump A₁ u r = contribution A₁ u r i₀ k₀ := by
    rw [pump_eq_sum_pairs, Fintype.sum_eq_single (i₀, k₀) hz]
  rw [cancelIndex_eq_one_iff hg]
  intro i k
  by_cases h : (i, k) = (i₀, k₀)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact Or.inr (by rw [hg'])
  · exact Or.inl (hz (i, k) h)

/-- **Units do not change the contributions.** A real diagonal similarity `T = diag(t)`
(`t_i ≠ 0`: the change of units of the states), `(T A₁ T⁻¹, u T⁻¹, T r)`, leaves every
`Γ_ik` unchanged; `g` and `K` are invariant by `Element.pump_similar` and
`Combination.sumK_similar`, `Combination.diffK_similar` for any real `T`. -/
@[tmio T, powerlib_foundation] theorem contribution_diagonal [DecidableEq ι] {t : ι → ℝ}
    (ht : ∀ i, t i ≠ 0) (A₁ : Matrix ι ι ℂ) (u r : ι → ℂ) (i k : ι) :
    contribution (diagonal (ofReal ∘ t) * A₁ * diagonal (ofReal ∘ t)⁻¹)
        (u ᵥ* diagonal (ofReal ∘ t)⁻¹) (diagonal (ofReal ∘ t) *ᵥ r) i k =
      contribution A₁ u r i k := by
  have hi : (t i : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ht i)
  have hk : (t k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ht k)
  simp only [contribution, diagonal_mul, mul_diagonal, vecMul_diagonal, mulVec_diagonal,
    Function.comp_apply, Pi.inv_apply, star_mul', Complex.star_def, conj_ofReal]
  field_simp

/-- `C` does not depend on the units: it is invariant under a real diagonal similarity. -/
@[tmio T, powerlib_foundation] theorem cancelIndex_diagonal [DecidableEq ι] {t : ι → ℝ}
    (ht : ∀ i, t i ≠ 0) (A₁ : Matrix ι ι ℂ) (u r : ι → ℂ) :
    cancelIndex (diagonal (ofReal ∘ t) * A₁ * diagonal (ofReal ∘ t)⁻¹)
        (u ᵥ* diagonal (ofReal ∘ t)⁻¹) (diagonal (ofReal ∘ t) *ᵥ r) =
      cancelIndex A₁ u r := by
  simp only [cancelIndex, ← Element.sum_contribution, contribution_diagonal ht]

/-- **Mathieu type.** The stiffness pump of `ẍ + 2σẋ + Ω²[1 + εh cos ω_p t] x = 0` modulates
the single off-diagonal element `(ẋ, x)`: `C = 1`, and `K = |g|² = (Ω²h/(2Ω_m))²` is real and
positive (`Element.mathieu_pump`). -/
@[tmio T, powerlib_foundation] theorem mathieu_type {σ Ω Ωm h : ℝ} (hΩm : Ωm ≠ 0) (hΩ : Ω ≠ 0)
    (hh : h ≠ 0) :
    cancelIndex (Element.mathieuA₁ Ω h) (Element.mathieuLeft σ Ωm) (Element.mathieuRight σ Ωm) =
        1 ∧
      sumK (Element.mathieuA₁ Ω h) (Element.mathieuLeft σ Ωm) (Element.mathieuRight σ Ωm)
          (Element.mathieuLeft σ Ωm) (Element.mathieuRight σ Ωm) =
        (((Ω ^ 2 * h / (2 * Ωm)) ^ 2 : ℝ) : ℂ) ∧ 0 < (Ω ^ 2 * h / (2 * Ωm)) ^ 2 := by
  have hg := Element.mathieu_pump σ Ω Ωm h hΩm
  have hΩc : (Ωm : ℂ) ≠ 0 := ofReal_ne_zero.mpr hΩm
  have hg0 : pump (Element.mathieuA₁ Ω h) (Element.mathieuLeft σ Ωm)
      (Element.mathieuRight σ Ωm) ≠ 0 := by
    rw [hg]
    refine mul_ne_zero I_ne_zero (div_ne_zero ?_ (mul_ne_zero two_ne_zero hΩc))
    exact ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hΩ) hh)
  refine ⟨cancelIndex_single (i₀ := 1) (k₀ := 0) ?_ hg0, ?_, by positivity⟩
  · intro i k hik
    fin_cases i <;> fin_cases k <;> simp_all [Element.mathieuA₁]
  · rw [Combination.sumK_self, hg, show ((Ω ^ 2 * h : ℝ) : ℂ) / (2 * (Ωm : ℂ)) =
      ((Ω ^ 2 * h / (2 * Ωm) : ℝ) : ℂ) by push_cast; ring, norm_mul, norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ## Participation share and row share -/

variable [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- Participation share of the states `S` in mode `i`: `Σ_{k∈S} |p_ki| / Σ_k |p_ki|` with
`p_ki = v_ki ψ_ki` (`Modal.ModalBasis.pf`), the "GFM participation" of `metrics.py`. -/
def partShare (mb : Modal.ModalBasis A) (S : Finset ι) (i : ι) : ℝ :=
  (∑ k ∈ S, ‖mb.pf k i‖) / ∑ k, ‖mb.pf k i‖

/-- The column of participation factors of a mode is not zero (`Σ_k p_ki = 1`). -/
@[tmio T, powerlib_foundation] private theorem sum_norm_pf_pos (mb : Modal.ModalBasis A)
    (i : ι) : 0 < ∑ k, ‖mb.pf k i‖ := by
  have h1 : ‖∑ k, mb.pf k i‖ = 1 := by rw [mb.sum_pf_states, norm_one]
  linarith [norm_sum_le Finset.univ fun k => mb.pf k i]

/-- The shares of `S` and `Sᶜ` add to one. -/
@[tmio T, powerlib_foundation] theorem partShare_add_compl (mb : Modal.ModalBasis A)
    (S : Finset ι) (i : ι) : partShare mb S i + partShare mb Sᶜ i = 1 := by
  rw [partShare, partShare, ← add_div, Finset.sum_add_sum_compl,
    div_self (sum_norm_pf_pos mb i).ne']

/-- `0 ≤ share ≤ 1`. -/
@[tmio T, powerlib_foundation] theorem partShare_mem (mb : Modal.ModalBasis A) (S : Finset ι)
    (i : ι) : partShare mb S i ∈ Set.Icc 0 1 := by
  have h := partShare_add_compl mb S i
  have h0 : ∀ T : Finset ι, 0 ≤ partShare mb T i := fun T =>
    div_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _) (sum_norm_pf_pos mb i).le
  exact ⟨h0 S, by linarith [h0 Sᶜ]⟩

/-- The share does not depend on the units (diagonal state scaling, `Modal.ModalBasis.scale_pf`).
-/
@[tmio T, powerlib_foundation] theorem partShare_scale (mb : Modal.ModalBasis A) (t : ι → ℂ)
    (ht : ∀ i, t i ≠ 0) (S : Finset ι) (i : ι) :
    partShare (mb.scale t ht) S i = partShare mb S i := by
  simp only [partShare, mb.scale_pf t ht]

/-- **The modulation sits on the rows that carry it.** If every contribution outside the rows
`S` vanishes (`u_i (A₁)_ik = 0` for `i ∉ S`: the left eigenvector or the modulation is zero
there), then `g` comes from `S` entirely: `rowShare S = 1` (`g ≠ 0`). -/
@[tmio T, powerlib_foundation] theorem rowShare_eq_one {A₁ : Matrix ι ι ℂ} {u r : ι → ℂ}
    {S : Finset ι} (h : ∀ i ∉ S, ∀ k, u i * A₁ i k = 0) (hg : pump A₁ u r ≠ 0) :
    rowShare A₁ u r S = 1 := by
  have hc : rowPart A₁ u r Sᶜ = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun k _ => ?_
    rw [contribution, h i (Finset.mem_compl.mp hi) k, zero_mul]
  have := AnglePump.rowPart_add_compl A₁ u r S
  rw [hc, add_zero] at this
  rw [rowShare, this, div_self hg, one_re]

end powerlib.ParametricResonance.PumpMetrics
