import theorem.Map.NeimarkSackerRate
import theorem.Map.StrongResonance

/-! # A pair of critical multipliers `e^{±iθ}`: the first normal-form coefficient is `nsCoeff`

`theorem/Map/NeimarkSackerHigher.lean` constructs, for a planar polynomial `Pf = μ z + O(|z|²)`
(`|μ| = 1`), a resonant normal form `G(w) = ∑ aₖ w^{k+1} w̄ᵏ` and decides by its radial
coefficients, but did not show that the coefficients are unique, nor that `a₁` is the classical
first coefficient `c₁ = Map.nsCoeff μ g` of `theorem/Map/NeimarkSacker.lean` (checked
numerically there). This module proves both, for every normal form.

* **Quadratic and cubic parts** (`quadPart`, `cubPart`, `ev_homogeneousComponent_two`,
  `ev_homogeneousComponent_three`, `exists_expansion_three`): a polynomial of order two is
  `p₂₀ z² + p₁₁ z z̄ + p₀₂ z̄² + (cubic part) + O(|z|⁴)` with its own coefficients `pⱼₖ` of
  `zʲ z̄ᵏ` (`mono j k`).
* **Homogeneous parts that are small vanish** (`homog_eq_zero`), and a vanishing quadratic form
  has zero coefficients, and so has a vanishing cubic form
  (`quad_coeffs_eq_zero`, `cubic_resonant_eq_zero`: evaluation at `1`, `i`, `1 ± i`).
* **`a₁ = nsCoeff μ g` for every normal form** (`normalForm_coeff_one`): if `U = z + O(|z|²)`
  conjugates `Pf` to `nfPoly a K` (`a₀ = μ`, `K ≥ 1`) up to `O(|z|⁴)` and `μ ≠ 1`, `μ³ ≠ 1`, the
  conjugacy defect is `A₂ + A₃ + O(|z|⁴)` with `A₂` (degree two)
  `= ∑ (gⱼₖ + uⱼₖ (μʲ μ̄ᵏ − μ)) zʲ z̄ᵏ` and `A₃` (degree three) whose resonant coefficient is
  `g₂₁ + 2 μ u₂₀ g₁₁ + μ u₁₁ ḡ₁₁ + μ̄ u₁₁ g₂₀ + 2 μ̄ u₀₂ ḡ₀₂ − a₁` (the bilinear term `quadBil` of
  the quadratic part of `U`); both vanish, which forces the `uⱼₖ` and gives
  `a₁ = g₂₁ + (μ̄ − 2) g₂₀ g₁₁/(μ − 1) + μ |g₁₁|²/(μ − 1) + 2 μ̄ |g₀₂|²/(μ − μ̄²)`. The same
  computation for any cubic normal form `μ w + c w² w̄ + d w̄³` (`cubic_normalForm_coeffs`) gives
  `c = nsCoeff μ g` and, at the resonance `μ⁴ = 1` (`w̄³` resonant), `d = Map.r14Coeff μ g`: the
  coefficients of the cubic `1:4` normal form of `Map.resonance14` are unique.
* **Consequences.** `a₁` is the same for every normal form (`normalForm_coeff_one_unique`); the
  normal form of `exists_normalForm` has `a₁ = nsCoeff μ g` and `ρ₁ = 2 Re(μ̄ nsCoeff μ g)`
  (`exists_normalForm_nsCoeff`), so the every-order theory starts with the classical first
  Lyapunov coefficient; with the rate of `theorem/Map/NeimarkSackerRate.lean`,
  `k ‖Fᵏ x‖² → 1/(2 |ℓ₁|)`, `ℓ₁ = Re(μ̄ nsCoeff μ g) < 0` (`ns_rate_nsCoeff`).
* **The higher coefficients are not unique** (`normalForm_coeff_two_not_unique`): `μ z + μ c z² z̄`
  (`c` not real) is its own normal form and is also conjugated by `z + b z² z̄` (`b` real) to the
  normal form with `a₂ = μ b (c̄ − c) ≠ 0`.

Scope.
* Polynomials in `z, z̄` (`MvPolynomial (Fin 2) ℂ`, evaluated by `Map.NeimarkSackerHigher.ev`);
  the normal forms are those of `theorem/Map/NeimarkSackerHigher.lean` (near-identity `U`,
  `nfPoly a K`), with the conjugacy up to `O(|z|⁴)`.
* Only `a₁` is shown unique; the first negative radial coefficient is unique by its rate
  (`Map.NeimarkSackerRate.radialCoeff_unique_of_neg`). The other radial coefficients are not
  compared (by the one-dimensional theory of the radial map `s ↦ s |ψ(s)|²`, the first nonzero
  `ρ_M` and `ρ_{2M}` are invariant and the others can be changed; not formalized).
* Generic; nothing here describes a physical system (foundation).

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §4.7 (the normal form
`w ↦ μ w + c₁ w² w̄ + O(|w|⁴)` and the formula for `c₁` in the Taylor coefficients); Arnold,
*Geometrical Methods in the Theory of Ordinary Differential Equations*, §23 (the homological
equation; uniqueness of the resonant terms of the lowest order); the open item of
`theorem/Map/NeimarkSackerHigher.lean` (Scope: "the normal-form coefficients are not shown to be
unique … `c₁` of the construction is `Map.nsCoeff μ g`, checked numerically, not formalized").

Results.
* Parts: `mono`, `mono_zero`, `mono_one`, `eq_mono`, `degree_mono`, `quadPart`, `cubPart`,
  `ev_homogeneousComponent_two`, `ev_homogeneousComponent_three`, `exists_expansion_three`.
* Vanishing: `homog_eq_zero`, `quad_coeffs_eq_zero`, `cubic_resonant_eq_zero`.
* The coefficient: `coeff_sub_C_mul_X`, `ordGE_nfPoly_rest`, `quadBil`, `isBigO_quadBil`,
  **`cubic_normalForm_coeffs`**, **`normalForm_coeff_one`**, **`normalForm_coeff_one_unique`**,
  **`exists_normalForm_nsCoeff`**, **`ns_rate_nsCoeff`**.
* Non-uniqueness: `twoCoeff`, **`normalForm_coeff_two_not_unique`**.

Corrections.
The normal-form coefficients are not unique beyond `a₁` (`normalForm_coeff_two_not_unique`);
what is unique is `a₁ = nsCoeff μ g` and, when negative, the first nonvanishing radial
coefficient.

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Filter Topology Asymptotics ComplexConjugate MvPolynomial

namespace powerlib.Map.NeimarkSackerFirstCoeff

open Map.NeimarkSackerHigher

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ## Quadratic and cubic parts of a polynomial in `z, z̄` -/

section Parts

/-- The exponent of the monomial `zʲ z̄ᵏ`. -/
def mono (j k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 j + Finsupp.single 1 k

@[simp, tmio T, powerlib_foundation] theorem mono_zero (j k : ℕ) : mono j k 0 = j := by
  simp [mono]

@[simp, tmio T, powerlib_foundation] theorem mono_one (j k : ℕ) : mono j k 1 = k := by
  simp [mono]

@[tmio T, powerlib_foundation] theorem eq_mono (s : Fin 2 →₀ ℕ) : s = mono (s 0) (s 1) := by
  ext i; fin_cases i <;> simp

@[tmio T, powerlib_foundation] theorem degree_mono (j k : ℕ) : (mono j k).degree = j + k := by
  rw [degree_fin_two, mono_zero, mono_one]

/-- The quadratic part `p₂₀ z² + p₁₁ z z̄ + p₀₂ z̄²` of `P`. -/
def quadPart (P : MvPolynomial (Fin 2) ℂ) (z : ℂ) : ℂ :=
  P.coeff (mono 2 0) * z ^ 2 + P.coeff (mono 1 1) * z * conj z + P.coeff (mono 0 2) * conj z ^ 2

/-- The cubic part `p₃₀ z³ + p₂₁ z² z̄ + p₁₂ z z̄² + p₀₃ z̄³` of `P`. -/
def cubPart (P : MvPolynomial (Fin 2) ℂ) (z : ℂ) : ℂ :=
  P.coeff (mono 3 0) * z ^ 3 + P.coeff (mono 2 1) * z ^ 2 * conj z +
    P.coeff (mono 1 2) * z * conj z ^ 2 + P.coeff (mono 0 3) * conj z ^ 3

/-- The homogeneous component of degree two is the quadratic part. -/
@[tmio T, powerlib_foundation] theorem ev_homogeneousComponent_two (P : MvPolynomial (Fin 2) ℂ)
    (z : ℂ) : ev (homogeneousComponent 2 P) z = quadPart P z := by
  classical
  set T : Finset (Fin 2 →₀ ℕ) := {mono 2 0, mono 1 1, mono 0 2} with hT
  have hsub : (homogeneousComponent 2 P).support ⊆ T := by
    intro s hs
    have hd := degree_of_mem_support_homogeneousComponent hs
    rw [degree_fin_two] at hd
    rw [eq_mono s]
    have : (s 0 = 2 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 1) ∨ (s 0 = 0 ∧ s 1 = 2) := by omega
    rcases this with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [hT, h0, h1]
  rw [ev_eq_sum, Finset.sum_subset hsub fun s _ hs => by
    rw [notMem_support_iff.mp hs, zero_mul]]
  have h1 : mono 2 0 ∉ ({mono 1 1, mono 0 2} : Finset (Fin 2 →₀ ℕ)) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> have := congrArg (fun s => s 0) h <;> simp at this
  have h2 : mono 1 1 ∉ ({mono 0 2} : Finset (Fin 2 →₀ ℕ)) := by
    intro h
    simp only [Finset.mem_singleton] at h
    have := congrArg (fun s => s 0) h; simp at this
  rw [hT, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp only [coeff_homogeneousComponent, degree_mono, mono_zero, mono_one, quadPart]
  norm_num
  ring

/-- The homogeneous component of degree three is the cubic part. -/
@[tmio T, powerlib_foundation] theorem ev_homogeneousComponent_three
    (P : MvPolynomial (Fin 2) ℂ) (z : ℂ) : ev (homogeneousComponent 3 P) z = cubPart P z := by
  classical
  set T : Finset (Fin 2 →₀ ℕ) := {mono 3 0, mono 2 1, mono 1 2, mono 0 3} with hT
  have hsub : (homogeneousComponent 3 P).support ⊆ T := by
    intro s hs
    have hd := degree_of_mem_support_homogeneousComponent hs
    rw [degree_fin_two] at hd
    rw [eq_mono s]
    have : (s 0 = 3 ∧ s 1 = 0) ∨ (s 0 = 2 ∧ s 1 = 1) ∨ (s 0 = 1 ∧ s 1 = 2) ∨
        (s 0 = 0 ∧ s 1 = 3) := by omega
    rcases this with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [hT, h0, h1]
  rw [ev_eq_sum, Finset.sum_subset hsub fun s _ hs => by
    rw [notMem_support_iff.mp hs, zero_mul]]
  have h1 : mono 3 0 ∉ ({mono 2 1, mono 1 2, mono 0 3} : Finset (Fin 2 →₀ ℕ)) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> have := congrArg (fun s => s 0) h <;> simp at this
  have h2 : mono 2 1 ∉ ({mono 1 2, mono 0 3} : Finset (Fin 2 →₀ ℕ)) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> have := congrArg (fun s => s 0) h <;> simp at this
  have h3 : mono 1 2 ∉ ({mono 0 3} : Finset (Fin 2 →₀ ℕ)) := by
    intro h
    simp only [Finset.mem_singleton] at h
    have := congrArg (fun s => s 0) h; simp at this
  rw [hT, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  simp only [coeff_homogeneousComponent, degree_mono, mono_zero, mono_one, cubPart]
  norm_num
  ring

/-- **A polynomial of order two, to third order.** `Y = Y₂ + Y₃ + R` with `ev Y₂` the quadratic
part, `ev Y₃` the cubic part (`Y₂, Y₃` of orders two and three) and `R` of order four. -/
@[tmio T, powerlib_foundation] theorem exists_expansion_three {Y : MvPolynomial (Fin 2) ℂ}
    (hY : OrdGE 2 Y) :
    ∃ Y₂ Y₃ R : MvPolynomial (Fin 2) ℂ, OrdGE 2 Y₂ ∧ OrdGE 3 Y₃ ∧ OrdGE 4 R ∧
      Y = Y₂ + Y₃ + R ∧ (∀ z, ev Y₂ z = quadPart Y z) ∧ ∀ z, ev Y₃ z = cubPart Y z := by
  refine ⟨homogeneousComponent 2 Y, homogeneousComponent 3 (Y - homogeneousComponent 2 Y),
    (Y - homogeneousComponent 2 Y) - homogeneousComponent 3 (Y - homogeneousComponent 2 Y),
    ordGE_homogeneousComponent 2 Y, ordGE_homogeneousComponent 3 _,
    hY.sub_homogeneousComponent.sub_homogeneousComponent, by ring,
    ev_homogeneousComponent_two Y, fun z => ?_⟩
  rw [ev_homogeneousComponent_three]
  simp only [cubPart, coeff_sub, coeff_homogeneousComponent, degree_mono]
  norm_num

end Parts

/-! ## Homogeneous functions that are small vanish -/

section Homogeneous

/-- **Homogeneous parts of degrees two and three that are `O(|z|⁴)` vanish.** If `A₂, A₃` are
homogeneous of degrees `2, 3` under real scaling and `A₂ + A₃ = O(|z|⁴)`, both vanish:
`A₂(z) + t A₃(z) = t⁻² (A₂ + A₃)(t z) = O(t²)`. -/
@[tmio T, powerlib_foundation] theorem homog_eq_zero {A₂ A₃ : ℂ → ℂ}
    (h2 : ∀ (t : ℝ) (z : ℂ), A₂ ((t : ℂ) * z) = (t : ℂ) ^ 2 * A₂ z)
    (h3 : ∀ (t : ℝ) (z : ℂ), A₃ ((t : ℂ) * z) = (t : ℂ) ^ 3 * A₃ z)
    (hO : (fun z => A₂ z + A₃ z) =O[𝓝 0] fun z => ‖z‖ ^ 4) (z : ℂ) : A₂ z = 0 ∧ A₃ z = 0 := by
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hC
  have hε : 0 < min r 1 / (‖z‖ + 1) := by positivity
  -- `‖t² A₂ + t³ A₃‖ ≤ |C| t⁴ ‖z‖⁴` for small `t > 0`
  have hb : ∀ t : ℝ, 0 < t → t < min r 1 / (‖z‖ + 1) →
      ‖(t : ℂ) ^ 2 * A₂ z + (t : ℂ) ^ 3 * A₃ z‖ ≤ |C| * (t ^ 4 * ‖z‖ ^ 4) := by
    intro t ht0 ht1
    have htz : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have hsmall : t * ‖z‖ < r := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖z‖ + 1)).mp ht1
      have hm := min_le_left r 1
      nlinarith [norm_nonneg z]
    have := hball (show dist ((t : ℂ) * z) 0 < r by rw [dist_zero_right, htz]; exact hsmall)
    rw [h2, h3, norm_pow, norm_norm, htz] at this
    calc _ ≤ C * (t * ‖z‖) ^ 4 := this
      _ ≤ |C| * (t * ‖z‖) ^ 4 := by gcongr; exact le_abs_self C
      _ = |C| * (t ^ 4 * ‖z‖ ^ 4) := by ring
  have hlim : Tendsto (fun t : ℝ => t * (|C| * ‖z‖ ^ 4 + ‖A₃ z‖)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t * (|C| * ‖z‖ ^ 4 + ‖A₃ z‖)) (𝓝 0)
        (𝓝 (0 * (|C| * ‖z‖ ^ 4 + ‖A₃ z‖))) := tendsto_id.mul_const _
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hA2 : A₂ z = 0 := by
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖A₂ z‖ ≤ t * (|C| * ‖z‖ ^ 4 + ‖A₃ z‖) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hε one_pos)] with t ht
      obtain ⟨ht0, ht1⟩ := ht
      have hb' := hb t ht0 (lt_of_lt_of_le ht1 (min_le_left _ _))
      have ht1' : t < 1 := lt_of_lt_of_le ht1 (min_le_right _ _)
      have e : (t : ℂ) ^ 2 * A₂ z = ((t : ℂ) ^ 2 * A₂ z + (t : ℂ) ^ 3 * A₃ z) -
          (t : ℂ) ^ 3 * A₃ z := by ring
      have h1 : t ^ 2 * ‖A₂ z‖ ≤ |C| * (t ^ 4 * ‖z‖ ^ 4) + t ^ 3 * ‖A₃ z‖ := by
        have := congrArg norm e
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le] at this
        rw [this]
        refine (norm_sub_le _ _).trans (add_le_add hb' ?_)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have h2' : |C| * (t ^ 4 * ‖z‖ ^ 4) + t ^ 3 * ‖A₃ z‖ ≤
          t ^ 2 * (t * (|C| * ‖z‖ ^ 4 + ‖A₃ z‖)) := by
        have : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht0.le ht1'.le (by norm_num)
        have h' := mul_le_mul_of_nonneg_left this
          (mul_nonneg (abs_nonneg C) (pow_nonneg (norm_nonneg z) 4))
        nlinarith [h']
      exact le_of_mul_le_mul_left (h1.trans h2') (by positivity)
    exact norm_le_zero_iff.mp (ge_of_tendsto hlim hev)
  refine ⟨hA2, ?_⟩
  have hlim' : Tendsto (fun t : ℝ => t * (|C| * ‖z‖ ^ 4)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t * (|C| * ‖z‖ ^ 4)) (𝓝 0) (𝓝 (0 * (|C| * ‖z‖ ^ 4))) :=
      tendsto_id.mul_const _
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖A₃ z‖ ≤ t * (|C| * ‖z‖ ^ 4) := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have hb' := hb t ht0 ht1
    rw [hA2, mul_zero, zero_add, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht0.le] at hb'
    have : t ^ 3 * ‖A₃ z‖ ≤ t ^ 3 * (t * (|C| * ‖z‖ ^ 4)) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  exact norm_le_zero_iff.mp (ge_of_tendsto hlim' hev)

/-- A quadratic form in `z, z̄` that vanishes identically has zero coefficients (evaluate at
`1`, `i`, `1 + i`). -/
@[tmio T, powerlib_foundation] theorem quad_coeffs_eq_zero {c₀ c₁ c₂ : ℂ}
    (h : ∀ z : ℂ, c₀ * z ^ 2 + c₁ * z * conj z + c₂ * conj z ^ 2 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have h1 := h 1
  have h2 := h Complex.I
  have h3 := h (1 + Complex.I)
  simp only [map_one, Complex.conj_I, map_add] at h1 h2 h3
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (1 / 4 + Complex.I / 4) * h1 + (-1 / 4 + Complex.I / 4) * h2 +
      (-Complex.I / 4) * h3 + (3 * c₀ / 4 - c₁ / 4 - c₂ / 4) * hI
  · linear_combination (1 / 2) * h1 + (1 / 2) * h2 + (-c₀ / 2 + c₁ / 2 - c₂ / 2) * hI
  · linear_combination (1 / 4 - Complex.I / 4) * h1 + (-1 / 4 - Complex.I / 4) * h2 +
      (Complex.I / 4) * h3 + (-c₀ / 4 - c₁ / 4 + 3 * c₂ / 4) * hI

/-- A cubic form in `z, z̄` that vanishes identically has zero coefficients, in particular the
resonant coefficient `c₂₁` (evaluate at `1`, `i`, `1 + i`, `1 − i`). -/
@[tmio T, powerlib_foundation] theorem cubic_resonant_eq_zero {c₀ c₁ c₂ c₃ : ℂ}
    (h : ∀ z : ℂ, c₀ * z ^ 3 + c₁ * z ^ 2 * conj z + c₂ * z * conj z ^ 2 + c₃ * conj z ^ 3 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have h1 := h 1
  have h2 := h Complex.I
  have h3 := h (1 + Complex.I)
  have h4 := h (1 - Complex.I)
  simp only [map_one, Complex.conj_I, map_add, map_sub] at h1 h2 h3 h4
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (1 / 4) * h1 + (Complex.I / 4) * h2 + (-1 / 16 - Complex.I / 16) * h3 +
      (-1 / 16 + Complex.I / 16) * h4 + (-Complex.I ^ 2 * c₀ / 8 + Complex.I ^ 2 * c₁ / 8 -
        Complex.I ^ 2 * c₂ / 8 + Complex.I ^ 2 * c₃ / 8 + 7 * c₀ / 8 - c₁ / 8 - c₂ / 8 -
        c₃ / 8) * hI
  · linear_combination (1 / 4) * h1 + (-Complex.I / 4) * h2 + (1 / 16 - Complex.I / 16) * h3 +
      (1 / 16 + Complex.I / 16) * h4 + (3 * Complex.I ^ 2 * c₀ / 8 - 3 * Complex.I ^ 2 * c₁ / 8 +
        3 * Complex.I ^ 2 * c₂ / 8 - 3 * Complex.I ^ 2 * c₃ / 8 - 3 * c₀ / 8 + 5 * c₁ / 8 -
        3 * c₂ / 8 - 3 * c₃ / 8) * hI
  · linear_combination (1 / 4) * h1 + (Complex.I / 4) * h2 + (1 / 16 + Complex.I / 16) * h3 +
      (1 / 16 - Complex.I / 16) * h4 + (-3 * Complex.I ^ 2 * c₀ / 8 + 3 * Complex.I ^ 2 * c₁ / 8 -
        3 * Complex.I ^ 2 * c₂ / 8 + 3 * Complex.I ^ 2 * c₃ / 8 - 3 * c₀ / 8 - 3 * c₁ / 8 +
        5 * c₂ / 8 - 3 * c₃ / 8) * hI
  · linear_combination (1 / 4) * h1 + (-Complex.I / 4) * h2 + (-1 / 16 + Complex.I / 16) * h3 +
      (-1 / 16 - Complex.I / 16) * h4 + (Complex.I ^ 2 * c₀ / 8 - Complex.I ^ 2 * c₁ / 8 +
        Complex.I ^ 2 * c₂ / 8 - Complex.I ^ 2 * c₃ / 8 - c₀ / 8 - c₁ / 8 - c₂ / 8 +
        7 * c₃ / 8) * hI

end Homogeneous

/-! ## The first coefficient of every normal form -/

section FirstCoeff

/-- A monomial `zʲ z̄ᵏ` of degree at least two is not in `μ z`. -/
@[tmio T, powerlib_foundation] theorem coeff_sub_C_mul_X {P : MvPolynomial (Fin 2) ℂ} (μ : ℂ)
    {j k : ℕ} (h : 2 ≤ j + k) : (P - C μ * X 0).coeff (mono j k) = P.coeff (mono j k) := by
  classical
  have hne : Finsupp.single (0 : Fin 2) 1 ≠ mono j k := by
    intro he
    have := congrArg Finsupp.degree he
    rw [Finsupp.degree_single, degree_mono] at this
    omega
  rw [coeff_sub, coeff_C_mul, coeff_X, ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero,
    sub_zero]

/-- The normal form without its linear and cubic terms has order four. -/
@[tmio T, powerlib_foundation] theorem ordGE_nfPoly_rest (a : ℕ → ℂ) {K : ℕ} (hK : 1 ≤ K) :
    OrdGE 4 (nfPoly a K - C (a 0) * X 0 - monomial (resMono 1) (a 1)) := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have e : nfPoly a (K' + 1) - C (a 0) * X 0 - monomial (resMono 1) (a 1) =
      ∑ k ∈ Finset.range K', monomial (resMono (k + 2)) (a (k + 2)) := by
    rw [nfPoly, Finset.sum_range_succ', Finset.sum_range_succ', C_mul_X_eq_monomial]
    have : resMono 0 = Finsupp.single 0 1 := by simp [resMono]
    rw [this]; abel
  rw [e]
  refine ordGE_sum _ _ fun k _ => ordGE_monomial _ ?_
  rw [degree_resMono]; omega

/-- The bilinear term `B(a, b)` of the quadratic form `Q(y) = q₂₀ y² + q₁₁ y ȳ + q₀₂ ȳ²`:
`Q(a + b) = Q(a) + B(a, b) + Q(b)`. -/
def quadBil (q₂₀ q₁₁ q₀₂ a b : ℂ) : ℂ :=
  2 * q₂₀ * a * b + q₁₁ * (a * conj b + b * conj a) + 2 * q₀₂ * conj a * conj b

@[tmio T, powerlib_foundation] theorem isBigO_quadBil {Z : Type*} {l : Filter Z}
    (q₂₀ q₁₁ q₀₂ : ℂ) {α β : Z → ℂ} {g₁ g₂ : Z → ℝ} (hα : α =O[l] g₁) (hβ : β =O[l] g₂) :
    (fun z => quadBil q₂₀ q₁₁ q₀₂ (α z) (β z)) =O[l] fun z => g₁ z * g₂ z := by
  have hc : ∀ {γ : Z → ℂ} {g : Z → ℝ}, γ =O[l] g → (fun z => conj (γ z)) =O[l] g := fun h =>
    (IsBigO.of_bound 1 (Eventually.of_forall fun z => by rw [Complex.norm_conj, one_mul])).trans h
  have h1 := ((hα.mul hβ).const_mul_left (2 * q₂₀)).congr_left fun z => (mul_assoc _ _ _).symm
  have h2 := (((hα.mul (hc hβ)).add ((hβ.mul (hc hα)).congr_right fun z => mul_comm _ _))
    ).const_mul_left q₁₁
  have h3 := ((((hc hα).mul (hc hβ))).const_mul_left (2 * q₀₂)).congr_left
    fun z => (mul_assoc _ _ _).symm
  refine ((h1.add h2).add h3).congr_left fun z => ?_
  simp only [quadBil]

/-- **The cubic coefficients of every cubic normal form.** Let `|μ| = 1`, `μ ≠ 1`, `μ³ ≠ 1`,
`Pf = μ z + O(|z|²)` a polynomial in `z, z̄` with coefficients `gⱼₖ` of `zʲ z̄ᵏ`, and let `U`
(`U − z` of order two) conjugate `Pf` to `w ↦ μ w + c w² w̄ + d w̄³` up to `O(|z|⁴)`. Then
`c = Map.nsCoeff μ g = g₂₁ + (μ̄ − 2) g₂₀ g₁₁/(μ − 1) + μ |g₁₁|²/(μ − 1) + 2 μ̄ |g₀₂|²/(μ − μ̄²)`
and, at `μ⁴ = 1` (where `w̄³` is resonant), `d = Map.r14Coeff μ g`
`= g₀₃ − μ̄ g₁₁ g₀₂/(μ μ̄ − μ) − 2 μ̄ g₀₂ ḡ₂₀/(μ̄² − μ)`: the quadratic terms of `U` are forced
(`u_{jk} (μʲ μ̄ᵏ − μ) = −g_{jk}`, the degree-two part of the conjugacy), and the coefficients of
`z² z̄` and `z̄³` of the degree-three part give `c` and `d` (the cubic term `u₀₃ z̄³` of `U`
contributes `u₀₃ (μ̄³ − μ)`, which vanishes at `μ⁴ = 1`). -/
@[tmio T, powerlib_foundation] theorem cubic_normalForm_coeffs {μ : ℂ} (hμ : ‖μ‖ = 1)
    (h1 : μ ≠ 1) (h3 : μ ^ 3 ≠ 1) {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - C μ * X 0))
    {U : MvPolynomial (Fin 2) ℂ} (hU : OrdGE 2 (U - X 0)) {c d : ℂ}
    (hconj : (fun z => ev U (ev Pf z) - (μ * ev U z + c * ev U z ^ 2 * conj (ev U z) +
      d * conj (ev U z) ^ 3)) =O[𝓝 0] fun z => ‖z‖ ^ 4) :
    c = Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) ∧
      (μ ^ 4 = 1 → d = Map.r14Coeff μ (fun j k => Pf.coeff (mono j k))) := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  -- the expansions of `Pf` and `U`
  obtain ⟨P₂, P₃, RP, hP₂, hP₃, hRP, hPe, hP₂e, hP₃e⟩ := exists_expansion_three hPf
  have hU' : OrdGE 2 (U - C 1 * X 0) := by rwa [map_one, one_mul]
  obtain ⟨U₂, U₃, RU, hU₂, hU₃, hRU, hUe, hU₂e, hU₃e⟩ := exists_expansion_three hU'
  set p : ℕ → ℕ → ℂ := fun j k => Pf.coeff (mono j k) with hp
  set u : ℕ → ℕ → ℂ := fun j k => U.coeff (mono j k) with hu
  have hP₂f : ∀ z, ev P₂ z = p 2 0 * z ^ 2 + p 1 1 * z * conj z + p 0 2 * conj z ^ 2 := by
    intro z
    rw [hP₂e, quadPart, coeff_sub_C_mul_X μ (by norm_num), coeff_sub_C_mul_X μ (by norm_num),
      coeff_sub_C_mul_X μ (by norm_num)]
  have hP₃f : ∀ z, ev P₃ z = p 3 0 * z ^ 3 + p 2 1 * z ^ 2 * conj z +
      p 1 2 * z * conj z ^ 2 + p 0 3 * conj z ^ 3 := by
    intro z
    rw [hP₃e, cubPart, coeff_sub_C_mul_X μ (by norm_num), coeff_sub_C_mul_X μ (by norm_num),
      coeff_sub_C_mul_X μ (by norm_num), coeff_sub_C_mul_X μ (by norm_num)]
  have hU₂f : ∀ z, ev U₂ z = u 2 0 * z ^ 2 + u 1 1 * z * conj z + u 0 2 * conj z ^ 2 := by
    intro z
    rw [hU₂e, quadPart, coeff_sub_C_mul_X 1 (by norm_num), coeff_sub_C_mul_X 1 (by norm_num),
      coeff_sub_C_mul_X 1 (by norm_num)]
  have hU₃f : ∀ z, ev U₃ z = u 3 0 * z ^ 3 + u 2 1 * z ^ 2 * conj z +
      u 1 2 * z * conj z ^ 2 + u 0 3 * conj z ^ 3 := by
    intro z
    rw [hU₃e, cubPart, coeff_sub_C_mul_X 1 (by norm_num), coeff_sub_C_mul_X 1 (by norm_num),
      coeff_sub_C_mul_X 1 (by norm_num), coeff_sub_C_mul_X 1 (by norm_num)]
  have hf : ∀ z, ev Pf z = μ * z + ev P₂ z + ev P₃ z + ev RP z := by
    intro z
    have := congrArg (fun P => ev P z) hPe
    simp only [ev_sub, ev_mul, ev_C, ev_X0, ev_add] at this
    linear_combination this
  have hw : ∀ z, ev U z = z + ev U₂ z + ev U₃ z + ev RU z := by
    intro z
    have := congrArg (fun P => ev P z) hUe
    simp only [ev_sub, ev_mul, ev_C, ev_X0, ev_add, one_mul] at this
    linear_combination this
  -- sizes
  have hz : (fun z : ℂ => z) =O[𝓝 0] fun z => ‖z‖ := (isBigO_refl _ _).norm_right
  have hz0 : Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0) := tendsto_id
  have hPf1 : OrdGE 1 Pf := by
    have := ((ordGE_X 0).C_mul μ).add (hPf.mono one_le_two)
    rwa [add_sub_cancel] at this
  have hU1 : OrdGE 1 U := by
    have := (ordGE_X 0).add (hU.mono one_le_two)
    rwa [add_sub_cancel] at this
  have hfO : (fun z => ev Pf z) =O[𝓝 0] fun z => ‖z‖ :=
    (isBigO_ev hPf1 hz hz0).congr_right fun z => pow_one _
  have hf0 : Tendsto (fun z => ev Pf z) (𝓝 0) (𝓝 0) := tendsto_ev hPf1 hz0
  have hμzO : (fun z : ℂ => μ * z) =O[𝓝 0] fun z => ‖z‖ := hz.const_mul_left μ
  have hμz0 : Tendsto (fun z : ℂ => μ * z) (𝓝 0) (𝓝 0) := by simpa using hz0.const_mul μ
  have hδ : (fun z => ev Pf z - μ * z) =O[𝓝 0] fun z => ‖z‖ ^ 2 :=
    (isBigO_ev hPf hz hz0).congr_left fun z => by simp
  have hδ0 : Tendsto (fun z => ev Pf z - μ * z) (𝓝 0) (𝓝 0) := by
    simpa using hf0.sub hμz0
  have hwO : (fun z => ev U z) =O[𝓝 0] fun z => ‖z‖ :=
    (isBigO_ev hU1 hz hz0).congr_right fun z => pow_one _
  have hw0 : Tendsto (fun z => ev U z) (𝓝 0) (𝓝 0) := tendsto_ev hU1 hz0
  have hwz : (fun z => ev U z - z) =O[𝓝 0] fun z => ‖z‖ ^ 2 :=
    (isBigO_ev hU hz hz0).congr_left fun z => by simp
  have hpow : ∀ i j : ℕ, i ≤ j → (fun z : ℂ => ‖z‖ ^ j) =O[𝓝 0] fun z => ‖z‖ ^ i :=
    fun i j hij => Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero hij
  -- the error terms
  have e1 : (fun z => ev RU (ev Pf z)) =O[𝓝 0] fun z => ‖z‖ ^ 4 := isBigO_ev hRU hfO hf0
  have e2 : (fun z => ev U₃ (ev Pf z) - ev U₃ (μ * z)) =O[𝓝 0] fun z => ‖z‖ ^ 4 := by
    have := isBigO_ev_sub_pow hU₃ (by norm_num) hfO hμzO hf0 hμz0 hδ
    rwa [show 3 - 1 + 2 = 4 by norm_num] at this
  have hP3R : (fun z => ev Pf z - μ * z - ev P₂ z) =O[𝓝 0] fun z => ‖z‖ ^ 3 := by
    refine (isBigO_ev (hP₃.add (hRP.mono (by norm_num))) hz hz0).congr_left fun z => ?_
    rw [ev_add, hf]; ring
  have e3 : (fun z => quadBil (u 2 0) (u 1 1) (u 0 2) (μ * z) (ev Pf z - μ * z - ev P₂ z) +
      ev U₂ (ev Pf z - μ * z)) =O[𝓝 0] fun z => ‖z‖ ^ 4 := by
    have h1 := (isBigO_quadBil (u 2 0) (u 1 1) (u 0 2) hμzO hP3R).congr_right
      fun z => (pow_succ' _ 3).symm
    have h2 := isBigO_ev hU₂ hδ hδ0
    exact h1.add (h2.congr_right fun z => by rw [← pow_mul])
  have e4 : (fun z => ev (monomial (mono 0 3) d) (ev U z) -
      ev (monomial (mono 0 3) d) z) =O[𝓝 0] fun z => ‖z‖ ^ 4 := by
    have := isBigO_ev_sub_pow
      (ordGE_monomial (s := mono 0 3) (m := 3) d (by rw [degree_mono]))
      (by norm_num) hwO hz hw0 hz0 hwz
    rwa [show 3 - 1 + 2 = 4 by norm_num] at this
  have e5 : (fun z => ev (monomial (mono 2 1) c) (ev U z) -
      ev (monomial (mono 2 1) c) z) =O[𝓝 0] fun z => ‖z‖ ^ 4 := by
    have := isBigO_ev_sub_pow
      (ordGE_monomial (s := mono 2 1) (m := 3) c (by rw [degree_mono]))
      (by norm_num) hwO hz hw0 hz0 hwz
    rwa [show 3 - 1 + 2 = 4 by norm_num] at this
  have e6 : (fun z => μ * ev RU z) =O[𝓝 0] fun z => ‖z‖ ^ 4 :=
    (isBigO_ev hRU hz hz0).const_mul_left μ
  have e7 : (fun z => ev RP z) =O[𝓝 0] fun z => ‖z‖ ^ 4 := isBigO_ev hRP hz hz0
  -- the homogeneous parts of degrees two and three
  set A₂ : ℂ → ℂ := fun z => (p 2 0 + u 2 0 * (μ ^ 2 - μ)) * z ^ 2 +
    (p 1 1 + u 1 1 * (μ * conj μ - μ)) * z * conj z +
    (p 0 2 + u 0 2 * (conj μ ^ 2 - μ)) * conj z ^ 2 with hA₂
  set A₃ : ℂ → ℂ := fun z =>
    (p 3 0 + 2 * u 2 0 * μ * p 2 0 + u 1 1 * μ * conj (p 0 2) + u 3 0 * (μ ^ 3 - μ)) * z ^ 3 +
    (p 2 1 + 2 * u 2 0 * μ * p 1 1 + u 1 1 * μ * conj (p 1 1) + u 1 1 * conj μ * p 2 0 +
      2 * u 0 2 * conj μ * conj (p 0 2) + u 2 1 * (μ ^ 2 * conj μ - μ) - c) * z ^ 2 * conj z +
    (p 1 2 + 2 * u 2 0 * μ * p 0 2 + u 1 1 * μ * conj (p 2 0) + u 1 1 * conj μ * p 1 1 +
      2 * u 0 2 * conj μ * conj (p 1 1) + u 1 2 * (μ * conj μ ^ 2 - μ)) * z * conj z ^ 2 +
    (p 0 3 + u 1 1 * conj μ * p 0 2 + 2 * u 0 2 * conj μ * conj (p 2 0) +
      u 0 3 * (conj μ ^ 3 - μ) - d) * conj z ^ 3 with hA₃
  have hsplit : ∀ z, ev U (ev Pf z) - (μ * ev U z + c * ev U z ^ 2 * conj (ev U z) +
      d * conj (ev U z) ^ 3) = A₂ z + A₃ z +
      (ev RP z + (quadBil (u 2 0) (u 1 1) (u 0 2) (μ * z) (ev Pf z - μ * z - ev P₂ z) +
        ev U₂ (ev Pf z - μ * z)) + (ev U₃ (ev Pf z) - ev U₃ (μ * z)) + ev RU (ev Pf z) -
        μ * ev RU z - (ev (monomial (mono 2 1) c) (ev U z) - ev (monomial (mono 2 1) c) z) -
        (ev (monomial (mono 0 3) d) (ev U z) - ev (monomial (mono 0 3) d) z)) := by
    intro z
    have hG : μ * ev U z + c * ev U z ^ 2 * conj (ev U z) + d * conj (ev U z) ^ 3 =
        μ * ev U z + ev (monomial (mono 2 1) c) (ev U z) +
          ev (monomial (mono 0 3) d) (ev U z) := by
      simp only [ev_monomial, mono_zero, mono_one]; ring
    have hq : ∀ y δ : ℂ, ev U₂ (y + δ) = ev U₂ y + quadBil (u 2 0) (u 1 1) (u 0 2) y δ +
        ev U₂ δ := fun y δ => by
      rw [hU₂f, hU₂f, hU₂f, quadBil, map_add]; ring
    have hq' := hq (μ * z) (ev Pf z - μ * z)
    rw [add_sub_cancel] at hq'
    have hqb : quadBil (u 2 0) (u 1 1) (u 0 2) (μ * z) (ev Pf z - μ * z) =
        quadBil (u 2 0) (u 1 1) (u 0 2) (μ * z) (ev Pf z - μ * z - ev P₂ z) +
          quadBil (u 2 0) (u 1 1) (u 0 2) (μ * z) (ev P₂ z) := by
      simp only [quadBil, map_sub]; ring
    have hmono : ev (monomial (mono 2 1) c) z = c * (z ^ 2 * conj z) := by
      rw [ev_monomial, mono_zero, mono_one, pow_one]
    have hmono' : ev (monomial (mono 0 3) d) z = d * conj z ^ 3 := by
      rw [ev_monomial, mono_zero, mono_one, pow_zero, one_mul]
    have hA₂' : A₂ z = ev P₂ z + ev U₂ (μ * z) - μ * ev U₂ z := by
      rw [hP₂f, hU₂f, hU₂f]; simp only [hA₂, map_mul]; ring
    have hcP : conj (ev P₂ z) = conj (p 2 0) * conj z ^ 2 + conj (p 1 1) * conj z * z +
        conj (p 0 2) * z ^ 2 := by
      rw [hP₂f]; simp only [map_add, map_mul, map_pow, Complex.conj_conj]
    have hA₃' : A₃ z = ev P₃ z + quadBil (u 2 0) (u 1 1) (u 0 2) (μ * z) (ev P₂ z) +
        ev U₃ (μ * z) - μ * ev U₃ z - c * (z ^ 2 * conj z) - d * conj z ^ 3 := by
      rw [quadBil, hcP, hP₃f, hU₃f, hU₃f, hP₂f, map_mul]
      simp only [hA₃]
      ring
    rw [hA₂', hA₃', hw (ev Pf z), hG]
    linear_combination hq' + hqb + hf z - μ * hw z - hmono - hmono'
  have hO : (fun z => A₂ z + A₃ z) =O[𝓝 0] fun z => ‖z‖ ^ 4 := by
    have hE := (((((e7.add e3).add e2).add e1).sub e6).sub e5).sub e4
    refine (hconj.sub hE).congr_left fun z => ?_
    rw [hsplit z]; ring
  have hh : ∀ z, A₂ z = 0 ∧ A₃ z = 0 := homog_eq_zero
    (fun t z => by simp only [hA₂, map_mul, Complex.conj_ofReal]; ring)
    (fun t z => by simp only [hA₃, map_mul, Complex.conj_ofReal]; ring) hO
  obtain ⟨d20, d11, d02⟩ := quad_coeffs_eq_zero fun z => (hh z).1
  obtain ⟨-, e21, -, e03⟩ := cubic_resonant_eq_zero fun z => (hh z).2
  -- solve for the quadratic coefficients of `U`
  have hm1 : μ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hμμ : μ ^ 2 - μ ≠ 0 := by
    rw [show μ ^ 2 - μ = μ * (μ - 1) by ring]; exact mul_ne_zero hμ0 hm1
  have hμ3 : μ - conj μ ^ 2 ≠ 0 := by
    intro h
    apply h3
    have : μ = conj μ ^ 2 := sub_eq_zero.mp h
    calc μ ^ 3 = μ * μ * μ := by ring
      _ = μ * μ * conj μ ^ 2 := by rw [← this]
      _ = (μ * conj μ) ^ 2 := by ring
      _ = 1 := by rw [hμc, one_pow]
  have hu20 : u 2 0 = -p 2 0 / (μ ^ 2 - μ) := by
    rw [eq_div_iff hμμ]; linear_combination d20
  have hu11 : u 1 1 = p 1 1 / (μ - 1) := by
    rw [eq_div_iff hm1]; linear_combination -d11 + u 1 1 * hμc
  have hu02 : u 0 2 = p 0 2 / (μ - conj μ ^ 2) := by
    rw [eq_div_iff hμ3]; linear_combination -d02
  have hres : u 2 1 * (μ ^ 2 * conj μ - μ) = 0 := by
    rw [show μ ^ 2 * conj μ - μ = μ * (μ * conj μ - 1) by ring, hμc, sub_self, mul_zero,
      mul_zero]
  have ha1 : c = p 2 1 + 2 * u 2 0 * μ * p 1 1 + u 1 1 * μ * conj (p 1 1) +
      u 1 1 * conj μ * p 2 0 + 2 * u 0 2 * conj μ * conj (p 0 2) := by
    linear_combination -e21 + hres
  refine ⟨?_, fun h4 => ?_⟩
  · rw [ha1, hu20, hu11, hu02, Map.nsCoeff, show μ ^ 2 - μ = μ * (μ - 1) by ring]
    field_simp
    ring
  · -- `μ̄³ = μ` at `μ⁴ = 1`, so `u₀₃` drops out
    have hres3 : u 0 3 * (conj μ ^ 3 - μ) = 0 := by
      have hc : conj μ = μ ^ 3 := by linear_combination (-conj μ) * h4 + μ ^ 3 * hμc
      have : conj μ ^ 3 - μ = 0 := by rw [hc]; linear_combination (μ ^ 5 + μ) * h4
      rw [this, mul_zero]
    have hd : d = p 0 3 + u 1 1 * conj μ * p 0 2 + 2 * u 0 2 * conj μ * conj (p 2 0) := by
      linear_combination -e03 + hres3
    have e1 : μ * conj μ - μ = -(μ - 1) := by rw [hμc]; ring
    have e2 : conj μ ^ 2 - μ = -(μ - conj μ ^ 2) := by ring
    rw [hd, hu11, hu02, Map.r14Coeff, e1, e2]
    field_simp
    ring

/-- **The first coefficient of every normal form is Kuznetsov's `c₁`.** Let `|μ| = 1`, `μ ≠ 1`,
`μ³ ≠ 1`, `Pf = μ z + O(|z|²)` a polynomial in `z, z̄` with coefficients `gⱼₖ` of `zʲ z̄ᵏ`, and let
`U` (`U − z` of order two) conjugate `Pf` to a normal form `nfPoly a K` (`a₀ = μ`, `K ≥ 1`) up to
`O(|z|⁴)`. Then `a₁ = Map.nsCoeff μ g`
`= g₂₁ + (μ̄ − 2) g₂₀ g₁₁/(μ − 1) + μ |g₁₁|²/(μ − 1) + 2 μ̄ |g₀₂|²/(μ − μ̄²)`
(`cubic_normalForm_coeffs` with `c = a₁`, `d = 0`: the terms of `nfPoly a K` beyond `a₁ w² w̄`
are `O(|w|⁵)`). In particular `a₁` is the same for every normal form. -/
@[tmio T, powerlib_foundation] theorem normalForm_coeff_one {μ : ℂ} (hμ : ‖μ‖ = 1) (h1 : μ ≠ 1)
    (h3 : μ ^ 3 ≠ 1) {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - C μ * X 0))
    {U : MvPolynomial (Fin 2) ℂ} (hU : OrdGE 2 (U - X 0)) {a : ℕ → ℂ} {K : ℕ} (ha0 : a 0 = μ)
    (hK : 1 ≤ K)
    (hconj : (fun z => ev U (ev Pf z) - ev (nfPoly a K) (ev U z)) =O[𝓝 0]
      fun z => ‖z‖ ^ 4) :
    a 1 = Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) := by
  have hz : (fun z : ℂ => z) =O[𝓝 0] fun z => ‖z‖ := (isBigO_refl _ _).norm_right
  have hU1 : OrdGE 1 U := by
    have := (ordGE_X 0).add (hU.mono one_le_two)
    rwa [add_sub_cancel] at this
  have e4 : (fun z => ev (nfPoly a K - C (a 0) * X 0 - monomial (resMono 1) (a 1)) (ev U z))
      =O[𝓝 0] fun z => ‖z‖ ^ 4 := isBigO_ev (ordGE_nfPoly_rest a hK)
        ((isBigO_ev hU1 hz tendsto_id).congr_right fun z => pow_one _) (tendsto_ev hU1 tendsto_id)
  refine (cubic_normalForm_coeffs (d := 0) hμ h1 h3 hPf hU ((hconj.add e4).congr_left
    fun z => ?_)).1
  simp only [ev_sub, ev_mul, ev_C, ev_X0, ev_monomial, resMono_zero, resMono_one, ha0]
  ring

/-- **The first normal-form coefficient is unique.** Two normal forms `U, a, K` and `U', a', K'`
(`K, K' ≥ 1`) of the same `Pf`, each conjugating up to `O(|z|⁴)`, have `a₁ = a'₁`
(`= Map.nsCoeff μ g`, `normalForm_coeff_one`). -/
@[tmio T, powerlib_foundation] theorem normalForm_coeff_one_unique {μ : ℂ} (hμ : ‖μ‖ = 1)
    (h1 : μ ≠ 1) (h3 : μ ^ 3 ≠ 1) {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - C μ * X 0))
    {U U' : MvPolynomial (Fin 2) ℂ} (hU : OrdGE 2 (U - X 0)) (hU' : OrdGE 2 (U' - X 0))
    {a a' : ℕ → ℂ} {K K' : ℕ} (ha0 : a 0 = μ) (ha0' : a' 0 = μ) (hK : 1 ≤ K) (hK' : 1 ≤ K')
    (hconj : (fun z => ev U (ev Pf z) - ev (nfPoly a K) (ev U z)) =O[𝓝 0]
      fun z => ‖z‖ ^ 4)
    (hconj' : (fun z => ev U' (ev Pf z) - ev (nfPoly a' K') (ev U' z)) =O[𝓝 0]
      fun z => ‖z‖ ^ 4) :
    a 1 = a' 1 := by
  rw [normalForm_coeff_one hμ h1 h3 hPf hU ha0 hK hconj,
    normalForm_coeff_one hμ h1 h3 hPf hU' ha0' hK' hconj']

/-- **The normal form of every order carries Kuznetsov's `c₁`.** For `|μ| = 1`, `μᵐ ≠ 1`
(`1 ≤ m ≤ N + 1`), `N ≥ 3` and `Pf = μ z + O(|z|²)` with coefficients `gⱼₖ`, the normal form of
`Map.NeimarkSackerHigher.exists_normalForm` has `a₁ = Map.nsCoeff μ g`, and its first radial
coefficient is `ρ₁ = 2 Re(μ̄ nsCoeff μ g) = 2 ℓ₁`, the first Lyapunov coefficient of
`Map.neimarkSacker_planar`. -/
@[tmio T, powerlib_foundation] theorem exists_normalForm_nsCoeff {μ : ℂ} (hμ : ‖μ‖ = 1) {N : ℕ}
    (hN : 3 ≤ N) (hres : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → μ ^ m ≠ 1)
    {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - C μ * X 0)) :
    ∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ), OrdGE 2 (U - X 0) ∧ a 0 = μ ∧
      (∀ k, N ≤ 2 * k → a k = 0) ∧
      (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1)) ∧
      a 1 = Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) ∧
      radialCoeff a N 1 = 2 * (conj μ * Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))).re := by
  obtain ⟨U, a, hU, ha0, haz, R, hR, hid⟩ := exists_normalForm hμ (by omega) hres hPf
  have hz : (fun z : ℂ => z) =O[𝓝 0] fun z => ‖z‖ := (isBigO_refl _ _).norm_right
  have hconj : (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0]
      fun z => ‖z‖ ^ (N + 1) := by
    simp_rw [hid]; exact isBigO_ev hR hz tendsto_id
  have ha1 := normalForm_coeff_one hμ (by simpa using hres 1 le_rfl (by omega))
    (hres 3 (by norm_num) (by omega)) hPf hU ha0 (by omega)
    (hconj.trans (Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero (by omega)))
  refine ⟨U, a, hU, ha0, haz, hconj, ha1, ?_⟩
  rw [radialCoeff_one a (by omega), ha0, ha1]

/-- **The rate with Kuznetsov's coefficient.** For a planar map with the expansion
`cplx(F x) = Pf(cplx x) + O(‖x‖^{N+1})`, `N ≥ 3`, `Pf = μ z + O(|z|²)` with coefficients `gⱼₖ`,
`|μ| = 1`, `μᵐ ≠ 1` (`1 ≤ m ≤ N + 1`), and `ℓ₁ = Re(μ̄ nsCoeff μ g) < 0`: every orbit starting at
`0 < ‖x‖ < δ` satisfies `k ‖Fᵏ x‖² → 1/(2 |ℓ₁|)` (`Map.NeimarkSackerRate.ns_rate_first` with
`a₁ = nsCoeff μ g`). -/
@[tmio T, powerlib_foundation] theorem ns_rate_nsCoeff {F : ℝ² → ℝ²} {μ : ℂ} (hμ : ‖μ‖ = 1)
    {N : ℕ} (hN : 3 ≤ N) (hres : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → μ ^ m ≠ 1)
    {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - C μ * X 0))
    (hF : (fun x : ℝ² => Map.cplx (F x) - ev Pf (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1))
    (hl : (conj μ * Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))).re < 0) :
    ∃ δ > 0, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ →
      Tendsto (fun k : ℕ => (k : ℝ) * ‖F^[k] x‖ ^ 2) atTop
        (𝓝 (1 / (2 * -(conj μ * Map.nsCoeff μ (fun j k => Pf.coeff (mono j k))).re))) := by
  obtain ⟨U, a, hU, ha0, hconj, hv⟩ := NeimarkSackerRate.ns_rate_first hμ hN hres hPf hF
  have ha1 := normalForm_coeff_one hμ (by simpa using hres 1 le_rfl (by omega))
    (hres 3 (by norm_num) (by omega)) hPf hU ha0 (by omega)
    (hconj.trans (Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero (by omega)))
  rw [← ha1] at hl ⊢
  exact hv hl

/-- The coefficients `(μ, μ c, μ b (c̄ − c), 0, …)` of the second normal form of
`normalForm_coeff_two_not_unique`. -/
def twoCoeff (μ c : ℂ) (b : ℝ) (k : ℕ) : ℂ :=
  if k = 0 then μ else if k = 1 then μ * c else if k = 2 then μ * b * (conj c - c) else 0

/-- **The second normal-form coefficient is not unique.** For `|μ| = 1`, `c` not real and real
`b ≠ 0`, the polynomial `Pf(z) = μ z + μ c z² z̄` is its own normal form (`U = z`,
`a = (μ, μ c, 0, …)`), and `U'(z) = z + b z² z̄` conjugates it, up to `O(|z|⁶)` (in fact
`O(|z|⁷)`), to the normal form `a' = (μ, μ c, μ b (c̄ − c), 0, …)`: `a₁ = a'₁` (as it must,
`normalForm_coeff_one_unique`) but `a₂ ≠ a'₂`. The radial coefficients agree here
(`ρ₂ = |c|² + 2 Re(μ̄ a₂)` and `Re(μ̄ a'₂) = b Re(c̄ − c) = 0`). -/
@[tmio T, powerlib_foundation] theorem normalForm_coeff_two_not_unique {μ c : ℂ} (hμ : ‖μ‖ = 1)
    (hc : conj c ≠ c) {b : ℝ} (hb : b ≠ 0) :
    OrdGE 2 ((C μ * X 0 + monomial (resMono 1) (μ * c)) - C μ * X 0) ∧
      OrdGE 2 ((X 0 + monomial (resMono 1) (b : ℂ)) - X 0) ∧
      (fun z => ev (X 0) (ev (C μ * X 0 + monomial (resMono 1) (μ * c)) z) -
        ev (nfPoly (fun k => if k = 0 then μ else if k = 1 then μ * c else 0) 2)
          (ev (X 0) z)) =O[𝓝 0] (fun z => ‖z‖ ^ 6) ∧
      (fun z => ev (X 0 + monomial (resMono 1) (b : ℂ))
          (ev (C μ * X 0 + monomial (resMono 1) (μ * c)) z) -
        ev (nfPoly (twoCoeff μ c b) 2) (ev (X 0 + monomial (resMono 1) (b : ℂ)) z))
          =O[𝓝 0] (fun z => ‖z‖ ^ 6) ∧
      twoCoeff μ c b 0 = μ ∧ twoCoeff μ c b 1 = μ * c ∧ twoCoeff μ c b 2 ≠ 0 := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have h0 : ∀ w, ev (0 : MvPolynomial (Fin 2) ℂ) w = 0 := fun w => by simp [ev]
  refine ⟨by simpa using ordGE_monomial (m := 2) (s := resMono 1) (μ * c) (by
      rw [degree_resMono]; norm_num),
    by simpa using ordGE_monomial (m := 2) (s := resMono 1) (b : ℂ) (by
      rw [degree_resMono]; norm_num),
    ?_, ?_, by simp [twoCoeff], by simp [twoCoeff], ?_⟩
  · have hz : ∀ z, ev (X 0) (ev (C μ * X 0 + monomial (resMono 1) (μ * c)) z) -
        ev (nfPoly (fun k => if k = 0 then μ else if k = 1 then μ * c else 0) 2)
          (ev (X 0) z) = 0 := by
      intro z
      rw [nfPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero]
      simp only [ev_X0, ev_add, ev_mul, ev_C, ev_monomial, resMono_zero, resMono_one, h0]
      norm_num
    exact (isBigO_zero _ _).congr_left fun z => (hz z).symm
  · -- the difference is `μ z (z z̄)³ Q(z z̄)`
    set Q : ℂ → ℂ := fun z => (b : ℂ) ^ 6 * c * (z * conj z) ^ 4 -
      (b : ℂ) ^ 6 * conj c * (z * conj z) ^ 4 + 5 * (b : ℂ) ^ 5 * c * (z * conj z) ^ 3 -
      5 * (b : ℂ) ^ 5 * conj c * (z * conj z) ^ 3 + 10 * (b : ℂ) ^ 4 * c * (z * conj z) ^ 2 -
      10 * (b : ℂ) ^ 4 * conj c * (z * conj z) ^ 2 + 9 * (b : ℂ) ^ 3 * c * (z * conj z) -
      10 * (b : ℂ) ^ 3 * conj c * (z * conj z) + 2 * (b : ℂ) ^ 2 * c -
      5 * (b : ℂ) ^ 2 * conj c + (b : ℂ) * c ^ 2 * conj c * (z * conj z) + (b : ℂ) * c ^ 2 +
      2 * (b : ℂ) * c * conj c with hQ
    have hid : ∀ z : ℂ, ev (X 0 + monomial (resMono 1) (b : ℂ))
        (ev (C μ * X 0 + monomial (resMono 1) (μ * c)) z) -
        ev (nfPoly (twoCoeff μ c b) 2) (ev (X 0 + monomial (resMono 1) (b : ℂ)) z) =
        μ * z * (z * conj z) ^ 3 * Q z := by
      intro z
      rw [nfPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero]
      simp only [ev_X0, ev_add, ev_mul, ev_C, ev_monomial, resMono_zero, resMono_one, twoCoeff,
        hQ, map_add, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj, h0]
      norm_num
      linear_combination ((b : ℂ) * μ * z ^ 2 * conj z * (c * z * conj z + 1) ^ 2 *
        (conj c * z * conj z + 1)) * hμc
    have hQb : Q =O[𝓝 0] fun _ => (1 : ℝ) := by
      have hcont : Continuous Q := by simp only [hQ]; fun_prop
      exact (hcont.tendsto 0).isBigO_one ℝ
    have h7 : (fun z : ℂ => μ * z * (z * conj z) ^ 3) =O[𝓝 0] fun z => ‖z‖ ^ 6 := by
      refine (IsBigO.of_bound ‖μ‖ (Eventually.of_forall fun z => ?_)).trans
        (Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero (by norm_num : 6 ≤ 7))
      rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_conj, norm_pow, norm_norm]
      ring_nf; rfl
    refine ((h7.mul hQb).congr_right fun z => mul_one _).congr_left fun z => ?_
    rw [hid]
  · simp only [twoCoeff]
    norm_num
    refine ⟨⟨hμ0, by exact_mod_cast hb⟩, fun h => hc (sub_eq_zero.mp h)⟩

end FirstCoeff

end powerlib.Map.NeimarkSackerFirstCoeff
