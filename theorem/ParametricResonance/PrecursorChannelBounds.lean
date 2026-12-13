import theorem.ParametricResonance.PrecursorChannels

/-! # Explicit bounds on the harmonic channels of the half-frequency precursor

## Title
The channels `H_k(ω)` of a probe near a flip multiplier: `(z − μ)⁻¹ 𝓜_k P g + O(1)` with an
explicit `O(1)` constant.

## Scope
For a continuous `T`-periodic linear system `ẋ = A(t) x + e^{iωt} b(t)` (finite state space, sup
norm, operator `L∞` norm), a semisimple Floquet multiplier `μ` of the complexified monodromy
matrix with eigenbases `M V = μ V`, `W M = μ W`, `W V = I`, eigenprojection `P = V W` and reduced
resolvent `G` (`LinearAlgebra.Semisimple.reducedResolvent`), and a probe with `z = e^{iωT} ≠ μ`,
`|z − μ| ‖G‖ ≤ 1/2`. The constants are a transition bound `‖Φ(t, s)‖ ≤ K` on `0 ≤ s ≤ t ≤ T`
and an input bound `‖b‖ ≤ C`. The channel `k` of the EMP profile `p(t) = e^{−iωt} x(t)` is
`c_k(p)`; for `b = B ū` it is `H_k(ω) ū` (`HarmonicTransfer.fourierCoeffOn_empProfile`).
Deterministic, generic linear-systems mathematics; no model family.

## Source
IEEE PES TR-110 (2023), forced oscillations and resonance with periodic operating points (§3.5,
harmonic-by-harmonic forced response); ENTSO-E/WindEurope TG on Forced Oscillations Report (2026),
half-frequency precursors of converter-driven oscillations; N. M. Wereley, *Analysis and control
of linear periodically time varying systems*, PhD thesis, MIT (1991) (harmonic transfer
function); the exact channel decomposition `PrecursorChannels.emp_channel_decomposition` and the
resolvent bound `Precursor.resolvent_sub_modal`.

## Results
* `norm_floquetHarmonic_mulVec_le` — `‖𝓜_k y‖ ≤ K ‖y‖`.
* `norm_forcedPart_le` — the forced part of the profile is at most `K C T` on `[0, T]`.
* `norm_cperiodForcing_le` — `‖g‖ ≤ K C T`.
* `emp_channel_bound` — `‖c_k(p) − (z − μ)⁻¹ 𝓜_k P g‖ ≤ 2 K ‖G‖ ‖g − P g‖ + K C T`.
* `emp_channel_bounds` — two-sided form: `c_k(p)` is `‖𝓜_k P g‖/|z − μ|` up to
  `R = K C T (2 K ‖G‖ (1 + ‖P‖) + 1)`, a constant independent of `z`: the channel `k` grows like
  `1/|z − μ|` exactly when `𝓜_k P g ≠ 0`, and stays bounded by `R + K ‖P g‖/|z − μ|` always.

## Corrections
* `PrecursorChannels` stated the `O(1)` remainder only as an exact identity; here both remainder
  terms are bounded explicitly. The precursor of an individual channel needs `𝓜_k P g ≠ 0`, not
  only `W g ≠ 0`: a mode that is excited but has no content in harmonic `k` leaves channel `k`
  bounded.
-/

noncomputable section
namespace powerlib.ParametricResonance.PrecursorChannelBounds

open Set Matrix Function Complex
open powerlib.Periodic (monodromy transition)
open powerlib.Periodic.HarmonicTransfer
open powerlib.ParametricResonance.PrecursorChannels (floquetHarmonic fourierCoeffOn_free
  emp_channel_decomposition)
open scoped Matrix.Norms.Operator

variable {X : Type*} [Fintype X] [DecidableEq X] {A : ℝ → Matrix X X ℝ} {T : ℝ}

@[tmio T, powerlib_foundation] private theorem norm_cexp_neg (ω t : ℝ) :
    ‖cexp (-(↑(ω * t) * I))‖ = 1 := by
  rw [show -(↑(ω * t) * I) = ↑(-(ω * t)) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- **The Floquet harmonics are bounded by the transition bound**: `‖𝓜_k y‖ ≤ K ‖y‖` when
`‖Φ(t, 0)‖ ≤ K` on `[0, T]`. -/
@[tmio T, powerlib_foundation] theorem norm_floquetHarmonic_mulVec_le (hT : 0 < T)
    (hA : Continuous A) {K : ℝ} (hK : ∀ t, 0 ≤ t → t ≤ T → ‖transition A t 0‖ ≤ K) (ω : ℝ)
    (k : ℤ) (y : X → ℂ) : ‖floquetHarmonic hT A ω k *ᵥ y‖ ≤ K * ‖y‖ := by
  rw [← fourierCoeffOn_free hT hA ω y k]
  refine norm_fourierCoeffOn_le hT (fun t ht => ?_) k
  rw [norm_smul, norm_cexp_neg, one_mul]
  refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
  rw [LTI.norm_map_algebraMap]
  exact mul_le_mul_of_nonneg_right (hK t ht.1 ht.2) (norm_nonneg _)

@[tmio T, powerlib_foundation] private theorem norm_integral_le {b : ℝ → X → ℂ} {ω K C : ℝ}
    (hK : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ‖transition A t s‖ ≤ K) (hC : ∀ t, ‖b t‖ ≤ C)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) :
    ‖∫ s in (0 : ℝ)..τ, Linear.complexify (transition A τ s) *ᵥ empInput ω b s‖ ≤ K * C * τ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0 le_rfl le_rfl (hτ0.trans hτT))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ) (C := K * C)
    (f := fun s => Linear.complexify (transition A τ s) *ᵥ empInput ω b s) (fun s hs => by
      rw [uIoc_of_le hτ0] at hs
      calc ‖Linear.complexify (transition A τ s) *ᵥ empInput ω b s‖ ≤
            ‖Linear.complexify (transition A τ s)‖ * ‖empInput ω b s‖ :=
            Matrix.linfty_opNorm_mulVec _ _
        _ ≤ K * C := by
          rw [LTI.norm_map_algebraMap, empInput, norm_smul, Complex.norm_exp_ofReal_mul_I,
            one_mul]
          exact mul_le_mul (hK s τ hs.1.le hs.2 hτT) (hC s) (norm_nonneg _) hK0)
  rwa [sub_zero, abs_of_nonneg hτ0] at h

/-- **The one-period forcing vector is at most `K C T`**: `‖∫₀ᵀ Φ(T, s) e^{iωs} b(s) ds‖ ≤ K C T`
for `‖Φ(t, s)‖ ≤ K` on `0 ≤ s ≤ t ≤ T` and `‖b‖ ≤ C`. -/
@[tmio T, powerlib_foundation] theorem norm_cperiodForcing_le (hT : 0 ≤ T) {b : ℝ → X → ℂ}
    {ω K C : ℝ} (hK : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ‖transition A t s‖ ≤ K)
    (hC : ∀ t, ‖b t‖ ≤ C) : ‖cperiodForcing A (empInput ω b) T‖ ≤ K * C * T :=
  norm_integral_le hK hC hT le_rfl

/-- **The forced part of an EMP profile is bounded.** Every global solution of
`ẋ = A(t) x + e^{iωt} b(t)` has `‖e^{−iωt}(x(t) − Φ(t, 0) x(0))‖ ≤ K C T` on `[0, T]` when
`‖Φ(t, s)‖ ≤ K` on `0 ≤ s ≤ t ≤ T` and `‖b‖ ≤ C`. -/
@[tmio T, powerlib_foundation] theorem norm_forcedPart_le (hA : Continuous A) {b : ℝ → X → ℂ}
    (hb : Continuous b) {ω K C : ℝ}
    (hK : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ‖transition A t s‖ ≤ K) (hC : ∀ t, ‖b t‖ ≤ C)
    {x : ℝ → X → ℂ}
    (hx : ∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + cexp (↑(ω * t) * I) • b t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖cexp (-(↑(ω * t) * I)) • (x t - Linear.complexify (transition A t 0) *ᵥ x 0)‖ ≤
      K * C * T := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0 le_rfl le_rfl (ht.1.trans ht.2))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hrep := cforced_eq_cresponse hA (continuous_empInput hb ω) hx 0
  have hxt : x t - Linear.complexify (transition A t 0) *ᵥ x 0 =
      ∫ s in (0 : ℝ)..t, Linear.complexify (transition A t s) *ᵥ empInput ω b s := by
    conv_lhs => rw [hrep]
    rw [cresponse, cresponse_self]
    abel
  rw [norm_smul, norm_cexp_neg, one_mul, hxt]
  exact (norm_integral_le hK hC ht.1 ht.2).trans
    (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hK0 hC0))

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Channel bound at a semisimple multiplier.** Let `μ` be a semisimple Floquet multiplier
(`M V = μ V`, `W M = μ W`, `W V = I`, algebraic multiplicity `|m|`), `P = V W`, `G` the reduced
resolvent, `z = e^{iωT} ≠ μ` with `|z − μ| ‖G‖ ≤ 1/2`, `‖Φ(t, s)‖ ≤ K` on `0 ≤ s ≤ t ≤ T`,
`‖b‖ ≤ C` and `g = ∫₀ᵀ Φ(T, s) e^{iωs} b(s) ds`. Every EMP response `x = e^{iωt} p` to
`e^{iωt} b(t)` has, in every harmonic channel `k`,
`‖c_k(p) − (z − μ)⁻¹ 𝓜_k P g‖ ≤ 2 K ‖G‖ ‖g − P g‖ + K C T`:
`H_k u = (z − μ)⁻¹ 𝓜_k P g + O(1)` with an explicit `O(1)` constant independent of `z`. -/
@[tmio T, powerlib_foundation] theorem emp_channel_bound (hT : 0 < T) (hA : Continuous A)
    (hP : Periodic A T) {b : ℝ → X → ℂ} (hb : Continuous b) (hbP : Periodic b T) {ω : ℝ}
    {μ : ℂ} {V : Matrix X m ℂ} {W : Matrix m X ℂ}
    (hMV : Linear.complexify (monodromy A T 0) * V = μ • V)
    (hWM : W * Linear.complexify (monodromy A T 0) = μ • W) (hWV : W * V = 1)
    (hmult : (Linear.complexify (monodromy A T 0)).charpoly.rootMultiplicity μ = Fintype.card m)
    (hz : cexp (↑(ω * T) * I) ≠ μ)
    (hzG : ‖cexp (↑(ω * T) * I) - μ‖ *
      ‖LinearAlgebra.Semisimple.reducedResolvent (Linear.complexify (monodromy A T 0)) μ V W‖ ≤
        1 / 2)
    {K C : ℝ} (hK : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ‖transition A t s‖ ≤ K)
    (hC : ∀ t, ‖b t‖ ≤ C) {x : ℝ → X → ℂ}
    (hx : ∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + cexp (↑(ω * t) * I) • b t) t)
    (hper : Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T) (k : ℤ) :
    ‖fourierCoeffOn hT (fun t => cexp (-(↑(ω * t) * I)) • x t) k -
        (cexp (↑(ω * T) * I) - μ)⁻¹ • (floquetHarmonic hT A ω k *ᵥ
          ((V * W) *ᵥ cperiodForcing A (empInput ω b) T))‖ ≤
      K * (2 * ‖LinearAlgebra.Semisimple.reducedResolvent
          (Linear.complexify (monodromy A T 0)) μ V W‖ *
        ‖cperiodForcing A (empInput ω b) T - (V * W) *ᵥ cperiodForcing A (empInput ω b) T‖) +
      K * C * T := by
  have hdec := emp_channel_decomposition hT hA hP hb hbP (V := V) hWM hz hx hper k
  rw [hdec, Matrix.mulVec_mulVec _ V W, add_assoc, add_sub_cancel_left]
  set z := cexp (↑(ω * T) * I) with hzdef
  set g := cperiodForcing A (empInput ω b) T with hg
  set E := Linear.complexify (monodromy A T 0) with hE
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the free remainder `𝓜_k (x(0) − P x(0))`
    refine (norm_floquetHarmonic_mulVec_le hT hA (fun t ht0 htT => hK 0 t le_rfl ht0 htT) ω k
      _).trans (mul_le_mul_of_nonneg_left ?_
        ((norm_nonneg _).trans (hK 0 0 le_rfl le_rfl hT.le)))
    obtain ⟨hu, hres⟩ := Precursor.resolvent_sub_modal hMV hWM hWV hmult hz hzG g
    have htw := (twisted_iff hA hP (continuous_empInput hb ω) (empInput_add_period hbP ω)
      (x := x) hx).mp ((twisted_iff_periodic ω x).mpr hper)
    have hx0 : x 0 = (z • (1 : Matrix X X ℂ) - E)⁻¹ *ᵥ g := by
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
      rw [hg, ← htw, Linear.characteristicMatrix, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have hmodal := Precursor.emp_modal hA hP hb hbP hWM hx hper
    have hWx : W *ᵥ x 0 = (z - μ)⁻¹ • (W *ᵥ g) := by
      simp only [hg, cperiodForcing, empInput]
      rw [← hmodal, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hz), one_smul]
    have hPx : (V * W) *ᵥ x 0 = (z - μ)⁻¹ • ((V * W) *ᵥ g) := by
      rw [← Matrix.mulVec_mulVec, hWx, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rw [hPx]
    conv_lhs => rw [hx0]
    exact hres
  · -- the forced remainder
    exact norm_fourierCoeffOn_le hT (fun t ht => norm_forcedPart_le hA hb hK hC hx ht) k

/-- **Two-sided channel bounds.** Under the hypotheses of `emp_channel_bound`, with
`R = K C T (2 K ‖G‖ (1 + ‖P‖) + 1)`: `‖𝓜_k P g‖/|z − μ| − R ≤ ‖c_k(p)‖ ≤ ‖𝓜_k P g‖/|z − μ| + R`
and `‖𝓜_k P g‖ ≤ K ‖P g‖`. The constant `R` depends on the system, the input bound and the
spectral data of `μ`, not on the probe frequency: channel `k` of the precursor grows exactly like
`1/|z − μ|` when `𝓜_k P g ≠ 0` and stays bounded otherwise. -/
@[tmio T, powerlib_foundation] theorem emp_channel_bounds (hT : 0 < T) (hA : Continuous A)
    (hP : Periodic A T) {b : ℝ → X → ℂ} (hb : Continuous b) (hbP : Periodic b T) {ω : ℝ}
    {μ : ℂ} {V : Matrix X m ℂ} {W : Matrix m X ℂ}
    (hMV : Linear.complexify (monodromy A T 0) * V = μ • V)
    (hWM : W * Linear.complexify (monodromy A T 0) = μ • W) (hWV : W * V = 1)
    (hmult : (Linear.complexify (monodromy A T 0)).charpoly.rootMultiplicity μ = Fintype.card m)
    (hz : cexp (↑(ω * T) * I) ≠ μ)
    (hzG : ‖cexp (↑(ω * T) * I) - μ‖ *
      ‖LinearAlgebra.Semisimple.reducedResolvent (Linear.complexify (monodromy A T 0)) μ V W‖ ≤
        1 / 2)
    {K C : ℝ} (hK : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ‖transition A t s‖ ≤ K)
    (hC : ∀ t, ‖b t‖ ≤ C) {x : ℝ → X → ℂ}
    (hx : ∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + cexp (↑(ω * t) * I) • b t) t)
    (hper : Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T) (k : ℤ) :
    ‖floquetHarmonic hT A ω k *ᵥ ((V * W) *ᵥ cperiodForcing A (empInput ω b) T)‖ /
        ‖cexp (↑(ω * T) * I) - μ‖ -
      K * C * T * (2 * K * ‖LinearAlgebra.Semisimple.reducedResolvent
          (Linear.complexify (monodromy A T 0)) μ V W‖ * (1 + ‖V * W‖) + 1) ≤
      ‖fourierCoeffOn hT (fun t => cexp (-(↑(ω * t) * I)) • x t) k‖ ∧
    ‖fourierCoeffOn hT (fun t => cexp (-(↑(ω * t) * I)) • x t) k‖ ≤
      ‖floquetHarmonic hT A ω k *ᵥ ((V * W) *ᵥ cperiodForcing A (empInput ω b) T)‖ /
        ‖cexp (↑(ω * T) * I) - μ‖ +
      K * C * T * (2 * K * ‖LinearAlgebra.Semisimple.reducedResolvent
          (Linear.complexify (monodromy A T 0)) μ V W‖ * (1 + ‖V * W‖) + 1) ∧
    ‖floquetHarmonic hT A ω k *ᵥ ((V * W) *ᵥ cperiodForcing A (empInput ω b) T)‖ ≤
      K * ‖(V * W) *ᵥ cperiodForcing A (empInput ω b) T‖ := by
  set z := cexp (↑(ω * T) * I) with hzdef
  set g := cperiodForcing A (empInput ω b) T with hg
  set G := LinearAlgebra.Semisimple.reducedResolvent (Linear.complexify (monodromy A T 0)) μ V W
  set c := fourierCoeffOn hT (fun t => cexp (-(↑(ω * t) * I)) • x t) k
  set u := floquetHarmonic hT A ω k *ᵥ ((V * W) *ᵥ g)
  have hb1 := emp_channel_bound hT hA hP hb hbP hMV hWM hWV hmult hz hzG hK hC hx hper k
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0 le_rfl le_rfl hT.le)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hgn : ‖g‖ ≤ K * C * T := norm_cperiodForcing_le hT.le hK hC
  have hgP : ‖g - (V * W) *ᵥ g‖ ≤ (1 + ‖V * W‖) * (K * C * T) := by
    refine (norm_sub_le _ _).trans ?_
    have := Matrix.linfty_opNorm_mulVec (V * W) g
    nlinarith [norm_nonneg (V * W), norm_nonneg g]
  have hR : K * (2 * ‖G‖ * ‖g - (V * W) *ᵥ g‖) + K * C * T ≤
      K * C * T * (2 * K * ‖G‖ * (1 + ‖V * W‖) + 1) := by
    have h1 : K * (2 * ‖G‖ * ‖g - (V * W) *ᵥ g‖) ≤
        K * (2 * ‖G‖ * ((1 + ‖V * W‖) * (K * C * T))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgP (by positivity)) hK0
    nlinarith
  have hb2 := hb1.trans hR
  have hu : ‖(z - μ)⁻¹ • u‖ = ‖u‖ / ‖z - μ‖ := by rw [norm_smul, norm_inv]; ring
  refine ⟨?_, ?_, ?_⟩
  · have := norm_sub_norm_le ((z - μ)⁻¹ • u) c
    rw [norm_sub_rev] at this
    rw [hu] at this
    linarith
  · have := norm_le_insert' c ((z - μ)⁻¹ • u)
    rw [hu] at this
    linarith
  · exact norm_floquetHarmonic_mulVec_le hT hA (fun t ht0 htT => hK 0 t le_rfl ht0 htT) ω k _

end powerlib.ParametricResonance.PrecursorChannelBounds
