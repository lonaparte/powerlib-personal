import theorem.ParametricResonance.ForcedOrbitMultiplierRates
import theorem.ParametricResonance.DifferenceCombination

/-! # The first-order Floquet verdict at a semisimple multiplier on the unit circle

For `ẋ = (A + εA₁(t) + ε²R_ε(t)) x` the monodromy is `e^{TA} + εS₁ + O(ε²)`,
`S₁ = e^{TA} ∫₀ᵀ e^{−sA} A₁(s) e^{sA} ds` (`MultiplierRates.monodromy_first_order`). At a
semisimple eigenvalue `e` of `e^{TA}` of multiplicity `m` (`e^{TA} V = eV`, `W e^{TA} = eW`,
`W V = I`) the multipliers near `e` are `e + εν + o(ε)`, `ν` an eigenvalue of the compressed
matrix `W S₁ V` (`Semisimple.semisimple_first_order_location`,
`MultiplierRates.periodic_semisimple_multipliers`). Since `W e^{TA} = eW`, `W S₁ V = eT N̄` with
`N̄ = T⁻¹ W ∫₀ᵀ e^{−sA} A₁(s) e^{sA} ds V`: the first-order averaged matrix of the interaction
picture restricted to the critical modes, the slow-flow matrix of the averaging method, and
`ν = eTλ` for the slow exponents `λ`. For `|e| = 1` this turns the slow-flow verdict into the
Floquet verdict of the full system to first order in `ε`:
* every slow exponent with `Re λ ≤ 0` (`Re(ē ν) ≤ 0`): the multipliers near `e` satisfy
  `|μ| ≤ 1 + εη` for every `η > 0` and all small `ε` — no first-order growth
  (`semisimple_no_first_order_growth`); in particular when `N̄` conserves a positive definite
  Hermitian form (`definite_no_first_order_growth`, the Krein-definite case of the
  difference-type combination, `DifferenceCombination.diffSlow_conserves`);
* a slow exponent with `Re λ > 0`: a multiplier with `|μ| ≥ 1 + εT Re λ/2 > 1`, Floquet
  instability (`semisimple_first_order_unstable`; the sum type,
  `DifferenceCombination.sum_resonance`).

Scope.
* Generic: real state matrices on a finite index type, operator `L∞` norm, the complexified
  monodromy; `A₁` continuous, `R_ε` continuous and bounded on `[0, T]`; a semisimple eigenvalue
  of `e^{TA}` on the unit circle, given with its right and left eigenvector blocks and its
  multiplicity; statements for all sufficiently small `ε > 0`.
* First order only: on the stable side the conclusion is `|μ| − 1 = o(ε)` (the `O(ε²)` term of
  the multipliers is not located), which does not decide stability.
* Not done: the instance at the two oscillators of `DifferenceCombination`
  (`q̈ᵢ + ωᵢ² qᵢ + εκ cos(Ωt) qⱼ = 0`, `Ω = ω₁ − ω₂`): the closed form of `e^{TA₀}` for the
  four-state system, the semisimple double multiplier `e = e^{iω₁T} = e^{iω₂T}` with multiplicity
  `2` (it needs `2ω₁/Ω ∉ ℤ`) and the computation of `W S₁ V` as `eT` times the slow matrix
  `diffSlow 0 β ω₁ ω₂` in the frame of `DifferenceCombination` (`β = εκ/4` absorbed in `ε`).
  With them `definite_no_first_order_growth` gives the verdict of the full system.
* Generic mathematics; no model family.

Source: wave-14 brief H3, item 3 (wave-13 report G3c, item 10); Kato, *Perturbation Theory for
Linear Operators*, Ch. II §2 (first-order perturbation of a semisimple eigenvalue);
Yakubovich–Starzhinskii, *Linear Differential Equations with Periodic Coefficients* (1975),
Ch. III–IV (Krein's theorem on combination resonance, the first-order monodromy); Nayfeh–Mook,
*Nonlinear Oscillations* (1979), §5.4; `MultiplierRates.periodic_semisimple_multipliers`,
`Semisimple.semisimple_first_order_location`, `DifferenceCombination.re_eq_zero_of_eig`.

Results.
* `semisimple_no_first_order_growth` — `Re(ē ν) ≤ 0` on `σ(W S₁ V)` ⇒ `|μ| ≤ 1 + εη` near `e`.
* `definite_no_first_order_growth` — the same when `ē W S₁ V` conserves a definite form.
* `semisimple_first_order_unstable` — `Re(ē ν) > 0` for some `ν` ⇒ a multiplier
  `|μ| ≥ 1 + ε Re(ē ν)/2`.

Corrections.
None: an extension (the averaging step of `DifferenceCombination` at the generic level).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.SemisimpleVerdict

open Matrix Complex Set Filter Topology Polynomial Metric
open scoped Matrix.Norms.Operator ComplexOrder
open LinearAlgebra.SpectralCount (rootsIn rootsIn_pos rootsIn_eq_zero)
open BlockAveraging (expS)
open MultiplierRates (firstTerm monodromy_first_order periodic_semisimple_multipliers)

variable {X : Type*} [Fintype X] [DecidableEq X] {m : Type*} [Fintype m] [DecidableEq m]

/-- `‖e + εν‖ ≤ 1 + ε²‖ν‖²/2` when `‖e‖ = 1`, `ε ≥ 0` and `Re(ē ν) ≤ 0`. -/
@[tmio T, powerlib_foundation] private theorem norm_add_le_of_re_nonpos {e ν : ℂ} (he : ‖e‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hν : (star e * ν).re ≤ 0) :
    ‖e + (ε : ℂ) * ν‖ ≤ 1 + ε ^ 2 * ‖ν‖ ^ 2 / 2 := by
  have hsq : ‖e + (ε : ℂ) * ν‖ ^ 2 ≤ 1 + ε ^ 2 * ‖ν‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
    have : (e * (starRingEnd ℂ) ((ε : ℂ) * ν)).re = ε * (star e * ν).re := by
      simp only [map_mul, Complex.conj_ofReal, Complex.star_def]
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [this]
    nlinarith [mul_nonneg hε (neg_nonneg.2 hν)]
  have h0 : 0 ≤ 1 + ε ^ 2 * ‖ν‖ ^ 2 / 2 := by positivity
  nlinarith [norm_nonneg (e + (ε : ℂ) * ν), sq_nonneg (ε ^ 2 * ‖ν‖ ^ 2)]

/-- `‖e + εν‖ ≥ 1 + ε Re(ē ν)` when `‖e‖ = 1`. -/
@[tmio T, powerlib_foundation] private theorem one_add_le_norm {e ν : ℂ} (he : ‖e‖ = 1)
    (ε : ℝ) : 1 + ε * (star e * ν).re ≤ ‖e + (ε : ℂ) * ν‖ := by
  have h1 : ‖star e * (e + (ε : ℂ) * ν)‖ = ‖e + (ε : ℂ) * ν‖ := by
    rw [norm_mul, norm_star, he, one_mul]
  have h2 : (star e * (e + (ε : ℂ) * ν)).re = 1 + ε * (star e * ν).re := by
    have hee : star e * e = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; simp
    rw [mul_add, hee, mul_left_comm, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
  rw [← h1, ← h2]
  exact Complex.re_le_norm _

/-- The eigenvalues of a complex matrix are bounded by the sum of the moduli of the roots of its
characteristic polynomial. -/
@[tmio T, powerlib_foundation] private theorem norm_le_of_mem_spectrum (N : Matrix m m ℂ) {ν : ℂ}
    (hν : ν ∈ spectrum ℂ N) : ‖ν‖ ≤ (N.charpoly.roots.map (‖·‖)).sum := by
  have hr : ν ∈ N.charpoly.roots :=
    (mem_roots (Matrix.charpoly_monic N).ne_zero).2 (Matrix.mem_spectrum_iff_isRoot_charpoly.1 hν)
  exact Multiset.single_le_sum (fun x hx => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx; exact norm_nonneg z) _
    (Multiset.mem_map_of_mem _ hr)

/-- The complexified monodromy is `E + εS₁ + O(ε²)`. -/
@[tmio T, powerlib_foundation] private theorem map_expansion {M E S : Matrix X X ℝ} (ε : ℝ) :
    ‖M.map (algebraMap ℝ ℂ) - E.map (algebraMap ℝ ℂ) - (ε : ℂ) • S.map (algebraMap ℝ ℂ)‖ =
      ‖M - E - ε • S‖ := by
  rw [← LTI.norm_map_algebraMap]
  congr 1
  ext i j
  simp [Complex.ofReal_mul]

variable {A : Matrix X X ℝ} {A₁ : ℝ → Matrix X X ℝ} {R : ℝ → ℝ → Matrix X X ℝ} {T ε₁ CR : ℝ}

/-- **No first-order growth when the slow flow has no growing exponent.** For
`ẋ = (A + εA₁(t) + ε²R_ε(t)) x` (`A₁` continuous, `R_ε` continuous and bounded on `[0, T]`) and a
semisimple eigenvalue `e` of `e^{TA}` on the unit circle, of multiplicity `m` (`e^{TA} V = eV`,
`W e^{TA} = eW`, `W V = I`): if every eigenvalue `ν` of the compressed first-order term `W S₁ V`
(`S₁ = firstTerm A A₁ T`) has `Re(ē ν) ≤ 0`, there is `ρ > 0` such that for every `η > 0` and all
small `ε > 0` every multiplier `μ` in `B(e, ρ)` has `|μ| ≤ 1 + εη`. With `W S₁ V = eT N̄`,
`N̄ = T⁻¹ W ∫₀ᵀ e^{−sA} A₁(s) e^{sA} ds V` the first-order averaged (slow-flow) matrix on the
critical modes, the hypothesis is `Re λ ≤ 0` for every slow exponent `λ`. -/
@[tmio T, powerlib_foundation] theorem semisimple_no_first_order_growth (hA₁ : Continuous A₁)
    (hT : 0 ≤ T) (hε₁ : 0 < ε₁) (hRc : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (R ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t ∈ Icc 0 T, ‖R ε t‖ ≤ CR) {e : ℂ} {V : Matrix X m ℂ}
    {W : Matrix m X ℂ} (hEV : (expS A T).map (algebraMap ℝ ℂ) * V = e • V)
    (hWE : W * (expS A T).map (algebraMap ℝ ℂ) = e • W) (hWV : W * V = 1)
    (hmult : ((expS A T).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = Fintype.card m)
    (he : ‖e‖ = 1)
    (hν : ∀ ν ∈ spectrum ℂ (W * (firstTerm A A₁ T).map (algebraMap ℝ ℂ) * V),
      (star e * ν).re ≤ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => A + ε • A₁ t + ε ^ 2 • R ε t) T 0).map
        (algebraMap ℝ ℂ)), μ ∈ ball e ρ → ‖μ‖ ≤ 1 + ε * η := by
  obtain ⟨Km, hKm, hexp⟩ := monodromy_first_order (A := A) hA₁ hT hRc hRb
  obtain ⟨ρ, hρ, hloc⟩ := LinearAlgebra.Semisimple.semisimple_first_order_location hEV hWE hWV
    hmult ((firstTerm A A₁ T).map (algebraMap ℝ ℂ)) hKm
  set N₀ := W * (firstTerm A A₁ T).map (algebraMap ℝ ℂ) * V with hN₀
  set Bν := (N₀.charpoly.roots.map (‖·‖)).sum with hBν
  refine ⟨ρ, hρ, fun η hη => ?_⟩
  filter_upwards [hloc (η / 2) (by positivity), Ioo_mem_nhdsGT (lt_min hε₁
    (show 0 < η / (Bν ^ 2 + 1) by positivity))] with ε hε ⟨h0, h1⟩
  intro μ hμ hμb
  have hF := hexp ε h0 (h1.le.trans (min_le_left _ _))
  rw [← map_expansion] at hF
  obtain ⟨ν, hνσ, hνμ⟩ := hε _ hF μ hμ hμb
  have hνB : ‖ν‖ ≤ Bν := norm_le_of_mem_spectrum N₀ hνσ
  have hεB : ε * Bν ^ 2 ≤ η := by
    have h2 := h1.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [sq_nonneg Bν]
  have hn1 := norm_add_le_of_re_nonpos he h0.le (hν ν hνσ)
  have hν2 : ‖ν‖ ^ 2 ≤ Bν ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hνB 2
  have htri : ‖μ‖ ≤ ‖e + (ε : ℂ) * ν‖ + ‖μ - e - (ε : ℂ) * ν‖ := by
    have := norm_add_le (e + (ε : ℂ) * ν) (μ - e - (ε : ℂ) * ν)
    rwa [show e + (ε : ℂ) * ν + (μ - e - (ε : ℂ) * ν) = μ by ring] at this
  have hq : ε ^ 2 * ‖ν‖ ^ 2 / 2 ≤ ε * η / 2 := by
    have : ε * ‖ν‖ ^ 2 ≤ η := (mul_le_mul_of_nonneg_left hν2 h0.le).trans hεB
    nlinarith
  linarith

/-- **First-order instability when the slow flow has a growing exponent.** In the setting of
`semisimple_no_first_order_growth`, if some eigenvalue `ν` of `W S₁ V` has `Re(ē ν) > 0` (a slow
exponent `λ = ν/(eT)` with `Re λ > 0`), then for all small `ε > 0` the full system has a
multiplier `μ` with `|μ| ≥ 1 + ε Re(ē ν)/2 > 1`: it is Floquet unstable. -/
@[tmio T, powerlib_foundation] theorem semisimple_first_order_unstable (hA₁ : Continuous A₁)
    (hT : 0 ≤ T) (hε₁ : 0 < ε₁) (hRc : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (R ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t ∈ Icc 0 T, ‖R ε t‖ ≤ CR) {e : ℂ} {V : Matrix X m ℂ}
    {W : Matrix m X ℂ} (hEV : (expS A T).map (algebraMap ℝ ℂ) * V = e • V)
    (hWE : W * (expS A T).map (algebraMap ℝ ℂ) = e • W) (hWV : W * V = 1)
    (hmult : ((expS A T).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = Fintype.card m)
    (he : ‖e‖ = 1) {ν : ℂ} (hνσ : ν ∈ spectrum ℂ (W * (firstTerm A A₁ T).map (algebraMap ℝ ℂ) * V))
    (hpos : 0 < (star e * ν).re) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∃ μ ∈ spectrum ℂ ((Periodic.monodromy
      (fun t => A + ε • A₁ t + ε ^ 2 • R ε t) T 0).map (algebraMap ℝ ℂ)),
        1 + ε * (star e * ν).re / 2 ≤ ‖μ‖ := by
  set N₀ := W * (firstTerm A A₁ T).map (algebraMap ℝ ℂ) * V with hN₀
  set δ := (star e * ν).re with hδ
  obtain ⟨ρ', hρ'I, hρ'S⟩ := Set.Infinite.exists_notMem_finset
    (Set.Ioo_infinite (show (0 : ℝ) < δ / 2 by positivity))
    (N₀.charpoly.roots.toFinset.image fun z => ‖z - ν‖)
  have hρ' : 0 < ρ' := hρ'I.1
  have hsph : ∀ z ∈ sphere ν ρ', z ∉ spectrum ℂ N₀ := fun z hz hzσ => hρ'S <| by
    refine Finset.mem_image.2 ⟨z, Multiset.mem_toFinset.2 ((mem_roots
      (Matrix.charpoly_monic N₀).ne_zero).2 (Matrix.mem_spectrum_iff_isRoot_charpoly.1 hzσ)), ?_⟩
    rw [mem_sphere, dist_eq_norm] at hz; exact hz
  have hN0pos : 0 < rootsIn N₀.charpoly (ball ν ρ') :=
    rootsIn_pos (Matrix.charpoly_monic N₀).ne_zero (Matrix.mem_spectrum_iff_isRoot_charpoly.1 hνσ)
      (mem_ball_self hρ')
  have h := periodic_semisimple_multipliers hA₁ hT hε₁ hRc hRb hEV hWE hWV hmult hρ' hsph
  filter_upwards [h, self_mem_nhdsWithin] with ε hε hε0
  have hε0' : 0 < ε := hε0
  rw [← hε] at hN0pos
  set F := (Periodic.monodromy (fun t => A + ε • A₁ t + ε ^ 2 • R ε t) T 0).map
    (algebraMap ℝ ℂ) with hF
  obtain ⟨μ, hμb, hμr⟩ : ∃ μ ∈ ball (e + ε * ν) (ε * ρ'), F.charpoly.eval μ = 0 := by
    by_contra hno
    push Not at hno
    exact (rootsIn_eq_zero hno ▸ hN0pos).ne' rfl
  refine ⟨μ, Matrix.mem_spectrum_iff_isRoot_charpoly.2 hμr, ?_⟩
  have h1 := one_add_le_norm he (ν := ν) ε
  rw [← hδ] at h1
  have hd : ‖μ - (e + (ε : ℂ) * ν)‖ < ε * ρ' := by rw [← dist_eq_norm]; exact hμb
  have htri : ‖e + (ε : ℂ) * ν‖ ≤ ‖μ‖ + ‖μ - (e + (ε : ℂ) * ν)‖ := by
    have := norm_sub_le μ (μ - (e + (ε : ℂ) * ν))
    rwa [sub_sub_cancel] at this
  have hρδ : ε * ρ' ≤ ε * (δ / 2) := mul_le_mul_of_nonneg_left hρ'I.2.le hε0'.le
  nlinarith

/-- **A definite form conserved by the slow flow: no first-order growth.** In the setting of
`semisimple_no_first_order_growth`, if the slow matrix `N̄ = ē W S₁ V` (`= T` times the
first-order averaged matrix on the critical modes) conserves a positive definite Hermitian form,
`N̄ᴴ H + H N̄ = 0` with `H > 0` (the Krein-definite case, e.g.
`DifferenceCombination.diffSlow_conserves`), then there is `ρ > 0` such that for every `η > 0`
and all small `ε > 0` every multiplier in `B(e, ρ)` has `|μ| ≤ 1 + εη`. -/
@[tmio T, powerlib_foundation] theorem definite_no_first_order_growth (hA₁ : Continuous A₁)
    (hT : 0 ≤ T) (hε₁ : 0 < ε₁) (hRc : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (R ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t ∈ Icc 0 T, ‖R ε t‖ ≤ CR) {e : ℂ} {V : Matrix X m ℂ}
    {W : Matrix m X ℂ} (hEV : (expS A T).map (algebraMap ℝ ℂ) * V = e • V)
    (hWE : W * (expS A T).map (algebraMap ℝ ℂ) = e • W) (hWV : W * V = 1)
    (hmult : ((expS A T).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = Fintype.card m)
    (he : ‖e‖ = 1) {H : Matrix m m ℂ} (hH : H.PosDef)
    (hS : (star e • (W * (firstTerm A A₁ T).map (algebraMap ℝ ℂ) * V))ᴴ * H +
      H * (star e • (W * (firstTerm A A₁ T).map (algebraMap ℝ ℂ) * V)) = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => A + ε • A₁ t + ε ^ 2 • R ε t) T 0).map
        (algebraMap ℝ ℂ)), μ ∈ ball e ρ → ‖μ‖ ≤ 1 + ε * η := by
  refine semisimple_no_first_order_growth hA₁ hT hε₁ hRc hRb hEV hWE hWV hmult he
    fun ν hνσ => ?_
  set N₀ := W * (firstTerm A A₁ T).map (algebraMap ℝ ℂ) * V
  have hroot := Matrix.mem_spectrum_iff_isRoot_charpoly.1 hνσ
  rw [IsRoot, Matrix.eval_charpoly] at hroot
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hroot
  have hN : N₀ *ᵥ v = ν • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hMv
    rw [← hMv]
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have hNv : (star e • N₀) *ᵥ v = (star e * ν) • v := by
    rw [Matrix.smul_mulVec, hN, smul_smul]
  exact (DifferenceCombination.re_eq_zero_of_eig hH hS hv hNv).le

end powerlib.ParametricResonance.SemisimpleVerdict
