import theorem.LinearAlgebra.SemisimplePerturbation
import theorem.Modal.Sensitivity

/-! # The derivative of a simple eigenvalue of a differentiable matrix family

Let `M : ℝ → Mₙ(ℂ)` be differentiable at `r₀` and `e` a simple eigenvalue of `M(r₀)` with right
and left eigenvectors `v`, `w`, `w v ≠ 0`. By the quantitative simple-eigenvalue estimate
`Semisimple.simple_eigenvalue_perturbation` (`|μ − e − l (F − E) v| ≤ K ‖F − E‖²`,
`l = w/(w v)`) there is a ball `B(e, ρ)` that contains exactly one eigenvalue `μ(r)` of `M(r)`,
counted with multiplicity, for every `r` near `r₀`; it is simple; and every selection of it is
differentiable at `r₀` with the first-order (Hellmann–Feynman) formula
`μ'(r₀) = (w M'(r₀) v)/(w v)` (`hasDerivAt_simple_eigenvalue`).

Scope.
* Generic: complex square matrices on a finite index type with the operator `L∞` norm;
  simplicity is root multiplicity `1` in the characteristic polynomial; a real parameter.
* The statement is at the point `r₀`: the eigenvalue near `e` is unique and simple for `r` near
  `r₀`, so the formula applies at every such `r` with eigenvectors at `r` with `w v ≠ 0`; these
  exist for every simple eigenvalue (`Modal.exists_eigenvectors_dotProduct_ne_zero`). For a
  family with `C¹` entries every selection is `C¹` (`contDiffAt_simple_eigenvalue`, from the
  implicit-function branch `Modal.exists_eigenvalue_branch`), so `μ'` is continuous.
* Generic mathematics; no model family.

Source: first-order perturbation of a simple eigenvalue (Kato, *Perturbation Theory for Linear
Operators*, Ch. II §2.2; Lancaster, "On eigenvalues of matrices dependent on a parameter",
Numer. Math. 6 (1964)); wave-14 brief H4, item 2; `Semisimple.simple_eigenvalue_perturbation`,
`SpectralCount.rootsIn_eq_zero`.

Results.
* `hasDerivAt_simple_eigenvalue` — a unique simple eigenvalue near `e` for `r` near `r₀`, and
  `μ'(r₀) = (w M' v)/(w v)` for every selection.
* `contDiffAt_simple_eigenvalue` — for `C¹` entries every selection is `C¹` at `r₀`.

Corrections.
None: new generic infrastructure.

Family and connection conclusions.
None: static linear algebra.
-/

noncomputable section
namespace powerlib.LinearAlgebra.Semisimple

open Complex Polynomial Metric Set Matrix Topology Filter Asymptotics
open scoped Matrix.Norms.Operator
open SpectralCount (rootsIn)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A root in `s` has multiplicity at most the number of roots in `s`. -/
@[tmio T, powerlib_foundation] private theorem rootMultiplicity_le_rootsIn {p : ℂ[X]}
    {s : Set ℂ} {z : ℂ} (hzs : z ∈ s) : p.rootMultiplicity z ≤ rootsIn p s := by
  classical
  simp only [rootsIn]
  rw [← count_roots, ← Multiset.count_filter_of_pos (p := (· ∈ s)) hzs]
  exact Multiset.count_le_card _ _

/-- **The derivative of a simple eigenvalue.** Let `M` be differentiable at `r₀` with derivative
`M'`, `M(r₀) v = e v`, `w M(r₀) = e w`, `w v ≠ 0`, `e` a simple root of `charpoly M(r₀)`. There
is `ρ > 0` such that for all `r` near `r₀` the matrix `M(r)` has exactly one eigenvalue in
`B(e, ρ)` (counted with multiplicity; so it exists and is simple), and every function `μ` with
`μ(r)` an eigenvalue of `M(r)` in `B(e, ρ)` for `r` near `r₀` satisfies `μ(r₀) = e` and
`μ'(r₀) = (w M' v)/(w v)`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_simple_eigenvalue {M : ℝ → Matrix ι ι ℂ}
    {M' : Matrix ι ι ℂ} {r₀ : ℝ} (hM : HasDerivAt M M' r₀) {e : ℂ} {v w : ι → ℂ}
    (hv : M r₀ *ᵥ v = e • v) (hw : w ᵥ* M r₀ = e • w) (hwv : w ⬝ᵥ v ≠ 0)
    (hsimple : (M r₀).charpoly.rootMultiplicity e = 1) :
    ∃ ρ > 0, (∀ᶠ r in 𝓝 r₀, rootsIn (M r).charpoly (ball e ρ) = 1 ∧
        (∃ μ ∈ spectrum ℂ (M r), μ ∈ ball e ρ) ∧
        ∀ μ ∈ spectrum ℂ (M r), μ ∈ ball e ρ → (M r).charpoly.rootMultiplicity μ = 1) ∧
      ∀ μ : ℝ → ℂ, (∀ᶠ r in 𝓝 r₀, μ r ∈ spectrum ℂ (M r) ∧ μ r ∈ ball e ρ) →
        μ r₀ = e ∧ HasDerivAt μ ((w ⬝ᵥ (M' *ᵥ v)) / (w ⬝ᵥ v)) r₀ := by
  set l : ι → ℂ := (w ⬝ᵥ v)⁻¹ • w with hl
  have hlE : l ᵥ* M r₀ = e • l := by
    rw [hl, Matrix.smul_vecMul, hw, smul_comm]
  have hlv : l ⬝ᵥ v = 1 := by
    rw [hl, smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hwv]
  set Gn := ‖reducedResolvent (M r₀) e (replicateCol Unit v) (replicateRow Unit l)‖ with hGn
  set ws := ∑ i, ‖l i‖ with hws
  set c₁ := Gn * (ws + 1) * (‖v‖ + 1) with hc₁
  set ρ := 1 / (2 * (Gn + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρG : ρ * Gn ≤ 1 / 2 := by
    rw [hρ, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [norm_nonneg (reducedResolvent (M r₀) e (replicateCol Unit v)
      (replicateRow Unit l))]
  set Kρ := ‖vecMulVec v l‖ / ρ + 2 * Gn with hKρ
  -- `d(r) = ‖M r − M r₀‖ → 0`
  have hd : Tendsto (fun r => ‖M r - M r₀‖) (𝓝 r₀) (𝓝 0) := by
    have h := hM.continuousAt.tendsto
    rw [tendsto_iff_norm_sub_tendsto_zero] at h
    exact h
  have hev1 : ∀ᶠ r in 𝓝 r₀, c₁ * ‖M r - M r₀‖ < 1 / 4 := by
    have h := (hd.const_mul c₁)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ r in 𝓝 r₀, Kρ * ‖M r - M r₀‖ < 1 := by
    have h := (hd.const_mul Kρ)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds one_pos)
  have hev3 : ∀ᶠ r in 𝓝 r₀, ws * ‖M r - M r₀‖ * (‖v‖ + c₁ * ‖M r - M r₀‖) < ρ := by
    have h : Tendsto (fun r => ws * ‖M r - M r₀‖ * (‖v‖ + c₁ * ‖M r - M r₀‖)) (𝓝 r₀)
        (𝓝 (ws * 0 * (‖v‖ + c₁ * 0))) :=
      ((hd.const_mul ws).mul ((hd.const_mul c₁).const_add ‖v‖))
    rw [mul_zero, zero_mul] at h
    exact h.eventually (gt_mem_nhds hρ0)
  -- the quantitative estimate at every `r` near `r₀`
  have hest : ∀ᶠ r in 𝓝 r₀, rootsIn (M r).charpoly (ball e ρ) = 1 ∧
      ∀ μ ∈ spectrum ℂ (M r), μ ∈ ball e ρ →
        ‖μ - e - l ⬝ᵥ ((M r - M r₀) *ᵥ v)‖ ≤ ws * c₁ * ‖M r - M r₀‖ ^ 2 := by
    filter_upwards [hev1, hev2, hev3] with r h1 h2 h3
    exact simple_eigenvalue_perturbation (F := M r) hv hlE hlv hsimple hρ0 hρG h1.le h2 h3
  refine ⟨ρ, hρ0, ?_, ?_⟩
  · filter_upwards [hest] with r hr
    obtain ⟨hcount, -⟩ := hr
    have hne : (M r).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    refine ⟨hcount, ?_, fun μ hμ hμb => ?_⟩
    · by_contra hno
      push Not at hno
      have h0 : rootsIn (M r).charpoly (ball e ρ) = 0 := SpectralCount.rootsIn_eq_zero
        fun z hz hev => hno z (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hev) hz
      omega
    · have hle := rootMultiplicity_le_rootsIn (p := (M r).charpoly) hμb
      have hpos : 0 < (M r).charpoly.rootMultiplicity μ :=
        (rootMultiplicity_pos hne).mpr (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ)
      omega
  · intro μ hμ
    have hμ0 : μ r₀ = e := by
      obtain ⟨⟨-, hb⟩, hs, hball⟩ := (hest.and hμ).self_of_nhds
      have h := hb (μ r₀) hs hball
      rw [sub_self, Matrix.zero_mulVec, dotProduct_zero, sub_zero, norm_zero] at h
      have h' : ‖μ r₀ - e‖ ≤ 0 := h.trans_eq (by ring)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h')
    refine ⟨hμ0, ?_⟩
    have hlD : (w ⬝ᵥ (M' *ᵥ v)) / (w ⬝ᵥ v) = l ⬝ᵥ (M' *ᵥ v) := by
      rw [hl, smul_dotProduct, smul_eq_mul, div_eq_inv_mul]
    rw [hlD]
    obtain ⟨CM, hCM⟩ := hM.isBigO_sub.bound
    have hrem := hasDerivAt_iff_isLittleO.mp hM
    refine hasDerivAt_iff_isLittleO.mpr (isLittleO_iff.mpr fun c hc => ?_)
    set W := ws * ‖v‖ with hW
    set K := ws * c₁ * (CM ^ 2) with hK
    have hK0 : 0 ≤ K := by positivity
    filter_upwards [hest.and hμ, hCM, isLittleO_iff.mp hrem (show 0 < c / (2 * (W + 1)) by
        positivity), Metric.ball_mem_nhds r₀ (show 0 < c / (2 * (K + 1)) by positivity)]
      with r hr' hO hR hr
    obtain ⟨⟨-, hb⟩, hs, hball⟩ := hr'
    rw [Metric.mem_ball, Real.dist_eq] at hr
    rw [hμ0, Real.norm_eq_abs]
    have hO' : ‖M r - M r₀‖ ≤ CM * |r - r₀| := by rwa [Real.norm_eq_abs] at hO
    have hR' : ‖M r - M r₀ - (r - r₀) • M'‖ ≤ c / (2 * (W + 1)) * |r - r₀| := by
      rwa [Real.norm_eq_abs] at hR
    have e1 : μ r - e - (r - r₀) • (l ⬝ᵥ (M' *ᵥ v)) =
        (μ r - e - l ⬝ᵥ ((M r - M r₀) *ᵥ v)) + l ⬝ᵥ ((M r - M r₀ - (r - r₀) • M') *ᵥ v) := by
      rw [Matrix.sub_mulVec (M r - M r₀) ((r - r₀) • M') v, dotProduct_sub, Matrix.smul_mulVec,
        dotProduct_smul]
      ring
    rw [e1]
    have h1 := hb (μ r) hs hball
    have h2 := norm_dot_mulVec_le (l := l) (r := v) (M r - M r₀ - (r - r₀) • M')
    rw [← hws] at h2
    have hd2 : ‖M r - M r₀‖ ^ 2 ≤ CM ^ 2 * |r - r₀| ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hO' 2
    have hab := abs_nonneg (r - r₀)
    have k1 : ws * c₁ * ‖M r - M r₀‖ ^ 2 ≤ c / 2 * |r - r₀| := by
      have : ws * c₁ * ‖M r - M r₀‖ ^ 2 ≤ K * |r - r₀| * |r - r₀| := by
        calc ws * c₁ * ‖M r - M r₀‖ ^ 2 ≤ ws * c₁ * (CM ^ 2 * |r - r₀| ^ 2) :=
              mul_le_mul_of_nonneg_left hd2 (by positivity)
          _ = K * |r - r₀| * |r - r₀| := by rw [hK]; ring
      have hKr : K * |r - r₀| ≤ c / 2 := by
        calc K * |r - r₀| ≤ K * (c / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hr.le hK0
          _ ≤ c / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
      nlinarith
    have k2 : ‖l ⬝ᵥ ((M r - M r₀ - (r - r₀) • M') *ᵥ v)‖ ≤ c / 2 * |r - r₀| := by
      refine h2.trans ?_
      have hW0 : 0 ≤ W := by positivity
      calc ws * ‖M r - M r₀ - (r - r₀) • M'‖ * ‖v‖ = W * ‖M r - M r₀ - (r - r₀) • M'‖ := by
            rw [hW]; ring
        _ ≤ W * (c / (2 * (W + 1)) * |r - r₀|) := mul_le_mul_of_nonneg_left hR' hW0
        _ = W * (c / (2 * (W + 1))) * |r - r₀| := by ring
        _ ≤ c / 2 * |r - r₀| := by
          refine mul_le_mul_of_nonneg_right ?_ hab
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    calc ‖(μ r - e - l ⬝ᵥ ((M r - M r₀) *ᵥ v)) + l ⬝ᵥ ((M r - M r₀ - (r - r₀) • M') *ᵥ v)‖
        ≤ c / 2 * |r - r₀| + c / 2 * |r - r₀| :=
          (norm_add_le _ _).trans (add_le_add (h1.trans k1) k2)
      _ = c * |r - r₀| := by ring

/-- **A simple eigenvalue of a `C¹` family is `C¹`.** If the entries of `M` are `C¹` at `r₀` and
`e` is a simple root of `charpoly M(r₀)`, there is `ρ > 0` such that every function `μ` with
`μ(r)` an eigenvalue of `M(r)` in `B(e, ρ)` for `r` near `r₀` is `C¹` at `r₀` (it agrees near `r₀`
with the branch of `Modal.exists_eigenvalue_branch`); in particular `μ'` exists near `r₀` and is
continuous at `r₀`. -/
@[tmio T, powerlib_foundation] theorem contDiffAt_simple_eigenvalue {M : ℝ → Matrix ι ι ℂ}
    {r₀ : ℝ} (hM : ∀ i j, ContDiffAt ℝ 1 (fun r => M r i j) r₀) {e : ℂ}
    (hsimple : (M r₀).charpoly.rootMultiplicity e = 1) :
    ∃ ρ > 0, ∀ μ : ℝ → ℂ, (∀ᶠ r in 𝓝 r₀, μ r ∈ spectrum ℂ (M r) ∧ μ r ∈ ball e ρ) →
      ContDiffAt ℝ 1 μ r₀ := by
  obtain ⟨lam, -, hC, -, huniq⟩ := Modal.exists_eigenvalue_branch hM hsimple
  rw [nhds_prod_eq] at huniq
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.1 huniq
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨ρ, hρ, fun μ hμ => hC.congr_of_eventuallyEq ?_⟩
  filter_upwards [hμ, hpa] with r hr hra
  exact ((hab hra (hball (mem_ball.1 hr.2))).1
    (Matrix.mem_spectrum_iff_isRoot_charpoly.1 hr.1)).symm

end powerlib.LinearAlgebra.Semisimple
