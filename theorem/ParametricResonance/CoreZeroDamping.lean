import theorem.ParametricResonance.ThirdOrderIdentification
import theorem.ParametricResonance.BlockNegativeDamping
import theorem.ParametricResonance.ThreeStateThirdOrderGeneral
import theorem.Periodic.TwoStateBoundary
import theorem.ParametricResonance.AllOrdersIdentification

/-! # Zero first-order damping: the second-order damping `Re a₂` decides

The first-order 2:1 criterion of a block core reads the slow flow
`G₁ = realify2(a₁, b₁)` (`a₁ = λ₁` the first-order shift, `b₁ = g/2` the pump): `Re a₁ < 0` and
`|b₁| < |a₁|` is stability, `|a₁| < |b₁|` instability, and `Re a₁ > 0` instability
(`NegativeDamping.averagingN_unstable_damping`). With zero first-order damping `Re a₁ = 0` and
`|b₁| < |a₁|` the slow flow is a centre, and no first-order verdict exists. This file decides it at
the next order: the critical block of the monodromy is
`−(I + εT G₁ + ε² taylorN T G₁ G₂) + O(ε³)` (`ThirdOrderIdentification.subbundle_blocks`), so its
determinant is `1 + ε² T tr G₂ + O(ε³) = 1 + 2ε² T Re a₂ + O(ε³)`: the second-order damping
`Re a₂` decides.

* Two by two estimates (`det_one_add`, `LTI.abs_det_sub_le`, `trace_taylorN_add`):
  with `tr G₁ = 0`, `tr(taylorN T G₁ G₂) + T² det G₁ = T tr G₂`.
* The block monodromy (`block_centre`): with `tr G₁ = 0`, the critical block
  `P = −(I + εTG₁ + ε²N) + O(ε³)`, `Q = O(ε²)`, `R = O(ε³)`, `S = E + O(ε)`, `ρ(E) < 1`:
  `tr G₂ > 0` gives a multiplier outside the unit circle, and `tr G₂ < 0` with `det G₁ > 0` puts
  every multiplier inside it (the Riccati decoupling of `BlockDecoupling.riccati_eventually`, the
  Jury test `Periodic.schurStable_iff_abs_trace_lt` for the critical block, whose discriminant is
  `−4ε²T² det G₁ + O(ε³) < 0`, and `BlockDecoupling.lower_block_inside`).
* The determinant at every order (`det_ypolyS_sub_exp`, `modulus_coeff_harmonic`,
  `det_branch`): the harmonic exponent `I + εH = ypolyS (k+1) (εG̃) T` has
  `det(I + εH) = e^{εT tr G̃(ε)} + O(εᵏ⁺²)` (Jacobi's formula `Periodic.hasDerivAt_det`), so with
  `Re a₁ = … = Re a_k = 0` the coefficients of `det(I + εF) = 1 + ∑ⱼ (τⱼ + δⱼ₋₁) εʲ⁺¹` vanish
  below `k` and `τₖ + δₖ₋₁ = 2T Re a_{k+1}`; the effective coefficients are the harmonic ones at
  every order (`AllOrdersIdentification.frame_eq_harmonic`), and `det C > 1` for the critical
  block `C` gives a multiplier outside the unit circle, whatever its discriminant.
* A non-real pair at every order (`pair_branch`, generic for analytic block families): with
  `δ₀ = … = δₙ₋₁ = 0 < δₙ` and `τⱼ = 0` for `2j ≤ n` the discriminant of the critical block is
  `−4δₙεⁿ⁺² + O(εⁿ⁺³) < 0`, and the first nonzero `τₖ + δₖ₋₁` decides its squared modulus. Inside
  the centre `n = 0`: `δ₀ = T²(|a₁|² − |b₁|²) > 0`
  (`AllOrdersIdentification.frame_detCoeff_harmonic`).
* Cores (`core_zero_damping`): for `fullN 0 0 ω A_s A₁ B 0 ε` with harmonic data `D`
  (`BlockThirdOrderClosedForm.coreData`) and `Re a₁ = 0`: `Re a₂ > 0` gives Floquet instability,
  and at every order `Re a₂ = … = Re a_k = 0 < Re a_{k+1}` (`a_j = BlockAllOrdersHarmonic.aS D j`)
  too, whatever `b₁` (`a₁ = b₁ = 0` included); `Re a₂ = … = Re a_k = 0 > Re a_{k+1}` with
  `|b₁| < |a₁|` Schur stability, for all small `ε > 0`.
* Physical coordinates (`physical_zero_damping`), through
  `BlockThirdOrderClosedForm.physical_transfer`; three-state cores with a real stable mode
  `λ₃ = l` in closed form: `a₂` is `ThreeStateThirdOrderGeneral.closedA2` of the modal data
  (`three_state_data`), and for real data with `A₁ = [[0, 0, 0], [a, 0, ac], [ak, 0, 0]]`,
  `B = [[B₀₀, B₀₁, β₀], [B₁₀, B₁₁, β₁], [γ₀, γ₁, e]]` (modal coordinates, `ω = 2ν`)
  `Re a₂ = (ν(β₁γ₀ − β₀γ₁) − l(β₀γ₀ + β₁γ₁))/(2(l² + ν²))
  + (a²ck/8)(3ν/(l² + 9ν²) − ν/(l² + ν²))`, `a₁ = (B₀₀ + B₁₁)/2 + j(B₁₀ − B₀₁)/2`,
  `|b₁| = |a|/4` (`three_state_re_a2`, `three_state_first_order`).

Scope.
* Generic: real block matrices on `Fin 2 ⊕ Y` (`Y` finite) with the operator `L∞` norm, `T > 0`,
  `ρ(E) < 1`; the cores `BlockAveraging.fullN 0 0 ω A_s A₁ B 0 ε` and the physical systems
  `BlockAveraging.physJ` (`ω > 0`, `T = 2π/ω`, `ρ(e^{TA_s}) < 1`); statements for all
  sufficiently small `ε > 0`.
* Not covered: `Re a₁ = 0` inside the centre with `Re a_j = 0` for every `j ≥ 2`. Every Taylor
  coefficient of the squared modulus `det(I + εF)` of the pair then vanishes (it is `1` to every
  finite order), so no finite order decides; this case is undecided here, not merely
  unformalised (it needs a non-perturbative argument, e.g. a conserved quantity). The edge
  `Re a₁ = 0`, `|a₁| = |b₁|` with `Re a₂ < 0` is decided by `secondM`, and with `Re a₂ = 0`,
  `secondM > 0` by `Re a₃` (`theorem/ParametricResonance/CoreCentreEdge.lean`).
* Generic mathematics; no model family.

Source: the open item of `theorem/PowerSystem/Synchronous/FluxDecayPumpedCases.lean` (zero
first-order damping); `ThirdOrderIdentification.subbundle_blocks`,
`BlockDecoupling.riccati_eventually`, `BlockDecoupling.spectrum_decoupled`,
`BlockDecoupling.lower_block_inside`, `Periodic.schurStable_iff_abs_trace_lt`,
`Averaging.exists_eig_gt_of_det`, `BlockThirdOrderClosedForm.physical_transfer`,
`ThreeStateThirdOrderGeneral.coeffs_closed_form`, `Periodic.hasDerivAt_det`,
`AllOrdersIdentification.frame_eq_harmonic`, `CriticalBranch.effective_family`; averaging at
second order (Yakubovich–Starzhinskii, *Linear Differential Equations with Periodic Coefficients*).

Results.
* `det_one_add`, `trace_taylorN_add` — two by two estimates.
* `add_fromBlocks_slowFlow_zero` — the zero slow-flow block is the zero block.
* `det_ypolyS_sub_exp` — Liouville's formula for the Taylor polynomial of `e^{TεG}`.
* `modulus_coeff_harmonic` — the determinant coefficients of the harmonic exponent at every
  order.
* `det_branch` — a critical multiplier outside the unit circle from `det C > 1`.
* `pair_branch` — a non-real critical pair of an analytic block family, decided by its modulus at
  every order.
* `block_centre` — the block monodromy at zero first-order trace.
* `subbundle_bounds` — the estimates of `ThirdOrderIdentification.subbundle_blocks` in the form of
  `block_centre`.
* `core_zero_damping`, `physical_zero_damping` — cores and physical coordinates.
* `three_state_data`, `three_state_re_a2`, `three_state_first_order` — three-state cores in
  closed form.

Corrections.
None: an extension (zero first-order damping, left open by the first-order criterion).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ZeroDamping

open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator
open Transform (complexSymm)
open BlockThirdOrderClosedForm (coreData taylorN realify2)
open ThirdOrderIdentification (subG₁ subG₂)
open BlockAllOrdersHarmonic (aS)

/-! ## Two by two estimates -/

/-- `det(I + Z) = 1 + tr Z + det Z` for a real `2 × 2` matrix. -/
@[tmio T, powerlib_foundation] theorem det_one_add (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 + Z).det = 1 + Z.trace + Z.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp
  ring

/-- With `tr G₁ = 0`: `tr(taylorN T G₁ G₂) + T² det G₁ = T tr G₂` (`G₁² = −det G₁ · I`). -/
@[tmio T, powerlib_foundation] theorem trace_taylorN_add (T : ℝ)
    {G₁ : Matrix (Fin 2) (Fin 2) ℝ} (G₂ : Matrix (Fin 2) (Fin 2) ℝ) (htr : G₁.trace = 0) :
    (taylorN T G₁ G₂).trace + T ^ 2 * G₁.det = T * G₂.trace := by
  rw [Matrix.trace_fin_two] at htr
  simp only [taylorN, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_fin_two,
    Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have : G₁ 1 1 = -G₁ 0 0 := by linarith
  rw [this]
  ring

/-! ## The block monodromy at zero first-order trace -/

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

set_option maxHeartbeats 2000000 in
/-- The decoupled critical block at zero first-order trace: for all small `ε > 0` every block
matrix with the stated expansions has a Riccati decoupling `X` with
`det(P − QX) = 1 + ε² T tr G₂ + O(ε³)`, `tr(P − QX) = −2 − ε² tr N + O(ε³)` and
`S + XQ = E + O(ε)`, uniformly. -/
@[tmio T, powerlib_foundation] private theorem centre_estimates {T : ℝ} (hT : 0 < T)
    {G₁ G₂ : Matrix (Fin 2) (Fin 2) ℝ} (htr : G₁.trace = 0) {E : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) {C : ℝ} (hC : 0 ≤ C) :
    ∃ L ε₁ : ℝ, 0 ≤ L ∧ 0 < ε₁ ∧ ∀ ε, 0 < ε → ε ≤ ε₁ →
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
        ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • taylorN T G₁ G₂‖ ≤ C * ε ^ 3 → ‖Q‖ ≤ C * ε ^ 2 →
        ‖R‖ ≤ C * ε ^ 3 → ‖S - E‖ ≤ C * ε →
        ∃ X : Matrix Y (Fin 2) ℝ, S * X - X * P = R - X * Q * X ∧
          |(P - Q * X).det - (1 + ε ^ 2 * (T * G₂.trace))| ≤ L * ε ^ 3 ∧
          |(P - Q * X).trace - (-2 - ε ^ 2 * (taylorN T G₁ G₂).trace)| ≤ L * ε ^ 3 ∧
          ‖S + X * Q - E‖ ≤ L * ε := by
  set N := taylorN T G₁ G₂ with hN
  set g := ‖G₁‖ with hg
  set nN := ‖N‖ with hnN
  have hg0 : 0 ≤ g := norm_nonneg _
  have hnN0 : 0 ≤ nN := norm_nonneg _
  obtain ⟨κ, ε₀, hκ, hε₀, -, hric⟩ := BlockDecoupling.riccati_eventually (Z := Fin 2) hρ
    (a := C + T * g + nN) (q := C) (b := C) (s := C) (by positivity) hC hC hC
  set K := C + 2 * κ * C ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set a₁ := T * g + nN with ha₁
  have ha₁0 : 0 ≤ a₁ := by positivity
  set L := 3 * K + 2 * K * (2 * a₁ + K) + 2 * nN * (a₁ + T * g) with hL
  refine ⟨L, min 1 ε₀, by positivity, lt_min one_pos hε₀, fun ε hε hε₁ P Q R S hP hQ hR hS => ?_⟩
  have hε1 : ε ≤ 1 := hε₁.trans (min_le_left _ _)
  have hεε₀ : ε ≤ ε₀ := hε₁.trans (min_le_right _ _)
  have hε2 : ε ^ 2 ≤ ε := by
    have := pow_le_pow_of_le_one hε.le hε1 (by norm_num : 1 ≤ 2); simpa using this
  have hε3 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  have hnG : ‖(ε * T) • G₁‖ = ε * T * g := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hnN' : ‖ε ^ 2 • N‖ = ε ^ 2 * nN := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hP1 : ‖P + 1‖ ≤ (C + T * g + nN) * ε := by
    have e : P + 1 = (P + 1 + (ε * T) • G₁ + ε ^ 2 • N) - ((ε * T) • G₁ + ε ^ 2 • N) := by abel
    have h2 := norm_add_le ((ε * T) • G₁) (ε ^ 2 • N)
    rw [hnG, hnN'] at h2
    have h1 := norm_sub_le (P + 1 + (ε * T) • G₁ + ε ^ 2 • N) ((ε * T) • G₁ + ε ^ 2 • N)
    rw [← e] at h1
    calc ‖P + 1‖ ≤ ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • N‖ + ‖(ε * T) • G₁ + ε ^ 2 • N‖ := h1
      _ ≤ C * ε ^ 3 + (ε * T * g + ε ^ 2 * nN) := add_le_add hP h2
      _ ≤ C * ε + (ε * T * g + ε * nN) := by
          have h3 : C * ε ^ 3 ≤ C * ε := mul_le_mul_of_nonneg_left (hε3.trans hε2) hC
          have h4 : ε ^ 2 * nN ≤ ε * nN := mul_le_mul_of_nonneg_right hε2 hnN0
          linarith
      _ = (C + T * g + nN) * ε := by ring
  obtain ⟨-, -, X, hX, hXb⟩ := hric ε hε hεε₀ P Q R S hP1 (hQ.trans (by nlinarith))
    (hR.trans (by nlinarith)) hS
  have hQX : ‖Q * X‖ ≤ 2 * κ * C ^ 2 * ε ^ 3 :=
    calc ‖Q * X‖ ≤ ‖Q‖ * ‖X‖ := Matrix.linfty_opNorm_mul Q X
      _ ≤ (C * ε ^ 2) * (2 * κ * C * ε) := mul_le_mul hQ hXb (norm_nonneg _) (by positivity)
      _ = 2 * κ * C ^ 2 * ε ^ 3 := by ring
  set Z₀ := (ε * T) • G₁ + ε ^ 2 • N with hZ₀
  set W := (P - Q * X) + 1 + Z₀ with hW
  have hWb : ‖W‖ ≤ K * ε ^ 3 := by
    have e : W = (P + 1 + (ε * T) • G₁ + ε ^ 2 • N) - Q * X := by rw [hW, hZ₀]; abel
    have h1 := norm_sub_le (P + 1 + (ε * T) • G₁ + ε ^ 2 • N) (Q * X)
    rw [← e] at h1
    calc ‖W‖ ≤ ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • N‖ + ‖Q * X‖ := h1
      _ ≤ C * ε ^ 3 + 2 * κ * C ^ 2 * ε ^ 3 := add_le_add hP hQX
      _ = K * ε ^ 3 := by rw [hK]; ring
  have hZ₀b : ‖Z₀‖ ≤ a₁ * ε := by
    have h := norm_add_le ((ε * T) • G₁) (ε ^ 2 • N)
    rw [hnG, hnN'] at h
    have h4 : ε ^ 2 * nN ≤ ε * nN := mul_le_mul_of_nonneg_right hε2 hnN0
    calc ‖Z₀‖ ≤ ε * T * g + ε ^ 2 * nN := h
      _ ≤ ε * T * g + ε * nN := by linarith
      _ = a₁ * ε := by rw [ha₁]; ring
  set Z := Z₀ - W with hZ
  have hneg : P - Q * X = -(1 + Z) := by rw [hZ, hW]; abel
  have hZb : ‖Z‖ ≤ (a₁ + K) * ε := by
    have h := norm_sub_le Z₀ W
    rw [← hZ] at h
    have h5 : K * ε ^ 3 ≤ K * ε := mul_le_mul_of_nonneg_left (hε3.trans hε2) hK0
    calc ‖Z‖ ≤ ‖Z₀‖ + ‖W‖ := h
      _ ≤ a₁ * ε + K * ε := by linarith
      _ = (a₁ + K) * ε := by ring
  have hdetC : (P - Q * X).det = 1 + Z.trace + Z.det := by
    rw [hneg, Matrix.det_neg, Fintype.card_fin, det_one_add]; norm_num
  have htrC : (P - Q * X).trace = -2 - Z.trace := by
    rw [hneg, Matrix.trace_neg, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin]; ring
  have htrZ : Z.trace = ε ^ 2 * N.trace - W.trace := by
    rw [hZ, Matrix.trace_sub, hZ₀, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr,
      smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
  have htrW := Boundary.abs_trace_fin_two_le W
  have hdZ := LTI.abs_det_sub_le Z Z₀
  have hZZ₀ : Z - Z₀ = -W := by rw [hZ]; abel
  rw [hZZ₀, norm_neg] at hdZ
  have hdZ₀ := LTI.abs_det_sub_le Z₀ ((ε * T) • G₁)
  have hZ₀G : Z₀ - (ε * T) • G₁ = ε ^ 2 • N := by rw [hZ₀]; abel
  rw [hZ₀G, hnN', hnG] at hdZ₀
  have hdetG : ((ε * T) • G₁).det = ε ^ 2 * (T ^ 2 * G₁.det) := by
    rw [Matrix.det_smul, Fintype.card_fin]; ring
  have hkey := trace_taylorN_add T G₂ htr
  rw [← hN] at hkey
  have hε4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  have hKε : 0 ≤ K * ε ^ 3 := by positivity
  have e1 : |W.trace| ≤ 2 * (K * ε ^ 3) := by linarith
  have e2 : |Z.det - Z₀.det| ≤ 2 * K * (2 * a₁ + K) * ε ^ 3 := by
    have h1 : 2 * ‖W‖ * (‖Z‖ + ‖Z₀‖) ≤ 2 * (K * ε ^ 3) * ((a₁ + K) * ε + a₁ * ε) :=
      mul_le_mul (by linarith) (add_le_add hZb hZ₀b) (by positivity) (by positivity)
    have h2 : 2 * (K * ε ^ 3) * ((a₁ + K) * ε + a₁ * ε) = 2 * K * (2 * a₁ + K) * ε ^ 4 := by
      ring
    have h3 : 2 * K * (2 * a₁ + K) * ε ^ 4 ≤ 2 * K * (2 * a₁ + K) * ε ^ 3 :=
      mul_le_mul_of_nonneg_left hε4 (by positivity)
    linarith
  have e3 : |Z₀.det - ε ^ 2 * (T ^ 2 * G₁.det)| ≤ 2 * nN * (a₁ + T * g) * ε ^ 3 := by
    rw [← hdetG]
    have h1 : 2 * (ε ^ 2 * nN) * (‖Z₀‖ + ε * T * g) ≤ 2 * (ε ^ 2 * nN) * (a₁ * ε + ε * T * g) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 2 * (ε ^ 2 * nN) * (a₁ * ε + ε * T * g) = 2 * nN * (a₁ + T * g) * ε ^ 3 := by ring
    linarith
  have hrest : 0 ≤ (K + 2 * K * (2 * a₁ + K) + 2 * nN * (a₁ + T * g)) * ε ^ 3 := by positivity
  refine ⟨X, hX, ?_, ?_, ?_⟩
  · rw [hdetC, htrZ]
    have expand : 1 + (ε ^ 2 * N.trace - W.trace) + Z.det - (1 + ε ^ 2 * (T * G₂.trace)) =
        -W.trace + (Z.det - Z₀.det) + (Z₀.det - ε ^ 2 * (T ^ 2 * G₁.det)) := by
      rw [← hkey]; ring
    rw [expand]
    have h4 := abs_add_three (-W.trace) (Z.det - Z₀.det) (Z₀.det - ε ^ 2 * (T ^ 2 * G₁.det))
    rw [abs_neg] at h4
    have hLe : L * ε ^ 3 = 2 * (K * ε ^ 3) + 2 * K * (2 * a₁ + K) * ε ^ 3 +
        2 * nN * (a₁ + T * g) * ε ^ 3 + K * ε ^ 3 := by rw [hL]; ring
    linarith
  · rw [htrC, htrZ]
    have : -2 - (ε ^ 2 * N.trace - W.trace) - (-2 - ε ^ 2 * N.trace) = W.trace := by ring
    rw [this]
    have hLe : L * ε ^ 3 = 2 * (K * ε ^ 3) +
        (K + 2 * K * (2 * a₁ + K) + 2 * nN * (a₁ + T * g)) * ε ^ 3 := by rw [hL]; ring
    linarith
  · have h1 : ‖S + X * Q - E‖ ≤ ‖S - E‖ + ‖X * Q‖ := by
      have : S + X * Q - E = (S - E) + X * Q := by abel
      rw [this]; exact norm_add_le _ _
    have h2 : ‖X * Q‖ ≤ 2 * κ * C ^ 2 * ε ^ 3 :=
      calc ‖X * Q‖ ≤ ‖X‖ * ‖Q‖ := Matrix.linfty_opNorm_mul X Q
        _ ≤ (2 * κ * C * ε) * (C * ε ^ 2) := mul_le_mul hXb hQ (norm_nonneg _) (by positivity)
        _ = 2 * κ * C ^ 2 * ε ^ 3 := by ring
    have h3 : 2 * κ * C ^ 2 * ε ^ 3 ≤ 2 * κ * C ^ 2 * ε :=
      mul_le_mul_of_nonneg_left (hε3.trans hε2) (by positivity)
    have hLe : L * ε = K * ε + (2 * K + 2 * K * (2 * a₁ + K) + 2 * nN * (a₁ + T * g)) * ε := by
      rw [hL]; ring
    have h5 : 0 ≤ (2 * K + 2 * K * (2 * a₁ + K) + 2 * nN * (a₁ + T * g)) * ε := by positivity
    have h6 : K * ε = C * ε + 2 * κ * C ^ 2 * ε := by rw [hK]; ring
    linarith

/-- **The block monodromy at zero first-order trace.** Let `ρ(E) < 1`, `T > 0`, `tr G₁ = 0` and
`N = taylorN T G₁ G₂`. For all small `ε > 0` and every block matrix with
`‖P + I + εT G₁ + ε² N‖ ≤ Cε³`, `‖Q‖ ≤ Cε²`, `‖R‖ ≤ Cε³`, `‖S − E‖ ≤ Cε`: if `tr G₂ > 0` some
eigenvalue has modulus `> 1`; if `tr G₂ < 0` and `det G₁ > 0`, every eigenvalue has modulus
`< 1`. -/
@[tmio T, powerlib_foundation] theorem block_centre {T : ℝ} (hT : 0 < T)
    {G₁ G₂ : Matrix (Fin 2) (Fin 2) ℝ} (htr : G₁.trace = 0) {E : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) {C : ℝ} (hC : 0 ≤ C) :
    (0 < G₂.trace → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (P : Matrix (Fin 2) (Fin 2) ℝ)
      (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • taylorN T G₁ G₂‖ ≤ C * ε ^ 3 → ‖Q‖ ≤ C * ε ^ 2 →
      ‖R‖ ≤ C * ε ^ 3 → ‖S - E‖ ≤ C * ε →
      ∃ μ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), 1 < ‖μ‖) ∧
    (G₂.trace < 0 → 0 < G₁.det → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (P : Matrix (Fin 2) (Fin 2) ℝ)
      (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • taylorN T G₁ G₂‖ ≤ C * ε ^ 3 → ‖Q‖ ≤ C * ε ^ 2 →
      ‖R‖ ≤ C * ε ^ 3 → ‖S - E‖ ≤ C * ε →
      ∀ μ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), ‖μ‖ < 1) := by
  obtain ⟨L, ε₁, hL, hε₁, hest⟩ := centre_estimates hT htr hρ hC
  refine ⟨fun hpos => ?_, fun hneg hdet => ?_⟩
  · set a := T * G₂.trace with ha
    have ha0 : 0 < a := mul_pos hT hpos
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ (div_pos ha0 (by positivity : (0 : ℝ) < L + 1)))]
      with ε ⟨hε0, hεlt⟩
    intro P Q R S hP hQ hR hS
    obtain ⟨X, hX, hd, -, -⟩ := hest ε hε0 (hεlt.le.trans (min_le_left _ _)) P Q R S hP hQ hR hS
    have hεa : ε * (L + 1) < a := by
      have := hεlt.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ (by positivity)] at this
    have hdet1 : 1 < (P - Q * X).det := by
      have h1 := (abs_le.mp hd).1
      have h2 : 0 < ε ^ 2 * (a - L * ε) := by
        have : 0 < a - L * ε := by nlinarith
        positivity
      have h3 : ε ^ 2 * (a - L * ε) = ε ^ 2 * a - L * ε ^ 3 := by ring
      linarith
    obtain ⟨μ, hμ, h1⟩ := Averaging.exists_eig_gt_of_det hdet1
    exact ⟨μ, by rw [BlockDecoupling.spectrum_decoupled P Q R S hX]; exact Or.inl hμ, h1⟩
  · obtain ⟨c, η, -, hc1, hη, hin⟩ := BlockDecoupling.lower_block_inside hρ
    set a := T * G₂.trace with ha
    have ha0 : a < 0 := mul_neg_of_pos_of_neg hT hneg
    set b := T ^ 2 * G₁.det with hb
    have hb0 : 0 < b := by positivity
    set nT := |(taylorN T G₁ G₂).trace| with hnT
    have hkey := trace_taylorN_add T G₂ htr
    set δ := min (min ε₁ 1) (min ((-a) / (L + 1)) (min (b / (2 * L + 1))
      (min (η / (L + 1)) (1 / (nT + L + 1))))) with hδ
    have hδ0 : 0 < δ := by
      refine lt_min (lt_min hε₁ one_pos) (lt_min (div_pos (by linarith) (by positivity))
        (lt_min (div_pos hb0 (by positivity)) (lt_min (div_pos hη (by positivity))
          (div_pos one_pos (by positivity)))))
    filter_upwards [Ioo_mem_nhdsGT hδ0] with ε ⟨hε0, hεlt⟩
    intro P Q R S hP hQ hR hS μ hμ
    have hε1 : ε ≤ ε₁ := hεlt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hε1' : ε ≤ 1 := hεlt.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hr := hεlt.trans_le (min_le_right _ _)
    have hεa : ε * (L + 1) < -a := by
      have := hr.trans_le (min_le_left _ _)
      rwa [lt_div_iff₀ (by positivity)] at this
    have hεb : ε * (2 * L + 1) < b := by
      have := (hr.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
      rwa [lt_div_iff₀ (by positivity)] at this
    have hεη : ε * (L + 1) < η := by
      have := ((hr.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le
        (min_le_left _ _)
      rwa [lt_div_iff₀ (by positivity)] at this
    have hεn : ε * (nT + L + 1) < 1 := by
      have := ((hr.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le
        (min_le_right _ _)
      rwa [lt_div_iff₀ (by positivity)] at this
    obtain ⟨X, hX, hd, htrC, hS'⟩ := hest ε hε0 hε1 P Q R S hP hQ hR hS
    have hε2 : ε ^ 2 ≤ ε := by
      have := pow_le_pow_of_le_one hε0.le hε1' (by norm_num : 1 ≤ 2); simpa using this
    have hε3 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1' (by norm_num)
    have hd1 := abs_le.mp hd
    have ht1 := abs_le.mp htrC
    set t := (taylorN T G₁ G₂).trace with ht
    have hab : a - t = b := by rw [ha, hb]; linarith
    have hsq : 0 < ε ^ 2 := by positivity
    have p1 : ε ^ 2 * nT ≤ ε * nT := mul_le_mul_of_nonneg_right hε2 (abs_nonneg _)
    have p2 : L * ε ^ 3 ≤ L * ε := mul_le_mul_of_nonneg_left (hε3.trans hε2) hL
    have p3 : -(ε ^ 2 * t) ≤ ε ^ 2 * nT := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le t) hsq.le
      rw [hnT]; linarith
    have p4 : ε ^ 2 * t ≤ ε ^ 2 * nT := by
      have := mul_le_mul_of_nonneg_left (le_abs_self t) hsq.le
      rw [hnT]; linarith
    have hneg_tr : (P - Q * X).trace < 0 := by
      have h1 : ε * nT + ε * L + ε < 1 := by linarith [hεn]
      linarith
    have q1 : ε ^ 2 * (ε * (L + 1)) < ε ^ 2 * (-a) := mul_lt_mul_of_pos_left hεa hsq
    have q2 : ε ^ 2 * (ε * (L + 1)) = L * ε ^ 3 + ε ^ 3 := by ring
    have q3 : ε ^ 2 * (-a) = -(ε ^ 2 * a) := by ring
    have hε3p : 0 < ε ^ 3 := by positivity
    have hdet_lt : (P - Q * X).det < 1 := by linarith
    have q4 : ε ^ 2 * (ε * (2 * L + 1)) < ε ^ 2 * b := mul_lt_mul_of_pos_left hεb hsq
    have q5 : ε ^ 2 * (ε * (2 * L + 1)) = 2 * (L * ε ^ 3) + ε ^ 3 := by ring
    have q6 : ε ^ 2 * b = ε ^ 2 * a - ε ^ 2 * t := by rw [← hab]; ring
    have hjury : |(P - Q * X).trace| < 1 + (P - Q * X).det := by
      rw [abs_of_neg hneg_tr]
      linarith
    have hschur := (Periodic.schurStable_iff_abs_trace_lt hdet_lt).mpr hjury
    rw [BlockDecoupling.spectrum_decoupled P Q R S hX] at hμ
    rcases hμ with hμ | hμ
    · obtain ⟨v, hv, hMv⟩ := LTI.mem_spectrum_iff_exists_eigvec.mp hμ
      exact hschur μ v hv hMv
    · have hS'η : ‖S + X * Q - E‖ ≤ η := by
        have : L * ε ≤ ε * (L + 1) := by nlinarith
        linarith
      exact (hin _ hS'η μ hμ).trans hc1

/-- The block estimates of `ThirdOrderIdentification.subbundle_blocks` in the form of
`block_centre`: from `‖P + I + εT G₁ + ε² N + ε³ N₃‖ ≤ Cε⁴`, `‖Q − ε² Q₂‖ ≤ Cε³`, `‖R‖ ≤ Cε³`
and `‖S − E − ε S₁‖ ≤ Cε²` (`0 < ε ≤ 1`): `‖P + I + εT G₁ + ε² N‖ ≤ C_b ε³`, `‖Q‖ ≤ C_b ε²`,
`‖R‖ ≤ C_b ε³`, `‖S − E‖ ≤ C_b ε` with `C_b = C + ‖N₃‖ + ‖Q₂‖ + ‖S₁‖`. -/
@[tmio T, powerlib_foundation] theorem subbundle_bounds {T C : ℝ} (hC : 0 ≤ C)
    (G₁ N N₃ : Matrix (Fin 2) (Fin 2) ℝ) (Q₂ : Matrix (Fin 2) Y ℝ) (E S₁ : Matrix Y Y ℝ) :
    ∀ ε, 0 < ε → ε ≤ 1 → ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ)
      (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 →
      ‖Q - ε ^ 2 • Q₂‖ ≤ C * ε ^ 3 → ‖R‖ ≤ C * ε ^ 3 → ‖S - E - ε • S₁‖ ≤ C * ε ^ 2 →
      ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • N‖ ≤ (C + ‖N₃‖ + ‖Q₂‖ + ‖S₁‖) * ε ^ 3 ∧
        ‖Q‖ ≤ (C + ‖N₃‖ + ‖Q₂‖ + ‖S₁‖) * ε ^ 2 ∧ ‖R‖ ≤ (C + ‖N₃‖ + ‖Q₂‖ + ‖S₁‖) * ε ^ 3 ∧
        ‖S - E‖ ≤ (C + ‖N₃‖ + ‖Q₂‖ + ‖S₁‖) * ε := by
  set Cb := C + ‖N₃‖ + ‖Q₂‖ + ‖S₁‖ with hCb
  intro ε hε hε1 P Q R S hP hQ hR hS
  have hε2 : ε ^ 2 ≤ ε := by
    have := pow_le_pow_of_le_one hε.le hε1 (by norm_num : 1 ≤ 2); simpa using this
  have hε3 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  have hε4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  have n3 : ‖ε ^ 3 • N₃‖ = ε ^ 3 * ‖N₃‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have n2 : ‖ε ^ 2 • Q₂‖ = ε ^ 2 * ‖Q₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have n1 : ‖ε • S₁‖ = ε * ‖S₁‖ := by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
  have hC4 : C * ε ^ 4 ≤ C * ε ^ 3 := mul_le_mul_of_nonneg_left hε4 hC
  have hC3 : C * ε ^ 3 ≤ C * ε ^ 2 := mul_le_mul_of_nonneg_left hε3 hC
  have hC2 : C * ε ^ 2 ≤ C * ε := mul_le_mul_of_nonneg_left hε2 hC
  have hp3 : 0 ≤ (‖Q₂‖ + ‖S₁‖) * ε ^ 3 := by positivity
  have hp2 : 0 ≤ (‖N₃‖ + ‖S₁‖) * ε ^ 2 := by positivity
  have hp1 : 0 ≤ (‖N₃‖ + ‖Q₂‖) * ε := by positivity
  have hp3' : 0 ≤ (‖N₃‖ + ‖Q₂‖ + ‖S₁‖) * ε ^ 3 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : P + 1 + (ε * T) • G₁ + ε ^ 2 • N =
        (P + 1 + (ε * T) • G₁ + ε ^ 2 • N + ε ^ 3 • N₃) -
          ε ^ 3 • N₃ := by abel
    have h := norm_sub_le (P + 1 + (ε * T) • G₁ +
      ε ^ 2 • N + ε ^ 3 • N₃) (ε ^ 3 • N₃)
    rw [← e, n3] at h
    have : Cb * ε ^ 3 = C * ε ^ 3 + ‖N₃‖ * ε ^ 3 + (‖Q₂‖ + ‖S₁‖) * ε ^ 3 := by rw [hCb]; ring
    nlinarith
  · have e : Q = (Q - ε ^ 2 • Q₂) + ε ^ 2 • Q₂ := by abel
    have h := norm_add_le (Q - ε ^ 2 • Q₂) (ε ^ 2 • Q₂)
    rw [← e, n2] at h
    have : Cb * ε ^ 2 = C * ε ^ 2 + ‖Q₂‖ * ε ^ 2 + (‖N₃‖ + ‖S₁‖) * ε ^ 2 := by rw [hCb]; ring
    nlinarith
  · have : Cb * ε ^ 3 = C * ε ^ 3 + (‖N₃‖ + ‖Q₂‖ + ‖S₁‖) * ε ^ 3 := by rw [hCb]; ring
    linarith
  · have e : S - E = (S - E - ε • S₁) + ε • S₁ := by
      abel
    have h := norm_add_le (S - E - ε • S₁) (ε • S₁)
    rw [← e, n1] at h
    have : Cb * ε = C * ε + ‖S₁‖ * ε + (‖N₃‖ + ‖Q₂‖) * ε := by rw [hCb]; ring
    nlinarith

/-! ## The squared modulus of the harmonic pair at every order -/

open BlockAllOrdersHarmonic (ypolyS ypolyS' hasDerivAt_ypolyS ypolyS'_sub) in
/-- **Liouville's formula for the Taylor polynomial of `e^{TεG}`.** For a continuous
`g : ℝ → Mat₂(ℝ)`, `T ≥ 0` and every `N` there is `K` with
`|det ypolyS N (εg(ε)) T − e^{T tr(εg(ε))}| ≤ K εᴺ⁺¹` for `0 ≤ ε ≤ 1`
(`ψ(t) = det Y(t) e^{−t tr M}`, `Y = ypolyS N M t`, has `ψ' = −(tᴺ/N!) tr(adj Y Mᴺ⁺¹) e^{−t tr M}`:
Jacobi's formula `Periodic.hasDerivAt_det` with `Ẏ = Y M − (tᴺ/N!) Mᴺ⁺¹`). -/
@[tmio T, powerlib_foundation] theorem det_ypolyS_sub_exp {g : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : Continuous g) {T : ℝ} (hT : 0 ≤ T) (N : ℕ) :
    ∃ K, ∀ ε ∈ Icc (0 : ℝ) 1,
      |(ypolyS N (ε • g ε) T).det - Real.exp (T * (ε • g ε).trace)| ≤ K * ε ^ (N + 1) := by
  set r : ℝ × ℝ → ℝ := fun p => p.1 ^ N / N.factorial *
      (adjugate (ypolyS N (p.2 • g p.2) p.1) * g p.2 ^ (N + 1)).trace *
      Real.exp (-(p.1 * (p.2 • g p.2).trace)) with hr
  have hMc : Continuous fun p : ℝ × ℝ => p.2 • g p.2 :=
    continuous_snd.smul (hg.comp continuous_snd)
  have hYc : Continuous fun p : ℝ × ℝ => ypolyS N (p.2 • g p.2) p.1 := by
    unfold ypolyS
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_fst.pow k).div_const _).smul (hMc.pow k)
  have hrc : Continuous r :=
    (((continuous_fst.pow N).div_const _).mul
      (hYc.matrix_adjugate.mul ((hg.comp continuous_snd).pow (N + 1))).matrix_trace).mul
      (continuous_fst.mul hMc.matrix_trace).neg.rexp
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc 0 T ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hrc.continuousOn
  have hec : Continuous fun ε : ℝ => Real.exp (T * (ε • g ε).trace) :=
    (continuous_const.mul (continuous_id.smul hg).matrix_trace).rexp
  obtain ⟨B2, hB2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hec.continuousOn
  refine ⟨B2 * (B * T), fun ε hε => ?_⟩
  set M := ε • g ε with hM
  set ψ : ℝ → ℝ := fun t => (ypolyS N M t).det * Real.exp (-(t * M.trace)) with hψdef
  have hψ : ∀ t, HasDerivAt ψ (-(ε ^ (N + 1) * r (t, ε))) t := by
    intro t
    have h1 := Periodic.hasDerivAt_det (hasDerivAt_ypolyS N M t)
    have h2 : HasDerivAt (fun t => Real.exp (-(t * M.trace)))
        (Real.exp (-(t * M.trace)) * (-(1 * M.trace))) t :=
      ((hasDerivAt_id t).mul_const M.trace).neg.exp
    refine (h1.mul h2).congr_deriv ?_
    have e : ypolyS' N M t = ypolyS N M t * M - (t ^ N / N.factorial) • M ^ (N + 1) := by
      have := ypolyS'_sub N M t; rw [sub_eq_iff_eq_add] at this; rw [this]; abel
    rw [e, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, Matrix.one_mul,
      hM, smul_pow, Matrix.mul_smul, Matrix.trace_smul, hr]
    simp only [smul_eq_mul, Matrix.trace_smul, Matrix.mul_smul]
    ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := ψ) (a := 0) (b := T)
    (C := ε ^ (N + 1) * B) (fun t _ => (hψ t).hasDerivWithinAt) (fun t ht => by
      rw [norm_neg, norm_mul, Real.norm_of_nonneg (pow_nonneg hε.1 _)]
      exact mul_le_mul_of_nonneg_left (hB (t, ε) ⟨Ico_subset_Icc_self ht, hε⟩)
        (pow_nonneg hε.1 _)) T ⟨hT, le_rfl⟩
  have hψ0 : ψ 0 = 1 := by simp [hψdef, ypolyS, Finset.sum_range_succ']
  have hψT : (ypolyS N M T).det = Real.exp (T * M.trace) * ψ T := by
    rw [hψdef]; dsimp only
    rw [mul_comm, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hψT, ← mul_sub_one, abs_mul]
  rw [hψ0, Real.norm_eq_abs, sub_zero] at hmvt
  have hb2 := hB2 ε hε
  rw [Real.norm_eq_abs] at hb2
  calc |Real.exp (T * M.trace)| * |ψ T - 1| ≤ B2 * (ε ^ (N + 1) * B * T) :=
        mul_le_mul hb2 hmvt (abs_nonneg _) ((abs_nonneg _).trans hb2)
    _ = B2 * (B * T) * ε ^ (N + 1) := by ring

open BlockAllOrdersHarmonic (aS bS gS hS ypolyS ypolyS_smul) in
open CriticalBranch (tc mtc detCoeff) in
/-- **The squared modulus of the harmonic pair at every order.** For harmonic data `D`, `T ≥ 0`,
`k ≥ 1` and `Re a₁ = … = Re a_k = 0`, the harmonic exponent `H(ε) = hS (k+1) T G̃(ε) ε`
(`I + εH = ypolyS (k+1) (εG̃) T`, `BlockAllOrdersHarmonic.ypolyS_smul`) has
`τⱼ + δⱼ₋₁ = 0` for `1 ≤ j < k` and `τₖ + δₖ₋₁ = 2T Re a_{k+1}`, `τⱼ`, `δⱼ` the Taylor
coefficients of `tr H` and `det H`: `det(I + εH) = 1 + ε(tr H + ε det H)` is
`e^{εT tr G̃(ε)} + O(εᵏ⁺²) = 1 + 2T Re a_{k+1} εᵏ⁺¹ + O(εᵏ⁺²)` (`det_ypolyS_sub_exp`,
`tr G̃(ε) = 2 ∑ⱼ Re a_{j+1} εʲ`). -/
@[tmio T, powerlib_foundation] theorem modulus_coeff_harmonic
    (D : BlockThirdOrderClosedForm.HData Y) {T : ℝ} (hT : 0 ≤ T) {k : ℕ} (hk1 : 1 ≤ k)
    (hre : ∀ j, 1 ≤ j → j ≤ k → (aS D j).re = 0) :
    (∀ j, 1 ≤ j → j < k →
      (mtc (fun ε => hS (k + 1) T (gS D (k + 1) ε) ε) j).trace +
        detCoeff (mtc (fun ε => hS (k + 1) T (gS D (k + 1) ε) ε)) (j - 1) = 0) ∧
    (mtc (fun ε => hS (k + 1) T (gS D (k + 1) ε) ε) k).trace +
        detCoeff (mtc (fun ε => hS (k + 1) T (gS D (k + 1) ε) ε)) (k - 1) =
      2 * T * (aS D (k + 1)).re := by
  set N := k + 1 with hNdef
  set H := fun ε => hS N T (gS D N ε) ε with hHdef
  have hga : ∀ i j, AnalyticAt ℝ (fun ε => gS D N ε i j) 0 := fun i j =>
    AllOrdersIdentification.analytic_polyM (fun l => realify2 (aS D (l + 1)) (bS D (l + 1))) N i j
  have hHa : ∀ i j, AnalyticAt ℝ (fun ε => H ε i j) 0 :=
    AllOrdersIdentification.analytic_poly hga N _ _
  obtain ⟨hτa, hδa, hcoef⟩ := FourthOrderIdentification.tc_trace_det hHa
  set m : ℝ → ℝ := fun ε => (H ε).trace + ε * (H ε).det with hmdef
  have hma : AnalyticAt ℝ m 0 := hτa.add (analyticAt_id.mul hδa)
  have hmc : ∀ j, 1 ≤ j → tc m j = (mtc H j).trace + detCoeff (mtc H) (j - 1) := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hmdef, CriticalBranch.tc_add (f := fun ε => (H ε).trace) (g := fun ε => ε * (H ε).det)
      hτa (analyticAt_id.mul hδa), CriticalBranch.tc_id_mul hδa, (hcoef _).1, (hcoef _).2,
      Nat.add_sub_cancel]
  set c := 2 * T * (aS D (k + 1)).re with hc
  have htrg : ∀ ε, (gS D N ε).trace = ε ^ k * (2 * (aS D (k + 1)).re) := by
    intro ε
    rw [gS, Matrix.trace_sum, Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [Matrix.trace_smul, BlockThirdOrderClosedForm.trace_realify2, smul_eq_mul, zero_add]
    · intro l hl
      have := Finset.mem_range.mp hl
      rw [Matrix.trace_smul, BlockThirdOrderClosedForm.trace_realify2,
        hre (l + 1) (by omega) (by omega)]
      simp
  have hgc : Continuous (gS D N) := by
    show Continuous fun ε => ∑ l ∈ Finset.range N, ε ^ l • realify2 (aS D (l + 1)) (bS D (l + 1))
    exact continuous_finsetSum _ fun l _ => (continuous_pow l).smul continuous_const
  obtain ⟨K1, hK1⟩ := det_ypolyS_sub_exp hgc hT N
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |m ε - c * ε ^ k| ≤ (K1 + c ^ 2) * ε ^ (k + 1) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 (1 / (|c| + 1)) by positivity)] with
      ε ⟨h0, h1⟩
    have hε1 : ε ≤ 1 := h1.le.trans (min_le_left _ _)
    have hεc : ε * (|c| + 1) ≤ 1 := by
      have := h1.le.trans (min_le_right _ _)
      rwa [le_div_iff₀ (by positivity)] at this
    have hdet : (ypolyS N (ε • gS D N ε) T).det = 1 + ε * m ε := by
      rw [ypolyS_smul, Matrix.det_fin_two, hmdef, hHdef]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
        Matrix.trace_fin_two, Matrix.det_fin_two]
      simp only [Matrix.one_apply, Fin.isValue, one_ne_zero, zero_ne_one, ite_false]
      ring
    have hx : T * (ε • gS D N ε).trace = c * ε ^ (k + 1) := by
      rw [Matrix.trace_smul, htrg, smul_eq_mul, hc]; ring
    have h1' := hK1 ε ⟨h0.le, hε1⟩
    rw [hdet, hx] at h1'
    have hpow : ε ^ (k + 1) ≤ ε := pow_le_of_le_one h0.le hε1 (by omega)
    have hxa : |c * ε ^ (k + 1)| ≤ 1 := by
      rw [abs_mul, abs_pow, abs_of_pos h0]
      nlinarith [abs_nonneg c]
    have h2 := Real.abs_exp_sub_one_sub_id_le hxa
    have h4 : (c * ε ^ (k + 1)) ^ 2 ≤ c ^ 2 * ε ^ (N + 1) := by
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le hε1 (by omega)) (sq_nonneg c)
    have h3 : |ε * (m ε - c * ε ^ k)| ≤ (K1 + c ^ 2) * ε ^ (N + 1) := by
      have e : ε * (m ε - c * ε ^ k) = ((1 + ε * m ε) - Real.exp (c * ε ^ (k + 1))) +
          (Real.exp (c * ε ^ (k + 1)) - 1 - c * ε ^ (k + 1)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      linarith
    rw [abs_mul, abs_of_pos h0, hNdef, pow_succ _ (k + 1), mul_comm ε, ← mul_assoc] at h3
    exact le_of_mul_le_mul_right h3 h0
  have hca : AnalyticAt ℝ (fun ε : ℝ => c * ε ^ k) 0 := by fun_prop
  have hz := fun j (hj : j < k + 1) =>
    FourthOrderIdentification.tc_eq_zero_of_abs_le (f := fun ε => m ε - c * ε ^ k)
      (hma.sub hca) hbound hj
  have hmono : ∀ n j, tc (fun ε : ℝ => c * ε ^ n) j = if j = n then c else 0 := by
    intro n
    induction n with
    | zero => intro j; simp only [pow_zero, mul_one]; rw [CriticalBranch.tc_const]
    | succ n ih =>
      intro j
      have e : (fun ε : ℝ => c * ε ^ (n + 1)) = fun ε => ε * (c * ε ^ n) := by
        funext ε; ring
      rw [e]
      cases j with
      | zero => rw [CriticalBranch.tc_id_mul_zero]; simp
      | succ j => rw [CriticalBranch.tc_id_mul (by fun_prop), ih]; simp
  have hmj : ∀ j ≤ k, tc m j = if j = k then c else 0 := by
    intro j hj
    have := hz j (by omega)
    rw [CriticalBranch.tc_sub hma hca, hmono] at this
    exact sub_eq_zero.mp this
  refine ⟨fun j hj1 hjk => ?_, ?_⟩
  · rw [← hmc j hj1, hmj j hjk.le]; simp [hjk.ne]
  · rw [← hmc k hk1, hmj k le_rfl]; simp

open CriticalBranch (tc mtc effCoeff detCoeff) in
/-- **A critical multiplier outside the unit circle from the squared modulus.** Let `Φ(ε)` on
`Fin 2 ⊕ Y` have entries analytic at `0`, `Φ(0) = diag(−I, E)`, `ρ(E) < 1`, and let `τₖ`, `δₖ`
be the Taylor coefficients of the trace and the determinant of the effective matrix
(`effCoeff (mtc Φ)`, `CriticalBranch.effective_family`: the critical block is `C = −(I + εF)`).
If `τ₀ = 0`, `τⱼ + δⱼ₋₁ = 0` for `1 ≤ j < k` and `τₖ + δₖ₋₁ > 0`, then
`det C = 1 + ∑ⱼ (τⱼ + δⱼ₋₁) εʲ⁺¹ > 1` and `Φ(ε)` has an eigenvalue of modulus `> 1`, for all small
`ε > 0`, whatever the discriminant of `C`. -/
@[tmio T, powerlib_foundation] theorem det_branch
    {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {E : Matrix Y Y ℝ}
    (hΦ : ∀ i j, AnalyticAt ℝ (fun ε => Φ ε i j) 0) (h0 : Φ 0 = fromBlocks (-1) 0 0 E)
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hτ0 : (effCoeff (mtc Φ) 0).trace = 0) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : ∀ j, 1 ≤ j → j < k →
      (effCoeff (mtc Φ) j).trace + detCoeff (effCoeff (mtc Φ)) (j - 1) = 0)
    (hpos : 0 < (effCoeff (mtc Φ) k).trace + detCoeff (effCoeff (mtc Φ)) (k - 1)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), 1 < ‖μ‖ := by
  obtain ⟨-, -, -, -, hE, -⟩ :=
    BlockDecoupling.riccati_eventually (Z := Fin 2) hρ le_rfl le_rfl le_rfl le_rfl
  obtain ⟨X, F, -, hFa, hric, hCF, hFc, -, -⟩ := CriticalBranch.effective_family hΦ h0 hE
  obtain ⟨hτa, hδa, hcoef⟩ := FourthOrderIdentification.tc_trace_det hFa
  have hFc' : mtc F = effCoeff (mtc Φ) := funext hFc
  set m : ℝ → ℝ := fun ε => (F ε).trace + ε * (F ε).det with hmdef
  have hma : AnalyticAt ℝ m 0 := hτa.add (analyticAt_id.mul hδa)
  have hmc : ∀ j, 1 ≤ j → tc m j = (effCoeff (mtc Φ) j).trace +
      detCoeff (effCoeff (mtc Φ)) (j - 1) := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hmdef, CriticalBranch.tc_add (f := fun ε => (F ε).trace) (g := fun ε => ε * (F ε).det)
      hτa (analyticAt_id.mul hδa), CriticalBranch.tc_id_mul hδa, (hcoef _).1, (hcoef _).2, hFc',
      Nat.add_sub_cancel]
  have hm0 : tc m 0 = 0 := by
    rw [hmdef, CriticalBranch.tc_add (f := fun ε => (F ε).trace) (g := fun ε => ε * (F ε).det)
      hτa (analyticAt_id.mul hδa), CriticalBranch.tc_id_mul_zero, (hcoef 0).1, hFc', hτ0,
      add_zero]
  have hmp := CriticalBranch.eventually_pos_of_tc hma (k := k) (fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact hm0
      · rw [hmc j hj0]; exact hk j hj0 hj) (by rw [hmc k hk1]; exact hpos)
  filter_upwards [hmp, nhdsWithin_le_nhds hric, self_mem_nhdsWithin] with
    ε hm hr (hε : 0 < ε)
  set Cm := (Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε with hCmdef
  have hdet : 1 < Cm.det := by
    have e : Cm.det = 1 + ε * m ε := by
      rw [hCmdef, hCF ε, hmdef]; simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
    rw [e]
    have := mul_pos hε hm
    linarith
  have hsp : spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)) =
      spectrum ℂ (Cm.map (algebraMap ℝ ℂ)) ∪
        spectrum ℂ (((Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂).map (algebraMap ℝ ℂ)) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (Φ ε)]
    exact BlockDecoupling.spectrum_decoupled _ _ _ _ hr
  obtain ⟨μ, hμ, h1⟩ : ∃ μ ∈ spectrum ℂ (Cm.map (algebraMap ℝ ℂ)), 1 < ‖μ‖ := by
    set t := Cm.trace with ht
    rcases lt_or_ge (t ^ 2) (4 * Cm.det) with hd | hd
    · set s := Real.sqrt (Cm.det - t ^ 2 / 4) with hsdef
      have hs2 : s ^ 2 = Cm.det - t ^ 2 / 4 := Real.sq_sqrt (by linarith)
      refine ⟨⟨t / 2, s⟩, ?_, ?_⟩
      · refine Periodic.mem_spectrum_iff_root.2 ?_
        apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, ← ht] <;> nlinarith
      · have hn : ‖(⟨t / 2, s⟩ : ℂ)‖ ^ 2 = Cm.det := by
          rw [Complex.sq_norm, Complex.normSq_mk]; nlinarith
        by_contra hle
        rw [not_lt] at hle
        have := pow_le_pow_left₀ (norm_nonneg _) hle 2
        linarith
    · set s := Real.sqrt (t ^ 2 - 4 * Cm.det) with hsdef
      have hs2 : s ^ 2 = t ^ 2 - 4 * Cm.det := Real.sq_sqrt (by linarith)
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      rcases le_total 0 t with ht0 | ht0
      · refine ⟨(((t + s) / 2 : ℝ) : ℂ), ?_, ?_⟩
        · refine Periodic.mem_spectrum_iff_root.2 ?_
          have h : ((t + s) / 2) ^ 2 - t * ((t + s) / 2) + Cm.det = 0 := by
            linear_combination (1 / 4 : ℝ) * hs2
          exact_mod_cast h
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have e : ((t + s) / 2) ^ 2 = Cm.det + (t + s) / 2 * s := by
            linear_combination (-1 / 4 : ℝ) * hs2
          have : 0 ≤ (t + s) / 2 * s := by positivity
          nlinarith
      · refine ⟨(((t - s) / 2 : ℝ) : ℂ), ?_, ?_⟩
        · refine Periodic.mem_spectrum_iff_root.2 ?_
          have h : ((t - s) / 2) ^ 2 - t * ((t - s) / 2) + Cm.det = 0 := by
            linear_combination (1 / 4 : ℝ) * hs2
          exact_mod_cast h
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
          have e : ((t - s) / 2) ^ 2 = Cm.det - (t - s) / 2 * s := by
            linear_combination (-1 / 4 : ℝ) * hs2
          have : 0 ≤ -((t - s) / 2) * s := mul_nonneg (by linarith) hs0
          nlinarith
  exact ⟨μ, by rw [hsp]; exact Or.inl hμ, h1⟩

open CriticalBranch (tc mtc effCoeff detCoeff) in
/-- **A non-real critical pair, decided by its modulus at every order.** Let `Φ(ε)` on
`Fin 2 ⊕ Y` have entries analytic at `0`, `Φ(0) = diag(−I, E)`, `ρ(E) < 1`, and let `τₖ`, `δₖ`
be the Taylor coefficients of the trace and the determinant of the effective matrix
(`effCoeff (mtc Φ)`, `CriticalBranch.effective_family`: the decoupled critical block is
`−(I + εF(ε))`), with `δ₀ = … = δₙ₋₁ = 0 < δₙ` and `τⱼ = 0` for `2j ≤ n` (`n = 0`: `τ₀ = 0`,
`δ₀ > 0`, a centre at first order). Then the critical block has a non-real pair
(`tr² − 4 det = ε²(τ² − 4δ) = −4δₙεⁿ⁺² + O(εⁿ⁺³)`) of squared modulus
`det(I + εF) = 1 + ∑ₖ (τₖ + δₖ₋₁) εᵏ⁺¹`; if `τⱼ + δⱼ₋₁ = 0` for `1 ≤ j < k`, then
`τₖ + δₖ₋₁ < 0` puts every eigenvalue of `Φ(ε)` inside the unit circle and `τₖ + δₖ₋₁ > 0` gives
one of modulus `> 1`, for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem pair_branch
    {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {E : Matrix Y Y ℝ}
    (hΦ : ∀ i j, AnalyticAt ℝ (fun ε => Φ ε i j) 0) (h0 : Φ 0 = fromBlocks (-1) 0 0 E)
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    {n : ℕ} (hτ : ∀ j, 2 * j ≤ n → (effCoeff (mtc Φ) j).trace = 0)
    (hδ : ∀ j < n, detCoeff (effCoeff (mtc Φ)) j = 0) (hδn : 0 < detCoeff (effCoeff (mtc Φ)) n)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk : ∀ j, 1 ≤ j → j < k →
      (effCoeff (mtc Φ) j).trace + detCoeff (effCoeff (mtc Φ)) (j - 1) = 0) :
    ((effCoeff (mtc Φ) k).trace + detCoeff (effCoeff (mtc Φ)) (k - 1) < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), ‖μ‖ < 1) ∧
    (0 < (effCoeff (mtc Φ) k).trace + detCoeff (effCoeff (mtc Φ)) (k - 1) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), 1 < ‖μ‖) := by
  obtain ⟨-, -, -, -, hE, -⟩ :=
    BlockDecoupling.riccati_eventually (Z := Fin 2) hρ le_rfl le_rfl le_rfl le_rfl
  obtain ⟨X, F, -, hFa, hric, hCF, hFc, hS'c, hS'0⟩ := CriticalBranch.effective_family hΦ h0 hE
  obtain ⟨hτa, hδa, hcoef⟩ := FourthOrderIdentification.tc_trace_det hFa
  have hFc' : mtc F = effCoeff (mtc Φ) := funext hFc
  set τ : ℝ → ℝ := fun ε => (F ε).trace with hτdef
  set δ : ℝ → ℝ := fun ε => (F ε).det with hδdef
  have hτc : ∀ j, tc τ j = (effCoeff (mtc Φ) j).trace := fun j => by
    rw [(hcoef j).1, hFc']
  have hδc : ∀ j, tc δ j = detCoeff (effCoeff (mtc Φ)) j := fun j => by
    rw [(hcoef j).2, hFc']
  -- the squared modulus `det(I + εF) − 1 = ε m(ε)` and the discriminant `−ε² w(ε)`
  set m : ℝ → ℝ := fun ε => τ ε + ε * δ ε with hmdef
  have hma : AnalyticAt ℝ m 0 := hτa.add (analyticAt_id.mul hδa)
  have hmc : ∀ j, 1 ≤ j → tc m j = (effCoeff (mtc Φ) j).trace +
      detCoeff (effCoeff (mtc Φ)) (j - 1) := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hmdef, CriticalBranch.tc_add (f := τ) (g := fun ε => ε * δ ε) hτa
      (analyticAt_id.mul hδa), CriticalBranch.tc_id_mul hδa, hτc, hδc, Nat.add_sub_cancel]
  have hm0 : tc m 0 = 0 := by
    rw [hmdef, CriticalBranch.tc_add (f := τ) (g := fun ε => ε * δ ε) hτa
      (analyticAt_id.mul hδa), CriticalBranch.tc_id_mul_zero, hτc, hτ 0 (by omega), add_zero]
  have hmlow : ∀ j < k, tc m j = 0 := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact hm0
    · rw [hmc j hj0]; exact hk j hj0 hj
  set w : ℝ → ℝ := fun ε => 4 * δ ε - τ ε * τ ε with hwdef
  have hwa : AnalyticAt ℝ w 0 := (analyticAt_const.mul hδa).sub (hτa.mul hτa)
  have hsq : ∀ j ≤ n, tc (fun ε => τ ε * τ ε) j = 0 := by
    intro j hj
    rw [CriticalBranch.tc_mul (f := τ) (g := τ) hτa hτa]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rcases le_total (2 * i) n with h | h
    · rw [hτc, hτ i h, zero_mul]
    · rw [hτc (j - i), hτ (j - i) (by omega), mul_zero]
  have htw : ∀ j ≤ n, tc w j = 4 * detCoeff (effCoeff (mtc Φ)) j := by
    intro j hj
    rw [hwdef, CriticalBranch.tc_sub (f := fun ε => 4 * δ ε) (g := fun ε => τ ε * τ ε)
      (analyticAt_const.mul hδa) (hτa.mul hτa), CriticalBranch.tc_const_mul, hsq j hj, hδc,
      sub_zero]
  have hw : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < w ε :=
    CriticalBranch.eventually_pos_of_tc hwa (k := n)
      (fun j hj => by rw [htw j hj.le, hδ j hj, mul_zero]) (by rw [htw n le_rfl]; linarith)
  -- the lower block stays inside, the Riccati equation holds
  obtain ⟨c, η, -, hc1, hη, hin⟩ := BlockDecoupling.lower_block_inside hρ
  have hSn : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ‖(Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂ - E‖ ≤ η := by
    have h := hS'c.eventually (Metric.closedBall_mem_nhds _ hη)
    filter_upwards [h] with ε hε
    rw [dist_eq_norm, hS'0] at hε
    exact hε
  -- the critical block `C = −(I + εF)`
  have hC : ∀ ε, ((Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε).det = 1 + ε * m ε ∧
      ((Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε).trace = -2 - ε * τ ε := fun ε => by
    rw [hCF ε, hmdef, hτdef, hδdef]
    constructor
    · simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
    · simp [Matrix.trace_fin_two]; ring
  have hspec : ∀ ε, (Φ ε).toBlocks₂₂ * X ε - X ε * (Φ ε).toBlocks₁₁ =
      (Φ ε).toBlocks₂₁ - X ε * (Φ ε).toBlocks₁₂ * X ε →
      spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)) =
        spectrum ℂ (((Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε).map (algebraMap ℝ ℂ)) ∪
          spectrum ℂ (((Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂).map (algebraMap ℝ ℂ)) :=
    fun ε h => by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks (Φ ε)]
      exact BlockDecoupling.spectrum_decoupled _ _ _ _ h
  refine ⟨fun hneg => ?_, fun hpos => ?_⟩
  · have hmn := CriticalBranch.eventually_neg_of_tc hma hmlow (by rw [hmc k hk1]; exact hneg)
    filter_upwards [hmn, hw, nhdsWithin_le_nhds hric, nhdsWithin_le_nhds hSn,
      self_mem_nhdsWithin] with ε hm hwε hr hs (hε : 0 < ε) μ hμ
    rw [hspec ε hr] at hμ
    rcases hμ with hμ | hμ
    · obtain ⟨hd, ht⟩ := hC ε
      set Cm := (Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε
      have hdlt : Cm.det < 1 := by rw [hd]; nlinarith
      have hdisc : Cm.trace ^ 2 < 4 * Cm.det := by
        rw [hd, ht]
        have : 0 < ε ^ 2 * w ε := by positivity
        simp only [hwdef, hmdef] at this ⊢
        nlinarith
      have hstab : LTI.SchurStable Cm := by
        rw [Periodic.schurStable_iff_abs_trace_lt hdlt]
        have hd0 : 0 < 1 + Cm.det := by have := sq_nonneg Cm.trace; linarith
        have hsq : Cm.trace ^ 2 < (1 + Cm.det) ^ 2 := by
          have := sq_nonneg (1 - Cm.det)
          have e : (1 + Cm.det) ^ 2 = 4 * Cm.det + (1 - Cm.det) ^ 2 := by ring
          linarith
        exact abs_lt_of_sq_lt_sq hsq hd0.le
      obtain ⟨v, hv, hMv⟩ := LTI.mem_spectrum_iff_exists_eigvec.mp hμ
      exact hstab μ v hv hMv
    · exact (hin _ hs μ hμ).trans hc1
  · have hmp := CriticalBranch.eventually_pos_of_tc hma hmlow (by rw [hmc k hk1]; exact hpos)
    filter_upwards [hmp, hw, nhdsWithin_le_nhds hric, self_mem_nhdsWithin] with
      ε hm hwε hr (hε : 0 < ε)
    obtain ⟨hd, ht⟩ := hC ε
    set Cm := (Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε
    have hdgt : 1 < Cm.det := by rw [hd]; nlinarith
    have hdisc : Cm.trace ^ 2 < 4 * Cm.det := by
      rw [hd, ht]
      have : 0 < ε ^ 2 * w ε := by positivity
      simp only [hwdef, hmdef] at this ⊢
      nlinarith
    set t := Cm.trace with htdef
    have hs : 0 ≤ Cm.det - t ^ 2 / 4 := by linarith
    set s := Real.sqrt (Cm.det - t ^ 2 / 4) with hsdef
    have hs2 : s ^ 2 = Cm.det - t ^ 2 / 4 := Real.sq_sqrt hs
    have hmem : (⟨t / 2, s⟩ : ℂ) ∈ spectrum ℂ (Cm.map (algebraMap ℝ ℂ)) := by
      refine Periodic.mem_spectrum_iff_root.2 ?_
      apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, ← htdef] <;> nlinarith
    refine ⟨⟨t / 2, s⟩, ?_, ?_⟩
    · rw [hspec ε hr]
      exact Or.inl hmem
    · by_contra hle
      rw [not_lt] at hle
      have h2 : ‖(⟨t / 2, s⟩ : ℂ)‖ ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hle 2
        simpa using this
      rw [Complex.sq_norm, Complex.normSq_mk] at h2
      have e : s * s = s ^ 2 := by ring
      linarith

/-- Adding the zero slow-flow block changes nothing: `B + fromBlocks (S(0,0,0)) 0 0 0 = B`. -/
@[tmio T, powerlib_foundation] theorem add_fromBlocks_slowFlow_zero {Z : Type*}
    (B : Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℝ) :
    B + fromBlocks (slowFlowMatrix 0 0 0) 0 0 0 = B := by
  have h : slowFlowMatrix 0 0 0 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [slowFlowMatrix]
  rw [h, Matrix.fromBlocks_zero, add_zero]

/-! ## Cores and physical coordinates -/

/-- **A core at zero first-order damping.** For `fullN 0 0 ω A_s A₁ B 0 ε` (`ω > 0`,
`T = 2π/ω`, `ρ(e^{TA_s}) < 1`) with harmonic data `D = coreData ω A_s A₁ B` and `Re a₁ = 0`:
for every `k ≥ 1`, `Re a₂ = … = Re a_k = 0 < Re a_{k+1}` (`a_j = BlockAllOrdersHarmonic.aS D j`;
`k = 1`: `Re a₂ > 0`) gives Floquet instability, whatever `b₁` (`det_branch`: the critical block
has `det C = 1 + 2T Re a_{k+1} εᵏ⁺¹ + O(εᵏ⁺²)`), and `Re a₂ = … = Re a_k = 0 > Re a_{k+1}` with
`|b₁| < |a₁|` (the first-order slow flow a centre) puts every Floquet multiplier inside the unit
circle, for all small `ε > 0` (`pair_branch` with `n = 0`: the discriminant of the critical
block is `−4ε²T²(|a₁|² − |b₁|²) + O(ε³) < 0`, `AllOrdersIdentification.frame_detCoeff_harmonic`,
and its squared modulus is `1 + 2T Re a_{k+1} εᵏ⁺¹ + O(εᵏ⁺²)`). -/
@[tmio T, powerlib_foundation] theorem core_zero_damping {ω : ℝ} (hω : 0 < ω) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hre : (coreData ω As A B).a1.re = 0) :
    (∀ k, 1 ≤ k → (∀ j, 2 ≤ j → j ≤ k → (aS (coreData ω As A B) j).re = 0) →
      0 < (aS (coreData ω As A B) (k + 1)).re → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (BlockAveraging.fullN 0 0 ω As A B 0 ε) (2 * Real.pi / ω)) ∧
    (∀ k, 1 ≤ k → (∀ j, 2 ≤ j → j ≤ k → (aS (coreData ω As A B) j).re = 0) →
      (aS (coreData ω As A B) (k + 1)).re < 0 →
      ‖(coreData ω As A B).b1‖ < ‖(coreData ω As A B).a1‖ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) := by
  set D := coreData ω As A B with hD
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨MF, -, hM⟩ := BlockAveraging.exists_bound_Fzc 0 0 ω hT.le As A B
  set F := BlockAveraging.Fzc 0 0 ω T As A B with hF
  obtain ⟨hΨ, hmtc, hΨ0⟩ := BlockAllOrders.frame_family hM hT.le (BlockAveraging.expS As T)
  have hφ : CriticalBranch.mtc (fun ε => fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
      Periodic.monodromy (fun t => ε • F t) T 0) =
      BlockAllOrders.frameCoeff F T (BlockAveraging.expS As T) := funext hmtc
  have hB0 := add_fromBlocks_slowFlow_zero B
  have hτ0 : (CriticalBranch.effCoeff (CriticalBranch.mtc fun ε =>
      fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
        Periodic.monodromy (fun t => ε • F t) T 0) 0).trace = 0 := by
    rw [hφ, AllOrdersIdentification.frame_trace_zero (s := 0) (d := 0) hω As A B hρ, hB0,
      ← hD, hre]
    simp
  -- every order: the coefficients of `det C = 1 + ∑ⱼ (τⱼ + δⱼ₋₁) εʲ⁺¹` are harmonic
  have hcoef : ∀ k, 1 ≤ k → (∀ j, 2 ≤ j → j ≤ k → (aS D j).re = 0) →
      (∀ j, 1 ≤ j → j < k → (CriticalBranch.effCoeff (CriticalBranch.mtc fun ε =>
        fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
          Periodic.monodromy (fun t => ε • F t) T 0) j).trace +
        CriticalBranch.detCoeff (CriticalBranch.effCoeff (CriticalBranch.mtc fun ε =>
          fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
            Periodic.monodromy (fun t => ε • F t) T 0)) (j - 1) = 0) ∧
      (CriticalBranch.effCoeff (CriticalBranch.mtc fun ε =>
        fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
          Periodic.monodromy (fun t => ε • F t) T 0) k).trace +
        CriticalBranch.detCoeff (CriticalBranch.effCoeff (CriticalBranch.mtc fun ε =>
          fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
            Periodic.monodromy (fun t => ε • F t) T 0)) (k - 1) = 2 * T * (aS D (k + 1)).re := by
    intro k hk1 hrek
    have hid := fun j (hj : j < k + 1) =>
      AllOrdersIdentification.frame_eq_harmonic (s := 0) (d := 0) hω As A B hρ (k + 1) hj
    simp only [hB0, ← hD, ← hTdef, ← hF] at hid
    obtain ⟨hlow, htop⟩ := modulus_coeff_harmonic D hT.le hk1 fun j hj1 hjk => by
      rcases Nat.lt_or_ge j 2 with hj | hj
      · obtain rfl : j = 1 := by omega
        rw [(BlockAllOrdersHarmonic.cS_low D).2.2.2.1, hre]
      · exact hrek j hj hjk
    refine ⟨fun j hj1 hjk => ?_, ?_⟩
    · rw [hφ, (hid j (by omega)).1, (hid (j - 1) (by omega)).2]
      exact hlow j hj1 hjk
    · rw [hφ, (hid k (by omega)).1, (hid (k - 1) (by omega)).2]
      exact htop
  refine ⟨fun k hk1 hrek hpos => ?_, fun k hk1 hrek hneg hab => ?_⟩
  · -- `det C = 1 + 2T Re a_{k+1} εᵏ⁺¹ + O(εᵏ⁺²) > 1` (`det_branch`)
    obtain ⟨hk, htop⟩ := hcoef k hk1 hrek
    have h := det_branch hΨ hΨ0 hρ hτ0 hk1 hk
      (by rw [htop]; exact mul_pos (by positivity) hpos)
    filter_upwards [h] with ε hε
    rw [FourthOrderIdentification.frame_eq_monodromy 0 0 hω As A B ε] at hε
    exact hε
  · -- a non-real pair (`δ₀ = T²(|a₁|² − |b₁|²) > 0`) of squared modulus `< 1` (`pair_branch`)
    obtain ⟨hk, htop⟩ := hcoef k hk1 hrek
    obtain ⟨h0, -⟩ := AllOrdersIdentification.harmK_low D
    obtain ⟨-, hlast⟩ := AllOrdersIdentification.frame_detCoeff_harmonic (s := 0) (d := 0) hω
      As A B hρ 0
    simp only [hB0, ← hD, ← hTdef, ← hF] at hlast
    have hK0 : 0 < AllOrdersIdentification.harmK D 0 := by
      rw [h0]
      have := pow_lt_pow_left₀ hab (norm_nonneg _) two_ne_zero
      linarith
    obtain ⟨pst, -⟩ := pair_branch hΨ hΨ0 hρ (n := 0)
      (fun j hj => by obtain rfl : j = 0 := by omega
                      exact hτ0)
      (fun j hj => absurd hj (Nat.not_lt_zero j))
      (by rw [hφ, hlast fun i hi => absurd hi (Nat.not_lt_zero i)]
          exact mul_pos (by positivity) hK0) hk1 hk
    have h := pst (by rw [htop]; exact mul_neg_of_pos_of_neg (by positivity) hneg)
    filter_upwards [h] with ε hε
    intro μ v hv hMv
    rw [FourthOrderIdentification.frame_eq_monodromy 0 0 hω As A B ε] at hε
    exact hε μ (LTI.mem_spectrum_iff_exists_eigvec.mpr ⟨v, hv, hMv⟩)

section Physical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Zero first-order damping in physical coordinates.** For `A₀c + ε(A₀' + Re{A₁ e^{jωt}})`
with real modal coordinates `P`, `Q = P⁻¹` (`Q A₀c P = diag(complexSymm(0, ω/2), A_s)`,
`ρ(e^{TA_s}) < 1`) and the harmonic data `D` of the modal core `fullN 0 0 ω A_s (Q A₁ P) (Q A₀' P)
0`
with `Re a₁ = 0` (`a₁ = λ₁ = u A₀' r`): `Re a₂ = … = Re a_k = 0 < Re a_{k+1}` (`k ≥ 1`; `k = 1`:
`Re a₂ > 0`) gives Floquet instability, and `Re a₂ = … = Re a_k = 0 > Re a_{k+1}` with
`|b₁| < |a₁|` puts every Floquet multiplier inside the unit circle, for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem physical_zero_damping {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hre : (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)).a1.re = 0) :
    (∀ k, 1 ≤ k → (∀ j, 2 ≤ j → j ≤ k → (aS (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 *
        P.map (algebraMap ℝ ℂ)) (Q * A0' * P)) j).re = 0) →
      0 < (aS (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) (k + 1)).re → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) ∧
    (∀ k, 1 ≤ k → (∀ j, 2 ≤ j → j ≤ k → (aS (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 *
        P.map (algebraMap ℝ ℂ)) (Q * A0' * P)) j).re = 0) →
      (aS (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) (k + 1)).re < 0 →
      ‖(coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)).b1‖ <
        ‖(coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
          (Q * A0' * P)).a1‖ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) := by
  obtain ⟨c1, c2⟩ := core_zero_damping hω As _ _ hρ hre
  obtain ⟨t1, t2⟩ := BlockThirdOrderClosedForm.physical_transfer hω hPQ hQP As hA0 A0' A1
  exact ⟨fun k hk hr h => t2 (c1 k hk hr h), fun k hk hr h hb => t1 (c2 k hk hr h hb)⟩

end Physical

/-! ## Three-state cores in closed form -/

/-- **The harmonic data of a three-state core in closed form.** For one real stable mode `l`
(`A_s = [l]`, `ω ≠ 0`): `a₁ = C_pp`, `b₁ = M_qp` and `a₂ = closedA2 (ω/2) l C P M` with
`C = modalC 0 0 B`, `P = modalP A`, `M = modalP Ā` (`ThreeStateThirdOrderGeneral`). -/
@[tmio T, powerlib_foundation] theorem three_state_data {ω : ℝ} (hω : ω ≠ 0) (l : ℝ)
    (A : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) (B : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) :
    (coreData ω !![l] A B).a1 = ThreeStateThirdOrderGeneral.modalC 0 0 B
        ThreeStateThirdOrderGeneral.ip ThreeStateThirdOrderGeneral.ip ∧
      (coreData ω !![l] A B).b1 = ThreeStateThirdOrderGeneral.modalP (A.map star)
        ThreeStateThirdOrderGeneral.iq ThreeStateThirdOrderGeneral.ip ∧
      (coreData ω !![l] A B).a2 = ThreeStateThirdOrderGeneral.closedA2 (ω / 2) l
        (ThreeStateThirdOrderGeneral.modalC 0 0 B) (ThreeStateThirdOrderGeneral.modalP A)
        (ThreeStateThirdOrderGeneral.modalP (A.map star)) := by
  have e := ThreeStateThirdOrderGeneral.coreData_modal 0 0 ω l A B
  rw [add_fromBlocks_slowFlow_zero] at e
  rw [e]
  obtain ⟨h1, h2, h3, -⟩ := ThreeStateThirdOrderGeneral.coeffs_closed_form
    (D := ⟨ω / 2, !![l], ThreeStateThirdOrderGeneral.modalC 0 0 B,
      ThreeStateThirdOrderGeneral.modalP A, ThreeStateThirdOrderGeneral.modalP (A.map star)⟩)
    (l := l) rfl (div_ne_zero hω two_ne_zero) (ThreeStateThirdOrderGeneral.modalC_star 0 0 B)
    (ThreeStateThirdOrderGeneral.modalP_star A)
  exact ⟨h1, h2, h3⟩

/-- The resolvent `(jmν − l)⁻¹` in real and imaginary parts. -/
@[tmio T, powerlib_foundation] private theorem rs_int {ν l : ℝ} (m : ℤ)
    (h : l ^ 2 + (m : ℝ) ^ 2 * ν ^ 2 ≠ 0) :
    ThreeStateThirdOrderGeneral.rs ν l m =
      ((-l / (l ^ 2 + (m : ℝ) ^ 2 * ν ^ 2) : ℝ) : ℂ) +
        ((-((m : ℝ) * ν) / (l ^ 2 + (m : ℝ) ^ 2 * ν ^ 2) : ℝ) : ℂ) * I := by
  rw [ThreeStateThirdOrderGeneral.rs]
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = -l / (l ^ 2 + (m : ℝ) ^ 2 * ν ^ 2) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = -((m : ℝ) * ν) / (l ^ 2 + (m : ℝ) ^ 2 * ν ^ 2) := ⟨_, rfl⟩
  rw [← hp, ← hq]
  have h1 : l * p + (m : ℝ) * ν * q = -1 := by rw [hp, hq]; field_simp; ring
  have h2 : (m : ℝ) * ν * p - l * q = 0 := by rw [hp, hq]; field_simp; ring
  apply inv_eq_of_mul_eq_one_right
  apply Complex.ext <;> simp <;> linarith

/-- **The second-order damping of a three-state core in closed form.** For the core with one real
stable mode `l`, constant part `B = [[B₀₀, B₀₁, β₀], [B₁₀, B₁₁, β₁], [γ₀, γ₁, e]]` and modulation
`A = [[0, 0, 0], [a, 0, ac], [ak, 0, 0]]` (`a`, `c`, `k` real; pump `A₁₀ = a`, modulated couplings
`A₁₂ = ac`, `A₂₀ = ak`), driven at `ω = 2ν`:
`Re a₂ = (ν(β₁γ₀ − β₀γ₁) − l(β₀γ₀ + β₁γ₁))/(2(l² + ν²)) + (a²ck/8)(3ν/(l² + 9ν²) − ν/(l² + ν²))`.
The pair–pair terms of `a₂` are imaginary; only the excursion through the stable mode damps. -/
@[tmio T, powerlib_foundation] theorem three_state_re_a2 {ν l : ℝ} (hν : ν ≠ 0)
    (B00 B01 B10 B11 β0 β1 γ0 γ1 e a c k : ℝ) :
    (coreData (2 * ν) !![l]
        (fromBlocks !![0, 0; (a : ℂ), 0] !![0; ((a * c : ℝ) : ℂ)] !![((a * k : ℝ) : ℂ), 0] 0)
        (fromBlocks !![B00, B01; B10, B11] !![β0; β1] !![γ0, γ1] !![e])).a2.re =
      (ν * (β1 * γ0 - β0 * γ1) - l * (β0 * γ0 + β1 * γ1)) / (2 * (l ^ 2 + ν ^ 2)) +
        a ^ 2 * c * k / 8 * (3 * ν / (l ^ 2 + 9 * ν ^ 2) - ν / (l ^ 2 + ν ^ 2)) := by
  have h1 : l ^ 2 + ((1 : ℤ) : ℝ) ^ 2 * ν ^ 2 ≠ 0 := by
    have : 0 < ν ^ 2 := by positivity
    push_cast; nlinarith [sq_nonneg l]
  have hm1 : l ^ 2 + ((-1 : ℤ) : ℝ) ^ 2 * ν ^ 2 ≠ 0 := by
    have : 0 < ν ^ 2 := by positivity
    push_cast; nlinarith [sq_nonneg l]
  have h3 : l ^ 2 + ((3 : ℤ) : ℝ) ^ 2 * ν ^ 2 ≠ 0 := by
    have : 0 < ν ^ 2 := by positivity
    push_cast; nlinarith [sq_nonneg l]
  rw [(three_state_data (by positivity : (2 * ν) ≠ 0) l _ _).2.2,
    show 2 * ν / 2 = ν by ring]
  simp only [ThreeStateThirdOrderGeneral.closedA2]
  rw [rs_int 1 h1, rs_int (-1) hm1, rs_int 3 h3]
  generalize hp1 : -l / (l ^ 2 + ((1 : ℤ) : ℝ) ^ 2 * ν ^ 2) = p1
  generalize hq1 : -(((1 : ℤ) : ℝ) * ν) / (l ^ 2 + ((1 : ℤ) : ℝ) ^ 2 * ν ^ 2) = q1
  generalize hpm : -l / (l ^ 2 + ((-1 : ℤ) : ℝ) ^ 2 * ν ^ 2) = pm
  generalize hqm : -(((-1 : ℤ) : ℝ) * ν) / (l ^ 2 + ((-1 : ℤ) : ℝ) ^ 2 * ν ^ 2) = qm
  generalize hp3 : -l / (l ^ 2 + ((3 : ℤ) : ℝ) ^ 2 * ν ^ 2) = p3
  generalize hq3 : -(((3 : ℤ) : ℝ) * ν) / (l ^ 2 + ((3 : ℤ) : ℝ) ^ 2 * ν ^ 2) = q3
  simp [ThreeStateThirdOrderGeneral.modalC, ThreeStateThirdOrderGeneral.modalP,
    Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq]
  rw [← hp1, ← hq1, ← hqm, ← hq3]
  have hν2 : 0 < ν ^ 2 := by positivity
  have e1 : l ^ 2 + ν ^ 2 ≠ 0 := by nlinarith [sq_nonneg l]
  have e9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 := by nlinarith [sq_nonneg l]
  push_cast
  field_simp
  ring

/-- **The first-order data of the three-state core of `three_state_re_a2`**:
`a₁ = (B₀₀ + B₁₁)/2 + j(B₁₀ − B₀₁)/2` and `|b₁| = |a|/4`. -/
@[tmio T, powerlib_foundation] theorem three_state_first_order {ν l : ℝ} (hν : ν ≠ 0)
    (B00 B01 B10 B11 β0 β1 γ0 γ1 e a c k : ℝ) :
    (coreData (2 * ν) !![l]
        (fromBlocks !![0, 0; (a : ℂ), 0] !![0; ((a * c : ℝ) : ℂ)] !![((a * k : ℝ) : ℂ), 0] 0)
        (fromBlocks !![B00, B01; B10, B11] !![β0; β1] !![γ0, γ1] !![e])).a1 =
        ⟨(B00 + B11) / 2, (B10 - B01) / 2⟩ ∧
      ‖(coreData (2 * ν) !![l]
        (fromBlocks !![0, 0; (a : ℂ), 0] !![0; ((a * c : ℝ) : ℂ)] !![((a * k : ℝ) : ℂ), 0] 0)
        (fromBlocks !![B00, B01; B10, B11] !![β0; β1] !![γ0, γ1] !![e])).b1‖ = |a| / 4 := by
  obtain ⟨h1, h2, -⟩ := three_state_data (by positivity : (2 * ν) ≠ 0) l
    (fromBlocks !![0, 0; (a : ℂ), 0] !![0; ((a * c : ℝ) : ℂ)] !![((a * k : ℝ) : ℂ), 0] 0)
    (fromBlocks !![B00, B01; B10, B11] !![β0; β1] !![γ0, γ1] !![e])
  refine ⟨?_, ?_⟩
  · rw [h1]; simp [ThreeStateThirdOrderGeneral.modalC]
  · rw [h2]
    have : ThreeStateThirdOrderGeneral.modalP
        ((fromBlocks !![0, 0; (a : ℂ), 0] !![0; ((a * c : ℝ) : ℂ)] !![((a * k : ℝ) : ℂ), 0]
          0 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ).map star)
        ThreeStateThirdOrderGeneral.iq ThreeStateThirdOrderGeneral.ip = -(I * (a : ℂ)) / 4 := by
      simp [ThreeStateThirdOrderGeneral.modalP]
    rw [this, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    norm_num

end powerlib.ParametricResonance.ZeroDamping
