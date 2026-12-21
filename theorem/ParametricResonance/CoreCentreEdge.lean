import theorem.ParametricResonance.CoreZeroDamping
import theorem.ParametricResonance.CriticalBranchFlat
import theorem.ParametricResonance.FourthOrderIdentification
import theorem.ParametricResonance.AllOrdersIdentification

/-! # Zero first-order damping on the centre's edge: the third-order coefficient of `det(I + M)`

`theorem/ParametricResonance/CoreZeroDamping.lean` decides a block core at zero first-order
damping `Re a₁ = 0` inside the centre `|b₁| < |a₁|` by the second-order damping `Re a₂`, and
leaves the edge `|b₁| = |a₁|` open. There the first-order slow flow `G₁ = realify2(a₁, b₁)` has
`tr G₁ = 0` and `det G₁ = |a₁|² − |b₁|² = 0`: it is nilpotent, `G₁² = 0`, so
`N = taylorN T G₁ G₂ = T G₂`, and the critical block of the monodromy is
`M = −(I + εT G₁ + ε² T G₂) + O(ε³)` (`ThirdOrderIdentification.subbundle_blocks`). Its two
multipliers lie near `−1`; with `det M = 1 + ε² T tr G₂ + O(ε³)` the second-order terms of the
discriminant tie (`−4ε²T² det G₁ = 0`), and the decision is the Jury quantity
`det(I + M) = det(εT G₁ + ε² T G₂ + O(ε³)) = ε³ T² mixedDet(G₁, G₂) + O(ε⁴)`, with
`mixedDet(G₁, G₂) = 2 secondM` (`BlockThirdOrderClosedForm.mixedDet_realify2`): the critical block
to third order (its `O(ε³)` remainder), not its third-order coefficient `G₃`, decides.

* Two by two (`edge_jury`): a matrix `P` with `‖P + I + εT M + ε² N‖ ≤ Cε³`, `tr M = det M = 0`:
  `tr N < 0` and `mixedDet(M, N) > 0` make it Schur stable for all small `ε > 0`;
  `mixedDet(M, N) < 0` gives a real eigenvalue `< −1`; `mixedDet(M, N) > 0` alone gives
  `tr² P < 4 det P` (a non-real pair: `tr P + 2 = O(ε²)` while `det(I + P) ≍ ε³`).
* Blocks (`block_edge`): through the Riccati decoupling (`BlockDecoupling.riccati_eventually`,
  `BlockDecoupling.spectrum_decoupled`, `BlockDecoupling.lower_block_inside`), with
  `N = taylorN T G₁ G₂ = T G₂` (`taylorN_of_nilpotent`). With `mixedDet(G₁, G₂) > 0`, whatever
  `tr G₂`, the eigenvalues on or outside the unit circle are one simple non-real pair `μ, μ̄`
  (`BlockDecoupling.charpoly_decoupled_complex`, `FlatBranch.sub_mulVec_eq_zero_of_charpoly`);
  if one of them is known to have modulus one (a conservative subsystem), the spectrum is power
  bounded (`powerBoundedSpectrum_of_pair`).
* Cores (`core_centre_edge`): for `fullN 0 0 ω A_s A₁ B 0 ε` with harmonic data `D`
  (`BlockThirdOrderClosedForm.coreData`), `Re a₁ = 0` and `|b₁| = |a₁|`: `secondM D < 0` gives
  Floquet instability (whatever `Re a₂`), and `Re a₂ < 0` with `secondM D > 0` puts every
  multiplier inside the unit circle, for all small `ε > 0`. With `Re a₂ > 0`, and at every order
  with `Re a₂ = … = Re a_k = 0 < Re a_{k+1}`, the core is unstable
  (`ZeroDamping.core_zero_damping`). With `secondM D > 0` alone the multipliers on or outside the
  unit circle are one simple non-real pair. At every order the first nonzero
  `harmK D n < 0` (`AllOrdersIdentification.harmK`) gives Floquet instability (part 5,
  `real_branch`).
* The next order (`edge_jury_third`, `block_edge_third`): for `Re a₂ = 0` and `secondM D > 0`
  the modulus of the pair is
  `|μ|² = det(P − QX) = 1 + ε³ k + O(ε⁴)`, `k = tr N₃ + T² mixedDet(G₁, G₂)` with
  `N₃ = taylorN3 T G₁ G₂ G₃` (`ThirdOrderIdentification.subbundle_blocks` gives the critical block
  to `O(ε⁴)`; the Riccati solution is `X = O(ε³)`, so the coupling enters only at `ε⁵`). Since
  `G₁² = 0`, `k = T tr G₃ = 2T Re a₃`: `Re a₃ < 0` puts every multiplier inside the unit circle,
  `Re a₃ > 0` gives Floquet instability.
* The modulus at every order (`ZeroDamping.pair_branch`, generic for analytic block families):
  with the effective matrix `F(ε)` of `CriticalBranch.effective_family` (critical block
  `−(I + εF)`) and the Taylor coefficients `τₖ`, `δₖ` of `tr F`, `det F`, `τ₀ = 0` and
  `δ₀ = … = δₙ₋₁ = 0 < δₙ` give `1 + det C − |tr C| = ε² det F > 0` (Jury), so the pair, real or
  not, is decided by `det C = 1 + ∑ₖ (τₖ + δₖ₋₁) εᵏ⁺¹`, i.e. by the first nonzero `τₖ + δₖ₋₁`;
  `δ₀ = … = δₙ₋₁ = 0 > δₙ` gives a real multiplier `< −1` (`real_branch`:
  `det(I + C) = ε² det F < 0` for the critical block `C`). For the cores (parts 4 and 5 of
  `core_centre_edge` and of `physical_centre_edge`) the coefficients are harmonic at every order
  (`AllOrdersIdentification.frame_eq_harmonic`), and `τₖ + δₖ₋₁ = 2T Re a_{k+1}` once
  `Re a₁ = … = Re a_k = 0` (`ZeroDamping.modulus_coeff_harmonic`: the harmonic exponent
  `I + εH = ypolyS (k+1) (εG̃) T` has `det(I + εH) = e^{εT tr G̃} + O(εᵏ⁺²)`,
  `ZeroDamping.det_ypolyS_sub_exp`, Jacobi's formula), while `δₙ = T² harmK D n` on the harmonic
  boundaries (`AllOrdersIdentification.frame_detCoeff_harmonic`; `harmK D 1 = 2 secondM D`,
  `harmK D 2 = thirdK D`, `harmK D 3 = fourthK D`). So with `harmK D 1 = … = harmK D (n−1) = 0
  < harmK D n` (`n = 1`: `secondM D > 0`; `n = 2`: `secondM D = 0 < thirdK D`; …) and
  `Re a₂ = … = Re a_k = 0`, `k ≥ 1`, the sign of `Re a_{k+1}` (`aS D (k+1)`; `a₃ = D.a3`,
  `a₄ = BlockFourthOrderClosedForm.a4 D`, `BlockAllOrdersHarmonic.cS_low`) decides: `< 0` puts
  every multiplier inside the unit circle, `> 0` gives Floquet instability.
* The void second-order test (`edge_jury_fourth`, `block_edge_fourth`; for the cores the case
  `n = 2`, `k = 1` of parts 4 and 5 of `core_centre_edge` and of `physical_centre_edge`): for
  `secondM D = 0` (`mixedDet(G₁, G₂) = 0`)
  the critical block to `O(ε⁴)` gives `det(I + M) = ε⁴ K + O(ε⁵)`,
  `K = det N + T mixedDet(G₁, N₃)` (`ThirdOrder.det_expansion_four`; the Riccati coupling enters
  only at `ε⁵`), and `K = T² thirdK D` with `thirdK = |a₂|² − |b₂|² + 2 Re(a₁ā₃ − b₁b̄₃)`
  (`BlockThirdOrderClosedForm.taylor_third_reduction`). The discriminant
  `(tr P + 2)² − 4 det(I + P)` is `O(ε⁴)` in both terms, so the pair near `−1` may be real; the
  Jury conditions decide directly: `Re a₂ < 0` with `thirdK D > 0` puts every multiplier inside
  the unit circle, `thirdK D < 0` gives a real multiplier `< −1` (Floquet instability).
* Physical coordinates (`physical_centre_edge`), through
  `BlockThirdOrderClosedForm.physical_transfer`.

Scope.
* Generic: real block matrices on `Fin 2 ⊕ Y` (`Y` finite) with the operator `L∞` norm, `T > 0`,
  `ρ(E) < 1`; the cores `BlockAveraging.fullN 0 0 ω A_s A₁ B 0 ε` and the physical systems
  `BlockAveraging.physJ` (`ω > 0`, `T = 2π/ω`, `ρ(e^{TA_s}) < 1`); statements for all
  sufficiently small `ε > 0`.
* `Re aₖ = 0` for every `k ≥ 2` with some `harmK D n > 0` first (no order decides) is the
  flat modulus (`pair_branch_flat`, `core_centre_edge_flat`): `det C = 1` exactly, a simple
  non-real pair on the unit circle, the rest inside. `harmK D n = 0` for every `n` is the flat
  determinant (`det_branch_flat`, `core_centre_edge_det_flat`): `det F ≡ 0`, so `−1` is an
  exact multiplier, and the first nonzero `Re a_{k+1} < 0` keeps every other multiplier inside
  and makes `−1` semisimple (`> 0`: Floquet unstable, `ZeroDamping.core_zero_damping`).
  `harmK D n = 0` and `Re aₖ = 0` for every `n`, `k` is the doubly flat case (`nil_branch_flat`,
  `core_centre_edge_nil_flat`): `tr F ≡ det F ≡ 0`, `F` nilpotent, `−1` a double multiplier, the
  only one on the unit circle, semisimple exactly when every Taylor coefficient of `F` vanishes
  (otherwise a Jordan block; in harmonic data only `tr` and `det` of these coefficients are
  identified, so the criterion is stated on the frame coefficients). The physical-coordinates
  forms of the three flat cases: `physical_centre_edge_flat`. The degenerate edge
  `a₁ = b₁ = 0` (`G₁ = 0`) is included: there `secondM D = 0` and
  `thirdK D = |a₂|² − |b₂|² = det G₂`, so `G₂` decides as `G₁` does at first order (parts 4
  and 5 with `n = 2`, `k = 1`; `ZeroDamping.core_zero_damping` for `Re a₂ > 0`), with the higher
  orders of parts 4 and 5.
* Generic mathematics; no model family.

Source: the open item of `theorem/PowerSystem/Synchronous/FluxDecayPumpedCases.lean` (the
centre's edge `d'² = (η̂ν)²/16` at zero first-order damping) and of
`theorem/ParametricResonance/CoreZeroDamping.lean` (Scope: "`Re a₁ = 0`, `|a₁| = |b₁|` with
`Re a₂ < 0`"); `ThirdOrderIdentification.subbundle_blocks`, `BlockDecoupling.riccati_eventually`,
`Periodic.schurStable_iff_abs_trace_lt`, `Periodic.exists_real_eig_of_lt`,
`Boundary.det_add_fin_two`, `Boundary.abs_mixedDet_le`, `ThirdOrder.det_expansion_four`,
`BlockThirdOrderClosedForm.taylor_third_reduction`, `Criteria.schurStable_fin_two_of_jury`,
`CriticalBranch.effective_family`, `CriticalBranch.eventually_pos_of_tc`,
`AllOrdersIdentification.frame_eq_harmonic`, `AllOrdersIdentification.frame_detCoeff_harmonic`,
`Periodic.hasDerivAt_det`;
the Jury conditions of a real `2 × 2` matrix (Yakubovich–Starzhinskii, *Linear Differential
Equations with Periodic Coefficients*).

Results.
* `edge_jury` — the two by two decision at a nilpotent first-order block.
* `powerBoundedSpectrum_of_pair` — one simple non-real pair, one member of modulus one: a
  power-bounded spectrum.
* `taylorN_of_nilpotent` — `taylorN T G₁ G₂ = T G₂` for `tr G₁ = det G₁ = 0`.
* `edge_jury_third`, `block_edge_third` — the next order for `tr G₂ = 0`, `mixedDet(G₁, G₂) > 0`.
* `edge_jury_fourth`, `block_edge_fourth` — the fourth order for `mixedDet(G₁, G₂) = 0`.
* `real_branch` — a real critical multiplier `< −1` from the first nonzero `δₙ < 0`.
* `pair_branch_flat`, `core_centre_edge_flat` — every modulus coefficient zero with the first
  nonzero `δₙ > 0` (cores: `Re aₖ = 0` for all `k`, the first nonzero `harmK D n > 0`): a simple
  non-real pair on the unit circle, every other multiplier inside.
* `det_branch_flat`, `core_centre_edge_det_flat` — every determinant coefficient zero (cores:
  every `harmK D n = 0`) with the first nonzero trace coefficient negative (cores:
  `Re a_{k+1} < 0`): an exact multiplier `−1`, semisimple, the only one on the unit circle.
* `nil_branch_flat`, `core_centre_edge_nil_flat` — every trace and determinant coefficient zero
  (cores: every `harmK D n` and every `Re aₖ` zero): a double multiplier `−1`, the only one on the
  unit circle, semisimple exactly when the effective matrix vanishes to every order.
* `physical_centre_edge_flat` — the three flat cases in physical coordinates.
* `block_edge` — the block monodromy on the edge.
* `core_centre_edge`, `physical_centre_edge` — cores and physical coordinates.

Corrections.
* The decision on the edge needs no third-order harmonic coefficient: the sign of `secondM`, a
  second-order quantity, decides (the `ε³` coefficient of `det(I + M)` is `T² mixedDet(G₁, G₂)`).
  Only for `Re a₂ = 0`, `secondM > 0` does the higher-order damping enter (the first nonzero
  `Re a_{k+1}`, `k ≥ 2`, at every order), and only for
  `secondM = 0` does `thirdK` (the same quantity as off the edge,
  `BlockThirdOrderClosedForm.core_third_order`) decide.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.CentreEdge

open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator
open BlockThirdOrderClosedForm (coreData taylorN realify2 secondM thirdK)
open ThirdOrderIdentification (subG₁ subG₂)
open Boundary (mixedDet)
open BlockAllOrdersHarmonic (aS)
open AllOrdersIdentification (harmK)

/-! ## Two by two -/

/-- Eventually `ε ≤ 1` and `εK < b`, for `b > 0`, `K ≥ 0`. -/
@[tmio T, powerlib_foundation] private theorem eventually_small {b K : ℝ} (hb : 0 < b)
    (hK : 0 ≤ K) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 ∧ ε * K < b := by
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (div_pos hb (by positivity : 0 < K + 1)))]
    with ε ⟨h0, h1⟩
  refine ⟨(h1.trans_le (min_le_left _ _)).le, ?_⟩
  have h2 := h1.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h2
  nlinarith

/-- The estimates near `−I`: for `‖P + I + εT M + ε² N‖ ≤ Cε³` with `tr M = det M = 0` and
`0 < ε ≤ 1`, `|tr P + 2| ≤ 2(‖N‖ + C)ε`, `|det P − 1 − ε² tr N| ≤ K₃ε³` and
`|det(I + P) − T mixedDet(M, N) ε³| ≤ K₄ε⁴`. -/
@[tmio T, powerlib_foundation] private theorem edge_estimates {M N : Matrix (Fin 2) (Fin 2) ℝ}
    {T C ε : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (htr : M.trace = 0) (hdet : M.det = 0) (hε : 0 < ε)
    (hε1 : ε ≤ 1) {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : ‖P + 1 + (ε * T) • M + ε ^ 2 • N‖ ≤ C * ε ^ 3) :
    |P.trace + 2| ≤ 2 * (‖N‖ + C) * ε ∧
      |P.det - 1 - ε ^ 2 * N.trace| ≤
        (2 * C + T * |mixedDet M N| + (2 * (‖N‖ + C) ^ 2 + 4 * T * ‖M‖ * C)) * ε ^ 3 ∧
      |(1 + P).det - T * mixedDet M N * ε ^ 3| ≤
        (2 * (‖N‖ + C) ^ 2 + 4 * T * ‖M‖ * C) * ε ^ 4 := by
  set R := -(P + 1 + (ε * T) • M + ε ^ 2 • N) with hR
  have hRb : ‖R‖ ≤ C * ε ^ 3 := by rw [hR, norm_neg]; exact hP
  set Y := -(P + 1) with hYdef
  set Z := ε ^ 2 • N + R with hZ
  have hY : Y = (ε * T) • M + Z := by rw [hYdef, hZ, hR]; abel
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hε3 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  have hε4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  have hZb : ‖Z‖ ≤ (‖N‖ + C) * ε ^ 2 := by
    calc ‖Z‖ ≤ ‖ε ^ 2 • N‖ + ‖R‖ := norm_add_le _ _
      _ = ε ^ 2 * ‖N‖ + ‖R‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ε ^ 2 * ‖N‖ + C * ε ^ 2 := by
          gcongr; exact hRb.trans (mul_le_mul_of_nonneg_left hε3 hC)
      _ = (‖N‖ + C) * ε ^ 2 := by ring
  have htrY : Y.trace = ε ^ 2 * N.trace + R.trace := by
    rw [hY, hZ, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr,
      smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
  have hRt := Boundary.abs_trace_fin_two_le R
  have hRt' : |R.trace| ≤ 2 * C * ε ^ 3 := by linarith
  have hdetY : |Y.det - T * mixedDet M N * ε ^ 3| ≤
      (2 * (‖N‖ + C) ^ 2 + 4 * T * ‖M‖ * C) * ε ^ 4 := by
    rw [hY, Boundary.det_add_fin_two, Matrix.det_smul, hdet, mul_zero, zero_add,
      Boundary.mixedDet_smul_left, hZ, Boundary.mixedDet_add_right,
      Boundary.mixedDet_smul_right]
    have hdZ : |Z.det| ≤ 2 * (‖N‖ + C) ^ 2 * ε ^ 4 := by
      calc |Z.det| ≤ 2 * ‖Z‖ ^ 2 := Boundary.abs_det_fin_two_le Z
        _ ≤ 2 * ((‖N‖ + C) * ε ^ 2) ^ 2 := by gcongr
        _ = 2 * (‖N‖ + C) ^ 2 * ε ^ 4 := by ring
    have hmR : |ε * T * mixedDet M R| ≤ 4 * T * ‖M‖ * C * ε ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ε * T)]
      calc ε * T * |mixedDet M R| ≤ ε * T * (4 * (‖M‖ * (C * ε ^ 3))) := by
            gcongr
            exact (Boundary.abs_mixedDet_le M R).trans (by gcongr)
        _ = 4 * T * ‖M‖ * C * ε ^ 4 := by ring
    have e : (ε ^ 2 • N + R).det + ε * T * (ε ^ 2 * mixedDet M N + mixedDet M R) -
        T * mixedDet M N * ε ^ 3 = (ε ^ 2 • N + R).det + ε * T * mixedDet M R := by ring
    rw [e, ← hZ]
    calc |Z.det + ε * T * mixedDet M R| ≤ |Z.det| + |ε * T * mixedDet M R| := abs_add_le _ _
      _ ≤ 2 * (‖N‖ + C) ^ 2 * ε ^ 4 + 4 * T * ‖M‖ * C * ε ^ 4 := add_le_add hdZ hmR
      _ = (2 * (‖N‖ + C) ^ 2 + 4 * T * ‖M‖ * C) * ε ^ 4 := by ring
  have hP' : P = -(1 + Y) := by rw [hYdef]; abel
  have hdetP : P.det = 1 + Y.det + Y.trace := by
    rw [hP', Matrix.det_neg, Fintype.card_fin, ← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ),
      Averaging.det_smul_one_add]
    ring
  have htrP : P.trace = -2 - Y.trace := by
    rw [hP', Matrix.trace_neg, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin]; ring
  have hdet1 : (1 + P).det = Y.det := by
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) + P = -Y by rw [hYdef]; abel, Matrix.det_neg,
      Fintype.card_fin]
    norm_num
  set K₄ := 2 * (‖N‖ + C) ^ 2 + 4 * T * ‖M‖ * C with hK₄
  have hK₄0 : 0 ≤ K₄ := by positivity
  refine ⟨?_, ?_, by rw [hdet1]; exact hdetY⟩
  · rw [htrP, htrY]
    have hN := Boundary.abs_trace_fin_two_le N
    have e : -2 - (ε ^ 2 * N.trace + R.trace) + 2 = -(ε ^ 2 * N.trace + R.trace) := by ring
    rw [e, abs_neg]
    calc |ε ^ 2 * N.trace + R.trace| ≤ |ε ^ 2 * N.trace| + |R.trace| := abs_add_le _ _
      _ = ε ^ 2 * |N.trace| + |R.trace| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ε ^ 2)]
      _ ≤ ε * (2 * ‖N‖) + 2 * C * ε := by
          have h1 : ε ^ 2 * |N.trace| ≤ ε * (2 * ‖N‖) :=
            mul_le_mul hε2 hN (abs_nonneg _) hε.le
          have h2 : 2 * C * ε ^ 3 ≤ 2 * C * ε :=
            mul_le_mul_of_nonneg_left (hε3.trans hε2) (by positivity)
          linarith
      _ = 2 * (‖N‖ + C) * ε := by ring
  · rw [hdetP, htrY]
    have e : 1 + Y.det + (ε ^ 2 * N.trace + R.trace) - 1 - ε ^ 2 * N.trace =
        (Y.det - T * mixedDet M N * ε ^ 3) + T * mixedDet M N * ε ^ 3 + R.trace := by ring
    rw [e]
    have hm : |T * mixedDet M N * ε ^ 3| ≤ T * |mixedDet M N| * ε ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hT, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ε ^ 3)]
    calc |Y.det - T * mixedDet M N * ε ^ 3 + T * mixedDet M N * ε ^ 3 + R.trace| ≤
          |Y.det - T * mixedDet M N * ε ^ 3| + |T * mixedDet M N * ε ^ 3| + |R.trace| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ K₄ * ε ^ 4 + T * |mixedDet M N| * ε ^ 3 + 2 * C * ε ^ 3 := by gcongr
      _ ≤ K₄ * ε ^ 3 + T * |mixedDet M N| * ε ^ 3 + 2 * C * ε ^ 3 := by gcongr
      _ = (2 * C + T * |mixedDet M N| + K₄) * ε ^ 3 := by ring

/-- **The Jury decision at a nilpotent first-order block.** Let `T > 0`, `C ≥ 0` and
`tr M = det M = 0`. For all small `ε > 0`, every real `2 × 2` matrix with
`‖P + I + εT M + ε² N‖ ≤ Cε³` is Schur stable if `tr N < 0` and `mixedDet(M, N) > 0`, and has a
real eigenvalue `< −1` if `mixedDet(M, N) < 0`: `det(I + P) = ε³ T mixedDet(M, N) + O(ε⁴)`. If
`mixedDet(M, N) > 0` it has `tr² P < 4 det P`, a non-real pair (`tr P + 2 = O(ε²)`). -/
@[tmio T, powerlib_foundation] theorem edge_jury {M N : Matrix (Fin 2) (Fin 2) ℝ} {T C : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (htr : M.trace = 0) (hdet : M.det = 0) :
    (N.trace < 0 → 0 < mixedDet M N → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ P : Matrix (Fin 2) (Fin 2) ℝ, ‖P + 1 + (ε * T) • M + ε ^ 2 • N‖ ≤ C * ε ^ 3 →
        LTI.SchurStable P) ∧
    (mixedDet M N < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ P : Matrix (Fin 2) (Fin 2) ℝ, ‖P + 1 + (ε * T) • M + ε ^ 2 • N‖ ≤ C * ε ^ 3 →
        ∃ μ ∈ spectrum ℂ (P.map (algebraMap ℝ ℂ)), 1 < ‖μ‖) ∧
    (0 < mixedDet M N → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ P : Matrix (Fin 2) (Fin 2) ℝ, ‖P + 1 + (ε * T) • M + ε ^ 2 • N‖ ≤ C * ε ^ 3 →
        P.trace ^ 2 < 4 * P.det) := by
  set K₄ := 2 * (‖N‖ + C) ^ 2 + 4 * T * ‖M‖ * C with hK₄
  set K₃ := 2 * C + T * |mixedDet M N| + K₄ with hK₃
  have hK₄0 : 0 ≤ K₄ := by positivity
  have hK₃0 : 0 ≤ K₃ := by positivity
  have hL0 : 0 ≤ 2 * (‖N‖ + C) := by positivity
  have hdet1 : ∀ P : Matrix (Fin 2) (Fin 2) ℝ, (1 + P).det = 1 + P.det + P.trace := fun P => by
    rw [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), Averaging.det_smul_one_add]; ring
  refine ⟨fun hN hm => ?_, fun hm => ?_, fun hm => ?_⟩
  · filter_upwards [eventually_small (neg_pos.2 hN) hK₃0, eventually_small (mul_pos hT hm) hK₄0,
      eventually_small one_pos hL0, self_mem_nhdsWithin] with ε ⟨h1, ha⟩ ⟨_, hb⟩ ⟨_, hc⟩
      (hε : 0 < ε) P hP
    obtain ⟨et, ed, ei⟩ := edge_estimates hT.le hC htr hdet hε h1 hP
    have hε2 : 0 < ε ^ 2 := by positivity
    have hε3 : 0 < ε ^ 3 := by positivity
    have hdlt : P.det < 1 := by
      have := (abs_le.1 ed).2
      have : ε ^ 2 * N.trace + K₃ * ε ^ 3 < 0 := by
        have : ε ^ 2 * (N.trace + ε * K₃) < 0 := mul_neg_of_pos_of_neg hε2 (by linarith)
        nlinarith
      linarith
    have htneg : P.trace < 0 := by
      have := (abs_le.1 et).2
      linarith
    have hipos : 0 < (1 + P).det := by
      have := (abs_le.1 ei).1
      have : 0 < ε ^ 3 * (T * mixedDet M N - ε * K₄) := mul_pos hε3 (by linarith)
      nlinarith
    rw [Periodic.schurStable_iff_abs_trace_lt hdlt, abs_of_neg htneg]
    rw [hdet1] at hipos
    linarith
  · filter_upwards [eventually_small (neg_pos.2 (mul_neg_of_pos_of_neg hT hm)) hK₄0,
      eventually_small one_pos hL0, self_mem_nhdsWithin] with ε ⟨h1, hb⟩ ⟨_, hc⟩
      (hε : 0 < ε) P hP
    obtain ⟨et, -, ei⟩ := edge_estimates hT.le hC htr hdet hε h1 hP
    have hε3 : 0 < ε ^ 3 := by positivity
    have htneg : P.trace < 0 := by
      have := (abs_le.1 et).2
      linarith
    have hineg : (1 + P).det < 0 := by
      have := (abs_le.1 ei).2
      have : ε ^ 3 * (T * mixedDet M N + ε * K₄) < 0 := mul_neg_of_pos_of_neg hε3 (by linarith)
      nlinarith
    rw [hdet1] at hineg
    obtain ⟨r, hr, hr1⟩ := Periodic.exists_real_eig_of_lt (P := P)
      (by rw [abs_of_neg htneg]; linarith)
    exact ⟨r, hr, by rw [Complex.norm_real, Real.norm_eq_abs]; exact hr1⟩
  · set a := 2 * C + |N.trace| with ha
    filter_upwards [eventually_small (mul_pos hT hm) (by positivity : 0 ≤ a ^ 2 / 4 + K₄),
      self_mem_nhdsWithin] with ε ⟨h1, hb⟩ (hε : 0 < ε) P hP
    obtain ⟨-, -, ei⟩ := edge_estimates hT.le hC htr hdet hε h1 hP
    have hε2 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le h1 (by norm_num)
    have htrP : P.trace + 2 =
        (P + 1 + (ε * T) • M + ε ^ 2 • N).trace - ε ^ 2 * N.trace := by
      rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, htr, Matrix.trace_one]
      simp
    have hZ := Boundary.abs_trace_fin_two_le (P + 1 + (ε * T) • M + ε ^ 2 • N)
    have hA : |P.trace + 2| ≤ a * ε ^ 2 := by
      rw [htrP]
      calc |(P + 1 + (ε * T) • M + ε ^ 2 • N).trace - ε ^ 2 * N.trace|
          ≤ |(P + 1 + (ε * T) • M + ε ^ 2 • N).trace| + |ε ^ 2 * N.trace| := abs_sub _ _
        _ ≤ 2 * (C * ε ^ 3) + ε ^ 2 * |N.trace| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ε ^ 2)]
            linarith
        _ ≤ a * ε ^ 2 := by
            rw [ha]
            nlinarith [mul_le_mul_of_nonneg_left hε2 hC]
    have hsq : (P.trace + 2) ^ 2 ≤ (a * ε ^ 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hA 2
    have hlow := (abs_le.1 ei).1
    rw [hdet1] at hlow
    have hε3 : 0 < ε ^ 3 := by positivity
    have hgap : 0 < ε ^ 3 * (T * mixedDet M N - ε * (a ^ 2 / 4 + K₄)) :=
      mul_pos hε3 (by linarith)
    nlinarith

/-- **The next order at a nilpotent first-order block with traceless second order.** Let
`T > 0`, `C ≥ 0`, `tr M = det M = 0`, `tr N = 0` and `mixedDet(M, N) > 0`. For all small `ε > 0`
every real `2 × 2` matrix with `‖P + I + εT M + ε² N + ε³ N₃‖ ≤ Cε⁴` has a non-real pair of
eigenvalues (`edge_jury`) with `|μ|² = det P = 1 + ε³ k + O(ε⁴)`, `k = tr N₃ + T mixedDet(M, N)`:
`k < 0` makes it Schur stable, `k > 0` gives an eigenvalue of modulus `> 1`. -/
@[tmio T, powerlib_foundation] theorem edge_jury_third {M N N₃ : Matrix (Fin 2) (Fin 2) ℝ}
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (htr : M.trace = 0) (hdet : M.det = 0)
    (htrN : N.trace = 0) (hm : 0 < mixedDet M N) :
    (N₃.trace + T * mixedDet M N < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ P : Matrix (Fin 2) (Fin 2) ℝ,
        ‖P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 → LTI.SchurStable P) ∧
    (0 < N₃.trace + T * mixedDet M N → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ P : Matrix (Fin 2) (Fin 2) ℝ,
        ‖P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 →
          ∃ μ ∈ spectrum ℂ (P.map (algebraMap ℝ ℂ)), 1 < ‖μ‖) := by
  set k := N₃.trace + T * mixedDet M N with hk
  set K := 2 * (‖N‖ + ‖N₃‖ + C) ^ 2 + 4 * T * ‖M‖ * C + 4 * T * ‖M‖ * ‖N₃‖ + 2 * C with hK
  have hK0 : 0 ≤ K := by positivity
  -- the third-order remainder implies the second-order one
  have h3 : ∀ ε, 0 < ε → ε ≤ 1 → ∀ P : Matrix (Fin 2) (Fin 2) ℝ,
      ‖P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 →
      ‖P + 1 + (ε * T) • M + ε ^ 2 • N‖ ≤ (C + ‖N₃‖) * ε ^ 3 := by
    intro ε hε h1 P hP
    have hε4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le h1 (by norm_num)
    have e : P + 1 + (ε * T) • M + ε ^ 2 • N =
        (P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃) - ε ^ 3 • N₃ := by abel
    rw [e]
    calc ‖(P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃) - ε ^ 3 • N₃‖
        ≤ ‖P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃‖ + ‖ε ^ 3 • N₃‖ := norm_sub_le _ _
      _ ≤ C * ε ^ 4 + ε ^ 3 * ‖N₃‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
      _ ≤ (C + ‖N₃‖) * ε ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hε4 hC]
  -- the determinant to third order
  have hdetP : ∀ ε, 0 < ε → ε ≤ 1 → ∀ P : Matrix (Fin 2) (Fin 2) ℝ,
      ‖P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 →
      |P.det - 1 - k * ε ^ 3| ≤ K * ε ^ 4 := by
    intro ε hε h1 P hP
    have hP' : ‖P + 1 + (ε * T) • M + ε ^ 2 • (N + ε • N₃)‖ ≤ (C * ε) * ε ^ 3 := by
      have e : P + 1 + (ε * T) • M + ε ^ 2 • (N + ε • N₃) =
          P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃ := by
        rw [smul_add, smul_smul, ← pow_succ, ← add_assoc]
      rw [e]
      calc _ ≤ C * ε ^ 4 := hP
        _ = (C * ε) * ε ^ 3 := by ring
    obtain ⟨-, -, ei⟩ := edge_estimates hT.le (by positivity) htr hdet hε h1 hP'
    have hN' : ‖N + ε • N₃‖ ≤ ‖N‖ + ‖N₃‖ := by
      calc ‖N + ε • N₃‖ ≤ ‖N‖ + ‖ε • N₃‖ := norm_add_le _ _
        _ = ‖N‖ + ε * ‖N₃‖ := by rw [norm_smul, Real.norm_of_nonneg hε.le]
        _ ≤ ‖N‖ + ‖N₃‖ := by nlinarith [norm_nonneg N₃]
    have hb1 : 2 * (‖N + ε • N₃‖ + C * ε) ^ 2 + 4 * T * ‖M‖ * (C * ε) ≤
        2 * (‖N‖ + ‖N₃‖ + C) ^ 2 + 4 * T * ‖M‖ * C := by
      have hCe : C * ε ≤ C := by nlinarith
      have h0 : 0 ≤ ‖N + ε • N₃‖ + C * ε := by positivity
      have : ‖N + ε • N₃‖ + C * ε ≤ ‖N‖ + ‖N₃‖ + C := by linarith
      have := pow_le_pow_left₀ h0 this 2
      have : 4 * T * ‖M‖ * (C * ε) ≤ 4 * T * ‖M‖ * C :=
        mul_le_mul_of_nonneg_left hCe (by positivity)
      linarith
    have htrP : P.trace = -2 + (P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃).trace -
        ε ^ 3 * N₃.trace := by
      rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, htr, htrN, Matrix.trace_one]
      simp
      ring
    have hRt := Boundary.abs_trace_fin_two_le (P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃)
    have hdet1 : (1 + P).det = 1 + P.det + P.trace := by
      rw [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), Averaging.det_smul_one_add]; ring
    have hmix : mixedDet M (N + ε • N₃) = mixedDet M N + ε * mixedDet M N₃ := by
      rw [Boundary.mixedDet_add_right, Boundary.mixedDet_smul_right]
    have hmN3 : |T * ε ^ 4 * mixedDet M N₃| ≤ 4 * T * ‖M‖ * ‖N₃‖ * ε ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ T * ε ^ 4)]
      calc T * ε ^ 4 * |mixedDet M N₃| ≤ T * ε ^ 4 * (4 * (‖M‖ * ‖N₃‖)) :=
            mul_le_mul_of_nonneg_left (Boundary.abs_mixedDet_le M N₃) (by positivity)
        _ = 4 * T * ‖M‖ * ‖N₃‖ * ε ^ 4 := by ring
    have e : P.det - 1 - k * ε ^ 3 = ((1 + P).det - T * mixedDet M (N + ε • N₃) * ε ^ 3) +
        T * ε ^ 4 * mixedDet M N₃ -
          (P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃).trace := by
      rw [hdet1, hmix, htrP, hk]; ring
    rw [e]
    have hε4 : 0 ≤ ε ^ 4 := by positivity
    have hb1' := mul_le_mul_of_nonneg_right hb1 hε4
    have hKe : K * ε ^ 4 = (2 * (‖N‖ + ‖N₃‖ + C) ^ 2 + 4 * T * ‖M‖ * C) * ε ^ 4 +
        4 * T * ‖M‖ * ‖N₃‖ * ε ^ 4 + 2 * (C * ε ^ 4) := by rw [hK]; ring
    calc _ ≤ |(1 + P).det - T * mixedDet M (N + ε • N₃) * ε ^ 3| +
          |T * ε ^ 4 * mixedDet M N₃| +
            |(P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃).trace| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ K * ε ^ 4 := by rw [hKe]; linarith
  obtain ⟨-, -, hpr⟩ := edge_jury hT (by positivity : (0 : ℝ) ≤ C + ‖N₃‖) htr hdet (N := N)
  refine ⟨fun hneg => ?_, fun hpos => ?_⟩
  · filter_upwards [hpr hm, eventually_small (neg_pos.2 hneg) hK0, self_mem_nhdsWithin] with
      ε hε ⟨h1, hb⟩ (hε0 : 0 < ε) P hP
    have hq := hε P (h3 ε hε0 h1 P hP)
    have hd := (abs_le.1 (hdetP ε hε0 h1 P hP)).2
    have hε3 : 0 < ε ^ 3 := by positivity
    have hdlt : P.det < 1 := by
      have : ε ^ 3 * (k + ε * K) < 0 := mul_neg_of_pos_of_neg hε3 (by linarith)
      nlinarith
    rw [Periodic.schurStable_iff_abs_trace_lt hdlt]
    have hd0 : 0 < 1 + P.det := by have := sq_nonneg P.trace; linarith
    have hsq : P.trace ^ 2 < (1 + P.det) ^ 2 := by
      have := sq_nonneg (1 - P.det)
      have e : (1 + P.det) ^ 2 = 4 * P.det + (1 - P.det) ^ 2 := by ring
      linarith
    exact abs_lt_of_sq_lt_sq hsq hd0.le
  · filter_upwards [hpr hm, eventually_small hpos hK0, self_mem_nhdsWithin] with
      ε hε ⟨h1, hb⟩ (hε0 : 0 < ε) P hP
    have hq := hε P (h3 ε hε0 h1 P hP)
    have hd := (abs_le.1 (hdetP ε hε0 h1 P hP)).1
    have hε3 : 0 < ε ^ 3 := by positivity
    have hdgt : 1 < P.det := by
      have : 0 < ε ^ 3 * (k - ε * K) := mul_pos hε3 (by linarith)
      nlinarith
    set τ := P.trace with hτ
    have hs : 0 ≤ P.det - τ ^ 2 / 4 := by linarith
    set s := Real.sqrt (P.det - τ ^ 2 / 4) with hsdef
    have hs2 : s ^ 2 = P.det - τ ^ 2 / 4 := Real.sq_sqrt hs
    refine ⟨⟨τ / 2, s⟩, Periodic.mem_spectrum_iff_root.2 ?_, ?_⟩
    · apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, ← hτ] <;> nlinarith
    · by_contra hle
      rw [not_lt] at hle
      have h2 : ‖(⟨τ / 2, s⟩ : ℂ)‖ ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hle 2
        simpa using this
      rw [Complex.sq_norm, Complex.normSq_mk] at h2
      have e : s * s = s ^ 2 := by ring
      linarith

/-- **The fourth order at a nilpotent first-order block with `mixedDet(M, N) = 0`.** Let
`T > 0`, `C ≥ 0`, `tr M = det M = 0` and `mixedDet(M, N) = 0`. For all small `ε > 0` every real
`2 × 2` matrix with `‖P + I + εT M + ε² N + ε³ N₃‖ ≤ Cε⁴` has
`det(I + P) = ε⁴ K + O(ε⁵)`, `K = det N + T mixedDet(M, N₃)` (`ThirdOrder.det_expansion_four`):
`tr N < 0` and `K > 0` make it Schur stable, and `K < 0` gives a real eigenvalue `< −1`. The
discriminant `tr² P − 4 det P = (tr P + 2)² − 4 det(I + P)` has no fixed sign at this order (both
terms are `O(ε⁴)`): the pair near `−1` may be real, and the Jury conditions decide directly. -/
@[tmio T, powerlib_foundation] theorem edge_jury_fourth {M N N₃ : Matrix (Fin 2) (Fin 2) ℝ}
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) (htr : M.trace = 0) (hdet : M.det = 0)
    (hm : mixedDet M N = 0) :
    (N.trace < 0 → 0 < N.det + T * mixedDet M N₃ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ P : Matrix (Fin 2) (Fin 2) ℝ,
        ‖P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 → LTI.SchurStable P) ∧
    (N.det + T * mixedDet M N₃ < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ P : Matrix (Fin 2) (Fin 2) ℝ,
        ‖P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 →
          ∃ μ ∈ spectrum ℂ (P.map (algebraMap ℝ ℂ)), 1 < ‖μ‖) := by
  set K := N.det + T * mixedDet M N₃ with hK
  set C₅ := 2 * (‖N₃‖ + C) ^ 2 + 4 * ‖N‖ * (‖N₃‖ + C) + 4 * T * ‖M‖ * C with hC₅
  have hC₅0 : 0 ≤ C₅ := by positivity
  set C₃ := C + ‖N₃‖ with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  set K₃ := 2 * C₃ + T * |mixedDet M N| + (2 * (‖N‖ + C₃) ^ 2 + 4 * T * ‖M‖ * C₃) with hK₃
  have hK₃0 : 0 ≤ K₃ := by positivity
  have hL0 : 0 ≤ 2 * (‖N‖ + C₃) := by positivity
  -- the third-order remainder implies the second-order one
  have h3 : ∀ ε, 0 < ε → ε ≤ 1 → ∀ P : Matrix (Fin 2) (Fin 2) ℝ,
      ‖P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 →
      ‖P + 1 + (ε * T) • M + ε ^ 2 • N‖ ≤ C₃ * ε ^ 3 := by
    intro ε hε h1 P hP
    have hε4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le h1 (by norm_num)
    have e : P + 1 + (ε * T) • M + ε ^ 2 • N =
        (P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃) - ε ^ 3 • N₃ := by abel
    rw [e]
    calc ‖(P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃) - ε ^ 3 • N₃‖
        ≤ ‖P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃‖ + ‖ε ^ 3 • N₃‖ := norm_sub_le _ _
      _ ≤ C * ε ^ 4 + ε ^ 3 * ‖N₃‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
      _ ≤ C₃ * ε ^ 3 := by rw [hC₃]; nlinarith [mul_le_mul_of_nonneg_left hε4 hC]
  -- `det(I + P) = ε⁴ K + O(ε⁵)`
  have h4 : ∀ ε, 0 < ε → ε ≤ 1 → ∀ P : Matrix (Fin 2) (Fin 2) ℝ,
      ‖P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 →
      |(1 + P).det - K * ε ^ 4| ≤ C₅ * ε ^ 5 := by
    intro ε hε h1 P hP
    set R := -(P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃) with hR
    have hRb : ‖R‖ ≤ C * ε ^ 4 := by rw [hR, norm_neg]; exact hP
    have h := ThirdOrder.det_expansion_four (M := M) (N₂ := N) (N₃ := N₃) hT.le hC hε.le h1 hRb
    have e : (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃ + R = -(1 + P) := by rw [hR]; abel
    have hd : (-(1 + P)).det = (1 + P).det := by
      rw [Matrix.det_neg, Fintype.card_fin]; norm_num
    rw [e, hd, hdet, hm] at h
    have e2 : T ^ 2 * 0 * ε ^ 2 + T * 0 * ε ^ 3 + K * ε ^ 4 = K * ε ^ 4 := by ring
    rwa [e2] at h
  have hdet1 : ∀ P : Matrix (Fin 2) (Fin 2) ℝ, (1 + P).det = 1 + P.det + P.trace := fun P => by
    rw [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), Averaging.det_smul_one_add]; ring
  refine ⟨fun hN hKp => ?_, fun hKn => ?_⟩
  · filter_upwards [eventually_small (neg_pos.2 hN) hK₃0, eventually_small hKp hC₅0,
      eventually_small one_pos hL0, self_mem_nhdsWithin] with ε ⟨h1, ha⟩ ⟨_, hb⟩ ⟨_, hc⟩
      (hε : 0 < ε) P hP
    obtain ⟨et, ed, -⟩ := edge_estimates hT.le hC₃0 htr hdet hε h1 (h3 ε hε h1 P hP)
    have hε2 : 0 < ε ^ 2 := by positivity
    have hε4 : 0 < ε ^ 4 := by positivity
    have hdlt : P.det < 1 := by
      have := (abs_le.1 ed).2
      have : ε ^ 2 * N.trace + K₃ * ε ^ 3 < 0 := by
        have : ε ^ 2 * (N.trace + ε * K₃) < 0 := mul_neg_of_pos_of_neg hε2 (by linarith)
        nlinarith
      linarith
    have htneg : P.trace < 0 := by
      have := (abs_le.1 et).2
      linarith
    have hipos : 0 < (1 + P).det := by
      have := (abs_le.1 (h4 ε hε h1 P hP)).1
      have : 0 < ε ^ 4 * (K - ε * C₅) := mul_pos hε4 (by linarith)
      nlinarith
    have e1 : (1 - P).det = (1 + P).det - 2 * P.trace := by
      simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
    exact Criteria.schurStable_fin_two_of_jury hdlt (by rw [e1]; linarith) hipos
  · filter_upwards [eventually_small (neg_pos.2 hKn) hC₅0, eventually_small one_pos hL0,
      self_mem_nhdsWithin] with ε ⟨h1, hb⟩ ⟨_, hc⟩ (hε : 0 < ε) P hP
    obtain ⟨et, -, -⟩ := edge_estimates hT.le hC₃0 htr hdet hε h1 (h3 ε hε h1 P hP)
    have hε4 : 0 < ε ^ 4 := by positivity
    have htneg : P.trace < 0 := by
      have := (abs_le.1 et).2
      linarith
    have hineg : (1 + P).det < 0 := by
      have := (abs_le.1 (h4 ε hε h1 P hP)).2
      have : ε ^ 4 * (K + ε * C₅) < 0 := mul_neg_of_pos_of_neg hε4 (by linarith)
      nlinarith
    rw [hdet1] at hineg
    obtain ⟨r, hr, hr1⟩ := Periodic.exists_real_eig_of_lt (P := P)
      (by rw [abs_of_neg htneg]; linarith)
    exact ⟨r, hr, by rw [Complex.norm_real, Real.norm_eq_abs]; exact hr1⟩

/-- A nilpotent first-order block: `tr G₁ = det G₁ = 0` gives `taylorN T G₁ G₂ = T G₂`. -/
@[tmio T, powerlib_foundation] theorem taylorN_of_nilpotent (T : ℝ)
    {G₁ : Matrix (Fin 2) (Fin 2) ℝ} (G₂ : Matrix (Fin 2) (Fin 2) ℝ) (htr : G₁.trace = 0)
    (hdet : G₁.det = 0) : taylorN T G₁ G₂ = T • G₂ := by
  have h := Criteria.sq_eq_trace_smul_sub_det_smul_fin_two G₁
  rw [htr, hdet, zero_smul, zero_smul, sub_zero, sq] at h
  rw [BlockThirdOrderClosedForm.taylorN, h, smul_zero, add_zero]

/-! ## Blocks -/

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **A decoupled real matrix whose critical block has non-real eigenvalues.** If
`charpoly Φ = charpoly P · charpoly S` (complexified), `tr P² < 4 det P` and every eigenvalue of
`S` lies inside the unit circle, then every eigenvalue `μ` of `Φ` with `|μ| ≥ 1` is non-real, the
only other such eigenvalue is `μ̄`, and `μ` is semisimple (a simple root of `charpoly Φ`). -/
@[tmio T, powerlib_foundation] private theorem pair_of_split
    {Φ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ} {S : Matrix Y Y ℝ}
    (hcp : (Φ.map (algebraMap ℝ ℂ)).charpoly =
      (P.map (algebraMap ℝ ℂ)).charpoly * (S.map (algebraMap ℝ ℂ)).charpoly)
    (hP : P.trace ^ 2 < 4 * P.det)
    (hS : ∀ μ ∈ spectrum ℂ (S.map (algebraMap ℝ ℂ)), ‖μ‖ < 1) :
    ∀ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ → μ.im ≠ 0 ∧
      (∀ μ' ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), 1 ≤ ‖μ'‖ → μ' = μ ∨ μ' = star μ) ∧
      ∀ v : Fin 2 ⊕ Y → ℂ, (Φ.map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
        (Φ.map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0 := by
  -- an eigenvalue of `Φ` outside the open unit disc is a root of the critical quadratic
  have hroot : ∀ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ →
      μ ^ 2 - (P.trace : ℂ) * μ + (P.det : ℂ) = 0 ∧
        (S.map (algebraMap ℝ ℂ)).charpoly.eval μ ≠ 0 := by
    intro μ hμ h1
    have hSn : (S.map (algebraMap ℝ ℂ)).charpoly.eval μ ≠ 0 := fun h =>
      absurd (hS μ (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr h)) (not_lt.2 h1)
    have h := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ
    rw [Polynomial.IsRoot, hcp, Polynomial.eval_mul] at h
    exact ⟨Periodic.mem_spectrum_iff_root.mp (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      ((mul_eq_zero.mp h).resolve_right hSn)), hSn⟩
  -- a root of the critical quadratic is non-real, with `2 Re μ = tr P`
  have hnr : ∀ μ : ℂ, μ ^ 2 - (P.trace : ℂ) * μ + (P.det : ℂ) = 0 →
      μ.im ≠ 0 ∧ 2 * μ.re = P.trace := by
    intro μ h
    have hre := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp [pow_two, Complex.mul_re, Complex.mul_im] at hre hi
    have him : μ.im ≠ 0 := by
      intro h0
      rw [h0] at hre
      nlinarith [sq_nonneg (2 * μ.re - P.trace)]
    refine ⟨him, ?_⟩
    have : μ.im * (2 * μ.re - P.trace) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left him]
  intro μ hμ h1
  obtain ⟨hq, hSn⟩ := hroot μ hμ h1
  obtain ⟨him, hre2⟩ := hnr μ hq
  refine ⟨him, fun μ' hμ' h1' => ?_, fun v hv => ?_⟩
  · have hq' := (hroot μ' hμ' h1').1
    have hfac : (μ' - μ) * (μ' - ((P.trace : ℂ) - μ)) = 0 := by
      linear_combination hq' - hq
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · right
      rw [sub_eq_zero.mp h]
      apply Complex.ext
      · simp; linarith
      · simp
  · have hmn : μ * star μ = (P.det : ℂ) := by
      have hn := Periodic.sq_norm_eq_det_of_im_ne_zero
        (Periodic.mem_spectrum_iff_root.mpr hq) him
      rw [show star μ = (starRingEnd ℂ) μ from rfl, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hn]
    have hsum : μ + star μ = (P.trace : ℂ) := by
      apply Complex.ext
      · simp; linarith
      · simp
    have hPc : (P.map (algebraMap ℝ ℂ)).charpoly =
        (Polynomial.X - Polynomial.C μ) * (Polynomial.X - Polynomial.C (star μ)) := by
      rw [Matrix.charpoly_map, Matrix.charpoly_fin_two]
      have e : (Polynomial.X - Polynomial.C μ) * (Polynomial.X - Polynomial.C (star μ)) =
          Polynomial.X ^ 2 - Polynomial.C (μ + star μ) * Polynomial.X +
            Polynomial.C (μ * star μ) := by
        rw [Polynomial.C_add, Polynomial.C_mul]; ring
      rw [e, hsum, hmn]
      simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul]
    refine FlatBranch.sub_mulVec_eq_zero_of_charpoly
      (q := (Polynomial.X - Polynomial.C (star μ)) * (S.map (algebraMap ℝ ℂ)).charpoly)
      (by rw [hcp, hPc, mul_assoc]) ?_ hv
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine mul_ne_zero (fun h => him ?_) hSn
    have := congrArg Complex.im h
    simp at this
    linarith

/-- **The block monodromy on the centre's edge.** Let `ρ(E) < 1`, `T > 0`, `C ≥ 0` and
`tr G₁ = det G₁ = 0`. For all small `ε > 0` and every block matrix with
`‖P + I + εT G₁ + ε² taylorN T G₁ G₂‖ ≤ Cε³`, `‖Q‖ ≤ Cε²`, `‖R‖ ≤ Cε³`, `‖S − E‖ ≤ Cε`:
`tr G₂ < 0` and `mixedDet(G₁, G₂) > 0` put every eigenvalue inside the unit circle,
`mixedDet(G₁, G₂) < 0` gives an eigenvalue of modulus `> 1`, and `mixedDet(G₁, G₂) > 0` alone
makes every eigenvalue `μ` with `|μ| ≥ 1` non-real and semisimple, with `μ̄` the only other
one. -/
@[tmio T, powerlib_foundation] theorem block_edge {T : ℝ} (hT : 0 < T)
    {G₁ G₂ : Matrix (Fin 2) (Fin 2) ℝ} (htr : G₁.trace = 0) (hdet : G₁.det = 0)
    {E : Matrix Y Y ℝ} (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) {C : ℝ}
    (hC : 0 ≤ C) :
    (G₂.trace < 0 → 0 < mixedDet G₁ G₂ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • taylorN T G₁ G₂‖ ≤ C * ε ^ 3 → ‖Q‖ ≤ C * ε ^ 2 →
      ‖R‖ ≤ C * ε ^ 3 → ‖S - E‖ ≤ C * ε →
      ∀ μ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), ‖μ‖ < 1) ∧
    (mixedDet G₁ G₂ < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • taylorN T G₁ G₂‖ ≤ C * ε ^ 3 → ‖Q‖ ≤ C * ε ^ 2 →
      ‖R‖ ≤ C * ε ^ 3 → ‖S - E‖ ≤ C * ε →
      ∃ μ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), 1 < ‖μ‖) ∧
    (0 < mixedDet G₁ G₂ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • taylorN T G₁ G₂‖ ≤ C * ε ^ 3 → ‖Q‖ ≤ C * ε ^ 2 →
      ‖R‖ ≤ C * ε ^ 3 → ‖S - E‖ ≤ C * ε →
      ∀ μ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ → μ.im ≠ 0 ∧
        (∀ μ' ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ'‖ →
          μ' = μ ∨ μ' = star μ) ∧
        ∀ v : Fin 2 ⊕ Y → ℂ,
          ((fromBlocks P Q R S).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
            ((fromBlocks P Q R S).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0) := by
  set N := taylorN T G₁ G₂ with hN
  have hNe : N = T • G₂ := taylorN_of_nilpotent T G₂ htr hdet
  have hNtr : N.trace = T * G₂.trace := by rw [hNe, Matrix.trace_smul, smul_eq_mul]
  have hNm : mixedDet G₁ N = T * mixedDet G₁ G₂ := by
    rw [hNe, Boundary.mixedDet_smul_right]
  set g := ‖G₁‖ with hg
  set nN := ‖N‖ with hnN
  obtain ⟨κ, ε₀, hκ, hε₀, -, hric⟩ := BlockDecoupling.riccati_eventually (Z := Fin 2) hρ
    (a := C + T * g + nN) (q := C) (b := C) (s := C) (by positivity) hC hC hC
  set C' := C + 2 * κ * C ^ 2 with hC'
  have hC'0 : 0 ≤ C' := by positivity
  -- the decoupled critical block keeps the expansion, the lower block stays near `E`
  have hdec : ∀ ε, 0 < ε → ε ≤ min 1 ε₀ →
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • N‖ ≤ C * ε ^ 3 → ‖Q‖ ≤ C * ε ^ 2 →
      ‖R‖ ≤ C * ε ^ 3 → ‖S - E‖ ≤ C * ε →
      ∃ X : Matrix Y (Fin 2) ℝ, S * X - X * P = R - X * Q * X ∧
        ‖(P - Q * X) + 1 + (ε * T) • G₁ + ε ^ 2 • N‖ ≤ C' * ε ^ 3 ∧
        ‖S + X * Q - E‖ ≤ C' * ε := by
    intro ε hε hε₁ P Q R S hP hQ hR hS
    have hε1 : ε ≤ 1 := hε₁.trans (min_le_left _ _)
    have hεε₀ : ε ≤ ε₀ := hε₁.trans (min_le_right _ _)
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hε3 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
    have hP1 : ‖P + 1‖ ≤ (C + T * g + nN) * ε := by
      have e : P + 1 = (P + 1 + (ε * T) • G₁ + ε ^ 2 • N) - ((ε * T) • G₁ + ε ^ 2 • N) := by
        abel
      have h2 := norm_add_le ((ε * T) • G₁) (ε ^ 2 • N)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)] at h2
      have h1 := norm_sub_le (P + 1 + (ε * T) • G₁ + ε ^ 2 • N) ((ε * T) • G₁ + ε ^ 2 • N)
      rw [← e] at h1
      have h3 : C * ε ^ 3 ≤ C * ε := mul_le_mul_of_nonneg_left (hε3.trans hε2) hC
      have h4 : ε ^ 2 * nN ≤ ε * nN := mul_le_mul_of_nonneg_right hε2 (norm_nonneg _)
      nlinarith
    obtain ⟨-, -, X, hX, hXb⟩ := hric ε hε hεε₀ P Q R S hP1 (hQ.trans (by nlinarith))
      (hR.trans (by nlinarith)) hS
    have hQX : ‖Q * X‖ ≤ 2 * κ * C ^ 2 * ε ^ 3 :=
      calc ‖Q * X‖ ≤ ‖Q‖ * ‖X‖ := Matrix.linfty_opNorm_mul Q X
        _ ≤ (C * ε ^ 2) * (2 * κ * C * ε) := mul_le_mul hQ hXb (norm_nonneg _) (by positivity)
        _ = 2 * κ * C ^ 2 * ε ^ 3 := by ring
    have hXQ : ‖X * Q‖ ≤ 2 * κ * C ^ 2 * ε ^ 3 :=
      calc ‖X * Q‖ ≤ ‖X‖ * ‖Q‖ := Matrix.linfty_opNorm_mul X Q
        _ ≤ (2 * κ * C * ε) * (C * ε ^ 2) := mul_le_mul hXb hQ (norm_nonneg _) (by positivity)
        _ = 2 * κ * C ^ 2 * ε ^ 3 := by ring
    refine ⟨X, hX, ?_, ?_⟩
    · have e : (P - Q * X) + 1 + (ε * T) • G₁ + ε ^ 2 • N =
          (P + 1 + (ε * T) • G₁ + ε ^ 2 • N) - Q * X := by abel
      rw [e]
      calc ‖(P + 1 + (ε * T) • G₁ + ε ^ 2 • N) - Q * X‖ ≤
            ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • N‖ + ‖Q * X‖ := norm_sub_le _ _
        _ ≤ C * ε ^ 3 + 2 * κ * C ^ 2 * ε ^ 3 := add_le_add hP hQX
        _ = C' * ε ^ 3 := by rw [hC']; ring
    · have e : S + X * Q - E = (S - E) + X * Q := by abel
      rw [e]
      have h3 : 2 * κ * C ^ 2 * ε ^ 3 ≤ 2 * κ * C ^ 2 * ε :=
        mul_le_mul_of_nonneg_left (hε3.trans hε2) (by positivity)
      calc ‖(S - E) + X * Q‖ ≤ ‖S - E‖ + ‖X * Q‖ := norm_add_le _ _
        _ ≤ C * ε + 2 * κ * C ^ 2 * ε := by linarith
        _ = C' * ε := by rw [hC']; ring
  have hmin : 0 < min 1 ε₀ := lt_min one_pos hε₀
  obtain ⟨st, un, pr⟩ := edge_jury hT hC'0 htr hdet (N := N)
  refine ⟨fun hneg hpos => ?_, fun hneg => ?_, fun hpos => ?_⟩
  · obtain ⟨c, η, -, hc1, hη, hin⟩ := BlockDecoupling.lower_block_inside hρ
    have hst := st (by rw [hNtr]; exact mul_neg_of_pos_of_neg hT hneg)
      (by rw [hNm]; exact mul_pos hT hpos)
    filter_upwards [hst, Ioo_mem_nhdsGT (lt_min hmin (div_pos hη (by positivity :
      (0 : ℝ) < C' + 1)))] with ε hε ⟨h0, h1⟩
    intro P Q R S hP hQ hR hS μ hμ
    have hε₁ : ε ≤ min 1 ε₀ := (h1.trans_le (min_le_left _ _)).le
    have hεη : ε * (C' + 1) < η := by
      have := h1.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ (by positivity)] at this
    obtain ⟨X, hX, hPX, hSX⟩ := hdec ε h0 hε₁ P Q R S hP hQ hR hS
    rw [BlockDecoupling.spectrum_decoupled P Q R S hX] at hμ
    rcases hμ with hμ | hμ
    · obtain ⟨v, hv, hMv⟩ := LTI.mem_spectrum_iff_exists_eigvec.mp hμ
      exact hε _ hPX μ v hv hMv
    · have hSη : ‖S + X * Q - E‖ ≤ η := by nlinarith
      exact (hin _ hSη μ hμ).trans hc1
  · have hun := un (by rw [hNm]; exact mul_neg_of_pos_of_neg hT hneg)
    filter_upwards [hun, Ioo_mem_nhdsGT hmin] with ε hε ⟨h0, h1⟩
    intro P Q R S hP hQ hR hS
    obtain ⟨X, hX, hPX, -⟩ := hdec ε h0 h1.le P Q R S hP hQ hR hS
    obtain ⟨μ, hμ, h1⟩ := hε _ hPX
    exact ⟨μ, by rw [BlockDecoupling.spectrum_decoupled P Q R S hX]; exact Or.inl hμ, h1⟩
  · obtain ⟨c, η, -, hc1, hη, hin⟩ := BlockDecoupling.lower_block_inside hρ
    filter_upwards [pr (by rw [hNm]; exact mul_pos hT hpos),
      Ioo_mem_nhdsGT (lt_min hmin (div_pos hη (by positivity : (0 : ℝ) < C' + 1)))] with ε hε
      ⟨h0, h1⟩
    intro P Q R S hP hQ hR hS
    have hε₁ : ε ≤ min 1 ε₀ := (h1.trans_le (min_le_left _ _)).le
    have hεη : ε * (C' + 1) < η := by
      have := h1.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ (by positivity)] at this
    obtain ⟨X, hX, hPX, hSX⟩ := hdec ε h0 hε₁ P Q R S hP hQ hR hS
    have hSη : ‖S + X * Q - E‖ ≤ η := by nlinarith
    exact pair_of_split (BlockDecoupling.charpoly_decoupled_complex P Q R S hX) (hε _ hPX)
      (fun μ hμ => (hin _ hSη μ hμ).trans hc1)

set_option maxHeartbeats 1000000 in
/-- **The Riccati decoupling at the next order.** Let `ρ(E) < 1`, `T ≥ 0`, `C ≥ 0`. There are
`C' ≥ 0` and `e₁ > 0` such that for `0 < ε ≤ e₁` every block matrix with
`‖P + I + εT G₁ + ε² N + ε³ N₃‖ ≤ Cε⁴`, `‖Q‖ ≤ Cε²`, `‖R‖ ≤ Cε³`, `‖S − E‖ ≤ Cε` has a Riccati
solution `S X − X P = R − X Q X` with `‖P − QX + I + εT G₁ + ε² N + ε³ N₃‖ ≤ C'ε⁴` and
`‖S + XQ − E‖ ≤ C'ε`: the solution is `X = O(ε³)` (bootstrapped through
`(I + S)X = R − XQX + X(I + P)`), so the coupling moves the critical block only by
`QX = O(ε⁵)`. -/
@[tmio T, powerlib_foundation] private theorem decouple_third {T : ℝ} (hT : 0 ≤ T)
    {G₁ N N₃ : Matrix (Fin 2) (Fin 2) ℝ} {E : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) {C : ℝ} (hC : 0 ≤ C) :
    ∃ C' e₁ : ℝ, 0 ≤ C' ∧ 0 < e₁ ∧ ∀ ε, 0 < ε → ε ≤ e₁ →
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 → ‖Q‖ ≤ C * ε ^ 2 →
      ‖R‖ ≤ C * ε ^ 3 → ‖S - E‖ ≤ C * ε →
      ∃ X : Matrix Y (Fin 2) ℝ, S * X - X * P = R - X * Q * X ∧
        ‖(P - Q * X) + 1 + (ε * T) • G₁ + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ C' * ε ^ 4 ∧
        ‖S + X * Q - E‖ ≤ C' * ε := by
  set a := C + T * ‖G₁‖ + ‖N‖ + ‖N₃‖ with ha
  have ha0 : 0 ≤ a := by positivity
  obtain ⟨κ, ε₀, hκ, hε₀, -, hric⟩ := BlockDecoupling.riccati_eventually (Z := Fin 2) hρ
    (a := a) (q := C) (b := C) (s := C) ha0 hC hC hC
  set C' := C + 2 * κ * C ^ 2 with hC'
  have hC'0 : 0 ≤ C' := by positivity
  set δ := 1 / (4 * κ * (2 * κ * C ^ 2 + a) + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  set e₁ := min 1 (min ε₀ δ) with he₁
  have he₁0 : 0 < e₁ := lt_min one_pos (lt_min hε₀ hδ0)
  -- the decoupled blocks: `X = O(ε³)`
  have hdec : ∀ ε, 0 < ε → ε ≤ e₁ →
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 → ‖Q‖ ≤ C * ε ^ 2 →
      ‖R‖ ≤ C * ε ^ 3 → ‖S - E‖ ≤ C * ε →
      ∃ X : Matrix Y (Fin 2) ℝ, S * X - X * P = R - X * Q * X ∧
        ‖(P - Q * X) + 1 + (ε * T) • G₁ + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ C' * ε ^ 4 ∧
        ‖S + X * Q - E‖ ≤ C' * ε := by
    intro ε hε hε₁ P Q R S hP hQ hR hS
    have hε1 : ε ≤ 1 := hε₁.trans (min_le_left _ _)
    have hεε₀ : ε ≤ ε₀ := hε₁.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hεδ : ε ≤ δ := hε₁.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hε3 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
    have hε4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
    have hε5 : ε ^ 5 ≤ ε ^ 4 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
    have hP1 : ‖P + 1‖ ≤ a * ε := by
      have e : P + 1 = (P + 1 + (ε * T) • G₁ + ε ^ 2 • N + ε ^ 3 • N₃) -
          ((ε * T) • G₁ + ε ^ 2 • N + ε ^ 3 • N₃) := by abel
      have h2 : ‖(ε * T) • G₁ + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤
          ε * T * ‖G₁‖ + ε ^ 2 * ‖N‖ + ε ^ 3 * ‖N₃‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
        · rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity)]
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 := norm_sub_le (P + 1 + (ε * T) • G₁ + ε ^ 2 • N + ε ^ 3 • N₃)
        ((ε * T) • G₁ + ε ^ 2 • N + ε ^ 3 • N₃)
      rw [← e] at h1
      have h3 : C * ε ^ 4 ≤ C * ε := mul_le_mul_of_nonneg_left
        (hε4.trans (hε3.trans hε2)) hC
      have h4 : ε ^ 2 * ‖N‖ ≤ ε * ‖N‖ := mul_le_mul_of_nonneg_right hε2 (norm_nonneg _)
      have h5 : ε ^ 3 * ‖N₃‖ ≤ ε * ‖N₃‖ :=
        mul_le_mul_of_nonneg_right (hε3.trans hε2) (norm_nonneg _)
      rw [ha]; nlinarith
    obtain ⟨hU, hκS, X, hX, hXb⟩ := hric ε hε hεε₀ P Q R S hP1
      (hQ.trans (mul_le_mul_of_nonneg_left hε2 hC))
      (hR.trans (mul_le_mul_of_nonneg_left (hε3.trans hε2) hC)) hS
    -- bootstrap: `(1 + S) X = R − XQX + X(1 + P)`
    have hSX : S * X = R - X * Q * X + X * P := by rw [← hX]; abel
    have key : (1 + S) * X = R - X * Q * X + X * (1 + P) := by
      rw [Matrix.add_mul, Matrix.one_mul, hSX, Matrix.mul_add, Matrix.mul_one]; abel
    have hXeq : X = (1 + S)⁻¹ * (R - X * Q * X + X * (1 + P)) := by
      rw [← key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]
    have hXQ0 : ‖X‖ * ‖Q‖ ≤ 2 * κ * C ^ 2 * ε := by
      calc ‖X‖ * ‖Q‖ ≤ (2 * κ * C * ε) * (C * ε ^ 2) :=
            mul_le_mul hXb hQ (norm_nonneg _) (by positivity)
        _ = 2 * κ * C ^ 2 * ε ^ 3 := by ring
        _ ≤ 2 * κ * C ^ 2 * ε := mul_le_mul_of_nonneg_left (hε3.trans hε2) (by positivity)
    have hsmall : κ * (‖X‖ * ‖Q‖ + ‖1 + P‖) ≤ 1 / 4 := by
      have h1P : ‖1 + P‖ ≤ a * ε := by rw [add_comm]; exact hP1
      have hb : κ * (‖X‖ * ‖Q‖ + ‖1 + P‖) ≤ κ * (2 * κ * C ^ 2 + a) * ε := by
        have := add_le_add hXQ0 h1P
        calc κ * (‖X‖ * ‖Q‖ + ‖1 + P‖) ≤ κ * (2 * κ * C ^ 2 * ε + a * ε) :=
              mul_le_mul_of_nonneg_left this hκ
          _ = κ * (2 * κ * C ^ 2 + a) * ε := by ring
      have hεδ' : ε * (4 * κ * (2 * κ * C ^ 2 + a) + 1) ≤ 1 := by
        rw [hδ, le_div_iff₀ (by positivity)] at hεδ; exact hεδ
      have e : ε * (4 * κ * (2 * κ * C ^ 2 + a) + 1) =
          4 * (κ * (2 * κ * C ^ 2 + a) * ε) + ε := by ring
      linarith
    have hXbound : ‖X‖ ≤ 2 * κ * C * ε ^ 3 := by
      have h1 : ‖X‖ ≤ κ * (‖R‖ + ‖X‖ * ‖Q‖ * ‖X‖ + ‖X‖ * ‖1 + P‖) := by
        conv_lhs => rw [hXeq]
        calc ‖(1 + S)⁻¹ * (R - X * Q * X + X * (1 + P))‖
            ≤ ‖(1 + S)⁻¹‖ * ‖R - X * Q * X + X * (1 + P)‖ := Matrix.linfty_opNorm_mul _ _
          _ ≤ κ * (‖R‖ + ‖X‖ * ‖Q‖ * ‖X‖ + ‖X‖ * ‖1 + P‖) := by
              refine mul_le_mul hκS ?_ (norm_nonneg _) hκ
              refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
                (add_le_add le_rfl ?_)) (Matrix.linfty_opNorm_mul _ _))
              exact (Matrix.linfty_opNorm_mul _ _).trans
                (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))
      have h2 : κ * (‖R‖ + ‖X‖ * ‖Q‖ * ‖X‖ + ‖X‖ * ‖1 + P‖) =
          κ * ‖R‖ + κ * (‖X‖ * ‖Q‖ + ‖1 + P‖) * ‖X‖ := by ring
      have h3 : κ * (‖X‖ * ‖Q‖ + ‖1 + P‖) * ‖X‖ ≤ 1 / 4 * ‖X‖ :=
        mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
      have h4 : κ * ‖R‖ ≤ κ * (C * ε ^ 3) := mul_le_mul_of_nonneg_left hR hκ
      have h5 : 0 ≤ κ * C * ε ^ 3 := by positivity
      linarith
    have hQX : ‖Q * X‖ ≤ 2 * κ * C ^ 2 * ε ^ 4 :=
      calc ‖Q * X‖ ≤ ‖Q‖ * ‖X‖ := Matrix.linfty_opNorm_mul Q X
        _ ≤ (C * ε ^ 2) * (2 * κ * C * ε ^ 3) :=
            mul_le_mul hQ hXbound (norm_nonneg _) (by positivity)
        _ = 2 * κ * C ^ 2 * ε ^ 5 := by ring
        _ ≤ 2 * κ * C ^ 2 * ε ^ 4 := mul_le_mul_of_nonneg_left hε5 (by positivity)
    have hXQ : ‖X * Q‖ ≤ 2 * κ * C ^ 2 * ε :=
      calc ‖X * Q‖ ≤ ‖X‖ * ‖Q‖ := Matrix.linfty_opNorm_mul X Q
        _ ≤ (2 * κ * C * ε ^ 3) * (C * ε ^ 2) :=
            mul_le_mul hXbound hQ (norm_nonneg _) (by positivity)
        _ = 2 * κ * C ^ 2 * ε ^ 5 := by ring
        _ ≤ 2 * κ * C ^ 2 * ε :=
            mul_le_mul_of_nonneg_left (hε5.trans (hε4.trans (hε3.trans hε2))) (by positivity)
    refine ⟨X, hX, ?_, ?_⟩
    · have e : (P - Q * X) + 1 + (ε * T) • G₁ + ε ^ 2 • N + ε ^ 3 • N₃ =
          (P + 1 + (ε * T) • G₁ + ε ^ 2 • N + ε ^ 3 • N₃) - Q * X := by abel
      rw [e]
      calc ‖(P + 1 + (ε * T) • G₁ + ε ^ 2 • N + ε ^ 3 • N₃) - Q * X‖ ≤
            ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • N + ε ^ 3 • N₃‖ + ‖Q * X‖ := norm_sub_le _ _
        _ ≤ C * ε ^ 4 + 2 * κ * C ^ 2 * ε ^ 4 := add_le_add hP hQX
        _ = C' * ε ^ 4 := by rw [hC']; ring
    · have e : S + X * Q - E = (S - E) + X * Q := by abel
      rw [e]
      calc ‖(S - E) + X * Q‖ ≤ ‖S - E‖ + ‖X * Q‖ := norm_add_le _ _
        _ ≤ C * ε + 2 * κ * C ^ 2 * ε := add_le_add hS hXQ
        _ = C' * ε := by rw [hC']; ring
  exact ⟨C', e₁, hC'0, he₁0, hdec⟩

/-- **The block monodromy on the centre's edge at the next order.** Let `ρ(E) < 1`, `T > 0`,
`C ≥ 0`, `tr G₁ = det G₁ = 0`, `tr G₂ = 0` and `mixedDet(G₁, G₂) > 0`. For all small `ε > 0`
and every block matrix with `‖P + I + εT G₁ + ε² taylorN T G₁ G₂ + ε³ N₃‖ ≤ Cε⁴`,
`‖Q‖ ≤ Cε²`, `‖R‖ ≤ Cε³`, `‖S − E‖ ≤ Cε`: `k = tr N₃ + T² mixedDet(G₁, G₂) < 0` puts every
eigenvalue inside the unit circle, and `k > 0` gives an eigenvalue of modulus `> 1`
(`edge_jury_third`; the Riccati solution is `X = O(ε³)`, so the coupling moves the critical
block only by `QX = O(ε⁵)`). -/
@[tmio T, powerlib_foundation] theorem block_edge_third {T : ℝ} (hT : 0 < T)
    {G₁ G₂ N₃ : Matrix (Fin 2) (Fin 2) ℝ} (htr : G₁.trace = 0) (hdet : G₁.det = 0)
    (htr2 : G₂.trace = 0) (hm : 0 < mixedDet G₁ G₂) {E : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) {C : ℝ} (hC : 0 ≤ C) :
    (N₃.trace + T ^ 2 * mixedDet G₁ G₂ < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • taylorN T G₁ G₂ + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 →
      ‖Q‖ ≤ C * ε ^ 2 → ‖R‖ ≤ C * ε ^ 3 → ‖S - E‖ ≤ C * ε →
      ∀ μ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), ‖μ‖ < 1) ∧
    (0 < N₃.trace + T ^ 2 * mixedDet G₁ G₂ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • taylorN T G₁ G₂ + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 →
      ‖Q‖ ≤ C * ε ^ 2 → ‖R‖ ≤ C * ε ^ 3 → ‖S - E‖ ≤ C * ε →
      ∃ μ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), 1 < ‖μ‖) := by
  set N := taylorN T G₁ G₂ with hN
  have hNe : N = T • G₂ := taylorN_of_nilpotent T G₂ htr hdet
  have hNtr : N.trace = 0 := by rw [hNe, Matrix.trace_smul, htr2, smul_zero]
  have hNm : mixedDet G₁ N = T * mixedDet G₁ G₂ := by
    rw [hNe, Boundary.mixedDet_smul_right]
  have hk : N₃.trace + T * mixedDet G₁ N = N₃.trace + T ^ 2 * mixedDet G₁ G₂ := by
    rw [hNm]; ring
  obtain ⟨C', e₁, hC'0, he₁0, hdec⟩ := decouple_third hT.le hρ hC (G₁ := G₁) (N := N)
    (N₃ := N₃)
  obtain ⟨st, un⟩ := edge_jury_third hT hC'0 htr hdet hNtr (N₃ := N₃)
    (by rw [hNm]; exact mul_pos hT hm)
  refine ⟨fun hneg => ?_, fun hpos => ?_⟩
  · obtain ⟨c, η, -, hc1, hη, hin⟩ := BlockDecoupling.lower_block_inside hρ
    filter_upwards [st (by rw [hk]; exact hneg),
      Ioo_mem_nhdsGT (lt_min he₁0 (div_pos hη (by positivity : (0 : ℝ) < C' + 1)))] with ε hε
      ⟨h0, h1⟩
    intro P Q R S hP hQ hR hS μ hμ
    have hε₁ : ε ≤ e₁ := (h1.trans_le (min_le_left _ _)).le
    have hεη : ε * (C' + 1) < η := by
      have := h1.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ (by positivity)] at this
    obtain ⟨X, hX, hPX, hSX⟩ := hdec ε h0 hε₁ P Q R S hP hQ hR hS
    rw [BlockDecoupling.spectrum_decoupled P Q R S hX] at hμ
    rcases hμ with hμ | hμ
    · obtain ⟨v, hv, hMv⟩ := LTI.mem_spectrum_iff_exists_eigvec.mp hμ
      exact hε _ hPX μ v hv hMv
    · have hSη : ‖S + X * Q - E‖ ≤ η := by nlinarith
      exact (hin _ hSη μ hμ).trans hc1
  · filter_upwards [un (by rw [hk]; exact hpos), Ioo_mem_nhdsGT he₁0] with ε hε ⟨h0, h1⟩
    intro P Q R S hP hQ hR hS
    obtain ⟨X, hX, hPX, -⟩ := hdec ε h0 h1.le P Q R S hP hQ hR hS
    obtain ⟨μ, hμ, h1⟩ := hε _ hPX
    exact ⟨μ, by rw [BlockDecoupling.spectrum_decoupled P Q R S hX]; exact Or.inl hμ, h1⟩

/-- **The block monodromy on the centre's edge where the second-order test is void.** Let
`ρ(E) < 1`, `T > 0`, `C ≥ 0`, `tr G₁ = det G₁ = 0` and `mixedDet(G₁, G₂) = 0`. For all small
`ε > 0` and every block matrix with `‖P + I + εT G₁ + ε² taylorN T G₁ G₂ + ε³ N₃‖ ≤ Cε⁴`,
`‖Q‖ ≤ Cε²`, `‖R‖ ≤ Cε³`, `‖S − E‖ ≤ Cε`, with `K = det(taylorN T G₁ G₂) + T mixedDet(G₁, N₃)`:
`tr G₂ < 0` and `K > 0` put every eigenvalue inside the unit circle, and `K < 0` gives an
eigenvalue of modulus `> 1` (`edge_jury_fourth` on the decoupled critical block `P − QX`, which
keeps the expansion to `O(ε⁴)`). The eigenvalues near `−1` may be a real pair here, so the
decision goes through the Jury conditions and `BlockDecoupling.spectrum_decoupled`, not through
a non-real pair. -/
@[tmio T, powerlib_foundation] theorem block_edge_fourth {T : ℝ} (hT : 0 < T)
    {G₁ G₂ N₃ : Matrix (Fin 2) (Fin 2) ℝ} (htr : G₁.trace = 0) (hdet : G₁.det = 0)
    (hm : mixedDet G₁ G₂ = 0) {E : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) {C : ℝ} (hC : 0 ≤ C) :
    (G₂.trace < 0 → 0 < (taylorN T G₁ G₂).det + T * mixedDet G₁ N₃ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • taylorN T G₁ G₂ + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 →
      ‖Q‖ ≤ C * ε ^ 2 → ‖R‖ ≤ C * ε ^ 3 → ‖S - E‖ ≤ C * ε →
      ∀ μ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), ‖μ‖ < 1) ∧
    ((taylorN T G₁ G₂).det + T * mixedDet G₁ N₃ < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
        (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • G₁ + ε ^ 2 • taylorN T G₁ G₂ + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 →
      ‖Q‖ ≤ C * ε ^ 2 → ‖R‖ ≤ C * ε ^ 3 → ‖S - E‖ ≤ C * ε →
      ∃ μ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), 1 < ‖μ‖) := by
  set N := taylorN T G₁ G₂ with hN
  have hNe : N = T • G₂ := taylorN_of_nilpotent T G₂ htr hdet
  have hNm : mixedDet G₁ N = 0 := by rw [hNe, Boundary.mixedDet_smul_right, hm, mul_zero]
  obtain ⟨C', e₁, hC'0, he₁0, hdec⟩ := decouple_third hT.le hρ hC (G₁ := G₁) (N := N)
    (N₃ := N₃)
  obtain ⟨st, un⟩ := edge_jury_fourth hT hC'0 htr hdet hNm (N₃ := N₃)
  refine ⟨fun hneg hpos => ?_, fun hneg => ?_⟩
  · have hNtr : N.trace < 0 := by
      rw [hNe, Matrix.trace_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg hT hneg
    obtain ⟨c, η, -, hc1, hη, hin⟩ := BlockDecoupling.lower_block_inside hρ
    filter_upwards [st hNtr hpos,
      Ioo_mem_nhdsGT (lt_min he₁0 (div_pos hη (by positivity : (0 : ℝ) < C' + 1)))] with ε hε
      ⟨h0, h1⟩
    intro P Q R S hP hQ hR hS μ hμ
    have hε₁ : ε ≤ e₁ := (h1.trans_le (min_le_left _ _)).le
    have hεη : ε * (C' + 1) < η := by
      have := h1.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ (by positivity)] at this
    obtain ⟨X, hX, hPX, hSX⟩ := hdec ε h0 hε₁ P Q R S hP hQ hR hS
    rw [BlockDecoupling.spectrum_decoupled P Q R S hX] at hμ
    rcases hμ with hμ | hμ
    · obtain ⟨v, hv, hMv⟩ := LTI.mem_spectrum_iff_exists_eigvec.mp hμ
      exact hε _ hPX μ v hv hMv
    · have hSη : ‖S + X * Q - E‖ ≤ η := by nlinarith
      exact (hin _ hSη μ hμ).trans hc1
  · filter_upwards [un hneg, Ioo_mem_nhdsGT he₁0] with ε hε ⟨h0, h1⟩
    intro P Q R S hP hQ hR hS
    obtain ⟨X, hX, hPX, -⟩ := hdec ε h0 h1.le P Q R S hP hQ hR hS
    obtain ⟨μ, hμ, h1⟩ := hε _ hPX
    exact ⟨μ, by rw [BlockDecoupling.spectrum_decoupled P Q R S hX]; exact Or.inl hμ, h1⟩

/-- **A simple non-real pair pinned to the unit circle.** Let every eigenvalue `μ` of a real
matrix `Φ` with `|μ| ≥ 1` be non-real and semisimple, with `μ̄` the only other such eigenvalue
(the conclusion of `block_edge` for `mixedDet(G₁, G₂) > 0`), and let some eigenvalue `μ₀` with
`|μ₀| ≥ 1` lie on the unit circle if it is non-real (a multiplier of a conservative two-state
subsystem, `Periodic.not_schurStable_of_trace_zero_subsystem`). Then `Φ` has a power-bounded
spectrum and `|μ₀| = 1`. -/
@[tmio T, powerlib_foundation] theorem powerBoundedSpectrum_of_pair {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ → μ.im ≠ 0 ∧
      (∀ μ' ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), 1 ≤ ‖μ'‖ → μ' = μ ∨ μ' = star μ) ∧
      ∀ v : Fin n → ℂ, (Φ.map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
        (Φ.map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0)
    {μ₀ : ℂ} (hμ₀ : μ₀ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ))) (h1 : 1 ≤ ‖μ₀‖)
    (hu : μ₀.im ≠ 0 → ‖μ₀‖ = 1) :
    LTI.PowerBoundedSpectrum Φ ∧ ‖μ₀‖ = 1 := by
  obtain ⟨him, hpair, -⟩ := h μ₀ hμ₀ h1
  have hn : ‖μ₀‖ = 1 := hu him
  refine ⟨⟨fun μ hμ => ?_, fun μ hμ hμ1 v hv => (h μ hμ hμ1.ge).2.2 v hv⟩, hn⟩
  by_contra hc
  rw [not_le] at hc
  rcases hpair μ hμ hc.le with rfl | rfl
  · linarith
  · rw [norm_star] at hc; linarith

/-! ## A real critical multiplier (analytic families) -/

open CriticalBranch (tc mtc effCoeff detCoeff) in
/-- **A real critical multiplier outside the unit circle.** For `Φ(ε)` as in
`ZeroDamping.pair_branch` (entries analytic at `0`, `Φ(0) = diag(−I, E)`, `ρ(E) < 1`) and `δₖ` the
Taylor coefficients of the determinant of the effective matrix: `δ₀ = … = δₙ₋₁ = 0 > δₙ` gives
an eigenvalue of `Φ(ε)` of modulus `> 1` for all small `ε > 0` (the critical block
`C = −(I + εF)` has `1 + det C − |tr C| ≤ ε² det F < 0`, `Periodic.exists_real_eig_of_lt`). -/
@[tmio T, powerlib_foundation] theorem real_branch
    {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {E : Matrix Y Y ℝ}
    (hΦ : ∀ i j, AnalyticAt ℝ (fun ε => Φ ε i j) 0) (h0 : Φ 0 = fromBlocks (-1) 0 0 E)
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) {n : ℕ}
    (hδ : ∀ j < n, detCoeff (effCoeff (mtc Φ)) j = 0) (hδn : detCoeff (effCoeff (mtc Φ)) n < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), 1 < ‖μ‖ := by
  obtain ⟨-, -, -, -, hE, -⟩ :=
    BlockDecoupling.riccati_eventually (Z := Fin 2) hρ le_rfl le_rfl le_rfl le_rfl
  obtain ⟨X, F, -, hFa, hric, hCF, hFc, -, -⟩ := CriticalBranch.effective_family hΦ h0 hE
  obtain ⟨-, hδa, hcoef⟩ := FourthOrderIdentification.tc_trace_det hFa
  have hFc' : mtc F = effCoeff (mtc Φ) := funext hFc
  have hδc : ∀ j, tc (fun ε => (F ε).det) j = detCoeff (effCoeff (mtc Φ)) j := fun j => by
    rw [(hcoef j).2, hFc']
  have hneg := CriticalBranch.eventually_neg_of_tc hδa (k := n)
    (fun j hj => by rw [hδc, hδ j hj]) (by rw [hδc]; exact hδn)
  filter_upwards [hneg, nhdsWithin_le_nhds hric, self_mem_nhdsWithin] with
    ε hd hr (hε : 0 < ε)
  set Cm := (Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε with hCmdef
  have hdet : Cm.det = 1 + ε * (F ε).trace + ε ^ 2 * (F ε).det := by
    rw [hCmdef, hCF ε]; simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
  have htr : Cm.trace = -2 - ε * (F ε).trace := by
    rw [hCmdef, hCF ε]; simp [Matrix.trace_fin_two]; ring
  have hlt : 1 + Cm.det < |Cm.trace| := by
    have h2 : ε ^ 2 * (F ε).det < 0 := mul_neg_of_pos_of_neg (by positivity) hd
    have := neg_le_abs (-2 - ε * (F ε).trace)
    rw [hdet, htr]
    linarith
  obtain ⟨r, hr', hr1⟩ := Periodic.exists_real_eig_of_lt hlt
  have hsp : spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)) =
      spectrum ℂ (Cm.map (algebraMap ℝ ℂ)) ∪
        spectrum ℂ (((Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂).map (algebraMap ℝ ℂ)) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (Φ ε)]
    exact BlockDecoupling.spectrum_decoupled _ _ _ _ hr
  refine ⟨r, ?_, ?_⟩
  · rw [hsp]; exact Or.inl hr'
  · rwa [Complex.norm_real, Real.norm_eq_abs]

/-! ## The flat cases -/

/-- Semisimplicity of `0` for an upper block-triangular complex matrix whose lower block is
injective is that of its upper block. -/
@[tmio T, powerlib_foundation] private theorem tri_semisimple (C : Matrix (Fin 2) (Fin 2) ℂ)
    (Q : Matrix (Fin 2) Y ℂ) (S : Matrix Y Y ℂ) (hS : ∀ w, S *ᵥ w = 0 → w = 0) :
    (∀ v, fromBlocks C Q 0 S ^ 2 *ᵥ v = 0 → fromBlocks C Q 0 S *ᵥ v = 0) ↔
      ∀ w, C ^ 2 *ᵥ w = 0 → C *ᵥ w = 0 := by
  have hsq : fromBlocks C Q 0 S ^ 2 = fromBlocks (C ^ 2) (C * Q + Q * S) 0 (S ^ 2) := by
    rw [sq, sq, sq, fromBlocks_multiply]; simp
  rw [hsq]
  constructor
  · intro h w hw
    have h1 := h (Sum.elim w (0 : Y → ℂ)) (by
      rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hw]; ext (i | i) <;> simp)
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr] at h1
    ext i
    simpa using congrFun h1 (Sum.inl i)
  · intro h v hv
    rw [fromBlocks_mulVec] at hv ⊢
    have hb : S ^ 2 *ᵥ (v ∘ Sum.inr) = 0 := by
      have := fun i => congrFun hv (Sum.inr i)
      ext i; simpa using this i
    have hb0 : v ∘ Sum.inr = 0 := by
      rw [sq, ← Matrix.mulVec_mulVec] at hb
      exact hS _ (hS _ hb)
    have ha : C ^ 2 *ᵥ (v ∘ Sum.inl) = 0 := by
      have := fun i => congrFun hv (Sum.inl i)
      ext i; simpa [hb0] using this i
    have := h _ ha
    ext (i | i) <;> simp [hb0, this]


/-- **Semisimplicity through the Riccati decoupling.** If `X` solves `S X − X P = R − X Q X` and
`μ` is not an eigenvalue of the lower block `S + X Q`, then `μ` is semisimple for
`[[P, Q], [R, S]]` exactly when it is semisimple for the critical block `P − Q X`
(`BlockDecoupling.fromBlocks_conj_triangular`). -/
@[tmio T, powerlib_foundation] private theorem semisimple_decoupled
    (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ)
    (S : Matrix Y Y ℝ) {X : Matrix Y (Fin 2) ℝ} (hX : S * X - X * P = R - X * Q * X) {μ : ℂ}
    (hS : μ ∉ spectrum ℂ ((S + X * Q).map (algebraMap ℝ ℂ))) :
    (∀ v : Fin 2 ⊕ Y → ℂ, ((fromBlocks P Q R S).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
        ((fromBlocks P Q R S).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0) ↔
      ∀ w : Fin 2 → ℂ, ((P - Q * X).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ w = 0 →
        ((P - Q * X).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ w = 0 := by
  set L : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ := fromBlocks 1 0 X 1 with hL
  set L' : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ := fromBlocks 1 0 (-X) 1 with hL'
  have hLL' : L * L' = 1 := by rw [hL, hL', fromBlocks_multiply]; simp
  have hL'L : L' * L = 1 := by rw [hL, hL', fromBlocks_multiply]; simp
  set c := algebraMap ℝ ℂ
  have hLc : L.map c * L'.map c = 1 := by
    rw [← Matrix.map_mul, hLL', Matrix.map_one _ (map_zero _) (map_one _)]
  have hL'c : L'.map c * L.map c = 1 := by
    rw [← Matrix.map_mul, hL'L, Matrix.map_one _ (map_zero _) (map_one _)]
  set Tm := fromBlocks (P - Q * X) Q 0 (S + X * Q) with hTm
  have hM : fromBlocks P Q R S = L' * Tm * L := by
    rw [hTm, ← BlockDecoupling.fromBlocks_conj_triangular P Q R S hX, ← hL, ← hL']
    simp only [← Matrix.mul_assoc]
    rw [hL'L, Matrix.one_mul, Matrix.mul_assoc, hL'L, Matrix.mul_one]
  have hconj : (fromBlocks P Q R S).map c - μ • 1 = L'.map c * (Tm.map c - μ • 1) * L.map c := by
    rw [hM, Matrix.map_mul, Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hL'c]
  have hTc : Tm.map c - μ • 1 =
      fromBlocks ((P - Q * X).map c - μ • 1) (Q.map c) 0 ((S + X * Q).map c - μ • 1) := by
    rw [hTm, Matrix.fromBlocks_map, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp [sub_eq_add_neg]
  have hinj : ∀ w, ((S + X * Q).map c - μ • 1) *ᵥ w = 0 → w = 0 := by
    intro w hw
    by_contra hne
    apply hS
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
    have hdet := Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hne, hw⟩
    rw [← neg_sub, Matrix.det_neg, hdet, mul_zero]
    exact not_isUnit_zero
  rw [hconj, ← tri_semisimple _ _ _ hinj, ← hTc]
  constructor
  · intro h v hv
    have key : L.map c * (L'.map c * (Tm.map c - μ • 1) * L.map c) * L'.map c =
        Tm.map c - μ • 1 := by
      simp only [← Matrix.mul_assoc]
      rw [hLc, Matrix.one_mul, Matrix.mul_assoc, hLc, Matrix.mul_one]
    have h' := FlatBranch.semisimple_conj hL'c h v
    rw [key] at h'
    exact h' hv
  · intro h v hv
    exact FlatBranch.semisimple_conj hLc h v hv

/-- An analytic function with a nonzero Taylor coefficient at `0` has no zero on a right
neighbourhood of `0`. -/
@[tmio T, powerlib_foundation] private theorem eventually_ne_of_tc {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) {k : ℕ} (hk : CriticalBranch.tc f k ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≠ 0 := by
  classical
  have hex : ∃ k, CriticalBranch.tc f k ≠ 0 := ⟨k, hk⟩
  have hk₀ := Nat.find_spec hex
  have hlt : ∀ j < Nat.find hex, CriticalBranch.tc f j = 0 := fun j hj => by
    by_contra h'; exact Nat.find_min hex hj h'
  rcases lt_or_gt_of_ne hk₀ with hneg | hpos
  · filter_upwards [CriticalBranch.eventually_neg_of_tc hf hlt hneg] with ε hε using hε.ne
  · filter_upwards [CriticalBranch.eventually_pos_of_tc hf hlt hpos] with ε hε using hε.ne'


/-- **Semisimplicity of `−1` for a critical block `C` with `det(C + I) = 0`.** `−1` is semisimple
for `C` exactly when `tr(C + I) ≠ 0` or `C = −I`. -/
@[tmio T, powerlib_foundation] private theorem semisimple_two (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : (C + 1).det = 0) :
    (∀ w : Fin 2 → ℂ, (C.map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) ^ 2 *ᵥ w = 0 →
        (C.map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) *ᵥ w = 0) ↔ (C + 1).trace ≠ 0 ∨ C + 1 = 0 := by
  set N := C + 1 with hN
  have hmap : C.map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1 = N.map (algebraMap ℝ ℂ) := by
    ext i j
    simp only [hN, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply]
    split_ifs <;> simp
  have hsq : N.map (algebraMap ℝ ℂ) ^ 2 = (N.trace : ℂ) • N.map (algebraMap ℝ ℂ) := by
    rw [← Matrix.map_pow, Criteria.sq_eq_trace_smul_sub_det_smul_fin_two, hdet, zero_smul,
      sub_zero]
    ext i j; simp
  rw [hmap, hsq]
  constructor
  · intro h
    by_contra hc
    rw [not_or, not_not] at hc
    obtain ⟨htr, hN0⟩ := hc
    obtain ⟨i, j, hij⟩ : ∃ i j, N i j ≠ 0 := by
      by_contra h'
      simp only [not_exists, not_not] at h'
      exact hN0 (Matrix.ext h')
    have h1 := congrFun (h (Pi.single j 1) (by
      rw [htr, Complex.ofReal_zero, zero_smul, Matrix.zero_mulVec])) i
    simp at h1
    exact hij h1
  · rintro (htr | h0) w hw
    · rw [Matrix.smul_mulVec] at hw
      exact (smul_eq_zero.mp hw).resolve_left (by exact_mod_cast htr)
    · rw [h0]; simp


/-- `det(C + I)` and `tr(C + I)` of a `2 × 2` matrix. -/
@[tmio T, powerlib_foundation] private theorem det_trace_add_one (C : Matrix (Fin 2) (Fin 2) ℝ) :
    (C + 1).det = C.det + C.trace + 1 ∧ (C + 1).trace = C.trace + 2 := by
  constructor
  · simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
  · simp [Matrix.trace_fin_two]

open CriticalBranch (tc mtc effCoeff detCoeff) in
/-- **The flat modulus: a pair on the unit circle.** For `Φ(ε)` as in `ZeroDamping.pair_branch`
(entries analytic at `0`, `Φ(0) = diag(−I, E)`, `ρ(E) < 1`, `τ₀ = 0`) with the first nonzero
Taylor coefficient of the determinant of the effective matrix positive (`δ₀ = … = δₙ₋₁ = 0 <
δₙ`) and every modulus coefficient zero (`τₖ + δₖ₋₁ = 0` for all `k ≥ 1`, the case no order of
`ZeroDamping.pair_branch` decides): for all small `ε > 0` the critical block has `det C = 1`
exactly (`det C − 1 = ε m(ε)` with `m` analytic and every Taylor coefficient zero,
`CriticalBranch.eventually_eq_zero_of_tc`) and `|tr C| < 2`, so every multiplier lies in the
closed unit disc, there is a non-real multiplier of modulus one, and the multipliers on the
circle are one simple (semisimple) non-real pair `μ, μ̄`: neither asymptotic stability nor
Floquet instability. -/
@[tmio T, powerlib_foundation] theorem pair_branch_flat
    {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {E : Matrix Y Y ℝ}
    (hΦ : ∀ i j, AnalyticAt ℝ (fun ε => Φ ε i j) 0) (h0 : Φ 0 = fromBlocks (-1) 0 0 E)
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hτ0 : (effCoeff (mtc Φ) 0).trace = 0) {n : ℕ}
    (hδ : ∀ j < n, detCoeff (effCoeff (mtc Φ)) j = 0) (hδn : 0 < detCoeff (effCoeff (mtc Φ)) n)
    (hk : ∀ j, 1 ≤ j →
      (effCoeff (mtc Φ) j).trace + detCoeff (effCoeff (mtc Φ)) (j - 1) = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1) ∧
      (∃ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), ‖μ‖ = 1 ∧ μ.im ≠ 0) ∧
      ∀ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ → μ.im ≠ 0 ∧
        (∀ μ' ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ'‖ → μ' = μ ∨ μ' = star μ) ∧
        ∀ v : Fin 2 ⊕ Y → ℂ, ((Φ ε).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
          ((Φ ε).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0 := by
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
  -- `1 − det C = −ε m(ε)` with every Taylor coefficient of `m` zero: `det C = 1`
  set m : ℝ → ℝ := fun ε => τ ε + ε * δ ε with hmdef
  have hma : AnalyticAt ℝ m 0 := hτa.add (analyticAt_id.mul hδa)
  have hmc : ∀ j, tc m j = 0 := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [hmdef, CriticalBranch.tc_add (f := τ) (g := fun ε => ε * δ ε) hτa
        (analyticAt_id.mul hδa), CriticalBranch.tc_id_mul_zero, hτc, hτ0, add_zero]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [hmdef, CriticalBranch.tc_add (f := τ) (g := fun ε => ε * δ ε) hτa
        (analyticAt_id.mul hδa), CriticalBranch.tc_id_mul hδa, hτc, hδc]
      have := hk (i + 1) (by omega)
      rwa [Nat.add_sub_cancel] at this
  have hmz := CriticalBranch.eventually_eq_zero_of_tc hma hmc
  have hδp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < δ ε :=
    CriticalBranch.eventually_pos_of_tc hδa (k := n) (fun j hj => by rw [hδc]; exact hδ j hj)
      (by rw [hδc]; exact hδn)
  have hlim : Filter.Tendsto (fun ε => ε * τ ε) (𝓝 0) (𝓝 0) := by
    have h := (Filter.tendsto_id (x := 𝓝 (0 : ℝ))).mul hτa.continuousAt.tendsto
    simpa using h
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), -1 < ε * τ ε :=
    hlim.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  obtain ⟨c, η, -, hc1, hη, hin⟩ := BlockDecoupling.lower_block_inside hρ
  have hSn : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ‖(Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂ - E‖ ≤ η := by
    have h := hS'c.eventually (Metric.closedBall_mem_nhds _ hη)
    filter_upwards [h] with ε hε
    rw [dist_eq_norm, hS'0] at hε
    exact hε
  have hC : ∀ ε, ((Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε).det = 1 + ε * m ε ∧
      ((Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε).trace = -2 - ε * τ ε := fun ε => by
    rw [hCF ε, hmdef, hτdef, hδdef]
    constructor
    · simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
    · simp [Matrix.trace_fin_two]; ring
  filter_upwards [nhdsWithin_le_nhds hmz, hδp, nhdsWithin_le_nhds hsmall,
    nhdsWithin_le_nhds hric, nhdsWithin_le_nhds hSn, self_mem_nhdsWithin] with
    ε hm hδε hsm hr hs (hε : 0 < ε)
  set Cm := (Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε with hCm
  obtain ⟨hd, ht⟩ := hC ε
  rw [hm, mul_zero, add_zero] at hd
  -- `τ = −εδ`: `tr C = −2 + ε²δ ∈ (−2, −1)`
  have hτε : τ ε = -(ε * δ ε) := by
    have : τ ε + ε * δ ε = 0 := hm
    linarith
  have htr1 : -2 < Cm.trace := by
    rw [ht, hτε]; have : 0 < ε * (ε * δ ε) := by positivity
    linarith
  have htr2 : Cm.trace < -1 := by rw [ht]; linarith
  have hdisc : Cm.trace ^ 2 < 4 * Cm.det := by rw [hd]; nlinarith
  have hsp : spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)) =
      spectrum ℂ (Cm.map (algebraMap ℝ ℂ)) ∪
        spectrum ℂ (((Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂).map (algebraMap ℝ ℂ)) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (Φ ε)]
    exact BlockDecoupling.spectrum_decoupled _ _ _ _ hr
  have hcp : ((Φ ε).map (algebraMap ℝ ℂ)).charpoly = (Cm.map (algebraMap ℝ ℂ)).charpoly *
      (((Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂).map (algebraMap ℝ ℂ)).charpoly := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (Φ ε)]
    exact BlockDecoupling.charpoly_decoupled_complex _ _ _ _ hr
  have hinS : ∀ μ ∈ spectrum ℂ
      (((Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂).map (algebraMap ℝ ℂ)), ‖μ‖ < 1 :=
    fun μ hμ => (hin _ hs μ hμ).trans hc1
  refine ⟨fun μ hμ => ?_, ?_, pair_of_split hcp hdisc hinS⟩
  · rw [hsp] at hμ
    rcases hμ with hμ | hμ
    · refine Periodic.norm_le_one_of_abs_trace_le (by rw [hd]; norm_num) (by rw [hd]) ?_ hμ
      rw [abs_of_neg (by linarith), hd]; linarith
    · exact (hinS μ hμ).le
  · -- the root `tr/2 + i √(1 − tr²/4)` of `μ² − tr μ + 1`
    set a := Cm.trace / 2 with ha
    have hb : 0 < 1 - a ^ 2 := by rw [ha]; nlinarith
    set μ : ℂ := ⟨a, Real.sqrt (1 - a ^ 2)⟩ with hμdef
    have him : μ.im ≠ 0 := (Real.sqrt_pos.2 hb).ne'
    have hroot : μ ∈ spectrum ℂ (Cm.map (algebraMap ℝ ℂ)) := by
      rw [Periodic.mem_spectrum_iff_root, hd]
      have hs3 : √(1 - a * a) * √(1 - a * a) = 1 - a * a :=
        Real.mul_self_sqrt (by nlinarith)
      have htr : Cm.trace = 2 * a := by rw [ha]; ring
      apply Complex.ext <;> simp [pow_two, hμdef, Complex.mul_re, Complex.mul_im, htr]
      · rw [hs3]; ring
      · ring
    refine ⟨μ, by rw [hsp]; exact Or.inl hroot, ?_, him⟩
    have h2 := Periodic.sq_norm_eq_det_of_im_ne_zero hroot him
    rw [hd] at h2
    have h0 : 0 ≤ ‖μ‖ := norm_nonneg _
    nlinarith

open CriticalBranch (tc mtc effCoeff detCoeff) in
/-- **The flat determinant: an exact multiplier `−1`.** For `Φ(ε)` as in
`ZeroDamping.pair_branch` (entries analytic at `0`, `Φ(0) = diag(−I, E)`, `ρ(E) < 1`, `τ₀ = 0`)
with every Taylor coefficient of the determinant of the effective matrix zero (`δⱼ = 0` for all
`j`, so `det F ≡ 0` near `0`) and the first nonzero trace coefficient negative
(`τ₁ = … = τₖ₋₁ = 0 > τₖ`): for all small `ε > 0` the critical block `C = −(I + εF)` has the
multipliers `−1` and `−1 − ε tr F ∈ (−1, 0)`, so `−1` is an exact multiplier of `Φ(ε)`, every
multiplier lies in the closed unit disc, `−1` is the only one on the unit circle, and `−1` is
semisimple (a simple root of the critical block, not an eigenvalue of the lower block:
`semisimple_decoupled`). -/
@[tmio T, powerlib_foundation] theorem det_branch_flat
    {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {E : Matrix Y Y ℝ}
    (hΦ : ∀ i j, AnalyticAt ℝ (fun ε => Φ ε i j) 0) (h0 : Φ 0 = fromBlocks (-1) 0 0 E)
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hτ0 : (effCoeff (mtc Φ) 0).trace = 0) (hδ : ∀ j, detCoeff (effCoeff (mtc Φ)) j = 0)
    {k : ℕ} (hlow : ∀ j, 1 ≤ j → j < k → (effCoeff (mtc Φ) j).trace = 0)
    (hneg : (effCoeff (mtc Φ) k).trace < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (-1 : ℂ) ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)) ∧
      (∀ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1) ∧
      (∀ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ → μ = -1) ∧
      ∀ v : Fin 2 ⊕ Y → ℂ, ((Φ ε).map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) ^ 2 *ᵥ v = 0 →
        ((Φ ε).map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) *ᵥ v = 0 := by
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
  -- `det F ≡ 0`, `tr F < 0`
  have hδz := CriticalBranch.eventually_eq_zero_of_tc hδa fun j => by rw [hδc]; exact hδ j
  have hτn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), τ ε < 0 :=
    CriticalBranch.eventually_neg_of_tc hτa (k := k) (fun j hj => by
      rw [hτc]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact hτ0
      · exact hlow j hj0 hj) (by rw [hτc]; exact hneg)
  have hlim : Filter.Tendsto (fun ε => ε * τ ε) (𝓝 0) (𝓝 0) := by
    have h := (Filter.tendsto_id (x := 𝓝 (0 : ℝ))).mul hτa.continuousAt.tendsto
    simpa using h
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), -1 < ε * τ ε :=
    hlim.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  obtain ⟨c, η, -, hc1, hη, hin⟩ := BlockDecoupling.lower_block_inside hρ
  have hSn : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ‖(Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂ - E‖ ≤ η := by
    have h := hS'c.eventually (Metric.closedBall_mem_nhds _ hη)
    filter_upwards [h] with ε hε
    rw [dist_eq_norm, hS'0] at hε
    exact hε
  have hC : ∀ ε, ((Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε).det =
      1 + ε * τ ε + ε ^ 2 * δ ε ∧
      ((Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε).trace = -2 - ε * τ ε := fun ε => by
    rw [hCF ε, hτdef, hδdef]
    constructor
    · simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
    · simp [Matrix.trace_fin_two]; ring
  filter_upwards [nhdsWithin_le_nhds hδz, hτn, nhdsWithin_le_nhds hsmall,
    nhdsWithin_le_nhds hric, nhdsWithin_le_nhds hSn, self_mem_nhdsWithin] with
    ε hd0 hτε hsm hr hs (hε : 0 < ε)
  set Cm := (Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε with hCm
  obtain ⟨hd, ht⟩ := hC ε
  rw [hd0, mul_zero, add_zero] at hd
  have hετ : ε * τ ε < 0 := mul_neg_of_pos_of_neg hε hτε
  have hsp : spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)) =
      spectrum ℂ (Cm.map (algebraMap ℝ ℂ)) ∪
        spectrum ℂ (((Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂).map (algebraMap ℝ ℂ)) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (Φ ε)]
    exact BlockDecoupling.spectrum_decoupled _ _ _ _ hr
  have hinS : ∀ μ ∈ spectrum ℂ
      (((Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂).map (algebraMap ℝ ℂ)), ‖μ‖ < 1 :=
    fun μ hμ => (hin _ hs μ hμ).trans hc1
  -- the critical block: `μ² − tr μ + det = (μ + 1)(μ + 1 + ετ)`
  obtain ⟨u, hu⟩ : ∃ u : ℝ, ε * τ ε = u := ⟨_, rfl⟩
  rw [hu] at hd ht hετ hsm
  have hfac : ∀ μ : ℂ, μ ^ 2 - (Cm.trace : ℂ) * μ + (Cm.det : ℂ) =
      (μ + 1) * (μ + 1 + (u : ℂ)) := fun μ => by
    rw [hd, ht]; push_cast; ring
  refine ⟨?_, fun μ hμ => ?_, fun μ hμ h1 => ?_, ?_⟩
  · rw [hsp]; left
    rw [Periodic.mem_spectrum_iff_root]; linear_combination hfac (-1)
  · rw [hsp] at hμ
    rcases hμ with hμ | hμ
    · refine Periodic.norm_le_one_of_abs_trace_le (by rw [hd]; linarith) (by rw [hd]; linarith)
        ?_ hμ
      rw [ht, hd, abs_of_neg (by linarith)]; linarith
    · exact (hinS μ hμ).le
  · rw [hsp] at hμ
    rcases hμ with hμ | hμ
    · rw [Periodic.mem_spectrum_iff_root, hfac] at hμ
      rcases mul_eq_zero.1 hμ with h | h
      · linear_combination h
      · exfalso
        have hμv : μ = ((-1 - u : ℝ) : ℂ) := by
          push_cast; linear_combination h
        rw [hμv, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at h1
        linarith
    · exact absurd (hinS μ hμ) (not_lt.2 h1)
  · -- `−1` is simple: `tr(C + I) = −ε tr F ≠ 0`, `det(C + I) = 0`
    have hnot : (-1 : ℂ) ∉ spectrum ℂ
        (((Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂).map (algebraMap ℝ ℂ)) := fun h => by
      have := hinS _ h
      simp at this
    have key := semisimple_decoupled (Φ ε).toBlocks₁₁ (Φ ε).toBlocks₁₂ (Φ ε).toBlocks₂₁
      (Φ ε).toBlocks₂₂ hr hnot
    rw [Matrix.fromBlocks_toBlocks] at key
    obtain ⟨hdet1, htr1⟩ := det_trace_add_one Cm
    rw [key, semisimple_two Cm (by rw [hdet1, hd, ht]; ring), htr1, ht]
    left; intro h0; linarith

open CriticalBranch (tc mtc effCoeff detCoeff) in
/-- **The doubly flat critical branch: a double multiplier `−1`.** For `Φ(ε)` as in
`ZeroDamping.pair_branch` (entries analytic at `0`, `Φ(0) = diag(−I, E)`, `ρ(E) < 1`) with every
Taylor coefficient of the trace and of the determinant of the effective matrix zero (`τⱼ = δⱼ = 0`
for all `j`, so `tr F ≡ det F ≡ 0` and `F(ε)` is nilpotent): for all small `ε > 0` the critical
block `C = −(I + εF)` has `−1` as a double multiplier, every multiplier lies in the closed unit
disc, `−1` is the only one on the unit circle, and `−1` is semisimple exactly when every Taylor
coefficient of the effective matrix vanishes (`F ≡ 0`, `C = −I`); otherwise it is defective
(`(C + I)² = 0 ≠ C + I`), a Jordan block. -/
@[tmio T, powerlib_foundation] theorem nil_branch_flat
    {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {E : Matrix Y Y ℝ}
    (hΦ : ∀ i j, AnalyticAt ℝ (fun ε => Φ ε i j) 0) (h0 : Φ 0 = fromBlocks (-1) 0 0 E)
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hτ : ∀ j, (effCoeff (mtc Φ) j).trace = 0) (hδ : ∀ j, detCoeff (effCoeff (mtc Φ)) j = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (-1 : ℂ) ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)) ∧
      (∀ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1) ∧
      (∀ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ → μ = -1) ∧
      ((∀ v : Fin 2 ⊕ Y → ℂ, ((Φ ε).map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) ^ 2 *ᵥ v = 0 →
          ((Φ ε).map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) *ᵥ v = 0) ↔
        ∀ j, effCoeff (mtc Φ) j = 0) := by
  obtain ⟨-, -, -, -, hE, -⟩ :=
    BlockDecoupling.riccati_eventually (Z := Fin 2) hρ le_rfl le_rfl le_rfl le_rfl
  obtain ⟨X, F, -, hFa, hric, hCF, hFc, hS'c, hS'0⟩ := CriticalBranch.effective_family hΦ h0 hE
  obtain ⟨hτa, hδa, hcoef⟩ := FourthOrderIdentification.tc_trace_det hFa
  have hFc' : mtc F = effCoeff (mtc Φ) := funext hFc
  have hτz := CriticalBranch.eventually_eq_zero_of_tc hτa fun j => by
    rw [(hcoef j).1, hFc']; exact hτ j
  have hδz := CriticalBranch.eventually_eq_zero_of_tc hδa fun j => by
    rw [(hcoef j).2, hFc']; exact hδ j
  -- `F ≡ 0` near `0` iff every coefficient vanishes; otherwise `F(ε) ≠ 0` for small `ε > 0`
  have hFz : (∀ j, effCoeff (mtc Φ) j = 0) → ∀ᶠ ε in 𝓝 (0 : ℝ), F ε = 0 := by
    intro hz
    have h : ∀ i l, ∀ᶠ ε in 𝓝 (0 : ℝ), F ε i l = 0 := fun i l =>
      CriticalBranch.eventually_eq_zero_of_tc (hFa i l) fun j => by
        rw [← CriticalBranch.mtc_apply, hFc, hz j]; rfl
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (h i)] with ε hε
    exact Matrix.ext hε
  have hFn : ¬ (∀ j, effCoeff (mtc Φ) j = 0) → ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε ≠ 0 := by
    intro hnz
    obtain ⟨j, hj⟩ := not_forall.mp hnz
    obtain ⟨i, l, hil⟩ : ∃ i l, effCoeff (mtc Φ) j i l ≠ 0 := by
      by_contra h'
      simp only [not_exists, not_not] at h'
      exact hj (Matrix.ext h')
    have h := eventually_ne_of_tc (hFa i l) (k := j) (by
      rw [← CriticalBranch.mtc_apply, hFc]; exact hil)
    filter_upwards [h] with ε hε hF
    exact hε (by rw [hF]; rfl)
  have hFev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (F ε = 0 ↔ ∀ j, effCoeff (mtc Φ) j = 0) := by
    by_cases hz : ∀ j, effCoeff (mtc Φ) j = 0
    · filter_upwards [nhdsWithin_le_nhds (hFz hz)] with ε hε using ⟨fun _ => hz, fun _ => hε⟩
    · filter_upwards [hFn hz] with ε hε using ⟨fun h => absurd h hε, fun h => absurd h hz⟩
  obtain ⟨c, η, -, hc1, hη, hin⟩ := BlockDecoupling.lower_block_inside hρ
  have hSn : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ‖(Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂ - E‖ ≤ η := by
    have h := hS'c.eventually (Metric.closedBall_mem_nhds _ hη)
    filter_upwards [h] with ε hε
    rw [dist_eq_norm, hS'0] at hε
    exact hε
  filter_upwards [nhdsWithin_le_nhds hδz, nhdsWithin_le_nhds hτz, hFev,
    nhdsWithin_le_nhds hric, nhdsWithin_le_nhds hSn, self_mem_nhdsWithin] with
    ε hd0 ht0 hFe hr hs (hε : 0 < ε)
  set Cm := (Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * X ε with hCm
  have hC1 : Cm + 1 = -(ε • F ε) := by rw [hCm, hCF ε]; abel
  have hd : Cm.det = 1 ∧ Cm.trace = -2 := by
    rw [hCm, hCF ε]
    have h1 : (F ε).trace = 0 := ht0
    have h2 : (F ε).det = 0 := hd0
    simp only [Matrix.det_fin_two, Matrix.trace_fin_two] at h1 h2 ⊢
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
    constructor
    · linear_combination ε * h1 + ε ^ 2 * h2
    · linear_combination -ε * h1
  have hsp : spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)) =
      spectrum ℂ (Cm.map (algebraMap ℝ ℂ)) ∪
        spectrum ℂ (((Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂).map (algebraMap ℝ ℂ)) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (Φ ε)]
    exact BlockDecoupling.spectrum_decoupled _ _ _ _ hr
  have hinS : ∀ μ ∈ spectrum ℂ
      (((Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂).map (algebraMap ℝ ℂ)), ‖μ‖ < 1 :=
    fun μ hμ => (hin _ hs μ hμ).trans hc1
  have hfac : ∀ μ : ℂ, μ ^ 2 - (Cm.trace : ℂ) * μ + (Cm.det : ℂ) = (μ + 1) ^ 2 := fun μ => by
    rw [hd.1, hd.2]; push_cast; ring
  refine ⟨?_, fun μ hμ => ?_, fun μ hμ h1 => ?_, ?_⟩
  · rw [hsp]; left
    rw [Periodic.mem_spectrum_iff_root, hfac]; ring
  · rw [hsp] at hμ
    rcases hμ with hμ | hμ
    · refine Periodic.norm_le_one_of_abs_trace_le (by rw [hd.1]; norm_num)
        (by rw [hd.1]) ?_ hμ
      rw [hd.2, hd.1]; norm_num
    · exact (hinS μ hμ).le
  · rw [hsp] at hμ
    rcases hμ with hμ | hμ
    · rw [Periodic.mem_spectrum_iff_root, hfac] at hμ
      linear_combination pow_eq_zero_iff (two_ne_zero) |>.mp hμ
    · exact absurd (hinS μ hμ) (not_lt.2 h1)
  · have hnot : (-1 : ℂ) ∉ spectrum ℂ
        (((Φ ε).toBlocks₂₂ + X ε * (Φ ε).toBlocks₁₂).map (algebraMap ℝ ℂ)) := fun h => by
      have := hinS _ h
      simp at this
    have key := semisimple_decoupled (Φ ε).toBlocks₁₁ (Φ ε).toBlocks₁₂ (Φ ε).toBlocks₂₁
      (Φ ε).toBlocks₂₂ hr hnot
    rw [Matrix.fromBlocks_toBlocks] at key
    obtain ⟨hdet1, htr1⟩ := det_trace_add_one Cm
    rw [key, semisimple_two Cm (by rw [hdet1, hd.1, hd.2]; norm_num), htr1, hd.2, hC1,
      ← hFe]
    simp only [show (-2 : ℝ) + 2 = 0 by norm_num, ne_eq, not_true_eq_false, false_or,
      neg_eq_zero, smul_eq_zero, hε.ne', false_or]

/-! ## Cores and physical coordinates -/

/-- The conclusion of `pair_of_split` (one simple non-real pair on or outside the unit circle)
passes through a similarity `P Φ Q` (`P Q = Q P = I`). -/
@[tmio T, powerlib_foundation] private theorem pair_conj {Z : Type*} [Fintype Z] [DecidableEq Z]
    {P : Matrix Z (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) Z ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {Φ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    (h : ∀ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ → μ.im ≠ 0 ∧
      (∀ μ' ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), 1 ≤ ‖μ'‖ → μ' = μ ∨ μ' = star μ) ∧
      ∀ v : Fin 2 ⊕ Y → ℂ, (Φ.map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
        (Φ.map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0) :
    ∀ μ ∈ spectrum ℂ ((P * Φ * Q).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ → μ.im ≠ 0 ∧
      (∀ μ' ∈ spectrum ℂ ((P * Φ * Q).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ'‖ →
        μ' = μ ∨ μ' = star μ) ∧
      ∀ v : Z → ℂ, ((P * Φ * Q).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
        ((P * Φ * Q).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0 := by
  rw [BlockAveraging.spectrum_conj hPQ hQP Φ]
  intro μ hμ h1
  obtain ⟨him, hpair, hss⟩ := h μ hμ h1
  refine ⟨him, hpair, fun v hv => ?_⟩
  have hQPc : Q.map (algebraMap ℝ ℂ) * P.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hQP, Matrix.map_one _ (map_zero _) (map_one _)]
  have hPQc : P.map (algebraMap ℝ ℂ) * Q.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hPQ, Matrix.map_one _ (map_zero _) (map_one _)]
  have hconj : (P * Φ * Q).map (algebraMap ℝ ℂ) - μ • 1 =
      P.map (algebraMap ℝ ℂ) * (Φ.map (algebraMap ℝ ℂ) - μ • 1) * Q.map (algebraMap ℝ ℂ) := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hPQc]
  rw [hconj] at hv ⊢
  exact FlatBranch.semisimple_conj hQPc hss v hv

/-- **A core on the centre's edge.** For `fullN 0 0 ω A_s A₁ B 0 ε` (`ω > 0`, `T = 2π/ω`,
`ρ(e^{TA_s}) < 1`) with harmonic data `D = coreData ω A_s A₁ B`, `Re a₁ = 0` and `|b₁| = |a₁|`
(the first-order slow flow nilpotent): `secondM D < 0` gives Floquet instability, and
`Re a₂ < 0` with `secondM D > 0` puts every Floquet multiplier inside the unit circle, for all
small `ε > 0`; `secondM D > 0` alone makes every multiplier `μ` with `|μ| ≥ 1` non-real and
semisimple, with `μ̄` the only other one; at every order, for
`harmK D 1 = … = harmK D (n−1) = 0 < harmK D n` (`n ≥ 1`; `harmK D 1 = 2 secondM D`,
`harmK D 2 = thirdK D`, `AllOrdersIdentification.harmK_low`) and `Re a₂ = … = Re a_k = 0` with
`k ≥ 1` (`a_j = BlockAllOrdersHarmonic.aS D j`), `Re a_{k+1} < 0` puts every multiplier inside
the unit circle and `Re a_{k+1} > 0` gives Floquet instability (`ZeroDamping.pair_branch`,
`ZeroDamping.modulus_coeff_harmonic`: the `εᵏ⁺¹` coefficient of `|μ|²` is `2T Re a_{k+1}`); at
every order, `harmK D 1 = … = harmK D (n−1) = 0 > harmK D n` gives Floquet instability, whatever
the `Re a_j` (`real_branch`: `det(I + C) = εⁿ⁺² T² harmK D n + O(εⁿ⁺³)` for the critical block).
For `secondM D = 0` these are the case `n = 2` (`harmK D 2 = thirdK D`, `aS D 2 = a₂`):
`Re a₂ < 0` with `thirdK D > 0` puts every multiplier inside the unit circle, `thirdK D < 0` gives
Floquet instability. -/
@[tmio T, powerlib_foundation] theorem core_centre_edge {ω : ℝ} (hω : 0 < ω) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hre : (coreData ω As A B).a1.re = 0)
    (hab : ‖(coreData ω As A B).b1‖ = ‖(coreData ω As A B).a1‖) :
    (secondM (coreData ω As A B) < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (BlockAveraging.fullN 0 0 ω As A B 0 ε) (2 * Real.pi / ω)) ∧
    ((coreData ω As A B).a2.re < 0 → 0 < secondM (coreData ω As A B) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (0 < secondM (coreData ω As A B) → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ → μ.im ≠ 0 ∧
        (∀ μ' ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ'‖ → μ' = μ ∨ μ' = star μ) ∧
        ∀ v : Fin 2 ⊕ Y → ℂ, ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
          ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
            (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0) ∧
    (∀ n, 1 ≤ n → (∀ i, 1 ≤ i → i < n → harmK (coreData ω As A B) i = 0) →
      0 < harmK (coreData ω As A B) n → ∀ k, 1 ≤ k →
      (∀ j, 2 ≤ j → j ≤ k → (aS (coreData ω As A B) j).re = 0) →
      ((aS (coreData ω As A B) (k + 1)).re < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
          (Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) (2 * Real.pi / ω) 0).map
            (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (0 < (aS (coreData ω As A B) (k + 1)).re → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.fullN 0 0 ω As A B 0 ε) (2 * Real.pi / ω))) ∧
    (∀ n, (∀ i, 1 ≤ i → i < n → harmK (coreData ω As A B) i = 0) →
      harmK (coreData ω As A B) n < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.fullN 0 0 ω As A B 0 ε) (2 * Real.pi / ω)) := by
  set D := coreData ω As A B with hD
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨C, Q₂, S₁, hC, hsub⟩ := ThirdOrderIdentification.subbundle_blocks hω As A B hρ
  set N₃ := BlockThirdOrderClosedForm.taylorN3 T (subG₁ D) (subG₂ D)
    (ThirdOrderIdentification.subG₃ D) with hN₃
  set Cb := C + ‖N₃‖ + ‖Q₂‖ + ‖S₁‖ with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  have htr : (subG₁ D).trace = 0 := by
    rw [ThirdOrderIdentification.subG₁, BlockThirdOrderClosedForm.trace_realify2, hre, mul_zero]
  have hdet : (subG₁ D).det = 0 := by
    rw [ThirdOrderIdentification.subG₁, BlockThirdOrderClosedForm.det_realify2, hab, sub_self]
  have htr2 : (subG₂ D).trace = 2 * D.a2.re := by
    rw [ThirdOrderIdentification.subG₂, BlockThirdOrderClosedForm.trace_realify2]
  have hm2 : mixedDet (subG₁ D) (subG₂ D) = 2 * secondM D := by
    rw [ThirdOrderIdentification.subG₁, ThirdOrderIdentification.subG₂,
      BlockThirdOrderClosedForm.mixedDet_realify2, secondM]
    ring
  obtain ⟨hst, hun, hpr⟩ := block_edge hT htr hdet (G₂ := subG₂ D)
    (E := BlockAveraging.expS As T) hρ hCb0
  have hconv := ZeroDamping.subbundle_bounds (T := T) hC (subG₁ D)
    (taylorN T (subG₁ D) (subG₂ D)) N₃ Q₂ (BlockAveraging.expS As T) S₁
  refine ⟨fun hneg => ?_, fun hneg hpos => ?_, fun hpos => ?_, fun n hn hK hpos k hk1 hrek => ?_,
    fun n hK hneg => ?_⟩
  · filter_upwards [hun (by rw [hm2]; linarith), hsub, Ioo_mem_nhdsGT one_pos] with
      ε hε hs ⟨h0, h1⟩
    obtain ⟨Wm, Wi, P, Q, R, S, hWi, hWm, heq, hP, hQ, hR, hS⟩ := hs
    obtain ⟨b1, b2, b3, b4⟩ := hconv ε h0 h1.le P Q R S hP hQ hR hS
    obtain ⟨μ, hμ, h1⟩ := hε P Q R S b1 b2 b3 b4
    refine ⟨μ, ?_, h1⟩
    have hm : Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) T 0 =
        Wm * fromBlocks P Q R S * Wi := by
      rw [← heq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWm, Matrix.one_mul, Matrix.mul_assoc,
        hWm, Matrix.mul_one]
    rw [hm]
    exact (Set.ext_iff.1 (BlockAveraging.spectrum_conj hWm hWi _) _).2 hμ
  · filter_upwards [hst (by rw [htr2]; linarith) (by rw [hm2]; linarith), hsub,
      Ioo_mem_nhdsGT one_pos] with ε hε hs ⟨h0, h1⟩
    obtain ⟨Wm, Wi, P, Q, R, S, hWi, hWm, heq, hP, hQ, hR, hS⟩ := hs
    obtain ⟨b1, b2, b3, b4⟩ := hconv ε h0 h1.le P Q R S hP hQ hR hS
    intro μ v hv hMv
    have hm : Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) T 0 =
        Wm * fromBlocks P Q R S * Wi := by
      rw [← heq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWm, Matrix.one_mul, Matrix.mul_assoc,
        hWm, Matrix.mul_one]
    rw [hm] at hMv
    obtain ⟨hw, hw'⟩ := BlockAveraging.eig_conj hWm hWi hv hMv
    exact hε P Q R S b1 b2 b3 b4 μ (LTI.mem_spectrum_iff_exists_eigvec.mpr ⟨_, hw, hw'⟩)
  · filter_upwards [hpr (by rw [hm2]; linarith), hsub, Ioo_mem_nhdsGT one_pos] with
      ε hε hs ⟨h0, h1⟩
    obtain ⟨Wm, Wi, P, Q, R, S, hWi, hWm, heq, hP, hQ, hR, hS⟩ := hs
    obtain ⟨b1, b2, b3, b4⟩ := hconv ε h0 h1.le P Q R S hP hQ hR hS
    have hm : Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) T 0 =
        Wm * fromBlocks P Q R S * Wi := by
      rw [← heq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWm, Matrix.one_mul, Matrix.mul_assoc,
        hWm, Matrix.mul_one]
    rw [hm]
    exact pair_conj hWm hWi (hε P Q R S b1 b2 b3 b4)
  · -- every order: the squared modulus `1 + 2T Re a_{k+1} εᵏ⁺¹ + O(εᵏ⁺²)` (`pair_branch`)
    obtain ⟨MF, -, hM⟩ := BlockAveraging.exists_bound_Fzc 0 0 ω hT.le As A B
    set F := BlockAveraging.Fzc 0 0 ω T As A B with hF
    obtain ⟨hΨ, hmtc, hΨ0⟩ := BlockAllOrders.frame_family hM hT.le (BlockAveraging.expS As T)
    have hmono : ∀ ε, fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
        Periodic.monodromy (fun t => ε • F t) T 0 =
        Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) T 0 := fun ε =>
      (BlockAveraging.fromBlocks_neg_one_mul _ _).trans
        (BlockAveraging.monodromy_fullB_frame 0 0 hω As A B ε).symm
    have hφ : CriticalBranch.mtc (fun ε => fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
        Periodic.monodromy (fun t => ε • F t) T 0) =
        BlockAllOrders.frameCoeff F T (BlockAveraging.expS As T) := funext hmtc
    have hB0 := ZeroDamping.add_fromBlocks_slowFlow_zero B
    have hid := fun j (hj : j < k + 1) =>
      AllOrdersIdentification.frame_eq_harmonic (s := 0) (d := 0) hω As A B hρ (k + 1) hj
    simp only [hB0, ← hD, ← hTdef, ← hF] at hid
    obtain ⟨hlow, htop⟩ := ZeroDamping.modulus_coeff_harmonic D hT.le hk1 fun j hj1 hjk => by
      rcases Nat.lt_or_ge j 2 with hj | hj
      · obtain rfl : j = 1 := by omega
        rw [(BlockAllOrdersHarmonic.cS_low D).2.2.2.1, hre]
      · exact hrek j hj hjk
    have hτ0 : (CriticalBranch.effCoeff (CriticalBranch.mtc fun ε =>
        fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
          Periodic.monodromy (fun t => ε • F t) T 0) 0).trace = 0 := by
      rw [hφ, AllOrdersIdentification.frame_trace_zero (s := 0) (d := 0) hω As A B hρ, hB0,
        ← hD, hre]
      simp
    obtain ⟨h0, -, -, -⟩ := AllOrdersIdentification.harmK_low D
    have hKall : ∀ i < n, harmK D i = 0 := fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | hi1
      · rw [h0, hab, sub_self]
      · exact hK i hi1 hi
    obtain ⟨hiff, hlast⟩ := AllOrdersIdentification.frame_detCoeff_harmonic (s := 0) (d := 0) hω
      As A B hρ n
    simp only [hB0, ← hD, ← hTdef, ← hF] at hiff hlast
    have hδ := hiff.mp hKall
    have hδn := hlast hKall
    obtain ⟨pst, pun⟩ := ZeroDamping.pair_branch hΨ hΨ0 hρ hτ0 (n := n)
      (fun j hj => by rw [hφ]; exact hδ j hj)
      (by rw [hφ, hδn]; exact mul_pos (by positivity) hpos) hk1
      (fun j hj1 hjk => by
        rw [hφ, (hid j (by omega)).1, (hid (j - 1) (by omega)).2]
        exact hlow j hj1 hjk)
    have hkey : (CriticalBranch.effCoeff (CriticalBranch.mtc fun ε =>
        fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
          Periodic.monodromy (fun t => ε • F t) T 0) k).trace +
        CriticalBranch.detCoeff (CriticalBranch.effCoeff (CriticalBranch.mtc fun ε =>
        fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
          Periodic.monodromy (fun t => ε • F t) T 0)) (k - 1) = 2 * T * (aS D (k + 1)).re := by
      rw [hφ, (hid k (by omega)).1, (hid (k - 1) (by omega)).2]
      exact htop
    refine ⟨fun hneg => ?_, fun hpos' => ?_⟩
    · have h := pst (by rw [hkey]; exact mul_neg_of_pos_of_neg (by positivity) hneg)
      filter_upwards [h] with ε hε
      intro μ v hv hMv
      rw [hmono ε] at hε
      exact hε μ (LTI.mem_spectrum_iff_exists_eigvec.mpr ⟨v, hv, hMv⟩)
    · have h := pun (by rw [hkey]; exact mul_pos (by positivity) hpos')
      filter_upwards [h] with ε hε
      rw [hmono ε] at hε
      exact hε
  · -- the first nonzero `harmK D n < 0`: a real multiplier `< −1` (`real_branch`)
    obtain ⟨MF, -, hM⟩ := BlockAveraging.exists_bound_Fzc 0 0 ω hT.le As A B
    set F := BlockAveraging.Fzc 0 0 ω T As A B with hF
    obtain ⟨hΨ, hmtc, hΨ0⟩ := BlockAllOrders.frame_family hM hT.le (BlockAveraging.expS As T)
    have hφ : CriticalBranch.mtc (fun ε => fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
        Periodic.monodromy (fun t => ε • F t) T 0) =
        BlockAllOrders.frameCoeff F T (BlockAveraging.expS As T) := funext hmtc
    have hB0 := ZeroDamping.add_fromBlocks_slowFlow_zero B
    obtain ⟨h0, -, -, -⟩ := AllOrdersIdentification.harmK_low D
    have hKall : ∀ i < n, harmK D i = 0 := fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | hi1
      · rw [h0, hab, sub_self]
      · exact hK i hi1 hi
    obtain ⟨hiff, hlast⟩ := AllOrdersIdentification.frame_detCoeff_harmonic (s := 0) (d := 0) hω
      As A B hρ n
    simp only [hB0, ← hD, ← hTdef, ← hF] at hiff hlast
    have h := real_branch hΨ hΨ0 hρ (n := n) (fun j hj => by rw [hφ]; exact hiff.mp hKall j hj)
      (by rw [hφ, hlast hKall]; exact mul_neg_of_pos_of_neg (by positivity) hneg)
    filter_upwards [h] with ε hε
    rw [(BlockAveraging.fromBlocks_neg_one_mul _ _).trans
          (BlockAveraging.monodromy_fullB_frame 0 0 hω As A B ε).symm] at hε
    exact hε

/-- **The centre's edge with every damping coefficient zero.** For `fullN 0 0 ω A_s A₁ B 0 ε`
(`ω > 0`, `T = 2π/ω`, `ρ(e^{TA_s}) < 1`) with harmonic data `D`, `Re a₁ = 0`, `|b₁| = |a₁|`,
`harmK D 1 = … = harmK D (n−1) = 0 < harmK D n` and `Re aₖ = 0` for every `k ≥ 2` (the case
left open by part 4 of `core_centre_edge`: no order decides): for all small `ε > 0` every Floquet
multiplier lies in the closed unit disc, there is a non-real multiplier of modulus one, and the
multipliers on the unit circle are one simple non-real pair `μ, μ̄`, semisimple
(`pair_branch_flat`; the modulus coefficients `τₖ + δₖ₋₁ = 2T Re a_{k+1}` all vanish,
`ZeroDamping.modulus_coeff_harmonic`). The core is neither asymptotically stable nor Floquet
unstable. -/
@[tmio T, powerlib_foundation] theorem core_centre_edge_flat {ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hre : (coreData ω As A B).a1.re = 0)
    (hab : ‖(coreData ω As A B).b1‖ = ‖(coreData ω As A B).a1‖) {n : ℕ}
    (hK : ∀ i, 1 ≤ i → i < n → harmK (coreData ω As A B) i = 0)
    (hpos : 0 < harmK (coreData ω As A B) n)
    (hall : ∀ j, 2 ≤ j → (aS (coreData ω As A B) j).re = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1) ∧
      (∃ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), ‖μ‖ = 1 ∧ μ.im ≠ 0) ∧
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ → μ.im ≠ 0 ∧
        (∀ μ' ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ'‖ → μ' = μ ∨ μ' = star μ) ∧
        ∀ v : Fin 2 ⊕ Y → ℂ, ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
          ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
            (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0 := by
  set D := coreData ω As A B with hD
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨MF, -, hM⟩ := BlockAveraging.exists_bound_Fzc 0 0 ω hT.le As A B
  set F := BlockAveraging.Fzc 0 0 ω T As A B with hF
  obtain ⟨hΨ, hmtc, hΨ0⟩ := BlockAllOrders.frame_family hM hT.le (BlockAveraging.expS As T)
  have hmono : ∀ ε, fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
      Periodic.monodromy (fun t => ε • F t) T 0 =
      Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) T 0 := fun ε =>
    (BlockAveraging.fromBlocks_neg_one_mul _ _).trans
      (BlockAveraging.monodromy_fullB_frame 0 0 hω As A B ε).symm
  have hφ : CriticalBranch.mtc (fun ε => fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
      Periodic.monodromy (fun t => ε • F t) T 0) =
      BlockAllOrders.frameCoeff F T (BlockAveraging.expS As T) := funext hmtc
  have hB0 := ZeroDamping.add_fromBlocks_slowFlow_zero B
  have hreall : ∀ j, 1 ≤ j → (aS D j).re = 0 := fun j hj => by
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · obtain rfl : j = 1 := by omega
      rw [(BlockAllOrdersHarmonic.cS_low D).2.2.2.1, hre]
    · exact hall j h2
  have hτ0 : (CriticalBranch.effCoeff (CriticalBranch.mtc fun ε =>
      fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
        Periodic.monodromy (fun t => ε • F t) T 0) 0).trace = 0 := by
    rw [hφ, AllOrdersIdentification.frame_trace_zero (s := 0) (d := 0) hω As A B hρ, hB0,
      ← hD, hre]
    simp
  obtain ⟨h0, -, -, -⟩ := AllOrdersIdentification.harmK_low D
  have hKall : ∀ i < n, harmK D i = 0 := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [h0, hab, sub_self]
    · exact hK i hi1 hi
  obtain ⟨hiff, hlast⟩ := AllOrdersIdentification.frame_detCoeff_harmonic (s := 0) (d := 0) hω
    As A B hρ n
  simp only [hB0, ← hD, ← hTdef, ← hF] at hiff hlast
  have hk : ∀ j, 1 ≤ j → (CriticalBranch.effCoeff (CriticalBranch.mtc fun ε =>
      fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
        Periodic.monodromy (fun t => ε • F t) T 0) j).trace +
      CriticalBranch.detCoeff (CriticalBranch.effCoeff (CriticalBranch.mtc fun ε =>
        fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
          Periodic.monodromy (fun t => ε • F t) T 0)) (j - 1) = 0 := by
    intro j hj1
    have hid := fun i (hi : i < j + 1) =>
      AllOrdersIdentification.frame_eq_harmonic (s := 0) (d := 0) hω As A B hρ (j + 1) hi
    simp only [hB0, ← hD, ← hTdef, ← hF] at hid
    obtain ⟨-, htop⟩ := ZeroDamping.modulus_coeff_harmonic D hT.le hj1
      fun i hi1 _ => hreall i hi1
    rw [hφ, (hid j (by omega)).1, (hid (j - 1) (by omega)).2, htop, hreall (j + 1) (by omega),
      mul_zero]
  have h := pair_branch_flat hΨ hΨ0 hρ hτ0 (n := n)
    (fun j hj => by rw [hφ]; exact hiff.mp hKall j hj)
    (by rw [hφ, hlast hKall]; exact mul_pos (by positivity) hpos) hk
  filter_upwards [h] with ε hε
  rw [hmono ε] at hε
  exact hε

/-- **The centre's edge with every `harmK` zero.** For `fullN 0 0 ω A_s A₁ B 0 ε` (`ω > 0`,
`T = 2π/ω`, `ρ(e^{TA_s}) < 1`) with harmonic data `D`, `Re a₁ = 0`, `harmK D n = 0` for every
`n` (the case left open by parts 4 and 5 of `core_centre_edge`; `n = 0` is `|b₁| = |a₁|`) and
`Re a₂ = … = Re a_k = 0 > Re a_{k+1}` (`k ≥ 1`): for all small `ε > 0`, `−1` is an exact Floquet
multiplier, every multiplier lies in the closed unit disc, `−1` is the only one on the unit
circle, and it is semisimple (so the monodromy is power bounded: Lyapunov stable, not
attractive) (`det_branch_flat`: `δⱼ = T² harmK D j = 0`,
`AllOrdersIdentification.frame_detCoeff_harmonic`, and `τⱼ = 2T Re a_{j+1}`,
`ZeroDamping.modulus_coeff_harmonic`). With `Re a_{k+1} > 0` instead the core is Floquet unstable
(`ZeroDamping.core_zero_damping`). -/
@[tmio T, powerlib_foundation] theorem core_centre_edge_det_flat {ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hre : (coreData ω As A B).a1.re = 0) (hK0 : ∀ n, harmK (coreData ω As A B) n = 0) {k : ℕ}
    (hk1 : 1 ≤ k) (hrek : ∀ j, 2 ≤ j → j ≤ k → (aS (coreData ω As A B) j).re = 0)
    (hneg : (aS (coreData ω As A B) (k + 1)).re < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (-1 : ℂ) ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)) ∧
      (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1) ∧
      (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ → μ = -1) ∧
      ∀ v : Fin 2 ⊕ Y → ℂ, ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) ^ 2 *ᵥ v = 0 →
        ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) *ᵥ v = 0 := by
  set D := coreData ω As A B with hD
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨MF, -, hM⟩ := BlockAveraging.exists_bound_Fzc 0 0 ω hT.le As A B
  set F := BlockAveraging.Fzc 0 0 ω T As A B with hF
  obtain ⟨hΨ, hmtc, hΨ0⟩ := BlockAllOrders.frame_family hM hT.le (BlockAveraging.expS As T)
  have hmono : ∀ ε, fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
      Periodic.monodromy (fun t => ε • F t) T 0 =
      Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) T 0 := fun ε =>
    (BlockAveraging.fromBlocks_neg_one_mul _ _).trans
      (BlockAveraging.monodromy_fullB_frame 0 0 hω As A B ε).symm
  have hφ : CriticalBranch.mtc (fun ε => fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
      Periodic.monodromy (fun t => ε • F t) T 0) =
      BlockAllOrders.frameCoeff F T (BlockAveraging.expS As T) := funext hmtc
  have hB0 := ZeroDamping.add_fromBlocks_slowFlow_zero B
  have hτ0 : (CriticalBranch.effCoeff (CriticalBranch.mtc fun ε =>
      fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
        Periodic.monodromy (fun t => ε • F t) T 0) 0).trace = 0 := by
    rw [hφ, AllOrdersIdentification.frame_trace_zero (s := 0) (d := 0) hω As A B hρ, hB0,
      ← hD, hre]
    simp
  -- every determinant coefficient vanishes (`δⱼ = T² harmK D j`)
  have hδ : ∀ j, CriticalBranch.detCoeff (CriticalBranch.effCoeff (CriticalBranch.mtc fun ε =>
      fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
        Periodic.monodromy (fun t => ε • F t) T 0)) j = 0 := fun j => by
    obtain ⟨hiff, -⟩ := AllOrdersIdentification.frame_detCoeff_harmonic (s := 0) (d := 0) hω
      As A B hρ (j + 1)
    simp only [hB0, ← hD, ← hTdef, ← hF] at hiff
    rw [hφ]; exact hiff.mp (fun i _ => hK0 i) j (Nat.lt_succ_self j)
  -- the trace coefficients: `τⱼ = 2T Re a_{j+1}` once the lower ones vanish
  have hid := fun j (hj : j < k + 1) =>
    AllOrdersIdentification.frame_eq_harmonic (s := 0) (d := 0) hω As A B hρ (k + 1) hj
  simp only [hB0, ← hD, ← hTdef, ← hF] at hid
  obtain ⟨hlow, htop⟩ := ZeroDamping.modulus_coeff_harmonic D hT.le hk1 fun j hj1 hjk => by
    rcases Nat.lt_or_ge j 2 with hj | hj
    · obtain rfl : j = 1 := by omega
      rw [(BlockAllOrdersHarmonic.cS_low D).2.2.2.1, hre]
    · exact hrek j hj hjk
  have hτ : ∀ j, 1 ≤ j → j ≤ k → (CriticalBranch.effCoeff (CriticalBranch.mtc fun ε =>
      fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
        Periodic.monodromy (fun t => ε • F t) T 0) j).trace =
      (CriticalBranch.mtc (fun ε => BlockAllOrdersHarmonic.hS (k + 1) T
        (BlockAllOrdersHarmonic.gS D (k + 1) ε) ε) j).trace +
        CriticalBranch.detCoeff (CriticalBranch.mtc (fun ε => BlockAllOrdersHarmonic.hS (k + 1) T
          (BlockAllOrdersHarmonic.gS D (k + 1) ε) ε)) (j - 1) := fun j hj1 hjk => by
    have h := hδ (j - 1)
    rw [hφ, (hid (j - 1) (by omega)).2] at h
    rw [hφ, (hid j (by omega)).1, h, add_zero]
  have h := det_branch_flat hΨ hΨ0 hρ hτ0 hδ (k := k)
    (fun j hj1 hjk => by rw [hτ j hj1 hjk.le]; exact hlow j hj1 hjk)
    (by rw [hτ k hk1 le_rfl, htop]; exact mul_neg_of_pos_of_neg (by positivity) hneg)
  filter_upwards [h] with ε hε
  rw [hmono ε] at hε
  exact hε

/-- **The centre's edge with every `harmK` and every damping coefficient zero.** For
`fullN 0 0 ω A_s A₁ B 0 ε` (`ω > 0`, `T = 2π/ω`, `ρ(e^{TA_s}) < 1`) with harmonic data `D`,
`Re a₁ = 0`, `harmK D n = 0` for every `n` and `Re aₖ = 0` for every `k ≥ 2` (the case left open
by `core_centre_edge_flat` and `core_centre_edge_det_flat`): for all small `ε > 0`, `−1` is an
exact Floquet multiplier, every multiplier lies in the closed unit disc, `−1` is the only one on
the unit circle, and `−1` is semisimple exactly when every Taylor coefficient
`effCoeff (frameCoeff F T e^{TA_s}) j` of the effective critical matrix vanishes (`F = Fzc`,
`nil_branch_flat`: `tr F ≡ det F ≡ 0`, so the effective matrix is nilpotent; it is zero, and the
monodromy power bounded, or nonzero, and `−1` carries a Jordan block: solutions grow linearly).
The coefficient `j = 0` is `T` times the averaged critical block
(`BlockAllOrders.frame_effCoeff_zero`), so a nonzero mean critical block already makes `−1`
defective. -/
@[tmio T, powerlib_foundation] theorem core_centre_edge_nil_flat {ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hre : (coreData ω As A B).a1.re = 0) (hK0 : ∀ n, harmK (coreData ω As A B) n = 0)
    (hall : ∀ j, 2 ≤ j → (aS (coreData ω As A B) j).re = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (-1 : ℂ) ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)) ∧
      (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1) ∧
      (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ → μ = -1) ∧
      ((∀ v : Fin 2 ⊕ Y → ℂ, ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) ^ 2 *ᵥ v = 0 →
        ((Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) *ᵥ v = 0) ↔
        ∀ j, CriticalBranch.effCoeff (BlockAllOrders.frameCoeff
          (BlockAveraging.Fzc 0 0 ω (2 * Real.pi / ω) As A B) (2 * Real.pi / ω)
          (BlockAveraging.expS As (2 * Real.pi / ω))) j = 0) := by
  set D := coreData ω As A B with hD
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨MF, -, hM⟩ := BlockAveraging.exists_bound_Fzc 0 0 ω hT.le As A B
  set F := BlockAveraging.Fzc 0 0 ω T As A B with hF
  obtain ⟨hΨ, hmtc, hΨ0⟩ := BlockAllOrders.frame_family hM hT.le (BlockAveraging.expS As T)
  have hmono : ∀ ε, fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
      Periodic.monodromy (fun t => ε • F t) T 0 =
      Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) T 0 := fun ε =>
    (BlockAveraging.fromBlocks_neg_one_mul _ _).trans
      (BlockAveraging.monodromy_fullB_frame 0 0 hω As A B ε).symm
  have hφ : CriticalBranch.mtc (fun ε => fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
      Periodic.monodromy (fun t => ε • F t) T 0) =
      BlockAllOrders.frameCoeff F T (BlockAveraging.expS As T) := funext hmtc
  have hB0 := ZeroDamping.add_fromBlocks_slowFlow_zero B
  have hreall : ∀ j, 1 ≤ j → (aS D j).re = 0 := fun j hj => by
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · obtain rfl : j = 1 := by omega
      rw [(BlockAllOrdersHarmonic.cS_low D).2.2.2.1, hre]
    · exact hall j h2
  -- every determinant coefficient vanishes (`δⱼ = T² harmK D j`)
  have hδ : ∀ j, CriticalBranch.detCoeff (CriticalBranch.effCoeff (CriticalBranch.mtc fun ε =>
      fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
        Periodic.monodromy (fun t => ε • F t) T 0)) j = 0 := fun j => by
    obtain ⟨hiff, -⟩ := AllOrdersIdentification.frame_detCoeff_harmonic (s := 0) (d := 0) hω
      As A B hρ (j + 1)
    simp only [hB0, ← hD, ← hTdef, ← hF] at hiff
    rw [hφ]; exact hiff.mp (fun i _ => hK0 i) j (Nat.lt_succ_self j)
  -- every trace coefficient vanishes (`τⱼ + δⱼ₋₁ = 2T Re a_{j+1}`)
  have hτ : ∀ j, (CriticalBranch.effCoeff (CriticalBranch.mtc fun ε =>
      fromBlocks (-1) 0 0 (BlockAveraging.expS As T) *
        Periodic.monodromy (fun t => ε • F t) T 0) j).trace = 0 := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [hφ, AllOrdersIdentification.frame_trace_zero (s := 0) (d := 0) hω As A B hρ, hB0,
        ← hD, hre]
      simp
    · have hid := fun i (hi : i < j + 1) =>
        AllOrdersIdentification.frame_eq_harmonic (s := 0) (d := 0) hω As A B hρ (j + 1) hi
      simp only [hB0, ← hD, ← hTdef, ← hF] at hid
      obtain ⟨-, htop⟩ := ZeroDamping.modulus_coeff_harmonic D hT.le hj1
        fun i hi1 _ => hreall i hi1
      have h := hδ (j - 1)
      rw [hφ, (hid (j - 1) (by omega)).2] at h
      rw [hreall (j + 1) (by omega), mul_zero, h, add_zero] at htop
      rw [hφ, (hid j (by omega)).1, htop]
  have h := nil_branch_flat hΨ hΨ0 hρ hτ hδ
  filter_upwards [h] with ε hε
  rw [hmono ε, hφ] at hε
  exact hε

section Physical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The monodromy of the physical system is that of its modal core, conjugated by the modal
coordinates (`BlockAveraging.physJ_eq`, `BlockAveraging.transition_conj`). -/
@[tmio T, powerlib_foundation] private theorem physical_monodromy {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (Transform.complexSymm 0 (ω / 2)) 0 0 As)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (ε : ℝ) :
    Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0 =
      P * Periodic.monodromy (BlockAveraging.fullN 0 0 ω As (Q.map (algebraMap ℝ ℂ) * A1 *
        P.map (algebraMap ℝ ℂ)) (Q * A0' * P) 0 ε) (2 * Real.pi / ω) 0 * Q := by
  have hT : 0 ≤ 2 * Real.pi / ω := by positivity
  rw [show BlockAveraging.physJ A0c A0' A1 0 ω ε = fun t => P * BlockAveraging.fullN 0 0 ω As
      (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P) 0 ε t * Q from
    funext fun t => (by
      rw [BlockAveraging.physJ_eq hPQ hA0 A0' A1 0 ε t]
      simp only [show (fun ε t => Q * (0 : ℝ → ℝ → Matrix X X ℝ) ε t * P) = 0 from by
        funext ε t; simp]), Periodic.monodromy, zero_add,
    BlockAveraging.transition_conj (BlockAveraging.continuous_fullN _ _ _ _ _ _ 0 _
        continuous_const) hPQ hQP hT, Periodic.monodromy, zero_add]

/-- Semisimplicity of an eigenvalue is invariant under a similarity `P Φ Q` (`P Q = Q P = I`). -/
@[tmio T, powerlib_foundation] private theorem semisimple_conj_iff
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) (Φ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (μ : ℂ) :
    (∀ v : X → ℂ, ((P * Φ * Q).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
        ((P * Φ * Q).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0) ↔
      ∀ v : Fin 2 ⊕ Y → ℂ, (Φ.map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
        (Φ.map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0 := by
  have hQPc : Q.map (algebraMap ℝ ℂ) * P.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hQP, Matrix.map_one _ (map_zero _) (map_one _)]
  have hPQc : P.map (algebraMap ℝ ℂ) * Q.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hPQ, Matrix.map_one _ (map_zero _) (map_one _)]
  set N := Φ.map (algebraMap ℝ ℂ) - μ • 1 with hN
  have hconj : (P * Φ * Q).map (algebraMap ℝ ℂ) - μ • 1 =
      P.map (algebraMap ℝ ℂ) * N * Q.map (algebraMap ℝ ℂ) := by
    rw [hN, Matrix.map_mul, Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hPQc]
  rw [hconj]
  refine ⟨fun h v hv => ?_, fun h v hv => FlatBranch.semisimple_conj hQPc h v hv⟩
  have hsq : (P.map (algebraMap ℝ ℂ) * N * Q.map (algebraMap ℝ ℂ)) ^ 2 =
      P.map (algebraMap ℝ ℂ) * N ^ 2 * Q.map (algebraMap ℝ ℂ) := by
    rw [sq, sq]
    calc P.map (algebraMap ℝ ℂ) * N * Q.map (algebraMap ℝ ℂ) *
          (P.map (algebraMap ℝ ℂ) * N * Q.map (algebraMap ℝ ℂ)) =
        P.map (algebraMap ℝ ℂ) * N * (Q.map (algebraMap ℝ ℂ) * P.map (algebraMap ℝ ℂ)) * N *
          Q.map (algebraMap ℝ ℂ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQPc, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h1 := h (P.map (algebraMap ℝ ℂ) *ᵥ v) (by
    rw [hsq, Matrix.mulVec_mulVec, Matrix.mul_assoc, hQPc, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero])
  have h2 := congrArg (Q.map (algebraMap ℝ ℂ) *ᵥ ·) h1
  simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h2
  simp only [← Matrix.mul_assoc, hQPc, Matrix.one_mul] at h2
  rwa [Matrix.mul_assoc, hQPc, Matrix.mul_one] at h2

/-- **The centre's edge in physical coordinates.** For `A₀c + ε(A₀' + Re{A₁ e^{jωt}})` with real
modal coordinates `P`, `Q = P⁻¹` (`Q A₀c P = diag(complexSymm(0, ω/2), A_s)`,
`ρ(e^{TA_s}) < 1`) and the harmonic data `D` of the modal core with `Re a₁ = 0` and
`|b₁| = |a₁|`: `secondM D < 0` gives Floquet instability, and `Re a₂ < 0` with `secondM D > 0`
puts every Floquet multiplier inside the unit circle, for all small `ε > 0`; `secondM D > 0`
alone makes every multiplier `μ` with `|μ| ≥ 1` non-real and semisimple, with `μ̄` the only
other one; for `harmK D 1 = … = harmK D (n−1) = 0 < harmK D n` (`n ≥ 1`) and
`Re a₂ = … = Re a_k = 0` with `k ≥ 1` the sign of `Re a_{k+1}` decides (`< 0`: every
multiplier inside, `> 0`: Floquet instability); `harmK D 1 = … = harmK D (n−1) = 0 > harmK D n`
gives Floquet instability. For `secondM D = 0` (`n = 2`, `k = 1`) the sign of `thirdK D` decides
(`> 0` with `Re a₂ < 0`: every multiplier inside; `< 0`, whatever `Re a₂`: Floquet
instability). -/
@[tmio T, powerlib_foundation] theorem physical_centre_edge {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (Transform.complexSymm 0 (ω / 2)) 0 0 As)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hre : (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)).a1.re = 0)
    (hab : ‖(coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)).b1‖ = ‖(coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 *
        P.map (algebraMap ℝ ℂ)) (Q * A0' * P)).a1‖) :
    (secondM (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) ∧
    ((coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)).a2.re < 0 →
      0 < secondM (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (0 < secondM (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ → μ.im ≠ 0 ∧
        (∀ μ' ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ'‖ → μ' = μ ∨ μ' = star μ) ∧
        ∀ v : X → ℂ, ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
          ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
            (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0) ∧
    (∀ n, 1 ≤ n → (∀ i, 1 ≤ i → i < n → harmK (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 *
        P.map (algebraMap ℝ ℂ)) (Q * A0' * P)) i = 0) →
      0 < harmK (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) n → ∀ k, 1 ≤ k →
      (∀ j, 2 ≤ j → j ≤ k → (aS (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 *
        P.map (algebraMap ℝ ℂ)) (Q * A0' * P)) j).re = 0) →
      ((aS (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
          (Q * A0' * P)) (k + 1)).re < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (0 < (aS (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
          (Q * A0' * P)) (k + 1)).re → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω))) ∧
    (∀ n, (∀ i, 1 ≤ i → i < n → harmK (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 *
        P.map (algebraMap ℝ ℂ)) (Q * A0' * P)) i = 0) →
      harmK (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) n < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := core_centre_edge hω As _ _ hρ hre hab
  obtain ⟨t1, t2⟩ := BlockThirdOrderClosedForm.physical_transfer hω hPQ hQP As hA0 A0' A1
  refine ⟨fun h => t2 (c1 h), fun h hb => t1 (c2 h hb), fun h => ?_,
    fun n hn hK hb k hk hr => ⟨fun h3 => t1 ((c4 n hn hK hb k hk hr).1 h3),
      fun h3 => t2 ((c4 n hn hK hb k hk hr).2 h3)⟩,
    fun n hK hn => t2 (c5 n hK hn)⟩
  filter_upwards [c3 h] with ε hε
  rw [physical_monodromy hω hPQ hQP As hA0 A0' A1 ε]
  exact pair_conj hPQ hQP hε

/-- **The flat cases on the centre's edge in physical coordinates.** For
`A₀c + ε(A₀' + Re{A₁ e^{jωt}})` with real modal coordinates `P`, `Q = P⁻¹`
(`Q A₀c P = diag(complexSymm(0, ω/2), A_s)`, `ρ(e^{TA_s}) < 1`) and the harmonic data `D` of the
modal core with `Re a₁ = 0`, for all small `ε > 0`:
* the flat modulus (`|b₁| = |a₁|`, the first nonzero `harmK D n > 0`, `Re aₖ = 0` for every
  `k ≥ 2`; `core_centre_edge_flat`): every Floquet multiplier lies in the closed unit disc, there
  is a non-real multiplier of modulus one, and the multipliers on the unit circle are one simple
  non-real pair `μ, μ̄`, semisimple;
* the flat determinant (`harmK D n = 0` for every `n`, `Re a₂ = … = Re a_k = 0 > Re a_{k+1}`;
  `core_centre_edge_det_flat`): `−1` is an exact multiplier, simple and semisimple, every
  multiplier lies in the closed unit disc and `−1` is the only one on the unit circle;
* the doubly flat case (`harmK D n = 0` for every `n`, `Re aₖ = 0` for every `k ≥ 2`;
  `core_centre_edge_nil_flat`): `−1` is an exact double multiplier, the only one on the unit
  circle, every multiplier lies in the closed unit disc, and `−1` is semisimple exactly when every
  Taylor coefficient of the effective critical matrix of the modal core vanishes.
The multipliers and their semisimplicity are those of the modal core (`physical_monodromy`). -/
@[tmio T, powerlib_foundation] theorem physical_centre_edge_flat {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (Transform.complexSymm 0 (ω / 2)) 0 0 As)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hre : (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)).a1.re = 0) :
    (‖(coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)).b1‖ = ‖(coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 *
          P.map (algebraMap ℝ ℂ)) (Q * A0' * P)).a1‖ →
      ∀ n, (∀ i, 1 ≤ i → i < n → harmK (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 *
        P.map (algebraMap ℝ ℂ)) (Q * A0' * P)) i = 0) →
      0 < harmK (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) n →
      (∀ j, 2 ≤ j → (aS (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) j).re = 0) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1) ∧
        (∃ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), ‖μ‖ = 1 ∧ μ.im ≠ 0) ∧
        ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ → μ.im ≠ 0 ∧
          (∀ μ' ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
            (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ'‖ → μ' = μ ∨ μ' = star μ) ∧
          ∀ v : X → ℂ, ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
            (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
            ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
              (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0) ∧
    ((∀ n, harmK (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) n = 0) → ∀ k, 1 ≤ k →
      (∀ j, 2 ≤ j → j ≤ k → (aS (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 *
        P.map (algebraMap ℝ ℂ)) (Q * A0' * P)) j).re = 0) →
      (aS (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) (k + 1)).re < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (-1 : ℂ) ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)) ∧
        (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1) ∧
        (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ → μ = -1) ∧
        ∀ v : X → ℂ, ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) ^ 2 *ᵥ v = 0 →
          ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
            (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) *ᵥ v = 0) ∧
    ((∀ n, harmK (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) n = 0) →
      (∀ j, 2 ≤ j → (aS (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) j).re = 0) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (-1 : ℂ) ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)) ∧
        (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1) ∧
        (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ → μ = -1) ∧
        ((∀ v : X → ℂ, ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) ^ 2 *ᵥ v = 0 →
          ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
            (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) *ᵥ v = 0) ↔
          ∀ j, CriticalBranch.effCoeff (BlockAllOrders.frameCoeff
            (BlockAveraging.Fzc 0 0 ω (2 * Real.pi / ω) As
              (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P))
            (2 * Real.pi / ω) (BlockAveraging.expS As (2 * Real.pi / ω))) j = 0)) := by
  refine ⟨fun hab n hK hpos hall => ?_, fun hK0 k hk1 hrek hneg => ?_, fun hK0 hall => ?_⟩
  · filter_upwards [core_centre_edge_flat hω As _ _ hρ hre hab hK hpos hall] with ε ⟨h1, h2, h3⟩
    rw [physical_monodromy hω hPQ hQP As hA0 A0' A1 ε]
    refine ⟨?_, ?_, pair_conj hPQ hQP h3⟩
    · rw [BlockAveraging.spectrum_conj hPQ hQP]; exact h1
    · rw [BlockAveraging.spectrum_conj hPQ hQP]; exact h2
  · filter_upwards [core_centre_edge_det_flat hω As _ _ hρ hre hK0 hk1 hrek hneg] with ε hε
    rw [physical_monodromy hω hPQ hQP As hA0 A0' A1 ε, BlockAveraging.spectrum_conj hPQ hQP,
      semisimple_conj_iff hPQ hQP]
    exact hε
  · filter_upwards [core_centre_edge_nil_flat hω As _ _ hρ hre hK0 hall] with ε hε
    rw [physical_monodromy hω hPQ hQP As hA0 A0' A1 ε, BlockAveraging.spectrum_conj hPQ hQP,
      semisimple_conj_iff hPQ hQP]
    exact hε

end Physical

end powerlib.ParametricResonance.CentreEdge
