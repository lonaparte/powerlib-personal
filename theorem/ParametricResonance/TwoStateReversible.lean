import theorem.ParametricResonance.TwoStateConicAllOrders

/-! # The two-state family is reversible: `κ₃ = −κ₁²/2`, so `κ₃ = 0`

`TwoStateConicAllOrders.two_state_family_all_orders` decides the family
`ẍ + x + x² + b x³ − d x ẋ² = 3ε cos 2t − ε ẋ` at every order by the first nonvanishing coefficient
`κₖ` of the critical exponent (`μ_c = −1 − εκ(ε)`, `κ(ε) = ∑ κₖ εᵏ`), with `κ₁ = 0` and
`κ₂ = −Δ₃/π`. Numerically `κ₃ = 0` for every `(b, d)`. This file proves it from a symmetry.

* Time reversal (`transition_reverse`, `reversed_multiplier`): if `B(t) = −S A(c − t) S` with
  `S² = I` and `A` is `T`-periodic, then `Φ_B(t, s) = S Φ_A(c − t, c − s) S`, the monodromy of
  `B` is similar to the inverse of a monodromy of `A`, and the Floquet multipliers of `B` are the
  inverses of those of `A`.
* Reversibility of the oscillator (`cexField_refl`, `matX_cexField_refl`, `reversed_orbit`): with
  `S = diag(1, −1)` (`(x, −ẋ) ↦ (x, ẋ)`), `F(Sz, w) = −S F(z, w)` and `S A₀' S = A₀'`; if `y` is a
  forced orbit at `ε`, `S y(π/2 − t)` is a forced orbit at `−ε` (`cos 2(π/2 − t) = −cos 2t`), and
  its variational matrix is `−S J_ε(π/2 − t) S`.
* The reversible branch (`reversible_branch`): the critical multiplier `μ(ε) = −1 − εκ(ε)` and
  `1/μ(−ε)` are both multipliers at `ε`; the other multiplier `−1 + πε + O(ε²)` (`tr F̄₁₁ = −1`)
  separates them, so `μ(ε) μ(−ε) = 1` near `0`, i.e. `log(−μ_c)` is odd in `ε`. At order `ε⁴`:
  `2κ₃ + κ₁² = 0` (`two_state_reversible`).
* `two_state_kappa_three`: hence `κ₃ = 0` for every `(b, d)`; on the conic `Δ₃ = 0`
  (`κ₀ = κ₁ = κ₂ = κ₃ = 0`) the first nonvanishing coefficient has `k ≥ 4`
  (`two_state_conic_kappa_four`).

Scope.
* One explicit two-parameter family of normalized forced oscillators (two states, no stable
  block, zero detuning); generic mathematics, no engineering model. The identity holds for every
  coefficient series of the variational matrix along the forced orbits (they are unique,
  `SmoothAllOrders.jacobian_series_unique`).
* Only the order `ε⁴` of `μ_c(ε) μ_c(−ε) = 1` is extracted (`2κ₃ + κ₁² = 0`); the higher orders
  (`2κ₅ + 2κ₁κ₃ − κ₂² = 0`, …) follow from the same identity and are not stated. `κ₄` is not in
  closed form (numerically `κ₄ ≈ −1.254` at the degenerate point of
  `TwoStateCounterexample.two_state_degenerate`, a research note).

Source: the open item of `theorem/ParametricResonance/TwoStateConicAllOrders.lean` (Scope: "the
vanishing of `κ₃` is structural"); reversible systems (Arnold, *Geometrical
Methods in the Theory of ODEs*, §4; Lamb–Roberts, Physica D 112 (1998));
`CriticalBranch.critical_branch`, `SeriesAllOrders.series_frame_family`,
`SeriesAllOrders.physical_series_frame`, `SeriesAllOrders.seriesKappa_low`,
`SmoothAllOrders.analytic_orbit_ball`,
`Periodic.spectrum_monodromy`, LeanForControl `stateTransitionMatrix_mul_unique`,
`stateTransitionMatrix_inv`.

Results.
* `refl` — the reflection `S = diag(1, −1)`.
* `two_state_reversible` — `2κ₃ + κ₁² = 0` for every `(b, d)`.
* `two_state_kappa_three` — `κ₃ = 0` for every `(b, d)`.
* `two_state_conic_kappa_four` — on the conic `κ₀ = ⋯ = κ₃ = 0`.

Corrections.
None: an extension (`κ₃` of `TwoStateConicAllOrders`).

Family and connection conclusions.
None: static evidence on periodically forced ODEs (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.TwoStateReversible

set_option maxSynthPendingDepth 3

open Matrix Set Filter Topology Complex
open scoped Matrix.Norms.Operator
open PolynomialField TwoStateCounterexample TwoStateCounterexampleOrbit TwoStateConicAllOrders
open ForcedOrbit (matX smJ smA1)
open SeriesAllOrders (seriesKappa physSeries seriesFrameCoeff)
open Transform (complexSymm)
open BlockAveraging (physJ physLeft physRight expS)
open CriticalBranch

local notation "X₂" => Fin 2 ⊕ Empty

/-! ## Time reversal of a linear periodic system -/

section Reversal

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The conjugation `M ↦ S M S` as a continuous linear map. -/
private def conjS (S : Matrix X X ℝ) : Matrix X X ℝ →L[ℝ] Matrix X X ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => S * M * S
      map_add' := fun M N => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }

/-- **Time reversal of the transition matrix.** If `B(t) = −S A(c − t) S` with `S² = I`, then
`Φ_B(t, s) = S Φ_A(c − t, c − s) S`. -/
@[tmio T, powerlib_foundation] private theorem transition_reverse {A B : ℝ → Matrix X X ℝ}
    (hA : Continuous A) (hB : Continuous B) {S : Matrix X X ℝ} (hS : S * S = 1) {c : ℝ}
    (hBA : ∀ t, B t = -(S * A (c - t) * S)) (t s : ℝ) :
    Periodic.transition B t s = S * Periodic.transition A (c - t) (c - s) * S := by
  obtain ⟨Bd, hBd⟩ := (isCompact_uIcc (a := s) (b := t)).exists_bound_of_continuousOn
    hB.continuousOn
  set Y : ℝ → Matrix X X ℝ := fun τ => S * Periodic.transition A (c - τ) (c - s) * S with hY
  have hYs : IsIntegralCurveOn Y (Periodic.matField B) (Set.uIcc s t) := by
    intro r _
    have h1 := (Dynamics.stm_hasDerivAt hA (c - r) (c - s)).scomp r
      ((hasDerivAt_const r c).sub (hasDerivAt_id r))
    have h2 := (conjS S).hasFDerivAt.comp_hasDerivAt r h1
    have key : conjS S (((0 : ℝ) - 1) • (A (c - r) *
        LinearSystems.stateTransitionMatrix A (c - r) (c - s))) = Periodic.matField B r (Y r) := by
      show S * (((0 : ℝ) - 1) • (A (c - r) *
        LinearSystems.stateTransitionMatrix A (c - r) (c - s))) * S = B r * Y r
      rw [hBA r, hY]
      simp only [zero_sub, neg_one_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S S, hS, Matrix.one_mul]
    exact (h2.congr_deriv key).hasDerivWithinAt
  have hu := LinearSystems.stateTransitionMatrix_mul_unique hB (M := Bd)
    (fun r hr => hBd r hr) _
    (hYs.isIntegralSolution (hB.continuousOn.mul hYs.continuousOn)) hYs.continuousOn t
    Set.right_mem_uIcc
  have h0 : Y s = 1 := by
    simp [hY, LinearSystems.stateTransitionMatrix_self, hS]
  rw [h0, Matrix.mul_one] at hu
  exact hu.symm

/-- **The multipliers of the reversed system are the inverse multipliers.** If
`B(t) = −S A(c − t) S` (`S² = I`) and `A` is `T`-periodic and bounded, every Floquet multiplier
`μ` of `B` over `[0, T]` has `μ⁻¹` a Floquet multiplier of `A`. -/
@[tmio T, powerlib_foundation] private theorem reversed_multiplier {A B : ℝ → Matrix X X ℝ}
    (hA : Continuous A) (hB : Continuous B) {S : Matrix X X ℝ} (hS : S * S = 1) {c : ℝ}
    (hBA : ∀ t, B t = -(S * A (c - t) * S)) {T M : ℝ} (hT : 0 ≤ T) (hM : ∀ t, ‖A t‖ ≤ M)
    (hP : Function.Periodic A T) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((Periodic.monodromy B T 0).map (algebraMap ℝ ℂ))) :
    μ⁻¹ ∈ spectrum ℂ ((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ)) := by
  set N := Periodic.monodromy A T (c - T) with hN
  have hBN : Periodic.monodromy B T 0 = S * N⁻¹ * S := by
    rw [Periodic.monodromy, zero_add, transition_reverse hA hB hS hBA, sub_zero]
    obtain ⟨-, hinv⟩ := LinearSystems.stateTransitionMatrix_inv hA (t := c) (τ := c - T)
      (M := M) (fun r _ => hM r)
    rw [hN, Periodic.monodromy, show c - T + T = c by ring, hinv]
  obtain ⟨hunit, -⟩ := LinearSystems.stateTransitionMatrix_inv hA (t := c) (τ := c - T)
    (M := M) (fun r _ => hM r)
  have hNu : IsUnit N := by
    rw [hN, Periodic.monodromy, show c - T + T = c by ring]; exact hunit
  have hNN : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N ((Matrix.isUnit_iff_isUnit_det N).1 hNu)
  rw [← Periodic.spectrum_monodromy hA hM hT hP (c - T)]
  rw [hBN] at hμ
  obtain ⟨v, hv, hMv⟩ := LTI.mem_spectrum_iff_exists_eigvec.1 hμ
  set w := S.map (algebraMap ℝ ℂ) *ᵥ v with hw
  have hSc : S.map (algebraMap ℝ ℂ) * S.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hS, Matrix.map_one _ (map_zero _) (map_one _)]
  have hNc : N.map (algebraMap ℝ ℂ) * N⁻¹.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hNN, Matrix.map_one _ (map_zero _) (map_one _)]
  have hw0 : w ≠ 0 := by
    intro h; apply hv
    rw [← Matrix.one_mulVec v, ← hSc, ← Matrix.mulVec_mulVec, ← hw, h, Matrix.mulVec_zero]
  have hNw : N⁻¹.map (algebraMap ℝ ℂ) *ᵥ w = μ • w := by
    have h1 : (S * N⁻¹ * S).map (algebraMap ℝ ℂ) = S.map (algebraMap ℝ ℂ) *
        N⁻¹.map (algebraMap ℝ ℂ) * S.map (algebraMap ℝ ℂ) := by
      rw [Matrix.map_mul, Matrix.map_mul]
    rw [h1] at hMv
    have h2 : S.map (algebraMap ℝ ℂ) * (S.map (algebraMap ℝ ℂ) * N⁻¹.map (algebraMap ℝ ℂ) *
        S.map (algebraMap ℝ ℂ)) = N⁻¹.map (algebraMap ℝ ℂ) * S.map (algebraMap ℝ ℂ) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hSc, Matrix.one_mul]
    calc N⁻¹.map (algebraMap ℝ ℂ) *ᵥ w
        = S.map (algebraMap ℝ ℂ) *ᵥ ((S.map (algebraMap ℝ ℂ) * N⁻¹.map (algebraMap ℝ ℂ) *
            S.map (algebraMap ℝ ℂ)) *ᵥ v) := by
          rw [hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h2]
      _ = μ • w := by rw [hMv, Matrix.mulVec_smul, hw]
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hNw
    apply hw0
    rw [← Matrix.one_mulVec w, ← hNc, ← Matrix.mulVec_mulVec, hNw, Matrix.mulVec_zero]
  refine LTI.mem_spectrum_iff_exists_eigvec.2 ⟨w, hw0, ?_⟩
  have h2 := congrArg (fun u => N.map (algebraMap ℝ ℂ) *ᵥ u) hNw
  simp only [Matrix.mulVec_mulVec, hNc, Matrix.one_mulVec, Matrix.mulVec_smul] at h2
  calc N.map (algebraMap ℝ ℂ) *ᵥ w = μ⁻¹ • (μ • (N.map (algebraMap ℝ ℂ) *ᵥ w)) := by
        rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
    _ = μ⁻¹ • w := by rw [← h2]

end Reversal

/-! ## The frame coefficients -/

section Regular

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open RemainderSecond (frameConj) in
/-- The physical frame coefficients are continuous with a geometric bound (a copy of the private
step of `SeriesAllOrders.physical_series_all_orders`). -/
@[tmio T, powerlib_foundation] private theorem physSeries_regular₂ {ω : ℝ} (hω : 0 < ω)
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) {R : ℕ → ℝ → Matrix X X ℝ}
    (hR : ∀ n, Continuous (R n)) {C r : ℝ} (hr : 0 ≤ r)
    (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n) :
    (∀ n, Continuous (physSeries P Q As ω A0' A1 R n)) ∧ ∃ C', 0 ≤ C' ∧
      ∀ n t, ‖physSeries P Q As ω A0' A1 R n t‖ ≤ C' * max r 1 ^ n := by
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨MF, hMF0, hMF⟩ := BlockAveraging.exists_bound_Fzc 0 0 ω hT.le As
    (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)
  obtain ⟨CP, hCP0, hCP⟩ := BlockAveraging.exists_bound_psi ω As T
  have hQRP : ∀ n, Continuous (fun t => Q * R n t * P) := fun n =>
    (continuous_const.matrix_mul (hR n)).matrix_mul continuous_const
  refine ⟨fun n => ?_, max MF (CP * (‖Q‖ * C * ‖P‖) * CP), by positivity, fun n t => ?_⟩
  · rcases n with _ | n
    · exact BlockAveraging.continuous_Fzc 0 0 ω T As _ _
    · exact RemainderSecond.continuous_frameConj ω T As (hQRP n)
  · have hr1 : 1 ≤ max r 1 := le_max_right _ _
    rcases n with _ | n
    · rw [pow_zero, mul_one]
      exact (hMF t).trans (le_max_left _ _)
    · have hb : ∀ s ∈ Set.Icc 0 T, ‖Q * R n s * P‖ ≤ ‖Q‖ * C * ‖P‖ * r ^ n := fun s _ =>
        calc ‖Q * R n s * P‖ ≤ ‖Q‖ * ‖R n s‖ * ‖P‖ :=
              (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
                (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))
          _ ≤ ‖Q‖ * (C * r ^ n) * ‖P‖ := by gcongr; exact hRb n s
          _ = ‖Q‖ * C * ‖P‖ * r ^ n := by ring
      have h := RemainderSecond.norm_frameConj_le ω As hT.le hCP0 hCP hb t
      have hrn : r ^ n ≤ max r 1 ^ (n + 1) :=
        (pow_le_pow_left₀ hr (le_max_left r 1) n).trans
          (pow_le_pow_right₀ hr1 (Nat.le_succ n))
      calc ‖physSeries P Q As ω A0' A1 R (n + 1) t‖ ≤ CP * (‖Q‖ * C * ‖P‖ * r ^ n) * CP := h
        _ = CP * (‖Q‖ * C * ‖P‖) * CP * r ^ n := by ring
        _ ≤ max MF (CP * (‖Q‖ * C * ‖P‖) * CP) * max r 1 ^ (n + 1) :=
            mul_le_mul (le_max_right _ _) hrn (by positivity) (by positivity)

end Regular

/-! ## The reflection of the two-state oscillator -/

section Reflection

/-- The reflection `S = diag(1, −1)` (`(x, −ẋ) ↦ (x, ẋ)`). -/
def refl : Matrix X₂ X₂ ℝ := fromBlocks !![1, 0; 0, -1] 0 0 0

@[tmio T, powerlib_foundation] private theorem refl_sq : refl * refl = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;> simp [refl, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two]
  all_goals first | exact i.elim | exact j.elim

@[tmio T, powerlib_foundation] private theorem refl_apply_abs (z : X₂ → ℝ) (i : X₂) :
    |(refl *ᵥ z) i| = |z i| := by
  rcases i with i | i
  · fin_cases i <;> simp [refl, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  · exact i.elim

@[tmio T, powerlib_foundation] private theorem refl_norm (z : X₂ → ℝ) : ‖refl *ᵥ z‖ = ‖z‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, refl_apply_abs, ← Real.norm_eq_abs]; exact norm_le_pi_norm z i
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, ← refl_apply_abs, ← Real.norm_eq_abs]; exact norm_le_pi_norm _ i

/-- The Jacobian of the field in coordinates. -/
@[tmio T, powerlib_foundation] private theorem matX_cexField (b d : ℝ) (q : (X₂ → ℝ) × ℝ) :
    matX (cexField b d) q = fromBlocks !![0, -1; 1 + 2 * q.1 (Sum.inl 0) +
      3 * b * q.1 (Sum.inl 0) ^ 2 - d * q.1 (Sum.inl 1) ^ 2,
      -(2 * d * q.1 (Sum.inl 0) * q.1 (Sum.inl 1))] 0 0 0 := by
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  rw [cexField, matX_polyField_mulVec]
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [cexLin, cexQuad, cexCub, crd, u0, u1, fromBlocks, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring
  · exact i.elim

/-- **The oscillator is reversible.** `F(Sz, w) = −S F(z, w)`. -/
@[tmio T, powerlib_foundation] private theorem cexField_refl (b d : ℝ) (z : X₂ → ℝ) (w : ℝ) :
    cexField b d (refl *ᵥ z, w) = -(refl *ᵥ cexField b d (z, w)) := by
  funext i
  obtain ⟨e0, e1⟩ := cexField_apply b d (refl *ᵥ z, w)
  obtain ⟨f0, f1⟩ := cexField_apply b d (z, w)
  rcases i with i | i
  · fin_cases i
    · simp only [Fin.zero_eta] at e0 ⊢
      rw [e0]
      simp [refl, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, f0, f1]
    · simp only [Fin.mk_one] at e1 ⊢
      rw [e1]
      simp [refl, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, f0, f1]
  · exact i.elim

/-- The Jacobian of a reversible field: `∂ₓF(Sz, w) = −S ∂ₓF(z, w) S`. -/
@[tmio T, powerlib_foundation] private theorem matX_cexField_refl (b d : ℝ) (z : X₂ → ℝ)
    (w : ℝ) : matX (cexField b d) (refl *ᵥ z, w) = -(refl * matX (cexField b d) (z, w) * refl) := by
  rw [matX_cexField, matX_cexField]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;> simp [refl, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  all_goals first | exact i.elim | exact j.elim

@[tmio T, powerlib_foundation] private theorem refl_A0' : refl * cexA0' * refl = cexA0' := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;> simp [refl, cexA0', Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two]
  all_goals first | exact i.elim | exact j.elim

@[tmio T, powerlib_foundation] private theorem refl_A0'_mulVec (z : X₂ → ℝ) :
    refl *ᵥ (cexA0' *ᵥ z) = cexA0' *ᵥ (refl *ᵥ z) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;> simp [refl, cexA0', Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two]
  all_goals first | exact i.elim | exact j.elim

/-- **The reversed orbit.** If `y` is a forced orbit at `ε`, `ỹ(t) = S y(π/2 − t)` is a forced
orbit at `−ε` (`cos 2(π/2 − t) = −cos 2t`). -/
@[tmio T, powerlib_foundation] private theorem reversed_orbit {b d ε : ℝ} {y : ℝ → X₂ → ℝ}
    (hy : ∀ t, HasDerivAt y (cexField b d (y t, ε * (3 * Real.cos (2 * t))) +
      ε • (cexA0' *ᵥ y t)) t) (t : ℝ) :
    HasDerivAt (fun t => refl *ᵥ y (Real.pi / 2 - t))
      (cexField b d (refl *ᵥ y (Real.pi / 2 - t), -ε * (3 * Real.cos (2 * t))) +
        (-ε) • (cexA0' *ᵥ (refl *ᵥ y (Real.pi / 2 - t)))) t := by
  have h1 := (hy (Real.pi / 2 - t)).scomp t ((hasDerivAt_const t (Real.pi / 2)).sub
    (hasDerivAt_id t))
  have h2 := (Matrix.mulVecLin refl).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  have hc : Real.cos (2 * (Real.pi / 2 - id t)) = -Real.cos (2 * t) := by
    rw [id, show 2 * (Real.pi / 2 - t) = Real.pi - 2 * t by ring, Real.cos_pi_sub]
  show refl *ᵥ (((0 : ℝ) - 1) • (cexField b d (y (Real.pi / 2 - id t),
      ε * (3 * Real.cos (2 * (Real.pi / 2 - id t)))) +
      ε • (cexA0' *ᵥ y (Real.pi / 2 - id t)))) = _
  rw [hc, cexField_refl, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    refl_A0'_mulVec]
  have hw : ε * (3 * -Real.cos (2 * t)) = -ε * (3 * Real.cos (2 * t)) := by ring
  simp only [id, hw, zero_sub, neg_one_smul, neg_add, neg_smul, one_smul]

end Reflection

/-! ## The critical branch of a reversible family -/

section Branch

/-- A real Floquet multiplier of a `2 × 2` monodromy matrix is a root of `x² − tr M x + det M`. -/
@[tmio T, powerlib_foundation] private theorem real_root_of_mem {M : Matrix X₂ X₂ ℝ} {x : ℝ}
    (h : (x : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))) : x ^ 2 - M.trace * x + M.det = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map,
    Matrix.charpoly_of_card_eq_two (M := M) (by simp)] at h
  simp only [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X] at h
  have h' : ((x ^ 2 - M.trace * x + M.det : ℝ) : ℂ) = 0 := by
    rw [← h]; simp
  exact_mod_cast h'

/-- The Taylor coefficients of `ε ↦ f(−ε)`. -/
@[tmio T, powerlib_foundation] private theorem tc_comp_neg (f : ℝ → ℝ) (k : ℕ) :
    tc (fun ε => f (-ε)) k = (-1) ^ k * tc f k := by
  rw [tc, tc, iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, mul_div_assoc]

/-- An analytic function vanishing on a right neighbourhood of `0` has vanishing Taylor
coefficients. -/
@[tmio T, powerlib_foundation] private theorem tc_eq_zero_of_eventually {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε = 0) (k : ℕ) : tc f k = 0 := by
  by_contra hk
  have hex : ∃ k, tc f k ≠ 0 := ⟨k, hk⟩
  classical
  set k₀ := Nat.find hex
  have hk₀ : tc f k₀ ≠ 0 := Nat.find_spec hex
  have hlt : ∀ j < k₀, tc f j = 0 := fun j hj => by
    by_contra h'; exact Nat.find_min hex hj h'
  rcases lt_or_gt_of_ne hk₀ with hneg | hpos
  · obtain ⟨ε, hε1, hε2⟩ := ((eventually_neg_of_tc hf hlt hneg).and h).exists
    linarith
  · obtain ⟨ε, hε1, hε2⟩ := ((eventually_pos_of_tc hf hlt hpos).and h).exists
    linarith

/-- **The reversible critical branch.** Let `κ` be analytic at `0` with `κ(0) = 0` and `t`
analytic with `t(0) = −2`, `t'(0) > 0` (the trace of a monodromy `−I + O(ε)` whose second
multiplier moves away from `−1`). If for all small `ε > 0` both `μ(ε) = −1 − εκ(ε)` and
`1/μ(−ε)` are roots of `x² − t(ε) x + d(ε)` (written as `μ(−ε)² d − μ(−ε) t + 1 = 0`), then
`μ(ε) μ(−ε) = 1` to every order; at order four `2κ₃ + κ₁² = 0`. -/
@[tmio T, powerlib_foundation] private theorem reversible_branch {κ t d : ℝ → ℝ}
    (hκ : AnalyticAt ℝ κ 0) (hκ0 : κ 0 = 0) (ht : AnalyticAt ℝ t 0) (ht0 : t 0 = -2)
    (ht1 : 0 < tc t 1)
    (hroot : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (-1 - ε * κ ε) ^ 2 - t ε * (-1 - ε * κ ε) + d ε = 0 ∧
      1 - t ε * (-1 - (-ε) * κ (-ε)) + d ε * (-1 - (-ε) * κ (-ε)) ^ 2 = 0) :
    2 * tc κ 3 + tc κ 1 ^ 2 = 0 := by
  set μ : ℝ → ℝ := fun x => -1 - x * κ x with hμ
  set μn : ℝ → ℝ := fun x => μ (-x) with hμn
  have hμa : AnalyticAt ℝ μ 0 := analyticAt_const.sub (analyticAt_id.mul hκ)
  have hμna : AnalyticAt ℝ μn 0 :=
    AnalyticAt.comp_of_eq (g := μ) (f := fun x : ℝ => -x) hμa analyticAt_id.neg (by simp)
  have tcμ0 : tc μ 0 = -1 := by rw [tc_zero]; simp [hμ]
  have tcμs : ∀ k, tc μ (k + 1) = -tc κ k := fun k => by
    rw [hμ, tc_sub (f := fun _ => (-1 : ℝ)) (g := fun x => x * κ x) analyticAt_const
      (analyticAt_id.mul hκ), tc_const, tc_id_mul hκ]
    simp
  have tcμn : ∀ k, tc μn k = (-1) ^ k * tc μ k := fun k => tc_comp_neg μ k
  have hκ0' : tc κ 0 = 0 := by rw [tc_zero, hκ0]
  set H₁ : ℝ → ℝ := fun x => μ x * μn x - 1 with hH₁
  set H₂ : ℝ → ℝ := fun x => μ x * μn x + 1 - t x * μn x with hH₂
  have hH₁a : AnalyticAt ℝ H₁ 0 := (hμa.mul hμna).sub analyticAt_const
  have hH₂a : AnalyticAt ℝ H₂ 0 := ((hμa.mul hμna).add analyticAt_const).sub (ht.mul hμna)
  have hprod : ∀ k, tc (fun x => μ x * μn x) k =
      ∑ i ∈ Finset.range (k + 1), tc μ i * tc μn (k - i) := fun k => tc_mul hμa hμna k
  have hH₂0 : tc H₂ 0 = 0 := by
    rw [tc_zero]; simp [hH₂, hμn, hμ, ht0]; norm_num
  have hH₂1 : tc H₂ 1 = tc t 1 := by
    rw [hH₂, tc_sub (f := fun x => μ x * μn x + 1) (g := fun x => t x * μn x)
      ((hμa.mul hμna).add analyticAt_const) (ht.mul hμna),
      tc_add (f := fun x => μ x * μn x) (g := fun _ => (1 : ℝ)) (hμa.mul hμna) analyticAt_const,
      tc_const, hprod 1, tc_mul ht hμna]
    simp [Finset.sum_range_succ, tcμn, tcμ0, tcμs, hκ0', tc_zero, ht0]
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H₂ ε :=
    eventually_pos_of_tc hH₂a (k := 1) (fun j hj => by
      interval_cases j; exact hH₂0) (by rw [hH₂1]; exact ht1)
  have hzero : ∀ᶠ ε in 𝓝[>] (0 : ℝ), H₁ ε = 0 := by
    filter_upwards [hpos, hroot] with ε hp ⟨r1, r2⟩
    have hmul : H₁ ε * H₂ ε = 0 := by
      simp only [hH₁, hH₂, hμn, hμ, neg_neg] at hp ⊢
      linear_combination (-1 - (-ε) * κ (-ε)) ^ 2 * r1 - r2
    rcases mul_eq_zero.1 hmul with h | h
    · exact h
    · exact absurd h hp.ne'
  have h4 := tc_eq_zero_of_eventually hH₁a hzero 4
  rw [hH₁, tc_sub (f := fun x => μ x * μn x) (g := fun _ => (1 : ℝ)) (hμa.mul hμna)
    analyticAt_const, tc_const, hprod 4] at h4
  simp [Finset.sum_range_succ, tcμn, tcμ0, tcμs, hκ0'] at h4
  linear_combination h4

end Branch

/-! ## The two-state family -/

section Family

set_option maxHeartbeats 8000000 in
/-- **The critical multipliers of the two-state family at `ε` and `−ε` are inverse.** For every
`(b, d)` and every coefficient series `R` of the variational matrix along the forced orbits
(the series of `TwoStateConicAllOrders.two_state_family_all_orders`), the coefficients of the
critical exponent satisfy `2κ₃ + κ₁² = 0` (`μ_c(ε) μ_c(−ε) = 1` at order `ε⁴`, `μ_c = −1 − εκ(ε)`):
the oscillator is reversible, `F(Sz, w) = −S F(z, w)`, `S = diag(1, −1)`, so `S y(π/2 − t)` is the
forced orbit at `−ε` and its monodromy is similar to the inverse of the monodromy at `ε`
(`reversed_multiplier`); the second multiplier `−1 + πε + O(ε²)` (`tr F̄₁₁ < 0`) separates the
branches. -/
@[tmio T, powerlib_foundation] theorem two_state_reversible (b d : ℝ)
    {R : ℕ → ℝ → Matrix X₂ X₂ ℝ} (hRc : ∀ n, Continuous (R n)) {C r : ℝ} (hr : 0 ≤ r)
    (hRb : ∀ n t, ‖R n t‖ ≤ C * r ^ n)
    (hRJ : ∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) →
        (∀ t, ‖y t‖ ≤ c * |ε|) →
        (∀ t, HasDerivAt y (cexField b d (y t, ε * (3 * Real.cos (2 * t))) +
          ε • (cexA0' *ᵥ y t)) t) →
        ∀ t, matX (cexField b d) (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0' =
          physJ (fromBlocks (complexSymm 0 1) 0 0 0) cexA0' cexA1c (fun ε t => ∑' n, ε ^ n • R n t)
              2
            ε t) :
    2 * cexKappa R 3 + cexKappa R 1 ^ 2 = 0 := by
  -- the frame family of the series and its critical branch
  have hω : (0 : ℝ) < 2 := by norm_num
  have hT2 : (2 : ℝ) * Real.pi / 2 = Real.pi := by ring
  set Fs := physSeries (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0' cexA1c R
    with hFs
  set E := expS (0 : Matrix Empty Empty ℝ) Real.pi with hE
  obtain ⟨hFc, C', hC', hFb⟩ := physSeries_regular₂ hω (1 : Matrix X₂ X₂ ℝ) 1
    (0 : Matrix Empty Empty ℝ) cexA0' cexA1c hRc hr hRb
  set Φ : ℝ → Matrix X₂ X₂ ℝ := fun ε => fromBlocks (-1) 0 0 E *
    Periodic.monodromy (fun t => ∑' n, ε ^ (n + 1) • Fs n t) Real.pi 0 with hΦ
  obtain ⟨hΦa, hmtc, hΦ0⟩ := SeriesAllOrders.series_frame_family hFc hC'
    (by positivity : (0 : ℝ) ≤ max r 1) hFb Real.pi_pos.le E
  have hφ : mtc Φ = seriesFrameCoeff Fs Real.pi E := funext hmtc
  -- the first-order boundary data of the frame average (as in `physical_series_all_orders`)
  set B := (1 : Matrix X₂ X₂ ℝ) * cexA0' * 1 with hBd
  set Am := (1 : Matrix X₂ X₂ ℝ).map (algebraMap ℝ ℂ) * cexA1c *
    (1 : Matrix X₂ X₂ ℝ).map (algebraMap ℝ ℂ) with hAm
  have hshift := BlockAveraging.shift_conj (1 : Matrix X₂ X₂ ℝ) 1 cexA0'
  have hpump := BlockAveraging.pump_conj (1 : Matrix X₂ X₂ ℝ) 1 cexA1c
  rw [← hBd] at hshift
  rw [← hAm] at hpump
  have hlam := (two_state_family b d).1
  have hg := (two_state_family b d).2.1
  have hre : BlockAveraging.shiftRe B = -1 / 2 := by
    have := congrArg Complex.re hshift; rw [hlam] at this; simp at this; linarith
  have him : BlockAveraging.shiftIm B = 0 := by
    have := congrArg Complex.im hshift; rw [hlam] at this; simp at this; linarith
  have hF11 : ((2 * Real.pi / 2)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi / 2, Fs 0 t).toBlocks₁₁ =
      slowFlowMatrix (0 - BlockAveraging.shiftRe B) (0 - BlockAveraging.shiftIm B)
        (Element.pump Am.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2) :=
    BlockAveraging.average_toBlocks₁₁ 0 0 hω (0 : Matrix Empty Empty ℝ) Am B
  rw [hT2] at hF11
  have hdet : ((Real.pi)⁻¹ • ∫ t in (0 : ℝ)..Real.pi, Fs 0 t).toBlocks₁₁.det = 0 := by
    rw [hF11, det_slowFlowMatrix, hpump, hg, hre, him]; norm_num
  have htr : ((Real.pi)⁻¹ • ∫ t in (0 : ℝ)..Real.pi, Fs 0 t).toBlocks₁₁.trace < 0 := by
    rw [hF11, trace_slowFlowMatrix, hre]; norm_num
  have hf0 := (SeriesAllOrders.seriesKappa_low hFc Real.pi_pos.ne' E htr.ne).1
  have hdet' : (effCoeff (mtc Φ) 0).det = 0 := by
    rw [hφ, hf0, Matrix.det_smul, hdet, mul_zero]
  have htr' : (effCoeff (mtc Φ) 0).trace < 0 := by
    rw [hφ, hf0, Matrix.trace_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg Real.pi_pos htr
  have hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1 := by
    rw [Subsingleton.elim (E.map (algebraMap ℝ ℂ)) 0, spectrum.spectralRadius_zero]
    exact zero_lt_one
  obtain ⟨κ, hκa, hκ0, hκtc, hspec, -⟩ := critical_branch hΦa hΦ0 hρ hdet' htr'
  have hκk : ∀ k, tc κ k = cexKappa R k := fun k => by rw [hκtc, hφ]; rfl
  -- the trace of the frame family and its first coefficient
  set tf : ℝ → ℝ := fun ε => (Φ ε).trace with htf
  have htf' : tf = fun ε => Φ ε (Sum.inl 0) (Sum.inl 0) + Φ ε (Sum.inl 1) (Sum.inl 1) := by
    funext ε; simp [htf, Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_two]
  have htfa : AnalyticAt ℝ tf 0 := by
    rw [htf']; exact (hΦa _ _).add (hΦa _ _)
  have hΦ0' : Φ 0 = fromBlocks (-1) 0 0 E := hΦ0
  have htf0 : tf 0 = -2 := by
    rw [htf']; simp only [hΦ0']; simp [fromBlocks]; norm_num
  have htf1 : 0 < tc tf 1 := by
    have h20 : (mtc Φ 0).toBlocks₂₁ = 0 := by ext i j; exact i.elim
    have he := effCoeff_zero (mtc Φ) h20
    have hte : tc tf 1 = -(effCoeff (mtc Φ) 0).trace := by
      rw [he, htf', tc_add (hΦa _ _) (hΦa _ _)]
      simp [Matrix.trace, Fin.sum_univ_two, Matrix.toBlocks₁₁, mtc_apply]
      try rfl
    rw [hte]; linarith
  -- the physical monodromy is the frame family
  have hA0 : (1 : Matrix X₂ X₂ ℝ) * fromBlocks (complexSymm 0 1) 0 0 0 * 1 =
      fromBlocks (complexSymm 0 (2 / 2)) 0 0 (0 : Matrix Empty Empty ℝ) := by
    rw [Matrix.one_mul, Matrix.mul_one]; norm_num
  have hΦM : ∀ ε, |ε| * r < 1 → Φ ε = Periodic.monodromy
      (physJ (fromBlocks (complexSymm 0 1) 0 0 0) cexA0' cexA1c (fun ε t => ∑' n, ε ^ n • R n t) 2
          ε)
      Real.pi 0 := by
    intro ε hε
    have h := SeriesAllOrders.physical_series_frame hω (Matrix.one_mul 1) (Matrix.one_mul 1)
      (0 : Matrix Empty Empty ℝ) hA0 cexA0' cexA1c hRc hr hRb hε
    rw [Matrix.one_mul, Matrix.mul_one, hT2] at h
    rw [h, hΦ]
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;> simp [fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.toBlocks₁₁, Fin.sum_univ_two, Matrix.one_apply] <;> rfl
    all_goals first | exact i.elim | exact j.elim
  -- the forced orbits and their reversals
  have hF : AnalyticAt ℝ (cexField b d) (0, 0) :=
    (contDiff_polyField cexLin cexQuad (cexCub b d) (-u1)).contDiffAt.analyticAt
  obtain ⟨hF0, hmat, -⟩ := cex_smooth_data b d
  have hA0' : (1 : Matrix X₂ X₂ ℝ) * matX (cexField b d) (0, 0) * 1 =
      fromBlocks (complexSymm 0 (2 / 2)) 0 0 (0 : Matrix Empty Empty ℝ) := by
    rw [Matrix.one_mul, Matrix.mul_one, hmat]; norm_num
  have hsr : spectralRadius ℂ ((expS (0 : Matrix Empty Empty ℝ) (2 * Real.pi / 2)).map
      (algebraMap ℝ ℂ)) < 1 := by
    rw [Subsingleton.elim ((expS (0 : Matrix Empty Empty ℝ) (2 * Real.pi / 2)).map
      (algebraMap ℝ ℂ)) 0, spectrum.spectralRadius_zero]
    exact zero_lt_one
  obtain ⟨Minv, hL, hR⟩ := ForcedOrbit.exists_minv_of_modal hω (Matrix.one_mul 1)
    (Matrix.one_mul 1) (0 : Matrix Empty Empty ℝ) hA0' hsr
  obtain ⟨c, hc, hex⟩ := SmoothAllOrders.analytic_orbit_ball hF hF0 3 hω cexA0' hL hR
  simp only [zero_add, hT2] at hex
  have hJ := hRJ c
  have hJn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) →
      (∀ t, ‖y t‖ ≤ c * |-ε|) →
      (∀ t, HasDerivAt y (cexField b d (y t, -ε * (3 * Real.cos (2 * t))) +
        (-ε) • (cexA0' *ᵥ y t)) t) →
      ∀ t, matX (cexField b d) (y t, -ε * (3 * Real.cos (2 * t))) + (-ε) • cexA0' =
        physJ (fromBlocks (complexSymm 0 1) 0 0 0) cexA0' cexA1c (fun ε t => ∑' n, ε ^ n • R n t) 2
          (-ε) t :=
    nhdsWithin_le_nhds ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hJ)
  have hsn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((-1 - (-ε) * κ (-ε) : ℝ) : ℂ) ∈
      spectrum ℂ ((Φ (-ε)).map (algebraMap ℝ ℂ)) :=
    nhdsWithin_le_nhds ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hspec)
  have hsp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((-1 - ε * κ ε : ℝ) : ℂ) ∈
      spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)) := nhdsWithin_le_nhds hspec
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ε| * r < 1 ∧ |-ε| * r < 1 := by
    have h : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| * r < 1 := by
      have hc0 : Continuous fun ε : ℝ => |ε| * r := continuous_abs.mul continuous_const
      exact hc0.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [nhdsWithin_le_nhds h] with ε hε
    exact ⟨hε, by rw [abs_neg]; exact hε⟩
  have hnear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), -1 - (-ε) * κ (-ε) < 0 := by
    have hk : ContinuousAt (fun ε : ℝ => κ (-ε)) 0 :=
      ContinuousAt.comp_of_eq (g := κ) hκa.continuousAt continuousAt_neg (by simp)
    have hcont : ContinuousAt (fun ε : ℝ => -1 - (-ε) * κ (-ε)) 0 :=
      continuousAt_const.sub (continuousAt_neg.mul hk)
    exact nhdsWithin_le_nhds (hcont.eventually_lt continuousAt_const (by simp))
  have hroot : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (-1 - ε * κ ε) ^ 2 - tf ε * (-1 - ε * κ ε) +
      (Φ ε).det = 0 ∧ 1 - tf ε * (-1 - (-ε) * κ (-ε)) +
        (Φ ε).det * (-1 - (-ε) * κ (-ε)) ^ 2 = 0 := by
    filter_upwards [hex, nhdsWithin_le_nhds hJ, hJn, hsn, hsp, hsmall, hnear,
      self_mem_nhdsWithin] with ε hεex hεJ hεJn hεsn hεsp ⟨hr1, hr2⟩ hεnear (hε0 : 0 < ε)
    obtain ⟨y, hyp, hyb, hyd⟩ := hεex
    refine ⟨real_root_of_mem hεsp, ?_⟩
    -- the reversed orbit
    set yr : ℝ → X₂ → ℝ := fun t => refl *ᵥ y (Real.pi / 2 - t) with hyr
    have hyrp : ∀ t, yr (t + Real.pi) = yr t := fun t => by
      simp only [hyr]
      rw [show Real.pi / 2 - (t + Real.pi) = (Real.pi / 2 - t - Real.pi) by ring, ← hyp
        (Real.pi / 2 - t - Real.pi), sub_add_cancel]
    have hyrb : ∀ t, ‖yr t‖ ≤ c * |-ε| := fun t => by
      rw [abs_neg, abs_of_pos hε0]
      refine le_trans (le_of_eq ?_) (hyb (Real.pi / 2 - t))
      simp only [hyr]
      rw [refl_norm]
    have hyrd := reversed_orbit hyd
    have hJA : ∀ t, matX (cexField b d) (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0' =
        physJ (fromBlocks (complexSymm 0 1) 0 0 0) cexA0' cexA1c (fun ε t => ∑' n, ε ^ n • R n t) 2
          ε t := hεJ y hyp (fun t => by rw [abs_of_pos hε0]; exact hyb t) hyd
    have hJB := hεJn yr hyrp hyrb hyrd
    set A : ℝ → Matrix X₂ X₂ ℝ := fun t =>
      matX (cexField b d) (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0' with hAdef
    set Bm : ℝ → Matrix X₂ X₂ ℝ := fun t =>
      matX (cexField b d) (yr t, -ε * (3 * Real.cos (2 * t))) + (-ε) • cexA0' with hBdef
    have hBA : ∀ t, Bm t = -(refl * A (Real.pi / 2 - t) * refl) := fun t => by
      simp only [hBdef, hAdef, hyr]
      have hc : Real.cos (2 * (Real.pi / 2 - t)) = -Real.cos (2 * t) := by
        rw [show 2 * (Real.pi / 2 - t) = Real.pi - 2 * t by ring, Real.cos_pi_sub]
      rw [hc, matX_cexField_refl, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, refl_A0']
      rw [show -ε * (3 * Real.cos (2 * t)) = ε * (3 * -Real.cos (2 * t)) by ring]
      simp only [neg_add, neg_smul]
    have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hyd t).continuousAt
    have hAc : Continuous A := by
      simp only [hAdef]
      refine Continuous.add ?_ continuous_const
      have : (fun t => matX (cexField b d) (y t, ε * (3 * Real.cos (2 * t)))) = fun t =>
          fromBlocks !![0, -1; 1 + 2 * y t (Sum.inl 0) + 3 * b * y t (Sum.inl 0) ^ 2 -
            d * y t (Sum.inl 1) ^ 2, -(2 * d * y t (Sum.inl 0) * y t (Sum.inl 1))] 0 0 0 := by
        funext t; rw [matX_cexField]
      rw [this]
      have h0 : Continuous fun t => y t (Sum.inl 0) := (continuous_apply _).comp hyc
      have h1 : Continuous fun t => y t (Sum.inl 1) := (continuous_apply _).comp hyc
      refine continuous_pi fun i => continuous_pi fun j => ?_
      rcases i with i | i <;> rcases j with j | j
      · fin_cases i <;> fin_cases j <;> simp [fromBlocks] <;> fun_prop
      all_goals first | exact i.elim | exact j.elim
    have hBc : Continuous Bm := by
      rw [show Bm = fun t => -(refl * A (Real.pi / 2 - t) * refl) from funext hBA]
      exact ((continuous_const.matrix_mul (hAc.comp (continuous_const.sub
          continuous_id))).matrix_mul
        continuous_const).neg
    have hAp : Function.Periodic A Real.pi := fun t => by
      simp only [hAdef]
      rw [hyp, show 2 * (t + Real.pi) = 2 * t + 2 * Real.pi by ring, Real.cos_add_two_pi]
    obtain ⟨M, hM⟩ := Periodic.exists_bound_of_periodic hAc hAp Real.pi_pos
    have hmB : Φ (-ε) = Periodic.monodromy Bm Real.pi 0 := by
      rw [hΦM (-ε) hr2]
      congr 1
      exact (funext hJB).symm
    have hmA : Φ ε = Periodic.monodromy A Real.pi 0 := by
      rw [hΦM ε hr1]
      congr 1
      exact (funext hJA).symm
    rw [hmB] at hεsn
    have hinv := reversed_multiplier hAc hBc refl_sq hBA Real.pi_pos.le hM hAp hεsn
    rw [← hmA] at hinv
    have hinv' : (((-1 - (-ε) * κ (-ε))⁻¹ : ℝ) : ℂ) ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)) := by
      rw [Complex.ofReal_inv]; exact hinv
    have h := real_root_of_mem hinv'
    have hne : (-1 - (-ε) * κ (-ε)) ≠ 0 := hεnear.ne
    generalize -1 - (-ε) * κ (-ε) = x at h hne ⊢
    have e : 1 - tf ε * x + (Φ ε).det * x ^ 2 =
        x ^ 2 * (x⁻¹ ^ 2 - (Φ ε).trace * x⁻¹ + (Φ ε).det) := by
      simp only [htf]; field_simp
    rw [e, h, mul_zero]
  have hmain := reversible_branch hκa hκ0 htfa htf0 htf1 hroot
  rw [hκk, hκk] at hmain
  exact hmain

end Family

/-- **`κ₃ = 0` for every member of the family.** For every `(b, d)` the coefficient series `R` of
`TwoStateConicAllOrders.two_state_family_all_orders` has `κ₁ = 0`, `κ₂ = −Δ₃(b, d)/π` and
`κ₃ = 0` (`two_state_reversible`: `2κ₃ + κ₁² = 0`). -/
@[tmio T, powerlib_foundation] theorem two_state_kappa_three (b d : ℝ) :
    ∃ R : ℕ → ℝ → Matrix X₂ X₂ ℝ, (∀ n, Continuous (R n)) ∧
      (∃ C r : ℝ, 0 ≤ r ∧ ∀ n t, ‖R n t‖ ≤ C * r ^ n) ∧
      (∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) →
        (∀ t, ‖y t‖ ≤ c * |ε|) →
        (∀ t, HasDerivAt y (cexField b d (y t, ε * (3 * Real.cos (2 * t))) +
          ε • (cexA0' *ᵥ y t)) t) →
        ∀ t, matX (cexField b d) (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0' =
          physJ (fromBlocks (complexSymm 0 1) 0 0 0) cexA0' cexA1c (fun ε t => ∑' n, ε ^ n • R n t)
              2
            ε t) ∧
      cexKappa R 1 = 0 ∧ cexKappa R 2 = -(cexDelta3 b d / Real.pi) ∧ cexKappa R 3 = 0 := by
  obtain ⟨R, hRc, ⟨C, r, hr, hRb⟩, hRJ, -, k1, k2, -⟩ := two_state_family_all_orders b d
  have h := two_state_reversible b d hRc hr hRb hRJ
  rw [k1] at h
  exact ⟨R, hRc, ⟨C, r, hr, hRb⟩, hRJ, k1, k2, by linarith⟩

/-- **The conic at every order, from the fifth coefficient on.** On the conic `Δ₃(b, d) = 0`
(`TwoStateConicAllOrders.two_state_conic_all_orders`) also `κ₃ = 0` (`two_state_reversible`):
`κ₀ = κ₁ = κ₂ = κ₃ = 0`, and the first nonvanishing `κₖ`, `k ≥ 4`, decides the forced orbit for
all small `ε > 0` (`κₖ < 0` locally exponentially stable, `κₖ > 0` unstable from every initial
time; numerically `κ₄ ≈ −1.254 < 0` at the degenerate point, a research note). -/
@[tmio T, powerlib_foundation] theorem two_state_conic_kappa_four {b d : ℝ}
    (h : cexDelta3 b d = 0) :
    ∃ R : ℕ → ℝ → Matrix X₂ X₂ ℝ,
      cexKappa R 0 = 0 ∧ cexKappa R 1 = 0 ∧ cexKappa R 2 = 0 ∧ cexKappa R 3 = 0 ∧
      ∃ c, 0 ≤ c ∧
        ∀ k, 4 ≤ k → (∀ j, 4 ≤ j → j < k → cexKappa R j = 0) →
          (cexKappa R k < 0 →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
              (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (cexField b d (y t,
                ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) ∧
              ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → X₂ → ℝ),
                IsIntegralCurveOn x (fun t v => cexField b d (v, ε * (3 * Real.cos (2 * t))) +
                  ε • (cexA0' *ᵥ v)) (Ici s) →
                ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
                  ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖) ∧
          (0 < cexKappa R k →
            ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
              (∀ t, ‖y t‖ ≤ c * ε) ∧ (∀ t, HasDerivAt y (cexField b d (y t,
                ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) ∧
              ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → X₂ → ℝ) (t : ℝ), s ≤ t ∧
                IsIntegralCurveOn x (fun t v => cexField b d (v, ε * (3 * Real.cos (2 * t))) +
                  ε • (cexA0' *ᵥ v)) (Icc s t) ∧
                ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖) := by
  obtain ⟨R, hRc, ⟨C, r, hr, hRb⟩, hRJ, k0, k1, k2, c, hc, hverd, -⟩ :=
    two_state_conic_all_orders h
  have h3 := two_state_reversible b d hRc hr hRb hRJ
  rw [k1] at h3
  have k3 : cexKappa R 3 = 0 := by linarith
  refine ⟨R, k0, k1, k2, k3, c, hc, fun k hk4 hk => hverd k (by omega) fun j h3' hj => ?_⟩
  rcases eq_or_lt_of_le h3' with h' | h'
  · rw [← h']; exact k3
  · exact hk j h' hj

end powerlib.ParametricResonance.TwoStateReversible
