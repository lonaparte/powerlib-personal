import theorem.ParametricResonance.ForcedOrbitSecond
import theorem.ParametricResonance.NoncriticalMultipliers
import theorem.ParametricResonance.SmoothForcedOrbit
import theorem.LinearAlgebra.ResolventGrowth
import theorem.LinearAlgebra.SemisimplePerturbation

/-! # The first-order monodromy term and the multiplier rates at the forced-orbit levels

For `ẋ = (A + εA₁(t) + ε²R_ε(t)) x` (`A` constant, `A₁` continuous, `R_ε` continuous and bounded
on `[0, T]`) the monodromy is `e^{TA} + εS₁ + O(ε²)` with the first-order term
`S₁ = ∫₀ᵀ e^{(T−s)A} A₁(s) e^{sA} ds` (`firstTerm`, `monodromy_first_order`): in the interaction
picture `Φ(T) = e^{TA} Z(T)`, `Z` the transition matrix of `G(s) = e^{−sA}(εA₁ + ε²R_ε)e^{sA}`
(`‖G‖ ≤ εL`), and `Z(T) = I + ∫₀ᵀ G + O(ε²)` (`Averaging.norm_transition_sub_integral_le`).
Hence, for every eigenvalue `e` of `e^{TA}` (complexified; no condition `e ≠ −1`):
* simple (`e^{TA} r = e r`, `l e^{TA} = e l`, `l r = 1`): exactly one multiplier in `B(e, ρ)`, at
  `e + ε l S₁ r + O(ε²)` (`simple_of_expansion`, `periodic_simple_multiplier`);
* semisimple of multiplicity `m` (`e^{TA} V = eV`, `W e^{TA} = eW`, `W V = I`): the multipliers
  in `B(e + εν, ερ')` are counted by the eigenvalues of the compressed matrix `W S₁ V` in
  `B(ν, ρ')` (`semisimple_of_expansion`, `periodic_semisimple_multipliers`);
* of index `q` (minimal polynomial of `e^{TA}`) and algebraic multiplicity `m_a`: exactly `m_a`
  multipliers in `B(e, ρ₀)`, each with `|μ − e|^q ≤ Kε` (`defective_of_near`,
  `periodic_defective_multipliers`; the rate is sharp, `Resolvent.exists_perturbation_of_index`).

The forced-orbit levels. Along the forced orbit of `ẏ = A y + ε b(t) + N_ε(t, y)` (hypotheses of
`ForcedOrbit.forced_orbit`) with a Jacobian field `J_ε(t, y) = A + D_x y + ε D_u(t) +
O(‖y‖² + ε²)`, the variational matrix is `A + ε A₁(t) + ε² R_ε(t)` with
`A₁ = D_x y_p + D_u` (`y_p` the first-order orbit), so its monodromy is `e^{TA} + ε S₁ + O(ε²)`
along every small orbit (`orbit_monodromy_first_order`, level L1), and the three rates hold
(`orbit_simple_multiplier`, `orbit_semisimple_multipliers`, `orbit_defective_multipliers`); the
same with the second-order data of `ForcedOrbitSecond.orbit_variational_second` (the setting of
`ForcedOrbitCluster` and `ForcedOrbitCritical`), `orbit_second_monodromy_first_order`,
`orbit_second_simple_multiplier`, `orbit_second_semisimple_multipliers`,
`orbit_second_defective_multipliers`. For a `C³` field `F(x, w)` with the drive
`w₀ + εV̂ cos ωt` and the perturbation `εA₀'` (level L0, the Jacobian bounds from
`ForcedOrbit.smooth_estimates`):
`A = ∂ₓF(q₀)`, `A₁(t) = A₀' + Re{A₁ᶜ e^{jωt}}` with `A₁ᶜ = ForcedOrbit.smA1`
(`smooth_orbit_simple_multiplier`, `smooth_orbit_semisimple_multipliers`,
`smooth_orbit_defective_multipliers`).

Real modal coordinates (`Q A P = diag(base(0, ω/2), A_s)`, `P Q = I = Q P`, `T = 2π/ω`): then
`e^{tA} = P Ψ(t) Q`, `Ψ(t) = diag(R(ωt/2), e^{tA_s})` (`expS_modal`), so `e^{TA} =
P diag(−I, E) Q` with `E = e^{TA_s}`, and for `e ≠ −1` the index, the algebraic multiplicity and the
membership in the spectrum of `e` agree for `e^{TA}` and `E` (`modal_eigen`, from
`Resolvent.index_conj`, `Resolvent.index_fromBlocks`). The stable block of the first-order term is
the first-order term of the stable block, `(Q S₁ P)₂₂ = ∫₀ᵀ e^{(T−s)A_s} (Q A₁(s) P)₂₂ e^{sA_s} ds`
(`firstTerm_modal`), and eigenvectors `r_s`, `l_s` of `E` give `r = P(0; r_s)`, `l = (0, l_s) Q`
with `l S r = l_s (Q S P)₂₂ r_s` for every `S` (`modal_simple_data`): the simple multiplier is at
`e + ε l_s S₁ˢ r_s + O(ε²)`, `S₁ˢ = ∫₀ᵀ e^{(T−s)A_s} (Q A₁(s) P)₂₂ e^{sA_s} ds`
(`modal_simple_multiplier`). With `modal_eigen` the defective rates hold with the index of `e` in
`E` itself: at the modal core `BlockAveraging.fullR` (`averagingR2_defective_multipliers`), in
physical coordinates `BlockAveraging.physJR` (`physicalR2_defective_multipliers`), along the forced
orbit (`orbit_modal_defective_multipliers`) and for a `C³` field
(`smooth_orbit_modal_defective_multipliers`).

Scope.
* Generic: real state matrices on a finite index type with the operator `L∞` norm (sup norm on
  vectors); the transition matrix of `theorem/Periodic/Transition.lean` over `[0, T]`, `T ≥ 0`;
  the complexified monodromy, roots counted with multiplicity (`SpectralCount.rootsIn`);
  statements for all sufficiently small `ε > 0`.
* Forced orbits: the hypotheses of `ForcedOrbit.forced_orbit` (`(I − e^{TA})⁻¹`, given as `Minv`;
  in modal coordinates `ForcedOrbit.exists_minv_of_modal`) and of the Jacobian field written out;
  the variational equation along every periodic solution with `‖y‖ ≤ cε`. Floquet statements
  (level L1, and L0 for a smooth field through its variational equation); no boundary or stability
  condition.
* Generic mathematics; no model family.

Source: the open items of `theorem/ParametricResonance/NoncriticalMultipliers.lean` (Scope: "at
the forced-orbit levels the same `simple_multiplier_of_near` needs the first-order monodromy term
of each level, not derived here") and `theorem/LinearAlgebra/DefectivePerturbation.lean`; the
first-order monodromy of a perturbed constant system (variation of constants in the interaction
picture: Yakubovich–Starzhinskii, *Linear Differential Equations with Periodic Coefficients*,
Ch. IV; Nayfeh–Mook, *Nonlinear Oscillations*, §5); `Semisimple.simple_eigenvalue_first_order`,
`Semisimple.semisimple_first_order_count`, `Resolvent.eigenvalues_of_index`,
`ForcedOrbit.expS_add`, `ForcedOrbit.forced_orbit`, `ForcedOrbit.jacRem_bound`,
`ForcedOrbitSecond.orbit_variational_second`, `ForcedOrbit.smooth_estimates`,
`ForcedOrbit.smooth_link`, `ForcedOrbit.expS_block`, `ForcedOrbit.exists_minv_of_modal`,
`ForcedOrbitCluster.charpoly_conj_eq`.

Results.
* `firstTerm`, `monodromy_first_order` — `‖Φ_ε(T) − e^{TA} − εS₁‖ ≤ Kε²`.
* `simple_of_expansion`, `semisimple_of_expansion`, `defective_of_near` — the rates near a real
  `M₀` (complexified).
* `periodic_simple_multiplier`, `periodic_semisimple_multipliers`,
  `periodic_defective_multipliers` — for `A + εA₁ + ε²R_ε`.
* `orbit_monodromy_first_order`, `orbit_simple_multiplier`, `orbit_semisimple_multipliers`,
  `orbit_defective_multipliers` — the forced orbit (L1).
* `orbit_second_monodromy_first_order`, `orbit_second_simple_multiplier`,
  `orbit_second_semisimple_multipliers`, `orbit_second_defective_multipliers` — the forced orbit
  with second-order data (L1).
* `smooth_orbit_simple_multiplier`, `smooth_orbit_semisimple_multipliers`,
  `smooth_orbit_defective_multipliers` — the forced orbit of a `C³` field (L0).
* Modal coordinates: `expS_modal`, `modal_eigen`, `firstTerm_modal`, `modal_simple_data`,
  `modal_simple_multiplier`; `averagingR2_defective_multipliers`,
  `physicalR2_defective_multipliers`, `orbit_modal_defective_multipliers`,
  `smooth_orbit_modal_defective_multipliers` (the index of `e` in `E = e^{TA_s}`).

Corrections.
None: an extension (the first-order monodromy term of the forced-orbit levels, and the rates).

Family and connection conclusions.
None: static evidence on periodically forced ODEs (forced orbit, Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.MultiplierRates

open Matrix Complex Set Filter Topology Polynomial Metric
open scoped Matrix.Norms.Operator Interval
open LinearAlgebra.SpectralCount (rootsIn)
open BlockAveraging (expS clampT clampT_of_mem clampT_mem continuous_clampT continuous_expS
  hasDerivAt_expS expS_comm expS_mul_neg)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## The first-order monodromy term -/

section Expansion

/-- The first-order monodromy term `S₁ = ∫₀ᵀ e^{(T−s)A} A₁(s) e^{sA} ds` of
`ẋ = (A + εA₁(t)) x`. -/
def firstTerm (A : Matrix X X ℝ) (A₁ : ℝ → Matrix X X ℝ) (T : ℝ) : Matrix X X ℝ :=
  ∫ s in (0 : ℝ)..T, expS A (T - s) * A₁ s * expS A s

/-- The interaction picture: on `[0, T]`, `Φ_{A+B}(T, 0) = e^{TA} Φ_G(T, 0)` with
`G(t) = e^{−tA} B(t) e^{tA}` (frozen outside `[0, T]`). -/
@[tmio T, powerlib_foundation] private theorem transition_interaction (A : Matrix X X ℝ)
    {B : ℝ → Matrix X X ℝ} (hB : Continuous B) {T : ℝ} (hT : 0 ≤ T) :
    Periodic.transition (fun t => A + B t) T 0 = expS A T * Periodic.transition
      (fun t => expS A (-clampT T t) * B (clampT T t) * expS A (clampT T t)) T 0 := by
  set G : ℝ → Matrix X X ℝ := fun t => expS A (-clampT T t) * B (clampT T t) *
    expS A (clampT T t) with hG
  have hGc : Continuous G := by
    have hc := continuous_clampT T
    exact (((continuous_expS A).comp hc.neg).mul (hB.comp hc)).mul ((continuous_expS A).comp hc)
  have hA : Continuous (fun t => A + B t) := continuous_const.add hB
  obtain ⟨Bd, hBd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hA.continuousOn
  set Z := fun t => Periodic.transition G t 0 with hZ
  have hYs : IsIntegralCurveOn (fun t => expS A t * Z t)
      (Periodic.matField (fun t => A + B t)) (uIcc 0 T) := by
    intro r hr
    rw [uIcc_of_le hT] at hr
    have h := (hasDerivAt_expS A r).mul (Dynamics.stm_hasDerivAt hGc r 0)
    have key : expS A r * A * Z r + expS A r * (G r * Z r) =
        Periodic.matField (fun t => A + B t) r (expS A r * Z r) := by
      have hGr : G r = expS A (-r) * B r * expS A r := by simp only [hG, clampT_of_mem hr]
      rw [Periodic.matField, hGr, expS_comm, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (expS A r) (expS A (-r)), (expS_mul_neg A r).1, Matrix.one_mul]
    rw [key] at h
    exact h.hasDerivWithinAt
  have hu := LinearSystems.stateTransitionMatrix_mul_unique hA (M := Bd)
    (fun r hr => by rw [uIcc_of_le hT] at hr; exact hBd r hr) _
    (hYs.isIntegralSolution (hA.continuousOn.mul hYs.continuousOn)) hYs.continuousOn T
    right_mem_uIcc
  have h0 : expS A 0 * Z 0 = 1 := by
    simp [hZ, expS, LinearSystems.stateTransitionMatrix_self]
  rw [h0, Matrix.mul_one] at hu
  exact hu.symm

@[tmio T, powerlib_foundation] private theorem expS_mul_integral (A : Matrix X X ℝ)
    {A₁ : ℝ → Matrix X X ℝ} (hA₁ : Continuous A₁) (T : ℝ) :
    expS A T * ∫ s in (0 : ℝ)..T, expS A (-s) * A₁ s * expS A s = firstTerm A A₁ T := by
  have hc : Continuous fun s => expS A (-s) * A₁ s * expS A s :=
    (((continuous_expS A).comp continuous_neg).mul hA₁).mul (continuous_expS A)
  have h := (ContinuousLinearMap.mul ℝ (Matrix X X ℝ) (expS A T)).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 T)
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [← h, firstTerm]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ForcedOrbit.expS_add, ← sub_eq_add_neg]

/-- **The monodromy to first order.** For `ẋ = (A + εA₁(t) + ε²R_ε(t)) x` with `A₁` continuous and
`R_ε` continuous with `‖R_ε‖ ≤ C_R` on `[0, T]` (`0 < ε ≤ ε₁`, `T ≥ 0`) there is `K` with
`‖Φ_ε(T) − e^{TA} − ε S₁‖ ≤ K ε²`, `S₁ = ∫₀ᵀ e^{(T−s)A} A₁(s) e^{sA} ds`. -/
@[tmio T, powerlib_foundation] theorem monodromy_first_order {A : Matrix X X ℝ}
    {A₁ : ℝ → Matrix X X ℝ} (hA₁ : Continuous A₁) {R : ℝ → ℝ → Matrix X X ℝ} {T ε₁ CR : ℝ}
    (hT : 0 ≤ T) (hRc : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (R ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t ∈ Icc 0 T, ‖R ε t‖ ≤ CR) :
    ∃ K, 0 ≤ K ∧ ∀ ε, 0 < ε → ε ≤ ε₁ →
      ‖Periodic.monodromy (fun t => A + ε • A₁ t + ε ^ 2 • R ε t) T 0 - expS A T -
        ε • firstTerm A A₁ T‖ ≤ K * ε ^ 2 := by
  obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hA₁.continuousOn
  obtain ⟨P1, hP1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_expS A).continuousOn
  obtain ⟨P2, hP2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    ((continuous_expS A).comp continuous_neg).continuousOn
  set CP := max (max P1 P2) 0 with hCP
  set b1 := max B1 0 with hb1
  set cr := max CR 0 with hcr
  set e₂ := max ε₁ 0 with he₂
  have hCP0 : 0 ≤ CP := le_max_right _ _
  have hb10 : 0 ≤ b1 := le_max_right _ _
  have hcr0 : 0 ≤ cr := le_max_right _ _
  have he₂0 : 0 ≤ e₂ := le_max_right _ _
  have hE1 : ∀ s ∈ Icc (0 : ℝ) T, ‖expS A s‖ ≤ CP := fun s hs =>
    (hP1 s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hE2 : ∀ s ∈ Icc (0 : ℝ) T, ‖expS A (-s)‖ ≤ CP := fun s hs =>
    (hP2 s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
  set L := CP * (b1 + e₂ * cr) * CP with hL
  have hL0 : 0 ≤ L := by positivity
  set I1n := ‖(1 : Matrix X X ℝ)‖ with hI1n
  set K := ‖expS A T‖ * ((L * T) ^ 2 * (I1n * Real.exp (e₂ * L * T)) + T * (CP * cr * CP))
    with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, hK0, fun ε hε0 hε1 => ?_⟩
  have hεe : ε ≤ e₂ := hε1.trans (le_max_left _ _)
  set B : ℝ → Matrix X X ℝ := fun t => ε • A₁ t + ε ^ 2 • R ε t with hBdef
  have hBc : Continuous B := (hA₁.const_smul ε).add ((hRc ε hε0 hε1).const_smul (ε ^ 2))
  have hmono : Periodic.monodromy (fun t => A + ε • A₁ t + ε ^ 2 • R ε t) T 0 =
      Periodic.transition (fun t => A + B t) T 0 := by
    rw [Periodic.monodromy, zero_add]
    congr 1
    funext t
    simp only [hBdef, add_assoc]
  rw [hmono, transition_interaction A hBc hT]
  set G : ℝ → Matrix X X ℝ := fun t => expS A (-clampT T t) * B (clampT T t) *
    expS A (clampT T t) with hG
  have hGc : Continuous G := by
    have hc := continuous_clampT T
    exact (((continuous_expS A).comp hc.neg).mul (hBc.comp hc)).mul ((continuous_expS A).comp hc)
  have hBb : ∀ s ∈ Icc (0 : ℝ) T, ‖B s‖ ≤ ε * (b1 + e₂ * cr) := fun s hs => by
    have h1 : ‖A₁ s‖ ≤ b1 := (hB1 s hs).trans (le_max_left _ _)
    have h2 : ‖R ε s‖ ≤ cr := (hRb ε hε0 hε1 s hs).trans (le_max_left _ _)
    calc ‖B s‖ ≤ ‖ε • A₁ s‖ + ‖ε ^ 2 • R ε s‖ := norm_add_le _ _
      _ = ε * ‖A₁ s‖ + ε ^ 2 * ‖R ε s‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hε0.le,
            Real.norm_of_nonneg (by positivity)]
      _ ≤ ε * b1 + ε ^ 2 * cr := by gcongr
      _ ≤ ε * (b1 + e₂ * cr) := by nlinarith [mul_le_mul_of_nonneg_right hεe hcr0]
  have hGb : ∀ t, ‖G t‖ ≤ ε * L := fun t => by
    have hct := clampT_mem hT t
    calc ‖G t‖ ≤ ‖expS A (-clampT T t)‖ * ‖B (clampT T t)‖ * ‖expS A (clampT T t)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ CP * (ε * (b1 + e₂ * cr)) * CP := by
          gcongr
          · exact hE2 _ hct
          · exact hBb _ hct
          · exact hE1 _ hct
      _ = ε * L := by rw [hL]; ring
  set Z := Periodic.transition G T 0 with hZ
  have h1 := ParametricResonance.Averaging.norm_transition_sub_integral_le hGc hGb
    (by positivity) hT
  rw [← hZ] at h1
  set I₁ := ∫ s in (0 : ℝ)..T, expS A (-s) * A₁ s * expS A s with hI₁
  set I₂ := ∫ s in (0 : ℝ)..T, expS A (-s) * R ε s * expS A s with hI₂
  have hc1 : Continuous fun s => expS A (-s) * A₁ s * expS A s :=
    (((continuous_expS A).comp continuous_neg).mul hA₁).mul (continuous_expS A)
  have hc2 : Continuous fun s => expS A (-s) * R ε s * expS A s :=
    (((continuous_expS A).comp continuous_neg).mul (hRc ε hε0 hε1)).mul (continuous_expS A)
  have hGint : ∫ s in (0 : ℝ)..T, G s = ε • I₁ + ε ^ 2 • I₂ := by
    have e1 : ∫ s in (0 : ℝ)..T, G s = ∫ s in (0 : ℝ)..T, (ε • (expS A (-s) * A₁ s * expS A s) +
        ε ^ 2 • (expS A (-s) * R ε s * expS A s)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hT] at hs
      simp only [hG, hBdef, clampT_of_mem hs, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul]
    rw [e1, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_smul,
      intervalIntegral.integral_smul]
  have hI₂b : ‖I₂‖ ≤ T * (CP * cr * CP) := by
    have hb : ∀ s ∈ Ι (0 : ℝ) T, ‖expS A (-s) * R ε s * expS A s‖ ≤ CP * cr * CP := by
      intro s hs
      rw [uIoc_of_le hT] at hs
      have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
      calc ‖expS A (-s) * R ε s * expS A s‖ ≤ ‖expS A (-s)‖ * ‖R ε s‖ * ‖expS A s‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ CP * cr * CP := by
            gcongr
            · exact hE2 _ hs'
            · exact (hRb ε hε0 hε1 s hs').trans (le_max_left _ _)
            · exact hE1 _ hs'
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_nonneg hT] at this
    linarith
  have hsplit : expS A T * Z - expS A T - ε • firstTerm A A₁ T =
      expS A T * (Z - 1 - ∫ s in (0 : ℝ)..T, G s) + ε ^ 2 • (expS A T * I₂) := by
    rw [hGint, ← expS_mul_integral A hA₁ T, ← hI₁]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    abel
  rw [hsplit]
  have hexp : Real.exp (ε * L * T) ≤ Real.exp (e₂ * L * T) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hL0 hT])
  calc ‖expS A T * (Z - 1 - ∫ s in (0 : ℝ)..T, G s) + ε ^ 2 • (expS A T * I₂)‖
      ≤ ‖expS A T‖ * ‖Z - 1 - ∫ s in (0 : ℝ)..T, G s‖ + ε ^ 2 * (‖expS A T‖ * ‖I₂‖) := by
        refine (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ?_)
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
    _ ≤ ‖expS A T‖ * (ε * L * T * (ε * L * T * (I1n * Real.exp (ε * L * T)))) +
          ε ^ 2 * (‖expS A T‖ * (T * (CP * cr * CP))) := by
        gcongr
    _ ≤ ‖expS A T‖ * (ε * L * T * (ε * L * T * (I1n * Real.exp (e₂ * L * T)))) +
          ε ^ 2 * (‖expS A T‖ * (T * (CP * cr * CP))) := by
        gcongr
    _ = K * ε ^ 2 := by rw [hK]; ring

@[tmio T, powerlib_foundation] private theorem near_of_expansion {Φ M₀ S₁ : Matrix X X ℝ}
    {K ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (h : ‖Φ - M₀ - ε • S₁‖ ≤ K * ε ^ 2) :
    ‖Φ - M₀‖ ≤ (‖S₁‖ + |K|) * ε := by
  have e : Φ - M₀ = (Φ - M₀ - ε • S₁) + ε • S₁ := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hε0]
  have h2 : K * ε ^ 2 ≤ |K| * ε := by
    have : ε ^ 2 ≤ ε := by nlinarith
    exact (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
      (mul_le_mul_of_nonneg_left this (abs_nonneg K))
  nlinarith

end Expansion

/-! ## The rates near a real matrix -/

section Rates

@[tmio T, powerlib_foundation] private theorem norm_map_sub (Φ M₀ S₁ : Matrix X X ℝ) (ε : ℝ) :
    ‖Φ.map (algebraMap ℝ ℂ) - M₀.map (algebraMap ℝ ℂ) - (ε : ℂ) • S₁.map (algebraMap ℝ ℂ)‖ =
      ‖Φ - M₀ - ε • S₁‖ := by
  have e1 : Φ.map (algebraMap ℝ ℂ) - M₀.map (algebraMap ℝ ℂ) -
      (ε : ℂ) • S₁.map (algebraMap ℝ ℂ) = (Φ - M₀ - ε • S₁).map (algebraMap ℝ ℂ) := by
    ext i j; simp
  rw [e1, BlockAveraging.norm_map_real]

/-- **A simple eigenvalue to first order, real matrices.** Let `e` be a simple eigenvalue of the
complexified `M₀` (`M₀ r = e r`, `l M₀ = e l`, `l r = 1`). There are `ρ > 0` and `K` such that for
all small `ε > 0` every real `Φ` with `‖Φ − M₀ − εS₁‖ ≤ Cε²` has exactly one eigenvalue `μ` in
`B(e, ρ)`, with `|μ − (e + ε l S₁ r)| ≤ Kε²` (`Semisimple.simple_eigenvalue_first_order`). -/
@[tmio T, powerlib_foundation] theorem simple_of_expansion {M₀ S₁ : Matrix X X ℝ} {e : ℂ}
    {r l : X → ℂ} (hr : M₀.map (algebraMap ℝ ℂ) *ᵥ r = e • r)
    (hl : l ᵥ* M₀.map (algebraMap ℝ ℂ) = e • l) (hlr : l ⬝ᵥ r = 1)
    (hsimple : (M₀.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = 1) {C : ℝ}
    (hC : 0 ≤ C) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ Φ : Matrix X X ℝ,
      ‖Φ - M₀ - ε • S₁‖ ≤ C * ε ^ 2 →
      rootsIn (Φ.map (algebraMap ℝ ℂ)).charpoly (ball e ρ) = 1 ∧
        ∀ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), μ ∈ ball e ρ →
          ‖μ - (e + (ε : ℂ) * (l ⬝ᵥ (S₁.map (algebraMap ℝ ℂ) *ᵥ r)))‖ ≤ K * ε ^ 2 := by
  obtain ⟨ρ, hρ, h⟩ := LinearAlgebra.Semisimple.simple_eigenvalue_first_order hr hl hlr hsimple
    (S₁.map (algebraMap ℝ ℂ)) hC
  refine ⟨ρ, (∑ i, ‖l i‖) * (‖r‖ * C + ‖LinearAlgebra.Semisimple.reducedResolvent
    (M₀.map (algebraMap ℝ ℂ)) e (replicateCol Unit r) (replicateRow Unit l)‖ *
      ((∑ i, ‖l i‖) + 1) * (‖r‖ + 1) * (‖S₁.map (algebraMap ℝ ℂ)‖ + C) ^ 2), hρ, ?_⟩
  filter_upwards [h] with ε hε
  intro Φ hΦ
  exact hε _ (by rw [norm_map_sub]; exact hΦ)

/-- **A semisimple eigenvalue to first order, real matrices.** Let `e` be a semisimple eigenvalue
of the complexified `M₀` of multiplicity `m` (`M₀ V = eV`, `W M₀ = eW`, `W V = I`) and let no
eigenvalue of `W S₁ V` lie on `|ζ − ν| = ρ'`. For all small `ε > 0` every real `Φ` with
`‖Φ − M₀ − εS₁‖ ≤ Cε²` has in `B(e + εν, ερ')` as many eigenvalues as `W S₁ V` in `B(ν, ρ')`
(`Semisimple.semisimple_first_order_count`). -/
@[tmio T, powerlib_foundation] theorem semisimple_of_expansion {m : Type*} [Fintype m]
    [DecidableEq m] {M₀ S₁ : Matrix X X ℝ} {e : ℂ} {V : Matrix X m ℂ} {W : Matrix m X ℂ}
    (hEV : M₀.map (algebraMap ℝ ℂ) * V = e • V) (hWE : W * M₀.map (algebraMap ℝ ℂ) = e • W)
    (hWV : W * V = 1)
    (hmult : (M₀.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = Fintype.card m) {C : ℝ}
    (hC : 0 ≤ C) {ν : ℂ} {ρ' : ℝ} (hρ' : 0 < ρ')
    (hν : ∀ z ∈ sphere ν ρ', z ∉ spectrum ℂ (W * S₁.map (algebraMap ℝ ℂ) * V)) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ Φ : Matrix X X ℝ, ‖Φ - M₀ - ε • S₁‖ ≤ C * ε ^ 2 →
      rootsIn (Φ.map (algebraMap ℝ ℂ)).charpoly (ball (e + ε * ν) (ε * ρ')) =
        rootsIn (W * S₁.map (algebraMap ℝ ℂ) * V).charpoly (ball ν ρ') := by
  have h := LinearAlgebra.Semisimple.semisimple_first_order_count hEV hWE hWV hmult
    (S₁.map (algebraMap ℝ ℂ)) hC hρ' hν
  filter_upwards [h] with ε hε
  intro Φ hΦ
  exact hε _ (by rw [norm_map_sub]; exact hΦ)

/-- **An eigenvalue of index `q`, real matrices.** Let `e` be an eigenvalue of the complexified
`M₀` of index `q` (minimal polynomial) and algebraic multiplicity `m_a`. For every `c` there are
`ρ₀ > 0`, `K ≥ 0` such that for all small `ε > 0` every real `Φ` with `‖Φ − M₀‖ ≤ cε` has exactly
`m_a` eigenvalues in `B(e, ρ₀)`, each eigenvalue with `|μ − e| ≤ ρ₀` satisfying
`|μ − e|^q ≤ Kε` (`Resolvent.eigenvalues_of_index`). -/
@[tmio T, powerlib_foundation] theorem defective_of_near {M₀ : Matrix X X ℝ} {e : ℂ}
    (he : e ∈ spectrum ℂ (M₀.map (algebraMap ℝ ℂ))) (c : ℝ) :
    ∃ ρ₀ K : ℝ, 0 < ρ₀ ∧ 0 ≤ K ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ Φ : Matrix X X ℝ,
      ‖Φ - M₀‖ ≤ c * ε →
      rootsIn (Φ.map (algebraMap ℝ ℂ)).charpoly (ball e ρ₀) =
          (M₀.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e ∧
        ∀ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), ‖μ - e‖ ≤ ρ₀ →
          ‖μ - e‖ ^ (minpoly ℂ (M₀.map (algebraMap ℝ ℂ))).rootMultiplicity e ≤ K * ε := by
  set q := (minpoly ℂ (M₀.map (algebraMap ℝ ℂ))).rootMultiplicity e with hqdef
  have hq : 0 < q := (LinearAlgebra.Resolvent.index_pos_iff _ e).mpr he
  obtain ⟨ρ₀, Cr, hρ₀, hCr, hmain⟩ := LinearAlgebra.Resolvent.eigenvalues_of_index he
  rw [← hqdef] at hmain
  refine ⟨ρ₀, Cr * |c|, hρ₀, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ρ₀ ^ q / (Cr * |c| + 1) by positivity)] with
    ε ⟨hε0, hεlt⟩
  intro Φ hΦ
  have hnorm : ‖Φ.map (algebraMap ℝ ℂ) - M₀.map (algebraMap ℝ ℂ)‖ ≤ |c| * ε := by
    have e1 : Φ.map (algebraMap ℝ ℂ) - M₀.map (algebraMap ℝ ℂ) =
        (Φ - M₀).map (algebraMap ℝ ℂ) := by ext i j; simp
    rw [e1, BlockAveraging.norm_map_real]
    exact hΦ.trans (mul_le_mul_of_nonneg_right (le_abs_self c) hε0.le)
  have hsmall : Cr * ‖Φ.map (algebraMap ℝ ℂ) - M₀.map (algebraMap ℝ ℂ)‖ < ρ₀ ^ q := by
    rw [lt_div_iff₀ (by positivity)] at hεlt
    calc Cr * ‖Φ.map (algebraMap ℝ ℂ) - M₀.map (algebraMap ℝ ℂ)‖ ≤ Cr * (|c| * ε) :=
          mul_le_mul_of_nonneg_left hnorm hCr
      _ ≤ ε * (Cr * |c| + 1) := by nlinarith
      _ < ρ₀ ^ q := hεlt
  obtain ⟨hcount, hbound⟩ := hmain _ ρ₀ hρ₀ le_rfl hsmall
  refine ⟨hcount, fun μ hμ hμρ => ?_⟩
  calc ‖μ - e‖ ^ q ≤ Cr * ‖Φ.map (algebraMap ℝ ℂ) - M₀.map (algebraMap ℝ ℂ)‖ := hbound μ hμ hμρ
    _ ≤ Cr * (|c| * ε) := mul_le_mul_of_nonneg_left hnorm hCr
    _ = Cr * |c| * ε := by ring

end Rates

/-! ## Periodic systems `A + εA₁ + ε²R_ε` -/

section Periodic

variable {A : Matrix X X ℝ} {A₁ : ℝ → Matrix X X ℝ} {R : ℝ → ℝ → Matrix X X ℝ} {T ε₁ CR : ℝ}

/-- **A simple multiplier of `A + εA₁ + ε²R_ε`.** For a simple eigenvalue `e` of `e^{TA}`
(complexified; `e^{TA} r = e r`, `l e^{TA} = e l`, `l r = 1`) there are `ρ > 0` and `K` such that
for all small `ε > 0` exactly one multiplier lies in `B(e, ρ)`, within `Kε²` of `e + ε l S₁ r`,
`S₁ = firstTerm A A₁ T`. -/
@[tmio T, powerlib_foundation] theorem periodic_simple_multiplier (hA₁ : Continuous A₁)
    (hT : 0 ≤ T) (hε₁ : 0 < ε₁) (hRc : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (R ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t ∈ Icc 0 T, ‖R ε t‖ ≤ CR) {e : ℂ} {r l : X → ℂ}
    (hr : (expS A T).map (algebraMap ℝ ℂ) *ᵥ r = e • r)
    (hl : l ᵥ* (expS A T).map (algebraMap ℝ ℂ) = e • l) (hlr : l ⬝ᵥ r = 1)
    (hsimple : ((expS A T).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = 1) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      rootsIn ((Periodic.monodromy (fun t => A + ε • A₁ t + ε ^ 2 • R ε t) T 0).map
        (algebraMap ℝ ℂ)).charpoly (ball e ρ) = 1 ∧
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => A + ε • A₁ t + ε ^ 2 • R ε t) T 0).map
        (algebraMap ℝ ℂ)), μ ∈ ball e ρ →
        ‖μ - (e + (ε : ℂ) * (l ⬝ᵥ ((firstTerm A A₁ T).map (algebraMap ℝ ℂ) *ᵥ r)))‖ ≤
          K * ε ^ 2 := by
  obtain ⟨Km, hKm, hexp⟩ := monodromy_first_order (A := A) hA₁ hT hRc hRb
  obtain ⟨ρ, K, hρ, h⟩ := simple_of_expansion (S₁ := firstTerm A A₁ T) hr hl hlr hsimple hKm
  refine ⟨ρ, K, hρ, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT hε₁] with ε hε ⟨h0, h1⟩
  exact hε _ (hexp ε h0 h1.le)

/-- **Semisimple multipliers of `A + εA₁ + ε²R_ε`.** For a semisimple eigenvalue `e` of `e^{TA}`
of multiplicity `m` (`e^{TA} V = eV`, `W e^{TA} = eW`, `W V = I`) and a circle `|ζ − ν| = ρ'` free
of eigenvalues of `W S₁ V`: for all small `ε > 0` the multipliers in `B(e + εν, ερ')` are counted
by the eigenvalues of `W S₁ V` in `B(ν, ρ')`. -/
@[tmio T, powerlib_foundation] theorem periodic_semisimple_multipliers {m : Type*} [Fintype m]
    [DecidableEq m] (hA₁ : Continuous A₁) (hT : 0 ≤ T) (hε₁ : 0 < ε₁)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (R ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t ∈ Icc 0 T, ‖R ε t‖ ≤ CR) {e : ℂ} {V : Matrix X m ℂ}
    {W : Matrix m X ℂ} (hEV : (expS A T).map (algebraMap ℝ ℂ) * V = e • V)
    (hWE : W * (expS A T).map (algebraMap ℝ ℂ) = e • W) (hWV : W * V = 1)
    (hmult : ((expS A T).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = Fintype.card m)
    {ν : ℂ} {ρ' : ℝ} (hρ' : 0 < ρ')
    (hν : ∀ z ∈ sphere ν ρ', z ∉ spectrum ℂ (W * (firstTerm A A₁ T).map (algebraMap ℝ ℂ) * V)) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      rootsIn ((Periodic.monodromy (fun t => A + ε • A₁ t + ε ^ 2 • R ε t) T 0).map
        (algebraMap ℝ ℂ)).charpoly (ball (e + ε * ν) (ε * ρ')) =
      rootsIn (W * (firstTerm A A₁ T).map (algebraMap ℝ ℂ) * V).charpoly (ball ν ρ') := by
  obtain ⟨Km, hKm, hexp⟩ := monodromy_first_order (A := A) hA₁ hT hRc hRb
  have h := semisimple_of_expansion hEV hWE hWV hmult hKm hρ' hν
  filter_upwards [h, Ioo_mem_nhdsGT hε₁] with ε hε ⟨h0, h1⟩
  exact hε _ (hexp ε h0 h1.le)

/-- **Multipliers at an eigenvalue of index `q` of `A + εA₁ + ε²R_ε`.** For an eigenvalue `e` of
`e^{TA}` of index `q` (minimal polynomial) and algebraic multiplicity `m_a` there are `ρ₀ > 0`,
`K ≥ 0` such that for all small `ε > 0` exactly `m_a` multipliers lie in `B(e, ρ₀)`, each with
`|μ − e|^q ≤ Kε`. -/
@[tmio T, powerlib_foundation] theorem periodic_defective_multipliers (hA₁ : Continuous A₁)
    (hT : 0 ≤ T) (hε₁ : 0 < ε₁) (hRc : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (R ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t ∈ Icc 0 T, ‖R ε t‖ ≤ CR) {e : ℂ}
    (he : e ∈ spectrum ℂ ((expS A T).map (algebraMap ℝ ℂ))) :
    ∃ ρ₀ K : ℝ, 0 < ρ₀ ∧ 0 ≤ K ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      rootsIn ((Periodic.monodromy (fun t => A + ε • A₁ t + ε ^ 2 • R ε t) T 0).map
          (algebraMap ℝ ℂ)).charpoly (ball e ρ₀) =
          ((expS A T).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e ∧
        ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => A + ε • A₁ t + ε ^ 2 • R ε t) T 0).map
          (algebraMap ℝ ℂ)), ‖μ - e‖ ≤ ρ₀ →
          ‖μ - e‖ ^ (minpoly ℂ ((expS A T).map (algebraMap ℝ ℂ))).rootMultiplicity e ≤
            K * ε := by
  obtain ⟨Km, hKm, hexp⟩ := monodromy_first_order (A := A) hA₁ hT hRc hRb
  obtain ⟨ρ₀, K, hρ₀, hK, h⟩ := defective_of_near he (‖firstTerm A A₁ T‖ + |Km|)
  refine ⟨ρ₀, K, hρ₀, hK, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT (lt_min hε₁ one_pos)] with ε hε ⟨h0, h1⟩
  exact hε _ (near_of_expansion h0.le (h1.le.trans (min_le_right _ _))
    (hexp ε h0 (h1.le.trans (min_le_left _ _))))

end Periodic

/-! ## The forced orbit (level L1) -/

section Orbit

open ForcedOrbit (forced_orbit jacRem jacRem_eq jacRem_bound continuous_jacRem)

set_option maxHeartbeats 1000000 in
/-- Along the (unique small) forced orbit the variational matrix is
`A + ε(D_x y_p + D_u) + ε² R_ε` with `R_ε` continuous and uniformly bounded. -/
@[tmio T, powerlib_foundation] private theorem orbit_jacobian {A Minv : Matrix X X ℝ} {T : ℝ}
    (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ}
    {Du : ℝ → Matrix X X ℝ} {KJ KD : ℝ} (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD)
    (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖) (hDu : Continuous Du)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJ : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y, ‖y‖ ≤ ρ →
      ‖Jf ε t y - A - Dx y - ε • Du t‖ ≤ KJ * (‖y‖ ^ 2 + ε ^ 2))
    {yp : ℝ → X → ℝ} (hpp : ∀ t, yp (t + T) = yp t)
    (hpd : ∀ t, HasDerivAt yp (A *ᵥ yp t + b t) t) :
    ∃ c ε1 CR, 0 ≤ c ∧ 0 < ε1 ∧ ∃ Rm : ℝ → ℝ → Matrix X X ℝ,
      (∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε)) ∧
      (∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) ∧
      ∀ ε, 0 < ε → ε ≤ ε1 → (∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
        ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
          (fun t => Jf ε t (y t)) = fun t => A + ε • (Dx (yp t) + Du t) + ε ^ 2 • Rm ε t := by
  obtain ⟨c, C, ε1, hc, hC, hε1, hε1e, hcρ, hmain⟩ := forced_orbit hT hL hR hb hbp hK hρ hε0
    hNc hNp hN0 hNL
  have hex : ∀ ε, 0 < ε → ε ≤ ε1 → ∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧
      (∀ t, ‖y t‖ ≤ c * ε) ∧ ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t :=
    fun ε h0 h1 => (hmain ε h0 h1).1
  set orb : ℝ → ℝ → X → ℝ := fun ε =>
    if h : 0 < ε ∧ ε ≤ ε1 then Classical.choose (hex ε h.1 h.2) else 0 with horb
  have horbS : ∀ ε, 0 < ε → ε ≤ ε1 → (∀ t, orb ε (t + T) = orb ε t) ∧
      (∀ t, ‖orb ε t‖ ≤ c * ε) ∧
      ∀ t, HasDerivAt (orb ε) (A *ᵥ orb ε t + (ε • b t + N ε t (orb ε t))) t := by
    intro ε h0 h1
    simp only [horb, h0, h1, and_self, ↓reduceDIte]
    exact Classical.choose_spec (hex ε h0 h1)
  have hypc : Continuous yp := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  set Rm : ℝ → ℝ → Matrix X X ℝ := fun ε => jacRem Jf A Dx Du (orb ε) yp ε with hRm
  refine ⟨c, ε1, KJ * (c ^ 2 + 1) + KD * C, hc, hε1, Rm, ?_, ?_, ?_⟩
  · intro ε h0 h1
    have hy := horbS ε h0 h1
    have hcρε : c * ε ≤ ρ := (mul_le_mul_of_nonneg_left h1 hc).trans hcρ
    exact continuous_jacRem A Dx ε (hJc ε h0.le (h1.trans hε1e))
      (continuous_iff_continuousAt.2 fun t => (hy.2.2 t).continuousAt)
      (fun t => (hy.2.1 t).trans hcρε) hypc hDu
  · intro ε h0 h1 t
    have hy := horbS ε h0 h1
    have hcρε : c * ε ≤ ρ := (mul_le_mul_of_nonneg_left h1 hc).trans hcρ
    exact jacRem_bound h0 hKJ hKD hDx (hJ ε h0.le (h1.trans hε1e)) hy.2.1 hcρε
      ((hmain ε h0 h1).2.2 _ hy.1 hy.2.1 hy.2.2 yp hpp hpd) t
  · intro ε h0 h1
    refine ⟨hex ε h0 h1, fun y hy1 hy2 hy3 => ?_⟩
    have hyo : y = orb ε := (hmain ε h0 h1).2.1 y (orb ε) hy1 hy2 hy3
      (horbS ε h0 h1).1 (horbS ε h0 h1).2.1 (horbS ε h0 h1).2.2
    funext t
    rw [hyo, jacRem_eq Jf A Dx Du (orb ε) yp h0.ne' t]

set_option maxHeartbeats 1000000 in
/-- **The first-order monodromy term along the forced orbit.** Under the hypotheses of
`ForcedOrbit.forced_orbit` and a Jacobian field with `‖J_ε(t, y) − A − D_x y − ε D_u(t)‖ ≤
K_J(‖y‖² + ε²)` (`D_u` continuous), with `y_p` the periodic solution of `ẏ_p = A y_p + b`: there are
`c, K ≥ 0` such that for all small `ε > 0` the forced orbit exists (`‖y‖ ≤ cε`), and for all small
`ε > 0` the monodromy of the variational equation `ξ̇ = J_ε(t, y(t)) ξ` along every such orbit
satisfies `‖Φ − e^{TA} − ε S₁‖ ≤ Kε²`, `S₁ = ∫₀ᵀ e^{(T−s)A}(D_x y_p(s) + D_u(s)) e^{sA} ds`. -/
@[tmio T, powerlib_foundation] theorem orbit_monodromy_first_order {A Minv : Matrix X X ℝ}
    {T : ℝ} (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ}
    {Du : ℝ → Matrix X X ℝ} {KJ KD : ℝ} (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD)
    (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖) (hDu : Continuous Du)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJ : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y, ‖y‖ ≤ ρ →
      ‖Jf ε t y - A - Dx y - ε • Du t‖ ≤ KJ * (‖y‖ ^ 2 + ε ^ 2))
    {yp : ℝ → X → ℝ} (hpp : ∀ t, yp (t + T) = yp t)
    (hpd : ∀ t, HasDerivAt yp (A *ᵥ yp t + b t) t) :
    ∃ c Km, 0 ≤ c ∧ 0 ≤ Km ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
        ‖Periodic.monodromy (fun t => Jf ε t (y t)) T 0 - expS A T -
          ε • firstTerm A (fun t => Dx (yp t) + Du t) T‖ ≤ Km * ε ^ 2 := by
  obtain ⟨c, ε1, CR, hc, hε1, Rm, hRc, hRb, hmain⟩ := orbit_jacobian hT hL hR hb hbp hK hρ hε0
    hNc hNp hN0 hNL hKJ hKD hDx hDu hJc hJ hpp hpd
  have hypc : Continuous yp := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have hA₁ : Continuous fun t => Dx (yp t) + Du t :=
    ((LinearMap.continuous_of_finiteDimensional Dx).comp hypc).add hDu
  obtain ⟨Km, hKm, hexp⟩ := monodromy_first_order (A := A) hA₁ hT.le hRc
    (fun ε h0 h1 t _ => hRb ε h0 h1 t)
  refine ⟨c, Km, hc, hKm, ?_, ?_⟩
  · filter_upwards [BlockAveraging.eventually_lt_nhdsGT hε1] with ε ⟨h0, h1⟩
    exact (hmain ε h0 h1.le).1
  · filter_upwards [BlockAveraging.eventually_lt_nhdsGT hε1] with ε ⟨h0, h1⟩
    intro y hy1 hy2 hy3
    rw [(hmain ε h0 h1.le).2 y hy1 hy2 hy3]
    exact hexp ε h0 h1.le

set_option maxHeartbeats 1000000 in
/-- **The first-order monodromy term along the forced orbit, second-order data.** Under the
hypotheses of `ForcedOrbitSecond.orbit_variational_second` (the Jacobian
`A + ε A₁ + ε² (D_x y₂ + B₂) + ε³ R₃,ε` along the orbit): there are `c, K ≥ 0` such that for all
small `ε > 0` the forced orbit exists, and for all small `ε > 0` the monodromy of the variational
equation along every orbit with `‖y‖ ≤ cε` satisfies `‖Φ − e^{TA} − ε S₁‖ ≤ Kε²`,
`S₁ = ∫₀ᵀ e^{(T−s)A} A₁(s) e^{sA} ds`. -/
@[tmio T, powerlib_foundation] theorem orbit_second_monodromy_first_order
    {A Minv : Matrix X X ℝ} {T : ℝ}
    (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {y₁ : ℝ → X → ℝ} (h₁p : ∀ t, y₁ (t + T) = y₁ t)
    (h₁d : ∀ t, HasDerivAt y₁ (A *ᵥ y₁ t + b t) t)
    {h₂ : ℝ → X → ℝ} (h₂c : Continuous h₂) (h₂p : ∀ t, h₂ (t + T) = h₂ t) {K₂ : ℝ}
    (hN₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t, ‖N ε t (ε • y₁ t) - ε ^ 2 • h₂ t‖ ≤ K₂ * ε ^ 3)
    {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + T) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (A *ᵥ y₂ t + h₂ t) t)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ} {KJ KD : ℝ}
    (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD) (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y y', ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ →
      ‖Jf ε t y - Jf ε t y' - Dx (y - y')‖ ≤ KJ * (‖y‖ + ‖y'‖ + ε) * ‖y - y'‖)
    {A₁ B₂ : ℝ → Matrix X X ℝ} (hA₁ : Continuous A₁) (hB₂ : Continuous B₂)
    (hJ₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t,
      ‖Jf ε t (ε • y₁ t) - A - ε • A₁ t - ε ^ 2 • B₂ t‖ ≤ KJ * ε ^ 3) :
    ∃ c Km, 0 ≤ c ∧ 0 ≤ Km ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
        ‖Periodic.monodromy (fun t => Jf ε t (y t)) T 0 - expS A T -
          ε • firstTerm A A₁ T‖ ≤ Km * ε ^ 2 := by
  obtain ⟨c, ε1, CR, hc, hε1, R₃, hR₃c, hR₃b, hmain⟩ :=
    ForcedOrbitSecond.orbit_variational_second hT hL hR hb hbp hK hρ hε0 hNc hNp hN0 hNL h₁p
      h₁d h₂c h₂p hN₂ h₂yp h₂d hKJ hKD hDx hJc hJL hA₁ hB₂ hJ₂
  have hy₂c : Continuous y₂ := continuous_iff_continuousAt.2 fun t => (h₂d t).continuousAt
  have hA₂ : Continuous fun t => Dx (y₂ t) + B₂ t :=
    ((LinearMap.continuous_of_finiteDimensional Dx).comp hy₂c).add hB₂
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hA₂.continuousOn
  obtain ⟨Km, hKm, hexp⟩ := monodromy_first_order (A := A) (T := T) (ε₁ := ε1)
    (R := fun ε t => (Dx (y₂ t) + B₂ t) + ε • R₃ ε t) (CR := C₂ + ε1 * CR) hA₁ hT.le
    (fun ε h0 h1 => hA₂.add ((hR₃c ε h0 h1).const_smul ε))
    (fun ε h0 h1 t ht => by
      refine (norm_add_le _ _).trans (add_le_add (hC₂ t ht) ?_)
      rw [norm_smul, Real.norm_of_nonneg h0.le]
      have h3 := hR₃b ε h0 h1 t
      have hCR : 0 ≤ CR := (norm_nonneg _).trans h3
      exact (mul_le_mul_of_nonneg_left h3 h0.le).trans (mul_le_mul_of_nonneg_right h1 hCR))
  refine ⟨c, Km, hc, hKm, ?_, ?_⟩
  · filter_upwards [BlockAveraging.eventually_lt_nhdsGT hε1] with ε ⟨h0, h1⟩
    exact (hmain ε h0 h1.le).1
  · filter_upwards [BlockAveraging.eventually_lt_nhdsGT hε1] with ε ⟨h0, h1⟩
    intro y hy1 hy2 hy3
    have hJeq : (fun t => Jf ε t (y t)) =
        fun t => A + ε • A₁ t + ε ^ 2 • ((Dx (y₂ t) + B₂ t) + ε • R₃ ε t) := by
      rw [(hmain ε h0 h1.le).2 y hy1 hy2 hy3]
      funext t
      module
    rw [hJeq]
    exact hexp ε h0 h1.le

/-- **A simple multiplier along the forced orbit, to first order.** Under the hypotheses of
`orbit_monodromy_first_order`, for a simple eigenvalue `e` of `e^{TA}` (complexified;
`e^{TA} r = e r`, `l e^{TA} = e l`, `l r = 1`): there is `c ≥ 0` such that the forced orbit exists
for all small `ε > 0`, and there are `ρ > 0`, `K` such that for all small `ε > 0` the variational
monodromy along every orbit with `‖y‖ ≤ cε` has exactly one multiplier in `B(e, ρ)`, within `Kε²`
of `e + ε l S₁ r`, `S₁ = ∫₀ᵀ e^{(T−s)A}(D_x y_p(s) + D_u(s)) e^{sA} ds`. -/
@[tmio T, powerlib_foundation] theorem orbit_simple_multiplier {A Minv : Matrix X X ℝ} {T : ℝ}
    (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ}
    {Du : ℝ → Matrix X X ℝ} {KJ KD : ℝ} (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD)
    (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖) (hDu : Continuous Du)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJ : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y, ‖y‖ ≤ ρ →
      ‖Jf ε t y - A - Dx y - ε • Du t‖ ≤ KJ * (‖y‖ ^ 2 + ε ^ 2))
    {yp : ℝ → X → ℝ} (hpp : ∀ t, yp (t + T) = yp t)
    (hpd : ∀ t, HasDerivAt yp (A *ᵥ yp t + b t) t)
    {e : ℂ} {r l : X → ℂ} (hr : (expS A T).map (algebraMap ℝ ℂ) *ᵥ r = e • r)
    (hl : l ᵥ* (expS A T).map (algebraMap ℝ ℂ) = e • l) (hlr : l ⬝ᵥ r = 1)
    (hsimple : ((expS A T).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = 1) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
      ∃ ρ' K' : ℝ, 0 < ρ' ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
        (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
        rootsIn ((Periodic.monodromy (fun t => Jf ε t (y t)) T 0).map
          (algebraMap ℝ ℂ)).charpoly (ball e ρ') = 1 ∧
        ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => Jf ε t (y t)) T 0).map
          (algebraMap ℝ ℂ)), μ ∈ ball e ρ' →
          ‖μ - (e + (ε : ℂ) * (l ⬝ᵥ (((firstTerm A (fun t => Dx (yp t) + Du t) T).map
          (algebraMap ℝ ℂ)) *ᵥ r)))‖ ≤ K' * ε ^ 2 := by
  obtain ⟨c, Km, hc, hKm, hex, hexp⟩ := orbit_monodromy_first_order hT hL hR hb hbp hK hρ hε0
    hNc hNp hN0 hNL hKJ hKD hDx hDu hJc hJ hpp hpd
  obtain ⟨ρ', K', hρ', h⟩ := simple_of_expansion (S₁ := (firstTerm A (fun t => Dx (yp t) + Du t) T))
    hr hl hlr hsimple hKm
  refine ⟨c, hc, hex, ρ', K', hρ', ?_⟩
  filter_upwards [h, hexp] with ε hε hε'
  intro y hy1 hy2 hy3
  exact hε _ (hε' y hy1 hy2 hy3)

/-- **Semisimple multipliers along the forced orbit, to first order.** Under the hypotheses of
`orbit_monodromy_first_order`, for a semisimple eigenvalue `e` of `e^{TA}` of multiplicity `m`
(`e^{TA} V = eV`, `W e^{TA} = eW`, `W V = I`) and a circle `|ζ − ν| = ρ'` free of eigenvalues of
`W S₁ V`: for all small `ε > 0` the variational monodromy along every orbit with `‖y‖ ≤ cε` has
in `B(e + εν, ερ')` as many multipliers as `W S₁ V` has eigenvalues in `B(ν, ρ')`. -/
@[tmio T, powerlib_foundation] theorem orbit_semisimple_multipliers {m : Type*} [Fintype m]
    [DecidableEq m] {A Minv : Matrix X X ℝ} {T : ℝ}
    (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ}
    {Du : ℝ → Matrix X X ℝ} {KJ KD : ℝ} (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD)
    (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖) (hDu : Continuous Du)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJ : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y, ‖y‖ ≤ ρ →
      ‖Jf ε t y - A - Dx y - ε • Du t‖ ≤ KJ * (‖y‖ ^ 2 + ε ^ 2))
    {yp : ℝ → X → ℝ} (hpp : ∀ t, yp (t + T) = yp t)
    (hpd : ∀ t, HasDerivAt yp (A *ᵥ yp t + b t) t)
    {e : ℂ} {V : Matrix X m ℂ} {W : Matrix m X ℂ}
    (hEV : (expS A T).map (algebraMap ℝ ℂ) * V = e • V)
    (hWE : W * (expS A T).map (algebraMap ℝ ℂ) = e • W) (hWV : W * V = 1)
    (hmult : ((expS A T).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = Fintype.card m)
    {ν : ℂ} {ρ' : ℝ} (hρ' : 0 < ρ')
    (hν : ∀ ζ ∈ sphere ν ρ', ζ ∉ spectrum ℂ (W * ((firstTerm A (fun t => Dx (yp t) + Du t) T).map
          (algebraMap ℝ ℂ)) * V)) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
        (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
        rootsIn ((Periodic.monodromy (fun t => Jf ε t (y t)) T 0).map
          (algebraMap ℝ ℂ)).charpoly (ball (e + ε * ν) (ε * ρ')) =
          rootsIn (W * ((firstTerm A (fun t => Dx (yp t) + Du t) T).map
          (algebraMap ℝ ℂ)) * V).charpoly (ball ν ρ') := by
  obtain ⟨c, Km, hc, hKm, hex, hexp⟩ := orbit_monodromy_first_order hT hL hR hb hbp hK hρ hε0
    hNc hNp hN0 hNL hKJ hKD hDx hDu hJc hJ hpp hpd
  have h := semisimple_of_expansion hEV hWE hWV hmult hKm hρ' hν
  refine ⟨c, hc, hex, ?_⟩
  filter_upwards [h, hexp] with ε hε hε'
  intro y hy1 hy2 hy3
  exact hε _ (hε' y hy1 hy2 hy3)

/-- **Multipliers at an eigenvalue of index `q` along the forced orbit.** Under the hypotheses of
`orbit_monodromy_first_order`, for an eigenvalue `e` of `e^{TA}` of index `q` (minimal polynomial)
and algebraic multiplicity `m_a`: there are `ρ₀ > 0`, `K ≥ 0` such that for all small `ε > 0` the
variational monodromy along every orbit with `‖y‖ ≤ cε` has exactly `m_a` multipliers in
`B(e, ρ₀)`, each with `|μ − e|^q ≤ Kε`. -/
@[tmio T, powerlib_foundation] theorem orbit_defective_multipliers {A Minv : Matrix X X ℝ}
    {T : ℝ}
    (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ}
    {Du : ℝ → Matrix X X ℝ} {KJ KD : ℝ} (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD)
    (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖) (hDu : Continuous Du)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJ : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y, ‖y‖ ≤ ρ →
      ‖Jf ε t y - A - Dx y - ε • Du t‖ ≤ KJ * (‖y‖ ^ 2 + ε ^ 2))
    {yp : ℝ → X → ℝ} (hpp : ∀ t, yp (t + T) = yp t)
    (hpd : ∀ t, HasDerivAt yp (A *ᵥ yp t + b t) t)
    {e : ℂ} (he : e ∈ spectrum ℂ ((expS A T).map (algebraMap ℝ ℂ))) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
      ∃ ρ₀ K' : ℝ, 0 < ρ₀ ∧ 0 ≤ K' ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
        (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
        rootsIn ((Periodic.monodromy (fun t => Jf ε t (y t)) T 0).map
          (algebraMap ℝ ℂ)).charpoly (ball e ρ₀) =
          ((expS A T).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e ∧
        ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => Jf ε t (y t)) T 0).map
          (algebraMap ℝ ℂ)), ‖μ - e‖ ≤ ρ₀ →
          ‖μ - e‖ ^ (minpoly ℂ ((expS A T).map (algebraMap ℝ ℂ))).rootMultiplicity e ≤
            K' * ε := by
  obtain ⟨c, Km, hc, hKm, hex, hexp⟩ := orbit_monodromy_first_order hT hL hR hb hbp hK hρ hε0
    hNc hNp hN0 hNL hKJ hKD hDx hDu hJc hJ hpp hpd
  obtain ⟨ρ₀, K', hρ₀, hK', h⟩ := defective_of_near he
    (‖firstTerm A (fun t => Dx (yp t) + Du t) T‖ + |Km|)
  refine ⟨c, hc, hex, ρ₀, K', hρ₀, hK', ?_⟩
  filter_upwards [h, hexp, Ioo_mem_nhdsGT one_pos] with ε hε hε' ⟨h0, h1⟩
  intro y hy1 hy2 hy3
  exact hε _ (near_of_expansion h0.le h1.le (hε' y hy1 hy2 hy3))

set_option maxHeartbeats 1000000 in
/-- **A simple multiplier along the forced orbit, second-order data.** Under the hypotheses of
`orbit_second_monodromy_first_order` (the setting of the cluster theorems), for a simple
eigenvalue `e` of `e^{TA}` (`r`, `l`, `l r = 1`): the forced orbit exists for all small `ε > 0`,
and for all small `ε > 0` the variational monodromy along every orbit with `‖y‖ ≤ cε` has exactly
one multiplier in `B(e, ρ)`, within `Kε²` of `e + ε l S₁ r`,
`S₁ = ∫₀ᵀ e^{(T−s)A} A₁(s) e^{sA} ds`. -/
@[tmio T, powerlib_foundation] theorem orbit_second_simple_multiplier
    {A Minv : Matrix X X ℝ} {T : ℝ}
    (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {y₁ : ℝ → X → ℝ} (h₁p : ∀ t, y₁ (t + T) = y₁ t)
    (h₁d : ∀ t, HasDerivAt y₁ (A *ᵥ y₁ t + b t) t)
    {h₂ : ℝ → X → ℝ} (h₂c : Continuous h₂) (h₂p : ∀ t, h₂ (t + T) = h₂ t) {K₂ : ℝ}
    (hN₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t, ‖N ε t (ε • y₁ t) - ε ^ 2 • h₂ t‖ ≤ K₂ * ε ^ 3)
    {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + T) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (A *ᵥ y₂ t + h₂ t) t)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ} {KJ KD : ℝ}
    (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD) (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y y', ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ →
      ‖Jf ε t y - Jf ε t y' - Dx (y - y')‖ ≤ KJ * (‖y‖ + ‖y'‖ + ε) * ‖y - y'‖)
    {A₁ B₂ : ℝ → Matrix X X ℝ} (hA₁ : Continuous A₁) (hB₂ : Continuous B₂)
    (hJ₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t,
      ‖Jf ε t (ε • y₁ t) - A - ε • A₁ t - ε ^ 2 • B₂ t‖ ≤ KJ * ε ^ 3)
    {e : ℂ} {r l : X → ℂ} (hr : (expS A T).map (algebraMap ℝ ℂ) *ᵥ r = e • r)
    (hl : l ᵥ* (expS A T).map (algebraMap ℝ ℂ) = e • l) (hlr : l ⬝ᵥ r = 1)
    (hsimple : ((expS A T).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = 1) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
      ∃ ρ' K' : ℝ, 0 < ρ' ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
        (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
        rootsIn ((Periodic.monodromy (fun t => Jf ε t (y t)) T 0).map
          (algebraMap ℝ ℂ)).charpoly (ball e ρ') = 1 ∧
        ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => Jf ε t (y t)) T 0).map
          (algebraMap ℝ ℂ)), μ ∈ ball e ρ' →
          ‖μ - (e + (ε : ℂ) * (l ⬝ᵥ (((firstTerm A A₁ T).map (algebraMap ℝ ℂ)) *ᵥ r)))‖ ≤
            K' * ε ^ 2 := by
  obtain ⟨c, Km, hc, hKm, hex, hexp⟩ := orbit_second_monodromy_first_order hT hL hR hb hbp hK hρ
    hε0 hNc hNp hN0 hNL h₁p h₁d h₂c h₂p hN₂ h₂yp h₂d hKJ hKD hDx hJc hJL hA₁ hB₂ hJ₂
  obtain ⟨ρ', K', hρ', h⟩ := simple_of_expansion (S₁ := (firstTerm A A₁ T)) hr hl hlr hsimple hKm
  refine ⟨c, hc, hex, ρ', K', hρ', ?_⟩
  filter_upwards [h, hexp] with ε hε hε'
  intro y hy1 hy2 hy3
  exact hε _ (hε' y hy1 hy2 hy3)

set_option maxHeartbeats 1000000 in
/-- **Semisimple multipliers along the forced orbit, second-order data.** Under the hypotheses of
`orbit_second_monodromy_first_order`, for a semisimple eigenvalue `e` of `e^{TA}` of
multiplicity `m` (`V`, `W`, `W V = I`) and a circle `|ζ − ν| = ρ'` free of eigenvalues of
`W S₁ V`: for all small `ε > 0` the variational monodromy along every orbit with `‖y‖ ≤ cε` has in
`B(e + εν, ερ')` as many multipliers as `W S₁ V` has eigenvalues in `B(ν, ρ')`. -/
@[tmio T, powerlib_foundation] theorem orbit_second_semisimple_multipliers {m : Type*}
    [Fintype m] [DecidableEq m] {A Minv : Matrix X X ℝ} {T : ℝ}
    (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {y₁ : ℝ → X → ℝ} (h₁p : ∀ t, y₁ (t + T) = y₁ t)
    (h₁d : ∀ t, HasDerivAt y₁ (A *ᵥ y₁ t + b t) t)
    {h₂ : ℝ → X → ℝ} (h₂c : Continuous h₂) (h₂p : ∀ t, h₂ (t + T) = h₂ t) {K₂ : ℝ}
    (hN₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t, ‖N ε t (ε • y₁ t) - ε ^ 2 • h₂ t‖ ≤ K₂ * ε ^ 3)
    {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + T) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (A *ᵥ y₂ t + h₂ t) t)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ} {KJ KD : ℝ}
    (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD) (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y y', ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ →
      ‖Jf ε t y - Jf ε t y' - Dx (y - y')‖ ≤ KJ * (‖y‖ + ‖y'‖ + ε) * ‖y - y'‖)
    {A₁ B₂ : ℝ → Matrix X X ℝ} (hA₁ : Continuous A₁) (hB₂ : Continuous B₂)
    (hJ₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t,
      ‖Jf ε t (ε • y₁ t) - A - ε • A₁ t - ε ^ 2 • B₂ t‖ ≤ KJ * ε ^ 3)
    {e : ℂ} {V : Matrix X m ℂ} {W : Matrix m X ℂ}
    (hEV : (expS A T).map (algebraMap ℝ ℂ) * V = e • V)
    (hWE : W * (expS A T).map (algebraMap ℝ ℂ) = e • W) (hWV : W * V = 1)
    (hmult : ((expS A T).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = Fintype.card m)
    {ν : ℂ} {ρ' : ℝ} (hρ' : 0 < ρ')
    (hν : ∀ ζ ∈ sphere ν ρ', ζ ∉ spectrum ℂ (W * ((firstTerm A A₁ T).map (algebraMap ℝ ℂ)) * V)) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
        (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
        rootsIn ((Periodic.monodromy (fun t => Jf ε t (y t)) T 0).map
          (algebraMap ℝ ℂ)).charpoly (ball (e + ε * ν) (ε * ρ')) =
          rootsIn (W * ((firstTerm A A₁ T).map (algebraMap ℝ ℂ)) * V).charpoly (ball ν ρ') := by
  obtain ⟨c, Km, hc, hKm, hex, hexp⟩ := orbit_second_monodromy_first_order hT hL hR hb hbp hK hρ
    hε0 hNc hNp hN0 hNL h₁p h₁d h₂c h₂p hN₂ h₂yp h₂d hKJ hKD hDx hJc hJL hA₁ hB₂ hJ₂
  have h := semisimple_of_expansion hEV hWE hWV hmult hKm hρ' hν
  refine ⟨c, hc, hex, ?_⟩
  filter_upwards [h, hexp] with ε hε hε'
  intro y hy1 hy2 hy3
  exact hε _ (hε' y hy1 hy2 hy3)

set_option maxHeartbeats 1000000 in
/-- **Multipliers at an eigenvalue of index `q` along the forced orbit, second-order data.** Under
the hypotheses of `orbit_second_monodromy_first_order`, for an eigenvalue `e` of `e^{TA}` of
index `q` and algebraic multiplicity `m_a`: for all small `ε > 0` the variational monodromy along
every orbit with `‖y‖ ≤ cε` has exactly `m_a` multipliers in `B(e, ρ₀)`, each with
`|μ − e|^q ≤ Kε`. -/
@[tmio T, powerlib_foundation] theorem orbit_second_defective_multipliers
    {A Minv : Matrix X X ℝ} {T : ℝ}
    (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {y₁ : ℝ → X → ℝ} (h₁p : ∀ t, y₁ (t + T) = y₁ t)
    (h₁d : ∀ t, HasDerivAt y₁ (A *ᵥ y₁ t + b t) t)
    {h₂ : ℝ → X → ℝ} (h₂c : Continuous h₂) (h₂p : ∀ t, h₂ (t + T) = h₂ t) {K₂ : ℝ}
    (hN₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t, ‖N ε t (ε • y₁ t) - ε ^ 2 • h₂ t‖ ≤ K₂ * ε ^ 3)
    {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + T) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (A *ᵥ y₂ t + h₂ t) t)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ} {KJ KD : ℝ}
    (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD) (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y y', ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ →
      ‖Jf ε t y - Jf ε t y' - Dx (y - y')‖ ≤ KJ * (‖y‖ + ‖y'‖ + ε) * ‖y - y'‖)
    {A₁ B₂ : ℝ → Matrix X X ℝ} (hA₁ : Continuous A₁) (hB₂ : Continuous B₂)
    (hJ₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t,
      ‖Jf ε t (ε • y₁ t) - A - ε • A₁ t - ε ^ 2 • B₂ t‖ ≤ KJ * ε ^ 3)
    {e : ℂ} (he : e ∈ spectrum ℂ ((expS A T).map (algebraMap ℝ ℂ))) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
      ∃ ρ₀ K' : ℝ, 0 < ρ₀ ∧ 0 ≤ K' ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
        (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
        rootsIn ((Periodic.monodromy (fun t => Jf ε t (y t)) T 0).map
          (algebraMap ℝ ℂ)).charpoly (ball e ρ₀) =
          ((expS A T).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e ∧
        ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => Jf ε t (y t)) T 0).map
          (algebraMap ℝ ℂ)), ‖μ - e‖ ≤ ρ₀ →
          ‖μ - e‖ ^ (minpoly ℂ ((expS A T).map (algebraMap ℝ ℂ))).rootMultiplicity e ≤
            K' * ε := by
  obtain ⟨c, Km, hc, hKm, hex, hexp⟩ := orbit_second_monodromy_first_order hT hL hR hb hbp hK hρ
    hε0 hNc hNp hN0 hNL h₁p h₁d h₂c h₂p hN₂ h₂yp h₂d hKJ hKD hDx hJc hJL hA₁ hB₂ hJ₂
  obtain ⟨ρ₀, K', hρ₀, hK', h⟩ := defective_of_near he (‖firstTerm A A₁ T‖ + |Km|)
  refine ⟨c, hc, hex, ρ₀, K', hρ₀, hK', ?_⟩
  filter_upwards [h, hexp, Ioo_mem_nhdsGT one_pos] with ε hε hε' ⟨h0, h1⟩
  intro y hy1 hy2 hy3
  exact hε _ (near_of_expansion h0.le h1.le (hε' y hy1 hy2 hy3))

end Orbit

/-! ## The forced orbit of a smooth field (level L0) -/

section Smooth

open ForcedOrbit (matX smDx smB smN smJ smDu smA1 harm smooth_estimates smooth_link smN_rhs)
open BlockAveraging (modX)

set_option maxHeartbeats 4000000 in
/-- **A simple multiplier of the forced orbit of a `C³` field.** `F(x₀, w₀) = 0`, drive
`w₀ + εV̂ cos ωt`, state perturbation `εA₀'`, `z` the first-order forced response
(`(jωI − A)z = V̂ ∂_wF(q₀)`), `A = ∂ₓF(q₀)`, `T = 2π/ω`, `I − e^{TA}` invertible. For a simple
eigenvalue `e` of `e^{TA}` (`r`, `l`, `l r = 1`): the forced orbit exists for all small `ε > 0`,
and for all small `ε > 0` its variational monodromy has exactly one multiplier in `B(e, ρ)`, within
`Kε²` of `e + ε l S₁ r`, `S₁ = ∫₀ᵀ e^{(T−s)A}(A₀' + Re{A₁ᶜ e^{jωs}}) e^{sA} ds`,
`A₁ᶜ = ForcedOrbit.smA1 F q₀ V̂ z`. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_simple_multiplier
    {F : (X → ℝ) × ℝ → X → ℝ} {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0)
    {Vh ω : ℝ} (hω : 0 < ω) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1)
    {e : ℂ} {r l : X → ℂ}
    (hr : (expS (matX F q0) (2 * Real.pi / ω)).map (algebraMap ℝ ℂ) *ᵥ r = e • r)
    (hl : l ᵥ* (expS (matX F q0) (2 * Real.pi / ω)).map (algebraMap ℝ ℂ) = e • l)
    (hlr : l ⬝ᵥ r = 1)
    (hsimple : ((expS (matX F q0) (2 * Real.pi / ω)).map
      (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = 1) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧ ∀ t, HasDerivAt y
          (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) ∧
      ∃ ρ' K' : ℝ, 0 < ρ' ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / ω) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
          ε • (A0' *ᵥ y t)) t) →
        rootsIn ((Periodic.monodromy (fun t => smJ F q0 Vh ω A0' ε t (y t))
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)).charpoly (ball e ρ') = 1 ∧
        ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => smJ F q0 Vh ω A0' ε t (y t))
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), μ ∈ ball e ρ' →
          ‖μ - (e + (ε : ℂ) * (l ⬝ᵥ (((firstTerm (matX F q0)
            (fun t => A0' + modX (smA1 F q0 Vh z) ω t) (2 * Real.pi / ω)).map
              (algebraMap ℝ ℂ)) *ᵥ r)))‖ ≤ K' * ε ^ 2 := by
  obtain ⟨K, ρ, ε0, KJ, KD, hK, hρ, hε0, hKJ, hKD, hNc, hN0, hNL, hDx, hJc, hJ⟩ :=
    smooth_estimates hF hF0 Vh ω A0'
  obtain ⟨hb, hbp, hNp, hDu, hpp, hpd, hlink⟩ := smooth_link F q0 hω.ne' hz A0'
  have hfun : (fun t => smDx F q0 (harm z ω t) + smDu F q0 Vh ω A0' t) =
      fun t => A0' + modX (smA1 F q0 Vh z) ω t := funext hlink
  have h := orbit_simple_multiplier (by positivity) hL hR hb hbp hK hρ hε0 hNc hNp hN0 hNL
    hKJ hKD hDx hDu hJc hJ hpp hpd hr hl hlr hsimple
  rw [hfun] at h
  simp only [smN_rhs] at h
  exact h

set_option maxHeartbeats 4000000 in
/-- **Semisimple multipliers of the forced orbit of a `C³` field.** Under the hypotheses of
`smooth_orbit_simple_multiplier`, for a semisimple eigenvalue `e` of `e^{TA}` of multiplicity `m`
(`V`, `W`, `W V = I`) and a circle `|ζ − ν| = ρ'` free of eigenvalues of `W S₁ V`: for all small
`ε > 0` the variational monodromy along every orbit with `‖y‖ ≤ cε` has in `B(e + εν, ερ')` as
many multipliers as `W S₁ V` has eigenvalues in `B(ν, ρ')`. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_semisimple_multipliers {m : Type*}
    [Fintype m] [DecidableEq m]
    {F : (X → ℝ) × ℝ → X → ℝ} {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0)
    {Vh ω : ℝ} (hω : 0 < ω) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1)
    {e : ℂ} {V : Matrix X m ℂ} {W : Matrix m X ℂ}
    (hEV : (expS (matX F q0) (2 * Real.pi / ω)).map (algebraMap ℝ ℂ) * V = e • V)
    (hWE : W * (expS (matX F q0) (2 * Real.pi / ω)).map (algebraMap ℝ ℂ) = e • W)
    (hWV : W * V = 1)
    (hmult : ((expS (matX F q0) (2 * Real.pi / ω)).map
      (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = Fintype.card m)
    {ν : ℂ} {ρ' : ℝ} (hρ' : 0 < ρ')
    (hν : ∀ ζ ∈ sphere ν ρ', ζ ∉ spectrum ℂ (W * ((firstTerm (matX F q0)
      (fun t => A0' + modX (smA1 F q0 Vh z) ω t) (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) * V)) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧ ∀ t, HasDerivAt y
          (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / ω) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
          ε • (A0' *ᵥ y t)) t) →
        rootsIn ((Periodic.monodromy (fun t => smJ F q0 Vh ω A0' ε t (y t))
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)).charpoly (ball (e + ε * ν) (ε * ρ')) =
          rootsIn (W * ((firstTerm (matX F q0) (fun t => A0' + modX (smA1 F q0 Vh z) ω t)
            (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) * V).charpoly (ball ν ρ') := by
  obtain ⟨K, ρ, ε0, KJ, KD, hK, hρ, hε0, hKJ, hKD, hNc, hN0, hNL, hDx, hJc, hJ⟩ :=
    smooth_estimates hF hF0 Vh ω A0'
  obtain ⟨hb, hbp, hNp, hDu, hpp, hpd, hlink⟩ := smooth_link F q0 hω.ne' hz A0'
  have hfun : (fun t => smDx F q0 (harm z ω t) + smDu F q0 Vh ω A0' t) =
      fun t => A0' + modX (smA1 F q0 Vh z) ω t := funext hlink
  have h := orbit_semisimple_multipliers (by positivity) hL hR hb hbp hK hρ hε0 hNc hNp hN0 hNL
    hKJ hKD hDx hDu hJc hJ hpp hpd hEV hWE hWV hmult hρ'
    (by rw [hfun]; exact hν)
  rw [hfun] at h
  simp only [smN_rhs] at h
  exact h

set_option maxHeartbeats 4000000 in
/-- **Multipliers at an eigenvalue of index `q` of the forced orbit of a `C³` field.** Under the
hypotheses of `smooth_orbit_simple_multiplier`, for an eigenvalue `e` of `e^{TA}` of index `q` and
algebraic multiplicity `m_a`: for all small `ε > 0` the variational monodromy along every orbit with
`‖y‖ ≤ cε` has exactly `m_a` multipliers in `B(e, ρ₀)`, each with `|μ − e|^q ≤ Kε`. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_defective_multipliers
    {F : (X → ℝ) × ℝ → X → ℝ} {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0)
    {Vh ω : ℝ} (hω : 0 < ω) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ) {Minv : Matrix X X ℝ}
    (hL : Minv * (1 - expS (matX F q0) (2 * Real.pi / ω)) = 1)
    (hR : (1 - expS (matX F q0) (2 * Real.pi / ω)) * Minv = 1)
    {e : ℂ} (he : e ∈ spectrum ℂ ((expS (matX F q0) (2 * Real.pi / ω)).map (algebraMap ℝ ℂ))) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧ ∀ t, HasDerivAt y
          (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) ∧
      ∃ ρ₀ K' : ℝ, 0 < ρ₀ ∧ 0 ≤ K' ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / ω) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
          ε • (A0' *ᵥ y t)) t) →
        rootsIn ((Periodic.monodromy (fun t => smJ F q0 Vh ω A0' ε t (y t))
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)).charpoly (ball e ρ₀) =
          ((expS (matX F q0) (2 * Real.pi / ω)).map
            (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e ∧
        ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => smJ F q0 Vh ω A0' ε t (y t))
          (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ)), ‖μ - e‖ ≤ ρ₀ →
          ‖μ - e‖ ^ (minpoly ℂ ((expS (matX F q0) (2 * Real.pi / ω)).map
            (algebraMap ℝ ℂ))).rootMultiplicity e ≤ K' * ε := by
  obtain ⟨K, ρ, ε0, KJ, KD, hK, hρ, hε0, hKJ, hKD, hNc, hN0, hNL, hDx, hJc, hJ⟩ :=
    smooth_estimates hF hF0 Vh ω A0'
  obtain ⟨hb, hbp, hNp, hDu, hpp, hpd, hlink⟩ := smooth_link F q0 hω.ne' hz A0'
  have h := orbit_defective_multipliers (by positivity) hL hR hb hbp hK hρ hε0 hNc hNp hN0 hNL
    hKJ hKD hDx hDu hJc hJ hpp hpd he
  simp only [smN_rhs] at h
  exact h

end Smooth

/-! ## Real modal coordinates -/

section Modal

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

open TwoToOne (base)
open BlockAveraging (Psi)
open _root_.powerlib.ParametricResonance.NormalForm (rot)

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem frame0_map'' (E : Matrix Y Y ℝ) :
    (fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E).map (algebraMap ℝ ℂ) =
      fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (E.map (algebraMap ℝ ℂ)) := by
  rw [Matrix.fromBlocks_map]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- **The exponential in real modal coordinates.** If `P Q = I = Q P` and
`Q A P = diag(base(0, ω/2), A_s)`, then `e^{tA} = P Ψ(t) Q` with
`Ψ(t) = diag(R(ωt/2), e^{tA_s})` (`ForcedOrbit.expS_block`, `NormedSpace.map_exp`). -/
@[tmio T, powerlib_foundation] theorem expS_modal {ω : ℝ} {P : Matrix X (Fin 2 ⊕ Y) ℝ}
    {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1) {A : Matrix X X ℝ}
    (As : Matrix Y Y ℝ) (hA0 : Q * A * P = fromBlocks (base 0 (ω / 2)) 0 0 As) (t : ℝ) :
    expS A t = P * Psi ω As t * Q := by
  set φ := ForcedOrbit.conjHom P Q hPQ hQP
  have hφ : ∀ M, φ M = P * M * Q := fun M => rfl
  have hA : A = P * fromBlocks (base 0 (ω / 2)) 0 0 As * Q := by
    rw [← hA0, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul, Matrix.mul_assoc,
      hPQ, Matrix.mul_one]
  have hφc : Continuous φ := by
    show Continuous fun M => P * M * Q
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have e : NormedSpace.exp (t • A) =
      φ (NormedSpace.exp (t • fromBlocks (base 0 (ω / 2)) 0 0 As)) := by
    have h := NormedSpace.map_exp φ hφc (t • fromBlocks (base 0 (ω / 2)) 0 0 As)
    convert h.symm using 2
    all_goals first | rfl | rw [hφ, hA, Matrix.mul_smul, Matrix.smul_mul]
  rw [← ForcedOrbit.expS_block, BlockAveraging.expS, BlockAveraging.expS, e, hφ]

@[tmio T, powerlib_foundation] private theorem psi_two_pi {ω : ℝ} (hω : ω ≠ 0)
    (As : Matrix Y Y ℝ) :
    Psi ω As (2 * Real.pi / ω) = fromBlocks (-1) 0 0 (expS As (2 * Real.pi / ω)) := by
  have h : ω * (2 * Real.pi / ω) / 2 = Real.pi := by field_simp
  rw [BlockAveraging.Psi, h]
  congr 1
  simp [rot]

@[tmio T, powerlib_foundation] private theorem expS_modal_map {ω : ℝ} (hω : ω ≠ 0)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A * P = fromBlocks (base 0 (ω / 2)) 0 0 As) :
    (expS A (2 * Real.pi / ω)).map (algebraMap ℝ ℂ) = P.map (algebraMap ℝ ℂ) *
      fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0
        ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) * Q.map (algebraMap ℝ ℂ) := by
  rw [expS_modal hPQ hQP As hA0, psi_two_pi hω, Matrix.map_mul, Matrix.map_mul, frame0_map'']

@[tmio T, powerlib_foundation] private theorem map_mul_one {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {P : Matrix m n ℝ} {Q : Matrix n m ℝ}
    (h : P * Q = 1) : P.map (algebraMap ℝ ℂ) * Q.map (algebraMap ℝ ℂ) = 1 := by
  rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]

/-- **Eigen-data of `e^{TA}` in real modal coordinates.** Under the modal hypotheses of
`expS_modal` (`T = 2π/ω`, so `e^{TA} = P diag(−I, e^{TA_s}) Q`), for `e ≠ −1` the index
(minimal polynomial), the algebraic multiplicity and the membership in the spectrum of `e` are the
same for `e^{TA}` and for `e^{TA_s}` (`Resolvent.index_conj`, `Resolvent.index_fromBlocks`,
`ForcedOrbitCluster.charpoly_conj_eq`). -/
@[tmio T, powerlib_foundation] theorem modal_eigen {ω : ℝ} (hω : ω ≠ 0)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A * P = fromBlocks (base 0 (ω / 2)) 0 0 As) {e : ℂ} (he1 : e ≠ -1) :
    (minpoly ℂ ((expS A (2 * Real.pi / ω)).map (algebraMap ℝ ℂ))).rootMultiplicity e =
        (minpoly ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ))).rootMultiplicity e ∧
      ((expS A (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e =
        ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e ∧
      (e ∈ spectrum ℂ ((expS A (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) ↔
        e ∈ spectrum ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ))) := by
  have h0 : (minpoly ℂ (-1 : Matrix (Fin 2) (Fin 2) ℂ)).rootMultiplicity e = 0 := by
    by_contra h
    have hmem := (LinearAlgebra.Resolvent.index_pos_iff _ e).mp (Nat.pos_of_ne_zero h)
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, sub_neg_eq_add] at hmem
    apply hmem
    have hne : e + 1 ≠ 0 := fun h => he1 (eq_neg_of_add_eq_zero_left h)
    rw [show e • (1 : Matrix (Fin 2) (Fin 2) ℂ) + 1 = (e + 1) • 1 by rw [add_smul, one_smul],
      ← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.mpr hne).map _
  have hne : ¬ (-1 : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot e := by
    intro h
    have h1 := LinearAlgebra.SpectralCount.norm_sub_le_of_isRoot_charpoly h (-1)
    rw [neg_one_smul, sub_self, norm_zero] at h1
    exact he1 (by rw [← sub_eq_zero, ← norm_le_zero_iff, sub_neg_eq_add]; simpa using h1)
  have hma : ((expS A (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e =
      ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e := by
    rw [expS_modal hPQ hQP As hA0, psi_two_pi hω, ForcedOrbitCluster.charpoly_conj_eq hPQ hQP,
      frame0_map'', Matrix.charpoly_fromBlocks_zero₁₂, rootMultiplicity_mul
        ((Matrix.charpoly_monic _).mul (Matrix.charpoly_monic _)).ne_zero,
      rootMultiplicity_eq_zero hne, zero_add]
  refine ⟨?_, hma, ?_⟩
  · rw [expS_modal_map hω hPQ hQP As hA0,
      LinearAlgebra.Resolvent.index_conj (map_mul_one hPQ) (map_mul_one hQP),
      LinearAlgebra.Resolvent.index_fromBlocks, h0, Nat.zero_max]
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero,
      ← rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero, hma]

/-- **The first-order term in real modal coordinates.** Under the modal hypotheses of
`expS_modal`, the stable block of `Q S₁ P` is the first-order term of the stable block:
`(Q S₁ P)₂₂ = ∫₀ᵀ e^{(T−s)A_s} (Q A₁(s) P)₂₂ e^{sA_s} ds` (`Q e^{tA} P = Ψ(t)`, block
diagonal). -/
@[tmio T, powerlib_foundation] theorem firstTerm_modal {ω : ℝ} {P : Matrix X (Fin 2 ⊕ Y) ℝ}
    {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1) {A : Matrix X X ℝ}
    (As : Matrix Y Y ℝ) (hA0 : Q * A * P = fromBlocks (base 0 (ω / 2)) 0 0 As)
    {A₁ : ℝ → Matrix X X ℝ} (hA₁ : Continuous A₁) (T : ℝ) :
    (Q * firstTerm A A₁ T * P).toBlocks₂₂ =
      firstTerm As (fun s => (Q * A₁ s * P).toBlocks₂₂) T := by
  let L : Matrix X X ℝ →L[ℝ] Matrix Y Y ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => (Q * M * P).toBlocks₂₂
      map_add' := fun M N => by
        rw [Matrix.mul_add, Matrix.add_mul]; ext i j; simp [Matrix.toBlocks₂₂]
      map_smul' := fun c M => by
        rw [Matrix.mul_smul, Matrix.smul_mul]; ext i j; simp [Matrix.toBlocks₂₂] }
  have hL : ∀ M, L M = (Q * M * P).toBlocks₂₂ := fun M => rfl
  have hc : Continuous fun s => expS A (T - s) * A₁ s * expS A s :=
    (((continuous_expS A).comp (continuous_const.sub continuous_id)).mul hA₁).mul
      (continuous_expS A)
  have h := L.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 T)
  rw [firstTerm, ← hL]
  refine h.symm.trans ?_
  rw [firstTerm]
  refine intervalIntegral.integral_congr fun s _ => ?_
  show (Q * (expS A (T - s) * A₁ s * expS A s) * P).toBlocks₂₂ =
    expS As (T - s) * (Q * A₁ s * P).toBlocks₂₂ * expS As s
  have hPsi : ∀ t, Q * expS A t = Psi ω As t * Q := fun t => by
    rw [expS_modal hPQ hQP As hA0, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  have hPsi' : ∀ t, expS A t * P = P * Psi ω As t := fun t => by
    rw [expS_modal hPQ hQP As hA0, Matrix.mul_assoc, hQP, Matrix.mul_one]
  have e1 : Q * (expS A (T - s) * A₁ s * expS A s) * P =
      Psi ω As (T - s) * (Q * A₁ s * P) * Psi ω As s := by
    simp only [Matrix.mul_assoc]
    rw [hPsi' s, ← Matrix.mul_assoc Q (expS A (T - s)), hPsi]
    simp only [Matrix.mul_assoc]
  rw [e1, ← fromBlocks_toBlocks (Q * A₁ s * P), BlockAveraging.Psi, BlockAveraging.Psi,
    fromBlocks_multiply, fromBlocks_multiply]
  simp

/-- **Modal eigenvectors.** Under the modal hypotheses of `expS_modal` (`T = 2π/ω`), let `r_s`,
`l_s` be right and left eigenvectors of the complexified `e^{TA_s}` for `e`, `l_s r_s = 1`. Then
`r = P(0; r_s)` and `l = (0, l_s) Q` are eigenvectors of `e^{TA}` for `e`, `l r = 1`, and for every
`S` the first-order coefficient is read in the stable block: `l S r = l_s (Q S P)₂₂ r_s`. -/
@[tmio T, powerlib_foundation] theorem modal_simple_data {ω : ℝ} (hω : ω ≠ 0)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A * P = fromBlocks (base 0 (ω / 2)) 0 0 As) {e : ℂ} {rs ls : Y → ℂ}
    (hr : (expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ) *ᵥ rs = e • rs)
    (hl : ls ᵥ* (expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ) = e • ls)
    (hlr : ls ⬝ᵥ rs = 1) :
    (expS A (2 * Real.pi / ω)).map (algebraMap ℝ ℂ) *ᵥ
        (P.map (algebraMap ℝ ℂ) *ᵥ Sum.elim 0 rs) = e • (P.map (algebraMap ℝ ℂ) *ᵥ Sum.elim 0 rs) ∧
      (Sum.elim 0 ls ᵥ* Q.map (algebraMap ℝ ℂ)) ᵥ* (expS A (2 * Real.pi / ω)).map (algebraMap ℝ ℂ) =
        e • (Sum.elim 0 ls ᵥ* Q.map (algebraMap ℝ ℂ)) ∧
      (Sum.elim 0 ls ᵥ* Q.map (algebraMap ℝ ℂ)) ⬝ᵥ (P.map (algebraMap ℝ ℂ) *ᵥ Sum.elim 0 rs) = 1 ∧
      ∀ S : Matrix X X ℝ, (Sum.elim 0 ls ᵥ* Q.map (algebraMap ℝ ℂ)) ⬝ᵥ
          (S.map (algebraMap ℝ ℂ) *ᵥ (P.map (algebraMap ℝ ℂ) *ᵥ Sum.elim 0 rs)) =
        ls ⬝ᵥ ((Q * S * P).toBlocks₂₂.map (algebraMap ℝ ℂ) *ᵥ rs) := by
  set Ec := (expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ) with hEc
  set M₀ := fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 Ec with hM₀
  set r' : Fin 2 ⊕ Y → ℂ := Sum.elim 0 rs with hr'
  set l' : Fin 2 ⊕ Y → ℂ := Sum.elim 0 ls with hl'
  have hmap := expS_modal_map hω hPQ hQP As hA0
  rw [← hEc, ← hM₀] at hmap
  have hQPc := map_mul_one hQP
  have hr0 : M₀ *ᵥ r' = e • r' := by
    funext i
    rcases i with i | i
    · simp [hM₀, hr', Matrix.fromBlocks_mulVec]
    · simp only [hM₀, hr', Matrix.fromBlocks_mulVec, Sum.elim_inr, Pi.smul_apply]
      rw [show (Sum.elim 0 rs ∘ Sum.inl : Fin 2 → ℂ) = 0 from rfl,
        show (Sum.elim 0 rs ∘ Sum.inr : Y → ℂ) = rs from rfl, hr]
      simp
  have hl0 : l' ᵥ* M₀ = e • l' := by
    funext j
    rcases j with j | j
    · simp [hM₀, hl', Matrix.vecMul, dotProduct, Fintype.sum_sum_type, fromBlocks]
    · have := congrFun hl j
      simpa [hM₀, hl', Matrix.vecMul, dotProduct, Fintype.sum_sum_type, fromBlocks] using this
  refine ⟨?_, ?_, ?_, fun S => ?_⟩
  · rw [hmap]
    simp only [← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_mulVec (M := Q.map _) (N := P.map _), hQPc, Matrix.one_mulVec, hr0,
      Matrix.mulVec_smul]
  · rw [hmap]
    simp only [← Matrix.vecMul_vecMul]
    rw [Matrix.vecMul_vecMul l' (Q.map _) (P.map _), hQPc, Matrix.vecMul_one, hl0,
      Matrix.smul_vecMul]
  · rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQPc, Matrix.one_mulVec, ← hlr]
    simp [hl', hr', dotProduct, Fintype.sum_sum_type]
  · rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.map_mul, ← Matrix.map_mul]
    simp [hl', hr', dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.toBlocks₂₂]

/-- **A simple multiplier of `A + εA₁ + ε²R_ε` in modal data.** Under the modal hypotheses of
`expS_modal` (`T = 2π/ω`) and those of `periodic_simple_multiplier`, let `e ≠ −1` be a simple
eigenvalue of the complexified `e^{TA_s}` (`r_s`, `l_s`, `l_s r_s = 1`). There are `ρ > 0`, `K` such
that for all small `ε > 0` exactly one multiplier lies in `B(e, ρ)`, within `Kε²` of
`e + ε l_s S₁ˢ r_s`, `S₁ˢ = ∫₀ᵀ e^{(T−s)A_s} (Q A₁(s) P)₂₂ e^{sA_s} ds` (`modal_simple_data`,
`firstTerm_modal`, `modal_eigen`). -/
@[tmio T, powerlib_foundation] theorem modal_simple_multiplier {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A * P = fromBlocks (base 0 (ω / 2)) 0 0 As) {A₁ : ℝ → Matrix X X ℝ}
    (hA₁ : Continuous A₁) {R : ℝ → ℝ → Matrix X X ℝ} {ε₁ CR : ℝ} (hε₁ : 0 < ε₁)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (R ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖R ε t‖ ≤ CR) {e : ℂ}
    (he1 : e ≠ -1) {rs ls : Y → ℂ}
    (hr : (expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ) *ᵥ rs = e • rs)
    (hl : ls ᵥ* (expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ) = e • ls)
    (hlr : ls ⬝ᵥ rs = 1)
    (hsimple : ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e =
      1) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      rootsIn ((Periodic.monodromy (fun t => A + ε • A₁ t + ε ^ 2 • R ε t)
        (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)).charpoly (ball e ρ) = 1 ∧
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => A + ε • A₁ t + ε ^ 2 • R ε t)
        (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)), μ ∈ ball e ρ →
        ‖μ - (e + (ε : ℂ) * (ls ⬝ᵥ ((firstTerm As (fun s => (Q * A₁ s * P).toBlocks₂₂)
          (2 * Real.pi / ω)).map (algebraMap ℝ ℂ) *ᵥ rs)))‖ ≤ K * ε ^ 2 := by
  obtain ⟨hr', hl', hlr', hcoef⟩ := modal_simple_data hω.ne' hPQ hQP As hA0 hr hl hlr
  obtain ⟨-, hma, -⟩ := modal_eigen hω.ne' hPQ hQP As hA0 he1
  have h := periodic_simple_multiplier (R := R) (CR := CR) hA₁ (by positivity) hε₁ hRc hRb hr' hl'
    hlr' (by rw [hma, hsimple])
  rw [hcoef, firstTerm_modal hPQ hQP As hA0 hA₁] at h
  exact h

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem fullR_split (s d ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (ε : ℝ) :
    BlockAveraging.fullR s d ω As A B Rm ε = fun t => fromBlocks (base 0 (ω / 2)) 0 0 As +
      ε • (fromBlocks (base s (-d)) 0 0 0 + BlockAveraging.modN A ω t + B) + ε ^ 2 • Rm ε t := by
  funext t
  have hb : base (ε * s) (ω / 2 - ε * d) = base 0 (ω / 2) + ε • base s (-d) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [base] <;> ring
  have hf : fromBlocks (base (ε * s) (ω / 2 - ε * d)) 0 0 As =
      fromBlocks (base 0 (ω / 2)) 0 0 As + ε • fromBlocks (base s (-d)) 0 0 (0 : Matrix Y Y ℝ) := by
    rw [hb, fromBlocks_smul, fromBlocks_add]; simp
  rw [BlockAveraging.fullR, BlockAveraging.fullB, BlockAveraging.fullN, hf, smul_add, smul_add]
  abel

/-- **Defective multipliers of the `n`-state core with an expanded remainder, with the index of
`E`.** For `BlockAveraging.fullR s d ω A_s A₁ B (R₂ + εR₃)` (`ω > 0`, `T = 2π/ω`; the setting of
`Noncritical.averagingR2_multiplier_count`) and an eigenvalue `e ≠ −1` of `E = e^{TA_s}` of index
`q` (in `E`) and algebraic multiplicity `m_a`: for all small `ε > 0` exactly `m_a` multipliers lie
in `B(e, ρ₀)`, each with `|μ − e|^q ≤ Kε` (`fullR = A_m + εA₁ + ε²R_ε`, `e^{TA_m} = diag(−I, E)`,
`periodic_defective_multipliers`, `modal_eigen`). -/
@[tmio T, powerlib_foundation] theorem averagingR2_defective_multipliers {s d ω : ℝ}
    (hω : 0 < ω) (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    {R₂ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {R₃ : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {ε₁ CR : ℝ}
    (hε₁ : 0 < ε₁) (hR₂ : Continuous R₂) (hR₃c : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (R₃ ε))
    (hR₃b : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖R₃ ε t‖ ≤ CR)
    {e : ℂ} (he : e ∈ spectrum ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)))
    (he1 : e ≠ -1) :
    ∃ ρ₀ K' : ℝ, 0 < ρ₀ ∧ 0 ≤ K' ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
        rootsIn ((Periodic.monodromy (BlockAveraging.fullR s d ω As A B
          (fun ε t => R₂ t + ε • R₃ ε t) ε) (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)).charpoly
          (ball e ρ₀) =
          ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e ∧
        ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.fullR s d ω As A B
          (fun ε t => R₂ t + ε • R₃ ε t) ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ)), ‖μ - e‖ ≤ ρ₀ →
          ‖μ - e‖ ^ (minpoly ℂ ((expS As (2 * Real.pi / ω)).map
            (algebraMap ℝ ℂ))).rootMultiplicity e ≤ K' * ε := by
  obtain ⟨hidx, hma, hsp⟩ := modal_eigen hω.ne' (P := 1) (Q := 1) (A := fromBlocks
    (base 0 (ω / 2)) 0 0 As) (Matrix.one_mul 1) (Matrix.one_mul 1) As
    (by rw [Matrix.one_mul, Matrix.mul_one]) he1
  have hCR : 0 ≤ CR := (norm_nonneg _).trans (hR₃b ε₁ hε₁ le_rfl 0)
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (0 : ℝ))
    (b := 2 * Real.pi / ω)).exists_bound_of_continuousOn hR₂.continuousOn
  have hRc : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous ((fun ε t => R₂ t + ε • R₃ ε t) ε) :=
    fun ε h0 h1 => hR₂.add ((hR₃c ε h0 h1).const_smul ε)
  have hRb : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t ∈ Icc 0 (2 * Real.pi / ω),
      ‖(fun ε t => R₂ t + ε • R₃ ε t) ε t‖ ≤ C₂ + ε₁ * CR := fun ε h0 h1 t ht => by
    refine (norm_add_le _ _).trans (add_le_add (hC₂ t ht) ?_)
    rw [norm_smul, Real.norm_of_nonneg h0.le]
    exact (mul_le_mul_of_nonneg_left (hR₃b ε h0 h1 t) h0.le).trans
      (mul_le_mul_of_nonneg_right h1 hCR)
  have hA₁ : Continuous fun t => fromBlocks (base s (-d)) 0 0 (0 : Matrix Y Y ℝ) +
      BlockAveraging.modN A ω t + B :=
    (continuous_const.add (BlockAveraging.continuous_modN A ω)).add continuous_const
  obtain ⟨ρ₀, K', hρ₀, hK', h⟩ := periodic_defective_multipliers hA₁ (by positivity) hε₁ hRc hRb
    (hsp.mpr he)
  refine ⟨ρ₀, K', hρ₀, hK', ?_⟩
  filter_upwards [h] with ε hε
  rw [fullR_split, ← hidx, ← hma]
  exact hε

/-- **Defective multipliers in physical coordinates, with the index of `E`.** For the variational
matrix `BlockAveraging.physJR A₀ᶜ A₀' A₁ (R₂ + εR₃) ω ε` (`Q A₀ᶜ P = diag(base(0, ω/2), A_s)`,
`P Q = I = Q P`, `T = 2π/ω`; the setting of `Noncritical.physicalR2_multiplier_count`) and an
eigenvalue `e ≠ −1` of `E = e^{TA_s}` of index `q` and algebraic multiplicity `m_a`: for all small
`ε > 0` exactly `m_a` multipliers lie in `B(e, ρ₀)`, each with `|μ − e|^q ≤ Kε`. -/
@[tmio T, powerlib_foundation] theorem physicalR2_defective_multipliers {Z : Type*} [Fintype Z]
    [DecidableEq Z] {ω : ℝ} (hω : 0 < ω) {P : Matrix Z (Fin 2 ⊕ Y) ℝ}
    {Q : Matrix (Fin 2 ⊕ Y) Z ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0c : Matrix Z Z ℝ}
    (As : Matrix Y Y ℝ) (hA0 : Q * A0c * P = fromBlocks (base 0 (ω / 2)) 0 0 As)
    (A0' : Matrix Z Z ℝ) (A1 : Matrix Z Z ℂ)
    {R₂ : ℝ → Matrix Z Z ℝ} {R₃ : ℝ → ℝ → Matrix Z Z ℝ} {ε₁ CR : ℝ}
    (hε₁ : 0 < ε₁) (hR₂ : Continuous R₂) (hR₃c : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (R₃ ε))
    (hR₃b : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖R₃ ε t‖ ≤ CR)
    {e : ℂ} (he : e ∈ spectrum ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)))
    (he1 : e ≠ -1) :
    ∃ ρ₀ K' : ℝ, 0 < ρ₀ ∧ 0 ≤ K' ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
        rootsIn ((Periodic.monodromy (BlockAveraging.physJR A0c A0' A1
          (fun ε t => R₂ t + ε • R₃ ε t) ω ε) (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)).charpoly
          (ball e ρ₀) =
          ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e ∧
        ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.physJR A0c A0' A1
          (fun ε t => R₂ t + ε • R₃ ε t) ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ)), ‖μ - e‖ ≤ ρ₀ →
          ‖μ - e‖ ^ (minpoly ℂ ((expS As (2 * Real.pi / ω)).map
            (algebraMap ℝ ℂ))).rootMultiplicity e ≤ K' * ε := by
  obtain ⟨hidx, hma, hsp⟩ := modal_eigen hω.ne' hPQ hQP As hA0 he1
  have hCR : 0 ≤ CR := (norm_nonneg _).trans (hR₃b ε₁ hε₁ le_rfl 0)
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (0 : ℝ))
    (b := 2 * Real.pi / ω)).exists_bound_of_continuousOn hR₂.continuousOn
  have hRc : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous ((fun ε t => R₂ t + ε • R₃ ε t) ε) :=
    fun ε h0 h1 => hR₂.add ((hR₃c ε h0 h1).const_smul ε)
  have hRb : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t ∈ Icc 0 (2 * Real.pi / ω),
      ‖(fun ε t => R₂ t + ε • R₃ ε t) ε t‖ ≤ C₂ + ε₁ * CR := fun ε h0 h1 t ht => by
    refine (norm_add_le _ _).trans (add_le_add (hC₂ t ht) ?_)
    rw [norm_smul, Real.norm_of_nonneg h0.le]
    exact (mul_le_mul_of_nonneg_left (hR₃b ε h0 h1 t) h0.le).trans
      (mul_le_mul_of_nonneg_right h1 hCR)
  have hA₁ : Continuous fun t => A0' + BlockAveraging.modX A1 ω t := by
    refine continuous_const.add (continuous_pi fun i => continuous_pi fun j => ?_)
    simp only [BlockAveraging.modX]
    fun_prop
  obtain ⟨ρ₀, K', hρ₀, hK', h⟩ := periodic_defective_multipliers hA₁ (by positivity) hε₁ hRc hRb
    (hsp.mpr he)
  refine ⟨ρ₀, K', hρ₀, hK', ?_⟩
  filter_upwards [h] with ε hε
  rw [← hidx, ← hma]
  exact hε

set_option maxHeartbeats 1000000 in
/-- **Defective multipliers along the forced orbit in modal coordinates, with the index of `E`.**
Under the hypotheses of `orbit_second_monodromy_first_order` and real modal coordinates of `A`
(`Q A P = diag(base(0, ω/2), A_s)`, `T = 2π/ω`; the setting of
`Noncritical.orbit_multiplier_count`),
for an eigenvalue `e ≠ −1` of `E = e^{TA_s}` of index `q` (in `E`) and algebraic multiplicity
`m_a`: for all small `ε > 0` the variational monodromy along every orbit with `‖y‖ ≤ cε` has
exactly `m_a` multipliers in `B(e, ρ₀)`, each with `|μ − e|^q ≤ Kε`. -/
@[tmio T, powerlib_foundation] theorem orbit_modal_defective_multipliers
    {A Minv : Matrix X X ℝ} {T : ℝ}
    (hT : 0 < T) (hL : Minv * (1 - expS A T) = 1) (hR : (1 - expS A T) * Minv = 1)
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {y₁ : ℝ → X → ℝ} (h₁p : ∀ t, y₁ (t + T) = y₁ t)
    (h₁d : ∀ t, HasDerivAt y₁ (A *ᵥ y₁ t + b t) t)
    {h₂ : ℝ → X → ℝ} (h₂c : Continuous h₂) (h₂p : ∀ t, h₂ (t + T) = h₂ t) {K₂ : ℝ}
    (hN₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t, ‖N ε t (ε • y₁ t) - ε ^ 2 • h₂ t‖ ≤ K₂ * ε ^ 3)
    {y₂ : ℝ → X → ℝ} (h₂yp : ∀ t, y₂ (t + T) = y₂ t)
    (h₂d : ∀ t, HasDerivAt y₂ (A *ᵥ y₂ t + h₂ t) t)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ} {KJ KD : ℝ}
    (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD) (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y y', ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ →
      ‖Jf ε t y - Jf ε t y' - Dx (y - y')‖ ≤ KJ * (‖y‖ + ‖y'‖ + ε) * ‖y - y'‖)
    {A₁ B₂ : ℝ → Matrix X X ℝ} (hA₁ : Continuous A₁) (hB₂ : Continuous B₂)
    (hJ₂ : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t,
      ‖Jf ε t (ε • y₁ t) - A - ε • A₁ t - ε ^ 2 • B₂ t‖ ≤ KJ * ε ^ 3)
    {ω : ℝ} (hω : 0 < ω) (hTω : T = 2 * Real.pi / ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (As : Matrix Y Y ℝ)
    (hA0 : Q * A * P = fromBlocks (base 0 (ω / 2)) 0 0 As)
    {e : ℂ} (he : e ∈ spectrum ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)))
    (he1 : e ≠ -1) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
      ∃ ρ₀ K' : ℝ, 0 < ρ₀ ∧ 0 ≤ K' ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
        (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
        rootsIn ((Periodic.monodromy (fun t => Jf ε t (y t)) T 0).map
          (algebraMap ℝ ℂ)).charpoly
          (ball e ρ₀) =
          ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e ∧
        ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => Jf ε t (y t)) T 0).map
          (algebraMap ℝ ℂ)), ‖μ - e‖ ≤ ρ₀ →
          ‖μ - e‖ ^ (minpoly ℂ ((expS As (2 * Real.pi / ω)).map
            (algebraMap ℝ ℂ))).rootMultiplicity e ≤ K' * ε := by
  subst hTω
  obtain ⟨hidx, hma, hsp⟩ := modal_eigen hω.ne' hPQ hQP As hA0 he1
  obtain ⟨c, hc, hex, ρ₀, K', hρ₀, hK', h⟩ := orbit_second_defective_multipliers hT hL hR hb hbp
    hK hρ hε0 hNc hNp hN0 hNL h₁p h₁d h₂c h₂p hN₂ h₂yp h₂d hKJ hKD hDx hJc hJL hA₁ hB₂ hJ₂
    (hsp.mpr he)
  refine ⟨c, hc, hex, ρ₀, K', hρ₀, hK', ?_⟩
  rw [← hidx, ← hma]
  exact h

set_option maxHeartbeats 4000000 in
/-- **Defective multipliers of the forced orbit of a `C³` field in modal coordinates, with the
index of `E`.** Under the hypotheses of `smooth_orbit_defective_multipliers` with real modal
coordinates of `∂ₓF(q₀)` (pair `±jω/2`, stable block `A_s`, `ρ(e^{TA_s}) < 1`, which gives
`(I − e^{TA})⁻¹`, `ForcedOrbit.exists_minv_of_modal`), for an eigenvalue `e ≠ −1` of
`E = e^{TA_s}` of index `q` and algebraic multiplicity `m_a`: for all small `ε > 0` the variational
monodromy along every orbit with `‖y‖ ≤ cε` has exactly `m_a` multipliers in `B(e, ρ₀)`, each with
`|μ − e|^q ≤ Kε`. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_modal_defective_multipliers
    {F : (X → ℝ) × ℝ → X → ℝ} {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0)
    {Vh ω : ℝ} (hω : 0 < ω) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (ForcedOrbit.matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ) {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (As : Matrix Y Y ℝ)
    (hA0 : Q * ForcedOrbit.matX F q0 * P = fromBlocks (base 0 (ω / 2)) 0 0 As)
    (hsr : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    {e : ℂ} (he : e ∈ spectrum ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)))
    (he1 : e ≠ -1) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / ω) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧ ∀ t, HasDerivAt y
          (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y t)) t) ∧
      ∃ ρ₀ K' : ℝ, 0 < ρ₀ ∧ 0 ≤ K' ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / ω) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
        (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (ω * t))) +
          ε • (A0' *ᵥ y t)) t) →
        rootsIn ((Periodic.monodromy (fun t => ForcedOrbit.smJ F q0 Vh ω A0' ε t (y t))
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)).charpoly
          (ball e ρ₀) =
          ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e ∧
        ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fun t => ForcedOrbit.smJ F q0 Vh ω A0' ε t (y t))
          (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ)), ‖μ - e‖ ≤ ρ₀ →
          ‖μ - e‖ ^ (minpoly ℂ ((expS As (2 * Real.pi / ω)).map
            (algebraMap ℝ ℂ))).rootMultiplicity e ≤ K' * ε := by
  obtain ⟨hidx, hma, hsp⟩ := modal_eigen hω.ne' hPQ hQP As hA0 he1
  obtain ⟨Minv, hL, hR⟩ := ForcedOrbit.exists_minv_of_modal hω hPQ hQP As hA0 hsr
  obtain ⟨c, hc, hex, ρ₀, K', hρ₀, hK', h⟩ := smooth_orbit_defective_multipliers hF hF0 hω hz A0'
    hL hR (hsp.mpr he)
  refine ⟨c, hc, hex, ρ₀, K', hρ₀, hK', ?_⟩
  rw [← hidx, ← hma]
  exact h

end Modal

end powerlib.ParametricResonance.MultiplierRates
