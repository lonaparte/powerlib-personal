import theorem.ParametricResonance.NoncriticalMultipliers
import theorem.LinearAlgebra.ResolventGrowth

/-! # Defective multipliers of block monodromies (rate `ε^{1/q}`); the second-order frame

`theorem/ParametricResonance/NoncriticalMultipliers.lean` counts every multiplier of a block
monodromy `Φ = diag(−I₂, E) + O(ε)` and locates the simple and semisimple ones to first order; for
a defective eigenvalue of `E` it pointed to `Defective.eigenvalues_of_resolvent_growth`, whose
resolvent hypothesis is discharged in `theorem/LinearAlgebra/ResolventGrowth.lean`. This file
instantiates it for the block monodromies.

Let `e ≠ −1` be an eigenvalue of the complexified `E` of index `q` (root multiplicity in the minimal
polynomial `(X − e)^q p`, `p(e) ≠ 0`) and algebraic multiplicity `m_a`. Then
`(X + 1)(X − e)^q p` annihilates `M₀ = diag(−I₂, E)` (`aeval` of a block-diagonal matrix is
block-diagonal), so `Resolvent.eigenvalues_of_aeval` applies to `M₀` with the exponent `q` of `E`:
there are `ρ₀ > 0`, `K ≥ 0` such that for all small `ε > 0` every real block matrix `Φ` with
`‖Φ − M₀‖ ≤ cε` has exactly `m_a` multipliers in `B(e, ρ₀)`, each with `|μ − e|^q ≤ Kε`
(`defective_multipliers_of_near`): the multipliers born from `e` lie within `(Kε)^{1/q}` of `e`,
and by `Resolvent.exists_perturbation_of_index` no better exponent holds for all perturbations.

Levels (the settings of `NoncriticalMultipliers`, no boundary or stability condition):
* block `[[P, Q], [R, S]]`, `P = −I + O(ε)`, `Q, R = O(ε)`, `S = E + O(ε)`:
  `block_defective_multipliers`;
* frame `diag(−I, E) Φ_z(T)`, `ż = εF(t) z`: `frame_defective_multipliers`;
* the `n`-state cores `BlockAveraging.fullN`, `fullB` (`E = e^{TA_s}`):
  `averagingN_defective_multipliers`, `averagingB_defective_multipliers`;
* frames with second-order data `ż = (εF + ε²G + ε³H_ε) z` (the frame behind the forced-orbit
  levels): `frame_second_defective_multipliers`.

For the second-order frame the simple and semisimple rates of `Noncritical.frame_simple_multiplier`
hold unchanged: `Φ = M₀ + ε M₀ ∫₀ᵀ F + O(ε²)` (`‖Φ_z(T) − I − ∫₀ᵀ(εF + ε²G + ε³H_ε)‖ = O(ε²)` and
`‖∫₀ᵀ(ε²G + ε³H_ε)‖ ≤ ε²(M_G + M_H)T`), so a simple eigenvalue `e ≠ −1` of `E` gives one multiplier
at `e + ε l E (∫₀ᵀ F)₂₂ r + O(ε²)` (`frame_second_simple_multiplier`) and a semisimple one its
multipliers by `W E (∫₀ᵀ F)₂₂ V` (`frame_second_semisimple_multipliers`); `G` and `H_ε` do not
enter the first-order coefficient. These are not instances of `frame_simple_multiplier`, whose
frame is `ż = εF(t) z`.
The forced-orbit levels in physical coordinates (`e^{TA}` with the index of `e` in `e^{TA}`) are
in `theorem/ParametricResonance/ForcedOrbitMultiplierRates.lean`.

Scope.
* Generic: real block matrices on `Fin 2 ⊕ Y` with the operator `L∞` norm; the complexified
  monodromy; roots counted with multiplicity (`SpectralCount.rootsIn`); the index of `e` in
  `minpoly ℂ E`; statements for all sufficiently small `ε > 0`.
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/NoncriticalMultipliers.lean` (Scope: "the
rate `O(ε^{1/q})` … is not instantiated for block monodromies"); `Resolvent.eigenvalues_of_aeval`;
Mathlib `Matrix.fromBlocks_diagonal_pow`; `Averaging.norm_transition_sub_one_le`,
`Averaging.norm_transition_sub_integral_le`, `Noncritical.simple_multiplier_of_near`,
`Noncritical.semisimple_multipliers_of_near`,
`BlockAveraging.transition_fullN`, `transition_fullB`.

Results.
* `defective_multipliers_of_near` — count `m_a(e)` and `|μ − e|^q ≤ Kε` near `diag(−I₂, E)`.
* `block_defective_multipliers`, `frame_defective_multipliers`,
  `averagingN_defective_multipliers`, `averagingB_defective_multipliers`,
  `frame_second_defective_multipliers`.
* `frame_second_simple_multiplier`, `frame_second_semisimple_multipliers`.

Corrections.
None: an extension (the defective rate instantiated; the first-order rates of the second-order
frame).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.Noncritical

open Matrix Complex Set Filter Topology Polynomial Metric
open scoped Matrix.Norms.Operator
open LinearAlgebra.SpectralCount (rootsIn)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## Perturbations of `diag(−I, E)` at a defective eigenvalue -/

section Generic

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem frame0_map (E : Matrix Y Y ℝ) :
    (fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E).map (algebraMap ℝ ℂ) =
      fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (E.map (algebraMap ℝ ℂ)) := by
  rw [Matrix.fromBlocks_map]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply]
  split_ifs <;> simp

@[tmio T, powerlib_foundation] private theorem aeval_fromBlocks_diag {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m m ℂ) (D : Matrix n n ℂ)
    (f : ℂ[X]) : aeval (fromBlocks A 0 0 D) f = fromBlocks (aeval A f) 0 0 (aeval D f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, fromBlocks_add]; simp only [add_zero]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      ← Algebra.smul_def, fromBlocks_diagonal_pow, fromBlocks_smul]
    simp only [smul_zero]

@[tmio T, powerlib_foundation] private theorem frame0_rootMultiplicity (E : Matrix Y Y ℝ)
    {e : ℂ} (he : e ≠ -1) :
    (((fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E).map
      (algebraMap ℝ ℂ)).charpoly).rootMultiplicity e =
        (E.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e := by
  have hne : ¬ (-1 : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot e := by
    intro h
    have h1 := LinearAlgebra.SpectralCount.norm_sub_le_of_isRoot_charpoly h (-1)
    rw [neg_one_smul, sub_self, norm_zero] at h1
    exact he (by rw [← sub_eq_zero, ← norm_le_zero_iff, sub_neg_eq_add]; simpa using h1)
  rw [frame0_map, Matrix.charpoly_fromBlocks_zero₁₂, rootMultiplicity_mul
    ((Matrix.charpoly_monic _).mul (Matrix.charpoly_monic _)).ne_zero,
    rootMultiplicity_eq_zero hne, zero_add]

/-- **Defective multipliers near `diag(−I₂, E)`.** Let `e ≠ −1` be an eigenvalue of the
complexified `E` of index `q` (`minpoly`) and algebraic multiplicity `m_a`. For every `c` there are
`ρ₀ > 0`, `K ≥ 0` such that for all small `ε > 0` every real block matrix `Φ` with
`‖Φ − diag(−I₂, E)‖ ≤ cε` has exactly `m_a` eigenvalues in `B(e, ρ₀)` (with multiplicity), each
eigenvalue `μ` with `|μ − e| ≤ ρ₀` satisfying `|μ − e|^q ≤ Kε` (`Resolvent.eigenvalues_of_aeval`
with the annihilator `(X + 1) minpoly(E)` of `diag(−I₂, E)`). -/
@[tmio T, powerlib_foundation] theorem defective_multipliers_of_near (E : Matrix Y Y ℝ) {e : ℂ}
    (he : e ∈ spectrum ℂ (E.map (algebraMap ℝ ℂ))) (he1 : e ≠ -1) (c : ℝ) :
    ∃ ρ₀ K : ℝ, 0 < ρ₀ ∧ 0 ≤ K ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      ∀ Φ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ,
      ‖Φ - fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ ≤ c * ε →
      rootsIn (Φ.map (algebraMap ℝ ℂ)).charpoly (ball e ρ₀) =
          (E.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e ∧
        ∀ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), ‖μ - e‖ ≤ ρ₀ →
          ‖μ - e‖ ^ (minpoly ℂ (E.map (algebraMap ℝ ℂ))).rootMultiplicity e ≤ K * ε := by
  set Ec := E.map (algebraMap ℝ ℂ) with hEc
  set q := (minpoly ℂ Ec).rootMultiplicity e with hqdef
  set M₀ := fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E with hM₀
  have hq : 0 < q := (LinearAlgebra.Resolvent.index_pos_iff Ec e).mpr he
  obtain ⟨p, hp, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly ℂ Ec)
    (minpoly.ne_zero_of_finite ℂ Ec) e
  rw [← hqdef] at hp
  have hpe : p.eval e ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)
  have hann : aeval (M₀.map (algebraMap ℝ ℂ)) ((X - C e) ^ q * ((X - C (-1)) * p)) = 0 := by
    have hf : (X - C e) ^ q * ((X - C (-1)) * p) = (X - C (-1)) * minpoly ℂ Ec := by
      rw [hp]; ring
    rw [hM₀, frame0_map, hf, aeval_fromBlocks_diag, map_mul, map_mul, minpoly.aeval, mul_zero,
      map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, neg_one_smul, sub_self,
      zero_mul, fromBlocks_zero]
  have hp' : ((X - C (-1)) * p).eval e ≠ 0 := by
    rw [eval_mul, eval_sub, eval_X, eval_C, sub_neg_eq_add]
    exact mul_ne_zero (fun h => he1 (eq_neg_of_add_eq_zero_left h)) hpe
  obtain ⟨ρ₀, Cr, hρ₀, hCr, hmain⟩ := LinearAlgebra.Resolvent.eigenvalues_of_aeval hq hann hp'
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
  refine ⟨?_, fun μ hμ hμρ => ?_⟩
  · rw [hcount, hM₀, frame0_rootMultiplicity E he1]
  · calc ‖μ - e‖ ^ q ≤ Cr * ‖Φ.map (algebraMap ℝ ℂ) - M₀.map (algebraMap ℝ ℂ)‖ := hbound μ hμ hμρ
      _ ≤ Cr * (|c| * ε) := mul_le_mul_of_nonneg_left hnorm hCr
      _ = Cr * |c| * ε := by ring

end Generic

/-! ## The block level -/

section Block

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem block_sub_frame0' (P : Matrix (Fin 2) (Fin 2) ℝ)
    (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ) (S E : Matrix Y Y ℝ) :
    fromBlocks P Q R S - fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E =
      fromBlocks (P + 1) Q R (S - E) := by
  ext (i | i) (j | j) <;> simp [sub_eq_add_neg]

/-- **Defective multipliers of a block monodromy.** For `Φ = [[P, Q], [R, S]]` with
`P = −(I + εT M + ε² N) + O(ε³)`, `Q = εQ₁ + O(ε²)`, `R = εR₁ + O(ε²)`, `S = E + O(ε)` (constant
`C`) and an eigenvalue `e ≠ −1` of the complexified `E` of index `q`, algebraic multiplicity
`m_a`: there are `ρ₀ > 0`, `K ≥ 0` such that for all small `ε > 0` exactly `m_a` multipliers lie in
`B(e, ρ₀)`, each with `|μ − e|^q ≤ Kε`. -/
@[tmio T, powerlib_foundation] theorem block_defective_multipliers {T : ℝ}
    {M N : Matrix (Fin 2) (Fin 2) ℝ} {Q₁ : Matrix (Fin 2) Y ℝ} {R₁ : Matrix Y (Fin 2) ℝ}
    {E : Matrix Y Y ℝ} {C : ℝ} (hC : 0 ≤ C) {e : ℂ}
    (he : e ∈ spectrum ℂ (E.map (algebraMap ℝ ℂ))) (he1 : e ≠ -1) :
    ∃ ρ₀ K : ℝ, 0 < ρ₀ ∧ 0 ≤ K ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0, ∀ (P : Matrix (Fin 2) (Fin 2) ℝ)
      (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • M + ε ^ 2 • N‖ ≤ C * ε ^ 3 → ‖Q - ε • Q₁‖ ≤ C * ε ^ 2 →
      ‖R - ε • R₁‖ ≤ C * ε ^ 2 → ‖S - E‖ ≤ C * ε →
      rootsIn ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)).charpoly (ball e ρ₀) =
          (E.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e ∧
        ∀ μ ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)), ‖μ - e‖ ≤ ρ₀ →
          ‖μ - e‖ ^ (minpoly ℂ (E.map (algebraMap ℝ ℂ))).rootMultiplicity e ≤ K * ε := by
  set c := (C + |T| * ‖M‖ + ‖N‖) + (‖Q₁‖ + C) + (‖R₁‖ + C) + C with hc
  obtain ⟨ρ₀, K, hρ₀, hK, h⟩ := defective_multipliers_of_near E he he1 c
  refine ⟨ρ₀, K, hρ₀, hK, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT one_pos] with ε hε ⟨hε0, hε1⟩
  intro P Q R S hP hQ hR hS
  refine hε _ ?_
  rw [block_sub_frame0']
  refine (norm_fromBlocks_le _ _ _ _).trans ?_
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hε3 : ε ^ 3 ≤ ε := by nlinarith
  have hP1 : ‖P + 1‖ ≤ (C + |T| * ‖M‖ + ‖N‖) * ε := by
    have e : P + 1 = (P + 1 + (ε * T) • M + ε ^ 2 • N) - (ε * T) • M - ε ^ 2 • N := by abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hP le_rfl))
      le_rfl) |>.trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_mul,
      abs_of_pos hε0]
    nlinarith [norm_nonneg M, norm_nonneg N, abs_nonneg T, mul_le_mul_of_nonneg_left hε3 hC,
      mul_le_mul_of_nonneg_left hε2 (norm_nonneg N)]
  have hQ1 : ‖Q‖ ≤ (‖Q₁‖ + C) * ε := by
    have e : Q = (Q - ε • Q₁) + ε • Q₁ := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hε0.le]
    nlinarith [mul_le_mul_of_nonneg_left hε2 hC]
  have hR1 : ‖R‖ ≤ (‖R₁‖ + C) * ε := by
    have e : R = (R - ε • R₁) + ε • R₁ := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hε0.le]
    nlinarith [mul_le_mul_of_nonneg_left hε2 hC]
  rw [hc]
  nlinarith

end Block

/-! ## Frame monodromies and the `n`-state cores -/

section Frame

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem frame_form' (E : Matrix Y Y ℝ)
    (Φ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    fromBlocks (-Φ.toBlocks₁₁) (-Φ.toBlocks₁₂) (E * Φ.toBlocks₂₁) (E * Φ.toBlocks₂₂) =
      fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E * Φ := by
  conv_rhs => rw [← fromBlocks_toBlocks Φ]
  rw [fromBlocks_multiply]
  simp

/-- The frame form is within `‖diag(−I, E)‖ ‖Φ_z − I‖` of `diag(−I, E)`, and
`‖Φ_z(T) − I‖ ≤ L T ‖I‖ e^{LT}` for `ż = A(t) z`, `‖A‖ ≤ L`. -/
@[tmio T, powerlib_foundation] private theorem frame_near (E : Matrix Y Y ℝ)
    {A : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} (hA : Continuous A) {L T : ℝ} (hL : 0 ≤ L)
    (hT : 0 ≤ T) (hAb : ∀ t, ‖A t‖ ≤ L) :
    ‖fromBlocks (-(Periodic.monodromy A T 0).toBlocks₁₁) (-(Periodic.monodromy A T 0).toBlocks₁₂)
        (E * (Periodic.monodromy A T 0).toBlocks₂₁) (E * (Periodic.monodromy A T 0).toBlocks₂₂) -
      fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ ≤
        ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ *
          (L * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (L * T))) := by
  rw [frame_form', show fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E *
    Periodic.monodromy A T 0 - fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E =
      fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E * (Periodic.monodromy A T 0 - 1) by
    rw [Matrix.mul_sub, Matrix.mul_one]]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Periodic.monodromy, zero_add]
  exact Averaging.norm_transition_sub_one_le hA hAb hL hT

/-- **Defective frame multipliers.** Let the monodromy of `X ε` be `diag(−I, E) Φ_z(T)`, `Φ_z` the
transition matrix of `ż = εF(t) z` (`F` continuous, `‖F‖ ≤ M_F`, `T ≥ 0`, `0 < ε ≤ 1`), and
`e ≠ −1` an eigenvalue of the complexified `E` of index `q`, algebraic multiplicity `m_a`. There
are `ρ₀ > 0`, `K ≥ 0` such that for all small `ε > 0` exactly `m_a` multipliers lie in
`B(e, ρ₀)`, each with `|μ − e|^q ≤ Kε`. -/
@[tmio T, powerlib_foundation] theorem frame_defective_multipliers
    {X : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hF : Continuous F) {MF : ℝ} (hM0 : 0 ≤ MF) (hM : ∀ t, ‖F t‖ ≤ MF)
    {E : Matrix Y Y ℝ}
    (hmono : ∀ ε, 0 < ε → ε ≤ 1 → Periodic.monodromy (X ε) T 0 =
      fromBlocks (-(Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₁₂)
        (E * (Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₂₁)
        (E * (Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₂₂))
    {e : ℂ} (he : e ∈ spectrum ℂ (E.map (algebraMap ℝ ℂ))) (he1 : e ≠ -1) :
    ∃ ρ₀ K : ℝ, 0 < ρ₀ ∧ 0 ≤ K ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      rootsIn ((Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ)).charpoly (ball e ρ₀) =
          (E.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e ∧
        ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ)), ‖μ - e‖ ≤ ρ₀ →
          ‖μ - e‖ ^ (minpoly ℂ (E.map (algebraMap ℝ ℂ))).rootMultiplicity e ≤ K * ε := by
  set c := ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ *
    (MF * (T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (MF * T)))) with hc
  obtain ⟨ρ₀, K, hρ₀, hK, h⟩ := defective_multipliers_of_near E he he1 c
  refine ⟨ρ₀, K, hρ₀, hK, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT one_pos] with ε hε ⟨hε0, hε1⟩
  refine hε _ ?_
  rw [hmono ε hε0 hε1.le]
  refine (frame_near E (A := fun t => ε • F t) (by fun_prop) (mul_nonneg hε0.le hM0) hT
    (fun t => by rw [norm_smul, Real.norm_of_nonneg hε0.le]
                 exact mul_le_mul_of_nonneg_left (hM t) hε0.le)).trans ?_
  have hexp : Real.exp (ε * MF * T) ≤ Real.exp (MF * T) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hM0 hT])
  calc ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ * (ε * MF * T *
        (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (ε * MF * T)))
      ≤ ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ * (ε * MF * T *
          (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (MF * T))) := by gcongr
    _ = c * ε := by rw [hc]; ring

open BlockAveraging (fullN fullB expS Psi)
open _root_.powerlib.ParametricResonance.NormalForm (rot)

@[tmio T, powerlib_foundation] private theorem psi_period' {ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) :
    Psi ω As (2 * Real.pi / ω) = fromBlocks (-1) 0 0 (expS As (2 * Real.pi / ω)) := by
  have h : ω * (2 * Real.pi / ω) / 2 = Real.pi := by field_simp
  rw [BlockAveraging.Psi, h]
  congr 1
  simp [rot]

/-- **Defective multipliers of the `n`-state 2:1 core.** For `BlockAveraging.fullN s d ω A_s A₁ ε`
(`ω > 0`, `T = 2π/ω`) and an eigenvalue `e ≠ −1` of `e^{TA_s}` of index `q`, algebraic
multiplicity `m_a`: for all small `ε > 0` exactly `m_a` multipliers lie in `B(e, ρ₀)`, each with
`|μ − e|^q ≤ Kε`. -/
@[tmio T, powerlib_foundation] theorem averagingN_defective_multipliers {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) {e : ℂ}
    (he : e ∈ spectrum ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ))) (he1 : e ≠ -1) :
    ∃ ρ₀ K : ℝ, 0 < ρ₀ ∧ 0 ≤ K ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      rootsIn ((Periodic.monodromy (fullN s d ω As A ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ)).charpoly (ball e ρ₀) =
          ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e ∧
        ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fullN s d ω As A ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ)), ‖μ - e‖ ≤ ρ₀ →
          ‖μ - e‖ ^ (minpoly ℂ ((expS As (2 * Real.pi / ω)).map
            (algebraMap ℝ ℂ))).rootMultiplicity e ≤ K * ε := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨MF, hM0, hM⟩ := BlockAveraging.exists_bound_Fzc s d ω hT.le As A
  exact frame_defective_multipliers (X := fullN s d ω As A) hT.le
    (BlockAveraging.continuous_Fzc s d ω _ As A) hM0 hM (fun ε _ _ => by
      rw [Periodic.monodromy, zero_add, BlockAveraging.transition_fullN s d ω hT.le As A ε,
        psi_period' hω, ← frame_form', Periodic.monodromy, zero_add]) he he1

/-- **Defective multipliers of the `n`-state core with a first-order shift.** The same for
`BlockAveraging.fullB s d ω A_s A₁ B ε`. -/
@[tmio T, powerlib_foundation] theorem averagingB_defective_multipliers {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {e : ℂ}
    (he : e ∈ spectrum ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ))) (he1 : e ≠ -1) :
    ∃ ρ₀ K : ℝ, 0 < ρ₀ ∧ 0 ≤ K ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      rootsIn ((Periodic.monodromy (fullB s d ω As A B ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ)).charpoly (ball e ρ₀) =
          ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e ∧
        ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (fullB s d ω As A B ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ)), ‖μ - e‖ ≤ ρ₀ →
          ‖μ - e‖ ^ (minpoly ℂ ((expS As (2 * Real.pi / ω)).map
            (algebraMap ℝ ℂ))).rootMultiplicity e ≤ K * ε := by
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨MF, hM0, hM⟩ := BlockAveraging.exists_bound_FzcB s d ω hT.le As A B
  exact frame_defective_multipliers (X := fullB s d ω As A B) hT.le
    (BlockAveraging.continuous_FzcB s d ω _ As A B) hM0 hM (fun ε _ _ => by
      rw [Periodic.monodromy, zero_add, BlockAveraging.transition_fullB s d ω hT.le As A B ε,
        psi_period' hω, ← frame_form', Periodic.monodromy, zero_add]) he he1

/-- **Defective frame multipliers with second-order data.** The monodromy of `X ε` is
`diag(−I, E) Φ_z(T)`, `Φ_z` the transition matrix of `ż = (εF + ε²G + ε³H_ε) z` (continuous,
bounded by `M_F`, `M_G`, `M_H` for `0 < ε ≤ ε₁`), the frame of
`frame_second_multiplier_count`. For an eigenvalue `e ≠ −1` of the complexified `E` of index `q`,
algebraic multiplicity `m_a`: for all small `ε > 0` exactly `m_a` multipliers lie in `B(e, ρ₀)`,
each with `|μ − e|^q ≤ Kε`. -/
@[tmio T, powerlib_foundation] theorem frame_second_defective_multipliers
    {X : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {F G : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {H : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {T ε₁ MF MG MH : ℝ} (hT : 0 ≤ T) (hε₁ : 0 < ε₁) (hF : Continuous F) (hG : Continuous G)
    (hH : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (H ε)) (hMF0 : 0 ≤ MF) (hMG0 : 0 ≤ MG)
    (hMH0 : 0 ≤ MH) (hMF : ∀ t, ‖F t‖ ≤ MF) (hMG : ∀ t, ‖G t‖ ≤ MG)
    (hMH : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖H ε t‖ ≤ MH) {E : Matrix Y Y ℝ}
    (hmono : ∀ ε, 0 < ε → ε ≤ ε₁ → Periodic.monodromy (X ε) T 0 =
      fromBlocks
        (-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₁₂)
        (E * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₂₁)
        (E * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₂₂))
    {e : ℂ} (he : e ∈ spectrum ℂ (E.map (algebraMap ℝ ℂ))) (he1 : e ≠ -1) :
    ∃ ρ₀ K : ℝ, 0 < ρ₀ ∧ 0 ≤ K ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      rootsIn ((Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ)).charpoly (ball e ρ₀) =
          (E.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e ∧
        ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ)), ‖μ - e‖ ≤ ρ₀ →
          ‖μ - e‖ ^ (minpoly ℂ (E.map (algebraMap ℝ ℂ))).rootMultiplicity e ≤ K * ε := by
  set L := MF + MG + MH with hL
  have hL0 : 0 ≤ L := by positivity
  set c := ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ *
    (L * (T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (L * T)))) with hc
  obtain ⟨ρ₀, K, hρ₀, hK, h⟩ := defective_multipliers_of_near E he he1 c
  refine ⟨ρ₀, K, hρ₀, hK, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT (lt_min hε₁ one_pos)] with ε hε ⟨hε0, hεm⟩
  have hεe : ε ≤ ε₁ := hεm.le.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := hεm.le.trans (min_le_right _ _)
  refine hε _ ?_
  rw [hmono ε hε0 hεe]
  have hHc := hH ε hε0 hεe
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hε3 : ε ^ 3 ≤ ε := by nlinarith
  have hAb : ∀ t, ‖ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t‖ ≤ ε * L := fun t => by
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hε0.le,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hL]
    nlinarith [hMF t, hMG t, hMH ε hε0 hεe t, norm_nonneg (F t), norm_nonneg (G t),
      norm_nonneg (H ε t), mul_le_mul_of_nonneg_right hε2 hMG0,
      mul_le_mul_of_nonneg_right hε3 hMH0]
  refine (frame_near E (A := fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) (by fun_prop)
    (mul_nonneg hε0.le hL0) hT hAb).trans ?_
  have hexp : Real.exp (ε * L * T) ≤ Real.exp (L * T) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hL0 hT])
  calc ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ * (ε * L * T *
        (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (ε * L * T)))
      ≤ ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ * (ε * L * T *
          (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (L * T))) := by gcongr
    _ = c * ε := by rw [hc]; ring

/-- The second-order frame to first order: for `0 < ε ≤ min(ε₁, 1)`,
`‖Φ(ε) − M₀ − ε M₀ ∫₀ᵀ F‖ ≤ cε²`, `M₀ = diag(−I, E)`. -/
@[tmio T, powerlib_foundation] private theorem frame_second_expansion
    {X : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {F G : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {H : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {T ε₁ MF MG MH : ℝ} (hT : 0 ≤ T) (_hε₁ : 0 < ε₁) (hF : Continuous F) (hG : Continuous G)
    (hH : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (H ε)) (hMF0 : 0 ≤ MF) (hMG0 : 0 ≤ MG)
    (hMH0 : 0 ≤ MH) (hMF : ∀ t, ‖F t‖ ≤ MF) (hMG : ∀ t, ‖G t‖ ≤ MG)
    (hMH : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖H ε t‖ ≤ MH) {E : Matrix Y Y ℝ}
    (hmono : ∀ ε, 0 < ε → ε ≤ ε₁ → Periodic.monodromy (X ε) T 0 =
      fromBlocks
        (-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₁₂)
        (E * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₂₁)
        (E * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₂₂))
    : ∀ ε, 0 < ε → ε ≤ ε₁ → ε ≤ 1 →
      ‖Periodic.monodromy (X ε) T 0 - fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E -
        ε • (fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E * ∫ t in (0 : ℝ)..T, F t)‖ ≤
        ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ *
          (((MF + MG + MH) * T) ^ 2 * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ *
            Real.exp ((MF + MG + MH) * T)) + (MG + MH) * T) * ε ^ 2 := by
  intro ε hε0 hεe hε1
  set M₀ := fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E with hM₀
  set L := MF + MG + MH with hL
  have hL0 : 0 ≤ L := by positivity
  have hHc := hH ε hε0 hεe
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hε3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hε3' : ε ^ 3 ≤ ε := hε3.trans hε2
  have hAb : ∀ t, ‖ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t‖ ≤ ε * L := fun t => by
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hε0.le,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hL]
    nlinarith [hMF t, hMG t, hMH ε hε0 hεe t, norm_nonneg (F t), norm_nonneg (G t),
      norm_nonneg (H ε t), mul_le_mul_of_nonneg_right hε2 hMG0,
      mul_le_mul_of_nonneg_right hε3' hMH0]
  rw [hmono ε hε0 hεe, frame_form', ← hM₀]
  set Φ := Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0 with hΦ
  have hb := Averaging.norm_transition_sub_integral_le
    (A := fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) (by fun_prop) hAb
    (mul_nonneg hε0.le hL0) hT
  rw [← zero_add T, ← Periodic.monodromy, zero_add, ← hΦ] at hb
  have hint : ∫ t in (0 : ℝ)..T, (ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) =
      ε • (∫ t in (0 : ℝ)..T, F t) + (ε ^ 2 • (∫ t in (0 : ℝ)..T, G t) +
        ε ^ 3 • ∫ t in (0 : ℝ)..T, H ε t) := by
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_smul,
      intervalIntegral.integral_smul, intervalIntegral.integral_smul, add_assoc]
  have hGi : ‖∫ t in (0 : ℝ)..T, G t‖ ≤ MG * T := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (f := G) (C := MG) (fun t _ => hMG t)
    rwa [sub_zero, abs_of_nonneg hT] at h
  have hHi : ‖∫ t in (0 : ℝ)..T, H ε t‖ ≤ MH * T := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (f := H ε) (C := MH) (fun t _ => hMH ε hε0 hεe t)
    rwa [sub_zero, abs_of_nonneg hT] at h
  have e1 : M₀ * Φ - M₀ - ε • (M₀ * ∫ t in (0 : ℝ)..T, F t) =
      M₀ * ((Φ - 1 - ∫ t in (0 : ℝ)..T, (ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t)) +
        (ε ^ 2 • (∫ t in (0 : ℝ)..T, G t) + ε ^ 3 • ∫ t in (0 : ℝ)..T, H ε t)) := by
    rw [hint]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    abel
  rw [e1]
  refine (norm_mul_le _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hexp : Real.exp (ε * L * T) ≤ Real.exp (L * T) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hL0 hT])
  have hsmall : ‖ε ^ 2 • (∫ t in (0 : ℝ)..T, G t) + ε ^ 3 • ∫ t in (0 : ℝ)..T, H ε t‖ ≤
      (MG + MH) * T * ε ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hGi (sq_nonneg ε)
    have h2 := mul_le_mul_of_nonneg_left hHi (by positivity : (0 : ℝ) ≤ ε ^ 3)
    have h3 : ε ^ 3 * (MH * T) ≤ ε ^ 2 * (MH * T) :=
      mul_le_mul_of_nonneg_right hε3 (mul_nonneg hMH0 hT)
    nlinarith
  calc ‖(Φ - 1 - ∫ t in (0 : ℝ)..T, (ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t)) +
        (ε ^ 2 • (∫ t in (0 : ℝ)..T, G t) + ε ^ 3 • ∫ t in (0 : ℝ)..T, H ε t)‖
      ≤ ε * L * T * (ε * L * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ *
          Real.exp (ε * L * T))) + (MG + MH) * T * ε ^ 2 :=
        (norm_add_le _ _).trans (add_le_add hb hsmall)
    _ ≤ ε * L * T * (ε * L * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ *
          Real.exp (L * T))) + (MG + MH) * T * ε ^ 2 := by gcongr
    _ = ((L * T) ^ 2 * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (L * T)) +
          (MG + MH) * T) * ε ^ 2 := by ring

/-- **A simple multiplier of the second-order frame, to first order.** Under the hypotheses of
`frame_second_defective_multipliers`, for a simple eigenvalue `e ≠ −1` of the complexified `E`
(`E r = e r`, `l E = e l`, `l r = 1`) there are `ρ > 0` and `K` such that for all small `ε > 0`
exactly one multiplier lies in `B(e, ρ)`, within `Kε²` of `e + ε l E (∫₀ᵀ F)₂₂ r`: the
second-order terms `ε²G + ε³H_ε` do not enter the first-order coefficient
(`Noncritical.simple_multiplier_of_near` with `M₁ = diag(−I, E) ∫₀ᵀ F`). -/
@[tmio T, powerlib_foundation] theorem frame_second_simple_multiplier
    {X : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {F G : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {H : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {T ε₁ MF MG MH : ℝ} (hT : 0 ≤ T) (hε₁ : 0 < ε₁) (hF : Continuous F) (hG : Continuous G)
    (hH : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (H ε)) (hMF0 : 0 ≤ MF) (hMG0 : 0 ≤ MG)
    (hMH0 : 0 ≤ MH) (hMF : ∀ t, ‖F t‖ ≤ MF) (hMG : ∀ t, ‖G t‖ ≤ MG)
    (hMH : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖H ε t‖ ≤ MH) {E : Matrix Y Y ℝ}
    (hmono : ∀ ε, 0 < ε → ε ≤ ε₁ → Periodic.monodromy (X ε) T 0 =
      fromBlocks
        (-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₁₂)
        (E * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₂₁)
        (E * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₂₂))
    {e : ℂ} {r l : Y → ℂ} (hr : E.map (algebraMap ℝ ℂ) *ᵥ r = e • r)
    (hl : l ᵥ* E.map (algebraMap ℝ ℂ) = e • l) (hlr : l ⬝ᵥ r = 1)
    (hsimple : (E.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = 1) (he : e ≠ -1) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      rootsIn ((Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ)).charpoly (ball e ρ) = 1 ∧
      ∀ μ ∈ spectrum ℂ ((Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ)), μ ∈ ball e ρ →
        ‖μ - (e + (ε : ℂ) * (l ⬝ᵥ ((E * (∫ t in (0 : ℝ)..T, F t).toBlocks₂₂).map
          (algebraMap ℝ ℂ) *ᵥ r)))‖ ≤ K * ε ^ 2 := by
  have hexp := frame_second_expansion hT hε₁ hF hG hH hMF0 hMG0 hMH0 hMF hMG hMH hmono
  have hM₁b : (fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E *
      ∫ t in (0 : ℝ)..T, F t).toBlocks₂₂ = E * (∫ t in (0 : ℝ)..T, F t).toBlocks₂₂ := by
    rw [← frame_form', Matrix.toBlocks_fromBlocks₂₂]
  obtain ⟨ρ, K, hρ, h⟩ := simple_multiplier_of_near hr hl hlr hsimple he
    (fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E * ∫ t in (0 : ℝ)..T, F t)
    (C := ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ *
      (((MF + MG + MH) * T) ^ 2 * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ *
        Real.exp ((MF + MG + MH) * T)) + (MG + MH) * T)) (by positivity)
  refine ⟨ρ, K, hρ, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT (lt_min hε₁ one_pos)] with ε hε ⟨hε0, hεm⟩
  rw [← hM₁b]
  exact hε _ (hexp ε hε0 (hεm.le.trans (min_le_left _ _)) (hεm.le.trans (min_le_right _ _)))

/-- **Semisimple multipliers of the second-order frame, to first order.** Under the hypotheses of
`frame_second_defective_multipliers`, for a semisimple eigenvalue `e ≠ −1` of the complexified `E`
of multiplicity `m` (`E V = eV`, `W E = eW`, `W V = I`) and a circle `|ζ − ν| = ρ'` free of
eigenvalues of `W E (∫₀ᵀ F)₂₂ V`: for all small `ε > 0` the multipliers in `B(e + εν, ερ')` are as
many as the eigenvalues of `W E (∫₀ᵀ F)₂₂ V` in `B(ν, ρ')`. -/
@[tmio T, powerlib_foundation] theorem frame_second_semisimple_multipliers {m : Type*}
    [Fintype m] [DecidableEq m]
    {X : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {F G : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {H : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {T ε₁ MF MG MH : ℝ} (hT : 0 ≤ T) (hε₁ : 0 < ε₁) (hF : Continuous F) (hG : Continuous G)
    (hH : ∀ ε, 0 < ε → ε ≤ ε₁ → Continuous (H ε)) (hMF0 : 0 ≤ MF) (hMG0 : 0 ≤ MG)
    (hMH0 : 0 ≤ MH) (hMF : ∀ t, ‖F t‖ ≤ MF) (hMG : ∀ t, ‖G t‖ ≤ MG)
    (hMH : ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ t, ‖H ε t‖ ≤ MH) {E : Matrix Y Y ℝ}
    (hmono : ∀ ε, 0 < ε → ε ≤ ε₁ → Periodic.monodromy (X ε) T 0 =
      fromBlocks
        (-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₁₂)
        (E * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₂₁)
        (E * (Periodic.monodromy (fun t => ε • F t + ε ^ 2 • G t + ε ^ 3 • H ε t) T 0).toBlocks₂₂))
    {e : ℂ} {V : Matrix Y m ℂ} {W : Matrix m Y ℂ} (hEV : E.map (algebraMap ℝ ℂ) * V = e • V)
    (hWE : W * E.map (algebraMap ℝ ℂ) = e • W) (hWV : W * V = 1)
    (hmult : (E.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity e = Fintype.card m)
    (he : e ≠ -1) {ν : ℂ} {ρ' : ℝ} (hρ' : 0 < ρ')
    (hν : ∀ z ∈ sphere ν ρ', z ∉ spectrum ℂ (W * (E * (∫ t in (0 : ℝ)..T, F t).toBlocks₂₂).map
      (algebraMap ℝ ℂ) * V)) :
    ∀ᶠ (ε : ℝ) in 𝓝[>] 0,
      rootsIn ((Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ)).charpoly
        (ball (e + ε * ν) (ε * ρ')) =
      rootsIn (W * (E * (∫ t in (0 : ℝ)..T, F t).toBlocks₂₂).map (algebraMap ℝ ℂ) * V).charpoly
        (ball ν ρ') := by
  have hexp := frame_second_expansion hT hε₁ hF hG hH hMF0 hMG0 hMH0 hMF hMG hMH hmono
  have hM₁b : (fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E *
      ∫ t in (0 : ℝ)..T, F t).toBlocks₂₂ = E * (∫ t in (0 : ℝ)..T, F t).toBlocks₂₂ := by
    rw [← frame_form', Matrix.toBlocks_fromBlocks₂₂]
  have h := semisimple_multipliers_of_near hEV hWE hWV hmult he
    (fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E * ∫ t in (0 : ℝ)..T, F t)
    (C := ‖fromBlocks (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 E‖ *
      (((MF + MG + MH) * T) ^ 2 * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ *
        Real.exp ((MF + MG + MH) * T)) + (MG + MH) * T)) (by positivity) hρ'
    (by rw [hM₁b]; exact hν)
  filter_upwards [h, Ioo_mem_nhdsGT (lt_min hε₁ one_pos)] with ε hε ⟨hε0, hεm⟩
  rw [hε _ (hexp ε hε0 (hεm.le.trans (min_le_left _ _)) (hεm.le.trans (min_le_right _ _))), hM₁b]

end Frame

end powerlib.ParametricResonance.Noncritical
