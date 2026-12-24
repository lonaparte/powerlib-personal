import theorem.ParametricResonance.CoupledThirdExplicit

/-! # The graded harmonic recursion to fourth order in explicit form

`CoupledThirdExplicit.coeffs_three_explicit` writes `a₁, …, b₃` of a graded harmonic recursion
(`GradedHarmonic.GData`) as finite expressions in the grade matrices. This file continues to
`a₄`, `b₄`, the coefficients of `harmG G 3 = mixedDet(G₁, G₄) + mixedDet(G₂, G₃)`, when grade `0`
acts through the harmonics `|h| ≤ 1` (`K₀`, `K₊`, `K₋`), grade `1` through `|h| ≤ 2` (`L₀`,
`L_{±1}`, `L_{±2}`), grade `2` through `|h| ≤ 3` (`M₀`, `M_{±1}`, `M_{±2}`, `M_{±3}`), and grade
`3` enters through its action `n₀`, `n₋₁` on `c₀` at `m = ±1` (`coeffs_four`): with `e = e_p`
and `solve` the harmonic solve of `GData.base`,
* `c₁(m)` is supported on `m ∈ {3, 1, −1}` (`C₃`, `C₁`, `C₋₁` of `coeffs_three_explicit`);
* `c₂(m)` is supported on `m ∈ {5, 3, 1, −1, −3}`, with `c₂(5) = solve 5 (K₊c₁(3) + L₂e)` and
  `c₂(±1), c₂(3), c₂(−3)` as in `coeffs_three_explicit`;
* `c₃(m)` at `m = 3, 1, −1, −3` is the solve of the forcing of order `3` with the corrections
  `a_j c_{3−j}(m) + b_j c̄_{3−j}(−m)`;
* `a₄ = (K₀c₃(1) + K₊c₃(−1) + K₋c₃(3) + L₀c₂(1) + L₁c₂(−1) + L₋₁c₂(3) + L₂c₂(−3) + L₋₂c₂(5) +
  M₀c₁(1) + M₁c₁(−1) + M₋₁c₁(3) + n₀)_p` and
  `b₄ = (K₀c₃(−1) + K₊c₃(−3) + K₋c₃(1) + L₀c₂(−1) + L₁c₂(−3) + L₋₁c₂(1) + L₋₂c₂(3) +
  M₀c₁(−1) + M₋₁c₁(1) + M₋₂c₁(3) + n₋₁)_q`.
Every coefficient is stated through the values `G.cG n m`, `G.aG j`, `G.bG j` of lower order.

Scope.
* Generic graded data (`GradedHarmonic.GData Y`) with the stated harmonic supports of the grades
  `0`, `1`, `2`; grade `3` enters only through `n₀`, `n₋₁`.
* Generic mathematics; no model family.

Source: `CoupledThirdExplicit.coeffs_three_explicit`, `CoupledThirdExplicit.solve_one_add`,
`CoupledThirdExplicit.solve_neg_one_add`, `GradedHarmonic.GData.cG_succ`,
`CoupledKappaTruncation.rhsG_zero`, `CoupledSecondCoeffs.rhsG_one`,
`CoupledKappaTruncation.rhsG_two`, `CoupledSecondCoeffs.drive_two`,
`CoupledKappaTruncation.drive_three` (`theorem/ParametricResonance/GradedHarmonic.lean`).

Results.
* `coeffs_four` — `c₁`, `c₂`, `c₃` at the needed harmonics and `a₁, …, b₄` in explicit form.

Corrections.
None: an extension (explicit coefficients of `GradedHarmonic` to fourth order).

Family and connection conclusions.
None: algebra of the harmonic recursion of linear periodic systems.
-/

noncomputable section
namespace powerlib.ParametricResonance.CoupledFourthExplicit

open Matrix Complex Finset
open BlockThirdOrderClosedForm (HData c0 cj)
open GradedHarmonic
open CoupledSecondCoeffs (rhsG_one drive_two)
open CoupledKappaTruncation (rhsG_zero rhsG_two drive_three)
open CoupledThirdExplicit (solve_one_add solve_neg_one_add)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The coefficients of the graded recursion to fourth order in explicit form** (module
docstring): the harmonics of `c₁`, `c₂`, `c₃` that enter `a₄`, `b₄`, and `a₁, …, b₄`, each
through the values of lower order. -/
@[tmio T, powerlib_foundation] theorem coeffs_four (G : GData Y)
    (K0 Kp Km L0 L1 Lm1 L2 Lm2 M0 M1 Mm1 M2 Mm2 M3 Mm3 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (n0 nm1 : Fin 2 ⊕ Y → ℂ)
    (h0 : ∀ c m, G.linG 0 c m = K0 *ᵥ c m + Kp *ᵥ c (m - 2) + Km *ᵥ c (m + 2))
    (h1 : ∀ c m, G.linG 1 c m = L0 *ᵥ c m + L1 *ᵥ c (m - 2) + Lm1 *ᵥ c (m + 2) +
      L2 *ᵥ c (m - 4) + Lm2 *ᵥ c (m + 4))
    (h2 : ∀ c m, G.linG 2 c m = M0 *ᵥ c m + M1 *ᵥ c (m - 2) + Mm1 *ᵥ c (m + 2) +
      M2 *ᵥ c (m - 4) + Mm2 *ᵥ c (m + 4) + M3 *ᵥ c (m - 6) + Mm3 *ᵥ c (m + 6))
    (h3a : G.linG 3 c0 1 = n0) (h3b : G.linG 3 c0 (-1) = nm1) :
    let e : Fin 2 ⊕ Y → ℂ := Pi.single (Sum.inl 0) 1
    G.cG 1 3 = G.base.solve 3 (Kp *ᵥ e) ∧ G.cG 1 1 = G.base.solve 1 (K0 *ᵥ e) ∧
    G.cG 1 (-1) = G.base.solve (-1) (Km *ᵥ e) ∧
    G.aG 1 = (K0 *ᵥ e) (Sum.inl 0) ∧ G.bG 1 = (Km *ᵥ e) (Sum.inl 1) ∧
    G.cG 2 5 = G.base.solve 5 (Kp *ᵥ G.cG 1 3 + L2 *ᵥ e) ∧
    G.cG 2 3 = G.base.solve 3 (Kp *ᵥ G.cG 1 1 + K0 *ᵥ G.cG 1 3 + L1 *ᵥ e -
      G.aG 1 • G.cG 1 3) ∧
    G.cG 2 1 = G.base.solve 1 (Kp *ᵥ G.cG 1 (-1) + K0 *ᵥ G.cG 1 1 + Km *ᵥ G.cG 1 3 +
      L0 *ᵥ e - G.aG 1 • G.cG 1 1 - G.bG 1 • cj (G.cG 1 (-1))) ∧
    G.cG 2 (-1) = G.base.solve (-1) (K0 *ᵥ G.cG 1 (-1) + Km *ᵥ G.cG 1 1 + Lm1 *ᵥ e -
      G.aG 1 • G.cG 1 (-1) - G.bG 1 • cj (G.cG 1 1)) ∧
    G.cG 2 (-3) = G.base.solve (-3) (Km *ᵥ G.cG 1 (-1) + Lm2 *ᵥ e -
      G.bG 1 • cj (G.cG 1 3)) ∧
    G.aG 2 = (Kp *ᵥ G.cG 1 (-1) + K0 *ᵥ G.cG 1 1 + Km *ᵥ G.cG 1 3 + L0 *ᵥ e) (Sum.inl 0) ∧
    G.bG 2 = (K0 *ᵥ G.cG 1 (-1) + Km *ᵥ G.cG 1 1 + Lm1 *ᵥ e) (Sum.inl 1) ∧
    G.aG 3 = (Kp *ᵥ G.cG 2 (-1) + K0 *ᵥ G.cG 2 1 + Km *ᵥ G.cG 2 3 + L1 *ᵥ G.cG 1 (-1) +
      L0 *ᵥ G.cG 1 1 + Lm1 *ᵥ G.cG 1 3 + M0 *ᵥ e) (Sum.inl 0) ∧
    G.bG 3 = (Kp *ᵥ G.cG 2 (-3) + K0 *ᵥ G.cG 2 (-1) + Km *ᵥ G.cG 2 1 + L0 *ᵥ G.cG 1 (-1) +
      Lm1 *ᵥ G.cG 1 1 + Lm2 *ᵥ G.cG 1 3 + Mm1 *ᵥ e) (Sum.inl 1) ∧
    G.cG 3 3 = G.base.solve 3 (K0 *ᵥ G.cG 2 3 + Kp *ᵥ G.cG 2 1 + Km *ᵥ G.cG 2 5 +
      L0 *ᵥ G.cG 1 3 + L1 *ᵥ G.cG 1 1 + L2 *ᵥ G.cG 1 (-1) + M1 *ᵥ e - G.aG 1 • G.cG 2 3 -
      G.bG 1 • cj (G.cG 2 (-3)) - G.aG 2 • G.cG 1 3) ∧
    G.cG 3 1 = G.base.solve 1 (K0 *ᵥ G.cG 2 1 + Kp *ᵥ G.cG 2 (-1) + Km *ᵥ G.cG 2 3 +
      L0 *ᵥ G.cG 1 1 + L1 *ᵥ G.cG 1 (-1) + Lm1 *ᵥ G.cG 1 3 + M0 *ᵥ e - G.aG 1 • G.cG 2 1 -
      G.bG 1 • cj (G.cG 2 (-1)) - G.aG 2 • G.cG 1 1 - G.bG 2 • cj (G.cG 1 (-1))) ∧
    G.cG 3 (-1) = G.base.solve (-1) (K0 *ᵥ G.cG 2 (-1) + Kp *ᵥ G.cG 2 (-3) +
      Km *ᵥ G.cG 2 1 + L0 *ᵥ G.cG 1 (-1) + Lm1 *ᵥ G.cG 1 1 + Lm2 *ᵥ G.cG 1 3 + Mm1 *ᵥ e -
      G.aG 1 • G.cG 2 (-1) - G.bG 1 • cj (G.cG 2 1) - G.aG 2 • G.cG 1 (-1) -
      G.bG 2 • cj (G.cG 1 1)) ∧
    G.cG 3 (-3) = G.base.solve (-3) (K0 *ᵥ G.cG 2 (-3) + Km *ᵥ G.cG 2 (-1) +
      Lm1 *ᵥ G.cG 1 (-1) + Lm2 *ᵥ G.cG 1 1 + Mm2 *ᵥ e - G.aG 1 • G.cG 2 (-3) -
      G.bG 1 • cj (G.cG 2 3) - G.bG 2 • cj (G.cG 1 3)) ∧
    G.aG 4 = (K0 *ᵥ G.cG 3 1 + Kp *ᵥ G.cG 3 (-1) + Km *ᵥ G.cG 3 3 + L0 *ᵥ G.cG 2 1 +
      L1 *ᵥ G.cG 2 (-1) + Lm1 *ᵥ G.cG 2 3 + L2 *ᵥ G.cG 2 (-3) + Lm2 *ᵥ G.cG 2 5 +
      M0 *ᵥ G.cG 1 1 + M1 *ᵥ G.cG 1 (-1) + Mm1 *ᵥ G.cG 1 3 + n0) (Sum.inl 0) ∧
    G.bG 4 = (K0 *ᵥ G.cG 3 (-1) + Kp *ᵥ G.cG 3 (-3) + Km *ᵥ G.cG 3 1 + L0 *ᵥ G.cG 2 (-1) +
      L1 *ᵥ G.cG 2 (-3) + Lm1 *ᵥ G.cG 2 1 + Lm2 *ᵥ G.cG 2 3 + M0 *ᵥ G.cG 1 (-1) +
      Mm1 *ᵥ G.cG 1 1 + Mm2 *ᵥ G.cG 1 3 + nm1) (Sum.inl 1) := by
  intro e
  have c0' : ∀ m : ℤ, (c0 m : Fin 2 ⊕ Y → ℂ) = if m = 1 then e else 0 := fun m => rfl
  have cje : cj e = Pi.single (Sum.inl 1) 1 := by
    funext i; rcases i with i | i
    · fin_cases i <;> simp [e, cj]
    · simp [e, cj]
  have cj0 : cj (0 : Fin 2 ⊕ Y → ℂ) = 0 := by funext i; simp [cj]
  have sz : ∀ m, G.base.solve m (0 : Fin 2 ⊕ Y → ℂ) = 0 := HData.solve_zero _
  -- the first-order coefficients (`coeffs_three_explicit`)
  obtain ⟨ha1, hb1, ha2, hb2, -, -⟩ := CoupledThirdExplicit.coeffs_three_explicit G K0 Kp Km
    L0 L1 Lm1 L2 Lm2 (M0 *ᵥ e) (Mm1 *ᵥ e) h0 h1
    (by rw [h2]; simp [c0', e]) (by rw [h2]; simp [c0', e])
  have hc1 : ∀ m, G.cG 1 m = if m = 3 then G.base.solve 3 (Kp *ᵥ e) else
      if m = 1 then G.base.solve 1 (K0 *ᵥ e) else
      if m = -1 then G.base.solve (-1) (Km *ᵥ e) else 0 := by
    intro m
    rw [GData.cG_succ, GData.rhsG, ← GData.rhsG, rhsG_zero, GData.cG_zero, h0, ha1, hb1]
    by_cases m3 : m = 3
    · subst m3
      norm_num [c0', cj0]
    by_cases m1 : m = 1
    · subst m1
      simp only [c0', ite_true,
        show ¬((1 : ℤ) + 2 = 1) by norm_num, show ¬(-(1 : ℤ) = 1) by norm_num, ite_false,
        mulVec_zero, add_zero, smul_zero, cj0, sub_eq_add_neg, ← neg_smul]
      rw [solve_one_add]; simp [m3]
    by_cases m2 : m = -1
    · subst m2
      simp only [c0', show ¬((-1 : ℤ) = 1) by norm_num,
        show (-1 : ℤ) + 2 = 1 by norm_num, show -(-1 : ℤ) = 1 by norm_num, ite_true, ite_false,
        mulVec_zero, zero_add, smul_zero, cje, sub_eq_add_neg, ← neg_smul]
      rw [solve_neg_one_add]; simp
    · simp only [c0', show ¬(m = 1) from m1, show ¬(m - 2 = 1) by omega,
        show ¬(m + 2 = 1) by omega, show ¬(-m = 1) by omega, ite_false, mulVec_zero, add_zero,
        smul_zero, cj0, sub_zero, sz, m3, m2]
  have z1 : ∀ m, m ≠ 3 → m ≠ 1 → m ≠ -1 → G.cG 1 m = 0 := fun m p3 p1 pm1 => by
    rw [hc1]; simp [p3, p1, pm1]
  have v13 : G.cG 1 3 = G.base.solve 3 (Kp *ᵥ e) := by rw [hc1]; simp
  have v11 : G.cG 1 1 = G.base.solve 1 (K0 *ᵥ e) := by rw [hc1]; simp
  have v1m1 : G.cG 1 (-1) = G.base.solve (-1) (Km *ᵥ e) := by rw [hc1]; simp
  -- the second-order coefficients
  have hr1 : ∀ m, G.cG 2 m = G.base.solve m (G.linG 0 (G.cG 1) m + G.linG 1 (G.cG 0) m -
      (G.aG 1 • G.cG 1 m + G.bG 1 • cj (G.cG 1 (-m)) + (G.aG 2 • G.cG 0 m +
        G.bG 2 • cj (G.cG 0 (-m))))) := fun m => by
    rw [GData.cG_succ, GData.rhsG, ← GData.rhsG, rhsG_one]
  have z2 : ∀ m, m ≠ 5 → m ≠ 3 → m ≠ 1 → m ≠ -1 → m ≠ -3 → G.cG 2 m = 0 := by
    intro m p5 p3 p1 pm1 pm3
    rw [hr1, h0, h1, GData.cG_zero, z1 m p3 p1 pm1, z1 (m - 2) (by omega) (by omega) (by omega),
      z1 (m + 2) (by omega) (by omega) (by omega), z1 (-m) (by omega) (by omega) (by omega)]
    simp only [c0', show ¬(m = 1) from p1, show ¬(m - 2 = 1) by omega,
      show ¬(m + 2 = 1) by omega, show ¬(m - 4 = 1) by omega, show ¬(m + 4 = 1) by omega,
      show ¬(-m = 1) by omega, ite_false, mulVec_zero, add_zero, smul_zero, cj0, sub_zero, sz]
  have v25 : G.cG 2 5 = G.base.solve 5 (Kp *ᵥ G.cG 1 3 + L2 *ᵥ e) := by
    rw [hr1, h0, h1, GData.cG_zero, z1 5 (by norm_num) (by norm_num) (by norm_num),
      z1 (5 + 2) (by norm_num) (by norm_num) (by norm_num),
      z1 (-5) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [c0', cj0]
  have v23 : G.cG 2 3 = G.base.solve 3 (Kp *ᵥ G.cG 1 1 + K0 *ᵥ G.cG 1 3 + L1 *ᵥ e -
      G.aG 1 • G.cG 1 3) := by
    rw [hr1, h0, h1, GData.cG_zero, z1 (3 + 2) (by norm_num) (by norm_num) (by norm_num),
      z1 (-3) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [c0', cj0]
    congr 1; abel
  have v21 : G.cG 2 1 = G.base.solve 1 (Kp *ᵥ G.cG 1 (-1) + K0 *ᵥ G.cG 1 1 + Km *ᵥ G.cG 1 3 +
      L0 *ᵥ e - G.aG 1 • G.cG 1 1 - G.bG 1 • cj (G.cG 1 (-1))) := by
    rw [hr1, h0, h1, GData.cG_zero]
    norm_num [c0', cj0]
    rw [show K0 *ᵥ G.cG 1 1 + Kp *ᵥ G.cG 1 (-1) + Km *ᵥ G.cG 1 3 + L0 *ᵥ e -
        (G.aG 1 • G.cG 1 1 + G.bG 1 • cj (G.cG 1 (-1)) + G.aG 2 • e) =
      (Kp *ᵥ G.cG 1 (-1) + K0 *ᵥ G.cG 1 1 + Km *ᵥ G.cG 1 3 + L0 *ᵥ e - G.aG 1 • G.cG 1 1 -
        G.bG 1 • cj (G.cG 1 (-1))) + (-G.aG 2) • e by rw [neg_smul]; abel, solve_one_add]
  have v2m1 : G.cG 2 (-1) = G.base.solve (-1) (K0 *ᵥ G.cG 1 (-1) + Km *ᵥ G.cG 1 1 +
      Lm1 *ᵥ e - G.aG 1 • G.cG 1 (-1) - G.bG 1 • cj (G.cG 1 1)) := by
    rw [hr1, h0, h1, GData.cG_zero, z1 (-1 - 2) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [c0', cj0, cje]
    rw [show K0 *ᵥ G.cG 1 (-1) + Km *ᵥ G.cG 1 1 + Lm1 *ᵥ e -
        (G.aG 1 • G.cG 1 (-1) + G.bG 1 • cj (G.cG 1 1) + G.bG 2 • Pi.single (Sum.inl 1) 1) =
      (K0 *ᵥ G.cG 1 (-1) + Km *ᵥ G.cG 1 1 + Lm1 *ᵥ e - G.aG 1 • G.cG 1 (-1) -
        G.bG 1 • cj (G.cG 1 1)) + (-G.bG 2) • Pi.single (Sum.inl 1) 1 by rw [neg_smul]; abel,
      solve_neg_one_add]
  have v2m3 : G.cG 2 (-3) = G.base.solve (-3) (Km *ᵥ G.cG 1 (-1) + Lm2 *ᵥ e -
      G.bG 1 • cj (G.cG 1 3)) := by
    rw [hr1, h0, h1, GData.cG_zero, z1 (-3) (by norm_num) (by norm_num) (by norm_num),
      z1 (-3 - 2) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [c0', cj0]
  have ha2' : G.aG 2 = (Kp *ᵥ G.cG 1 (-1) + K0 *ᵥ G.cG 1 1 + Km *ᵥ G.cG 1 3 + L0 *ᵥ e)
      (Sum.inl 0) := by rw [v1m1, v11, v13]; exact ha2
  have hb2' : G.bG 2 = (K0 *ᵥ G.cG 1 (-1) + Km *ᵥ G.cG 1 1 + Lm1 *ᵥ e) (Sum.inl 1) := by
    rw [v1m1, v11]; exact hb2
  have ha3 : G.aG 3 = (Kp *ᵥ G.cG 2 (-1) + K0 *ᵥ G.cG 2 1 + Km *ᵥ G.cG 2 3 +
      L1 *ᵥ G.cG 1 (-1) + L0 *ᵥ G.cG 1 1 + Lm1 *ᵥ G.cG 1 3 + M0 *ᵥ e) (Sum.inl 0) := by
    simp only [GData.aG, GData.aD, drive_two, h0, h1, h2, GData.cG_zero]
    norm_num only
    rw [z1 (-3) (by norm_num) (by norm_num) (by norm_num),
      z1 5 (by norm_num) (by norm_num) (by norm_num)]
    simp only [c0']
    norm_num
    ring
  have hb3 : G.bG 3 = (Kp *ᵥ G.cG 2 (-3) + K0 *ᵥ G.cG 2 (-1) + Km *ᵥ G.cG 2 1 +
      L0 *ᵥ G.cG 1 (-1) + Lm1 *ᵥ G.cG 1 1 + Lm2 *ᵥ G.cG 1 3 + Mm1 *ᵥ e) (Sum.inl 1) := by
    simp only [GData.bG, GData.bD, drive_two, h0, h1, h2, GData.cG_zero]
    norm_num only
    rw [z1 (-3) (by norm_num) (by norm_num) (by norm_num),
      z1 (-5) (by norm_num) (by norm_num) (by norm_num)]
    simp only [c0']
    norm_num
    ring
  -- the third-order coefficients
  have hr2 : ∀ m, G.cG 3 m = G.base.solve m (G.linG 0 (G.cG 2) m + G.linG 1 (G.cG 1) m +
      G.linG 2 (G.cG 0) m - (G.aG 1 • G.cG 2 m + G.bG 1 • cj (G.cG 2 (-m)) +
        (G.aG 2 • G.cG 1 m + G.bG 2 • cj (G.cG 1 (-m))) +
        (G.aG 3 • G.cG 0 m + G.bG 3 • cj (G.cG 0 (-m))))) := fun m => by
    rw [GData.cG_succ, GData.rhsG, ← GData.rhsG, rhsG_two, drive_two]
  have v33 : G.cG 3 3 = G.base.solve 3 (K0 *ᵥ G.cG 2 3 + Kp *ᵥ G.cG 2 1 + Km *ᵥ G.cG 2 5 +
      L0 *ᵥ G.cG 1 3 + L1 *ᵥ G.cG 1 1 + L2 *ᵥ G.cG 1 (-1) + M1 *ᵥ e - G.aG 1 • G.cG 2 3 -
      G.bG 1 • cj (G.cG 2 (-3)) - G.aG 2 • G.cG 1 3) := by
    rw [hr2, h0, h1, h2, GData.cG_zero]
    norm_num only
    rw [z1 5 (by norm_num) (by norm_num) (by norm_num),
      z1 7 (by norm_num) (by norm_num) (by norm_num),
      z1 (-3) (by norm_num) (by norm_num) (by norm_num)]
    simp only [c0']
    norm_num [cj0]
    congr 1; abel
  have v31 : G.cG 3 1 = G.base.solve 1 (K0 *ᵥ G.cG 2 1 + Kp *ᵥ G.cG 2 (-1) + Km *ᵥ G.cG 2 3 +
      L0 *ᵥ G.cG 1 1 + L1 *ᵥ G.cG 1 (-1) + Lm1 *ᵥ G.cG 1 3 + M0 *ᵥ e - G.aG 1 • G.cG 2 1 -
      G.bG 1 • cj (G.cG 2 (-1)) - G.aG 2 • G.cG 1 1 - G.bG 2 • cj (G.cG 1 (-1))) := by
    rw [hr2, h0, h1, h2, GData.cG_zero]
    norm_num only
    rw [z1 5 (by norm_num) (by norm_num) (by norm_num),
      z1 (-3) (by norm_num) (by norm_num) (by norm_num)]
    simp only [c0']
    norm_num [cj0]
    conv_rhs => rw [← solve_one_add _ _ (-G.aG 3)]
    congr 1
    simp only [e, neg_smul]; abel
  have v3m1 : G.cG 3 (-1) = G.base.solve (-1) (K0 *ᵥ G.cG 2 (-1) + Kp *ᵥ G.cG 2 (-3) +
      Km *ᵥ G.cG 2 1 + L0 *ᵥ G.cG 1 (-1) + Lm1 *ᵥ G.cG 1 1 + Lm2 *ᵥ G.cG 1 3 + Mm1 *ᵥ e -
      G.aG 1 • G.cG 2 (-1) - G.bG 1 • cj (G.cG 2 1) - G.aG 2 • G.cG 1 (-1) -
      G.bG 2 • cj (G.cG 1 1)) := by
    rw [hr2, h0, h1, h2, GData.cG_zero]
    norm_num only
    rw [z1 (-3) (by norm_num) (by norm_num) (by norm_num),
      z1 (-5) (by norm_num) (by norm_num) (by norm_num)]
    simp only [c0']
    norm_num [cj0, cje]
    conv_rhs => rw [← solve_neg_one_add _ _ (-G.bG 3)]
    congr 1
    simp only [e, neg_smul]; abel
  have v3m3 : G.cG 3 (-3) = G.base.solve (-3) (K0 *ᵥ G.cG 2 (-3) + Km *ᵥ G.cG 2 (-1) +
      Lm1 *ᵥ G.cG 1 (-1) + Lm2 *ᵥ G.cG 1 1 + Mm2 *ᵥ e - G.aG 1 • G.cG 2 (-3) -
      G.bG 1 • cj (G.cG 2 3) - G.bG 2 • cj (G.cG 1 3)) := by
    rw [hr2, h0, h1, h2, GData.cG_zero]
    norm_num only
    rw [z2 (-5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      z1 (-3) (by norm_num) (by norm_num) (by norm_num),
      z1 (-5) (by norm_num) (by norm_num) (by norm_num),
      z1 (-7) (by norm_num) (by norm_num) (by norm_num)]
    simp only [c0']
    norm_num [cj0]
    congr 1; abel
  -- the fourth-order coefficients
  have ha4 : G.aG 4 = (K0 *ᵥ G.cG 3 1 + Kp *ᵥ G.cG 3 (-1) + Km *ᵥ G.cG 3 3 + L0 *ᵥ G.cG 2 1 +
      L1 *ᵥ G.cG 2 (-1) + Lm1 *ᵥ G.cG 2 3 + L2 *ᵥ G.cG 2 (-3) + Lm2 *ᵥ G.cG 2 5 +
      M0 *ᵥ G.cG 1 1 + M1 *ᵥ G.cG 1 (-1) + Mm1 *ᵥ G.cG 1 3 + n0) (Sum.inl 0) := by
    simp only [GData.aG, GData.aD, drive_three, h0, h1, h2, GData.cG_zero, h3a]
    norm_num only
    rw [z1 (-3) (by norm_num) (by norm_num) (by norm_num),
      z1 5 (by norm_num) (by norm_num) (by norm_num),
      z1 (-5) (by norm_num) (by norm_num) (by norm_num),
      z1 7 (by norm_num) (by norm_num) (by norm_num)]
    simp only [mulVec_zero, add_zero]
    abel
  have hb4 : G.bG 4 = (K0 *ᵥ G.cG 3 (-1) + Kp *ᵥ G.cG 3 (-3) + Km *ᵥ G.cG 3 1 +
      L0 *ᵥ G.cG 2 (-1) + L1 *ᵥ G.cG 2 (-3) + Lm1 *ᵥ G.cG 2 1 + Lm2 *ᵥ G.cG 2 3 +
      M0 *ᵥ G.cG 1 (-1) + Mm1 *ᵥ G.cG 1 1 + Mm2 *ᵥ G.cG 1 3 + nm1) (Sum.inl 1) := by
    simp only [GData.bG, GData.bD, drive_three, h0, h1, h2, GData.cG_zero, h3b]
    norm_num only
    rw [z2 (-5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      z1 (-3) (by norm_num) (by norm_num) (by norm_num),
      z1 (-5) (by norm_num) (by norm_num) (by norm_num),
      z1 (-7) (by norm_num) (by norm_num) (by norm_num),
      z1 5 (by norm_num) (by norm_num) (by norm_num)]
    simp only [mulVec_zero, add_zero]
    abel
  exact ⟨v13, v11, v1m1, ha1, hb1, v25, v23, v21, v2m1, v2m3, ha2', hb2', ha3, hb3, v33, v31,
    v3m1, v3m3, ha4, hb4⟩

end powerlib.ParametricResonance.CoupledFourthExplicit
