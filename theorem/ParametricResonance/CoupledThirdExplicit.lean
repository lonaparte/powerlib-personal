import theorem.ParametricResonance.CoupledKappaTruncation

/-! # The graded harmonic recursion to third order in explicit form

`GradedHarmonic.GData` defines the coefficients `a_j`, `b_j` of the critical exponent of a graded
harmonic recursion through the harmonic coefficients `c_n(m)` (`GData.cG`), and
`CoupledThirdOrder.harmG` the decisive quantities built from them. This file writes `a₁, …, b₃`
as finite expressions in the grade matrices when grade `0` acts through the harmonics `|h| ≤ 1`
(`K₀`, `K₊`, `K₋`) and grade `1` through `|h| ≤ 2` (`L₀`, `L_{±1}`, `L_{±2}`), as for a forced
orbit (`CoupledAllOrders.physCoupledN` of a trigonometric remainder of degree `2`): with
`e = e_p` and `solve` the harmonic solve of `GData.base`,
* `C₃ = solve 3 (K₊e)`, `C₁ = solve 1 (K₀e)`, `C₋₁ = solve (−1) (K₋e)` are the harmonics of `c₁`
  (`c₁(m) = 0` otherwise), `a₁ = (K₀e)_p`, `b₁ = (K₋e)_q`;
* `a₂ = (K₊C₋₁ + K₀C₁ + K₋C₃ + L₀e)_p`, `b₂ = (K₀C₋₁ + K₋C₁ + L₋₁e)_q`;
* `D₃ = solve 3 (K₊C₁ + K₀C₃ + L₁e − a₁C₃)`,
  `D₁ = solve 1 (K₊C₋₁ + K₀C₁ + K₋C₃ + L₀e − a₁C₁ − b₁ C̄₋₁)`,
  `D₋₁ = solve (−1) (K₀C₋₁ + K₋C₁ + L₋₁e − a₁C₋₁ − b₁ C̄₁)`,
  `D₋₃ = solve (−3) (K₋C₋₁ + L₋₂e − b₁ C̄₃)` are the harmonics `c₂(m)`, `|m| ≤ 3`
  (`C̄ = cj C`, the conjugation in modal coordinates);
* `a₃ = (K₊D₋₁ + K₀D₁ + K₋D₃ + L₁C₋₁ + L₀C₁ + L₋₁C₃ + κ_a)_p`,
  `b₃ = (K₊D₋₃ + K₀D₋₁ + K₋D₁ + L₀C₋₁ + L₋₁C₁ + L₋₂C₃ + κ_b)_q`, `κ_a`, `κ_b` the action of
  grade `2` on `c₀` at `m = 1`, `−1` (`coeffs_three_explicit`);
* hence `harmG G 2 = |a₂|² − |b₂|² + 2 Re(a₁ā₃) − 2 Re(b₁b̄₃)` in these terms
  (`harmG_two_explicit`; `CoupledAllOrders.harmG_pairs`,
  `BlockThirdOrderClosedForm.det_realify2`, `BlockThirdOrderClosedForm.mixedDet_realify2`).

Scope.
* Generic graded data (`GradedHarmonic.GData Y`) whose grade `0` is supported on `|h| ≤ 1` and
  grade `1` on `|h| ≤ 2`; the higher grades enter `a₃`, `b₃` only through `κ_a`, `κ_b`.
* Generic mathematics; no model family.

Source: `GradedHarmonic.GData.cG_succ`, `CoupledSecondCoeffs.rhsG_one`,
`CoupledSecondCoeffs.drive_two`, `CoupledKappaTruncation.rhsG_zero`,
`BlockThirdOrderClosedForm.HData.solve` (`theorem/ParametricResonance/GradedHarmonic.lean`,
`theorem/ParametricResonance/CoupledSecondCoeffs.lean`); the item "`harmG G 2` of the loaded
machine in closed form" of `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedThird.lean`.

Results.
* `solve_one_add`, `solve_neg_one_add` — the kernel direction is invisible to the solve.
* `coeffs_three_explicit` — `a₁, …, b₃` in explicit form.
* `harmG_two_explicit` — `harmG G 2` in explicit form.

Corrections.
None: an extension (explicit coefficients of `GradedHarmonic`).

Family and connection conclusions.
None: algebra of the harmonic recursion of linear periodic systems.
-/

noncomputable section
namespace powerlib.ParametricResonance.CoupledThirdExplicit

open Matrix Complex Finset
open BlockThirdOrderClosedForm (HData c0 cj realify2)
open GradedHarmonic
open CoupledThirdOrder (harmG)
open CoupledSecondCoeffs (rhsG_one drive_two)
open CoupledKappaTruncation (rhsG_zero)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- At `m = 1` the solve ignores the `p` direction (the kernel of `j·1·ν − Λ`). -/
@[tmio T, powerlib_foundation] theorem solve_one_add (D : HData Y) (v : Fin 2 ⊕ Y → ℂ) (x : ℂ) :
    D.solve 1 (v + x • Pi.single (Sum.inl 0) 1) = D.solve 1 v := by
  funext i
  rcases i with k | y
  · fin_cases k <;> simp [HData.solve]
  · simp [HData.solve]

/-- At `m = −1` the solve ignores the `q` direction. -/
@[tmio T, powerlib_foundation] theorem solve_neg_one_add (D : HData Y) (v : Fin 2 ⊕ Y → ℂ)
    (x : ℂ) : D.solve (-1) (v + x • Pi.single (Sum.inl 1) 1) = D.solve (-1) v := by
  funext i
  rcases i with k | y
  · fin_cases k <;> simp [HData.solve]
  · simp [HData.solve]

omit [Fintype Y] in
@[tmio T, powerlib_foundation] private theorem cj_e :
    cj (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Y → ℂ) = Pi.single (Sum.inl 1) 1 := by
  funext i; rcases i with i | i
  · fin_cases i <;> simp [cj]
  · simp [cj]

/-- **The coefficients of the graded recursion to third order in explicit form.** If grade `0`
acts as `c ↦ K₀c(m) + K₊c(m − 2) + K₋c(m + 2)` and grade `1` as
`c ↦ L₀c(m) + L₁c(m − 2) + L₋₁c(m + 2) + L₂c(m − 4) + L₋₂c(m + 4)`, and grade `2` sends `c₀` to
`κ_a` at `m = 1` and to `κ_b` at `m = −1`, then, with `e = e_p`, the harmonics
`C₃ = solve 3 (K₊e)`, `C₁ = solve 1 (K₀e)`, `C₋₁ = solve (−1) (K₋e)` of `c₁` and
`D₃`, `D₁`, `D₋₁`, `D₋₃` of `c₂` (module docstring):
`a₁ = (K₀e)_p`, `b₁ = (K₋e)_q`, `a₂ = (K₊C₋₁ + K₀C₁ + K₋C₃ + L₀e)_p`,
`b₂ = (K₀C₋₁ + K₋C₁ + L₋₁e)_q`,
`a₃ = (K₊D₋₁ + K₀D₁ + K₋D₃ + L₁C₋₁ + L₀C₁ + L₋₁C₃ + κ_a)_p` and
`b₃ = (K₊D₋₃ + K₀D₋₁ + K₋D₁ + L₀C₋₁ + L₋₁C₁ + L₋₂C₃ + κ_b)_q`. -/
@[tmio T, powerlib_foundation] theorem coeffs_three_explicit (G : GData Y)
    (K0 Kp Km L0 L1 Lm1 L2 Lm2 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (ka kb : Fin 2 ⊕ Y → ℂ)
    (h0 : ∀ c m, G.linG 0 c m = K0 *ᵥ c m + Kp *ᵥ c (m - 2) + Km *ᵥ c (m + 2))
    (h1 : ∀ c m, G.linG 1 c m = L0 *ᵥ c m + L1 *ᵥ c (m - 2) + Lm1 *ᵥ c (m + 2) +
      L2 *ᵥ c (m - 4) + Lm2 *ᵥ c (m + 4))
    (h2a : G.linG 2 c0 1 = ka) (h2b : G.linG 2 c0 (-1) = kb) :
    let e : Fin 2 ⊕ Y → ℂ := Pi.single (Sum.inl 0) 1
    let C3 := G.base.solve 3 (Kp *ᵥ e)
    let C1 := G.base.solve 1 (K0 *ᵥ e)
    let Cm1 := G.base.solve (-1) (Km *ᵥ e)
    let a1 := (K0 *ᵥ e) (Sum.inl 0)
    let b1 := (Km *ᵥ e) (Sum.inl 1)
    let D3 := G.base.solve 3 (Kp *ᵥ C1 + K0 *ᵥ C3 + L1 *ᵥ e - a1 • C3)
    let D1 := G.base.solve 1 (Kp *ᵥ Cm1 + K0 *ᵥ C1 + Km *ᵥ C3 + L0 *ᵥ e - a1 • C1 -
      b1 • cj Cm1)
    let Dm1 := G.base.solve (-1) (K0 *ᵥ Cm1 + Km *ᵥ C1 + Lm1 *ᵥ e - a1 • Cm1 - b1 • cj C1)
    let Dm3 := G.base.solve (-3) (Km *ᵥ Cm1 + Lm2 *ᵥ e - b1 • cj C3)
    G.aG 1 = a1 ∧ G.bG 1 = b1 ∧
      G.aG 2 = (Kp *ᵥ Cm1 + K0 *ᵥ C1 + Km *ᵥ C3 + L0 *ᵥ e) (Sum.inl 0) ∧
      G.bG 2 = (K0 *ᵥ Cm1 + Km *ᵥ C1 + Lm1 *ᵥ e) (Sum.inl 1) ∧
      G.aG 3 = (Kp *ᵥ Dm1 + K0 *ᵥ D1 + Km *ᵥ D3 + L1 *ᵥ Cm1 + L0 *ᵥ C1 + Lm1 *ᵥ C3 + ka)
        (Sum.inl 0) ∧
      G.bG 3 = (Kp *ᵥ Dm3 + K0 *ᵥ Dm1 + Km *ᵥ D1 + L0 *ᵥ Cm1 + Lm1 *ᵥ C1 + Lm2 *ᵥ C3 + kb)
        (Sum.inl 1) := by
  intro e C3 C1 Cm1 a1 b1 D3 D1 Dm1 Dm3
  have c0' : ∀ m : ℤ, (c0 m : Fin 2 ⊕ Y → ℂ) = if m = 1 then e else 0 := fun m => rfl
  have cje : cj e = Pi.single (Sum.inl 1) 1 := cj_e
  have cj0 : cj (0 : Fin 2 ⊕ Y → ℂ) = 0 := by funext i; simp [cj]
  have sz : ∀ m, G.base.solve m (0 : Fin 2 ⊕ Y → ℂ) = 0 := HData.solve_zero _
  have ha1 : G.aG 1 = a1 := by
    simp only [GData.aG, GData.aD, GData.drive, zero_add, Finset.sum_range_one, Nat.sub_zero,
      GData.cG_zero, h0, c0']
    norm_num [a1]
  have hb1 : G.bG 1 = b1 := by
    simp only [GData.bG, GData.bD, GData.drive, zero_add, Finset.sum_range_one, Nat.sub_zero,
      GData.cG_zero, h0, c0']
    norm_num [b1]
  -- the first-order harmonics
  have hc1 : ∀ m, G.cG 1 m = if m = 3 then C3 else if m = 1 then C1 else if m = -1 then Cm1
      else 0 := by
    intro m
    rw [GData.cG_succ, GData.rhsG, ← GData.rhsG, rhsG_zero, GData.cG_zero, h0, ha1, hb1]
    by_cases m3 : m = 3
    · subst m3
      norm_num [c0', C3, cj0]
    by_cases m1 : m = 1
    · subst m1
      simp only [c0', ite_true,
        show ¬((1 : ℤ) + 2 = 1) by norm_num, show ¬(-(1 : ℤ) = 1) by norm_num, ite_false,
        mulVec_zero, add_zero, smul_zero, cj0, sub_eq_add_neg, ← neg_smul]
      rw [solve_one_add]; simp [C1, m3]
    by_cases m2 : m = -1
    · subst m2
      simp only [c0', show ¬((-1 : ℤ) = 1) by norm_num,
        show (-1 : ℤ) + 2 = 1 by norm_num, show -(-1 : ℤ) = 1 by norm_num, ite_true, ite_false,
        mulVec_zero, zero_add, smul_zero, cje, sub_eq_add_neg, ← neg_smul]
      rw [solve_neg_one_add]; simp [Cm1]
    · simp only [c0', show ¬(m = 1) from m1, show ¬(m - 2 = 1) by omega,
        show ¬(m + 2 = 1) by omega, show ¬(-m = 1) by omega, ite_false, mulVec_zero, add_zero,
        smul_zero, cj0, sub_zero, sz, m3, m2]
  have c1' : ∀ m, G.cG 1 m = if m = 3 then C3 else if m = 1 then C1 else if m = -1 then Cm1
      else 0 := hc1
  have ha2 : G.aG 2 = (Kp *ᵥ Cm1 + K0 *ᵥ C1 + Km *ᵥ C3 + L0 *ᵥ e) (Sum.inl 0) := by
    simp only [GData.aG, GData.aD, GData.drive, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.sub_zero, Nat.sub_self, GData.cG_zero, h0, h1, c1', c0']
    norm_num
    ring
  have hb2 : G.bG 2 = (K0 *ᵥ Cm1 + Km *ᵥ C1 + Lm1 *ᵥ e) (Sum.inl 1) := by
    simp only [GData.bG, GData.bD, GData.drive, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.sub_zero, Nat.sub_self, GData.cG_zero, h0, h1, c1', c0']
    norm_num
  -- the second-order harmonics at `|m| ≤ 3`
  have hr : ∀ m, G.cG 2 m = G.base.solve m (G.linG 0 (G.cG 1) m + G.linG 1 (G.cG 0) m -
      (G.aG 1 • G.cG 1 m + G.bG 1 • cj (G.cG 1 (-m)) + (G.aG 2 • G.cG 0 m +
        G.bG 2 • cj (G.cG 0 (-m))))) := fun m => by
    rw [GData.cG_succ, GData.rhsG, ← GData.rhsG, rhsG_one]
  have c2_3 : G.cG 2 3 = D3 := by
    rw [hr, h0, h1, GData.cG_zero, ha1, hb1]
    simp only [c1', c0']
    norm_num [cj0]
    simp only [D3]; congr 1; abel
  have c2_1 : G.cG 2 1 = D1 := by
    rw [hr, h0, h1, GData.cG_zero, ha1, hb1]
    simp only [c1', c0']
    norm_num [cj0]
    rw [show K0 *ᵥ C1 + Kp *ᵥ Cm1 + Km *ᵥ C3 + L0 *ᵥ e -
        (a1 • C1 + b1 • cj Cm1 + G.aG 2 • e) =
      (Kp *ᵥ Cm1 + K0 *ᵥ C1 + Km *ᵥ C3 + L0 *ᵥ e - a1 • C1 - b1 • cj Cm1) +
        (-G.aG 2) • e by rw [neg_smul]; abel, solve_one_add]
  have c2_m1 : G.cG 2 (-1) = Dm1 := by
    rw [hr, h0, h1, GData.cG_zero, ha1, hb1]
    simp only [c1', c0']
    norm_num [cj0, cje]
    rw [show K0 *ᵥ Cm1 + Km *ᵥ C1 + Lm1 *ᵥ e -
        (a1 • Cm1 + b1 • cj C1 + G.bG 2 • Pi.single (Sum.inl 1) 1) =
      (K0 *ᵥ Cm1 + Km *ᵥ C1 + Lm1 *ᵥ e - a1 • Cm1 - b1 • cj C1) +
        (-G.bG 2) • Pi.single (Sum.inl 1) 1 by rw [neg_smul]; abel, solve_neg_one_add]
  have c2_m3 : G.cG 2 (-3) = Dm3 := by
    rw [hr, h0, h1, GData.cG_zero, ha1, hb1]
    simp only [c1', c0']
    norm_num [cj0]
    rfl
  refine ⟨ha1, hb1, ha2, hb2, ?_, ?_⟩
  · simp only [GData.aG, GData.aD, drive_two, h0, h1, GData.cG_zero, h2a]
    rw [c2_1, show (1 : ℤ) - 2 = -1 by norm_num, c2_m1, show (1 : ℤ) + 2 = 3 by norm_num, c2_3]
    simp only [c1']
    norm_num
    ring
  · simp only [GData.bG, GData.bD, drive_two, h0, h1, GData.cG_zero, h2b]
    rw [c2_m1, show (-1 : ℤ) - 2 = -3 by norm_num, c2_m3, show (-1 : ℤ) + 2 = 1 by norm_num,
      c2_1]
    simp only [c1']
    norm_num
    ring

/-- **`harmG G 2` in explicit form**: `harmG G 2 = |a₂|² − |b₂|² + 2 Re(a₁ā₃) − 2 Re(b₁b̄₃)`
(`CoupledAllOrders.harmG_pairs`), to be combined with `coeffs_three_explicit`. -/
@[tmio T, powerlib_foundation] theorem harmG_two_explicit (G : GData Y) :
    harmG G 2 = ‖G.aG 2‖ ^ 2 - ‖G.bG 2‖ ^ 2 +
      2 * ((G.aG 1).re * (G.aG 3).re + (G.aG 1).im * (G.aG 3).im) -
      2 * ((G.bG 1).re * (G.bG 3).re + (G.bG 1).im * (G.bG 3).im) := by
  obtain ⟨e2, -⟩ := CoupledAllOrders.harmG_pairs G 1
  simp only [Nat.reduceMul, Finset.sum_range_one, Nat.sub_zero] at e2
  rw [e2, BlockThirdOrderClosedForm.mixedDet_realify2]
  norm_num
  ring

end powerlib.ParametricResonance.CoupledThirdExplicit
