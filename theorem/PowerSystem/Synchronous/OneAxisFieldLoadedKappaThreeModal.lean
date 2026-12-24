import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedKappaThree
import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedHarmonicTwoChain01
import theorem.ParametricResonance.CoupledFourthExplicit

/-! # The loaded one-axis machine: the graded data of `κ₃` in modal form

`Loaded.kappa3_harmonic` decides the forced orbit of the pumped loaded one-axis machine in the
doubly degenerate case by the sign of `harmG harmData4 3`, `harmData4` the graded harmonic
recursion of the remainders `A₂`, `A₃`, `A₄`. This file writes its grades in modal form and its
coefficients `a₁, …, b₄` explicitly (`CoupledFourthExplicit.coeffs_four`):
* grade `0` is `modalK A₀'` at `h = 0` and `½ modalK A₁`, `½ modalK Ā₁` at `h = ±1`
  (`harmData4_grade0`); grade `1` the harmonics `R2c`, `½R2f`, `½R̄2f`, `½R2s`, `½R̄2s` of `A₂`
  (`harmData4_grade1`); grade `2` the harmonics of `A₃` up to `R3t` (`harmData4_grade2`); grade
  `3` acts on `c₀` at `m = 1` through `R4c` and at `m = −1` through `½ r̄4Mat 1`
  (`harmData4_grade3`);
* the harmonic solve of the base is `(p, q, y) ↦ (p/(j(k−1)ν), q/(j(k+1)ν), y/(jkν + σ))`
  (`harmData4_solve`);
* a modal matrix acts on a modal vector through the physical vector
  `c_p r + c_q r̄ + c_y r₃` (`modalK_mulVec_phys`);
* `harmData4_coeffs`: `c₁`, `c₂`, `c₃` at the harmonics that enter `a₄`, `b₄`, and
  `a₁, …, b₄` in these terms.

Scope.
* The loaded one-axis machine of `OneAxisFieldLoaded`, unconditionally (identities of the
  definitions).

Source: `Loaded.harmData4`, `Loaded.Rh4` (`OneAxisFieldLoadedKappaThree`), `Loaded.modalK`,
`Loaded.harmData_grade0`, `Loaded.harmData_grade1`, `Loaded.harmData_solve`
(`OneAxisFieldLoadedHarmonicTwo`), `Loaded.modalK_apply` (`OneAxisFieldLoadedHarmonicTwoChain01`,
the same entrywise form), `CoupledFourthExplicit.coeffs_four`,
`ForcedOrbitFourth.trigCoeffs4`.

Results.
* `Loaded.harmData4_grade0`, `Loaded.harmData4_grade1`, `Loaded.harmData4_grade2`,
  `Loaded.harmData4_grade3` — the grades in modal form.
* `Loaded.harmData4_solve` — the harmonic solve of the base.
* `Loaded.modalK_mulVec_phys` — a modal matrix on a modal vector through the physical vector.
* `Loaded.harmData4_coeffs` — `c₁`, `c₂`, `c₃` and `a₁, …, b₄` in explicit form.

Corrections.
None: an extension (explicit form of `kappa3_harmonic`).

Family and connection conclusions.
None: algebra of the harmonic data of the machine; no family membership is stated.
-/

noncomputable section

namespace powerlib.Synchronous.OneAxisFieldPumped

open Matrix Complex
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (smA1)
open powerlib.ParametricResonance.BlockAveraging (modalP modalQ)
open BlockAllOrdersHarmonic (hR)
open BlockThirdOrderClosedForm (modU modV cj c0)

namespace Loaded

variable (m : Loaded)

/-- The sum over the harmonic range `|h| ≤ 4`. -/
@[tmio M, powerlib_domain] private theorem sum_hR_four {V : Type*} [AddCommMonoid V]
    (f : ℤ → V) :
    ∑ h ∈ hR 4, f h =
      f (-4) + f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show hR 4 = {-4, -3, -2, -1, 0, 1, 2, 3, 4} by decide]
  simp [Finset.sum_insert]
  abel

/-- **Grade `0` of `harmData4`**: `modalK A₀'` at `h = 0` and `½ modalK A₁`, `½ modalK Ā₁` at
`h = ±1`. -/
@[tmio M, powerlib_domain] theorem harmData4_grade0 :
    ∀ c n, m.harmData4.linG 0 c n =
      m.modalK (m.shiftMatrix.map (algebraMap ℝ ℂ)) *ᵥ c n +
      m.modalK ((1 / 2 : ℂ) • smA1 m.field m.point m.Vh m.z) *ᵥ c (n - 2) +
      m.modalK ((1 / 2 : ℂ) • (smA1 m.field m.point m.Vh m.z).map star) *ᵥ c (n + 2) := by
  intro c n
  have conjR4 : ∀ {k l : Type} (M : Matrix k l ℝ),
      M.map (⇑(starRingEnd ℂ) ∘ ofReal) = M.map ofReal := fun M => by ext i j; simp
  have mapR_mul4 : ∀ {k l o : Type} [Fintype l] (A : Matrix k l ℝ) (B : Matrix l o ℝ),
      (A * B).map ofReal = A.map ofReal * B.map ofReal := fun A B =>
    Matrix.map_mul (f := Complex.ofRealHom)
  simp only [GradedHarmonic.GData.linG, harmData4, CoupledAllOrders.physCoupledN,
    CoupledAllOrders.coupledDataN, sum_hR_four]
  simp [CoupledThirdOrder.grade0, BlockThirdOrderClosedForm.coreData, modalK,
    mapR_mul4, Matrix.mul_smul, Matrix.smul_mul, conjR4]
  abel

/-- **Grade `1` of `harmData4`**: the harmonics `R2c`, `R2f`, `R2s` of `A₂` in modal form. -/
@[tmio M, powerlib_domain] theorem harmData4_grade1 :
    ∀ (c : ℤ → Fin 2 ⊕ Fin 1 → ℂ) (n : ℤ), m.harmData4.linG 1 c n =
      m.modalK (m.R2c.map (algebraMap ℝ ℂ)) *ᵥ c n +
      m.modalK ((1 / 2 : ℂ) • m.R2f) *ᵥ c (n - 2) +
      m.modalK ((1 / 2 : ℂ) • m.R2f.map star) *ᵥ c (n + 2) +
      m.modalK ((1 / 2 : ℂ) • m.R2s) *ᵥ c (n - 4) +
      m.modalK ((1 / 2 : ℂ) • m.R2s.map star) *ᵥ c (n + 4) := by
  intro c n
  simp only [GradedHarmonic.GData.linG, harmData4, CoupledAllOrders.physCoupledN,
    CoupledAllOrders.coupledDataN, sum_hR_four]
  simp [Rh4, ForcedOrbitFourth.trigCoeffs4, modalK]
  abel

/-- **Grade `2` of `harmData4`**: the harmonics `R3c`, `R3f`, `R3s`, `R3t` of `A₃` in modal
form. -/
@[tmio M, powerlib_domain] theorem harmData4_grade2 :
    ∀ (c : ℤ → Fin 2 ⊕ Fin 1 → ℂ) (n : ℤ), m.harmData4.linG 2 c n =
      m.modalK (m.R3c.map (algebraMap ℝ ℂ)) *ᵥ c n +
      m.modalK ((1 / 2 : ℂ) • m.R3f) *ᵥ c (n - 2) +
      m.modalK ((1 / 2 : ℂ) • m.R3f.map star) *ᵥ c (n + 2) +
      m.modalK ((1 / 2 : ℂ) • m.R3s) *ᵥ c (n - 4) +
      m.modalK ((1 / 2 : ℂ) • m.R3s.map star) *ᵥ c (n + 4) +
      m.modalK ((1 / 2 : ℂ) • m.R3t) *ᵥ c (n - 6) +
      m.modalK ((1 / 2 : ℂ) • m.R3t.map star) *ᵥ c (n + 6) := by
  intro c n
  simp only [GradedHarmonic.GData.linG, harmData4, CoupledAllOrders.physCoupledN,
    CoupledAllOrders.coupledDataN, sum_hR_four]
  simp [Rh4, ForcedOrbitFourth.trigCoeffs4, modalK]
  abel

/-- **Grade `3` of `harmData4` on the base coefficients**: only `R4c` (at `m = 1`) and
`½ r̄4Mat 1` (at `m = −1`) enter. -/
@[tmio M, powerlib_domain] theorem harmData4_grade3 :
    m.harmData4.linG 3 c0 1 =
      m.modalK (m.R4c.map (algebraMap ℝ ℂ)) *ᵥ Pi.single (Sum.inl 0) 1 ∧
    m.harmData4.linG 3 c0 (-1) =
      m.modalK ((1 / 2 : ℂ) • (m.r4Mat 1).map star) *ᵥ Pi.single (Sum.inl 0) 1 := by
  simp only [GradedHarmonic.GData.linG, harmData4, CoupledAllOrders.physCoupledN,
    CoupledAllOrders.coupledDataN, sum_hR_four]
  constructor <;> simp [Rh4, ForcedOrbitFourth.trigCoeffs4, modalK, c0]

/-- **The harmonic solve of the base of `harmData4`**:
`(p, q, y) ↦ (p/(j(k−1)ν), q/(j(k+1)ν), y/(jkν + σ))`. -/
@[tmio M, powerlib_domain] theorem harmData4_solve (k : ℤ) (v : Fin 2 ⊕ Fin 1 → ℂ) :
    m.harmData4.base.solve k v =
      Sum.elim ![v (Sum.inl 0) / (I * ((k : ℂ) - 1) * (m.ν : ℂ)),
        v (Sum.inl 1) / (I * ((k : ℂ) + 1) * (m.ν : ℂ))]
        (fun _ => v (Sum.inr 0) / (I * (k : ℂ) * (m.ν : ℂ) + (m.sigma : ℂ))) := by
  funext i
  rcases i with i | i <;>
    simp [BlockThirdOrderClosedForm.HData.solve, harmData4, CoupledAllOrders.physCoupledN,
      CoupledAllOrders.coupledDataN, GradedHarmonic.GData.base,
      BlockThirdOrderClosedForm.HData.res]
  fin_cases i
  rw [div_eq_inv_mul]
  rfl

/-- **A modal matrix on a modal vector**: `(modalK M c)ᵢ = rowᵢ ⬝ M x` with the physical vector
`x = c_p r + c_q r̄ + c_y r₃` (`modalK_apply`). -/
@[tmio M, powerlib_domain] theorem modalK_mulVec_phys (M : Matrix (Fin 3) (Fin 3) ℂ)
    (c : Fin 2 ⊕ Fin 1 → ℂ) (i : Fin 2 ⊕ Fin 1) :
    (m.modalK M *ᵥ c) i = m.modalRow i ⬝ᵥ (M *ᵥ fun k => c (Sum.inl 0) * m.rightVec k +
      c (Sum.inl 1) * star (m.rightVec k) + c (Sum.inr 0) * (m.fieldRight k : ℂ)) := by
  simp only [Matrix.mulVec, dotProduct, m.modalK_apply, modalCol,
    Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_one,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.star_apply]
  ring

/-- **The coefficients of `harmData4` to fourth order** (`CoupledFourthExplicit.coeffs_four` with
the grades of `harmData4_grade0` … `harmData4_grade3`). -/
@[tmio M, powerlib_domain] theorem harmData4_coeffs :
    let G := m.harmData4
    let e : Fin 2 ⊕ Fin 1 → ℂ := Pi.single (Sum.inl 0) 1
    let K0 := m.modalK (m.shiftMatrix.map (algebraMap ℝ ℂ))
    let Kp := m.modalK ((1 / 2 : ℂ) • smA1 m.field m.point m.Vh m.z)
    let Km := m.modalK ((1 / 2 : ℂ) • (smA1 m.field m.point m.Vh m.z).map star)
    let L0 := m.modalK (m.R2c.map (algebraMap ℝ ℂ))
    let L1 := m.modalK ((1 / 2 : ℂ) • m.R2f)
    let Lm1 := m.modalK ((1 / 2 : ℂ) • m.R2f.map star)
    let L2 := m.modalK ((1 / 2 : ℂ) • m.R2s)
    let Lm2 := m.modalK ((1 / 2 : ℂ) • m.R2s.map star)
    let M0 := m.modalK (m.R3c.map (algebraMap ℝ ℂ))
    let M1 := m.modalK ((1 / 2 : ℂ) • m.R3f)
    let Mm1 := m.modalK ((1 / 2 : ℂ) • m.R3f.map star)
    let Mm2 := m.modalK ((1 / 2 : ℂ) • m.R3s.map star)
    let n0 := m.modalK (m.R4c.map (algebraMap ℝ ℂ)) *ᵥ e
    let nm1 := m.modalK ((1 / 2 : ℂ) • (m.r4Mat 1).map star) *ᵥ e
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
      Mm1 *ᵥ G.cG 1 1 + Mm2 *ᵥ G.cG 1 3 + nm1) (Sum.inl 1) :=
  CoupledFourthExplicit.coeffs_four m.harmData4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    m.harmData4_grade0 m.harmData4_grade1 m.harmData4_grade2 m.harmData4_grade3.1
    m.harmData4_grade3.2

end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
