import theorem.PowerSystem.Synchronous.OneAxisFieldLoadedThird
import theorem.ParametricResonance.CoupledThirdExplicit

/-! # The loaded one-axis machine: `harmG G 2` as an explicit composition of modal amplitudes

`OneAxisFieldLoadedThird.Loaded.delta3_harmonic` reduces the stability of the boundary orbit of the
pumped loaded one-axis machine (threshold, `Q = 0`) to the sign of
`Δ₃ = (π/ν)² harmG G 2`, `G = Loaded.harmData`: by `orbit_at_threshold_third`, `harmG G 2 > 0`
gives a stable forced orbit and `harmG G 2 < 0` an unstable one. This file writes `harmG G 2` as
an explicit finite composition of the machine's harmonic amplitudes, with no recursion left:
* the grades of `harmData` in modal form (`harmData_grade0`, `harmData_grade1`,
  `harmData_grade2`): with `modalK M = modU (Q M P) modV` (`Q`, `P` the modal matrices of the
  machine), grade `0` is `modalK A₀'` at `h = 0` and `½ modalK A₁`, `½ modalK Ā₁` at `h = ±1`;
  grade `1` is `modalK R2c`, `½ modalK R2f`, `½ modalK R̄2f`, `½ modalK R2s`, `½ modalK R̄2s` at
  `h = 0, ±1, ±2`; grade `2` enters only through `modalK R3c e` and `½ modalK R̄3f e`;
* the harmonic solve of the base (`harmData_solve`):
  `(p, q, y) ↦ (p/(j(k−1)ν), q/(j(k+1)ν), y/(jkν + σ))`;
* `harmG G 2 = |a₂|² − |b₂|² + 2 Re(a₁ ā₃) − 2 Re(b₁ b̄₃)` with `a₁, …, b₃` given by the
  three-step formulas of `CoupledThirdExplicit.coeffs_three_explicit` in these amplitudes
  (`harmG_two_loaded`).

Scope.
* The loaded one-axis machine of `OneAxisFieldLoaded`, unconditionally (the identities hold for
  all data; they are used under the hypotheses of `delta3_harmonic`).
* `w₀, w₁, w₂, v₀` in closed form: `Loaded.response_closed`
  (`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedResponse.lean`); `v₁`, `h3f` and the
  amplitudes `R3c`, `R3f` of grade `2` in closed form: `Loaded.v1_closed`, `Loaded.h3f_closed`,
  `Loaded.R3c_closed`, `Loaded.R3f_closed`
  (`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedThirdClosed.lean`).
* The expansion of the composition into one rational function of the machine data,
  `harmG harmData 2 = qHR / qHD` with a numerator of 2596 monomials over
  `σ² ν¹⁴ (σ² + ν²)⁵ (σ² + 4ν²)³ (σ² + 9ν²)² (σ² + 16ν²)`: the algebraic chain, step by step
  from its inputs to `H = qHR / qHD`, in
  `theorem/PowerSystem/Synchronous/OneAxisFieldLoadedHarmonicTwoChain01.lean` to `…Chain14.lean`
  (with the modal form entrywise, `Loaded.modalK_apply` below), its inputs in
  `OneAxisFieldLoadedHarmonicTwoLeaves.lean`, and the identification with the `let`s below in
  `Loaded.harmG_two_closed` (`OneAxisFieldLoadedHarmonicTwoClosed.lean`). Its sign is not
  decided; positivity certificates towards it: `OneAxisFieldLoadedHarmonicTwoSign.lean`.

Source: the former open item "`harmG G 2` expanded into one rational expression" of
`theorem/PowerSystem/Synchronous/OneAxisFieldLoadedThird.lean` (`Loaded.delta3_harmonic`;
closed by `Loaded.harmG_two_closed`);
`CoupledThirdExplicit.coeffs_three_explicit`, `CoupledThirdExplicit.harmG_two_explicit`,
`CoupledThirdOrder.physCoupledN`, `CoupledOrbitMixed.trigCoeffs`.

Results.
* `Loaded.modalRow`, `Loaded.modalCol`, `Loaded.modalK_apply` — the modal form entrywise:
  `modalK M i j = rowᵢ ⬝ M colⱼ`, rows `u, ū, ℓ`, columns `r, r̄, p`.
* `Loaded.harmData_grade0` — grade `0` of `harmData` in modal form.
* `Loaded.harmData_grade1` — grade `1` of `harmData` in modal form.
* `Loaded.harmData_grade2` — grade `2` of `harmData` on the base coefficients.
* `Loaded.harmData_solve` — the harmonic solve of the base in closed form
  (`ThreeStateThirdOrder.solve_inr` at `l = −σ`).
* `Loaded.harmG_two_loaded` — `harmG harmData 2` as an explicit composition.

Corrections.
None: an extension (explicit form of `delta3_harmonic`).

Family and connection conclusions.
None: algebra of the harmonic data of the machine; no family membership is stated.
-/

noncomputable section
namespace powerlib.Synchronous.OneAxisFieldPumped

open Matrix Complex
open powerlib.ParametricResonance
open powerlib.ParametricResonance.ForcedOrbit (smA1)
open powerlib.ParametricResonance.BlockAveraging (modalP modalQ basisP basisQ critP critQ)
open BlockThirdOrderClosedForm (modU modV c0 cj)
open AllOrdersIdentification (harmG)
open GradedHarmonic (hR)

namespace Loaded

variable (m : Loaded)

/-- The modal form `modU Q M P modV` of a physical harmonic amplitude `M` of the machine
(`CoupledThirdOrder.modalConj`). -/
def modalK (M : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
  CoupledThirdOrder.modalConj (modalP m.rightVec m.fieldRight) (modalQ m.leftVec m.fieldLeft) M

/-- The rows `u`, `ū`, `ℓ` of the modal projection `modU Q` of the machine. -/
def modalRow : Fin 2 ⊕ Fin 1 → Fin 3 → ℂ :=
  Sum.elim ![m.leftVec, star m.leftVec] fun _ k => (m.fieldLeft k : ℂ)

/-- The columns `r`, `r̄`, `p` of the modal lift `P modV` of the machine. -/
def modalCol : Fin 2 ⊕ Fin 1 → Fin 3 → ℂ :=
  Sum.elim ![m.rightVec, star m.rightVec] fun _ k => (m.fieldRight k : ℂ)

/-- **The modal form entrywise**: `modalK M i j = rowᵢ ⬝ M colⱼ` with the rows `u, ū, ℓ` and
the columns `r, r̄, p`. -/
@[tmio M, powerlib_domain] theorem modalK_apply (M : Matrix (Fin 3) (Fin 3) ℂ)
    (i j : Fin 2 ⊕ Fin 1) : m.modalK M i j = m.modalRow i ⬝ᵥ (M *ᵥ m.modalCol j) := by
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
  · simp only [modalK, CoupledThirdOrder.modalConj, modalRow, modalCol, Matrix.mul_apply,
      Matrix.mulVec, dotProduct,
      modU, modV, modalP, modalQ, basisP, basisQ, critP, critQ, Fintype.sum_sum_type,
      Fin.sum_univ_two, Fin.sum_univ_three, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.map_apply, fromCols_apply_inl,
      fromCols_apply_inr, fromRows_apply_inl, fromRows_apply_inr, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr]
    simp only [Complex.ext_iff]
    simp [Matrix.one_apply, Fin.zero_eta]
    constructor <;> ring

/-- A real matrix is fixed by complex conjugation. -/
@[tmio M, powerlib_domain] private theorem conjR {k l : Type*} (M : Matrix k l ℝ) :
    M.map (⇑(starRingEnd ℂ) ∘ ofReal) = M.map ofReal := by
  ext i j; simp

/-- The complexification of real matrices is multiplicative. -/
@[tmio M, powerlib_domain] private theorem mapR_mul {k l o : Type*} [Fintype l] (A : Matrix k l ℝ)
    (B : Matrix l o ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- The sum over the harmonic range `|h| ≤ 3`. -/
@[tmio M, powerlib_domain] private theorem sum_hR_three {V : Type*} [AddCommMonoid V]
    (f : ℤ → V) :
    ∑ h ∈ hR 3, f h = f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 := by
  rw [show hR 3 = {-3, -2, -1, 0, 1, 2, 3} by decide]
  simp [Finset.sum_insert]
  abel

/-- **Grade `0` of `harmData`**: `modalK A₀'` at `h = 0` and `½ modalK A₁`, `½ modalK Ā₁` at
`h = ±1`. -/
@[tmio M, powerlib_domain] theorem harmData_grade0 :
    (∀ c n, m.harmData.linG 0 c n =
      m.modalK (m.shiftMatrix.map (algebraMap ℝ ℂ)) *ᵥ c n +
      m.modalK ((1 / 2 : ℂ) • smA1 m.field m.point m.Vh m.z) *ᵥ c (n - 2) +
      m.modalK ((1 / 2 : ℂ) • (smA1 m.field m.point m.Vh m.z).map star) *ᵥ c (n + 2)) := by
  intro c n
  simp only [GradedHarmonic.GData.linG, harmData, CoupledThirdOrder.physCoupledN,
    CoupledThirdOrder.coupledDataN, sum_hR_three]
  simp [BlockAllOrdersHarmonic.grade0, BlockThirdOrderClosedForm.coreData, modalK,
    CoupledThirdOrder.modalConj, mapR_mul, Matrix.mul_smul, Matrix.smul_mul, conjR]
  abel

/-- **Grade `1` of `harmData`**: the harmonics `R2c`, `R2f`, `R2s` of `A₂` in modal form. -/
@[tmio M, powerlib_domain] theorem harmData_grade1 (c : ℤ → Fin 2 ⊕ Fin 1 → ℂ) (n : ℤ) :
    m.harmData.linG 1 c n =
      m.modalK (m.R2c.map (algebraMap ℝ ℂ)) *ᵥ c n +
      m.modalK ((1 / 2 : ℂ) • m.R2f) *ᵥ c (n - 2) +
      m.modalK ((1 / 2 : ℂ) • m.R2f.map star) *ᵥ c (n + 2) +
      m.modalK ((1 / 2 : ℂ) • m.R2s) *ᵥ c (n - 4) +
      m.modalK ((1 / 2 : ℂ) • m.R2s.map star) *ᵥ c (n + 4) := by
  simp only [GradedHarmonic.GData.linG, harmData, CoupledThirdOrder.physCoupledN,
    CoupledThirdOrder.coupledDataN, sum_hR_three]
  simp [Rh, CoupledOrbitMixed.trigCoeffs, modalK, CoupledThirdOrder.modalConj]
  abel

/-- **Grade `2` of `harmData` on the base coefficients**: only `R3c` (at `m = 1`) and `R̄3f`
(at `m = −1`) enter. -/
@[tmio M, powerlib_domain] theorem harmData_grade2 :
    m.harmData.linG 2 c0 1 =
      m.modalK (m.R3c.map (algebraMap ℝ ℂ)) *ᵥ Pi.single (Sum.inl 0) 1 ∧
    m.harmData.linG 2 c0 (-1) =
      m.modalK ((1 / 2 : ℂ) • m.R3f.map star) *ᵥ Pi.single (Sum.inl 0) 1 := by
  simp only [GradedHarmonic.GData.linG, harmData, CoupledThirdOrder.physCoupledN,
    CoupledThirdOrder.coupledDataN, sum_hR_three]
  constructor <;> simp [Rh, CoupledOrbitMixed.trigCoeffs, modalK, c0]

/-- **The harmonic solve of the base of `harmData`**:
`(p, q, y) ↦ (p/(j(k−1)ν), q/(j(k+1)ν), y/(jkν + σ))`. -/
@[tmio M, powerlib_domain] theorem harmData_solve (k : ℤ) (v : Fin 2 ⊕ Fin 1 → ℂ) :
    m.harmData.base.solve k v =
      Sum.elim ![v (Sum.inl 0) / (I * ((k : ℂ) - 1) * (m.ν : ℂ)),
        v (Sum.inl 1) / (I * ((k : ℂ) + 1) * (m.ν : ℂ))]
        (fun _ => v (Sum.inr 0) / (I * (k : ℂ) * (m.ν : ℂ) + (m.sigma : ℂ))) := by
  have hν : m.harmData.base.ν = m.ν := by
    simp [harmData, CoupledThirdOrder.physCoupledN, CoupledThirdOrder.coupledDataN,
      GradedHarmonic.GData.base]
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [BlockThirdOrderClosedForm.HData.solve,
      BlockThirdOrderClosedForm.solveR, hν]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [ThreeStateThirdOrder.solve_inr _ (l := -m.sigma) rfl, hν]
    simp

/-- **`harmG harmData 2` as an explicit composition**: with the modal amplitudes of
`harmData_grade0`, `harmData_grade1`, `harmData_grade2` and the solve `S` of `harmData_solve`,
`harmG harmData 2 = |a₂|² − |b₂|² + 2 Re(a₁ ā₃) − 2 Re(b₁ b̄₃)`, `a₁, …, b₃` as below
(`Δ₃ = (π/ν)² harmG harmData 2` by `delta3_harmonic`). -/
@[tmio M, powerlib_domain] theorem harmG_two_loaded :
    let e : Fin 2 ⊕ Fin 1 → ℂ := Pi.single (Sum.inl 0) 1
    let K0 := m.modalK (m.shiftMatrix.map (algebraMap ℝ ℂ))
    let Kp := m.modalK ((1 / 2 : ℂ) • smA1 m.field m.point m.Vh m.z)
    let Km := m.modalK ((1 / 2 : ℂ) • (smA1 m.field m.point m.Vh m.z).map star)
    let L0 := m.modalK (m.R2c.map (algebraMap ℝ ℂ))
    let L1 := m.modalK ((1 / 2 : ℂ) • m.R2f)
    let Lm1 := m.modalK ((1 / 2 : ℂ) • m.R2f.map star)
    let Lm2 := m.modalK ((1 / 2 : ℂ) • m.R2s.map star)
    let S := m.harmData.base.solve
    let C3 := S 3 (Kp *ᵥ e)
    let C1 := S 1 (K0 *ᵥ e)
    let Cm1 := S (-1) (Km *ᵥ e)
    let a1 := (K0 *ᵥ e) (Sum.inl 0)
    let b1 := (Km *ᵥ e) (Sum.inl 1)
    let D3 := S 3 (Kp *ᵥ C1 + K0 *ᵥ C3 + L1 *ᵥ e - a1 • C3)
    let D1 := S 1 (Kp *ᵥ Cm1 + K0 *ᵥ C1 + Km *ᵥ C3 + L0 *ᵥ e - a1 • C1 - b1 • cj Cm1)
    let Dm1 := S (-1) (K0 *ᵥ Cm1 + Km *ᵥ C1 + Lm1 *ᵥ e - a1 • Cm1 - b1 • cj C1)
    let Dm3 := S (-3) (Km *ᵥ Cm1 + Lm2 *ᵥ e - b1 • cj C3)
    let a2 := (Kp *ᵥ Cm1 + K0 *ᵥ C1 + Km *ᵥ C3 + L0 *ᵥ e) (Sum.inl 0)
    let b2 := (K0 *ᵥ Cm1 + Km *ᵥ C1 + Lm1 *ᵥ e) (Sum.inl 1)
    let a3 := (Kp *ᵥ Dm1 + K0 *ᵥ D1 + Km *ᵥ D3 + L1 *ᵥ Cm1 + L0 *ᵥ C1 + Lm1 *ᵥ C3 +
      m.modalK (m.R3c.map (algebraMap ℝ ℂ)) *ᵥ e) (Sum.inl 0)
    let b3 := (Kp *ᵥ Dm3 + K0 *ᵥ Dm1 + Km *ᵥ D1 + L0 *ᵥ Cm1 + Lm1 *ᵥ C1 + Lm2 *ᵥ C3 +
      m.modalK ((1 / 2 : ℂ) • m.R3f.map star) *ᵥ e) (Sum.inl 1)
    harmG m.harmData 2 = ‖a2‖ ^ 2 - ‖b2‖ ^ 2 + 2 * (a1.re * a3.re + a1.im * a3.im) -
      2 * (b1.re * b3.re + b1.im * b3.im) := by
  intro e K0 Kp Km L0 L1 Lm1 Lm2 S C3 C1 Cm1 a1 b1 D3 D1 Dm1 Dm3 a2 b2 a3 b3
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := CoupledThirdExplicit.coeffs_three_explicit m.harmData
    K0 Kp Km L0 L1 Lm1 _ Lm2 _ _ m.harmData_grade0 m.harmData_grade1 m.harmData_grade2.1
    m.harmData_grade2.2
  rw [CoupledThirdExplicit.harmG_two_explicit, h1, h2, h3, h4, h5, h6]
end Loaded

end powerlib.Synchronous.OneAxisFieldPumped
