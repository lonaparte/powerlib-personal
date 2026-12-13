import theorem.LTI.Oscillator2
import theorem.Periodic.FloquetLyapunov
import theorem.Periodic.LTI

/-! # A constant state matrix annihilated by `(s + c)(s² + w²)`: bounded flow, critical multipliers

A real matrix `A` with `(A + cI)(A² + w²I) = 0`, `w ≠ 0`, has its spectrum in `{−c, ±jw}` and is
diagonalizable over `ℂ` on the oscillatory part: with the spectral projection
`E = (A² + w²I)/(c² + w²)` onto the `−c` eigenspace,
`e^{tA} = e^{−ct} E + cos(wt)(I − E) + (sin(wt)/w) A(I − E)` (`exp_smul_of_cubic`): `AE = −cE`
and `A²(I − E) = −w²(I − E)` follow from the annihilating polynomial alone. For `c ≥ 0` the flow
is bounded over `t ≥ 0` (`norm_exp_smul_le_of_cubic`), so the monodromy matrix `e^{TA}` of the
constant system over any period `T > 0` has a power-bounded spectrum
(`powerBoundedSpectrum_monodromy_of_cubic`, through `Periodic.transition_bounded_iff`), and an
eigenvalue `jw` of `A` gives the unimodular multiplier `e^{jwT}`
(`unimodular_multiplier_of_eigen`): the constant system is Lyapunov stable and not attractive,
the exactly marginal case of the Routh–Hurwitz test of a cubic `(s + c)(s² + w²)`.

Scope.
* Generic: real square matrices on `Fin n`, the `L∞` operator norm of `theorem/Periodic/`; the
  constant state matrix read as a periodic one of any period `T > 0`.
* Generic mathematics; no model family.

Source: the open item of `theorem/PowerSystem/Synchronous/FluxDecayPumpedCases.lean` (zero
first-order damping and zero detuning without pump: the unpumped flux-decay machine with a
vanishing Routh quantity for every `ε`); the spectral decomposition of a matrix with a
semisimple minimal polynomial (Horn and Johnson, *Matrix Analysis*, §3.3);
`LTI.exp_smul_eq_of_hasDerivAt`, `Periodic.transition_const`, `Periodic.transition_bounded_iff`,
`Periodic.monodromy_const_mulVec_eigen`.

Results.
* `cubicProj` — the projection `E = (A² + w²I)/(c² + w²)`.
* `exp_smul_of_cubic` — the closed form of `e^{tA}`.
* `norm_exp_smul_le_of_cubic` — `‖e^{tA}‖ ≤ ‖E‖ + ‖I − E‖ + ‖A(I − E)‖/|w|` for `t ≥ 0`, `c ≥ 0`.
* `powerBoundedSpectrum_monodromy_of_cubic` — the monodromy matrix has a power-bounded spectrum.
* `unimodular_multiplier_of_eigen` — `A v = jw v` gives the multiplier `e^{jwT}`, `|e^{jwT}| = 1`.

Corrections.
None: an extension (the marginal constant case of the Floquet reading).

Family and connection conclusions.
None: static evidence on constant linear systems read as periodic ones.
-/

noncomputable section
namespace powerlib.Periodic

open Matrix

variable {n : ℕ}

/-- The spectral projection `E = (A² + w²I)/(c² + w²)` onto the `−c` eigenspace of a matrix
annihilated by `(s + c)(s² + w²)`. -/
def cubicProj (A : Matrix (Fin n) (Fin n) ℝ) (c w : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (c ^ 2 + w ^ 2)⁻¹ • (A * A + w ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))

section Exp

open scoped Matrix.Norms.Frobenius

/-- **The flow of a matrix annihilated by `(s + c)(s² + w²)`.** For `(A + cI)(A² + w²I) = 0`
and `w ≠ 0`, with `E = cubicProj A c w`:
`e^{tA} = e^{−ct} E + cos(wt)(I − E) + (sin(wt)/w) A(I − E)`. -/
@[tmio T, powerlib_foundation] theorem exp_smul_of_cubic {A : Matrix (Fin n) (Fin n) ℝ}
    {c w : ℝ} (hw : w ≠ 0)
    (hA : (A + c • 1) * (A * A + w ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0) (t : ℝ) :
    NormedSpace.exp (t • A) = Real.exp (-c * t) • cubicProj A c w +
      Real.cos (w * t) • (1 - cubicProj A c w) +
        (Real.sin (w * t) / w) • (A * (1 - cubicProj A c w)) := by
  set E := cubicProj A c w with hEdef
  set N := A * A + w ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) with hN
  have hw2 : 0 < c ^ 2 + w ^ 2 := by positivity
  have hAN : A * N = -c • N := by
    have h := hA
    rw [add_mul, Matrix.smul_mul, Matrix.one_mul] at h
    rw [eq_neg_of_add_eq_zero_left h, neg_smul]
  have hE : (c ^ 2 + w ^ 2) • E = N := by
    rw [hEdef, cubicProj, smul_smul, mul_inv_cancel₀ hw2.ne', one_smul]
  have hAE : A * E = -c • E := by
    rw [hEdef, cubicProj, Matrix.mul_smul, ← hN, hAN, smul_comm]
  have hAAE : A * (A * (1 - E)) = -(w ^ 2) • (1 - E) := by
    have h1 : A * (A * (1 - E)) = A * A - c ^ 2 • E := by
      rw [Matrix.mul_sub, Matrix.mul_one, hAE, Matrix.mul_sub, Matrix.mul_smul, hAE, smul_smul,
        show -c * -c = c ^ 2 by ring]
    rw [h1]
    have h2 : A * A = N - w ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [hN]; abel
    rw [h2, ← hE]
    module
  set f1 : ℝ → ℝ := fun s => Real.exp (-c * s) with hf1
  set f2 : ℝ → ℝ := fun s => Real.cos (w * s) with hf2
  set f3 : ℝ → ℝ := fun s => Real.sin (w * s) / w with hf3
  have hd1 : ∀ s, HasDerivAt f1 (-c * f1 s) s := by
    intro s
    have := ((hasDerivAt_id s).const_mul (-c)).exp
    simp only [hf1, id, mul_one] at this ⊢
    convert this using 1; ring
  have hd2 : ∀ s, HasDerivAt f2 (-(w ^ 2) * f3 s) s := by
    intro s
    have := ((hasDerivAt_id s).const_mul w).cos
    simp only [hf2, hf3, id, mul_one] at this ⊢
    convert this using 1; field_simp
  have hd3 : ∀ s, HasDerivAt f3 (f2 s) s := by
    intro s
    have := (((hasDerivAt_id s).const_mul w).sin).div_const w
    simp only [hf2, hf3, id, mul_one] at this ⊢
    convert this using 1; field_simp
  have key := LTI.exp_smul_eq_of_hasDerivAt (A := A)
    (E := fun s => f1 s • E + f2 s • (1 - E) + f3 s • (A * (1 - E)))
    (by simp [hf1, hf2, hf3]) (fun s => by
      have h := (((hd1 s).smul_const E).add ((hd2 s).smul_const (1 - E))).add
        ((hd3 s).smul_const (A * (1 - E)))
      convert h using 1
      · rfl
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, hAE,
        hAAE]
      module) t
  rw [← key]

end Exp

section Bound

open scoped Matrix.Norms.Operator

/-- **The flow is bounded for `c ≥ 0`.** For `(A + cI)(A² + w²I) = 0`, `w ≠ 0`, `c ≥ 0` and
`t ≥ 0`: `‖e^{tA}‖ ≤ ‖E‖ + ‖I − E‖ + ‖A(I − E)‖/|w|` (`L∞` operator norm). -/
@[tmio T, powerlib_foundation] theorem norm_exp_smul_le_of_cubic
    {A : Matrix (Fin n) (Fin n) ℝ} {c w : ℝ} (hc : 0 ≤ c) (hw : w ≠ 0)
    (hA : (A + c • 1) * (A * A + w ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • A)‖ ≤ ‖cubicProj A c w‖ + ‖1 - cubicProj A c w‖ +
      ‖A * (1 - cubicProj A c w)‖ / |w| := by
  rw [exp_smul_of_cubic hw hA t]
  have e1 : |Real.exp (-c * t)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have e2 : |Real.cos (w * t)| ≤ 1 := Real.abs_cos_le_one _
  have e3 : |Real.sin (w * t) / w| ≤ 1 / |w| := by
    rw [abs_div]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg w)
  have hw' : 0 < |w| := abs_pos.mpr hw
  calc ‖Real.exp (-c * t) • cubicProj A c w + Real.cos (w * t) • (1 - cubicProj A c w) +
        (Real.sin (w * t) / w) • (A * (1 - cubicProj A c w))‖
      ≤ ‖Real.exp (-c * t) • cubicProj A c w‖ + ‖Real.cos (w * t) • (1 - cubicProj A c w)‖ +
          ‖(Real.sin (w * t) / w) • (A * (1 - cubicProj A c w))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = |Real.exp (-c * t)| * ‖cubicProj A c w‖ +
          |Real.cos (w * t)| * ‖1 - cubicProj A c w‖ +
          |Real.sin (w * t) / w| * ‖A * (1 - cubicProj A c w)‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ 1 * ‖cubicProj A c w‖ + 1 * ‖1 - cubicProj A c w‖ +
          1 / |w| * ‖A * (1 - cubicProj A c w)‖ := by gcongr
    _ = _ := by field_simp

/-- **A power-bounded monodromy matrix.** For `(A + cI)(A² + w²I) = 0`, `w ≠ 0`, `c ≥ 0`, the
constant system `ẋ = A x` read over any period `T > 0` has a monodromy matrix with a power-bounded
spectrum (`transition_bounded_iff`): every multiplier in the closed unit disk, those on the circle
semisimple. -/
@[tmio T, powerlib_foundation] theorem powerBoundedSpectrum_monodromy_of_cubic
    {A : Matrix (Fin n) (Fin n) ℝ} {c w : ℝ} (hc : 0 ≤ c) (hw : w ≠ 0)
    (hA : (A + c • 1) * (A * A + w ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0) {T : ℝ}
    (hT : 0 < T) : LTI.PowerBoundedSpectrum (monodromy (fun _ => A) T 0) := by
  refine (transition_bounded_iff continuous_const (fun _ => rfl) hT).1
    ⟨‖cubicProj A c w‖ + ‖1 - cubicProj A c w‖ + ‖A * (1 - cubicProj A c w)‖ / |w|,
      fun t ht => ?_⟩
  rw [transition_const A ht, sub_zero]
  exact norm_exp_smul_le_of_cubic hc hw hA ht

end Bound

/-- **A unimodular multiplier.** An eigenvalue `jw` of a constant real state matrix gives the
Floquet multiplier `e^{jwT}` of modulus one, for every period `T ≥ 0`. -/
@[tmio T, powerlib_foundation] theorem unimodular_multiplier_of_eigen
    {A : Matrix (Fin n) (Fin n) ℝ} {w T : ℝ} (hT : 0 ≤ T) {v : Fin n → ℂ} (hv : v ≠ 0)
    (hAv : A.map (algebraMap ℝ ℂ) *ᵥ v = ((w : ℂ) * Complex.I) • v) :
    Complex.exp ((w : ℂ) * Complex.I * T) ∈
        spectrum ℂ ((monodromy (fun _ => A) T 0).map (algebraMap ℝ ℂ)) ∧
      ‖Complex.exp ((w : ℂ) * Complex.I * T)‖ = 1 := by
  refine ⟨LTI.mem_spectrum_iff_exists_eigvec.mpr
    ⟨v, hv, monodromy_const_mulVec_eigen A hT 0 hAv⟩, ?_⟩
  rw [norm_exp_mul_eq]
  simp

end powerlib.Periodic
