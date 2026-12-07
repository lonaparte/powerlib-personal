import theorem.ParametricResonance.StableBasis
import theorem.Linear.EigenMap
import LeanForControl.LinearSystems.Stability.Continuous.ExponentialStability

/-! # Modal coordinates with a contracting stable block from the spectrum of the physical matrix

`StableBasis.stable_modal_of_eig` constructs real modal coordinates from the critical eigenvectors
and asks for the spectral radius of `e^{TA}(I − Π)` below one. Here that condition is derived
from the spectrum of `A` alone: if `jΩ` is geometrically simple and every other eigenvalue lies in
the open left half plane, the stable block `A_s` is Hurwitz and `ρ(e^{TA_s}) < 1` for every
`T > 0`.

Scope.
* `A : Matrix X X ℝ` on any finite type `X` with `|X| = m + 2` (`Fin n` with `n = m + 2` is the
  case `by simp`), the pair `±jΩ` (`Ω ≠ 0`) with right and left eigenvectors `r`, `u`, `u r = 1`;
  complex eigenpairs of the complexification.
* Characteristic polynomials as functions `ℂ → ℂ` with a factorization `(s² + Ω²) R(s)` and the
  matching derivative identity, as supplied by a concrete model.

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07, "五类构网型变流器参数振荡的
统一元素级比较：A₀、A₁ 与 Γ") §2.1–§2.2 (the stable remainder of the averaging step); Gelfand's
formula through `LinearSystems.spectralRadius_exp_complexification_lt_one`.

Results.
* `spectralRadius_expS_of_hurwitz` — a Hurwitz block has `ρ(e^{TA_s}) < 1`, `T > 0`.
* `stable_modal_of_hurwitz` — modal coordinates `Q A P = diag(complexSymm(0, Ω), A_s)` with
  `ρ(e^{TA_s}) < 1` from geometric simplicity of `jΩ` and the left-half-plane condition on the
  other eigenvalues.
* `hopf_of_factor`, `sq_add_sq_ne_zero` — the Hopf facts of a characteristic polynomial that
  factors as `P(s) = (s² + Ω²) R(s)` (with `P'(s) = 2s R(s) + (s² + Ω²) R'(s)`): `P(jΩ) = 0`,
  `P'(jΩ) = 2jΩ R(jΩ)` (a simple root iff `R(jΩ) ≠ 0`) and `P(2jΩ) = −3Ω² R(2jΩ)` (no resonance
  of the forced response at `2jΩ` iff `R(2jΩ) ≠ 0`); every other root is a root of `R`, since
  `μ² + Ω² ≠ 0` for `μ ≠ ±jΩ`.
* `quartic_hopf_facts` — the same facts for a monic real quartic on the Hopf surface
  `a₁ = a₃Ω²`, `a₀ = (a₂ − Ω²)Ω²` (`R(s) = s² + a₃s + a₂ − Ω²`).
* `det_two_ne_zero` — no eigenvalue at `2jΩ` when the other eigenvalues are stable.
* `hopf_of_cleared` — the same facts for a characteristic function `F` known through a cleared
  form `L F = P` (a rational `F` with a denominator `L` that does not vanish at `jΩ`, `2jΩ`).

Corrections.
None: replaces a hypothesis on `e^{TA}` by one on the eigenvalues of `A`.

Family and connection conclusions.
None: static evidence on the linear algebra of the modal decomposition.
-/

noncomputable section
namespace powerlib.ParametricResonance.ForcedOrbit
open Complex Matrix
open BlockAveraging (expS modal_of_basis)

/-- A Hurwitz block contracts over every positive time: `ρ(e^{T A_s}) < 1`. -/
@[tmio T, powerlib_foundation] theorem spectralRadius_expS_of_hurwitz {m : ℕ}
    {As : Matrix (Fin m) (Fin m) ℝ} (hA : LinearSystems.IsHurwitz As) {T : ℝ} (hT : 0 < T) :
    spectralRadius ℂ ((expS As T).map (algebraMap ℝ ℂ)) < 1 := by
  have h := LinearSystems.spectralRadius_exp_complexification_lt_one
    ((Linear.isHurwitz_smul_iff hT As).2 hA)
  rw [expS, MatrixAlgebra.complexification_exp]
  exact h

/-- Real modal coordinates with a contracting stable block from spectral data of the physical
matrix only: the pair `±jΩ` with eigenvectors `r`, `u` (`u r = 1`), geometric simplicity of `jΩ`
(every eigenvector is a multiple of `r`), and every other eigenvalue in the open left half plane.
-/
@[tmio T, powerlib_foundation] theorem stable_modal_of_hurwitz {X : Type*} [Fintype X]
    [DecidableEq X] {m : ℕ} (hm : Fintype.card X = m + 2)
    {A : Matrix X X ℝ} {Ω : ℝ} (hΩ : Ω ≠ 0) {r u : X → ℂ}
    (hr : A.map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* A.map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hsimple : ∀ v : X → ℂ, A.map (algebraMap ℝ ℂ) *ᵥ v = ((Ω : ℂ) * I) • v →
      v = (u ⬝ᵥ v) • r)
    (hstab : ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
      μ ≠ (Ω : ℂ) * I → μ ≠ -((Ω : ℂ) * I) → μ.re < 0) {T : ℝ} (hT : 0 < T) :
    ∃ (P : Matrix X (Fin 2 ⊕ Fin m) ℝ) (Q : Matrix (Fin 2 ⊕ Fin m) X ℝ)
      (As : Matrix (Fin m) (Fin m) ℝ), P * Q = 1 ∧ Q * P = 1 ∧
      Q * A * P = fromBlocks (Transform.complexSymm 0 Ω) 0 0 As ∧
      BlockAveraging.physLeft Q = u ∧ BlockAveraging.physRight P = r ∧
      spectralRadius ℂ ((expS As T).map (algebraMap ℝ ℂ)) < 1 := by
  obtain ⟨W, W', hW, hWW, huW, hWr⟩ := exists_stable_basis hΩ hr hu hur hm
  have e : X ≃ Fin 2 ⊕ Fin m := Fintype.equivOfCardEq (by simp [hm, add_comm])
  obtain ⟨hQP, hPQ, hA0, hL, hR⟩ := modal_of_basis e hΩ hr hu hur hW hWW huW hWr
  refine ⟨_, _, W' * A * W, hPQ, hQP, hA0, hL, hR, spectralRadius_expS_of_hurwitz ?_ hT⟩
  intro μ w hw heq
  set v : X → ℂ := W.map (algebraMap ℝ ℂ) *ᵥ w with hv
  have hAv : A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v := by
    rw [hv, Matrix.mulVec_mulVec, ← Matrix.map_mul, hW, Matrix.map_mul, ← Matrix.mulVec_mulVec,
      heq, Matrix.mulVec_smul]
  have hW'v : W'.map (algebraMap ℝ ℂ) *ᵥ v = w := by
    rw [hv, Matrix.mulVec_mulVec, ← Matrix.map_mul, hWW,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  have hv0 : v ≠ 0 := by
    intro h0; apply hw; rw [← hW'v, h0, Matrix.mulVec_zero]
  have huv : ∀ x : Fin m → ℂ, u ⬝ᵥ (W.map (algebraMap ℝ ℂ) *ᵥ x) = 0 := fun x => by
    rw [Matrix.dotProduct_mulVec, huW, zero_dotProduct]
  have hmu1 : μ ≠ (Ω : ℂ) * I := by
    rintro rfl
    apply hv0
    rw [hsimple v hAv, hv, huv, zero_smul]
  have hmu2 : μ ≠ -((Ω : ℂ) * I) := by
    rintro rfl
    have hstar : A.map (algebraMap ℝ ℂ) *ᵥ star v = ((Ω : ℂ) * I) • star v := by
      have h := congrArg star hAv
      rw [star_smul] at h
      have hm : star (A.map (algebraMap ℝ ℂ) *ᵥ v) = A.map (algebraMap ℝ ℂ) *ᵥ star v := by
        funext i; simp [Matrix.mulVec, dotProduct]
      rw [← hm, h]
      congr 1
      simp
    have hsv : star v = W.map (algebraMap ℝ ℂ) *ᵥ star w := by
      funext i; simp [hv, Matrix.mulVec, dotProduct]
    apply hv0
    have h0 : star v = 0 := by rw [hsimple _ hstar, hsv, huv, zero_smul]
    have := congrArg star h0
    simpa using this
  simpa using hstab μ v hv0 hAv hmu1 hmu2

/-! ### Hopf facts from a factorization of the characteristic polynomial -/

/-- A characteristic polynomial with the factor `s² + Ω²`, `P(s) = (s² + Ω²) R(s)` and
`P'(s) = 2s R(s) + (s² + Ω²) R'(s)`: `P(jΩ) = 0`, `P'(jΩ) = 2jΩ R(jΩ)` and
`P(2jΩ) = −3Ω² R(2jΩ)`. -/
@[tmio T, powerlib_foundation] theorem hopf_of_factor {P Pd R Rd : ℂ → ℂ} {Ω : ℝ}
    (hP : ∀ s, P s = (s ^ 2 + (Ω : ℂ) ^ 2) * R s)
    (hPd : ∀ s, Pd s = 2 * s * R s + (s ^ 2 + (Ω : ℂ) ^ 2) * Rd s) :
    P (Ω * I) = 0 ∧ Pd (Ω * I) = 2 * (Ω * I) * R (Ω * I) ∧
      P (2 * Ω * I) = -3 * Ω ^ 2 * R (2 * Ω * I) := by
  have h1 : ((Ω : ℂ) * I) ^ 2 + (Ω : ℂ) ^ 2 = 0 := by linear_combination (Ω : ℂ) ^ 2 * I_sq
  refine ⟨by rw [hP, h1, zero_mul], by rw [hPd, h1, zero_mul, add_zero], ?_⟩
  rw [hP]
  linear_combination 4 * (Ω : ℂ) ^ 2 * R (2 * Ω * I) * I_sq

/-- The Hopf facts of a characteristic function `F` known through a cleared form: `L F = P`,
`L' F + L F' = P'` where `L ≠ 0`, and `P(s) = (s² + Ω²) R(s)` with `P'` as in `hopf_of_factor`.
If `L` and `R` do not vanish at `jΩ` and `2jΩ`, then `F(jΩ) = 0`, `F'(jΩ) ≠ 0` (a simple root)
and `F(2jΩ) ≠ 0` (no resonance of the forced response). -/
@[tmio T, powerlib_foundation] theorem hopf_of_cleared {F Fd L Ld P Pd R Rd : ℂ → ℂ} {Ω : ℝ}
    (hΩ : Ω ≠ 0) (hP : ∀ s, P s = (s ^ 2 + (Ω : ℂ) ^ 2) * R s)
    (hPd : ∀ s, Pd s = 2 * s * R s + (s ^ 2 + (Ω : ℂ) ^ 2) * Rd s)
    (hF : ∀ s, L s ≠ 0 → L s * F s = P s) (hFd : ∀ s, L s ≠ 0 → Ld s * F s + L s * Fd s = Pd s)
    (hL1 : L (Ω * I) ≠ 0) (hL2 : L (2 * Ω * I) ≠ 0) (hR1 : R (Ω * I) ≠ 0)
    (hR2 : R (2 * Ω * I) ≠ 0) : F (Ω * I) = 0 ∧ Fd (Ω * I) ≠ 0 ∧ F (2 * Ω * I) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := hopf_of_factor hP hPd
  have hΩc : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ
  have hF1 : F (Ω * I) = 0 := by
    have h := hF _ hL1
    rw [h1] at h
    exact (mul_eq_zero.mp h).resolve_left hL1
  refine ⟨hF1, fun hd => ?_, fun h0 => ?_⟩
  · have h := hFd _ hL1
    rw [hF1, hd, mul_zero, mul_zero, add_zero, h2] at h
    exact mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hΩc I_ne_zero)) hR1 h.symm
  · have h := hF _ hL2
    rw [h0, mul_zero, h3] at h
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hΩc)) hR2 h.symm

/-- The Hopf facts of a monic real quartic `P` on the Hopf surface `a₁ = a₃Ω²`,
`a₀ = (a₂ − Ω²)Ω²` (`hopf_of_factor` with `R(s) = s² + a₃s + a₂ − Ω²`): for `Ω ≠ 0`, `a₃ ≠ 0`,
`P(jΩ) = 0`, `P'(jΩ) ≠ 0` and `P(2jΩ) ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem quartic_hopf_facts {P Pd : ℂ → ℂ} {a3 a2 a1 a0 Ω : ℝ}
    (hP : ∀ s, P s = s ^ 4 + (a3 : ℂ) * s ^ 3 + (a2 : ℂ) * s ^ 2 + (a1 : ℂ) * s + (a0 : ℂ))
    (hPd : ∀ s, Pd s = 4 * s ^ 3 + 3 * (a3 : ℂ) * s ^ 2 + 2 * (a2 : ℂ) * s + (a1 : ℂ))
    (hΩ : Ω ≠ 0) (h3 : a3 ≠ 0) (hA : a1 = a3 * Ω ^ 2) (hB : a0 = (a2 - Ω ^ 2) * Ω ^ 2) :
    P (Ω * I) = 0 ∧ Pd (Ω * I) ≠ 0 ∧ P (2 * Ω * I) ≠ 0 := by
  obtain ⟨h1, h2, h4⟩ := hopf_of_factor (P := P) (Pd := Pd) (Ω := Ω)
    (R := fun s => s ^ 2 + (a3 : ℂ) * s + ((a2 : ℂ) - Ω ^ 2)) (Rd := fun s => 2 * s + a3)
    (fun s => by rw [hP, hA, hB]; push_cast; ring) (fun s => by rw [hPd, hA]; push_cast; ring)
  have hR : ∀ k : ℝ, k ≠ 0 →
      (k * Ω * I : ℂ) ^ 2 + (a3 : ℂ) * (k * Ω * I) + ((a2 : ℂ) - Ω ^ 2) ≠ 0 := fun k hk h => by
    have := congrArg Complex.im h
    simp [pow_two, Complex.mul_im, Complex.mul_re] at this
    tauto
  have hΩc : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ
  refine ⟨h1, ?_, ?_⟩
  · rw [h2]
    refine mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hΩc I_ne_zero)) ?_
    simpa using hR 1 one_ne_zero
  · rw [h4]
    refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hΩc)) ?_
    simpa using hR 2 two_ne_zero

/-- Off the pair `±jΩ`, `μ² + Ω² = (μ − jΩ)(μ + jΩ) ≠ 0`: the other roots of `(s² + Ω²) R(s)` are
roots of `R`. -/
@[tmio T, powerlib_foundation] theorem sq_add_sq_ne_zero {μ : ℂ} {Ω : ℝ} (h1 : μ ≠ Ω * I)
    (h2 : μ ≠ -(Ω * I)) : μ ^ 2 + (Ω : ℂ) ^ 2 ≠ 0 := by
  have e : μ ^ 2 + (Ω : ℂ) ^ 2 = (μ - Ω * I) * (μ + Ω * I) := by
    linear_combination (Ω : ℂ) ^ 2 * I_sq
  rw [e]
  exact mul_ne_zero (sub_ne_zero.2 h1) fun h => h2 (eq_neg_of_add_eq_zero_left h)

/-- When every eigenvalue other than `±jΩ` lies in the open left half plane, `2jΩ` is not an
eigenvalue: `det(2jΩ − A) ≠ 0`, so the forced response at the pump frequency exists and is
unique. -/
@[tmio T, powerlib_foundation] theorem det_two_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {Ω : ℝ} (hΩ : Ω ≠ 0)
    (hstab : ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
      μ ≠ (Ω : ℂ) * I → μ ≠ -((Ω : ℂ) * I) → μ.re < 0) :
    (Linear.characteristicMatrix A (((2 * Ω : ℝ) : ℂ) * I)).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hAv⟩ := (Linear.det_characteristicMatrix_eq_zero_iff_exists_eigenpair A _).1 h
  have := hstab _ v hv hAv
    (fun h0 => hΩ (by have := congrArg Complex.im h0; simp at this; linarith))
    (fun h0 => hΩ (by have := congrArg Complex.im h0; simp at this; linarith))
  simp at this

end powerlib.ParametricResonance.ForcedOrbit
