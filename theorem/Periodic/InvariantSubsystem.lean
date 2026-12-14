import theorem.Periodic.MeanTrace
import theorem.Periodic.TwoStateBoundary
import theorem.Periodic.Liouville

/-! # Coordinate subsystems of a linear periodic system: intertwined transition matrices

A linear periodic system `ẋ = A(t) x` may contain a subsystem `ẏ = S(t) y` in two ways: as an
invariant subspace (`A(t) E = E S(t)`: the image of `E` is invariant and `A` acts there as `S`)
or as a quotient (`R A(t) = S(t) R`: the coordinates `R x` evolve on their own). The transition
matrices intertwine in the same way, and the Floquet multipliers of the subsystem are Floquet
multipliers of the system.

* Invariant subspace (`transition_mul_of_intertwine`): `A(t) E = E S(t)` for all `t` gives
  `Φ_A(t, 0) E = E Φ_S(t, 0)` for `t ≥ 0` (`t ↦ E Φ_S(t, 0) v` solves `ẋ = A x`, uniqueness
  `Periodic.trajectory_eq`).
* Quotient (`mul_transition_of_intertwine`): `R A(t) = S(t) R` gives `R Φ_A(t, 0) = Φ_S(t, 0) R`
  (`t ↦ R Φ_A(t, 0) v` solves `ẏ = S y`).
* Multipliers (`spectrum_subset_of_mul_eq`, `spectrum_monodromy_subset_of_intertwine`,
  `spectrum_monodromy_subset_of_intertwine_left`): if `M E = E N` with `E` left invertible, every
  eigenvalue of `N` is one of `M`; for a quotient with `R` right invertible the same holds through
  the transposes (`Matrix.charpoly_transpose`).
* Conservative two-state subsystems (`exists_norm_ge_one_of_det_eq_one`,
  `not_schurStable_of_trace_zero_subsystem`): a real `2 × 2` matrix with determinant `1` has an
  eigenvalue with `|μ| ≥ 1` (a real one with `|μ| ≥ 1` for `|tr| ≥ 2`, the conjugate pair on the
  unit circle for `|tr| < 2`); by Liouville's formula (`Periodic.det_monodromy_of_trace`) a
  two-state subsystem with `tr S(t) ≡ 0` has `det Φ_S(T, 0) = 1`, so the monodromy of the whole
  system is not Schur stable: the system satisfies no attractive sentence, whatever the rest of
  `A`.

Scope.
* Generic: real state matrices on finite index types with the operator `L∞` norm; `A` continuous
  and bounded, `S` continuous (bounded for the quotient); forward times from `0`; the
  complexified monodromy. No periodicity is needed for the intertwining identities; the
  determinant statement uses a `T`-periodic `S`.
* Generic mathematics; no model family. The machine instance (the undamped decoupled pumped
  flux-decay machine) is `theorem/PowerSystem/Synchronous/FluxDecayDecoupled.lean`.

Source: invariant subspaces and quotient systems of linear time-varying systems (uniqueness of
solutions); Liouville's formula; `Periodic.trajectory_eq`, `Periodic.hasDerivAt_transition_mulVec`,
`Periodic.det_monodromy_of_trace`, `Periodic.exists_real_eig_of_le`,
`Periodic.mem_spectrum_iff_root` (`theorem/Periodic/Transition.lean`,
`theorem/Periodic/MeanTrace.lean`, `theorem/Periodic/Liouville.lean`,
`theorem/Periodic/TwoStateBoundary.lean`); `Dynamics.hasDerivAt_mulVec`; Mathlib
`Matrix.charpoly_transpose`, `Matrix.mem_spectrum_iff_isRoot_charpoly`.

Results.
* `transition_mul_of_intertwine`, `mul_transition_of_intertwine` — intertwined transition
  matrices.
* `spectrum_subset_of_mul_eq`, `spectrum_monodromy_subset_of_intertwine`,
  `spectrum_monodromy_subset_of_intertwine_left` — the multipliers of the subsystem.
* `exists_norm_ge_one_of_det_eq_one`, `not_schurStable_of_trace_zero_subsystem` — conservative
  two-state subsystems.

Corrections.
None: new statements.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.Periodic

open Set Matrix Function
open scoped Matrix.Norms.Operator

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **Invariant subspace.** If `A(t) E = E S(t)` for every `t`, then `Φ_A(t, 0) E = E Φ_S(t, 0)`
for `t ≥ 0`. -/
@[tmio T, powerlib_foundation] theorem transition_mul_of_intertwine {A : ℝ → Matrix X X ℝ}
    {S : ℝ → Matrix Y Y ℝ} (hA : Continuous A) {M : ℝ} (hM : ∀ t, ‖A t‖ ≤ M)
    (hS : Continuous S) {E : Matrix X Y ℝ} (hE : ∀ t, A t * E = E * S t) {t : ℝ} (ht : 0 ≤ t) :
    transition A t 0 * E = E * transition S t 0 := by
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  have hx : IsIntegralCurveOn (fun r => E *ᵥ (transition S r 0 *ᵥ v)) (vecField A) (Ici 0) := by
    intro r _
    have h := Dynamics.hasDerivAt_mulVec E (hasDerivAt_transition_mulVec hS v r)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [vecField, Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc E, ← hE r, Matrix.mul_assoc]
  have h := trajectory_eq hA hM hx t ht
  simp only [LinearSystems.stateTransitionMatrix_self, Matrix.one_mulVec] at h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← h]

/-- **Quotient subsystem.** If `R A(t) = S(t) R` for every `t`, then `R Φ_A(t, 0) = Φ_S(t, 0) R`
for `t ≥ 0`. -/
@[tmio T, powerlib_foundation] theorem mul_transition_of_intertwine {A : ℝ → Matrix X X ℝ}
    {S : ℝ → Matrix Y Y ℝ} (hA : Continuous A) (hS : Continuous S) {M : ℝ}
    (hM : ∀ t, ‖S t‖ ≤ M) {R : Matrix Y X ℝ} (hR : ∀ t, R * A t = S t * R) {t : ℝ}
    (ht : 0 ≤ t) :
    R * transition A t 0 = transition S t 0 * R := by
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  have hx : IsIntegralCurveOn (fun r => R *ᵥ (transition A r 0 *ᵥ v)) (vecField S) (Ici 0) := by
    intro r _
    have h := Dynamics.hasDerivAt_mulVec R (hasDerivAt_transition_mulVec hA v r)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [vecField, Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc R, hR r, Matrix.mul_assoc]
  have h := trajectory_eq hS hM hx t ht
  simp only [LinearSystems.stateTransitionMatrix_self, Matrix.one_mulVec] at h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← h]

/-- If `M E = E N` and `E` has a left inverse, every eigenvalue of `N` is an eigenvalue of `M`
(complexified). -/
@[tmio T, powerlib_foundation] theorem spectrum_subset_of_mul_eq {M : Matrix X X ℝ}
    {N : Matrix Y Y ℝ} {E : Matrix X Y ℝ} (h : M * E = E * N) {L : Matrix Y X ℝ}
    (hL : L * E = 1) :
    spectrum ℂ (N.map (algebraMap ℝ ℂ)) ⊆ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
  intro μ hμ
  obtain ⟨v, hv, hNv⟩ := LTI.mem_spectrum_iff_exists_eigvec.1 hμ
  set Ec := E.map (algebraMap ℝ ℂ)
  have hLc : L.map (algebraMap ℝ ℂ) * Ec = 1 := by
    rw [← Matrix.map_mul, hL, Matrix.map_one _ (map_zero _) (map_one _)]
  have hc : M.map (algebraMap ℝ ℂ) * Ec = Ec * N.map (algebraMap ℝ ℂ) := by
    rw [← Matrix.map_mul, h, Matrix.map_mul]
  refine LTI.mem_spectrum_iff_exists_eigvec.2 ⟨Ec *ᵥ v, fun h0 => hv ?_, ?_⟩
  · rw [← Matrix.one_mulVec v, ← hLc, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  · rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hNv, Matrix.mulVec_smul]

/-- **The multipliers of an invariant subsystem.** With `A(t) E = E S(t)` and `E` left
invertible, every Floquet multiplier of `S` over `[0, T]` is one of `A`. -/
@[tmio T, powerlib_foundation] theorem spectrum_monodromy_subset_of_intertwine
    {A : ℝ → Matrix X X ℝ} {S : ℝ → Matrix Y Y ℝ} (hA : Continuous A) {M : ℝ}
    (hM : ∀ t, ‖A t‖ ≤ M) (hS : Continuous S) {E : Matrix X Y ℝ} (hE : ∀ t, A t * E = E * S t)
    {L : Matrix Y X ℝ} (hL : L * E = 1) {T : ℝ} (hT : 0 ≤ T) :
    spectrum ℂ ((monodromy S T 0).map (algebraMap ℝ ℂ)) ⊆
      spectrum ℂ ((monodromy A T 0).map (algebraMap ℝ ℂ)) := by
  refine spectrum_subset_of_mul_eq ?_ hL
  simp only [monodromy, zero_add]
  exact transition_mul_of_intertwine hA hM hS hE hT

/-- **The multipliers of a quotient subsystem.** With `R A(t) = S(t) R` and `R` right
invertible, every Floquet multiplier of `S` over `[0, T]` is one of `A`. -/
@[tmio T, powerlib_foundation] theorem spectrum_monodromy_subset_of_intertwine_left
    {A : ℝ → Matrix X X ℝ} {S : ℝ → Matrix Y Y ℝ} (hA : Continuous A) (hS : Continuous S)
    {M : ℝ} (hM : ∀ t, ‖S t‖ ≤ M) {R : Matrix Y X ℝ} (hR : ∀ t, R * A t = S t * R)
    {E : Matrix X Y ℝ} (hE : R * E = 1) {T : ℝ} (hT : 0 ≤ T) :
    spectrum ℂ ((monodromy S T 0).map (algebraMap ℝ ℂ)) ⊆
      spectrum ℂ ((monodromy A T 0).map (algebraMap ℝ ℂ)) := by
  have h := mul_transition_of_intertwine hA hS hM hR hT
  have ht : (transition A T 0)ᵀ * Rᵀ = Rᵀ * (transition S T 0)ᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, h]
  have hL : Eᵀ * Rᵀ = 1 := by rw [← Matrix.transpose_mul, hE, Matrix.transpose_one]
  have hsub := spectrum_subset_of_mul_eq ht hL
  intro μ hμ
  simp only [monodromy, zero_add] at hμ ⊢
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ ⊢
  have h1 := hsub (by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.transpose_map,
      Matrix.charpoly_transpose]
    exact hμ)
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.transpose_map,
    Matrix.charpoly_transpose] at h1
  exact h1

/-- **A real `2 × 2` matrix of determinant one has an eigenvalue with `|μ| ≥ 1`**: a real one for
`|tr| ≥ 2`, and `tr/2 ± j√(1 − tr²/4)` on the unit circle for `|tr| < 2`. -/
@[tmio T, powerlib_foundation] theorem exists_norm_ge_one_of_det_eq_one
    {P : Matrix (Fin 2) (Fin 2) ℝ} (h : P.det = 1) :
    ∃ μ ∈ spectrum ℂ (P.map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ := by
  rcases le_or_gt 2 |P.trace| with hle | hlt
  · obtain ⟨r, hr, hr1⟩ := exists_real_eig_of_le (P := P) (by rw [h]; norm_num; exact hle)
    exact ⟨r, hr, by rwa [Complex.norm_real, Real.norm_eq_abs]⟩
  · set τ := P.trace with hτ
    have hs : 0 ≤ 1 - τ ^ 2 / 4 := by
      have := abs_lt.1 hlt
      nlinarith
    set s := Real.sqrt (1 - τ ^ 2 / 4) with hsdef
    have hs2 : s ^ 2 = 1 - τ ^ 2 / 4 := Real.sq_sqrt hs
    refine ⟨⟨τ / 2, s⟩, mem_spectrum_iff_root.2 ?_, ?_⟩
    · rw [h]
      apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, ← hτ] <;> nlinarith
    · rw [Complex.norm_def, Complex.normSq_mk]
      have : τ / 2 * (τ / 2) + s * s = 1 := by nlinarith
      rw [this, Real.sqrt_one]

/-- **A conservative two-state subsystem excludes asymptotic stability.** Let `A` be continuous,
bounded, `T`-periodic (`T > 0`), and contain the `T`-periodic two-state subsystem `S` with
`tr S(t) ≡ 0` as an invariant subspace (`A E = E S`, `L E = 1`) or as a quotient
(`R A = S R`, `R E = 1`). Then `det Φ_S(T, 0) = 1` (Liouville), the monodromy of `A` has a
multiplier with `|μ| ≥ 1`, which lies on the unit circle if it is non-real (a multiplier of `S`:
`|μ|² = det Φ_S`), and it is not Schur stable. -/
@[tmio T, powerlib_foundation] theorem not_schurStable_of_trace_zero_subsystem {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hA : Continuous A)
    (hS : Continuous S) {T : ℝ} (hT : 0 < T) (hAP : Periodic A T) (hSP : Periodic S T)
    (htr : ∀ t, (S t).trace = 0) {E : Matrix (Fin n) (Fin 2) ℝ} {R : Matrix (Fin 2) (Fin n) ℝ}
    (hsub : ((∀ t, A t * E = E * S t) ∧ R * E = 1) ∨ ((∀ t, R * A t = S t * R) ∧ R * E = 1)) :
    (∃ μ ∈ spectrum ℂ ((monodromy A T 0).map (algebraMap ℝ ℂ)), 1 ≤ ‖μ‖ ∧
        (μ.im ≠ 0 → ‖μ‖ = 1)) ∧
      ¬ LTI.SchurStable (monodromy A T 0) := by
  have hdet : (monodromy S T 0).det = 1 := by
    rw [det_monodromy_of_trace hS hSP htr 0, zero_mul, Real.exp_zero]
  obtain ⟨μ, hμ, h1⟩ := exists_norm_ge_one_of_det_eq_one hdet
  have hμA : μ ∈ spectrum ℂ ((monodromy A T 0).map (algebraMap ℝ ℂ)) := by
    rcases hsub with ⟨hE, hRE⟩ | ⟨hR, hRE⟩
    · obtain ⟨M, hM⟩ := exists_bound_of_periodic hA hAP hT
      exact spectrum_monodromy_subset_of_intertwine hA hM hS hE hRE hT.le hμ
    · obtain ⟨M, hM⟩ := exists_bound_of_periodic hS hSP hT
      exact spectrum_monodromy_subset_of_intertwine_left hA hS hM hR hRE hT.le hμ
  have hu : μ.im ≠ 0 → ‖μ‖ = 1 := fun him => by
    have h2 := sq_norm_eq_det_of_im_ne_zero hμ him
    rw [hdet] at h2
    have h0 := norm_nonneg μ
    nlinarith
  refine ⟨⟨μ, hμA, h1, hu⟩, fun hs => ?_⟩
  obtain ⟨v, hv, hMv⟩ := LTI.mem_spectrum_iff_exists_eigvec.1 hμA
  exact absurd (hs μ v hv hMv) (not_lt.2 h1)

end powerlib.Periodic
