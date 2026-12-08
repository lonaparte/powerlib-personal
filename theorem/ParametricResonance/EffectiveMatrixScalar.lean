import theorem.ParametricResonance.EffectiveMatrixIdentification

/-! # Block cores: the third-order invariants when the first-order matrix is a multiple of `I`

`theorem/ParametricResonance/EffectiveMatrixIdentification.lean` shows that a near-identity change
`I + εW₁ + ε²W₂` of the critical rows changes the second- and third-order coefficients of the
critical block by `N ↦ N + T[M, W₁]`, `N₃ ↦ N₃ + [N, W₁] + T[M, W₂] − T W₁[M, W₁]`, keeps the four
quantities `tr N`, `mixedDet(M, N)`, `tr N₃`, `det N + T mixedDet(M, N₃)`
(`EffectiveMatrixIdentification.basis_invariants`), and that these four are complete when `M` is
not a multiple of `I` (`EffectiveMatrixIdentification.third_order_invariants_complete`). Its
Scope leaves `M = mI` open. Then every commutator with `M` vanishes and the change is
`N ↦ N`, `N₃ ↦ N₃ + [N, W₁]`:

* **`N` is an invariant** and, if `N` is not a multiple of `I`, `tr N₃` and `mixedDet(N, N₃)` are
  the remaining ones: `(N', N₃')` is reached from `(N, N₃)` exactly when `N' = N`,
  `tr N₃' = tr N₃` and `mixedDet(N, N₃') = mixedDet(N, N₃)`
  (`third_order_invariants_complete_scalar`, from
  `EffectiveMatrixIdentification.second_order_invariants_complete` applied to `N`).
* If also `N = nI`, nothing changes: `(N', N₃')` is reached exactly when `N' = N`, `N₃' = N₃`
  (`third_order_invariants_complete_scalar_scalar`).
* **The four general invariants are not complete for `M = mI`**
  (`scalar_invariants_incomplete`): for `N = diag(1, −1)`, `N' = [[0, 1], [1, 0]]`, `N₃ = N₃' = 0`
  the four quantities agree for every `m`, `T`, and no change reaches `(N', N₃')`.

Scope.
* Generic real `2 × 2` matrices, every `T` and `m`; the algebra of the change of basis of
  `EffectiveMatrixIdentification.basis_change_coefficients`, not the cores themselves.
* Not covered: the closed form of `W₂` (the base gives it through the harmonic recursion
  `HData.c2`).
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/EffectiveMatrixIdentification.lean`
(Scope: "for `M = mI` the change is `N ↦ N`, `N₃ ↦ N₃ + [N, W₁]` and the invariants are
different (not stated)"); Kato, *Perturbation Theory for Linear Operators*, Ch. II (the
reduction process).

Results.
* **`third_order_invariants_complete_scalar`**, **`third_order_invariants_complete_scalar_scalar`**,
  **`scalar_invariants_incomplete`**.

Corrections.
None: closes an open item.

Family and connection conclusions.
None: algebra of `2 × 2` matrices.
-/

noncomputable section

namespace powerlib.ParametricResonance.EffectiveMatrixScalar

open Matrix
open Boundary (mixedDet)
open EffectiveMatrixIdentification (second_order_invariants_complete)

/-- A multiple of `I` commutes with every matrix. -/
@[tmio T, powerlib_foundation] private theorem scalar_comm (m : ℝ)
    (W : Matrix (Fin 2) (Fin 2) ℝ) : (m • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * W -
      W * (m • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, sub_self]

/-- **Third-order invariants for `M = mI`, `N` not a multiple of `I`.** With `M = mI`, a change
`I + εW₁ + ε²W₂` takes `(N, N₃)` to `(N', N₃')` exactly when `N' = N`, `tr N₃' = tr N₃` and
`mixedDet(N, N₃') = mixedDet(N, N₃)`. -/
@[tmio T, powerlib_foundation] theorem third_order_invariants_complete_scalar (T m : ℝ)
    {N : Matrix (Fin 2) (Fin 2) ℝ} (hN : N 0 1 ≠ 0 ∨ N 1 0 ≠ 0 ∨ N 0 0 ≠ N 1 1)
    (N₃ N' N₃' : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃ W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ,
        N' = N + T • ((m • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * W₁ - W₁ * (m • 1)) ∧
        N₃' = N₃ + (N * W₁ - W₁ * N) + T • ((m • 1) * W₂ - W₂ * (m • 1)) -
          T • (W₁ * ((m • 1) * W₁ - W₁ * (m • 1)))) ↔
      N' = N ∧ N₃'.trace = N₃.trace ∧ mixedDet N N₃' = mixedDet N N₃ := by
  simp only [scalar_comm, smul_zero, add_zero, mul_zero, sub_zero]
  have h := second_order_invariants_complete one_ne_zero hN N₃ N₃'
  simp only [one_smul] at h
  constructor
  · rintro ⟨W₁, -, hN', hN₃'⟩
    exact ⟨hN', h.mpr ⟨W₁, hN₃'⟩⟩
  · rintro ⟨hN', htr, hmd⟩
    obtain ⟨W, hW⟩ := h.mp ⟨htr, hmd⟩
    exact ⟨W, 0, hN', hW⟩

/-- **Third-order invariants for `M = mI`, `N = nI`.** Every change leaves `(N, N₃)` fixed. -/
@[tmio T, powerlib_foundation] theorem third_order_invariants_complete_scalar_scalar (T m n : ℝ)
    (N₃ N' N₃' : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃ W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ,
        N' = n • 1 + T • ((m • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * W₁ - W₁ * (m • 1)) ∧
        N₃' = N₃ + ((n • 1) * W₁ - W₁ * (n • 1)) + T • ((m • 1) * W₂ - W₂ * (m • 1)) -
          T • (W₁ * ((m • 1) * W₁ - W₁ * (m • 1)))) ↔
      N' = n • 1 ∧ N₃' = N₃ := by
  simp only [scalar_comm, smul_zero, add_zero, mul_zero, sub_zero]
  constructor
  · rintro ⟨-, -, h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨0, 0, h1, h2⟩

/-- **The four general invariants do not suffice for `M = mI`.** For `N = diag(1, −1)`,
`N' = [[0, 1], [1, 0]]` and `N₃ = N₃' = 0`: `tr`, `mixedDet` with `mI`, `tr N₃` and
`det N + T mixedDet(mI, N₃)` agree, and no change `I + εW₁ + ε²W₂` takes `(N, N₃)` to
`(N', N₃')` (it would fix `N`). -/
@[tmio T, powerlib_foundation] theorem scalar_invariants_incomplete (T m : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := m • 1
    let N : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let N' : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    (N'.trace = N.trace ∧ mixedDet M N' = mixedDet M N ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ).trace = (0 : Matrix (Fin 2) (Fin 2) ℝ).trace ∧
      N'.det + T * mixedDet M 0 = N.det + T * mixedDet M 0) ∧
    ¬ ∃ W₁ W₂ : Matrix (Fin 2) (Fin 2) ℝ, N' = N + T • (M * W₁ - W₁ * M) ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 + (N * W₁ - W₁ * N) + T • (M * W₂ - W₂ * M) -
        T • (W₁ * (M * W₁ - W₁ * M)) := by
  intro M N N'
  refine ⟨⟨?_, ?_, rfl, ?_⟩, ?_⟩
  · simp [N, N', Matrix.trace_fin_two]
  · simp [M, N, N', mixedDet, Matrix.trace_fin_two]
  · simp [N, N', Matrix.det_fin_two]
  · rintro ⟨W₁, -, h, -⟩
    rw [scalar_comm, smul_zero, add_zero] at h
    have := congrFun (congrFun h 0) 0
    simp [N, N'] at this

end powerlib.ParametricResonance.EffectiveMatrixScalar
