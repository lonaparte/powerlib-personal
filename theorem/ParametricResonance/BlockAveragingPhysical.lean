import theorem.ParametricResonance.BlockAveraging

/-! # First-order averaging around a critical point, in physical coordinates

`BlockAveraging` proves the 2:1 averaging criterion for a system in real modal form. A physical
family is instead `A₀(ε) = A₀c + ε A₀'`: a critical matrix with the pair `±jω/2` and a stable
remainder, plus an `O(ε)` change (damping, detuning) that need not be in modal form, and, along a
real forced orbit, an `O(ε²)` remainder. This file transports the block criterion to physical
coordinates through a constant real similarity, and constructs that similarity for three-state
cores from their eigenvectors. The result reads: with `λ₁ = u A₀' r` and `g = u A₁ r̄`
(`u r = 1`), `Re λ₁ < 0`, `|g/2| < |λ₁|` gives Floquet stability and `|λ₁| < |g/2|` Floquet
instability of `A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² R_ε(t)` for all small `ε > 0`.

Scope.
* Linear time-periodic systems `ẋ = (A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² R_ε(t)) x` (`physJ`) on
  any finite state space; `R_ε` continuous for each `ε ∈ (0, ε₁]` and `‖R_ε(t)‖ ≤ C_R` there
  (`R_ε = 0`: the first-order variational matrix). The modal coordinates `P`, `Q = P⁻¹` are
  hypotheses (`Q A₀c P = diag(complexSymm(0, ω/2), A_s)`) and the stable block enters through
  the spectral radius `ρ(e^{TA_s}) < 1` (`T = 2π/ω`), as in `BlockAveraging`; `StableBasis`
  constructs `P`, `Q` from the critical eigenvectors.
* `modal_of_basis` builds `P`, `Q` from right/left eigenvectors of `jΩ` and a basis of an
  invariant complement; `stable_modal_three` does so for three states with a real pole `λ₃ < 0`,
  where `‖e^{Tλ₃}‖ = e^{λ₃T} < 1` (`norm_expS_one`) gives `ρ < 1`
  (`spectralRadius_expS_fin_one_lt_one`).
* The forced orbit itself is constructed in `ForcedOrbit` (composition: `ForcedOrbitFloquet`).

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07, "五类构网型变流器参数振荡的
统一元素级比较：A₀、A₁ 与 Γ") §2.1–§2.2 (`J_p = A₀ + ε Re{A₁ e^{jω_p t}}` along the forced
trajectory, `g_m = l_mᴴ A₁ r_m*`, first-order averaging, `σ_m`, `Δ_m`), [8, 9] of that report.

Results.
* `modReal_conj`, `conjAlgEquiv`, `transition_conj`, `eig_conj`, `spectrum_conj`, `expS_conj` — a
  constant real similarity conjugates the modulation, the transition matrix
  (`Periodic.transition_frame`), the eigenpairs, the Floquet multipliers (`AlgEquiv.spectrum_eq`)
  and the matrix exponential (`exp_conj`: `e^{P B Q} = P e^B Q` for rectangular `P Q = I`,
  `Q P = I` over any `RCLike` field, from `NormedSpace.map_exp`; also used for complex modal
  coordinates in `CombinationAveraging`); `pump_conj`, `shift_conj` — `g = u A₁ r̄` and
  `λ₁ = u A₀' r = a + jb` in physical coordinates (`physLeft`, `physRight`).
* `physJ`, `physJ_eq`, `modal_remainder`, `monodromy_physJ`, `spectrum_monodromy_physJ`,
  `physical_stable`, `physical_unstable` — the criterion in physical coordinates, from
  `BlockAveraging.averagingN_stable`, `averagingN_unstable` with `s = d = 0`, `B = Q A₀' P`.
* `real_right_of_cast`, `real_left_of_cast` — a real eigenvector of a real eigenvalue of the
  complexified matrix is a real eigenvector.
* `real_right_eig`, `real_left_eig`, `critP`, `critQ`, `crit_real` — the critical pair in real
  form: `[2 Re u; 2 Im u][Re r, −Im r] = I` (the real form of `u r = 1`, `u r̄ = 0`) and the
  intertwining relations with `complexSymm(0, Ω)`.
* `basisP`, `basisQ`, `modal_of_basis` — modal coordinates from `r`, `u` (`u r = 1`) and a basis
  `W` of an invariant complement with left inverse `W'` annihilating the pair (`A W = W A_s`,
  `W' W = I`, `u W = 0`, `W' r = 0`).
* `norm_expS_one`, `spectralRadius_expS_fin_one_lt_one`, `modalP`, `modalQ`, `modal_three`,
  `stable_modal_three`, `three_stable`, `three_unstable` — three-state cores from their
  eigen-data (the end-to-end orbit statements of a three-state model compose `stable_modal_three`
  with `ForcedOrbit.orbit_floquet_stable` and its smooth and port forms), and the inclusion half
  of `spectrum_conj` with only `Q P = I` is `Periodic.spectrum_subset_of_mul_eq` with `E = P`,
  `L = Q`, since `(P M Q) P = P M`.

Corrections.
None: the first-order 2:1 criterion of §2.2 holds for the complete system in physical coordinates,
with `σ = −ε Re(u A₀' r)` and `ω/2 − Ω = −ε Im(u A₀' r)` the first-order damping and detuning,
and an `O(ε²)` remainder does not change it.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.BlockAveraging
open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator
open Transform (complexSymm)
open TwoToOne (modReal left right)

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ### Physical coordinates: a constant real similarity -/

/-- The conjugation `M ↦ P M Q` by rectangular `P`, `Q` with `P Q = I`, `Q P = I`, as an algebra
equivalence. -/
def conjAlgEquiv {K V W : Type*} [CommRing K] [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {P : Matrix V W K} {Q : Matrix W V K} (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    Matrix W W K ≃ₐ[K] Matrix V V K where
  toFun M := P * M * Q
  invFun N := Q * N * P
  left_inv M := by
    dsimp only
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul, Matrix.mul_assoc, hQP,
      Matrix.mul_one]
  right_inv N := by
    dsimp only
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul, Matrix.mul_assoc, hPQ,
      Matrix.mul_one]
  map_mul' M N := by
    rw [show P * M * Q * (P * N * Q) = P * M * (Q * P) * N * Q by simp only [Matrix.mul_assoc],
      hQP, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPQ,
      ← Algebra.algebraMap_eq_smul_one]

section Physical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The physical variational matrix `A₀c + ε (A₀' + Re{A₁ e^{jωt}}) + ε² R_ε(t)`: a critical state
matrix `A₀c`, its `O(ε)` change `A₀'` (damping and detuning), the modulation and an `O(ε²)`
remainder. -/
def physJ (A0c A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ)
    (ω ε t : ℝ) : Matrix X X ℝ :=
  A0c + ε • (A0' + modReal A1 ω t) + ε ^ 2 • Rm ε t

omit [Fintype Y] [DecidableEq Y] [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem modReal_conj (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (A : Matrix X X ℂ) (ω t : ℝ) [Fintype Y] :
    Q * modReal A ω t * P =
      modReal (Q.map (algebraMap ℝ ℂ) * A * P.map (algebraMap ℝ ℂ)) ω t := by
  ext i j
  simp [modReal, NormalForm.pumpRe, Matrix.mul_apply, Complex.re_sum, Complex.im_sum,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- A constant real similarity `P, Q = P⁻¹` conjugates the transition matrix: `P Φ_F(t, 0) Q`
solves `Ẏ = P F Q Y` (`Periodic.transition_frame` with the zero standard form). -/
@[tmio T, powerlib_foundation] theorem transition_conj {F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    (hF : Continuous F) {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {T : ℝ} (hT : 0 ≤ T) :
    Periodic.transition (fun t => P * F t * Q) T 0 = P * Periodic.transition F T 0 * Q := by
  set φ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ →L[ℝ] Matrix X X ℝ :=
    LinearMap.toContinuousLinearMap (conjAlgEquiv hPQ hQP).toLinearMap
  have h := Periodic.transition_frame (F := fun _ => 0)
    (Ψ := fun t => φ (Periodic.transition F t 0))
    ((continuous_const.matrix_mul hF).matrix_mul continuous_const) continuous_const hT
    (fun t _ => φ.hasFDerivAt.comp_hasDerivAt t (Dynamics.stm_hasDerivAt hF t 0))
    (fun t _ => by
      show P * (F t * Periodic.transition F t 0) * Q + P * Periodic.transition F t 0 * Q * 0 =
        P * F t * Q * (P * Periodic.transition F t 0 * Q)
      rw [Matrix.mul_zero, add_zero]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul])
    (by
      show P * Periodic.transition F 0 0 * Q = 1
      simp [LinearSystems.stateTransitionMatrix_self, hPQ])
  rw [Periodic.transition_const _ hT, sub_zero, smul_zero, NormedSpace.exp_zero,
    Matrix.mul_one] at h
  exact h

/-- A physical eigenpair of `P M Q` gives a modal eigenpair of `M`. -/
@[tmio T, powerlib_foundation] theorem eig_conj {P : Matrix X (Fin 2 ⊕ Y) ℝ}
    {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    {M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {μ : ℂ} {v : X → ℂ} (hv : v ≠ 0)
    (h : (P * M * Q).map (algebraMap ℝ ℂ) *ᵥ v = μ • v) :
    Q.map (algebraMap ℝ ℂ) *ᵥ v ≠ 0 ∧
      M.map (algebraMap ℝ ℂ) *ᵥ (Q.map (algebraMap ℝ ℂ) *ᵥ v) =
        μ • (Q.map (algebraMap ℝ ℂ) *ᵥ v) := by
  have hPQc : P.map (algebraMap ℝ ℂ) * Q.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hPQ, Matrix.map_one _ (map_zero _) (map_one _)]
  have hQPc : Q.map (algebraMap ℝ ℂ) * P.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hQP, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [Matrix.map_mul, Matrix.map_mul] at h
  constructor
  · intro h0
    apply hv
    rw [← Matrix.one_mulVec v, ← hPQc, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  · calc M.map (algebraMap ℝ ℂ) *ᵥ (Q.map (algebraMap ℝ ℂ) *ᵥ v)
        = (Q.map (algebraMap ℝ ℂ) * P.map (algebraMap ℝ ℂ)) *ᵥ
            (M.map (algebraMap ℝ ℂ) *ᵥ (Q.map (algebraMap ℝ ℂ) *ᵥ v)) := by
          rw [hQPc, Matrix.one_mulVec]
      _ = Q.map (algebraMap ℝ ℂ) *ᵥ ((P.map (algebraMap ℝ ℂ) * M.map (algebraMap ℝ ℂ) *
            Q.map (algebraMap ℝ ℂ)) *ᵥ v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = μ • (Q.map (algebraMap ℝ ℂ) *ᵥ v) := by rw [h, Matrix.mulVec_smul]

/-- The Floquet multipliers are invariant under a constant real similarity. -/
@[tmio T, powerlib_foundation] theorem spectrum_conj {P : Matrix X (Fin 2 ⊕ Y) ℝ}
    {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    spectrum ℂ ((P * M * Q).map (algebraMap ℝ ℂ)) = spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
  have hPQc : P.map (algebraMap ℝ ℂ) * Q.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hPQ, Matrix.map_one _ (map_zero _) (map_one _)]
  have hQPc : Q.map (algebraMap ℝ ℂ) * P.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hQP, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [Matrix.map_mul, Matrix.map_mul]
  exact AlgEquiv.spectrum_eq (conjAlgEquiv hPQc hQPc) _

/-- Conjugation by rectangular `P`, `Q` with `P Q = I`, `Q P = I` commutes with the matrix
exponential over any `RCLike` field: `e^{P B Q} = P e^B Q` (`NormedSpace.map_exp` along
`conjAlgEquiv`). -/
@[tmio T, powerlib_foundation] theorem exp_conj {K V W : Type*} [RCLike K] [Fintype V]
    [DecidableEq V] [Fintype W] [DecidableEq W] {P : Matrix V W K} {Q : Matrix W V K}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (B : Matrix W W K) :
    NormedSpace.exp (P * B * Q) = P * NormedSpace.exp B * Q := by
  have hc : Continuous (conjAlgEquiv hPQ hQP) := by
    show Continuous fun M => P * M * Q
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact (NormedSpace.map_exp (conjAlgEquiv hPQ hQP) hc B).symm

/-- A constant real similarity conjugates the matrix exponential: `Q A P = B` gives
`e^{tA} = P e^{tB} Q` (`exp_conj`). -/
@[tmio T, powerlib_foundation] theorem expS_conj {P : Matrix X (Fin 2 ⊕ Y) ℝ}
    {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1) {A : Matrix X X ℝ}
    {B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} (hA : Q * A * P = B) (t : ℝ) :
    expS A t = P * expS B t * Q := by
  have hA' : A = P * B * Q := by
    rw [← hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul, Matrix.mul_assoc,
      hPQ, Matrix.mul_one]
  rw [expS, expS, hA', show t • (P * B * Q) = P * (t • B) * Q by
    rw [Matrix.mul_smul, Matrix.smul_mul]]
  exact exp_conj hPQ hQP _

/-- The physical left eigenvector `u = (ℓ, 0) Q` of the critical pair. -/
def physLeft (Q : Matrix (Fin 2 ⊕ Y) X ℝ) : X → ℂ :=
  Sum.elim left 0 ᵥ* Q.map (algebraMap ℝ ℂ)

/-- The physical right eigenvector `r = P (r₀, 0)` of the critical pair. -/
def physRight (P : Matrix X (Fin 2 ⊕ Y) ℝ) : X → ℂ :=
  P.map (algebraMap ℝ ℂ) *ᵥ Sum.elim right 0

omit [DecidableEq X] [DecidableEq Y] in
/-- The pump coefficient is invariant: the critical block of `Q A₁ P` pumps with `g = u A₁ r̄`. -/
@[tmio T, powerlib_foundation] theorem pump_conj (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (A1 : Matrix X X ℂ) :
    Element.pump (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)).toBlocks₁₁ left right =
      physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) := by
  rw [physLeft, physRight, ← Modal.complexify_mulVec_star, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp [Element.pump, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.toBlocks₁₁,
    Matrix.mul_assoc]

omit [DecidableEq X] [DecidableEq Y] in
/-- The first-order eigenvalue shift: `u A₀' r = a + jb` with `a = shiftRe`, `b = shiftIm` of
`Q A₀' P`. -/
@[tmio T, powerlib_foundation] theorem shift_conj (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (A0' : Matrix X X ℝ) :
    physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P) =
      (shiftRe (Q * A0' * P) : ℂ) + (shiftIm (Q * A0' * P) : ℂ) * I := by
  rw [physLeft, physRight, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.map_mul, ← Matrix.map_mul]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, shiftRe, shiftIm, Matrix.toBlocks₁₁,
    left, right, Fin.sum_univ_two]
  ring_nf
  simp [I_sq]
  ring

omit [DecidableEq Y] in
/-- In modal coordinates the physical system is `fullN 0 0` with `A = Q A₁ P`, `B = Q A₀' P` and
the remainder `Q R_ε P`. -/
@[tmio T, powerlib_foundation] theorem physJ_eq {ω : ℝ} {P : Matrix X (Fin 2 ⊕ Y) ℝ}
    {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1) {A0c : Matrix X X ℝ} {As : Matrix Y Y ℝ}
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) (ε t : ℝ) :
    physJ A0c A0' A1 Rm ω ε t = P * fullN 0 0 ω As
      (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)
      (fun ε t => Q * Rm ε t * P) ε t * Q := by
  have hc : ∀ M : Matrix X X ℝ, P * (Q * M * P) * Q = M := fun M => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul, Matrix.mul_assoc, hPQ,
      Matrix.mul_one]
  have hb : complexSymm (-(ε * 0)) (ω / 2 - ε * 0) = complexSymm (0 : ℝ) (ω / 2) := by simp
  rw [fullN, hb, ← hA0, ← modReal_conj, physJ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hc, smul_add]
  abel

@[tmio T, powerlib_foundation] theorem modal_remainder {P : Matrix X (Fin 2 ⊕ Y) ℝ}
    {Q : Matrix (Fin 2 ⊕ Y) X ℝ} {Rm : ℝ → ℝ → Matrix X X ℝ} {ε1 CR : ℝ}
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) :
    (∀ ε, 0 < ε → ε ≤ ε1 → Continuous (fun t => Q * Rm ε t * P)) ∧
      ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Q * Rm ε t * P‖ ≤ ‖Q‖ * CR * ‖P‖ := by
  refine ⟨fun ε h0 h1 => (continuous_const.matrix_mul (hRc ε h0 h1)).matrix_mul continuous_const,
    fun ε h0 h1 t => ?_⟩
  calc ‖Q * Rm ε t * P‖ ≤ ‖Q * Rm ε t‖ * ‖P‖ := Matrix.linfty_opNorm_mul _ _
    _ ≤ ‖Q‖ * ‖Rm ε t‖ * ‖P‖ :=
        mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ‖Q‖ * CR * ‖P‖ := by gcongr; exact hRb ε h0 h1 t

/-- The monodromy of the physical system is the conjugate `P Φ Q` of that of the modal one. -/
@[tmio T, powerlib_foundation] theorem monodromy_physJ {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} {As : Matrix Y Y ℝ}
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ε : ℝ} (hRc : Continuous (Rm ε)) :
    Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) 0 =
      P * Periodic.monodromy (fullN 0 0 ω As
        (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)
        (fun ε t => Q * Rm ε t * P) ε) (2 * Real.pi / ω) 0 * Q := by
  have hfun : physJ A0c A0' A1 Rm ω ε = fun t => P * fullN 0 0 ω As
      (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)
      (fun ε t => Q * Rm ε t * P) ε t * Q :=
    funext fun t => physJ_eq hPQ hA0 A0' A1 Rm ε t
  rw [hfun, Periodic.monodromy, zero_add,
    transition_conj (continuous_fullN _ _ _ _ _ _ _ _
      ((continuous_const.matrix_mul hRc).matrix_mul continuous_const)) hPQ hQP (by positivity),
    Periodic.monodromy, zero_add]

/-- On `(0, ε₁]` the monodromy of the physical system is the conjugate of that of the modal one,
so both have the same Floquet multipliers. -/
@[tmio T, powerlib_foundation] theorem spectrum_monodromy_physJ {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} {As : Matrix Y Y ℝ}
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ε : ℝ} (hRc : Continuous (Rm ε)) :
    spectrum ℂ ((Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) 0).map
        (algebraMap ℝ ℂ)) =
      spectrum ℂ ((Periodic.monodromy (fullN 0 0 ω As
        (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)
        (fun ε t => Q * Rm ε t * P) ε) (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)) := by
  rw [monodromy_physJ hω hPQ hQP hA0 A0' A1 Rm hRc, spectrum_conj hPQ hQP]

/-- First-order averaging in physical coordinates, stability. The critical state matrix `A₀c`
has the pair `±jω/2` and a stable remainder `A_s` in real modal coordinates `P`, `Q = P⁻¹`
(`Q A₀c P = diag(complexSymm(0, ω/2), A_s)`); `u = (ℓ, 0) Q`, `r = P (r₀, 0)` are the
eigenvectors (`u r = 1`). With the first-order eigenvalue shift `λ₁ = u A₀' r` (so
`σ = −ε Re λ₁`, `ω/2 − Ω = −ε Im λ₁`) and the pump `g = u A₁ r̄`: if `Re λ₁ < 0` and
`|g/2| < |λ₁|`, every Floquet multiplier of `A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² R_ε(t)` lies
inside the unit circle for all small `ε > 0`, for every remainder `R_ε` continuous and bounded
uniformly in small `ε`. -/
@[tmio T, powerlib_foundation] theorem physical_stable {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR)
    (hs : (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re < 0)
    (hg : ‖physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2‖ ^ 2 <
      ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
      (Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  have hn : ‖(shiftRe (Q * A0' * P) : ℂ) + (shiftIm (Q * A0' * P) : ℂ) * I‖ ^ 2 =
      shiftRe (Q * A0' * P) ^ 2 + shiftIm (Q * A0' * P) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  rw [shift_conj] at hs hg
  rw [hn, ← pump_conj] at hg
  have hs' : 0 < 0 - shiftRe (Q * A0' * P) := by simp at hs; linarith
  have hg' : ‖Element.pump (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)).toBlocks₁₁
      left right / 2‖ ^ 2 < (0 - shiftRe (Q * A0' * P)) ^ 2 + (0 - shiftIm (Q * A0' * P)) ^ 2 := by
    simpa using hg
  obtain ⟨hRc', hRb'⟩ := modal_remainder (P := P) (Q := Q) hRc hRb
  have h := averagingN_stable hω As _ _ (fun ε t => Q * Rm ε t * P) hε1 hRc' hRb' hs' hg' hρ
  filter_upwards [h, Ioo_mem_nhdsGT hε1] with ε hε ⟨hε0, hεe⟩
  intro μ v hv hμ
  have hmem := LTI.mem_spectrum_iff_exists_eigvec.2 ⟨v, hv, hμ⟩
  rw [spectrum_monodromy_physJ hω hPQ hQP hA0 A0' A1 Rm (hRc ε hε0 hεe.le)] at hmem
  obtain ⟨w, hw, hw'⟩ := LTI.mem_spectrum_iff_exists_eigvec.1 hmem
  exact hε μ w hw hw'

/-- First-order averaging in physical coordinates, parametric instability: with
`|λ₁| < |g/2|` (`λ₁ = u A₀' r`, `g = u A₁ r̄`) the physical system
`A₀c + ε(A₀' + Re{A₁ e^{jωt}}) + ε² R_ε(t)` is Floquet unstable for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem physical_unstable {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR)
    (hg : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 <
      ‖physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2‖ ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) := by
  have hn : ‖(shiftRe (Q * A0' * P) : ℂ) + (shiftIm (Q * A0' * P) : ℂ) * I‖ ^ 2 =
      shiftRe (Q * A0' * P) ^ 2 + shiftIm (Q * A0' * P) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  rw [shift_conj, hn, ← pump_conj] at hg
  have hg' : (0 - shiftRe (Q * A0' * P)) ^ 2 + (0 - shiftIm (Q * A0' * P)) ^ 2 <
      ‖Element.pump (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)).toBlocks₁₁
        left right / 2‖ ^ 2 := by
    simpa using hg
  obtain ⟨hRc', hRb'⟩ := modal_remainder (P := P) (Q := Q) hRc hRb
  have h := averagingN_unstable hω As _ _ (fun ε t => Q * Rm ε t * P) hε1 hRc' hRb' hg' hρ
  filter_upwards [h, Ioo_mem_nhdsGT hε1] with ε hε ⟨hε0, hεe⟩
  obtain ⟨ρ, hρ, hn1⟩ := hε
  refine ⟨ρ, ?_, hn1⟩
  rwa [spectrum_monodromy_physJ hω hPQ hQP hA0 A0' A1 Rm
    (hRc ε hε0 hεe.le)]

end Physical

/-! ### Modal coordinates from the eigenvectors -/

section Modal

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- Real and imaginary parts of a right eigenvector of `jΩ`: `A x = −Ω y`, `A y = Ω x`
(`Criteria.mulVec_re_im_of_eigenpair` at `μ = jΩ`). -/
@[tmio T, powerlib_foundation] theorem real_right_eig {A : Matrix X X ℝ} {r : X → ℂ} {Ω : ℝ}
    (hr : A.map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r) :
    A *ᵥ (fun k => (r k).re) = -Ω • (fun k => (r k).im) ∧
      A *ᵥ (fun k => (r k).im) = Ω • (fun k => (r k).re) := by
  simpa using Criteria.mulVec_re_im_of_eigenpair hr

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- Real and imaginary parts of a left eigenvector of `jΩ`: `p A = −Ω q`, `q A = Ω p`
(`Criteria.mulVec_re_im_of_eigenpair` for `Aᵀ` at `μ = jΩ`). -/
@[tmio T, powerlib_foundation] theorem real_left_eig {A : Matrix X X ℝ} {u : X → ℂ} {Ω : ℝ}
    (hu : u ᵥ* A.map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) :
    (fun k => (u k).re) ᵥ* A = -Ω • (fun k => (u k).im) ∧
      (fun k => (u k).im) ᵥ* A = Ω • (fun k => (u k).re) := by
  have hu' : Aᵀ.map (algebraMap ℝ ℂ) *ᵥ u = ((Ω : ℂ) * I) • u := by
    rw [Matrix.transpose_map, Matrix.mulVec_transpose, hu]
  simpa [Matrix.mulVec_transpose] using Criteria.mulVec_re_im_of_eigenpair hu'

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- A real right eigenvector of the complexified matrix with a real eigenvalue is a real
eigenvector. -/
@[tmio T, powerlib_foundation] theorem real_right_of_cast {A : Matrix X X ℝ} {w : X → ℝ} {l : ℝ}
    (h : A.map (algebraMap ℝ ℂ) *ᵥ (fun i => (w i : ℂ)) = (l : ℂ) • (fun i => (w i : ℂ))) :
    A *ᵥ w = l • w := by
  funext i
  simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re (congrFun h i)

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- A real left eigenvector of the complexified matrix with a real eigenvalue is a real
eigenvector. -/
@[tmio T, powerlib_foundation] theorem real_left_of_cast {A : Matrix X X ℝ} {w : X → ℝ} {l : ℝ}
    (h : (fun i => (w i : ℂ)) ᵥ* A.map (algebraMap ℝ ℂ) = (l : ℂ) • (fun i => (w i : ℂ))) :
    w ᵥ* A = l • w := by
  funext i
  simpa [Matrix.vecMul, dotProduct, Complex.re_sum] using congrArg Complex.re (congrFun h i)

/-- `[Re r, −Im r]`. -/
def critP (r : X → ℂ) : Matrix X (Fin 2) ℝ := Matrix.of fun i j => ![(r i).re, -(r i).im] j

/-- `[2 Re u; 2 Im u]`. -/
def critQ (u : X → ℂ) : Matrix (Fin 2) X ℝ := Matrix.of fun i j => ![2 * (u j).re, 2 * (u j).im] i

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- The critical pair in real form: `[2 Re u; 2 Im u] [Re r, −Im r] = I` (the real form of
`u r = 1` and `u r̄ = 0`, `Element.dotProduct_star_eq_zero`),
`[2 Re u; 2 Im u] A = complexSymm(0, Ω) [2 Re u; 2 Im u]` and
`A [Re r, −Im r] = [Re r, −Im r] complexSymm(0, Ω)`. -/
@[tmio T, powerlib_foundation] theorem crit_real {A : Matrix X X ℝ} {Ω : ℝ} (hΩ : Ω ≠ 0)
    {r u : X → ℂ} (hr : A.map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* A.map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1) :
    critQ u * critP r = 1 ∧ critQ u * A = complexSymm 0 Ω * critQ u ∧
      A * critP r = critP r * complexSymm 0 Ω := by
  obtain ⟨hx, hy⟩ := real_right_eig hr
  obtain ⟨hp, hq⟩ := real_left_eig hu
  have h0 := Element.dotProduct_star_eq_zero (lam := (Ω : ℂ) * I) hr hu (by simpa using hΩ)
  have h1 := congrArg Complex.re hur
  have h2 := congrArg Complex.im hur
  have h3 := congrArg Complex.re h0
  have h4 := congrArg Complex.im h0
  simp only [dotProduct, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Pi.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im, Complex.zero_re, Complex.zero_im, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [critQ, critP, Matrix.mul_apply, mul_assoc, ← Finset.mul_sum] <;> linarith
  · ext a k
    have hpk := congrFun hp k
    have hqk := congrFun hq k
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hpk hqk
    fin_cases a <;> simp [critQ, Matrix.mul_apply, Fin.sum_univ_two, complexSymm,
      ← Finset.mul_sum, mul_assoc] <;> linarith
  · ext i b
    have hxi := congrFun hx i
    have hyi := congrFun hy i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hxi hyi
    fin_cases b <;> simp [critP, Matrix.mul_apply, complexSymm, Fin.sum_univ_two]
      at hxi hyi ⊢ <;> linarith

/-- `P = [Re r, −Im r | W]`. -/
def basisP (r : X → ℂ) (W : Matrix X Y ℝ) : Matrix X (Fin 2 ⊕ Y) ℝ :=
  Matrix.fromCols (critP r) W

/-- `Q = [2 Re u; 2 Im u; W']`. -/
def basisQ (u : X → ℂ) (W' : Matrix Y X ℝ) : Matrix (Fin 2 ⊕ Y) X ℝ :=
  Matrix.fromRows (critQ u) W'

/-- Modal coordinates of any real matrix with the simple pair `±jΩ` (eigenvectors `r`, `u`,
`u r = 1`) and an invariant complement spanned by `W` (`A W = W A_s`) with left inverse `W'`
(`W' W = I`) annihilating the critical pair (`u W = 0`, `W' r = 0`): `Q P = I`, `P Q = I`,
`Q A P = diag(complexSymm(0, Ω), A_s)`, `(ℓ, 0) Q = u`, `P (r₀, 0) = r`. -/
@[tmio T, powerlib_foundation] theorem modal_of_basis (e : X ≃ Fin 2 ⊕ Y) {A : Matrix X X ℝ}
    {Ω : ℝ} (hΩ : Ω ≠ 0) {r u : X → ℂ}
    (hr : A.map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* A.map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    {W : Matrix X Y ℝ} {W' : Matrix Y X ℝ} {As : Matrix Y Y ℝ} (hW : A * W = W * As)
    (hWW : W' * W = 1) (huW : u ᵥ* W.map (algebraMap ℝ ℂ) = 0)
    (hWr : W'.map (algebraMap ℝ ℂ) *ᵥ r = 0) :
    basisQ u W' * basisP r W = 1 ∧ basisP r W * basisQ u W' = 1 ∧
      basisQ u W' * A * basisP r W = fromBlocks (complexSymm 0 Ω) 0 0 As ∧
      physLeft (basisQ u W') = u ∧ physRight (basisP r W) = r := by
  obtain ⟨hQP1, -, hAPc⟩ := crit_real hΩ hr hu hur
  have hQW : critQ u * W = 0 := by
    ext a l
    have h1 := congrArg Complex.re (congrFun huW l)
    have h2 := congrArg Complex.im (congrFun huW l)
    simp [Matrix.vecMul, dotProduct, Complex.re_sum, Complex.im_sum] at h1 h2
    fin_cases a <;> simp [critQ, Matrix.mul_apply, mul_assoc, ← Finset.mul_sum, h1, h2]
  have hWP : W' * critP r = 0 := by
    ext k b
    have h1 := congrArg Complex.re (congrFun hWr k)
    have h2 := congrArg Complex.im (congrFun hWr k)
    simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum] at h1 h2
    fin_cases b <;> simp [critP, Matrix.mul_apply, h1, h2]
  have hQP : basisQ u W' * basisP r W = 1 := by
    rw [basisQ, basisP, Matrix.fromRows_mul_fromCols, hQP1, hQW, hWP, hWW, fromBlocks_one]
  refine ⟨hQP, (Matrix.mul_eq_one_comm_of_equiv e.symm).1 hQP, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, basisP, Matrix.mul_fromCols, hAPc, hW, basisQ,
      Matrix.fromRows_mul_fromCols, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hQP1, hQW, hWP, hWW]
    simp
  · funext k
    simp only [physLeft, basisQ, Matrix.fromRows_map, Matrix.sumElim_vecMul_fromRows,
      Matrix.zero_vecMul, add_zero]
    simp [critQ, Matrix.vecMul, dotProduct, Fin.sum_univ_two, left]
    apply Complex.ext <;> simp
  · funext k
    simp only [physRight, basisP, Matrix.fromCols_map, Matrix.fromCols_mulVec_sumElim,
      Matrix.mulVec_zero, add_zero]
    simp [critP, Matrix.mulVec, dotProduct, Fin.sum_univ_two, right]

/-- The stable block of a real pole contracts over one period: `‖e^{Tλ₃}‖ = e^{λ₃ T}`. -/
@[tmio T, powerlib_foundation] theorem norm_expS_one (l3 T : ℝ) :
    ‖expS (!![l3] : Matrix (Fin 1) (Fin 1) ℝ) T‖ = Real.exp (T * l3) := by
  have hd : (T • !![l3] : Matrix (Fin 1) (Fin 1) ℝ) = diagonal fun _ => T * l3 := by
    ext i j; fin_cases i; fin_cases j; simp
  have he : (NormedSpace.exp fun _ : Fin 1 => T * l3) = fun _ => Real.exp (T * l3) := by
    funext i; rw [Pi.exp_def, Real.exp_eq_exp_ℝ]
  rw [expS, hd, Matrix.exp_diagonal, Matrix.linfty_opNorm_diagonal, he, pi_norm_const,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- A real stable pole contracts over every positive time: `λ₃ < 0`, `T > 0` give
`ρ(e^{Tλ₃}) < 1` for the complexified one-by-one block (`norm_expS_one`). -/
@[tmio T, powerlib_foundation] theorem spectralRadius_expS_fin_one_lt_one {l3 T : ℝ} (hl3 : l3 < 0)
    (hT : 0 < T) :
    spectralRadius ℂ ((expS (!![l3] : Matrix (Fin 1) (Fin 1) ℝ) T).map (algebraMap ℝ ℂ)) < 1 :=
  spectralRadius_lt_one_of_norm _ (by
    rw [norm_expS_one, Real.exp_lt_one_iff]; exact mul_neg_of_pos_of_neg hT hl3)

/-- `P = [Re r, −Im r, r₃]` for three states (`basisP` with `W = r₃`). -/
def modalP (r : Fin 3 → ℂ) (r3 : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 2 ⊕ Fin 1) ℝ :=
  basisP r (Matrix.of fun i _ => r3 i)

/-- `Q = [2 Re u; 2 Im u; u₃]` for three states (`basisQ` with `W' = u₃`). -/
def modalQ (u : Fin 3 → ℂ) (u3 : Fin 3 → ℝ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 3) ℝ :=
  basisQ u (Matrix.of fun _ j => u3 j)

/-- Real modal coordinates of a three-state core from its eigen-data: the pair `±jΩ`
(right/left eigenvectors `r`, `u`, `u r = 1`) and a real pole `λ₃` (eigenvectors `r₃`, `u₃`,
`u₃ r₃ = 1`); `modal_of_basis` with `W = r₃`, `W' = u₃` (`u r₃ = u₃ r = 0` by
`Element.dotProduct_eq_zero_of_eig`). -/
@[tmio T, powerlib_foundation] theorem modal_three {A : Matrix (Fin 3) (Fin 3) ℝ} {Ω l3 : ℝ}
    (hΩ : Ω ≠ 0) {r u : Fin 3 → ℂ} {r3 u3 : Fin 3 → ℝ}
    (hr : A.map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* A.map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hr3 : A *ᵥ r3 = l3 • r3) (hu3 : u3 ᵥ* A = l3 • u3) (hur3 : u3 ⬝ᵥ r3 = 1) :
    modalQ u u3 * modalP r r3 = 1 ∧ modalP r r3 * modalQ u u3 = 1 ∧
      modalQ u u3 * A * modalP r r3 = fromBlocks (complexSymm 0 Ω) 0 0 !![l3] ∧
      physLeft (modalQ u u3) = u ∧ physRight (modalP r r3) = r := by
  set W : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ => r3 i
  set W' : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j => u3 j
  have hne : (Ω : ℂ) * I ≠ l3 := fun h => hΩ (by simpa using congrArg Complex.im h)
  have hr3c : A.map (algebraMap ℝ ℂ) *ᵥ (fun i => (r3 i : ℂ)) =
      (l3 : ℂ) • fun i => (r3 i : ℂ) := by
    funext i
    simpa [Matrix.mulVec, dotProduct] using congrArg (fun v : Fin 3 → ℝ => ((v i : ℝ) : ℂ)) hr3
  have hu3c : (fun i => (u3 i : ℂ)) ᵥ* A.map (algebraMap ℝ ℂ) =
      (l3 : ℂ) • fun i => (u3 i : ℂ) := by
    funext i
    simpa [Matrix.vecMul, dotProduct] using congrArg (fun v : Fin 3 → ℝ => ((v i : ℝ) : ℂ)) hu3
  have huW : u ᵥ* W.map (algebraMap ℝ ℂ) = 0 := by
    funext j
    simpa [W, Matrix.vecMul, dotProduct] using Element.dotProduct_eq_zero_of_eig hu hr3c hne
  have hWr : W'.map (algebraMap ℝ ℂ) *ᵥ r = 0 := by
    funext j
    simpa [W', Matrix.mulVec, dotProduct] using
      Element.dotProduct_eq_zero_of_eig hu3c hr (Ne.symm hne)
  have hW : A * W = W * !![l3] := by
    ext i j
    simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using congrFun hr3 i
  have hWW : W' * W = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simpa [W, W', Matrix.mul_apply, dotProduct] using hur3
  exact modal_of_basis finSumFinEquiv.symm hΩ hr hu hur hW hWW huW hWr

/-- Real modal coordinates of a three-state core with a contracting stable block: `modal_three`
with a real pole `λ₃ < 0`, so `ρ(e^{Tλ₃}) < 1`. -/
@[tmio T, powerlib_foundation] theorem stable_modal_three {A : Matrix (Fin 3) (Fin 3) ℝ}
    {Ω l3 : ℝ} (hΩ : Ω ≠ 0) (hl3 : l3 < 0) {r u : Fin 3 → ℂ} {r3 u3 : Fin 3 → ℝ}
    (hr : A.map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* A.map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hr3 : A *ᵥ r3 = l3 • r3) (hu3 : u3 ᵥ* A = l3 • u3) (hur3 : u3 ⬝ᵥ r3 = 1) {T : ℝ}
    (hT : 0 < T) :
    ∃ (P : Matrix (Fin 3) (Fin 2 ⊕ Fin 1) ℝ) (Q : Matrix (Fin 2 ⊕ Fin 1) (Fin 3) ℝ)
      (As : Matrix (Fin 1) (Fin 1) ℝ), P * Q = 1 ∧ Q * P = 1 ∧
      Q * A * P = fromBlocks (complexSymm 0 Ω) 0 0 As ∧ physLeft Q = u ∧ physRight P = r ∧
      spectralRadius ℂ ((expS As T).map (algebraMap ℝ ℂ)) < 1 := by
  obtain ⟨hQP, hPQ, hA0, hL, hR⟩ := modal_three hΩ hr hu hur hr3 hu3 hur3
  exact ⟨_, _, _, hPQ, hQP, hA0, hL, hR, spectralRadius_expS_fin_one_lt_one hl3 hT⟩

/-- Three-state cores, stability: a core with the pair `±jΩ` (eigenvectors `r`, `u`, `u r = 1`)
and a real pole `λ₃ < 0` (eigenvectors `r₃`, `u₃`, `u₃ r₃ = 1`), driven at `ω = 2Ω`. With
`λ₁ = u A₀' r` and `g = u A₁ r̄`: `Re λ₁ < 0`, `|g/2| < |λ₁|` give all Floquet multipliers of
`A₀c + ε(A₀' + Re{A₁ e^{2jΩt}}) + ε² R_ε(t)` inside the unit circle for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem three_stable {Ω l3 : ℝ} (hΩ : 0 < Ω) (hl3 : l3 < 0)
    {A0c : Matrix (Fin 3) (Fin 3) ℝ} {r u : Fin 3 → ℂ} {r3 u3 : Fin 3 → ℝ}
    (hr : A0c.map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* A0c.map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hr3 : A0c *ᵥ r3 = l3 • r3) (hu3 : u3 ᵥ* A0c = l3 • u3) (hur3 : u3 ⬝ᵥ r3 = 1)
    (A0' : Matrix (Fin 3) (Fin 3) ℝ) (A1 : Matrix (Fin 3) (Fin 3) ℂ)
    (Rm : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR)
    (hs : (u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)).re < 0)
    (hg : ‖u ⬝ᵥ (A1 *ᵥ star r) / 2‖ ^ 2 < ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
      (Periodic.monodromy (physJ A0c A0' A1 Rm (2 * Ω) ε) (2 * Real.pi / (2 * Ω)) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  obtain ⟨P, Q, As, hPQ, hQP, hA0, rfl, rfl, hsr⟩ :=
    stable_modal_three hΩ.ne' hl3 hr hu hur hr3 hu3 hur3 (T := 2 * Real.pi / (2 * Ω))
      (by positivity)
  exact physical_stable (by positivity) hPQ hQP As
    (by rw [hA0, mul_div_cancel_left₀ _ two_ne_zero]) A0' A1 Rm hε1 hRc hRb hs hg hsr

/-- Three-state cores, parametric instability: `|λ₁| < |g/2|` gives Floquet instability for all
small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem three_unstable {Ω l3 : ℝ} (hΩ : 0 < Ω) (hl3 : l3 < 0)
    {A0c : Matrix (Fin 3) (Fin 3) ℝ} {r u : Fin 3 → ℂ} {r3 u3 : Fin 3 → ℝ}
    (hr : A0c.map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* A0c.map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hr3 : A0c *ᵥ r3 = l3 • r3) (hu3 : u3 ᵥ* A0c = l3 • u3) (hur3 : u3 ⬝ᵥ r3 = 1)
    (A0' : Matrix (Fin 3) (Fin 3) ℝ) (A1 : Matrix (Fin 3) (Fin 3) ℂ)
    (Rm : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR)
    (hg : ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2 < ‖u ⬝ᵥ (A1 *ᵥ star r) / 2‖ ^ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (physJ A0c A0' A1 Rm (2 * Ω) ε) (2 * Real.pi / (2 * Ω)) := by
  obtain ⟨P, Q, As, hPQ, hQP, hA0, rfl, rfl, hsr⟩ :=
    stable_modal_three hΩ.ne' hl3 hr hu hur hr3 hu3 hur3 (T := 2 * Real.pi / (2 * Ω))
      (by positivity)
  exact physical_unstable (by positivity) hPQ hQP As
    (by rw [hA0, mul_div_cancel_left₀ _ two_ne_zero]) A0' A1 Rm hε1 hRc hRb hg hsr

end Modal

end powerlib.ParametricResonance.BlockAveraging
