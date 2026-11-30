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
* `modal_three` builds `P`, `Q` for three states from right/left eigenvectors of `jΩ` and of a real
  pole `λ₃`; `norm_expS_one` gives `‖e^{Tλ₃}‖ = e^{λ₃T} < 1` for `λ₃ < 0`, hence `ρ < 1`.
* The forced orbit itself is constructed in `ForcedOrbit` (composition: `ForcedOrbitFloquet`).

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07, "五类构网型变流器参数振荡的
统一元素级比较：A₀、A₁ 与 Γ") §2.1–§2.2 (`J_p = A₀ + ε Re{A₁ e^{jω_p t}}` along the forced
trajectory, `g_m = l_mᴴ A₁ r_m*`, first-order averaging, `σ_m`, `Δ_m`), [8, 9] of that report.

Results.
* `modReal_conj`, `conjAlgEquiv`, `transition_conj`, `spectrum_conj` — a constant real similarity
  conjugates the modulation, the transition matrix (`Periodic.transition_frame`) and the Floquet
  multipliers (`AlgEquiv.spectrum_eq`); `pump_conj`, `shift_conj` — `g = u A₁ r̄` and
  `λ₁ = u A₀' r = a + jb` in physical coordinates (`physLeft`, `physRight`).
* `physJ`, `physJ_eq`, `modal_remainder`, `spectrum_monodromy_physJ`, `physical_stable`,
  `physical_unstable` — the criterion in physical coordinates, from
  `BlockAveraging.averagingN_stable`, `averagingN_unstable` with `s = d = 0`, `B = Q A₀' P`.
* `real_right_eig`, `real_left_eig`, `modalP`, `modalQ`, `modal_three`, `norm_expS_one`,
  `three_stable`, `three_unstable` — three-state cores from their eigen-data.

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
  have hfun : physJ A0c A0' A1 Rm ω ε = fun t => P * fullN 0 0 ω As
      (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)
      (fun ε t => Q * Rm ε t * P) ε t * Q :=
    funext fun t => physJ_eq hPQ hA0 A0' A1 Rm ε t
  rw [hfun, Periodic.monodromy, Periodic.monodromy, zero_add,
    transition_conj (continuous_fullN _ _ _ _ _ _ _ _
      ((continuous_const.matrix_mul hRc).matrix_mul continuous_const)) hPQ hQP (by positivity),
    spectrum_conj hPQ hQP]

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

/-! ### Three-state cores: modal coordinates from the eigenvectors -/

section Three

/-- Real and imaginary parts of a right eigenvector of `jΩ`: `A x = −Ω y`, `A y = Ω x`. -/
@[tmio T, powerlib_foundation] theorem real_right_eig {A : Matrix (Fin 3) (Fin 3) ℝ} {r : Fin 3 → ℂ}
    {Ω : ℝ} (hr : A.map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r) :
    A *ᵥ (fun k => (r k).re) = -Ω • (fun k => (r k).im) ∧
      A *ᵥ (fun k => (r k).im) = Ω • (fun k => (r k).re) := by
  constructor <;> funext i <;> have h := congrFun hr i
  · have h1 := congrArg Complex.re h
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linarith
  · have h1 := congrArg Complex.im h
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linarith

/-- Real and imaginary parts of a left eigenvector of `jΩ`: `p A = −Ω q`, `q A = Ω p`. -/
@[tmio T, powerlib_foundation] theorem real_left_eig {A : Matrix (Fin 3) (Fin 3) ℝ} {u : Fin 3 → ℂ}
    {Ω : ℝ} (hu : u ᵥ* A.map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) :
    (fun k => (u k).re) ᵥ* A = -Ω • (fun k => (u k).im) ∧
      (fun k => (u k).im) ᵥ* A = Ω • (fun k => (u k).re) := by
  constructor <;> funext i <;> have h := congrFun hu i
  · have h1 := congrArg Complex.re h
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h1
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]; linarith
  · have h1 := congrArg Complex.im h
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h1
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]; linarith

/-- `P = [Re r, −Im r, r₃]`. -/
def modalP (r : Fin 3 → ℂ) (r3 : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 2 ⊕ Fin 1) ℝ :=
  Matrix.of fun i j => Sum.elim ![(r i).re, -(r i).im] (fun _ => r3 i) j

/-- `Q = [2 Re u; 2 Im u; u₃]`. -/
def modalQ (u : Fin 3 → ℂ) (u3 : Fin 3 → ℝ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 3) ℝ :=
  Matrix.of fun i j => Sum.elim ![2 * (u j).re, 2 * (u j).im] (fun _ => u3 j) i

/-- The modal coordinates of a three-state core with the pair `±jΩ` (right/left eigenvectors
`r`, `u`, `u r = 1`) and a real pole `λ₃` (eigenvectors `r₃`, `u₃`, `u₃ r₃ = 1`):
`Q P = I`, `P Q = I`, `Q A P = diag(complexSymm(0, Ω), λ₃)`, `(ℓ, 0) Q = u`, `P (r₀, 0) = r`.
The biorthogonality `u r̄ = u r₃ = u₃ r = 0` follows from the eigenvalue equations. -/
@[tmio T, powerlib_foundation] theorem modal_three {A : Matrix (Fin 3) (Fin 3) ℝ} {Ω l3 : ℝ}
    (hΩ : Ω ≠ 0) {r u : Fin 3 → ℂ} {r3 u3 : Fin 3 → ℝ}
    (hr : A.map (algebraMap ℝ ℂ) *ᵥ r = ((Ω : ℂ) * I) • r)
    (hu : u ᵥ* A.map (algebraMap ℝ ℂ) = ((Ω : ℂ) * I) • u) (hur : u ⬝ᵥ r = 1)
    (hr3 : A *ᵥ r3 = l3 • r3) (hu3 : u3 ᵥ* A = l3 • u3) (hur3 : u3 ⬝ᵥ r3 = 1) :
    modalQ u u3 * modalP r r3 = 1 ∧ modalP r r3 * modalQ u u3 = 1 ∧
      modalQ u u3 * A * modalP r r3 = fromBlocks (complexSymm 0 Ω) 0 0 !![l3] ∧
      physLeft (modalQ u u3) = u ∧ physRight (modalP r r3) = r := by
  obtain ⟨hx, hy⟩ := real_right_eig hr
  obtain ⟨hp, hq⟩ := real_left_eig hu
  set x : Fin 3 → ℝ := fun k => (r k).re with hxd
  set y : Fin 3 → ℝ := fun k => (r k).im with hyd
  set p : Fin 3 → ℝ := fun k => (u k).re with hpd
  set q : Fin 3 → ℝ := fun k => (u k).im with hqd
  have hre : p ⬝ᵥ x - q ⬝ᵥ y = 1 := by
    have h := congrArg Complex.re hur
    simp [dotProduct, Fin.sum_univ_three] at h
    simp [hxd, hyd, hpd, hqd, dotProduct, Fin.sum_univ_three]; linarith
  have him : p ⬝ᵥ y + q ⬝ᵥ x = 0 := by
    have h := congrArg Complex.im hur
    simp [dotProduct, Fin.sum_univ_three] at h
    simp [hxd, hyd, hpd, hqd, dotProduct, Fin.sum_univ_three]; linarith
  -- the eigenvalue equations evaluated two ways
  have e1 : -Ω * (q ⬝ᵥ x) = -Ω * (p ⬝ᵥ y) := by
    have h := Matrix.dotProduct_mulVec p A x
    rw [hx, hp, dotProduct_smul, smul_dotProduct] at h
    simpa [smul_eq_mul] using h.symm
  have e2 : -Ω * (q ⬝ᵥ y) = Ω * (p ⬝ᵥ x) := by
    have h := Matrix.dotProduct_mulVec p A y
    rw [hy, hp, dotProduct_smul, smul_dotProduct] at h
    simpa [smul_eq_mul] using h.symm
  have hqx : q ⬝ᵥ x = p ⬝ᵥ y := mul_left_cancel₀ (neg_ne_zero.2 hΩ) e1
  have hpx2 : p ⬝ᵥ x = -(q ⬝ᵥ y) := by
    have := mul_left_cancel₀ hΩ (show Ω * (p ⬝ᵥ x) = Ω * (-(q ⬝ᵥ y)) by linarith)
    exact this
  have hpx : p ⬝ᵥ x = 1 / 2 := by linarith
  have hqy : q ⬝ᵥ y = -(1 / 2) := by linarith
  have hpy : p ⬝ᵥ y = 0 := by linarith
  have hqx0 : q ⬝ᵥ x = 0 := by linarith
  -- the third pole
  have f1 : l3 * (p ⬝ᵥ r3) = -Ω * (q ⬝ᵥ r3) := by
    have h := Matrix.dotProduct_mulVec p A r3
    rw [hr3, hp, dotProduct_smul, smul_dotProduct] at h
    simpa [smul_eq_mul] using h
  have f2 : l3 * (q ⬝ᵥ r3) = Ω * (p ⬝ᵥ r3) := by
    have h := Matrix.dotProduct_mulVec q A r3
    rw [hr3, hq, dotProduct_smul, smul_dotProduct] at h
    simpa [smul_eq_mul] using h
  have g1 : l3 * (u3 ⬝ᵥ x) = -Ω * (u3 ⬝ᵥ y) := by
    have h := Matrix.dotProduct_mulVec u3 A x
    rw [hx, hu3, dotProduct_smul, smul_dotProduct] at h
    simpa [smul_eq_mul] using h.symm
  have g2 : l3 * (u3 ⬝ᵥ y) = Ω * (u3 ⬝ᵥ x) := by
    have h := Matrix.dotProduct_mulVec u3 A y
    rw [hy, hu3, dotProduct_smul, smul_dotProduct] at h
    simpa [smul_eq_mul] using h.symm
  have hpos : 0 < l3 ^ 2 + Ω ^ 2 := by positivity
  have hpr3 : p ⬝ᵥ r3 = 0 := by
    have : (p ⬝ᵥ r3) * (l3 ^ 2 + Ω ^ 2) = 0 := by linear_combination l3 * f1 - Ω * f2
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  have hqr3 : q ⬝ᵥ r3 = 0 := by
    have : (q ⬝ᵥ r3) * (l3 ^ 2 + Ω ^ 2) = 0 := by linear_combination l3 * f2 + Ω * f1
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  have hu3x : u3 ⬝ᵥ x = 0 := by
    have : (u3 ⬝ᵥ x) * (l3 ^ 2 + Ω ^ 2) = 0 := by linear_combination l3 * g1 - Ω * g2
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  have hu3y : u3 ⬝ᵥ y = 0 := by
    have : (u3 ⬝ᵥ y) * (l3 ^ 2 + Ω ^ 2) = 0 := by linear_combination l3 * g2 + Ω * g1
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  have hQP : modalQ u u3 * modalP r r3 = 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at hpx hqy hpy hqx0 hpr3 hqr3 hu3x hu3y hur3
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [modalQ, modalP, Matrix.mul_apply, Fin.sum_univ_three] <;>
      simp [hxd, hyd, hpd, hqd] at hpx hqy hpy hqx0 hpr3 hqr3 hu3x hu3y <;> linarith
  have hPQ : modalP r r3 * modalQ u u3 = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (finSumFinEquiv)).1 hQP
  have hAP : A * modalP r r3 = modalP r r3 * fromBlocks (complexSymm 0 Ω) 0 0 !![l3] := by
    ext i j
    have hxi := congrFun hx i
    have hyi := congrFun hy i
    have hri := congrFun hr3 i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
      at hxi hyi hri
    rcases j with j | j <;> fin_cases j <;>
      simp [modalP, Matrix.mul_apply, Fin.sum_univ_three, complexSymm, fromBlocks, hxd, hyd]
        at hxi hyi hri ⊢ <;>
      linarith
  refine ⟨hQP, hPQ, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  · funext k
    simp [physLeft, modalQ, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, left]
    apply Complex.ext <;> simp
  · funext k
    simp [physRight, modalP, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, right]

/-- The stable block of a real pole contracts over one period: `‖e^{Tλ₃}‖ = e^{λ₃ T}`. -/
@[tmio T, powerlib_foundation] theorem norm_expS_one (l3 T : ℝ) :
    ‖expS (!![l3] : Matrix (Fin 1) (Fin 1) ℝ) T‖ = Real.exp (T * l3) := by
  have hd : (T • !![l3] : Matrix (Fin 1) (Fin 1) ℝ) = diagonal fun _ => T * l3 := by
    ext i j; fin_cases i; fin_cases j; simp
  have he : (NormedSpace.exp fun _ : Fin 1 => T * l3) = fun _ => Real.exp (T * l3) := by
    funext i; rw [Pi.exp_def, Real.exp_eq_exp_ℝ]
  rw [expS, hd, Matrix.exp_diagonal, Matrix.linfty_opNorm_diagonal, he, pi_norm_const,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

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
  obtain ⟨hQP, hPQ, hQAP, hL, hR⟩ := modal_three hΩ.ne' hr hu hur hr3 hu3 hur3
  have hω : 0 < 2 * Ω := by linarith
  have hA0 : modalQ u u3 * A0c * modalP r r3 =
      fromBlocks (complexSymm 0 (2 * Ω / 2)) 0 0 !![l3] := by
    rw [hQAP, mul_div_cancel_left₀ _ two_ne_zero]
  have hq : ‖expS (!![l3] : Matrix (Fin 1) (Fin 1) ℝ) (2 * Real.pi / (2 * Ω))‖ < 1 := by
    rw [norm_expS_one, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (by positivity) hl3
  exact physical_stable hω hPQ hQP _ hA0 A0' A1 Rm hε1 hRc hRb (by rw [hL, hR]; exact hs)
    (by rw [hL, hR]; exact hg) (spectralRadius_lt_one_of_norm _ hq)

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
  obtain ⟨hQP, hPQ, hQAP, hL, hR⟩ := modal_three hΩ.ne' hr hu hur hr3 hu3 hur3
  have hω : 0 < 2 * Ω := by linarith
  have hA0 : modalQ u u3 * A0c * modalP r r3 =
      fromBlocks (complexSymm 0 (2 * Ω / 2)) 0 0 !![l3] := by
    rw [hQAP, mul_div_cancel_left₀ _ two_ne_zero]
  have hq : ‖expS (!![l3] : Matrix (Fin 1) (Fin 1) ℝ) (2 * Real.pi / (2 * Ω))‖ < 1 := by
    rw [norm_expS_one, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg (by positivity) hl3
  exact physical_unstable hω hPQ hQP _ hA0 A0' A1 Rm hε1 hRc hRb (by rw [hL, hR]; exact hg)
    (spectralRadius_lt_one_of_norm _ hq)

end Three

end powerlib.ParametricResonance.BlockAveraging
