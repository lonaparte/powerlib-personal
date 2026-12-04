import theorem.Periodic.FloquetFamily
import theorem.LTI.PowerBounded

/-! # Floquet multipliers on the unit circle: Lyapunov stability and instability decided

The Floquet family of `theorem/Periodic/FloquetFamily.lean` decides the attractive sentences
exactly (a Schur stable monodromy matrix) and leaves the members with a multiplier on the unit
circle to soundness: its two requirements (Schur stability, a multiplier outside the circle) do
not see them. This file decides them. The stroboscopic map `x ↦ M x` of a monodromy matrix `M` is
Lyapunov stable exactly when the powers `Mᵏ` are bounded (`Map.lyapunovStable_op_iff`), i.e.
exactly when every multiplier lies in the closed unit disk and every multiplier on the unit
circle is semisimple, `ker (M − μ)² = ker (M − μ)` (`LTI.PowerBoundedSpectrum`, through
`LTI.exists_norm_pow_le_iff_real` at `ρ = 1`). So the three sides of the Floquet reading are
exact, each at its own spectral condition:

* attraction: every multiplier inside the circle (`Periodic.floquet_den`, existing);
* Lyapunov stability: the closed disk with semisimple unimodular multipliers
  (`floquet_den_lyapunovStable`); with a unimodular multiplier the member is Lyapunov stable and
  not attractive (`floquet_lyapunovStable_not_attractive`);
* instability: a multiplier outside the circle, or a defective (Jordan block) multiplier on it
  (`floquet_den_unstable`, `LTI.not_powerBoundedSpectrum_iff`).

For a continuous `T`-periodic state matrix the same condition decides the boundedness of the
transition matrix `Φ(t, 0)` over `t ≥ 0` (`transition_bounded_iff`, through
`Φ(kT + r, 0) = Φ(r, 0) Mᵏ`): a defective unimodular multiplier makes the transition matrix
unbounded (`transition_unbounded_of_defective`). The two-requirement translation of
`Periodic.floquetFamily` stays inexact for Lyapunov stability and instability exactly when a
member has a critical multiplier: it is exact for Lyapunov stability when every power-bounded
member is Schur (`floquet_exact_lyapunovStable_of`) and for instability when every member that is
not power bounded has a multiplier outside the circle (`floquet_exact_unstable_of`), and inexact
at a member with a semisimple unimodular multiplier (`floquet_not_exact_lyapunovStable`), resp. a
defective one (`floquet_not_exact_unstable`).

Scope.
* Generic: real square matrices on `Fin n` with the `L∞` operator norm, their complex spectrum;
  the linear map `Linear.op M` on `ℝⁿ = EuclideanSpace ℝ (Fin n)` read by the map semantics of
  `theorem/Map/Defs.lean` at the origin; the Floquet family of an arbitrary type of systems
  `x ↦ (A x, T x)` (no continuity or periodicity is needed for the denotations; the transition
  bound assumes `A` continuous and `T`-periodic, `T > 0`).
* The requirement language of `Periodic.floquetFamily` is not changed: its translation of
  Lyapunov stability and instability is only sound in general; the denotations themselves are
  decided here.
* Generic mathematics; no model family.

Source: the open item of `theorem/Periodic/FloquetFamily.lean` ("multipliers on the unit circle
are not decided by the two requirements") and of the wave-10 report (exactness of the instability
translation); the characterization of power-bounded matrices `LTI.exists_norm_pow_le_iff_real`
(`theorem/LTI/PowerBounded.lean`; Horn and Johnson, *Matrix Analysis*, §5.6); Floquet theory
(`Periodic.transition_add_nat_mul_period`, Yakubovich–Starzhinskii, *Linear Differential
Equations with Periodic Coefficients*, Ch. II: a periodic linear system is Lyapunov stable iff
its multipliers lie in the closed unit disk and those on the circle have simple elementary
divisors).

Results.
* `LTI.PowerBoundedSpectrum`, `LTI.exists_norm_pow_le_iff_powerBoundedSpectrum`,
  `LTI.powerBoundedSpectrum_of_schurStable`, `LTI.not_powerBoundedSpectrum_iff`.
* `Map.lyapunovStable_op_iff` (bounded powers), `Map.lyapunovStable_op_iff_powerBoundedSpectrum`,
  `Map.unstable_op_iff`.
* `Periodic.transition_bounded_iff`, `Periodic.transition_unbounded_of_defective`.

Family and connection conclusions.
* `Periodic.floquet_den_lyapunovStable`, `Periodic.floquet_den_unstable`: the denotations of
  Lyapunov stability and instability in every Floquet family;
  `Periodic.floquet_lyapunovStable_not_attractive`.
* `Periodic.floquet_exact_lyapunovStable_of`, `Periodic.floquet_not_exact_lyapunovStable`,
  `Periodic.floquet_exact_unstable_of`, `Periodic.floquet_not_exact_unstable`: when the
  two-requirement translation is exact.
-/

noncomputable section

namespace powerlib

open Matrix Filter TMIO
open scoped Matrix.Norms.Operator

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

namespace LTI

/-- **A power-bounded spectrum**: every complex eigenvalue of `Φ` lies in the closed unit disk,
and every eigenvalue on the unit circle is semisimple, `ker (Φ − μ)² = ker (Φ − μ)` (for the
complexified matrix). -/
def PowerBoundedSpectrum (Φ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1) ∧
    ∀ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), ‖μ‖ = 1 → ∀ v : Fin n → ℂ,
      (Φ.map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 → (Φ.map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0

/-- **Bounded powers are a power-bounded spectrum** (`exists_norm_pow_le_iff_real` at the rate
`ρ = 1`). -/
@[tmio T, powerlib_foundation] theorem exists_norm_pow_le_iff_powerBoundedSpectrum
    (Φ : Matrix (Fin n) (Fin n) ℝ) :
    (∃ C, ∀ k : ℕ, ‖Φ ^ k‖ ≤ C) ↔ PowerBoundedSpectrum Φ := by
  have h := exists_norm_pow_le_iff_real Φ (one_pos : (0 : ℝ) < 1)
  simp only [one_pow, mul_one] at h
  exact h

/-- A Schur stable matrix has a power-bounded spectrum (no eigenvalue on the unit circle). -/
@[tmio T, powerlib_foundation] theorem powerBoundedSpectrum_of_schurStable
    {Φ : Matrix (Fin n) (Fin n) ℝ} (h : SchurStable Φ) : PowerBoundedSpectrum Φ := by
  have hlt : ∀ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), ‖μ‖ < 1 := fun μ hμ => by
    obtain ⟨v, hv, hMv⟩ := mem_spectrum_iff_exists_eigvec.mp hμ
    exact h μ v hv hMv
  exact ⟨fun μ hμ => (hlt μ hμ).le, fun μ hμ h1 => absurd h1 (hlt μ hμ).ne⟩

/-- **Failure of a power-bounded spectrum**: an eigenvalue outside the closed unit disk, or a
defective eigenvalue on the unit circle (a vector with `(Φ − μ)² v = 0 ≠ (Φ − μ) v`). -/
@[tmio T, powerlib_foundation] theorem not_powerBoundedSpectrum_iff
    (Φ : Matrix (Fin n) (Fin n) ℝ) :
    ¬ PowerBoundedSpectrum Φ ↔ (∃ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), 1 < ‖μ‖) ∨
      ∃ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), ‖μ‖ = 1 ∧ ∃ v : Fin n → ℂ,
        (Φ.map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 ∧
          (Φ.map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v ≠ 0 := by
  unfold PowerBoundedSpectrum
  constructor
  · intro h
    by_cases h1 : ∀ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1
    · right
      have h2 : ¬ ∀ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), ‖μ‖ = 1 → ∀ v : Fin n → ℂ,
          (Φ.map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
            (Φ.map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0 := fun h2 => h ⟨h1, h2⟩
      push Not at h2
      obtain ⟨μ, hμ, hn, v, hv2, hv1⟩ := h2
      exact ⟨μ, hμ, hn, v, hv2, hv1⟩
    · left
      push Not at h1
      exact h1
  · rintro (⟨μ, hμ, h1⟩ | ⟨μ, hμ, hn, v, hv2, hv1⟩) ⟨hd, hs⟩
    · exact absurd (hd μ hμ) (not_le.2 h1)
    · exact hv1 (hs μ hμ hn v hv2)

end LTI

namespace Map

/-- The matrix and the Euclidean operator norms of `Φ` are comparable, both ways. -/
@[tmio T, powerlib_foundation] private theorem exists_norm_comparison :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ Φ : Matrix (Fin n) (Fin n) ℝ,
      ‖Linear.op Φ‖ ≤ c₁ * ‖Φ‖ ∧ ‖Φ‖ ≤ c₂ * ‖Linear.op Φ‖ := by
  let e₁ : ℝⁿ →L[ℝ] (Fin n → ℝ) := (EuclideanSpace.equiv (Fin n) ℝ : ℝⁿ →L[ℝ] (Fin n → ℝ))
  let e₂ : (Fin n → ℝ) →L[ℝ] ℝⁿ :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ)
  refine ⟨‖e₂‖ * ‖e₁‖, ‖e₁‖ * ‖e₂‖, by positivity, by positivity, fun Φ => ⟨?_, ?_⟩⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have hw : Linear.op Φ w = e₂ (Φ *ᵥ e₁ w) := rfl
    calc ‖Linear.op Φ w‖ = ‖e₂ (Φ *ᵥ e₁ w)‖ := by rw [hw]
      _ ≤ ‖e₂‖ * (‖Φ‖ * ‖e₁ w‖) :=
          (e₂.le_opNorm _).trans (by gcongr; exact Matrix.linfty_opNorm_mulVec _ _)
      _ ≤ ‖e₂‖ * (‖Φ‖ * (‖e₁‖ * ‖w‖)) := by gcongr; exact e₁.le_opNorm w
      _ = ‖e₂‖ * ‖e₁‖ * ‖Φ‖ * ‖w‖ := by ring
  · rw [Matrix.linfty_opNorm_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : (ContinuousLinearMap.mk (Matrix.mulVecLin Φ)) v = e₁ (Linear.op Φ (e₂ v)) := rfl
    calc ‖(ContinuousLinearMap.mk (Matrix.mulVecLin Φ)) v‖ = ‖e₁ (Linear.op Φ (e₂ v))‖ := by
          rw [hv]
      _ ≤ ‖e₁‖ * (‖Linear.op Φ‖ * ‖e₂ v‖) :=
          (e₁.le_opNorm _).trans (by gcongr; exact (Linear.op Φ).le_opNorm _)
      _ ≤ ‖e₁‖ * (‖Linear.op Φ‖ * (‖e₂‖ * ‖v‖)) := by gcongr; exact e₂.le_opNorm v
      _ = ‖e₁‖ * ‖e₂‖ * ‖Linear.op Φ‖ * ‖v‖ := by ring

/-- The iterates of the linear map of `Φ` are the linear maps of the powers. -/
@[tmio T, powerlib_foundation] private theorem iterate_op (Φ : Matrix (Fin n) (Fin n) ℝ)
    (k : ℕ) (y : ℝⁿ) : (⇑(Linear.op Φ))^[k] y = Linear.op (Φ ^ k) y := by
  rw [← FunLike.coe_pow_eq_iterate, Linear.op, Linear.op, map_pow]

/-- **Lyapunov stability of a linear map is boundedness of the powers.** The linear map of a real
square matrix `Φ` is Lyapunov stable at the origin exactly when `‖Φᵏ‖` is bounded over `k`. -/
@[tmio T, powerlib_foundation] theorem lyapunovStable_op_iff (Φ : Matrix (Fin n) (Fin n) ℝ) :
    LyapunovStable (Linear.op Φ) 0 ↔ ∃ C, ∀ k : ℕ, ‖Φ ^ k‖ ≤ C := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hc⟩ := exists_norm_comparison (n := n)
  constructor
  · intro h
    obtain ⟨C, hC⟩ := decay_zero_of_lyapunovStable h
    refine ⟨c₂ * max C 0, fun k => ?_⟩
    have hop : ‖Linear.op (Φ ^ k)‖ ≤ max C 0 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun y => ?_
      have h1 := hC y k
      rw [neg_zero, zero_mul, Real.exp_zero, mul_one, sub_zero, sub_zero, iterate_op] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    exact (hc (Φ ^ k)).2.trans (mul_le_mul_of_nonneg_left hop hc₂)
  · rintro ⟨C, hC⟩ ε hε
    set C' := c₁ * max C 0 + 1 with hC'
    have hC'0 : 0 < C' := by positivity
    refine ⟨ε / C', div_pos hε hC'0, fun y hy k => ?_⟩
    rw [sub_zero] at hy ⊢
    rw [iterate_op]
    have hop : ‖Linear.op (Φ ^ k)‖ ≤ C' :=
      ((hc (Φ ^ k)).1.trans (mul_le_mul_of_nonneg_left ((hC k).trans (le_max_left _ _)) hc₁)).trans
        (by linarith)
    calc ‖Linear.op (Φ ^ k) y‖ ≤ ‖Linear.op (Φ ^ k)‖ * ‖y‖ := (Linear.op (Φ ^ k)).le_opNorm y
      _ ≤ C' * ‖y‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
      _ < C' * (ε / C') := mul_lt_mul_of_pos_left hy hC'0
      _ = ε := by field_simp

/-- **Lyapunov stability of a linear map, spectrally.** The linear map of `Φ` is Lyapunov stable at
the origin exactly when every eigenvalue lies in the closed unit disk and those on the unit circle
are semisimple. -/
@[tmio T, powerlib_foundation] theorem lyapunovStable_op_iff_powerBoundedSpectrum
    (Φ : Matrix (Fin n) (Fin n) ℝ) :
    LyapunovStable (Linear.op Φ) 0 ↔ LTI.PowerBoundedSpectrum Φ :=
  (lyapunovStable_op_iff Φ).trans (LTI.exists_norm_pow_le_iff_powerBoundedSpectrum Φ)

/-- **Instability of a linear map, spectrally.** The linear map of `Φ` is unstable at the origin
exactly when an eigenvalue lies outside the closed unit disk or an eigenvalue on the unit circle
is defective (a Jordan block). -/
@[tmio T, powerlib_foundation] theorem unstable_op_iff (Φ : Matrix (Fin n) (Fin n) ℝ) :
    Unstable (Linear.op Φ) 0 ↔ (∃ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), 1 < ‖μ‖) ∨
      ∃ μ ∈ spectrum ℂ (Φ.map (algebraMap ℝ ℂ)), ‖μ‖ = 1 ∧ ∃ v : Fin n → ℂ,
        (Φ.map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 ∧
          (Φ.map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v ≠ 0 :=
  (not_congr (lyapunovStable_op_iff_powerBoundedSpectrum Φ)).trans
    (LTI.not_powerBoundedSpectrum_iff Φ)

end Map

namespace Periodic

section Transition

variable {A : ℝ → Matrix (Fin n) (Fin n) ℝ}

/-- `Φ(kT + r, 0) = Φ(r, 0) Mᵏ` for a continuous `T`-periodic state matrix, `r ≥ 0`. -/
@[tmio T, powerlib_foundation] private theorem transition_nat_mul_add {M : ℝ}
    (hA : Continuous A) (hM : ∀ t, ‖A t‖ ≤ M) {T : ℝ} (hT : 0 ≤ T) (hP : Function.Periodic A T)
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    transition A (k * T + r) 0 = transition A r 0 * monodromy A T 0 ^ k := by
  have hkT : (0 : ℝ) ≤ k * T := mul_nonneg (Nat.cast_nonneg k) hT
  have hshift : transition A (r + k * T) (0 + k * T) = transition A r 0 :=
    transition_add_period hA hM (hP.nat_mul k) hr
  have hpow := transition_add_nat_mul_period hA hM hT hP 0 k
  rw [zero_add] at hshift hpow
  rw [← hpow, ← hshift, add_comm r]
  exact (LinearSystems.stateTransitionMatrix_comp hA (fun s _ => hM s)
    (Set.mem_uIcc_of_le hkT (by linarith))).symm

/-- **Bounded transition matrices, spectrally.** For a continuous `T`-periodic state matrix
(`T > 0`), the transition matrix `Φ(t, 0)` is bounded over `t ≥ 0` exactly when the monodromy
matrix has a power-bounded spectrum: every Floquet multiplier in the closed unit disk, those on
the unit circle semisimple. -/
@[tmio T, powerlib_foundation] theorem transition_bounded_iff {T : ℝ} (hA : Continuous A)
    (hP : Function.Periodic A T) (hT : 0 < T) :
    (∃ C, ∀ t, 0 ≤ t → ‖transition A t 0‖ ≤ C) ↔
      LTI.PowerBoundedSpectrum (monodromy A T 0) := by
  obtain ⟨M, hM⟩ := exists_bound_of_periodic hA hP hT
  rw [← LTI.exists_norm_pow_le_iff_powerBoundedSpectrum]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun k => ?_⟩
    have h := transition_add_nat_mul_period hA hM hT.le hP 0 k
    rw [zero_add] at h
    rw [← h]
    exact hC _ (mul_nonneg (Nat.cast_nonneg k) hT.le)
  · rintro ⟨C, hC⟩
    set B := ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * Real.exp (Real.toNNReal M * T) with hB
    refine ⟨B * max C 0, fun t ht => ?_⟩
    set k := ⌊t / T⌋₊ with hk
    have hk1 : (k : ℝ) ≤ t / T := Nat.floor_le (div_nonneg ht hT.le)
    have hk2 : t / T < k + 1 := Nat.lt_floor_add_one _
    have hr0 : 0 ≤ t - k * T := by
      have := (le_div_iff₀ hT).1 hk1
      linarith
    have hrT : t - k * T ≤ T := by
      have := (div_lt_iff₀ hT).1 hk2
      linarith
    have e := transition_nat_mul_add hA hM hT.le hP k hr0
    rw [show (k : ℝ) * T + (t - k * T) = t by ring] at e
    rw [e]
    have h1 : ‖transition A (t - k * T) 0‖ ≤ B := by
      refine (norm_transition_le hM hr0).trans ?_
      rw [sub_zero, hB]
      gcongr
    calc ‖transition A (t - k * T) 0 * monodromy A T 0 ^ k‖
        ≤ ‖transition A (t - k * T) 0‖ * ‖monodromy A T 0 ^ k‖ := norm_mul_le _ _
      _ ≤ B * max C 0 := mul_le_mul h1 ((hC k).trans (le_max_left _ _)) (norm_nonneg _)
          ((norm_nonneg _).trans h1)

/-- **A defective multiplier on the unit circle makes the transition matrix unbounded.** For a
continuous `T`-periodic state matrix (`T > 0`) with a Floquet multiplier `μ`, `|μ| = 1`, and a
vector `(M − μ)² v = 0 ≠ (M − μ) v` (a Jordan block), `‖Φ(t, 0)‖` exceeds every bound on
`t ≥ 0`. -/
@[tmio T, powerlib_foundation] theorem transition_unbounded_of_defective {T : ℝ}
    (hA : Continuous A) (hP : Function.Periodic A T) (hT : 0 < T) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((monodromy A T 0).map (algebraMap ℝ ℂ))) (h1 : ‖μ‖ = 1)
    {v : Fin n → ℂ} (hv2 : ((monodromy A T 0).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0)
    (hv1 : ((monodromy A T 0).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v ≠ 0) (C : ℝ) :
    ∃ t, 0 ≤ t ∧ C < ‖transition A t 0‖ := by
  by_contra h
  push Not at h
  obtain ⟨-, hs⟩ := (transition_bounded_iff hA hP hT).1 ⟨C, h⟩
  exact hv1 (hs μ hμ h1 v hv2)

end Transition

/-! ## The Floquet family -/

section Family

variable {X : Type*} {A : X → ℝ → Matrix (Fin n) (Fin n) ℝ} {T : X → ℝ}

/-- A member is in instability exactly when its monodromy matrix has no power-bounded spectrum. -/
@[tmio TM, powerlib_foundation] private theorem floquet_mem_den_unstable_iff {x : X} :
    x ∈ (floquetFamily A T).den (.flow .unstable) ↔
      ¬ LTI.PowerBoundedSpectrum (monodromy (A x) (T x) 0) := by
  rw [(connection_proof% (floquetFamily_isAutonomousMap A T).mem_den_flow)]
  exact not_congr (Map.lyapunovStable_op_iff_powerBoundedSpectrum _)

/-- **Lyapunov stability in a Floquet family.** A member is Lyapunov stable exactly when every
Floquet multiplier lies in the closed unit disk and the multipliers on the unit circle are
semisimple (`Map.lyapunovStable_op_iff_powerBoundedSpectrum`), whatever its period. -/
@[tmio TM, powerlib_foundation] theorem floquet_den_lyapunovStable :
    connection% ((floquetFamily A T).den (.flow .lyapunovStable) =
      {x | LTI.PowerBoundedSpectrum (monodromy (A x) (T x) 0)}) := by
  unfold powerlib.TMIO.Statement
  ext x
  rw [(connection_proof% (floquetFamily_isAutonomousMap A T).mem_den_flow), Set.mem_ofPred_eq]
  exact Map.lyapunovStable_op_iff_powerBoundedSpectrum _

/-- **Instability in a Floquet family.** A member is unstable exactly when a Floquet multiplier
lies outside the unit circle or a multiplier on the unit circle is defective (a Jordan block:
`(M − μ)² v = 0 ≠ (M − μ) v`). -/
@[tmio TM, powerlib_foundation] theorem floquet_den_unstable :
    connection% ((floquetFamily A T).den (.flow .unstable) =
      {x | (∃ μ ∈ spectrum ℂ ((monodromy (A x) (T x) 0).map (algebraMap ℝ ℂ)), 1 < ‖μ‖) ∨
        ∃ μ ∈ spectrum ℂ ((monodromy (A x) (T x) 0).map (algebraMap ℝ ℂ)), ‖μ‖ = 1 ∧
          ∃ v : Fin n → ℂ,
            ((monodromy (A x) (T x) 0).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 ∧
              ((monodromy (A x) (T x) 0).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v ≠ 0}) := by
  unfold powerlib.TMIO.Statement
  ext x
  rw [(connection_proof% (floquetFamily_isAutonomousMap A T).mem_den_flow), Set.mem_ofPred_eq]
  exact Map.unstable_op_iff _

/-- **Semisimple multipliers on the unit circle: stable, not attractive.** A member whose
monodromy matrix has a power-bounded spectrum and a multiplier on the unit circle is Lyapunov
stable and satisfies no attractive sentence (nor sampled contraction). -/
@[tmio TM, powerlib_foundation] theorem floquet_lyapunovStable_not_attractive {x : X}
    (h : LTI.PowerBoundedSpectrum (monodromy (A x) (T x) 0)) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((monodromy (A x) (T x) 0).map (algebraMap ℝ ℂ))) (h1 : ‖μ‖ = 1)
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) :
    connection% (x ∈ (floquetFamily A T).den (.flow .lyapunovStable) ∧
      x ∉ (floquetFamily A T).den (.flow P)) := by
  unfold powerlib.TMIO.Statement
  refine ⟨?_, ?_⟩
  · rw [(connection_proof% floquet_den_lyapunovStable (A := A) (T := T))]
    exact h
  · rw [(connection_proof% floquet_den (A := A) (T := T) hP)]
    intro hs
    obtain ⟨v, hv, hMv⟩ := LTI.mem_spectrum_iff_exists_eigvec.mp hμ
    exact absurd (hs μ v hv hMv) (by rw [h1]; exact lt_irrefl 1)

/-- **When the Lyapunov translation is exact.** The translation of Lyapunov stability into Schur
stability of the monodromy matrix is exact when every member with a power-bounded spectrum is
Schur stable (no member has a multiplier on the unit circle without being unstable). -/
@[tmio TM, powerlib_foundation] theorem floquet_exact_lyapunovStable_of
    (h : ∀ x, LTI.PowerBoundedSpectrum (monodromy (A x) (T x) 0) →
      LTI.SchurStable (monodromy (A x) (T x) 0)) :
    connection% ((floquetFamily A T).Exact (.flow .lyapunovStable)) := by
  unfold powerlib.TMIO.Statement
  change realize (floquetFamily A T).meets {.stable} = _
  rw [(connection_proof% floquet_den_lyapunovStable (A := A) (T := T))]
  ext x
  rw [(connection_proof% Spectral.mem_realize_singleton (meets := (floquetFamily A T).meets)),
    Set.mem_ofPred_eq]
  exact ⟨fun hs => LTI.powerBoundedSpectrum_of_schurStable hs, h x⟩

/-- **Where the Lyapunov translation fails.** A member with a power-bounded spectrum and a
multiplier on the unit circle is Lyapunov stable but not Schur stable: the translation of
Lyapunov stability is not exact. -/
@[tmio TM, powerlib_foundation] theorem floquet_not_exact_lyapunovStable {x : X}
    (h : LTI.PowerBoundedSpectrum (monodromy (A x) (T x) 0)) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((monodromy (A x) (T x) 0).map (algebraMap ℝ ℂ))) (h1 : ‖μ‖ = 1) :
    connection% (¬ (floquetFamily A T).Exact (.flow .lyapunovStable)) := by
  unfold powerlib.TMIO.Statement
  obtain ⟨hl, hn⟩ := floquet_lyapunovStable_not_attractive h hμ h1
    (P := .locallyExponentiallyStable) (Or.inl trivial)
  rw [(connection_proof% floquet_den (A := A) (T := T) (P := .locallyExponentiallyStable)
    (Or.inl trivial))] at hn
  exact Spectral.not_exact_of_witness (q := .stable) hl rfl hn

/-- **When the instability translation is exact.** The translation of instability into a Floquet
multiplier outside the unit circle is exact when every member whose monodromy matrix has no
power-bounded spectrum has a multiplier outside the circle (no defective multiplier on the unit
circle with all others in the closed disk). -/
@[tmio TM, powerlib_foundation] theorem floquet_exact_unstable_of
    (h : ∀ x, ¬ LTI.PowerBoundedSpectrum (monodromy (A x) (T x) 0) → FloquetUnstable (A x) (T x)) :
    connection% ((floquetFamily A T).Exact (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  change realize (floquetFamily A T).meets {.unstable} = _
  ext x
  rw [(connection_proof% Spectral.mem_realize_singleton (meets := (floquetFamily A T).meets)),
    floquet_mem_den_unstable_iff]
  refine ⟨fun hu hs => ?_, h x⟩
  obtain ⟨ρ, hρ, h1⟩ := hu
  exact absurd (hs.1 ρ hρ) (not_le.2 h1)

/-- **Where the instability translation fails.** A member whose Floquet multipliers all lie in the
closed unit disk, one of them on the unit circle and defective (`(M − μ)² v = 0 ≠ (M − μ) v`), is
unstable without a multiplier outside the circle: the translation of instability is not exact. -/
@[tmio TM, powerlib_foundation] theorem floquet_not_exact_unstable {x : X}
    (hd : ∀ μ ∈ spectrum ℂ ((monodromy (A x) (T x) 0).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 1) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((monodromy (A x) (T x) 0).map (algebraMap ℝ ℂ))) (h1 : ‖μ‖ = 1)
    {v : Fin n → ℂ}
    (hv2 : ((monodromy (A x) (T x) 0).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0)
    (hv1 : ((monodromy (A x) (T x) 0).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v ≠ 0) :
    connection% (¬ (floquetFamily A T).Exact (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  have hx : x ∈ (floquetFamily A T).den (.flow .unstable) :=
    floquet_mem_den_unstable_iff.mpr ((LTI.not_powerBoundedSpectrum_iff _).mpr
      (Or.inr ⟨μ, hμ, h1, v, hv2, hv1⟩))
  refine Spectral.not_exact_of_witness (q := .unstable) hx rfl ?_
  rintro ⟨ρ, hρ, hρ1⟩
  exact absurd (hd ρ hρ) (not_le.2 hρ1)

end Family

end Periodic

end powerlib
