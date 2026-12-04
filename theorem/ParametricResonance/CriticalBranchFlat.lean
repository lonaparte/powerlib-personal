import theorem.ParametricResonance.CoreAllOrdersClosedForm
import theorem.Periodic.FloquetLyapunov

/-! # The flat critical branch: the multiplier `−1` is simple, the system is Lyapunov stable

`CriticalBranch.branch_flat` treats the case where every Taylor coefficient `κₖ` of the critical
exponent of an analytic block monodromy vanishes: `−1` is then an exact multiplier for all small
`ε > 0` and no multiplier lies outside the unit circle. This file completes the verdict: the
multiplier `−1` is simple, so it is semisimple, every other multiplier lies strictly inside the
unit circle, and the system is Lyapunov stable without being attractive.

* Simple roots are semisimple (`sub_mulVec_eq_zero_of_charpoly`): if `charpoly A = (X − μ) q`
  with `q(μ) ≠ 0`, then `ker (A − μ)² = ker (A − μ)` (Cayley–Hamilton and a Bézout identity
  `a (X − μ) + b q = 1`).
* The flat branch (`branch_flat_simple`). With the Riccati decoupling of
  `CriticalBranch.effective_family`, `charpoly Φ = charpoly(P − QX) · charpoly(S + XQ)`
  (`BlockDecoupling.charpoly_decoupled_complex`), `P − QX = −(I + εF(ε))` and `S + XQ → E`.
  Since `−1` is a multiplier and not one of `S + XQ` (`BlockDecoupling.lower_block_inside`),
  `det F(ε) = 0`, so `charpoly(P − QX) = (X + 1)(X + 1 + ε tr F(ε))` with `tr F(ε) → tr A < 0`:
  `−1` is a simple root of `charpoly Φ`.
* Frames, cores and physical coordinates (`frame_flat_simple`, `physical_flat_powerBounded`):
  in the flat case of `BlockAllOrders.frame_flat` / `CoreAllOrders.physical_flat` the monodromy
  has a power-bounded spectrum (`LTI.PowerBoundedSpectrum`: the multiplier `−1`, semisimple, and
  the others strictly inside the unit circle), so by `Periodic.floquet_den_lyapunovStable` and
  `Periodic.floquet_lyapunovStable_not_attractive` a member of a Floquet family is Lyapunov stable
  and not attractive.

Scope.
* Generic: complex square matrices on a finite type; analytic block families on `Fin 2 ⊕ Y`
  (`Y` finite) with `Φ(0) = diag(−I, E)`, `ρ(E) < 1`, on the first-order boundary
  `det A = 0 > tr A` with every `κₖ = 0`; the cores and physical systems of
  `theorem/ParametricResonance/CoreAllOrdersClosedForm.lean` (physical state space `Fin n`);
  statements for all sufficiently small `ε > 0`.
* Generic mathematics; no model family.

Source: `CriticalBranch.critical_branch`, `CriticalBranch.effective_family`,
`CriticalBranch.branch_flat`, `BlockDecoupling.charpoly_decoupled_complex`,
`BlockDecoupling.lower_block_inside`, `BlockAllOrders.frame_flat`, `CoreAllOrders.physical_flat`,
`LTI.PowerBoundedSpectrum`; the open item of
`theorem/PowerSystem/Synchronous/FluxDecayPumpedCases.lean` (Lyapunov stability in the flat
case); algebraic and geometric multiplicity (Horn and Johnson, *Matrix Analysis*, §1.4).

Results.
* `sub_mulVec_eq_zero_of_charpoly` — a simple root of the characteristic polynomial is
  semisimple.
* `branch_flat_simple`, `frame_flat_simple` — the flat branch: `−1` simple, the rest inside.
* `physical_flat_powerBounded` — in physical coordinates: a power-bounded spectrum with the
  multiplier `−1`.

Corrections.
None: an extension (`CriticalBranch.branch_flat` states `‖μ‖ ≤ 1`; the multiplier `−1` is in fact
simple and the others lie strictly inside).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.FlatBranch

open Matrix Complex Filter Topology Polynomial
open scoped Matrix.Norms.Operator
open Transform (complexSymm)

/-- **A simple root of the characteristic polynomial is semisimple.** If
`charpoly A = (X − μ) q` with `q(μ) ≠ 0`, then `(A − μ)² v = 0` implies `(A − μ) v = 0`. -/
@[tmio T, powerlib_foundation] theorem sub_mulVec_eq_zero_of_charpoly {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} {μ : ℂ} {q : ℂ[X]} (h : A.charpoly = (X - C μ) * q)
    (hq : q.eval μ ≠ 0) {v : n → ℂ} (hv : (A - μ • 1) ^ 2 *ᵥ v = 0) :
    (A - μ • 1) *ᵥ v = 0 := by
  have hcop : IsCoprime (X - C μ) q := by
    rw [(Polynomial.irreducible_X_sub_C μ).coprime_iff_not_dvd, Polynomial.dvd_iff_isRoot]
    exact hq
  obtain ⟨a, b, hab⟩ := hcop
  have hA : aeval A (X - C μ) = A - μ • 1 := by
    simp [Algebra.algebraMap_eq_smul_one]
  have hq0 : aeval A q * (A - μ • 1) = 0 := by
    rw [← hA, ← map_mul, mul_comm, ← h, Matrix.aeval_self_charpoly]
  have h1 := congrArg (aeval A) hab
  rw [map_add, map_mul, map_mul, map_one, hA] at h1
  set w := (A - μ • 1) *ᵥ v with hw
  have hw0 : (A - μ • 1) *ᵥ w = 0 := by rw [hw, Matrix.mulVec_mulVec, ← sq]; exact hv
  calc w = (1 : Matrix n n ℂ) *ᵥ w := (Matrix.one_mulVec w).symm
    _ = (aeval A a * (A - μ • 1) + aeval A b * aeval A q) *ᵥ w := by rw [h1]
    _ = 0 := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hw0, Matrix.mulVec_zero, zero_add,
        ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_mulVec v _ (A - μ • 1), hq0,
        Matrix.zero_mulVec, Matrix.mulVec_zero]

/-- The characteristic polynomial of `−(I + εF)` for a real `2 × 2` matrix with `det F = 0`:
`(X + 1)(X + 1 + ε tr F)`. -/
@[tmio T, powerlib_foundation] private theorem charpoly_neg_one_add_smul
    (F : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) (hdet : F.det = 0) :
    (-(1 + ε • F)).charpoly = (X + 1) * (X + C (1 + ε * F.trace)) := by
  have htr : (-(1 + ε • F)).trace = -2 - ε * F.trace := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
    simp
    ring
  have hd : (-(1 + ε • F)).det = 1 + ε * F.trace := by
    rw [Matrix.det_fin_two, Matrix.trace_fin_two]
    rw [Matrix.det_fin_two] at hdet
    simp
    linear_combination ε ^ 2 * hdet
  have h2 : (C (-2 : ℝ) : ℝ[X]) = -1 - 1 := by
    rw [show (-2 : ℝ) = -1 - 1 by norm_num, C_sub, C_neg, C_1]
  rw [Matrix.charpoly_fin_two, htr, hd, C_sub, C_add, C_1, h2]
  simp only [C_mul]
  ring

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The flat critical branch.** For an analytic block family `Φ(ε)` on `Fin 2 ⊕ Y` with
`Φ(0) = diag(−I, E)`, `ρ(E) < 1`, on the first-order boundary `det A = 0 > tr A`
(`A = effCoeff (mtc Φ) 0`) with every coefficient `κₖ` of the critical exponent zero: for all
small `ε > 0`, `−1` is an eigenvalue of `Φ(ε)`, it is semisimple
(`ker (Φ + 1)² = ker (Φ + 1)`; in fact simple), and every other eigenvalue lies strictly inside
the unit circle. -/
@[tmio T, powerlib_foundation] theorem branch_flat_simple
    {Φ : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {E : Matrix Y Y ℝ}
    (hΦ : ∀ i j, AnalyticAt ℝ (fun ε => Φ ε i j) 0) (h0 : Φ 0 = fromBlocks (-1) 0 0 E)
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hdet : (CriticalBranch.effCoeff (CriticalBranch.mtc Φ) 0).det = 0)
    (htr : (CriticalBranch.effCoeff (CriticalBranch.mtc Φ) 0).trace < 0)
    (hflat : ∀ k, CriticalBranch.kappaCoeff
      (fun k => (CriticalBranch.effCoeff (CriticalBranch.mtc Φ) k).trace)
      (CriticalBranch.detCoeff (CriticalBranch.effCoeff (CriticalBranch.mtc Φ))) k = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (-1 : ℂ) ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)) ∧
      (∀ μ ∈ spectrum ℂ ((Φ ε).map (algebraMap ℝ ℂ)), μ = -1 ∨ ‖μ‖ < 1) ∧
      ∀ v : Fin 2 ⊕ Y → ℂ, ((Φ ε).map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) ^ 2 *ᵥ v = 0 →
        ((Φ ε).map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) *ᵥ v = 0 := by
  obtain ⟨κ, hκa, -, hκc, hmem, hloc⟩ := CriticalBranch.critical_branch hΦ h0 hρ hdet htr
  have hz := CriticalBranch.eventually_eq_zero_of_tc hκa fun k => by rw [hκc]; exact hflat k
  obtain ⟨-, -, -, -, hE, -⟩ :=
    BlockDecoupling.riccati_eventually (Z := Fin 2) hρ le_rfl le_rfl le_rfl le_rfl
  obtain ⟨Xr, F, -, hFa, hric, hCF, hFc, hS'c, hS'0⟩ := CriticalBranch.effective_family hΦ h0 hE
  obtain ⟨c, η, -, hc1, hη, hin⟩ := BlockDecoupling.lower_block_inside hρ
  have hS'near : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ‖(Φ ε).toBlocks₂₂ + Xr ε * (Φ ε).toBlocks₁₂ - E‖ ≤ η := by
    have := hS'c.eventually (Metric.closedBall_mem_nhds _ hη)
    filter_upwards [this] with ε hε
    rwa [dist_eq_norm, hS'0] at hε
  have hF0 : (F 0).trace < 0 := by
    have := hFc 0
    rw [CriticalBranch.mtc_zero] at this
    rw [this]; exact htr
  have hFtc : ContinuousAt (fun ε => (F ε).trace) 0 := by
    have : (fun ε => (F ε).trace) = fun ε => F ε 0 0 + F ε 1 1 := by
      funext ε; rw [Matrix.trace_fin_two]
    rw [this]
    exact ((hFa 0 0).continuousAt).add ((hFa 1 1).continuousAt)
  have htrF : ∀ᶠ ε in 𝓝 (0 : ℝ), (F ε).trace < 0 := hFtc.eventually (gt_mem_nhds hF0)
  filter_upwards [nhdsWithin_le_nhds hz, nhdsWithin_le_nhds hmem, hloc,
    nhdsWithin_le_nhds hric, nhdsWithin_le_nhds hS'near, nhdsWithin_le_nhds htrF,
    self_mem_nhdsWithin] with ε hzε hm hl hR hS htF (hε : 0 < ε)
  rw [hzε, mul_zero, sub_zero] at hm hl
  push_cast at hm hl
  refine ⟨hm, hl, fun v hv => ?_⟩
  set Cm := (Φ ε).toBlocks₁₁ - (Φ ε).toBlocks₁₂ * Xr ε with hCm
  set S' := (Φ ε).toBlocks₂₂ + Xr ε * (Φ ε).toBlocks₁₂ with hS'
  have hcp := BlockDecoupling.charpoly_decoupled_complex _ _ _ _ hR
  rw [Matrix.fromBlocks_toBlocks] at hcp
  have hS1 : (S'.map (algebraMap ℝ ℂ)).charpoly.eval (-1) ≠ 0 := by
    intro h
    have hs : (-1 : ℂ) ∈ spectrum ℂ (S'.map (algebraMap ℝ ℂ)) :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr h
    have := hin S' hS (-1) hs
    rw [norm_neg, norm_one] at this
    linarith
  have hroot : ((Φ ε).map (algebraMap ℝ ℂ)).charpoly.eval (-1) = 0 :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mp hm
  rw [hcp, eval_mul] at hroot
  have hC1 : (Cm.map (algebraMap ℝ ℂ)).charpoly.eval (-1) = 0 :=
    (mul_eq_zero.mp hroot).resolve_right hS1
  have hCmF : Cm = -(1 + ε • F ε) := hCF ε
  -- the real characteristic polynomial of the critical block vanishes at `−1`
  have hCr : Cm.charpoly.eval (-1) = 0 := by
    rw [Matrix.charpoly_map, Polynomial.eval_map] at hC1
    have h2 : Polynomial.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ (-1)) Cm.charpoly = 0 := by
      simpa using hC1
    rw [Polynomial.eval₂_at_apply] at h2
    exact (algebraMap ℝ ℂ).injective (by rw [h2, map_zero])
  have hdetF : (F ε).det = 0 := by
    rw [hCmF, Matrix.charpoly_fin_two] at hCr
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hCr
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hCr
    rw [Matrix.det_fin_two]
    simp at hCr
    have h2 : ε ^ 2 * (F ε 0 0 * F ε 1 1 - F ε 0 1 * F ε 1 0) = 0 := by linear_combination hCr
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h (pow_ne_zero 2 hε.ne')
    · exact h
  have hfac : ((Φ ε).map (algebraMap ℝ ℂ)).charpoly =
      (X - C (-1)) * ((X + C ((1 + ε * (F ε).trace : ℝ) : ℂ)) *
        (S'.map (algebraMap ℝ ℂ)).charpoly) := by
    rw [hcp, Matrix.charpoly_map, ← hCm, ← hS', hCmF, charpoly_neg_one_add_smul _ _ hdetF]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_C, C_neg, C_1, sub_neg_eq_add, Complex.coe_algebraMap]
    ring
  refine sub_mulVec_eq_zero_of_charpoly hfac ?_ hv
  rw [eval_mul, eval_add, eval_X, eval_C]
  refine mul_ne_zero ?_ hS1
  have : ((1 + ε * (F ε).trace : ℝ) : ℂ) + -1 = ((ε * (F ε).trace : ℝ) : ℂ) := by
    push_cast; ring
  rw [add_comm, this]
  exact_mod_cast mul_ne_zero hε.ne' htF.ne

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem diag_mul_blocks' (E : Matrix Y Y ℝ)
    (Φ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    fromBlocks (-1) 0 0 E * Φ = fromBlocks (-Φ.toBlocks₁₁) (-Φ.toBlocks₁₂) (E * Φ.toBlocks₂₁)
      (E * Φ.toBlocks₂₂) := by
  rw [← fromBlocks_toBlocks Φ, fromBlocks_multiply]
  simp

/-- **The flat case of a frame monodromy.** In the setting of `BlockAllOrders.frame_flat` (every
`κₖ = 0`), for all small `ε > 0` the monodromy has the eigenvalue `−1`, semisimple, and every
other eigenvalue strictly inside the unit circle. -/
@[tmio T, powerlib_foundation] theorem frame_flat_simple
    {X : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    {F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} {T : ℝ} (hT : 0 < T) {MF : ℝ}
    (hM : ∀ t, ‖F t‖ ≤ MF) {E : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1)
    (hmono : ∀ ε, 0 < ε → ε ≤ 1 → Periodic.monodromy (X ε) T 0 =
      fromBlocks (-(Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₁₁)
        (-(Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₁₂)
        (E * (Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₂₁)
        (E * (Periodic.monodromy (fun t => ε • F t) T 0).toBlocks₂₂))
    (hdet : (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.det = 0)
    (htr : (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁.trace < 0)
    (hflat : ∀ k, BlockAllOrders.frameKappa F T E k = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (-1 : ℂ) ∈ spectrum ℂ ((Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ)) ∧
      (∀ μ ∈ spectrum ℂ ((Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ)),
        μ = -1 ∨ ‖μ‖ < 1) ∧
      ∀ v : Fin 2 ⊕ Y → ℂ,
        ((Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) ^ 2 *ᵥ v = 0 →
          ((Periodic.monodromy (X ε) T 0).map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) *ᵥ v = 0 := by
  obtain ⟨hΨ, hmtc, hΨ0⟩ := BlockAllOrders.frame_family hM hT.le E
  have hφ : CriticalBranch.mtc
      (fun ε => fromBlocks (-1) 0 0 E * Periodic.monodromy (fun t => ε • F t) T 0) =
      BlockAllOrders.frameCoeff F T E := funext hmtc
  have hdet' : (CriticalBranch.effCoeff (CriticalBranch.mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ε • F t) T 0)) 0).det = 0 := by
    rw [hφ, BlockAllOrders.frame_effCoeff_zero F hT.ne' E, Matrix.det_smul, hdet, mul_zero]
  have htr' : (CriticalBranch.effCoeff (CriticalBranch.mtc (fun ε => fromBlocks (-1) 0 0 E *
      Periodic.monodromy (fun t => ε • F t) T 0)) 0).trace < 0 := by
    rw [hφ, BlockAllOrders.frame_effCoeff_zero F hT.ne' E, Matrix.trace_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hT htr
  have hv := branch_flat_simple hΨ hΨ0 hρ hdet' htr' (by rw [hφ]; exact hflat)
  filter_upwards [hv, Ioo_mem_nhdsGT one_pos] with ε hε ⟨h0, h1⟩
  rw [hmono ε h0 h1.le, ← diag_mul_blocks']
  exact hε

/-- Semisimplicity passes through a similarity `P N Q` (`Q P = I`). -/
@[tmio T, powerlib_foundation] private theorem semisimple_conj {Z : Type*} [Fintype Z]
    [DecidableEq Z]
    {P : Matrix Z (Fin 2 ⊕ Y) ℂ} {Q : Matrix (Fin 2 ⊕ Y) Z ℂ} (hQP : Q * P = 1)
    {N : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ} (h : ∀ w, N ^ 2 *ᵥ w = 0 → N *ᵥ w = 0) (v : Z → ℂ)
    (hv : (P * N * Q) ^ 2 *ᵥ v = 0) : (P * N * Q) *ᵥ v = 0 := by
  have hsq : (P * N * Q) ^ 2 = P * N ^ 2 * Q := by
    rw [sq, sq]
    calc P * N * Q * (P * N * Q) = P * N * (Q * P) * N * Q := by simp only [Matrix.mul_assoc]
      _ = P * (N * N) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hsq] at hv
  have h2 : N ^ 2 *ᵥ (Q *ᵥ v) = 0 := by
    have := congrArg (Q *ᵥ ·) hv
    simp only [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at this
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul, ← Matrix.mulVec_mulVec]
      at this
  have h1 := h _ h2
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]

/-- **The flat case in physical coordinates: Lyapunov stable, not attractive.** In the setting of
`CoreAllOrders.physical_flat` (physical state space `Fin n`, every coefficient `κₖ` of the modal
core zero), for all small `ε > 0` the monodromy matrix of
`A₀c + ε(A₀' + Re{A₁ e^{jωt}})` has a power-bounded spectrum (`LTI.PowerBoundedSpectrum`: the
multiplier `−1`, semisimple, every other multiplier strictly inside the unit circle) and the
multiplier `−1`. -/
@[tmio T, powerlib_foundation] theorem physical_flat_powerBounded {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    {P : Matrix (Fin n) (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) (Fin n) ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix (Fin n) (Fin n) ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As)
    (A0' : Matrix (Fin n) (Fin n) ℝ) (A1 : Matrix (Fin n) (Fin n) ℂ)
    (hs : (BlockAveraging.physLeft Q ⬝ᵥ
      (A0'.map (algebraMap ℝ ℂ) *ᵥ BlockAveraging.physRight P)).re < 0)
    (hb : ‖BlockAveraging.physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ BlockAveraging.physRight P)‖ =
      ‖BlockAveraging.physLeft Q ⬝ᵥ (A1 *ᵥ star (BlockAveraging.physRight P)) / 2‖)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (hflat : ∀ k, BlockAllOrders.frameKappa (BlockAveraging.Fzc 0 0 ω (2 * Real.pi / ω) As
      (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)) (2 * Real.pi / ω)
        (BlockAveraging.expS As (2 * Real.pi / ω)) k = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      LTI.PowerBoundedSpectrum
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0) ∧
      (-1 : ℂ) ∈ spectrum ℂ ((Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε)
        (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ)) := by
  obtain ⟨hs', hb'⟩ := CoreAllOrders.modal_boundary A0' A1 hs hb
  set Aq := Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)
  set B := Q * A0' * P
  have hT : 0 < 2 * Real.pi / ω := by positivity
  obtain ⟨MF, -, hM⟩ := BlockAveraging.exists_bound_Fzc 0 0 ω hT.le As Aq B
  have hF11 := BlockAveraging.average_toBlocks₁₁ 0 0 hω As Aq B
  have hdet : (slowFlowMatrix (0 - BlockAveraging.shiftRe B) (0 - BlockAveraging.shiftIm B)
      (Element.pump Aq.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2)).det = 0 := by
    rw [det_slowFlowMatrix, ← hb']; ring
  have htr : (slowFlowMatrix (0 - BlockAveraging.shiftRe B) (0 - BlockAveraging.shiftIm B)
      (Element.pump Aq.toBlocks₁₁ TwoToOne.left TwoToOne.right / 2)).trace < 0 := by
    rw [trace_slowFlowMatrix]; linarith
  rw [← hF11] at hdet htr
  have h := frame_flat_simple hT hM hρ
    (fun ε _ _ => BlockThirdOrder.monodromy_fullB_frame 0 0 hω As Aq B ε) hdet htr hflat
  filter_upwards [h] with ε hε
  obtain ⟨hm1, hdich, hss⟩ := hε
  have hmono : Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0 =
      P * Periodic.monodromy (BlockAveraging.fullN 0 0 ω As Aq B 0 ε) (2 * Real.pi / ω) 0 * Q := by
    rw [show BlockAveraging.physJ A0c A0' A1 0 ω ε =
        fun t => P * BlockAveraging.fullN 0 0 ω As Aq B 0 ε t * Q from
      funext fun t => (by
        rw [BlockAveraging.physJ_eq hPQ hA0 A0' A1 0 ε t]
        simp only [show (fun ε t => Q * (0 : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) ε t * P) = 0 from by
          funext ε t; simp]
        rfl), Periodic.monodromy, zero_add,
      BlockAveraging.transition_conj (BlockAveraging.continuous_fullN _ _ _ _ _ _ 0 _
          continuous_const) hPQ hQP hT.le,
      Periodic.monodromy, zero_add]
  rw [hmono]
  set M := Periodic.monodromy (BlockAveraging.fullN 0 0 ω As Aq B 0 ε) (2 * Real.pi / ω) 0
  have hsp : ∀ μ ∈ spectrum ℂ ((P * M * Q).map (algebraMap ℝ ℂ)), μ = -1 ∨ ‖μ‖ < 1 := by
    intro μ hμ
    obtain ⟨v, hv, hMv⟩ := LTI.mem_spectrum_iff_exists_eigvec.mp hμ
    obtain ⟨hw, hw'⟩ := BlockAveraging.eig_conj hPQ hQP hv hMv
    exact hdich μ (LTI.mem_spectrum_iff_exists_eigvec.mpr ⟨_, hw, hw'⟩)
  have hQPc : Q.map (algebraMap ℝ ℂ) * P.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hQP, Matrix.map_one _ (map_zero _) (map_one _)]
  have hPQc : P.map (algebraMap ℝ ℂ) * Q.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hPQ, Matrix.map_one _ (map_zero _) (map_one _)]
  have hconj : (P * M * Q).map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1 =
      P.map (algebraMap ℝ ℂ) * (M.map (algebraMap ℝ ℂ) - (-1 : ℂ) • 1) *
        Q.map (algebraMap ℝ ℂ) := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hPQc]
  refine ⟨⟨fun μ hμ => ?_, fun μ hμ h1 v hv => ?_⟩, (Set.ext_iff.1 (BlockAveraging.spectrum_conj hPQ
      hQP _) _).2 hm1⟩
  · rcases hsp μ hμ with h | h
    · rw [h, norm_neg, norm_one]
    · exact h.le
  · have hμ1 : μ = -1 := by
      rcases hsp μ hμ with h | h
      · exact h
      · rw [h1] at h; exact absurd h (lt_irrefl 1)
    subst hμ1
    rw [hconj] at hv ⊢
    exact semisimple_conj hQPc (fun w hw => hss w hw) v hv

end powerlib.ParametricResonance.FlatBranch
