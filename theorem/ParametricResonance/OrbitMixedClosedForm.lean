import theorem.ParametricResonance.ForcedOrbitSecond
import theorem.ParametricResonance.BlockCoreClosedForm

/-! # The second-order decisive quantity of a forced orbit in closed form

`ForcedOrbitSecond.orbitMixed` is the quantity that decides a nonlinear forced orbit on its
first-order boundary (`ForcedOrbitSecond.orbit_boundary_floquet`,
`ForcedOrbitSecond.smooth_orbit_boundary`): `mixedDet(M, N_eff + critIntegral(Q R₂ P))`, with the
effective second-order matrix `N_eff` of the modal standard form and the critical integral of the
second-order part `R₂` of the variational matrix. This file evaluates it algebraically.
* For a second-order part with harmonics `0`, `ω`, `2ω`, `R₂(t) = R₀ + Re{R₁ e^{jωt}} +
  Re{R₂' e^{2jωt}}` (`orbitMixed_harmonic`):
  `orbitMixed = Re λ₁ T²(|λ₁|² − |g/2|²) + T (blockMixed 0 0 ω A_s (Q A₁ P) (Q A₀' P)
    + 2 Re(λ̄₁ u R₀ r) − Re((g/2) conj(u R₁ r̄)))`
  with `λ₁ = u A₀' r`, `g = u A₁ r̄`, `T = 2π/ω`: the constant part enters through its commuting
  part, the fundamental through its pump, and the second harmonic averages out in the rotating
  frame. On the first-order boundary `|λ₁| = |g/2|` the first term vanishes.
* For one real stable pole `l` (`A_s = [l]`), `blockMixed` in the physical bilinear forms of
  `u`, `r` and the pole's vectors `p`, `ℓ` (`blockMixed_one`): the critical part
  `BlockCoreClosedForm.critMixed` through `ū A₁ r`, `u A₁ r − ū A₁ r̄` and `n = u A₀' r̄`, and
  the couplings through the scalar resolvents `(l ∓ jω/2)⁻¹`, `(l − 3jω/2)⁻¹`
  (`BlockCoreClosedForm.projC_couplingP`, `BlockCoreClosedForm.antiShift_couplingN`).
Together they write `orbitMixed` of a three-state core as a finite expression in the modal
vectors and the matrices `A₀'`, `A₁`, `R₀`, `R₁`.

Scope.
* Real modal coordinates `P`, `Q` of any finite state (`physLeft Q`, `physRight P`), any stable
  block with `ρ(e^{TA_s}) < 1`, constant `A₀'`, `R₀`, complex amplitudes `A₁`, `R₁`, `R₂'`;
  generic mathematics, no model family.

Source: `ForcedOrbitSecond.orbitMixed`, `BlockCoreClosedForm.mixedDet_effSecond`,
`BlockCoreClosedForm.blockMixed`, `BlockCoreClosedForm.projC_couplingP`,
`BlockCoreClosedForm.antiShift_couplingN`, `BlockAveraging.integral_rot_conj`,
`TwoToOne.integral_stdForm`, `BlockCoreClosedForm.integral_harmonic_product`,
`BlockAveraging.shift_conj`, `BlockAveraging.pump_conj`; Nayfeh–Mook, *Nonlinear Oscillations*,
Ch. 5.

Results.
* `orbitMixed_harmonic` — the decisive quantity for a harmonic second-order part.
* `blockMixed_one` — the block core with one real stable pole in physical bilinear forms.

Corrections.
None.

Family and connection conclusions.
None: generic algebra of the second-order decisive quantity.
-/

noncomputable section
namespace powerlib.ParametricResonance.OrbitMixedClosedForm

open Matrix Complex Set Filter Topology
open scoped Matrix.Norms.Operator
open Boundary (mixedDet)
open Transform (rot J)
open TwoToOne (left right modReal stdForm)
open BlockAveraging (expS physLeft physRight shiftRe shiftIm commPart Fzc)

open BlockBoundary (effSecond)
open RemainderSecond (critIntegral)
open ForcedOrbitSecond (orbitMixed)
open BlockCoreClosedForm (blockMixed)

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The second harmonic `Re{A e^{2jωt}}` of a `2 × 2` matrix averages out in the rotating frame
of the pair: `∫₀ᵀ R(−ωt/2) Re{A e^{2jωt}} R(ωt/2) dt = 0` (`T = 2π/ω`). -/
@[tmio T, powerlib_foundation] private theorem integral_rot_modReal_two {ω : ℝ} (hω : 0 < ω)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), rot (-(ω * t / 2)) * modReal A (2 * ω) t * rot (ω * t / 2) =
      0 := by
  set Xr : Matrix (Fin 2) (Fin 2) ℝ := A.map Complex.re
  set Xi : Matrix (Fin 2) (Fin 2) ℝ := A.map Complex.im
  have hcos : ∀ (φ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ),
      Real.cos φ • M = (1 / 2 : ℝ) • (rot φ * M + rot (-φ) * M) := by
    intro φ M
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Transform.rot_eq_cos_add_sin_J, J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hsin : ∀ (φ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ),
      Real.sin φ • M = (1 / 2 : ℝ) • (rot φ * (-(J * M)) - rot (-φ) * (-(J * M))) := by
    intro φ M
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Transform.rot_eq_cos_add_sin_J, J, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.vecMul, dotProduct] <;> ring
  have hmod : ∀ t, modReal A (2 * ω) t =
      Real.cos (2 * ω * t) • Xr - Real.sin (2 * ω * t) • Xi := by
    intro t
    ext i j
    simp [modReal, NormalForm.pumpRe, Xr, Xi]
    ring
  have hpt : ∀ t, rot (-(ω * t / 2)) * modReal A (2 * ω) t * rot (ω * t / 2) =
      (∑ i : Fin 4, rot (![3 * ω / 2, -(5 * ω / 2), 3 * ω / 2, -(5 * ω / 2)] i * t) *
          ![(1 / 2 : ℝ) • Xr, (1 / 2 : ℝ) • Xr, (1 / 2 : ℝ) • (J * Xi),
            (-(1 / 2 : ℝ)) • (J * Xi)] i) *
        (∑ j : Fin 1, (1 : Matrix (Fin 2) (Fin 2) ℝ) * rot (![ω / 2] j * t)) := by
    intro t
    have e1 : rot (3 * ω / 2 * t) = rot (-(ω * t / 2)) * rot (2 * ω * t) := by
      rw [← Transform.rot_add]; congr 1; ring
    have e2 : rot (-(5 * ω / 2) * t) = rot (-(ω * t / 2)) * rot (-(2 * ω * t)) := by
      rw [← Transform.rot_add]; congr 1; ring
    have e3 : rot (ω / 2 * t) = rot (ω * t / 2) := by congr 1; ring
    rw [hmod, hcos, hsin]
    simp only [Fin.sum_univ_four, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.one_mul]
    rw [e1, e2, e3]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, smul_sub, smul_add, neg_smul, Matrix.mul_neg,
      Matrix.neg_mul, smul_neg]
    abel
  simp_rw [hpt]
  rw [BlockCoreClosedForm.integral_harmonic_product hω _ _ _ _ ![![2], ![-2], ![2], ![-2]]
    ![![-1], ![3], ![-1], ![3]] (by intro i j; fin_cases i <;> fin_cases j <;> simp <;> ring)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp <;> ring)]
  simp [Fin.sum_univ_four]

omit [DecidableEq X] [DecidableEq Y] in
/-- The critical integral of a harmonic second-order part `R₀ + Re{R₁ e^{jωt}} + Re{R₂ e^{2jωt}}`:
the constant part keeps its commuting part, the fundamental its pump, the second harmonic
averages out. -/
@[tmio T, powerlib_foundation] private theorem critIntegral_harmonic {ω : ℝ} (hω : 0 < ω)
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (R0 : Matrix X X ℝ)
    (R1 R2 : Matrix X X ℂ) :
    critIntegral ω (2 * Real.pi / ω)
        (fun t => Q * (R0 + modReal R1 ω t + modReal R2 (2 * ω) t) * P) =
      (2 * Real.pi / ω) • (commPart (Q * R0 * P).toBlocks₁₁ +
        slowFlowMatrix 0 0 (Element.pump (Q.map (algebraMap ℝ ℂ) * R1 *
          P.map (algebraMap ℝ ℂ)).toBlocks₁₁ left right / 2)) := by
  set Qc := Q.map (algebraMap ℝ ℂ)
  set Pc := P.map (algebraMap ℝ ℂ)
  have hr1 : Continuous fun t : ℝ => rot (-(ω * t / 2)) :=
    Transform.continuous_rot.comp (by fun_prop)
  have hr2 : Continuous fun t : ℝ => rot (ω * t / 2) := Transform.continuous_rot.comp (by fun_prop)
  have h0 : slowFlowMatrix 0 0 0 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [slowFlowMatrix]
  have e : ∀ t, rot (-(ω * t / 2)) *
      (Q * (R0 + modReal R1 ω t + modReal R2 (2 * ω) t) * P).toBlocks₁₁ * rot (ω * t / 2) =
      rot (-(ω * t / 2)) * (Q * R0 * P).toBlocks₁₁ * rot (ω * t / 2) +
        stdForm 0 0 ω (Qc * R1 * Pc).toBlocks₁₁ t +
        rot (-(ω * t / 2)) * modReal (Qc * R2 * Pc).toBlocks₁₁ (2 * ω) t * rot (ω * t / 2) := by
    intro t
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      BlockAveraging.modReal_conj, BlockAveraging.modReal_conj, stdForm, h0, zero_add]
    have hb : ∀ (M N K : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ),
        (M + N + K).toBlocks₁₁ = M.toBlocks₁₁ + N.toBlocks₁₁ + K.toBlocks₁₁ := fun _ _ _ => rfl
    rw [hb, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    rfl
  have hc : Continuous fun t => rot (-(ω * t / 2)) * (Q * R0 * P).toBlocks₁₁ * rot (ω * t / 2) +
      stdForm 0 0 ω (Qc * R1 * Pc).toBlocks₁₁ t :=
    ((hr1.matrix_mul continuous_const).matrix_mul hr2).add (TwoToOne.continuous_stdForm _ _ _ _)
  rw [critIntegral]
  simp_rw [e]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      (((hr1.matrix_mul (TwoToOne.continuous_modReal _ _)).matrix_mul hr2).intervalIntegrable _ _),
    intervalIntegral.integral_add
      ((hr1.matrix_mul continuous_const).matrix_mul hr2 |>.intervalIntegrable _ _)
      ((TwoToOne.continuous_stdForm _ _ _ _).intervalIntegrable _ _),
    BlockAveraging.integral_rot_conj hω, TwoToOne.integral_stdForm 0 0 hω,
    integral_rot_modReal_two hω, add_zero, smul_add]

set_option maxHeartbeats 1000000 in
omit [DecidableEq X] in
/-- **The second-order decisive quantity of a forced orbit with a harmonic second-order part.**
For real modal coordinates `P`, `Q` of the linearization (`u = physLeft Q`, `r = physRight P`),
a stable block `A_s` (`ρ(e^{TA_s}) < 1`, `T = 2π/ω`), the first-order part `A₀' + Re{A₁ e^{jωt}}`
with `λ₁ = u A₀' r`, `g = u A₁ r̄`, and the second-order part
`R(t) = R₀ + Re{R₁ e^{jωt}} + Re{R₂ e^{2jωt}}`:
`orbitMixed = Re λ₁ T²(|λ₁|² − |g/2|²) + T (blockMixed 0 0 ω A_s (Q A₁ P) (Q A₀' P)
  + 2 Re(λ̄₁ u R₀ r) − Re((g/2) conj(u R₁ r̄)))`.
The second harmonic `R₂` does not enter; on the first-order boundary `|λ₁| = |g/2|` the first
term vanishes. -/
@[tmio T, powerlib_foundation] theorem orbitMixed_harmonic {ω : ℝ} (hω : 0 < ω)
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (R0 : Matrix X X ℝ) (R1 R2 : Matrix X X ℂ) :
    orbitMixed P Q As ω A0' A1 (fun t => R0 + modReal R1 ω t + modReal R2 (2 * ω) t) =
      (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re * (2 * Real.pi / ω) ^ 2 *
          (‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 -
            ‖physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2‖ ^ 2) +
        2 * Real.pi / ω * (blockMixed 0 0 ω As
            (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P) +
          2 * (star (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)) *
            (physLeft Q ⬝ᵥ (R0.map (algebraMap ℝ ℂ) *ᵥ physRight P))).re -
          (physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2 *
            star (physLeft Q ⬝ᵥ (R1 *ᵥ star (physRight P)))).re) := by
  have hE := BlockCoreClosedForm.mixedDet_effSecond 0 0 hω As
    (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P) hρ
  simp only [zero_sub] at hE
  rw [orbitMixed, Boundary.mixedDet_add_right, critIntegral_harmonic hω,
    Boundary.mixedDet_smul_right, BlockAveraging.shift_conj P Q A0',
    BlockAveraging.shift_conj P Q R0, ← BlockAveraging.pump_conj P Q A1,
    ← BlockAveraging.pump_conj P Q R1]
  have hre : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * I).re = a := fun a b => by simp
  have him : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * I).im = b := fun a b => by simp
  rw [hre, him, hE]
  generalize Element.pump (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)).toBlocks₁₁
    left right = g
  generalize Element.pump (Q.map (algebraMap ℝ ℂ) * R1 * P.map (algebraMap ℝ ℂ)).toBlocks₁₁
    left right = h
  have hs0 : shiftRe (Q * R0 * P) = ((Q * R0 * P).toBlocks₁₁ 0 0 + (Q * R0 * P).toBlocks₁₁ 1 1) / 2
    := rfl
  have hs1 : shiftIm (Q * R0 * P) = ((Q * R0 * P).toBlocks₁₁ 1 0 - (Q * R0 * P).toBlocks₁₁ 0 1) / 2
    := rfl
  rw [hs0, hs1]
  generalize (Q * R0 * P).toBlocks₁₁ = X0
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp only [mixedDet, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]
  simp [slowFlowMatrix, commPart, Complex.mul_re, Complex.mul_im]
  ring

/-! ## One real stable pole: the block core in physical bilinear forms -/

section OnePole

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem dot_block₁₁ (P : Matrix X (Fin 2 ⊕ Fin 1) ℝ)
    (Q : Matrix (Fin 2 ⊕ Fin 1) X ℝ) (A : Matrix X X ℂ) (v w : Fin 2 → ℂ) :
    v ⬝ᵥ ((Q.map (algebraMap ℝ ℂ) * A * P.map (algebraMap ℝ ℂ)).toBlocks₁₁ *ᵥ w) =
      (Sum.elim v 0 ᵥ* Q.map (algebraMap ℝ ℂ)) ⬝ᵥ
        (A *ᵥ (P.map (algebraMap ℝ ℂ) *ᵥ Sum.elim w 0)) := by
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.mul_assoc]

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem dot_block₁₂ (P : Matrix X (Fin 2 ⊕ Fin 1) ℝ)
    (Q : Matrix (Fin 2 ⊕ Fin 1) X ℝ) (A : Matrix X X ℂ) (v : Fin 2 → ℂ) :
    (v ᵥ* (Q.map (algebraMap ℝ ℂ) * A * P.map (algebraMap ℝ ℂ)).toBlocks₁₂) 0 =
      (Sum.elim v 0 ᵥ* Q.map (algebraMap ℝ ℂ)) ⬝ᵥ (A *ᵥ fun i => (P i (Sum.inr 0) : ℂ)) := by
  rw [← Matrix.dotProduct_mulVec]
  simp [dotProduct, Matrix.mulVec, Matrix.vecMul, Fintype.sum_sum_type, Matrix.toBlocks₁₂,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  congr 1 <;> exact Finset.sum_comm

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem dot_block₂₁ (P : Matrix X (Fin 2 ⊕ Fin 1) ℝ)
    (Q : Matrix (Fin 2 ⊕ Fin 1) X ℝ) (A : Matrix X X ℂ) (w : Fin 2 → ℂ) :
    ((Q.map (algebraMap ℝ ℂ) * A * P.map (algebraMap ℝ ℂ)).toBlocks₂₁ *ᵥ w) 0 =
      (fun j => (Q (Sum.inr (0 : Fin 1)) j : ℂ))
          ⬝ᵥ (A *ᵥ (P.map (algebraMap ℝ ℂ) *ᵥ Sum.elim w 0)) := by
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.toBlocks₂₁,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x x_1 => _ * (A x_1 x * (_ * w 1))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem star_elim_vecMul (Q : Matrix (Fin 2 ⊕ Fin 1) X ℝ)
    (v : Fin 2 → ℂ) :
    Sum.elim (star v) 0 ᵥ* Q.map (algebraMap ℝ ℂ) =
        star (Sum.elim v 0 ᵥ* Q.map (algebraMap ℝ ℂ)) := by
  funext j
  simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem mulVec_star_elim (P : Matrix X (Fin 2 ⊕ Fin 1) ℝ)
    (w : Fin 2 → ℂ) :
    P.map (algebraMap ℝ ℂ) *ᵥ Sum.elim (star w) 0 =
        star (P.map (algebraMap ℝ ℂ) *ᵥ Sum.elim w 0) := by
  funext j
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem map_star_conj (P : Matrix X (Fin 2 ⊕ Fin 1) ℝ)
    (Q : Matrix (Fin 2 ⊕ Fin 1) X ℝ) (A : Matrix X X ℂ) :
    (Q.map (algebraMap ℝ ℂ) * A * P.map (algebraMap ℝ ℂ)).map star =
      Q.map (algebraMap ℝ ℂ) * A.map star * P.map (algebraMap ℝ ℂ) := by
  ext i j
  simp [Matrix.mul_apply]

@[tmio T, powerlib_foundation] private theorem stableRes_one (l : ℝ) {z : ℂ}
    (hz : (l : ℂ) - z ≠ 0) :
    BlockCoreClosedForm.stableRes (!![l] : Matrix (Fin 1) (Fin 1) ℝ) z = !![((l : ℂ) - z)⁻¹] := by
  rw [BlockCoreClosedForm.stableRes]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply]
  field_simp

@[tmio T, powerlib_foundation] private theorem sub_mul_I_ne (l c : ℝ) (hc : c ≠ 0) :
    (l : ℂ) - (c : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hc this

@[tmio T, powerlib_foundation] private theorem skew_eq (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    Y 1 0 - Y 0 1 = -I * (left ⬝ᵥ (Y *ᵥ right) - star left ⬝ᵥ (Y *ᵥ star right)) := by
  simp [left, right, dotProduct, Matrix.mulVec, Fin.sum_univ_two, map_ofNat]
  ring_nf
  rw [I_sq]
  ring

@[tmio T, powerlib_foundation] private theorem antiShift_dot (B : Matrix (Fin 2) (Fin 2) ℝ) :
    BlockCoreClosedForm.antiShift B = left ⬝ᵥ (B.map (algebraMap ℝ ℂ) *ᵥ star right) := by
  apply Complex.ext <;>
    simp [BlockCoreClosedForm.antiShift, left, right, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two] <;> ring

set_option maxHeartbeats 1000000 in
omit [DecidableEq X] in
/-- **A block core with one real stable pole in physical bilinear forms.** For real modal
coordinates `P`, `Q` with one real stable pole `l` (`A_s = [l]`, `ρ(e^{T l}) < 1`, `T = 2π/ω`), with
`u = physLeft Q`, `r = physRight P`, the pole's right and left vectors `p = P(·, 3)`,
`ℓ = Q(3, ·)`, `λ₁ = u A₀' r`, `g = u A₁ r̄`, `n = u A₀' r̄`:
`blockMixed 0 0 ω [l] (Q A₁ P) (Q A₀' P) = critMixed + 2 Re(−λ̄₁ c_P) + 2 Re((g/2) c̄_N)` with
`critMixed = −Im λ₁ |ū A₁ r|²/(4ω)
  + (2/ω)(Re(κ (g/2) n̄) − Im λ₁ |n|²)`, `κ = j conj(u A₁ r − ū A₁ r̄)/2`,
`c_P = (u A₀' p)(ℓ A₀' r)/(l − jω/2) + (u A₁ p)(ℓ Ā₁ r)/(4(l + jω/2))
  + (u Ā₁ p)(ℓ A₁ r)/(4(l − 3jω/2))`,
`c_N = (u A₀' p)(ℓ A₁ r̄)/(2(l − jω/2)) + (u A₁ p)(ℓ A₀' r̄)/(2(l + jω/2))`
(`BlockCoreClosedForm.projC_couplingP`, `BlockCoreClosedForm.antiShift_couplingN`). -/
@[tmio T, powerlib_foundation] theorem blockMixed_one {ω l : ℝ} (hω : 0 < ω)
    (P : Matrix X (Fin 2 ⊕ Fin 1) ℝ) (Q : Matrix (Fin 2 ⊕ Fin 1) X ℝ)
    (hρ : spectralRadius ℂ ((expS (!![l] : Matrix (Fin 1) (Fin 1) ℝ)
      (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) :
    blockMixed 0 0 ω !![l] (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P) =
      -(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).im *
          ‖star (physLeft Q) ⬝ᵥ (A1 *ᵥ physRight P)‖ ^ 2 / (4 * ω) +
        2 / ω * ((I * star (physLeft Q ⬝ᵥ (A1 *ᵥ physRight P) -
              star (physLeft Q) ⬝ᵥ (A1 *ᵥ star (physRight P))) / 2 *
            (physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2) *
            star (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ star (physRight P)))).re +
          -(physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).im *
            ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ star (physRight P))‖ ^ 2) +
        2 * (-star (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)) *
          ((physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ fun i => (P i (Sum.inr 0) : ℂ))) *
              ((l : ℂ) - ((ω / 2 : ℝ) : ℂ) * I)⁻¹ *
              ((fun j => (Q (Sum.inr 0) j : ℂ)) ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)) +
            1 / 4 * ((physLeft Q ⬝ᵥ (A1 *ᵥ fun i => (P i (Sum.inr 0) : ℂ))) *
              ((l : ℂ) + ((ω / 2 : ℝ) : ℂ) * I)⁻¹ *
              ((fun j => (Q (Sum.inr 0) j : ℂ)) ⬝ᵥ (A1.map star *ᵥ physRight P))) +
            1 / 4 * ((physLeft Q ⬝ᵥ (A1.map star *ᵥ fun i => (P i (Sum.inr 0) : ℂ))) *
              ((l : ℂ) - ((3 * ω / 2 : ℝ) : ℂ) * I)⁻¹ *
              ((fun j => (Q (Sum.inr 0) j : ℂ)) ⬝ᵥ (A1 *ᵥ physRight P))))).re +
        2 * (physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2 *
          star (1 / 2 * ((physLeft Q ⬝ᵥ
                (A0'.map (algebraMap ℝ ℂ) *ᵥ fun i => (P i (Sum.inr 0) : ℂ))) *
              ((l : ℂ) - ((ω / 2 : ℝ) : ℂ) * I)⁻¹ *
              ((fun j => (Q (Sum.inr 0) j : ℂ)) ⬝ᵥ (A1 *ᵥ star (physRight P)))) +
            1 / 2 * ((physLeft Q ⬝ᵥ (A1 *ᵥ fun i => (P i (Sum.inr 0) : ℂ))) *
              ((l : ℂ) + ((ω / 2 : ℝ) : ℂ) * I)⁻¹ *
              ((fun j => (Q (Sum.inr 0) j : ℂ)) ⬝ᵥ
                (A0'.map (algebraMap ℝ ℂ) *ᵥ star (physRight P)))))).re := by
  have hu' : Sum.elim left 0 ᵥ* Q.map (algebraMap ℝ ℂ) = physLeft Q := rfl
  have hr' : P.map (algebraMap ℝ ℂ) *ᵥ Sum.elim right 0 = physRight P := rfl
  have hus : Sum.elim (star left) 0 ᵥ* Q.map (algebraMap ℝ ℂ) =
      star (physLeft Q) := by rw [star_elim_vecMul, hu']
  have hrs : P.map (algebraMap ℝ ℂ) *ᵥ Sum.elim (star right) 0 =
      star (physRight P) := by rw [mulVec_star_elim, hr']
  have hBc : (Q * A0' * P).map (algebraMap ℝ ℂ) =
      Q.map (algebraMap ℝ ℂ) * A0'.map (algebraMap ℝ ℂ) * P.map (algebraMap ℝ ℂ) := by
    rw [Matrix.map_mul, Matrix.map_mul]
  have hB11 : (Q * A0' * P).toBlocks₁₁.map (algebraMap ℝ ℂ) =
      (Q.map (algebraMap ℝ ℂ) * A0'.map (algebraMap ℝ ℂ) * P.map (algebraMap ℝ ℂ)).toBlocks₁₁ := by
    rw [← hBc]; rfl
  have hB12 : (Q * A0' * P).toBlocks₁₂.map (algebraMap ℝ ℂ) =
      (Q.map (algebraMap ℝ ℂ) * A0'.map (algebraMap ℝ ℂ) * P.map (algebraMap ℝ ℂ)).toBlocks₁₂ := by
    rw [← hBc]; rfl
  have hB21 : (Q * A0' * P).toBlocks₂₁.map (algebraMap ℝ ℂ) =
      (Q.map (algebraMap ℝ ℂ) * A0'.map (algebraMap ℝ ℂ) * P.map (algebraMap ℝ ℂ)).toBlocks₂₁ := by
    rw [← hBc]; rfl
  have hA12 : (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)).toBlocks₁₂.map star =
      (Q.map (algebraMap ℝ ℂ) * A1.map star * P.map (algebraMap ℝ ℂ)).toBlocks₁₂ := by
    rw [← map_star_conj]; rfl
  have hA21 : (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)).toBlocks₂₁.map star =
      (Q.map (algebraMap ℝ ℂ) * A1.map star * P.map (algebraMap ℝ ℂ)).toBlocks₂₁ := by
    rw [← map_star_conj]; rfl
  have h1 : ∀ (x y : Fin 1 → ℂ) (c : ℂ), x ⬝ᵥ (!![c] *ᵥ y) = x 0 * c * y 0 := by
    intro x y c; simp [dotProduct, Matrix.mulVec]; ring
  have hne1 := sub_mul_I_ne l (ω / 2) (by positivity)
  have hne2 : (l : ℂ) - -(((ω / 2 : ℝ) : ℂ) * I) ≠ 0 := by
    rw [sub_neg_eq_add]
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hne3 := sub_mul_I_ne l (3 * ω / 2) (by positivity)
  have hcP := BlockCoreClosedForm.projC_couplingP hω !![l] (Q.map (algebraMap ℝ ℂ) * A1
      * P.map (algebraMap ℝ ℂ)) (Q * A0' * P) hρ
  have hcN := BlockCoreClosedForm.antiShift_couplingN hω !![l] (Q.map (algebraMap ℝ ℂ) * A1
      * P.map (algebraMap ℝ ℂ)) (Q * A0' * P) hρ
  rw [stableRes_one l hne1, stableRes_one l hne2, stableRes_one l hne3, hB12, hB21, hA12, hA21,
    h1, h1, h1] at hcP
  rw [stableRes_one l hne1, stableRes_one l hne2, hB12, hB21, h1, h1] at hcN
  simp only [dot_block₁₂, dot_block₂₁, hu', hr', hrs] at hcP hcN
  have hanti : SecondOrder.antiPump (Q.map (algebraMap ℝ ℂ) * A1
      * P.map (algebraMap ℝ ℂ)).toBlocks₁₁ = star (physLeft Q) ⬝ᵥ (A1 *ᵥ physRight P) := by
    rw [SecondOrder.antiPump, Element.pump, star_star, dot_block₁₁, hus, hr']
  have hskew : BlockCoreClosedForm.fundSkew (Q.map (algebraMap ℝ ℂ) * A1
      * P.map (algebraMap ℝ ℂ)).toBlocks₁₁ =
      I * star (physLeft Q ⬝ᵥ (A1 *ᵥ physRight P) - star (physLeft Q)
          ⬝ᵥ (A1 *ᵥ star (physRight P))) / 2 := by
    rw [BlockCoreClosedForm.fundSkew, skew_eq, dot_block₁₁, dot_block₁₁, hu', hus, hr', hrs]
    simp [star_mul']
  have hpump : Element.pump (Q.map (algebraMap ℝ ℂ) * A1
      * P.map (algebraMap ℝ ℂ)).toBlocks₁₁ left right = physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) :=
    BlockAveraging.pump_conj P Q A1
  have hn : BlockCoreClosedForm.antiShift (Q * A0' * P).toBlocks₁₁ =
      physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ star (physRight P)) := by
    rw [antiShift_dot, hB11, dot_block₁₁, hu', hrs]
  have hlam := BlockAveraging.shift_conj P Q A0'
  have him : shiftIm (Q * A0' * P) =
      (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).im := by rw [hlam]; simp
  have hre : shiftRe (Q * A0' * P) =
      (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)).re := by rw [hlam]; simp
  have hc : (((0 - shiftRe (Q * A0' * P) : ℝ) : ℂ) - ((0 - shiftIm (Q * A0' * P) : ℝ) : ℂ) * I) =
      -star (physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)) := by
    rw [him, hre]; apply Complex.ext <;> simp
  rw [blockMixed, BlockCoreClosedForm.critMixed, hc, hcP, hcN, hanti, hskew, hpump, hn, him,
    sub_neg_eq_add, zero_sub]

end OnePole

end powerlib.ParametricResonance.OrbitMixedClosedForm
