import theorem.ParametricResonance.CoupledAllOrders

/-! # Coupled block cores: the second-order coefficients and their limits

`CoupledAllOrders.physCoupledN P Q A_s ω A₀' A₁ L R̂` is the graded harmonic data of a coupled
block core with remainder harmonics `R̂_{n,h}` (`|h| ≤ L`). Its first-order coefficients `a₁`,
`b₁` do not depend on `L ≥ 1` nor on `R̂` (`CoupledAllOrders.aG_one_physCoupledN`,
`CoupledAllOrders.bG_one_physCoupledN`). This file gives the second-order coefficients `a₂`, `b₂`
in the same way and passes to the limit along trigonometric approximations of a continuous
remainder.

* `aG_two_physCoupledN`: for `L ≥ 1`, `a₂ = a₂⁰ + (modU Q R̂_{0,0} P modV)_{pp}`, where `a₂⁰` is
  `a₂` of `L = 1` with no remainder: the remainders enter only through the mean `R̂_{0,0}` of the
  first remainder grade.
* `bG_two_physCoupledN`: for `L ≥ 1`, `b₂ = b₂⁰ + (modU Q R̂_{0,−1} P modV)_{qp}`.
* `coupled_two_tendsto`: if `Rᵐ(t) = ∑_{|h| ≤ Lₘ} e^{jhωt} R̂ᵐ_{0,h}` (`Lₘ ≥ 1`) is bounded on
  `[0, T]`, `T = 2π/ω`, and converges pointwise there to `R₀(t)`, then
  `a₂(Gₘ) → a₂⁰ + (1/T) ∫₀ᵀ (modU Q R₀(t) P modV)_{pp} dt` and
  `b₂(Gₘ) → b₂⁰ + (1/T) ∫₀ᵀ e^{jωt} (modU Q R₀(t) P modV)_{qp} dt`. The proof reads `R̂ᵐ_{0,k}` as
  the Fourier coefficient `(1/T) ∫₀ᵀ e^{−jkωt} Rᵐ(t) dt` (orthogonality of the harmonics over a
  period) and uses dominated convergence. No continuity of the limit `R₀` is needed.

Scope.
* Generic mathematics; no model family.
* Second order only. `CoupledAllOrders.coupled_harmG_tendsto` gives convergence of
  `harmG Gₘ j` and `Re a_{j+1}(Gₘ)` for every `j ≤ N`; the complex `a_j`, `b_j` themselves are
  covered here for `j ≤ 2` (`j = 1`: constant). Not covered: `Im a_j(Gₘ)`, `b_j(Gₘ)` for `j ≥ 3`.
  At `j = 3` they are still affine in finitely many remainder harmonics (of the first two grades),
  so the argument here extends but is not carried out; from `j = 4` on they contain sums
  `∑_{|h| ≤ L} R̂_{0,h} (…) R̂_{0,−h}` over all harmonics, which need `ℓ²` estimates.

Source: the wave-14 question of this library (convergence of the individual coefficients
`aG`, `bG` along the approximation, left open by the report on
`theorem/ParametricResonance/CoupledAllOrders.lean`); `GradedHarmonic.cG_succ`,
`CoupledAllOrders.physCoupledN` (`theorem/ParametricResonance/GradedHarmonic.lean`,
`theorem/ParametricResonance/CoupledAllOrders.lean`); dominated convergence
(`intervalIntegral.tendsto_integral_filter_of_dominated_convergence`, Mathlib).

Results.
* `aG_two_physCoupledN` — `a₂` through the mean of the first remainder grade.
* `bG_two_physCoupledN` — `b₂` through the harmonic `R̂_{0,−1}` of the first remainder grade.
* `coupled_two_tendsto` — `a₂(Gₘ)`, `b₂(Gₘ)` converge, with explicit limits.
-/

noncomputable section
namespace powerlib.ParametricResonance.CoupledSecondCoeffs

open Matrix Complex Set Filter Topology Finset
open scoped Matrix.Norms.Operator
open BlockThirdOrderClosedForm (HData coreData modU modV c0)
open BlockAllOrdersHarmonic (hR)
open GradedHarmonic
open CoupledThirdOrder (grade0)
open CoupledAllOrders (coupledDataN physCoupledN)

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]


omit [DecidableEq X] in
/-- Grade `0` of `physCoupledN` acts through the harmonics `|h| ≤ 1` only. -/
@[tmio T, powerlib_foundation] private theorem linG_zero_eq (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) (ω : ℝ) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {L : ℕ} (hL : 1 ≤ L) (Rh Rh' : ℕ → ℤ → Matrix X X ℂ)
    (c : ℤ → Fin 2 ⊕ Y → ℂ) (m : ℤ) :
    (physCoupledN P Q As ω A0' A1 L Rh).linG 0 c m =
      (physCoupledN P Q As ω A0' A1 1 Rh').linG 0 c m := by
  simp only [GData.linG, physCoupledN, coupledDataN, ite_true]
  symm
  refine Finset.sum_subset (fun h hh => ?_) (fun h _ hh => ?_)
  · simp only [hR, Finset.mem_Icc] at hh ⊢; omega
  · have h0 : h ≠ 0 := fun e => hh (by simp [hR, e])
    have h1 : h ≠ 1 := fun e => hh (by simp [hR, e])
    have h2 : h ≠ -1 := fun e => hh (by simp [hR, e])
    simp [grade0, h0, h1, h2]

omit [DecidableEq X] in
/-- The first-order harmonics `c₁` of `physCoupledN` do not depend on the harmonic order
`L ≥ 1` nor on the remainders. -/
@[tmio T, powerlib_foundation] private theorem cG_one_eq (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) (ω : ℝ) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {L : ℕ} (hL : 1 ≤ L) (Rh Rh' : ℕ → ℤ → Matrix X X ℂ) :
    (physCoupledN P Q As ω A0' A1 L Rh).cG 1 = (physCoupledN P Q As ω A0' A1 1 Rh').cG 1 := by
  let G := physCoupledN P Q As ω A0' A1 L Rh
  let G' := physCoupledN P Q As ω A0' A1 1 Rh'
  show G.cG 1 = G'.cG 1
  have hd : ∀ k, G.drive G.cG 0 k = G'.drive G'.cG 0 k := fun k => by
    simp only [GData.drive, zero_add, Finset.sum_range_one, Nat.sub_zero, GData.cG_zero]
    exact linG_zero_eq P Q As ω A0' A1 hL Rh Rh' c0 k
  funext m
  have hr : G.rhsG 0 m = G'.rhsG 0 m := by
    simp only [GData.rhsG, GData.rhsD, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      GData.aD, GData.bD, zero_smul, Nat.reduceSub, GData.cG_zero]
    rw [hd m, hd 1, hd (-1)]
  have hb : G.base = G'.base := by
    simp only [GData.base, G, G', physCoupledN, coupledDataN]
  rw [GData.cG_succ, GData.cG_succ, hr, hb]

omit [DecidableEq X] in
/-- **`a₂` depends on the remainders only through the mean `R̂_{0,0}` of the first remainder
grade**: for every harmonic order `L ≥ 1` and remainder harmonics `R̂`,
`a₂ = a₂⁰ + (modU Q R̂_{0,0} P modV)_{pp}`, where `a₂⁰` is `a₂` of `L = 1` with no remainder. -/
@[tmio T, powerlib_foundation] theorem aG_two_physCoupledN (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) (ω : ℝ) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {L : ℕ} (hL : 1 ≤ L) (Rh : ℕ → ℤ → Matrix X X ℂ) :
    (physCoupledN P Q As ω A0' A1 L Rh).aG 2 = (physCoupledN P Q As ω A0' A1 1 0).aG 2 +
      (modU * (Q.map (algebraMap ℝ ℂ) * Rh 0 0 * P.map (algebraMap ℝ ℂ)) * modV :
        Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (Sum.inl 0) (Sum.inl 0) := by
  have key : ∀ (L' : ℕ) (Rh' : ℕ → ℤ → Matrix X X ℂ), 1 ≤ L' →
      (physCoupledN P Q As ω A0' A1 L' Rh').aG 2 =
        (physCoupledN P Q As ω A0' A1 L' Rh').linG 0
          ((physCoupledN P Q As ω A0' A1 L' Rh').cG 1) 1 (Sum.inl 0) +
        (modU * (Q.map (algebraMap ℝ ℂ) * Rh' 0 0 * P.map (algebraMap ℝ ℂ)) * modV :
          Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (Sum.inl 0) (Sum.inl 0) := by
    intro L' Rh' hL'
    simp only [GData.aG, GData.aD, GData.drive, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.sub_zero, Nat.sub_self, GData.cG_zero, Pi.add_apply]
    congr 1
    rw [GData.linG, Finset.sum_apply, Finset.sum_eq_single (0 : ℤ)]
    · simp [physCoupledN, coupledDataN, c0, Matrix.mulVec_single]
    · intro h _ hh
      have : (1 : ℤ) - 2 * h ≠ 1 := by omega
      simp [c0, this]
    · intro h; exact absurd (by simp [hR]) h
  rw [key L Rh hL, key 1 0 le_rfl, cG_one_eq P Q As ω A0' A1 hL Rh 0,
    linG_zero_eq P Q As ω A0' A1 hL Rh 0]
  simp


omit [DecidableEq X] in
/-- **`b₂` depends on the remainders only through the harmonic `R̂_{0,−1}` of the first
remainder grade**: for every harmonic order `L ≥ 1` and remainder harmonics `R̂`,
`b₂ = b₂⁰ + (modU Q R̂_{0,−1} P modV)_{qp}`, where `b₂⁰` is `b₂` of `L = 1` with no
remainder. -/
@[tmio T, powerlib_foundation] theorem bG_two_physCoupledN (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) (ω : ℝ) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {L : ℕ} (hL : 1 ≤ L) (Rh : ℕ → ℤ → Matrix X X ℂ) :
    (physCoupledN P Q As ω A0' A1 L Rh).bG 2 = (physCoupledN P Q As ω A0' A1 1 0).bG 2 +
      (modU * (Q.map (algebraMap ℝ ℂ) * Rh 0 (-1) * P.map (algebraMap ℝ ℂ)) * modV :
        Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (Sum.inl 1) (Sum.inl 0) := by
  have key : ∀ (L' : ℕ) (Rh' : ℕ → ℤ → Matrix X X ℂ), 1 ≤ L' →
      (physCoupledN P Q As ω A0' A1 L' Rh').bG 2 =
        (physCoupledN P Q As ω A0' A1 L' Rh').linG 0
          ((physCoupledN P Q As ω A0' A1 L' Rh').cG 1) (-1) (Sum.inl 1) +
        (modU * (Q.map (algebraMap ℝ ℂ) * Rh' 0 (-1) * P.map (algebraMap ℝ ℂ)) * modV :
          Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (Sum.inl 1) (Sum.inl 0) := by
    intro L' Rh' hL'
    simp only [GData.bG, GData.bD, GData.drive, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.sub_zero, Nat.sub_self, GData.cG_zero, Pi.add_apply]
    congr 1
    rw [GData.linG, Finset.sum_apply, Finset.sum_eq_single (-1 : ℤ)]
    · simp [physCoupledN, coupledDataN, c0, Matrix.mulVec_single]
    · intro h _ hh
      have : (-1 : ℤ) - 2 * h ≠ 1 := by omega
      simp [c0, this]
    · intro h; exact (h (by simp only [hR, Finset.mem_Icc, physCoupledN, coupledDataN]; omega)).elim
  rw [key L Rh hL, key 1 0 le_rfl, cG_one_eq P Q As ω A0' A1 hL Rh 0,
    linG_zero_eq P Q As ω A0' A1 hL Rh 0]
  simp

omit [DecidableEq X] [DecidableEq Y] in
/-- An entry of `U (A M B) V` is linear in `M`: on a finite combination it is the combination
of the entries. -/
@[tmio T, powerlib_foundation] private theorem entry_sum {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (M : ι → Matrix X X ℂ) (U V : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (A : Matrix (Fin 2 ⊕ Y) X ℂ) (B : Matrix X (Fin 2 ⊕ Y) ℂ) (i j : Fin 2 ⊕ Y) :
    (U * (A * (∑ h ∈ s, c h • M h) * B) * V) i j = ∑ h ∈ s, c h * (U * (A * M h * B) * V) i j := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul]

/-- The mean of a harmonic `e^{jnωt}` over the period `2π/ω`: `T` for `n = 0`, else `0`. -/
@[tmio T, powerlib_foundation] private theorem integral_exp_int {ω : ℝ} (hω : 0 < ω) (n : ℤ) :
    ∫ t in (0 : ℝ)..2 * Real.pi / ω, Complex.exp (I * (n : ℂ) * (ω : ℂ) * (t : ℂ)) =
      if n = 0 then ((2 * Real.pi / ω : ℝ) : ℂ) else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
    have hc : I * (n : ℂ) * (ω : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero I_ne_zero (by exact_mod_cast hn)) (by exact_mod_cast hω.ne')
    rw [integral_exp_mul_complex hc]
    have e : I * (n : ℂ) * (ω : ℂ) * ((2 * Real.pi / ω : ℝ) : ℂ) = n * (2 * Real.pi * I) := by
      push_cast; field_simp
    rw [e, Complex.exp_int_mul_two_pi_mul_I]; simp

/-- **Fourier coefficients of a trigonometric polynomial**: for `|k| ≤ L`,
`∫₀ᵀ e^{−jkωt} ∑_{|h| ≤ L} e^{jhωt} aₕ dt = T a_k`, `T = 2π/ω`. -/
@[tmio T, powerlib_foundation] private theorem integral_coeff {ω : ℝ} (hω : 0 < ω) {L : ℕ}
    (a : ℤ → ℂ) {k : ℤ} (hk : k ∈ hR L) :
    ∫ t in (0 : ℝ)..2 * Real.pi / ω, Complex.exp (-(I * (k : ℂ) * (ω : ℂ) * (t : ℂ))) *
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) * a h =
      ((2 * Real.pi / ω : ℝ) : ℂ) * a k := by
  have e : ∀ t : ℝ, Complex.exp (-(I * (k : ℂ) * (ω : ℂ) * (t : ℂ))) *
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) * a h =
      ∑ h ∈ hR L, a h * Complex.exp (I * ((h - k : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ)) := by
    intro t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_left_comm, ← mul_assoc, ← Complex.exp_add, mul_comm]
    congr 2
    push_cast; ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum fun h _ => (by fun_prop :
    Continuous fun t : ℝ => a h * Complex.exp (I * ((h - k : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ)))
      |>.intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_int hω, sub_eq_zero]
  rw [Finset.sum_eq_single k (fun h _ hh => by simp [hh]) (fun h => absurd hk h)]
  simp [mul_comm]

/-- **Fourier coefficients of convergent approximants converge**: if
`Rᵐ(t) = ∑_{|h| ≤ Lₘ} e^{jhωt} R̂ᵐ_h` is bounded on `[0, T]` and converges pointwise there to
`R(t)`, and `|k| ≤ Lₘ` for every `m`, then every entry of `modU Q R̂ᵐ_k P modV` tends to
`(1/T) ∫₀ᵀ e^{−jkωt} (modU Q R(t) P modV)ᵢⱼ dt`. -/
@[tmio T, powerlib_foundation] private theorem coeff_tendsto {ω : ℝ} (hω : 0 < ω)
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (R : ℝ → Matrix X X ℝ)
    {Lm : ℕ → ℕ} {Rm : ℕ → ℝ → Matrix X X ℝ} {Rhm : ℕ → ℤ → Matrix X X ℂ}
    (hRhm : ∀ m t, (Rm m t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR (Lm m), Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rhm m h)
    {B : ℝ} (hb : ∀ m, ∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖Rm m t‖ ≤ B)
    (hl : ∀ t ∈ Icc 0 (2 * Real.pi / ω), Tendsto (fun m => Rm m t) atTop (𝓝 (R t)))
    {k : ℤ} (hk : ∀ m, k ∈ hR (Lm m)) (i j : Fin 2 ⊕ Y) (Φ : Matrix X X ℂ → ℂ)
    (hΦ : Φ = fun M => (modU * (Q.map (algebraMap ℝ ℂ) * M * P.map (algebraMap ℝ ℂ)) *
      modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) i j) :
    Tendsto (fun m => Φ (Rhm m k)) atTop
      (𝓝 (((ω / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (0 : ℝ)..2 * Real.pi / ω,
        Complex.exp (-(I * (k : ℂ) * (ω : ℂ) * (t : ℂ))) * Φ ((R t).map (algebraMap ℝ ℂ)))) := by
  have hT : 0 < 2 * Real.pi / ω := div_pos (by positivity) hω
  have hTc : ((ω / (2 * Real.pi) : ℝ) : ℂ) * ((2 * Real.pi / ω : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, mul_comm ω, div_self (by positivity),
      Complex.ofReal_one]
  have hexp : ∀ m t, Φ ((Rm m t).map (algebraMap ℝ ℂ)) =
      ∑ h ∈ hR (Lm m), Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) * Φ (Rhm m h) := by
    intro m t; rw [hΦ]; dsimp only; rw [hRhm, entry_sum]
  have hc : ∀ m, Φ (Rhm m k) = ((ω / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t in (0 : ℝ)..2 * Real.pi / ω, Complex.exp (-(I * (k : ℂ) * (ω : ℂ) * (t : ℂ))) *
        Φ ((Rm m t).map (algebraMap ℝ ℂ)) := by
    intro m
    simp_rw [hexp m]
    rw [integral_coeff hω _ (hk m), ← mul_assoc, hTc, one_mul]
  have hΦc : Continuous fun M : Matrix X X ℝ => Φ (M.map (algebraMap ℝ ℂ)) := by
    rw [hΦ]
    exact ((continuous_const.matrix_mul ((continuous_const.matrix_mul
      (continuous_id.matrix_map Complex.continuous_ofReal)).matrix_mul
        continuous_const)).matrix_mul continuous_const).matrix_elem i j
  refine (Tendsto.const_mul _ ?_).congr fun m => (hc m).symm
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => ‖(modU : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ *
      (‖Q.map (algebraMap ℝ ℂ)‖ * B * ‖P.map (algebraMap ℝ ℂ)‖) *
        ‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun m => Continuous.aestronglyMeasurable ?_
    simp_rw [hexp m]
    fun_prop
  · refine Eventually.of_forall fun m => Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hT.le] at ht
    have hn : ‖Complex.exp (-(I * (k : ℂ) * (ω : ℂ) * (t : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, hn, one_mul, hΦ]
    refine (LTI.entry_le_opNorm _ i j).trans ?_
    refine (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [LTI.norm_map_algebraMap]
    exact hb m t (Ioc_subset_Icc_self ht)
  · refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hT.le] at ht
    exact ((hΦc.tendsto _).comp (hl t (Ioc_subset_Icc_self ht))).const_mul _

/-- **The second-order coefficients converge, with explicit limits.** Let `Rᵐ(t) =
∑_{|h| ≤ Lₘ} e^{jhωt} R̂ᵐ_{0,h}` (`Lₘ ≥ 1`) approximate the first remainder grade `R₀`:
bounded on `[0, T]`, `T = 2π/ω`, and convergent pointwise there to `R₀(t)`. Then for
`Gₘ = physCoupledN P Q A_s ω A₀' A₁ Lₘ R̂ᵐ` (any higher grades `R̂ᵐ_{n,h}`, `n ≥ 1`),
`a₂(Gₘ) → a₂⁰ + (1/T) ∫₀ᵀ (modU Q R₀(t) P modV)_{pp} dt` and
`b₂(Gₘ) → b₂⁰ + (1/T) ∫₀ᵀ e^{jωt} (modU Q R₀(t) P modV)_{qp} dt`, where `a₂⁰`, `b₂⁰` are those of
`L = 1` with no remainder. In particular `Im a₂(Gₘ)` and `b₂(Gₘ)` converge. -/
@[tmio T, powerlib_foundation] theorem coupled_two_tendsto {ω : ℝ} (hω : 0 < ω)
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (R0 : ℝ → Matrix X X ℝ) {Lm : ℕ → ℕ}
    (hL : ∀ m, 1 ≤ Lm m) {Rm : ℕ → ℝ → Matrix X X ℝ} {Rhm : ℕ → ℕ → ℤ → Matrix X X ℂ}
    (hRhm : ∀ m t, (Rm m t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR (Lm m), Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rhm m 0 h)
    {B : ℝ} (hb : ∀ m, ∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖Rm m t‖ ≤ B)
    (hl : ∀ t ∈ Icc 0 (2 * Real.pi / ω), Tendsto (fun m => Rm m t) atTop (𝓝 (R0 t))) :
    Tendsto (fun m => (physCoupledN P Q As ω A0' A1 (Lm m) (Rhm m)).aG 2) atTop
      (𝓝 ((physCoupledN P Q As ω A0' A1 1 0).aG 2 +
        ((ω / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (0 : ℝ)..2 * Real.pi / ω,
          (modU * (Q.map (algebraMap ℝ ℂ) * (R0 t).map (algebraMap ℝ ℂ) *
            P.map (algebraMap ℝ ℂ)) * modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
              (Sum.inl 0) (Sum.inl 0))) ∧
    Tendsto (fun m => (physCoupledN P Q As ω A0' A1 (Lm m) (Rhm m)).bG 2) atTop
      (𝓝 ((physCoupledN P Q As ω A0' A1 1 0).bG 2 +
        ((ω / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (0 : ℝ)..2 * Real.pi / ω,
          Complex.exp (I * (ω : ℂ) * (t : ℂ)) *
            (modU * (Q.map (algebraMap ℝ ℂ) * (R0 t).map (algebraMap ℝ ℂ) *
              P.map (algebraMap ℝ ℂ)) * modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
                (Sum.inl 1) (Sum.inl 0))) := by
  have h0 := coeff_tendsto hω P Q R0 (Rhm := fun m => Rhm m 0) hRhm hb hl (k := 0)
    (fun m => by simp [hR]) (Sum.inl 0) (Sum.inl 0) _ rfl
  have h1 := coeff_tendsto hω P Q R0 (Rhm := fun m => Rhm m 0) hRhm hb hl (k := -1)
    (fun m => by simp [hR]; have := hL m; omega) (Sum.inl 1) (Sum.inl 0) _ rfl
  simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] at h0
  simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_mul, neg_neg] at h1
  refine ⟨(h0.const_add _).congr fun m => ?_, (h1.const_add _).congr fun m => ?_⟩
  · rw [aG_two_physCoupledN P Q As ω A0' A1 (hL m)]
  · rw [bG_two_physCoupledN P Q As ω A0' A1 (hL m)]

end powerlib.ParametricResonance.CoupledSecondCoeffs
