import theorem.ParametricResonance.CoupledAllOrders

/-! # Coupled block cores: the coefficients of orders two and three and their limits

`CoupledAllOrders.physCoupledN P Q A_s ω A₀' A₁ L R̂` is the graded harmonic data of a coupled
block core with remainder harmonics `R̂_{n,h}` (`|h| ≤ L`). Its first-order coefficients `a₁`,
`b₁` do not depend on `L ≥ 1` nor on `R̂` (`CoupledAllOrders.aG_one_physCoupledN`,
`CoupledAllOrders.bG_one_physCoupledN`). This file gives the second-order coefficients `a₂`, `b₂`
in the same way, shows that the coefficients up to third order involve only the remainder
harmonics `|h| ≤ 2`, and passes to the limit along trigonometric approximations of a continuous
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
* `cG_congr`, `continuous_cG` (generic graded data): the harmonics `c_i` and coefficients `a_j`,
  `b_j` up to order `n + 1` depend on the grades only through their action `linG g`, `g ≤ n`, and
  they are continuous in grades `K g h` that depend continuously on a parameter.
* `coeffs_three_physCoupledN`: for `L ≥ 2` and `j ≤ 3`, `a_j`, `b_j` of `physCoupledN … L R̂`
  are those of `physCoupledN … 2 R̂`. The harmonics `c₂(m)`, `|m| ≤ 3`, do not depend on `L ≥ 2`,
  and `c₁` vanishes for `|m| > 3`.
* `coupled_three_tendsto`: if `Rᵐₙ(t) = ∑_{|h| ≤ Lₘ} e^{jhωt} R̂ᵐ_{n,h}` (`Lₘ ≥ 2`, `n < 2`) is
  bounded on `[0, T]` and converges pointwise there to `Rₙ(t)`, then for every `j ≤ 3`,
  `a_j(Gₘ)` and `b_j(Gₘ)` converge to `a_j`, `b_j` of `physCoupledN … 2 R̂` with the Fourier
  coefficients `R̂_{n,h} = fourierHat ω Rₙ h` of the limits.
* `coupled_bounded_tendsto`: approximants of bounded harmonic order `1 ≤ Lₘ ≤ L̄` of the first
  `N` remainder grades. Then every `a_j(Gₘ)`, `b_j(Gₘ)`, `j ≤ N + 1`, converges to `a_j`, `b_j`
  of `physCoupledN … L̄ R̂` with the Fourier coefficients `R̂_{n,h} = fourierHat ω Rₙ h`.

Scope.
* Generic mathematics; no model family.
* Orders two and three. `CoupledAllOrders.coupled_harmG_tendsto` gives convergence of
  `harmG Gₘ j` and `Re a_{j+1}(Gₘ)` for every `j ≤ N`; the complex `a_j`, `b_j` themselves are
  covered here for `j ≤ 3` (`j = 1`: constant), with explicit limits, and for every `j` when the
  harmonic order `Lₘ` of the approximants is bounded. From `j = 4` on they contain sums
  `∑_{|h| ≤ L} R̂_{0,h} (…) R̂_{0,−h}` over all harmonics, so no fixed truncation gives them
  (`CoupledKappaTruncation.truncation_witness`). For unbounded `Lₘ` the `ℓ²` estimates (the decay
  `1/|m|` of the harmonic solve, uniform bounds and `ℓ²`-Lipschitz bounds of every `a_j`, `b_j`)
  and the convergence of every `a_j(Gₘ)`, `b_j(Gₘ)` when the modal kernels are bounded and Cauchy
  in `ℓ²` are in `CoupledUnboundedCoeffs` (`CoupledUnboundedCoeffs.coeffs_tendsto_of_l2`). That
  `ℓ²` hypothesis follows from bounded pointwise convergence of the approximants (Parseval's
  identity), so every `a_j(Gₘ)`, `b_j(Gₘ)` converges with unbounded `Lₘ`, to `a_j`, `b_j` of the
  recursion over all harmonics with `R̂_{n,h} = fourierHat ω Rₙ h`, which is also the limit as
  `L → ∞` of `a_j`, `b_j` of `physCoupledN … L R̂`
  (`CoupledUnboundedLimits.coupled_unbounded_tendsto`).

Source: the wave-14 question of this library (convergence of the individual coefficients
`aG`, `bG` along the approximation, left open by the report on
`theorem/ParametricResonance/CoupledAllOrders.lean`); `GradedHarmonic.cG_succ`,
`CoupledAllOrders.physCoupledN` (`theorem/ParametricResonance/GradedHarmonic.lean`,
`theorem/ParametricResonance/CoupledAllOrders.lean`); dominated convergence
(`intervalIntegral.tendsto_integral_filter_of_dominated_convergence`, Mathlib); the support bound
`GradedHarmonic.GData.cG_eq_zero` and the congruence `GradedHarmonic.GData.rhsD_congr`.

Results.
* `aG_two_physCoupledN` — `a₂` through the mean of the first remainder grade.
* `bG_two_physCoupledN` — `b₂` through the harmonic `R̂_{0,−1}` of the first remainder grade.
* `coupled_two_tendsto` — `a₂(Gₘ)`, `b₂(Gₘ)` converge, with explicit limits.
* `cG_congr` — the graded coefficients through the action of the grades.
* `continuous_solve` — the harmonic solve is continuous.
* `continuous_cG` — the graded coefficients are continuous in the grades.
* `coeffs_three_physCoupledN` — `a_j`, `b_j` (`j ≤ 3`) through the harmonics `|h| ≤ 2` only.
* `integral_coeff` — the Fourier coefficients of a trigonometric polynomial.
* `fourierHat` — the Fourier coefficients of a real matrix function (definition).
* `fourierHat_tendsto` — the harmonics of convergent approximants tend to the Fourier
  coefficients of the limit.
* `coupled_three_tendsto` — `a_j(Gₘ)`, `b_j(Gₘ)` (`j ≤ 3`) converge, with explicit limits.
* `coupled_bounded_tendsto` — bounded harmonic order: every `a_j(Gₘ)`, `b_j(Gₘ)` converges.
-/

noncomputable section
namespace powerlib.ParametricResonance.CoupledSecondCoeffs

open Matrix Complex Set Filter Topology Finset
open scoped Matrix.Norms.Operator
open BlockThirdOrderClosedForm (HData coreData modU modV c0 cj)
open BlockAllOrdersHarmonic (hR)
open GradedHarmonic
open CoupledThirdOrder (grade0)
open CoupledAllOrders (coupledDataN physCoupledN aG_one_physCoupledN bG_one_physCoupledN)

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

/-- **Fourier coefficients of a trigonometric polynomial**:
`∫₀ᵀ e^{−jkωt} ∑_{|h| ≤ L} e^{jhωt} aₕ dt = T a_k` for `|k| ≤ L` and `0` otherwise, `T = 2π/ω`. -/
@[tmio T, powerlib_foundation] theorem integral_coeff {ω : ℝ} (hω : 0 < ω) {L : ℕ}
    (a : ℤ → ℂ) (k : ℤ) :
    ∫ t in (0 : ℝ)..2 * Real.pi / ω, Complex.exp (-(I * (k : ℂ) * (ω : ℂ) * (t : ℂ))) *
      ∑ h ∈ hR L, Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) * a h =
      ((2 * Real.pi / ω : ℝ) : ℂ) * if k ∈ hR L then a k else 0 := by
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
  split_ifs with hk
  · rw [Finset.sum_eq_single k (fun h _ hh => by simp [hh]) (fun h => absurd hk h)]
    simp [mul_comm]
  · rw [Finset.sum_eq_zero fun h hh => by simp [show h ≠ k from fun e => hk (e ▸ hh)]]
    simp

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
    rw [integral_coeff hω _ k, ite_eq_left (hk m), ← mul_assoc, hTc, one_mul]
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

/-! ## Third order: truncation independence, continuity, limits -/

/-- **The graded coefficients depend on the grades only through their action**: if two graded
data have the same `ν`, `A_s` and the same action `linG g` of the grades `g ≤ n`, then their
harmonics `c_i` (`i ≤ n + 1`) and coefficients `a_j`, `b_j` (`j ≤ n + 1`) agree. -/
@[tmio T, powerlib_foundation] theorem cG_congr {G G' : GData Y} (hν : G.ν = G'.ν)
    (hA : G.As = G'.As) {n : ℕ} (hK : ∀ g ≤ n, G.linG g = G'.linG g) :
    (∀ i ≤ n + 1, G.cG i = G'.cG i) ∧ ∀ j ≤ n + 1, G.aG j = G'.aG j ∧ G.bG j = G'.bG j := by
  have hd : ∀ k ≤ n, ∀ c, G.drive c k = G'.drive c k := fun k hk c => by
    funext m
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [hK g (by have := Finset.mem_range.mp hg; omega)]
  have hab : ∀ j ≤ n + 1, ∀ c, G.aD c j = G'.aD c j ∧ G.bD c j = G'.bD c j := by
    intro j hj c
    rcases j with _ | j
    · simp only [GData.aD, GData.bD, and_self]
    · exact ⟨by rw [GData.aD, GData.aD, hd j (by omega)],
        by rw [GData.bD, GData.bD, hd j (by omega)]⟩
  have hb : G.base = G'.base := by simp only [GData.base, hν, hA]
  have hc : ∀ i ≤ n + 1, G.cG i = G'.cG i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases i with _ | i
      · rw [GData.cG_zero, GData.cG_zero]
      · funext m
        rw [GData.cG_succ, GData.cG_succ, hb, GData.rhsG, GData.rhsG,
          GData.rhsD_congr (c' := G'.cG) fun k hk => ih k (by omega) (by omega)]
        congr 1
        rw [GData.rhsD, GData.rhsD, hd i (by omega)]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        rw [(hab j (by omega) _).1, (hab j (by omega) _).2]
  refine ⟨hc, fun j hj => ?_⟩
  have e : ∀ k ≤ n, G.cG k = G'.cG k := fun k hk => hc k (by omega)
  rcases j with _ | j
  · simp only [GData.aG, GData.bG, GData.aD, GData.bD, and_self]
  · simp only [GData.aG, GData.bG, GData.aD, GData.bD]
    rw [hd j (by omega), GData.drive_congr fun k hk => e k (by omega)]
    exact ⟨rfl, rfl⟩

/-- The harmonic solve `HData.solve m` is continuous. -/
@[tmio T, powerlib_foundation] theorem continuous_solve (D : HData Y) (m : ℤ) :
    Continuous (D.solve m) := by
  unfold HData.solve
  refine continuous_pi fun i => ?_
  rcases i with i | i
  · fin_cases i
    · exact (continuous_apply _).div_const _
    · exact (continuous_apply _).div_const _
  · exact (continuous_apply i).comp (continuous_const.matrix_mulVec (continuous_pi fun y =>
      continuous_apply _))

/-- **The graded coefficients are continuous in the grades**: for a family `G z` of graded data
with fixed `ν`, `A_s`, `L` and grades `K g h` continuous in `z`, every harmonic `c_n(m)` and every
coefficient `a_j`, `b_j` is continuous in `z`. -/
@[tmio T, powerlib_foundation] theorem continuous_cG {Z : Type*} [TopologicalSpace Z]
    (G : Z → GData Y) (G₀ : GData Y) (hb : ∀ z, (G z).base = G₀.base) (hL : ∀ z, (G z).L = G₀.L)
    (hK : ∀ g h, Continuous fun z => (G z).K g h) :
    (∀ n m, Continuous fun z => (G z).cG n m) ∧
      ∀ j, (Continuous fun z => (G z).aG j) ∧ Continuous fun z => (G z).bG j := by
  have hcj : Continuous (cj : (Fin 2 ⊕ Y → ℂ) → (Fin 2 ⊕ Y → ℂ)) :=
    continuous_pi fun i => (continuous_apply _).star
  have hdr : ∀ n, (∀ i ≤ n, ∀ m, Continuous fun z => (G z).cG i m) →
      ∀ m', Continuous fun z => (G z).drive (G z).cG n m' := by
    intro n ih m'
    simp only [GData.drive, GData.linG, hL]
    refine continuous_finsetSum _ fun g hg => continuous_finsetSum _ fun h _ => ?_
    exact (hK g h).matrix_mulVec (ih _ (by have := Finset.mem_range.mp hg; omega) _)
  have hc : ∀ n m, Continuous fun z => (G z).cG n m := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro m
      rcases n with _ | n
      · simp only [GData.cG_zero]; exact continuous_const
      · have hd : ∀ k ≤ n, ∀ m', Continuous fun z => (G z).drive (G z).cG k m' :=
          fun k hk => hdr k fun i hi => ih i (by omega)
        simp only [GData.cG_succ, hb, GData.rhsG, GData.rhsD]
        refine (continuous_solve _ m).comp ((hd n le_rfl m).sub ?_)
        rw [show (fun z => ∑ j ∈ range (n + 1 + 1), ((G z).aD (G z).cG j •
            (G z).cG (n + 1 - j) m + (G z).bD (G z).cG j • cj ((G z).cG (n + 1 - j) (-m)))) =
            fun z => ∑ j ∈ range (n + 1), ((G z).aD (G z).cG (j + 1) • (G z).cG (n - j) m +
            (G z).bD (G z).cG (j + 1) • cj ((G z).cG (n - j) (-m))) from funext fun z => by
          rw [Finset.sum_range_succ']
          simp only [GData.aD, GData.bD, zero_smul, add_zero, Nat.add_sub_add_right]]
        refine continuous_finsetSum _ fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        simp only [GData.aD, GData.bD]
        exact (((continuous_apply _).comp (hd j (by omega) 1)).smul (ih _ (by omega) _)).add
          (((continuous_apply _).comp (hd j (by omega) (-1))).smul
            (hcj.comp (ih _ (by omega) _)))
  refine ⟨hc, fun j => ?_⟩
  rcases j with _ | j
  · simp only [GData.aG, GData.bG, GData.aD, GData.bD]
    exact ⟨continuous_const, continuous_const⟩
  · simp only [GData.aG, GData.bG, GData.aD, GData.bD]
    exact ⟨(continuous_apply _).comp (hdr j (fun i _ => hc i) 1),
      (continuous_apply _).comp (hdr j (fun i _ => hc i) (-1))⟩

/-- The right-hand side of order two of the graded recursion. -/
@[tmio T, powerlib_foundation] theorem rhsG_one (G : GData Y) (m : ℤ) :
    G.rhsG 1 m = G.linG 0 (G.cG 1) m + G.linG 1 (G.cG 0) m - (G.aG 1 • G.cG 1 m +
      G.bG 1 • cj (G.cG 1 (-m)) + (G.aG 2 • G.cG 0 m + G.bG 2 • cj (G.cG 0 (-m)))) := by
  simp only [GData.rhsG, GData.rhsD, GData.drive, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.reduceSub, Nat.reduceAdd]
  simp only [GData.aD, zero_smul, GData.bD, zero_add, GData.aG, GData.bG]

omit [DecidableEq Y] in
/-- The forcing of order two of a coefficient sequence. -/
@[tmio T, powerlib_foundation] theorem drive_two (G : GData Y)
    (c : ℕ → ℤ → Fin 2 ⊕ Y → ℂ) (m : ℤ) :
    G.drive c 2 m = G.linG 0 (c 2) m + G.linG 1 (c 1) m + G.linG 2 (c 0) m := by
  simp only [GData.drive, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

omit [DecidableEq X] in
/-- Grade `g` of `physCoupledN` at harmonic order `L ≥ L'` acts on coefficients vanishing at
`m − 2h` for `|h| > L'` as at order `L'`. -/
@[tmio T, powerlib_foundation] private theorem linG_trunc (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) (ω : ℝ) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {L L' : ℕ} (hLL : L' ≤ L) (Rh : ℕ → ℤ → Matrix X X ℂ) (g : ℕ)
    (c : ℤ → Fin 2 ⊕ Y → ℂ) (m : ℤ) (hc : ∀ h, h ∉ hR L' → c (m - 2 * h) = 0) :
    (physCoupledN P Q As ω A0' A1 L Rh).linG g c m =
      (physCoupledN P Q As ω A0' A1 L' Rh).linG g c m := by
  simp only [GData.linG, physCoupledN, coupledDataN]
  symm
  refine Finset.sum_subset (fun h hh => ?_) (fun h _ hh => ?_)
  · simp only [hR, Finset.mem_Icc] at hh ⊢; omega
  · rw [hc h hh, Matrix.mulVec_zero]

omit [DecidableEq X] in
/-- The first-order harmonics `c₁(m)` of `physCoupledN` vanish for `|m| > 3`. -/
@[tmio T, powerlib_foundation] private theorem cG_one_supp (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) (ω : ℝ) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {L : ℕ} (hL : 1 ≤ L) (Rh : ℕ → ℤ → Matrix X X ℂ) {m : ℤ}
    (hm : m < -3 ∨ 3 < m) : (physCoupledN P Q As ω A0' A1 L Rh).cG 1 m = 0 := by
  rw [cG_one_eq P Q As ω A0' A1 hL Rh 0]
  refine GData.cG_eq_zero _ 1 m (Or.inr ?_)
  show 2 * ((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) + 1 < |m|
  rw [lt_abs]; omega

omit [DecidableEq X] in
/-- **The coefficients up to third order do not depend on the harmonic order `L ≥ 2`**: for
`j ≤ 3`, `a_j` and `b_j` of `physCoupledN … L R̂` are those of `physCoupledN … 2 R̂`, i.e. they
involve only the remainder harmonics `R̂_{n,h}` with `|h| ≤ 2`. -/
@[tmio T, powerlib_foundation] theorem coeffs_three_physCoupledN (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) (ω : ℝ) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {L : ℕ} (hL : 2 ≤ L) (Rh : ℕ → ℤ → Matrix X X ℂ) :
    ∀ j ≤ 3, (physCoupledN P Q As ω A0' A1 L Rh).aG j =
      (physCoupledN P Q As ω A0' A1 2 Rh).aG j ∧
      (physCoupledN P Q As ω A0' A1 L Rh).bG j = (physCoupledN P Q As ω A0' A1 2 Rh).bG j := by
  set G := physCoupledN P Q As ω A0' A1 L Rh with hG
  set G' := physCoupledN P Q As ω A0' A1 2 Rh with hG'
  have hL1 : 1 ≤ L := by omega
  have h1 : G.cG 1 = G'.cG 1 :=
    (cG_one_eq P Q As ω A0' A1 hL1 Rh 0).trans (cG_one_eq P Q As ω A0' A1 one_le_two Rh 0).symm
  have l0 : ∀ c m, G.linG 0 c m = G'.linG 0 c m := fun c m =>
    (linG_zero_eq P Q As ω A0' A1 hL1 Rh 0 c m).trans
      (linG_zero_eq P Q As ω A0' A1 one_le_two Rh 0 c m).symm
  have ea1 : G.aG 1 = G'.aG 1 := by
    rw [hG, hG', aG_one_physCoupledN, aG_one_physCoupledN]
  have eb1 : G.bG 1 = G'.bG 1 := by
    rw [hG, hG', bG_one_physCoupledN P Q As ω A0' A1 hL1,
      bG_one_physCoupledN P Q As ω A0' A1 one_le_two]
  have ea2 : G.aG 2 = G'.aG 2 := by
    rw [hG, hG', aG_two_physCoupledN P Q As ω A0' A1 hL1,
      aG_two_physCoupledN P Q As ω A0' A1 one_le_two]
  have eb2 : G.bG 2 = G'.bG 2 := by
    rw [hG, hG', bG_two_physCoupledN P Q As ω A0' A1 hL1,
      bG_two_physCoupledN P Q As ω A0' A1 one_le_two]
  have c0z : ∀ m h : ℤ, (m - 2 * h ≠ 1) → c0 (m - 2 * h) = (0 : Fin 2 ⊕ Y → ℂ) := by
    intro m h hh; simp [c0, hh]
  have hb : G.base = G'.base := by simp only [GData.base, hG, hG', physCoupledN, coupledDataN]
  have c2 : ∀ m : ℤ, -3 ≤ m → m ≤ 3 → G.cG 2 m = G'.cG 2 m := by
    intro m hm1 hm2
    rw [GData.cG_succ, GData.cG_succ, hb, rhsG_one, rhsG_one, l0, h1, ea1, eb1, ea2, eb2,
      GData.cG_zero, GData.cG_zero, linG_trunc P Q As ω A0' A1 hL Rh 1 c0 m fun h hh =>
        c0z m h (by simp only [hR, Finset.mem_Icc] at hh; omega)]
  refine fun j hj => ?_
  interval_cases j
  · simp only [GData.aG, GData.bG, GData.aD, GData.bD, and_self]
  · exact ⟨ea1, eb1⟩
  · exact ⟨ea2, eb2⟩
  have e0 : ∀ m : ℤ, -1 ≤ m → m ≤ 1 → G.linG 0 (G.cG 2) m = G'.linG 0 (G'.cG 2) m := by
    intro m hm1 hm2
    rw [linG_zero_eq P Q As ω A0' A1 hL1 Rh 0, linG_zero_eq P Q As ω A0' A1 one_le_two Rh 0]
    simp only [GData.linG]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hh' : -1 ≤ h ∧ h ≤ 1 := by
      simpa [hR, physCoupledN, coupledDataN] using hh
    rw [c2 _ (by omega) (by omega)]
  have e1 : ∀ m : ℤ, -1 ≤ m → m ≤ 1 → G.linG 1 (G.cG 1) m = G'.linG 1 (G'.cG 1) m := by
    intro m hm1 hm2
    rw [h1, linG_trunc P Q As ω A0' A1 hL Rh 1 (G'.cG 1) m fun h hh =>
      cG_one_supp P Q As ω A0' A1 one_le_two Rh (by simp only [hR, Finset.mem_Icc] at hh; omega)]
  have e2 : ∀ m : ℤ, -1 ≤ m → m ≤ 1 → G.linG 2 (G.cG 0) m = G'.linG 2 (G'.cG 0) m := by
    intro m hm1 hm2
    rw [GData.cG_zero, GData.cG_zero, linG_trunc P Q As ω A0' A1 hL Rh 2 c0 m fun h hh =>
      c0z m h (by simp only [hR, Finset.mem_Icc] at hh; omega)]
  simp only [GData.aG, GData.bG, GData.aD, GData.bD, drive_two]
  rw [e0 1 (by norm_num) le_rfl, e1 1 (by norm_num) le_rfl, e2 1 (by norm_num) le_rfl,
    e0 (-1) le_rfl (by norm_num), e1 (-1) le_rfl (by norm_num), e2 (-1) le_rfl (by norm_num)]
  exact ⟨rfl, rfl⟩

/-- **The Fourier coefficient** `(1/T) ∫₀ᵀ e^{−jhωt} R(t) dt` (`T = 2π/ω`) of a real matrix
function, entrywise. -/
def fourierHat (ω : ℝ) (R : ℝ → Matrix X X ℝ) (h : ℤ) : Matrix X X ℂ :=
  Matrix.of fun i j => ((ω / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (0 : ℝ)..2 * Real.pi / ω,
    Complex.exp (-(I * (h : ℂ) * (ω : ℂ) * (t : ℂ))) * ((R t i j : ℝ) : ℂ)

/-- **The harmonics of convergent trigonometric approximants converge to the Fourier
coefficients**: if `Rᵐ(t) = ∑_{|h| ≤ Lₘ} e^{jhωt} R̂ᵐ_h` is bounded on `[0, T]` and converges
pointwise there to `R(t)`, then for every `k` the harmonic `R̂ᵐ_k` (`0` if `|k| > Lₘ`) tends to
`fourierHat ω R k`. -/
@[tmio T, powerlib_foundation] theorem fourierHat_tendsto {ω : ℝ} (hω : 0 < ω)
    (R : ℝ → Matrix X X ℝ) {Lm : ℕ → ℕ} {Rm : ℕ → ℝ → Matrix X X ℝ}
    {Rhm : ℕ → ℤ → Matrix X X ℂ}
    (hRhm : ∀ m t, (Rm m t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR (Lm m), Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rhm m h)
    {B : ℝ} (hb : ∀ m, ∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖Rm m t‖ ≤ B)
    (hl : ∀ t ∈ Icc 0 (2 * Real.pi / ω), Tendsto (fun m => Rm m t) atTop (𝓝 (R t))) (k : ℤ) :
    Tendsto (fun m => if k ∈ hR (Lm m) then Rhm m k else 0) atTop (𝓝 (fourierHat ω R k)) := by
  have hT : 0 < 2 * Real.pi / ω := div_pos (by positivity) hω
  have hTc : ((ω / (2 * Real.pi) : ℝ) : ℂ) * ((2 * Real.pi / ω : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, mul_comm ω, div_self (by positivity),
      Complex.ofReal_one]
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hexp : ∀ m t, ((Rm m t i j : ℝ) : ℂ) =
      ∑ h ∈ hR (Lm m), Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) * Rhm m h i j := by
    intro m t
    have := congrFun (congrFun (hRhm m t) i) j
    simpa [Matrix.sum_apply, Matrix.smul_apply] using this
  have hc : ∀ m, (if k ∈ hR (Lm m) then Rhm m k else 0) i j =
      ((ω / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in (0 : ℝ)..2 * Real.pi / ω,
        Complex.exp (-(I * (k : ℂ) * (ω : ℂ) * (t : ℂ))) * ((Rm m t i j : ℝ) : ℂ) := by
    intro m
    simp_rw [hexp m]
    rw [integral_coeff hω (fun h => Rhm m h i j) k, ← mul_assoc, hTc, one_mul]
    split_ifs <;> rfl
  simp only [fourierHat, Matrix.of_apply]
  refine (Tendsto.const_mul _ ?_).congr fun m => (hc m).symm
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun m => Continuous.aestronglyMeasurable ?_
    simp_rw [hexp m]
    fun_prop
  · refine Eventually.of_forall fun m => Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hT.le] at ht
    have hn : ‖Complex.exp (-(I * (k : ℂ) * (ω : ℂ) * (t : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, hn, one_mul, Complex.norm_real]
    exact (LTI.entry_le_opNorm _ i j).trans (hb m t (Ioc_subset_Icc_self ht))
  · refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hT.le] at ht
    have h1 : Tendsto (fun m => Rm m t i j) atTop (𝓝 (R t i j)) :=
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hl t (Ioc_subset_Icc_self ht)) i) j
    exact ((Complex.continuous_ofReal.tendsto _).comp h1).const_mul _

omit [DecidableEq X] in
/-- The coefficients `a_j`, `b_j` of `physCoupledN … L R̂` are continuous in the remainder
harmonics `R̂`. -/
@[tmio T, powerlib_foundation] private theorem continuous_phys (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) (ω : ℝ) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (L j : ℕ) :
    (Continuous fun Rh => (physCoupledN P Q As ω A0' A1 L Rh).aG j) ∧
      Continuous fun Rh => (physCoupledN P Q As ω A0' A1 L Rh).bG j := by
  refine (continuous_cG (fun Rh => physCoupledN P Q As ω A0' A1 L Rh)
    (physCoupledN P Q As ω A0' A1 L 0) (fun _ => by simp only [GData.base, physCoupledN,
      coupledDataN]) (fun _ => by simp only [physCoupledN, coupledDataN]) fun g h => ?_).2 j
  simp only [physCoupledN, coupledDataN]
  split_ifs
  · exact continuous_const
  · exact (continuous_const.matrix_mul ((continuous_const.matrix_mul
      ((continuous_apply h).comp (continuous_apply (g - 1)))).matrix_mul
        continuous_const)).matrix_mul continuous_const

/-- **The coefficients up to third order converge, with explicit limits.** Let `Rᵐₙ(t) =
∑_{|h| ≤ Lₘ} e^{jhωt} R̂ᵐ_{n,h}` (`Lₘ ≥ 2`) approximate the first two remainder grades `Rₙ`
(`n < 2`): bounded on `[0, T]`, `T = 2π/ω`, and convergent pointwise there to `Rₙ(t)`. Then for
`Gₘ = physCoupledN P Q A_s ω A₀' A₁ Lₘ R̂ᵐ` (any higher grades `R̂ᵐ_{n,h}`, `n ≥ 2`) and every
`j ≤ 3`, `a_j(Gₘ)` and `b_j(Gₘ)` converge to `a_j`, `b_j` of `physCoupledN … 2 R̂`, whose
remainder harmonics `R̂_{n,h} = fourierHat ω Rₙ h` are the Fourier coefficients of the limits
(only `n < 2`, `|h| ≤ 2` enter). In particular `Im a₃(Gₘ)` and `b₃(Gₘ)` converge. -/
@[tmio T, powerlib_foundation] theorem coupled_three_tendsto {ω : ℝ} (hω : 0 < ω)
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (R : ℕ → ℝ → Matrix X X ℝ) {Lm : ℕ → ℕ}
    (hL : ∀ m, 2 ≤ Lm m) {Rm : ℕ → ℕ → ℝ → Matrix X X ℝ} {Rhm : ℕ → ℕ → ℤ → Matrix X X ℂ}
    (hRhm : ∀ m, ∀ n < 2, ∀ t, (Rm m n t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR (Lm m), Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rhm m n h)
    {B : ℝ} (hb : ∀ m, ∀ n < 2, ∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖Rm m n t‖ ≤ B)
    (hl : ∀ n < 2, ∀ t ∈ Icc 0 (2 * Real.pi / ω),
      Tendsto (fun m => Rm m n t) atTop (𝓝 (R n t))) :
    ∀ j ≤ 3, Tendsto (fun m => (physCoupledN P Q As ω A0' A1 (Lm m) (Rhm m)).aG j) atTop
      (𝓝 ((physCoupledN P Q As ω A0' A1 2 fun n => fourierHat ω (R n)).aG j)) ∧
      Tendsto (fun m => (physCoupledN P Q As ω A0' A1 (Lm m) (Rhm m)).bG j) atTop
        (𝓝 ((physCoupledN P Q As ω A0' A1 2 fun n => fourierHat ω (R n)).bG j)) := by
  intro j hj
  let tr : (ℕ → ℤ → Matrix X X ℂ) → ℕ → ℤ → Matrix X X ℂ := fun Rh n h =>
    if n < 2 ∧ h ∈ hR 2 then Rh n h else 0
  let G : (ℕ → ℤ → Matrix X X ℂ) → GData Y := fun Rh => physCoupledN P Q As ω A0' A1 2 Rh
  have htr : ∀ Rh, (G Rh).aG j = (G (tr Rh)).aG j ∧ (G Rh).bG j = (G (tr Rh)).bG j := by
    intro Rh
    have hν : (G Rh).ν = (G (tr Rh)).ν := by simp only [G, physCoupledN, coupledDataN]
    have hA : (G Rh).As = (G (tr Rh)).As := by simp only [G, physCoupledN, coupledDataN]
    refine (cG_congr hν hA (n := 2) fun g hg => ?_).2 j (by omega)
    funext c m
    simp only [G, tr, GData.linG, physCoupledN, coupledDataN]
    refine Finset.sum_congr rfl fun h hh => ?_
    split_ifs with h0 h1
    all_goals first | exact absurd ⟨by omega, hh⟩ h1 | rfl
  have hcont := continuous_phys (Y := Y) P Q As ω A0' A1 2 j
  have hlim : Tendsto (fun m => tr (Rhm m)) atTop (𝓝 (tr fun n => fourierHat ω (R n))) := by
    refine tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun h => ?_
    simp only [tr]
    split_ifs with hnh
    · refine (fourierHat_tendsto hω (R n) (hRhm · n hnh.1) (hb · n hnh.1) (hl n hnh.1)
        h).congr fun m => ite_eq_left ?_
      have := hnh.2; have := hL m
      simp only [hR, Finset.mem_Icc] at *; omega
    · exact tendsto_const_nhds
  have e := fun {L : ℕ} => @coeffs_three_physCoupledN X Y _ _ _ P Q As ω A0' A1 L
  refine ⟨?_, ?_⟩
  · rw [(htr _).1]
    exact ((hcont.1.tendsto _).comp hlim).congr fun m =>
      ((e (hL m) (Rhm m) j hj).1.trans (htr _).1).symm
  · rw [(htr _).2]
    exact ((hcont.2.tendsto _).comp hlim).congr fun m =>
      ((e (hL m) (Rhm m) j hj).2.trans (htr _).2).symm

omit [DecidableEq X] in
/-- **Every coefficient through a larger harmonic order**: for `1 ≤ L ≤ L'` and `j ≤ N + 1`,
`a_j`, `b_j` of `physCoupledN … L R̂` are those of `physCoupledN … L'` with the remainder
harmonics `R̂_{n,h}` of `n < N`, `|h| ≤ L`, and `0` otherwise. -/
@[tmio T, powerlib_foundation] private theorem coeffs_extend (P : Matrix X (Fin 2 ⊕ Y) ℝ)
    (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ) (ω : ℝ) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {N L L' : ℕ} (hL : 1 ≤ L) (hLL : L ≤ L') (Rh : ℕ → ℤ → Matrix X X ℂ)
    {j : ℕ} (hj : j ≤ N + 1) :
    (physCoupledN P Q As ω A0' A1 L Rh).aG j = (physCoupledN P Q As ω A0' A1 L'
      fun n h => if n < N ∧ h ∈ hR L then Rh n h else 0).aG j ∧
    (physCoupledN P Q As ω A0' A1 L Rh).bG j = (physCoupledN P Q As ω A0' A1 L'
      fun n h => if n < N ∧ h ∈ hR L then Rh n h else 0).bG j := by
  refine (cG_congr (by simp only [physCoupledN, coupledDataN])
    (by simp only [physCoupledN, coupledDataN]) (n := N) fun g hg => ?_).2 j hj
  funext c m
  simp only [GData.linG, physCoupledN, coupledDataN]
  refine (Finset.sum_congr rfl fun h hh => ?_).trans
    (Finset.sum_subset (fun h hh => ?_) (fun h _ hh => ?_))
  · by_cases h0 : g = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left ⟨by omega, hh⟩]
  · simp only [hR, Finset.mem_Icc] at hh ⊢; omega
  · by_cases h0 : g = 0
    · have e1 : h ≠ 0 := fun e => hh (by simp [hR, e])
      have e2 : h ≠ 1 := fun e => hh (by simp [hR, e]; omega)
      have e3 : h ≠ -1 := fun e => hh (by simp [hR, e]; omega)
      simp [h0, grade0, e1, e2, e3]
    · rw [ite_eq_right h0, ite_eq_right fun c => hh c.2]
      simp

/-- **Bounded harmonic order: every coefficient converges, with explicit limits.** Let
`Rᵐₙ(t) = ∑_{|h| ≤ Lₘ} e^{jhωt} R̂ᵐ_{n,h}` (`1 ≤ Lₘ ≤ L̄`) approximate the first `N` remainder
grades `Rₙ` (`n < N`): bounded on `[0, T]`, `T = 2π/ω`, and convergent pointwise there to
`Rₙ(t)`. Then for every `j ≤ N + 1`, `a_j(Gₘ)` and `b_j(Gₘ)` of
`Gₘ = physCoupledN P Q A_s ω A₀' A₁ Lₘ R̂ᵐ` (any higher grades) converge to `a_j`, `b_j` of
`physCoupledN … L̄ R̂` with the Fourier coefficients `R̂_{n,h} = fourierHat ω Rₙ h` of the
limits. -/
@[tmio T, powerlib_foundation] theorem coupled_bounded_tendsto {ω : ℝ} (hω : 0 < ω)
    (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) {N : ℕ} (R : ℕ → ℝ → Matrix X X ℝ) {Lm : ℕ → ℕ}
    {Lb : ℕ} (hL : ∀ m, 1 ≤ Lm m) (hLb : ∀ m, Lm m ≤ Lb) {Rm : ℕ → ℕ → ℝ → Matrix X X ℝ}
    {Rhm : ℕ → ℕ → ℤ → Matrix X X ℂ}
    (hRhm : ∀ m, ∀ n < N, ∀ t, (Rm m n t).map (algebraMap ℝ ℂ) =
      ∑ h ∈ hR (Lm m), Complex.exp (I * (h : ℂ) * (ω : ℂ) * (t : ℂ)) • Rhm m n h)
    {B : ℝ} (hb : ∀ m, ∀ n < N, ∀ t ∈ Icc 0 (2 * Real.pi / ω), ‖Rm m n t‖ ≤ B)
    (hl : ∀ n < N, ∀ t ∈ Icc 0 (2 * Real.pi / ω),
      Tendsto (fun m => Rm m n t) atTop (𝓝 (R n t))) :
    ∀ j ≤ N + 1, Tendsto (fun m => (physCoupledN P Q As ω A0' A1 (Lm m) (Rhm m)).aG j) atTop
      (𝓝 ((physCoupledN P Q As ω A0' A1 Lb fun n => fourierHat ω (R n)).aG j)) ∧
      Tendsto (fun m => (physCoupledN P Q As ω A0' A1 (Lm m) (Rhm m)).bG j) atTop
        (𝓝 ((physCoupledN P Q As ω A0' A1 Lb fun n => fourierHat ω (R n)).bG j)) := by
  intro j hj
  have hLb1 : 1 ≤ Lb := (hL 0).trans (hLb 0)
  let ext : ℕ → (ℕ → ℤ → Matrix X X ℂ) → ℕ → ℤ → Matrix X X ℂ := fun L Rh n h =>
    if n < N ∧ h ∈ hR L then Rh n h else 0
  have e := fun {L : ℕ} (h1 : 1 ≤ L) (h2 : L ≤ Lb) Rh =>
    coeffs_extend (Y := Y) P Q As ω A0' A1 (N := N) h1 h2 Rh hj
  have hcont := continuous_phys (Y := Y) P Q As ω A0' A1 Lb j
  have hlim : Tendsto (fun m => ext (Lm m) (Rhm m)) atTop
      (𝓝 (ext Lb fun n => fourierHat ω (R n))) := by
    refine tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun h => ?_
    simp only [ext]
    by_cases hnh : n < N ∧ h ∈ hR Lb
    · rw [ite_eq_left hnh]
      refine (fourierHat_tendsto hω (R n) (hRhm · n hnh.1) (hb · n hnh.1) (hl n hnh.1)
        h).congr fun m => ?_
      by_cases hm : h ∈ hR (Lm m)
      · rw [ite_eq_left hm, ite_eq_left ⟨hnh.1, hm⟩]
      · rw [ite_eq_right hm, ite_eq_right fun c => hm c.2]
    · rw [ite_eq_right hnh]
      refine tendsto_const_nhds.congr fun m => (ite_eq_right fun c => hnh ⟨c.1, ?_⟩).symm
      have := c.2; have := hLb m
      simp only [hR, Finset.mem_Icc] at *; omega
  refine ⟨?_, ?_⟩
  · rw [(e hLb1 le_rfl _).1]
    exact ((hcont.1.tendsto _).comp hlim).congr fun m => (e (hL m) (hLb m) (Rhm m)).1.symm
  · rw [(e hLb1 le_rfl _).2]
    exact ((hcont.2.tendsto _).comp hlim).congr fun m => (e (hL m) (hLb m) (Rhm m)).2.symm

end powerlib.ParametricResonance.CoupledSecondCoeffs
