import theorem.ParametricResonance.ThirdOrderIdentification
import theorem.ParametricResonance.BlockRemainderThird

/-! # Two-state forced orbits at third order: the averaged form of `Δ₃`

`RemainderThird.frameThirdR` (the quantity `Δ₃ = RemainderThird.physThird …` deciding the forced
orbit on `Δ = 0`, `ForcedOrbitThird.orbit_boundary_third`) is written with the iterated Picard
integrals `N₂`, `N₃`, `N₁₁` of the standard form. This file writes the Picard data in averaged
form, single means of products with near-identity coefficients, and for two states (no stable
block) gives `Δ` and `Δ₃` as the second- and third-order invariants of the averaged exponent.

* Picard = averaging (`avgOne`, `primOne`, `intTwo`, `avgTwo`, `primTwo`, `intThree`, `avgThree`,
  `primThree`, `secondPicard_avg`, `thirdPicard_avg`, `picard_avg`, `prim_endpoints`): for
  continuous `F`, `G`, `H` on any finite state space and `T ≠ 0`, with
  `Λ₁ = (1/T)∫₀ᵀ F`, `U₁(t) = ∫₀ᵗ (F − Λ₁)`, `Λ₂ = (1/T)∫₀ᵀ (G + F U₁ − U₁ Λ₁)`,
  `U₂(t) = ∫₀ᵗ (G + F U₁ − U₁ Λ₁ − Λ₂)`, `Λ₃ = (1/T)∫₀ᵀ (H + F U₂ + G U₁ − U₁ Λ₂ − U₂ Λ₁)`:
  `N₂(F)(T) + ∫₀ᵀ G = T Λ₂ + (T²/2) Λ₁²` and
  `N₃(F)(T) + N₁₁(F, G)(T) + ∫₀ᵀ H = T Λ₃ + (T²/2)(Λ₁Λ₂ + Λ₂Λ₁) + (T³/6) Λ₁³`. The identities hold
  for every `t` with the boundary terms `U_k(t)` (both sides solve the same linear equation,
  `ż = (εF + ε²G + ε³H) z` against `z = (I + εU₁ + ε²U₂ + ε³U₃) e^{tΛ(ε)} z₀` to third order); at
  `t = T` the near-identity coefficients vanish. No periodicity is needed.
* Two states (`blk`, `frameThirdR_avg`, `two_state_boundary_avg`): without a stable block the
  mean is `F̄₁₁ = Λ₁`, the second-order quantity of `RemainderSecond.frame_boundary_second` is
  `mixedDet(Λ₁, TΛ₂ + (T²/2)Λ₁²)` and `frameThirdR F G H T E = det N + T mixedDet(Λ₁, N₃)`
  (`N = BlockThirdOrderClosedForm.taylorN T Λ₁ Λ₂`, `N₃ = taylorN3 T Λ₁ Λ₂ Λ₃`, the matrices of the
  critical blocks `F₁₁`, `G₁₁`, `H₁₁`); on the boundary `det Λ₁ = 0` the second-order quantity is
  `T mixedDet(Λ₁, Λ₂)` and, where it vanishes, `frameThirdR = T² (det Λ₂ + mixedDet(Λ₁, Λ₃))`.

Scope.
* Generic: matrix functions on a finite index type (operator `L∞` norm), continuous on `ℝ`,
  `T ≠ 0`; the two-state statements for block matrices on `Fin 2 ⊕ Y` with `Y` empty (for the
  forced orbit: `ForcedOrbitThird.orbit_boundary_third` with two states, where
  `Δ = orbitMixed … = T mixedDet(Λ₁, Λ₂)` and `Δ₃ = physThird … = T²(det Λ₂ + mixedDet(Λ₁, Λ₃))`
  for the rotating-frame data `F₁₁ = R(−ωt/2)(Q A₁ P)₁₁ R(ωt/2)`, …).
* With a stable block the Picard = averaging identity still holds, but the frame data carry
  `e^{±tA_s}`; a closed form of `frameThirdR` free of `e^{TA_s}` for general `Y` (the harmonic
  recursion of `theorem/ParametricResonance/BlockThirdOrderClosedForm.lean` with multi-harmonic
  second- and third-order data) is not derived here.
* Generic mathematics; no model family.

Source: the open items of `theorem/ParametricResonance/BlockRemainderThird.lean` (Scope: "a closed
form of `frameThirdR` free of `e^{TA_s}`") and of
`theorem/ParametricResonance/ForcedOrbitThirdOrder.lean`; the method of averaging to third order
for linear periodic systems (near-identity transformations, Nayfeh–Mook, *Nonlinear
Oscillations*, Ch. 5; Sanders–Verhulst–Murdock, *Averaging Methods in Nonlinear Dynamical
Systems*, Ch. 2); `RemainderThird.frameThirdR_of_isEmpty`,
`BlockThirdOrderClosedForm.taylor_third_reduction`.

Results.
* `avgOne`, `primOne`, `intTwo`, `avgTwo`, `primTwo`, `intThree`, `avgThree`, `primThree`,
  `prim_endpoints`, `secondPicard_avg`, `thirdPicard_avg`, `picard_avg` — the Picard data in
  averaged form; `avg_congr`, `avg_of_prim` — evaluation from the data on `[0, T]` and from
  explicit primitives.
* `blk`, `frameThirdR_avg`, `two_state_boundary_avg` — two states.

Corrections.
None: an extension (a closed form of the decisive quantities for two states).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.TwoStateThird

open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Boundary (mixedDet secondTerm)
open ThirdOrder (thirdTerm)
open RemainderThird (mixTerm secondData thirdData frameThirdR)
open BlockThirdOrderClosedForm (taylorN taylorN3)
open intervalIntegral (continuous_primitive)

/-! ## The Picard terms in averaged form -/

section Averaging

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The first averaged matrix `Λ₁ = (1/T)∫₀ᵀ F`. -/
def avgOne (F : ℝ → Matrix X X ℝ) (T : ℝ) : Matrix X X ℝ := T⁻¹ • ∫ t in (0 : ℝ)..T, F t

/-- The first near-identity coefficient `U₁(t) = ∫₀ᵗ (F − Λ₁)`. -/
def primOne (F : ℝ → Matrix X X ℝ) (T t : ℝ) : Matrix X X ℝ :=
  ∫ s in (0 : ℝ)..t, (F s - avgOne F T)

/-- The second-order integrand `G + F U₁ − U₁ Λ₁`. -/
def intTwo (F G : ℝ → Matrix X X ℝ) (T s : ℝ) : Matrix X X ℝ :=
  G s + F s * primOne F T s - primOne F T s * avgOne F T

/-- The second averaged matrix `Λ₂ = (1/T)∫₀ᵀ (G + F U₁ − U₁ Λ₁)`. -/
def avgTwo (F G : ℝ → Matrix X X ℝ) (T : ℝ) : Matrix X X ℝ :=
  T⁻¹ • ∫ t in (0 : ℝ)..T, intTwo F G T t

/-- The second near-identity coefficient `U₂(t) = ∫₀ᵗ (G + F U₁ − U₁ Λ₁ − Λ₂)`. -/
def primTwo (F G : ℝ → Matrix X X ℝ) (T t : ℝ) : Matrix X X ℝ :=
  ∫ s in (0 : ℝ)..t, (intTwo F G T s - avgTwo F G T)

/-- The third-order integrand `H + F U₂ + G U₁ − U₁ Λ₂ − U₂ Λ₁`. -/
def intThree (F G H : ℝ → Matrix X X ℝ) (T s : ℝ) : Matrix X X ℝ :=
  H s + F s * primTwo F G T s + G s * primOne F T s - primOne F T s * avgTwo F G T -
    primTwo F G T s * avgOne F T

/-- The third averaged matrix `Λ₃ = (1/T)∫₀ᵀ (H + F U₂ + G U₁ − U₁ Λ₂ − U₂ Λ₁)`. -/
def avgThree (F G H : ℝ → Matrix X X ℝ) (T : ℝ) : Matrix X X ℝ :=
  T⁻¹ • ∫ t in (0 : ℝ)..T, intThree F G H T t

/-- The third near-identity coefficient `U₃(t) = ∫₀ᵗ (H + F U₂ + G U₁ − U₁ Λ₂ − U₂ Λ₁ − Λ₃)`. -/
def primThree (F G H : ℝ → Matrix X X ℝ) (T t : ℝ) : Matrix X X ℝ :=
  ∫ s in (0 : ℝ)..t, (intThree F G H T s - avgThree F G H T)

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem hasDerivAt_prim {f : ℝ → Matrix X X ℝ}
    (hf : Continuous f) (t : ℝ) : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, f s) (f t) t :=
  (hf.integral_hasStrictDerivAt 0 t).hasDerivAt

omit [DecidableEq X] in
/-- `∫₀ᵀ (f − c) = 0` for the mean `c = (1/T)∫₀ᵀ f`, `T ≠ 0`. -/
@[tmio T, powerlib_foundation] private theorem integral_sub_mean {f : ℝ → Matrix X X ℝ}
    (hf : Continuous f) {T : ℝ} (hT : T ≠ 0) :
    ∫ s in (0 : ℝ)..T, (f s - T⁻¹ • ∫ t in (0 : ℝ)..T, f t) = 0 := by
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable 0 T) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_smul, mul_inv_cancel₀ hT, one_smul, sub_self]

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem continuous_primOne {F : ℝ → Matrix X X ℝ}
    (hF : Continuous F) (T : ℝ) : Continuous (primOne F T) :=
  continuous_primitive (hF.sub continuous_const).intervalIntegrable 0

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem continuous_intTwo {F G : ℝ → Matrix X X ℝ}
    (hF : Continuous F) (hG : Continuous G) (T : ℝ) : Continuous (intTwo F G T) :=
  (hG.add (hF.mul (continuous_primOne hF T))).sub ((continuous_primOne hF T).mul continuous_const)

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem continuous_primTwo {F G : ℝ → Matrix X X ℝ}
    (hF : Continuous F) (hG : Continuous G) (T : ℝ) : Continuous (primTwo F G T) :=
  continuous_primitive ((continuous_intTwo hF hG T).sub continuous_const).intervalIntegrable 0

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem continuous_intThree {F G H : ℝ → Matrix X X ℝ}
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) (T : ℝ) :
    Continuous (intThree F G H T) :=
  (((hH.add (hF.mul (continuous_primTwo hF hG T))).add (hG.mul (continuous_primOne hF T))).sub
    ((continuous_primOne hF T).mul continuous_const)).sub
    ((continuous_primTwo hF hG T).mul continuous_const)

omit [DecidableEq X] in
/-- The near-identity coefficients vanish at both ends: `U_k(0) = U_k(T) = 0` (`T ≠ 0`). -/
@[tmio T, powerlib_foundation] theorem prim_endpoints {F G H : ℝ → Matrix X X ℝ}
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) {T : ℝ} (hT : T ≠ 0) :
    primOne F T 0 = 0 ∧ primTwo F G T 0 = 0 ∧ primThree F G H T 0 = 0 ∧
      primOne F T T = 0 ∧ primTwo F G T T = 0 ∧ primThree F G H T T = 0 := by
  refine ⟨by simp [primOne], by simp [primTwo], by simp [primThree], ?_, ?_, ?_⟩
  · exact integral_sub_mean hF hT
  · exact integral_sub_mean (continuous_intTwo hF hG T) hT
  · exact integral_sub_mean (continuous_intThree hF hG hH T) hT

omit [DecidableEq X] in
/-- A function with zero derivative everywhere that vanishes at `0` vanishes at `T`. -/
@[tmio T, powerlib_foundation] private theorem eq_zero_of_hasDerivAt_zero
    {D : ℝ → Matrix X X ℝ} (hD : ∀ t, HasDerivAt D 0 t) (h0 : D 0 = 0) (T : ℝ) : D T = 0 := by
  have hc := is_const_of_deriv_eq_zero (fun t => (hD t).differentiableAt) (fun t => (hD t).deriv)
    T 0
  rw [hc, h0]

/-- **The second Picard coefficient in averaged form.** For continuous `F`, `G` on `ℝ` and every
`t`: `N₂(F)(t) + ∫₀ᵗ G = U₂(t) + t U₁(t) Λ₁ + t Λ₂ + (t²/2) Λ₁²` (both sides have the derivative
`F(t)(U₁(t) + tΛ₁) + G(t)` and vanish at `0`). -/
@[tmio T, powerlib_foundation] theorem secondPicard_avg {F G : ℝ → Matrix X X ℝ}
    (hF : Continuous F) (hG : Continuous G) (T t : ℝ) :
    secondTerm F t + ∫ s in (0 : ℝ)..t, G s =
      primTwo F G T t + t • (primOne F T t * avgOne F T) + t • avgTwo F G T +
        (t ^ 2 / 2) • (avgOne F T * avgOne F T) := by
  have hP1 : ∀ t, ∫ s in (0 : ℝ)..t, F s = primOne F T t + t • avgOne F T := fun t => by
    rw [primOne, intervalIntegral.integral_sub (hF.intervalIntegrable 0 t) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, sub_add_cancel]
  have hc1 := continuous_primOne hF T
  have hdP1 : ∀ t, HasDerivAt (primOne F T) (F t - avgOne F T) t := fun t =>
    hasDerivAt_prim (hF.sub continuous_const) t
  have hdP2 : ∀ t, HasDerivAt (primTwo F G T) (intTwo F G T t - avgTwo F G T) t := fun t =>
    hasDerivAt_prim ((continuous_intTwo hF hG T).sub continuous_const) t
  have hprimF : Continuous (fun r => ∫ u in (0 : ℝ)..r, F u) :=
    continuous_primitive hF.intervalIntegrable 0
  have hdL : ∀ t, HasDerivAt (fun t => secondTerm F t + ∫ s in (0 : ℝ)..t, G s)
      (F t * (∫ u in (0 : ℝ)..t, F u) + G t) t := fun t =>
    (hasDerivAt_prim (hF.mul hprimF) t).add (hasDerivAt_prim hG t)
  have hid : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t) 1 t := fun t => hasDerivAt_id t
  have hsq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := fun t => by
    simpa using ((hasDerivAt_pow 2 t).div_const 2)
  have hdR : ∀ t, HasDerivAt (fun t => primTwo F G T t + t • (primOne F T t * avgOne F T) +
      t • avgTwo F G T + (t ^ 2 / 2) • (avgOne F T * avgOne F T))
      ((intTwo F G T t - avgTwo F G T) + (t • ((F t - avgOne F T) * avgOne F T) +
        (1 : ℝ) • (primOne F T t * avgOne F T)) + (1 : ℝ) • avgTwo F G T +
          t • (avgOne F T * avgOne F T)) t := fun t =>
    (((hdP2 t).add ((hid t).smul ((hdP1 t).mul_const (avgOne F T)))).add
      ((hid t).smul_const (avgTwo F G T))).add ((hsq t).smul_const (avgOne F T * avgOne F T))
  set D : ℝ → Matrix X X ℝ := fun t => (secondTerm F t + ∫ s in (0 : ℝ)..t, G s) -
    (primTwo F G T t + t • (primOne F T t * avgOne F T) + t • avgTwo F G T +
      (t ^ 2 / 2) • (avgOne F T * avgOne F T)) with hD
  have hD' : ∀ t, HasDerivAt D 0 t := by
    intro t
    refine ((hdL t).sub (hdR t)).congr_deriv ?_
    rw [hP1 t, intTwo]
    simp only [one_smul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_smul, smul_sub]
    abel
  have h0 : D 0 = 0 := by
    simp [hD, secondTerm, primTwo]
  have := eq_zero_of_hasDerivAt_zero hD' h0 t
  exact sub_eq_zero.mp this

/-- **The third Picard coefficient in averaged form.** For continuous `F`, `G`, `H` on `ℝ` and
every `t`: `N₃(F)(t) + N₁₁(F, G)(t) + ∫₀ᵗ H = U₃(t) + t U₂(t) Λ₁ + U₁(t)(t Λ₂ + (t²/2) Λ₁²) +
t Λ₃ + (t²/2)(Λ₁Λ₂ + Λ₂Λ₁) + (t³/6) Λ₁³` (both sides have the derivative
`F(t) N(t) + G(t) N₁(t) + H(t)` and vanish at `0`). -/
@[tmio T, powerlib_foundation] theorem thirdPicard_avg {F G H : ℝ → Matrix X X ℝ}
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) (T t : ℝ) :
    thirdTerm F t + mixTerm F G t + ∫ s in (0 : ℝ)..t, H s =
      primThree F G H T t + t • (primTwo F G T t * avgOne F T) +
        primOne F T t * (t • avgTwo F G T + (t ^ 2 / 2) • (avgOne F T * avgOne F T)) +
        t • avgThree F G H T +
        (t ^ 2 / 2) • (avgOne F T * avgTwo F G T + avgTwo F G T * avgOne F T) +
        (t ^ 3 / 6) • (avgOne F T * avgOne F T * avgOne F T) := by
  have hP1 : ∀ t, ∫ s in (0 : ℝ)..t, F s = primOne F T t + t • avgOne F T := fun t => by
    rw [primOne, intervalIntegral.integral_sub (hF.intervalIntegrable 0 t) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, sub_add_cancel]
  have hP2 : ∀ t, secondTerm F t = primTwo F G T t + t • (primOne F T t * avgOne F T) +
      t • avgTwo F G T + (t ^ 2 / 2) • (avgOne F T * avgOne F T) - ∫ s in (0 : ℝ)..t, G s :=
    fun t => by rw [← secondPicard_avg hF hG T t, add_sub_cancel_right]
  have hdP1 : ∀ t, HasDerivAt (primOne F T) (F t - avgOne F T) t := fun t =>
    hasDerivAt_prim (hF.sub continuous_const) t
  have hdP2 : ∀ t, HasDerivAt (primTwo F G T) (intTwo F G T t - avgTwo F G T) t := fun t =>
    hasDerivAt_prim ((continuous_intTwo hF hG T).sub continuous_const) t
  have hdP3 : ∀ t, HasDerivAt (primThree F G H T) (intThree F G H T t - avgThree F G H T) t :=
    fun t => hasDerivAt_prim ((continuous_intThree hF hG hH T).sub continuous_const) t
  have hprimF : Continuous (fun r => ∫ u in (0 : ℝ)..r, F u) :=
    continuous_primitive hF.intervalIntegrable 0
  have hprimG : Continuous (fun r => ∫ u in (0 : ℝ)..r, G u) :=
    continuous_primitive hG.intervalIntegrable 0
  have h2c : Continuous (secondTerm F) := ThirdOrder.continuous_secondTerm hF
  have hdL : ∀ t, HasDerivAt (fun t => thirdTerm F t + mixTerm F G t + ∫ s in (0 : ℝ)..t, H s)
      (F t * secondTerm F t + (F t * (∫ u in (0 : ℝ)..t, G u) + G t * ∫ u in (0 : ℝ)..t, F u) +
        H t) t := fun t =>
    ((hasDerivAt_prim (hF.mul h2c) t).add
      (hasDerivAt_prim ((hF.mul hprimG).add (hG.mul hprimF)) t)).add (hasDerivAt_prim hH t)
  have hid : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t) 1 t := fun t => hasDerivAt_id t
  have hsq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := fun t => by
    simpa using ((hasDerivAt_pow 2 t).div_const 2)
  have hcu : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 3 / 6) (t ^ 2 / 2) t := fun t => by
    have h := (hasDerivAt_pow 3 t).div_const 6
    convert h using 1
    push_cast
    ring
  have hdd : ∀ t, HasDerivAt (fun t : ℝ => t • avgTwo F G T + (t ^ 2 / 2) •
      (avgOne F T * avgOne F T))
      ((1 : ℝ) • avgTwo F G T + t • (avgOne F T * avgOne F T)) t := fun t =>
    ((hid t).smul_const _).add ((hsq t).smul_const _)
  have hdR : ∀ t, HasDerivAt (fun t => primThree F G H T t + t • (primTwo F G T t * avgOne F T) +
      primOne F T t * (t • avgTwo F G T + (t ^ 2 / 2) • (avgOne F T * avgOne F T)) +
      t • avgThree F G H T +
      (t ^ 2 / 2) • (avgOne F T * avgTwo F G T + avgTwo F G T * avgOne F T) +
      (t ^ 3 / 6) • (avgOne F T * avgOne F T * avgOne F T))
      ((intThree F G H T t - avgThree F G H T) +
        (t • ((intTwo F G T t - avgTwo F G T) * avgOne F T) +
          (1 : ℝ) • (primTwo F G T t * avgOne F T)) +
        ((F t - avgOne F T) * (t • avgTwo F G T + (t ^ 2 / 2) • (avgOne F T * avgOne F T)) +
          primOne F T t * ((1 : ℝ) • avgTwo F G T + t • (avgOne F T * avgOne F T))) +
        (1 : ℝ) • avgThree F G H T +
        t • (avgOne F T * avgTwo F G T + avgTwo F G T * avgOne F T) +
        (t ^ 2 / 2) • (avgOne F T * avgOne F T * avgOne F T)) t := fun t =>
    (((((hdP3 t).add ((hid t).smul ((hdP2 t).mul_const (avgOne F T)))).add
      ((hdP1 t).mul (hdd t))).add ((hid t).smul_const _)).add ((hsq t).smul_const _)).add
      ((hcu t).smul_const _)
  set D : ℝ → Matrix X X ℝ := fun t =>
    (thirdTerm F t + mixTerm F G t + ∫ s in (0 : ℝ)..t, H s) -
      (primThree F G H T t + t • (primTwo F G T t * avgOne F T) +
        primOne F T t * (t • avgTwo F G T + (t ^ 2 / 2) • (avgOne F T * avgOne F T)) +
        t • avgThree F G H T +
        (t ^ 2 / 2) • (avgOne F T * avgTwo F G T + avgTwo F G T * avgOne F T) +
        (t ^ 3 / 6) • (avgOne F T * avgOne F T * avgOne F T)) with hD
  have hD' : ∀ t, HasDerivAt D 0 t := by
    intro t
    refine ((hdL t).sub (hdR t)).congr_deriv ?_
    rw [hP1 t, hP2 t, intTwo, intThree]
    simp only [one_smul, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_smul, smul_sub, smul_add, Matrix.mul_assoc]
    module
  have h0 : D 0 = 0 := by
    simp [hD, thirdTerm, mixTerm, primThree]
  have := eq_zero_of_hasDerivAt_zero hD' h0 t
  exact sub_eq_zero.mp this

/-- **The Picard data in averaged form.** For continuous `F`, `G`, `H` and `T ≠ 0`, with the
averaged matrices `Λ₁ = avgOne F T`, `Λ₂ = avgTwo F G T`, `Λ₃ = avgThree F G H T`:
`∫₀ᵀ F = T Λ₁`, `N₂(F) + ∫₀ᵀ G = T Λ₂ + (T²/2) Λ₁²` (`RemainderThird.secondData`) and
`N₃(F) + N₁₁(F, G) + ∫₀ᵀ H = T Λ₃ + (T²/2)(Λ₁Λ₂ + Λ₂Λ₁) + (T³/6) Λ₁³` (`thirdData`): the
coefficients of the monodromy of `ż = (εF + ε²G + ε³H) z` are those of `e^{TΛ(ε)}`,
`Λ(ε) = εΛ₁ + ε²Λ₂ + ε³Λ₃`, because the near-identity change `z = (I + εU₁ + ε²U₂ + ε³U₃) w`
is the identity at `t = 0` and at `t = T` (`prim_endpoints`). -/
@[tmio T, powerlib_foundation] theorem picard_avg {F G H : ℝ → Matrix X X ℝ}
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H) {T : ℝ} (hT : T ≠ 0) :
    (∫ t in (0 : ℝ)..T, F t) = T • avgOne F T ∧
      secondTerm F T + (∫ t in (0 : ℝ)..T, G t) =
        T • avgTwo F G T + (T ^ 2 / 2) • (avgOne F T * avgOne F T) ∧
      thirdTerm F T + mixTerm F G T + (∫ t in (0 : ℝ)..T, H t) = T • avgThree F G H T +
        (T ^ 2 / 2) • (avgOne F T * avgTwo F G T + avgTwo F G T * avgOne F T) +
        (T ^ 3 / 6) • (avgOne F T * avgOne F T * avgOne F T) := by
  obtain ⟨-, -, -, h1, h2, h3⟩ := prim_endpoints hF hG hH hT
  refine ⟨by rw [avgOne, smul_smul, mul_inv_cancel₀ hT, one_smul], ?_, ?_⟩
  · rw [secondPicard_avg hF hG T T, h2, h1]
    simp
  · rw [thirdPicard_avg hF hG hH T T, h3, h2, h1]
    simp

omit [DecidableEq X] in
/-- **The averaged matrices depend only on the data over one period**: if `F = F'`, `G = G'`,
`H = H'` on `[0, T]` (`0 ≤ T`), the averaged matrices and the near-identity coefficients on
`[0, T]` agree. -/
@[tmio T, powerlib_foundation] theorem avg_congr {F G H F' G' H' : ℝ → Matrix X X ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hF : ∀ t ∈ Icc 0 T, F t = F' t) (hG : ∀ t ∈ Icc 0 T, G t = G' t)
    (hH : ∀ t ∈ Icc 0 T, H t = H' t) :
    avgOne F T = avgOne F' T ∧ avgTwo F G T = avgTwo F' G' T ∧
      avgThree F G H T = avgThree F' G' H' T := by
  have hsub : ∀ s ∈ Icc 0 T, ∀ r ∈ Set.uIcc 0 s, r ∈ Icc 0 T := fun s hs r hr => by
    rw [Set.uIcc_of_le hs.1] at hr
    exact ⟨hr.1, hr.2.trans hs.2⟩
  have hT' : ∀ r ∈ Set.uIcc 0 T, r ∈ Icc 0 T := fun r hr => by rwa [Set.uIcc_of_le hT] at hr
  have h1 : avgOne F T = avgOne F' T := by
    rw [avgOne, avgOne, intervalIntegral.integral_congr fun r hr => hF r (hT' r hr)]
  have hp1 : ∀ s ∈ Icc 0 T, primOne F T s = primOne F' T s := fun s hs => by
    rw [primOne, primOne, h1]
    exact intervalIntegral.integral_congr fun r hr => by rw [hF r (hsub s hs r hr)]
  have hi2 : ∀ s ∈ Icc 0 T, intTwo F G T s = intTwo F' G' T s := fun s hs => by
    rw [intTwo, intTwo, hF s hs, hG s hs, hp1 s hs, h1]
  have h2 : avgTwo F G T = avgTwo F' G' T := by
    rw [avgTwo, avgTwo, intervalIntegral.integral_congr fun r hr => hi2 r (hT' r hr)]
  have hp2 : ∀ s ∈ Icc 0 T, primTwo F G T s = primTwo F' G' T s := fun s hs => by
    rw [primTwo, primTwo, h2]
    exact intervalIntegral.integral_congr fun r hr => by rw [hi2 r (hsub s hs r hr)]
  have hi3 : ∀ s ∈ Icc 0 T, intThree F G H T s = intThree F' G' H' T s := fun s hs => by
    rw [intThree, intThree, hF s hs, hG s hs, hH s hs, hp1 s hs, hp2 s hs, h1, h2]
  refine ⟨h1, h2, ?_⟩
  rw [avgThree, avgThree, intervalIntegral.integral_congr fun r hr => hi3 r (hT' r hr)]

omit [DecidableEq X] in
/-- **Averages from explicit primitives.** If `P' = g − L` everywhere and `P(0) = P(T) = 0`
(`T ≠ 0`, `g` continuous), then `(1/T)∫₀ᵀ g = L` and `∫₀ᵗ (g − L) = P(t)`. -/
@[tmio T, powerlib_foundation] theorem avg_of_prim {g P : ℝ → Matrix X X ℝ} {L : Matrix X X ℝ}
    (hg : Continuous g) {T : ℝ} (hT : T ≠ 0) (hP : ∀ t, HasDerivAt P (g t - L) t)
    (hP0 : P 0 = 0) (hPT : P T = 0) :
    T⁻¹ • (∫ t in (0 : ℝ)..T, g t) = L ∧ ∀ t, ∫ s in (0 : ℝ)..t, (g s - L) = P t := by
  have hint : ∀ t, ∫ s in (0 : ℝ)..t, (g s - L) = P t := fun t => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hP s)
      ((hg.sub continuous_const).intervalIntegrable 0 t), hP0, sub_zero]
  refine ⟨?_, hint⟩
  have h := hint T
  rw [hPT, intervalIntegral.integral_sub (hg.intervalIntegrable 0 T) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, sub_eq_zero] at h
  rw [h, smul_smul, inv_mul_cancel₀ hT, one_smul]

end Averaging

/-! ## Two states: the decisive quantities in averaged form -/

section TwoState

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The critical block `t ↦ (F t)₁₁` of a matrix function on `Fin 2 ⊕ Y`. -/
def blk (F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (F t).toBlocks₁₁

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem toBlocks₁₁_mul_empty [IsEmpty Y]
    (A B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) :
    (A * B).toBlocks₁₁ = A.toBlocks₁₁ * B.toBlocks₁₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type]

@[tmio T, powerlib_foundation] private theorem toBlocks₁₁_integral
    {f : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} (hf : Continuous f) (a b : ℝ) :
    (∫ t in a..b, f t).toBlocks₁₁ = ∫ t in a..b, (f t).toBlocks₁₁ :=
  (BlockAveraging.blk11.intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm

@[tmio T, powerlib_foundation] private theorem secondTerm_blk [IsEmpty Y]
    {F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} (hF : Continuous F) (t : ℝ) :
    (secondTerm F t).toBlocks₁₁ = secondTerm (blk F) t := by
  have hprim : Continuous (fun r => ∫ u in (0 : ℝ)..r, F u) :=
    continuous_primitive hF.intervalIntegrable 0
  rw [secondTerm, toBlocks₁₁_integral (f := fun r => F r * ∫ u in (0 : ℝ)..r, F u)
    (hF.mul hprim), secondTerm]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [toBlocks₁₁_mul_empty, toBlocks₁₁_integral hF, blk]

@[tmio T, powerlib_foundation] private theorem thirdTerm_blk [IsEmpty Y]
    {F : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} (hF : Continuous F) (t : ℝ) :
    (thirdTerm F t).toBlocks₁₁ = thirdTerm (blk F) t := by
  rw [thirdTerm, toBlocks₁₁_integral (f := fun r => F r * secondTerm F r)
    (hF.mul (ThirdOrder.continuous_secondTerm hF)), thirdTerm]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [toBlocks₁₁_mul_empty, secondTerm_blk hF, blk]

@[tmio T, powerlib_foundation] private theorem mixTerm_blk [IsEmpty Y]
    {F G : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} (hF : Continuous F) (hG : Continuous G)
    (t : ℝ) : (mixTerm F G t).toBlocks₁₁ = mixTerm (blk F) (blk G) t := by
  have hpF : Continuous (fun r => ∫ u in (0 : ℝ)..r, F u) :=
    continuous_primitive hF.intervalIntegrable 0
  have hpG : Continuous (fun r => ∫ u in (0 : ℝ)..r, G u) :=
    continuous_primitive hG.intervalIntegrable 0
  rw [mixTerm, toBlocks₁₁_integral (f := fun r => F r * (∫ u in (0 : ℝ)..r, G u) +
    G r * ∫ u in (0 : ℝ)..r, F u) ((hF.mul hpG).add (hG.mul hpF)), mixTerm]
  refine intervalIntegral.integral_congr fun r _ => ?_
  have e : ∀ A B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ, (A + B).toBlocks₁₁ =
      A.toBlocks₁₁ + B.toBlocks₁₁ := fun _ _ => rfl
  simp only [e, toBlocks₁₁_mul_empty, toBlocks₁₁_integral hF, toBlocks₁₁_integral hG, blk]

/-- **Two states: the decisive quantities in averaged form.** Without a stable block (`Y` empty),
for continuous `F`, `G`, `H` and `T ≠ 0`, with the averaged matrices of the critical blocks
`Λ₁ = avgOne f T`, `Λ₂ = avgTwo f g T`, `Λ₃ = avgThree f g h T` (`f = F₁₁`, `g = G₁₁`,
`h = H₁₁`): the mean is `F̄₁₁ = Λ₁`, the second-order quantity of
`RemainderSecond.frame_boundary_second` is `mixedDet(Λ₁, T Λ₂ + (T²/2) Λ₁²)` and the third-order
quantity is `frameThirdR F G H T E = det N + T mixedDet(Λ₁, N₃)`,
`N = taylorN T Λ₁ Λ₂ = TΛ₂ + (T²/2)Λ₁²`, `N₃ = taylorN3 T Λ₁ Λ₂ Λ₃`: the invariants of the critical
exponent `εΛ₁ + ε²Λ₂ + ε³Λ₃` of the averaged system, single means of products with the
near-identity coefficients `U₁`, `U₂` instead of iterated Picard integrals. -/
@[tmio T, powerlib_foundation] theorem frameThirdR_avg [IsEmpty Y]
    {F G H : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} (hF : Continuous F) (hG : Continuous G)
    (hH : Continuous H) {T : ℝ} (hT : T ≠ 0) (E : Matrix Y Y ℝ) :
    (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ = avgOne (blk F) T ∧
      mixedDet (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁
          (BlockBoundary.effSecond F T E + (∫ t in (0 : ℝ)..T, G t).toBlocks₁₁) =
        mixedDet (avgOne (blk F) T) (taylorN T (avgOne (blk F) T) (avgTwo (blk F) (blk G) T)) ∧
      frameThirdR F G H T E =
        (taylorN T (avgOne (blk F) T) (avgTwo (blk F) (blk G) T)).det +
          T * mixedDet (avgOne (blk F) T) (taylorN3 T (avgOne (blk F) T)
            (avgTwo (blk F) (blk G) T) (avgThree (blk F) (blk G) (blk H) T)) := by
  have hf : Continuous (blk F) := BlockAveraging.blk11.continuous.comp hF
  have hg : Continuous (blk G) := BlockAveraging.blk11.continuous.comp hG
  have hh : Continuous (blk H) := BlockAveraging.blk11.continuous.comp hH
  obtain ⟨-, h2, h3⟩ := picard_avg hf hg hh hT
  have hz : ∀ (A : Matrix (Fin 2) Y ℝ) (B : Matrix Y (Fin 2) ℝ), A * B = 0 := fun A B => by
    ext i j; simp [Matrix.mul_apply]
  have hM : (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ = avgOne (blk F) T := by
    have e : (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ =
        T⁻¹ • (∫ t in (0 : ℝ)..T, F t).toBlocks₁₁ := rfl
    rw [avgOne, e, toBlocks₁₁_integral hF]
    rfl
  have hN : (secondData F G T).toBlocks₁₁ =
      taylorN T (avgOne (blk F) T) (avgTwo (blk F) (blk G) T) := by
    have e : (secondData F G T).toBlocks₁₁ =
        (secondTerm F T).toBlocks₁₁ + (∫ t in (0 : ℝ)..T, G t).toBlocks₁₁ := rfl
    rw [e, secondTerm_blk hF, toBlocks₁₁_integral hG, taylorN]
    exact h2
  have hN₃ : (thirdData F G H T).toBlocks₁₁ = taylorN3 T (avgOne (blk F) T)
      (avgTwo (blk F) (blk G) T) (avgThree (blk F) (blk G) (blk H) T) := by
    have e : (thirdData F G H T).toBlocks₁₁ = (thirdTerm F T).toBlocks₁₁ +
        (mixTerm F G T).toBlocks₁₁ + (∫ t in (0 : ℝ)..T, H t).toBlocks₁₁ := rfl
    rw [e, thirdTerm_blk hF, mixTerm_blk hF hG, toBlocks₁₁_integral hH, taylorN3]
    exact h3
  refine ⟨hM, ?_, ?_⟩
  · have e : BlockBoundary.effSecond F T E + (∫ t in (0 : ℝ)..T, G t).toBlocks₁₁ =
        (secondData F G T).toBlocks₁₁ := by
      rw [BlockBoundary.effSecond, hz, add_zero]
      rfl
    rw [e, hN, hM]
  · rw [RemainderThird.frameThirdR_of_isEmpty, hN, hN₃, hM]

/-- **Two states on the degenerate boundary.** Under the hypotheses of `frameThirdR_avg`, if the
averaged critical matrix lies on the first-order boundary (`det Λ₁ = 0`), the second-order quantity
is `T mixedDet(Λ₁, Λ₂)`; if it vanishes too, the third-order quantity is
`frameThirdR F G H T E = T² (det Λ₂ + mixedDet(Λ₁, Λ₃))` (`taylor_third_reduction`): the
quantities `Δ` and `Δ₃` of the forced orbit are, up to the factors `T`, `T²`, the second- and
third-order invariants of the averaged exponent. -/
@[tmio T, powerlib_foundation] theorem two_state_boundary_avg [IsEmpty Y]
    {F G H : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ} (hF : Continuous F) (hG : Continuous G)
    (hH : Continuous H) {T : ℝ} (hT : T ≠ 0) (E : Matrix Y Y ℝ)
    (hdet : (avgOne (blk F) T).det = 0) :
    mixedDet (T⁻¹ • ∫ t in (0 : ℝ)..T, F t).toBlocks₁₁
        (BlockBoundary.effSecond F T E + (∫ t in (0 : ℝ)..T, G t).toBlocks₁₁) =
      T * mixedDet (avgOne (blk F) T) (avgTwo (blk F) (blk G) T) ∧
      (mixedDet (avgOne (blk F) T) (avgTwo (blk F) (blk G) T) = 0 →
        frameThirdR F G H T E = T ^ 2 * ((avgTwo (blk F) (blk G) T).det +
          mixedDet (avgOne (blk F) T) (avgThree (blk F) (blk G) (blk H) T))) := by
  obtain ⟨-, h2, h3⟩ := frameThirdR_avg hF hG hH hT E
  set M := avgOne (blk F) T
  set N := avgTwo (blk F) (blk G) T
  have hd' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by rw [← Matrix.det_fin_two]; exact hdet
  refine ⟨?_, fun hx => ?_⟩
  · rw [h2, taylorN]
    simp only [mixedDet, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (T ^ 2 / 2 * (M 0 0 + M 1 1)) * hd'
  · rw [h3]
    exact (BlockThirdOrderClosedForm.taylor_third_reduction M N _ T hdet hx).2

end TwoState

end powerlib.ParametricResonance.TwoStateThird
