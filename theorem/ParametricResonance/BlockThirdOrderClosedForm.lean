import theorem.ParametricResonance.BlockThirdOrder
import theorem.ParametricResonance.BlockCoreClosedForm

/-! # Block cores at third order: the harmonic recursion and the verdict in closed form

On the first-order boundary of a block core `BlockAveraging.fullN 0 0 ω A_s A₁ B 0 ε` where the
second-order quantity vanishes, `BlockAllOrders.core_all_orders` (order `k = 2`, the quantity
`BlockThirdOrder.frameThird`) decides by a combination of Picard integrals and `E = e^{TA_s}`.
This file decides the same case by quantities in closed form, through an approximate critical
Floquet subbundle built from harmonics.

* Complex modal coordinates (`modV`, `modU`; `x_c = p r + q r̄`, `r = (1, −j)`): the core is
  `Λ + ε C(t)`, `Λ = diag(jν, −jν, A_s)`, `C(t) = C + e^{jωt} A₊ + e^{−jωt} A₋`, `ν = ω/2`
  (`coreData`, `fullB_modal`); complex conjugation is `cj (p, q, y) = (q̄, p̄, ȳ)` (`modV_cj`).
* The harmonic recursion (`HData`): `Z = ∑ₖ εᵏ Zₖ`, `Zₖ(t) = ∑_m e^{jmνt} cₖ(m)`,
  `Z₀ = e^{jνt} e_p`, solving `Z' = (Λ + εC(t))Z − a(ε)Z − b(ε)Z̄` order by order:
  `(jmν − Λ) cₖ(m) = rhsₖ(m)`
  (`solve_spec`, `coeff0` … `coeff3`), with the exponent coefficients fixed by solvability,
  `aₖ = (lin c_{k−1})(1)_p`, `bₖ = (lin c_{k−1})(−1)_q`
  (`lin c (m) = C c(m) + A₊ c(m − 2) + A₋ c(m + 2)`). The stable block enters only through the
  resolvents `(jmν − A_s)⁻¹` at odd `m` (`res`, invertible when `ρ(e^{TA_s}) < 1`,
  `resolvent_of_spectralRadius`); `a₃`, `b₃` use `m = ±1, ±3` and, through `−a₁ c₁`, the squares
  of these resolvents. The residual is `O(ε⁴)` (`residual_eq`, `norm_residual_le`) and the
  harmonics are odd, `Z(ε, T) = −Z(ε, 0)` (`zeta_antiperiodic`).
* The real subbundle `X(ε, t) = realify (V Z)` (`n × 2`, `X r = V Z`) with the exponent matrix
  `G(ε) = realify2 (a(ε), b(ε)) = εG₁ + ε²G₂ + ε³G₃` (`G r = a r + b r̄`, `subG_eq`) satisfies
  `X' = fullN(ε, t) X − X G + O(ε⁴)` (`subX_residual`); variation of constants along
  `X(t)(I + tG + t²G²/2 + t³G³/6)` (`norm_sub_transition_le`, `ypoly`) gives
  `Φ X(ε, 0) = −X(ε, 0)(I + TG + T²G²/2 + T³G³/6) + O(ε⁴)` (`subX_monodromy`).
* In the basis `[X(ε, 0) | ε e_y]` (`basisW`, `basis_conj`, `basis_estimates`; `X(ε, 0) = [I; 0] +
  O(ε)`, `subX_zero`, `inv_near_one`) the monodromy has the blocks of
  `BlockDecoupling.block_boundary_third` with `Q₁ = R₁ = R₂ = 0`, `M = G₁`, `N = T G₂ + T²G₁²/2`,
  `N₃ = T G₃ + T²(G₁G₂ + G₂G₁)/2 + T³G₁³/6` (`taylorN`, `taylorN3`, `ypoly_expansion`), and
  `K_eff = T² (det G₂ + mixedDet(G₁, G₃))` (`taylor_third_reduction`).
* Verdict (`core_third_order`): on `|a₁| = |b₁|`, `Re a₁ < 0` (the first-order boundary) with
  `secondM = Re(a₁ā₂ − b₁b̄₂) = 0`, the sign of `thirdK = |a₂|² − |b₂|² + 2 Re(a₁ā₃ − b₁b̄₃)`
  decides: positive gives every Floquet multiplier inside the unit circle, negative Floquet
  instability, for all small `ε > 0`; for cores with damping and detuning in the pair
  `core_third_order_sd`; in physical coordinates `physical_transfer`, `physical_third_order`.

Scope.
* Generic: block cores on `Fin 2 ⊕ Y` (`Y` finite) with the critical pair `±jω/2` in real modal
  form, a stable block `A_s` with `ρ(e^{TA_s}) < 1` (`T = 2π/ω`, `ω > 0`), the modulation
  `ε Re{A₁ e^{jωt}}` and the constant perturbation `εB` on all four blocks; `fullN` with
  `s = d = 0` (damping and detuning belong to `B`; `fullB_sd`, `core_third_order_sd` for the
  general cores); statements for all sufficiently small `ε > 0`.
* The first-order data are `a₁ = u B₁₁ r` (the shift `BlockAveraging.shiftRe B + j shiftIm B`) and
  `b₁ = ū (Ā₁₁/2) r = ḡ/2` (`g` the pump); the second-order quantity `secondM` is the value of
  `Re(a₁ā₂ − b₁b̄₂)`; `BlockCoreClosedForm.blockMixed = 2 secondM` and
  `ThreeStateCore.coreMixed = 2 secondM` for every core
  (`ThirdOrderIdentification.blockMixed_eq_secondM`,
  `ThreeStateCore.blockMixed_coreAB`); every coefficient
  is in closed form, through the matrix resolvents `(jmν − A_s)⁻¹` for every stable block and as
  sums over the modes for a diagonalizable one, in
  `theorem/ParametricResonance/ModalThirdOrder.lean` (one real stable mode:
  `theorem/ParametricResonance/ThreeStateThirdOrderGeneral.lean`; two stable modes:
  `theorem/ParametricResonance/FourStateThirdOrder.lean`).
* `thirdK` and the Picard quantity `BlockThirdOrder.frameThird` agree: `frameThird = T² thirdK` on
  the boundary, and the hypotheses of the two criteria are equivalent
  (`ThirdOrderIdentification.frameThird_eq_thirdK`, `third_order_criteria_agree`,
  `theorem/ParametricResonance/ThirdOrderIdentification.lean`).
* Fourth and higher orders are decided in Picard form by `BlockAllOrders.core_all_orders`
  (`theorem/ParametricResonance/BlockAllOrders.lean`) and in harmonic form at every order by
  `AllOrdersIdentification.core_all_orders_harmonic` (the recursion at every order,
  `theorem/ParametricResonance/BlockAllOrdersHarmonic.lean`; the fourth order explicitly,
  `theorem/ParametricResonance/BlockFourthOrderClosedForm.lean`).
* Generic mathematics; no model family.

Source: the wave-9 question of this library (the next order on `blockMixed = 0`); the reduction of
a linear periodic system to an invariant (Floquet) subbundle by a near-identity harmonic
transformation, the method of normal forms for linear periodic systems (Yakubovich–Starzhinskii,
*Linear Differential Equations with Periodic Coefficients*; Nayfeh–Mook, *Nonlinear
Oscillations*, Ch. 5); `BlockDecoupling.block_boundary_third`,
`BlockCoreClosedForm.isUnit_sylv_of_spectralRadius`, `BlockAveraging.monodromy_fullB_frame`,
`BlockBoundary.frame_blocks_two`, `Dynamics.eq_variationOfConstants_of_hasDerivAt`
(`theorem/ParametricResonance/BlockDecoupling.lean`,
`theorem/ParametricResonance/BlockCoreClosedForm.lean`,
`theorem/ParametricResonance/BlockThirdOrder.lean`).

Results.
* `HData`, `cj`, `c0`, `ci`, `star_ci`, `HData.lin`, `HData.res`, `HData.solve`, `HData.a1` …
  `HData.b3`, `HData.rhs1` … `HData.rhs3`, `HData.c1` … `HData.c3`, `HData.Λ` — the harmonic
  recursion.
* `solveR`, `solveR_m3`, `solveR_m1`, `solveR_p1`, `solveR_p3`, `solveR_p1_ip`, `solveR_m1_iq`,
  `solveR_add`, `solveR_sub` — the harmonic solve in terms of `ν` and the resolvents
  (`HData.solve` is `solveR` at `(D.ν, D.res)`), by parts at `m = ±1, ±3`, additivity.
* `HData.solve_spec`, `HData.coeff0` … `HData.coeff3`, `HData.c1_eq_zero`, `HData.c2_eq_zero`,
  `HData.c3_eq_zero` — the harmonic equations and supports; `HData.solve_one_p`,
  `HData.solve_neg_one_q`, `HData.solve_one_add`, `HData.solve_neg_one_add`, `HData.solve_zero`,
  `c0_ne`, `even_ne`.
* `cj_zero`, `cj_single`, `cj_add`, `cj_sub`, `cj_smul`, `cj_sum`, `cj_ofReal_smul`,
  `cj_ofReal_pow_smul`, `norm_cj_le`, `norm_ofReal_pow_smul_le` — the conjugation `cj`.
* `hr`, `HData.eh`, `HData.ev`, `HData.modC`, `HData.eh_add`, `HData.star_eh`,
  `HData.hasDerivAt_eh`, `HData.hasDerivAt_ev`, `HData.ev_add`, `HData.ev_sub`, `HData.ev_smul`,
  `HData.ev_mulVec`, `HData.ev_lin`, `HData.ev_cj`, `HData.hasDerivAt_ev_of_coeff` — harmonic
  sums.
* `HData.ode_orders`, `HData.zeta`, `HData.aE`, `HData.bE`, `HData.zeta'`, `HData.hasDerivAt_zeta`,
  `HData.residual_eq`, `HData.norm_eh`, `HData.norm_ev_le`, `HData.norm_modC_le`,
  `HData.resConst`, `HData.resConst_nonneg`, `HData.norm_residual_le`, `HData.continuous_eh`,
  `HData.continuous_ev`, `HData.continuous_modC` — the approximate solution.
* `modV`, `modU`, `modU_mul_modV`, `modV_mul_modU`, `modV_cj`, `norm_modal_le`, `realify`,
  `realify2`, `realify_add`, `realify_sub`, `realify_mulVec`, `realify_conj`, `norm_realify_le`,
  `det_realify2`, `trace_realify2`, `mixedDet_realify2`, `coreData`, `fullB_modal` — real and
  modal coordinates.
* `norm_sub_transition_le` — variation of constants for an approximate matrix solution.
* `subX`, `subX'`, `subG`, `realV`, `hasDerivAt_subX`, `subX_residual`, `HData.ev_antiperiodic`,
  `HData.zeta_antiperiodic`, `HData.norm_zeta_le`, `HData.abConst`, `norm_realify2_le`,
  `norm_modN_le`, `norm_fullB_le`, `ypoly`, `ypoly'`, `hasDerivAt_ypoly`, `ypoly'_sub`,
  `norm_ypoly_le`, `mulR`,
  `resolvent_of_spectralRadius`, `subX_monodromy` — the subbundle over one period.
* `inv_near_one`, `taylor_third_reduction`, `taylorN`, `taylorN3`, `ypoly_expansion`, `subG_eq`,
  `subX_zero`, `realify_modV_single`, `basisW`, `basisWinv`, `basis_conj`, `basis_estimates` —
  the basis of the subbundle.
* `thirdK`, `secondM`, `toRows₁_sub`, `toRows₂_sub`, `norm_toRows₁_le`, `norm_toRows₂_le`,
  `core_third_order`, `fullB_sd`, `core_third_order_sd`,
  `physical_transfer`, `physical_third_order` — the verdict.

Corrections.
* The stable block does not enter through `e^{TA_s}` at third order either: only the resolvents
  `(jmν − A_s)⁻¹`, `m = ±1, ±3`, and squares of them occur in `thirdK`.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.BlockThirdOrderClosedForm

open Matrix Complex Set Filter Topology
open Transform (complexSymm)
open scoped Matrix.Norms.Operator
open Boundary (mixedDet)

/-! ## The harmonic recursion -/

/-- The data of the harmonic recursion of a block core in complex modal coordinates
(`p = u x_c`, `q = ū x_c`, `y`): the half pump frequency `ν`, the stable block `A_s`, the modal
matrices `C` of the constant `O(ε)` part and `A₊`, `A₋` of the harmonics `e^{±jωt}` of the
modulation (`ω = 2ν`). -/
structure HData (Y : Type*) where
  /-- Half the pump frequency. -/
  ν : ℝ
  /-- The stable block. -/
  As : Matrix Y Y ℝ
  /-- The constant `O(ε)` part in modal coordinates. -/
  C : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ
  /-- The harmonic `e^{jωt}` of the modulation in modal coordinates. -/
  Ap : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ
  /-- The harmonic `e^{−jωt}` of the modulation in modal coordinates. -/
  Am : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Complex conjugation in modal coordinates: `(p, q, y) ↦ (q̄, p̄, ȳ)` (the coordinates of `x̄`
when `x_c = p r + q r̄`). -/
def cj (v : Fin 2 ⊕ Y → ℂ) : Fin 2 ⊕ Y → ℂ := fun i => star (v (Sum.map Fin.rev id i))

/-- The leading harmonic coefficient: `e^{jωt/2}` along the critical eigenvector. -/
def c0 (m : ℤ) : Fin 2 ⊕ Y → ℂ := if m = 1 then Pi.single (Sum.inl 0) 1 else 0

/-- The critical resolvent unit `(jν)⁻¹` of the recursion. -/
def ci (ν : ℝ) : ℂ := (I * (ν : ℂ))⁻¹

/-- The critical resolvent unit is purely imaginary: `conj (jν)⁻¹ = −(jν)⁻¹`. -/
@[tmio T, powerlib_foundation] theorem star_ci (ν : ℝ) : star (ci ν) = -ci ν := by
  simp only [ci, star_inv₀, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  rw [neg_mul, inv_neg]

/-- **The harmonic solve** in terms of `ν` and the resolvents `R(m)`: the solution of
`(jmν − Λ) c = v` with no component along the kernel, `p = v_p/(j(m − 1)ν)`,
`q = v_q/(j(m + 1)ν)` (zero at `m = 1`, resp. `m = −1`), `y = R(m) v_y`. With `(D.ν, D.res)` it
is `HData.solve`. -/
def solveR (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (m : ℤ) (v : Fin 2 ⊕ Y → ℂ) : Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![v (Sum.inl 0) / (I * ((m : ℂ) - 1) * (ν : ℂ)),
    v (Sum.inl 1) / (I * ((m : ℂ) + 1) * (ν : ℂ))] (R m *ᵥ fun y => v (Sum.inr y))

omit [DecidableEq Y] in
/-- The solve at `m = −3` by parts: `(−p (jν)⁻¹/4, −q (jν)⁻¹/2, R(−3) w)`. -/
@[tmio T, powerlib_foundation] theorem solveR_m3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (x y : ℂ)
    (w : Y → ℂ) : solveR ν R (-3) (Sum.elim ![x, y] w) =
      Sum.elim ![-(x * ci ν / 4), -(y * ci ν / 2)] (R (-3) *ᵥ w) := by
  funext i; rcases i with k | k
  · fin_cases k <;> simp only [solveR, ci, Sum.elim_inl, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> push_cast <;> ring
  · rfl

omit [DecidableEq Y] in
/-- The solve at `m = −1` by parts: `(−p (jν)⁻¹/2, 0, R(−1) w)`. -/
@[tmio T, powerlib_foundation] theorem solveR_m1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (x y : ℂ)
    (w : Y → ℂ) : solveR ν R (-1) (Sum.elim ![x, y] w) =
      Sum.elim ![-(x * ci ν / 2), 0] (R (-1) *ᵥ w) := by
  funext i; rcases i with k | k
  · fin_cases k <;> simp only [solveR, ci, Sum.elim_inl, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> push_cast <;> ring
  · rfl

omit [DecidableEq Y] in
/-- The solve at `m = 1` by parts: `(0, q (jν)⁻¹/2, R(1) w)`. -/
@[tmio T, powerlib_foundation] theorem solveR_p1 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (x y : ℂ)
    (w : Y → ℂ) : solveR ν R 1 (Sum.elim ![x, y] w) =
      Sum.elim ![0, y * ci ν / 2] (R 1 *ᵥ w) := by
  funext i; rcases i with k | k
  · fin_cases k <;> simp only [solveR, ci, Sum.elim_inl, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> push_cast <;> ring
  · rfl

omit [DecidableEq Y] in
/-- The solve at `m = 3` by parts: `(p (jν)⁻¹/2, q (jν)⁻¹/4, R(3) w)`. -/
@[tmio T, powerlib_foundation] theorem solveR_p3 (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (x y : ℂ)
    (w : Y → ℂ) : solveR ν R 3 (Sum.elim ![x, y] w) =
      Sum.elim ![x * ci ν / 2, y * ci ν / 4] (R 3 *ᵥ w) := by
  funext i; rcases i with k | k
  · fin_cases k <;> simp only [solveR, ci, Sum.elim_inl, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> push_cast <;> ring
  · rfl

omit [DecidableEq Y] in
/-- The critical row `p` of the solve vanishes at `m = 1` (no component along the kernel). -/
@[tmio T, powerlib_foundation] theorem solveR_p1_ip (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (v : Fin 2 ⊕ Y → ℂ) : solveR ν R 1 v (Sum.inl 0) = 0 := by
  simp [solveR]

omit [DecidableEq Y] in
/-- The critical row `q` of the solve vanishes at `m = −1` (no component along the kernel). -/
@[tmio T, powerlib_foundation] theorem solveR_m1_iq (ν : ℝ) (R : ℤ → Matrix Y Y ℂ)
    (v : Fin 2 ⊕ Y → ℂ) : solveR ν R (-1) v (Sum.inl 1) = 0 := by
  simp [solveR]

omit [DecidableEq Y] in
/-- The solve is additive. -/
@[tmio T, powerlib_foundation] theorem solveR_add (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (m : ℤ)
    (u v : Fin 2 ⊕ Y → ℂ) : solveR ν R m (u + v) = solveR ν R m u + solveR ν R m v := by
  funext i; rcases i with k | y
  · fin_cases k <;> simp [solveR, add_div]
  · simp only [solveR, Sum.elim_inr, Pi.add_apply]
    rw [← Pi.add_apply, ← Matrix.mulVec_add]; rfl

omit [DecidableEq Y] in
/-- The solve commutes with subtraction. -/
@[tmio T, powerlib_foundation] theorem solveR_sub (ν : ℝ) (R : ℤ → Matrix Y Y ℂ) (m : ℤ)
    (u v : Fin 2 ⊕ Y → ℂ) : solveR ν R m (u - v) = solveR ν R m u - solveR ν R m v := by
  funext i; rcases i with k | y
  · fin_cases k <;> simp [solveR, sub_div]
  · simp only [solveR, Sum.elim_inr, Pi.sub_apply]
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub]; rfl

namespace HData

variable (D : HData Y)

/-- The action of the modulated `O(ε)` part on harmonic coefficients:
`(C c)_m + (A₊ c)_{m−2} + (A₋ c)_{m+2}`. -/
def lin (c : ℤ → Fin 2 ⊕ Y → ℂ) (m : ℤ) : Fin 2 ⊕ Y → ℂ :=
  D.C *ᵥ c m + D.Ap *ᵥ c (m - 2) + D.Am *ᵥ c (m + 2)

/-- The resolvent `(jmν − A_s)⁻¹` of the stable block at the harmonic `m`. -/
def res (m : ℤ) : Matrix Y Y ℂ :=
  ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) - D.As.map (algebraMap ℝ ℂ))⁻¹

/-- The solution of the harmonic equation `(jmν − Λ) c = v` with no component along the kernel:
`solveR` at `(D.ν, D.res)`, i.e. `p = v_p/(j(m − 1)ν)`, `q = v_q/(j(m + 1)ν)`,
`y = (jmν − A_s)⁻¹ v_y`. -/
def solve (m : ℤ) (v : Fin 2 ⊕ Y → ℂ) : Fin 2 ⊕ Y → ℂ := solveR D.ν D.res m v

/-- First-order shift `a₁` of the critical exponent. -/
def a1 : ℂ := D.lin c0 1 (Sum.inl 0)
/-- First-order pump `b₁`. -/
def b1 : ℂ := D.lin c0 (-1) (Sum.inl 1)
/-- The right-hand side at first order. -/
def rhs1 (m : ℤ) : Fin 2 ⊕ Y → ℂ := D.lin c0 m - D.a1 • c0 m - D.b1 • cj (c0 (-m))
/-- The first-order harmonic coefficients. -/
def c1 (m : ℤ) : Fin 2 ⊕ Y → ℂ := D.solve m (D.rhs1 m)
/-- Second-order coefficient `a₂`. -/
def a2 : ℂ := D.lin D.c1 1 (Sum.inl 0)
/-- Second-order coefficient `b₂`. -/
def b2 : ℂ := D.lin D.c1 (-1) (Sum.inl 1)
/-- The right-hand side at second order. -/
def rhs2 (m : ℤ) : Fin 2 ⊕ Y → ℂ :=
  D.lin D.c1 m - D.a1 • D.c1 m - D.a2 • c0 m - D.b1 • cj (D.c1 (-m)) - D.b2 • cj (c0 (-m))
/-- The second-order harmonic coefficients. -/
def c2 (m : ℤ) : Fin 2 ⊕ Y → ℂ := D.solve m (D.rhs2 m)
/-- Third-order coefficient `a₃`. -/
def a3 : ℂ := D.lin D.c2 1 (Sum.inl 0)
/-- Third-order coefficient `b₃`. -/
def b3 : ℂ := D.lin D.c2 (-1) (Sum.inl 1)
/-- The right-hand side at third order. -/
def rhs3 (m : ℤ) : Fin 2 ⊕ Y → ℂ :=
  D.lin D.c2 m - D.a1 • D.c2 m - D.a2 • D.c1 m - D.a3 • c0 m - D.b1 • cj (D.c2 (-m)) -
    D.b2 • cj (D.c1 (-m)) - D.b3 • cj (c0 (-m))
/-- The third-order harmonic coefficients. -/
def c3 (m : ℤ) : Fin 2 ⊕ Y → ℂ := D.solve m (D.rhs3 m)

/-- The modal generator `Λ = diag(jν, −jν, A_s)` of the unperturbed core. -/
def Λ : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ :=
  fromBlocks !![I * (D.ν : ℂ), 0; 0, -(I * (D.ν : ℂ))] 0 0 (D.As.map (algebraMap ℝ ℂ))

/-- **The harmonic equation.** `(jmν − Λ) (solve m v) = v` when `v` has no component along the
kernel (`v_p = 0` at `m = 1`, `v_q = 0` at `m = −1`) and `jmν − A_s` is invertible. -/
@[tmio T, powerlib_foundation] theorem solve_spec (hν : D.ν ≠ 0) {m : ℤ}
    (hdet : IsUnit ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      D.As.map (algebraMap ℝ ℂ)).det) {v : Fin 2 ⊕ Y → ℂ} (h1 : m = 1 → v (Sum.inl 0) = 0)
    (h2 : m = -1 → v (Sum.inl 1) = 0) :
    (I * (m : ℂ) * (D.ν : ℂ)) • D.solve m v - D.Λ *ᵥ D.solve m v = v := by
  have hν' : (D.ν : ℂ) ≠ 0 := by exact_mod_cast hν
  funext i
  rcases i with k | y
  · fin_cases k
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Λ, fromBlocks_mulVec, solve, solveR]
      simp
      by_cases hm : m = 1
      · subst hm; simp [h1 rfl]
      · have hm' : (m : ℂ) - 1 ≠ 0 := by
          rw [sub_ne_zero]; exact_mod_cast hm
        field_simp
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Λ, fromBlocks_mulVec, solve, solveR]
      simp
      by_cases hm : m = -1
      · subst hm; simp [h2 rfl]
      · have hm' : (m : ℂ) + 1 ≠ 0 := by
          intro h
          apply hm
          have : (m : ℂ) = ((-1 : ℤ) : ℂ) := by push_cast; linear_combination h
          exact_mod_cast this
        field_simp
  · have e : ((I * (m : ℂ) * (D.ν : ℂ)) • D.solve m v - D.Λ *ᵥ D.solve m v) (Sum.inr y) =
        (((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) - D.As.map (algebraMap ℝ ℂ)) *ᵥ
          (D.res m *ᵥ fun y => v (Sum.inr y))) y := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp [Λ, fromBlocks_mulVec, solve, solveR]
    rw [e, Matrix.mulVec_mulVec, res, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

end HData

omit [Fintype Y] [DecidableEq Y] in
/-- `cj 0 = 0`. -/
@[tmio T, powerlib_foundation] theorem cj_zero : cj (0 : Fin 2 ⊕ Y → ℂ) = 0 := by
  funext i; simp [cj]

omit [Fintype Y] in
/-- `cj e_p = e_q`. -/
@[tmio T, powerlib_foundation] theorem cj_single :
    cj (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Y → ℂ) = Pi.single (Sum.inl 1) 1 := by
  funext i
  rcases i with k | y
  · fin_cases k <;> simp [cj]
  · simp [cj]

omit [Fintype Y] in
@[tmio T, powerlib_foundation] private theorem c0_one :
    (c0 1 : Fin 2 ⊕ Y → ℂ) = Pi.single (Sum.inl 0) 1 := by simp [c0]

omit [Fintype Y] in
/-- The zeroth-order coefficients vanish off `m = 1`. -/
@[tmio T, powerlib_foundation] theorem c0_ne {m : ℤ} (h : m ≠ 1) :
    (c0 m : Fin 2 ⊕ Y → ℂ) = 0 := by simp [c0, h]

/-- An integer that is not odd differs from every odd integer. -/
@[tmio T, powerlib_foundation] theorem even_ne {m : ℤ} (hm : ¬Odd m) (k : ℤ) (hk : Odd k) :
    m ≠ k := by
  rintro rfl; exact hm hk

namespace HData

variable (D : HData Y)

/-- `solve 1 v` has no `p` component (the kernel direction at `m = 1`). -/
@[tmio T, powerlib_foundation] theorem solve_one_p (v : Fin 2 ⊕ Y → ℂ) :
    D.solve 1 v (Sum.inl 0) = 0 := solveR_p1_ip D.ν D.res v

/-- `solve (−1) v` has no `q` component (the kernel direction at `m = −1`). -/
@[tmio T, powerlib_foundation] theorem solve_neg_one_q (v : Fin 2 ⊕ Y → ℂ) :
    D.solve (-1) v (Sum.inl 1) = 0 := solveR_m1_iq D.ν D.res v

/-- At `m = 1` the solve ignores the `p` direction (the kernel of `j·1·ν − Λ`). -/
@[tmio T, powerlib_foundation] theorem solve_one_add (v : Fin 2 ⊕ Y → ℂ) (x : ℂ) :
    D.solve 1 (v + x • Pi.single (Sum.inl 0) 1) = D.solve 1 v := by
  funext i
  rcases i with k | y
  · fin_cases k <;> simp [solve, solveR]
  · simp [solve, solveR]

/-- At `m = −1` the solve ignores the `q` direction. -/
@[tmio T, powerlib_foundation] theorem solve_neg_one_add (v : Fin 2 ⊕ Y → ℂ) (x : ℂ) :
    D.solve (-1) (v + x • Pi.single (Sum.inl 1) 1) = D.solve (-1) v := by
  funext i
  rcases i with k | y
  · fin_cases k <;> simp [solve, solveR]
  · simp [solve, solveR]

/-- `solve m 0 = 0`. -/
@[tmio T, powerlib_foundation] theorem solve_zero (m : ℤ) :
    D.solve m (0 : Fin 2 ⊕ Y → ℂ) = 0 := by
  funext i; rcases i with k | y
  · fin_cases k <;> simp [solve, solveR]
  · have h : (fun _ : Y => (0 : ℂ)) = 0 := rfl
    simp only [solve, solveR, Sum.elim_inr, Pi.zero_apply, h, Matrix.mulVec_zero]

/-! ### Solvability: the kernel components of the right-hand sides vanish -/

@[tmio T, powerlib_foundation] private theorem rhs1_p : D.rhs1 1 (Sum.inl 0) = 0 := by
  simp [rhs1, a1, c0, cj_zero]

@[tmio T, powerlib_foundation] private theorem rhs1_q : D.rhs1 (-1) (Sum.inl 1) = 0 := by
  simp [rhs1, b1, c0, cj_single]

@[tmio T, powerlib_foundation] private theorem rhs2_p : D.rhs2 1 (Sum.inl 0) = 0 := by
  have h := D.solve_neg_one_q (D.rhs1 (-1))
  simp [rhs2, a2, c0, cj_zero, cj, c1, D.solve_one_p, h]

@[tmio T, powerlib_foundation] private theorem rhs2_q : D.rhs2 (-1) (Sum.inl 1) = 0 := by
  have h := D.solve_one_p (D.rhs1 1)
  simp [rhs2, b2, c0, cj_single, cj, c1, D.solve_neg_one_q, h]

@[tmio T, powerlib_foundation] private theorem rhs3_p : D.rhs3 1 (Sum.inl 0) = 0 := by
  have h1 := D.solve_neg_one_q (D.rhs1 (-1))
  have h2 := D.solve_neg_one_q (D.rhs2 (-1))
  simp [rhs3, a3, c0, cj_zero, cj, c1, c2, D.solve_one_p, h1, h2]

@[tmio T, powerlib_foundation] private theorem rhs3_q : D.rhs3 (-1) (Sum.inl 1) = 0 := by
  have h1 := D.solve_one_p (D.rhs1 1)
  have h2 := D.solve_one_p (D.rhs2 1)
  simp [rhs3, b3, c0, cj_single, cj, c1, c2, D.solve_neg_one_q, h1, h2]

/-! ### The harmonic equations at each order -/

variable {D}

@[tmio T, powerlib_foundation] theorem coeff0 (m : ℤ) :
    (I * (m : ℂ) * (D.ν : ℂ)) • (c0 m : Fin 2 ⊕ Y → ℂ) - D.Λ *ᵥ c0 m = 0 := by
  by_cases hm : m = 1
  · subst hm
    funext i; rcases i with k | y
    · fin_cases k <;> simp [c0, Λ, fromBlocks_mulVec, Pi.single_apply]
    · simp [c0, Λ, fromBlocks_mulVec, Pi.single_apply]
  · rw [c0_ne hm, smul_zero, Matrix.mulVec_zero, sub_zero]

variable (D)

/-! ### Supports: odd harmonics `|m| ≤ 2k + 1` at order `k` -/

@[tmio T, powerlib_foundation] private theorem rhs1_eq_zero {m : ℤ}
    (h : m ≠ -1 ∧ m ≠ 1 ∧ m ≠ 3) : D.rhs1 m = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [rhs1, lin, c0_ne h2, c0_ne (show m - 2 ≠ 1 by omega), c0_ne (show m + 2 ≠ 1 by omega),
    c0_ne (show -m ≠ 1 by omega)]
  simp [cj_zero]

@[tmio T, powerlib_foundation] theorem c1_eq_zero {m : ℤ}
    (h : m ≠ -1 ∧ m ≠ 1 ∧ m ≠ 3) : D.c1 m = 0 := by
  rw [c1, D.rhs1_eq_zero h, solve_zero]

@[tmio T, powerlib_foundation] private theorem rhs2_eq_zero {m : ℤ}
    (h : m ≠ -3 ∧ m ≠ -1 ∧ m ≠ 1 ∧ m ≠ 3 ∧ m ≠ 5) : D.rhs2 m = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e : D.rhs2 m = 0 := by
    rw [rhs2, lin, c0_ne h3, c0_ne (show -m ≠ 1 by omega),
      D.c1_eq_zero (m := m) ⟨h2, h3, h4⟩, D.c1_eq_zero (m := m - 2) ⟨by omega, by omega, by omega⟩,
      D.c1_eq_zero (m := m + 2) ⟨by omega, by omega, by omega⟩,
      D.c1_eq_zero (m := -m) ⟨by omega, by omega, by omega⟩]
    simp [cj_zero]
  exact e

@[tmio T, powerlib_foundation] theorem c2_eq_zero {m : ℤ}
    (h : m ≠ -3 ∧ m ≠ -1 ∧ m ≠ 1 ∧ m ≠ 3 ∧ m ≠ 5) : D.c2 m = 0 := by
  rw [c2, D.rhs2_eq_zero h, solve_zero]

@[tmio T, powerlib_foundation] private theorem rhs3_eq_zero {m : ℤ}
    (h : m ≠ -5 ∧ m ≠ -3 ∧ m ≠ -1 ∧ m ≠ 1 ∧ m ≠ 3 ∧ m ≠ 5 ∧ m ≠ 7) : D.rhs3 m = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e : D.rhs3 m = 0 := by
    rw [rhs3, lin, c0_ne h4, c0_ne (show -m ≠ 1 by omega),
      D.c2_eq_zero (m := m) ⟨h2, h3, h4, h5, h6⟩,
      D.c2_eq_zero (m := m - 2) ⟨by omega, by omega, by omega, by omega, by omega⟩,
      D.c2_eq_zero (m := m + 2) ⟨by omega, by omega, by omega, by omega, by omega⟩,
      D.c2_eq_zero (m := -m) ⟨by omega, by omega, by omega, by omega, by omega⟩,
      D.c1_eq_zero (m := m) ⟨by omega, by omega, by omega⟩,
      D.c1_eq_zero (m := -m) ⟨by omega, by omega, by omega⟩]
    simp [cj_zero]
  exact e

@[tmio T, powerlib_foundation] theorem c3_eq_zero {m : ℤ}
    (h : m ≠ -5 ∧ m ≠ -3 ∧ m ≠ -1 ∧ m ≠ 1 ∧ m ≠ 3 ∧ m ≠ 5 ∧ m ≠ 7) : D.c3 m = 0 := by
  rw [c3, D.rhs3_eq_zero h, solve_zero]

/-! ### The harmonic equations at each order -/

variable {D}

@[tmio T, powerlib_foundation] theorem coeff1 (hν : D.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      D.As.map (algebraMap ℝ ℂ)).det) (m : ℤ) :
    (I * (m : ℂ) * (D.ν : ℂ)) • D.c1 m - D.Λ *ᵥ D.c1 m = D.rhs1 m := by
  by_cases hm : Odd m
  · exact D.solve_spec hν (hres m hm) (fun h => h ▸ D.rhs1_p) (fun h => h ▸ D.rhs1_q)
  · have h := D.rhs1_eq_zero ⟨even_ne hm _ (by decide), even_ne hm _ (by decide),
      even_ne hm _ (by decide)⟩
    rw [h, c1, h, solve_zero, smul_zero, Matrix.mulVec_zero, sub_zero]

@[tmio T, powerlib_foundation] theorem coeff2 (hν : D.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      D.As.map (algebraMap ℝ ℂ)).det) (m : ℤ) :
    (I * (m : ℂ) * (D.ν : ℂ)) • D.c2 m - D.Λ *ᵥ D.c2 m = D.rhs2 m := by
  by_cases hm : Odd m
  · exact D.solve_spec hν (hres m hm) (fun h => h ▸ D.rhs2_p) (fun h => h ▸ D.rhs2_q)
  · have h := D.rhs2_eq_zero ⟨even_ne hm _ (by decide), even_ne hm _ (by decide),
      even_ne hm _ (by decide), even_ne hm _ (by decide), even_ne hm _ (by decide)⟩
    rw [h, c2, h, solve_zero, smul_zero, Matrix.mulVec_zero, sub_zero]

@[tmio T, powerlib_foundation] theorem coeff3 (hν : D.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      D.As.map (algebraMap ℝ ℂ)).det) (m : ℤ) :
    (I * (m : ℂ) * (D.ν : ℂ)) • D.c3 m - D.Λ *ᵥ D.c3 m = D.rhs3 m := by
  by_cases hm : Odd m
  · exact D.solve_spec hν (hres m hm) (fun h => h ▸ D.rhs3_p) (fun h => h ▸ D.rhs3_q)
  · have h := D.rhs3_eq_zero ⟨even_ne hm _ (by decide), even_ne hm _ (by decide),
      even_ne hm _ (by decide), even_ne hm _ (by decide), even_ne hm _ (by decide),
      even_ne hm _ (by decide), even_ne hm _ (by decide)⟩
    rw [h, c3, h, solve_zero, smul_zero, Matrix.mulVec_zero, sub_zero]

variable (D)

end HData


/-! ## Harmonic sums as functions of time -/

/-- The range `−9 ≤ m ≤ 9` of the harmonic sums. -/
def hr : Finset ℤ := Finset.Icc (-9) 9

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem sum_hr_shift {V : Type*} [AddCommMonoid V]
    (F : ℤ → V) (k : ℤ) (hF : ∀ m, F m ≠ 0 → m ∈ hr ∧ m - k ∈ hr) :
    ∑ m ∈ hr, F (m + k) = ∑ m ∈ hr, F m := by
  have h1 : ∑ᶠ m, F (m + k) = ∑ m ∈ hr, F (m + k) := by
    refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
    have := (hF (m + k) hm).2
    simpa using this
  have h2 : ∑ᶠ m, F (m + k) = ∑ᶠ m, F m := finsum_comp_equiv (Equiv.addRight k)
  have h3 : ∑ᶠ m, F m = ∑ m ∈ hr, F m :=
    finsum_eq_sum_of_support_subset _ fun m hm => (hF m hm).1
  rw [← h1, h2, h3]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem sum_hr_neg {V : Type*} [AddCommMonoid V]
    (F : ℤ → V) : ∑ m ∈ hr, F (-m) = ∑ m ∈ hr, F m := by
  refine Finset.sum_nbij' (fun m => -m) (fun m => -m) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [hr, Finset.mem_coe, Finset.mem_Icc] at hm ⊢; omega
  · intro m hm; simp only [hr, Finset.mem_coe, Finset.mem_Icc] at hm ⊢; omega
  · intro m _; simp
  · intro m _; simp
  · intro m _; rfl

omit [Fintype Y] [DecidableEq Y] in
/-- `cj` is additive. -/
@[tmio T, powerlib_foundation] theorem cj_add (v w : Fin 2 ⊕ Y → ℂ) :
    cj (v + w) = cj v + cj w := by
  funext i; simp [cj]

omit [Fintype Y] [DecidableEq Y] in
/-- `cj` commutes with subtraction. -/
@[tmio T, powerlib_foundation] theorem cj_sub (v w : Fin 2 ⊕ Y → ℂ) :
    cj (v - w) = cj v - cj w := by
  funext i; simp [cj]

omit [Fintype Y] [DecidableEq Y] in
/-- `cj` is conjugate-linear: `cj (z v) = z̄ cj v`. -/
@[tmio T, powerlib_foundation] theorem cj_smul (z : ℂ) (v : Fin 2 ⊕ Y → ℂ) :
    cj (z • v) = star z • cj v := by
  funext i; simp [cj, mul_comm]

omit [Fintype Y] [DecidableEq Y] in
/-- `cj` commutes with finite sums. -/
@[tmio T, powerlib_foundation] theorem cj_sum {ι : Type*} (s : Finset ι)
    (f : ι → Fin 2 ⊕ Y → ℂ) : cj (∑ i ∈ s, f i) = ∑ i ∈ s, cj (f i) := by
  funext j; simp [cj, Finset.sum_apply]

omit [Fintype Y] [DecidableEq Y] in
/-- `cj` commutes with real scalars. -/
@[tmio T, powerlib_foundation] theorem cj_ofReal_smul (r : ℝ) (v : Fin 2 ⊕ Y → ℂ) :
    cj ((r : ℂ) • v) = (r : ℂ) • cj v := by
  rw [cj_smul, Complex.star_def, Complex.conj_ofReal]

omit [Fintype Y] [DecidableEq Y] in
/-- `cj` commutes with real powers `rⁿ`. -/
@[tmio T, powerlib_foundation] theorem cj_ofReal_pow_smul (r : ℝ) (n : ℕ)
    (v : Fin 2 ⊕ Y → ℂ) : cj ((r : ℂ) ^ n • v) = (r : ℂ) ^ n • cj v := by
  rw [← Complex.ofReal_pow, cj_ofReal_smul]

namespace HData

variable (D : HData Y)

/-- The harmonic `e^{jmνt}`. -/
def eh (m : ℤ) (t : ℝ) : ℂ := Complex.exp (I * (m : ℂ) * (D.ν : ℂ) * (t : ℂ))

/-- The function of time with harmonic coefficients `c`: `∑_{|m| ≤ 9} e^{jmνt} c_m`. -/
def ev (c : ℤ → Fin 2 ⊕ Y → ℂ) (t : ℝ) : Fin 2 ⊕ Y → ℂ := ∑ m ∈ hr, D.eh m t • c m

/-- The modulated `O(ε)` part in modal coordinates, `C + e^{jωt} A₊ + e^{−jωt} A₋`. -/
def modC (t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ :=
  D.C + D.eh 2 t • D.Ap + D.eh (-2) t • D.Am

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem eh_add (m k : ℤ) (t : ℝ) :
    D.eh (m + k) t = D.eh m t * D.eh k t := by
  rw [eh, eh, eh, ← Complex.exp_add]; congr 1; push_cast; ring

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem star_eh (m : ℤ) (t : ℝ) :
    star (D.eh m t) = D.eh (-m) t := by
  rw [eh, eh, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem hasDerivAt_eh (m : ℤ) (t : ℝ) :
    HasDerivAt (D.eh m) (I * (m : ℂ) * (D.ν : ℂ) * D.eh m t) t := by
  have h0 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h : HasDerivAt (fun x : ℝ => I * (m : ℂ) * (D.ν : ℂ) * (x : ℂ))
      (I * (m : ℂ) * (D.ν : ℂ) * 1) t := h0.const_mul _
  have h2 := h.cexp
  rw [mul_one] at h2
  exact h2.congr_deriv (mul_comm _ _)

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem hasDerivAt_ev (c : ℤ → Fin 2 ⊕ Y → ℂ) (t : ℝ) :
    HasDerivAt (D.ev c) (∑ m ∈ hr, (I * (m : ℂ) * (D.ν : ℂ) * D.eh m t) • c m) t := by
  have h := HasDerivAt.sum (u := hr) (A := fun m t => D.eh m t • c m)
    (A' := fun m => (I * (m : ℂ) * (D.ν : ℂ) * D.eh m t) • c m)
    (fun m _ => (D.hasDerivAt_eh m t).smul_const (c m))
  convert h using 1
  funext t'; simp [ev]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem ev_add (c c' : ℤ → Fin 2 ⊕ Y → ℂ) (t : ℝ) :
    D.ev (c + c') t = D.ev c t + D.ev c' t := by
  simp [ev, smul_add, Finset.sum_add_distrib]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem ev_sub (c c' : ℤ → Fin 2 ⊕ Y → ℂ) (t : ℝ) :
    D.ev (c - c') t = D.ev c t - D.ev c' t := by
  simp [ev, smul_sub, Finset.sum_sub_distrib]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem ev_smul (z : ℂ) (c : ℤ → Fin 2 ⊕ Y → ℂ) (t : ℝ) :
    D.ev (z • c) t = z • D.ev c t := by
  simp [ev, Finset.smul_sum, smul_comm z]

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem ev_mulVec (M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (c : ℤ → Fin 2 ⊕ Y → ℂ) (t : ℝ) : D.ev (fun m => M *ᵥ c m) t = M *ᵥ D.ev c t := by
  simp [ev, Matrix.mulVec_sum, Matrix.mulVec_smul]

omit [DecidableEq Y] in
/-- **Reindexing the modulation.** For coefficients supported in `|m| ≤ 7`, the harmonic sum of
`lin c` is the modulated part applied to the harmonic sum of `c`. -/
@[tmio T, powerlib_foundation] theorem ev_lin (c : ℤ → Fin 2 ⊕ Y → ℂ)
    (hc : ∀ m, c m ≠ 0 → -7 ≤ m ∧ m ≤ 7) (t : ℝ) :
    D.ev (D.lin c) t = D.modC t *ᵥ D.ev c t := by
  have hp : ∑ m ∈ hr, D.eh m t • (D.Ap *ᵥ c (m - 2)) =
      ∑ m ∈ hr, D.eh (m + 2) t • (D.Ap *ᵥ c m) := by
    have := sum_hr_shift (fun m => D.eh (m + 2) t • (D.Ap *ᵥ c m)) (-2) (fun m hm => by
      have hcm : c m ≠ 0 := fun h => hm (by simp [h])
      obtain ⟨h1, h2⟩ := hc m hcm
      simp only [hr, Finset.mem_Icc]; omega)
    simpa [sub_eq_add_neg] using this
  have hm : ∑ m ∈ hr, D.eh m t • (D.Am *ᵥ c (m + 2)) =
      ∑ m ∈ hr, D.eh (m - 2) t • (D.Am *ᵥ c m) := by
    have := sum_hr_shift (fun m => D.eh (m - 2) t • (D.Am *ᵥ c m)) 2 (fun m hm => by
      have hcm : c m ≠ 0 := fun h => hm (by simp [h])
      obtain ⟨h1, h2⟩ := hc m hcm
      simp only [hr, Finset.mem_Icc]; omega)
    simpa using this
  simp only [ev, lin, smul_add, Finset.sum_add_distrib, hp, hm, modC, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_sum, Matrix.mulVec_smul, smul_smul]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [D.eh_add, mul_comm]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [sub_eq_add_neg, D.eh_add, mul_comm]

omit [Fintype Y] [DecidableEq Y] in
/-- **Conjugation of a harmonic sum**: `cj (∑ e^{jmνt} c_m) = ∑ e^{jmνt} cj(c_{−m})`. -/
@[tmio T, powerlib_foundation] theorem ev_cj (c : ℤ → Fin 2 ⊕ Y → ℂ) (t : ℝ) :
    D.ev (fun m => cj (c (-m))) t = cj (D.ev c t) := by
  rw [ev, ev, cj_sum]
  simp only [cj_smul, D.star_eh]
  exact (sum_hr_neg (fun m => D.eh m t • cj (c (-m)))).symm.trans (by simp)

omit [DecidableEq Y] in
/-- **The derivative of a harmonic sum** whose coefficients solve `(jmν − Λ) c_m = r_m`:
`d/dt ∑ e^{jmνt} c_m = Λ ∑ e^{jmνt} c_m + ∑ e^{jmνt} r_m`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_ev_of_coeff {c r : ℤ → Fin 2 ⊕ Y → ℂ}
    (h : ∀ m : ℤ, (I * (m : ℂ) * (D.ν : ℂ)) • c m - D.Λ *ᵥ c m = r m) (t : ℝ) :
    HasDerivAt (D.ev c) (D.Λ *ᵥ D.ev c t + D.ev r t) t := by
  convert D.hasDerivAt_ev c t using 1
  rw [← D.ev_mulVec, ← D.ev_add, ev]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Pi.add_apply]
  rw [← h m, add_sub_cancel, smul_smul, mul_comm]

end HData


/-! ## The approximate Floquet solution in modal coordinates -/

namespace HData

variable (D : HData Y)

omit [Fintype Y] in
@[tmio T, powerlib_foundation] private theorem c0_supp (m : ℤ)
    (h : (c0 m : Fin 2 ⊕ Y → ℂ) ≠ 0) : -7 ≤ m ∧ m ≤ 7 := by
  by_contra hm; exact h (c0_ne (by omega))

@[tmio T, powerlib_foundation] private theorem c1_supp (m : ℤ) (h : D.c1 m ≠ 0) :
    -7 ≤ m ∧ m ≤ 7 := by
  by_contra hm; exact h (D.c1_eq_zero ⟨by omega, by omega, by omega⟩)

@[tmio T, powerlib_foundation] private theorem c2_supp (m : ℤ) (h : D.c2 m ≠ 0) :
    -7 ≤ m ∧ m ≤ 7 := by
  by_contra hm; exact h (D.c2_eq_zero ⟨by omega, by omega, by omega, by omega, by omega⟩)

@[tmio T, powerlib_foundation] private theorem rhs1_eq :
    D.rhs1 = D.lin c0 - D.a1 • c0 - D.b1 • fun m => cj (c0 (-m)) := rfl

@[tmio T, powerlib_foundation] private theorem rhs2_eq :
    D.rhs2 = D.lin D.c1 - D.a1 • D.c1 - D.a2 • c0 - D.b1 • (fun m => cj (D.c1 (-m))) -
      D.b2 • fun m => cj (c0 (-m)) := rfl

@[tmio T, powerlib_foundation] private theorem rhs3_eq :
    D.rhs3 = D.lin D.c2 - D.a1 • D.c2 - D.a2 • D.c1 - D.a3 • c0 -
      D.b1 • (fun m => cj (D.c2 (-m))) - D.b2 • (fun m => cj (D.c1 (-m))) -
      D.b3 • fun m => cj (c0 (-m)) := rfl

variable {D}

/-- **The order-by-order equations of the approximate Floquet solution** in modal coordinates,
`Z_k = ∑ e^{jmνt} c_k(m)`: `Z₀' = ΛZ₀`, `Z₁' = ΛZ₁ + C(t)Z₀ − a₁Z₀ − b₁Z̄₀`,
`Z₂' = ΛZ₂ + C(t)Z₁ − a₁Z₁ − a₂Z₀ − b₁Z̄₁ − b₂Z̄₀`,
`Z₃' = ΛZ₃ + C(t)Z₂ − a₁Z₂ − a₂Z₁ − a₃Z₀ − b₁Z̄₂ − b₂Z̄₁ − b₃Z̄₀` (`C(t) = modC t`,
`Z̄ = cj Z`). -/
@[tmio T, powerlib_foundation] theorem ode_orders (hν : D.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      D.As.map (algebraMap ℝ ℂ)).det) (t : ℝ) :
    HasDerivAt (D.ev c0) (D.Λ *ᵥ D.ev c0 t) t ∧
    HasDerivAt (D.ev D.c1) (D.Λ *ᵥ D.ev D.c1 t + (D.modC t *ᵥ D.ev c0 t - D.a1 • D.ev c0 t -
      D.b1 • cj (D.ev c0 t))) t ∧
    HasDerivAt (D.ev D.c2) (D.Λ *ᵥ D.ev D.c2 t + (D.modC t *ᵥ D.ev D.c1 t - D.a1 • D.ev D.c1 t -
      D.a2 • D.ev c0 t - D.b1 • cj (D.ev D.c1 t) - D.b2 • cj (D.ev c0 t))) t ∧
    HasDerivAt (D.ev D.c3) (D.Λ *ᵥ D.ev D.c3 t + (D.modC t *ᵥ D.ev D.c2 t - D.a1 • D.ev D.c2 t -
      D.a2 • D.ev D.c1 t - D.a3 • D.ev c0 t - D.b1 • cj (D.ev D.c2 t) - D.b2 • cj (D.ev D.c1 t) -
      D.b3 • cj (D.ev c0 t))) t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := D.hasDerivAt_ev_of_coeff (r := 0) (fun m => coeff0 m) t
    have e : D.ev 0 t = 0 := by simp [ev]
    rwa [e, add_zero] at h
  · have h := D.hasDerivAt_ev_of_coeff (coeff1 hν hres) t
    rwa [D.rhs1_eq, D.ev_sub, D.ev_sub, D.ev_smul, D.ev_smul, D.ev_lin _ c0_supp, D.ev_cj] at h
  · have h := D.hasDerivAt_ev_of_coeff (coeff2 hν hres) t
    rwa [D.rhs2_eq, D.ev_sub, D.ev_sub, D.ev_sub, D.ev_sub, D.ev_smul, D.ev_smul, D.ev_smul,
      D.ev_smul, D.ev_lin _ D.c1_supp, D.ev_cj, D.ev_cj] at h
  · have h := D.hasDerivAt_ev_of_coeff (coeff3 hν hres) t
    rwa [D.rhs3_eq, D.ev_sub, D.ev_sub, D.ev_sub, D.ev_sub, D.ev_sub, D.ev_sub, D.ev_smul,
      D.ev_smul, D.ev_smul, D.ev_smul, D.ev_smul, D.ev_smul, D.ev_lin _ D.c2_supp, D.ev_cj,
      D.ev_cj, D.ev_cj] at h

variable (D)

/-- The approximate Floquet solution `Z = Z₀ + εZ₁ + ε²Z₂ + ε³Z₃` in modal coordinates. -/
def zeta (ε t : ℝ) : Fin 2 ⊕ Y → ℂ :=
  D.ev c0 t + (ε : ℂ) • D.ev D.c1 t + (ε : ℂ) ^ 2 • D.ev D.c2 t + (ε : ℂ) ^ 3 • D.ev D.c3 t

/-- The exponent coefficient `a(ε) = εa₁ + ε²a₂ + ε³a₃`. -/
def aE (ε : ℝ) : ℂ := (ε : ℂ) * D.a1 + (ε : ℂ) ^ 2 * D.a2 + (ε : ℂ) ^ 3 * D.a3

/-- The conjugate coefficient `b(ε) = εb₁ + ε²b₂ + ε³b₃`. -/
def bE (ε : ℝ) : ℂ := (ε : ℂ) * D.b1 + (ε : ℂ) ^ 2 * D.b2 + (ε : ℂ) ^ 3 * D.b3

/-- The derivative of `zeta`. -/
def zeta' (ε t : ℝ) : Fin 2 ⊕ Y → ℂ :=
  D.Λ *ᵥ D.ev c0 t + (ε : ℂ) • (D.Λ *ᵥ D.ev D.c1 t + (D.modC t *ᵥ D.ev c0 t -
      D.a1 • D.ev c0 t - D.b1 • cj (D.ev c0 t))) +
    (ε : ℂ) ^ 2 • (D.Λ *ᵥ D.ev D.c2 t + (D.modC t *ᵥ D.ev D.c1 t - D.a1 • D.ev D.c1 t -
      D.a2 • D.ev c0 t - D.b1 • cj (D.ev D.c1 t) - D.b2 • cj (D.ev c0 t))) +
    (ε : ℂ) ^ 3 • (D.Λ *ᵥ D.ev D.c3 t + (D.modC t *ᵥ D.ev D.c2 t - D.a1 • D.ev D.c2 t -
      D.a2 • D.ev D.c1 t - D.a3 • D.ev c0 t - D.b1 • cj (D.ev D.c2 t) - D.b2 • cj (D.ev D.c1 t) -
      D.b3 • cj (D.ev c0 t)))

variable {D}

@[tmio T, powerlib_foundation] theorem hasDerivAt_zeta (hν : D.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      D.As.map (algebraMap ℝ ℂ)).det) (ε t : ℝ) :
    HasDerivAt (D.zeta ε) (D.zeta' ε t) t := by
  obtain ⟨h0, h1, h2, h3⟩ := ode_orders hν hres t
  exact ((h0.add (h1.const_smul (ε : ℂ))).add (h2.const_smul ((ε : ℂ) ^ 2))).add
    (h3.const_smul ((ε : ℂ) ^ 3))

variable (D)

/-- **The residual of the approximate Floquet solution is of fourth order**:
`Z' − (Λ + εC(t))Z + a(ε)Z + b(ε)Z̄ = ε⁴ ρ₄ + ε⁵ ρ₅ + ε⁶ ρ₆` with
`ρ₄ = −C(t)Z₃ + a₁Z₃ + b₁Z̄₃ + a₂Z₂ + b₂Z̄₂ + a₃Z₁ + b₃Z̄₁`, `ρ₅ = a₂Z₃ + b₂Z̄₃ + a₃Z₂ + b₃Z̄₂`,
`ρ₆ = a₃Z₃ + b₃Z̄₃`. -/
@[tmio T, powerlib_foundation] theorem residual_eq (ε t : ℝ) :
    D.zeta' ε t - (D.Λ + (ε : ℂ) • D.modC t) *ᵥ D.zeta ε t + D.aE ε • D.zeta ε t +
        D.bE ε • cj (D.zeta ε t) =
      (ε : ℂ) ^ 4 • (-(D.modC t *ᵥ D.ev D.c3 t) + D.a1 • D.ev D.c3 t + D.b1 • cj (D.ev D.c3 t) +
          D.a2 • D.ev D.c2 t + D.b2 • cj (D.ev D.c2 t) + D.a3 • D.ev D.c1 t +
          D.b3 • cj (D.ev D.c1 t)) +
        (ε : ℂ) ^ 5 • (D.a2 • D.ev D.c3 t + D.b2 • cj (D.ev D.c3 t) + D.a3 • D.ev D.c2 t +
          D.b3 • cj (D.ev D.c2 t)) +
        (ε : ℂ) ^ 6 • (D.a3 • D.ev D.c3 t + D.b3 • cj (D.ev D.c3 t)) := by
  simp only [zeta', zeta, aE, bE, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.smul_mulVec,
    Matrix.mulVec_smul, cj_add, cj_ofReal_smul, cj_ofReal_pow_smul]
  module

end HData


/-! ### The fourth-order bound of the residual -/

omit [DecidableEq Y] in
/-- `‖cj v‖ ≤ ‖v‖` (sup norm). -/
@[tmio T, powerlib_foundation] theorem norm_cj_le (v : Fin 2 ⊕ Y → ℂ) :
    ‖cj v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
  rw [cj, norm_star]
  exact norm_le_pi_norm v _

omit [DecidableEq Y] in
/-- `‖εⁿ v‖ ≤ ‖v‖` for `0 ≤ ε ≤ 1`. -/
@[tmio T, powerlib_foundation] theorem norm_ofReal_pow_smul_le {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (n : ℕ) (v : Fin 2 ⊕ Y → ℂ) : ‖(ε : ℂ) ^ n • v‖ ≤ ‖v‖ := by
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hε hε1)

namespace HData

variable (D : HData Y)

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem norm_eh (m : ℤ) (t : ℝ) : ‖D.eh m t‖ = 1 := by
  rw [eh, show I * (m : ℂ) * (D.ν : ℂ) * (t : ℂ) = ((m * D.ν * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

@[tmio T, powerlib_foundation] theorem norm_ev_le (c : ℤ → Fin 2 ⊕ Y → ℂ) (t : ℝ) :
    ‖D.ev c t‖ ≤ ∑ m ∈ hr, ‖c m‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_smul, D.norm_eh, one_mul]

@[tmio T, powerlib_foundation] theorem norm_modC_le (t : ℝ) :
    ‖D.modC t‖ ≤ ‖D.C‖ + ‖D.Ap‖ + ‖D.Am‖ := by
  refine norm_add₃_le.trans ?_
  rw [norm_smul, norm_smul, D.norm_eh, D.norm_eh, one_mul, one_mul]

/-- The constant of the fourth-order residual bound. -/
def resConst : ℝ :=
  (‖D.C‖ + ‖D.Ap‖ + ‖D.Am‖ + 3 * (‖D.a1‖ + ‖D.a2‖ + ‖D.a3‖ + ‖D.b1‖ + ‖D.b2‖ + ‖D.b3‖)) *
    ((∑ m ∈ hr, ‖D.c1 m‖) + (∑ m ∈ hr, ‖D.c2 m‖) + ∑ m ∈ hr, ‖D.c3 m‖)

@[tmio T, powerlib_foundation] theorem resConst_nonneg : 0 ≤ D.resConst := by
  unfold resConst
  have h1 : 0 ≤ ∑ m ∈ hr, ‖D.c1 m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : 0 ≤ ∑ m ∈ hr, ‖D.c2 m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h3 : 0 ≤ ∑ m ∈ hr, ‖D.c3 m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  positivity

/-- **The residual bound**: `‖Z' − (Λ + εC(t))Z + a(ε)Z + b(ε)Z̄‖ ≤ resConst · ε⁴` for
`0 ≤ ε ≤ 1` and all `t`. -/
@[tmio T, powerlib_foundation] theorem norm_residual_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (t : ℝ) :
    ‖D.zeta' ε t - (D.Λ + (ε : ℂ) • D.modC t) *ᵥ D.zeta ε t + D.aE ε • D.zeta ε t +
        D.bE ε • cj (D.zeta ε t)‖ ≤ D.resConst * ε ^ 4 := by
  rw [D.residual_eq]
  have hz1 := D.norm_ev_le D.c1 t
  have hz2 := D.norm_ev_le D.c2 t
  have hz3 := D.norm_ev_le D.c3 t
  have hM := D.norm_modC_le t
  have hN1 : 0 ≤ ∑ m ∈ hr, ‖D.c1 m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hN2 : 0 ≤ ∑ m ∈ hr, ‖D.c2 m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hN3 : 0 ≤ ∑ m ∈ hr, ‖D.c3 m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hL0 : 0 ≤ ‖D.C‖ + ‖D.Ap‖ + ‖D.Am‖ := by positivity
  rw [show D.resConst = (‖D.C‖ + ‖D.Ap‖ + ‖D.Am‖ + 3 * (‖D.a1‖ + ‖D.a2‖ + ‖D.a3‖ + ‖D.b1‖ +
    ‖D.b2‖ + ‖D.b3‖)) * ((∑ m ∈ hr, ‖D.c1 m‖) + (∑ m ∈ hr, ‖D.c2 m‖) + ∑ m ∈ hr, ‖D.c3 m‖)
    from rfl]
  generalize (∑ m ∈ hr, ‖D.c1 m‖) = N1 at hz1 hN1 ⊢
  generalize (∑ m ∈ hr, ‖D.c2 m‖) = N2 at hz2 hN2 ⊢
  generalize (∑ m ∈ hr, ‖D.c3 m‖) = N3 at hz3 hN3 ⊢
  generalize D.ev D.c1 t = Z1 at hz1 ⊢
  generalize D.ev D.c2 t = Z2 at hz2 ⊢
  generalize D.ev D.c3 t = Z3 at hz3 ⊢
  generalize D.modC t = M at hM ⊢
  generalize ‖D.C‖ + ‖D.Ap‖ + ‖D.Am‖ = L at hM hL0 ⊢
  generalize D.a1 = a1
  generalize D.a2 = a2
  generalize D.a3 = a3
  generalize D.b1 = b1
  generalize D.b2 = b2
  generalize D.b3 = b3
  set S := N1 + N2 + N3 with hSdef
  have hS1 : N1 ≤ S := by rw [hSdef]; linarith
  have hS2 : N2 ≤ S := by rw [hSdef]; linarith
  have hS3 : N3 ≤ S := by rw [hSdef]; linarith
  have hw1 : ‖cj Z1‖ ≤ N1 := (norm_cj_le _).trans hz1
  have hw2 : ‖cj Z2‖ ≤ N2 := (norm_cj_le _).trans hz2
  have hw3 : ‖cj Z3‖ ≤ N3 := (norm_cj_le _).trans hz3
  have hsm : ∀ (z : ℂ) (v : Fin 2 ⊕ Y → ℂ) (N : ℝ), ‖v‖ ≤ N → N ≤ S → ‖z • v‖ ≤ ‖z‖ * S :=
    fun z v N h hN => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h.trans hN) (norm_nonneg _)
  have hL' : ‖M *ᵥ Z3‖ ≤ L * S :=
    (linfty_opNorm_mulVec _ _).trans (mul_le_mul hM (hz3.trans hS3) (norm_nonneg _) hL0)
  have ha1 := hsm a1 _ _ hz3 hS3
  have hb1 := hsm b1 _ _ hw3 hS3
  have ha2 := hsm a2 _ _ hz2 hS2
  have hb2 := hsm b2 _ _ hw2 hS2
  have ha3 := hsm a3 _ _ hz1 hS1
  have hb3 := hsm b3 _ _ hw1 hS1
  have ha2' := hsm a2 _ _ hz3 hS3
  have hb2' := hsm b2 _ _ hw3 hS3
  have ha3' := hsm a3 _ _ hz2 hS2
  have hb3' := hsm b3 _ _ hw2 hS2
  have ha3'' := hsm a3 _ _ hz3 hS3
  have hb3'' := hsm b3 _ _ hw3 hS3
  have h4 : ‖-(M *ᵥ Z3) + a1 • Z3 + b1 • cj Z3 + a2 • Z2 + b2 • cj Z2 + a3 • Z1 + b3 • cj Z1‖ ≤
      (L + ‖a1‖ + ‖b1‖ + ‖a2‖ + ‖b2‖ + ‖a3‖ + ‖b3‖) * S := by
    have e := norm_add_le (-(M *ᵥ Z3) + a1 • Z3 + b1 • cj Z3 + a2 • Z2 + b2 • cj Z2 + a3 • Z1)
      (b3 • cj Z1)
    have e1 := norm_add_le (-(M *ᵥ Z3) + a1 • Z3 + b1 • cj Z3 + a2 • Z2 + b2 • cj Z2) (a3 • Z1)
    have e2 := norm_add_le (-(M *ᵥ Z3) + a1 • Z3 + b1 • cj Z3 + a2 • Z2) (b2 • cj Z2)
    have e3 := norm_add_le (-(M *ᵥ Z3) + a1 • Z3 + b1 • cj Z3) (a2 • Z2)
    have e4 := norm_add_le (-(M *ᵥ Z3) + a1 • Z3) (b1 • cj Z3)
    have e5 := norm_add_le (-(M *ᵥ Z3)) (a1 • Z3)
    rw [norm_neg] at e5
    linarith
  have h5 : ‖a2 • Z3 + b2 • cj Z3 + a3 • Z2 + b3 • cj Z2‖ ≤
      (‖a2‖ + ‖b2‖ + ‖a3‖ + ‖b3‖) * S := by
    have e := norm_add_le (a2 • Z3 + b2 • cj Z3 + a3 • Z2) (b3 • cj Z2)
    have e1 := norm_add_le (a2 • Z3 + b2 • cj Z3) (a3 • Z2)
    have e2 := norm_add_le (a2 • Z3) (b2 • cj Z3)
    linarith
  have h6 : ‖a3 • Z3 + b3 • cj Z3‖ ≤ (‖a3‖ + ‖b3‖) * S := by
    have e := norm_add_le (a3 • Z3) (b3 • cj Z3)
    linarith
  refine norm_add₃_le.trans ?_
  rw [norm_smul, norm_smul, norm_smul, norm_pow, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hε]
  have e5 : ε ^ 5 ≤ ε ^ 4 := pow_le_pow_of_le_one hε hε1 (by norm_num)
  have e6 : ε ^ 6 ≤ ε ^ 4 := pow_le_pow_of_le_one hε hε1 (by norm_num)
  have hS0 : 0 ≤ S := by positivity
  have t4 := mul_le_mul_of_nonneg_left h4 (pow_nonneg hε 4)
  have t5 := mul_le_mul e5 h5 (norm_nonneg _) (pow_nonneg hε 4)
  have t6 := mul_le_mul e6 h6 (norm_nonneg _) (pow_nonneg hε 4)
  have p1 : 0 ≤ ε ^ 4 * ((‖a1‖ + ‖b1‖) * S) := by positivity
  have p2 : 0 ≤ ε ^ 4 * ((‖a1‖ + ‖b1‖ + ‖a2‖ + ‖b2‖) * S) := by positivity
  have p3 : 0 ≤ ε ^ 4 * ((‖a3‖ + ‖b3‖) * S) := by positivity
  have p4 : 0 ≤ ε ^ 4 * ((‖a2‖ + ‖b2‖) * S) := by positivity
  nlinarith

end HData


/-! ## Real coordinates: the core and its approximate critical subbundle -/

/-- The complex modal basis `(r, r̄, e_y)`, `r = (1, −j)`. -/
def modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ := fromBlocks !![1, 1; -I, I] 0 0 1

/-- Its inverse: the rows `u = (1, j)/2`, `ū`, `e_yᵀ`. -/
def modU : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ := fromBlocks !![1 / 2, I / 2; 1 / 2, -(I / 2)] 0 0 1

@[tmio T, powerlib_foundation] theorem modU_mul_modV :
    (modU : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) * modV = 1 := by
  have h : !![(1 / 2 : ℂ), I / 2; 1 / 2, -(I / 2)] * !![1, 1; -I, I] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  rw [modU, modV, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, h]
  exact Matrix.fromBlocks_one

@[tmio T, powerlib_foundation] theorem modV_mul_modU :
    (modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) * modU = 1 := by
  have h : !![(1 : ℂ), 1; -I, I] * !![1 / 2, I / 2; 1 / 2, -(I / 2)] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  rw [modU, modV, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, h]
  exact Matrix.fromBlocks_one

/-- `modV (cj w) = conj (modV w)`: `cj` is complex conjugation in modal coordinates. -/
@[tmio T, powerlib_foundation] theorem modV_cj (w : Fin 2 ⊕ Y → ℂ) :
    modV *ᵥ cj w = star (modV *ᵥ w) := by
  funext i
  rcases i with k | y
  · fin_cases k <;> simp [modV, cj, fromBlocks_mulVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring
  · simp [modV, cj, fromBlocks_mulVec]

/-- The modal form of a matrix product is bounded by the product of the norms:
`‖modU (Q' M P') modV‖ ≤ ‖modU‖ (‖Q'‖ ‖M‖ ‖P'‖) ‖modV‖`. -/
@[tmio T, powerlib_foundation] theorem norm_modal_le {X : Type*} [Fintype X]
    (Q' : Matrix (Fin 2 ⊕ Y) X ℂ) (M : Matrix X X ℂ) (P' : Matrix X (Fin 2 ⊕ Y) ℂ) :
    ‖(modU * (Q' * M * P') * modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ ≤
      ‖(modU : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ * (‖Q'‖ * ‖M‖ * ‖P'‖) *
        ‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ :=
  (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
    ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
      ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
        (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _)))
    (norm_nonneg _))

/-- The real `n × 2` matrix `Z` with `Z (1, −j)ᵀ = v`: columns `Re v`, `−Im v`. -/
def realify (v : Fin 2 ⊕ Y → ℂ) : Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ :=
  Matrix.of fun i j => ![(v i).re, -(v i).im] j

/-- The real `2 × 2` matrix `G` with `G r = a r + b r̄`, `r = (1, −j)`. -/
def realify2 (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(a + b).re, -(a + b).im; (a - b).im, (a - b).re]

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem realify_add (v w : Fin 2 ⊕ Y → ℂ) :
    realify (v + w) = realify v + realify w := by
  ext i j; fin_cases j <;> simp [realify] <;> ring

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem realify_sub (v w : Fin 2 ⊕ Y → ℂ) :
    realify (v - w) = realify v - realify w := by
  ext i j; fin_cases j <;> simp [realify] <;> ring

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem realify_mulVec (M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (v : Fin 2 ⊕ Y → ℂ) : realify (M.map (algebraMap ℝ ℂ) *ᵥ v) = M * realify v := by
  ext i j
  fin_cases j <;> simp [realify, Matrix.mulVec, dotProduct, Matrix.mul_apply, Complex.re_sum,
    Complex.im_sum, Finset.sum_neg_distrib]

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem realify_conj (a b : ℂ) (v : Fin 2 ⊕ Y → ℂ) :
    realify (a • v + b • star v) = realify v * realify2 a b := by
  ext i j
  fin_cases j <;> simp [realify, realify2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem norm_realify_le (v : Fin 2 ⊕ Y → ℂ) :
    ‖realify v‖ ≤ 2 * ‖v‖ := by
  refine BlockAveraging.opNorm_le_of_mulVec (by positivity) fun x => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have e : (realify v *ᵥ x) i = (v i).re * x 0 - (v i).im * x 1 := by
    simp [realify, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [e, Real.norm_eq_abs]
  have hv : ‖v i‖ ≤ ‖v‖ := norm_le_pi_norm v i
  have hx0 : |x 0| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x 0
  have hx1 : |x 1| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x 1
  have hr : |(v i).re| ≤ ‖v‖ := (Complex.abs_re_le_norm _).trans hv
  have hi : |(v i).im| ≤ ‖v‖ := (Complex.abs_im_le_norm _).trans hv
  calc |(v i).re * x 0 - (v i).im * x 1| ≤ |(v i).re| * |x 0| + |(v i).im| * |x 1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ ‖v‖ * ‖x‖ + ‖v‖ * ‖x‖ := by gcongr
    _ = 2 * ‖v‖ * ‖x‖ := by ring

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem det_realify2 (a b : ℂ) :
    (realify2 a b).det = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  rw [realify2, Matrix.det_fin_two_of, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply]
  simp; ring

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem trace_realify2 (a b : ℂ) :
    (realify2 a b).trace = 2 * a.re := by
  simp [realify2, Matrix.trace, Fin.sum_univ_two]; ring

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem mixedDet_realify2 (a b a' b' : ℂ) :
    mixedDet (realify2 a b) (realify2 a' b') =
      2 * (a.re * a'.re + a.im * a'.im) - 2 * (b.re * b'.re + b.im * b'.im) := by
  simp [mixedDet, realify2]; ring


/-- **The harmonic data of a core** `BlockAveraging.fullN 0 0 ω A_s A₁ B 0 ε`: `ν = ω/2`, the modal
matrices `C = U B V`, `A₊ = U (A₁/2) V`, `A₋ = U (Ā₁/2) V` (`U = modU`, `V = modV`). -/
def coreData (ω : ℝ) (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) : HData Y :=
  ⟨ω / 2, As, modU * B.map (algebraMap ℝ ℂ) * modV, modU * ((1 / 2 : ℂ) • A) * modV,
    modU * ((1 / 2 : ℂ) • A.map star) * modV⟩

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem re_cos_sin (a : ℂ) (x : ℝ) :
    (((a.re * Real.cos x - a.im * Real.sin x : ℝ)) : ℂ) =
      1 / 2 * (Complex.exp ((x : ℂ) * I) * a + Complex.exp (-((x : ℂ) * I)) * star a) := by
  have h1 : Complex.exp ((x : ℂ) * I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-((x : ℂ) * I)) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * I := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, h2]
  apply Complex.ext <;> simp <;> ring

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem modN_map (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (ω t : ℝ) :
    (TwoToOne.modReal A ω t).map (algebraMap ℝ ℂ) =
      (1 / 2 : ℂ) • (Complex.exp (I * ((2 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ) * (t : ℂ)) • A +
        Complex.exp (I * ((-2 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ) * (t : ℂ)) • A.map star) := by
  have e1 : I * ((2 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * I := by
    push_cast; ring
  have e2 : I * ((-2 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ) * (t : ℂ) = -(((ω * t : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [e1, e2]
  ext i j
  simp only [Matrix.map_apply, TwoToOne.modReal, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  exact re_cos_sin (A i j) (ω * t)

@[tmio T, powerlib_foundation] private theorem modal_base (ω : ℝ) (As : Matrix Y Y ℝ) :
    modU * (fromBlocks (complexSymm 0 (ω / 2)) 0 0 As).map (algebraMap ℝ ℂ) * modV =
      (coreData ω As 0 0).Λ := by
  have hb : (complexSymm 0 (ω / 2)).map (algebraMap ℝ ℂ) =
      !![0, -((ω / 2 : ℝ) : ℂ); ((ω / 2 : ℝ) : ℂ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [complexSymm]
  have h : !![(1 / 2 : ℂ), I / 2; 1 / 2, -(I / 2)] *
      !![0, -((ω / 2 : ℝ) : ℂ); ((ω / 2 : ℝ) : ℂ), 0] * !![1, 1; -I, I] =
      !![I * ((ω / 2 : ℝ) : ℂ), 0; 0, -(I * ((ω / 2 : ℝ) : ℂ))] := by
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [fromBlocks_map, modU, modV, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
    Matrix.map_zero _ (map_zero _), hb, h]
  rfl

/-- **The core in modal coordinates**: `U fullN(ε, t) V = Λ + ε C(t)`. -/
@[tmio T, powerlib_foundation] theorem fullB_modal (ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (ε t : ℝ) :
    modU * (BlockAveraging.fullN 0 0 ω As A B 0 ε t).map (algebraMap ℝ ℂ) * modV =
      (coreData ω As A B).Λ + (ε : ℂ) • (coreData ω As A B).modC t := by
  have hmap : (BlockAveraging.fullN 0 0 ω As A B 0 ε t).map (algebraMap ℝ ℂ) =
      (fromBlocks (complexSymm 0 (ω / 2)) 0 0 As).map (algebraMap ℝ ℂ) +
        (ε : ℂ) • ((TwoToOne.modReal A ω t).map (algebraMap ℝ ℂ) +
          B.map (algebraMap ℝ ℂ)) := by
    ext i j
    simp only [BlockAveraging.fullN, mul_zero, sub_zero, neg_zero, Pi.zero_apply, smul_zero,
      add_zero, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.coe_algebraMap]
    push_cast
    ring
  have hΛ : (coreData ω As A B).Λ = (coreData ω As 0 0).Λ := rfl
  rw [hmap, Matrix.mul_add, Matrix.add_mul, modal_base, hΛ, Matrix.mul_smul, Matrix.smul_mul,
    modN_map]
  congr 1
  congr 1
  simp only [HData.modC, coreData, HData.eh, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_add, smul_smul]
  abel_nf
  module


/-! ## Variation of constants for a matrix of solutions -/

/-- **An approximate solution stays close to the transition matrix.** If `Z' = 𝒜(t) Z + ρ(t)` with
`‖ρ(t)‖ ≤ δ` on `[0, T]` (`Z` differentiable on `ℝ`, `Z'` continuous, `‖𝒜(t)‖ ≤ L`), then
`‖Z(T) − Φ(T, 0) Z(0)‖ ≤ T ‖I‖ e^{LT} δ` (variation of constants,
`Dynamics.eq_variationOfConstants_of_hasDerivAt`, column by column). -/
@[tmio T, powerlib_foundation] theorem norm_sub_transition_le {n : Type*} [Fintype n]
    [DecidableEq n] {𝒜 : ℝ → Matrix n n ℝ} (hA : Continuous 𝒜) {L : ℝ} (hL : ∀ t, ‖𝒜 t‖ ≤ L)
    {Z Z' : ℝ → Matrix n (Fin 2) ℝ} (hZ : ∀ t, HasDerivAt Z (Z' t) t) (hZ' : Continuous Z')
    {T δ : ℝ} (hT : 0 ≤ T) (hδ : ∀ t ∈ Icc 0 T, ‖Z' t - 𝒜 t * Z t‖ ≤ δ) :
    ‖Z T - Periodic.transition 𝒜 T 0 * Z 0‖ ≤
      T * (‖(1 : Matrix n n ℝ)‖ * Real.exp (L * T)) * δ := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 ⟨le_rfl, hT⟩)
  have hZc : Continuous Z := continuous_iff_continuousAt.2 fun t => (hZ t).continuousAt
  refine BlockAveraging.opNorm_le_of_mulVec (by positivity) fun v => ?_
  set u : ℝ → n → ℝ := fun τ => (Z' τ - 𝒜 τ * Z τ) *ᵥ v with hu
  have huc : Continuous u := ((hZ'.sub (hA.matrix_mul hZc)).matrix_mulVec continuous_const)
  set Lv : Matrix n (Fin 2) ℝ →L[ℝ] (n → ℝ) :=
    LinearMap.toContinuousLinearMap ((Matrix.mulVecBilin ℝ ℝ).flip v) with hLv
  have hLv_apply : ∀ M' : Matrix n (Fin 2) ℝ, Lv M' = M' *ᵥ v := fun M' => rfl
  have hx : ∀ t, HasDerivAt (fun t => Z t *ᵥ v)
      (𝒜 t *ᵥ (Z t *ᵥ v) + (1 : Matrix n n ℝ) *ᵥ u t) t := by
    intro t
    have h := Lv.hasFDerivAt.comp_hasDerivAt t (hZ t)
    convert h using 1
    · funext q; exact (hLv_apply _).symm
    · show 𝒜 t *ᵥ (Z t *ᵥ v) + (1 : Matrix n n ℝ) *ᵥ u t = Z' t *ᵥ v
      rw [Matrix.one_mulVec, hu]
      simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
      abel
  have hvoc := Dynamics.eq_variationOfConstants_of_hasDerivAt hA continuous_const huc hx 0 T
  have e : (Z T - Periodic.transition 𝒜 T 0 * Z 0) *ᵥ v =
      ∫ τ in (0 : ℝ)..T,
        LinearSystems.stateTransitionMatrix 𝒜 T τ *ᵥ ((1 : Matrix n n ℝ) *ᵥ u τ) := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    rw [hvoc]
    simp only [Periodic.transition]
    abel
  rw [e]
  have hb : ∀ τ ∈ Set.uIoc (0 : ℝ) T,
      ‖LinearSystems.stateTransitionMatrix 𝒜 T τ *ᵥ ((1 : Matrix n n ℝ) *ᵥ u τ)‖ ≤
        ‖(1 : Matrix n n ℝ)‖ * Real.exp (L * T) * (δ * ‖v‖) := by
    intro τ hτ
    rw [Set.uIoc_of_le hT] at hτ
    rw [Matrix.one_mulVec]
    refine (linfty_opNorm_mulVec _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
    · have h := Periodic.norm_transition_le (A := 𝒜) hL hτ.2
      rw [Real.coe_toNNReal _ hL0] at h
      refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
      nlinarith [hτ.1]
    · exact (linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right (hδ τ ⟨hτ.1.le, hτ.2⟩) (norm_nonneg _))
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg hT] at this
  calc _ ≤ _ := this
    _ = T * (‖(1 : Matrix n n ℝ)‖ * Real.exp (L * T)) * δ * ‖v‖ := by ring


/-! ## The approximate critical subbundle of a core in real coordinates -/

section Core

variable (ω : ℝ) (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
  (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)

/-- The real `n × 2` approximate critical subbundle `X(ε, t) = realify (V Z(ε, t))`. -/
def subX (ε t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ :=
  realify (modV *ᵥ (coreData ω As A B).zeta ε t)

/-- Its derivative. -/
def subX' (ε t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ :=
  realify (modV *ᵥ (coreData ω As A B).zeta' ε t)

/-- The real `2 × 2` exponent matrix `G(ε) = realify2 (a(ε), b(ε))`. -/
def subG (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  realify2 ((coreData ω As A B).aE ε) ((coreData ω As A B).bE ε)

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem realify_ofReal_smul (c : ℝ)
    (v : Fin 2 ⊕ Y → ℂ) : realify ((c : ℂ) • v) = c • realify v := by
  ext i j; fin_cases j <;> simp [realify]

/-- The real-linear map `v ↦ realify (V v)`. -/
def realV : (Fin 2 ⊕ Y → ℂ) →L[ℝ] Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => realify (modV *ᵥ v)
      map_add' := fun v w => by rw [Matrix.mulVec_add, realify_add]
      map_smul' := fun c v => by
        rw [show c • v = (c : ℂ) • v from rfl, Matrix.mulVec_smul, realify_ofReal_smul]
        rfl }

@[tmio T, powerlib_foundation] theorem hasDerivAt_subX (hω : 0 < ω)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * ((ω / 2 : ℝ) : ℂ)) • (1 : Matrix Y Y ℂ) -
      As.map (algebraMap ℝ ℂ)).det) (ε t : ℝ) :
    HasDerivAt (subX ω As A B ε) (subX' ω As A B ε t) t := by
  have hν : (coreData ω As A B).ν ≠ 0 := by simp [coreData]; exact hω.ne'
  exact (realV.hasFDerivAt.comp_hasDerivAt t
    (HData.hasDerivAt_zeta (D := coreData ω As A B) hν hres ε t) :)

/-- **The real residual of the subbundle**:
`X' − fullN(ε, t) X + X G(ε) = realify (V (Z' − (Λ + εC(t))Z + a(ε)Z + b(ε)Z̄))`. -/
@[tmio T, powerlib_foundation] theorem subX_residual (ε t : ℝ) :
    subX' ω As A B ε t - BlockAveraging.fullN 0 0 ω As A B 0 ε t * subX ω As A B ε t +
        subX ω As A B ε t * subG ω As A B ε =
      realify (modV *ᵥ ((coreData ω As A B).zeta' ε t -
        ((coreData ω As A B).Λ + (ε : ℂ) • (coreData ω As A B).modC t) *ᵥ
          (coreData ω As A B).zeta ε t + (coreData ω As A B).aE ε • (coreData ω As A B).zeta ε t +
        (coreData ω As A B).bE ε • cj ((coreData ω As A B).zeta ε t))) := by
  set D := coreData ω As A B
  set F := BlockAveraging.fullN 0 0 ω As A B 0 ε t
  have hF : F.map (algebraMap ℝ ℂ) * modV = modV * (D.Λ + (ε : ℂ) • D.modC t) := by
    rw [← fullB_modal, ← Matrix.mul_assoc, ← Matrix.mul_assoc, modV_mul_modU, Matrix.one_mul]
  have h1 : F * subX ω As A B ε t =
      realify (modV *ᵥ ((D.Λ + (ε : ℂ) • D.modC t) *ᵥ D.zeta ε t)) := by
    rw [subX, ← realify_mulVec, Matrix.mulVec_mulVec, hF, ← Matrix.mulVec_mulVec]
  have h2 : subX ω As A B ε t * subG ω As A B ε =
      realify (modV *ᵥ (D.aE ε • D.zeta ε t + D.bE ε • cj (D.zeta ε t))) := by
    rw [subX, subG, ← realify_conj, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      modV_cj]
  rw [h1, h2, subX', ← realify_sub, ← realify_add]
  congr 1
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub]
  abel

end Core


/-! ## Antiperiodicity and bounds -/

namespace HData

variable (D : HData Y)

omit [Fintype Y] in
@[tmio T, powerlib_foundation] private theorem c0_odd (m : ℤ)
    (h : (c0 m : Fin 2 ⊕ Y → ℂ) ≠ 0) : Odd m := by
  by_contra hm; exact h (c0_ne (even_ne hm _ (by decide)))

@[tmio T, powerlib_foundation] private theorem c1_odd (m : ℤ) (h : D.c1 m ≠ 0) : Odd m := by
  by_contra hm
  exact h (D.c1_eq_zero ⟨even_ne hm _ (by decide), even_ne hm _ (by decide),
    even_ne hm _ (by decide)⟩)

@[tmio T, powerlib_foundation] private theorem c2_odd (m : ℤ) (h : D.c2 m ≠ 0) : Odd m := by
  by_contra hm
  exact h (D.c2_eq_zero ⟨even_ne hm _ (by decide), even_ne hm _ (by decide),
    even_ne hm _ (by decide), even_ne hm _ (by decide), even_ne hm _ (by decide)⟩)

@[tmio T, powerlib_foundation] private theorem c3_odd (m : ℤ) (h : D.c3 m ≠ 0) : Odd m := by
  by_contra hm
  exact h (D.c3_eq_zero ⟨even_ne hm _ (by decide), even_ne hm _ (by decide),
    even_ne hm _ (by decide), even_ne hm _ (by decide), even_ne hm _ (by decide),
    even_ne hm _ (by decide), even_ne hm _ (by decide)⟩)

omit [DecidableEq Y] in
/-- **Odd harmonics are antiperiodic**: `∑ e^{jmνt} c_m` changes sign over `T = π/ν`. -/
@[tmio T, powerlib_foundation] theorem ev_antiperiodic {c : ℤ → Fin 2 ⊕ Y → ℂ}
    (hc : ∀ m, c m ≠ 0 → Odd m) {T : ℝ} (hT : D.ν * T = Real.pi) :
    D.ev c T = -D.ev c 0 := by
  rw [ev, ev, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : c m = 0
  · simp [h]
  · have hm := hc m h
    have e0 : D.eh m 0 = 1 := by simp [eh]
    have eT : D.eh m T = -1 := by
      rw [eh, show I * (m : ℂ) * (D.ν : ℂ) * (T : ℂ) = (m : ℂ) * ((Real.pi : ℂ) * I) by
        rw [← hT]; push_cast; ring, Complex.exp_int_mul, Complex.exp_pi_mul_I, hm.neg_one_zpow]
    rw [e0, eT, neg_smul, one_smul]

@[tmio T, powerlib_foundation] theorem zeta_antiperiodic {T : ℝ} (hT : D.ν * T = Real.pi)
    (ε : ℝ) : D.zeta ε T = -D.zeta ε 0 := by
  rw [zeta, zeta, D.ev_antiperiodic c0_odd hT, D.ev_antiperiodic D.c1_odd hT,
    D.ev_antiperiodic D.c2_odd hT, D.ev_antiperiodic D.c3_odd hT]
  simp only [smul_neg]
  abel

@[tmio T, powerlib_foundation] theorem norm_zeta_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (t : ℝ) : ‖D.zeta ε t‖ ≤ (∑ m ∈ hr, ‖(c0 m : Fin 2 ⊕ Y → ℂ)‖) + (∑ m ∈ hr, ‖D.c1 m‖) +
      (∑ m ∈ hr, ‖D.c2 m‖) + ∑ m ∈ hr, ‖D.c3 m‖ := by
  rw [zeta]
  have h1 := (norm_ofReal_pow_smul_le hε hε1 1 (D.ev D.c1 t)).trans (D.norm_ev_le D.c1 t)
  rw [pow_one] at h1
  have h2 := (norm_ofReal_pow_smul_le hε hε1 2 (D.ev D.c2 t)).trans (D.norm_ev_le D.c2 t)
  have h3 := (norm_ofReal_pow_smul_le hε hε1 3 (D.ev D.c3 t)).trans (D.norm_ev_le D.c3 t)
  have h0 := D.norm_ev_le c0 t
  have e := norm_add_le (D.ev c0 t + (ε : ℂ) • D.ev D.c1 t + (ε : ℂ) ^ 2 • D.ev D.c2 t)
    ((ε : ℂ) ^ 3 • D.ev D.c3 t)
  have e' : ‖D.ev c0 t + (ε : ℂ) • D.ev D.c1 t + (ε : ℂ) ^ 2 • D.ev D.c2 t‖ ≤
      ‖D.ev c0 t‖ + ‖(ε : ℂ) • D.ev D.c1 t‖ + ‖(ε : ℂ) ^ 2 • D.ev D.c2 t‖ := norm_add₃_le
  linarith

/-- The bound of `‖a(ε)‖ + ‖b(ε)‖` per unit `ε`. -/
def abConst : ℝ := ‖D.a1‖ + ‖D.a2‖ + ‖D.a3‖ + ‖D.b1‖ + ‖D.b2‖ + ‖D.b3‖

@[tmio T, powerlib_foundation] private theorem norm_aE_bE_le {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) : ‖D.aE ε‖ + ‖D.bE ε‖ ≤ D.abConst * ε := by
  have h2 : ε ^ 2 ≤ ε := by nlinarith
  have h3 : ε ^ 3 ≤ ε := by nlinarith [pow_le_one₀ hε hε1 (n := 2)]
  have ha : ‖D.aE ε‖ ≤ ε * ‖D.a1‖ + ε ^ 2 * ‖D.a2‖ + ε ^ 3 * ‖D.a3‖ := by
    refine norm_add₃_le.trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε, le_refl]
  have hb : ‖D.bE ε‖ ≤ ε * ‖D.b1‖ + ε ^ 2 * ‖D.b2‖ + ε ^ 3 * ‖D.b3‖ := by
    refine norm_add₃_le.trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε, le_refl]
  have := mul_le_mul_of_nonneg_right h2 (norm_nonneg D.a2)
  have := mul_le_mul_of_nonneg_right h3 (norm_nonneg D.a3)
  have := mul_le_mul_of_nonneg_right h2 (norm_nonneg D.b2)
  have := mul_le_mul_of_nonneg_right h3 (norm_nonneg D.b3)
  rw [abConst]
  nlinarith

end HData

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem norm_realify2_le (a b : ℂ) :
    ‖realify2 a b‖ ≤ 2 * (‖a‖ + ‖b‖) := by
  refine BlockAveraging.opNorm_le_of_mulVec (by positivity) fun x => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hx0 : |x 0| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x 0
  have hx1 : |x 1| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x 1
  have hab : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
  have hab' : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le _ _
  have r1 := Complex.abs_re_le_norm (a + b)
  have r2 := Complex.abs_im_le_norm (a + b)
  have r3 := Complex.abs_re_le_norm (a - b)
  have r4 := Complex.abs_im_le_norm (a - b)
  have hxn : 0 ≤ ‖x‖ := norm_nonneg _
  fin_cases i
  · have e : (realify2 a b *ᵥ x) 0 = (a + b).re * x 0 - (a + b).im * x 1 := by
      simp [realify2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [show ((0 : Fin 2) : Fin 2) = 0 from rfl] at *
    simp only [Fin.zero_eta, Fin.isValue] at e ⊢
    rw [e, Real.norm_eq_abs]
    calc |(a + b).re * x 0 - (a + b).im * x 1| ≤ |(a + b).re| * |x 0| + |(a + b).im| * |x 1| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ (‖a‖ + ‖b‖) * ‖x‖ + (‖a‖ + ‖b‖) * ‖x‖ := by
          gcongr <;> linarith
      _ = 2 * (‖a‖ + ‖b‖) * ‖x‖ := by ring
  · have e : (realify2 a b *ᵥ x) 1 = (a - b).im * x 0 + (a - b).re * x 1 := by
      simp [realify2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Fin.mk_one, Fin.isValue] at e ⊢
    rw [e, Real.norm_eq_abs]
    calc |(a - b).im * x 0 + (a - b).re * x 1| ≤ |(a - b).im| * |x 0| + |(a - b).re| * |x 1| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (‖a‖ + ‖b‖) * ‖x‖ + (‖a‖ + ‖b‖) * ‖x‖ := by
          gcongr <;> linarith
      _ = 2 * (‖a‖ + ‖b‖) * ‖x‖ := by ring

@[tmio T, powerlib_foundation] theorem norm_modN_le (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (ω t : ℝ) : ‖TwoToOne.modReal A ω t‖ ≤ ‖A‖ := by
  rw [← LTI.norm_map_algebraMap, modN_map]
  have hs : ‖A.map star‖ = ‖A‖ := by
    simp only [linfty_opNorm_def, Matrix.map_apply, nnnorm_star]
  have e1 : ‖Complex.exp (I * ((2 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show I * ((2 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have e2 : ‖Complex.exp (I * ((-2 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show I * ((-2 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ) * (t : ℂ) = ((-(ω * t) : ℝ) : ℂ) * I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_smul, norm_smul, e1, e2, hs, one_mul]
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [this]
  linarith


/-! ## The cubic Taylor polynomial of the exponent and the one-period map of the subbundle -/

/-- The cubic Taylor polynomial `I + tG + t²G²/2 + t³G³/6` of `e^{tG}`. -/
def ypoly (G : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + t • G + (t ^ 2 / 2) • (G * G) + (t ^ 3 / 6) • (G * G * G)

/-- Its derivative `G + tG² + t²G³/2`. -/
def ypoly' (G : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  G + t • (G * G) + (t ^ 2 / 2) • (G * G * G)

@[tmio T, powerlib_foundation] theorem hasDerivAt_ypoly (G : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    HasDerivAt (ypoly G) (ypoly' G t) t := by
  have h1 : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
    simpa using ((hasDerivAt_pow 2 t).div_const 2)
  have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (t ^ 2 / 2) t := by
    convert (hasDerivAt_pow 3 t).div_const 6 using 1; push_cast; ring
  have h := (((hasDerivAt_const t (1 : Matrix (Fin 2) (Fin 2) ℝ)).add (h1.smul_const G)).add
    (h2.smul_const (G * G))).add (h3.smul_const (G * G * G))
  exact h.congr_deriv (by simp only [ypoly', zero_add, one_smul])

@[tmio T, powerlib_foundation] theorem ypoly'_sub (G : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    ypoly' G t - ypoly G t * G = -((t ^ 3 / 6) • (G * G * G * G)) := by
  simp only [ypoly, ypoly', Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  abel

@[tmio T, powerlib_foundation] theorem norm_ypoly_le (G : Matrix (Fin 2) (Fin 2) ℝ) {t : ℝ}
    (ht : 0 ≤ t) : ‖ypoly G t‖ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + t * ‖G‖ +
      t ^ 2 / 2 * ‖G‖ ^ 2 + t ^ 3 / 6 * ‖G‖ ^ 3 := by
  have hG2 : ‖G * G‖ ≤ ‖G‖ ^ 2 := by rw [sq]; exact linfty_opNorm_mul _ _
  have hG3 : ‖G * G * G‖ ≤ ‖G‖ ^ 3 := by
    rw [pow_succ]; exact (linfty_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right hG2 (norm_nonneg _))
  have e := norm_add_le (1 + t • G + (t ^ 2 / 2) • (G * G)) ((t ^ 3 / 6) • (G * G * G))
  have e' : ‖1 + t • G + (t ^ 2 / 2) • (G * G)‖ ≤
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + ‖t • G‖ + ‖(t ^ 2 / 2) • (G * G)‖ := norm_add₃_le
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht, Real.norm_of_nonneg (by positivity)] at e'
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at e
  have := mul_le_mul_of_nonneg_left hG2 (show 0 ≤ t ^ 2 / 2 by positivity)
  have := mul_le_mul_of_nonneg_left hG3 (show 0 ≤ t ^ 3 / 6 by positivity)
  rw [ypoly]
  linarith

/-- Right multiplication of `n × 2` matrices by `2 × 2` matrices as a continuous bilinear map. -/
def mulR {n : Type*} [Fintype n] :
    Matrix n (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix n (Fin 2) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => LinearMap.toContinuousLinearMap
        { toFun := fun G => M * G
          map_add' := fun G G' => Matrix.mul_add M G G'
          map_smul' := fun c G => Matrix.mul_smul M c G }
      map_add' := fun M M' => ContinuousLinearMap.ext fun G => Matrix.add_mul M M' G
      map_smul' := fun c M => ContinuousLinearMap.ext fun G => Matrix.smul_mul c M G }

@[tmio T, powerlib_foundation] theorem resolvent_of_spectralRadius {ω : ℝ} (hω : 0 < ω)
    {As : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (m : ℤ) (hm : Odd m) :
    IsUnit ((I * (m : ℂ) * ((ω / 2 : ℝ) : ℂ)) • (1 : Matrix Y Y ℂ) -
      As.map (algebraMap ℝ ℂ)).det := by
  set μ : ℝ := m * (ω / 2) with hμ
  have hπ : Transform.rot (μ * (2 * Real.pi / ω)) = -1 := by
    obtain ⟨k, rfl⟩ := hm
    have e : μ * (2 * Real.pi / ω) = (k : ℝ) * (2 * Real.pi) + Real.pi := by
      rw [hμ]; push_cast; field_simp
    rw [e, Transform.rot_eq_cos_add_sin_J, Real.cos_int_mul_two_pi_add_pi,
      show (k : ℝ) * (2 * Real.pi) + Real.pi = ((2 * k + 1 : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi, zero_smul, add_zero, neg_one_smul]
  have h := BlockCoreClosedForm.isUnit_sylv_of_spectralRadius hρ hπ
  set Ac := As.map (algebraMap ℝ ℂ)
  set z : ℂ := I * (m : ℂ) * ((ω / 2 : ℝ) : ℂ) with hz
  have key : ∀ (z w : ℂ) (M : Matrix Y Y ℂ),
      (z • 1 - M) * (w • 1 - M) = (z * w) • 1 - (z + w) • M + M * M := by
    intro z w M
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    module
  have hI : z * -z = ((μ ^ 2 : ℝ) : ℂ) := by
    rw [hz, hμ]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hR : (As * As + μ ^ 2 • (1 : Matrix Y Y ℝ)).map (algebraMap ℝ ℂ) =
      ((μ ^ 2 : ℝ) : ℂ) • 1 + Ac * Ac := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.one_apply, Ac, smul_eq_mul]
    push_cast
    split_ifs <;> simp [add_comm]
  have hprod : (z • (1 : Matrix Y Y ℂ) - Ac) * ((-z) • (1 : Matrix Y Y ℂ) - Ac) =
      (As * As + μ ^ 2 • (1 : Matrix Y Y ℝ)).map (algebraMap ℝ ℂ) := by
    rw [key, add_neg_cancel, zero_smul, sub_zero, hI, hR]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  have hu : IsUnit ((algebraMap ℝ ℂ) (As * As + μ ^ 2 • (1 : Matrix Y Y ℝ)).det) := h.map _
  rw [← hdet] at hu
  exact (IsUnit.mul_iff.mp hu).1


/-! ## Continuity -/

namespace HData

variable (D : HData Y)

omit [Fintype Y] [DecidableEq Y] in
/-- Each harmonic `e^{jmνt}` is continuous. -/
@[tmio T, powerlib_foundation] theorem continuous_eh (m : ℤ) : Continuous (D.eh m) := by
  unfold eh; fun_prop

omit [Fintype Y] [DecidableEq Y] in
/-- A finite harmonic sum `ev c` is continuous. -/
@[tmio T, powerlib_foundation] theorem continuous_ev (c : ℤ → Fin 2 ⊕ Y → ℂ) :
    Continuous (D.ev c) :=
  continuous_finset_sum _ fun m _ => (D.continuous_eh m).smul continuous_const

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem continuous_cj {f : ℝ → Fin 2 ⊕ Y → ℂ}
    (hf : Continuous f) : Continuous fun t => cj (f t) :=
  continuous_pi fun i => ((continuous_apply _).comp hf).star

omit [Fintype Y] [DecidableEq Y] in
/-- The modal coefficient matrix `C(t)` is continuous. -/
@[tmio T, powerlib_foundation] theorem continuous_modC : Continuous D.modC :=
  (continuous_const.add ((D.continuous_eh 2).smul continuous_const)).add
    ((D.continuous_eh (-2)).smul continuous_const)

@[tmio T, powerlib_foundation] private theorem continuous_zeta' (ε : ℝ) :
    Continuous (D.zeta' ε) := by
  have h0 := D.continuous_ev c0
  have h1 := D.continuous_ev D.c1
  have h2 := D.continuous_ev D.c2
  have h3 := D.continuous_ev D.c3
  have hM := D.continuous_modC
  have hcj : Continuous (cj : (Fin 2 ⊕ Y → ℂ) → (Fin 2 ⊕ Y → ℂ)) :=
    continuous_pi fun i => (continuous_apply _).star
  have hmv : ∀ {f : ℝ → Fin 2 ⊕ Y → ℂ}, Continuous f →
      Continuous fun t => D.modC t *ᵥ f t := fun hf => hM.matrix_mulVec hf
  have hΛ : ∀ {f : ℝ → Fin 2 ⊕ Y → ℂ}, Continuous f →
      Continuous fun t => D.Λ *ᵥ f t := fun hf => continuous_const.matrix_mulVec hf
  have m0 := hmv h0
  have m1 := hmv h1
  have m2 := hmv h2
  have l0 := hΛ h0
  have l1 := hΛ h1
  have l2 := hΛ h2
  have l3 := hΛ h3
  unfold zeta'
  fun_prop

end HData

/-! ## The one-period map along the subbundle -/

section Monodromy

variable {ω : ℝ} (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
  (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)

/-- `‖fullN 0 0 ω A_s A B 0 ε t‖ ≤ ‖diag(complexSymm(0, ω/2), A_s)‖ + ‖A‖ + ‖B‖` for
`0 ≤ ε ≤ 1`. -/
@[tmio T, powerlib_foundation] theorem norm_fullB_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (t : ℝ) : ‖BlockAveraging.fullN 0 0 ω As A B 0 ε t‖ ≤
      ‖(fromBlocks (complexSymm 0 (ω / 2)) 0 0 As : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ +
        ‖A‖ + ‖B‖ := by
  have e : BlockAveraging.fullN 0 0 ω As A B 0 ε t = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As +
      ε • TwoToOne.modReal A ω t + ε • B := by
    simp [BlockAveraging.fullN, smul_add, add_assoc]
  rw [e]
  refine norm_add₃_le.trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hε]
  have h1 := mul_le_mul hε1 (norm_modN_le A ω t) (norm_nonneg _) zero_le_one
  have h2 := mul_le_mul_of_nonneg_right hε1 (norm_nonneg B)
  linarith

/-- **The subbundle is invariant over one period up to `O(ε⁴)`**: with `T = 2π/ω`, `Φ` the
monodromy of `fullN 0 0 ω A_s A₁ B 0 ε`, `X₀ = X(ε, 0)` and `G = G(ε)`,
`‖Φ X₀ + X₀ (I + TG + T²G²/2 + T³G³/6)‖ ≤ C ε⁴` for `0 < ε ≤ 1` (the subbundle is
antiperiodic, `X(ε, T) = −X₀`; variation of constants along `X(ε, t)(I + tG + t²G²/2 + t³G³/6)`,
whose residual is `realify (V ρ) · Y(t) − (t³/6) X G⁴`). -/
@[tmio T, powerlib_foundation] theorem subX_monodromy (hω : 0 < ω)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 →
      ‖Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) (2 * Real.pi / ω) 0 *
          subX ω As A B ε 0 + subX ω As A B ε 0 * ypoly (subG ω As A B ε) (2 * Real.pi / ω)‖ ≤
        C * ε ^ 4 := by
  set D := coreData ω As A B with hD
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  have hres := resolvent_of_spectralRadius hω hρ
  have hνT : D.ν * T = Real.pi := by simp only [hD, coreData, hTdef]; field_simp
  -- constants
  set KV := ‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖
  set Kz := (∑ m ∈ hr, ‖(c0 m : Fin 2 ⊕ Y → ℂ)‖) + (∑ m ∈ hr, ‖D.c1 m‖) +
    (∑ m ∈ hr, ‖D.c2 m‖) + ∑ m ∈ hr, ‖D.c3 m‖
  have hKz : 0 ≤ Kz := by
    have hc := fun (c : ℤ → Fin 2 ⊕ Y → ℂ) =>
      Finset.sum_nonneg (s := hr) fun m _ => norm_nonneg (c m)
    have q0 := hc c0; have q1 := hc D.c1; have q2 := hc D.c2; have q3 := hc D.c3
    positivity
  set KX := 2 * (KV * Kz)
  set KG := 2 * D.abConst
  have hKG : 0 ≤ KG := by simp only [KG, HData.abConst]; positivity
  set KY := ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + T * KG + T ^ 2 / 2 * KG ^ 2 + T ^ 3 / 6 * KG ^ 3
  set Kρ := 2 * (KV * D.resConst)
  set L := ‖(fromBlocks (complexSymm 0 (ω / 2)) 0 0 As : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ +
    ‖A‖ + ‖B‖
  set K := Kρ * KY + T ^ 3 / 6 * (KX * KG ^ 4)
  have hK : 0 ≤ K := by
    have := D.resConst_nonneg
    positivity
  refine ⟨T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (L * T)) * K,
    by positivity, fun ε hε hε1 => ?_⟩
  set G := subG ω As A B ε with hGdef
  have hGε : ‖G‖ ≤ KG * ε := by
    refine (norm_realify2_le _ _).trans ?_
    have := D.norm_aE_bE_le hε.le hε1
    simp only [KG]; nlinarith
  have hG1 : ‖G‖ ≤ KG := hGε.trans (by nlinarith)
  have hX : ∀ t, ‖subX ω As A B ε t‖ ≤ KX := fun t => by
    refine (norm_realify_le _).trans ?_
    have := (linfty_opNorm_mulVec modV (D.zeta ε t)).trans
      (mul_le_mul_of_nonneg_left (D.norm_zeta_le hε.le hε1 t) (norm_nonneg _))
    simp only [KX]; linarith
  have hY : ∀ t ∈ Icc 0 T, ‖ypoly G t‖ ≤ KY := fun t ht => by
    refine (norm_ypoly_le G ht.1).trans ?_
    have h1 := mul_le_mul ht.2 hG1 (norm_nonneg _) hT.le
    have h2 := mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 2) (pow_le_pow_left₀ (norm_nonneg _) hG1 2)
      (by positivity) (by positivity)
    have h3 := mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 3) (pow_le_pow_left₀ (norm_nonneg _) hG1 3)
      (by positivity) (by positivity)
    simp only [KY]
    nlinarith
  -- the approximate solution `Z(t) = X(t) Y(t)`
  set Z : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ := fun t => subX ω As A B ε t * ypoly G t with hZdef
  set Z' : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ :=
    fun t => subX' ω As A B ε t * ypoly G t + subX ω As A B ε t * ypoly' G t with hZ'def
  have hZ : ∀ t, HasDerivAt Z (Z' t) t := fun t => by
    have h := ContinuousLinearMap.hasDerivAt_of_bilinear (B := mulR)
      (fun _ => hasDerivAt_subX ω As A B hω hres ε t) (fun _ => hasDerivAt_ypoly G t)
    refine h.congr_deriv ?_
    show subX ω As A B ε t * ypoly' G t + subX' ω As A B ε t * ypoly G t = Z' t
    rw [hZ'def]; abel
  have hXc : Continuous (subX ω As A B ε) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_subX ω As A B hω hres ε t).continuousAt
  have hX'c : Continuous (subX' ω As A B ε) := realV.continuous.comp (D.continuous_zeta' ε)
  have hYc : Continuous (ypoly G) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_ypoly G t).continuousAt
  have hY'c : Continuous (ypoly' G) := by unfold ypoly'; fun_prop
  have hZ'c : Continuous Z' := (hX'c.matrix_mul hYc).add (hXc.matrix_mul hY'c)
  have hδ : ∀ t ∈ Icc 0 T, ‖Z' t - BlockAveraging.fullN 0 0 ω As A B 0 ε t * Z t‖ ≤ K * ε ^ 4 := by
    intro t ht
    have hcomm : G * ypoly G t = ypoly G t * G := by
      simp only [ypoly, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    have e : Z' t - BlockAveraging.fullN 0 0 ω As A B 0 ε t * Z t =
        (subX' ω As A B ε t - BlockAveraging.fullN 0 0 ω As A B 0 ε t * subX ω As A B ε t +
          subX ω As A B ε t * G) * ypoly G t +
        subX ω As A B ε t * (ypoly' G t - ypoly G t * G) := by
      simp only [hZ'def, hZdef, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
        hcomm]
      abel
    rw [e, ypoly'_sub, subX_residual]
    have hr1 := (norm_realify_le _).trans (mul_le_mul_of_nonneg_left
      ((linfty_opNorm_mulVec modV _).trans (mul_le_mul_of_nonneg_left
        (D.norm_residual_le hε.le hε1 t) (norm_nonneg _))) zero_le_two)
    have hG4 : ‖G * G * G * G‖ ≤ (KG * ε) ^ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hGε 4
      refine le_trans ?_ this
      calc ‖G * G * G * G‖ ≤ ‖G * G * G‖ * ‖G‖ := linfty_opNorm_mul _ _
        _ ≤ (‖G * G‖ * ‖G‖) * ‖G‖ := by gcongr; exact linfty_opNorm_mul _ _
        _ ≤ ((‖G‖ * ‖G‖) * ‖G‖) * ‖G‖ := by gcongr; exact linfty_opNorm_mul _ _
        _ = ‖G‖ ^ 4 := by ring
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (linfty_opNorm_mul _ _) (linfty_opNorm_mul _ _)).trans ?_
    have ht0 : (0 : ℝ) ≤ t ^ 3 / 6 := div_nonneg (pow_nonneg ht.1 3) (by norm_num)
    have hT0 : (0 : ℝ) ≤ T ^ 3 / 6 := div_nonneg (pow_nonneg hT.le 3) (by norm_num)
    rw [norm_neg, norm_smul, Real.norm_of_nonneg ht0]
    have hYt := hY t ht
    have hXt := hX t
    have ht3 : t ^ 3 / 6 ≤ T ^ 3 / 6 := by
      have := pow_le_pow_left₀ ht.1 ht.2 3; linarith
    have hKρ : 0 ≤ Kρ := by have := D.resConst_nonneg; positivity
    have a1 : ‖realify (modV *ᵥ ((coreData ω As A B).zeta' ε t -
        ((coreData ω As A B).Λ + (ε : ℂ) • (coreData ω As A B).modC t) *ᵥ
          (coreData ω As A B).zeta ε t + (coreData ω As A B).aE ε • (coreData ω As A B).zeta ε t +
        (coreData ω As A B).bE ε • cj ((coreData ω As A B).zeta ε t)))‖ ≤ Kρ * ε ^ 4 := by
      simp only [Kρ]; linarith
    have a2 := mul_le_mul a1 hYt (norm_nonneg _) (by positivity)
    have a3 : ‖subX ω As A B ε t‖ * (t ^ 3 / 6 * ‖G * G * G * G‖) ≤
        KX * (T ^ 3 / 6 * (KG * ε) ^ 4) :=
      mul_le_mul hXt (mul_le_mul ht3 hG4 (norm_nonneg _) hT0)
        (mul_nonneg ht0 (norm_nonneg _)) ((norm_nonneg _).trans hXt)
    have : K * ε ^ 4 = Kρ * ε ^ 4 * KY + KX * (T ^ 3 / 6 * (KG * ε) ^ 4) := by
      simp only [K]; ring
    linarith
  have hvoc := norm_sub_transition_le (BlockAveraging.continuous_fullN 0 0 ω As A B 0 ε
      continuous_const)
    (fun t => norm_fullB_le As A B (ω := ω) hε.le hε1 t) hZ hZ'c hT.le hδ
  have hZ0 : Z 0 = subX ω As A B ε 0 := by
    simp [hZdef, ypoly]
  have hZT : Z T = -(subX ω As A B ε 0 * ypoly G T) := by
    simp only [hZdef, subX]
    rw [D.zeta_antiperiodic hνT, Matrix.mulVec_neg]
    have : realify (-(modV *ᵥ D.zeta ε 0)) = -realify (modV *ᵥ D.zeta ε 0) := by
      ext i j; fin_cases j <;> simp [realify]
    rw [this, Matrix.neg_mul]
  rw [hZ0, hZT] at hvoc
  rw [Periodic.monodromy, zero_add]
  calc _ = ‖-(subX ω As A B ε 0 * ypoly G T) -
        Periodic.transition (BlockAveraging.fullN 0 0 ω As A B 0 ε) T 0 * subX ω As A B ε 0‖ := by
          rw [← norm_neg]; congr 1; abel
    _ ≤ _ := hvoc
    _ = _ := by ring

end Monodromy


/-! ## The basis of the subbundle and the third-order block criterion -/

/-- A `2 × 2` matrix within `1/2` of the identity is invertible, `‖X⁻¹‖ ≤ 2`,
`‖X⁻¹ − I‖ ≤ 2‖X − I‖` (`BlockAveraging.near_one`). -/
@[tmio T, powerlib_foundation] theorem inv_near_one {X : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ‖X - 1‖ ≤ 1 / 2) : IsUnit X.det ∧ ‖X⁻¹‖ ≤ 2 ∧ ‖X⁻¹ - 1‖ ≤ 2 * ‖X - 1‖ := by
  obtain ⟨-, h1, -, hb, hc⟩ := BlockAveraging.near_one h
  exact ⟨Matrix.isUnit_det_of_right_inverse h1, hb, hc⟩

/-- **The third-order reduction of the Taylor coefficients.** With `N = T G₂ + T²M²/2`,
`N₃ = T G₃ + T²(M G₂ + G₂ M)/2 + T³M³/6` (the `ε²`, `ε³` coefficients of
`I + TG + T²G²/2 + T³G³/6`, `G = εM + ε²G₂ + ε³G₃`), on `det M = 0 = mixedDet(M, G₂)`:
`mixedDet(M, N) = 0` and `det N + T mixedDet(M, N₃) = T²(det G₂ + mixedDet(M, G₃))`. -/
@[tmio T, powerlib_foundation] theorem taylor_third_reduction (M G₂ G₃ : Matrix (Fin 2) (Fin 2) ℝ)
    (T : ℝ) (hd : M.det = 0) (hx : mixedDet M G₂ = 0) :
    mixedDet M (T • G₂ + (T ^ 2 / 2) • (M * M)) = 0 ∧
      (T • G₂ + (T ^ 2 / 2) • (M * M)).det + T * mixedDet M (T • G₃ +
        (T ^ 2 / 2) • (M * G₂ + G₂ * M) + (T ^ 3 / 6) • (M * M * M)) =
        T ^ 2 * (G₂.det + mixedDet M G₃) := by
  have hd' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by rw [← Matrix.det_fin_two]; exact hd
  have hx' : M 0 0 * G₂ 1 1 + M 1 1 * G₂ 0 0 - M 0 1 * G₂ 1 0 - M 1 0 * G₂ 0 1 = 0 := by
    rw [← hx]; simp [mixedDet, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
  constructor
  · simp only [mixedDet, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (T ^ 2 / 2 * (M 0 0 + M 1 1)) * hd' + T * hx'
  · simp only [Matrix.det_fin_two, mixedDet, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (T ^ 3 * (2 * T * M 0 0 ^ 2 + 3 * T * M 0 0 * M 1 1 + T * M 0 1 * M 1 0 +
      2 * T * M 1 1 ^ 2 + 6 * G₂ 0 0 + 12 * G₂ 1 1) / 12 - T ^ 3 / 2 * G₂ 1 1) * hd' +
      (T ^ 3 * (M 0 0 + M 1 1) / 2) * hx'


/-- The `ε²` Taylor coefficient `T G₂ + T²G₁²/2` of `I + TG + T²G²/2 + T³G³/6`. -/
def taylorN (T : ℝ) (G₁ G₂ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  T • G₂ + (T ^ 2 / 2) • (G₁ * G₁)

/-- The `ε³` Taylor coefficient `T G₃ + T²(G₁G₂ + G₂G₁)/2 + T³G₁³/6`. -/
def taylorN3 (T : ℝ) (G₁ G₂ G₃ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  T • G₃ + (T ^ 2 / 2) • (G₁ * G₂ + G₂ * G₁) + (T ^ 3 / 6) • (G₁ * G₁ * G₁)

/-- **The Taylor polynomial in `ε`.** For `G = εG₁ + ε²G₂ + ε³G₃`:
`I + TG + T²G²/2 + T³G³/6 = I + εT G₁ + ε² N + ε³ N₃ + O(ε⁴)` uniformly for `0 ≤ ε ≤ 1`. -/
@[tmio T, powerlib_foundation] theorem ypoly_expansion (G₁ G₂ G₃ : Matrix (Fin 2) (Fin 2) ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 ≤ ε → ε ≤ 1 →
      ‖ypoly (ε • G₁ + ε ^ 2 • G₂ + ε ^ 3 • G₃) T -
        (1 + (ε * T) • G₁ + ε ^ 2 • taylorN T G₁ G₂ + ε ^ 3 • taylorN3 T G₁ G₂ G₃)‖ ≤
        C * ε ^ 4 := by
  set g1 := ‖G₁‖; set g2 := ‖G₂‖; set g3 := ‖G₃‖
  set w := g2 + g3
  set hh := g1 + w
  refine ⟨T ^ 2 / 2 * (w * w + g1 * g3 + g3 * g1) + T ^ 3 / 6 * (w * hh * hh + g1 * w * hh +
    g1 * g1 * w), by positivity, fun ε hε hε1 => ?_⟩
  set W := G₂ + ε • G₃ with hW
  set H := G₁ + ε • W with hH
  have e : ypoly (ε • G₁ + ε ^ 2 • G₂ + ε ^ 3 • G₃) T -
      (1 + (ε * T) • G₁ + ε ^ 2 • taylorN T G₁ G₂ + ε ^ 3 • taylorN3 T G₁ G₂ G₃) =
      ε ^ 4 • ((T ^ 2 / 2) • (W * W + G₁ * G₃ + G₃ * G₁) +
        (T ^ 3 / 6) • (W * H * H + G₁ * W * H + G₁ * G₁ * W)) := by
    simp only [ypoly, taylorN, taylorN3, hW, hH, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul, Matrix.mul_assoc]
    module
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hw : ‖W‖ ≤ w := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hε]
    have := mul_le_of_le_one_left (norm_nonneg G₃) hε1
    simp only [w, g2, g3]; linarith
  have hHn : ‖H‖ ≤ hh := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hε]
    have := mul_le_of_le_one_left (norm_nonneg W) hε1
    simp only [hh, g1]; linarith
  have h1 : ‖(T ^ 2 / 2) • (W * W + G₁ * G₃ + G₃ * G₁)‖ ≤
      T ^ 2 / 2 * (w * w + g1 * g3 + g3 * g1) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (norm_add₃_le.trans ?_) (by positivity)
    have a := (linfty_opNorm_mul W W).trans (mul_le_mul hw hw (norm_nonneg _) (by positivity))
    have b := linfty_opNorm_mul G₁ G₃
    have c := linfty_opNorm_mul G₃ G₁
    linarith
  have h2 : ‖(T ^ 3 / 6) • (W * H * H + G₁ * W * H + G₁ * G₁ * W)‖ ≤
      T ^ 3 / 6 * (w * hh * hh + g1 * w * hh + g1 * g1 * w) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (norm_add₃_le.trans ?_) (by positivity)
    have hw0 : 0 ≤ w := by positivity
    have hh0 : 0 ≤ hh := by positivity
    have a : ‖W * H * H‖ ≤ w * hh * hh := (linfty_opNorm_mul _ _).trans (mul_le_mul
      ((linfty_opNorm_mul _ _).trans (mul_le_mul hw hHn (norm_nonneg _) hw0)) hHn (norm_nonneg _)
      (by positivity))
    have b : ‖G₁ * W * H‖ ≤ g1 * w * hh := (linfty_opNorm_mul _ _).trans (mul_le_mul
      ((linfty_opNorm_mul _ _).trans (mul_le_mul le_rfl hw (norm_nonneg _) (norm_nonneg _)))
      hHn (norm_nonneg _) (by positivity))
    have c : ‖G₁ * G₁ * W‖ ≤ g1 * g1 * w := (linfty_opNorm_mul _ _).trans (mul_le_mul
      (linfty_opNorm_mul _ _) hw (norm_nonneg _) (by positivity))
    linarith
  have := add_le_add h1 h2
  calc ε ^ 4 * ‖(T ^ 2 / 2) • (W * W + G₁ * G₃ + G₃ * G₁) +
        (T ^ 3 / 6) • (W * H * H + G₁ * W * H + G₁ * G₁ * W)‖ ≤ ε ^ 4 * (T ^ 2 / 2 *
        (w * w + g1 * g3 + g3 * g1) + T ^ 3 / 6 * (w * hh * hh + g1 * w * hh + g1 * g1 * w)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans this) (by positivity)
    _ = _ := by ring

section Basis

variable {ω : ℝ} (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
  (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)

/-- The real form of the first modal column: `realify (modV e₀) = [I; 0]`. -/
@[tmio T, powerlib_foundation] theorem realify_modV_single :
    realify (modV *ᵥ (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Y → ℂ)) =
      Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  ext (i | i) j
  · fin_cases i <;> fin_cases j <;> simp [realify, modV, fromBlocks_mulVec, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.fromRows_apply_inl]
  · fin_cases j <;> simp [realify, modV, fromBlocks_mulVec, Matrix.fromRows_apply_inr]

/-- The real exponent matrix is linear in the coefficients:
`G(ε) = εG₁ + ε²G₂ + ε³G₃`, `G_k = realify2 (a_k, b_k)`. -/
@[tmio T, powerlib_foundation] theorem subG_eq (ε : ℝ) :
    subG ω As A B ε = ε • realify2 (coreData ω As A B).a1 (coreData ω As A B).b1 +
      ε ^ 2 • realify2 (coreData ω As A B).a2 (coreData ω As A B).b2 +
      ε ^ 3 • realify2 (coreData ω As A B).a3 (coreData ω As A B).b3 := by
  have e2r : ((ε : ℂ) ^ 2).re = ε ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have e2i : ((ε : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  have e3r : ((ε : ℂ) ^ 3).re = ε ^ 3 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have e3i : ((ε : ℂ) ^ 3).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [subG, HData.aE, HData.bE, realify2, e2r, e2i, e3r, e3i] <;> ring

/-- **The basis of the subbundle at `t = 0`**: `X(ε, 0) = [I; 0] + O(ε)`. -/
@[tmio T, powerlib_foundation] theorem subX_zero :
    ∃ c, 0 ≤ c ∧ ∀ ε, 0 ≤ ε → ε ≤ 1 →
      ‖subX ω As A B ε 0 - Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0‖ ≤ c * ε := by
  set D := coreData ω As A B
  set N := (∑ m ∈ hr, ‖D.c1 m‖) + (∑ m ∈ hr, ‖D.c2 m‖) + ∑ m ∈ hr, ‖D.c3 m‖
  have hN : 0 ≤ N := by
    have q1 := Finset.sum_nonneg (s := hr) fun m _ => norm_nonneg (D.c1 m)
    have q2 := Finset.sum_nonneg (s := hr) fun m _ => norm_nonneg (D.c2 m)
    have q3 := Finset.sum_nonneg (s := hr) fun m _ => norm_nonneg (D.c3 m)
    positivity
  refine ⟨2 * (‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ * N), by positivity,
    fun ε hε hε1 => ?_⟩
  have h0 : D.ev c0 0 = Pi.single (Sum.inl 0) 1 := by
    rw [HData.ev, Finset.sum_eq_single (1 : ℤ)]
    · simp [HData.eh, c0]
    · intro m _ hm; simp [c0, hm]
    · intro h; exact absurd (by simp [hr] : (1 : ℤ) ∈ hr) h
  have e : subX ω As A B ε 0 - Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 =
      realify (modV *ᵥ ((ε : ℂ) • D.ev D.c1 0 + (ε : ℂ) ^ 2 • D.ev D.c2 0 +
        (ε : ℂ) ^ 3 • D.ev D.c3 0)) := by
    rw [subX, ← realify_modV_single, ← realify_sub, ← Matrix.mulVec_sub, HData.zeta, h0]
    congr 2
    abel
  rw [e]
  refine (norm_realify_le _).trans ?_
  have h1 := D.norm_ev_le D.c1 0
  have h2 := D.norm_ev_le D.c2 0
  have h3 := D.norm_ev_le D.c3 0
  have hv : ‖(ε : ℂ) • D.ev D.c1 0 + (ε : ℂ) ^ 2 • D.ev D.c2 0 + (ε : ℂ) ^ 3 • D.ev D.c3 0‖ ≤
      ε * N := by
    refine norm_add₃_le.trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hε]
    have e2 : ε ^ 2 ≤ ε := by nlinarith
    have e3 : ε ^ 3 ≤ ε := by nlinarith [pow_le_one₀ hε hε1 (n := 2)]
    have a1 := mul_le_mul_of_nonneg_left h1 hε
    have a2 := mul_le_mul e2 h2 (norm_nonneg _) hε
    have a3 := mul_le_mul e3 h3 (norm_nonneg _) hε
    simp only [N]
    nlinarith
  have := (linfty_opNorm_mulVec modV _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  nlinarith

end Basis


section Conj

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The basis `[X₀ | ε e_y]` of the subbundle and the scaled stable directions:
`W = [[X_c, 0], [X_y, εI]]`. -/
def basisW (Xc : Matrix (Fin 2) (Fin 2) ℝ) (Xy : Matrix Y (Fin 2) ℝ) (ε : ℝ) :
    Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ :=
  fromBlocks Xc 0 Xy (ε • 1)

/-- Its inverse `[[X_c⁻¹, 0], [−ε⁻¹ X_y X_c⁻¹, ε⁻¹ I]]`. -/
def basisWinv (Xc : Matrix (Fin 2) (Fin 2) ℝ) (Xy : Matrix Y (Fin 2) ℝ) (ε : ℝ) :
    Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ :=
  fromBlocks Xc⁻¹ 0 (-(ε⁻¹ • (Xy * Xc⁻¹))) (ε⁻¹ • 1)

/-- **The block matrix in the basis of the subbundle**: `W⁻¹ [[P, Q], [R, S]] W` has the blocks
`X_c⁻¹(P X_c + Q X_y)`, `ε X_c⁻¹ Q`, `ε⁻¹(R X_c + S X_y − X_y X_c⁻¹(P X_c + Q X_y))`,
`S − X_y X_c⁻¹ Q`. -/
@[tmio T, powerlib_foundation] theorem basis_conj (P : Matrix (Fin 2) (Fin 2) ℝ)
    (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ)
    {Xc : Matrix (Fin 2) (Fin 2) ℝ} (Xy : Matrix Y (Fin 2) ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (hX : IsUnit Xc.det) :
    basisWinv Xc Xy ε * basisW Xc Xy ε = 1 ∧ basisW Xc Xy ε * basisWinv Xc Xy ε = 1 ∧
      basisWinv Xc Xy ε * fromBlocks P Q R S * basisW Xc Xy ε =
        fromBlocks (Xc⁻¹ * (P * Xc + Q * Xy)) (ε • (Xc⁻¹ * Q))
          (ε⁻¹ • (R * Xc + S * Xy - Xy * Xc⁻¹ * (P * Xc + Q * Xy))) (S - Xy * Xc⁻¹ * Q) := by
  have h1 : Xc⁻¹ * Xc = 1 := Matrix.nonsing_inv_mul Xc hX
  have h2 : Xc * Xc⁻¹ = 1 := Matrix.mul_nonsing_inv Xc hX
  refine ⟨?_, ?_, ?_⟩
  · rw [basisWinv, basisW, fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · rw [h1, Matrix.zero_mul, add_zero]
    · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    · rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.smul_mul,
        Matrix.one_mul, neg_add_cancel]
    · rw [Matrix.mul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        inv_mul_cancel₀ hε, one_smul]
  · rw [basisWinv, basisW, fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · rw [h2, Matrix.zero_mul, add_zero]
    · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    · simp only [Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
        ← Matrix.mul_assoc,
        smul_smul, mul_inv_cancel₀ hε, inv_mul_cancel₀ hε, one_smul, Matrix.mul_assoc Xy Xc⁻¹,
        add_neg_cancel]
    · rw [Matrix.mul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ hε, one_smul]
  · rw [basisWinv, basisW, fromBlocks_multiply, fromBlocks_multiply]
    congr 1
    all_goals simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.zero_mul,
        Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, smul_add, smul_sub,
        smul_neg]
    all_goals (try simp only [smul_smul, mul_inv_cancel₀ hε, inv_mul_cancel₀ hε, one_smul])
    all_goals (try abel)

/-- **The estimates of the subbundle blocks** (abstract form): from
`‖Φ X₀ + X₀ Y‖ ≤ c₄ ε⁴` (`X₀ = [X_c; X_y]`, in rows), `‖X_c⁻¹‖ ≤ 2`,
`‖X_c⁻¹ − I‖ ≤ 2c_X ε`, `‖X_y‖ ≤ c_X ε`, `Y = I + εT M + ε² N + ε³ N₃ + O(ε⁴)`,
`Q = ε Q₂ + O(ε²)`, `S = E + ε S₁ + O(ε²)`, the blocks of `basis_conj` satisfy the four
expansions of `BlockDecoupling.block_boundary_third` with `Q₁ = R₁ = R₂ = 0`. -/
@[tmio T, powerlib_foundation] theorem basis_estimates {P : Matrix (Fin 2) (Fin 2) ℝ}
    {Q : Matrix (Fin 2) Y ℝ} {R : Matrix Y (Fin 2) ℝ} {S : Matrix Y Y ℝ}
    {Xc Yc M N N₃ : Matrix (Fin 2) (Fin 2) ℝ} {Xy : Matrix Y (Fin 2) ℝ} {E S₁ : Matrix Y Y ℝ}
    {Q₂ : Matrix (Fin 2) Y ℝ} {T ε c₄ cX cQ cS cy : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hc₄ : 0 ≤ c₄) (hcX : 0 ≤ cX) (hcQ : 0 ≤ cQ)
    (hE4 : ‖Matrix.fromRows (P * Xc + Q * Xy + Xc * Yc) (R * Xc + S * Xy + Xy * Yc)‖ ≤ c₄ * ε ^ 4)
    (hXinv : Xc⁻¹ * Xc = 1) (hXc : ‖Xc⁻¹‖ ≤ 2) (hXc1 : ‖Xc⁻¹ - 1‖ ≤ 2 * (cX * ε))
    (hXy : ‖Xy‖ ≤ cX * ε)
    (hY : ‖Yc - (1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃)‖ ≤ cy * ε ^ 4)
    (hQ : ‖Q - ε • Q₂‖ ≤ cQ * ε ^ 2) (hS : ‖S - E - ε • S₁‖ ≤ cS * ε ^ 2) :
    ‖Xc⁻¹ * (P * Xc + Q * Xy) + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤
        (2 * c₄ + cy) * ε ^ 4 ∧
      ‖ε • (Xc⁻¹ * Q) - ε • (0 : Matrix (Fin 2) Y ℝ) - ε ^ 2 • Q₂‖ ≤
        (2 * cQ + 2 * cX * ‖Q₂‖) * ε ^ 3 ∧
      ‖ε⁻¹ • (R * Xc + S * Xy - Xy * Xc⁻¹ * (P * Xc + Q * Xy)) - ε • (0 : Matrix Y (Fin 2) ℝ) -
          ε ^ 2 • (0 : Matrix Y (Fin 2) ℝ)‖ ≤ (c₄ + 2 * cX * c₄) * ε ^ 3 ∧
      ‖S - Xy * Xc⁻¹ * Q - E - ε • S₁‖ ≤ (cS + 2 * cX * (‖Q₂‖ + cQ)) * ε ^ 2 := by
  set E4c := P * Xc + Q * Xy + Xc * Yc
  set E4y := R * Xc + S * Xy + Xy * Yc
  have hc : ‖E4c‖ ≤ c₄ * ε ^ 4 :=
    (BlockAveraging.norm_submatrix_le (Matrix.fromRows E4c E4y) Sum.inl
      (Function.Embedding.refl _)).trans hE4
  have hy : ‖E4y‖ ≤ c₄ * ε ^ 4 :=
    (BlockAveraging.norm_submatrix_le (Matrix.fromRows E4c E4y) Sum.inr
      (Function.Embedding.refl _)).trans hE4
  have hPc : P * Xc + Q * Xy = E4c - Xc * Yc := by simp only [E4c]; abel
  have hRy : R * Xc + S * Xy = E4y - Xy * Yc := by simp only [E4y]; abel
  have hε0 : 0 ≤ ε := hε.le
  have hQn : ‖Q‖ ≤ (‖Q₂‖ + cQ) * ε := by
    have : ‖Q‖ ≤ ‖ε • Q₂‖ + ‖Q - ε • Q₂‖ := by
      calc ‖Q‖ = ‖ε • Q₂ + (Q - ε • Q₂)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg hε0] at this
    have h2 : cQ * ε ^ 2 ≤ cQ * ε := by
      have : ε ^ 2 ≤ ε := by nlinarith
      exact mul_le_mul_of_nonneg_left this hcQ
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hPc, Matrix.mul_sub, ← Matrix.mul_assoc, hXinv, Matrix.one_mul]
    have e : Xc⁻¹ * E4c - Yc + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃ =
        Xc⁻¹ * E4c - (Yc - (1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃)) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := (linfty_opNorm_mul Xc⁻¹ E4c).trans (mul_le_mul hXc hc (norm_nonneg _) zero_le_two)
    nlinarith
  · have e : ε • (Xc⁻¹ * Q) - ε • (0 : Matrix (Fin 2) Y ℝ) - ε ^ 2 • Q₂ =
        ε • (Xc⁻¹ * (Q - ε • Q₂) + (Xc⁻¹ - 1) * (ε • Q₂)) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, smul_zero, sub_zero,
        Matrix.mul_smul, smul_add, smul_sub, smul_smul, sq]
      abel
    rw [e, norm_smul, Real.norm_of_nonneg hε0]
    have a := (linfty_opNorm_mul Xc⁻¹ (Q - ε • Q₂)).trans (mul_le_mul hXc hQ (norm_nonneg _)
      zero_le_two)
    have b := (linfty_opNorm_mul (Xc⁻¹ - 1) (ε • Q₂)).trans (mul_le_mul hXc1
      (le_of_eq (by rw [norm_smul, Real.norm_of_nonneg hε0])) (norm_nonneg _) (by positivity))
    have := norm_add_le (Xc⁻¹ * (Q - ε • Q₂)) ((Xc⁻¹ - 1) * (ε • Q₂))
    have h3 : ε * ‖Xc⁻¹ * (Q - ε • Q₂) + (Xc⁻¹ - 1) * (ε • Q₂)‖ ≤
        ε * (2 * (cQ * ε ^ 2) + 2 * (cX * ε) * (ε * ‖Q₂‖)) :=
      mul_le_mul_of_nonneg_left (by linarith) hε0
    calc _ ≤ _ := h3
      _ = (2 * cQ + 2 * cX * ‖Q₂‖) * ε ^ 3 := by ring
  · rw [hRy, hPc]
    have e : ε⁻¹ • (E4y - Xy * Yc - Xy * Xc⁻¹ * (E4c - Xc * Yc)) - ε • (0 : Matrix Y (Fin 2) ℝ) -
        ε ^ 2 • (0 : Matrix Y (Fin 2) ℝ) = ε⁻¹ • (E4y - Xy * Xc⁻¹ * E4c) := by
      rw [Matrix.mul_sub, Matrix.mul_assoc Xy Xc⁻¹ (Xc * Yc), ← Matrix.mul_assoc Xc⁻¹ Xc Yc, hXinv,
        Matrix.one_mul]
      simp only [smul_zero, sub_zero]
      congr 1; abel
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε0)]
    have a : ‖Xy * Xc⁻¹ * E4c‖ ≤ cX * ε * 2 * (c₄ * ε ^ 4) :=
      (linfty_opNorm_mul _ _).trans (mul_le_mul ((linfty_opNorm_mul _ _).trans
        (mul_le_mul hXy hXc (norm_nonneg _) (by positivity))) hc (norm_nonneg _) (by positivity))
    have b := norm_sub_le E4y (Xy * Xc⁻¹ * E4c)
    have h4 : ‖E4y - Xy * Xc⁻¹ * E4c‖ ≤ (c₄ + 2 * cX * c₄) * ε ^ 4 := by
      have : cX * ε * 2 * (c₄ * ε ^ 4) ≤ 2 * cX * c₄ * ε ^ 4 := by
        have : cX * ε * 2 * (c₄ * ε ^ 4) = 2 * cX * c₄ * ε ^ 4 * ε := by ring
        rw [this]
        exact mul_le_of_le_one_right (by positivity) hε1
      nlinarith
    calc ε⁻¹ * ‖E4y - Xy * Xc⁻¹ * E4c‖ ≤ ε⁻¹ * ((c₄ + 2 * cX * c₄) * ε ^ 4) :=
          mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hε0)
      _ = (c₄ + 2 * cX * c₄) * ε ^ 3 := by field_simp
  · have e : S - Xy * Xc⁻¹ * Q - E - ε • S₁ = (S - E - ε • S₁) - Xy * Xc⁻¹ * Q := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have a : ‖Xy * Xc⁻¹ * Q‖ ≤ cX * ε * 2 * ((‖Q₂‖ + cQ) * ε) :=
      (linfty_opNorm_mul _ _).trans (mul_le_mul ((linfty_opNorm_mul _ _).trans
        (mul_le_mul hXy hXc (norm_nonneg _) (by positivity))) hQn (norm_nonneg _) (by positivity))
    have : cX * ε * 2 * ((‖Q₂‖ + cQ) * ε) = 2 * cX * (‖Q₂‖ + cQ) * ε ^ 2 := by ring
    nlinarith

end Conj


/-! ## The third-order verdict for every block core -/

section Verdict

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The decisive third-order quantity** of the harmonic recursion:
`K = |a₂|² − |b₂|² + 2 Re(a₁ ā₃) − 2 Re(b₁ b̄₃) = det G₂ + mixedDet(G₁, G₃)`
(`G_k = realify2 (a_k, b_k)`). -/
def thirdK (D : HData Y) : ℝ :=
  ‖D.a2‖ ^ 2 - ‖D.b2‖ ^ 2 + 2 * (D.a1.re * D.a3.re + D.a1.im * D.a3.im) -
    2 * (D.b1.re * D.b3.re + D.b1.im * D.b3.im)

/-- **The second-order quantity** `Re(a₁ ā₂ − b₁ b̄₂) = mixedDet(G₁, G₂)/2`. -/
def secondM (D : HData Y) : ℝ :=
  D.a1.re * D.a2.re + D.a1.im * D.a2.im - (D.b1.re * D.b2.re + D.b1.im * D.b2.im)

omit [Fintype Y] [DecidableEq Y] in
/-- `toRows₁` commutes with subtraction. -/
@[tmio T, powerlib_foundation] theorem toRows₁_sub {n : Type*}
    (X Z : Matrix (Fin 2 ⊕ Y) n ℝ) : (X - Z).toRows₁ = X.toRows₁ - Z.toRows₁ := rfl

omit [Fintype Y] [DecidableEq Y] in
/-- `toRows₂` commutes with subtraction. -/
@[tmio T, powerlib_foundation] theorem toRows₂_sub {n : Type*}
    (X Z : Matrix (Fin 2 ⊕ Y) n ℝ) : (X - Z).toRows₂ = X.toRows₂ - Z.toRows₂ := rfl

omit [DecidableEq Y] in
/-- `‖X.toRows₁‖ ≤ ‖X‖` (operator `L∞` norm). -/
@[tmio T, powerlib_foundation] theorem norm_toRows₁_le (X : Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ) :
    ‖X.toRows₁‖ ≤ ‖X‖ :=
  BlockAveraging.norm_submatrix_le X Sum.inl (Function.Embedding.refl _)

omit [DecidableEq Y] in
/-- `‖X.toRows₂‖ ≤ ‖X‖` (operator `L∞` norm). -/
@[tmio T, powerlib_foundation] theorem norm_toRows₂_le (X : Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ) :
    ‖X.toRows₂‖ ≤ ‖X‖ :=
  BlockAveraging.norm_submatrix_le X Sum.inr (Function.Embedding.refl _)

set_option maxHeartbeats 4000000 in
/-- **A block core on its first-order boundary where the second-order quantity vanishes,
decided at third order.** For `BlockAveraging.fullN 0 0 ω A_s A₁ B 0 ε` (`ω > 0`, `T = 2π/ω`,
`ρ(e^{TA_s}) < 1`) with the coefficients `a_k`, `b_k` of the harmonic recursion
(`coreData`): on the first-order boundary `|a₁| = |b₁|`, `Re a₁ < 0` (`a₁ = u B₁₁ r`,
`b₁ = ḡ/2`) with `secondM = Re(a₁ā₂ − b₁b̄₂) = 0`, the sign of
`thirdK = |a₂|² − |b₂|² + 2 Re(a₁ā₃ − b₁b̄₃)` decides: `thirdK > 0` puts every Floquet multiplier
inside the unit circle and `thirdK < 0` gives Floquet instability, for all small `ε > 0`. The
monodromy in the basis `[X(ε, 0) | ε e_y]` of the approximate critical subbundle has the blocks of
`BlockDecoupling.block_boundary_third` with `Q₁ = R₁ = R₂ = 0` and
`K_eff = T² thirdK` (`taylor_third_reduction`). -/
@[tmio T, powerlib_foundation] theorem core_third_order {ω : ℝ} (hω : 0 < ω) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (ha : (coreData ω As A B).a1.re < 0)
    (hb : ‖(coreData ω As A B).a1‖ = ‖(coreData ω As A B).b1‖)
    (hm : secondM (coreData ω As A B) = 0) :
    (0 < thirdK (coreData ω As A B) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (thirdK (coreData ω As A B) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN 0 0 ω As A B 0 ε) (2 * Real.pi / ω)) := by
  set D := coreData ω As A B with hD
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  set E := BlockAveraging.expS As T with hE
  set M := realify2 D.a1 D.b1 with hMdef
  set G₂ := realify2 D.a2 D.b2 with hG₂
  set G₃ := realify2 D.a3 D.b3 with hG₃
  have hdet : M.det = 0 := by rw [hMdef, det_realify2, hb]; ring
  have htr : M.trace < 0 := by rw [hMdef, trace_realify2]; linarith
  have hx : mixedDet M G₂ = 0 := by
    rw [hMdef, hG₂, mixedDet_realify2]; simp only [secondM] at hm; linarith
  obtain ⟨hmixN, hKred⟩ := taylor_third_reduction M G₂ G₃ T hdet hx
  set F := BlockAveraging.Fzc 0 0 ω T As A B with hF
  set Fbar := T⁻¹ • ∫ t in (0 : ℝ)..T, F t with hFbar
  set Q₂ := -(T • Fbar.toBlocks₁₂) with hQ₂
  set S₁ := T • (E * Fbar.toBlocks₂₂) with hS₁
  set N := taylorN T M G₂ with hN
  set N₃ := taylorN3 T M G₂ G₃ with hN₃
  have hmix' : mixedDet M (N + (0 : Matrix (Fin 2) Y ℝ) * (1 + E)⁻¹ * (0 : Matrix Y (Fin 2) ℝ)) =
      0 := by
    rw [Matrix.mul_zero, add_zero]; exact hmixN
  have hKS1 : (N + (0 : Matrix (Fin 2) Y ℝ) * (1 + E)⁻¹ * (0 : Matrix Y (Fin 2) ℝ)).det +
      T * mixedDet M (BlockDecoupling.effThird T M N₃ 0 Q₂ 0 0 E S₁) = T ^ 2 * thirdK D := by
    have e1 : BlockDecoupling.effThird T M N₃ 0 Q₂ 0 0 E S₁ = N₃ := by
      simp [BlockDecoupling.effThird]
    rw [e1, Matrix.mul_zero, add_zero, hN, hN₃, taylorN, taylorN3, hKred, hG₂, hG₃, det_realify2,
      mixedDet_realify2, thirdK]
    ring
  -- the constants
  obtain ⟨C₂, hC₂, hsub⟩ := subX_monodromy As A B hω hρ
  obtain ⟨cX, hcX, hX0⟩ := subX_zero As A B (ω := ω)
  obtain ⟨cy, hcy, hYe⟩ := ypoly_expansion M G₂ G₃ hT.le
  obtain ⟨MF, hM0, hMF⟩ := BlockAveraging.exists_bound_Fzc 0 0 ω hT.le As A B
  have hFc : Continuous F := BlockAveraging.continuous_Fzc 0 0 ω T As A B
  obtain ⟨cQ, hcQ, hf2⟩ := BlockBoundary.frame_blocks_two (E := E) hT hFc hM0 hMF
  have hf3 := BlockThirdOrder.frame_blocks_three (E := E) hT hFc hM0 hMF
  set cS := (1 + ‖E‖) * (‖Boundary.secondTerm F T‖ + ‖ThirdOrder.thirdTerm F T‖ + MF * T * (MF * T *
    (MF * T * (MF * T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (MF * T)))))) with hcS
  have hcS0 : 0 ≤ cS := by positivity
  set C := (2 * C₂ + cy) + (2 * cQ + 2 * cX * ‖Q₂‖) + (C₂ + 2 * cX * C₂) +
    (cS + 2 * cX * (‖Q₂‖ + cQ)) with hCdef
  have hC : 0 ≤ C := by positivity
  have hS1 := BlockDecoupling.block_boundary_third (M := M) (N := N) (N₃ := N₃)
    (Q₁ := (0 : Matrix (Fin 2) Y ℝ)) (Q₂ := Q₂) (R₁ := (0 : Matrix Y (Fin 2) ℝ))
    (R₂ := (0 : Matrix Y (Fin 2) ℝ)) (E := E) (S₁ := S₁) hT hρ hdet htr hmix' hC
  -- the conjugated monodromy for one small `ε`
  have key : ∀ ε, 0 < ε → ε ≤ 1 → cX * ε ≤ 1 / 2 →
      ∃ (Wm Wi : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
        (Q : Matrix (Fin 2) Y ℝ) (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
        Wi * Wm = 1 ∧ Wm * Wi = 1 ∧
        Wi * Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) T 0 * Wm =
          fromBlocks P Q R S ∧
        ‖P + 1 + (ε * T) • M + ε ^ 2 • N + ε ^ 3 • N₃‖ ≤ C * ε ^ 4 ∧
        ‖Q - ε • (0 : Matrix (Fin 2) Y ℝ) - ε ^ 2 • Q₂‖ ≤ C * ε ^ 3 ∧
        ‖R - ε • (0 : Matrix Y (Fin 2) ℝ) - ε ^ 2 • (0 : Matrix Y (Fin 2) ℝ)‖ ≤ C * ε ^ 3 ∧
        ‖S - E - ε • S₁‖ ≤ C * ε ^ 2 := by
    intro ε hε hε1 hεX
    set Φ := Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) T 0 with hΦ
    set X₀ := subX ω As A B ε 0 with hX₀
    set Xc := X₀.toRows₁ with hXc
    set Xy := X₀.toRows₂ with hXy
    set Yc := ypoly (subG ω As A B ε) T with hYc
    have hX0' := hX0 ε hε.le hε1
    have hXc1 : ‖Xc - 1‖ ≤ cX * ε := by
      have : Xc - 1 = (X₀ - Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0).toRows₁ := by
        rw [toRows₁_sub, Matrix.toRows₁_fromRows]
      rw [this]; exact (norm_toRows₁_le _).trans hX0'
    have hXy1 : ‖Xy‖ ≤ cX * ε := by
      have : Xy = (X₀ - Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0).toRows₂ := by
        rw [toRows₂_sub, Matrix.toRows₂_fromRows, sub_zero]
      rw [this]; exact (norm_toRows₂_le _).trans hX0'
    obtain ⟨hU, hinv2, hinv1⟩ := inv_near_one (hXc1.trans hεX)
    have hinv1' : ‖Xc⁻¹ - 1‖ ≤ 2 * (cX * ε) :=
      hinv1.trans (mul_le_mul_of_nonneg_left hXc1 zero_le_two)
    have hXinv : Xc⁻¹ * Xc = 1 := Matrix.nonsing_inv_mul Xc hU
    -- the blocks of the monodromy
    have hmono := BlockAveraging.monodromy_fullB_frame 0 0 hω As A B ε
    set Φz := Periodic.monodromy (fun t => ε • F t) T 0 with hΦz
    have hΦblk : Φ = fromBlocks (-Φz.toBlocks₁₁) (-Φz.toBlocks₁₂) (E * Φz.toBlocks₂₁)
        (E * Φz.toBlocks₂₂) := hmono
    -- `Φ X₀ + X₀ Y = O(ε⁴)` in rows
    have hE4 : ‖Matrix.fromRows (-Φz.toBlocks₁₁ * Xc + -Φz.toBlocks₁₂ * Xy + Xc * Yc)
        (E * Φz.toBlocks₂₁ * Xc + E * Φz.toBlocks₂₂ * Xy + Xy * Yc)‖ ≤ C₂ * ε ^ 4 := by
      have h := hsub ε hε hε1
      have e : Φ * X₀ + X₀ * Yc = Matrix.fromRows (-Φz.toBlocks₁₁ * Xc + -Φz.toBlocks₁₂ * Xy +
          Xc * Yc) (E * Φz.toBlocks₂₁ * Xc + E * Φz.toBlocks₂₂ * Xy + Xy * Yc) := by
        rw [← Matrix.fromRows_toRows X₀, hΦblk, Matrix.fromBlocks_mul_fromRows,
          Matrix.fromRows_mul]
        ext (i | i) j <;> rfl
      rw [← e]
      exact h
    have hY := hYe ε hε.le hε1
    rw [← subG_eq As A B ε] at hY
    obtain ⟨-, hQb, -, -⟩ := hf2 ε hε hε1
    obtain ⟨-, -, -, hSb⟩ := hf3 ε hε hε1
    have hQb' : ‖-Φz.toBlocks₁₂ - ε • Q₂‖ ≤ cQ * ε ^ 2 := hQb
    have hSb' : ‖E * Φz.toBlocks₂₂ - E - ε • S₁‖ ≤ cS * ε ^ 2 := hSb
    obtain ⟨b1, b2, b3, b4⟩ := basis_estimates hε hε1 hC₂ hcX hcQ hE4 hXinv hinv2 hinv1' hXy1
      hY hQb' hSb'
    obtain ⟨hWi, hWm, hconj⟩ := basis_conj (-Φz.toBlocks₁₁) (-Φz.toBlocks₁₂)
      (E * Φz.toBlocks₂₁) (E * Φz.toBlocks₂₂) Xy hε.ne' hU
    refine ⟨basisW Xc Xy ε, basisWinv Xc Xy ε,
      Xc⁻¹ * (-Φz.toBlocks₁₁ * Xc + -Φz.toBlocks₁₂ * Xy), ε • (Xc⁻¹ * -Φz.toBlocks₁₂),
      ε⁻¹ • (E * Φz.toBlocks₂₁ * Xc + E * Φz.toBlocks₂₂ * Xy -
        Xy * Xc⁻¹ * (-Φz.toBlocks₁₁ * Xc + -Φz.toBlocks₁₂ * Xy)),
      E * Φz.toBlocks₂₂ - Xy * Xc⁻¹ * -Φz.toBlocks₁₂, hWi, hWm, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hΦblk]; exact hconj
    · refine b1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      simp only [hCdef]; nlinarith [mul_nonneg hcX (norm_nonneg Q₂)]
    · refine b2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      simp only [hCdef]; nlinarith [mul_nonneg hcX (norm_nonneg Q₂)]
    · refine b3.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      simp only [hCdef]; nlinarith [mul_nonneg hcX (norm_nonneg Q₂)]
    · refine b4.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      simp only [hCdef]; nlinarith [mul_nonneg hcX (norm_nonneg Q₂)]
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 ∧ cX * ε ≤ 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 (1 / (2 * (cX + 1)))
      by positivity)] with ε ⟨h0, h1⟩
    refine ⟨h0, h1.le.trans (min_le_left _ _), ?_⟩
    have h2 := h1.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  refine ⟨fun hK => ?_, fun hK => ?_⟩
  · have hpos : 0 < (N + (0 : Matrix (Fin 2) Y ℝ) * (1 + E)⁻¹ * (0 : Matrix Y (Fin 2) ℝ)).det +
        T * mixedDet M (BlockDecoupling.effThird T M N₃ 0 Q₂ 0 0 E S₁) := by
      rw [hKS1]; positivity
    filter_upwards [hS1.1 hpos, hsmall] with ε hε ⟨h0, h1, h2⟩
    obtain ⟨Wm, Wi, P, Q, R, S, hWi, hWm, hconj, c1, c2, c3, c4⟩ := key ε h0 h1 h2
    intro μ v hv hΦv
    have hΦeq : Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) T 0 =
        Wm * fromBlocks P Q R S * Wi := by
      rw [← hconj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWm, Matrix.one_mul, Matrix.mul_assoc,
        hWm, Matrix.mul_one]
    rw [hΦeq] at hΦv
    obtain ⟨hv', hev⟩ := BlockAveraging.eig_conj hWm hWi hv hΦv
    exact hε P Q R S c1 c2 c3 c4 μ _ hv' hev
  · have hneg : (N + (0 : Matrix (Fin 2) Y ℝ) * (1 + E)⁻¹ * (0 : Matrix Y (Fin 2) ℝ)).det +
        T * mixedDet M (BlockDecoupling.effThird T M N₃ 0 Q₂ 0 0 E S₁) < 0 := by
      rw [hKS1]; exact mul_neg_of_pos_of_neg (by positivity) hK
    filter_upwards [hS1.2 hneg, hsmall] with ε hε ⟨h0, h1, h2⟩
    obtain ⟨Wm, Wi, P, Q, R, S, hWi, hWm, hconj, c1, c2, c3, c4⟩ := key ε h0 h1 h2
    obtain ⟨μ, hμ, hμ1⟩ := hε P Q R S c1 c2 c3 c4
    have hΦeq : Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) T 0 =
        Wm * fromBlocks P Q R S * Wi := by
      rw [← hconj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWm, Matrix.one_mul, Matrix.mul_assoc,
        hWm, Matrix.mul_one]
    refine ⟨μ, ?_, hμ1⟩
    rw [hΦeq]
    rw [BlockAveraging.spectrum_conj hWm hWi]; exact hμ

/-- **The cores with damping and detuning in the critical pair.** `fullN s d ω A_s A₁ B 0 ε` is the
core `fullN 0 0 ω A_s A₁ B' 0` with `B' = B + diag(slowFlowMatrix s d 0, 0)`: the first-order
damping
`s` and detuning `d` of the pair are part of the constant perturbation. -/
@[tmio T, powerlib_foundation] theorem fullB_sd (s d ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (ε : ℝ) :
    BlockAveraging.fullN s d ω As A B 0 ε =
      BlockAveraging.fullN 0 0 ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0) 0 ε := by
  funext t
  ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j) <;>
    simp [BlockAveraging.fullN, complexSymm, TwoToOne.modReal, NormalForm.pumpRe,
      slowFlowMatrix] <;> ring

/-- **Every block core at third order** (`core_third_order` for `fullN s d ω A_s A₁ B 0 ε`, through
`fullB_sd`): with `D = coreData ω A_s A₁ (B + diag(slowFlowMatrix s d 0, 0))` on `|a₁| = |b₁|`,
`Re a₁ < 0`, `secondM D = 0`, the sign of `thirdK D` decides, for all small `ε > 0`. In particular
this decides the degenerate boundary `coreMixed = 0` of `ThreeStateCore.three_state_boundary` and
`blockMixed = 0` of `BlockCoreClosedForm.block_boundary` (`coreMixed = blockMixed = 2 secondM`,
`ThreeStateCore.blockMixed_coreAB`, `ThirdOrderIdentification.blockMixed_eq_secondM`).
-/
@[tmio T, powerlib_foundation] theorem core_third_order_sd {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (ha : (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1.re < 0)
    (hb : ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).a1‖ =
      ‖(coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)).b1‖)
    (hm : secondM (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) = 0) :
    (0 < thirdK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (thirdK (coreData ω As A (B + fromBlocks (slowFlowMatrix s d 0) 0 0 0)) < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN s d ω As A B 0 ε) (2 * Real.pi / ω)) := by
  simp only [fullB_sd s d ω As A B]
  exact core_third_order hω As A _ hρ ha hb hm

end Verdict


/-! ## Physical coordinates -/

section Physical

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **From the modal core to physical coordinates.** If `Q A₀c P = diag(complexSymm(0, ω/2), A_s)`
(`P Q = Q P = 1`), Schur stability (eigenvector form) and Floquet instability of the modal core
`fullN 0 0 ω A_s (Q A₁ P) (Q A₀' P) 0 ε`, for all small `ε > 0`, transfer to the physical system
`A₀c + ε(A₀' + Re{A₁ e^{jωt}})` (`BlockAveraging.physJ_eq`, `BlockAveraging.transition_conj`,
`BlockAveraging.eig_conj`, `BlockAveraging.spectrum_conj`). -/
@[tmio T, powerlib_foundation] theorem physical_transfer {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) :
    ((∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Y → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN 0 0 ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map
            (algebraMap ℝ ℂ)) (Q * A0' * P) 0 ε)
          (2 * Real.pi / ω) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    ((∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable (BlockAveraging.fullN 0 0 ω As (Q.map
        (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P) 0 ε)
          (2 * Real.pi / ω)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) := by
  set B := Q * A0' * P
  set Aq := Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)
  have hT : 0 ≤ 2 * Real.pi / ω := by positivity
  have hfun : ∀ ε, BlockAveraging.physJ A0c A0' A1 0 ω ε =
      fun t => P * BlockAveraging.fullN 0 0 ω As Aq B 0 ε t * Q := fun ε =>
    funext fun t => by
      rw [BlockAveraging.physJ_eq hPQ hA0 A0' A1 0 ε t]
      simp only [show (fun ε t => Q * (0 : ℝ → ℝ → Matrix X X ℝ) ε t * P) = 0 from by
        funext ε t; simp]
      rfl
  refine ⟨fun hst => ?_, fun hun => ?_⟩
  · filter_upwards [hst] with ε hε
    intro μ v hv hμ
    rw [hfun, Periodic.monodromy, zero_add,
      BlockAveraging.transition_conj (BlockAveraging.continuous_fullN _ _ _ _ _ _ 0 _
          continuous_const) hPQ hQP hT]
      at hμ
    obtain ⟨hw, hw'⟩ := BlockAveraging.eig_conj hPQ hQP hv hμ
    exact hε μ _ hw (by rw [Periodic.monodromy, zero_add]; exact hw')
  · filter_upwards [hun] with ε hε
    obtain ⟨ρ, hρm, hn1⟩ := hε
    refine ⟨ρ, ?_, hn1⟩
    rw [hfun, Periodic.monodromy, zero_add,
      BlockAveraging.transition_conj (BlockAveraging.continuous_fullN _ _ _ _ _ _ 0 _
          continuous_const) hPQ hQP hT]
    rw [Periodic.monodromy, zero_add] at hρm
    rw [BlockAveraging.spectrum_conj hPQ hQP]; exact hρm

/-- **The third-order verdict in physical coordinates.** Let `Q A₀c P = diag(complexSymm(0, ω/2),
A_s)`
(`P Q = Q P = 1`, `ρ(e^{TA_s}) < 1`, `T = 2π/ω`) and let the modal data
`D = coreData ω A_s (Q A₁ P) (Q A₀' P)` lie on the first-order boundary `|a₁| = |b₁|`,
`Re a₁ < 0`, with `secondM D = 0`. Then `thirdK D > 0` gives every Floquet multiplier of
`A₀c + ε(A₀' + Re{A₁ e^{jωt}})` inside the unit circle and `thirdK D < 0` Floquet instability,
for all small `ε > 0` (`core_third_order` and `physical_transfer`). -/
@[tmio T, powerlib_foundation] theorem physical_third_order {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (ha : (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)).a1.re
      < 0)
    (hb : ‖(coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)).a1‖ =
      ‖(coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)) (Q * A0' * P)).b1‖)
    (hm : secondM (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
      (Q * A0' * P)) = 0) :
    (0 < thirdK (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω) 0).map
          (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
    (thirdK (coreData ω As (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ))
        (Q * A0' * P)) < 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Periodic.FloquetUnstable (BlockAveraging.physJ A0c A0' A1 0 ω ε) (2 * Real.pi / ω)) := by
  obtain ⟨hst, hun⟩ := core_third_order hω As _ _ hρ ha hb hm
  obtain ⟨t1, t2⟩ := physical_transfer hω hPQ hQP As hA0 A0' A1
  exact ⟨fun h => t1 (hst h), fun h => t2 (hun h)⟩

end Physical

end powerlib.ParametricResonance.BlockThirdOrderClosedForm
