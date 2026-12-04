import theorem.ParametricResonance.BlockThirdOrderClosedForm

/-! # Block cores at fourth order: the harmonic recursion one step further

`theorem/ParametricResonance/BlockThirdOrderClosedForm.lean` builds, for a block core
`BlockAveraging.fullN 0 0 ω A_s A₁ B 0 ε`, an approximate critical Floquet subbundle from harmonics
to third order (`HData`, `a₁ … a₃`, `b₁ … b₃`, residual `O(ε⁴)`). This file takes the harmonic
recursion one step further, so that the fourth-order quantity of
`theorem/ParametricResonance/BlockAllOrders.lean` (`BlockAllOrders.frameFourth`) gets a closed form
free of `e^{TA_s}` (`theorem/ParametricResonance/FourthOrderIdentification.lean`).

* The fourth step (`a4`, `b4`, `rhs4`, `c4`): `a₄ = (lin c₃)(1)_p`, `b₄ = (lin c₃)(−1)_q`
  (`lin c (m) = C c(m) + A₊ c(m − 2) + A₋ c(m + 2)`) fix the solvability of
  `(jmν − Λ) c₄(m) = rhs₄(m)` (`coeff4`); `c₄` is an odd harmonic (`c4_odd`). As at third order
  the stable block enters only through the resolvents `(jmν − A_s)⁻¹` at odd `m` (`HData.res`);
  for one real stable mode every monomial of `a₄`, `b₄` is a product of three resolvents or
  critical units `(jkν)⁻¹` (`theorem/ParametricResonance/ThreeStateFourthOrder.lean`).
* The approximate Floquet solution `Z = Z₀ + εZ₁ + ε²Z₂ + ε³Z₃ + ε⁴Z₄` with
  `a(ε) = εa₁ + … + ε⁴a₄`, `b(ε) = εb₁ + … + ε⁴b₄` (`zeta4`, `aE4`, `bE4`; `ode_fourth`,
  `hasDerivAt_zeta4`) has the residual `ε⁵ρ` (`residual4_eq`), `‖ρ‖ ≤ resConst4`
  (`norm_residual4_le`), and is antiperiodic (`zeta4_antiperiodic`).
* The real subbundle `X(ε, t) = realify (V Z)` with the exponent
  `G(ε) = realify2 (a(ε), b(ε)) = ε G̃(ε)`, `G̃ = G₁ + ε(G₂ + ε(G₃ + εG₄))`
  (`subX4`, `subG4`, `gpoly`, `subG4_eq`) satisfies `X' = fullN(ε, t) X − X G + O(ε⁵)`
  (`subX4_residual`) and, by variation of constants along `X(t) ypoly4(G, t)`
  (`ypoly4 G t = I + tG + t²G²/2 + t³G³/6 + t⁴G⁴/24`),
  `Φ X(ε, 0) = −X(ε, 0) ypoly4(G, T) + O(ε⁵)` (`subX4_monodromy`), `X(ε, 0) = [I; 0] + O(ε)`
  (`subX4_zero`); `ypoly4(εG̃, T) = I + ε hpoly T G̃ ε` (`ypoly4_smul`).
* The fourth-order Taylor quantity (`taylorN4`, the `ε⁴` coefficient of `ypoly4(G(ε), T)`):
  `mixedDet(N, N₃) + T mixedDet(G₁, N₄) = T²d₃ + T³(d₂t₀ + d₁t₁ + d₀t₂)/2 + T⁴(d₁t₀²/6 −
  d₀d₁/6 + d₀t₀t₁/3) + T⁵d₀t₀(t₀² − d₀)/24` with `dₖ` the coefficients of
  `det(G₁ + εG₂ + ε²G₃ + ε³G₄)` and `tₖ = tr G_{k+1}` (`taylor_fourth_closed_form`), in the
  harmonic quantities `δ = |a₁|² − |b₁|²`, `secondM`, `thirdK` and
  `fourthK = 2 Re(a₂ā₃ − b₂b̄₃) + 2 Re(a₁ā₄ − b₁b̄₄)` (`taylor_fourth_harmonic`); on the
  fourth-order boundary `δ = secondM = thirdK = 0` it is `T² fourthK`.

Scope.
* Generic: harmonic data `HData Y` (`Y` finite) and the block cores of
  `theorem/ParametricResonance/BlockThirdOrderClosedForm.lean` (`fullN 0 0 ω A_s A₁ B 0 ε`,
  `coreData`; damping and detuning of the pair belong to `B`, `BlockThirdOrderClosedForm.fullB_sd`),
  `ω > 0`, `T = 2π/ω`, `ρ(e^{TA_s}) < 1`; the estimates for `0 < ε ≤ 1` with constants uniform
  in `ε`.
* The identification with the Picard quantity `BlockAllOrders.frameFourth` and the verdict are in
  `theorem/ParametricResonance/FourthOrderIdentification.lean`; one real stable mode in closed form
  in `theorem/ParametricResonance/ThreeStateFourthOrder.lean`. The harmonic recursion at every
  order is `theorem/ParametricResonance/BlockAllOrdersHarmonic.lean` (`cS_low`: its first orders
  are the ones here), the verdict at every order
  `AllOrdersIdentification.core_all_orders_harmonic`.
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/BlockAllOrders.lean` (Scope: the closed
form of `frameFourth` free of `e^{TA_s}`, the harmonic recursion one step further, `a₄, b₄`), the
wave-11 question of this library; the reduction of a linear periodic system to an invariant
(Floquet) subbundle by a near-identity harmonic transformation (Yakubovich–Starzhinskii, *Linear
Differential Equations with Periodic Coefficients*; Nayfeh–Mook, *Nonlinear Oscillations*, Ch. 5);
`BlockThirdOrderClosedForm.HData`, `BlockThirdOrderClosedForm.solve_spec`,
`BlockThirdOrderClosedForm.HData.hasDerivAt_ev_of_coeff`, `BlockThirdOrderClosedForm.HData.ev_lin`,
`BlockThirdOrderClosedForm.norm_sub_transition_le`, `BlockThirdOrderClosedForm.fullB_modal`,
`BlockThirdOrderClosedForm.resolvent_of_spectralRadius`
(`theorem/ParametricResonance/BlockThirdOrderClosedForm.lean`).

Results.
* `a4`, `b4`, `rhs4`, `c4`, `coeff4`, `c4_odd` — the fourth step of the recursion.
* `ode_fourth`, `zeta4`, `aE4`, `bE4`, `zeta4'`, `hasDerivAt_zeta4`, `residual4_eq`, `harmSum`,
  `resConst4`, `harmSum_nonneg`, `resConst4_nonneg`, `norm_residual4_le` — the approximate
  solution.
* `subX4`, `subX4'`, `subG4`, `hasDerivAt_subX4`, `subX4_residual`, `zeta4_antiperiodic`,
  `norm_zeta4_le`, `abConst4`, `continuous_zeta4'` — the subbundle.
* `ypoly4`, `ypoly4'`, `hasDerivAt_ypoly4`, `ypoly4'_sub`, `norm_ypoly4_le`, `subX4_monodromy`,
  `subX4_zero` — the one-period map.
* `gpoly`, `hpoly`, `ypoly4_smul`, `subG4_eq` — the exponent as a polynomial in `ε`.
* `taylorN4`, `taylor_fourth_closed_form`, `fourthK`, `taylor_fourth_harmonic` — the fourth-order
  quantity.

Corrections.
None: an extension (the fourth step of the harmonic recursion of
`BlockThirdOrderClosedForm`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.BlockFourthOrderClosedForm

open Matrix Complex Set Filter Topology
open scoped Matrix.Norms.Operator
open Transform (complexSymm)
open Boundary (mixedDet)
open BlockThirdOrderClosedForm

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## The fourth step of the harmonic recursion -/

section Recursion

variable (D : HData Y)

/-- The fourth-order shift `a₄ = (lin c₃)(1)_p` of the critical exponent. -/
def a4 : ℂ := D.lin D.c3 1 (Sum.inl 0)

/-- The fourth-order pump `b₄ = (lin c₃)(−1)_q`. -/
def b4 : ℂ := D.lin D.c3 (-1) (Sum.inl 1)

/-- The right-hand side at fourth order. -/
def rhs4 (m : ℤ) : Fin 2 ⊕ Y → ℂ :=
  D.lin D.c3 m - D.a1 • D.c3 m - D.a2 • D.c2 m - D.a3 • D.c1 m - a4 D • c0 m -
    D.b1 • cj (D.c3 (-m)) - D.b2 • cj (D.c2 (-m)) - D.b3 • cj (D.c1 (-m)) - b4 D • cj (c0 (-m))

/-- The fourth-order harmonic coefficients. -/
def c4 (m : ℤ) : Fin 2 ⊕ Y → ℂ := D.solve m (rhs4 D m)

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem cj_zero' : cj (0 : Fin 2 ⊕ Y → ℂ) = 0 := by
  funext i; simp [cj]

omit [Fintype Y] in
@[tmio T, powerlib_foundation] private theorem c0_ne' {m : ℤ} (h : m ≠ 1) :
    (c0 m : Fin 2 ⊕ Y → ℂ) = 0 := by simp [c0, h]

@[tmio T, powerlib_foundation] private theorem solve_one_p' (v : Fin 2 ⊕ Y → ℂ) :
    D.solve 1 v (Sum.inl 0) = 0 := by simp [HData.solve]

@[tmio T, powerlib_foundation] private theorem solve_neg_one_q' (v : Fin 2 ⊕ Y → ℂ) :
    D.solve (-1) v (Sum.inl 1) = 0 := by simp [HData.solve]

@[tmio T, powerlib_foundation] private theorem solve_zero' (m : ℤ) :
    D.solve m (0 : Fin 2 ⊕ Y → ℂ) = 0 := by
  funext i; rcases i with k | y
  · fin_cases k <;> simp [HData.solve]
  · have h : (fun _ : Y => (0 : ℂ)) = 0 := rfl
    simp only [HData.solve, Sum.elim_inr, Pi.zero_apply, h, Matrix.mulVec_zero]

@[tmio T, powerlib_foundation] private theorem rhs4_p : rhs4 D 1 (Sum.inl 0) = 0 := by
  have h1 := solve_neg_one_q' D (D.rhs1 (-1))
  have h2 := solve_neg_one_q' D (D.rhs2 (-1))
  have h3 := solve_neg_one_q' D (D.rhs3 (-1))
  simp [rhs4, a4, c0, cj_zero', cj, HData.c1, HData.c2, HData.c3, solve_one_p', h1, h2, h3]

@[tmio T, powerlib_foundation] private theorem rhs4_q : rhs4 D (-1) (Sum.inl 1) = 0 := by
  have h1 := solve_one_p' D (D.rhs1 1)
  have h2 := solve_one_p' D (D.rhs2 1)
  have h3 := solve_one_p' D (D.rhs3 1)
  have hc : cj (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Y → ℂ) (Sum.inl 1) = 1 := by simp [cj]
  simp [rhs4, b4, c0, cj, HData.c1, HData.c2, HData.c3, solve_neg_one_q', h1, h2, h3]

@[tmio T, powerlib_foundation] private theorem even_ne' {m : ℤ} (hm : ¬Odd m) (k : ℤ)
    (hk : Odd k) : m ≠ k := by
  rintro rfl; exact hm hk

@[tmio T, powerlib_foundation] private theorem rhs4_even {m : ℤ} (hm : ¬Odd m) :
    rhs4 D m = 0 := by
  have hm' : ¬Odd (-m) := fun h => hm (by simpa using h.neg)
  have hm2 : ¬Odd (m - 2) := fun h => hm (by
    have := h.add_even (show Even (2 : ℤ) by decide); simpa using this)
  have hm3 : ¬Odd (m + 2) := fun h => hm (by
    have := h.sub_even (show Even (2 : ℤ) by decide); simpa using this)
  have z3 : ∀ k : ℤ, ¬Odd k → D.c3 k = 0 := fun k hk => D.c3_eq_zero ⟨even_ne' hk _ (by decide),
    even_ne' hk _ (by decide), even_ne' hk _ (by decide), even_ne' hk _ (by decide),
    even_ne' hk _ (by decide), even_ne' hk _ (by decide), even_ne' hk _ (by decide)⟩
  have z2 : ∀ k : ℤ, ¬Odd k → D.c2 k = 0 := fun k hk => D.c2_eq_zero ⟨even_ne' hk _ (by decide),
    even_ne' hk _ (by decide), even_ne' hk _ (by decide), even_ne' hk _ (by decide),
    even_ne' hk _ (by decide)⟩
  have z1 : ∀ k : ℤ, ¬Odd k → D.c1 k = 0 := fun k hk => D.c1_eq_zero ⟨even_ne' hk _ (by decide),
    even_ne' hk _ (by decide), even_ne' hk _ (by decide)⟩
  have z0 : ∀ k : ℤ, ¬Odd k → (c0 k : Fin 2 ⊕ Y → ℂ) = 0 := fun k hk =>
    c0_ne' (even_ne' hk _ (by decide))
  rw [rhs4, HData.lin, z3 m hm, z3 _ hm2, z3 _ hm3, z3 _ hm', z2 m hm, z2 _ hm', z1 m hm,
    z1 _ hm', z0 m hm, z0 _ hm']
  simp [cj_zero']

variable {D}

/-- **The harmonic equation at fourth order**: `(jmν − Λ) c₄(m) = rhs₄(m)` for every `m` (the
coefficients `a₄`, `b₄` remove the kernel components at `m = ±1`). -/
@[tmio T, powerlib_foundation] theorem coeff4 (hν : D.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      D.As.map (algebraMap ℝ ℂ)).det) (m : ℤ) :
    (I * (m : ℂ) * (D.ν : ℂ)) • c4 D m - D.Λ *ᵥ c4 D m = rhs4 D m := by
  by_cases hm : Odd m
  · exact D.solve_spec hν (hres m hm) (fun h => h ▸ rhs4_p D) (fun h => h ▸ rhs4_q D)
  · rw [c4, rhs4_even D hm, solve_zero', smul_zero, Matrix.mulVec_zero, sub_zero]

/-- The fourth-order harmonic coefficients are odd harmonics. -/
@[tmio T, powerlib_foundation] theorem c4_odd (m : ℤ) (h : c4 D m ≠ 0) : Odd m := by
  by_contra hm
  exact h (by rw [c4, rhs4_even D hm, solve_zero'])

end Recursion

/-! ## The approximate Floquet solution to fourth order -/

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem cj_add' (v w : Fin 2 ⊕ Y → ℂ) :
    cj (v + w) = cj v + cj w := by
  funext i; simp [cj]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem cj_ofReal_pow_smul' (r : ℝ) (n : ℕ)
    (v : Fin 2 ⊕ Y → ℂ) : cj ((r : ℂ) ^ n • v) = (r : ℂ) ^ n • cj v := by
  funext i; simp [cj, ← Complex.ofReal_pow, Complex.conj_ofReal]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem cj_ofReal_smul' (r : ℝ) (v : Fin 2 ⊕ Y → ℂ) :
    cj ((r : ℂ) • v) = (r : ℂ) • cj v := by
  simpa using cj_ofReal_pow_smul' r 1 v

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem norm_cj_le' (v : Fin 2 ⊕ Y → ℂ) :
    ‖cj v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
  rw [cj, norm_star]
  exact norm_le_pi_norm v _

section Solution

variable (D : HData Y)

@[tmio T, powerlib_foundation] private theorem c3_supp' (m : ℤ) (h : D.c3 m ≠ 0) :
    -7 ≤ m ∧ m ≤ 7 := by
  by_contra hm
  exact h (D.c3_eq_zero ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)

@[tmio T, powerlib_foundation] private theorem rhs4_eq :
    rhs4 D = D.lin D.c3 - D.a1 • D.c3 - D.a2 • D.c2 - D.a3 • D.c1 - a4 D • c0 -
      D.b1 • (fun m => cj (D.c3 (-m))) - D.b2 • (fun m => cj (D.c2 (-m))) -
      D.b3 • (fun m => cj (D.c1 (-m))) - b4 D • fun m => cj (c0 (-m)) := rfl

variable {D}

/-- **The fourth-order equation of the approximate Floquet solution**, `Z₄ = ∑ e^{jmνt} c₄(m)`:
`Z₄' = ΛZ₄ + C(t)Z₃ − a₁Z₃ − a₂Z₂ − a₃Z₁ − a₄Z₀ − b₁Z̄₃ − b₂Z̄₂ − b₃Z̄₁ − b₄Z̄₀`. -/
@[tmio T, powerlib_foundation] theorem ode_fourth (hν : D.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      D.As.map (algebraMap ℝ ℂ)).det) (t : ℝ) :
    HasDerivAt (D.ev (c4 D)) (D.Λ *ᵥ D.ev (c4 D) t + (D.modC t *ᵥ D.ev D.c3 t -
      D.a1 • D.ev D.c3 t - D.a2 • D.ev D.c2 t - D.a3 • D.ev D.c1 t - a4 D • D.ev c0 t -
      D.b1 • cj (D.ev D.c3 t) - D.b2 • cj (D.ev D.c2 t) - D.b3 • cj (D.ev D.c1 t) -
      b4 D • cj (D.ev c0 t))) t := by
  have h := D.hasDerivAt_ev_of_coeff (coeff4 hν hres) t
  rwa [rhs4_eq, D.ev_sub, D.ev_sub, D.ev_sub, D.ev_sub, D.ev_sub, D.ev_sub, D.ev_sub, D.ev_sub,
    D.ev_smul, D.ev_smul, D.ev_smul, D.ev_smul, D.ev_smul, D.ev_smul, D.ev_smul, D.ev_smul,
    D.ev_lin _ (c3_supp' D), D.ev_cj, D.ev_cj, D.ev_cj, D.ev_cj] at h

variable (D)

/-- The approximate Floquet solution to fourth order, `Z = Z₀ + εZ₁ + ε²Z₂ + ε³Z₃ + ε⁴Z₄`. -/
def zeta4 (ε t : ℝ) : Fin 2 ⊕ Y → ℂ := D.zeta ε t + (ε : ℂ) ^ 4 • D.ev (c4 D) t

/-- The exponent coefficient `a(ε) = εa₁ + ε²a₂ + ε³a₃ + ε⁴a₄`. -/
def aE4 (ε : ℝ) : ℂ := D.aE ε + (ε : ℂ) ^ 4 * a4 D

/-- The conjugate coefficient `b(ε) = εb₁ + ε²b₂ + ε³b₃ + ε⁴b₄`. -/
def bE4 (ε : ℝ) : ℂ := D.bE ε + (ε : ℂ) ^ 4 * b4 D

/-- The derivative of `zeta4`. -/
def zeta4' (ε t : ℝ) : Fin 2 ⊕ Y → ℂ :=
  D.zeta' ε t + (ε : ℂ) ^ 4 • (D.Λ *ᵥ D.ev (c4 D) t + (D.modC t *ᵥ D.ev D.c3 t -
      D.a1 • D.ev D.c3 t - D.a2 • D.ev D.c2 t - D.a3 • D.ev D.c1 t - a4 D • D.ev c0 t -
      D.b1 • cj (D.ev D.c3 t) - D.b2 • cj (D.ev D.c2 t) - D.b3 • cj (D.ev D.c1 t) -
      b4 D • cj (D.ev c0 t)))

variable {D}

@[tmio T, powerlib_foundation] theorem hasDerivAt_zeta4 (hν : D.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      D.As.map (algebraMap ℝ ℂ)).det) (ε t : ℝ) :
    HasDerivAt (zeta4 D ε) (zeta4' D ε t) t :=
  (HData.hasDerivAt_zeta hν hres ε t).add ((ode_fourth hν hres t).const_smul ((ε : ℂ) ^ 4))

variable (D)

/-- **The residual of the fourth-order solution is of fifth order**:
`Z' − (Λ + εC(t))Z + a(ε)Z + b(ε)Z̄ = ε⁵ ρ`,
`ρ = −C(t)Z₄ + ∑_{k=1}^{4} (a_k Wₖ + b_k W̄ₖ)` with the tails `W₁ = Z₄`, `W₂ = Z₃ + εZ₄`,
`W₃ = Z₂ + εZ₃ + ε²Z₄`, `W₄ = Z₁ + εZ₂ + ε²Z₃ + ε³Z₄`. -/
@[tmio T, powerlib_foundation] theorem residual4_eq (ε t : ℝ) :
    zeta4' D ε t - (D.Λ + (ε : ℂ) • D.modC t) *ᵥ zeta4 D ε t + aE4 D ε • zeta4 D ε t +
        bE4 D ε • cj (zeta4 D ε t) =
      (ε : ℂ) ^ 5 • (-(D.modC t *ᵥ D.ev (c4 D) t) + D.a1 • D.ev (c4 D) t +
        D.b1 • cj (D.ev (c4 D) t) +
        D.a2 • (D.ev D.c3 t + (ε : ℂ) • D.ev (c4 D) t) +
        D.b2 • cj (D.ev D.c3 t + (ε : ℂ) • D.ev (c4 D) t) +
        D.a3 • (D.ev D.c2 t + (ε : ℂ) • D.ev D.c3 t + (ε : ℂ) ^ 2 • D.ev (c4 D) t) +
        D.b3 • cj (D.ev D.c2 t + (ε : ℂ) • D.ev D.c3 t + (ε : ℂ) ^ 2 • D.ev (c4 D) t) +
        a4 D • (D.ev D.c1 t + (ε : ℂ) • D.ev D.c2 t + (ε : ℂ) ^ 2 • D.ev D.c3 t +
          (ε : ℂ) ^ 3 • D.ev (c4 D) t) +
        b4 D • cj (D.ev D.c1 t + (ε : ℂ) • D.ev D.c2 t + (ε : ℂ) ^ 2 • D.ev D.c3 t +
          (ε : ℂ) ^ 3 • D.ev (c4 D) t)) := by
  simp only [zeta4', zeta4, aE4, bE4, HData.zeta', HData.zeta, HData.aE, HData.bE,
    Matrix.add_mulVec, Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.mulVec_smul, cj_add',
    cj_ofReal_smul', cj_ofReal_pow_smul']
  module

end Solution

/-! ### The fifth-order bound of the residual -/

section Bounds

variable (D : HData Y)

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem norm_ofReal_pow_smul_le {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (n : ℕ) (v : Fin 2 ⊕ Y → ℂ) : ‖(ε : ℂ) ^ n • v‖ ≤ ‖v‖ := by
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hε hε1)

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem norm_ofReal_smul_le {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (v : Fin 2 ⊕ Y → ℂ) : ‖(ε : ℂ) • v‖ ≤ ‖v‖ := by
  simpa using norm_ofReal_pow_smul_le hε hε1 1 v

/-- The sum `∑_{|m| ≤ 9} (‖c₁(m)‖ + ‖c₂(m)‖ + ‖c₃(m)‖ + ‖c₄(m)‖)` of the harmonic coefficients. -/
def harmSum : ℝ :=
  (∑ m ∈ hr, ‖D.c1 m‖) + (∑ m ∈ hr, ‖D.c2 m‖) + (∑ m ∈ hr, ‖D.c3 m‖) + ∑ m ∈ hr, ‖c4 D m‖

/-- The constant of the fifth-order residual bound. -/
def resConst4 : ℝ :=
  (‖D.C‖ + ‖D.Ap‖ + ‖D.Am‖ + ‖D.a1‖ + ‖D.b1‖ + ‖D.a2‖ + ‖D.b2‖ + ‖D.a3‖ + ‖D.b3‖ + ‖a4 D‖ +
    ‖b4 D‖) * harmSum D

@[tmio T, powerlib_foundation] theorem harmSum_nonneg : 0 ≤ harmSum D := by
  unfold harmSum
  have h1 : 0 ≤ ∑ m ∈ hr, ‖D.c1 m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : 0 ≤ ∑ m ∈ hr, ‖D.c2 m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h3 : 0 ≤ ∑ m ∈ hr, ‖D.c3 m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h4 : 0 ≤ ∑ m ∈ hr, ‖c4 D m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  positivity

@[tmio T, powerlib_foundation] theorem resConst4_nonneg : 0 ≤ resConst4 D := by
  have := harmSum_nonneg D
  unfold resConst4
  positivity

/-- **The residual bound**: `‖Z' − (Λ + εC(t))Z + a(ε)Z + b(ε)Z̄‖ ≤ resConst4 · ε⁵` for
`0 ≤ ε ≤ 1` and all `t`. -/
@[tmio T, powerlib_foundation] theorem norm_residual4_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (t : ℝ) :
    ‖zeta4' D ε t - (D.Λ + (ε : ℂ) • D.modC t) *ᵥ zeta4 D ε t + aE4 D ε • zeta4 D ε t +
        bE4 D ε • cj (zeta4 D ε t)‖ ≤ resConst4 D * ε ^ 5 := by
  rw [residual4_eq, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε 5)
  have hz1 := D.norm_ev_le D.c1 t
  have hz2 := D.norm_ev_le D.c2 t
  have hz3 := D.norm_ev_le D.c3 t
  have hz4 := D.norm_ev_le (c4 D) t
  have hM := D.norm_modC_le t
  have hN1 : 0 ≤ ∑ m ∈ hr, ‖D.c1 m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hN2 : 0 ≤ ∑ m ∈ hr, ‖D.c2 m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hN3 : 0 ≤ ∑ m ∈ hr, ‖D.c3 m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hN4 : 0 ≤ ∑ m ∈ hr, ‖c4 D m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hL0 : 0 ≤ ‖D.C‖ + ‖D.Ap‖ + ‖D.Am‖ := by positivity
  have hs := norm_ofReal_smul_le (Y := Y) hε hε1
  have hp := norm_ofReal_pow_smul_le (Y := Y) hε hε1
  rw [resConst4, harmSum]
  generalize (∑ m ∈ hr, ‖D.c1 m‖) = N1 at hz1 hN1 ⊢
  generalize (∑ m ∈ hr, ‖D.c2 m‖) = N2 at hz2 hN2 ⊢
  generalize (∑ m ∈ hr, ‖D.c3 m‖) = N3 at hz3 hN3 ⊢
  generalize (∑ m ∈ hr, ‖c4 D m‖) = N4 at hz4 hN4 ⊢
  generalize D.ev D.c1 t = Z1 at hz1 ⊢
  generalize D.ev D.c2 t = Z2 at hz2 ⊢
  generalize D.ev D.c3 t = Z3 at hz3 ⊢
  generalize D.ev (c4 D) t = Z4 at hz4 ⊢
  generalize D.modC t = M at hM ⊢
  generalize ‖D.C‖ + ‖D.Ap‖ + ‖D.Am‖ = L at hM hL0 ⊢
  generalize D.a1 = a1
  generalize D.a2 = a2
  generalize D.a3 = a3
  generalize a4 D = a4
  generalize D.b1 = b1
  generalize D.b2 = b2
  generalize D.b3 = b3
  generalize b4 D = b4
  set S := N1 + N2 + N3 + N4 with hSdef
  have w1 : ‖Z4‖ ≤ S := by linarith
  have w2 : ‖Z3 + (ε : ℂ) • Z4‖ ≤ S := (norm_add_le _ _).trans (by linarith [hs Z4])
  have w3 : ‖Z2 + (ε : ℂ) • Z3 + (ε : ℂ) ^ 2 • Z4‖ ≤ S :=
    norm_add₃_le.trans (by linarith [hs Z3, hp 2 Z4])
  have w4 : ‖Z1 + (ε : ℂ) • Z2 + (ε : ℂ) ^ 2 • Z3 + (ε : ℂ) ^ 3 • Z4‖ ≤ S := by
    refine (norm_add_le _ _).trans ?_
    have := norm_add₃_le (a := Z1) (b := (ε : ℂ) • Z2) (c := (ε : ℂ) ^ 2 • Z3)
    linarith [hs Z2, hp 2 Z3, hp 3 Z4]
  have hS0 : 0 ≤ S := by positivity
  have ta : ∀ (z : ℂ) (W : Fin 2 ⊕ Y → ℂ), ‖W‖ ≤ S → ‖z • W‖ ≤ ‖z‖ * S := fun z W h => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have tb : ∀ (z : ℂ) (W : Fin 2 ⊕ Y → ℂ), ‖W‖ ≤ S → ‖z • cj W‖ ≤ ‖z‖ * S := fun z W h => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left ((norm_cj_le' W).trans h) (norm_nonneg _)
  have tM : ‖-(M *ᵥ Z4)‖ ≤ L * S := by
    rw [norm_neg]
    exact (linfty_opNorm_mulVec _ _).trans (mul_le_mul hM w1 (norm_nonneg _) hL0)
  have e1 := ta a1 _ w1
  have e2 := tb b1 _ w1
  have e3 := ta a2 _ w2
  have e4 := tb b2 _ w2
  have e5 := ta a3 _ w3
  have e6 := tb b3 _ w3
  have e7 := ta a4 _ w4
  have e8 := tb b4 _ w4
  set W2 := Z3 + (ε : ℂ) • Z4
  set W3 := Z2 + (ε : ℂ) • Z3 + (ε : ℂ) ^ 2 • Z4
  set W4 := Z1 + (ε : ℂ) • Z2 + (ε : ℂ) ^ 2 • Z3 + (ε : ℂ) ^ 3 • Z4
  have n1 := norm_add_le (-(M *ᵥ Z4) + a1 • Z4 + b1 • cj Z4 + a2 • W2 + b2 • cj W2 + a3 • W3 +
    b3 • cj W3 + a4 • W4) (b4 • cj W4)
  have n2 := norm_add_le (-(M *ᵥ Z4) + a1 • Z4 + b1 • cj Z4 + a2 • W2 + b2 • cj W2 + a3 • W3 +
    b3 • cj W3) (a4 • W4)
  have n3 := norm_add_le (-(M *ᵥ Z4) + a1 • Z4 + b1 • cj Z4 + a2 • W2 + b2 • cj W2 + a3 • W3)
    (b3 • cj W3)
  have n4 := norm_add_le (-(M *ᵥ Z4) + a1 • Z4 + b1 • cj Z4 + a2 • W2 + b2 • cj W2) (a3 • W3)
  have n5 := norm_add_le (-(M *ᵥ Z4) + a1 • Z4 + b1 • cj Z4 + a2 • W2) (b2 • cj W2)
  have n6 := norm_add_le (-(M *ᵥ Z4) + a1 • Z4 + b1 • cj Z4) (a2 • W2)
  have n7 := norm_add_le (-(M *ᵥ Z4) + a1 • Z4) (b1 • cj Z4)
  have n8 := norm_add_le (-(M *ᵥ Z4)) (a1 • Z4)
  have : (L + ‖a1‖ + ‖b1‖ + ‖a2‖ + ‖b2‖ + ‖a3‖ + ‖b3‖ + ‖a4‖ + ‖b4‖) * S =
      L * S + ‖a1‖ * S + ‖b1‖ * S + ‖a2‖ * S + ‖b2‖ * S + ‖a3‖ * S + ‖b3‖ * S + ‖a4‖ * S +
        ‖b4‖ * S := by ring
  rw [this]
  linarith

end Bounds

/-! ### The subbundle in real coordinates -/

section Core

variable (ω : ℝ) (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
  (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)

/-- The real `n × 2` approximate critical subbundle to fourth order,
`X(ε, t) = realify (V Z(ε, t))`. -/
def subX4 (ε t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ :=
  realify (modV *ᵥ zeta4 (coreData ω As A B) ε t)

/-- Its derivative. -/
def subX4' (ε t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ :=
  realify (modV *ᵥ zeta4' (coreData ω As A B) ε t)

/-- The real `2 × 2` exponent matrix to fourth order, `G(ε) = realify2 (a(ε), b(ε))`. -/
def subG4 (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  realify2 (aE4 (coreData ω As A B) ε) (bE4 (coreData ω As A B) ε)

@[tmio T, powerlib_foundation] theorem hasDerivAt_subX4 (hω : 0 < ω)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * ((ω / 2 : ℝ) : ℂ)) • (1 : Matrix Y Y ℂ) -
      As.map (algebraMap ℝ ℂ)).det) (ε t : ℝ) :
    HasDerivAt (subX4 ω As A B ε) (subX4' ω As A B ε t) t := by
  have hν : (coreData ω As A B).ν ≠ 0 := by simp [coreData]; exact hω.ne'
  exact (realV.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_zeta4 (D := coreData ω As A B) hν hres ε t) :)

/-- **The real residual of the subbundle**:
`X' − fullN(ε, t) X + X G(ε) = realify (V (Z' − (Λ + εC(t))Z + a(ε)Z + b(ε)Z̄))`. -/
@[tmio T, powerlib_foundation] theorem subX4_residual (ε t : ℝ) :
    subX4' ω As A B ε t - BlockAveraging.fullN 0 0 ω As A B 0 ε t * subX4 ω As A B ε t +
        subX4 ω As A B ε t * subG4 ω As A B ε =
      realify (modV *ᵥ (zeta4' (coreData ω As A B) ε t -
        ((coreData ω As A B).Λ + (ε : ℂ) • (coreData ω As A B).modC t) *ᵥ
          zeta4 (coreData ω As A B) ε t + aE4 (coreData ω As A B) ε •
            zeta4 (coreData ω As A B) ε t +
        bE4 (coreData ω As A B) ε • cj (zeta4 (coreData ω As A B) ε t))) := by
  set D := coreData ω As A B
  set F := BlockAveraging.fullN 0 0 ω As A B 0 ε t
  have hF : F.map (algebraMap ℝ ℂ) * modV = modV * (D.Λ + (ε : ℂ) • D.modC t) := by
    rw [← fullB_modal, ← Matrix.mul_assoc, ← Matrix.mul_assoc, modV_mul_modU, Matrix.one_mul]
  have h1 : F * subX4 ω As A B ε t =
      realify (modV *ᵥ ((D.Λ + (ε : ℂ) • D.modC t) *ᵥ zeta4 D ε t)) := by
    rw [subX4, ← realify_mulVec, Matrix.mulVec_mulVec, hF, ← Matrix.mulVec_mulVec]
  have h2 : subX4 ω As A B ε t * subG4 ω As A B ε =
      realify (modV *ᵥ (aE4 D ε • zeta4 D ε t + bE4 D ε • cj (zeta4 D ε t))) := by
    rw [subX4, subG4, ← realify_conj, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      modV_cj]
  rw [h1, h2, subX4', ← realify_sub, ← realify_add]
  congr 1
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub]
  abel

end Core

/-! ### Antiperiodicity, bounds and continuity -/

section Aux

variable (D : HData Y)

@[tmio T, powerlib_foundation] theorem zeta4_antiperiodic {T : ℝ} (hT : D.ν * T = Real.pi)
    (ε : ℝ) : zeta4 D ε T = -zeta4 D ε 0 := by
  rw [zeta4, zeta4, D.zeta_antiperiodic hT, D.ev_antiperiodic (fun m h => c4_odd m h) hT,
    smul_neg, neg_add]

@[tmio T, powerlib_foundation] theorem norm_zeta4_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (t : ℝ) : ‖zeta4 D ε t‖ ≤ (∑ m ∈ hr, ‖(c0 m : Fin 2 ⊕ Y → ℂ)‖) + harmSum D := by
  rw [zeta4, harmSum]
  have h1 := D.norm_zeta_le hε hε1 t
  have h2 := (norm_ofReal_pow_smul_le hε hε1 4 (D.ev (c4 D) t)).trans (D.norm_ev_le (c4 D) t)
  have := norm_add_le (D.zeta ε t) ((ε : ℂ) ^ 4 • D.ev (c4 D) t)
  linarith

/-- The bound of `‖a(ε)‖ + ‖b(ε)‖` per unit `ε` at fourth order. -/
def abConst4 : ℝ :=
  ‖D.a1‖ + ‖D.a2‖ + ‖D.a3‖ + ‖a4 D‖ + ‖D.b1‖ + ‖D.b2‖ + ‖D.b3‖ + ‖b4 D‖

@[tmio T, powerlib_foundation] private theorem norm_aE4_bE4_le {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) : ‖aE4 D ε‖ + ‖bE4 D ε‖ ≤ abConst4 D * ε := by
  have h2 : ε ^ 2 ≤ ε := by nlinarith
  have h3 : ε ^ 3 ≤ ε := by nlinarith [pow_le_one₀ hε hε1 (n := 2)]
  have h4 : ε ^ 4 ≤ ε := by nlinarith [pow_le_one₀ hε hε1 (n := 3)]
  have hn : ∀ (n : ℕ) (z : ℂ), ‖(ε : ℂ) ^ n * z‖ = ε ^ n * ‖z‖ := fun n z => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε]
  have hn1 : ∀ z : ℂ, ‖(ε : ℂ) * z‖ = ε * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
  have ha : ‖aE4 D ε‖ ≤ ε * ‖D.a1‖ + ε ^ 2 * ‖D.a2‖ + ε ^ 3 * ‖D.a3‖ + ε ^ 4 * ‖a4 D‖ := by
    rw [aE4, HData.aE]
    refine (norm_add_le _ _).trans ?_
    have := norm_add₃_le (a := (ε : ℂ) * D.a1) (b := (ε : ℂ) ^ 2 * D.a2)
      (c := (ε : ℂ) ^ 3 * D.a3)
    rw [hn1, hn, hn] at this
    rw [hn]
    linarith
  have hb : ‖bE4 D ε‖ ≤ ε * ‖D.b1‖ + ε ^ 2 * ‖D.b2‖ + ε ^ 3 * ‖D.b3‖ + ε ^ 4 * ‖b4 D‖ := by
    rw [bE4, HData.bE]
    refine (norm_add_le _ _).trans ?_
    have := norm_add₃_le (a := (ε : ℂ) * D.b1) (b := (ε : ℂ) ^ 2 * D.b2)
      (c := (ε : ℂ) ^ 3 * D.b3)
    rw [hn1, hn, hn] at this
    rw [hn]
    linarith
  have := mul_le_mul_of_nonneg_right h2 (norm_nonneg D.a2)
  have := mul_le_mul_of_nonneg_right h3 (norm_nonneg D.a3)
  have := mul_le_mul_of_nonneg_right h4 (norm_nonneg (a4 D))
  have := mul_le_mul_of_nonneg_right h2 (norm_nonneg D.b2)
  have := mul_le_mul_of_nonneg_right h3 (norm_nonneg D.b3)
  have := mul_le_mul_of_nonneg_right h4 (norm_nonneg (b4 D))
  rw [abConst4]
  nlinarith

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem continuous_eh' (m : ℤ) :
    Continuous (D.eh m) := by
  unfold HData.eh; fun_prop

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem continuous_ev' (c : ℤ → Fin 2 ⊕ Y → ℂ) :
    Continuous (D.ev c) :=
  continuous_finsetSum _ fun m _ => (continuous_eh' D m).smul continuous_const

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem continuous_modC' : Continuous D.modC :=
  (continuous_const.add ((continuous_eh' D 2).smul continuous_const)).add
    ((continuous_eh' D (-2)).smul continuous_const)

@[tmio T, powerlib_foundation] theorem continuous_zeta4' (ε : ℝ) :
    Continuous (zeta4' D ε) := by
  have h0 := continuous_ev' D c0
  have h1 := continuous_ev' D D.c1
  have h2 := continuous_ev' D D.c2
  have h3 := continuous_ev' D D.c3
  have h4 := continuous_ev' D (c4 D)
  have hM := continuous_modC' D
  have hcj : Continuous (cj : (Fin 2 ⊕ Y → ℂ) → (Fin 2 ⊕ Y → ℂ)) :=
    continuous_pi fun i => (continuous_apply _).star
  have hmv : ∀ {f : ℝ → Fin 2 ⊕ Y → ℂ}, Continuous f →
      Continuous fun t => D.modC t *ᵥ f t := fun hf => hM.matrix_mulVec hf
  have hΛ : ∀ {f : ℝ → Fin 2 ⊕ Y → ℂ}, Continuous f →
      Continuous fun t => D.Λ *ᵥ f t := fun hf => continuous_const.matrix_mulVec hf
  have m0 := hmv h0
  have m1 := hmv h1
  have m2 := hmv h2
  have m3 := hmv h3
  have l0 := hΛ h0
  have l1 := hΛ h1
  have l2 := hΛ h2
  have l3 := hΛ h3
  have l4 := hΛ h4
  unfold zeta4' HData.zeta'
  fun_prop

end Aux

/-! ## The quartic Taylor polynomial of the exponent and the one-period map -/

/-- The quartic Taylor polynomial `I + tG + t²G²/2 + t³G³/6 + t⁴G⁴/24` of `e^{tG}`. -/
def ypoly4 (G : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ypoly G t + (t ^ 4 / 24) • (G * G * G * G)

/-- Its derivative `G + tG² + t²G³/2 + t³G⁴/6`. -/
def ypoly4' (G : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ypoly' G t + (t ^ 3 / 6) • (G * G * G * G)

@[tmio T, powerlib_foundation] theorem hasDerivAt_ypoly4 (G : Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ) : HasDerivAt (ypoly4 G) (ypoly4' G t) t := by
  have h4 : HasDerivAt (fun t : ℝ => t ^ 4 / 24) (t ^ 3 / 6) t := by
    convert (hasDerivAt_pow 4 t).div_const 24 using 1; push_cast; ring
  exact (hasDerivAt_ypoly G t).add (h4.smul_const (G * G * G * G))

@[tmio T, powerlib_foundation] theorem ypoly4'_sub (G : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    ypoly4' G t - ypoly4 G t * G = -((t ^ 4 / 24) • (G * G * G * G * G)) := by
  simp only [ypoly4, ypoly4', ypoly, ypoly', Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  abel

@[tmio T, powerlib_foundation] theorem norm_ypoly4_le (G : Matrix (Fin 2) (Fin 2) ℝ) {t : ℝ}
    (ht : 0 ≤ t) : ‖ypoly4 G t‖ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + t * ‖G‖ +
      t ^ 2 / 2 * ‖G‖ ^ 2 + t ^ 3 / 6 * ‖G‖ ^ 3 + t ^ 4 / 24 * ‖G‖ ^ 4 := by
  have hG4 : ‖G * G * G * G‖ ≤ ‖G‖ ^ 4 := by
    calc ‖G * G * G * G‖ ≤ ‖G * G * G‖ * ‖G‖ := linfty_opNorm_mul _ _
      _ ≤ (‖G * G‖ * ‖G‖) * ‖G‖ := by gcongr; exact linfty_opNorm_mul _ _
      _ ≤ ((‖G‖ * ‖G‖) * ‖G‖) * ‖G‖ := by gcongr; exact linfty_opNorm_mul _ _
      _ = ‖G‖ ^ 4 := by ring
  have h := norm_ypoly_le G ht
  have e := norm_add_le (ypoly G t) ((t ^ 4 / 24) • (G * G * G * G))
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at e
  have := mul_le_mul_of_nonneg_left hG4 (show 0 ≤ t ^ 4 / 24 by positivity)
  rw [ypoly4]
  linarith

/-! ### The one-period map along the fourth-order subbundle -/

section Monodromy

variable {ω : ℝ} (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
  (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)

@[tmio T, powerlib_foundation] private theorem norm_fullB_le' {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (t : ℝ) : ‖BlockAveraging.fullN 0 0 ω As A B 0 ε t‖ ≤
      ‖(fromBlocks (complexSymm 0 (ω / 2)) 0 0 As : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ +
        ‖A‖ + ‖B‖ := by
  have e : BlockAveraging.fullN 0 0 ω As A B 0 ε t = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As +
      ε • TwoToOne.modReal A ω t + ε • B := by
    simp [BlockAveraging.fullN, add_assoc]
  rw [e]
  refine norm_add₃_le.trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hε]
  have h1 := mul_le_mul hε1 (norm_modN_le A ω t) (norm_nonneg _) zero_le_one
  have h2 := mul_le_mul_of_nonneg_right hε1 (norm_nonneg B)
  linarith

/-- **The fourth-order subbundle is invariant over one period up to `O(ε⁵)`**: with
`T = 2π/ω`, `Φ` the monodromy of `fullN 0 0 ω A_s A₁ B 0 ε`, `X₀ = X(ε, 0)` and `G = G(ε)`
(`subX4`, `subG4`), `‖Φ X₀ + X₀ (I + TG + T²G²/2 + T³G³/6 + T⁴G⁴/24)‖ ≤ C ε⁵` for
`0 < ε ≤ 1` (the subbundle is antiperiodic, `X(ε, T) = −X₀`; variation of constants along
`X(ε, t) ypoly4 G t`, whose residual is `realify (V ρ) · ypoly4 G t − (t⁴/24) X G⁵`). -/
@[tmio T, powerlib_foundation] theorem subX4_monodromy (hω : 0 < ω)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 →
      ‖Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) (2 * Real.pi / ω) 0 *
          subX4 ω As A B ε 0 + subX4 ω As A B ε 0 * ypoly4 (subG4 ω As A B ε) (2 * Real.pi / ω)‖ ≤
        C * ε ^ 5 := by
  set D := coreData ω As A B with hD
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  have hres := resolvent_of_spectralRadius hω hρ
  have hνT : D.ν * T = Real.pi := by simp only [hD, coreData, hTdef]; field_simp
  set KV := ‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖
  set Kz := (∑ m ∈ hr, ‖(c0 m : Fin 2 ⊕ Y → ℂ)‖) + harmSum D
  have hKz : 0 ≤ Kz := by
    have := Finset.sum_nonneg (s := hr) fun m _ => norm_nonneg (c0 m : Fin 2 ⊕ Y → ℂ)
    have := harmSum_nonneg D
    positivity
  set KX := 2 * (KV * Kz)
  set KG := 2 * abConst4 D
  have hKG : 0 ≤ KG := by simp only [KG, abConst4]; positivity
  set KY := ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + T * KG + T ^ 2 / 2 * KG ^ 2 + T ^ 3 / 6 * KG ^ 3 +
    T ^ 4 / 24 * KG ^ 4
  set Kρ := 2 * (KV * resConst4 D)
  set L := ‖(fromBlocks (complexSymm 0 (ω / 2)) 0 0 As : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ +
    ‖A‖ + ‖B‖
  set K := Kρ * KY + T ^ 4 / 24 * (KX * KG ^ 5)
  have hK : 0 ≤ K := by
    have := resConst4_nonneg D
    positivity
  refine ⟨T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (L * T)) * K,
    by positivity, fun ε hε hε1 => ?_⟩
  set G := subG4 ω As A B ε with hGdef
  have hGε : ‖G‖ ≤ KG * ε := by
    refine (norm_realify2_le _ _).trans ?_
    have := norm_aE4_bE4_le D hε.le hε1
    simp only [KG]; nlinarith
  have hG1 : ‖G‖ ≤ KG := hGε.trans (by nlinarith)
  have hX : ∀ t, ‖subX4 ω As A B ε t‖ ≤ KX := fun t => by
    refine (norm_realify_le _).trans ?_
    have := (linfty_opNorm_mulVec modV (zeta4 D ε t)).trans
      (mul_le_mul_of_nonneg_left (norm_zeta4_le D hε.le hε1 t) (norm_nonneg _))
    simp only [KX]; linarith
  have hY : ∀ t ∈ Icc 0 T, ‖ypoly4 G t‖ ≤ KY := fun t ht => by
    refine (norm_ypoly4_le G ht.1).trans ?_
    have h1 := mul_le_mul ht.2 hG1 (norm_nonneg _) hT.le
    have h2 := mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 2) (pow_le_pow_left₀ (norm_nonneg _) hG1 2)
      (by positivity) (by positivity)
    have h3 := mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 3) (pow_le_pow_left₀ (norm_nonneg _) hG1 3)
      (by positivity) (by positivity)
    have h4 := mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 4) (pow_le_pow_left₀ (norm_nonneg _) hG1 4)
      (by positivity) (by positivity)
    simp only [KY]
    nlinarith
  set Z : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ := fun t => subX4 ω As A B ε t * ypoly4 G t with hZdef
  set Z' : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ :=
    fun t => subX4' ω As A B ε t * ypoly4 G t + subX4 ω As A B ε t * ypoly4' G t with hZ'def
  have hZ : ∀ t, HasDerivAt Z (Z' t) t := fun t => by
    have h := ContinuousLinearMap.hasDerivAt_of_bilinear (B := mulR)
      (fun _ => hasDerivAt_subX4 ω As A B hω hres ε t) (fun _ => hasDerivAt_ypoly4 G t)
    refine h.congr_deriv ?_
    show subX4 ω As A B ε t * ypoly4' G t + subX4' ω As A B ε t * ypoly4 G t = Z' t
    rw [hZ'def]; abel_nf
  have hXc : Continuous (subX4 ω As A B ε) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_subX4 ω As A B hω hres ε t).continuousAt
  have hX'c : Continuous (subX4' ω As A B ε) := realV.continuous.comp (continuous_zeta4' D ε)
  have hYc : Continuous (ypoly4 G) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_ypoly4 G t).continuousAt
  have hY'c : Continuous (ypoly4' G) := by unfold ypoly4' ypoly'; fun_prop
  have hZ'c : Continuous Z' := (hX'c.matrix_mul hYc).add (hXc.matrix_mul hY'c)
  have hδ : ∀ t ∈ Icc 0 T, ‖Z' t - BlockAveraging.fullN 0 0 ω As A B 0 ε t * Z t‖ ≤ K * ε ^ 5 := by
    intro t ht
    have hcomm : G * ypoly4 G t = ypoly4 G t * G := by
      simp only [ypoly4, ypoly, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    have e : Z' t - BlockAveraging.fullN 0 0 ω As A B 0 ε t * Z t =
        (subX4' ω As A B ε t - BlockAveraging.fullN 0 0 ω As A B 0 ε t * subX4 ω As A B ε t +
          subX4 ω As A B ε t * G) * ypoly4 G t +
        subX4 ω As A B ε t * (ypoly4' G t - ypoly4 G t * G) := by
      simp only [hZ'def, hZdef, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
        hcomm]
      abel
    rw [e, ypoly4'_sub, subX4_residual]
    have hr1 := (norm_realify_le _).trans (mul_le_mul_of_nonneg_left
      ((linfty_opNorm_mulVec modV _).trans (mul_le_mul_of_nonneg_left
        (norm_residual4_le D hε.le hε1 t) (norm_nonneg _))) zero_le_two)
    have hG5 : ‖G * G * G * G * G‖ ≤ (KG * ε) ^ 5 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hGε 5
      refine le_trans ?_ this
      calc ‖G * G * G * G * G‖ ≤ ‖G * G * G * G‖ * ‖G‖ := linfty_opNorm_mul _ _
        _ ≤ (‖G * G * G‖ * ‖G‖) * ‖G‖ := by gcongr; exact linfty_opNorm_mul _ _
        _ ≤ ((‖G * G‖ * ‖G‖) * ‖G‖) * ‖G‖ := by gcongr; exact linfty_opNorm_mul _ _
        _ ≤ (((‖G‖ * ‖G‖) * ‖G‖) * ‖G‖) * ‖G‖ := by gcongr; exact linfty_opNorm_mul _ _
        _ = ‖G‖ ^ 5 := by ring
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (linfty_opNorm_mul _ _) (linfty_opNorm_mul _ _)).trans ?_
    have ht0 : (0 : ℝ) ≤ t ^ 4 / 24 := div_nonneg (pow_nonneg ht.1 4) (by norm_num)
    have hT0 : (0 : ℝ) ≤ T ^ 4 / 24 := div_nonneg (pow_nonneg hT.le 4) (by norm_num)
    rw [norm_neg, norm_smul, Real.norm_of_nonneg ht0]
    have hYt := hY t ht
    have hXt := hX t
    have ht4 : t ^ 4 / 24 ≤ T ^ 4 / 24 := by
      have := pow_le_pow_left₀ ht.1 ht.2 4; linarith
    have hKρ : 0 ≤ Kρ := by have := resConst4_nonneg D; positivity
    have a1 : ‖realify (modV *ᵥ (zeta4' (coreData ω As A B) ε t -
        ((coreData ω As A B).Λ + (ε : ℂ) • (coreData ω As A B).modC t) *ᵥ
          zeta4 (coreData ω As A B) ε t + aE4 (coreData ω As A B) ε •
            zeta4 (coreData ω As A B) ε t +
        bE4 (coreData ω As A B) ε • cj (zeta4 (coreData ω As A B) ε t)))‖ ≤ Kρ * ε ^ 5 := by
      simp only [Kρ]; linarith
    have a2 := mul_le_mul a1 hYt (norm_nonneg _) (by positivity)
    have a3 : ‖subX4 ω As A B ε t‖ * (t ^ 4 / 24 * ‖G * G * G * G * G‖) ≤
        KX * (T ^ 4 / 24 * (KG * ε) ^ 5) :=
      mul_le_mul hXt (mul_le_mul ht4 hG5 (norm_nonneg _) hT0)
        (mul_nonneg ht0 (norm_nonneg _)) ((norm_nonneg _).trans hXt)
    have : K * ε ^ 5 = Kρ * ε ^ 5 * KY + KX * (T ^ 4 / 24 * (KG * ε) ^ 5) := by
      simp only [K]; ring
    linarith
  have hvoc := norm_sub_transition_le (BlockAveraging.continuous_fullN 0 0 ω As A B 0 ε
      continuous_const)
    (fun t => norm_fullB_le' As A B (ω := ω) hε.le hε1 t) hZ hZ'c hT.le hδ
  have hZ0 : Z 0 = subX4 ω As A B ε 0 := by
    simp [hZdef, ypoly4, ypoly]
  have hZT : Z T = -(subX4 ω As A B ε 0 * ypoly4 G T) := by
    simp only [hZdef, subX4]
    rw [zeta4_antiperiodic D hνT, Matrix.mulVec_neg]
    have : realify (-(modV *ᵥ zeta4 D ε 0)) = -realify (modV *ᵥ zeta4 D ε 0) := by
      ext i j; fin_cases j <;> simp [realify]
    rw [this, Matrix.neg_mul]
  rw [hZ0, hZT] at hvoc
  rw [Periodic.monodromy, zero_add]
  calc _ = ‖-(subX4 ω As A B ε 0 * ypoly4 G T) -
        Periodic.transition (BlockAveraging.fullN 0 0 ω As A B 0 ε) T 0 * subX4 ω As A B ε 0‖ := by
          rw [← norm_neg]; congr 1; abel
    _ ≤ _ := hvoc
    _ = _ := by ring

end Monodromy

/-! ## The subbundle at `t = 0` and the exponent as a polynomial in `ε` -/

section Basis

variable {ω : ℝ} (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
  (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)

@[tmio T, powerlib_foundation] private theorem realify_modV_single' :
    realify (modV *ᵥ (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Y → ℂ)) =
      Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  ext (i | i) j
  · fin_cases i <;> fin_cases j <;> simp [realify, modV, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.fromRows_apply_inl]
  · fin_cases j <;> simp [realify, modV, Matrix.fromRows_apply_inr]

/-- **The fourth-order subbundle at `t = 0`**: `X(ε, 0) = [I; 0] + O(ε)`. -/
@[tmio T, powerlib_foundation] theorem subX4_zero :
    ∃ c, 0 ≤ c ∧ ∀ ε, 0 ≤ ε → ε ≤ 1 →
      ‖subX4 ω As A B ε 0 - Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0‖ ≤ c * ε := by
  set D := coreData ω As A B
  have hN := harmSum_nonneg D
  refine ⟨2 * (‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ * harmSum D), by positivity,
    fun ε hε hε1 => ?_⟩
  have h0 : D.ev c0 0 = Pi.single (Sum.inl 0) 1 := by
    rw [HData.ev, Finset.sum_eq_single (1 : ℤ)]
    · simp [HData.eh, c0]
    · intro m _ hm; simp [c0, hm]
    · intro h; exact absurd (by simp [hr] : (1 : ℤ) ∈ hr) h
  have e : subX4 ω As A B ε 0 - Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 =
      realify (modV *ᵥ ((ε : ℂ) • D.ev D.c1 0 + (ε : ℂ) ^ 2 • D.ev D.c2 0 +
        (ε : ℂ) ^ 3 • D.ev D.c3 0 + (ε : ℂ) ^ 4 • D.ev (c4 D) 0)) := by
    rw [subX4, ← realify_modV_single', ← realify_sub, ← Matrix.mulVec_sub, zeta4, HData.zeta, h0]
    congr 2
    abel
  rw [e]
  refine (norm_realify_le _).trans ?_
  have h1 := D.norm_ev_le D.c1 0
  have h2 := D.norm_ev_le D.c2 0
  have h3 := D.norm_ev_le D.c3 0
  have h4 := D.norm_ev_le (c4 D) 0
  have hv : ‖(ε : ℂ) • D.ev D.c1 0 + (ε : ℂ) ^ 2 • D.ev D.c2 0 + (ε : ℂ) ^ 3 • D.ev D.c3 0 +
      (ε : ℂ) ^ 4 • D.ev (c4 D) 0‖ ≤ ε * harmSum D := by
    refine (norm_add_le _ _).trans ?_
    have := norm_add₃_le (a := (ε : ℂ) • D.ev D.c1 0) (b := (ε : ℂ) ^ 2 • D.ev D.c2 0)
      (c := (ε : ℂ) ^ 3 • D.ev D.c3 0)
    rw [norm_smul, norm_smul, norm_smul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hε] at this
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε]
    have e2 : ε ^ 2 ≤ ε := by nlinarith
    have e3 : ε ^ 3 ≤ ε := by nlinarith [pow_le_one₀ hε hε1 (n := 2)]
    have e4 : ε ^ 4 ≤ ε := by nlinarith [pow_le_one₀ hε hε1 (n := 3)]
    have a1 := mul_le_mul_of_nonneg_left h1 hε
    have a2 := mul_le_mul e2 h2 (norm_nonneg _) hε
    have a3 := mul_le_mul e3 h3 (norm_nonneg _) hε
    have a4' := mul_le_mul e4 h4 (norm_nonneg _) hε
    rw [harmSum]
    nlinarith
  have := (linfty_opNorm_mulVec modV _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  nlinarith

end Basis

/-- The exponent coefficients in Horner form, `G₁ + ε(G₂ + ε(G₃ + εG₄))`. -/
def gpoly (G₁ G₂ G₃ G₄ : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  G₁ + ε • (G₂ + ε • (G₃ + ε • G₄))

/-- The quotient `(ypoly4 (εg) T − I)/ε = Tg + ε(T²g²/2 + ε(T³g³/6 + εT⁴g⁴/24))`. -/
def hpoly (T : ℝ) (g : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  T • g + ε • ((T ^ 2 / 2) • (g * g) + ε • ((T ^ 3 / 6) • (g * g * g) +
    ε • ((T ^ 4 / 24) • (g * g * g * g))))

/-- **The quartic Taylor polynomial of `e^{TεG}`**: `ypoly4 (εg) T = I + ε hpoly T g ε`. -/
@[tmio T, powerlib_foundation] theorem ypoly4_smul (g : Matrix (Fin 2) (Fin 2) ℝ) (T ε : ℝ) :
    ypoly4 (ε • g) T = 1 + ε • hpoly T g ε := by
  simp only [ypoly4, ypoly, hpoly, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  module

/-- The exponent matrix of the fourth-order subbundle is `ε G̃(ε)`,
`G̃ = G₁ + ε(G₂ + ε(G₃ + εG₄))`, `G_k = realify2 (a_k, b_k)`. -/
@[tmio T, powerlib_foundation] theorem subG4_eq (ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (ε : ℝ) :
    subG4 ω As A B ε = ε • gpoly (realify2 (coreData ω As A B).a1 (coreData ω As A B).b1)
      (realify2 (coreData ω As A B).a2 (coreData ω As A B).b2)
      (realify2 (coreData ω As A B).a3 (coreData ω As A B).b3)
      (realify2 (a4 (coreData ω As A B)) (b4 (coreData ω As A B))) ε := by
  have e2r : ((ε : ℂ) ^ 2).re = ε ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have e2i : ((ε : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  have e3r : ((ε : ℂ) ^ 3).re = ε ^ 3 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have e3i : ((ε : ℂ) ^ 3).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  have e4r : ((ε : ℂ) ^ 4).re = ε ^ 4 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have e4i : ((ε : ℂ) ^ 4).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [subG4, aE4, bE4, HData.aE, HData.bE, realify2, gpoly, e2r, e2i, e3r, e3i, e4r,
      e4i] <;> ring

/-- The `ε⁴` Taylor coefficient of `I + TG + T²G²/2 + T³G³/6 + T⁴G⁴/24`
(`G = εG₁ + ε²G₂ + ε³G₃ + ε⁴G₄`): `T G₄ + T²(G₁G₃ + G₂² + G₃G₁)/2 +
T³(G₁²G₂ + G₁G₂G₁ + G₂G₁²)/6 + T⁴G₁⁴/24`. -/
def taylorN4 (T : ℝ) (G₁ G₂ G₃ G₄ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  T • G₄ + (T ^ 2 / 2) • (G₁ * G₃ + G₂ * G₂ + G₃ * G₁) +
    (T ^ 3 / 6) • (G₁ * G₁ * G₂ + G₁ * G₂ * G₁ + G₂ * G₁ * G₁) + (T ^ 4 / 24) • (G₁ * G₁ * G₁ * G₁)

/-- **The fourth-order Taylor quantity through the invariants of the exponent.** For `2 × 2`
matrices `G₁ … G₄` with `d₀ = det G₁`, `d₁ = mixedDet(G₁, G₂)`,
`d₂ = det G₂ + mixedDet(G₁, G₃)`, `d₃ = mixedDet(G₂, G₃) + mixedDet(G₁, G₄)` (the coefficients of
`det(G₁ + εG₂ + ε²G₃ + ε³G₄)`) and `t_k = tr G_{k+1}`:
`mixedDet(N, N₃) + T mixedDet(G₁, N₄) = T²d₃ + T³(d₂t₀ + d₁t₁ + d₀t₂)/2 +
T⁴(d₁t₀²/6 − d₀d₁/6 + d₀t₀t₁/3) + T⁵d₀t₀(t₀² − d₀)/24` (`N = taylorN`, `N₃ = taylorN3`,
`N₄ = taylorN4`). On `d₀ = d₁ = d₂ = 0` it is `T² d₃`. -/
@[tmio T, powerlib_foundation] theorem taylor_fourth_closed_form (T : ℝ)
    (G₁ G₂ G₃ G₄ : Matrix (Fin 2) (Fin 2) ℝ) :
    mixedDet (taylorN T G₁ G₂) (taylorN3 T G₁ G₂ G₃) + T * mixedDet G₁ (taylorN4 T G₁ G₂ G₃ G₄) =
      T ^ 2 * (mixedDet G₂ G₃ + mixedDet G₁ G₄) +
        T ^ 3 * ((G₂.det + mixedDet G₁ G₃) * G₁.trace + mixedDet G₁ G₂ * G₂.trace +
          G₁.det * G₃.trace) / 2 +
        T ^ 4 * (mixedDet G₁ G₂ * G₁.trace ^ 2 / 6 - G₁.det * mixedDet G₁ G₂ / 6 +
          G₁.det * G₁.trace * G₂.trace / 3) +
        T ^ 5 * G₁.det * G₁.trace * (G₁.trace ^ 2 - G₁.det) / 24 := by
  simp only [taylorN, taylorN3, taylorN4, mixedDet, Matrix.det_fin_two, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **The decisive fourth-order quantity** of the harmonic recursion:
`fourthK = 2 Re(a₂ā₃ − b₂b̄₃) + 2 Re(a₁ā₄ − b₁b̄₄) = mixedDet(G₂, G₃) + mixedDet(G₁, G₄)`
(`G_k = realify2 (a_k, b_k)`), the `ε³` coefficient of `det(G₁ + εG₂ + ε²G₃ + ε³G₄)`. -/
def fourthK (D : HData Y) : ℝ :=
  2 * (D.a2.re * D.a3.re + D.a2.im * D.a3.im) - 2 * (D.b2.re * D.b3.re + D.b2.im * D.b3.im) +
    2 * (D.a1.re * (a4 D).re + D.a1.im * (a4 D).im) -
    2 * (D.b1.re * (b4 D).re + D.b1.im * (b4 D).im)

/-- **The fourth-order Taylor quantity of the harmonic recursion in closed form.** With
`G_k = realify2 (a_k, b_k)` and `δ = |a₁|² − |b₁|²`:
`mixedDet(N, N₃) + T mixedDet(G₁, N₄) = T² fourthK + T³(thirdK Re a₁ + 2 secondM Re a₂ +
δ Re a₃) + T⁴(4 secondM (Re a₁)²/3 − δ secondM/3 + 4δ Re a₁ Re a₂/3) +
T⁵ δ Re a₁ (4 (Re a₁)² − δ)/12`. -/
@[tmio T, powerlib_foundation] theorem taylor_fourth_harmonic (D : HData Y) (T : ℝ) :
    mixedDet (taylorN T (realify2 D.a1 D.b1) (realify2 D.a2 D.b2))
        (taylorN3 T (realify2 D.a1 D.b1) (realify2 D.a2 D.b2) (realify2 D.a3 D.b3)) +
      T * mixedDet (realify2 D.a1 D.b1) (taylorN4 T (realify2 D.a1 D.b1) (realify2 D.a2 D.b2)
        (realify2 D.a3 D.b3) (realify2 (a4 D) (b4 D))) =
      T ^ 2 * fourthK D +
        T ^ 3 * (thirdK D * D.a1.re + 2 * secondM D * D.a2.re +
          (‖D.a1‖ ^ 2 - ‖D.b1‖ ^ 2) * D.a3.re) +
        T ^ 4 * (4 * secondM D * D.a1.re ^ 2 / 3 - (‖D.a1‖ ^ 2 - ‖D.b1‖ ^ 2) * secondM D / 3 +
          4 * (‖D.a1‖ ^ 2 - ‖D.b1‖ ^ 2) * D.a1.re * D.a2.re / 3) +
        T ^ 5 * (‖D.a1‖ ^ 2 - ‖D.b1‖ ^ 2) * D.a1.re *
          (4 * D.a1.re ^ 2 - (‖D.a1‖ ^ 2 - ‖D.b1‖ ^ 2)) / 12 := by
  rw [taylor_fourth_closed_form, det_realify2, det_realify2, trace_realify2, trace_realify2,
    trace_realify2, mixedDet_realify2, mixedDet_realify2, mixedDet_realify2, mixedDet_realify2]
  simp only [fourthK, thirdK, secondM, Complex.sq_norm, Complex.normSq_apply]
  ring


end powerlib.ParametricResonance.BlockFourthOrderClosedForm
