import theorem.ParametricResonance.BlockThirdOrderClosedForm

/-! # Graded harmonic data: the harmonic recursion when every order of `ε` is modulated

A variational matrix along a forced orbit carries modulated terms at every order,
`Λ + ∑_g ε^{g+1} M_g(t)`, and its first-order data may couple the stable block to the critical
pair. This file builds the approximate critical Floquet subbundle of such graded data, with every
grade a trigonometric polynomial `M_g(t) = ∑_{|h| ≤ L} e^{j2hνt} K_{g,h}` in complex modal
coordinates. A block core whose modulation is first order in `ε`
(`Λ + ε(C + A₊ e^{jωt} + A₋ e^{−jωt})`) is the case of one grade with `L = 1`
(`BlockAllOrdersHarmonic.ofHData`, `theorem/ParametricResonance/BlockAllOrdersHarmonic.lean`).

* Harmonic sums over `|m| ≤ R` (`hR`, `evR`, `evR_cj`, `hasDerivAt_evR_of_coeff`,
  `evR_antiperiodic`), the Taylor polynomial `ypolyS N G t = ∑_{k ≤ N} tᵏGᵏ/k!` of `e^{tG}`
  (`hasDerivAt_ypolyS`, `ypolyS'_sub`, `norm_ypolyS_le`) and `ypolyS N (εg) T = I + ε hS N T g ε`
  with `hS = T g QS`, `QS(0) = I` (`ypolyS_smul`, `hS_eq_mul`, `QS_zero`).
* The harmonic recursion for any grade actions `lin_g` (`driveL`, `aL`, `bL`, `rhsL`, `cL`; also
  used over all harmonics by `CoupledUnboundedLimits.IData`), and the graded recursion (`GData`,
  `GData.linG`, `GData.cG`, `GData.aG`, `GData.bG`, `GData.rhsG`): `c₀ = e_p` at `m = 1`, the
  forcing of order `n`
  `d_n(m) = ∑_{g ≤ n} ∑_{|h| ≤ L} K_{g,h} c_{n−g}(m − 2h)`, `a_{n+1} = d_n(1)_p`,
  `b_{n+1} = d_n(−1)_q` and
  `c_{n+1}(m) = solve m (d_n(m) − ∑_{j ≤ n+1} (a_j c_{n+1−j}(m) + b_j cj c_{n+1−j}(−m)))`
  (`cG_succ`); `(jmν − Λ) c_{n+1}(m) = rhs_n(m)` (`coeffG`); `c_n` has odd harmonics
  `|m| ≤ 2Ln + 1` (`cG_eq_zero`). `solve`, the resolvents `(jmν − A_s)⁻¹` and `Λ` are those of
  `BlockThirdOrderClosedForm.HData` (`GData.base`).
* Harmonic sums and the equations of each order (`modK`, `evR_linG`, `ode_G`, `ode_G_zero`).
* The graded solution of order `N`, `Z = ∑_{k ≤ N} εᵏ Z_k`, `a(ε) = ∑ εᵏ a_k`, `b(ε) = ∑ εᵏ b_k`
  (`zetaG`, `aEG`, `bEG`, `hasDerivAt_zetaG`) for the system with `M ≥ N` grades
  `modM M ε t = Λ + ∑_{g < M} ε^{g+1} M_g(t)`: its residual is
  `−∑_{g < M} ∑_{N−g ≤ i ≤ N} ε^{g+1+i} M_g Z_i + ∑_{j ≤ N} ∑_{N+1−j ≤ i ≤ N} ε^{j+i}(a_j Z_i +
  b_j Z̄_i)` (`residualG_eq`), of norm `≤ resConstG N M · εᴺ⁺¹` (`norm_residualG_le`).
* The real subbundle of order `N` (`subXG`, `subGG = ε gG`, `subGG_eq`, `subXG_residual`) for
  every real system `𝒜(ε, t)` whose complex modal form `modU 𝒜 modV` is `modM M ε t`, `M ≥ N`
  (`norm_of_modal`, `continuous_of_modal`): `‖Φ X(ε, 0) + X(ε, 0) ypolyS N G T‖ ≤ C εᴺ⁺¹`
  (`subXG_monodromy`, `ν T = π`) and `X(ε, 0) = [I; 0] + O(ε)` (`subXG_zero`).

Scope.
* Generic: graded harmonic data on `Fin 2 ⊕ Y` (`Y` finite), finitely many harmonics `|h| ≤ L`
  per grade, every order `n`; the system may carry more grades than the order (`M ≥ N`).
* The construction is asymptotic at each order; the convergence of the harmonic series is not
  claimed.
* Generic mathematics; no model family.

Source: the open items of `theorem/ParametricResonance/BlockFourthOrderClosedForm.lean` (the
harmonic recursion at fifth and higher order) and of
`theorem/ParametricResonance/TwoStateThirdOrder.lean` (first-order data coupling the stable block
to the pair), the wave-11 and wave-14 questions of this library; the reduction of a linear
periodic system to an invariant (Floquet) subbundle by a near-identity harmonic transformation
(Yakubovich–Starzhinskii, *Linear Differential Equations with Periodic Coefficients*;
Nayfeh–Mook, *Nonlinear Oscillations*, Ch. 5); `BlockThirdOrderClosedForm.HData.solve_spec`,
`BlockThirdOrderClosedForm.norm_sub_transition_le`, `LTI.norm_map_algebraMap`,
`Finset.sum_range_diag_flip`, `Real.sum_le_exp_of_nonneg`.

Results.
* `hR`, `sum_hR_shift`, `evR`, `evR_add`, `evR_sub`, `evR_smul`, `evR_sum`, `evR_mulVec`,
  `evR_cj`, `hasDerivAt_evR`, `hasDerivAt_evR_of_coeff`, `norm_evR_le`, `evR_antiperiodic`,
  `continuous_evR` — harmonic sums.
* `ypolyS`, `ypolyS'`, `hasDerivAt_ypolyS`, `ypolyS'_sub`, `ypolyS_comm`, `norm_ypolyS_le`,
  `realify2_add'`, `realify2_ofReal_mul`, `realify2_sum`, `hS`, `QS`, `ypolyS_smul`,
  `hS_eq_mul`, `QS_zero` — the Taylor polynomial of the exponent.
* `driveL`, `aL`, `bL`, `rhsL`, `cL`, `driveL_congr`, `rhsL_congr`, `driveL_two`,
  `driveL_three`, `cL_zero`, `cL_succ` — the harmonic recursion for any grade actions.
* `GData`, `GData.base`, `GData.linG`, `GData.cG`, `GData.aG`, `GData.bG`, `GData.rhsG`,
  `GData.cG_zero`, `GData.cG_succ`, `GData.rhsG_zero`, `GData.rhsG_one`, `GData.rhsG_two`,
  `GData.cG_eq_zero`, `GData.coeffG`, `GData.coeffG_zero` — the graded recursion.
* `GData.modK`, `GData.evR_linG`, `GData.ode_G`, `GData.ode_G_zero` — harmonic sums and the
  equations of each order.
* `GData.ZG`, `GData.zetaG`, `GData.aEG`, `GData.bEG`, `GData.modM`, `GData.zetaG'`,
  `GData.hasDerivAt_zetaG`, `GData.residualG_eq`, `GData.nK`, `GData.NZG`, `GData.resConstG`,
  `GData.norm_modK_le`, `GData.nK_nonneg`, `GData.NZG_nonneg`, `GData.resConstG_nonneg`,
  `GData.norm_residualG_le`, `GData.abConstG`, `GData.norm_aEG_bEG_le`, `GData.norm_zetaG_le`,
  `GData.zetaG_antiperiodic`, `GData.continuous_modK`, `GData.continuous_zetaG'` — the solution
  of order `N`.
* `GData.subXG`, `GData.subXG'`, `GData.subGG`, `GData.hasDerivAt_subXG`,
  `GData.subXG_residual`, `GData.norm_of_modal`, `GData.continuous_of_modal`,
  `GData.subXG_monodromy`, `GData.subXG_zero`, `GData.gG`, `GData.subGG_eq` — the subbundle of
  order `N`.

Corrections.
None: an extension (every order, and graded modulation, of the harmonic recursion of
`BlockThirdOrderClosedForm`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.GradedHarmonic

open Matrix Complex Set Filter Topology Finset
open scoped Matrix.Norms.Operator
open Transform (complexSymm)
open BlockThirdOrderClosedForm

/-- **Graded harmonic data**: half the pump frequency `ν`, the stable block `A_s`, a harmonic
bound `L` and the coefficients `K g h` of `ε^{g+1} e^{j2hνt}` (`|h| ≤ L`) of the modulation in
complex modal coordinates. -/
structure GData (Y : Type*) where
  /-- Half the pump frequency. -/
  ν : ℝ
  /-- The stable block. -/
  As : Matrix Y Y ℝ
  /-- The harmonic bound of every grade. -/
  L : ℕ
  /-- The coefficient of `ε^{g+1} e^{j2hνt}` in modal coordinates. -/
  K : ℕ → ℤ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## Harmonic sums over `|m| ≤ R` -/

/-- The range `−R ≤ m ≤ R` of the harmonic sums. -/
def hR (R : ℕ) : Finset ℤ := Finset.Icc (-(R : ℤ)) R

omit [Fintype Y] [DecidableEq Y] in
/-- Shifting the index of a sum over `|m| ≤ R` whose terms vanish outside the range. -/
@[tmio T, powerlib_foundation] theorem sum_hR_shift {V : Type*} [AddCommMonoid V] (R : ℕ)
    (F : ℤ → V) (k : ℤ) (hF : ∀ m, F m ≠ 0 → m ∈ hR R ∧ m - k ∈ hR R) :
    ∑ m ∈ hR R, F (m + k) = ∑ m ∈ hR R, F m := by
  have h1 : ∑ᶠ m, F (m + k) = ∑ m ∈ hR R, F (m + k) := by
    refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
    have := (hF (m + k) hm).2
    simpa using this
  have h2 : ∑ᶠ m, F (m + k) = ∑ᶠ m, F m := finsum_comp_equiv (Equiv.addRight k)
  have h3 : ∑ᶠ m, F m = ∑ m ∈ hR R, F m :=
    finsum_eq_sum_of_support_subset _ fun m hm => (hF m hm).1
  rw [← h1, h2, h3]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem sum_hR_neg {V : Type*} [AddCommMonoid V] (R : ℕ)
    (F : ℤ → V) : ∑ m ∈ hR R, F (-m) = ∑ m ∈ hR R, F m := by
  refine Finset.sum_nbij' (fun m => -m) (fun m => -m) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [hR, Finset.mem_Icc] at hm ⊢; omega
  · intro m hm; simp only [hR, Finset.mem_Icc] at hm ⊢; omega
  · intro m _; simp
  · intro m _; simp
  · intro m _; rfl

section Sums

variable (D : HData Y)

/-- The function of time with harmonic coefficients `c` over `|m| ≤ R`:
`∑_{|m| ≤ R} e^{jmνt} c(m)`. -/
def evR (R : ℕ) (c : ℤ → Fin 2 ⊕ Y → ℂ) (t : ℝ) : Fin 2 ⊕ Y → ℂ :=
  ∑ m ∈ hR R, D.eh m t • c m

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem evR_add (R : ℕ) (c c' : ℤ → Fin 2 ⊕ Y → ℂ) (t : ℝ) :
    evR D R (c + c') t = evR D R c t + evR D R c' t := by
  simp [evR, smul_add, Finset.sum_add_distrib]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem evR_sub (R : ℕ) (c c' : ℤ → Fin 2 ⊕ Y → ℂ) (t : ℝ) :
    evR D R (c - c') t = evR D R c t - evR D R c' t := by
  simp [evR, smul_sub, Finset.sum_sub_distrib]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem evR_smul (R : ℕ) (z : ℂ) (c : ℤ → Fin 2 ⊕ Y → ℂ)
    (t : ℝ) : evR D R (z • c) t = z • evR D R c t := by
  simp [evR, Finset.smul_sum, smul_comm z]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem evR_sum (R : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → ℤ → Fin 2 ⊕ Y → ℂ) (t : ℝ) :
    evR D R (∑ j ∈ s, f j) t = ∑ j ∈ s, evR D R (f j) t := by
  simp only [evR, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem evR_mulVec (R : ℕ) (M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (c : ℤ → Fin 2 ⊕ Y → ℂ) (t : ℝ) :
    evR D R (fun m => M *ᵥ c m) t = M *ᵥ evR D R c t := by
  simp [evR, Matrix.mulVec_sum, Matrix.mulVec_smul]

omit [Fintype Y] [DecidableEq Y] in
/-- **Conjugation of a harmonic sum** over `|m| ≤ R`. -/
@[tmio T, powerlib_foundation] theorem evR_cj (R : ℕ) (c : ℤ → Fin 2 ⊕ Y → ℂ) (t : ℝ) :
    evR D R (fun m => cj (c (-m))) t = cj (evR D R c t) := by
  rw [evR, evR, cj_sum]
  simp only [cj_smul, D.star_eh]
  exact (sum_hR_neg R (fun m => D.eh m t • cj (c (-m)))).symm.trans (by simp)

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem hasDerivAt_evR (R : ℕ) (c : ℤ → Fin 2 ⊕ Y → ℂ) (t : ℝ) :
    HasDerivAt (evR D R c) (∑ m ∈ hR R, (I * (m : ℂ) * (D.ν : ℂ) * D.eh m t) • c m) t := by
  have h := HasDerivAt.sum (u := hR R) (A := fun m t => D.eh m t • c m)
    (A' := fun m => (I * (m : ℂ) * (D.ν : ℂ) * D.eh m t) • c m)
    (fun m _ => (D.hasDerivAt_eh m t).smul_const (c m))
  convert h using 1
  funext t'; simp [evR]

omit [DecidableEq Y] in
/-- **The derivative of a harmonic sum** whose coefficients solve `(jmν − Λ) c_m = r_m`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_evR_of_coeff (R : ℕ)
    {c r : ℤ → Fin 2 ⊕ Y → ℂ}
    (h : ∀ m : ℤ, (I * (m : ℂ) * (D.ν : ℂ)) • c m - D.Λ *ᵥ c m = r m) (t : ℝ) :
    HasDerivAt (evR D R c) (D.Λ *ᵥ evR D R c t + evR D R r t) t := by
  convert hasDerivAt_evR D R c t using 1
  rw [← evR_mulVec D, ← evR_add D, evR]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Pi.add_apply]
  rw [← h m, add_sub_cancel, smul_smul, mul_comm]

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem norm_evR_le (R : ℕ) (c : ℤ → Fin 2 ⊕ Y → ℂ) (t : ℝ) :
    ‖evR D R c t‖ ≤ ∑ m ∈ hR R, ‖c m‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_smul, D.norm_eh, one_mul]

omit [DecidableEq Y] in
/-- Odd harmonics are antiperiodic over `T = π/ν`. -/
@[tmio T, powerlib_foundation] theorem evR_antiperiodic (R : ℕ) {c : ℤ → Fin 2 ⊕ Y → ℂ}
    (hc : ∀ m, c m ≠ 0 → Odd m) {T : ℝ} (hT : D.ν * T = Real.pi) :
    evR D R c T = -evR D R c 0 := by
  rw [evR, evR, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : c m = 0
  · simp [h]
  · have hm := hc m h
    have e0 : D.eh m 0 = 1 := by simp [HData.eh]
    have eT : D.eh m T = -1 := by
      rw [HData.eh, show I * (m : ℂ) * (D.ν : ℂ) * (T : ℂ) = (m : ℂ) * ((Real.pi : ℂ) * I) by
        rw [← hT]; push_cast; ring, Complex.exp_int_mul, Complex.exp_pi_mul_I, hm.neg_one_zpow]
    rw [e0, eT, neg_smul, one_smul]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem continuous_evR (R : ℕ) (c : ℤ → Fin 2 ⊕ Y → ℂ) :
    Continuous (evR D R c) := by
  have he : ∀ m : ℤ, Continuous (D.eh m) := fun m => by unfold HData.eh; fun_prop
  exact continuous_finsetSum _ fun m _ => (he m).smul continuous_const

end Sums

/-! ## The Taylor polynomial of order `N` of the exponent -/

/-- The Taylor polynomial `∑_{k ≤ N} tᵏ Gᵏ/k!` of `e^{tG}`. -/
def ypolyS (N : ℕ) (G : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ k ∈ range (N + 1), (t ^ k / k.factorial) • G ^ k

/-- Its derivative `∑_{k < N} tᵏ Gᵏ⁺¹/k!`. -/
def ypolyS' (N : ℕ) (G : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ k ∈ range N, (t ^ k / k.factorial) • G ^ (k + 1)

@[tmio T, powerlib_foundation] theorem hasDerivAt_ypolyS (N : ℕ) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ) : HasDerivAt (ypolyS N G) (ypolyS' N G t) t := by
  have e : ypolyS N G = fun t : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      ∑ k ∈ range N, (t ^ (k + 1) / ((k + 1).factorial : ℝ)) • G ^ (k + 1) := by
    funext t'; rw [ypolyS, Finset.sum_range_succ', add_comm]; simp
  rw [e]
  have hs := HasDerivAt.fun_sum (u := range N)
    (A := fun k (t : ℝ) => (t ^ (k + 1) / ((k + 1).factorial : ℝ)) • G ^ (k + 1))
    (A' := fun k => (t ^ k / (k.factorial : ℝ)) • G ^ (k + 1)) (fun k _ => by
      have h := ((hasDerivAt_pow (k + 1) t).div_const ((k + 1).factorial : ℝ)).smul_const
        (G ^ (k + 1))
      convert h using 2
      rw [Nat.factorial_succ]; push_cast
      field_simp)
  exact ((hasDerivAt_const t (1 : Matrix (Fin 2) (Fin 2) ℝ)).add hs).congr_deriv
    (by rw [ypolyS', zero_add])

@[tmio T, powerlib_foundation] theorem ypolyS'_sub (N : ℕ) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ) : ypolyS' N G t - ypolyS N G t * G = -((t ^ N / N.factorial) • G ^ (N + 1)) := by
  rw [ypolyS, ypolyS', Finset.sum_mul, Finset.sum_range_succ]
  simp only [Matrix.smul_mul, ← pow_succ]
  abel

@[tmio T, powerlib_foundation] theorem ypolyS_comm (N : ℕ) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ) : G * ypolyS N G t = ypolyS N G t * G := by
  rw [ypolyS, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← pow_succ', pow_succ]

@[tmio T, powerlib_foundation] theorem norm_ypolyS_le (N : ℕ) (G : Matrix (Fin 2) (Fin 2) ℝ)
    {t : ℝ} (ht : 0 ≤ t) : ‖ypolyS N G t‖ ≤ Real.exp (t * ‖G‖) := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity) (N + 1))
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have := norm_pow_le G k
  calc t ^ k / k.factorial * ‖G ^ k‖ ≤ t ^ k / k.factorial * ‖G‖ ^ k :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = t ^ k * ‖G‖ ^ k / k.factorial := by ring

omit [Fintype Y] [DecidableEq Y] in
/-- `realify2` is additive. -/
@[tmio T, powerlib_foundation] theorem realify2_add' (a b a' b' : ℂ) :
    realify2 (a + a') (b + b') = realify2 a b + realify2 a' b' := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [realify2] <;> ring

omit [Fintype Y] [DecidableEq Y] in
/-- `realify2` commutes with real scalars. -/
@[tmio T, powerlib_foundation] theorem realify2_ofReal_mul (r : ℝ) (a b : ℂ) :
    realify2 ((r : ℂ) * a) ((r : ℂ) * b) = r • realify2 a b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [realify2] <;> ring

omit [Fintype Y] [DecidableEq Y] in
/-- `realify2` commutes with finite sums. -/
@[tmio T, powerlib_foundation] theorem realify2_sum {ι : Type*} (s : Finset ι)
    (f g : ι → ℂ) : realify2 (∑ i ∈ s, f i) (∑ i ∈ s, g i) = ∑ i ∈ s, realify2 (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; fin_cases i <;> fin_cases j <;> simp [realify2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, realify2_add', ih]

/-- The quotient `(ypolyS N (εg) T − I)/ε = ∑_{k < N} T^{k+1} εᵏ g^{k+1}/(k + 1)!`. -/
def hS (N : ℕ) (T : ℝ) (g : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ k ∈ range N, (T ^ (k + 1) / ((k + 1).factorial : ℝ)) • (ε ^ k • g ^ (k + 1))

/-- The factor `∑_{k < N} Tᵏ εᵏ gᵏ/(k + 1)!` of `hS = T g QS`. -/
def QS (N : ℕ) (T : ℝ) (g : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ k ∈ range N, (T ^ k / ((k + 1).factorial : ℝ)) • (ε ^ k • g ^ k)

/-- **The Taylor polynomial of `e^{TεG}`**: `ypolyS N (εg) T = I + ε hS N T g ε`. -/
@[tmio T, powerlib_foundation] theorem ypolyS_smul (N : ℕ) (g : Matrix (Fin 2) (Fin 2) ℝ)
    (T ε : ℝ) : ypolyS N (ε • g) T = 1 + ε • hS N T g ε := by
  rw [ypolyS, Finset.sum_range_succ', hS, Finset.smul_sum, add_comm]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_pow, smul_comm ε, smul_smul ε, ← pow_succ']

/-- **The factorization** `hS N T g ε = T • (g QS N T g ε)`. -/
@[tmio T, powerlib_foundation] theorem hS_eq_mul (N : ℕ) (T : ℝ) (g : Matrix (Fin 2) (Fin 2) ℝ)
    (ε : ℝ) : hS N T g ε = T • (g * QS N T g ε) := by
  rw [hS, QS, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, ← pow_succ', smul_smul, smul_smul, smul_smul]
  congr 1
  rw [pow_succ']
  ring

@[tmio T, powerlib_foundation] theorem QS_zero {N : ℕ} (hN : 1 ≤ N) (T : ℝ)
    (g : Matrix (Fin 2) (Fin 2) ℝ) : QS N T g 0 = 1 := by
  rw [QS, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-! ## The harmonic recursion for any grade actions -/

section Recursion

variable (base : HData Y) (lin : ℕ → (ℤ → Fin 2 ⊕ Y → ℂ) → ℤ → Fin 2 ⊕ Y → ℂ)

/-- The forcing of order `n` for the grade actions `lin`: `∑_{g ≤ n} (lin_g c_{n−g})(m)`. -/
def driveL (c : ℕ → ℤ → Fin 2 ⊕ Y → ℂ) (n : ℕ) (m : ℤ) : Fin 2 ⊕ Y → ℂ :=
  ∑ g ∈ range (n + 1), lin g (c (n - g)) m

/-- The shift coefficients of a coefficient sequence (`a₀ = 0`, `a_{j+1} = d_j(1)_p`). -/
def aL (c : ℕ → ℤ → Fin 2 ⊕ Y → ℂ) : ℕ → ℂ
  | 0 => 0
  | j + 1 => driveL lin c j 1 (Sum.inl 0)

/-- The pump coefficients of a coefficient sequence (`b₀ = 0`, `b_{j+1} = d_j(−1)_q`). -/
def bL (c : ℕ → ℤ → Fin 2 ⊕ Y → ℂ) : ℕ → ℂ
  | 0 => 0
  | j + 1 => driveL lin c j (-1) (Sum.inl 1)

/-- The right-hand side of order `n + 1` of a coefficient sequence. -/
def rhsL (c : ℕ → ℤ → Fin 2 ⊕ Y → ℂ) (n : ℕ) (m : ℤ) : Fin 2 ⊕ Y → ℂ :=
  driveL lin c n m - ∑ j ∈ range (n + 2),
    (aL lin c j • c (n + 1 - j) m + bL lin c j • cj (c (n + 1 - j) (-m)))

/-- **The harmonic coefficients of the grade actions `lin`**: `c₀ = c0`,
`c_{n+1}(m) = solve m (rhs_n(m))`. -/
def cL : ℕ → ℤ → Fin 2 ⊕ Y → ℂ
  | 0 => c0
  | n + 1 => fun m => base.solve m
      (rhsL lin (fun i => if _hi : i ≤ n then cL i else 0) n m)
termination_by n => n
decreasing_by omega

variable {lin}

omit [Fintype Y] [DecidableEq Y] in
/-- The forcing of order `n` depends only on the coefficients of order `≤ n`. -/
@[tmio T, powerlib_foundation] theorem driveL_congr {c c' : ℕ → ℤ → Fin 2 ⊕ Y → ℂ} {n : ℕ}
    (h : ∀ i ≤ n, c i = c' i) : driveL lin c n = driveL lin c' n := by
  funext m
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [h (n - g) (Nat.sub_le n g)]

omit [Fintype Y] [DecidableEq Y] in
/-- The right-hand side of order `n + 1` depends only on the coefficients of order `≤ n`. -/
@[tmio T, powerlib_foundation] theorem rhsL_congr {c c' : ℕ → ℤ → Fin 2 ⊕ Y → ℂ} {n : ℕ}
    (h : ∀ i ≤ n, c i = c' i) : rhsL lin c n = rhsL lin c' n := by
  funext m
  rw [rhsL, rhsL, driveL_congr h]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rcases j with _ | j
  · simp [aL, bL]
  · have hd : ∀ m', driveL lin c j m' = driveL lin c' j m' := fun m' => by
      rw [driveL_congr fun i hi => h i (by omega)]
    simp only [aL, bL, hd, h (n + 1 - (j + 1)) (by omega)]

omit [Fintype Y] [DecidableEq Y] in
/-- The forcing of order two of a coefficient sequence. -/
@[tmio T, powerlib_foundation] theorem driveL_two (c : ℕ → ℤ → Fin 2 ⊕ Y → ℂ) (m : ℤ) :
    driveL lin c 2 m = lin 0 (c 2) m + lin 1 (c 1) m + lin 2 (c 0) m := by
  simp only [driveL, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

omit [Fintype Y] [DecidableEq Y] in
/-- The forcing of order three of a coefficient sequence. -/
@[tmio T, powerlib_foundation] theorem driveL_three (c : ℕ → ℤ → Fin 2 ⊕ Y → ℂ) (m : ℤ) :
    driveL lin c 3 m = lin 0 (c 3) m + lin 1 (c 2) m + lin 2 (c 1) m + lin 3 (c 0) m := by
  simp only [driveL, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

variable (lin)

@[tmio T, powerlib_foundation] theorem cL_zero : cL base lin 0 = c0 := by
  rw [cL]

@[tmio T, powerlib_foundation] theorem cL_succ (n : ℕ) (m : ℤ) :
    cL base lin (n + 1) m = base.solve m (rhsL lin (cL base lin) n m) := by
  rw [cL]
  beta_reduce
  rw [rhsL_congr (c' := cL base lin) fun i hi => by simp [hi]]

end Recursion

namespace GData

variable (G : GData Y)

/-- The harmonic data of the unmodulated part (`ν`, `A_s`): its `solve`, `res`, `Λ`, `eh` are
those of the graded recursion. -/
def base : HData Y := ⟨G.ν, G.As, 0, 0, 0⟩

/-- The action of grade `g` on harmonic coefficients: `∑_{|h| ≤ L} K_{g,h} c(m − 2h)`. -/
def linG (g : ℕ) (c : ℤ → Fin 2 ⊕ Y → ℂ) (m : ℤ) : Fin 2 ⊕ Y → ℂ :=
  ∑ h ∈ hR G.L, G.K g h *ᵥ c (m - 2 * h)

/-- **The graded harmonic coefficients**: `c₀ = c0`, `c_{n+1}(m) = solve m (rhs_n(m))`
(`cL` with the actions `linG`). -/
def cG : ℕ → ℤ → Fin 2 ⊕ Y → ℂ := cL G.base G.linG

/-- The shift coefficients `a_n` of the graded recursion. -/
def aG (j : ℕ) : ℂ := aL G.linG G.cG j

/-- The pump coefficients `b_n` of the graded recursion. -/
def bG (j : ℕ) : ℂ := bL G.linG G.cG j

/-- The right-hand side of order `n + 1` of the graded recursion. -/
def rhsG (n : ℕ) (m : ℤ) : Fin 2 ⊕ Y → ℂ := rhsL G.linG G.cG n m

@[tmio T, powerlib_foundation] theorem cG_zero : G.cG 0 = c0 := cL_zero _ _

@[tmio T, powerlib_foundation] theorem cG_succ (n : ℕ) (m : ℤ) :
    G.cG (n + 1) m = G.base.solve m (G.rhsG n m) := cL_succ _ _ n m

/-- The right-hand side of order one of the graded recursion. -/
@[tmio T, powerlib_foundation] theorem rhsG_zero (m : ℤ) :
    G.rhsG 0 m = G.linG 0 (G.cG 0) m - (G.aG 1 • G.cG 0 m + G.bG 1 • cj (G.cG 0 (-m))) := by
  simp only [GData.rhsG, rhsL, driveL, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.reduceSub]
  simp only [aL, zero_smul, bL, zero_add, GData.aG, GData.bG]

/-- The right-hand side of order two of the graded recursion. -/
@[tmio T, powerlib_foundation] theorem rhsG_one (m : ℤ) :
    G.rhsG 1 m = G.linG 0 (G.cG 1) m + G.linG 1 (G.cG 0) m - (G.aG 1 • G.cG 1 m +
      G.bG 1 • cj (G.cG 1 (-m)) + (G.aG 2 • G.cG 0 m + G.bG 2 • cj (G.cG 0 (-m)))) := by
  simp only [GData.rhsG, rhsL, driveL, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.reduceSub, Nat.reduceAdd]
  simp only [aL, zero_smul, bL, zero_add, GData.aG, GData.bG]

/-- The right-hand side of order three of the graded recursion. -/
@[tmio T, powerlib_foundation] theorem rhsG_two (m : ℤ) :
    G.rhsG 2 m = driveL G.linG G.cG 2 m - (G.aG 1 • G.cG 2 m + G.bG 1 • cj (G.cG 2 (-m)) +
      (G.aG 2 • G.cG 1 m + G.bG 2 • cj (G.cG 1 (-m))) +
      (G.aG 3 • G.cG 0 m + G.bG 3 • cj (G.cG 0 (-m)))) := by
  simp only [GData.rhsG, rhsL, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.reduceSub, Nat.reduceAdd]
  simp only [aL, zero_smul, bL, zero_add, GData.aG, GData.bG, add_assoc]

@[tmio T, powerlib_foundation] private theorem odd_of_sub_two_mul {m h : ℤ}
    (ho : Odd (m - 2 * h)) : Odd m := by
  have := ho.add_even (even_two_mul h); simpa using this

/-- **Supports**: `c_n` has odd harmonics `|m| ≤ 2Ln + 1` only. -/
@[tmio T, powerlib_foundation] theorem cG_eq_zero (n : ℕ) (m : ℤ)
    (h : ¬Odd m ∨ 2 * (G.L : ℤ) * n + 1 < |m|) : G.cG n m = 0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    rcases n with _ | n
    · rw [cG_zero]
      have : m ≠ 1 := by
        rintro rfl
        rcases h with h | h
        · exact h (by decide)
        · simp at h
      simp [c0, this]
    · rw [cG_succ]
      have hL : (0 : ℤ) ≤ G.L := Int.natCast_nonneg _
      have hlow : ∀ k ≤ n, ∀ m' : ℤ, (¬Odd m' ∨ 2 * (G.L : ℤ) * n + 1 < |m'|) →
          G.cG k m' = 0 := by
        intro k hk m' hm'
        refine ih k (by omega) m' ?_
        rcases hm' with h' | h'
        · exact Or.inl h'
        · right
          have : (k : ℤ) ≤ n := by exact_mod_cast hk
          nlinarith
      have hm1 : ¬Odd m ∨ 2 * (G.L : ℤ) * n + 1 < |m| := by
        rcases h with h | h
        · exact Or.inl h
        · right; push_cast at h; nlinarith
      have e1 : driveL G.linG G.cG n m = 0 := by
        refine Finset.sum_eq_zero fun g hg => Finset.sum_eq_zero fun k hk => ?_
        have hk' := Finset.mem_Icc.mp hk
        rw [hlow (n - g) (Nat.sub_le n g) (m - 2 * k) ?_, Matrix.mulVec_zero]
        rcases h with h | h
        · exact Or.inl fun ho => h (odd_of_sub_two_mul ho)
        · right
          push_cast at h
          have e : 2 * (G.L : ℤ) * ((n : ℤ) + 1) = 2 * G.L * n + 2 * G.L := by ring
          rw [e] at h
          have := abs_cases m; have := abs_cases (m - 2 * k); omega
      have e2 : ∀ j ∈ range (n + 2), aL G.linG G.cG j • G.cG (n + 1 - j) m +
          bL G.linG G.cG j • cj (G.cG (n + 1 - j) (-m)) = 0 := by
        intro j hj
        rcases j with _ | j
        · simp [aL, bL]
        · have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
          rw [hlow (n + 1 - (j + 1)) (by omega) m hm1, hlow (n + 1 - (j + 1)) (by omega) (-m)
            (by
              rcases hm1 with h' | h'
              · left; intro ho; exact h' (by simpa using ho.neg)
              · right; rw [abs_neg]; exact h'), cj_zero, smul_zero, smul_zero, add_zero]
      rw [rhsG, rhsL, e1, Finset.sum_eq_zero e2, sub_zero, HData.solve_zero]

@[tmio T, powerlib_foundation] private theorem cG_one_p (n : ℕ) :
    G.cG (n + 1) 1 (Sum.inl 0) = 0 := by
  rw [cG_succ]; simp [HData.solve, solveR]

@[tmio T, powerlib_foundation] private theorem cG_neg_one_q (n : ℕ) :
    G.cG (n + 1) (-1) (Sum.inl 1) = 0 := by
  rw [cG_succ]; simp [HData.solve, solveR]

/-- Solvability at `m = 1`: the `p`-component of the right-hand side vanishes. -/
@[tmio T, powerlib_foundation] private theorem rhsG_p (n : ℕ) :
    G.rhsG n 1 (Sum.inl 0) = 0 := by
  rw [rhsG, rhsL, Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single (n + 1)]
  · simp [cG_zero, c0, cj, aL]
  · intro j hj hne
    have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
    obtain ⟨k, hk⟩ : ∃ k, n + 1 - j = k + 1 := ⟨n - j, by omega⟩
    have hr : Fin.rev (0 : Fin 2) = 1 := rfl
    simp [hk, cG_one_p, cj, hr, cG_neg_one_q]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Solvability at `m = −1`: the `q`-component of the right-hand side vanishes. -/
@[tmio T, powerlib_foundation] private theorem rhsG_q (n : ℕ) :
    G.rhsG n (-1) (Sum.inl 1) = 0 := by
  rw [rhsG, rhsL, Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single (n + 1)]
  · have hr : Fin.rev (1 : Fin 2) = 0 := rfl
    simp [cG_zero, c0, cj, bL, hr]
  · intro j hj hne
    have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
    obtain ⟨k, hk⟩ : ∃ k, n + 1 - j = k + 1 := ⟨n - j, by omega⟩
    have hr : Fin.rev (1 : Fin 2) = 0 := rfl
    simp [hk, cG_neg_one_q, cj, hr, cG_one_p]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

@[tmio T, powerlib_foundation] private theorem rhsG_even (n : ℕ) {m : ℤ} (hm : ¬Odd m) :
    G.rhsG n m = 0 := by
  have e1 : driveL G.linG G.cG n m = 0 := by
    refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun k _ => ?_
    rw [G.cG_eq_zero _ _ (Or.inl fun ho => hm (odd_of_sub_two_mul ho)), Matrix.mulVec_zero]
  have e2 : ∀ j ∈ range (n + 2), aL G.linG G.cG j • G.cG (n + 1 - j) m +
      bL G.linG G.cG j • cj (G.cG (n + 1 - j) (-m)) = 0 := by
    intro j _
    rw [G.cG_eq_zero _ m (Or.inl hm), G.cG_eq_zero _ (-m) (Or.inl fun ho => hm (by
      simpa using ho.neg)), cj_zero, smul_zero, smul_zero, add_zero]
  rw [rhsG, rhsL, e1, Finset.sum_eq_zero e2, sub_zero]

variable {G}

/-- **The harmonic equation at every order**: `(jmν − Λ) c_{n+1}(m) = rhs_n(m)`. -/
@[tmio T, powerlib_foundation] theorem coeffG (hν : G.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (G.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      G.As.map (algebraMap ℝ ℂ)).det) (n : ℕ) (m : ℤ) :
    (I * (m : ℂ) * (G.ν : ℂ)) • G.cG (n + 1) m - G.base.Λ *ᵥ G.cG (n + 1) m = G.rhsG n m := by
  by_cases hm : Odd m
  · rw [cG_succ]
    exact G.base.solve_spec hν (hres m hm) (fun h => h ▸ rhsG_p G n)
      (fun h => h ▸ rhsG_q G n)
  · rw [G.cG_eq_zero (n + 1) m (Or.inl hm), rhsG_even G n hm, smul_zero, Matrix.mulVec_zero,
      sub_zero]

/-- The order-zero coefficients satisfy `(jmν − Λ) c₀(m) = 0`. -/
@[tmio T, powerlib_foundation] theorem coeffG_zero (m : ℤ) :
    (I * (m : ℂ) * (G.ν : ℂ)) • G.cG 0 m - G.base.Λ *ᵥ G.cG 0 m = 0 := by
  rw [cG_zero]; exact G.base.coeff0 m

/-! ## Harmonic sums and the equations of each order -/

variable (G)

/-- The grade `g` of the modulation in modal coordinates, `∑_{|h| ≤ L} e^{j2hνt} K_{g,h}`. -/
def modK (g : ℕ) (t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ :=
  ∑ h ∈ hR G.L, G.base.eh (2 * h) t • G.K g h

omit [DecidableEq Y] in
/-- **Reindexing a grade** over `|m| ≤ R`, for coefficients supported in `|m| ≤ R − 2L`. -/
@[tmio T, powerlib_foundation] theorem evR_linG (R : ℕ) (g : ℕ) (c : ℤ → Fin 2 ⊕ Y → ℂ)
    (hc : ∀ m, c m ≠ 0 → -(R : ℤ) + 2 * G.L ≤ m ∧ m ≤ R - 2 * G.L) (t : ℝ) :
    evR G.base R (G.linG g c) t = G.modK g t *ᵥ evR G.base R c t := by
  simp only [evR, linG, modK, Finset.smul_sum, Matrix.sum_mulVec, Matrix.mulVec_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hh' := Finset.mem_Icc.mp hh
  have hs := sum_hR_shift R (fun m => G.base.eh (m + 2 * h) t • (G.K g h *ᵥ c m)) (-(2 * h))
    (fun m hm => by
      have hcm : c m ≠ 0 := fun h0 => hm (by simp [h0])
      obtain ⟨h1, h2⟩ := hc m hcm
      simp only [hR, Finset.mem_Icc]; omega)
  simp only [← sub_eq_add_neg, sub_add_cancel] at hs
  rw [hs]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, G.base.eh_add, mul_comm]

/-- **The equation of order `n + 1`** of the graded solution
(`Z_k = ∑_{|m| ≤ R} e^{jmνt} c_k(m)`, `2L(n + 1) + 1 ≤ R`):
`Z_{n+1}' = ΛZ_{n+1} + ∑_{g ≤ n} M_g(t)Z_{n−g} − ∑_{j ≤ n+1} (a_j Z_{n+1−j} + b_j Z̄_{n+1−j})`. -/
@[tmio T, powerlib_foundation] theorem ode_G (hν : G.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (G.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      G.As.map (algebraMap ℝ ℂ)).det) (n : ℕ) {R : ℕ} (hR : 2 * G.L * (n + 1) + 1 ≤ R)
    (t : ℝ) :
    HasDerivAt (evR G.base R (G.cG (n + 1))) (G.base.Λ *ᵥ evR G.base R (G.cG (n + 1)) t +
      (∑ g ∈ range (n + 1), G.modK g t *ᵥ evR G.base R (G.cG (n - g)) t -
        ∑ j ∈ range (n + 2), (G.aG j • evR G.base R (G.cG (n + 1 - j)) t +
          G.bG j • cj (evR G.base R (G.cG (n + 1 - j)) t)))) t := by
  have h := hasDerivAt_evR_of_coeff G.base R (coeffG hν hres n) t
  have e1 : G.rhsG n = (∑ g ∈ range (n + 1), G.linG g (G.cG (n - g))) -
      ∑ j ∈ range (n + 2), (G.aG j • G.cG (n + 1 - j) +
        G.bG j • fun m => cj (G.cG (n + 1 - j) (-m))) := by
    funext m
    simp [rhsG, rhsL, driveL, Finset.sum_apply, aG, bG]
  rw [e1, evR_sub, evR_sum, evR_sum] at h
  convert h using 3
  · refine Finset.sum_congr rfl fun g hg => (evR_linG G R g _ (fun m hm => ?_) t).symm
    have hg' := Finset.mem_range.mp hg
    have hb : 2 * G.L * (n - g) + 1 + 2 * G.L ≤ R := by
      have := Nat.mul_le_mul_left (2 * G.L) (Nat.sub_le n g)
      have e : 2 * G.L * (n + 1) = 2 * G.L * n + 2 * G.L := by ring
      omega
    have hb' : 2 * (G.L : ℤ) * ((n - g : ℕ) : ℤ) + 1 + 2 * G.L ≤ R := by exact_mod_cast hb
    by_contra hc
    exact hm (G.cG_eq_zero (n - g) m (Or.inr (by have := abs_cases m; omega)))
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [evR_add, evR_smul, evR_smul, evR_cj]

@[tmio T, powerlib_foundation] theorem ode_G_zero (R : ℕ) (t : ℝ) :
    HasDerivAt (evR G.base R (G.cG 0)) (G.base.Λ *ᵥ evR G.base R (G.cG 0) t) t := by
  have h := hasDerivAt_evR_of_coeff G.base R (r := 0) (fun m => coeffG_zero (G := G) m) t
  have e : evR G.base R 0 t = 0 := by simp [evR]
  rwa [e, add_zero] at h

/-! ## The graded solution of order `N` -/

/-- The harmonic sum `Z_k` in the construction of order `N` (range `2LN + 1`). -/
def ZG (N k : ℕ) (t : ℝ) : Fin 2 ⊕ Y → ℂ := evR G.base (2 * G.L * N + 1) (G.cG k) t

/-- The approximate Floquet solution of order `N`, `Z = ∑_{k ≤ N} εᵏ Z_k`. -/
def zetaG (N : ℕ) (ε t : ℝ) : Fin 2 ⊕ Y → ℂ := ∑ k ∈ range (N + 1), (ε : ℂ) ^ k • G.ZG N k t

/-- The exponent coefficient `a(ε) = ∑_{k ≤ N} εᵏ a_k`. -/
def aEG (N : ℕ) (ε : ℝ) : ℂ := ∑ k ∈ range (N + 1), (ε : ℂ) ^ k * G.aG k

/-- The conjugate coefficient `b(ε) = ∑_{k ≤ N} εᵏ b_k`. -/
def bEG (N : ℕ) (ε : ℝ) : ℂ := ∑ k ∈ range (N + 1), (ε : ℂ) ^ k * G.bG k

/-- The graded system matrix of order `N` in complex modal coordinates,
`Λ + ∑_{g < N} ε^{g+1} M_g(t)`. -/
def modM (N : ℕ) (ε t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ :=
  G.base.Λ + ∑ g ∈ range N, (ε : ℂ) ^ (g + 1) • G.modK g t

/-- The derivative of `zetaG`. -/
def zetaG' (N : ℕ) (ε t : ℝ) : Fin 2 ⊕ Y → ℂ :=
  G.base.Λ *ᵥ G.ZG N 0 t + ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • (G.base.Λ *ᵥ G.ZG N (k + 1) t +
    (∑ g ∈ range (k + 1), G.modK g t *ᵥ G.ZG N (k - g) t - ∑ j ∈ range (k + 2),
      (G.aG j • G.ZG N (k + 1 - j) t + G.bG j • cj (G.ZG N (k + 1 - j) t))))

variable {G}

@[tmio T, powerlib_foundation] theorem hasDerivAt_zetaG (hν : G.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (G.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      G.As.map (algebraMap ℝ ℂ)).det) (N : ℕ) (ε t : ℝ) :
    HasDerivAt (G.zetaG N ε) (G.zetaG' N ε t) t := by
  have e : G.zetaG N ε =
      fun t => G.ZG N 0 t + ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • G.ZG N (k + 1) t := by
    funext t'; rw [zetaG, Finset.sum_range_succ', pow_zero, one_smul, add_comm]
  rw [e]
  have hs := HasDerivAt.sum (u := range N)
    (A := fun k t => (ε : ℂ) ^ (k + 1) • G.ZG N (k + 1) t)
    (A' := fun k => (ε : ℂ) ^ (k + 1) • (G.base.Λ *ᵥ G.ZG N (k + 1) t +
      (∑ g ∈ range (k + 1), G.modK g t *ᵥ G.ZG N (k - g) t - ∑ j ∈ range (k + 2),
        (G.aG j • G.ZG N (k + 1 - j) t + G.bG j • cj (G.ZG N (k + 1 - j) t)))))
    (fun k hk => (G.ode_G hν hres k (R := 2 * G.L * N + 1) (by
      have := Finset.mem_range.mp hk
      have := Nat.mul_le_mul_left (2 * G.L) (show k + 1 ≤ N by omega)
      omega) t).const_smul ((ε : ℂ) ^ (k + 1)))
  convert (G.ode_G_zero (2 * G.L * N + 1) t).add hs using 1
  · funext t'; simp [Finset.sum_apply, ZG]
  · rfl

variable (G)

/-- **The residual of the graded solution of order `N` is of order `N + 1`**: for the system
`Λ + ∑_{g < M} ε^{g+1} M_g(t)` (`modM M ε t`) with `M ≥ N` grades,
`Z' − (modM M ε t)Z + a(ε)Z + b(ε)Z̄ = −∑_{g < M} ∑_{N − g ≤ i ≤ N} ε^{g+1+i} M_g(t) Z_i +
∑_{j ≤ N} ∑_{N + 1 − j ≤ i ≤ N} ε^{j+i} (a_j Z_i + b_j Z̄_i)`. -/
@[tmio T, powerlib_foundation] theorem residualG_eq {N M : ℕ} (hNM : N ≤ M) (ε t : ℝ) :
    G.zetaG' N ε t - G.modM M ε t *ᵥ G.zetaG N ε t + G.aEG N ε • G.zetaG N ε t +
        G.bEG N ε • cj (G.zetaG N ε t) =
      -(∑ g ∈ range M, ∑ i ∈ range (N + 1) \ range (N - g),
          (ε : ℂ) ^ (g + 1 + i) • (G.modK g t *ᵥ G.ZG N i t)) +
        ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1) \ range (N + 1 - j),
          (ε : ℂ) ^ (j + i) • (G.aG j • G.ZG N i t + G.bG j • cj (G.ZG N i t)) := by
  set Z : ℕ → Fin 2 ⊕ Y → ℂ := fun k => G.ZG N k t with hZ
  set w : ℕ → ℕ → Fin 2 ⊕ Y → ℂ := fun j i => G.aG j • Z i + G.bG j • cj (Z i) with hw
  set v : ℕ → ℕ → Fin 2 ⊕ Y → ℂ := fun g i => G.modK g t *ᵥ Z i with hv
  have hw0 : w 0 0 = 0 := by simp [hw, aG, bG, aL, bL]
  -- the linear part
  have hlin : G.modM M ε t *ᵥ G.zetaG N ε t =
      (G.base.Λ *ᵥ Z 0 + ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • (G.base.Λ *ᵥ Z (k + 1))) +
        ∑ g ∈ range M, ∑ i ∈ range (N + 1), (ε : ℂ) ^ (g + 1 + i) • v g i := by
    have e1 : G.base.Λ *ᵥ G.zetaG N ε t =
        G.base.Λ *ᵥ Z 0 + ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • (G.base.Λ *ᵥ Z (k + 1)) := by
      rw [zetaG, Matrix.mulVec_sum, Finset.sum_range_succ', add_comm]
      simp [Matrix.mulVec_smul, hZ]
    have e2 : (∑ g ∈ range M, (ε : ℂ) ^ (g + 1) • G.modK g t) *ᵥ G.zetaG N ε t =
        ∑ g ∈ range M, ∑ i ∈ range (N + 1), (ε : ℂ) ^ (g + 1 + i) • v g i := by
      rw [Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [zetaG, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, ← pow_add, hv, hZ]
      rw [Nat.add_comm i (g + 1)]
    rw [modM, Matrix.add_mulVec, e1, e2]
  -- the exponent part
  have hexp : G.aEG N ε • G.zetaG N ε t + G.bEG N ε • cj (G.zetaG N ε t) =
      ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1), (ε : ℂ) ^ (j + i) • w j i := by
    rw [zetaG, cj_sum, aEG, bEG, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw, hZ, cj_ofReal_pow_smul, smul_add, smul_smul, pow_add]
    congr 1 <;> ring_nf
  -- the convolutions in `zetaG'`
  have hconvM : ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • ∑ g ∈ range (k + 1), v g (k - g) =
      ∑ g ∈ range M, ∑ i ∈ range (N - g), (ε : ℂ) ^ (g + 1 + i) • v g i := by
    have h1 : ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • ∑ g ∈ range (k + 1), v g (k - g) =
        ∑ k ∈ range N, ∑ g ∈ range (k + 1), (ε : ℂ) ^ (g + 1 + (k - g)) • v g (k - g) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun g hg => ?_
      have := Finset.mem_range.mp hg
      rw [show g + 1 + (k - g) = k + 1 by omega]
    rw [h1, Finset.sum_range_diag_flip N fun g i => (ε : ℂ) ^ (g + 1 + i) • v g i]
    refine Finset.sum_subset (Finset.range_mono hNM) fun g _ hg => ?_
    rw [show N - g = 0 by have := Finset.mem_range.not.mp hg; omega, Finset.sum_range_zero]
  have hconv : ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • ∑ j ∈ range (k + 2), w j (k + 1 - j) =
      ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1 - j), (ε : ℂ) ^ (j + i) • w j i := by
    have h1 : ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • ∑ j ∈ range (k + 2), w j (k + 1 - j) =
        ∑ k ∈ range (N + 1), ∑ j ∈ range (k + 1), (ε : ℂ) ^ (j + (k - j)) • w j (k - j) := by
      rw [Finset.sum_range_succ' _ N]
      simp only [Finset.sum_range_one, Nat.sub_zero, pow_zero, Nat.zero_add, one_smul, hw0,
        add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [show j + (k + 1 - j) = k + 1 by omega]
    rw [h1, Finset.sum_range_diag_flip (N + 1) fun j i => (ε : ℂ) ^ (j + i) • w j i]
  have hsplit : ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1), (ε : ℂ) ^ (j + i) • w j i =
      ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1) \ range (N + 1 - j), (ε : ℂ) ^ (j + i) • w j i +
        ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1 - j), (ε : ℂ) ^ (j + i) • w j i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (Finset.sum_sdiff (Finset.range_mono (Nat.sub_le _ _))).symm
  have hsplitM : ∑ g ∈ range M, ∑ i ∈ range (N + 1), (ε : ℂ) ^ (g + 1 + i) • v g i =
      ∑ g ∈ range M, ∑ i ∈ range (N + 1) \ range (N - g), (ε : ℂ) ^ (g + 1 + i) • v g i +
        ∑ g ∈ range M, ∑ i ∈ range (N - g), (ε : ℂ) ^ (g + 1 + i) • v g i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    exact (Finset.sum_sdiff (Finset.range_mono (by omega))).symm
  have hd : G.zetaG' N ε t = G.base.Λ *ᵥ Z 0 +
      ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • (G.base.Λ *ᵥ Z (k + 1)) +
      ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • ∑ g ∈ range (k + 1), v g (k - g) -
      ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • ∑ j ∈ range (k + 2), w j (k + 1 - j) := by
    simp only [zetaG', hw, hZ, hv, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    abel
  rw [add_assoc, hexp, hd, hlin, hconvM, hconv, hsplit, hsplitM]
  simp only [hv, hw, hZ]
  abel

/-! ### The bound of the residual -/

/-- The bound `∑_{|h| ≤ L} ‖K_{g,h}‖` of the grade `g`. -/
def nK (g : ℕ) : ℝ := ∑ h ∈ hR G.L, ‖G.K g h‖

/-- `∑_{|m| ≤ 2LN+1} ‖c_i(m)‖`. -/
def NZG (N i : ℕ) : ℝ := ∑ m ∈ hR (2 * G.L * N + 1), ‖G.cG i m‖

/-- The constant of the residual bound of order `N` for `M` grades. -/
def resConstG (N M : ℕ) : ℝ :=
  ∑ g ∈ range M, ∑ i ∈ range (N + 1) \ range (N - g), G.nK g * G.NZG N i +
    ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1), (‖G.aG j‖ + ‖G.bG j‖) * G.NZG N i

@[tmio T, powerlib_foundation] theorem norm_modK_le (g : ℕ) (t : ℝ) :
    ‖G.modK g t‖ ≤ G.nK g := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  rw [norm_smul, G.base.norm_eh, one_mul]

@[tmio T, powerlib_foundation] theorem nK_nonneg (g : ℕ) : 0 ≤ G.nK g :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

@[tmio T, powerlib_foundation] theorem NZG_nonneg (N i : ℕ) : 0 ≤ G.NZG N i :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

@[tmio T, powerlib_foundation] theorem resConstG_nonneg (N M : ℕ) : 0 ≤ G.resConstG N M := by
  have h1 : 0 ≤ ∑ g ∈ range M, ∑ i ∈ range (N + 1) \ range (N - g), G.nK g * G.NZG N i :=
    Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (G.nK_nonneg g) (G.NZG_nonneg N i)
  have h2 : 0 ≤ ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1), (‖G.aG j‖ + ‖G.bG j‖) * G.NZG N i :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => by
      have := G.NZG_nonneg N i; positivity
  unfold resConstG
  positivity

/-- **The residual bound of order `N`** (`M ≥ N` grades):
`‖Z' − (modM M ε t)Z + a(ε)Z + b(ε)Z̄‖ ≤ resConstG N M · εᴺ⁺¹` for `0 ≤ ε ≤ 1`. -/
@[tmio T, powerlib_foundation] theorem norm_residualG_le {N M : ℕ} (hNM : N ≤ M) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (t : ℝ) :
    ‖G.zetaG' N ε t - G.modM M ε t *ᵥ G.zetaG N ε t + G.aEG N ε • G.zetaG N ε t +
        G.bEG N ε • cj (G.zetaG N ε t)‖ ≤ G.resConstG N M * ε ^ (N + 1) := by
  rw [residualG_eq G hNM]
  have hZ : ∀ i, ‖G.ZG N i t‖ ≤ G.NZG N i := fun i => norm_evR_le G.base _ _ t
  refine (norm_add_le _ _).trans ?_
  have t1 : ‖-(∑ g ∈ range M, ∑ i ∈ range (N + 1) \ range (N - g),
      (ε : ℂ) ^ (g + 1 + i) • (G.modK g t *ᵥ G.ZG N i t))‖ ≤
      ε ^ (N + 1) * ∑ g ∈ range M, ∑ i ∈ range (N + 1) \ range (N - g),
        G.nK g * G.NZG N i := by
    rw [norm_neg]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : N + 1 ≤ g + 1 + i := by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
      omega
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε]
    have hp : ε ^ (g + 1 + i) ≤ ε ^ (N + 1) := pow_le_pow_of_le_one hε hε1 hi'
    have hv : ‖G.modK g t *ᵥ G.ZG N i t‖ ≤ G.nK g * G.NZG N i :=
      (linfty_opNorm_mulVec _ _).trans (mul_le_mul (G.norm_modK_le g t) (hZ i) (norm_nonneg _)
        (G.nK_nonneg g))
    exact mul_le_mul hp hv (norm_nonneg _) (by positivity)
  have t2 : ‖∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1) \ range (N + 1 - j),
      (ε : ℂ) ^ (j + i) • (G.aG j • G.ZG N i t + G.bG j • cj (G.ZG N i t))‖ ≤
      ε ^ (N + 1) * ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1),
        (‖G.aG j‖ + ‖G.bG j‖) * G.NZG N i := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i _ _ => by
        have := G.NZG_nonneg N i; positivity)
    have hi' : N + 1 ≤ j + i := by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
      have := Finset.mem_range.mp hj
      omega
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε]
    have hp : ε ^ (j + i) ≤ ε ^ (N + 1) := pow_le_pow_of_le_one hε hε1 hi'
    have hw : ‖G.aG j • G.ZG N i t + G.bG j • cj (G.ZG N i t)‖ ≤
        (‖G.aG j‖ + ‖G.bG j‖) * G.NZG N i := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hZ i) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left ((norm_cj_le _).trans (hZ i)) (norm_nonneg _))
    exact mul_le_mul hp hw (norm_nonneg _) (by positivity)
  calc _ ≤ ε ^ (N + 1) * ∑ g ∈ range M, ∑ i ∈ range (N + 1) \ range (N - g),
          G.nK g * G.NZG N i +
        ε ^ (N + 1) * ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1),
          (‖G.aG j‖ + ‖G.bG j‖) * G.NZG N i := add_le_add t1 t2
    _ = G.resConstG N M * ε ^ (N + 1) := by rw [resConstG]; ring

/-- The bound of `‖a(ε)‖ + ‖b(ε)‖` per unit `ε` at order `N`. -/
def abConstG (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), (‖G.aG k‖ + ‖G.bG k‖)

@[tmio T, powerlib_foundation] theorem norm_aEG_bEG_le (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) : ‖G.aEG N ε‖ + ‖G.bEG N ε‖ ≤ G.abConstG N * ε := by
  have hk : ∀ k (z : ℂ), (k = 0 → z = 0) → ‖(ε : ℂ) ^ k * z‖ ≤ ε * ‖z‖ := by
    intro k z hz
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε]
    rcases k with _ | k
    · simp [hz rfl]
    · exact mul_le_mul_of_nonneg_right (by
        calc ε ^ (k + 1) ≤ ε ^ 1 := pow_le_pow_of_le_one hε hε1 (by omega)
          _ = ε := pow_one ε) (norm_nonneg _)
  have ha : ‖G.aEG N ε‖ ≤ ∑ k ∈ range (N + 1), ε * ‖G.aG k‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hk k _ (fun h => by
      subst h; rfl))
  have hb : ‖G.bEG N ε‖ ≤ ∑ k ∈ range (N + 1), ε * ‖G.bG k‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hk k _ (fun h => by
      subst h; rfl))
  calc _ ≤ ∑ k ∈ range (N + 1), ε * ‖G.aG k‖ + ∑ k ∈ range (N + 1), ε * ‖G.bG k‖ :=
        add_le_add ha hb
    _ = G.abConstG N * ε := by
        rw [abConstG, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring

@[tmio T, powerlib_foundation] theorem norm_zetaG_le (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (t : ℝ) : ‖G.zetaG N ε t‖ ≤ ∑ k ∈ range (N + 1), G.NZG N k := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hε hε1)).trans
    (norm_evR_le G.base _ _ t)

@[tmio T, powerlib_foundation] theorem zetaG_antiperiodic (N : ℕ) {T : ℝ}
    (hT : G.ν * T = Real.pi) (ε : ℝ) : G.zetaG N ε T = -G.zetaG N ε 0 := by
  rw [zetaG, zetaG, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ZG, ZG, evR_antiperiodic G.base _ (fun m h => by
    by_contra ho; exact h (G.cG_eq_zero k m (Or.inl ho))) hT, smul_neg]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] theorem continuous_modK (g : ℕ) : Continuous (G.modK g) := by
  have he : ∀ m : ℤ, Continuous (G.base.eh m) := fun m => by unfold HData.eh; fun_prop
  exact continuous_finsetSum _ fun h _ => (he _).smul continuous_const

@[tmio T, powerlib_foundation] theorem continuous_zetaG' (N : ℕ) (ε : ℝ) :
    Continuous (G.zetaG' N ε) := by
  have hZ : ∀ k, Continuous (G.ZG N k) := fun k => continuous_evR G.base _ _
  have hcj : Continuous (cj : (Fin 2 ⊕ Y → ℂ) → (Fin 2 ⊕ Y → ℂ)) :=
    continuous_pi fun i => (continuous_apply _).star
  unfold zetaG'
  refine (continuous_const.matrix_mulVec (hZ 0)).add (continuous_finsetSum _ fun k _ => ?_)
  have hm : Continuous fun t => ∑ g ∈ range (k + 1), G.modK g t *ᵥ G.ZG N (k - g) t :=
    continuous_finsetSum _ fun g _ => (G.continuous_modK g).matrix_mulVec (hZ _)
  have hs : Continuous fun t => ∑ j ∈ range (k + 2), (G.aG j • G.ZG N (k + 1 - j) t +
      G.bG j • cj (G.ZG N (k + 1 - j) t)) := by
    refine continuous_finsetSum _ fun j _ => ?_
    have h1 : Continuous fun t => G.aG j • G.ZG N (k + 1 - j) t :=
      (continuous_const (y := G.aG j)).smul (hZ _)
    have h2 : Continuous fun t => G.bG j • cj (G.ZG N (k + 1 - j) t) :=
      (continuous_const (y := G.bG j)).smul (hcj.comp (hZ _))
    exact h1.add h2
  exact (continuous_const (y := (ε : ℂ) ^ (k + 1))).smul
    ((continuous_const.matrix_mulVec (hZ (k + 1))).add (hm.sub hs))


/-! ## The real subbundle of order `N` and its one-period map -/

/-- The real `n × 2` approximate critical subbundle of order `N`. -/
def subXG (N : ℕ) (ε t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ := realify (modV *ᵥ G.zetaG N ε t)

/-- Its derivative. -/
def subXG' (N : ℕ) (ε t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ := realify (modV *ᵥ G.zetaG' N ε t)

/-- The real exponent matrix of order `N`, `realify2 (a(ε), b(ε))`. -/
def subGG (N : ℕ) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := realify2 (G.aEG N ε) (G.bEG N ε)

variable {G}

@[tmio T, powerlib_foundation] theorem hasDerivAt_subXG (hν : G.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (G.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      G.As.map (algebraMap ℝ ℂ)).det) (N : ℕ) (ε t : ℝ) :
    HasDerivAt (G.subXG N ε) (G.subXG' N ε t) t :=
  (realV.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_zetaG hν hres N ε t) :)

/-- **The real residual of the subbundle of order `N`** for a real system matrix `A` whose
complex modal form is `modM M ε t`. -/
@[tmio T, powerlib_foundation] theorem subXG_residual {N M : ℕ} {ε t : ℝ}
    {A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    (hA : modU * A.map (algebraMap ℝ ℂ) * modV = G.modM M ε t) :
    G.subXG' N ε t - A * G.subXG N ε t + G.subXG N ε t * G.subGG N ε =
      realify (modV *ᵥ (G.zetaG' N ε t - G.modM M ε t *ᵥ G.zetaG N ε t +
        G.aEG N ε • G.zetaG N ε t + G.bEG N ε • cj (G.zetaG N ε t))) := by
  have hF : A.map (algebraMap ℝ ℂ) * modV = modV * G.modM M ε t := by
    rw [← hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, modV_mul_modU, Matrix.one_mul]
  have h1 : A * G.subXG N ε t = realify (modV *ᵥ (G.modM M ε t *ᵥ G.zetaG N ε t)) := by
    rw [subXG, ← realify_mulVec, Matrix.mulVec_mulVec, hF, ← Matrix.mulVec_mulVec]
  have h2 : G.subXG N ε t * G.subGG N ε = realify (modV *ᵥ
      (G.aEG N ε • G.zetaG N ε t + G.bEG N ε • cj (G.zetaG N ε t))) := by
    rw [subXG, subGG, ← realify_conj, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      modV_cj]
  rw [h1, h2, subXG', ← realify_sub, ← realify_add]
  congr 1
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub]
  abel

/-- A real system matrix with complex modal form `modM N ε t` is bounded for `0 ≤ ε ≤ 1`. -/
@[tmio T, powerlib_foundation] theorem norm_of_modal {N : ℕ} {ε t : ℝ}
    {M : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    (hM : modU * M.map (algebraMap ℝ ℂ) * modV = G.modM N ε t) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ‖M‖ ≤ ‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ *
      (‖G.base.Λ‖ + ∑ g ∈ range N, G.nK g) * ‖(modU : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ := by
  have hmap : M.map (algebraMap ℝ ℂ) = modV * G.modM N ε t * modU := by
    rw [← hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, modV_mul_modU, Matrix.one_mul,
      Matrix.mul_assoc, modV_mul_modU, Matrix.mul_one]
  have hmod : ‖G.modM N ε t‖ ≤ ‖G.base.Λ‖ + ∑ g ∈ range N, G.nK g := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun g _ => ?_)))
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hε hε1)).trans
      (G.norm_modK_le g t)
  rw [← LTI.norm_map_algebraMap, hmap]
  exact (linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
    ((linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hmod (norm_nonneg _)))
    (norm_nonneg _))

/-- A real system matrix whose complex modal form is `modM N ε t` is continuous in `t`. -/
@[tmio T, powerlib_foundation] theorem continuous_of_modal {N : ℕ} {ε : ℝ}
    {M : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    (hM : ∀ t, modU * (M t).map (algebraMap ℝ ℂ) * modV = G.modM N ε t) : Continuous M := by
  have hmap : ∀ t, (M t).map (algebraMap ℝ ℂ) = modV * G.modM N ε t * modU := fun t => by
    rw [← hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, modV_mul_modU, Matrix.one_mul,
      Matrix.mul_assoc, modV_mul_modU, Matrix.mul_one]
  have hmM : Continuous (G.modM N ε) := by
    unfold modM
    exact continuous_const.add (continuous_finsetSum _ fun g _ =>
      (continuous_const (y := (ε : ℂ) ^ (g + 1))).smul (G.continuous_modK g))
  have hc : Continuous fun t => modV * G.modM N ε t * (modU : Matrix (Fin 2 ⊕ Y) _ ℂ) :=
    (continuous_const.matrix_mul hmM).matrix_mul continuous_const
  refine continuous_matrix fun i j => ?_
  have e : (fun t => M t i j) = fun t =>
      ((modV * G.modM N ε t * modU : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) i j).re := by
    funext t; rw [← hmap t]; simp
  rw [e]
  exact Complex.continuous_re.comp (hc.matrix_elem i j)

set_option maxHeartbeats 1000000 in
/-- **The subbundle of order `N` is invariant over one period up to `O(εᴺ⁺¹)`**: for a real
system `𝒜(ε, t)` whose complex modal form is `modM M ε t` (`modU 𝒜 modV`, `M ≥ N` grades),
`ν T = π`, `X₀ = X(ε, 0)` and `G(ε)` (`subXG`, `subGG`), `‖Φ X₀ + X₀ ypolyS N G T‖ ≤ C εᴺ⁺¹`
for `0 < ε ≤ 1`, `Φ` the monodromy of `𝒜(ε, ·)` (variation of constants along
`X(ε, t) ypolyS N G t`). -/
@[tmio T, powerlib_foundation] theorem subXG_monodromy (hν : G.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (G.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      G.As.map (algebraMap ℝ ℂ)).det) {T : ℝ} (hT : 0 < T) (hνT : G.ν * T = Real.pi) (N : ℕ)
    {M : ℕ} (hNM : N ≤ M) {𝒜 : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ}
    (h𝒜 : ∀ ε t, modU * (𝒜 ε t).map (algebraMap ℝ ℂ) * modV = G.modM M ε t) :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 →
      ‖Periodic.monodromy (𝒜 ε) T 0 * G.subXG N ε 0 +
        G.subXG N ε 0 * ypolyS N (G.subGG N ε) T‖ ≤ C * ε ^ (N + 1) := by
  set KV := ‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖
  set Kz := ∑ k ∈ range (N + 1), G.NZG N k
  have hKz : 0 ≤ Kz := Finset.sum_nonneg fun k _ => G.NZG_nonneg N k
  set KX := 2 * (KV * Kz)
  set KG := 2 * G.abConstG N
  have hKG : 0 ≤ KG := by
    simp only [KG, abConstG]
    exact mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ => by positivity)
  set KY := Real.exp (T * KG)
  set Kρ := 2 * (KV * G.resConstG N M)
  set L := KV * (‖G.base.Λ‖ + ∑ g ∈ range M, G.nK g) *
    ‖(modU : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖
  set K := Kρ * KY + T ^ N / N.factorial * (KX * KG ^ (N + 1))
  have hK : 0 ≤ K := by
    have := G.resConstG_nonneg N M
    positivity
  refine ⟨T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (L * T)) * K,
    by positivity, fun ε hε hε1 => ?_⟩
  set Gm := G.subGG N ε with hGdef
  have hGε : ‖Gm‖ ≤ KG * ε := by
    refine (norm_realify2_le _ _).trans ?_
    have := G.norm_aEG_bEG_le N hε.le hε1
    simp only [KG]; nlinarith
  have hG1 : ‖Gm‖ ≤ KG := hGε.trans (by nlinarith)
  have hX : ∀ t, ‖G.subXG N ε t‖ ≤ KX := fun t => by
    refine (norm_realify_le _).trans ?_
    have := (linfty_opNorm_mulVec modV (G.zetaG N ε t)).trans
      (mul_le_mul_of_nonneg_left (G.norm_zetaG_le N hε.le hε1 t) (norm_nonneg _))
    simp only [KX]; linarith
  have hY : ∀ t ∈ Icc 0 T, ‖ypolyS N Gm t‖ ≤ KY := fun t ht => by
    refine (norm_ypolyS_le N Gm ht.1).trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul ht.2 hG1 (norm_nonneg _) hT.le
  set Z : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ := fun t => G.subXG N ε t * ypolyS N Gm t
    with hZdef
  set Z' : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ := fun t =>
    G.subXG' N ε t * ypolyS N Gm t + G.subXG N ε t * ypolyS' N Gm t with hZ'def
  have hZ : ∀ t, HasDerivAt Z (Z' t) t := fun t => by
    have h := ContinuousLinearMap.hasDerivAt_of_bilinear (B := mulR)
      (fun _ => hasDerivAt_subXG hν hres N ε t) (fun _ => hasDerivAt_ypolyS N Gm t)
    refine h.congr_deriv ?_
    show G.subXG N ε t * ypolyS' N Gm t + G.subXG' N ε t * ypolyS N Gm t = Z' t
    rw [hZ'def]; abel_nf
  have hXc : Continuous (G.subXG N ε) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_subXG hν hres N ε t).continuousAt
  have hX'c : Continuous (G.subXG' N ε) := realV.continuous.comp (G.continuous_zetaG' N ε)
  have hYc : Continuous (ypolyS N Gm) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_ypolyS N Gm t).continuousAt
  have hY'c : Continuous (ypolyS' N Gm) := by
    unfold ypolyS'
    exact continuous_finsetSum _ fun k _ => (by fun_prop : Continuous fun t : ℝ =>
      t ^ k / (k.factorial : ℝ)).smul continuous_const
  have hZ'c : Continuous Z' := (hX'c.matrix_mul hYc).add (hXc.matrix_mul hY'c)
  have hδ : ∀ t ∈ Icc 0 T, ‖Z' t - 𝒜 ε t * Z t‖ ≤ K * ε ^ (N + 1) := by
    intro t ht
    have hcomm := ypolyS_comm N Gm t
    have e : Z' t - 𝒜 ε t * Z t =
        (G.subXG' N ε t - 𝒜 ε t * G.subXG N ε t + G.subXG N ε t * Gm) * ypolyS N Gm t +
        G.subXG N ε t * (ypolyS' N Gm t - ypolyS N Gm t * Gm) := by
      simp only [hZ'def, hZdef, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
        hcomm]
      abel
    rw [e, ypolyS'_sub, subXG_residual (h𝒜 ε t)]
    have hr1 := (norm_realify_le _).trans (mul_le_mul_of_nonneg_left
      ((linfty_opNorm_mulVec modV _).trans (mul_le_mul_of_nonneg_left
        (G.norm_residualG_le hNM hε.le hε1 t) (norm_nonneg _))) zero_le_two)
    have hGN : ‖Gm ^ (N + 1)‖ ≤ (KG * ε) ^ (N + 1) :=
      (norm_pow_le Gm (N + 1)).trans (pow_le_pow_left₀ (norm_nonneg _) hGε _)
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (linfty_opNorm_mul _ _) (linfty_opNorm_mul _ _)).trans ?_
    have ht0 : (0 : ℝ) ≤ t ^ N / N.factorial := by have := pow_nonneg ht.1 N; positivity
    have hT0 : (0 : ℝ) ≤ T ^ N / N.factorial := by have := pow_nonneg hT.le N; positivity
    rw [norm_neg, norm_smul, Real.norm_of_nonneg ht0]
    have hYt := hY t ht
    have hXt := hX t
    have htN : t ^ N / N.factorial ≤ T ^ N / N.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 N) (by positivity)
    have hKρ : 0 ≤ Kρ := by have := G.resConstG_nonneg N M; positivity
    have a1 : ‖realify (modV *ᵥ (G.zetaG' N ε t - G.modM M ε t *ᵥ G.zetaG N ε t +
        G.aEG N ε • G.zetaG N ε t + G.bEG N ε • cj (G.zetaG N ε t)))‖ ≤
          Kρ * ε ^ (N + 1) := by
      simp only [Kρ]; linarith
    have a2 := mul_le_mul a1 hYt (norm_nonneg _) (by positivity)
    have a3 : ‖G.subXG N ε t‖ * (t ^ N / N.factorial * ‖Gm ^ (N + 1)‖) ≤
        KX * (T ^ N / N.factorial * (KG * ε) ^ (N + 1)) :=
      mul_le_mul hXt (mul_le_mul htN hGN (norm_nonneg _) hT0)
        (mul_nonneg ht0 (norm_nonneg _)) ((norm_nonneg _).trans hXt)
    have : K * ε ^ (N + 1) =
        Kρ * ε ^ (N + 1) * KY + KX * (T ^ N / N.factorial * (KG * ε) ^ (N + 1)) := by
      simp only [K]; ring
    linarith
  have hvoc := norm_sub_transition_le (continuous_of_modal (h𝒜 ε))
    (fun t => norm_of_modal (h𝒜 ε t) hε.le hε1) hZ hZ'c hT.le hδ
  have hZ0 : Z 0 = G.subXG N ε 0 := by
    simp [hZdef, ypolyS, Finset.sum_range_succ']
  have hZT : Z T = -(G.subXG N ε 0 * ypolyS N Gm T) := by
    simp only [hZdef, subXG]
    rw [G.zetaG_antiperiodic N hνT, Matrix.mulVec_neg]
    have : realify (-(modV *ᵥ G.zetaG N ε 0)) = -realify (modV *ᵥ G.zetaG N ε 0) := by
      ext i j; fin_cases j <;> simp [realify]
    rw [this, Matrix.neg_mul]
  rw [hZ0, hZT] at hvoc
  rw [Periodic.monodromy, zero_add]
  calc _ = ‖-(G.subXG N ε 0 * ypolyS N Gm T) -
        Periodic.transition (𝒜 ε) T 0 * G.subXG N ε 0‖ := by
          rw [← norm_neg]; congr 1; abel
    _ ≤ _ := hvoc
    _ = _ := by ring

variable (G)

/-- **The subbundle of order `N` at `t = 0`**: `X(ε, 0) = [I; 0] + O(ε)`. -/
@[tmio T, powerlib_foundation] theorem subXG_zero (N : ℕ) :
    ∃ c, 0 ≤ c ∧ ∀ ε, 0 ≤ ε → ε ≤ 1 →
      ‖G.subXG N ε 0 - Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0‖ ≤ c * ε := by
  set S := ∑ k ∈ range (N + 1), G.NZG N k
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => G.NZG_nonneg N k
  refine ⟨2 * (‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ * S), by positivity,
    fun ε hε hε1 => ?_⟩
  have h0 : G.ZG N 0 0 = Pi.single (Sum.inl 0) 1 := by
    rw [ZG, evR, cG_zero, Finset.sum_eq_single (1 : ℤ)]
    · simp [HData.eh, c0]
    · intro m _ hm; simp [c0, hm]
    · intro h
      have : (0 : ℤ) ≤ 2 * G.L * N := by positivity
      exact absurd (by simp [hR]; omega) h
  have e : G.subXG N ε 0 - Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 =
      realify (modV *ᵥ ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • G.ZG N (k + 1) 0) := by
    rw [subXG, ← realify_modV_single, ← realify_sub, ← Matrix.mulVec_sub, zetaG,
      Finset.sum_range_succ', pow_zero, one_smul, h0, add_sub_cancel_right]
  rw [e]
  refine (norm_realify_le _).trans ?_
  have hv : ‖∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • G.ZG N (k + 1) 0‖ ≤ ε * S := by
    refine (norm_sum_le _ _).trans ?_
    have hS' : ∑ k ∈ range N, G.NZG N (k + 1) ≤ S := by
      simp only [S]
      rw [Finset.sum_range_succ' (fun k => G.NZG N k)]
      have := G.NZG_nonneg N 0
      linarith
    calc ∑ k ∈ range N, ‖(ε : ℂ) ^ (k + 1) • G.ZG N (k + 1) 0‖ ≤
          ∑ k ∈ range N, ε * G.NZG N (k + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε]
          refine mul_le_mul (by
            calc ε ^ (k + 1) ≤ ε ^ 1 := pow_le_pow_of_le_one hε hε1 (by omega)
              _ = ε := pow_one ε) (norm_evR_le G.base _ _ 0) (norm_nonneg _) hε
      _ = ε * ∑ k ∈ range N, G.NZG N (k + 1) := by rw [Finset.mul_sum]
      _ ≤ ε * S := mul_le_mul_of_nonneg_left hS' hε
  have := (linfty_opNorm_mulVec modV _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  nlinarith

/-- The exponent as a polynomial, `G̃(ε) = ∑_{k < N} εᵏ G_{k+1}`, `G_k = realify2 (a_k, b_k)`. -/
def gG (N : ℕ) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ k ∈ range N, ε ^ k • realify2 (G.aG (k + 1)) (G.bG (k + 1))

/-- **The exponent matrix of order `N` is `ε G̃(ε)`.** -/
@[tmio T, powerlib_foundation] theorem subGG_eq (N : ℕ) (ε : ℝ) :
    G.subGG N ε = ε • G.gG N ε := by
  rw [subGG, aEG, bEG, realify2_sum, Finset.sum_range_succ', gG, Finset.smul_sum]
  have h0 : realify2 ((ε : ℂ) ^ 0 * G.aG 0) ((ε : ℂ) ^ 0 * G.bG 0) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [realify2, aG, bG, aL, bL]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_pow, realify2_ofReal_mul, smul_smul, pow_succ']


end GData

end powerlib.ParametricResonance.GradedHarmonic
