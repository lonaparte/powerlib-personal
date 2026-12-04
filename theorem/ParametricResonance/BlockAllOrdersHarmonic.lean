import theorem.ParametricResonance.BlockFourthOrderClosedForm

/-! # Block cores at every order: the harmonic recursion

`theorem/ParametricResonance/BlockThirdOrderClosedForm.lean` and
`theorem/ParametricResonance/BlockFourthOrderClosedForm.lean` build, for a block core
`BlockAveraging.fullN 0 0 ω A_s A₁ B 0 ε`, an approximate critical Floquet subbundle from harmonics
to third and fourth order. This file builds it at every order `N`, so that the critical exponent
is decided by the harmonic recursion at every order
(`theorem/ParametricResonance/AllOrdersIdentification.lean`).

* The recursion at every order (`cS`, `aS`, `bS`, `rhsS`, by well-founded recursion):
  `c₀ = e_p` at `m = 1`, `a_{n+1} = (lin c_n)(1)_p`, `b_{n+1} = (lin c_n)(−1)_q`
  (`a₀ = b₀ = 0`) and `c_{n+1}(m) = solve m (lin c_n (m) − ∑_{j ≤ n+1} (a_j c_{n+1−j}(m) +
  b_j cj c_{n+1−j}(−m)))` (`cS_succ`); `(jmν − Λ) c_{n+1}(m) = rhs_{n+1}(m)` for every `m`
  (`coeffS`, the solvability at `m = ±1` fixes `a_{n+1}`, `b_{n+1}`); `c_n` has odd harmonics
  `|m| ≤ 2n + 1` (`cS_eq_zero`); the first orders are those of the third- and fourth-order files
  (`cS_low`). The stable block enters only through the resolvents `(jmν − A_s)⁻¹`, odd `m`.
* Harmonic sums over `|m| ≤ R` (`hR`, `evR`, `evR_lin`, `evR_cj`, `hasDerivAt_evR_of_coeff`,
  `evR_antiperiodic`) and the equations of each order (`ode_S`, `ode_S_zero`).
* The approximate Floquet solution of order `N`, `Z = ∑_{k ≤ N} εᵏ Z_k`,
  `a(ε) = ∑ εᵏ a_k`, `b(ε) = ∑ εᵏ b_k` (`zetaS`, `aES`, `bES`, `hasDerivAt_zetaS`): its residual
  is `−εᴺ⁺¹ C(t) Z_N + ∑_{j ≤ N} ∑_{N+1−j ≤ i ≤ N} ε^{j+i}(a_j Z_i + b_j Z̄_i)`
  (`residualS_eq`), of norm `≤ resConstS N · εᴺ⁺¹` (`norm_residualS_le`).
* The real subbundle of order `N` (`subXS`, `subGS = ε gS`, `subGS_eq`, `subXS_residual`) and
  its one-period map (`ypolyS N G t = ∑_{k ≤ N} tᵏGᵏ/k!`, `hasDerivAt_ypolyS`, `ypolyS'_sub`,
  `norm_ypolyS_le`): `‖Φ X(ε, 0) + X(ε, 0) ypolyS N G T‖ ≤ C εᴺ⁺¹` (`subXS_monodromy`),
  `X(ε, 0) = [I; 0] + O(ε)` (`subXS_zero`); `ypolyS N (εg) T = I + ε hS N T g ε`
  (`ypolyS_smul`) with `hS = T g QS`, `QS(0) = I` (`hS_eq_mul`, `QS_zero`).

Scope.
* Generic: harmonic data `HData Y` (`Y` finite) and the block cores of
  `theorem/ParametricResonance/BlockThirdOrderClosedForm.lean` (`fullN 0 0 ω A_s A₁ B 0 ε`,
  `coreData`), `ω > 0`, `T = 2π/ω`, `ρ(e^{TA_s}) < 1`; every order `N`, the estimates for
  `0 < ε ≤ 1` with constants uniform in `ε` (depending on `N`).
* The construction is asymptotic at each order; the convergence of the harmonic series is not
  claimed (and not needed: the frame family is analytic, `BlockAllOrders.frame_family`).
* Generic mathematics; no model family.

Source: the open item of `theorem/ParametricResonance/BlockFourthOrderClosedForm.lean` (the
harmonic recursion at fifth and higher order), the wave-11 question of this library; the reduction
of a linear periodic system to an invariant (Floquet) subbundle by a near-identity harmonic
transformation (Yakubovich–Starzhinskii, *Linear Differential Equations with Periodic
Coefficients*; Nayfeh–Mook, *Nonlinear Oscillations*, Ch. 5);
`BlockThirdOrderClosedForm.HData.solve_spec`, `BlockThirdOrderClosedForm.norm_sub_transition_le`,
`BlockThirdOrderClosedForm.fullB_modal`, `BlockThirdOrderClosedForm.resolvent_of_spectralRadius`,
`Finset.sum_range_diag_flip`, `Real.sum_le_exp_of_nonneg`.

Results.
* `cS`, `aS`, `bS`, `rhsS`, `cS_zero`, `cS_succ`, `cS_eq_zero`, `coeffS`, `coeffS_zero`,
  `cS_low` — the recursion at every order.
* `hR`, `evR`, `evR_add`, `evR_sub`, `evR_smul`, `evR_sum`, `evR_mulVec`, `evR_lin`, `evR_cj`,
  `hasDerivAt_evR`, `hasDerivAt_evR_of_coeff`, `norm_evR_le`, `evR_antiperiodic`,
  `continuous_evR`, `ode_S`, `ode_S_zero` — harmonic sums and the equations of each order.
* `ZS`, `zetaS`, `aES`, `bES`, `zetaS'`, `hasDerivAt_zetaS`, `residualS_eq`, `NZ`, `resConstS`,
  `NZ_nonneg`, `resConstS_nonneg`, `norm_residualS_le`, `abConstS`, `norm_aES_bES_le`,
  `norm_zetaS_le`, `zetaS_antiperiodic`, `continuous_zetaS'` — the solution of order `N`.
* `subXS`, `subXS'`, `subGS`, `hasDerivAt_subXS`, `subXS_residual`, `ypolyS`, `ypolyS'`,
  `hasDerivAt_ypolyS`, `ypolyS'_sub`, `ypolyS_comm`, `norm_ypolyS_le`, `subXS_monodromy`,
  `subXS_zero` — the subbundle of order `N`.
* `gS`, `subGS_eq`, `hS`, `QS`, `ypolyS_smul`, `hS_eq_mul`, `QS_zero` — the exponent as a
  polynomial in `ε`.

Corrections.
None: an extension (every order of the harmonic recursion of `BlockThirdOrderClosedForm`).

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.BlockAllOrdersHarmonic

open Matrix Complex Set Filter Topology Finset
open scoped Matrix.Norms.Operator
open Transform (complexSymm)
open BlockThirdOrderClosedForm

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ## The harmonic recursion at every order -/

section Recursion

variable (D : HData Y)

/-- **The harmonic coefficients at every order**: `c₀ = e^{jνt} e_p` (`c0`) and
`c_{n+1}(m) = solve m (lin c_n (m) − ∑_{i ≤ n} (a_{i+1} c_{n−i}(m) + b_{i+1} cj c_{n−i}(−m)))`
with `a_{i+1} = (lin c_i)(1)_p`, `b_{i+1} = (lin c_i)(−1)_q`. -/
def cS : ℕ → ℤ → Fin 2 ⊕ Y → ℂ
  | 0 => c0
  | n + 1 => fun m => D.solve m (D.lin (cS n) m - ∑ i : Fin (n + 1),
      (D.lin (cS i) 1 (Sum.inl 0) • cS (n - i) m +
        D.lin (cS i) (-1) (Sum.inl 1) • cj (cS (n - i) (-m))))
termination_by n => n
decreasing_by all_goals omega

/-- The shift coefficients `a_n` at every order (`a₀ = 0`, `a_{n+1} = (lin c_n)(1)_p`). -/
def aS : ℕ → ℂ
  | 0 => 0
  | n + 1 => D.lin (cS D n) 1 (Sum.inl 0)

/-- The pump coefficients `b_n` at every order (`b₀ = 0`, `b_{n+1} = (lin c_n)(−1)_q`). -/
def bS : ℕ → ℂ
  | 0 => 0
  | n + 1 => D.lin (cS D n) (-1) (Sum.inl 1)

/-- The right-hand side at order `n + 1`:
`lin c_n (m) − ∑_{j ≤ n+1} (a_j c_{n+1−j}(m) + b_j cj c_{n+1−j}(−m))`. -/
def rhsS (n : ℕ) (m : ℤ) : Fin 2 ⊕ Y → ℂ :=
  D.lin (cS D n) m - ∑ j ∈ range (n + 2),
    (aS D j • cS D (n + 1 - j) m + bS D j • cj (cS D (n + 1 - j) (-m)))

@[tmio T, powerlib_foundation] theorem cS_zero : cS D 0 = c0 := by
  rw [cS]

@[tmio T, powerlib_foundation] theorem cS_succ (n : ℕ) (m : ℤ) :
    cS D (n + 1) m = D.solve m (rhsS D n m) := by
  rw [cS]
  beta_reduce
  rw [rhsS, Finset.sum_range_succ', Fin.sum_univ_eq_sum_range
    (fun i => D.lin (cS D i) 1 (Sum.inl 0) • cS D (n - i) m +
      D.lin (cS D i) (-1) (Sum.inl 1) • cj (cS D (n - i) (-m)))]
  simp only [aS, bS, zero_smul, add_zero]
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show n + 1 - (i + 1) = n - i by omega]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem cj_zero'' : cj (0 : Fin 2 ⊕ Y → ℂ) = 0 := by
  funext i; simp [cj]

@[tmio T, powerlib_foundation] private theorem solve_zero'' (m : ℤ) :
    D.solve m (0 : Fin 2 ⊕ Y → ℂ) = 0 := by
  funext i; rcases i with k | y
  · fin_cases k <;> simp [HData.solve]
  · have h : (fun _ : Y => (0 : ℂ)) = 0 := rfl
    simp only [HData.solve, Sum.elim_inr, Pi.zero_apply, h, Matrix.mulVec_zero]

/-- **Supports**: `c_n` has odd harmonics `|m| ≤ 2n + 1` only. -/
@[tmio T, powerlib_foundation] theorem cS_eq_zero (n : ℕ) (m : ℤ)
    (h : ¬Odd m ∨ 2 * (n : ℤ) + 1 < |m|) : cS D n m = 0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    rcases n with _ | n
    · rw [cS_zero]
      have : m ≠ 1 := by
        rintro rfl
        rcases h with h | h
        · exact h (by decide)
        · simp at h
      simp [c0, this]
    · rw [cS_succ]
      have hlow : ∀ k ≤ n, ∀ m' : ℤ, (¬Odd m' ∨ 2 * (n : ℤ) + 1 < |m'|) → cS D k m' = 0 := by
        intro k hk m' hm'
        refine ih k (by omega) m' ?_
        rcases hm' with h' | h'
        · exact Or.inl h'
        · right; omega
      have e1 : D.lin (cS D n) m = 0 := by
        have z0 := hlow n le_rfl m (by
          rcases h with h | h
          · exact Or.inl h
          · right; push_cast at h; omega)
        have z1 := hlow n le_rfl (m - 2) (by
          rcases h with h | h
          · left; intro ho; exact h (by
              have := ho.add_even (show Even (2 : ℤ) by decide); simpa using this)
          · right; push_cast at h
            have := abs_cases m; have := abs_cases (m - 2); omega)
        have z2 := hlow n le_rfl (m + 2) (by
          rcases h with h | h
          · left; intro ho; exact h (by
              have := ho.sub_even (show Even (2 : ℤ) by decide); simpa using this)
          · right; push_cast at h
            have := abs_cases m; have := abs_cases (m + 2); omega)
        simp [HData.lin, z0, z1, z2]
      have e2 : ∀ j ∈ range (n + 2), aS D j • cS D (n + 1 - j) m +
          bS D j • cj (cS D (n + 1 - j) (-m)) = 0 := by
        intro j hj
        rcases j with _ | j
        · simp [aS, bS]
        · have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
          have za := hlow (n + 1 - (j + 1)) (by omega) m (by
            rcases h with h | h
            · exact Or.inl h
            · right; push_cast at h; omega)
          have zb := hlow (n + 1 - (j + 1)) (by omega) (-m) (by
            rcases h with h | h
            · left; intro ho; exact h (by simpa using ho.neg)
            · right; push_cast at h; rw [abs_neg]; omega)
          rw [za, zb, cj_zero'', smul_zero, smul_zero, add_zero]
      rw [rhsS, e1, Finset.sum_eq_zero e2, sub_zero, solve_zero'']

@[tmio T, powerlib_foundation] private theorem cS_one_p (n : ℕ) :
    cS D (n + 1) 1 (Sum.inl 0) = 0 := by
  rw [cS_succ]; simp [HData.solve]

@[tmio T, powerlib_foundation] private theorem cS_neg_one_q (n : ℕ) :
    cS D (n + 1) (-1) (Sum.inl 1) = 0 := by
  rw [cS_succ]; simp [HData.solve]

/-- Solvability at `m = 1`: the `p`-component of the right-hand side vanishes. -/
@[tmio T, powerlib_foundation] private theorem rhsS_p (n : ℕ) : rhsS D n 1 (Sum.inl 0) = 0 := by
  rw [rhsS, Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single (n + 1)]
  · simp [cS_zero, c0, cj, aS]
  · intro j hj hne
    have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
    obtain ⟨k, hk⟩ : ∃ k, n + 1 - j = k + 1 := ⟨n - j, by omega⟩
    have hr : Fin.rev (0 : Fin 2) = 1 := rfl
    simp [hk, cS_one_p, cj, hr, cS_neg_one_q]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Solvability at `m = −1`: the `q`-component of the right-hand side vanishes. -/
@[tmio T, powerlib_foundation] private theorem rhsS_q (n : ℕ) :
    rhsS D n (-1) (Sum.inl 1) = 0 := by
  rw [rhsS, Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single (n + 1)]
  · have hr : Fin.rev (1 : Fin 2) = 0 := rfl
    simp [cS_zero, c0, cj, bS, hr]
  · intro j hj hne
    have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
    obtain ⟨k, hk⟩ : ∃ k, n + 1 - j = k + 1 := ⟨n - j, by omega⟩
    have hr : Fin.rev (1 : Fin 2) = 0 := rfl
    simp [hk, cS_neg_one_q, cj, hr, cS_one_p]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

@[tmio T, powerlib_foundation] private theorem rhsS_even (n : ℕ) {m : ℤ} (hm : ¬Odd m) :
    rhsS D n m = 0 := by
  have h := cS_eq_zero D (n + 1) m (Or.inl hm)
  rw [cS_succ] at h
  have z0 := cS_eq_zero D n m (Or.inl hm)
  have z1 := cS_eq_zero D n (m - 2) (Or.inl fun ho => hm (by
    have := ho.add_even (show Even (2 : ℤ) by decide); simpa using this))
  have z2 := cS_eq_zero D n (m + 2) (Or.inl fun ho => hm (by
    have := ho.sub_even (show Even (2 : ℤ) by decide); simpa using this))
  have e2 : ∀ j ∈ range (n + 2), aS D j • cS D (n + 1 - j) m +
      bS D j • cj (cS D (n + 1 - j) (-m)) = 0 := by
    intro j _
    rw [cS_eq_zero D _ m (Or.inl hm), cS_eq_zero D _ (-m) (Or.inl fun ho => hm (by
      simpa using ho.neg)), cj_zero'', smul_zero, smul_zero, add_zero]
  rw [rhsS, Finset.sum_eq_zero e2, sub_zero]
  simp [HData.lin, z0, z1, z2]

variable {D}

/-- **The harmonic equation at every order**: `(jmν − Λ) c_{n+1}(m) = rhs_{n+1}(m)`. -/
@[tmio T, powerlib_foundation] theorem coeffS (hν : D.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      D.As.map (algebraMap ℝ ℂ)).det) (n : ℕ) (m : ℤ) :
    (I * (m : ℂ) * (D.ν : ℂ)) • cS D (n + 1) m - D.Λ *ᵥ cS D (n + 1) m = rhsS D n m := by
  by_cases hm : Odd m
  · rw [cS_succ]
    exact D.solve_spec hν (hres m hm) (fun h => h ▸ rhsS_p D n) (fun h => h ▸ rhsS_q D n)
  · rw [cS_eq_zero D (n + 1) m (Or.inl hm), rhsS_even D n hm, smul_zero, Matrix.mulVec_zero,
      sub_zero]

/-- The order-zero coefficients satisfy `(jmν − Λ) c₀(m) = 0`. -/
@[tmio T, powerlib_foundation] theorem coeffS_zero (m : ℤ) :
    (I * (m : ℂ) * (D.ν : ℂ)) • cS D 0 m - D.Λ *ᵥ cS D 0 m = 0 := by
  rw [cS_zero]; exact HData.coeff0 m

end Recursion

/-! ### The first orders are those of the third- and fourth-order files -/

section Low

variable (D : HData Y)

/-- **The recursion at every order extends the first four orders**: `c₁, c₂, c₃` are
`HData.c1`, `HData.c2`, `HData.c3`, and `a_k`, `b_k` (`k ≤ 4`) are `HData.a1` … `HData.b3`,
`BlockFourthOrderClosedForm.a4`, `b4`. -/
@[tmio T, powerlib_foundation] theorem cS_low :
    cS D 1 = D.c1 ∧ cS D 2 = D.c2 ∧ cS D 3 = D.c3 ∧
      aS D 1 = D.a1 ∧ aS D 2 = D.a2 ∧ aS D 3 = D.a3 ∧ aS D 4 = BlockFourthOrderClosedForm.a4 D ∧
      bS D 1 = D.b1 ∧ bS D 2 = D.b2 ∧ bS D 3 = D.b3 ∧ bS D 4 = BlockFourthOrderClosedForm.b4 D := by
  have e0 := cS_zero D
  have hza : aS D 0 = 0 := rfl
  have hzb : bS D 0 = 0 := rfl
  have ha1 : aS D 1 = D.a1 := by simp [aS, e0, HData.a1]
  have hb1 : bS D 1 = D.b1 := by simp [bS, e0, HData.b1]
  have e1 : cS D 1 = D.c1 := by
    funext m
    rw [cS_succ, rhsS, HData.c1, HData.rhs1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ha1, hb1, e0, hza, hzb,
      zero_smul, Nat.sub_self, Nat.sub_zero]
    congr 1
    abel
  have ha2 : aS D 2 = D.a2 := by simp [aS, e1, HData.a2]
  have hb2 : bS D 2 = D.b2 := by simp [bS, e1, HData.b2]
  have e2 : cS D 2 = D.c2 := by
    funext m
    rw [cS_succ, rhsS, HData.c2, HData.rhs2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ha1, hb1, ha2, hb2, e0, e1,
      hza, hzb, zero_smul, Nat.reduceSub, Nat.reduceAdd]
    congr 1
    abel
  have ha3 : aS D 3 = D.a3 := by simp [aS, e2, HData.a3]
  have hb3 : bS D 3 = D.b3 := by simp [bS, e2, HData.b3]
  have e3 : cS D 3 = D.c3 := by
    funext m
    rw [cS_succ, rhsS, HData.c3, HData.rhs3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ha1, hb1, ha2, hb2, ha3,
      hb3, e0, e1, e2, hza, hzb, zero_smul, Nat.reduceSub, Nat.reduceAdd]
    congr 1
    abel
  refine ⟨e1, e2, e3, ha1, ha2, ha3, ?_, hb1, hb2, hb3, ?_⟩
  · simp [aS, e3, BlockFourthOrderClosedForm.a4]
  · simp [bS, e3, BlockFourthOrderClosedForm.b4]

end Low

/-! ## Harmonic sums over `|m| ≤ R` -/

/-- The range `−R ≤ m ≤ R` of the harmonic sums. -/
def hR (R : ℕ) : Finset ℤ := Finset.Icc (-(R : ℤ)) R

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem sum_hR_shift {V : Type*} [AddCommMonoid V] (R : ℕ)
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

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem cj_add'' (v w : Fin 2 ⊕ Y → ℂ) :
    cj (v + w) = cj v + cj w := by
  funext i; simp [cj]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem cj_smul'' (z : ℂ) (v : Fin 2 ⊕ Y → ℂ) :
    cj (z • v) = star z • cj v := by
  funext i; simp [cj]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem cj_sum'' {ι : Type*} (s : Finset ι)
    (f : ι → Fin 2 ⊕ Y → ℂ) : cj (∑ i ∈ s, f i) = ∑ i ∈ s, cj (f i) := by
  funext j; simp [cj, Finset.sum_apply]

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem cj_ofReal_pow_smul'' (r : ℝ) (n : ℕ)
    (v : Fin 2 ⊕ Y → ℂ) : cj ((r : ℂ) ^ n • v) = (r : ℂ) ^ n • cj v := by
  funext i; simp [cj, ← Complex.ofReal_pow, Complex.conj_ofReal]

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem norm_cj_le'' (v : Fin 2 ⊕ Y → ℂ) :
    ‖cj v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
  rw [cj, norm_star]
  exact norm_le_pi_norm v _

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

omit [DecidableEq Y] in
/-- **Reindexing the modulation** over `|m| ≤ R`, for coefficients supported in `|m| ≤ R − 2`. -/
@[tmio T, powerlib_foundation] theorem evR_lin (R : ℕ) (c : ℤ → Fin 2 ⊕ Y → ℂ)
    (hc : ∀ m, c m ≠ 0 → -(R : ℤ) + 2 ≤ m ∧ m ≤ R - 2) (t : ℝ) :
    evR D R (D.lin c) t = D.modC t *ᵥ evR D R c t := by
  have hp : ∑ m ∈ hR R, D.eh m t • (D.Ap *ᵥ c (m - 2)) =
      ∑ m ∈ hR R, D.eh (m + 2) t • (D.Ap *ᵥ c m) := by
    have := sum_hR_shift R (fun m => D.eh (m + 2) t • (D.Ap *ᵥ c m)) (-2) (fun m hm => by
      have hcm : c m ≠ 0 := fun h => hm (by simp [h])
      obtain ⟨h1, h2⟩ := hc m hcm
      simp only [hR, Finset.mem_Icc]; omega)
    simpa [sub_eq_add_neg] using this
  have hm : ∑ m ∈ hR R, D.eh m t • (D.Am *ᵥ c (m + 2)) =
      ∑ m ∈ hR R, D.eh (m - 2) t • (D.Am *ᵥ c m) := by
    have := sum_hR_shift R (fun m => D.eh (m - 2) t • (D.Am *ᵥ c m)) 2 (fun m hm => by
      have hcm : c m ≠ 0 := fun h => hm (by simp [h])
      obtain ⟨h1, h2⟩ := hc m hcm
      simp only [hR, Finset.mem_Icc]; omega)
    simpa using this
  simp only [evR, HData.lin, smul_add, Finset.sum_add_distrib, hp, hm, HData.modC,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sum, Matrix.mulVec_smul, smul_smul]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [D.eh_add, mul_comm]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [sub_eq_add_neg, D.eh_add, mul_comm]

omit [Fintype Y] [DecidableEq Y] in
/-- **Conjugation of a harmonic sum** over `|m| ≤ R`. -/
@[tmio T, powerlib_foundation] theorem evR_cj (R : ℕ) (c : ℤ → Fin 2 ⊕ Y → ℂ) (t : ℝ) :
    evR D R (fun m => cj (c (-m))) t = cj (evR D R c t) := by
  rw [evR, evR, cj_sum'']
  simp only [cj_smul'', D.star_eh]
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

/-! ## The harmonic equations as differential equations -/

section Ode

variable {D : HData Y}

@[tmio T, powerlib_foundation] private theorem rhsS_fun (n : ℕ) :
    rhsS D n = D.lin (cS D n) - ∑ j ∈ range (n + 2),
      (aS D j • cS D (n + 1 - j) + bS D j • fun m => cj (cS D (n + 1 - j) (-m))) := by
  funext m
  simp [rhsS, Finset.sum_apply]

/-- **The equation of order `n + 1`** of the approximate Floquet solution
(`Z_k = ∑_{|m| ≤ R} e^{jmνt} c_k(m)`, `2n + 3 ≤ R`):
`Z_{n+1}' = ΛZ_{n+1} + C(t)Z_n − ∑_{j ≤ n+1} (a_j Z_{n+1−j} + b_j Z̄_{n+1−j})`. -/
@[tmio T, powerlib_foundation] theorem ode_S (hν : D.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      D.As.map (algebraMap ℝ ℂ)).det) (n : ℕ) {R : ℕ} (hR : 2 * n + 3 ≤ R) (t : ℝ) :
    HasDerivAt (evR D R (cS D (n + 1))) (D.Λ *ᵥ evR D R (cS D (n + 1)) t +
      (D.modC t *ᵥ evR D R (cS D n) t - ∑ j ∈ range (n + 2),
        (aS D j • evR D R (cS D (n + 1 - j)) t + bS D j • cj (evR D R (cS D (n + 1 - j)) t))))
      t := by
  have h := hasDerivAt_evR_of_coeff D R (coeffS hν hres n) t
  have hsupp : ∀ m, cS D n m ≠ 0 → -(R : ℤ) + 2 ≤ m ∧ m ≤ R - 2 := by
    intro m hm
    by_contra hc
    exact hm (cS_eq_zero D n m (Or.inr (by have := abs_cases m; omega)))
  rw [rhsS_fun, evR_sub D, evR_sum D, evR_lin D R _ hsupp] at h
  convert h using 3
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evR_add D, evR_smul D, evR_smul D, evR_cj D]

@[tmio T, powerlib_foundation] theorem ode_S_zero (R : ℕ) (t : ℝ) :
    HasDerivAt (evR D R (cS D 0)) (D.Λ *ᵥ evR D R (cS D 0) t) t := by
  have h := hasDerivAt_evR_of_coeff D R (r := 0) (fun m => coeffS_zero m) t
  have e : evR D R 0 t = 0 := by simp [evR]
  rwa [e, add_zero] at h

end Ode


/-! ## The approximate Floquet solution of order `N` -/

section Solution

variable (D : HData Y)

/-- The harmonic sum `Z_k` of order `k` in the construction of order `N` (range `2N + 1`). -/
def ZS (N k : ℕ) (t : ℝ) : Fin 2 ⊕ Y → ℂ := evR D (2 * N + 1) (cS D k) t

/-- The approximate Floquet solution of order `N`, `Z = ∑_{k ≤ N} εᵏ Z_k`. -/
def zetaS (N : ℕ) (ε t : ℝ) : Fin 2 ⊕ Y → ℂ := ∑ k ∈ range (N + 1), (ε : ℂ) ^ k • ZS D N k t

/-- The exponent coefficient `a(ε) = ∑_{k ≤ N} εᵏ a_k`. -/
def aES (N : ℕ) (ε : ℝ) : ℂ := ∑ k ∈ range (N + 1), (ε : ℂ) ^ k * aS D k

/-- The conjugate coefficient `b(ε) = ∑_{k ≤ N} εᵏ b_k`. -/
def bES (N : ℕ) (ε : ℝ) : ℂ := ∑ k ∈ range (N + 1), (ε : ℂ) ^ k * bS D k

/-- The derivative of `zetaS`. -/
def zetaS' (N : ℕ) (ε t : ℝ) : Fin 2 ⊕ Y → ℂ :=
  D.Λ *ᵥ ZS D N 0 t + ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • (D.Λ *ᵥ ZS D N (k + 1) t +
    (D.modC t *ᵥ ZS D N k t - ∑ j ∈ range (k + 2),
      (aS D j • ZS D N (k + 1 - j) t + bS D j • cj (ZS D N (k + 1 - j) t))))

variable {D}

@[tmio T, powerlib_foundation] theorem hasDerivAt_zetaS (hν : D.ν ≠ 0)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      D.As.map (algebraMap ℝ ℂ)).det) (N : ℕ) (ε t : ℝ) :
    HasDerivAt (zetaS D N ε) (zetaS' D N ε t) t := by
  have e : zetaS D N ε =
      fun t => ZS D N 0 t + ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • ZS D N (k + 1) t := by
    funext t'; rw [zetaS, Finset.sum_range_succ', pow_zero, one_smul, add_comm]
  rw [e]
  have hs := HasDerivAt.sum (u := range N) (A := fun k t => (ε : ℂ) ^ (k + 1) • ZS D N (k + 1) t)
    (A' := fun k => (ε : ℂ) ^ (k + 1) • (D.Λ *ᵥ ZS D N (k + 1) t + (D.modC t *ᵥ ZS D N k t -
      ∑ j ∈ range (k + 2), (aS D j • ZS D N (k + 1 - j) t + bS D j • cj (ZS D N (k + 1 - j) t)))))
    (fun k hk => (ode_S hν hres k (R := 2 * N + 1) (by have := Finset.mem_range.mp hk; omega)
      t).const_smul ((ε : ℂ) ^ (k + 1)))
  convert (ode_S_zero (D := D) (2 * N + 1) t).add hs using 1
  · funext t'; simp [Finset.sum_apply, ZS]
  · rfl

variable (D)

@[tmio T, powerlib_foundation] private theorem w_zero (Z : Fin 2 ⊕ Y → ℂ) :
    aS D 0 • Z + bS D 0 • cj Z = 0 := by
  simp [aS, bS]

/-- **The residual of the solution of order `N` is of order `N + 1`**:
`Z' − (Λ + εC(t))Z + a(ε)Z + b(ε)Z̄ = −εᴺ⁺¹ C(t)Z_N +
∑_{j ≤ N} ∑_{N + 1 − j ≤ i ≤ N} ε^{j+i} (a_j Z_i + b_j Z̄_i)`. -/
@[tmio T, powerlib_foundation] theorem residualS_eq (N : ℕ) (ε t : ℝ) :
    zetaS' D N ε t - (D.Λ + (ε : ℂ) • D.modC t) *ᵥ zetaS D N ε t + aES D N ε • zetaS D N ε t +
        bES D N ε • cj (zetaS D N ε t) =
      -((ε : ℂ) ^ (N + 1) • (D.modC t *ᵥ ZS D N N t)) +
        ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1) \ range (N + 1 - j),
          (ε : ℂ) ^ (j + i) • (aS D j • ZS D N i t + bS D j • cj (ZS D N i t)) := by
  set Z : ℕ → Fin 2 ⊕ Y → ℂ := fun k => ZS D N k t with hZ
  set w : ℕ → ℕ → Fin 2 ⊕ Y → ℂ := fun j i => aS D j • Z i + bS D j • cj (Z i) with hw
  have hw0 : w 0 0 = 0 := w_zero D _
  -- the linear part
  have hlin : (D.Λ + (ε : ℂ) • D.modC t) *ᵥ zetaS D N ε t =
      (D.Λ *ᵥ Z 0 + ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • (D.Λ *ᵥ Z (k + 1))) +
        (∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • (D.modC t *ᵥ Z k) +
          (ε : ℂ) ^ (N + 1) • (D.modC t *ᵥ Z N)) := by
    have e1 : D.Λ *ᵥ zetaS D N ε t =
        D.Λ *ᵥ Z 0 + ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • (D.Λ *ᵥ Z (k + 1)) := by
      rw [zetaS, Matrix.mulVec_sum, Finset.sum_range_succ', add_comm]
      simp [Matrix.mulVec_smul, hZ]
    have e2 : ((ε : ℂ) • D.modC t) *ᵥ zetaS D N ε t =
        ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • (D.modC t *ᵥ Z k) +
          (ε : ℂ) ^ (N + 1) • (D.modC t *ᵥ Z N) := by
      rw [zetaS, Matrix.mulVec_sum, Finset.sum_range_succ]
      simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, ← pow_succ, hZ]
    rw [Matrix.add_mulVec, e1, e2]
  -- the exponent part
  have hexp : aES D N ε • zetaS D N ε t + bES D N ε • cj (zetaS D N ε t) =
      ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1), (ε : ℂ) ^ (j + i) • w j i := by
    rw [zetaS, cj_sum'', aES, bES, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw, hZ, cj_ofReal_pow_smul'', smul_add, smul_smul, pow_add]
    congr 1 <;> ring_nf
  -- the convolution in `zetaS'`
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
  have hd : zetaS' D N ε t = D.Λ *ᵥ Z 0 + ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • (D.Λ *ᵥ Z (k + 1)) +
      ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • (D.modC t *ᵥ Z k) -
      ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • ∑ j ∈ range (k + 2), w j (k + 1 - j) := by
    simp only [zetaS', hw, hZ, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    abel
  rw [add_assoc, hexp, hd, hlin, hconv, hsplit]
  abel

end Solution


/-! ### The bound of the residual -/

section Bounds

variable (D : HData Y)

/-- `∑_{|m| ≤ 2N+1} ‖c_i(m)‖`. -/
def NZ (N i : ℕ) : ℝ := ∑ m ∈ hR (2 * N + 1), ‖cS D i m‖

/-- The constant of the residual bound of order `N`. -/
def resConstS (N : ℕ) : ℝ :=
  (‖D.C‖ + ‖D.Ap‖ + ‖D.Am‖) * NZ D N N +
    ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1), (‖aS D j‖ + ‖bS D j‖) * NZ D N i

@[tmio T, powerlib_foundation] theorem NZ_nonneg (N i : ℕ) : 0 ≤ NZ D N i :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

@[tmio T, powerlib_foundation] theorem resConstS_nonneg (N : ℕ) : 0 ≤ resConstS D N := by
  have h1 := NZ_nonneg D N N
  have h2 : 0 ≤ ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1), (‖aS D j‖ + ‖bS D j‖) * NZ D N i :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => by
      have := NZ_nonneg D N i; positivity
  unfold resConstS
  positivity

/-- **The residual bound of order `N`**:
`‖Z' − (Λ + εC(t))Z + a(ε)Z + b(ε)Z̄‖ ≤ resConstS N · εᴺ⁺¹` for `0 ≤ ε ≤ 1`. -/
@[tmio T, powerlib_foundation] theorem norm_residualS_le (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (t : ℝ) :
    ‖zetaS' D N ε t - (D.Λ + (ε : ℂ) • D.modC t) *ᵥ zetaS D N ε t + aES D N ε • zetaS D N ε t +
        bES D N ε • cj (zetaS D N ε t)‖ ≤ resConstS D N * ε ^ (N + 1) := by
  rw [residualS_eq]
  have hZ : ∀ i, ‖ZS D N i t‖ ≤ NZ D N i := fun i => norm_evR_le D _ _ t
  have hM := D.norm_modC_le t
  refine (norm_add_le _ _).trans ?_
  have t1 : ‖-((ε : ℂ) ^ (N + 1) • (D.modC t *ᵥ ZS D N N t))‖ ≤
      ε ^ (N + 1) * ((‖D.C‖ + ‖D.Ap‖ + ‖D.Am‖) * NZ D N N) := by
    rw [norm_neg, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left ((linfty_opNorm_mulVec _ _).trans
      (mul_le_mul hM (hZ N) (norm_nonneg _) (by positivity))) (by positivity)
  have t2 : ‖∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1) \ range (N + 1 - j),
      (ε : ℂ) ^ (j + i) • (aS D j • ZS D N i t + bS D j • cj (ZS D N i t))‖ ≤
      ε ^ (N + 1) * ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1),
        (‖aS D j‖ + ‖bS D j‖) * NZ D N i := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i hi => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i _ _ => by
        have := NZ_nonneg D N i; positivity)
    have hi' : N + 1 ≤ j + i := by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
      have := Finset.mem_range.mp hj
      omega
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε]
    have hp : ε ^ (j + i) ≤ ε ^ (N + 1) := pow_le_pow_of_le_one hε hε1 hi'
    have hw : ‖aS D j • ZS D N i t + bS D j • cj (ZS D N i t)‖ ≤
        (‖aS D j‖ + ‖bS D j‖) * NZ D N i := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hZ i) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left ((norm_cj_le'' _).trans (hZ i)) (norm_nonneg _))
    exact mul_le_mul hp hw (norm_nonneg _) (by positivity)
  calc _ ≤ ε ^ (N + 1) * ((‖D.C‖ + ‖D.Ap‖ + ‖D.Am‖) * NZ D N N) +
        ε ^ (N + 1) * ∑ j ∈ range (N + 1), ∑ i ∈ range (N + 1),
          (‖aS D j‖ + ‖bS D j‖) * NZ D N i := add_le_add t1 t2
    _ = resConstS D N * ε ^ (N + 1) := by rw [resConstS]; ring

/-- The bound of `‖a(ε)‖ + ‖b(ε)‖` per unit `ε` at order `N`. -/
def abConstS (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), (‖aS D k‖ + ‖bS D k‖)

@[tmio T, powerlib_foundation] theorem norm_aES_bES_le (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) : ‖aES D N ε‖ + ‖bES D N ε‖ ≤ abConstS D N * ε := by
  have hk : ∀ k (z : ℂ), (k = 0 → z = 0) → ‖(ε : ℂ) ^ k * z‖ ≤ ε * ‖z‖ := by
    intro k z hz
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε]
    rcases k with _ | k
    · simp [hz rfl]
    · exact mul_le_mul_of_nonneg_right (by
        calc ε ^ (k + 1) ≤ ε ^ 1 := pow_le_pow_of_le_one hε hε1 (by omega)
          _ = ε := pow_one ε) (norm_nonneg _)
  have ha : ‖aES D N ε‖ ≤ ∑ k ∈ range (N + 1), ε * ‖aS D k‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hk k _ (fun h => by subst h; rfl))
  have hb : ‖bES D N ε‖ ≤ ∑ k ∈ range (N + 1), ε * ‖bS D k‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hk k _ (fun h => by subst h; rfl))
  calc _ ≤ ∑ k ∈ range (N + 1), ε * ‖aS D k‖ + ∑ k ∈ range (N + 1), ε * ‖bS D k‖ :=
        add_le_add ha hb
    _ = abConstS D N * ε := by
        rw [abConstS, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring

@[tmio T, powerlib_foundation] theorem norm_zetaS_le (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (t : ℝ) : ‖zetaS D N ε t‖ ≤ ∑ k ∈ range (N + 1), NZ D N k := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hε hε1)).trans
    (norm_evR_le D _ _ t)

@[tmio T, powerlib_foundation] theorem zetaS_antiperiodic (N : ℕ) {T : ℝ}
    (hT : D.ν * T = Real.pi) (ε : ℝ) : zetaS D N ε T = -zetaS D N ε 0 := by
  rw [zetaS, zetaS, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ZS, ZS, evR_antiperiodic D _ (fun m h => by
    by_contra ho; exact h (cS_eq_zero D k m (Or.inl ho))) hT, smul_neg]

@[tmio T, powerlib_foundation] theorem continuous_zetaS' (N : ℕ) (ε : ℝ) :
    Continuous (zetaS' D N ε) := by
  have hZ : ∀ k, Continuous (ZS D N k) := fun k => continuous_evR D _ _
  have he : ∀ m : ℤ, Continuous (D.eh m) := fun m => by unfold HData.eh; fun_prop
  have hM : Continuous D.modC :=
    (continuous_const.add ((he 2).smul continuous_const)).add ((he (-2)).smul continuous_const)
  have hcj : Continuous (cj : (Fin 2 ⊕ Y → ℂ) → (Fin 2 ⊕ Y → ℂ)) :=
    continuous_pi fun i => (continuous_apply _).star
  unfold zetaS'
  refine (continuous_const.matrix_mulVec (hZ 0)).add (continuous_finsetSum _ fun k _ => ?_)
  have hs : Continuous fun t => ∑ j ∈ range (k + 2), (aS D j • ZS D N (k + 1 - j) t +
      bS D j • cj (ZS D N (k + 1 - j) t)) := by
    refine continuous_finsetSum _ fun j _ => ?_
    have h1 : Continuous fun t => aS D j • ZS D N (k + 1 - j) t :=
      (continuous_const (y := aS D j)).smul (hZ _)
    have h2 : Continuous fun t => bS D j • cj (ZS D N (k + 1 - j) t) :=
      (continuous_const (y := bS D j)).smul (hcj.comp (hZ _))
    exact h1.add h2
  exact (continuous_const (y := (ε : ℂ) ^ (k + 1))).smul
    ((continuous_const.matrix_mulVec (hZ (k + 1))).add ((hM.matrix_mulVec (hZ k)).sub hs))

end Bounds

/-! ## The subbundle of order `N` in real coordinates -/

section Core

variable (ω : ℝ) (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
  (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)

/-- The real `n × 2` approximate critical subbundle of order `N`. -/
def subXS (N : ℕ) (ε t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ :=
  realify (modV *ᵥ zetaS (coreData ω As A B) N ε t)

/-- Its derivative. -/
def subXS' (N : ℕ) (ε t : ℝ) : Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ :=
  realify (modV *ᵥ zetaS' (coreData ω As A B) N ε t)

/-- The real exponent matrix of order `N`, `G(ε) = realify2 (a(ε), b(ε))`. -/
def subGS (N : ℕ) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  realify2 (aES (coreData ω As A B) N ε) (bES (coreData ω As A B) N ε)

@[tmio T, powerlib_foundation] theorem hasDerivAt_subXS (hω : 0 < ω)
    (hres : ∀ m : ℤ, Odd m → IsUnit ((I * (m : ℂ) * ((ω / 2 : ℝ) : ℂ)) • (1 : Matrix Y Y ℂ) -
      As.map (algebraMap ℝ ℂ)).det) (N : ℕ) (ε t : ℝ) :
    HasDerivAt (subXS ω As A B N ε) (subXS' ω As A B N ε t) t := by
  have hν : (coreData ω As A B).ν ≠ 0 := by simp [coreData]; exact hω.ne'
  exact (realV.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_zetaS (D := coreData ω As A B) hν hres N ε t) :)

/-- **The real residual of the subbundle of order `N`.** -/
@[tmio T, powerlib_foundation] theorem subXS_residual (N : ℕ) (ε t : ℝ) :
    subXS' ω As A B N ε t - BlockAveraging.fullN 0 0 ω As A B 0 ε t * subXS ω As A B N ε t +
        subXS ω As A B N ε t * subGS ω As A B N ε =
      realify (modV *ᵥ (zetaS' (coreData ω As A B) N ε t -
        ((coreData ω As A B).Λ + (ε : ℂ) • (coreData ω As A B).modC t) *ᵥ
          zetaS (coreData ω As A B) N ε t + aES (coreData ω As A B) N ε •
            zetaS (coreData ω As A B) N ε t +
        bES (coreData ω As A B) N ε • cj (zetaS (coreData ω As A B) N ε t))) := by
  set D := coreData ω As A B
  set F := BlockAveraging.fullN 0 0 ω As A B 0 ε t
  have hF : F.map (algebraMap ℝ ℂ) * modV = modV * (D.Λ + (ε : ℂ) • D.modC t) := by
    rw [← fullB_modal, ← Matrix.mul_assoc, ← Matrix.mul_assoc, modV_mul_modU, Matrix.one_mul]
  have h1 : F * subXS ω As A B N ε t =
      realify (modV *ᵥ ((D.Λ + (ε : ℂ) • D.modC t) *ᵥ zetaS D N ε t)) := by
    rw [subXS, ← realify_mulVec, Matrix.mulVec_mulVec, hF, ← Matrix.mulVec_mulVec]
  have h2 : subXS ω As A B N ε t * subGS ω As A B N ε =
      realify (modV *ᵥ (aES D N ε • zetaS D N ε t + bES D N ε • cj (zetaS D N ε t))) := by
    rw [subXS, subGS, ← realify_conj, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      modV_cj]
  rw [h1, h2, subXS', ← realify_sub, ← realify_add]
  congr 1
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub]
  abel

end Core

/-! ## The Taylor polynomial of order `N` of the exponent and the one-period map -/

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

/-! ### The one-period map along the subbundle of order `N` -/

section Monodromy

variable {ω : ℝ} (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
  (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)

@[tmio T, powerlib_foundation] private theorem norm_fullB_le'' {ε : ℝ} (hε : 0 ≤ ε)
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

set_option maxHeartbeats 1000000 in
/-- **The subbundle of order `N` is invariant over one period up to `O(εᴺ⁺¹)`**: with
`T = 2π/ω`, `Φ` the monodromy of `fullN 0 0 ω A_s A₁ B 0 ε`, `X₀ = X(ε, 0)` and `G = G(ε)`
(`subXS`, `subGS`), `‖Φ X₀ + X₀ ypolyS N G T‖ ≤ C εᴺ⁺¹` for `0 < ε ≤ 1` (variation of
constants along `X(ε, t) ypolyS N G t`). -/
@[tmio T, powerlib_foundation] theorem subXS_monodromy (hω : 0 < ω)
    (hρ : spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 →
      ‖Periodic.monodromy (BlockAveraging.fullN 0 0 ω As A B 0 ε) (2 * Real.pi / ω) 0 *
          subXS ω As A B N ε 0 +
        subXS ω As A B N ε 0 * ypolyS N (subGS ω As A B N ε) (2 * Real.pi / ω)‖ ≤
        C * ε ^ (N + 1) := by
  set D := coreData ω As A B with hD
  set T := 2 * Real.pi / ω with hTdef
  have hT : 0 < T := by positivity
  have hres := resolvent_of_spectralRadius hω hρ
  have hνT : D.ν * T = Real.pi := by simp only [hD, coreData, hTdef]; field_simp
  set KV := ‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖
  set Kz := ∑ k ∈ range (N + 1), NZ D N k
  have hKz : 0 ≤ Kz := Finset.sum_nonneg fun k _ => NZ_nonneg D N k
  set KX := 2 * (KV * Kz)
  set KG := 2 * abConstS D N
  have hKG : 0 ≤ KG := by
    simp only [KG, abConstS]
    exact mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ => by positivity)
  set KY := Real.exp (T * KG)
  set Kρ := 2 * (KV * resConstS D N)
  set L := ‖(fromBlocks (complexSymm 0 (ω / 2)) 0 0 As : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ +
    ‖A‖ + ‖B‖
  set K := Kρ * KY + T ^ N / N.factorial * (KX * KG ^ (N + 1))
  have hK : 0 ≤ K := by
    have := resConstS_nonneg D N
    positivity
  refine ⟨T * (‖(1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)‖ * Real.exp (L * T)) * K,
    by positivity, fun ε hε hε1 => ?_⟩
  set G := subGS ω As A B N ε with hGdef
  have hGε : ‖G‖ ≤ KG * ε := by
    refine (norm_realify2_le _ _).trans ?_
    have := norm_aES_bES_le D N hε.le hε1
    simp only [KG]; nlinarith
  have hG1 : ‖G‖ ≤ KG := hGε.trans (by nlinarith)
  have hX : ∀ t, ‖subXS ω As A B N ε t‖ ≤ KX := fun t => by
    refine (norm_realify_le _).trans ?_
    have := (linfty_opNorm_mulVec modV (zetaS D N ε t)).trans
      (mul_le_mul_of_nonneg_left (norm_zetaS_le D N hε.le hε1 t) (norm_nonneg _))
    simp only [KX]; linarith
  have hY : ∀ t ∈ Icc 0 T, ‖ypolyS N G t‖ ≤ KY := fun t ht => by
    refine (norm_ypolyS_le N G ht.1).trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul ht.2 hG1 (norm_nonneg _) hT.le
  set Z : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ := fun t => subXS ω As A B N ε t * ypolyS N G t
    with hZdef
  set Z' : ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2) ℝ := fun t =>
    subXS' ω As A B N ε t * ypolyS N G t + subXS ω As A B N ε t * ypolyS' N G t with hZ'def
  have hZ : ∀ t, HasDerivAt Z (Z' t) t := fun t => by
    have h := ContinuousLinearMap.hasDerivAt_of_bilinear (B := mulR)
      (fun _ => hasDerivAt_subXS ω As A B hω hres N ε t) (fun _ => hasDerivAt_ypolyS N G t)
    refine h.congr_deriv ?_
    show subXS ω As A B N ε t * ypolyS' N G t + subXS' ω As A B N ε t * ypolyS N G t = Z' t
    rw [hZ'def]; abel_nf
  have hXc : Continuous (subXS ω As A B N ε) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_subXS ω As A B hω hres N ε t).continuousAt
  have hX'c : Continuous (subXS' ω As A B N ε) := realV.continuous.comp (continuous_zetaS' D N ε)
  have hYc : Continuous (ypolyS N G) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_ypolyS N G t).continuousAt
  have hY'c : Continuous (ypolyS' N G) := by
    unfold ypolyS'
    exact continuous_finsetSum _ fun k _ => (by fun_prop : Continuous fun t : ℝ =>
      t ^ k / (k.factorial : ℝ)).smul continuous_const
  have hZ'c : Continuous Z' := (hX'c.matrix_mul hYc).add (hXc.matrix_mul hY'c)
  have hδ : ∀ t ∈ Icc 0 T, ‖Z' t - BlockAveraging.fullN 0 0 ω As A B 0 ε t * Z t‖ ≤
      K * ε ^ (N + 1) := by
    intro t ht
    have hcomm := ypolyS_comm N G t
    have e : Z' t - BlockAveraging.fullN 0 0 ω As A B 0 ε t * Z t =
        (subXS' ω As A B N ε t - BlockAveraging.fullN 0 0 ω As A B 0 ε t * subXS ω As A B N ε t +
          subXS ω As A B N ε t * G) * ypolyS N G t +
        subXS ω As A B N ε t * (ypolyS' N G t - ypolyS N G t * G) := by
      simp only [hZ'def, hZdef, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
        hcomm]
      abel
    rw [e, ypolyS'_sub, subXS_residual]
    have hr1 := (norm_realify_le _).trans (mul_le_mul_of_nonneg_left
      ((linfty_opNorm_mulVec modV _).trans (mul_le_mul_of_nonneg_left
        (norm_residualS_le D N hε.le hε1 t) (norm_nonneg _))) zero_le_two)
    have hGN : ‖G ^ (N + 1)‖ ≤ (KG * ε) ^ (N + 1) :=
      (norm_pow_le G (N + 1)).trans (pow_le_pow_left₀ (norm_nonneg _) hGε _)
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (linfty_opNorm_mul _ _) (linfty_opNorm_mul _ _)).trans ?_
    have ht0 : (0 : ℝ) ≤ t ^ N / N.factorial := by have := pow_nonneg ht.1 N; positivity
    have hT0 : (0 : ℝ) ≤ T ^ N / N.factorial := by have := pow_nonneg hT.le N; positivity
    rw [norm_neg, norm_smul, Real.norm_of_nonneg ht0]
    have hYt := hY t ht
    have hXt := hX t
    have htN : t ^ N / N.factorial ≤ T ^ N / N.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 N) (by positivity)
    have hKρ : 0 ≤ Kρ := by have := resConstS_nonneg D N; positivity
    have a1 : ‖realify (modV *ᵥ (zetaS' (coreData ω As A B) N ε t -
        ((coreData ω As A B).Λ + (ε : ℂ) • (coreData ω As A B).modC t) *ᵥ
          zetaS (coreData ω As A B) N ε t + aES (coreData ω As A B) N ε •
            zetaS (coreData ω As A B) N ε t +
        bES (coreData ω As A B) N ε • cj (zetaS (coreData ω As A B) N ε t)))‖ ≤
          Kρ * ε ^ (N + 1) := by
      simp only [Kρ]; linarith
    have a2 := mul_le_mul a1 hYt (norm_nonneg _) (by positivity)
    have a3 : ‖subXS ω As A B N ε t‖ * (t ^ N / N.factorial * ‖G ^ (N + 1)‖) ≤
        KX * (T ^ N / N.factorial * (KG * ε) ^ (N + 1)) :=
      mul_le_mul hXt (mul_le_mul htN hGN (norm_nonneg _) hT0)
        (mul_nonneg ht0 (norm_nonneg _)) ((norm_nonneg _).trans hXt)
    have : K * ε ^ (N + 1) =
        Kρ * ε ^ (N + 1) * KY + KX * (T ^ N / N.factorial * (KG * ε) ^ (N + 1)) := by
      simp only [K]; ring
    linarith
  have hvoc := norm_sub_transition_le (BlockAveraging.continuous_fullN 0 0 ω As A B 0 ε
      continuous_const)
    (fun t => norm_fullB_le'' As A B (ω := ω) hε.le hε1 t) hZ hZ'c hT.le hδ
  have hZ0 : Z 0 = subXS ω As A B N ε 0 := by
    simp [hZdef, ypolyS, Finset.sum_range_succ']
  have hZT : Z T = -(subXS ω As A B N ε 0 * ypolyS N G T) := by
    simp only [hZdef, subXS]
    rw [zetaS_antiperiodic D N hνT, Matrix.mulVec_neg]
    have : realify (-(modV *ᵥ zetaS D N ε 0)) = -realify (modV *ᵥ zetaS D N ε 0) := by
      ext i j; fin_cases j <;> simp [realify]
    rw [this, Matrix.neg_mul]
  rw [hZ0, hZT] at hvoc
  rw [Periodic.monodromy, zero_add]
  calc _ = ‖-(subXS ω As A B N ε 0 * ypolyS N G T) -
        Periodic.transition (BlockAveraging.fullN 0 0 ω As A B 0 ε) T 0 * subXS ω As A B N ε 0‖ :=
            by
          rw [← norm_neg]; congr 1; abel
    _ ≤ _ := hvoc
    _ = _ := by ring

end Monodromy

/-! ## The subbundle at `t = 0` and the exponent as a polynomial in `ε` -/

section Basis

variable {ω : ℝ} (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
  (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)

@[tmio T, powerlib_foundation] private theorem realify_modV_single'' :
    realify (modV *ᵥ (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Y → ℂ)) =
      Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  ext (i | i) j
  · fin_cases i <;> fin_cases j <;> simp [realify, modV, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.fromRows_apply_inl]
  · fin_cases j <;> simp [realify, modV, Matrix.fromRows_apply_inr]

/-- **The subbundle of order `N` at `t = 0`**: `X(ε, 0) = [I; 0] + O(ε)`. -/
@[tmio T, powerlib_foundation] theorem subXS_zero (N : ℕ) :
    ∃ c, 0 ≤ c ∧ ∀ ε, 0 ≤ ε → ε ≤ 1 →
      ‖subXS ω As A B N ε 0 - Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0‖ ≤ c * ε := by
  set D := coreData ω As A B
  set S := ∑ k ∈ range (N + 1), NZ D N k
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => NZ_nonneg D N k
  refine ⟨2 * (‖(modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)‖ * S), by positivity,
    fun ε hε hε1 => ?_⟩
  have h0 : ZS D N 0 0 = Pi.single (Sum.inl 0) 1 := by
    rw [ZS, evR, cS_zero, Finset.sum_eq_single (1 : ℤ)]
    · simp [HData.eh, c0]
    · intro m _ hm; simp [c0, hm]
    · intro h; exact absurd (by simp [hR]; omega) h
  have e : subXS ω As A B N ε 0 - Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 =
      realify (modV *ᵥ ∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • ZS D N (k + 1) 0) := by
    rw [subXS, ← realify_modV_single'', ← realify_sub, ← Matrix.mulVec_sub, zetaS,
      Finset.sum_range_succ', pow_zero, one_smul, h0, add_sub_cancel_right]
  rw [e]
  refine (norm_realify_le _).trans ?_
  have hv : ‖∑ k ∈ range N, (ε : ℂ) ^ (k + 1) • ZS D N (k + 1) 0‖ ≤ ε * S := by
    refine (norm_sum_le _ _).trans ?_
    have hS' : ∑ k ∈ range N, NZ D N (k + 1) ≤ S := by
      simp only [S]
      rw [Finset.sum_range_succ' (fun k => NZ D N k)]
      have := NZ_nonneg D N 0
      linarith
    calc ∑ k ∈ range N, ‖(ε : ℂ) ^ (k + 1) • ZS D N (k + 1) 0‖ ≤
          ∑ k ∈ range N, ε * NZ D N (k + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε]
          refine mul_le_mul (by
            calc ε ^ (k + 1) ≤ ε ^ 1 := pow_le_pow_of_le_one hε hε1 (by omega)
              _ = ε := pow_one ε) (norm_evR_le D _ _ 0) (norm_nonneg _) hε
      _ = ε * ∑ k ∈ range N, NZ D N (k + 1) := by rw [Finset.mul_sum]
      _ ≤ ε * S := mul_le_mul_of_nonneg_left hS' hε
  have := (linfty_opNorm_mulVec modV _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  nlinarith

end Basis

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem realify2_add' (a b a' b' : ℂ) :
    realify2 (a + a') (b + b') = realify2 a b + realify2 a' b' := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [realify2] <;> ring

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem realify2_ofReal_mul (r : ℝ) (a b : ℂ) :
    realify2 ((r : ℂ) * a) ((r : ℂ) * b) = r • realify2 a b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [realify2] <;> ring

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem realify2_sum {ι : Type*} (s : Finset ι)
    (f g : ι → ℂ) : realify2 (∑ i ∈ s, f i) (∑ i ∈ s, g i) = ∑ i ∈ s, realify2 (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; fin_cases i <;> fin_cases j <;> simp [realify2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, realify2_add', ih]

/-- The exponent coefficients as a polynomial, `G̃(ε) = ∑_{k < N} εᵏ G_{k+1}`,
`G_k = realify2 (a_k, b_k)`. -/
def gS (D : HData Y) (N : ℕ) (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ k ∈ range N, ε ^ k • realify2 (aS D (k + 1)) (bS D (k + 1))

/-- **The exponent matrix of order `N` is `ε G̃(ε)`.** -/
@[tmio T, powerlib_foundation] theorem subGS_eq (ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (N : ℕ)
    (ε : ℝ) : subGS ω As A B N ε = ε • gS (coreData ω As A B) N ε := by
  rw [subGS, aES, bES, realify2_sum, Finset.sum_range_succ', gS, Finset.smul_sum]
  have h0 : realify2 ((ε : ℂ) ^ 0 * aS (coreData ω As A B) 0)
      ((ε : ℂ) ^ 0 * bS (coreData ω As A B) 0) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [realify2, aS, bS]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_pow, realify2_ofReal_mul, smul_smul, pow_succ']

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



end powerlib.ParametricResonance.BlockAllOrdersHarmonic
