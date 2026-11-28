import theorem.ParametricResonance.BlockThirdOrder

/-! # HEADER -/

noncomputable section
namespace powerlib.ParametricResonance.BlockThirdOrderClosedForm

open Matrix Complex Set Filter Topology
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
`p = v_p/(j(m − 1)ν)`, `q = v_q/(j(m + 1)ν)` (zero at `m = 1`, resp. `m = −1`),
`y = (jmν − A_s)⁻¹ v_y`. -/
def solve (m : ℤ) (v : Fin 2 ⊕ Y → ℂ) : Fin 2 ⊕ Y → ℂ :=
  Sum.elim ![v (Sum.inl 0) / (I * ((m : ℂ) - 1) * (D.ν : ℂ)),
    v (Sum.inl 1) / (I * ((m : ℂ) + 1) * (D.ν : ℂ))] (D.res m *ᵥ fun y => v (Sum.inr y))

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
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Λ, fromBlocks_mulVec, solve]
      simp
      by_cases hm : m = 1
      · subst hm; simp [h1 rfl]
      · have hm' : (m : ℂ) - 1 ≠ 0 := by
          rw [sub_ne_zero]; exact_mod_cast hm
        field_simp
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Λ, fromBlocks_mulVec, solve]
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
      simp [Λ, fromBlocks_mulVec, solve]
    rw [e, Matrix.mulVec_mulVec, res, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

end HData

omit [Fintype Y] [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem cj_zero : cj (0 : Fin 2 ⊕ Y → ℂ) = 0 := by
  funext i; simp [cj]

omit [Fintype Y] in
@[tmio T, powerlib_foundation] private theorem cj_single :
    cj (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Y → ℂ) = Pi.single (Sum.inl 1) 1 := by
  funext i
  rcases i with k | y
  · fin_cases k <;> simp [cj]
  · simp [cj]

omit [Fintype Y] in
@[tmio T, powerlib_foundation] private theorem c0_one :
    (c0 1 : Fin 2 ⊕ Y → ℂ) = Pi.single (Sum.inl 0) 1 := by simp [c0]

omit [Fintype Y] in
@[tmio T, powerlib_foundation] private theorem c0_ne {m : ℤ} (h : m ≠ 1) :
    (c0 m : Fin 2 ⊕ Y → ℂ) = 0 := by simp [c0, h]

namespace HData

variable (D : HData Y)

@[tmio T, powerlib_foundation] private theorem solve_one_p (v : Fin 2 ⊕ Y → ℂ) :
    D.solve 1 v (Sum.inl 0) = 0 := by simp [solve]

@[tmio T, powerlib_foundation] private theorem solve_neg_one_q (v : Fin 2 ⊕ Y → ℂ) :
    D.solve (-1) v (Sum.inl 1) = 0 := by simp [solve]

@[tmio T, powerlib_foundation] private theorem solve_zero (m : ℤ) :
    D.solve m (0 : Fin 2 ⊕ Y → ℂ) = 0 := by
  funext i; rcases i with k | y
  · fin_cases k <;> simp [solve]
  · have h : (fun _ : Y => (0 : ℂ)) = 0 := rfl
    simp only [solve, Sum.elim_inr, Pi.zero_apply, h, Matrix.mulVec_zero]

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

@[tmio T, powerlib_foundation] theorem coeff1 (hν : D.ν ≠ 0)
    (hres : ∀ m : ℤ, IsUnit ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      D.As.map (algebraMap ℝ ℂ)).det) (m : ℤ) :
    (I * (m : ℂ) * (D.ν : ℂ)) • D.c1 m - D.Λ *ᵥ D.c1 m = D.rhs1 m :=
  D.solve_spec hν (hres m) (fun h => h ▸ D.rhs1_p) (fun h => h ▸ D.rhs1_q)

@[tmio T, powerlib_foundation] theorem coeff2 (hν : D.ν ≠ 0)
    (hres : ∀ m : ℤ, IsUnit ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      D.As.map (algebraMap ℝ ℂ)).det) (m : ℤ) :
    (I * (m : ℂ) * (D.ν : ℂ)) • D.c2 m - D.Λ *ᵥ D.c2 m = D.rhs2 m :=
  D.solve_spec hν (hres m) (fun h => h ▸ D.rhs2_p) (fun h => h ▸ D.rhs2_q)

@[tmio T, powerlib_foundation] theorem coeff3 (hν : D.ν ≠ 0)
    (hres : ∀ m : ℤ, IsUnit ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      D.As.map (algebraMap ℝ ℂ)).det) (m : ℤ) :
    (I * (m : ℂ) * (D.ν : ℂ)) • D.c3 m - D.Λ *ᵥ D.c3 m = D.rhs3 m :=
  D.solve_spec hν (hres m) (fun h => h ▸ D.rhs3_p) (fun h => h ▸ D.rhs3_q)

variable (D)

/-! ### Supports: odd harmonics `|m| ≤ 2k + 1` at order `k` -/

@[tmio T, powerlib_foundation] private theorem c1_eq_zero {m : ℤ}
    (h : m ≠ -1 ∧ m ≠ 1 ∧ m ≠ 3) : D.c1 m = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : D.rhs1 m = 0 := by
    rw [rhs1, lin, c0_ne h2, c0_ne (show m - 2 ≠ 1 by omega), c0_ne (show m + 2 ≠ 1 by omega),
      c0_ne (show -m ≠ 1 by omega)]
    simp [cj_zero]
  rw [c1, e, solve_zero]

@[tmio T, powerlib_foundation] private theorem c2_eq_zero {m : ℤ}
    (h : m ≠ -3 ∧ m ≠ -1 ∧ m ≠ 1 ∧ m ≠ 3 ∧ m ≠ 5) : D.c2 m = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e : D.rhs2 m = 0 := by
    rw [rhs2, lin, c0_ne h3, c0_ne (show -m ≠ 1 by omega),
      D.c1_eq_zero (m := m) ⟨h2, h3, h4⟩, D.c1_eq_zero (m := m - 2) ⟨by omega, by omega, by omega⟩,
      D.c1_eq_zero (m := m + 2) ⟨by omega, by omega, by omega⟩,
      D.c1_eq_zero (m := -m) ⟨by omega, by omega, by omega⟩]
    simp [cj_zero]
  rw [c2, e, solve_zero]

@[tmio T, powerlib_foundation] private theorem c3_eq_zero {m : ℤ}
    (h : m ≠ -5 ∧ m ≠ -3 ∧ m ≠ -1 ∧ m ≠ 1 ∧ m ≠ 3 ∧ m ≠ 5 ∧ m ≠ 7) : D.c3 m = 0 := by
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
  rw [c3, e, solve_zero]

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

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem cj_add (v w : Fin 2 ⊕ Y → ℂ) :
    cj (v + w) = cj v + cj w := by
  funext i; simp [cj]

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem cj_sub (v w : Fin 2 ⊕ Y → ℂ) :
    cj (v - w) = cj v - cj w := by
  funext i; simp [cj]

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem cj_smul (z : ℂ) (v : Fin 2 ⊕ Y → ℂ) :
    cj (z • v) = star z • cj v := by
  funext i; simp [cj, mul_comm]

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem cj_sum {ι : Type*} (s : Finset ι)
    (f : ι → Fin 2 ⊕ Y → ℂ) : cj (∑ i ∈ s, f i) = ∑ i ∈ s, cj (f i) := by
  funext j; simp [cj, Finset.sum_apply]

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

omit [DecidableEq Y] in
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
    (hres : ∀ m : ℤ, IsUnit ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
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
    (hres : ∀ m : ℤ, IsUnit ((I * (m : ℂ) * (D.ν : ℂ)) • (1 : Matrix Y Y ℂ) -
      D.As.map (algebraMap ℝ ℂ)).det) (ε t : ℝ) :
    HasDerivAt (D.zeta ε) (D.zeta' ε t) t := by
  obtain ⟨h0, h1, h2, h3⟩ := ode_orders hν hres t
  exact ((h0.add (h1.const_smul (ε : ℂ))).add (h2.const_smul ((ε : ℂ) ^ 2))).add
    (h3.const_smul ((ε : ℂ) ^ 3))

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem cj_ofReal_smul (r : ℝ) (v : Fin 2 ⊕ Y → ℂ) :
    cj ((r : ℂ) • v) = (r : ℂ) • cj v := by
  rw [cj_smul, Complex.star_def, Complex.conj_ofReal]

omit [DecidableEq Y] in
@[tmio T, powerlib_foundation] private theorem cj_ofReal_pow_smul (r : ℝ) (n : ℕ)
    (v : Fin 2 ⊕ Y → ℂ) : cj ((r : ℂ) ^ n • v) = (r : ℂ) ^ n • cj v := by
  rw [← Complex.ofReal_pow, cj_ofReal_smul]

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
@[tmio T, powerlib_foundation] private theorem norm_cj_le (v : Fin 2 ⊕ Y → ℂ) :
    ‖cj v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
  rw [cj, norm_star]
  exact norm_le_pi_norm v _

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

@[tmio T, powerlib_foundation] theorem modU_mul_modV : (modU : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) * modV = 1 := by
  have h : !![(1 / 2 : ℂ), I / 2; 1 / 2, -(I / 2)] * !![1, 1; -I, I] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  rw [modU, modV, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, h]
  exact Matrix.fromBlocks_one

@[tmio T, powerlib_foundation] theorem modV_mul_modU : (modV : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) * modU = 1 := by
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


/-- **The harmonic data of a core** `BlockAveraging.fullB 0 0 ω A_s A₁ B ε`: `ν = ω/2`, the modal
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
    (BlockAveraging.modN A ω t).map (algebraMap ℝ ℂ) =
      (1 / 2 : ℂ) • (Complex.exp (I * ((2 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ) * (t : ℂ)) • A +
        Complex.exp (I * ((-2 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ) * (t : ℂ)) • A.map star) := by
  have e1 : I * ((2 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * I := by
    push_cast; ring
  have e2 : I * ((-2 : ℤ) : ℂ) * ((ω / 2 : ℝ) : ℂ) * (t : ℂ) = -(((ω * t : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [e1, e2]
  ext i j
  simp only [Matrix.map_apply, BlockAveraging.modN, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  exact re_cos_sin (A i j) (ω * t)

@[tmio T, powerlib_foundation] private theorem modal_base (ω : ℝ) (As : Matrix Y Y ℝ) :
    modU * (fromBlocks (TwoToOne.base 0 (ω / 2)) 0 0 As).map (algebraMap ℝ ℂ) * modV =
      (coreData ω As 0 0).Λ := by
  have hb : (TwoToOne.base 0 (ω / 2)).map (algebraMap ℝ ℂ) =
      !![0, -((ω / 2 : ℝ) : ℂ); ((ω / 2 : ℝ) : ℂ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [TwoToOne.base]
  have h : !![(1 / 2 : ℂ), I / 2; 1 / 2, -(I / 2)] *
      !![0, -((ω / 2 : ℝ) : ℂ); ((ω / 2 : ℝ) : ℂ), 0] * !![1, 1; -I, I] =
      !![I * ((ω / 2 : ℝ) : ℂ), 0; 0, -(I * ((ω / 2 : ℝ) : ℂ))] := by
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [fromBlocks_map, modU, modV, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
    Matrix.map_zero _ (map_zero _), hb, h]
  rfl

/-- **The core in modal coordinates**: `U fullB(ε, t) V = Λ + ε C(t)`. -/
@[tmio T, powerlib_foundation] theorem fullB_modal (ω : ℝ) (As : Matrix Y Y ℝ)
    (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) (ε t : ℝ) :
    modU * (BlockAveraging.fullB 0 0 ω As A B ε t).map (algebraMap ℝ ℂ) * modV =
      (coreData ω As A B).Λ + (ε : ℂ) • (coreData ω As A B).modC t := by
  have hmap : (BlockAveraging.fullB 0 0 ω As A B ε t).map (algebraMap ℝ ℂ) =
      (fromBlocks (TwoToOne.base 0 (ω / 2)) 0 0 As).map (algebraMap ℝ ℂ) +
        (ε : ℂ) • ((BlockAveraging.modN A ω t).map (algebraMap ℝ ℂ) +
          B.map (algebraMap ℝ ℂ)) := by
    ext i j
    simp only [BlockAveraging.fullB, BlockAveraging.fullN, mul_zero, sub_zero, Matrix.map_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.coe_algebraMap]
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

end powerlib.ParametricResonance.BlockThirdOrderClosedForm
