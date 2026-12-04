import theorem.ParametricResonance.BlockThirdOrderClosedForm

/-! # Three-state cores at third order: the decisive quantity in closed form

`BlockThirdOrderClosedForm.core_third_order` decides a block core
`BlockAveraging.fullN 0 0 ω A_s A₁ B 0 ε` on its first-order boundary where the second-order
quantity
vanishes by the sign of `thirdK = |a₂|² − |b₂|² + 2 Re(a₁ā₃ − b₁b̄₃)`, the coefficients of the
harmonic recursion (`BlockThirdOrderClosedForm.HData`). For one real stable mode
(`Y = Fin 1`, `A_s = [l]`, `ω = 2ν`) every coefficient is an explicit rational function of the
data: the resolvents of the stable block are the scalars `(jmν − l)⁻¹`, `m = ±1, ±3`
(`res_one`, `solve_inr`), and the recursion is evaluated component by component. This file does
it for three cores that carry the pump in one equation (`A₁₁ = [[0, 0], [a, 0]]`, `g = ja`):

* `wk` (`wkA`, `wkB`): constant couplings `β = (0, b)ᵀ`, `γ = (g, 0)` only, critical block
  `[[0, 0], [−2d, y]]` — the weakly coupled flux-decay machine. In closed form `wk_thirdK`,
  `wk_secondM`. On the double boundary `a² = 4y² + 16d²`, `y < 0`,
  `a²d(l² + ν²) = 16bgν(2dl + νy)`: `2dl + νy ≠ 0` and
  `thirdK = (4d² + y²)(8(4d² + 3y²)(dl + νy/2)² + ν²(4d² + y²)²)/(256ν²(2dl + νy)²) > 0`: always
  Schur stable (`wk_third_order`).
* `sr` (`srA`, `srB`): the same-row core of `BlockCoreClosedForm.sameRow_blockMixed` at zero
  detuning (`B₁₁ = [[0, 0], [0, −2s]]`, `β = (0, b)ᵀ`, `γ = ρ(0, −2s)`, `B₂₂ = ρb`, modulated
  coupling `A₂₁ = ρ(a, 0)`) — the driven-field machine on `d' = 0`. On `a² = 16s²`, `s > 0`:
  `thirdK = s³(7s(l² + 9ν²) − 24bρν²)/(16ν²(l² + 9ν²))` (`sr_third_order`), through the
  resolvent `|l − 3jν|² = l² + 9ν²` of the third harmonic.
* `cv` (`cvA`, `cvB`): the pump also enters the pair through a modulated coupling
  `A₁₂ = (0, ac)ᵀ`; critical block `[[x, 0], [0, y]]`, `β = (b₀, b₁)ᵀ`, `γ = (g, 0)`, `B₂₂ = e` —
  the converse flux-decay machine on `d' = 0`. The decisive quantity `cvK` (`cv_thirdK`) and the
  verdict on the double boundary (`cv_third_order`).

The stable mode enters only through `(jmν − l)⁻¹` (`m = ±1, ±3`) and its square: the one-period
map `e^{Tl}` does not occur.

Scope.
* Generic mathematics: three-state block cores (`Fin 2 ⊕ Fin 1`), one real stable mode `l < 0`,
  `ν > 0`, the cores of `BlockThirdOrderClosedForm.core_third_order` with `s = d = 0` (the
  constant part `B` carries damping and detuning); statements for all sufficiently small `ε > 0`.
* The intermediate coefficients (`*_a1` … `*_b3`, `*_c1p1`, …) are private: they are the
  harmonic recursion evaluated for the data; the public results are the closed forms
  `*_thirdK`, `*_secondM` and the verdicts.
* The general three-state core (any complex modulation, any real constant part, damping and
  detuning) in closed form: `ThreeStateThirdOrderGeneral.closedThirdK`,
  `ThreeStateThirdOrderGeneral.three_state_third_order`
  (`theorem/ParametricResonance/ThreeStateThirdOrderGeneral.lean`); the closed forms here are its
  values at the three data.
* Generic mathematics; no model family. The machine instances are
  `theorem/PowerSystem/Synchronous/FluxDecayThirdOrder.lean`.

Source: the wave-9 question of this library (the next order on the degenerate boundaries
`blockMixed = 0`, `fieldMixed = 0`, `d' = 0` of
`theorem/ParametricResonance/BlockCoreClosedForm.lean`,
`theorem/PowerSystem/Synchronous/FluxDecayParametric.lean`,
`theorem/PowerSystem/Synchronous/FluxDecayConverse.lean`);
`BlockThirdOrderClosedForm.core_third_order`, `BlockThirdOrderClosedForm.HData`,
`BlockCoreClosedForm.sameRow_blockMixed`
(`theorem/ParametricResonance/BlockThirdOrderClosedForm.lean`,
`theorem/ParametricResonance/BlockCoreClosedForm.lean`).

Results.
* `mulVec3`, `res_one`, `solve_inr`, `cj_inl0`, `cj_inl1`, `cj_inr` — the recursion for one real
  stable mode.
* `wkA`, `wkB`, `wk_thirdK`, `wk_secondM`, `wk_third_order` — the weakly coupled core.
* `srA`, `srB`, `sr_thirdK`, `sr_secondM`, `sr_third_order` — the same-row core at zero detuning.
* `cvA`, `cvB`, `cv_thirdK`, `cv_secondM`, `cvK`, `cv_third_order` — the core with a modulated
  coupling into the pair.
* `rho_one` — `ρ(e^{Tl}) < 1` for `l < 0`.

Corrections.
* The weakly coupled core is never undecided at third order: on its double boundary the decisive
  quantity is a positive definite expression, so `fieldMixed = 0` is always stable.
* On the same-row core the third-order verdict is not the sign of a first-order quantity: the
  stable mode acts through the resolvent at the third harmonic `3ν`.

Family and connection conclusions.
None: static evidence on linear periodic systems (Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ThreeStateThirdOrder
open Matrix Complex Filter Topology
open scoped Matrix.Norms.Operator
open BlockThirdOrderClosedForm

@[tmio T, powerlib_foundation] theorem mulVec3 (M : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ)
    (v : Fin 2 ⊕ Fin 1 → ℂ) (i : Fin 2 ⊕ Fin 1) :
    (M *ᵥ v) i = M i (Sum.inl 0) * v (Sum.inl 0) + M i (Sum.inl 1) * v (Sum.inl 1) +
      M i (Sum.inr 0) * v (Sum.inr 0) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]

@[tmio T, powerlib_foundation] theorem res_one (D : HData (Fin 1)) {l : ℝ} (hAs : D.As = !![l])
    {m : ℤ} (hz : I * (m : ℂ) * (D.ν : ℂ) - l ≠ 0) :
    D.res m = !![(I * (m : ℂ) * (D.ν : ℂ) - l)⁻¹] := by
  rw [HData.res, hAs]
  refine Matrix.inv_eq_left_inv ?_
  ext i j; fin_cases i; fin_cases j
  simp [Matrix.mul_apply]
  field_simp

@[tmio T, powerlib_foundation] theorem solve_inr (D : HData (Fin 1)) {l : ℝ} (hAs : D.As = !![l])
    {m : ℤ} (hz : I * (m : ℂ) * (D.ν : ℂ) - l ≠ 0) (v : Fin 2 ⊕ Fin 1 → ℂ) :
    D.solve m v (Sum.inr 0) = v (Sum.inr 0) / (I * (m : ℂ) * (D.ν : ℂ) - l) := by
  simp [HData.solve, res_one D hAs hz, dotProduct, div_eq_mul_inv, mul_comm]

@[tmio T, powerlib_foundation] theorem cj_inl0 (v : Fin 2 ⊕ Fin 1 → ℂ) :
    cj v (Sum.inl 0) = star (v (Sum.inl 1)) := rfl

@[tmio T, powerlib_foundation] theorem cj_inl1 (v : Fin 2 ⊕ Fin 1 → ℂ) :
    cj v (Sum.inl 1) = star (v (Sum.inl 0)) := rfl

@[tmio T, powerlib_foundation] theorem cj_inr (v : Fin 2 ⊕ Fin 1 → ℂ) :
    cj v (Sum.inr 0) = star (v (Sum.inr 0)) := rfl

/-! ### The core `wk` -/

section wk

variable (a d y b g l ν : ℝ)

/-- The modulation of the core `wk`. -/
def wkA : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
  fromBlocks !![0, 0; (a : ℂ), 0] 0 0 0

/-- The constant part of the core `wk`. -/
def wkB : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  fromBlocks !![0, 0; -(2 * d), y] !![0; b] !![g, 0] 0

variable {a d y b g l ν}

@[tmio T, powerlib_foundation] private theorem wk_C : (coreData (2 *
    ν) !![l] (wkA a) (wkB d y b g)).C =
    fromBlocks !![(((-(I * d)) + (y / (2))) : ℂ), (((-(I * d)) - (y / (2))) : ℂ); (((I * d) - (y /
        (2))) : ℂ), (((I * d) + (y / (2))) : ℂ)] !![((I * b / (2)) : ℂ); ((-(I * b /
        (2))) : ℂ)] !![(g : ℂ), (g : ℂ)] !![0] := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [coreData, modU, modV, wkB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring_nf

@[tmio T, powerlib_foundation] private theorem wk_Ap : (coreData (2 *
    ν) !![l] (wkA a) (wkB d y b g)).Ap =
    fromBlocks !![((I * a / (4)) : ℂ), ((I * a / (4)) : ℂ); ((-(I * a / (4))) : ℂ), ((-(I * a /
        (4))) : ℂ)] !![0; 0] !![0, 0] !![0] := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [coreData, modU, modV, wkA, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring_nf

@[tmio T, powerlib_foundation] private theorem wk_Am : (coreData (2 *
    ν) !![l] (wkA a) (wkB d y b g)).Am =
    fromBlocks !![((I * a / (4)) : ℂ), ((I * a / (4)) : ℂ); ((-(I * a / (4))) : ℂ), ((-(I * a /
        (4))) : ℂ)] !![0; 0] !![0, 0] !![0] := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [coreData, modU, modV, wkA, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring_nf

@[tmio T, powerlib_foundation] private theorem wk_c1z (m : ℤ) (h : m ≠ -1 ∧ m ≠ 1 ∧ m ≠ 3) :
    (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).c1 m = 0 := HData.c1_eq_zero _ h

@[tmio T, powerlib_foundation] private theorem wk_a1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).a1 = ⟨(y / (2)), (-d)⟩ := by
  have hD : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.a1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem wk_b1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).b1 = ⟨0, (-(a / (4)))⟩ := by
  have hD : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.b1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem wk_c1m1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).c1 (-1) = Sum.elim ![⟨(-(a / (8 * ν))), 0⟩,
        0] ![0] := by
  have hD : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((-1 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν : ℂ) - l ≠ 0 :=
      by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
          wk_b1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
          wk_b1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c1, solve_inr _ hD hz]
    simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
        wk_b1 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem wk_c1p1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).c1 (1) = Sum.elim ![0, ⟨(d / (2 * ν)), (y / (4 *
        ν))⟩] ![⟨(-(g * l / ((l ^ 2 + ν ^ 2)))), (-(g * ν / ((l ^ 2 + ν ^ 2))))⟩] := by
  have hD : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((1 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν : ℂ) - l ≠ 0 := by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
          wk_b1 hν, wk_c1m1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
          wk_b1 hν, wk_c1m1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c1, solve_inr _ hD hz]
    simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
        wk_b1 hν, wk_c1m1 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem wk_c1p3 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).c1 (3) = Sum.elim ![⟨(a / (8 * ν)), 0⟩, ⟨(-(a /
        (16 * ν))), 0⟩] ![0] := by
  have hD : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((3 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν : ℂ) - l ≠ 0 := by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
          wk_b1 hν, wk_c1m1 hν, wk_c1p1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
          wk_b1 hν, wk_c1m1 hν, wk_c1p1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c1, solve_inr _ hD hz]
    simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
        wk_b1 hν, wk_c1m1 hν, wk_c1p1 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem wk_a2 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).a2 = ⟨(b * g * ν / (2 * (l ^ 2 + ν ^ 2))),
        (-(((a ^ 2 * l ^ 2) + (a ^ 2 * ν ^ 2) + (32 * b * g * l * ν) + (32 * d ^ 2 * l ^ 2) + (32 *
        d ^ 2 * ν ^ 2) + (8 * l ^ 2 * y ^ 2) + (8 * ν ^ 2 * y ^ 2)) / (64 * ν * (l ^ 2 +
        ν ^ 2))))⟩ := by
  have hD : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.a2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν, wk_b1 hν,
      wk_c1m1 hν, wk_c1p1 hν, wk_c1p3 hν, wk_c1z (-5) (by decide), wk_c1z (-3) (by decide),
      wk_c1z (5) (by decide)]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem wk_b2 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).b2 = ⟨(a * y / (8 * ν)), (-(a * d / (4 * ν)))⟩ :=
        by
  have hD : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.b2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν, wk_b1 hν,
      wk_c1m1 hν, wk_c1p1 hν, wk_c1p3 hν, wk_c1z (-5) (by decide), wk_c1z (-3) (by decide),
      wk_c1z (5) (by decide)]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem wk_c2m3 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).c2 (-3) = Sum.elim ![⟨(3 * a ^ 2 / (256 *
        ν ^ 2)), 0⟩, ⟨(-(a ^ 2 / (32 * ν ^ 2))), 0⟩] ![0] := by
  have hD : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((-3 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν : ℂ) - l ≠ 0 :=
      by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
          wk_b1 hν, wk_c1m1 hν, wk_c1p1 hν, wk_c1p3 hν, wk_c1z (-5) (by decide),
          wk_c1z (-3) (by decide), wk_c1z (5) (by decide), wk_a2 hν, wk_b2 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
          wk_b1 hν, wk_c1m1 hν, wk_c1p1 hν, wk_c1p3 hν, wk_c1z (-5) (by decide),
          wk_c1z (-3) (by decide), wk_c1z (5) (by decide), wk_a2 hν, wk_b2 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c2, solve_inr _ hD hz]
    simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
        wk_b1 hν, wk_c1m1 hν, wk_c1p1 hν, wk_c1p3 hν, wk_c1z (-5) (by decide),
        wk_c1z (-3) (by decide), wk_c1z (5) (by decide), wk_a2 hν, wk_b2 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem wk_c2m1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).c2 (-1) = Sum.elim ![⟨(-(a * d / (8 * ν ^ 2))),
        0⟩, 0] ![⟨(a * g * l * (l ^ 2 + (5 * ν ^ 2)) / (8 * ν * (l ^ 2 + ν ^ 2) ^ 2)), (a * g *
        (l ^ 2 - (3 * ν ^ 2)) / (8 * (l ^ 2 + ν ^ 2) ^ 2))⟩] := by
  have hD : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((-1 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν : ℂ) - l ≠ 0 :=
      by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
          wk_b1 hν, wk_c1m1 hν, wk_c1p1 hν, wk_c1p3 hν, wk_c1z (-5) (by decide),
          wk_c1z (-3) (by decide), wk_c1z (5) (by decide), wk_a2 hν, wk_b2 hν, wk_c2m3 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
          wk_b1 hν, wk_c1m1 hν, wk_c1p1 hν, wk_c1p3 hν, wk_c1z (-5) (by decide),
          wk_c1z (-3) (by decide), wk_c1z (5) (by decide), wk_a2 hν, wk_b2 hν, wk_c2m3 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c2, solve_inr _ hD hz]
    simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
        wk_b1 hν, wk_c1m1 hν, wk_c1p1 hν, wk_c1p3 hν, wk_c1z (-5) (by decide),
        wk_c1z (-3) (by decide), wk_c1z (5) (by decide), wk_a2 hν, wk_b2 hν, wk_c2m3 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem wk_c2p1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).c2 (1) = Sum.elim ![0, ⟨(-(((a ^ 2 * l ^ 2) +
        (a ^ 2 * ν ^ 2) - (32 * b * g * l * ν) - (64 * d ^ 2 * l ^ 2) - (64 * d ^ 2 * ν ^ 2)) /
        (128 * ν ^ 2 * (l ^ 2 + ν ^ 2)))), (((b * g * ν ^ 2) + (d * l ^ 2 * y) + (d * ν ^ 2 * y)) /
        (4 * ν ^ 2 * (l ^ 2 + ν ^ 2)))⟩] ![⟨(-(g * ((2 * d * l ^ 3) + (10 * d * l * ν ^ 2) +
        (l ^ 2 * ν * y) - (3 * ν ^ 3 * y)) / (4 * ν * (l ^ 2 + ν ^ 2) ^ 2))), (-(g * ((-(2 * d *
        l ^ 2 * ν)) + (6 * d * ν ^ 3) + (l ^ 3 * y) + (5 * l * ν ^ 2 * y)) / (4 * ν * (l ^ 2 +
        ν ^ 2) ^ 2)))⟩] := by
  have hD : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((1 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν : ℂ) - l ≠ 0 := by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
          wk_b1 hν, wk_c1m1 hν, wk_c1p1 hν, wk_c1p3 hν, wk_c1z (-5) (by decide),
          wk_c1z (-3) (by decide), wk_c1z (5) (by decide), wk_a2 hν, wk_b2 hν, wk_c2m3 hν,
          wk_c2m1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
          wk_b1 hν, wk_c1m1 hν, wk_c1p1 hν, wk_c1p3 hν, wk_c1z (-5) (by decide),
          wk_c1z (-3) (by decide), wk_c1z (5) (by decide), wk_a2 hν, wk_b2 hν, wk_c2m3 hν,
          wk_c2m1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c2, solve_inr _ hD hz]
    simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
        wk_b1 hν, wk_c1m1 hν, wk_c1p1 hν, wk_c1p3 hν, wk_c1z (-5) (by decide),
        wk_c1z (-3) (by decide), wk_c1z (5) (by decide), wk_a2 hν, wk_b2 hν, wk_c2m3 hν, wk_c2m1 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem wk_c2p3 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).c2 (3) = Sum.elim ![⟨(3 * a * d / (32 * ν ^ 2)),
        (a * y / (64 * ν ^ 2))⟩, ⟨(-(a * d / (32 * ν ^ 2))), 0⟩] ![⟨(-(a * g * l / (16 * ν *
        (l ^ 2 + (9 * ν ^ 2))))), (-(3 * a * g / (16 * (l ^ 2 + (9 * ν ^ 2)))))⟩] := by
  have hD : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((3 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν : ℂ) - l ≠ 0 := by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
          wk_b1 hν, wk_c1m1 hν, wk_c1p1 hν, wk_c1p3 hν, wk_c1z (-5) (by decide),
          wk_c1z (-3) (by decide), wk_c1z (5) (by decide), wk_a2 hν, wk_b2 hν, wk_c2m3 hν,
          wk_c2m1 hν, wk_c2p1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
          wk_b1 hν, wk_c1m1 hν, wk_c1p1 hν, wk_c1p3 hν, wk_c1z (-5) (by decide),
          wk_c1z (-3) (by decide), wk_c1z (5) (by decide), wk_a2 hν, wk_b2 hν, wk_c2m3 hν,
          wk_c2m1 hν, wk_c2p1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c2, solve_inr _ hD hz]
    simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν,
        wk_b1 hν, wk_c1m1 hν, wk_c1p1 hν, wk_c1p3 hν, wk_c1z (-5) (by decide),
        wk_c1z (-3) (by decide), wk_c1z (5) (by decide), wk_a2 hν, wk_b2 hν, wk_c2m3 hν, wk_c2m1 hν,
        wk_c2p1 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem wk_c2z (m : ℤ)
    (h : m ≠ -3 ∧ m ≠ -1 ∧ m ≠ 1 ∧ m ≠ 3 ∧ m ≠ 5) : (coreData (2 *
        ν) !![l] (wkA a) (wkB d y b g)).c2 m = 0 := HData.c2_eq_zero _ h

@[tmio T, powerlib_foundation] private theorem wk_a3 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).a3 = ⟨(b * g * ν * ((2 * d * ν) + (l * y)) / (2 *
        (l ^ 2 + ν ^ 2) ^ 2)), (-(((a ^ 2 * d * l ^ 4) + (2 * a ^ 2 * d * l ^ 2 * ν ^ 2) + (a ^ 2 *
        d * ν ^ 4) + (64 * b * d * g * l ^ 3 * ν) + (192 * b * d * g * l * ν ^ 3) + (32 * b * g *
        l ^ 2 * ν ^ 2 * y) - (32 * b * g * ν ^ 4 * y) + (64 * d ^ 3 * l ^ 4) + (128 * d ^ 3 *
        l ^ 2 * ν ^ 2) + (64 * d ^ 3 * ν ^ 4) + (16 * d * l ^ 4 * y ^ 2) + (32 * d * l ^ 2 * ν ^ 2 *
        y ^ 2) + (16 * d * ν ^ 4 * y ^ 2)) / (128 * ν ^ 2 * (l ^ 2 + ν ^ 2) ^ 2)))⟩ := by
  have hD : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.a3, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν, wk_b1 hν,
      wk_c1m1 hν, wk_c1p1 hν, wk_c1p3 hν, wk_c1z (-5) (by decide), wk_c1z (-3) (by decide),
      wk_c1z (5) (by decide), wk_a2 hν, wk_b2 hν, wk_c2m3 hν, wk_c2m1 hν, wk_c2p1 hν, wk_c2p3 hν]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem wk_b3 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).b3 = ⟨(a * ((b * g * l ^ 2 * ν ^ 2) - (b * g *
        ν ^ 4) + (d * l ^ 4 * y) + (2 * d * l ^ 2 * ν ^ 2 * y) + (d * ν ^ 4 * y)) / (8 * ν ^ 2 *
        (l ^ 2 + ν ^ 2) ^ 2)), (a * ((7 * a ^ 2 * l ^ 4) + (14 * a ^ 2 * l ^ 2 * ν ^ 2) + (7 *
        a ^ 2 * ν ^ 4) - (128 * b * g * l ^ 3 * ν) - (384 * b * g * l * ν ^ 3) - (256 * d ^ 2 *
        l ^ 4) - (512 * d ^ 2 * l ^ 2 * ν ^ 2) - (256 * d ^ 2 * ν ^ 4)) / (1024 * ν ^ 2 * (l ^ 2 +
        ν ^ 2) ^ 2))⟩ := by
  have hD : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.b3, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      wk_C, wk_Ap, wk_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, wk_a1 hν, wk_b1 hν,
      wk_c1m1 hν, wk_c1p1 hν, wk_c1p3 hν, wk_c1z (-5) (by decide), wk_c1z (-3) (by decide),
      wk_c1z (5) (by decide), wk_a2 hν, wk_b2 hν, wk_c2m3 hν, wk_c2m1 hν, wk_c2p1 hν, wk_c2p3 hν]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

set_option maxHeartbeats 8000000 in
/-- **The third-order quantity of the core `wk` in closed form.** -/
@[tmio T, powerlib_foundation] theorem wk_thirdK (hν : 0 < ν) :
    thirdK (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)) = (((15 * a ^ 4 * l ^ 4) + (30 * a ^ 4 *
        l ^ 2 * ν ^ 2) + (15 * a ^ 4 * ν ^ 4) - (192 * a ^ 2 * b * g * l ^ 3 * ν) - (704 * a ^ 2 *
        b * g * l * ν ^ 3) - (640 * a ^ 2 * d ^ 2 * l ^ 4) - (1280 * a ^ 2 * d ^ 2 * l ^ 2 *
        ν ^ 2) - (640 * a ^ 2 * d ^ 2 * ν ^ 4) - (48 * a ^ 2 * l ^ 4 * y ^ 2) - (96 * a ^ 2 *
        l ^ 2 * ν ^ 2 * y ^ 2) - (48 * a ^ 2 * ν ^ 4 * y ^ 2) + (1024 * b ^ 2 * g ^ 2 * l ^ 2 *
        ν ^ 2) + (1024 * b ^ 2 * g ^ 2 * ν ^ 4) + (6144 * b * d ^ 2 * g * l ^ 3 * ν) + (14336 * b *
        d ^ 2 * g * l * ν ^ 3) + (2048 * b * d * g * l ^ 2 * ν ^ 2 * y) + (2048 * b * d * g *
        ν ^ 4 * y) + (512 * b * g * l ^ 3 * ν * y ^ 2) + (2560 * b * g * l * ν ^ 3 * y ^ 2) +
        (5120 * d ^ 4 * l ^ 4) + (10240 * d ^ 4 * l ^ 2 * ν ^ 2) + (5120 * d ^ 4 * ν ^ 4) + (1536 *
        d ^ 2 * l ^ 4 * y ^ 2) + (3072 * d ^ 2 * l ^ 2 * ν ^ 2 * y ^ 2) + (1536 * d ^ 2 * ν ^ 4 *
        y ^ 2) + (64 * l ^ 4 * y ^ 4) + (128 * l ^ 2 * ν ^ 2 * y ^ 4) + (64 * ν ^ 4 * y ^ 4))) /
        ((4096 * ν ^ 2 * (l ^ 2 + ν ^ 2) ^ 2)) := by
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  rw [thirdK, wk_a1 hν, wk_a2 hν, wk_a3 hν, wk_b1 hν, wk_b2 hν, wk_b3 hν]
  simp only [Complex.sq_norm, Complex.normSq_mk]
  field_simp
  ring

/-- **The second-order quantity of the core `wk` in closed form.** -/
@[tmio T, powerlib_foundation] theorem wk_secondM (hν : 0 < ν) :
    secondM (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)) = (((-(3 * a ^ 2 * d * l ^ 2)) - (3 *
        a ^ 2 * d * ν ^ 2) + (32 * b * d * g * l * ν) + (16 * b * g * ν ^ 2 * y) + (32 * d ^ 3 *
        l ^ 2) + (32 * d ^ 3 * ν ^ 2) + (8 * d * l ^ 2 * y ^ 2) + (8 * d * ν ^ 2 * y ^ 2))) / ((64 *
        ν * (l ^ 2 + ν ^ 2))) := by
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  rw [secondM, wk_a1 hν, wk_a2 hν, wk_b1 hν, wk_b2 hν]
  field_simp
  ring

end wk

/-! ### The core `sr` -/

section sr

variable (a s b ρ l ν : ℝ)

/-- The modulation of the core `sr`. -/
def srA : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
  fromBlocks !![0, 0; (a : ℂ), 0] 0 !![((ρ * a : ℝ) : ℂ), 0] 0

/-- The constant part of the core `sr`. -/
def srB : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  fromBlocks !![0, 0; 0, -(2 * s)] !![0; b] !![0, -(2 * ρ * s)] !![ρ * b]

variable {a s b ρ l ν}

@[tmio T, powerlib_foundation] private theorem sr_C : (coreData (2 *
    ν) !![l] (srA a ρ) (srB s b ρ)).C =
    fromBlocks !![((-s) : ℂ), (s : ℂ); (s : ℂ), ((-s) : ℂ)] !![((I * b / (2)) : ℂ); ((-(I * b /
        (2))) : ℂ)] !![((2 * I * ρ * s) : ℂ), ((-(2 * I * ρ * s)) : ℂ)] !![((b * ρ) : ℂ)] := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [coreData, modU, modV, srB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring_nf

@[tmio T, powerlib_foundation] private theorem sr_Ap : (coreData (2 *
    ν) !![l] (srA a ρ) (srB s b ρ)).Ap =
    fromBlocks !![((I * a / (4)) : ℂ), ((I * a / (4)) : ℂ); ((-(I * a / (4))) : ℂ), ((-(I * a /
        (4))) : ℂ)] !![0; 0] !![((a * ρ / (2)) : ℂ), ((a * ρ / (2)) : ℂ)] !![0] := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [coreData, modU, modV, srA, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring_nf

@[tmio T, powerlib_foundation] private theorem sr_Am : (coreData (2 *
    ν) !![l] (srA a ρ) (srB s b ρ)).Am =
    fromBlocks !![((I * a / (4)) : ℂ), ((I * a / (4)) : ℂ); ((-(I * a / (4))) : ℂ), ((-(I * a /
        (4))) : ℂ)] !![0; 0] !![((a * ρ / (2)) : ℂ), ((a * ρ / (2)) : ℂ)] !![0] := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [coreData, modU, modV, srA, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring_nf

@[tmio T, powerlib_foundation] private theorem sr_c1z (m : ℤ) (h : m ≠ -1 ∧ m ≠ 1 ∧ m ≠ 3) :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).c1 m = 0 := HData.c1_eq_zero _ h

@[tmio T, powerlib_foundation] private theorem sr_a1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).a1 = ⟨(-s), 0⟩ := by
  have hD : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.a1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem sr_b1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).b1 = ⟨0, (-(a / (4)))⟩ := by
  have hD : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.b1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem sr_c1m1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).c1 (-1) = Sum.elim ![⟨(-(a / (8 * ν))), 0⟩,
        0] ![⟨(-(a * l * ρ / (2 * (l ^ 2 + ν ^ 2)))), (a * ν * ρ / (2 * (l ^ 2 + ν ^ 2)))⟩] := by
  have hD : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((-1 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν : ℂ) - l ≠ 0 :=
      by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
          sr_b1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
          sr_b1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c1, solve_inr _ hD hz]
    simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
        sr_b1 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem sr_c1p1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).c1 (1) = Sum.elim ![0, ⟨0, (-(s / (2 *
        ν)))⟩] ![⟨(2 * ν * ρ * s / ((l ^ 2 + ν ^ 2))), (-(2 * l * ρ * s / ((l ^ 2 + ν ^ 2))))⟩] :=
        by
  have hD : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((1 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν : ℂ) - l ≠ 0 := by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
          sr_b1 hν, sr_c1m1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
          sr_b1 hν, sr_c1m1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c1, solve_inr _ hD hz]
    simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
        sr_b1 hν, sr_c1m1 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem sr_c1p3 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).c1 (3) = Sum.elim ![⟨(a / (8 * ν)), 0⟩, ⟨(-(a /
        (16 * ν))), 0⟩] ![⟨(-(a * l * ρ / (2 * (l ^ 2 + (9 * ν ^ 2))))), (-(3 * a * ν * ρ / (2 *
        (l ^ 2 + (9 * ν ^ 2)))))⟩] := by
  have hD : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((3 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν : ℂ) - l ≠ 0 := by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
          sr_b1 hν, sr_c1m1 hν, sr_c1p1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
          sr_b1 hν, sr_c1m1 hν, sr_c1p1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c1, solve_inr _ hD hz]
    simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
        sr_b1 hν, sr_c1m1 hν, sr_c1p1 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem sr_a2 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).a2 = ⟨(b * l * ρ * s / ((l ^ 2 + ν ^ 2))),
        (-(((a ^ 2 * l ^ 2) + (a ^ 2 * ν ^ 2) - (64 * b * ν ^ 2 * ρ * s) + (32 * l ^ 2 * s ^ 2) +
        (32 * ν ^ 2 * s ^ 2)) / (64 * ν * (l ^ 2 + ν ^ 2))))⟩ := by
  have hD : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.a2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν, sr_b1 hν,
      sr_c1m1 hν, sr_c1p1 hν, sr_c1p3 hν, sr_c1z (-5) (by decide), sr_c1z (-3) (by decide),
      sr_c1z (5) (by decide)]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem sr_b2 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).b2 = ⟨(-(a * ((-(b * ν ^ 2 * ρ)) + (l ^ 2 * s) +
        (ν ^ 2 * s)) / (4 * ν * (l ^ 2 + ν ^ 2)))), (a * b * l * ρ / (4 * (l ^ 2 + ν ^ 2)))⟩ := by
  have hD : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.b2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν, sr_b1 hν,
      sr_c1m1 hν, sr_c1p1 hν, sr_c1p3 hν, sr_c1z (-5) (by decide), sr_c1z (-3) (by decide),
      sr_c1z (5) (by decide)]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem sr_c2m3 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).c2 (-3) = Sum.elim ![⟨(3 * a ^ 2 / (256 *
        ν ^ 2)), 0⟩, ⟨(-(a ^ 2 / (32 * ν ^ 2))), 0⟩] ![⟨(a ^ 2 * l * ρ * (l ^ 2 + (21 * ν ^ 2)) /
        (16 * ν * (l ^ 2 + (9 * ν ^ 2)) ^ 2)), (-(a ^ 2 * ρ * (l ^ 2 + (45 * ν ^ 2)) / (16 *
        (l ^ 2 + (9 * ν ^ 2)) ^ 2)))⟩] := by
  have hD : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((-3 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν : ℂ) - l ≠ 0 :=
      by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
          sr_b1 hν, sr_c1m1 hν, sr_c1p1 hν, sr_c1p3 hν, sr_c1z (-5) (by decide),
          sr_c1z (-3) (by decide), sr_c1z (5) (by decide), sr_a2 hν, sr_b2 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
          sr_b1 hν, sr_c1m1 hν, sr_c1p1 hν, sr_c1p3 hν, sr_c1z (-5) (by decide),
          sr_c1z (-3) (by decide), sr_c1z (5) (by decide), sr_a2 hν, sr_b2 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c2, solve_inr _ hD hz]
    simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
        sr_b1 hν, sr_c1m1 hν, sr_c1p1 hν, sr_c1p3 hν, sr_c1z (-5) (by decide),
        sr_c1z (-3) (by decide), sr_c1z (5) (by decide), sr_a2 hν, sr_b2 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem sr_c2m1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).c2 (-1) = Sum.elim ![⟨(a * b * l * ρ / (8 * ν *
        (l ^ 2 + ν ^ 2))), (-(a * b * ρ / (8 * (l ^ 2 + ν ^ 2))))⟩, 0] ![⟨(a * ρ * ((b * l ^ 2 *
        ρ) - (b * ν ^ 2 * ρ) + (3 * l ^ 2 * s) - (ν ^ 2 * s)) / (2 * (l ^ 2 + ν ^ 2) ^ 2)), (a * l *
        ρ * ((-(2 * b * ν ^ 2 * ρ)) + (l ^ 2 * s) - (3 * ν ^ 2 * s)) / (2 * ν * (l ^ 2 +
        ν ^ 2) ^ 2))⟩] := by
  have hD : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((-1 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν : ℂ) - l ≠ 0 :=
      by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
          sr_b1 hν, sr_c1m1 hν, sr_c1p1 hν, sr_c1p3 hν, sr_c1z (-5) (by decide),
          sr_c1z (-3) (by decide), sr_c1z (5) (by decide), sr_a2 hν, sr_b2 hν, sr_c2m3 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
          sr_b1 hν, sr_c1m1 hν, sr_c1p1 hν, sr_c1p3 hν, sr_c1z (-5) (by decide),
          sr_c1z (-3) (by decide), sr_c1z (5) (by decide), sr_a2 hν, sr_b2 hν, sr_c2m3 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c2, solve_inr _ hD hz]
    simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
        sr_b1 hν, sr_c1m1 hν, sr_c1p1 hν, sr_c1p3 hν, sr_c1z (-5) (by decide),
        sr_c1z (-3) (by decide), sr_c1z (5) (by decide), sr_a2 hν, sr_b2 hν, sr_c2m3 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem sr_c2p1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).c2 (1) = Sum.elim ![0, ⟨(-(((a ^ 2 * l ^ 2) +
        (a ^ 2 * ν ^ 2) + (64 * b * ν ^ 2 * ρ * s)) / (128 * ν ^ 2 * (l ^ 2 + ν ^ 2)))), (b * l *
        ρ * s / (2 * ν * (l ^ 2 + ν ^ 2)))⟩] ![⟨(l * ρ * ((a ^ 2 * l ^ 2) - (7 * a ^ 2 * ν ^ 2) -
        (128 * b * ν ^ 2 * ρ * s) + (32 * l ^ 2 * s ^ 2) - (96 * ν ^ 2 * s ^ 2)) / (32 * ν *
        (l ^ 2 + ν ^ 2) ^ 2)), (ρ * ((5 * a ^ 2 * l ^ 2) - (3 * a ^ 2 * ν ^ 2) + (64 * b * l ^ 2 *
        ρ * s) - (64 * b * ν ^ 2 * ρ * s) + (96 * l ^ 2 * s ^ 2) - (32 * ν ^ 2 * s ^ 2)) / (32 *
        (l ^ 2 + ν ^ 2) ^ 2))⟩] := by
  have hD : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((1 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν : ℂ) - l ≠ 0 := by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
          sr_b1 hν, sr_c1m1 hν, sr_c1p1 hν, sr_c1p3 hν, sr_c1z (-5) (by decide),
          sr_c1z (-3) (by decide), sr_c1z (5) (by decide), sr_a2 hν, sr_b2 hν, sr_c2m3 hν,
          sr_c2m1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
          sr_b1 hν, sr_c1m1 hν, sr_c1p1 hν, sr_c1p3 hν, sr_c1z (-5) (by decide),
          sr_c1z (-3) (by decide), sr_c1z (5) (by decide), sr_a2 hν, sr_b2 hν, sr_c2m3 hν,
          sr_c2m1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c2, solve_inr _ hD hz]
    simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
        sr_b1 hν, sr_c1m1 hν, sr_c1p1 hν, sr_c1p3 hν, sr_c1z (-5) (by decide),
        sr_c1z (-3) (by decide), sr_c1z (5) (by decide), sr_a2 hν, sr_b2 hν, sr_c2m3 hν, sr_c2m1 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem sr_c2p3 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).c2 (3) = Sum.elim ![⟨(-(a * b * l * ρ / (8 * ν *
        (l ^ 2 + (9 * ν ^ 2))))), (-(a * ((12 * b * ν ^ 2 * ρ) + (l ^ 2 * s) + (9 * ν ^ 2 * s)) /
        (32 * ν ^ 2 * (l ^ 2 + (9 * ν ^ 2)))))⟩, ⟨(a * b * l * ρ / (16 * ν * (l ^ 2 + (9 *
        ν ^ 2)))), (3 * a * b * ρ / (16 * (l ^ 2 + (9 * ν ^ 2))))⟩] ![⟨(a * ρ * ((4 * b * l ^ 2 *
        ρ) - (36 * b * ν ^ 2 * ρ) + (7 * l ^ 2 * s) - (9 * ν ^ 2 * s)) / (8 * (l ^ 2 + (9 *
        ν ^ 2)) ^ 2)), (-(a * l * ρ * ((-(24 * b * ν ^ 2 * ρ)) + (l ^ 2 * s) - (15 * ν ^ 2 * s)) /
        (8 * ν * (l ^ 2 + (9 * ν ^ 2)) ^ 2)))⟩] := by
  have hD : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((3 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν : ℂ) - l ≠ 0 := by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
          sr_b1 hν, sr_c1m1 hν, sr_c1p1 hν, sr_c1p3 hν, sr_c1z (-5) (by decide),
          sr_c1z (-3) (by decide), sr_c1z (5) (by decide), sr_a2 hν, sr_b2 hν, sr_c2m3 hν,
          sr_c2m1 hν, sr_c2p1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
          sr_b1 hν, sr_c1m1 hν, sr_c1p1 hν, sr_c1p3 hν, sr_c1z (-5) (by decide),
          sr_c1z (-3) (by decide), sr_c1z (5) (by decide), sr_a2 hν, sr_b2 hν, sr_c2m3 hν,
          sr_c2m1 hν, sr_c2p1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c2, solve_inr _ hD hz]
    simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν,
        sr_b1 hν, sr_c1m1 hν, sr_c1p1 hν, sr_c1p3 hν, sr_c1z (-5) (by decide),
        sr_c1z (-3) (by decide), sr_c1z (5) (by decide), sr_a2 hν, sr_b2 hν, sr_c2m3 hν, sr_c2m1 hν,
        sr_c2p1 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem sr_c2z (m : ℤ)
    (h : m ≠ -3 ∧ m ≠ -1 ∧ m ≠ 1 ∧ m ≠ 3 ∧ m ≠ 5) : (coreData (2 *
        ν) !![l] (srA a ρ) (srB s b ρ)).c2 m = 0 := HData.c2_eq_zero _ h

@[tmio T, powerlib_foundation] private theorem sr_a3 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).a3 = ⟨(-(b * ρ * ((a ^ 2 * l ^ 2 * ν ^ 2) - (3 *
        a ^ 2 * ν ^ 4) + (4 * b * l ^ 4 * ρ * s) + (32 * b * l ^ 2 * ν ^ 2 * ρ * s) - (36 * b *
        ν ^ 4 * ρ * s) + (8 * l ^ 4 * s ^ 2) + (72 * l ^ 2 * ν ^ 2 * s ^ 2)) / (4 * (l ^ 2 +
        ν ^ 2) ^ 2 * (l ^ 2 + (9 * ν ^ 2))))), (b * l * ρ * ((a ^ 2 * l ^ 4) + (10 * a ^ 2 * l ^ 2 *
        ν ^ 2) - (23 * a ^ 2 * ν ^ 4) - (64 * b * l ^ 2 * ν ^ 2 * ρ * s) - (576 * b * ν ^ 4 * ρ *
        s) + (32 * l ^ 4 * s ^ 2) + (256 * l ^ 2 * ν ^ 2 * s ^ 2) - (288 * ν ^ 4 * s ^ 2)) / (32 *
        ν * (l ^ 2 + ν ^ 2) ^ 2 * (l ^ 2 + (9 * ν ^ 2))))⟩ := by
  have hD : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.a3, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν, sr_b1 hν,
      sr_c1m1 hν, sr_c1p1 hν, sr_c1p3 hν, sr_c1z (-5) (by decide), sr_c1z (-3) (by decide),
      sr_c1z (5) (by decide), sr_a2 hν, sr_b2 hν, sr_c2m3 hν, sr_c2m1 hν, sr_c2p1 hν, sr_c2p3 hν]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem sr_b3 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).b3 = ⟨(a * b * l * ρ * ((-(b * ν ^ 2 * ρ)) +
        (l ^ 2 * s) - (ν ^ 2 * s)) / (2 * ν * (l ^ 2 + ν ^ 2) ^ 2)), (-(a * ((-(7 * a ^ 2 *
        l ^ 4)) - (14 * a ^ 2 * l ^ 2 * ν ^ 2) - (7 * a ^ 2 * ν ^ 4) + (256 * b ^ 2 * l ^ 2 *
        ν ^ 2 * ρ ^ 2) - (256 * b ^ 2 * ν ^ 4 * ρ ^ 2) + (768 * b * l ^ 2 * ν ^ 2 * ρ * s) - (256 *
        b * ν ^ 4 * ρ * s)) / (1024 * ν ^ 2 * (l ^ 2 + ν ^ 2) ^ 2)))⟩ := by
  have hD : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.b3, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      sr_C, sr_Ap, sr_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, sr_a1 hν, sr_b1 hν,
      sr_c1m1 hν, sr_c1p1 hν, sr_c1p3 hν, sr_c1z (-5) (by decide), sr_c1z (-3) (by decide),
      sr_c1z (5) (by decide), sr_a2 hν, sr_b2 hν, sr_c2m3 hν, sr_c2m1 hν, sr_c2p1 hν, sr_c2p3 hν]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

set_option maxHeartbeats 8000000 in
/-- **The third-order quantity of the core `sr` in closed form.** -/
@[tmio T, powerlib_foundation] theorem sr_thirdK (hν : 0 < ν) :
    thirdK (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) = (((15 * a ^ 4 * l ^ 6) + (165 * a ^ 4 *
        l ^ 4 * ν ^ 2) + (285 * a ^ 4 * l ^ 2 * ν ^ 4) + (135 * a ^ 4 * ν ^ 6) - (768 * a ^ 2 *
        b ^ 2 * l ^ 4 * ν ^ 2 * ρ ^ 2) - (6656 * a ^ 2 * b ^ 2 * l ^ 2 * ν ^ 4 * ρ ^ 2) + (2304 *
        a ^ 2 * b ^ 2 * ν ^ 6 * ρ ^ 2) - (1152 * a ^ 2 * b * l ^ 4 * ν ^ 2 * ρ * s) - (7424 *
        a ^ 2 * b * l ^ 2 * ν ^ 4 * ρ * s) + (1920 * a ^ 2 * b * ν ^ 6 * ρ * s) - (192 * a ^ 2 *
        l ^ 6 * s ^ 2) - (2112 * a ^ 2 * l ^ 4 * ν ^ 2 * s ^ 2) - (3648 * a ^ 2 * l ^ 2 * ν ^ 4 *
        s ^ 2) - (1728 * a ^ 2 * ν ^ 6 * s ^ 2) + (12288 * b ^ 2 * l ^ 4 * ν ^ 2 * ρ ^ 2 * s ^ 2) +
        (106496 * b ^ 2 * l ^ 2 * ν ^ 4 * ρ ^ 2 * s ^ 2) - (36864 * b ^ 2 * ν ^ 6 * ρ ^ 2 * s ^ 2) +
        (12288 * b * l ^ 4 * ν ^ 2 * ρ * s ^ 3) + (106496 * b * l ^ 2 * ν ^ 4 * ρ * s ^ 3) -
        (36864 * b * ν ^ 6 * ρ * s ^ 3) + (1024 * l ^ 6 * s ^ 4) + (11264 * l ^ 4 * ν ^ 2 * s ^ 4) +
        (19456 * l ^ 2 * ν ^ 4 * s ^ 4) + (9216 * ν ^ 6 * s ^ 4))) / ((4096 * ν ^ 2 * (l ^ 2 +
        ν ^ 2) ^ 2 * (l ^ 2 + (9 * ν ^ 2)))) := by
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  rw [thirdK, sr_a1 hν, sr_a2 hν, sr_a3 hν, sr_b1 hν, sr_b2 hν, sr_b3 hν]
  simp only [Complex.sq_norm, Complex.normSq_mk]
  field_simp
  ring

/-- **The second-order quantity of the core `sr` in closed form.** -/
@[tmio T, powerlib_foundation] theorem sr_secondM (hν : 0 < ν) :
    secondM (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) = ((-(b * l * ρ * ((-a) + (4 * s)) * (a +
        (4 * s))))) / (((16 * l ^ 2) + (16 * ν ^ 2))) := by
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  rw [secondM, sr_a1 hν, sr_a2 hν, sr_b1 hν, sr_b2 hν]
  field_simp
  ring

end sr

/-! ### The core `cv` -/

section cv

variable (a c x y b0 b1 g e l ν : ℝ)

/-- The modulation of the core `cv`. -/
def cvA : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
  fromBlocks !![0, 0; (a : ℂ), 0] !![0; ((a * c : ℝ) : ℂ)] 0 0

/-- The constant part of the core `cv`. -/
def cvB : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  fromBlocks !![x, 0; 0, y] !![b0; b1] !![g, 0] !![e]

variable {a c x y b0 b1 g e l ν}

@[tmio T, powerlib_foundation] private theorem cv_C : (coreData (2 *
    ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).C =
    fromBlocks !![(((x / (2)) + (y / (2))) : ℂ), (((x / (2)) - (y / (2))) : ℂ); (((x / (2)) - (y /
        (2))) : ℂ), (((x / (2)) + (y / (2))) : ℂ)] !![(((b0 / (2)) + (I * b1 / (2))) : ℂ); (((b0 /
        (2)) - (I * b1 / (2))) : ℂ)] !![(g : ℂ), (g : ℂ)] !![(e : ℂ)] := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [coreData, modU, modV, cvB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring_nf

@[tmio T, powerlib_foundation] private theorem cv_Ap : (coreData (2 *
    ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).Ap =
    fromBlocks !![((I * a / (4)) : ℂ), ((I * a / (4)) : ℂ); ((-(I * a / (4))) : ℂ), ((-(I * a /
        (4))) : ℂ)] !![((I * a * c / (4)) : ℂ); ((-(I * a * c / (4))) : ℂ)] !![0, 0] !![0] := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [coreData, modU, modV, cvA, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring_nf

@[tmio T, powerlib_foundation] private theorem cv_Am : (coreData (2 *
    ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).Am =
    fromBlocks !![((I * a / (4)) : ℂ), ((I * a / (4)) : ℂ); ((-(I * a / (4))) : ℂ), ((-(I * a /
        (4))) : ℂ)] !![((I * a * c / (4)) : ℂ); ((-(I * a * c / (4))) : ℂ)] !![0, 0] !![0] := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [coreData, modU, modV, cvA, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring_nf

@[tmio T, powerlib_foundation] private theorem cv_c1z (m : ℤ) (h : m ≠ -1 ∧ m ≠ 1 ∧ m ≠ 3) :
    (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).c1 m = 0 := HData.c1_eq_zero _ h

@[tmio T, powerlib_foundation] private theorem cv_a1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).a1 = ⟨((x + y) / (2)), 0⟩ := by
  have hD : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.a1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem cv_b1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).b1 = ⟨0, (-(a / (4)))⟩ := by
  have hD : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.b1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem cv_c1m1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).c1 (-1) = Sum.elim ![⟨(-(a / (8 * ν))),
        0⟩, 0] ![0] := by
  have hD : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((-1 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν : ℂ) -
      l ≠ 0 := by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
          cv_b1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
          cv_b1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c1, solve_inr _ hD hz]
    simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
        cv_b1 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem cv_c1p1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).c1 (1) = Sum.elim ![0, ⟨0, (-((x - y) /
        (4 * ν)))⟩] ![⟨(-(g * l / ((l ^ 2 + ν ^ 2)))), (-(g * ν / ((l ^ 2 + ν ^ 2))))⟩] := by
  have hD : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((1 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν : ℂ) -
      l ≠ 0 := by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
          cv_b1 hν, cv_c1m1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
          cv_b1 hν, cv_c1m1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c1, solve_inr _ hD hz]
    simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
        cv_b1 hν, cv_c1m1 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem cv_c1p3 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).c1 (3) = Sum.elim ![⟨(a / (8 * ν)), 0⟩,
        ⟨(-(a / (16 * ν))), 0⟩] ![0] := by
  have hD : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((3 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν : ℂ) -
      l ≠ 0 := by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
          cv_b1 hν, cv_c1m1 hν, cv_c1p1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c1, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
          cv_b1 hν, cv_c1m1 hν, cv_c1p1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c1, solve_inr _ hD hz]
    simp only [HData.rhs1, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
        cv_b1 hν, cv_c1m1 hν, cv_c1p1 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem cv_a2 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).a2 = ⟨(-(g * ((b0 * l) - (b1 * ν)) / (2 *
        (l ^ 2 + ν ^ 2)))), (-(((a ^ 2 * l ^ 2) + (a ^ 2 * ν ^ 2) + (32 * b0 * g * ν ^ 2) + (32 *
        b1 * g * l * ν) + (8 * l ^ 2 * x ^ 2) - (16 * l ^ 2 * x * y) + (8 * l ^ 2 * y ^ 2) + (8 *
        ν ^ 2 * x ^ 2) - (16 * ν ^ 2 * x * y) + (8 * ν ^ 2 * y ^ 2)) / (64 * ν * (l ^ 2 +
        ν ^ 2))))⟩ := by
  have hD : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.a2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν, cv_b1 hν,
      cv_c1m1 hν, cv_c1p1 hν, cv_c1p3 hν, cv_c1z (-5) (by decide), cv_c1z (-3) (by decide),
      cv_c1z (5) (by decide)]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem cv_b2 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).b2 = ⟨(-(a * ((2 * c * g * ν ^ 2) +
        (l ^ 2 * x) - (l ^ 2 * y) + (ν ^ 2 * x) - (ν ^ 2 * y)) / (8 * ν * (l ^ 2 + ν ^ 2)))), (a *
        c * g * l / (4 * (l ^ 2 + ν ^ 2)))⟩ := by
  have hD : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.b2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν, cv_b1 hν,
      cv_c1m1 hν, cv_c1p1 hν, cv_c1p3 hν, cv_c1z (-5) (by decide), cv_c1z (-3) (by decide),
      cv_c1z (5) (by decide)]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem cv_c2m3 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).c2 (-3) = Sum.elim ![⟨(3 * a ^ 2 / (256 *
        ν ^ 2)), 0⟩, ⟨(-(a ^ 2 / (32 * ν ^ 2))), 0⟩] ![0] := by
  have hD : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((-3 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν : ℂ) -
      l ≠ 0 := by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
          cv_b1 hν, cv_c1m1 hν, cv_c1p1 hν, cv_c1p3 hν, cv_c1z (-5) (by decide),
          cv_c1z (-3) (by decide), cv_c1z (5) (by decide), cv_a2 hν, cv_b2 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
          cv_b1 hν, cv_c1m1 hν, cv_c1p1 hν, cv_c1p3 hν, cv_c1z (-5) (by decide),
          cv_c1z (-3) (by decide), cv_c1z (5) (by decide), cv_a2 hν, cv_b2 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c2, solve_inr _ hD hz]
    simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
        cv_b1 hν, cv_c1m1 hν, cv_c1p1 hν, cv_c1p3 hν, cv_c1z (-5) (by decide),
        cv_c1z (-3) (by decide), cv_c1z (5) (by decide), cv_a2 hν, cv_b2 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem cv_c2m1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).c2 (-1) = Sum.elim ![⟨(a * c * g * l /
        (8 * ν * (l ^ 2 + ν ^ 2))), (a * c * g / (8 * (l ^ 2 + ν ^ 2)))⟩, 0] ![⟨(a * g * l *
        (l ^ 2 + (5 * ν ^ 2)) / (8 * ν * (l ^ 2 + ν ^ 2) ^ 2)), (a * g * (l ^ 2 - (3 * ν ^ 2)) /
        (8 * (l ^ 2 + ν ^ 2) ^ 2))⟩] := by
  have hD : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((-1 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν : ℂ) -
      l ≠ 0 := by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
          cv_b1 hν, cv_c1m1 hν, cv_c1p1 hν, cv_c1p3 hν, cv_c1z (-5) (by decide),
          cv_c1z (-3) (by decide), cv_c1z (5) (by decide), cv_a2 hν, cv_b2 hν, cv_c2m3 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
          cv_b1 hν, cv_c1m1 hν, cv_c1p1 hν, cv_c1p3 hν, cv_c1z (-5) (by decide),
          cv_c1z (-3) (by decide), cv_c1z (5) (by decide), cv_a2 hν, cv_b2 hν, cv_c2m3 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c2, solve_inr _ hD hz]
    simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
        cv_b1 hν, cv_c1m1 hν, cv_c1p1 hν, cv_c1p3 hν, cv_c1z (-5) (by decide),
        cv_c1z (-3) (by decide), cv_c1z (5) (by decide), cv_a2 hν, cv_b2 hν, cv_c2m3 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem cv_c2p1 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).c2 (1) = Sum.elim ![0, ⟨(-(((a ^ 2 *
        l ^ 2) + (a ^ 2 * ν ^ 2) + (32 * b0 * g * ν ^ 2) - (32 * b1 * g * l * ν)) / (128 * ν ^ 2 *
        (l ^ 2 + ν ^ 2)))), (g * ((b0 * l) + (b1 * ν)) / (4 * ν * (l ^ 2 + ν ^ 2)))⟩] ![⟨(-(g *
        ((-(4 * e * l ^ 2)) + (4 * e * ν ^ 2) + (3 * l ^ 2 * x) + (l ^ 2 * y) - (ν ^ 2 * x) - (3 *
        ν ^ 2 * y)) / (4 * (l ^ 2 + ν ^ 2) ^ 2))), (g * l * ((8 * e * ν ^ 2) + (l ^ 2 * x) -
        (l ^ 2 * y) - (3 * ν ^ 2 * x) - (5 * ν ^ 2 * y)) / (4 * ν * (l ^ 2 + ν ^ 2) ^ 2))⟩] := by
  have hD : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((1 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν : ℂ) -
      l ≠ 0 := by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
          cv_b1 hν, cv_c1m1 hν, cv_c1p1 hν, cv_c1p3 hν, cv_c1z (-5) (by decide),
          cv_c1z (-3) (by decide), cv_c1z (5) (by decide), cv_a2 hν, cv_b2 hν, cv_c2m3 hν,
          cv_c2m1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
          cv_b1 hν, cv_c1m1 hν, cv_c1p1 hν, cv_c1p3 hν, cv_c1z (-5) (by decide),
          cv_c1z (-3) (by decide), cv_c1z (5) (by decide), cv_a2 hν, cv_b2 hν, cv_c2m3 hν,
          cv_c2m1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c2, solve_inr _ hD hz]
    simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
        cv_b1 hν, cv_c1m1 hν, cv_c1p1 hν, cv_c1p3 hν, cv_c1z (-5) (by decide),
        cv_c1z (-3) (by decide), cv_c1z (5) (by decide), cv_a2 hν, cv_b2 hν, cv_c2m3 hν, cv_c2m1 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem cv_c2p3 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).c2 (3) = Sum.elim ![⟨(-(a * c * g * l /
        (8 * ν * (l ^ 2 + ν ^ 2)))), (-(a * ((8 * c * g * ν ^ 2) + (l ^ 2 * x) - (l ^ 2 * y) +
        (ν ^ 2 * x) - (ν ^ 2 * y)) / (64 * ν ^ 2 * (l ^ 2 + ν ^ 2))))⟩, ⟨(a * c * g * l / (16 * ν *
        (l ^ 2 + ν ^ 2))), (a * c * g / (16 * (l ^ 2 + ν ^ 2)))⟩] ![⟨(-(a * g * l / (16 * ν *
        (l ^ 2 + (9 * ν ^ 2))))), (-(3 * a * g / (16 * (l ^ 2 + (9 * ν ^ 2)))))⟩] := by
  have hD : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  have hz : I * ((3 : ℤ) : ℂ) * ((coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν : ℂ) -
      l ≠ 0 := by
    rw [hν']; intro h; have := congrArg Complex.im h; simp at this; nlinarith
  funext i; rcases i with k | k
  · fin_cases k
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_zero]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
          cv_b1 hν, cv_c1m1 hν, cv_c1p1 hν, cv_c1p3 hν, cv_c1z (-5) (by decide),
          cv_c1z (-3) (by decide), cv_c1z (5) (by decide), cv_a2 hν, cv_b2 hν, cv_c2m3 hν,
          cv_c2m1 hν, cv_c2p1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
    · simp only [HData.c2, HData.solve, Sum.elim_inl, Matrix.cons_val_one]
      simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
          cv_b1 hν, cv_c1m1 hν, cv_c1p1 hν, cv_c1p3 hν, cv_c1z (-5) (by decide),
          cv_c1z (-3) (by decide), cv_c1z (5) (by decide), cv_a2 hν, cv_b2 hν, cv_c2m3 hν,
          cv_c2m1 hν, cv_c2p1 hν]
      apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
          Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [HData.c2, solve_inr _ hD hz]
    simp only [HData.rhs2, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec3, cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν,
        cv_b1 hν, cv_c1m1 hν, cv_c1p1 hν, cv_c1p3 hν, cv_c1z (-5) (by decide),
        cv_c1z (-3) (by decide), cv_c1z (5) (by decide), cv_a2 hν, cv_b2 hν, cv_c2m3 hν, cv_c2m1 hν,
        cv_c2p1 hν]
    apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem cv_c2z (m : ℤ)
    (h : m ≠ -3 ∧ m ≠ -1 ∧ m ≠ 1 ∧ m ≠ 3 ∧ m ≠ 5) : (coreData (2 *
        ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).c2 m = 0 := HData.c2_eq_zero _ h

@[tmio T, powerlib_foundation] private theorem cv_a3 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).a3 = ⟨(-(g * ((a ^ 2 * c * l ^ 2 *
        ν ^ 2) - (3 * a ^ 2 * c * ν ^ 4) - (2 * b0 * e * l ^ 4) - (16 * b0 * e * l ^ 2 * ν ^ 2) +
        (18 * b0 * e * ν ^ 4) + (2 * b0 * l ^ 4 * x) + (18 * b0 * l ^ 2 * ν ^ 2 * x) - (2 * b0 *
        l ^ 2 * ν ^ 2 * y) - (18 * b0 * ν ^ 4 * y) + (4 * b1 * e * l ^ 3 * ν) + (36 * b1 * e * l *
        ν ^ 3) - (2 * b1 * l ^ 3 * ν * x) - (2 * b1 * l ^ 3 * ν * y) - (18 * b1 * l * ν ^ 3 * x) -
        (18 * b1 * l * ν ^ 3 * y)) / (4 * (l ^ 2 + ν ^ 2) ^ 2 * (l ^ 2 + (9 * ν ^ 2))))), (g *
        ((a ^ 2 * c * l ^ 5) + (18 * a ^ 2 * c * l ^ 3 * ν ^ 2) + (49 * a ^ 2 * c * l * ν ^ 4) +
        (32 * b0 * e * l ^ 3 * ν ^ 2) + (288 * b0 * e * l * ν ^ 4) + (8 * b0 * l ^ 5 * x) - (8 *
        b0 * l ^ 5 * y) + (64 * b0 * l ^ 3 * ν ^ 2 * x) - (96 * b0 * l ^ 3 * ν ^ 2 * y) - (72 * b0 *
        l * ν ^ 4 * x) - (216 * b0 * l * ν ^ 4 * y) + (16 * b1 * e * l ^ 4 * ν) + (128 * b1 * e *
        l ^ 2 * ν ^ 3) - (144 * b1 * e * ν ^ 5) - (8 * b1 * l ^ 4 * ν * x) - (8 * b1 * l ^ 4 * ν *
        y) - (64 * b1 * l ^ 2 * ν ^ 3 * x) - (64 * b1 * l ^ 2 * ν ^ 3 * y) + (72 * b1 * ν ^ 5 * x) +
        (72 * b1 * ν ^ 5 * y)) / (32 * ν * (l ^ 2 + ν ^ 2) ^ 2 * (l ^ 2 + (9 * ν ^ 2))))⟩ := by
  have hD : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.a3, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν, cv_b1 hν,
      cv_c1m1 hν, cv_c1p1 hν, cv_c1p3 hν, cv_c1z (-5) (by decide), cv_c1z (-3) (by decide),
      cv_c1z (5) (by decide), cv_a2 hν, cv_b2 hν, cv_c2m3 hν, cv_c2m1 hν, cv_c2p1 hν, cv_c2p3 hν]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

@[tmio T, powerlib_foundation] private theorem cv_b3 (hν : 0 < ν) :
    (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).b3 = ⟨(a * g * ((b0 * l ^ 3) + (3 * b0 *
        l * ν ^ 2) + (b1 * l ^ 2 * ν) - (b1 * ν ^ 3) + (4 * c * e * l * ν ^ 2) + (c * l ^ 3 * x) -
        (c * l ^ 3 * y) - (c * l * ν ^ 2 * x) - (3 * c * l * ν ^ 2 * y)) / (8 * ν * (l ^ 2 +
        ν ^ 2) ^ 2)), (a * ((7 * a ^ 2 * l ^ 4) + (14 * a ^ 2 * l ^ 2 * ν ^ 2) + (7 * a ^ 2 *
        ν ^ 4) + (128 * b0 * g * l ^ 2 * ν ^ 2) - (128 * b0 * g * ν ^ 4) - (128 * b1 * g * l ^ 3 *
        ν) - (384 * b1 * g * l * ν ^ 3) - (256 * c * e * g * l ^ 2 * ν ^ 2) + (256 * c * e * g *
        ν ^ 4) + (256 * c * g * l ^ 2 * ν ^ 2 * x) - (256 * c * g * ν ^ 4 * y)) / (1024 * ν ^ 2 *
        (l ^ 2 + ν ^ 2) ^ 2))⟩ := by
  have hD : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).As = !![l] := rfl
  have hν' : (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)).ν = ν := by simp [coreData]
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  simp only [HData.b3, HData.lin, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec3,
      cv_C, cv_Ap, cv_Am, hν', Int.reduceAdd, Int.reduceSub, Int.reduceNeg, cv_a1 hν, cv_b1 hν,
      cv_c1m1 hν, cv_c1p1 hν, cv_c1p3 hν, cv_c1z (-5) (by decide), cv_c1z (-3) (by decide),
      cv_c1z (5) (by decide), cv_a2 hν, cv_b2 hν, cv_c2m3 hν, cv_c2m1 hν, cv_c2p1 hν, cv_c2p3 hν]
  apply Complex.ext <;> simp [c0, cj_inl0, cj_inl1, cj_inr, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, -mul_eq_zero, -div_eq_zero_iff] <;> field_simp <;> ring

set_option maxHeartbeats 8000000 in
/-- **The third-order quantity of the core `cv` in closed form.** -/
@[tmio T, powerlib_foundation] theorem cv_thirdK (hν : 0 < ν) :
    thirdK (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)) = (((15 * a ^ 4 * l ^ 6) + (165 *
        a ^ 4 * l ^ 4 * ν ^ 2) + (285 * a ^ 4 * l ^ 2 * ν ^ 4) + (135 * a ^ 4 * ν ^ 6) + (320 *
        a ^ 2 * b0 * g * l ^ 4 * ν ^ 2) + (2688 * a ^ 2 * b0 * g * l ^ 2 * ν ^ 4) - (1728 * a ^ 2 *
        b0 * g * ν ^ 6) - (192 * a ^ 2 * b1 * g * l ^ 5 * ν) - (2432 * a ^ 2 * b1 * g * l ^ 3 *
        ν ^ 3) - (6336 * a ^ 2 * b1 * g * l * ν ^ 5) - (256 * a ^ 2 * c ^ 2 * g ^ 2 * l ^ 4 *
        ν ^ 2) - (2560 * a ^ 2 * c ^ 2 * g ^ 2 * l ^ 2 * ν ^ 4) - (2304 * a ^ 2 * c ^ 2 * g ^ 2 *
        ν ^ 6) - (512 * a ^ 2 * c * e * g * l ^ 4 * ν ^ 2) - (4096 * a ^ 2 * c * e * g * l ^ 2 *
        ν ^ 4) + (4608 * a ^ 2 * c * e * g * ν ^ 6) + (256 * a ^ 2 * c * g * l ^ 4 * ν ^ 2 * x) +
        (256 * a ^ 2 * c * g * l ^ 4 * ν ^ 2 * y) + (1024 * a ^ 2 * c * g * l ^ 2 * ν ^ 4 * x) +
        (1024 * a ^ 2 * c * g * l ^ 2 * ν ^ 4 * y) + (768 * a ^ 2 * c * g * ν ^ 6 * x) + (768 *
        a ^ 2 * c * g * ν ^ 6 * y) - (48 * a ^ 2 * l ^ 6 * x ^ 2) + (96 * a ^ 2 * l ^ 6 * x * y) -
        (48 * a ^ 2 * l ^ 6 * y ^ 2) - (528 * a ^ 2 * l ^ 4 * ν ^ 2 * x ^ 2) + (1056 * a ^ 2 *
        l ^ 4 * ν ^ 2 * x * y) - (528 * a ^ 2 * l ^ 4 * ν ^ 2 * y ^ 2) - (912 * a ^ 2 * l ^ 2 *
        ν ^ 4 * x ^ 2) + (1824 * a ^ 2 * l ^ 2 * ν ^ 4 * x * y) - (912 * a ^ 2 * l ^ 2 * ν ^ 4 *
        y ^ 2) - (432 * a ^ 2 * ν ^ 6 * x ^ 2) + (864 * a ^ 2 * ν ^ 6 * x * y) - (432 * a ^ 2 *
        ν ^ 6 * y ^ 2) + (1024 * b0 ^ 2 * g ^ 2 * l ^ 4 * ν ^ 2) + (10240 * b0 ^ 2 * g ^ 2 * l ^ 2 *
        ν ^ 4) + (9216 * b0 ^ 2 * g ^ 2 * ν ^ 6) + (2048 * b0 * e * g * l ^ 4 * ν ^ 2 * x) + (2048 *
        b0 * e * g * l ^ 4 * ν ^ 2 * y) + (16384 * b0 * e * g * l ^ 2 * ν ^ 4 * x) + (16384 * b0 *
        e * g * l ^ 2 * ν ^ 4 * y) - (18432 * b0 * e * g * ν ^ 6 * x) - (18432 * b0 * e * g *
        ν ^ 6 * y) - (1536 * b0 * g * l ^ 4 * ν ^ 2 * x ^ 2) - (3072 * b0 * g * l ^ 4 * ν ^ 2 * x *
        y) + (512 * b0 * g * l ^ 4 * ν ^ 2 * y ^ 2) - (13312 * b0 * g * l ^ 2 * ν ^ 4 * x ^ 2) -
        (26624 * b0 * g * l ^ 2 * ν ^ 4 * x * y) + (7168 * b0 * g * l ^ 2 * ν ^ 4 * y ^ 2) + (4608 *
        b0 * g * ν ^ 6 * x ^ 2) + (9216 * b0 * g * ν ^ 6 * x * y) + (23040 * b0 * g * ν ^ 6 *
        y ^ 2) + (1024 * b1 ^ 2 * g ^ 2 * l ^ 4 * ν ^ 2) + (10240 * b1 ^ 2 * g ^ 2 * l ^ 2 *
        ν ^ 4) + (9216 * b1 ^ 2 * g ^ 2 * ν ^ 6) - (4096 * b1 * e * g * l ^ 3 * ν ^ 3 * x) - (4096 *
        b1 * e * g * l ^ 3 * ν ^ 3 * y) - (36864 * b1 * e * g * l * ν ^ 5 * x) - (36864 * b1 * e *
        g * l * ν ^ 5 * y) + (512 * b1 * g * l ^ 5 * ν * x ^ 2) - (1024 * b1 * g * l ^ 5 * ν * x *
        y) + (512 * b1 * g * l ^ 5 * ν * y ^ 2) + (7168 * b1 * g * l ^ 3 * ν ^ 3 * x ^ 2) - (6144 *
        b1 * g * l ^ 3 * ν ^ 3 * x * y) + (7168 * b1 * g * l ^ 3 * ν ^ 3 * y ^ 2) + (23040 * b1 *
        g * l * ν ^ 5 * x ^ 2) + (27648 * b1 * g * l * ν ^ 5 * x * y) + (23040 * b1 * g * l *
        ν ^ 5 * y ^ 2) + (64 * l ^ 6 * x ^ 4) - (256 * l ^ 6 * x ^ 3 * y) + (384 * l ^ 6 * x ^ 2 *
        y ^ 2) - (256 * l ^ 6 * x * y ^ 3) + (64 * l ^ 6 * y ^ 4) + (704 * l ^ 4 * ν ^ 2 * x ^ 4) -
        (2816 * l ^ 4 * ν ^ 2 * x ^ 3 * y) + (4224 * l ^ 4 * ν ^ 2 * x ^ 2 * y ^ 2) - (2816 *
        l ^ 4 * ν ^ 2 * x * y ^ 3) + (704 * l ^ 4 * ν ^ 2 * y ^ 4) + (1216 * l ^ 2 * ν ^ 4 *
        x ^ 4) - (4864 * l ^ 2 * ν ^ 4 * x ^ 3 * y) + (7296 * l ^ 2 * ν ^ 4 * x ^ 2 * y ^ 2) -
        (4864 * l ^ 2 * ν ^ 4 * x * y ^ 3) + (1216 * l ^ 2 * ν ^ 4 * y ^ 4) + (576 * ν ^ 6 *
        x ^ 4) - (2304 * ν ^ 6 * x ^ 3 * y) + (3456 * ν ^ 6 * x ^ 2 * y ^ 2) - (2304 * ν ^ 6 * x *
        y ^ 3) + (576 * ν ^ 6 * y ^ 4))) / ((4096 * ν ^ 2 * (l ^ 2 + ν ^ 2) ^ 2 * (l ^ 2 + (9 *
        ν ^ 2)))) := by
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  rw [thirdK, cv_a1 hν, cv_a2 hν, cv_a3 hν, cv_b1 hν, cv_b2 hν, cv_b3 hν]
  simp only [Complex.sq_norm, Complex.normSq_mk]
  field_simp
  ring

/-- **The second-order quantity of the core `cv` in closed form.** -/
@[tmio T, powerlib_foundation] theorem cv_secondM (hν : 0 < ν) :
    secondM (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)) = ((-(g * ((-(a ^ 2 * c * l)) +
        (4 * b0 * l * x) + (4 * b0 * l * y) - (4 * b1 * ν * x) - (4 * b1 * ν * y))))) / (((16 *
        l ^ 2) + (16 * ν ^ 2))) := by
  have hν0 : ν ≠ 0 := hν.ne'
  have h1 : l ^ 2 + ν ^ 2 ≠ 0 := (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + ν ^ 2).ne'
  have h9 : l ^ 2 + 9 * ν ^ 2 ≠ 0 :=
    (by nlinarith [sq_nonneg l, mul_pos hν hν] : 0 < l ^ 2 + 9 * ν ^ 2).ne'
  rw [secondM, cv_a1 hν, cv_a2 hν, cv_b1 hν, cv_b2 hν]
  field_simp
  ring

end cv

/-! ## The verdicts at third order -/

@[tmio T, powerlib_foundation] theorem rho_one {l ν : ℝ} (hν : 0 < ν) (hl : l < 0) :
    spectralRadius ℂ ((BlockAveraging.expS (!![l] : Matrix (Fin 1) (Fin 1) ℝ)
      (2 * Real.pi / (2 * ν))).map (algebraMap ℝ ℂ)) < 1 := by
  have hT : 0 < 2 * Real.pi / (2 * ν) := by positivity
  have hq :
      ‖BlockAveraging.expS (!![l] : Matrix (Fin 1) (Fin 1) ℝ) (2 * Real.pi / (2 * ν))‖ < 1 := by
    rw [BlockAveraging.norm_expS_one, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg hT hl
  exact BlockAveraging.spectralRadius_lt_one_of_norm _ hq

@[tmio T, powerlib_foundation] private theorem norm_eq_of_sq {z w : ℂ}
    (h : z.re ^ 2 + z.im ^ 2 = w.re ^ 2 + w.im ^ 2) : ‖z‖ = ‖w‖ := by
  have h1 : ‖z‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h1

section Verdicts

variable {a d y b g s ρ c x b0 b1 e l ν : ℝ}

/-- **The weakly coupled core on its double boundary is stable at third order.** For the core
`wkA a`, `wkB d y b g` (pump `[[0, 0], [a, 0]]` on the pair, constant part with the critical block
`[[0, 0], [−2d, y]]`, couplings `β = (0, b)ᵀ`, `γ = (g, 0)`, no modulated coupling, one real stable
mode `l < 0`, `ν > 0`) on the first-order boundary `a² = 4y² + 16d²`, `y < 0`, where the
second-order quantity vanishes, `a²d(l² + ν²) = 16bgν(2dl + νy)`: `2dl + νy ≠ 0` and
`thirdK = (4d² + y²)(8(4d² + 3y²)(dl + νy/2)² + ν²(4d² + y²)²)/(256ν²(2dl + νy)²) > 0`, so every
Floquet multiplier of `fullN 0 0 (2ν) [l] (wkA a) (wkB d y b g) 0 ε` lies inside the unit circle
for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem wk_third_order (hν : 0 < ν) (hl : l < 0) (hy : y < 0)
    (h1 : a ^ 2 = 4 * y ^ 2 + 16 * d ^ 2)
    (h2 : a ^ 2 * d * (l ^ 2 + ν ^ 2) = 16 * b * g * ν * (2 * d * l + ν * y)) :
    2 * d * l + ν * y ≠ 0 ∧
      thirdK (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)) =
        (4 * d ^ 2 + y ^ 2) * (8 * (4 * d ^ 2 + 3 * y ^ 2) * (d * l + ν * y / 2) ^ 2 +
          ν ^ 2 * (4 * d ^ 2 + y ^ 2) ^ 2) / (256 * ν ^ 2 * (2 * d * l + ν * y) ^ 2) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Fin 1 → ℂ), v ≠ 0 →
        (Periodic.monodromy (BlockAveraging.fullN 0 0 (2 * ν) !![l] (wkA a) (wkB d y b g) 0 ε)
          (2 * Real.pi / (2 * ν)) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  have hν0 : ν ≠ 0 := hν.ne'
  have hl1 : 0 < l ^ 2 + ν ^ 2 := by nlinarith [sq_nonneg l, mul_pos hν hν]
  have hw : 2 * d * l + ν * y ≠ 0 := by
    intro h
    have hd : d = 0 := by
      simp only [h, mul_zero] at h2
      have ha : 0 < a ^ 2 := by
        rw [h1]; nlinarith [sq_nonneg d, mul_pos (neg_pos.2 hy) (neg_pos.2 hy)]
      rcases mul_eq_zero.1 h2 with h3 | h3
      · rcases mul_eq_zero.1 h3 with h4 | h4
        · linarith
        · exact h4
      · linarith
    rw [hd] at h
    have : ν * y < 0 := mul_neg_of_pos_of_neg hν hy
    linarith
  have hw2 : 0 < (2 * d * l + ν * y) ^ 2 := by positivity
  have hK := wk_thirdK (a := a) (d := d) (y := y) (b := b) (g := g) (l := l) hν
  have hKe : thirdK (coreData (2 * ν) !![l] (wkA a) (wkB d y b g)) =
      (4 * d ^ 2 + y ^ 2) * (8 * (4 * d ^ 2 + 3 * y ^ 2) * (d * l + ν * y / 2) ^ 2 +
        ν ^ 2 * (4 * d ^ 2 + y ^ 2) ^ 2) / (256 * ν ^ 2 * (2 * d * l + ν * y) ^ 2) := by
    rw [hK, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (256 * ν ^ 2) * (-((4 * ((-(5 * a ^ 2 * d * l ^ 4)) - (20 * a ^ 2 * d *
        l ^ 2 * ν ^ 2) + (a ^ 2 * d * ν ^ 4) - (3 * a ^ 2 * l ^ 3 * ν * y) - (11 * a ^ 2 * l *
        ν ^ 3 * y) + (32 * b * d * g * l ^ 3 * ν) + (32 * b * d * g * l * ν ^ 3) + (16 * b * g *
        l ^ 2 * ν ^ 2 * y) + (16 * b * g * ν ^ 4 * y) + (192 * d ^ 3 * l ^ 4) + (448 * d ^ 3 *
        l ^ 2 * ν ^ 2) + (160 * d ^ 2 * l ^ 3 * ν * y) + (288 * d ^ 2 * l * ν ^ 3 * y) + (16 * d *
        l ^ 4 * y ^ 2) + (112 * d * l ^ 2 * ν ^ 2 * y ^ 2) + (32 * d * ν ^ 4 * y ^ 2) + (8 * l ^ 3 *
        ν * y ^ 3) + (40 * l * ν ^ 3 * y ^ 3)))) * h2 + (((l ^ 2 + ν ^ 2) * ((40 * a ^ 2 * d ^ 2 *
        l ^ 4) - (20 * a ^ 2 * d ^ 2 * l ^ 2 * ν ^ 2) + (4 * a ^ 2 * d ^ 2 * ν ^ 4) + (48 * a ^ 2 *
        d * l ^ 3 * ν * y) + (16 * a ^ 2 * d * l * ν ^ 3 * y) + (15 * a ^ 2 * l ^ 2 * ν ^ 2 *
        y ^ 2) + (15 * a ^ 2 * ν ^ 4 * y ^ 2) - (1152 * d ^ 4 * l ^ 4) - (1088 * d ^ 4 * l ^ 2 *
        ν ^ 2) + (64 * d ^ 4 * ν ^ 4) - (1152 * d ^ 3 * l ^ 3 * ν * y) - (1152 * d ^ 3 * l * ν ^ 3 *
        y) + (32 * d ^ 2 * l ^ 4 * y ^ 2) - (224 * d ^ 2 * l ^ 2 * ν ^ 2 * y ^ 2) - (256 * d ^ 2 *
        ν ^ 4 * y ^ 2) + (32 * d * l ^ 3 * ν * y ^ 3) + (32 * d * l * ν ^ 3 * y ^ 3) + (12 * l ^ 2 *
        ν ^ 2 * y ^ 4) + (12 * ν ^ 4 * y ^ 4)))) * h1)
  refine ⟨hw, hKe, ?_⟩
  have ha1 := wk_a1 (a := a) (d := d) (y := y) (b := b) (g := g) (l := l) hν
  have hb1 := wk_b1 (a := a) (d := d) (y := y) (b := b) (g := g) (l := l) hν
  have hm := wk_secondM (a := a) (d := d) (y := y) (b := b) (g := g) (l := l) hν
  have h := core_third_order (by linarith : (0 : ℝ) < 2 * ν) !![l] (wkA a) (wkB d y b g)
    (rho_one hν hl) (by rw [ha1]; simp; linarith)
    (by rw [ha1, hb1]; apply norm_eq_of_sq; simp; nlinarith)
    (by rw [hm, div_eq_zero_iff]; left; linear_combination (-2 * d * (l ^ 2 + ν ^ 2)) * h1 - h2)
  refine h.1 ?_
  rw [hKe]
  have hy2 : 0 < 4 * d ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg d, mul_pos (neg_pos.2 hy) (neg_pos.2 hy)]
  positivity

/-- **The same-row core at third order.** For the core of `BlockCoreClosedForm.sameRow_blockMixed`
on its first-order boundary with zero detuning (`d = 0`, `a² = 16s²`, `s > 0`; the second-order
quantity vanishes there), one real stable mode `l < 0`, `ν > 0`:
`thirdK = s³(7s(l² + 9ν²) − 24bρν²)/(16ν²(l² + 9ν²))`, through the resolvent at `3ν`
(`|l − 3jν|² = l² + 9ν²`); `7s(l² + 9ν²) > 24bρν²` gives every Floquet multiplier inside the unit
circle and `7s(l² + 9ν²) < 24bρν²` Floquet instability, for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem sr_third_order (hν : 0 < ν) (hl : l < 0) (hs : 0 < s)
    (h1 : a ^ 2 = 16 * s ^ 2) :
    thirdK (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) =
        s ^ 3 * (7 * s * (l ^ 2 + 9 * ν ^ 2) - 24 * b * ρ * ν ^ 2) /
          (16 * ν ^ 2 * (l ^ 2 + 9 * ν ^ 2)) ∧
      (24 * b * ρ * ν ^ 2 < 7 * s * (l ^ 2 + 9 * ν ^ 2) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Fin 1 → ℂ), v ≠ 0 →
          (Periodic.monodromy (BlockAveraging.fullN 0 0 (2 * ν) !![l] (srA a ρ) (srB s b ρ) 0 ε)
            (2 * Real.pi / (2 * ν)) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (7 * s * (l ^ 2 + 9 * ν ^ 2) < 24 * b * ρ * ν ^ 2 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          Periodic.FloquetUnstable (BlockAveraging.fullN 0 0 (2 * ν) !![l] (srA a ρ) (srB s b ρ) 0
              ε)
            (2 * Real.pi / (2 * ν))) := by
  have hν0 : ν ≠ 0 := hν.ne'
  have hl1 : 0 < l ^ 2 + ν ^ 2 := by nlinarith [sq_nonneg l, mul_pos hν hν]
  have hl9 : 0 < l ^ 2 + 9 * ν ^ 2 := by nlinarith [sq_nonneg l, mul_pos hν hν]
  have hK := sr_thirdK (a := a) (s := s) (b := b) (ρ := ρ) (l := l) hν
  have hKe : thirdK (coreData (2 * ν) !![l] (srA a ρ) (srB s b ρ)) =
      s ^ 3 * (7 * s * (l ^ 2 + 9 * ν ^ 2) - 24 * b * ρ * ν ^ 2) /
        (16 * ν ^ 2 * (l ^ 2 + 9 * ν ^ 2)) := by
    rw [hK, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination ((16 * ν ^ 2 * (l ^ 2 + (9 * ν ^ 2)) * ((15 * a ^ 2 * l ^ 6) + (165 * a ^ 2 *
        l ^ 4 * ν ^ 2) + (285 * a ^ 2 * l ^ 2 * ν ^ 4) + (135 * a ^ 2 * ν ^ 6) - (768 * b ^ 2 *
        l ^ 4 * ν ^ 2 * ρ ^ 2) - (6656 * b ^ 2 * l ^ 2 * ν ^ 4 * ρ ^ 2) + (2304 * b ^ 2 * ν ^ 6 *
        ρ ^ 2) - (1152 * b * l ^ 4 * ν ^ 2 * ρ * s) - (7424 * b * l ^ 2 * ν ^ 4 * ρ * s) + (1920 *
        b * ν ^ 6 * ρ * s) + (48 * l ^ 6 * s ^ 2) + (528 * l ^ 4 * ν ^ 2 * s ^ 2) + (912 * l ^ 2 *
        ν ^ 4 * s ^ 2) + (432 * ν ^ 6 * s ^ 2)))) * h1
  have ha1 := sr_a1 (a := a) (s := s) (b := b) (ρ := ρ) (l := l) hν
  have hb1 := sr_b1 (a := a) (s := s) (b := b) (ρ := ρ) (l := l) hν
  have hm := sr_secondM (a := a) (s := s) (b := b) (ρ := ρ) (l := l) hν
  have h := core_third_order (by linarith : (0 : ℝ) < 2 * ν) !![l] (srA a ρ) (srB s b ρ)
    (rho_one hν hl) (by rw [ha1]; simp; linarith)
    (by rw [ha1, hb1]; apply norm_eq_of_sq; simp; nlinarith)
    (by rw [hm, div_eq_zero_iff]; left; linear_combination (b * l * ρ) * h1)
  refine ⟨hKe, fun hp => h.1 ?_, fun hn => h.2 ?_⟩
  · rw [hKe]
    have : 0 < 7 * s * (l ^ 2 + 9 * ν ^ 2) - 24 * b * ρ * ν ^ 2 := by linarith
    positivity
  · rw [hKe]
    have : 7 * s * (l ^ 2 + 9 * ν ^ 2) - 24 * b * ρ * ν ^ 2 < 0 := by linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) this) (by positivity)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- The third-order quantity of the core `cvA a c`, `cvB x y b0 b1 g e` (`cv_thirdK`). -/
def cvK (a c x y b0 b1 g e l ν : ℝ) : ℝ := (((15 * a ^ 4 * l ^ 6) + (165 * a ^ 4 * l ^ 4 * ν ^ 2) +
    (285 * a ^ 4 * l ^ 2 * ν ^ 4) + (135 * a ^ 4 * ν ^ 6) + (320 * a ^ 2 * b0 * g * l ^ 4 * ν ^ 2) +
    (2688 * a ^ 2 * b0 * g * l ^ 2 * ν ^ 4) - (1728 * a ^ 2 * b0 * g * ν ^ 6) - (192 * a ^ 2 * b1 *
    g * l ^ 5 * ν) - (2432 * a ^ 2 * b1 * g * l ^ 3 * ν ^ 3) - (6336 * a ^ 2 * b1 * g * l * ν ^ 5) -
    (256 * a ^ 2 * c ^ 2 * g ^ 2 * l ^ 4 * ν ^ 2) - (2560 * a ^ 2 * c ^ 2 * g ^ 2 * l ^ 2 * ν ^ 4) -
    (2304 * a ^ 2 * c ^ 2 * g ^ 2 * ν ^ 6) - (512 * a ^ 2 * c * e * g * l ^ 4 * ν ^ 2) - (4096 *
    a ^ 2 * c * e * g * l ^ 2 * ν ^ 4) + (4608 * a ^ 2 * c * e * g * ν ^ 6) + (256 * a ^ 2 * c * g *
    l ^ 4 * ν ^ 2 * x) + (256 * a ^ 2 * c * g * l ^ 4 * ν ^ 2 * y) + (1024 * a ^ 2 * c * g * l ^ 2 *
    ν ^ 4 * x) + (1024 * a ^ 2 * c * g * l ^ 2 * ν ^ 4 * y) + (768 * a ^ 2 * c * g * ν ^ 6 * x) +
    (768 * a ^ 2 * c * g * ν ^ 6 * y) - (48 * a ^ 2 * l ^ 6 * x ^ 2) + (96 * a ^ 2 * l ^ 6 * x *
    y) - (48 * a ^ 2 * l ^ 6 * y ^ 2) - (528 * a ^ 2 * l ^ 4 * ν ^ 2 * x ^ 2) + (1056 * a ^ 2 *
    l ^ 4 * ν ^ 2 * x * y) - (528 * a ^ 2 * l ^ 4 * ν ^ 2 * y ^ 2) - (912 * a ^ 2 * l ^ 2 * ν ^ 4 *
    x ^ 2) + (1824 * a ^ 2 * l ^ 2 * ν ^ 4 * x * y) - (912 * a ^ 2 * l ^ 2 * ν ^ 4 * y ^ 2) - (432 *
    a ^ 2 * ν ^ 6 * x ^ 2) + (864 * a ^ 2 * ν ^ 6 * x * y) - (432 * a ^ 2 * ν ^ 6 * y ^ 2) + (1024 *
    b0 ^ 2 * g ^ 2 * l ^ 4 * ν ^ 2) + (10240 * b0 ^ 2 * g ^ 2 * l ^ 2 * ν ^ 4) + (9216 * b0 ^ 2 *
    g ^ 2 * ν ^ 6) + (2048 * b0 * e * g * l ^ 4 * ν ^ 2 * x) + (2048 * b0 * e * g * l ^ 4 * ν ^ 2 *
    y) + (16384 * b0 * e * g * l ^ 2 * ν ^ 4 * x) + (16384 * b0 * e * g * l ^ 2 * ν ^ 4 * y) -
    (18432 * b0 * e * g * ν ^ 6 * x) - (18432 * b0 * e * g * ν ^ 6 * y) - (1536 * b0 * g * l ^ 4 *
    ν ^ 2 * x ^ 2) - (3072 * b0 * g * l ^ 4 * ν ^ 2 * x * y) + (512 * b0 * g * l ^ 4 * ν ^ 2 *
    y ^ 2) - (13312 * b0 * g * l ^ 2 * ν ^ 4 * x ^ 2) - (26624 * b0 * g * l ^ 2 * ν ^ 4 * x * y) +
    (7168 * b0 * g * l ^ 2 * ν ^ 4 * y ^ 2) + (4608 * b0 * g * ν ^ 6 * x ^ 2) + (9216 * b0 * g *
    ν ^ 6 * x * y) + (23040 * b0 * g * ν ^ 6 * y ^ 2) + (1024 * b1 ^ 2 * g ^ 2 * l ^ 4 * ν ^ 2) +
    (10240 * b1 ^ 2 * g ^ 2 * l ^ 2 * ν ^ 4) + (9216 * b1 ^ 2 * g ^ 2 * ν ^ 6) - (4096 * b1 * e *
    g * l ^ 3 * ν ^ 3 * x) - (4096 * b1 * e * g * l ^ 3 * ν ^ 3 * y) - (36864 * b1 * e * g * l *
    ν ^ 5 * x) - (36864 * b1 * e * g * l * ν ^ 5 * y) + (512 * b1 * g * l ^ 5 * ν * x ^ 2) - (1024 *
    b1 * g * l ^ 5 * ν * x * y) + (512 * b1 * g * l ^ 5 * ν * y ^ 2) + (7168 * b1 * g * l ^ 3 *
    ν ^ 3 * x ^ 2) - (6144 * b1 * g * l ^ 3 * ν ^ 3 * x * y) + (7168 * b1 * g * l ^ 3 * ν ^ 3 *
    y ^ 2) + (23040 * b1 * g * l * ν ^ 5 * x ^ 2) + (27648 * b1 * g * l * ν ^ 5 * x * y) + (23040 *
    b1 * g * l * ν ^ 5 * y ^ 2) + (64 * l ^ 6 * x ^ 4) - (256 * l ^ 6 * x ^ 3 * y) + (384 * l ^ 6 *
    x ^ 2 * y ^ 2) - (256 * l ^ 6 * x * y ^ 3) + (64 * l ^ 6 * y ^ 4) + (704 * l ^ 4 * ν ^ 2 *
    x ^ 4) - (2816 * l ^ 4 * ν ^ 2 * x ^ 3 * y) + (4224 * l ^ 4 * ν ^ 2 * x ^ 2 * y ^ 2) - (2816 *
    l ^ 4 * ν ^ 2 * x * y ^ 3) + (704 * l ^ 4 * ν ^ 2 * y ^ 4) + (1216 * l ^ 2 * ν ^ 4 * x ^ 4) -
    (4864 * l ^ 2 * ν ^ 4 * x ^ 3 * y) + (7296 * l ^ 2 * ν ^ 4 * x ^ 2 * y ^ 2) - (4864 * l ^ 2 *
    ν ^ 4 * x * y ^ 3) + (1216 * l ^ 2 * ν ^ 4 * y ^ 4) + (576 * ν ^ 6 * x ^ 4) - (2304 * ν ^ 6 *
    x ^ 3 * y) + (3456 * ν ^ 6 * x ^ 2 * y ^ 2) - (2304 * ν ^ 6 * x * y ^ 3) + (576 * ν ^ 6 *
    y ^ 4))) / ((4096 * ν ^ 2 * (l ^ 2 + ν ^ 2) ^ 2 * (l ^ 2 + (9 * ν ^ 2))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **The core pumped through the pair with a modulated coupling into it, at third order.** For
the core `cvA a c` (pump `[[0, 0], [a, 0]]`, modulated coupling `(0, ac)ᵀ` from the stable mode into
the pair), `cvB x y b0 b1 g e` (critical block `[[x, 0], [0, y]]`, `β = (b₀, b₁)ᵀ`, `γ = (g, 0)`,
`B₂₂ = e`), one real stable mode `l < 0`, `ν > 0`, on the first-order boundary
`a² = 4(x + y)²`, `x + y < 0`, where the second-order quantity vanishes,
`g(4(x + y)(b₀l − b₁ν) − a²cl) = 0`: `cvK > 0` gives every Floquet multiplier inside the unit circle
and `cvK < 0` Floquet instability, for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem cv_third_order (hν : 0 < ν) (hl : l < 0) (hxy : x + y < 0)
    (h1 : a ^ 2 = 4 * (x + y) ^ 2)
    (h2 : g * (4 * (x + y) * (b0 * l - b1 * ν) - a ^ 2 * c * l) = 0) :
    thirdK (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)) = cvK a c x y b0 b1 g e l ν ∧
      (0 < cvK a c x y b0 b1 g e l ν →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 ⊕ Fin 1 → ℂ), v ≠ 0 →
          (Periodic.monodromy (BlockAveraging.fullN 0 0 (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)
              0 ε) (2 * Real.pi / (2 * ν)) 0).map (algebraMap ℝ ℂ) *ᵥ v =
              μ • v → ‖μ‖ < 1) ∧
      (cvK a c x y b0 b1 g e l ν < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable (BlockAveraging.fullN 0 0 (2 * ν) !![l] (cvA
            a c) (cvB x y b0 b1 g e) 0 ε) (2 * Real.pi / (2 * ν))) := by
  have hK := cv_thirdK (a := a) (c := c) (x := x) (y := y) (b0 := b0) (b1 := b1) (g := g) (e := e)
    (l := l) hν
  have ha1 := cv_a1 (a := a) (c := c) (x := x) (y := y) (b0 := b0) (b1 := b1) (g := g) (e := e)
    (l := l) hν
  have hb1 := cv_b1 (a := a) (c := c) (x := x) (y := y) (b0 := b0) (b1 := b1) (g := g) (e := e)
    (l := l) hν
  have hm := cv_secondM (a := a) (c := c) (x := x) (y := y) (b0 := b0) (b1 := b1) (g := g) (e := e)
    (l := l) hν
  have h := core_third_order (by linarith : (0 : ℝ) < 2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)
    (rho_one hν hl) (by rw [ha1]; simp; linarith)
    (by rw [ha1, hb1]; apply norm_eq_of_sq; simp; nlinarith)
    (by rw [hm, div_eq_zero_iff]; left; linear_combination (-1 : ℝ) * h2)
  have hK' : thirdK (coreData (2 * ν) !![l] (cvA a c) (cvB x y b0 b1 g e)) =
      cvK a c x y b0 b1 g e l ν := by
    rw [cvK]; exact hK
  exact ⟨hK', fun hp => h.1 (by rw [hK']; exact hp), fun hn => h.2 (by rw [hK']; exact hn)⟩

end Verdicts

end powerlib.ParametricResonance.ThreeStateThirdOrder
