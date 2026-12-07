import theorem.ParametricResonance.CombinationTongue
import theorem.PH.PositiveReal

/-! # Krein quantity and the Krein selection rule for combination resonance

For a Hamiltonian state matrix `A₀ = J H` and a Hamiltonian modulation `A₁ = J P̂` with complex
symmetric `P̂`, the combination products `K⁺_lm`, `K⁻_lm` of two modes are fixed by the Krein
quantities `s_l`, `s_m`: both are real, with opposite signs, and the Krein signs decide which of
the sum and the difference resonance can destabilize the slow flow.

Scope.
* Any finite index type `ι`; a complex structure matrix `J : Matrix ι ι ℂ` with `Jᴴ = −J` and
  `J² = −1`, and `J` real (`J.map conj = J`) where the difference type uses it; (H1) is stated
  over any commutative ring (`hamiltonian_iff`). The source's `J = [[0, I], [−I, 0]]` is
  `−Matrix.J` (`theorem/ParametricResonance/NetworkOscillator.lean`).
* Krein quantity `kreinQ J r = Re(−j rᴴ J r)` (real: `kreinQ_spec`) and the row
  `kreinLeft J r = rᴴ J/(j s)` (`0` when `s = 0`); the coefficients `g_lm`, `h_lm`, `h̃_ml` and
  `K±_lm` are those of `theorem/ParametricResonance/Combination.lean` (`Element.pump`,
  `Element.pumpBar`, `Combination.sumK`, `Combination.diffK`) with the rows `u = kreinLeft J r`.
* (H3): an eigenvalue `jΩ` with `Ω` real (`(J H) r = jΩ r`). Instability statements are the
  undamped slow flow of `theorem/ParametricResonance/CombinationTongue.lean` (b); the averaging
  that produces the slow flow is not formalized here.
* Remark item 1: the Jacobian `A(q) = J S(q)` of a Hamiltonian field, parameters `q` in any real
  normed space, modulation `Element.modulation`.

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05) §1.3 (H1)–(H4),
§5 Lemma `lem:krein`, Proposition `prop:krein` ((G13)), its corollary and Remark items 1–2, with
the proofs of Appendix A; §7 Proposition `prop:pbh` read with (G13); Appendix B (table
`tab:checks`). It restates Chikmagalur & Bamieh, arXiv:2406.11117v1, §I-A (the generator is a
Hamiltonian matrix) and Appendix A (stability of the difference resonance, the
Krein–Gel'fand–Lidskii remark), §III-C and Appendix D (Lemma 1, eqs. (85)–(87)) for the PBH
reading.

Results.
* (H1): `hamiltonian_iff` — `A = J H` with `Hᵀ = H` iff `Aᵀ J + J A = 0` (`Jᵀ = −J`, `J² = −1`).
* Lemma `lem:krein`: `kreinQ_spec` (`rᴴ J r = j s`, `s` real, for `Jᴴ = −J`); `vecMul_kreinLeft`
  (`lᴴ = rᴴ J/(j s)` is a left eigenvector of `J H` for `jΩ`, `Hᴴ = H`); `kreinLeft_dotProduct`
  (`lᴴ r = 1` for `s ≠ 0`); `star_dotProduct_mulVec_eq` (`rᴴ H r = Ω s`); `kreinQ_pos`
  (`H ≻ 0`, `Ω > 0` ⇒ `s > 0`).
* Proposition `prop:krein` (G13): `pumpBar_kreinLeft` (`lᴴ (J P) v = −(rᴴ P v)/(j s)`, any `P`:
  `g_lm = −r_lᴴ P̂ r̄_m/(j s_l)`, `h_lm = −r_lᴴ P̂ r_m/(j s_l)`); `sumK_kreinLeft`
  (`K⁺_lm = |r_lᵀ P̄̂ r_m|²/(s_l s_m)`); `diffK_kreinLeft` (`K⁻_lm = −|r_lᴴ P̂ r_m|²/(s_l s_m)`);
  `arg_sumK_diffK` (both real, `K⁺ K⁻ ≤ 0`; `arg K⁺ = 0`, `arg K⁻ = π` for `s_l s_m > 0`, the
  reverse for `s_l s_m < 0`); `selection_same_sign`, `selection_opposite_sign` (through
  `CombinationTongue` (b): for equal Krein signs the sum-type slow flow is unstable iff
  `|Δ| < |ε| √K⁺` while every difference-type root has `Re μ = 0`; for opposite signs the
  reverse). The corollary for the paper (`s_m = 2Ω_m > 0`) is in `NetworkOscillator.lean`.
* PBH reading under (H1)–(H3): `norm_pump_kreinLeft` — `|g_lm| |s_l| = |g_ml| |s_m| =
  |r_lᵀ P̄̂ r_m|`, so `g_lm = 0 ↔ g_ml = 0` (`Combination.sumK_eq_zero_iff` then has one condition).
* Remark item 1: `modulation_hamiltonian` — `A(q) = J S(q)` with `S(q)` symmetric gives
  `A₁ = J P̂` with `P̂` complex symmetric, whatever the phases of the forced response.
* Appendix B exact checks: "相位差两边调制（`P̂` 复对称）`arg K⁺ = 0°`, `arg K⁻ = 180°`" and
  "随机 6 维哈密顿系统, `P̂` 复对称: 所有对 `arg K⁺ = 0`, `arg K⁻ = 180°`" are `arg_sumK_diffK`
  (`s_l s_m > 0`); "`H` 不定: 异号对 `K⁺ < 0`, `K⁻ > 0`; 同号对 `K⁺ > 0`, `K⁻ < 0`" are
  `sumK_kreinLeft`, `diffK_kreinLeft` and `arg_sumK_diffK`; the non-symmetric case is
  `NetworkOscillator.counterexample`. The quoted errors (`10⁻¹³`) and angles are numerical
  evidence.

Corrections.
* None: (G13) and Lemma `lem:krein` hold as stated; the signs and conjugations were checked
  (`K⁺ = |r_lᵀ P̄̂ r_m|²/(s_l s_m)`, `K⁻ = −|r_lᴴ P̂ r_m|²/(s_l s_m)`). Precision added: (i) the
  normalization `lᴴ r = 1` needs `s ≠ 0`, implicit in the source and automatic for `H ≻ 0`;
  (ii) (G13) is an identity of the rows `lᴴ = rᴴ J/(j s)` for any vectors `r_l`, `r_m`: it needs
  only `J² = −1` and `P̂ᵀ = P̂` for `K⁺`, and in addition `J` real for `K⁻`; (H1) and (H3) only
  make these rows the normalized left eigenvectors; (iii) "real with opposite signs" means
  `K⁺ K⁻ ≤ 0`: one of them may vanish (then its `arg` carries no information); (iv) "can / cannot
  destabilize" is the first-order statement of `CombinationTongue` (b); at Floquet level,
  "cannot destabilize" (equal signs, undamped) is `KreinStrongStability.krein_strong_stable`
  (two colliding modes) and `KreinGroups.krein_strong_stable_modes` (any number of modes), and
  "can" is `CombinationAveraging.krein_sum_unstable` and `CombinationDetuned.paper_thm1_unstable`.
  Outside the sum tongue the opposite-sign pair stays strongly stable
  (`KreinGroups.paper_thm1_stable`).

Family and connection conclusions.
* No model family and no connection: linear algebra of Hamiltonian matrices (foundation). The
  paper's embedding and its corollaries are in `theorem/ParametricResonance/NetworkOscillator.lean`.
-/

noncomputable section
namespace powerlib.ParametricResonance.Krein

open Matrix Complex ComplexConjugate
open Combination (sumK diffK charFun conj_pump pump_star)
open Element (pump pumpBar)

variable {ι : Type*} [Fintype ι]

/-! ## (H1): Hamiltonian state matrices -/

/-- (H1): `A = J H` with `Hᵀ = H` iff `Aᵀ J + J A = 0`, for any `J` with `Jᵀ = −J`, `J² = −1`
(over any commutative ring). -/
@[tmio T, powerlib_foundation] theorem hamiltonian_iff {R : Type*} [CommRing R] [DecidableEq ι]
    {J : Matrix ι ι R} (hJt : Jᵀ = -J) (hJJ : J * J = -1) (A : Matrix ι ι R) :
    (∃ H : Matrix ι ι R, Hᵀ = H ∧ A = J * H) ↔ Aᵀ * J + J * A = 0 := by
  constructor
  · rintro ⟨H, hH, rfl⟩
    rw [transpose_mul, hH, hJt, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, hJJ,
      ← Matrix.mul_assoc, hJJ]
    simp
  · intro h
    refine ⟨-(J * A), ?_, ?_⟩
    · rw [transpose_neg, transpose_mul, hJt, Matrix.mul_neg, neg_neg]
      exact eq_neg_of_add_eq_zero_left h
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc, hJJ]
      simp

/-! ## The Krein quantity (Lemma `lem:krein`) -/

/-- Krein quantity `s = −j rᴴ J r`, taken as a real number (its imaginary part vanishes for a
skew-Hermitian `J`, `kreinQ_spec`). -/
def kreinQ (J : Matrix ι ι ℂ) (r : ι → ℂ) : ℝ :=
  (-I * (star r ⬝ᵥ (J *ᵥ r))).re

/-- The row `lᴴ = rᴴ J/(j s)` with the Krein quantity `s` (`0` if `s = 0`). -/
def kreinLeft (J : Matrix ι ι ℂ) (r : ι → ℂ) : ι → ℂ :=
  (I * kreinQ J r)⁻¹ • vecMul (star r) J

/-- Lemma `lem:krein`, `s` is real: for `Jᴴ = −J`, `rᴴ J r = j s` with `s = kreinQ J r ∈ ℝ`. -/
@[tmio T, powerlib_foundation] theorem kreinQ_spec {J : Matrix ι ι ℂ} (hJ : Jᴴ = -J)
    (r : ι → ℂ) : star r ⬝ᵥ (J *ᵥ r) = I * kreinQ J r := by
  have hz : star (star r ⬝ᵥ (J *ᵥ r)) = -(star r ⬝ᵥ (J *ᵥ r)) := by
    rw [← PH.phCx_conjTranspose_form, hJ, neg_mulVec, dotProduct_neg]
  have hre : (star r ⬝ᵥ (J *ᵥ r)).re = 0 := by
    have := congrArg re hz
    rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
    linarith
  apply Complex.ext <;> simp [kreinQ, hre]

/-- `H r = −j Ω J r` for an eigenvector `J H r = jΩ r` and `J² = −1`. -/
@[tmio T, powerlib_foundation] private theorem mulVec_eq_of_eig {J H : Matrix ι ι ℂ}
    [DecidableEq ι] (hJJ : J * J = -1) {r : ι → ℂ} {Ω : ℝ}
    (hr : (J * H) *ᵥ r = ((Ω : ℂ) * I) • r) : H *ᵥ r = -(((Ω : ℂ) * I) • (J *ᵥ r)) := by
  have h := congrArg (fun x => J *ᵥ x) hr
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, hJJ, mulVec_smul, Matrix.neg_mul,
    Matrix.one_mul, neg_mulVec] at h
  rw [← h, neg_neg]

/-- Lemma `lem:krein`, left eigenvector: for `A₀ = J H` (`Jᴴ = −J`, `J² = −1`, `Hᴴ = H`) and
`A₀ r = jΩ r`, the row `lᴴ = rᴴ J/(j s)` satisfies `lᴴ A₀ = jΩ lᴴ`. -/
@[tmio T, powerlib_foundation] theorem vecMul_kreinLeft [DecidableEq ι] {J H : Matrix ι ι ℂ}
    (hJ : Jᴴ = -J) (hJJ : J * J = -1) (hH : Hᴴ = H) {r : ι → ℂ} {Ω : ℝ}
    (hr : (J * H) *ᵥ r = ((Ω : ℂ) * I) • r) :
    kreinLeft J r ᵥ* (J * H) = ((Ω : ℂ) * I) • kreinLeft J r := by
  have hrow : star r ᵥ* H = -(((Ω : ℂ) * I) • (star r ᵥ* J)) := by
    have h := congrArg star (mulVec_eq_of_eig hJJ hr)
    rw [star_mulVec, hH, star_neg, star_smul, star_mulVec, hJ] at h
    have hc : star ((Ω : ℂ) * I) = -((Ω : ℂ) * I) := by simp
    rw [h, vecMul_neg, smul_neg, neg_neg, hc, neg_smul]
  rw [kreinLeft, smul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc, hJJ, Matrix.neg_mul,
    Matrix.one_mul, vecMul_neg, hrow, neg_neg, smul_comm]

/-- Lemma `lem:krein`, normalization: `lᴴ r = 1` when `s ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem kreinLeft_dotProduct {J : Matrix ι ι ℂ} (hJ : Jᴴ = -J)
    {r : ι → ℂ} (hs : kreinQ J r ≠ 0) : kreinLeft J r ⬝ᵥ r = 1 := by
  rw [kreinLeft, smul_dotProduct, ← dotProduct_mulVec, kreinQ_spec hJ, smul_eq_mul]
  exact inv_mul_cancel₀ (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hs))

/-- Lemma `lem:krein`: `rᴴ H r = Ω s` for `J H r = jΩ r`. -/
@[tmio T, powerlib_foundation] theorem star_dotProduct_mulVec_eq [DecidableEq ι]
    {J H : Matrix ι ι ℂ} (hJ : Jᴴ = -J) (hJJ : J * J = -1) {r : ι → ℂ} {Ω : ℝ}
    (hr : (J * H) *ᵥ r = ((Ω : ℂ) * I) • r) : star r ⬝ᵥ (H *ᵥ r) = Ω * kreinQ J r := by
  rw [mulVec_eq_of_eig hJJ hr, dotProduct_neg, dotProduct_smul, kreinQ_spec hJ, smul_eq_mul]
  linear_combination (-(Ω : ℂ) * kreinQ J r) * I_sq

open scoped ComplexOrder in
/-- Lemma `lem:krein`: `H ≻ 0` and `Ω > 0` give `s = rᴴ H r/Ω > 0`. -/
@[tmio T, powerlib_foundation] theorem kreinQ_pos [DecidableEq ι] {J H : Matrix ι ι ℂ}
    (hJ : Jᴴ = -J) (hJJ : J * J = -1) (hH : H.PosDef) {r : ι → ℂ} (hr0 : r ≠ 0) {Ω : ℝ}
    (hΩ : 0 < Ω) (hr : (J * H) *ᵥ r = ((Ω : ℂ) * I) • r) : 0 < kreinQ J r := by
  have hpos := hH.dotProduct_mulVec_pos hr0
  rw [star_dotProduct_mulVec_eq hJ hJJ hr, ← ofReal_mul, zero_lt_real] at hpos
  exact pos_of_mul_pos_right hpos hΩ.le

/-! ## The selection rule (Proposition `prop:krein`) -/

/-- `lᴴ (J P) v = −(rᴴ P v)/(j s)` (`J² = −1`, any `P`): the coefficients `g_lm`, `h_lm` of a
modulation `A₁ = J P`. -/
@[tmio T, powerlib_foundation] theorem pumpBar_kreinLeft [DecidableEq ι] {J : Matrix ι ι ℂ}
    (hJJ : J * J = -1) (P : Matrix ι ι ℂ) (r v : ι → ℂ) :
    pumpBar (J * P) (kreinLeft J r) v = -(I * kreinQ J r)⁻¹ * (star r ⬝ᵥ (P *ᵥ v)) := by
  rw [pumpBar, kreinLeft, smul_dotProduct, ← dotProduct_mulVec, ← mulVec_mulVec,
    mulVec_mulVec _ J J, hJJ, neg_mulVec, Matrix.one_mulVec, dotProduct_neg, smul_eq_mul, mul_neg,
    neg_mul]

omit [Fintype ι] in
/-- Entrywise conjugation is an involution. -/
@[tmio T, powerlib_foundation] private theorem map_conj_map_conj (P : Matrix ι ι ℂ) :
    (P.map conj).map conj = P := by
  ext i j
  simp

/-- `rᴴ P r̄' = conj(rᵀ P̄ r')` (any `P`). -/
@[tmio T, powerlib_foundation] private theorem star_dotProduct_mulVec_star (P : Matrix ι ι ℂ)
    (r r' : ι → ℂ) : star r ⬝ᵥ (P *ᵥ star r') = conj (r ⬝ᵥ (P.map conj *ᵥ r')) := by
  rw [show r ⬝ᵥ (P.map conj *ᵥ r') = pumpBar (P.map conj) r r' from rfl, ← pump_star, conj_pump,
    map_conj_map_conj]
  rfl

/-- Proposition `prop:krein`, sum type: for `A₁ = J P̂` (`J² = −1`) with `P̂ᵀ = P̂` complex
symmetric, `K⁺_lm = |r_lᵀ P̄̂ r_m|²/(s_l s_m)`, a real number with the sign of `s_l s_m`. -/
@[tmio T, powerlib_foundation] theorem sumK_kreinLeft [DecidableEq ι] {J P : Matrix ι ι ℂ}
    (hJJ : J * J = -1) (hP : Pᵀ = P) (rl rm : ι → ℂ) :
    sumK (J * P) (kreinLeft J rl) rl (kreinLeft J rm) rm =
      ((‖rl ⬝ᵥ (P.map conj *ᵥ rm)‖ ^ 2 / (kreinQ J rl * kreinQ J rm) : ℝ) : ℂ) := by
  set x := rl ⬝ᵥ (P.map conj *ᵥ rm)
  have hg : ∀ r r', pump (J * P) (kreinLeft J r) r' =
      -(I * kreinQ J r)⁻¹ * (star r ⬝ᵥ (P *ᵥ star r')) := fun r r' =>
    pumpBar_kreinLeft hJJ P r (star r')
  have hx : star rl ⬝ᵥ (P *ᵥ star rm) = conj x := star_dotProduct_mulVec_star P rl rm
  have hx' : star rm ⬝ᵥ (P *ᵥ star rl) = conj x := by
    rw [← dotProduct_transpose_mulVec, hP, hx]
  rw [sumK, hg, hg, hx, hx', map_mul, map_neg, map_inv₀, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_conj]
  have hc : -(I * (kreinQ J rl : ℂ))⁻¹ * -(-I * (kreinQ J rm : ℂ))⁻¹ =
      ((kreinQ J rl : ℂ) * kreinQ J rm)⁻¹ := by
    rw [neg_mul_neg, ← mul_inv]
    congr 1
    linear_combination (-(kreinQ J rl : ℂ) * kreinQ J rm) * I_sq
  calc _ = (-(I * (kreinQ J rl : ℂ))⁻¹ * -(-I * (kreinQ J rm : ℂ))⁻¹) * (x * conj x) := by ring
    _ = _ := by rw [hc, Complex.mul_conj']; push_cast; ring

/-- Proposition `prop:krein`, difference type: for `A₁ = J P̂` (`J² = −1`, `J` real) with
`P̂ᵀ = P̂`, `K⁻_lm = −|r_lᴴ P̂ r_m|²/(s_l s_m)`, real with the sign of `−s_l s_m`. -/
@[tmio T, powerlib_foundation] theorem diffK_kreinLeft [DecidableEq ι] {J P : Matrix ι ι ℂ}
    (hJJ : J * J = -1) (hJr : J.map conj = J) (hP : Pᵀ = P) (rl rm : ι → ℂ) :
    diffK (J * P) (kreinLeft J rl) rl (kreinLeft J rm) rm =
      ((-(‖star rl ⬝ᵥ (P *ᵥ rm)‖ ^ 2) / (kreinQ J rl * kreinQ J rm) : ℝ) : ℂ) := by
  set y := star rl ⬝ᵥ (P *ᵥ rm)
  have hPc : (P.map conj)ᵀ = P.map conj := by rw [← transpose_map, hP]
  have hy : star rm ⬝ᵥ (P.map conj *ᵥ rl) = conj y := by
    have h := star_dotProduct_mulVec_star (P.map conj) (star rl) rm
    rw [star_star, map_conj_map_conj] at h
    rw [← dotProduct_transpose_mulVec, hPc, h]
  rw [diffK, Matrix.map_mul, hJr, pumpBar_kreinLeft hJJ, pumpBar_kreinLeft hJJ, hy]
  have hc : -(I * (kreinQ J rl : ℂ))⁻¹ * -(I * (kreinQ J rm : ℂ))⁻¹ =
      (-((kreinQ J rl : ℂ) * kreinQ J rm))⁻¹ := by
    rw [neg_mul_neg, ← mul_inv]
    congr 1
    linear_combination (kreinQ J rl : ℂ) * kreinQ J rm * I_sq
  calc _ = (-(I * (kreinQ J rl : ℂ))⁻¹ * -(I * (kreinQ J rm : ℂ))⁻¹) * (y * conj y) := by ring
    _ = _ := by rw [hc, Complex.mul_conj', inv_neg]; push_cast; ring

/-- Proposition `prop:krein`, consequence: `K⁺_lm` and `K⁻_lm` are real with opposite signs,
`K⁺ K⁻ ≤ 0`; for Krein signs `s_l s_m > 0`, `arg K⁺ = 0` and `arg K⁻ = π` (unless `K⁻ = 0`); for
`s_l s_m < 0` the reverse. -/
@[tmio T, powerlib_foundation] theorem arg_sumK_diffK [DecidableEq ι] {J P : Matrix ι ι ℂ}
    (hJJ : J * J = -1) (hJr : J.map conj = J) (hP : Pᵀ = P) (rl rm : ι → ℂ) :
    (sumK (J * P) (kreinLeft J rl) rl (kreinLeft J rm) rm *
        diffK (J * P) (kreinLeft J rl) rl (kreinLeft J rm) rm).re ≤ 0 ∧
      (0 < kreinQ J rl * kreinQ J rm →
        arg (sumK (J * P) (kreinLeft J rl) rl (kreinLeft J rm) rm) = 0 ∧
          (diffK (J * P) (kreinLeft J rl) rl (kreinLeft J rm) rm ≠ 0 →
            arg (diffK (J * P) (kreinLeft J rl) rl (kreinLeft J rm) rm) = Real.pi)) ∧
      (kreinQ J rl * kreinQ J rm < 0 →
        arg (diffK (J * P) (kreinLeft J rl) rl (kreinLeft J rm) rm) = 0 ∧
          (sumK (J * P) (kreinLeft J rl) rl (kreinLeft J rm) rm ≠ 0 →
            arg (sumK (J * P) (kreinLeft J rl) rl (kreinLeft J rm) rm) = Real.pi)) := by
  rw [sumK_kreinLeft hJJ hP, diffK_kreinLeft hJJ hJr hP, ← ofReal_mul, ofReal_re]
  set a := ‖rl ⬝ᵥ (P.map conj *ᵥ rm)‖ ^ 2
  set b := ‖star rl ⬝ᵥ (P *ᵥ rm)‖ ^ 2
  set s := kreinQ J rl * kreinQ J rm
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  refine ⟨?_, fun hs => ⟨arg_ofReal_of_nonneg (div_nonneg ha hs.le), fun h => ?_⟩,
    fun hs => ⟨arg_ofReal_of_nonneg (div_nonneg_of_nonpos (by linarith) hs.le), fun h => ?_⟩⟩
  · rw [div_mul_div_comm]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (mul_self_nonneg s)
  · refine arg_ofReal_of_neg (lt_of_le_of_ne
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le) fun h0 => h ?_)
    rw [h0, ofReal_zero]
  · refine arg_ofReal_of_neg (lt_of_le_of_ne
      (div_nonpos_of_nonneg_of_nonpos ha hs.le) fun h0 => h ?_)
    rw [h0, ofReal_zero]

/-- Proposition `prop:krein` read through `CombinationTongue` (b), Krein signs equal
(`s_l s_m > 0`): the undamped sum-type slow flow is unstable iff `|Δ| < |ε| √K⁺` (a tongue,
nonempty iff `r_lᵀ P̄̂ r_m ≠ 0`), while every root of the difference-type slow flow has
`Re μ = 0` for every `ε`, `Δ`. -/
@[tmio T, powerlib_foundation] theorem selection_same_sign [DecidableEq ι] {J P : Matrix ι ι ℂ}
    (hJJ : J * J = -1) (hJr : J.map conj = J) (hP : Pᵀ = P) {rl rm : ι → ℂ}
    (hs : 0 < kreinQ J rl * kreinQ J rm) (Δ ε : ℝ) :
    ((∃ μ, charFun 0 0 Δ (((ε ^ 2 / 4 : ℝ) : ℂ) *
          sumK (J * P) (kreinLeft J rl) rl (kreinLeft J rm) rm) μ = 0 ∧ 0 < μ.re) ↔
        |Δ| < |ε| * √(‖rl ⬝ᵥ (P.map conj *ᵥ rm)‖ ^ 2 / (kreinQ J rl * kreinQ J rm))) ∧
      ∀ μ, charFun 0 0 Δ (((ε ^ 2 / 4 : ℝ) : ℂ) *
          diffK (J * P) (kreinLeft J rl) rl (kreinLeft J rm) rm) μ = 0 → μ.re = 0 := by
  rw [sumK_kreinLeft hJJ hP, diffK_kreinLeft hJJ hJr hP]
  exact ⟨Combination.undamped_unstable_iff_real _ _ _, fun μ h =>
    Combination.undamped_re_eq_zero Δ ε
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hs.le) h⟩

/-- Proposition `prop:krein` read through `CombinationTongue` (b), Krein signs opposite
(`s_l s_m < 0`): every root of the sum-type slow flow has `Re μ = 0`, while the undamped
difference-type slow flow is unstable iff `|Δ| < |ε| √K⁻`. -/
@[tmio T, powerlib_foundation] theorem selection_opposite_sign [DecidableEq ι]
    {J P : Matrix ι ι ℂ} (hJJ : J * J = -1) (hJr : J.map conj = J) (hP : Pᵀ = P)
    {rl rm : ι → ℂ} (hs : kreinQ J rl * kreinQ J rm < 0) (Δ ε : ℝ) :
    (∀ μ, charFun 0 0 Δ (((ε ^ 2 / 4 : ℝ) : ℂ) *
          sumK (J * P) (kreinLeft J rl) rl (kreinLeft J rm) rm) μ = 0 → μ.re = 0) ∧
      ((∃ μ, charFun 0 0 Δ (((ε ^ 2 / 4 : ℝ) : ℂ) *
          diffK (J * P) (kreinLeft J rl) rl (kreinLeft J rm) rm) μ = 0 ∧ 0 < μ.re) ↔
        |Δ| < |ε| * √(-(‖star rl ⬝ᵥ (P *ᵥ rm)‖ ^ 2) / (kreinQ J rl * kreinQ J rm))) := by
  rw [sumK_kreinLeft hJJ hP, diffK_kreinLeft hJJ hJr hP]
  exact ⟨fun μ h => Combination.undamped_re_eq_zero Δ ε
      (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hs.le) h,
    Combination.undamped_unstable_iff_real _ _ _⟩

/-- PBH reading under (H1)–(H3) (`prop:pbh` with (G13)): `|g_lm| |s_l| = |g_ml| |s_m| =
|r_lᵀ P̄̂ r_m|`, so `g_lm = 0 ↔ g_ml = 0`: the two directions of `K⁺_lm = 0` are one condition. -/
@[tmio T, powerlib_foundation] theorem norm_pump_kreinLeft [DecidableEq ι] {J P : Matrix ι ι ℂ}
    (hJJ : J * J = -1) (hP : Pᵀ = P) {rl rm : ι → ℂ} (hl : kreinQ J rl ≠ 0)
    (hm : kreinQ J rm ≠ 0) :
    ‖pump (J * P) (kreinLeft J rl) rm‖ * |kreinQ J rl| = ‖rl ⬝ᵥ (P.map conj *ᵥ rm)‖ ∧
      ‖pump (J * P) (kreinLeft J rm) rl‖ * |kreinQ J rm| = ‖rl ⬝ᵥ (P.map conj *ᵥ rm)‖ ∧
      (pump (J * P) (kreinLeft J rl) rm = 0 ↔ pump (J * P) (kreinLeft J rm) rl = 0) := by
  have key : ∀ r r', kreinQ J r ≠ 0 →
      ‖pump (J * P) (kreinLeft J r) r'‖ * |kreinQ J r| = ‖r ⬝ᵥ (P.map conj *ᵥ r')‖ := by
    intro r r' hr
    rw [show pump (J * P) (kreinLeft J r) r' = pumpBar (J * P) (kreinLeft J r) (star r') from rfl,
      pumpBar_kreinLeft hJJ, star_dotProduct_mulVec_star, norm_mul, norm_neg, norm_inv, norm_mul,
      norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, mul_comm,
      ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hr), one_mul]
  have hsym : rm ⬝ᵥ (P.map conj *ᵥ rl) = rl ⬝ᵥ (P.map conj *ᵥ rm) := by
    rw [← dotProduct_transpose_mulVec, ← transpose_map, hP]
  have h1 := key rl rm hl
  have h2 := key rm rl hm
  rw [hsym] at h2
  refine ⟨h1, h2, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [h, norm_zero, zero_mul, ← h2] at h1
    exact norm_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_right (abs_ne_zero.mpr hm))
  · rw [h, norm_zero, zero_mul, ← h1] at h2
    exact norm_eq_zero.mp ((mul_eq_zero.mp h2.symm).resolve_right (abs_ne_zero.mpr hl))

/-! ## Remark: endogenous modulation of a Hamiltonian system -/

/-- Remark of §5, item 1: if the Jacobian has the Hamiltonian form `A(q) = J S(q)` at every point
`q` (`J` constant, `S(q)` symmetric, e.g. `S = ∇²𝓗` for `f = J ∇𝓗`), its first-order modulation
along any complex direction `(d_r, d_i)` (`Element.modulation`, `A₁ = DA[d_r] + j DA[d_i]`) is
`A₁ = J P̂` with `P̂ = modulation S` complex symmetric: the phases of the forced response keep the
hypothesis of `sumK_kreinLeft`, `diffK_kreinLeft`. -/
@[tmio T, powerlib_foundation] theorem modulation_hamiltonian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : Matrix ι ι ℝ) {S : E → Matrix ι ι ℝ} {p : E}
    (hS : ∀ a b, DifferentiableAt ℝ (fun q => S q a b) p) (hsym : ∀ q, (S q)ᵀ = S q)
    (dr di : E) :
    Element.modulation (fun q => J * S q) p dr di =
        Linear.complexify J * Element.modulation S p dr di ∧
      (Element.modulation S p dr di)ᵀ = Element.modulation S p dr di := by
  refine ⟨?_, ?_⟩
  · ext a b
    have hfd : fderiv ℝ (fun q => (J * S q) a b) p =
        ∑ c, J a c • fderiv ℝ (fun q => S q c b) p := by
      simp only [Matrix.mul_apply]
      rw [fderiv_fun_sum fun c _ => (hS c b).const_mul (J a c)]
      exact Finset.sum_congr rfl fun c _ => fderiv_const_mul (hS c b) (J a c)
    change (fderiv ℝ (fun q => (J * S q) a b) p dr : ℂ) +
        I * (fderiv ℝ (fun q => (J * S q) a b) p di : ℂ) = _
    rw [hfd, Matrix.mul_apply]
    simp only [Element.modulation, _root_.sum_apply, _root_.smul_apply,
      smul_eq_mul, Linear.complexify, Matrix.map_apply, Complex.coe_algebraMap, ofReal_sum,
      ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  · ext a b
    have h : (fun q => S q b a) = fun q => S q a b := funext fun q => by
      rw [← transpose_apply (S q), hsym]
    simp only [transpose_apply, Element.modulation, h]

end powerlib.ParametricResonance.Krein
