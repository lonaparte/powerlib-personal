import theorem.ParametricResonance.KreinGroups
import theorem.ParametricResonance.ModeCluster
import theorem.Periodic.LTI

/-! # Cases that averaging does not decide: double roots of the slow flow

First-order averaging decides Floquet stability when the slow-flow block of each class of equal
multipliers is Hurwitz, has an eigenvalue with positive real part, or (Hamiltonian case) has
simple imaginary eigenvalues (`KreinGroups`, `KreinGroupsDamped`). Left open are a repeated
imaginary eigenvalue of an undamped block, the tongue boundary `|a| = a_lm`, and (second order) a
double root of `εS₁ + ε²S₂`. This file shows that the averaged data does not decide them: two
Hamiltonian systems with the same `A₀` and the same averaged slow flow, one Floquet stable and one
Floquet unstable for every `ε > 0`. It then shows that the paper's tongue boundaries have this
structure.

Model boundary.
* Counterexample (`undecided`): `twoScaleSys k b c ε = ε^{k+1}F_b + ε^{k+2}R_c` on
  `ℝ^{Fin 1 ⊕ Fin 1}`, `F_b = [[0, b], [0, 0]]`, `b ≥ 0`, `R_c = [[0, 1], [−c, 0]]`, constant in
  `t` (periodic for every period `T`), Hamiltonian for `−J (Fin 1) ℝ` as in
  `KreinGroups.network_hamiltonian`. Stable means: every multiplier has modulus one and the
  powers of the monodromy are bounded; unstable means `Periodic.FloquetUnstable`. The data up to
  order `ε^{k+1}` (`A₀ = 0`, no terms of order `ε, …, ε^k`, `F_b`) do not depend on `c`.
  * `k = 0`: the first-order setting of `KreinGroups` (`BlockAveraging.physJ` with `A₀ = 0`,
    `A₀' = F_b`, `A₁ = 0`, remainder `R_c`; first-order average `N = T F_b`, `physJ_twoScale`).
    `b = 1`: `N` is nonzero nilpotent (Jordan block at `0`, the tongue boundary); `b = 0`: `N = 0`
    (a semisimple repeated imaginary eigenvalue). The source's candidate `R = ±J diag(1, 0)` is
    `R_c` without its `(1, 2)` entry; the entry `1` makes the `b = 0` case work.
  * `k = 1`: `A₀ = 0`, `S₁ = 0`, `S₂ = F_b`: the second-order slow flow `εS₁ + ε²S₂ = ε²F_b` of
    `SecondOrderAveraging` has the double root `0`, and the third-order term decides.
* The paper's boundaries (undamped, `σ = 0`): the pair slow flow
  `Combination.slowMatrix 0 0 Δ ε g_lm ḡ_ml` of `NetworkOscillator` with `Δ = aε` at
  `|a| = a_lm` (`paper_boundary_nilpotent`); the cluster slow flow
  `ModeCluster.clusterMatrix 0 0 (sε) ε G_lm Ḡ_ml` at `|s| = a_lm = ‖Q‖₂/(2√(Ω_lΩ_m))`
  (`paper_cluster_boundary`). Proved: the slow flow has the double eigenvalue `0` with a Jordan
  block, the structure of the counterexample with `b ≠ 0`. Not claimed: that the paper's network
  itself is stable or unstable at the boundary; that is decided by the higher-order terms, which
  are not computed. For a repeated imaginary eigenvalue of an undamped cluster block away from the
  boundary (`|s| > a_lm` with repeated singular values of `Q`), the counterexample with `b = 0`
  shows that the slow-flow matrix alone does not decide; whether the paper's cluster is decided by
  its Krein signatures is not examined.

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05) §4 Corollary
`cor:thm1` ("不稳定当且仅当 `|a| < a_lm`"), §5 `prop:krein`, §6 Proposition `prop:cluster` and
its corollary (83)–(84). It restates Chikmagalur & Bamieh, arXiv:2406.11117v1, Theorem 1 ((14),
(30), (33), (82)) and Appendix B ((83)–(84)). The second-order case concerns
"五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05) §1.3 (second-order
shift `s₂`), formalized in `SecondOrderAveraging`.

Results.
* Stability from a conserved form: `monodromy_stable_of_form` (`A(t)ᵀG + GA(t) = 0`, `G` positive
  definite ⇒ multipliers on the unit circle, bounded powers).
* `2 × 2` systems: `offDiag_hamiltonian`, `offDiag_stable` (`[[0, p], [−q, 0]]`, `p, q > 0`),
  `offDiag_unstable` (`p > 0 > q`).
* Counterexample: definition `twoScaleSys`; `undecided`; `physJ_twoScale`.
* The paper's boundaries: `slowMatrix_sq` (`M² = (ε²c₁c₂ − Δ²)/4 · I`),
  `paper_boundary_nilpotent` (at `|a| = a_lm`: characteristic function `μ²`, `M² = 0`, `M ≠ 0`);
  `clusterMatrix_sq`, `cluster_boundary_jordan` (`ε²κ = Δ²` ⇒ Jordan chain at `0`),
  `paper_cluster_boundary`.

Corrections.
None: the source does not claim these cases. Precision: "不稳定当且仅当 `|a| < a_lm`" says nothing
at `|a| = a_lm`, and first-order data cannot say anything there (`undecided`,
`paper_boundary_nilpotent`).

Family and connection conclusions.
None: Floquet theory of linear periodic systems and the paper's oscillator network
(foundation); no engineering model family.
-/

noncomputable section
namespace powerlib.ParametricResonance.AveragingUndecided

open Complex Matrix
open BlockAveraging (expS physJ)
open TwoToOne (modReal)
open Combination (slowMatrix charFun sumK)
open ModeCluster (clusterMatrix)
open NetworkOscillator (modMatrix modeVec)
open Krein (kreinLeft)
open Element (pump)

section Form

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Floquet stability from a conserved positive-definite form.** If `A(t)ᵀ G + G A(t) = 0` for
a real `G` whose complexification is positive definite, the monodromy preserves `G`, so every
multiplier lies on the unit circle and the powers of the monodromy are bounded
(`KreinStrongStability.transition_preserves`, `norm_eq_one_of_form`, `pow_bounded_of_form`). -/
@[tmio T, powerlib_foundation] theorem monodromy_stable_of_form {A : ℝ → Matrix X X ℝ}
    (hA : Continuous A) {G : Matrix X X ℝ} (hH : ∀ t, (A t)ᵀ * G + G * A t = 0)
    (hpos : ∀ v : X → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (G.map (algebraMap ℝ ℂ) *ᵥ v)).re) (T : ℝ) :
    (∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
      (Periodic.monodromy A T 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ = 1) ∧
    ∃ K, ∀ (k : ℕ) (v : X → ℂ),
      ‖((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ) ^ k) *ᵥ v‖ ≤ K * ‖v‖ := by
  have h := KreinStrongStability.transition_preserves hA hH (0 + T) 0
  have hM : ((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ))ᴴ * G.map (algebraMap ℝ ℂ) *
      (Periodic.monodromy A T 0).map (algebraMap ℝ ℂ) = G.map (algebraMap ℝ ℂ) := by
    have e : ((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ))ᴴ =
        (Periodic.monodromy A T 0)ᵀ.map (algebraMap ℝ ℂ) := by
      ext i j; simp [conjTranspose_apply]
    rw [e, ← Matrix.map_mul, ← Matrix.map_mul]
    exact congrArg (fun N => N.map (algebraMap ℝ ℂ)) h
  obtain ⟨K, hK⟩ := KreinStrongStability.pow_bounded_of_form hM (V := ⊤) (fun _ _ => trivial)
    (fun v _ hv => hpos v hv)
  refine ⟨fun μ v hv0 hv => KreinStrongStability.norm_eq_one_of_form hM hv fun h0 => ?_,
    K, fun k v => hK k v trivial⟩
  have := hpos v hv0
  rw [h0, Complex.zero_re] at this
  exact lt_irrefl _ this

end Form

/-! ### The `2 × 2` systems `[[0, p], [−q, 0]]` -/

/-- `[[0, p], [q, 0]]` with scalar blocks is Hamiltonian for `−J`. -/
@[tmio T, powerlib_foundation] theorem offDiag_hamiltonian (p q : ℝ) :
    (fromBlocks 0 (p • 1) (q • 1) 0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)ᵀ *
        -J (Fin 1) ℝ + -J (Fin 1) ℝ * fromBlocks 0 (p • 1) (q • 1) 0 = 0 := by
  ext (i | i) (j | j) <;>
    simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]

/-- **Stable for `p, q > 0`**: the energy `q y₁² + p y₂²` is conserved, so the multipliers lie on
the unit circle and the powers of the monodromy are bounded (`monodromy_stable_of_form`). -/
@[tmio T, powerlib_foundation] theorem offDiag_stable {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (T : ℝ) :
    (∀ (μ : ℂ) (v : Fin 1 ⊕ Fin 1 → ℂ), v ≠ 0 →
      (Periodic.monodromy (fun _ => (fromBlocks 0 (p • 1) (-q • 1) 0 :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) T 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
        ‖μ‖ = 1) ∧
    ∃ K, ∀ (k : ℕ) (v : Fin 1 ⊕ Fin 1 → ℂ),
      ‖((Periodic.monodromy (fun _ => (fromBlocks 0 (p • 1) (-q • 1) 0 :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) T 0).map (algebraMap ℝ ℂ) ^ k) *ᵥ v‖ ≤
        K * ‖v‖ := by
  refine monodromy_stable_of_form continuous_const (G := fromBlocks (q • 1) 0 0 (p • 1))
    (fun _ => ?_) (fun v hv => ?_) T
  · ext (i | i) (j | j) <;> simp [fromBlocks_transpose, fromBlocks_multiply]
  · have h : (star v ⬝ᵥ ((fromBlocks (q • 1) 0 0 (p • 1) :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).map (algebraMap ℝ ℂ) *ᵥ v)).re =
        q * ‖v (Sum.inl 0)‖ ^ 2 + p * ‖v (Sum.inr 0)‖ ^ 2 := by
      simp [dotProduct, mulVec, Fintype.sum_sum_type, fromBlocks, Matrix.one_apply,
        Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [h]
    have hv' : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      apply hv
      ext (i | i) <;> fin_cases i <;> simp [hc.1, hc.2]
    rcases hv' with h1 | h1
    · have := norm_pos_iff.2 h1
      positivity
    · have := norm_pos_iff.2 h1
      positivity

/-- **Unstable for `p > 0 > q`**: the real eigenvalue `θ = √(−pq) > 0` with eigenvector
`(1, θ/p)` gives the multiplier `e^{θT} > 1` (`Periodic.monodromy_const_mulVec_eigen`). -/
@[tmio T, powerlib_foundation] theorem offDiag_unstable {p q : ℝ} (hp : 0 < p) (hq : q < 0)
    {T : ℝ} (hT : 0 < T) :
    Periodic.FloquetUnstable (fun _ => (fromBlocks 0 (p • 1) (-q • 1) 0 :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) T := by
  have hpq : 0 < -(p * q) := by nlinarith
  set θ := √(-(p * q)) with hθ
  have hθ0 : 0 < θ := Real.sqrt_pos.2 hpq
  have hθ2 : θ * θ = -(p * q) := Real.mul_self_sqrt hpq.le
  set v : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim (fun _ => 1) (fun _ => ((θ / p : ℝ) : ℂ)) with hv
  have hAv : (fromBlocks 0 (p • 1) (-q • 1) 0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).map
      (algebraMap ℝ ℂ) *ᵥ v = (θ : ℂ) • v := by
    have e1 : p * (θ / p) = θ := by field_simp
    have e2 : -q = θ * (θ / p) := by field_simp; linarith
    ext (i | i) <;> fin_cases i <;>
      simp [v, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks, Matrix.one_apply]
    · exact_mod_cast e1
    · exact_mod_cast e2
  have h := Periodic.monodromy_const_mulVec_eigen _ hT.le 0 hAv
  refine ⟨_, LTI.mem_spectrum_iff_exists_eigvec.2 ⟨v, fun h0 => ?_, h⟩, ?_⟩
  · have := congrFun h0 (Sum.inl 0)
    simp [v] at this
  · rw [Periodic.norm_exp_mul_eq, Complex.ofReal_re, Real.one_lt_exp_iff]
    positivity

/-! ### Two systems with the same averaged data up to order `ε^{k+1}` -/

/-- The system `A_ε = ε^{k+1} F_b + ε^{k+2} R_c` on `ℝ² = ℝ^{Fin 1 ⊕ Fin 1}` with
`F_b = [[0, b], [0, 0]]` (`b = 1`: nilpotent `J diag(0, 1)` up to sign; `b = 0`: zero) and
`R_c = [[0, 1], [−c, 0]]`; constant in `t`, hence periodic for every period. -/
def twoScaleSys (k : ℕ) (b c ε : ℝ) : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fun _ => ε ^ (k + 1) • fromBlocks 0 (b • 1) 0 0 + ε ^ (k + 2) • fromBlocks 0 1 (-c • 1) 0

/-- `twoScaleSys` in the form `[[0, p], [−q, 0]]`, `p = ε^{k+1}b + ε^{k+2}`, `q = ε^{k+2}c`. -/
@[tmio T, powerlib_foundation] private theorem twoScaleSys_eq (k : ℕ) (b c ε : ℝ) :
    twoScaleSys k b c ε = fun _ => fromBlocks 0 ((ε ^ (k + 1) * b + ε ^ (k + 2)) • 1)
      (-(ε ^ (k + 2) * c) • 1) 0 := by
  funext t
  ext (i | i) (j | j) <;> simp [twoScaleSys] <;> ring

/-- **What the averaged data up to order `ε^{k+1}` does not decide.** The systems
`A_ε = ε^{k+1}F_b + ε^{k+2}R_c` (`twoScaleSys`, `b ≥ 0`) are Hamiltonian for every `c`, and agree
for all `c` up to order `ε^{k+1}`: `A₀ = 0`, no terms of order `ε, …, ε^k`, the term `F_b` of order
`ε^{k+1}`. So their averaged slow flow up to that order is the same, `ε^{k+1}F_b`, with the double
eigenvalue `0` (a Jordan block for `b ≠ 0`, semisimple for `b = 0`). Yet for every `ε > 0` the
system is Floquet stable for `c > 0` (multipliers on the unit circle, bounded powers) and Floquet
unstable for `c < 0` (`offDiag_stable`, `offDiag_unstable`): the eigenvalues are
`±√(−c ε^{2k+3}(b + ε))`, of order `ε^{k+3/2}` for `b > 0`. -/
@[tmio T, powerlib_foundation] theorem undecided (k : ℕ) {b : ℝ} (hb : 0 ≤ b) (c : ℝ) {ε : ℝ}
    (hε : 0 < ε) (T : ℝ) :
    (∀ t, (twoScaleSys k b c ε t)ᵀ * -J (Fin 1) ℝ + -J (Fin 1) ℝ * twoScaleSys k b c ε t = 0) ∧
    (0 < c → (∀ (μ : ℂ) (v : Fin 1 ⊕ Fin 1 → ℂ), v ≠ 0 →
      (Periodic.monodromy (twoScaleSys k b c ε) T 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
        ‖μ‖ = 1) ∧
      ∃ K, ∀ (j : ℕ) (v : Fin 1 ⊕ Fin 1 → ℂ),
        ‖((Periodic.monodromy (twoScaleSys k b c ε) T 0).map (algebraMap ℝ ℂ) ^ j) *ᵥ v‖ ≤
          K * ‖v‖) ∧
    (c < 0 → 0 < T → Periodic.FloquetUnstable (twoScaleSys k b c ε) T) := by
  have hp : 0 < ε ^ (k + 1) * b + ε ^ (k + 2) := by positivity
  rw [twoScaleSys_eq]
  refine ⟨fun _ => ?_, fun hc => offDiag_stable hp (by positivity) T, fun hc hT => ?_⟩
  · exact offDiag_hamiltonian _ _
  · exact offDiag_unstable hp (mul_neg_of_pos_of_neg (by positivity) hc) hT

open scoped Matrix.Norms.Operator in
/-- **The first-order case in the library's averaging form.** `twoScaleSys 0 b c ε` is
`BlockAveraging.physJ` with `A₀ = 0`, first-order part `F_b`, no modulation and remainder `R_c`;
its first-order average `∫₀ᵀ e^{−sA₀}(F_b + modReal 0 ω s)e^{sA₀} ds` (the matrix `N` of
`KreinGroups`, with `P = Q = 1`) is `T F_b` for every `c`. -/
@[tmio T, powerlib_foundation] theorem physJ_twoScale (b c ω ε T : ℝ) :
    physJ 0 (fromBlocks 0 (b • 1) 0 0) 0 (fun _ _ => fromBlocks 0 1 (-c • 1) 0) ω ε =
      twoScaleSys 0 b c ε ∧
    ∫ s in (0 : ℝ)..T, expS (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (-s) *
        (fromBlocks 0 (b • 1) 0 0 + modReal 0 ω s) * expS 0 s = T • fromBlocks 0 (b • 1) 0 0 := by
  have hm : ∀ s, modReal (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) ω s = 0 := by
    intro s; ext i j; simp [modReal, NormalForm.pumpRe]
  refine ⟨?_, ?_⟩
  · funext t
    simp [physJ, twoScaleSys, hm]
  · simp [expS, hm]

/-! ### The paper's undecided cases have this structure -/

/-- The undamped `2 × 2` slow flow squares to a scalar:
`M² = (ε² c₁c₂/4 − Δ²/4) I` for `M = Combination.slowMatrix 0 0 Δ ε c₁ c₂`. -/
@[tmio T, powerlib_foundation] theorem slowMatrix_sq (Δ ε : ℝ) (c₁ c₂ : ℂ) :
    slowMatrix 0 0 Δ ε c₁ c₂ ^ 2 =
      (((ε ^ 2 / 4 : ℝ) : ℂ) * (c₁ * c₂) - ((Δ ^ 2 / 4 : ℝ) : ℂ)) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, slowMatrix, mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [I_sq] <;> ring

/-- **The tongue boundary `|a| = a_lm` of the paper (`cor:thm1`).** At `|a| = a_lm =
|v_lᵀP̄v_m|/(2√(Ω_lΩ_m))`, `a ≠ 0`, `ε ≠ 0`, the first-order slow flow `M` of the pair (`slowMatrix`
with the paper's coefficients `g_lm`, `ḡ_ml`, along `Δ = aε`) is nonzero and nilpotent: its
characteristic function is `μ²`, a double root `0` on the imaginary axis with a Jordan block. This
is the structure of `undecided` with `b ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem paper_boundary_nilpotent {n : Type*} [Fintype n]
    [DecidableEq n] {P : Matrix n n ℂ} (hP : Pᵀ = P) {Ωl Ωm : ℝ} (hΩl : 0 < Ωl) (hΩm : 0 < Ωm)
    {vl vm : n → ℂ} (hvl : star vl ⬝ᵥ vl = 1) (hvm : star vm ⬝ᵥ vm = 1) {a ε : ℝ} (ha0 : a ≠ 0)
    (ha : |a| = ‖vl ⬝ᵥ (P.map (starRingEnd ℂ) *ᵥ vm)‖ / (2 * √(Ωl * Ωm))) :
    (∀ μ, charFun 0 0 (a * ε) (((ε ^ 2 / 4 : ℝ) : ℂ) *
      sumK (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl vl)) (modeVec Ωl vl)
        (kreinLeft (-J n ℂ) (modeVec Ωm vm)) (modeVec Ωm vm)) μ = μ ^ 2) ∧
    slowMatrix 0 0 (a * ε) ε
        (pump (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl vl)) (modeVec Ωm vm))
        (starRingEnd ℂ (pump (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωm vm))
          (modeVec Ωl vl))) ^ 2 = 0 ∧
    (ε ≠ 0 → slowMatrix 0 0 (a * ε) ε
        (pump (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl vl)) (modeVec Ωm vm))
        (starRingEnd ℂ (pump (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωm vm))
          (modeVec Ωl vl))) ≠ 0) := by
  have hK := (NetworkOscillator.sumK_modeVec hP (Ωl := Ωl) (Ωm := Ωm) hvl hvm).1
  have hsq : ‖vl ⬝ᵥ (P.map (starRingEnd ℂ) *ᵥ vm)‖ ^ 2 / (4 * Ωl * Ωm) = a ^ 2 := by
    rw [← sq_abs a, ha, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hsq] at hK
  have hk : ((ε ^ 2 / 4 : ℝ) : ℂ) * sumK (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl vl))
      (modeVec Ωl vl) (kreinLeft (-J n ℂ) (modeVec Ωm vm)) (modeVec Ωm vm) =
      (((a * ε) ^ 2 / 4 : ℝ) : ℂ) := by
    rw [hK]; push_cast; ring
  refine ⟨fun μ => ?_, ?_, fun hε h0 => ?_⟩
  · rw [hk, charFun]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  · rw [slowMatrix_sq, ← hk]
    simp [Combination.sumK]
  · have := congrFun (congrFun h0 0) 0
    simp [slowMatrix] at this
    exact this.elim ha0 hε

section Cluster

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The undamped cluster slow flow squares to a block diagonal:
`M² = diag((ε²/4) G₁G₂ − (Δ²/4) I, (ε²/4) G₂G₁ − (Δ²/4) I)` for
`M = ModeCluster.clusterMatrix 0 0 Δ ε G₁ G₂`. -/
@[tmio T, powerlib_foundation] theorem clusterMatrix_sq (Δ ε : ℝ) (G₁ : Matrix α β ℂ)
    (G₂ : Matrix β α ℂ) :
    clusterMatrix 0 0 Δ ε G₁ G₂ * clusterMatrix 0 0 Δ ε G₁ G₂ =
      fromBlocks (((ε ^ 2 / 4 : ℝ) : ℂ) • (G₁ * G₂) - ((Δ ^ 2 / 4 : ℝ) : ℂ) • 1) 0 0
        (((ε ^ 2 / 4 : ℝ) : ℂ) • (G₂ * G₁) - ((Δ ^ 2 / 4 : ℝ) : ℂ) • 1) := by
  simp only [clusterMatrix, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul]
  have hI : (-(((0 : ℝ) : ℂ)) - (Δ : ℂ) * I / 2) * (-(((0 : ℝ) : ℂ)) - (Δ : ℂ) * I / 2) =
      -((Δ ^ 2 / 4 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  have hI' : (-(((0 : ℝ) : ℂ)) + (Δ : ℂ) * I / 2) * (-(((0 : ℝ) : ℂ)) + (Δ : ℂ) * I / 2) =
      -((Δ ^ 2 / 4 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  have hε : ((ε : ℂ) / 2) * ((ε : ℂ) / 2) = ((ε ^ 2 / 4 : ℝ) : ℂ) := by push_cast; ring
  have h0 : ((-(((0 : ℝ) : ℂ)) - (Δ : ℂ) * I / 2) * ((ε : ℂ) / 2)) • G₂ +
      ((ε : ℂ) / 2 * (-(((0 : ℝ) : ℂ)) + (Δ : ℂ) * I / 2)) • G₂ = 0 := by
    rw [← add_smul]
    convert zero_smul ℂ G₂ using 2
    push_cast
    ring
  have h0' : ((ε : ℂ) / 2 * (-(((0 : ℝ) : ℂ)) - (Δ : ℂ) * I / 2)) • G₁ +
      ((-(((0 : ℝ) : ℂ)) + (Δ : ℂ) * I / 2) * ((ε : ℂ) / 2)) • G₁ = 0 := by
    rw [← add_smul]
    convert zero_smul ℂ G₁ using 2
    push_cast
    ring
  rw [hI, hI', hε, h0, h0']
  congr 1 <;> module

/-- **A Jordan chain at a cluster tongue boundary.** If `G₁G₂ u = κ u`, `u ≠ 0`, and
`ε²κ = Δ²` with `Δ ≠ 0` (the boundary of the tongue of `κ`), then `x = (u, 0)` satisfies
`M x ≠ 0` and `M² x = 0`: the undamped cluster slow flow `M` has the eigenvalue `0` with a
Jordan block, a double root on the imaginary axis (`clusterMatrix_sq`). -/
@[tmio T, powerlib_foundation] theorem cluster_boundary_jordan {Δ : ℝ} (hΔ : Δ ≠ 0) (ε : ℝ)
    {G₁ : Matrix α β ℂ} {G₂ : Matrix β α ℂ} {u : α → ℂ} (hu : u ≠ 0) {κ : ℂ}
    (hκ : (G₁ * G₂) *ᵥ u = κ • u) (hb : ((ε ^ 2 : ℝ) : ℂ) * κ = ((Δ ^ 2 : ℝ) : ℂ)) :
    clusterMatrix 0 0 Δ ε G₁ G₂ *ᵥ (clusterMatrix 0 0 Δ ε G₁ G₂ *ᵥ Sum.elim u 0) = 0 ∧
      clusterMatrix 0 0 Δ ε G₁ G₂ *ᵥ Sum.elim u 0 ≠ 0 := by
  refine ⟨?_, fun h0 => ?_⟩
  · rw [mulVec_mulVec, clusterMatrix_sq, fromBlocks_mulVec]
    have h1 : (((ε ^ 2 / 4 : ℝ) : ℂ) • (G₁ * G₂) - ((Δ ^ 2 / 4 : ℝ) : ℂ) • 1) *ᵥ u = 0 := by
      rw [sub_mulVec, smul_mulVec, smul_mulVec, hκ, one_mulVec, smul_smul, ← sub_smul]
      convert zero_smul ℂ u using 2
      push_cast at hb ⊢
      linear_combination hb / 4
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, mulVec_zero, add_zero, h1,
      Sum.elim_zero_zero]
  · rw [clusterMatrix, fromBlocks_mulVec] at h0
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero] at h0
    have h2 : ((-(((0 : ℝ) : ℂ)) - (Δ : ℂ) * I / 2) • (1 : Matrix α α ℂ)) *ᵥ u = 0 := by
      funext i
      have := congrFun h0 (Sum.inl i)
      rwa [Sum.elim_inl] at this
    rw [smul_mulVec, one_mulVec, smul_eq_zero] at h2
    rcases h2 with h | h
    · apply hΔ
      have h' : (Δ : ℂ) * I = 0 := by
        rw [Complex.ofReal_zero, neg_zero, zero_sub] at h
        linear_combination -2 * h
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact_mod_cast h''
      · exact absurd h'' I_ne_zero
    · exact hu h

open scoped Matrix.Norms.L2Operator in
/-- **The cluster tongue boundary of the paper (Corollary (83)–(84)).** For the paper's clusters
(`ModeCluster.cluster_tongue_paper`), at the boundary `|s| = a_lm = ‖Q‖₂/(2√(Ω_lΩ_m))` of the
widest tongue, `s ≠ 0`, `ε ≠ 0`, the undamped cluster slow flow along `Δ = sε` has a Jordan chain
at the eigenvalue `0` (`cluster_boundary_jordan` with the top eigenvalue `‖Q‖₂²/(4Ω_lΩ_m)` of
`𝒦`, `ModeCluster.eig_smul_mul_conjTranspose`): the structure of `undecided` with `b ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem paper_cluster_boundary [Nonempty α] {n : Type*}
    [Fintype n] [DecidableEq n] {P : Matrix n n ℂ} (hP : Pᵀ = P) {Ωl Ωm : ℝ} (hΩl : 0 < Ωl)
    (hΩm : 0 < Ωm) {Vl : Matrix α n ℂ} {Vm : Matrix β n ℂ} (hVl : ∀ i, star (Vl i) ⬝ᵥ Vl i = 1)
    (hVm : ∀ j, star (Vm j) ⬝ᵥ Vm j = 1) {ε : ℝ} (hε : ε ≠ 0) {s : ℝ} (hs0 : s ≠ 0)
    (hs : |s| = ‖Vl.map (starRingEnd ℂ) * P * Vmᴴ‖ / (2 * √(Ωl * Ωm))) :
    ∃ x, x ≠ 0 ∧ clusterMatrix 0 0 (s * ε) ε
        (of fun i j => pump (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl (Vl i)))
          (modeVec Ωm (Vm j)))
        (of fun j i => starRingEnd ℂ (pump (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωm (Vm j)))
          (modeVec Ωl (Vl i)))) *ᵥ
      (clusterMatrix 0 0 (s * ε) ε
        (of fun i j => pump (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl (Vl i)))
          (modeVec Ωm (Vm j)))
        (of fun j i => starRingEnd ℂ (pump (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωm (Vm j)))
          (modeVec Ωl (Vl i)))) *ᵥ x) = 0 ∧
      clusterMatrix 0 0 (s * ε) ε
        (of fun i j => pump (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl (Vl i)))
          (modeVec Ωm (Vm j)))
        (of fun j i => starRingEnd ℂ (pump (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωm (Vm j)))
          (modeVec Ωl (Vl i)))) *ᵥ x ≠ 0 := by
  obtain ⟨h1, h2⟩ := ModeCluster.cluster_paper hP (Ωl := Ωl) (Ωm := Ωm) hVl hVm
  set Q := Vl.map (starRingEnd ℂ) * P * Vmᴴ with hQ
  have hc : (0 : ℝ) ≤ 1 / (4 * Ωl * Ωm) := by positivity
  have hG : (I / (2 * Ωl)) • Q * ((-I / (2 * Ωm)) • Qᴴ) =
      ((1 / (4 * Ωl * Ωm) : ℝ) : ℂ) • (Q * Qᴴ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    have h1 : (Ωl : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩl.ne'
    have h2 : (Ωm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩm.ne'
    push_cast
    field_simp
    linear_combination (-4 : ℂ) * I_sq
  obtain ⟨-, -, hmax⟩ := ModeCluster.eig_smul_mul_conjTranspose hc Q
  obtain ⟨u, hu, hκ⟩ := hmax inferInstance
  have hs2 : s ^ 2 = 1 / (4 * Ωl * Ωm) * ‖Q‖ ^ 2 := by
    rw [← sq_abs s, hs, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [h1, h2]
  refine ⟨Sum.elim u 0, fun h => hu ?_, cluster_boundary_jordan (mul_ne_zero hs0 hε) ε hu
    (by rw [hG]; exact hκ) ?_⟩
  · funext i
    have := congrFun h (Sum.inl i)
    rwa [Sum.elim_inl] at this
  · rw [← Complex.ofReal_mul, ← hs2]
    push_cast
    ring

end Cluster

end powerlib.ParametricResonance.AveragingUndecided
