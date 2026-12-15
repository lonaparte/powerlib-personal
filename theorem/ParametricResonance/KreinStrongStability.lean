import theorem.ParametricResonance.CombinationAveraging

/-! # Strong stability of the undamped difference resonance (Krein–Gel'fand–Lidskii)

For a real Hamiltonian periodic system the monodromy preserves the Krein form `G = −jJ`. On an
invariant subspace where `G` is definite, its multipliers lie on the unit circle and its powers are
bounded. For the difference resonance of two modes with equal Krein signs, the colliding pair and
its conjugate give two such subspaces for all small `ε`: the Riccati graphs of
`CombinationAveraging`. So the undamped difference resonance is Floquet stable (all multipliers on
the unit circle, bounded powers) for all small `ε`, whatever the first-order slow flow, whose
roots are then purely imaginary and decide nothing.

Model boundary.
* **System.** `ẋ = A_ε(t)x`, `A_ε(t) = A₀ + εF(t) + ε²R_ε(t)` real, as in `CombinationAveraging`
  (`F` continuous, `R_ε` continuous and bounded for `ε ∈ (0, ε₁]`), Hamiltonian for a real form
  `J` at every small `ε` and every `t`: `A_ε(t)ᵀ J + J A_ε(t) = 0` (for `A = JH(t)`, `Jᵀ = −J`,
  `H(t)` symmetric; the paper's undamped network). Krein form `G = −jJ`,
  `s(v) = Re vᴴ G v = Krein.kreinQ J v`.
* **Algebraic core** (`norm_eq_one_of_form`, `pow_bounded_of_form`, `monodromy_stable_of_form`,
  `monodromy_definite`,
  `strong_stable_of_graphs`): any finite state space, any form `G` preserved by `M`; norms are
  the sup norm and the induced operator norm.
* **Floquet theorem** (`krein_strong_stable`). Modal coordinates `P`, `Q = P⁻¹` as in
  `CombinationAveraging.modal_blocks` with no further block (`IsEmpty Y`): the state space is
  spanned by the two colliding modes and their conjugates (a Hamiltonian system with two degrees
  of freedom, e.g. two network modes alone). Collision `c = e^{jα₁T} = e^{jα₂T}` with `c ≠ c̄`.
  The Krein form in modal coordinates is definite on the pair and of the opposite sign on the
  conjugate pair (hypothesis `hG`); `krein_strong_stable_diag` takes it as
  `Pᴴ G P = diag(s₁, −s₂)`, `s₁, s₂ ≥ a > 0`, which `form_diag_of_eig` gives for eigenvector
  columns with equal positive Krein signs. The conclusion holds for `ε ∈ (0, ε₀)` with `ε₀`
  depending on the data (`F` contains the detuning and the modulation amplitude); no hypothesis on
  the slow flow is used.
* **More modes** (the paper's `n`-node network): proved in `KreinGroups`.
  `KreinGroups.krein_strong_stable_modes` builds one invariant Riccati graph per multiplier group
  (`KreinGroups.exists_class_riccati`, the two-block split of
  `CombinationAveraging.exists_riccati` after reindexing a group and its complement). It needs
  every group Krein-definite. `KreinGroups.floquet_classes_stable` also admits indefinite pairs
  whose slow flow has two distinct imaginary roots, and indefinite groups of any size whose block
  has distinct purely imaginary eigenvalues. An indefinite group with a repeated imaginary
  eigenvalue is not decided at first order (`KreinGroups`, `Model boundary.`).
* **The converse.** That an indefinite collision (opposite Krein signs, the sum resonance `r_l`,
  `r̄_m`) can be destabilized by a Hamiltonian modulation is
  `CombinationAveraging.krein_sum_unstable` (tongue `|Δ| < √K⁺`, nonempty as soon as
  `r_lᵀ P̄̂ r_m ≠ 0`), with the explicit modulation `P̂ = r_l r_mᵀ + r_m r_lᵀ` in
  `CombinationAveraging.krein_sum_unstable_explicit`; `kreinQ_neutral` shows that the form is
  indefinite there, so the argument above does not apply.

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05):
* §5 (`sec:krein`): the remark that the difference-resonance stability "也可由
  Krein–Gel'fand–Lidskii 理论得到", Lemma `lem:krein` (`s_m = −j r_mᴴ J r_m`), Proposition
  `prop:krein`;
* §4 Corollary `cor:diff`; §10 table `tab:concl`, row "差频不会共振";
* reference: Yakubovich & Starzhinskii, *Linear Differential Equations with Periodic
  Coefficients* (Krein–Gel'fand–Lidskii theory).
It restates Chikmagalur & Bamieh, arXiv:2406.11117v1: §I-A (the generator is Hamiltonian),
Appendix A (the difference type, eqs. (73)–(75), and the remark on Krein–Gel'fand–Lidskii).

Results.
* **Form preservation.** `transition_preserves` (`Φ(t, s)ᵀ J Φ(t, s) = J` for a Hamiltonian
  `A(t)`), `map_preserves`, `monodromy_preserves` (`Φᴴ (−jJ) Φ = −jJ`).
* **Algebraic core.** `norm_eq_one_of_form` (a non-neutral eigenvector has `|μ| = 1`),
  `exists_coercive`, `pow_bounded_of_form` (bounded powers on a definite invariant subspace).
* **Norm and form estimates** (shared with `KreinGroups`). `norm_star_dotProduct_le`,
  `sq_norm_le_sum`, `re_star_mul`, `weighted_sq_bounds`.
* **The Krein form on modes.** `krein_orthogonal` (`r'ᴴ J r = 0` if `λ + λ̄' ≠ 0`),
  `form_diag_of_eig` (`Pᴴ J P` diagonal for eigenvector columns), `kreinQ_add`,
  `kreinQ_pos_of_mem_span` (equal signs: definite on the pair), `kreinQ_neutral` (opposite signs:
  a neutral vector), `kreinQ_star` (`s(r̄) = −s(r)` for real `J`), `kreinQ_eq_form`.
* **Floquet level.** `monodromy_stable_of_form` (a conserved real form `G`, any scalar `κ`, on an
  invariant subspace where `Re vᴴ (κG) v` is definite: multipliers on the unit circle, bounded
  powers); `monodromy_definite` (its Krein case `κ = −j`).
* **Two definite graphs.** `mulVec_cograph`, `strong_stable_of_graphs` (the graph and co-graph
  are definite of opposite signs and complementary; all eigenvalues on the unit circle, bounded
  powers), `krein_form_bounds` (`G = diag(s₁, −s₂)` satisfies its hypothesis).
* **Floquet level, the undamped difference resonance.** `krein_strong_stable`,
  `krein_strong_stable_diag`: for all small `ε > 0` every multiplier lies on the unit circle and
  the powers of the monodromy are bounded.

Corrections.
None: "差频不会共振" holds at Floquet level also without damping. Precisions:
* (i) The hypothesis is equal Krein signs of the colliding pair `r_l`, `r_m` (definiteness), not
  the sign of `K⁻`: the first-order slow flow has purely imaginary roots
  (`Krein.selection_same_sign`) and is not used.
* (ii) The statement is for each fixed modulation and detuning and all small `ε`; `ε₀` depends on
  them. Proved here for two colliding modes without further modes, and for any number of modes
  in `KreinGroups.krein_strong_stable_modes` (the `n`-node network:
  `KreinGroups.paper_strong_stable`).

Family and connection conclusions.
* None: real Hamiltonian linear periodic systems (foundation). The paper's network enters through
  `J` and the Krein signs `s_m = 2Ω_m > 0` of (H4).
-/

noncomputable section
namespace powerlib.ParametricResonance.KreinStrongStability
open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator
open Krein (kreinQ)
open BlockAveraging (expS)
open CombinationAveraging (modalForm slowAvg)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Form preservation.** If every `A(t)` is Hamiltonian for the real form `J`
(`A(t)ᵀ J + J A(t) = 0`), the state-transition matrix preserves it: `Φ(t, s)ᵀ J Φ(t, s) = J`
(`d/dt (Φᵀ J Φ) = Φᵀ (Aᵀ J + J A) Φ = 0`). -/
@[tmio T, powerlib_foundation] theorem transition_preserves {A : ℝ → Matrix X X ℝ}
    (hA : Continuous A) {J : Matrix X X ℝ} (hH : ∀ t, (A t)ᵀ * J + J * A t = 0) (t s : ℝ) :
    (Periodic.transition A t s)ᵀ * J * Periodic.transition A t s = J := by
  set L : Matrix X X ℝ →L[ℝ] Matrix X X ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv X X ℝ ℝ).toLinearMap with hL
  set f : ℝ → Matrix X X ℝ := fun z =>
    (Periodic.transition A z s)ᵀ * J * Periodic.transition A z s with hf
  have hd : ∀ z, HasDerivAt f 0 z := by
    intro z
    have h1 := Dynamics.stm_hasDerivAt hA z s
    have h2 : HasDerivAt (fun w => (Periodic.transition A w s)ᵀ)
        ((A z * Periodic.transition A z s)ᵀ) z :=
      L.hasFDerivAt.comp_hasDerivAt z h1
    have h3 : HasDerivAt f ((A z * Periodic.transition A z s)ᵀ * J * Periodic.transition A z s +
        (Periodic.transition A z s)ᵀ * J * (A z * Periodic.transition A z s)) z :=
      (h2.mul_const J).mul h1
    refine h3.congr_deriv ?_
    simp only [transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_add, ← Matrix.mul_assoc (A z)ᵀ, ← Matrix.mul_assoc J, ← Matrix.add_mul, hH,
      Matrix.zero_mul, Matrix.mul_zero]
  have hc := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) t s
  simp only [hf] at hc
  rw [hc]
  simp [Periodic.transition, LinearSystems.stateTransitionMatrix_self]

omit [DecidableEq X] in
/-- `(M v)ᴴ G (M v) = vᴴ (Mᴴ G M) v`. -/
@[tmio T, powerlib_foundation] private theorem form_mulVec (M G : Matrix X X ℂ) (v : X → ℂ) :
    star (M *ᵥ v) ⬝ᵥ (G *ᵥ (M *ᵥ v)) = star v ⬝ᵥ ((Mᴴ * G * M) *ᵥ v) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

omit [DecidableEq X] in
/-- **Unimodular multipliers.** If `M` preserves the form `G` (`Mᴴ G M = G`), every eigenvalue
`μ` with an eigenvector `v` that is not `G`-neutral (`vᴴ G v ≠ 0`) has `|μ| = 1`. -/
@[tmio T, powerlib_foundation] theorem norm_eq_one_of_form {M G : Matrix X X ℂ}
    (hM : Mᴴ * G * M = G) {μ : ℂ} {v : X → ℂ} (hv : M *ᵥ v = μ • v)
    (hq : star v ⬝ᵥ (G *ᵥ v) ≠ 0) : ‖μ‖ = 1 := by
  have h := form_mulVec M G v
  rw [hM, hv, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc] at h
  have h2 : star μ * μ = 1 := mul_right_cancel₀ hq (h.trans (one_mul _).symm)
  have h3 : ‖μ‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, ← Complex.ofReal_inj, ← Complex.mul_conj, mul_comm, ← Complex.star_def,
      h2, Complex.ofReal_one]
  nlinarith [norm_nonneg μ]

omit [DecidableEq X] in
/-- **Coercivity.** A form `G` with `Re vᴴ G v > 0` on the nonzero vectors of a subspace `V` is
coercive there: `Re vᴴ G v ≥ c ‖v‖²` with `c > 0` (minimum on the compact unit sphere of `V`). -/
@[tmio T, powerlib_foundation] theorem exists_coercive {G : Matrix X X ℂ}
    {V : Submodule ℂ (X → ℂ)} (hpos : ∀ v ∈ V, v ≠ 0 → 0 < (star v ⬝ᵥ (G *ᵥ v)).re) :
    ∃ c, 0 < c ∧ ∀ v ∈ V, c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (G *ᵥ v)).re := by
  set f : (X → ℂ) → ℝ := fun v => (star v ⬝ᵥ (G *ᵥ v)).re with hf
  have hfc : Continuous f :=
    Complex.continuous_re.comp
      (continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id))
  have hhom : ∀ (t : ℝ) v, f ((t : ℂ) • v) = t ^ 2 * f v := by
    intro t v
    simp only [hf, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
    ring
  have h0 : f 0 = 0 := by simp [hf]
  set S := (V : Set (X → ℂ)) ∩ Metric.sphere 0 1 with hSdef
  have hS : IsCompact S := (isCompact_sphere 0 1).inter_left V.closed_of_finiteDimensional
  have hunit : ∀ v ∈ V, v ≠ 0 → ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ S := fun v hv hv0 =>
    ⟨V.smul_mem _ hv, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]⟩
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · refine ⟨1, one_pos, fun v hv => ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · have := hunit v hv hv0
      rw [hS0] at this
      exact absurd this (Set.notMem_empty _)
  · obtain ⟨v0, hv0, hmin⟩ := hS.exists_isMinOn hne hfc.continuousOn
    have hv00 : v0 ≠ 0 := by
      rintro rfl
      have := hv0.2
      simp at this
    refine ⟨f v0, hpos v0 hv0.1 hv00, fun v hv => ?_⟩
    by_cases hz : v = 0
    · simp [hz]
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hz
    have hle := isMinOn_iff.1 hmin _ (hunit v hv hz)
    rw [hhom] at hle
    calc f v0 * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ ^ 2 * f v * ‖v‖ ^ 2 := by gcongr
      _ = f v := by field_simp

omit [DecidableEq X] in
/-- `|vᴴ w| ≤ n ‖v‖ ‖w‖` in the sup norm, `n = card X`. -/
@[tmio T, powerlib_foundation] theorem norm_star_dotProduct_le (v w : X → ℂ) :
    ‖star v ⬝ᵥ w‖ ≤ Fintype.card X * (‖v‖ * ‖w‖) := by
  unfold dotProduct
  calc ‖∑ i, star v i * w i‖ ≤ ∑ i, ‖star v i * w i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : X, ‖v‖ * ‖w‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, Pi.star_apply, norm_star]
        exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i) (norm_nonneg _)
          (norm_nonneg _)
    _ = _ := by simp

/-- **Bounded powers.** If `M` preserves the form `G` and leaves invariant a subspace `V` on which
`G` is positive definite, the powers of `M` are bounded on `V`:
`c ‖M^k v‖² ≤ Re (M^k v)ᴴ G (M^k v) = Re vᴴ G v ≤ n ‖G‖ ‖v‖²` (`exists_coercive`). -/
@[tmio T, powerlib_foundation] theorem pow_bounded_of_form {M G : Matrix X X ℂ}
    (hM : Mᴴ * G * M = G) {V : Submodule ℂ (X → ℂ)} (hV : ∀ v ∈ V, M *ᵥ v ∈ V)
    (hpos : ∀ v ∈ V, v ≠ 0 → 0 < (star v ⬝ᵥ (G *ᵥ v)).re) :
    ∃ K, ∀ (k : ℕ), ∀ v ∈ V, ‖(M ^ k) *ᵥ v‖ ≤ K * ‖v‖ := by
  obtain ⟨c, hc, hcoer⟩ := exists_coercive hpos
  have hMk : ∀ k : ℕ, (M ^ k)ᴴ * G * M ^ k = G := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (M ^ k * M)ᴴ * G * (M ^ k * M) = Mᴴ * ((M ^ k)ᴴ * G * M ^ k) * M := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [pow_succ, e, ih, hM]
  have hVk : ∀ k : ℕ, ∀ v ∈ V, (M ^ k) *ᵥ v ∈ V := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro v hv
      rw [pow_succ, ← mulVec_mulVec]
      exact ih _ (hV v hv)
  set B := (Fintype.card X : ℝ) * ‖G‖ with hB
  have hB0 : 0 ≤ B / c := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hc.le
  refine ⟨√(B / c), fun k v hv => ?_⟩
  have h1 := hcoer _ (hVk k v hv)
  rw [form_mulVec, hMk] at h1
  have h2 : (star v ⬝ᵥ (G *ᵥ v)).re ≤ B * ‖v‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((norm_star_dotProduct_le v _).trans ?_)
    have := linfty_opNorm_mulVec G v
    calc (Fintype.card X : ℝ) * (‖v‖ * ‖G *ᵥ v‖) ≤
        (Fintype.card X : ℝ) * (‖v‖ * (‖G‖ * ‖v‖)) := by gcongr
      _ = B * ‖v‖ ^ 2 := by rw [hB]; ring
  have h3 : ‖(M ^ k) *ᵥ v‖ ^ 2 ≤ B / c * ‖v‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith
  rw [show √(B / c) * ‖v‖ = √(B / c * ‖v‖ ^ 2) by
    rw [Real.sqrt_mul hB0, Real.sqrt_sq (norm_nonneg _)]]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h3)

/-! ### The Krein form on a colliding pair -/

omit [DecidableEq X] in
/-- `(aᴴ M b)* = bᴴ Mᴴ a`. -/
@[tmio T, powerlib_foundation] private theorem star_form (M : Matrix X X ℂ) (a b : X → ℂ) :
    star (star a ⬝ᵥ (M *ᵥ b)) = star b ⬝ᵥ (Mᴴ *ᵥ a) := by
  rw [← star_dotProduct, star_mulVec, ← dotProduct_mulVec]

omit [DecidableEq X] in
/-- **Krein orthogonality.** For `A` Hamiltonian for the skew form `J` (`Aᴴ J + J A = 0`; for real
`A` this is (H1)), eigenvectors `A r = λ r`, `A r' = λ' r'` with `λ + λ̄' ≠ 0` are `J`-orthogonal:
`r'ᴴ J r = 0`. -/
@[tmio T, powerlib_foundation] theorem krein_orthogonal {J A : Matrix X X ℂ}
    (hH : Aᴴ * J + J * A = 0) {r r' : X → ℂ} {l l' : ℂ} (hr : A *ᵥ r = l • r)
    (hr' : A *ᵥ r' = l' • r') (hne : l + star l' ≠ 0) : star r' ⬝ᵥ (J *ᵥ r) = 0 := by
  have h := congrArg (fun M => star r' ⬝ᵥ (M *ᵥ r)) hH
  simp only [add_mulVec, zero_mulVec, dotProduct_add, dotProduct_zero, ← mulVec_mulVec] at h
  rw [hr, mulVec_smul, dotProduct_smul, dotProduct_mulVec (star r') Aᴴ, ← star_mulVec, hr',
    star_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← add_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (by rwa [add_comm])

omit [DecidableEq X] in
/-- **Krein-orthogonal modal coordinates.** If the columns `p_k` of `P` are eigenvectors of a
`J`-Hamiltonian `A` (`Aᴴ J + J A = 0`) for eigenvalues `λ_k` with `λ_q + λ̄_p ≠ 0` for `p ≠ q`,
then `Pᴴ J P` is diagonal with the entries `p_kᴴ J p_k` (`krein_orthogonal`). -/
@[tmio T, powerlib_foundation] theorem form_diag_of_eig {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J A : Matrix X X ℂ} (hH : Aᴴ * J + J * A = 0) {P : Matrix X ι ℂ} {lam : ι → ℂ}
    (hP : ∀ k, A *ᵥ (fun x => P x k) = lam k • fun x => P x k)
    (hne : ∀ p q, p ≠ q → lam q + star (lam p) ≠ 0) :
    Pᴴ * J * P = diagonal fun k => star (fun x => P x k) ⬝ᵥ (J *ᵥ fun x => P x k) := by
  ext p q
  have e : (Pᴴ * J * P) p q = star (fun x => P x p) ⬝ᵥ (J *ᵥ fun x => P x q) := by
    simp only [mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e, diagonal_apply]
  split_ifs with h
  · rw [h]
  · exact krein_orthogonal hH (hP q) (hP p) (hne p q h)

omit [DecidableEq X] in
/-- The Krein quantity of a combination of two `J`-orthogonal vectors (`Jᴴ = −J`):
`s(x r + y r') = |x|² s(r) + |y|² s(r')`. -/
@[tmio T, powerlib_foundation] theorem kreinQ_add {J : Matrix X X ℂ} (hJ : Jᴴ = -J)
    {r r' : X → ℂ} (h0 : star r' ⬝ᵥ (J *ᵥ r) = 0) (x y : ℂ) :
    kreinQ J (x • r + y • r') = ‖x‖ ^ 2 * kreinQ J r + ‖y‖ ^ 2 * kreinQ J r' := by
  have h1 : star r ⬝ᵥ (J *ᵥ r') = 0 := by
    have h := star_form J r' r
    rw [h0, star_zero, hJ, neg_mulVec, dotProduct_neg] at h
    exact neg_eq_zero.1 h.symm
  have hx : star x * x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hy : star y * y = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e : star (x • r + y • r') ⬝ᵥ (J *ᵥ (x • r + y • r')) =
      star x * x * (star r ⬝ᵥ (J *ᵥ r)) + star y * y * (star r' ⬝ᵥ (J *ᵥ r')) := by
    simp only [star_add, star_smul, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, h0, h1, smul_eq_mul, mul_zero]
    ring
  have e2 : -I * (star (x • r + y • r') ⬝ᵥ (J *ᵥ (x • r + y • r'))) =
      ((‖x‖ ^ 2 * kreinQ J r + ‖y‖ ^ 2 * kreinQ J r' : ℝ) : ℂ) := by
    rw [e, hx, hy, Krein.kreinQ_spec hJ, Krein.kreinQ_spec hJ]
    push_cast
    linear_combination (-((‖x‖ : ℂ) ^ 2 * (kreinQ J r : ℂ)) -
      (‖y‖ : ℂ) ^ 2 * (kreinQ J r' : ℂ)) * I_sq
  rw [kreinQ, e2, Complex.ofReal_re]

omit [DecidableEq X] in
/-- **Equal Krein signs: the pair is definite.** For `J`-orthogonal `r`, `r'` with Krein
quantities of the same sign (`s, s' > 0`), the Krein form is positive definite on
`span{r, r'}`. -/
@[tmio T, powerlib_foundation] theorem kreinQ_pos_of_mem_span {J : Matrix X X ℂ} (hJ : Jᴴ = -J)
    {r r' : X → ℂ} (h0 : star r' ⬝ᵥ (J *ᵥ r) = 0) (hs : 0 < kreinQ J r)
    (hs' : 0 < kreinQ J r') : ∀ v ∈ Submodule.span ℂ {r, r'}, v ≠ 0 → 0 < kreinQ J v := by
  intro v hv hv0
  obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 hv
  rw [kreinQ_add hJ h0]
  by_contra hle
  have hx : x = 0 := by
    by_contra hx
    have : 0 < ‖x‖ ^ 2 * kreinQ J r := mul_pos (by positivity) hs
    nlinarith [mul_nonneg (sq_nonneg ‖y‖) hs'.le]
  have hy : y = 0 := by
    by_contra hy
    have : 0 < ‖y‖ ^ 2 * kreinQ J r' := mul_pos (by positivity) hs'
    nlinarith [mul_nonneg (sq_nonneg ‖x‖) hs.le]
  exact hv0 (by simp [hx, hy])

omit [DecidableEq X] in
/-- **Opposite Krein signs: the pair has a neutral vector.** For `J`-orthogonal `r`, `r'` with
`s > 0 > s'`, the combination `√(−s') r + √s r'` has Krein quantity `0`, so the Krein form is
indefinite on `span{r, r'}` (nonzero when `r`, `r'` are independent) and the argument of
`monodromy_definite` does not apply: this is the sum resonance `r_l`, `r̄_m`. -/
@[tmio T, powerlib_foundation] theorem kreinQ_neutral {J : Matrix X X ℂ} (hJ : Jᴴ = -J)
    {r r' : X → ℂ} (h0 : star r' ⬝ᵥ (J *ᵥ r) = 0) (hs : 0 < kreinQ J r)
    (hs' : kreinQ J r' < 0) :
    kreinQ J (((√(-kreinQ J r') : ℝ) : ℂ) • r + ((√(kreinQ J r) : ℝ) : ℂ) • r') = 0 := by
  rw [kreinQ_add hJ h0, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Real.sq_sqrt (by linarith), Real.sq_sqrt hs.le]
  ring

omit [DecidableEq X] in
/-- For a real `J`, conjugation reverses the Krein sign: `s(r̄) = −s(r)`. -/
@[tmio T, powerlib_foundation] theorem kreinQ_star {J : Matrix X X ℂ}
    (hJr : J.map (starRingEnd ℂ) = J) (r : X → ℂ) : kreinQ J (star r) = -kreinQ J r := by
  have hJ' : ∀ i j, star (J i j) = J i j := fun i j => congrFun (congrFun hJr i) j
  have e : star (star r) ⬝ᵥ (J *ᵥ star r) = star (star r ⬝ᵥ (J *ᵥ r)) := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star, hJ']
  simp only [kreinQ, e, Complex.star_def, Complex.mul_re, Complex.neg_re, Complex.I_re,
    Complex.neg_im, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

/-! ### Floquet level: definite invariant subspaces of the monodromy -/

omit [DecidableEq X] in
/-- The complexified real form-preserving `Φ` preserves `G = −j J`: `Φᴴ (−jJ) Φ = −jJ`. -/
@[tmio T, powerlib_foundation] theorem map_preserves {Φ J : Matrix X X ℝ} (h : Φᵀ * J * Φ = J) :
    (Φ.map (algebraMap ℝ ℂ))ᴴ * ((-I) • J.map (algebraMap ℝ ℂ)) * Φ.map (algebraMap ℝ ℂ) =
      (-I) • J.map (algebraMap ℝ ℂ) := by
  have e : (Φ.map (algebraMap ℝ ℂ))ᴴ = Φᵀ.map (algebraMap ℝ ℂ) := by
    ext i j; simp [conjTranspose_apply]
  rw [e, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, h]

omit [DecidableEq X] in
/-- `s(v) = Re vᴴ (−jJ) v`. -/
@[tmio T, powerlib_foundation] theorem kreinQ_eq_form (J : Matrix X X ℂ) (v : X → ℂ) :
    kreinQ J v = (star v ⬝ᵥ (((-I) • J) *ᵥ v)).re := by
  rw [kreinQ, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The complexified monodromy of a real Hamiltonian system preserves `G = −jJ`. -/
@[tmio T, powerlib_foundation] theorem monodromy_preserves {A : ℝ → Matrix X X ℝ}
    (hA : Continuous A) {J : Matrix X X ℝ} (hH : ∀ t, (A t)ᵀ * J + J * A t = 0) (T : ℝ) :
    ((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ))ᴴ * ((-I) • J.map (algebraMap ℝ ℂ)) *
        (Periodic.monodromy A T 0).map (algebraMap ℝ ℂ) = (-I) • J.map (algebraMap ℝ ℂ) :=
  map_preserves (transition_preserves hA hH (0 + T) 0)

/-- **Floquet stability from a conserved form.** If `A(t)ᵀ G + G A(t) = 0` for every `t` with a
real `G`, then for every `κ : ℂ` and every subspace `V` invariant under the monodromy on which the
form `Re vᴴ (κG) v` is positive definite, every multiplier with an eigenvector in `V` lies on the
unit circle and the powers of the monodromy are bounded on `V` (`transition_preserves`,
`norm_eq_one_of_form`, `pow_bounded_of_form`). -/
@[tmio T, powerlib_foundation] theorem monodromy_stable_of_form {A : ℝ → Matrix X X ℝ}
    (hA : Continuous A) {G : Matrix X X ℝ} (hH : ∀ t, (A t)ᵀ * G + G * A t = 0) (T : ℝ) (κ : ℂ)
    {V : Submodule ℂ (X → ℂ)}
    (hV : ∀ v ∈ V, (Periodic.monodromy A T 0).map (algebraMap ℝ ℂ) *ᵥ v ∈ V)
    (hpos : ∀ v ∈ V, v ≠ 0 → 0 < (star v ⬝ᵥ ((κ • G.map (algebraMap ℝ ℂ)) *ᵥ v)).re) :
    (∀ (μ : ℂ) (v : X → ℂ), v ∈ V → v ≠ 0 →
      (Periodic.monodromy A T 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ = 1) ∧
    ∃ K, ∀ (k : ℕ), ∀ v ∈ V,
      ‖((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ) ^ k) *ᵥ v‖ ≤ K * ‖v‖ := by
  have hM : ((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ))ᴴ * (κ • G.map (algebraMap ℝ ℂ)) *
      (Periodic.monodromy A T 0).map (algebraMap ℝ ℂ) = κ • G.map (algebraMap ℝ ℂ) := by
    have e : ((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ))ᴴ =
        (Periodic.monodromy A T 0)ᵀ.map (algebraMap ℝ ℂ) := by
      ext i j; simp [conjTranspose_apply]
    rw [e, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul]
    exact congrArg (fun N => κ • N.map (algebraMap ℝ ℂ)) (transition_preserves hA hH (0 + T) 0)
  refine ⟨fun μ v hv hv0 hμ => norm_eq_one_of_form hM hμ fun h => ?_,
    pow_bounded_of_form hM hV hpos⟩
  have := hpos v hv hv0
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

/-- **Krein–Gel'fand–Lidskii, the algebraic core at Floquet level.** For a real Hamiltonian
system (`A(t)ᵀ J + J A(t) = 0` for every `t`), on every subspace `V` invariant under the
monodromy on which the Krein form `s(v) = Re(−j vᴴ J v)` is positive definite, every multiplier
with an eigenvector in `V` lies on the unit circle and the powers of the monodromy are bounded on
`V` (`monodromy_stable_of_form` with `κ = −j`). A negative definite `V` is the case `−J`. -/
@[tmio T, powerlib_foundation] theorem monodromy_definite {A : ℝ → Matrix X X ℝ}
    (hA : Continuous A) {J : Matrix X X ℝ} (hH : ∀ t, (A t)ᵀ * J + J * A t = 0) (T : ℝ)
    {V : Submodule ℂ (X → ℂ)}
    (hV : ∀ v ∈ V, (Periodic.monodromy A T 0).map (algebraMap ℝ ℂ) *ᵥ v ∈ V)
    (hpos : ∀ v ∈ V, v ≠ 0 → 0 < kreinQ (J.map (algebraMap ℝ ℂ)) v) :
    (∀ (μ : ℂ) (v : X → ℂ), v ∈ V → v ≠ 0 →
      (Periodic.monodromy A T 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ = 1) ∧
    ∃ K, ∀ (k : ℕ), ∀ v ∈ V,
      ‖((Periodic.monodromy A T 0).map (algebraMap ℝ ℂ) ^ k) *ᵥ v‖ ≤ K * ‖v‖ :=
  monodromy_stable_of_form hA hH T (-I) hV (by simpa only [kreinQ_eq_form] using hpos)

/-! ### Two definite invariant graphs: strong stability -/

section Graphs

variable {W Z : Type*} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]

omit [DecidableEq W] [DecidableEq Z] in
/-- The co-graph version of `CombinationAveraging.mulVec_graph`: if `Q + P Y' = Y' (S + R Y')`,
then `[[P, Q], [R, S]]` maps `(Y' u, u)` to the co-graph vector of `(S + R Y') u`. -/
@[tmio T, powerlib_foundation] theorem mulVec_cograph {P : Matrix W W ℂ} {Q : Matrix W Z ℂ}
    {R : Matrix Z W ℂ} {S : Matrix Z Z ℂ} {Y' : Matrix W Z ℂ} (hY : Q + P * Y' = Y' * (S + R * Y'))
    (u : Z → ℂ) :
    fromBlocks P Q R S *ᵥ Sum.elim (Y' *ᵥ u) u =
      Sum.elim (Y' *ᵥ ((S + R * Y') *ᵥ u)) ((S + R * Y') *ᵥ u) := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  congr 1
  · rw [mulVec_mulVec, ← add_mulVec, add_comm, hY, ← mulVec_mulVec]
  · rw [mulVec_mulVec, ← add_mulVec, add_comm]

omit [DecidableEq Z] in
/-- `[[I, 0], [Y, 0]] x = (x_W, Y x_W)`. -/
@[tmio T, powerlib_foundation] private theorem graph_mulVec (Y : Matrix Z W ℂ) (x : W ⊕ Z → ℂ) :
    fromBlocks (1 : Matrix W W ℂ) 0 Y 0 *ᵥ x = Sum.elim (x ∘ Sum.inl) (Y *ᵥ (x ∘ Sum.inl)) := by
  simp [fromBlocks_mulVec]

omit [DecidableEq W] in
/-- `[[0, Y'], [0, I]] x = (Y' x_Z, x_Z)`. -/
@[tmio T, powerlib_foundation] private theorem cograph_mulVec (Y' : Matrix W Z ℂ)
    (x : W ⊕ Z → ℂ) :
    fromBlocks 0 Y' 0 (1 : Matrix Z Z ℂ) *ᵥ x = Sum.elim (Y' *ᵥ (x ∘ Sum.inr)) (x ∘ Sum.inr) := by
  simp [fromBlocks_mulVec]

/-- **Strong stability from two definite invariant graphs.** Let `M` preserve a form `G` on
`W ⊕ Z` with `a‖w‖² − b‖z‖² ≤ Re q(w, z) ≤ b‖w‖² − a‖z‖²` (`b ≥ 0`,
`q(v) = vᴴ G v`). If the graph `{(w, Y w)}` and the co-graph `{(Y' u, u)}` are `M`-invariant and
`b‖Y‖² < a`, `b‖Y'‖² < a`, then `G` is positive definite on the first and negative definite on
the second, together they span `W ⊕ Z`, every eigenvalue of `M` has modulus `1` and the powers of
`M` are bounded (`norm_eq_one_of_form`, `pow_bounded_of_form`). -/
@[tmio T, powerlib_foundation] theorem strong_stable_of_graphs {M G : Matrix (W ⊕ Z) (W ⊕ Z) ℂ}
    (hM : Mᴴ * G * M = G) {a b : ℝ} (hb : 0 ≤ b)
    (hG : ∀ w z, a * ‖w‖ ^ 2 - b * ‖z‖ ^ 2 ≤
        (star (Sum.elim w z) ⬝ᵥ (G *ᵥ Sum.elim w z)).re ∧
      (star (Sum.elim w z) ⬝ᵥ (G *ᵥ Sum.elim w z)).re ≤ b * ‖w‖ ^ 2 - a * ‖z‖ ^ 2)
    {Y : Matrix Z W ℂ} {Y' : Matrix W Z ℂ} (hY : b * ‖Y‖ ^ 2 < a) (hY' : b * ‖Y'‖ ^ 2 < a)
    (hinv : ∀ w, ∃ w', M *ᵥ Sum.elim w (Y *ᵥ w) = Sum.elim w' (Y *ᵥ w'))
    (hinv' : ∀ u, ∃ u', M *ᵥ Sum.elim (Y' *ᵥ u) u = Sum.elim (Y' *ᵥ u') u') :
    (∀ (μ : ℂ) (v : W ⊕ Z → ℂ), v ≠ 0 → M *ᵥ v = μ • v → ‖μ‖ = 1) ∧
      ∃ K, ∀ (k : ℕ) (v : W ⊕ Z → ℂ), ‖(M ^ k) *ᵥ v‖ ≤ K * ‖v‖ := by
  obtain ⟨Ψ₁, hΨ₁⟩ : ∃ N, N = fromBlocks (1 : Matrix W W ℂ) 0 Y 0 := ⟨_, rfl⟩
  obtain ⟨Ψ₂, hΨ₂⟩ : ∃ N, N = fromBlocks 0 Y' 0 (1 : Matrix Z Z ℂ) := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ N, N = Ψ₁ + Ψ₂ := ⟨_, rfl⟩
  set V₁ := LinearMap.range Ψ₁.mulVecLin with hV₁
  set V₂ := LinearMap.range Ψ₂.mulVecLin with hV₂
  have hm1 : ∀ v, v ∈ V₁ ↔ ∃ w, v = Sum.elim w (Y *ᵥ w) := by
    intro v
    rw [hV₁, LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x ∘ Sum.inl, by rw [mulVecLin_apply, hΨ₁, graph_mulVec]⟩
    · rintro ⟨w, rfl⟩
      exact ⟨Sum.elim w 0, by rw [mulVecLin_apply, hΨ₁, graph_mulVec, Sum.elim_comp_inl]⟩
  have hm2 : ∀ v, v ∈ V₂ ↔ ∃ u, v = Sum.elim (Y' *ᵥ u) u := by
    intro v
    rw [hV₂, LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x ∘ Sum.inr, by rw [mulVecLin_apply, hΨ₂, cograph_mulVec]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨Sum.elim 0 u, by rw [mulVecLin_apply, hΨ₂, cograph_mulVec, Sum.elim_comp_inr]⟩
  have hq1 : ∀ v ∈ V₁, v ≠ 0 → 0 < (star v ⬝ᵥ (G *ᵥ v)).re := by
    intro v hv hv0
    obtain ⟨w, rfl⟩ := (hm1 v).1 hv
    have hw : w ≠ 0 := by rintro rfl; exact hv0 (by simp)
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h2 : ‖Y *ᵥ w‖ ^ 2 ≤ (‖Y‖ * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (linfty_opNorm_mulVec Y w) 2
    nlinarith [(hG w (Y *ᵥ w)).1, mul_le_mul_of_nonneg_left h2 hb,
      mul_pos (sub_pos.2 hY) (pow_pos hwn 2)]
  have hq2 : ∀ v ∈ V₂, v ≠ 0 → (star v ⬝ᵥ (G *ᵥ v)).re < 0 := by
    intro v hv hv0
    obtain ⟨u, rfl⟩ := (hm2 v).1 hv
    have hu : u ≠ 0 := by rintro rfl; exact hv0 (by simp)
    have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
    have h2 : ‖Y' *ᵥ u‖ ^ 2 ≤ (‖Y'‖ * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (linfty_opNorm_mulVec Y' u) 2
    nlinarith [(hG (Y' *ᵥ u) u).2, mul_le_mul_of_nonneg_left h2 hb,
      mul_pos (sub_pos.2 hY') (pow_pos hun 2)]
  have hinter : ∀ v, v ∈ V₁ → v ∈ V₂ → v = 0 := by
    intro v h1 h2
    by_contra h0
    exact absurd (hq1 v h1 h0) (not_lt.2 (hq2 v h2 h0).le)
  have hV1 : ∀ v ∈ V₁, M *ᵥ v ∈ V₁ := by
    intro v hv
    obtain ⟨w, rfl⟩ := (hm1 v).1 hv
    obtain ⟨w', hw'⟩ := hinv w
    exact (hm1 _).2 ⟨w', hw'⟩
  have hV2 : ∀ v ∈ V₂, M *ᵥ v ∈ V₂ := by
    intro v hv
    obtain ⟨u, rfl⟩ := (hm2 v).1 hv
    obtain ⟨u', hu'⟩ := hinv' u
    exact (hm2 _).2 ⟨u', hu'⟩
  obtain ⟨K₁, hK₁⟩ := pow_bounded_of_form hM hV1 hq1
  have hMn : Mᴴ * (-G) * M = -G := by rw [Matrix.mul_neg, Matrix.neg_mul, hM]
  obtain ⟨K₂, hK₂⟩ := pow_bounded_of_form hMn hV2 fun v hv hv0 => by
    have := hq2 v hv hv0
    rw [neg_mulVec, dotProduct_neg, Complex.neg_re]
    linarith
  have hΨinj : ∀ x, Ψ *ᵥ x = 0 → x = 0 := by
    intro x hx
    rw [hΨ, add_mulVec] at hx
    have h1 : Ψ₁ *ᵥ x ∈ V₁ := LinearMap.mem_range.2 ⟨x, rfl⟩
    have h2 : Ψ₁ *ᵥ x ∈ V₂ := by
      rw [eq_neg_of_add_eq_zero_left hx]
      exact V₂.neg_mem (LinearMap.mem_range.2 ⟨x, rfl⟩)
    have h0 := hinter _ h1 h2
    have h0' : Ψ₂ *ᵥ x = 0 := by rw [h0, zero_add] at hx; exact hx
    rw [hΨ₁, graph_mulVec] at h0
    rw [hΨ₂, cograph_mulVec] at h0'
    funext i
    cases i with
    | inl i => exact congrFun h0 (Sum.inl i)
    | inr j => exact congrFun h0' (Sum.inr j)
  obtain ⟨KΨ, hKΨ0, hKΨ⟩ := CombinationAveraging.exists_bound_of_injective hΨinj
  have hdet : IsUnit Ψ.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hx0 (hΨinj x hx)
  have hinv0 : ∀ v, Ψ *ᵥ (Ψ⁻¹ *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have hsplit : ∀ v, v = Ψ₁ *ᵥ (Ψ⁻¹ *ᵥ v) + Ψ₂ *ᵥ (Ψ⁻¹ *ᵥ v) := fun v => by
    rw [← add_mulVec, ← hΨ, hinv0]
  refine ⟨fun μ v hv0 hμ => ?_, ?_⟩
  · set x := Ψ⁻¹ *ᵥ v
    have h1 : Ψ₁ *ᵥ x ∈ V₁ := LinearMap.mem_range.2 ⟨x, rfl⟩
    have h2 : Ψ₂ *ᵥ x ∈ V₂ := LinearMap.mem_range.2 ⟨x, rfl⟩
    have hμ' : M *ᵥ (Ψ₁ *ᵥ x) + M *ᵥ (Ψ₂ *ᵥ x) = μ • (Ψ₁ *ᵥ x) + μ • (Ψ₂ *ᵥ x) := by
      rw [← mulVec_add, ← smul_add, ← hsplit v, hμ]
    have hd : M *ᵥ (Ψ₁ *ᵥ x) - μ • (Ψ₁ *ᵥ x) = -(M *ᵥ (Ψ₂ *ᵥ x) - μ • (Ψ₂ *ᵥ x)) := by
      rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm (μ • (Ψ₂ *ᵥ x)), hμ']
    have hz := hinter _ (V₁.sub_mem (hV1 _ h1) (V₁.smul_mem μ h1)) (by
      rw [hd]; exact V₂.neg_mem (V₂.sub_mem (hV2 _ h2) (V₂.smul_mem μ h2)))
    have hz' : M *ᵥ (Ψ₂ *ᵥ x) - μ • (Ψ₂ *ᵥ x) = 0 := by rw [hz] at hd; exact neg_eq_zero.1 hd.symm
    by_cases ha0 : Ψ₁ *ᵥ x = 0
    · have hb0 : Ψ₂ *ᵥ x ≠ 0 := by
        intro hb0
        apply hv0
        rw [hsplit v]
        simp only [x] at ha0 hb0
        rw [ha0, hb0, add_zero]
      refine norm_eq_one_of_form hM (sub_eq_zero.1 hz') fun h => ?_
      have := hq2 _ h2 hb0
      rw [h, Complex.zero_re] at this
      exact lt_irrefl _ this
    · refine norm_eq_one_of_form hM (sub_eq_zero.1 hz) fun h => ?_
      have := hq1 _ h1 ha0
      rw [h, Complex.zero_re] at this
      exact lt_irrefl _ this
  · refine ⟨(max K₁ 0 * ‖Ψ₁‖ + max K₂ 0 * ‖Ψ₂‖) * KΨ, fun k v => ?_⟩
    set x := Ψ⁻¹ *ᵥ v
    have h1 : Ψ₁ *ᵥ x ∈ V₁ := LinearMap.mem_range.2 ⟨x, rfl⟩
    have h2 : Ψ₂ *ᵥ x ∈ V₂ := LinearMap.mem_range.2 ⟨x, rfl⟩
    have hx : ‖x‖ ≤ KΨ * ‖v‖ := by
      have := hKΨ x
      rwa [hinv0] at this
    have hc : 0 ≤ max K₁ 0 * ‖Ψ₁‖ + max K₂ 0 * ‖Ψ₂‖ := by positivity
    calc ‖(M ^ k) *ᵥ v‖ = ‖(M ^ k) *ᵥ (Ψ₁ *ᵥ x) + (M ^ k) *ᵥ (Ψ₂ *ᵥ x)‖ := by
          rw [← mulVec_add, ← hsplit v]
      _ ≤ ‖(M ^ k) *ᵥ (Ψ₁ *ᵥ x)‖ + ‖(M ^ k) *ᵥ (Ψ₂ *ᵥ x)‖ := norm_add_le _ _
      _ ≤ max K₁ 0 * (‖Ψ₁‖ * ‖x‖) + max K₂ 0 * (‖Ψ₂‖ * ‖x‖) := by
          gcongr ?_ + ?_
          · exact (hK₁ k _ h1).trans (mul_le_mul (le_max_left _ _) (linfty_opNorm_mulVec _ _)
              (norm_nonneg _) (le_max_right _ _))
          · exact (hK₂ k _ h2).trans (mul_le_mul (le_max_left _ _) (linfty_opNorm_mulVec _ _)
              (norm_nonneg _) (le_max_right _ _))
      _ = (max K₁ 0 * ‖Ψ₁‖ + max K₂ 0 * ‖Ψ₂‖) * ‖x‖ := by ring
      _ ≤ (max K₁ 0 * ‖Ψ₁‖ + max K₂ 0 * ‖Ψ₂‖) * (KΨ * ‖v‖) := mul_le_mul_of_nonneg_left hx hc
      _ = _ := by ring

omit [DecidableEq W] in
/-- `‖w‖² ≤ Σ_i |w_i|²` in the sup norm. -/
@[tmio T, powerlib_foundation] theorem sq_norm_le_sum (w : W → ℂ) :
    ‖w‖ ^ 2 ≤ ∑ i, ‖w i‖ ^ 2 := by
  have hs : 0 ≤ ∑ i, ‖w i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖w‖ ≤ √(∑ i, ‖w i‖ ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (le_abs_self _).trans (Real.abs_le_sqrt (Finset.single_le_sum
      (f := fun i => ‖w i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
  calc ‖w‖ ^ 2 ≤ √(∑ i, ‖w i‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt hs

/-- `Re(x̄ (s x)) = s |x|²` for real `s`. -/
@[tmio T, powerlib_foundation] theorem re_star_mul (s : ℝ) (x : ℂ) :
    (star x * ((s : ℂ) * x)).re = s * ‖x‖ ^ 2 := by
  rw [Complex.star_def, mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

omit [DecidableEq W] in
/-- Bounds for `Σ_i s_i |w_i|²` with `a ≤ s_i ≤ b`, `a ≥ 0`, in the sup norm. -/
@[tmio T, powerlib_foundation] theorem weighted_sq_bounds {s : W → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ i, a ≤ s i ∧ s i ≤ b) (w : W → ℂ) :
    a * ‖w‖ ^ 2 ≤ ∑ i, s i * ‖w i‖ ^ 2 ∧
      ∑ i, s i * ‖w i‖ ^ 2 ≤ Fintype.card W * b * ‖w‖ ^ 2 := by
  constructor
  · calc a * ‖w‖ ^ 2 ≤ a * ∑ i, ‖w i‖ ^ 2 := mul_le_mul_of_nonneg_left (sq_norm_le_sum w) ha
      _ = ∑ i, a * ‖w i‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).1 (sq_nonneg _)
  · calc ∑ i, s i * ‖w i‖ ^ 2 ≤ ∑ _i : W, b * ‖w‖ ^ 2 := Finset.sum_le_sum fun i _ =>
          mul_le_mul (h i).2 (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w i) 2)
            (sq_nonneg _) hb
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **The Krein form of two clusters of opposite signs.** For the form
`G = diag(s₁, −s₂)` on `W ⊕ Z` with `a ≤ s₁, s₂ ≤ b` (`a ≥ 0`), `Re q(w, z) = Σ s₁|w|² − Σ s₂|z|²`
satisfies the hypothesis of `strong_stable_of_graphs` with `a` and `B = (|W| + |Z|) b`. -/
@[tmio T, powerlib_foundation] theorem krein_form_bounds {s₁ : W → ℝ} {s₂ : Z → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : ∀ i, a ≤ s₁ i ∧ s₁ i ≤ b) (h2 : ∀ j, a ≤ s₂ j ∧ s₂ j ≤ b)
    (w : W → ℂ) (z : Z → ℂ) :
    a * ‖w‖ ^ 2 - (Fintype.card W + Fintype.card Z) * b * ‖z‖ ^ 2 ≤
        (star (Sum.elim w z) ⬝ᵥ (fromBlocks (diagonal fun i => (s₁ i : ℂ)) 0 0
          (diagonal fun j => ((-s₂ j : ℝ) : ℂ)) *ᵥ Sum.elim w z)).re ∧
      (star (Sum.elim w z) ⬝ᵥ (fromBlocks (diagonal fun i => (s₁ i : ℂ)) 0 0
          (diagonal fun j => ((-s₂ j : ℝ) : ℂ)) *ᵥ Sum.elim w z)).re ≤
        (Fintype.card W + Fintype.card Z) * b * ‖w‖ ^ 2 - a * ‖z‖ ^ 2 := by
  have hq : (star (Sum.elim w z) ⬝ᵥ (fromBlocks (diagonal fun i => (s₁ i : ℂ)) 0 0
      (diagonal fun j => ((-s₂ j : ℝ) : ℂ)) *ᵥ Sum.elim w z)).re =
      ∑ i, s₁ i * ‖w i‖ ^ 2 - ∑ j, s₂ j * ‖z j‖ ^ 2 := by
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr,
      mulVec_diagonal, zero_mulVec, add_zero, zero_add, Complex.add_re, Complex.re_sum,
      re_star_mul, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  obtain ⟨hw1, hw2⟩ := weighted_sq_bounds ha hb h1 w
  obtain ⟨hz1, hz2⟩ := weighted_sq_bounds ha hb h2 z
  have hW : (Fintype.card W : ℝ) * b * ‖w‖ ^ 2 ≤
      (Fintype.card W + Fintype.card Z) * b * ‖w‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [
      (Nat.cast_nonneg (Fintype.card Z) : (0 : ℝ) ≤ _)]) hb) (sq_nonneg _)
  have hZ : (Fintype.card Z : ℝ) * b * ‖z‖ ^ 2 ≤
      (Fintype.card W + Fintype.card Z) * b * ‖z‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [
      (Nat.cast_nonneg (Fintype.card W) : (0 : ℝ) ≤ _)]) hb) (sq_nonneg _)
  rw [hq]
  constructor <;> linarith

end Graphs

/-! ### Floquet level: the undamped difference resonance -/

section Floquet

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

omit [Fintype Y] in
/-- Without a stable block, `diag(d I, E) = d I`. -/
@[tmio T, powerlib_foundation] private theorem fromBlocks_empty [IsEmpty Y] (d : ℂ)
    (E : Matrix Y Y ℂ) :
    fromBlocks (d • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 E =
      d • (1 : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ) := by
  ext i j
  rcases i with i | i
  · rcases j with j | j
    · simp [one_apply]
    · exact isEmptyElim j
  · exact isEmptyElim i

/-- **Krein–Gel'fand–Lidskii at Floquet level, two colliding modes.** Let
`A_ε(t) = A₀ + εF(t) + ε²R_ε(t)` be Hamiltonian for the real form `J` for every small `ε`
(`A_εᵀ J + J A_ε = 0`), in modal coordinates `P`, `Q = P⁻¹` with no stable block
(`Q A₀ P = diag(jα₁, jα₂, −jα₁, −jα₂)`), with the collision `e^{jα₁T} = e^{jα₂T} = c ≠ c̄`. If the
Krein form `G = −jJ` in these coordinates is definite on the colliding pair and of the opposite
sign on its conjugate, `a‖w‖² − b‖z‖² ≤ Re q(w, z) ≤ b‖w‖² − a‖z‖²` with `a > 0`
(`q(v) = vᴴ Pᴴ G P v`; equal Krein signs, `krein_form_bounds`), then for all small `ε > 0` every
Floquet multiplier lies on the unit circle and the powers of the monodromy are bounded, whatever
the slow flow. The two invariant graphs are the Riccati graphs of `modal_blocks`
(`CombinationAveraging.exists_riccati`, once at `c` and once at `c̄`), within `O(ε)` of
`span{r_l, r_m}` and `span{r̄_l, r̄_m}` (`strong_stable_of_graphs`). -/
@[tmio T, powerlib_foundation] theorem krein_strong_stable [IsEmpty Y]
    {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ} {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0 : Matrix X X ℝ} {α : Fin 2 → ℝ} {As : Matrix Y Y ℝ}
    (hA : Q * A0.map (algebraMap ℝ ℂ) * P = modalForm α As) {F : ℝ → Matrix X X ℝ}
    (hF : Continuous F) {Rm : ℝ → ℝ → Matrix X X ℝ} {T ε1 CR : ℝ} (hT : 0 < T) (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) {c : ℂ}
    (hc : ∀ i, Complex.exp ((α i * T : ℝ) * I) = c) (hcc : starRingEnd ℂ c ≠ c)
    {J : Matrix X X ℝ} (hH : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, (A0 + ε • F t + ε ^ 2 • Rm ε t)ᵀ * J +
      J * (A0 + ε • F t + ε ^ 2 • Rm ε t) = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hG : ∀ w z, a * ‖w‖ ^ 2 - b * ‖z‖ ^ 2 ≤ (star (Sum.elim w z) ⬝ᵥ
        ((Pᴴ * ((-I) • J.map (algebraMap ℝ ℂ)) * P) *ᵥ Sum.elim w z)).re ∧
      (star (Sum.elim w z) ⬝ᵥ ((Pᴴ * ((-I) • J.map (algebraMap ℝ ℂ)) * P) *ᵥ
        Sum.elim w z)).re ≤ b * ‖w‖ ^ 2 - a * ‖z‖ ^ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → (Periodic.monodromy (fun t => A0 + ε • F t +
          ε ^ 2 • Rm ε t) T 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ = 1) ∧
      ∃ K, ∀ (k : ℕ) (v : X → ℂ), ‖((Periodic.monodromy (fun t => A0 + ε • F t +
          ε ^ 2 • Rm ε t) T 0).map (algebraMap ℝ ℂ) ^ k) *ᵥ v‖ ≤ K * ‖v‖ := by
  obtain ⟨C, hC, hblk⟩ := CombinationAveraging.modal_blocks hPQ hQP hA hF hT hRc hRb hc
  obtain ⟨hcn, hD0⟩ := CombinationAveraging.modal_diag (As := As) hc
  obtain ⟨K0, hK0, hres⟩ := CombinationAveraging.modal_resolvent_at (As := As) (T := T) hcc
    (fun v _ => funext fun y => isEmptyElim y)
  have hcc' : 0 < ‖starRingEnd ℂ c - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hcc)
  obtain ⟨K', hK'⟩ : ∃ K', K' = ‖starRingEnd ℂ c - c‖⁻¹ := ⟨_, rfl⟩
  have hK'0 : 0 ≤ K' := by rw [hK']; exact inv_nonneg.2 hcc'.le
  have hres' : ∀ u : Fin 2 → ℂ, ‖u‖ ≤ K' * ‖(starRingEnd ℂ c • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ u‖ := fun u => by
    rw [← sub_smul, smul_mulVec, one_mulVec, norm_smul, ← mul_assoc, hK',
      inv_mul_cancel₀ hcc'.ne', one_mul]
  set Sl := slowAvg Q P F α T
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = C + T * ‖Sl‖ := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * (K0 + K') * C1 := ⟨_, rfl⟩
  have hD0' : 0 ≤ D := by rw [hD]; positivity
  filter_upwards [Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT hε1,
    Ioo_mem_nhdsGT (show 0 < 1 / (6 * (K0 + K') * C1 + 1) by positivity),
    Ioo_mem_nhdsGT (show 0 < a / (b * D ^ 2 + 1) by positivity)] with ε ⟨hε0, hε1'⟩ ⟨_, hεe⟩
    ⟨_, hεK⟩ ⟨_, hεa⟩
  obtain ⟨Pb, Qb, Rb, Sb, heq, hP, hQ, hR, hS⟩ := hblk ε hε0 hε1'.le hεe.le
  rw [hD0] at hS
  have hS' := hS
  rw [fromBlocks_empty] at hS'
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hCε : C * ε ≤ C1 * ε :=
    mul_le_mul_of_nonneg_right (by rw [hC1]; exact le_add_of_nonneg_right (by positivity))
      hε0.le
  have hPc : ‖Pb - c • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ C1 * ε := by
    have e : Pb - c • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (Pb - c • (1 + ((ε * T : ℝ) : ℂ) • Sl)) + c • (((ε * T : ℝ) : ℂ) • Sl) := by
      rw [smul_add]; abel
    have e2 : ‖c • (((ε * T : ℝ) : ℂ) • Sl)‖ = ε * T * ‖Sl‖ := by
      rw [norm_smul, hcn, one_mul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [e2, hC1]
    have := mul_le_mul_of_nonneg_left hε2 hC
    linarith only [this, hP]
  have hεK' : ε * (6 * (K0 + K') * C1 + 1) < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at hεK
  have hεa' : ε * (b * D ^ 2 + 1) < a := by rwa [lt_div_iff₀ (by positivity)] at hεa
  have hδ : 6 * K0 * (C1 * ε) ≤ 1 := by nlinarith [mul_nonneg (mul_nonneg hK'0 hC10) hε0.le]
  have hδ' : 6 * K' * (C1 * ε) ≤ 1 := by nlinarith [mul_nonneg (mul_nonneg hK0 hC10) hε0.le]
  obtain ⟨Y₁, hY₁n, hY₁⟩ := CombinationAveraging.exists_riccati hK0 hres hPc (hQ.trans hCε)
    (hR.trans hCε) (hS.trans hCε) hδ
  obtain ⟨Y₂, hY₂n, hY₂⟩ := CombinationAveraging.exists_riccati (W := Fin 2 ⊕ Y) (Z := Fin 2)
    (P := Sb) (Q := Rb) (R := Qb) (S := Pb) (S0 := c • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (c := starRingEnd ℂ c) (K := K') (δ := C1 * ε) hK'0 hres' (hS'.trans hCε) (hR.trans hCε)
    (hQ.trans hCε) hPc hδ'
  have hsmall : ∀ y : ℝ, 0 ≤ y → y ≤ D * ε → b * y ^ 2 < a := by
    intro y hy0 hy
    have hsq : y ^ 2 ≤ (D * ε) ^ 2 := pow_le_pow_left₀ hy0 hy 2
    have h3 := mul_le_mul_of_nonneg_left hε2 (mul_nonneg hb (sq_nonneg D))
    nlinarith [mul_le_mul_of_nonneg_left hsq hb]
  have hDε1 : 2 * K0 * (C1 * ε) ≤ D * ε := by
    rw [hD]; linarith only [mul_nonneg (mul_nonneg hK'0 hC10) hε0.le]
  have hDε2 : 2 * K' * (C1 * ε) ≤ D * ε := by
    rw [hD]; linarith only [mul_nonneg (mul_nonneg hK0 hC10) hε0.le]
  have hY1 : b * ‖Y₁‖ ^ 2 < a := hsmall ‖Y₁‖ (norm_nonneg Y₁) (hY₁n.trans hDε1)
  have hY2 : b * ‖Y₂‖ ^ 2 < a := hsmall ‖Y₂‖ (norm_nonneg Y₂) (hY₂n.trans hDε2)
  set Φ := (Periodic.monodromy (fun t => A0 + ε • F t + ε ^ 2 • Rm ε t) T 0).map
    (algebraMap ℝ ℂ) with hΦ
  set Gc := (-I) • J.map (algebraMap ℝ ℂ) with hGc
  have hRε := hRc ε hε0 hεe.le
  have hAc : Continuous fun t => A0 + ε • F t + ε ^ 2 • Rm ε t := by fun_prop
  have hΦG : Φᴴ * Gc * Φ = Gc := monodromy_preserves hAc (hH ε hε0 hεe.le) T
  have hM' : (fromBlocks Pb Qb Rb Sb)ᴴ * (Pᴴ * Gc * P) * fromBlocks Pb Qb Rb Sb =
      Pᴴ * Gc * P := by
    rw [← heq]
    have hPQh : Qᴴ * Pᴴ = 1 := by rw [← conjTranspose_mul, hPQ, conjTranspose_one]
    calc (Q * Φ * P)ᴴ * (Pᴴ * Gc * P) * (Q * Φ * P) =
        Pᴴ * (Φᴴ * ((Qᴴ * Pᴴ) * (Gc * ((P * Q) * (Φ * P))))) := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Pᴴ * (Φᴴ * Gc * Φ) * P := by
          rw [hPQh, hPQ]; simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = _ := by rw [hΦG]
  obtain ⟨heig, K, hK⟩ := strong_stable_of_graphs hM' hb hG hY1 hY2
    (fun w => ⟨_, CombinationAveraging.mulVec_graph hY₁ w⟩) (fun u => ⟨_, mulVec_cograph hY₂ u⟩)
  have hPQv : ∀ v, P *ᵥ (Q *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hPQ, one_mulVec]
  have hpow : ∀ k : ℕ, Φ ^ k = P * (fromBlocks Pb Qb Rb Sb) ^ k * Q := by
    intro k
    induction k with
    | zero => simp [hPQ]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, ← heq]
      simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
  refine ⟨fun μ v hv0 hμ => heig μ (Q *ᵥ v) (fun h => hv0 (by rw [← hPQv v, h, mulVec_zero]))
    ?_, ⟨‖P‖ * max K 0 * ‖Q‖, fun k v => ?_⟩⟩
  · rw [← heq, ← mulVec_mulVec, ← mulVec_mulVec, hPQv, hμ, mulVec_smul]
  · rw [hpow, ← mulVec_mulVec, ← mulVec_mulVec]
    calc ‖P *ᵥ ((fromBlocks Pb Qb Rb Sb) ^ k *ᵥ (Q *ᵥ v))‖ ≤
        ‖P‖ * ‖(fromBlocks Pb Qb Rb Sb) ^ k *ᵥ (Q *ᵥ v)‖ := linfty_opNorm_mulVec _ _
      _ ≤ ‖P‖ * (max K 0 * ‖Q *ᵥ v‖) := by
          gcongr
          exact (hK k _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      _ ≤ ‖P‖ * (max K 0 * (‖Q‖ * ‖v‖)) := by
          gcongr
          exact linfty_opNorm_mulVec _ _
      _ = _ := by ring

/-- `krein_strong_stable` with the Krein form diagonal in the modal coordinates:
`Pᴴ (−jJ) P = diag(s₁, −s₂)` with `a ≤ s₁, s₂ ≤ b`, `a > 0`. For the difference resonance,
columns `r_l, r_m | r̄_l, r̄_m` of `P`, the entries off the diagonal vanish by `krein_orthogonal`
(eigenvalues `±jα₁`, `±jα₂` with `α₁ ≠ α₂`, `α₁ + α₂ ≠ 0`, `α_i ≠ 0`), `s₁` are the Krein
quantities `s_l`, `s_m` and `s₂` those of `r̄_l, r̄_m` negated (`kreinQ_star`), so the hypothesis
is that the two colliding modes have equal positive Krein signs (for equal negative signs, replace
`J` by `−J`). -/
@[tmio T, powerlib_foundation] theorem krein_strong_stable_diag [IsEmpty Y]
    {P : Matrix X (Fin 2 ⊕ (Fin 2 ⊕ Y)) ℂ} {Q : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Y)) X ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) {A0 : Matrix X X ℝ} {α : Fin 2 → ℝ} {As : Matrix Y Y ℝ}
    (hA : Q * A0.map (algebraMap ℝ ℂ) * P = modalForm α As) {F : ℝ → Matrix X X ℝ}
    (hF : Continuous F) {Rm : ℝ → ℝ → Matrix X X ℝ} {T ε1 CR : ℝ} (hT : 0 < T) (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) {c : ℂ}
    (hc : ∀ i, Complex.exp ((α i * T : ℝ) * I) = c) (hcc : starRingEnd ℂ c ≠ c)
    {J : Matrix X X ℝ} (hH : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, (A0 + ε • F t + ε ^ 2 • Rm ε t)ᵀ * J +
      J * (A0 + ε • F t + ε ^ 2 • Rm ε t) = 0)
    {s₁ : Fin 2 → ℝ} {s₂ : Fin 2 ⊕ Y → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h1 : ∀ i, a ≤ s₁ i ∧ s₁ i ≤ b) (h2 : ∀ j, a ≤ s₂ j ∧ s₂ j ≤ b)
    (hPGP : Pᴴ * ((-I) • J.map (algebraMap ℝ ℂ)) * P =
      fromBlocks (diagonal fun i => (s₁ i : ℂ)) 0 0 (diagonal fun j => ((-s₂ j : ℝ) : ℂ))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → (Periodic.monodromy (fun t => A0 + ε • F t +
          ε ^ 2 • Rm ε t) T 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ = 1) ∧
      ∃ K, ∀ (k : ℕ) (v : X → ℂ), ‖((Periodic.monodromy (fun t => A0 + ε • F t +
          ε ^ 2 • Rm ε t) T 0).map (algebraMap ℝ ℂ) ^ k) *ᵥ v‖ ≤ K * ‖v‖ :=
  krein_strong_stable hPQ hQP hA hF hT hε1 hRc hRb hc hcc hH
    (b := ((Fintype.card (Fin 2) : ℝ) + Fintype.card (Fin 2 ⊕ Y)) * b) ha (by positivity)
    fun w z => by rw [hPGP]; exact krein_form_bounds ha.le hb h1 h2 w z

end Floquet

end powerlib.ParametricResonance.KreinStrongStability
