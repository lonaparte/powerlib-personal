import theorem.ParametricResonance.ElementDecomposition

/-! # Combination-resonance coupling coefficients `g_lm`, `h_lm`, `h̃_ml` and `K±_lm`

Exact algebra of the coupling coefficients of two modes `l`, `m` of the general form
`ẏ = [A₀ + ε Re{A₁ e^{jω_p t}}] y`: the products `K⁺_lm`, `K⁻_lm` that decide the sum and the
difference combination resonance, their invariance (eigenvector scaling, pump time origin, change
of coordinates), the PBH reading of a vanishing coefficient, the element decomposition of the cross
coefficients, and the modal-projection coefficients they come from. No model is fixed here.

Scope.
* Any finite index type `ι`, a complex modulation matrix `A₁ : Matrix ι ι ℂ` (any complex `A₁`, no
  symmetry), right eigenvectors `r_l`, `r_m` and left eigenvectors written as rows `u_l`, `u_m`
  (`u = lᴴ` of the source), as in `theorem/ParametricResonance/ElementDecomposition.lean`;
  `Ā₁ = A₁.map conj` is the entrywise conjugate. Eigen-equations and normalizations are hypotheses
  only where a statement uses them; most identities hold for arbitrary vectors.
* The coefficients reuse the element-decomposition definitions; no new definition is made for them:
  `g_lm = u_l A₁ r̄_m` is `Element.pump A₁ u_l r_m` (the principal `g_mm` is `pump A₁ u_m r_m`
  itself), `h_lm = u_l A₁ r_m` is `Element.pumpBar A₁ u_l r_m`, and `h̃_ml = u_m Ā₁ r_l` is
  `Element.pumpBar (A₁.map conj) u_m r_l`. New are the products `K⁺_lm = g_lm conj(g_ml)`
  (`sumK`) and `K⁻_lm = h_lm h̃_ml` (`diffK`).
* The `2 × 2` slow flow these products enter, its tongue and its tip are in
  `theorem/ParametricResonance/CombinationTongue.lean`. The averaging that produces the slow flow
  from the periodic system (dropping the non-resonant terms of the modal projection
  `dotProduct_modulation`) is not formalized here.

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05) §2 Definition 2
(`def:g`, (G8)) and Lemma 1 (`lem:inv`), §2 (G7) (modal equation), §7 Proposition 5
(`prop:pbh`) and the paragraph "元素分解与'端点相等'"; it restates Chikmagalur & Bamieh,
arXiv:2406.11117v1, §III-C (eqs. (31)–(32), the extra input direction) and Appendix D (Lemma 1,
eqs. (85)–(87), the eigenvector criterion). "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form,
2026-12-05) §2 conclusion 2 (unit scaling changes no `K`).

Results.
* Definitions (G8): `sumK` (`K⁺_lm`), `diffK` (`K⁻_lm`). `sumK_self` — the principal case
  `K⁺_mm = |g_mm|²`. `conj_pump` (`conj g_ml = ū_m Ā₁ r_l`), `pump_star` (`h_lm = g_lm` at `r̄_m`)
  and `sumK_eq_diffK_star` — `K⁺_lm` is `K⁻` of the pair `(l, m̄)`: the sum resonance with mode `m`
  is the difference resonance with the conjugate mode `(ū_m, r̄_m)`.
* Lemma 1 (`lem:inv`): `sumK_rescale`, `diffK_rescale` — `K±` are unchanged by
  `r_l ↦ c_l r_l`, `u_l ↦ c_l⁻¹ u_l`, `r_m ↦ c_m r_m`, `u_m ↦ c_m⁻¹ u_m` (`c_l, c_m ≠ 0`), while the
  single coefficients change exactly by `Element.pump_smul_smul`, `Element.pumpBar_smul_smul`:
  `g_lm ↦ (c̄_m/c_l) g_lm`, `h_lm ↦ (c_m/c_l) h_lm`, `h̃_ml ↦ (c_l/c_m) h̃_ml` (for `l ≠ m` not even
  the modulus of `g_lm` is invariant; for `l = m` the factor is the unimodular `c̄/c`,
  `Element.norm_pump_rescale`). `sumK_smul_matrix`, `diffK_smul_matrix` — `A₁ ↦ e A₁` multiplies
  `g, h` by `e`, `h̃` by `ē` (`Element.pump_smul_matrix`) and `K±` by `|e|²`; `K_time_shift` — the
  time-origin shift `A₁ ↦ e^{jθ} A₁` changes no `K`. `sumK_similar`, `diffK_similar` — a real
  invertible change of coordinates (`A₁ ↦ P A₁ P⁻¹`, `r ↦ P r`, `u ↦ u P⁻¹`) changes no `K`,
  generalizing `Element.pump_similar`; a diagonal `P` is the unit scaling of the five-types
  document. For complex coordinates each factor of `K±`, written with the transported conjugate
  data (`Q r̄`, `ū Q'`, `Q Ā₁ Q'`), is invariant by `Element.pumpBar_similar`.
* Proposition 5 (`prop:pbh`): with `b_m = A₁ r̄_m`, `g_lm = u_l ⬝ᵥ b_m` is the definition of
  `Element.pump`. `sumK_eq_zero_iff` (`K⁺_lm = 0 ↔ g_lm = 0 ∨ g_ml = 0`), `diffK_eq_zero_iff`
  (`K⁻_lm = 0 ↔ h_lm = 0 ∨ h̃_ml = 0`). PBH reading: `dotProduct_eq_zero_iff_not_excited` — for a
  left eigenvector `u A₀ = λ u`, `u ⬝ᵥ b = 0` iff the modal coordinate `z = u ⬝ᵥ x` of
  `ẋ = A₀ x + v b` obeys `ż = λ z` for every state and input value (the input direction `b` does not
  excite mode `l`; the same PBH notion as `Modal.ModalBasis.residue_eq_zero_iff`);
  `not_isControllable_of_left_eig` — then `(A₀, B)` is not controllable in LeanForControl's sense
  (`LinearSystems.IsControllable`) for every `B` with `u B = 0`, in particular the single column
  `b_m`. It is proved from the definition (every reachable state `Σ Aᵏ B v_k` is annihilated by
  `u`, while `u ū ≠ 0`): the upstream Hautus module is not in the pinned dependency interface
  `dependencies/LeanForControl.lean`.
* Element decomposition: `g_lm = Σ_ik Γ^{(lm)}_ik` with `Γ^{(lm)}_ik = u_{l,i} (A₁)_ik r̄_{m,k}` is
  `Element.sum_contribution A₁ u_l r_m` (the two-mode instance of the existing theorem, not
  restated); `sum_contribution_star` — `h_lm = Σ_ik contribution A₁ u_l r̄_m i k`.
* Modal projection (G7): `dotProduct_modulation` —
  `u ⬝ᵥ (Re{A₁ e} v) = (e/2) (u A₁ v) + (ē/2) (u Ā₁ v)`; with `v = r̄_m` the `e`-coefficient is
  `g_lm/2`, with `v = r_m` it is `h_lm/2`; for the row `u_m` and `v = r_l` the `ē`-coefficient is
  `h̃_ml/2`, and for the conjugate row `ū_m` it is `conj(g_ml)/2` (`conj_pump`): these are the
  off-diagonal entries `(c₁, c₂)/2` of the slow flows of `CombinationTongue.lean`.

Corrections.
* None: the source's statements hold as stated. Precision added: (i) the invariance of `K±` holds
  for independent scalings `c_l`, `c_m`, while the modulus of a single cross coefficient `g_lm`
  (`l ≠ m`) is not invariant (factor `|c_m|/|c_l|`), which is why the source says single
  coefficients have meaning only in products; (ii) "`g_lm = 0` iff mode `l` is not controllable from
  `b_m`" is the PBH eigenvector criterion read for the mode `l`; it is proved as the modal
  statement `dotProduct_eq_zero_iff_not_excited`, and in that case the pair `(A₀, b_m)` is not
  controllable (`not_isControllable_of_left_eig`, one direction only: the rank statement concerns
  the pair, not the particular mode `l`).

Family and connection conclusions.
* No model family and no connection: static algebra of coupling coefficients (foundation). The
  paper's embedding (`A₁ = J P̂`, velocity rows and position columns, the endpoint-equality form of
  `v_mᵀ P v_l`) and the Krein selection rule are model statements of later stages that use these
  definitions.
-/

noncomputable section
namespace powerlib.ParametricResonance.Combination

open Matrix Complex ComplexConjugate
open Element (pump pumpBar contribution)

variable {ι : Type*} [Fintype ι]

/-! ## The combination products -/

/-- Sum-type product (G8) `K⁺_lm = g_lm conj(g_ml)` with `g_lm = u_l A₁ r̄_m` (`Element.pump`). -/
def sumK (A₁ : Matrix ι ι ℂ) (ul rl um rm : ι → ℂ) : ℂ :=
  pump A₁ ul rm * conj (pump A₁ um rl)

/-- Difference-type product (G8) `K⁻_lm = h_lm h̃_ml` with `h_lm = u_l A₁ r_m` and
`h̃_ml = u_m Ā₁ r_l` (`Element.pumpBar`). -/
def diffK (A₁ : Matrix ι ι ℂ) (ul rl um rm : ι → ℂ) : ℂ :=
  pumpBar A₁ ul rm * pumpBar (A₁.map conj) um rl

/-- `conj(u A₁ r̄) = ū Ā₁ r`: the conjugate of a sum coefficient is the coefficient of the
conjugate mode row `ū` with `Ā₁`. -/
@[tmio T, powerlib_foundation] theorem conj_pump (A₁ : Matrix ι ι ℂ) (u r : ι → ℂ) :
    conj (pump A₁ u r) = pumpBar (A₁.map conj) (star u) r := by
  simp only [pump, pumpBar, dotProduct, mulVec, map_sum, map_mul, Pi.star_apply, Matrix.map_apply,
    Complex.star_def, Complex.conj_conj]

/-- `u A₁ r = pump A₁ u r̄`: the difference coefficient `h_lm` is the sum coefficient at `r̄_m`. -/
@[tmio T, powerlib_foundation] theorem pump_star (A₁ : Matrix ι ι ℂ) (u r : ι → ℂ) :
    pump A₁ u (star r) = pumpBar A₁ u r := by
  rw [pump, star_star, pumpBar]

/-- `K⁺_lm` is `K⁻` of the pair `(l, m̄)`, with the conjugate mode `(ū_m, r̄_m)`. -/
@[tmio T, powerlib_foundation] theorem sumK_eq_diffK_star (A₁ : Matrix ι ι ℂ)
    (ul rl um rm : ι → ℂ) : sumK A₁ ul rl um rm = diffK A₁ ul rl (star um) (star rm) := by
  rw [sumK, diffK, conj_pump]
  rfl

/-- Principal case: `K⁺_mm = |g_mm|²`. -/
@[tmio T, powerlib_foundation] theorem sumK_self (A₁ : Matrix ι ι ℂ) (u r : ι → ℂ) :
    sumK A₁ u r u r = ((‖pump A₁ u r‖ ^ 2 : ℝ) : ℂ) := by
  rw [sumK, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ## Proposition 5: a product vanishes iff one direction vanishes -/

/-- `K⁺_lm = 0` iff `g_lm = 0` or `g_ml = 0`. -/
@[tmio T, powerlib_foundation] theorem sumK_eq_zero_iff (A₁ : Matrix ι ι ℂ)
    (ul rl um rm : ι → ℂ) :
    sumK A₁ ul rl um rm = 0 ↔ pump A₁ ul rm = 0 ∨ pump A₁ um rl = 0 := by
  rw [sumK, mul_eq_zero, map_eq_zero]

/-- `K⁻_lm = 0` iff `h_lm = 0` or `h̃_ml = 0`. -/
@[tmio T, powerlib_foundation] theorem diffK_eq_zero_iff (A₁ : Matrix ι ι ℂ)
    (ul rl um rm : ι → ℂ) :
    diffK A₁ ul rl um rm = 0 ↔ pumpBar A₁ ul rm = 0 ∨ pumpBar (A₁.map conj) um rl = 0 := by
  rw [diffK, mul_eq_zero]

/-- PBH reading of `u ⬝ᵥ b = 0`: for a left eigenvector `u A₀ = λ u`, the modal coordinate
`z = u ⬝ᵥ x` of `ẋ = A₀ x + v b` obeys `ż = λ z` for every state `x` and input value `v` iff
`u ⬝ᵥ b = 0`. With `b = A₁ r̄_m` this is `g_lm = 0` (`Element.pump`). -/
@[tmio T, powerlib_foundation] theorem dotProduct_eq_zero_iff_not_excited
    {A₀ : Matrix ι ι ℂ} {u : ι → ℂ} {lam : ℂ} (hu : vecMul u A₀ = lam • u) (b : ι → ℂ) :
    u ⬝ᵥ b = 0 ↔ ∀ (x : ι → ℂ) (v : ℂ), u ⬝ᵥ (A₀ *ᵥ x + v • b) = lam * (u ⬝ᵥ x) := by
  have h : ∀ (x : ι → ℂ) (v : ℂ),
      u ⬝ᵥ (A₀ *ᵥ x + v • b) = lam * (u ⬝ᵥ x) + v * (u ⬝ᵥ b) := fun x v => by
    rw [dotProduct_add, dotProduct_mulVec, hu, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
  refine ⟨fun h0 x v => by rw [h, h0, mul_zero, add_zero], fun H => ?_⟩
  have := H 0 1
  rw [h, one_mul, add_eq_left] at this
  exact this

open scoped ComplexOrder in
/-- PBH eigenvector test, failure direction: a nonzero left eigenvector annihilating the input
matrix (`u A = λ u`, `u B = 0`) makes `(A, B)` uncontrollable. -/
@[tmio T, powerlib_foundation] theorem not_isControllable_of_left_eig {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {B : Matrix (Fin n) (Fin m) ℂ} {u : Fin n → ℂ} {lam : ℂ}
    (hu0 : u ≠ 0) (hu : vecMul u A = lam • u) (hB : vecMul u B = 0) :
    ¬ LinearSystems.IsControllable A B := by
  intro h
  obtain ⟨v, hv⟩ := h (star u)
  have hpow : ∀ k : ℕ, vecMul u (A ^ k) = lam ^ k • u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hu, smul_smul, pow_succ]
  have h0 : u ⬝ᵥ star u = 0 := by
    rw [hv, dotProduct_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [dotProduct_mulVec, ← vecMul_vecMul, hpow, smul_vecMul, hB, smul_zero, zero_dotProduct]
  exact hu0 (dotProduct_self_star_eq_zero.mp h0)

/-! ## Lemma 1: invariance -/

/-- `K⁺_lm` does not depend on the eigenvector scaling `r ↦ c r`, `u ↦ c⁻¹ u` of either mode. -/
@[tmio T, powerlib_foundation] theorem sumK_rescale (A₁ : Matrix ι ι ℂ) (ul rl um rm : ι → ℂ)
    {cl cm : ℂ} (hl : cl ≠ 0) (hm : cm ≠ 0) :
    sumK A₁ (cl⁻¹ • ul) (cl • rl) (cm⁻¹ • um) (cm • rm) = sumK A₁ ul rl um rm := by
  have hm' : conj cm ≠ 0 := (map_ne_zero _).mpr hm
  simp only [sumK, Element.pump_smul_smul, map_mul, map_inv₀, Complex.conj_conj]
  field_simp

/-- `K⁻_lm` does not depend on the eigenvector scaling `r ↦ c r`, `u ↦ c⁻¹ u` of either mode. -/
@[tmio T, powerlib_foundation] theorem diffK_rescale (A₁ : Matrix ι ι ℂ) (ul rl um rm : ι → ℂ)
    {cl cm : ℂ} (hl : cl ≠ 0) (hm : cm ≠ 0) :
    diffK A₁ (cl⁻¹ • ul) (cl • rl) (cm⁻¹ • um) (cm • rm) = diffK A₁ ul rl um rm := by
  simp only [diffK, Element.pumpBar_smul_smul]
  field_simp

omit [Fintype ι] in
/-- Entrywise conjugation of a scaled matrix. -/
@[tmio T, powerlib_foundation] private theorem map_conj_smul (A₁ : Matrix ι ι ℂ) (e : ℂ) :
    (e • A₁).map conj = conj e • A₁.map conj := by
  ext i j
  simp

/-- `A₁ ↦ e A₁` multiplies `K⁺` by `|e|²`. -/
@[tmio T, powerlib_foundation] theorem sumK_smul_matrix (A₁ : Matrix ι ι ℂ) (ul rl um rm : ι → ℂ)
    (e : ℂ) : sumK (e • A₁) ul rl um rm = ((‖e‖ ^ 2 : ℝ) : ℂ) * sumK A₁ ul rl um rm := by
  rw [sumK, sumK, (Element.pump_smul_matrix A₁ ul rm e).1, (Element.pump_smul_matrix A₁ um rl e).1,
    map_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

/-- `A₁ ↦ e A₁` multiplies `K⁻` by `|e|²` (`h ↦ e h`, `h̃ ↦ ē h̃`). -/
@[tmio T, powerlib_foundation] theorem diffK_smul_matrix (A₁ : Matrix ι ι ℂ)
    (ul rl um rm : ι → ℂ) (e : ℂ) :
    diffK (e • A₁) ul rl um rm = ((‖e‖ ^ 2 : ℝ) : ℂ) * diffK A₁ ul rl um rm := by
  rw [diffK, diffK, map_conj_smul, (Element.pump_smul_matrix A₁ ul rm e).2,
    (Element.pump_smul_matrix (A₁.map conj) um rl (conj e)).2, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj]
  ring

/-- Lemma 1, pump time origin: `A₁ ↦ e^{jθ} A₁` (`θ = ω_p t₀`) changes neither `K⁺` nor `K⁻`. -/
@[tmio T, powerlib_foundation] theorem K_time_shift (A₁ : Matrix ι ι ℂ) (ul rl um rm : ι → ℂ)
    (θ : ℝ) :
    sumK (exp (θ * I) • A₁) ul rl um rm = sumK A₁ ul rl um rm ∧
      diffK (exp (θ * I) • A₁) ul rl um rm = diffK A₁ ul rl um rm := by
  rw [sumK_smul_matrix, diffK_smul_matrix, Complex.norm_exp_ofReal_mul_I]
  simp

omit [Fintype ι] in
/-- Conjugation fixes a complexified real matrix. -/
@[tmio T, powerlib_foundation] private theorem map_conj_complexify (P : Matrix ι ι ℝ) :
    (Linear.complexify P).map conj = Linear.complexify P := by
  ext i j
  simp [Linear.complexify]

/-- `K⁻_lm` does not depend on real linear coordinates: `(P A₁ P⁻¹, u P⁻¹, P r)`. -/
@[tmio T, powerlib_foundation] theorem diffK_similar [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : IsUnit P) (A₁ : Matrix ι ι ℂ) (ul rl um rm : ι → ℂ) :
    diffK (Linear.complexify P * A₁ * Linear.complexify P⁻¹)
        (vecMul ul (Linear.complexify P⁻¹)) (Linear.complexify P *ᵥ rl)
        (vecMul um (Linear.complexify P⁻¹)) (Linear.complexify P *ᵥ rm) =
      diffK A₁ ul rl um rm := by
  have hinv : Linear.complexify P⁻¹ * Linear.complexify P = 1 :=
    Linear.complexify_mul_eq_one (Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP))
  have hc : (Linear.complexify P * A₁ * Linear.complexify P⁻¹).map conj =
      Linear.complexify P * A₁.map conj * Linear.complexify P⁻¹ := by
    rw [Matrix.map_mul, Matrix.map_mul, map_conj_complexify, map_conj_complexify]
  rw [diffK, diffK, hc, Element.pumpBar_similar hinv, Element.pumpBar_similar hinv]

/-- `K⁺_lm` does not depend on real linear coordinates: `(P A₁ P⁻¹, u P⁻¹, P r)`. -/
@[tmio T, powerlib_foundation] theorem sumK_similar [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : IsUnit P) (A₁ : Matrix ι ι ℂ) (ul rl um rm : ι → ℂ) :
    sumK (Linear.complexify P * A₁ * Linear.complexify P⁻¹)
        (vecMul ul (Linear.complexify P⁻¹)) (Linear.complexify P *ᵥ rl)
        (vecMul um (Linear.complexify P⁻¹)) (Linear.complexify P *ᵥ rm) =
      sumK A₁ ul rl um rm := by
  have hv :
      star (vecMul um (Linear.complexify P⁻¹)) = vecMul (star um) (Linear.complexify P⁻¹) := by
    funext i
    simp [vecMul, dotProduct, Linear.complexify]
  rw [sumK_eq_diffK_star, sumK_eq_diffK_star, hv, ← Modal.complexify_mulVec_star,
    diffK_similar hP]

/-! ## Element decomposition and modal projection -/

/-- Element decomposition of the difference coefficient: `h_lm = Σ_ik u_{l,i} (A₁)_ik r_{m,k}`,
the contributions of the vector `r̄_m`. -/
@[tmio T, powerlib_foundation] theorem sum_contribution_star (A₁ : Matrix ι ι ℂ) (u r : ι → ℂ) :
    ∑ i, ∑ k, contribution A₁ u (star r) i k = pumpBar A₁ u r := by
  rw [Element.sum_contribution, pump_star]

/-- Modal projection of the modulation `Re{A₁ e} = (e A₁ + ē Ā₁)/2` on a row `u` along a vector `v`:
`(e/2) u A₁ v + (ē/2) u Ā₁ v`. -/
@[tmio T, powerlib_foundation] theorem dotProduct_modulation (A₁ : Matrix ι ι ℂ) (u v : ι → ℂ)
    (e : ℂ) :
    u ⬝ᵥ (((1 / 2 : ℂ) • (e • A₁ + conj e • A₁.map conj)) *ᵥ v) =
      e / 2 * pumpBar A₁ u v + conj e / 2 * pumpBar (A₁.map conj) u v := by
  simp only [pumpBar, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    smul_eq_mul]
  ring

end powerlib.ParametricResonance.Combination
