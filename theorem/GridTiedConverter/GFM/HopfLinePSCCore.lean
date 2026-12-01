import theorem.GridTiedConverter.GFM.Line.PSC
import theorem.Dynamics.HopfDichotomy
import theorem.Dynamics.SaddleNodeReduction
import theorem.Dynamics.BTInstability

/-! # Hopf and fold points of power synchronization on a dynamic R–L line

Model boundary.
* The three-state power-synchronization (pure droop) law `Line.PSC` of
  `theorem/GridTiedConverter/GFM/Line/Model.lean`, unchanged: state `(δ, i_d, i_q) : State 3`,
  grid dq frame at `ω₀`, export-positive power, constant `E`, `δ̇ = K_p (P_ref − P_e)`,
  `L i̇ = E e^{jδ} − V − (R + jX) i`; no active-resistance damping loop, voltage loop, inner
  loops, PLL, delay or PWM. Read about a selected angle (`Line.PSC.Model`), translated so that
  the operating point `(δ*, i_s(δ*))` is the origin.
* Parameter range: every balanced physical model (`P(δ*) = P_ref`, `E, V, L, ω₀, K_p > 0`,
  `R ≥ 0`, any `δ* ∈ ℝ`) on the Hopf boundary of the monic characteristic cubic
  `s³ + a₂ s² + a₁ s + a₀` (`Line.PSC.coeff2` … `coeff0`): `a₂ a₁ = a₀` with `a₁, a₀ > 0`, where
  it factors as `(s² + a₁)(s + a₂)`, `a₂ > 0`: eigenvalues `±iω`, `ω² = a₁`, and the stable root
  `−a₂`. The boundary forces `R > 0`. The fold laws: every balanced physical model with `K = 0`;
  the membership theorems: every physical model, balanced or not.
* Notation: `σ = R/L`, `b = E/L`, `κ = K_p Q` (`Q = Q(δ*)`), `ν = K_p P_ref`, `ρ = σ² + ω₀²`; the
  angle term `t = ω₀ν − σκ = K_p E V sin δ*/L` (`Line.PSC.Model.angleShift`). On the boundary
  `a₂ = 2σ − κ`, `a₁ = ω² = ρ − 2σκ` and `K_p E b ω₀ = 2σ(ω² + κ²)`.
* The rotated frame: rotating the current by `−δ*` (`rotC`) carries the Jacobian and the second
  and third derivatives at the operating point to those of the angle `0` with `κ` and `ν` free;
  the coordinate invariance `NormalForm.LyapunovCoefficient.firstLyapunov_conj` carries `ℓ₁` back.
* Level: exact identities and signs for all parameters and every angle, and Lyapunov instability /
  local asymptotic stability of the operating point (LeanForControl's `Unstable`,
  `LocalAsymptoticStable`, `LyapunovStable`). The bifurcating cycles are private evidence of
  `theorem/GridTiedConverter/GFM/LinePSCHopfCycle.lean` at every Hopf point with `𝔅_P ≠ 0`
  (along the gain `K_p` where its transversality coefficient does not vanish, and along a
  direction of the `(K_p, V)` plane in general, `Dynamics.HopfCycle.exists_hopfCycle_of_branch`);
  their uniqueness and orbital stability are not proved. Not decided: the
  degenerate points `Line.PSC.Model.Degenerate` (located): the zeros of `𝔅_P` on the Hopf
  boundary and the fold points `K = 0` at a zero–Hopf point (`a₂ = 0`, eigenvalues `0, ±i√a₁`,
  or a triple zero). The Bogdanov–Takens gain `K_p D_line = 1` (`a₁ = 0`, a double zero) is
  decided where `a₂ ≠ 0`; the zero–Hopf points with `a₁ > 0` are decided in
  `theorem/GridTiedConverter/GFM/LinePSCZeroHopf.lean`, and the membership with only the triple
  zero and the Bautin-type points left is `theorem/GridTiedConverter/GFM/LinePSCMembership.lean`.
* The fold `a₀ = K_p ρ K = 0` (`K = 0`, a zero eigenvalue): there `Q = E² X/|Z|²`,
  `det(sI − J) = s (s² + a₂ s + a₁)` and `a₁ = ρ (1 − K_p D_line)`,
  `D_line = 2E²RXL/|Z|⁴` (`Line.Network.Dline`); the null vectors are the tangent
  `(1, i_s'(δ*))` of the quasi-steady set and its left partner normalised by `1 − K_p D_line`;
  at `K_p D_line = 1` the Jordan chain `q₁ = (0, −j L E e^{jδ*}/(R + jX)²)` and the left vector
  normalised by `a₂/ρ`, `a₂ = (3R² − X²)/(2RL)` there.

Source: the four-state template `theorem/GridTiedConverter/GFM/HopfLyapunovCurrent.lean` (same
method); Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §3.5 and §5.4
(`NormalForm.LyapunovCoefficient.firstLyapunov`); Carr, *Applications of Centre Manifold Theory*
(1981), §2.4. The closed form was derived with SymPy in exact rational arithmetic in the rotated
frame (Gröbner reduction modulo the boundary relations, factorisation over `ℚ`; untrusted
discovery); every identity is proved here by `linear_combination` with its polynomial
certificate. The family laws are `theorem/Dynamics/HopfDichotomy.lean`. The fold: the
saddle-node law `Dynamics.CenterManifold.unstable_of_foldCoeff_ne_zero_of_charpoly`
(`theorem/Dynamics/SaddleNodeReduction.lean`; Kuznetsov, §3.2 and §5.4, the fold coefficient
`a = ½⟨p, B(q, q)⟩`), as for `Line.VSM` in `theorem/GridTiedConverter/GFM/HopfLineMembership.lean`;
the Bogdanov–Takens law `NormalForm.BogdanovTakens.IsBTChain.unstable_of_coeffA_ne_zero`
(`theorem/Dynamics/BTInstability.lean`; Kuznetsov, §8.4, §8.7); the null pair, the chain and the
coefficients were derived with SymPy (untrusted) and are proved here by `field_simp` and
`linear_combination`.

Results.
* The field in pieces (`Line.PSC.field_eq_pieces`, `Line.PSC.affinePart`, `Line.PSC.constPart`);
  the derivatives at any state `Line.PSC.bilinC_field_eq`, `Line.PSC.trilinC_field_eq` (generic
  laws `bilinC_ridge`, `bilinC_prodRidge`, `trilinC_ridge`, `trilinC_prodRidge`) and at the
  operating point `Line.PSC.Model.bilinC_field`, `Line.PSC.Model.trilinC_field`,
  `Line.PSC.Model.jacobianC_field`, `Line.PSC.Model.jac_eq`, `Line.PSC.Model.analyticAt_field`.
* `Line.PSC.Model.coeff_atoms`, `Line.PSC.Model.R_pos_of_boundary`,
  `Line.PSC.Model.freq_relations_of_boundary`; `Line.PSC.Model.charpoly_eq_of_boundary` (the
  factorization `(s² + a₁)(s + a₂)`), `Line.PSC.Model.sq_freq_of_isCriticalPair`,
  `Line.PSC.Model.exists_charpoly_factor_of_boundary`,
  `Line.PSC.Model.exists_isCriticalPair_of_boundary` (`ℓ₁` is defined at every boundary point),
  `Line.PSC.Model.sign_firstLyapunov_eq_of_boundary` (its sign does not depend on the pair).
* The critical pair at every angle: `Line.PSC.rotC`, `Line.PSC.critVecQ`, `Line.PSC.critVecL`,
  `Line.PSC.critPairing`, `Line.PSC.Model.critQ`, `Line.PSC.Model.critP`,
  `Line.PSC.Model.isCriticalPair_crit`; the angle term `Line.PSC.Model.angleShift`,
  `Line.PSC.Model.angleShift_eq`.
* **`ℓ₁` in closed form at every angle**: `Line.PSC.Model.firstLyapunov_crit`,
  `ℓ₁ = −4σ³(κ² + ω²) 𝔅_P(κ, σ, ω₀, t)/(ω³ ω₀² a₂ (a₂² + ω²)(a₂² + 4ω²))` with the Bautin form
  `𝔅_P = 𝔊_P t (t − 2a₁) + a₂ a₁² ℌ_P` (`Line.PSC.bautinForm`, `Line.PSC.bautinG` of degree 5,
  `Line.PSC.bautinH` of degree 4, polynomials in `(κ, σ, ω₀)`).
* **The symbolic boundary between sub- and supercritical at every angle**:
  `Line.PSC.Model.sign_firstLyapunov_crit` (every critical pair:
  `sign ℓ₁ = −sign 𝔅_P(K_p Q, R/L, ω₀, t)`). The degenerate (Bautin-type) points of the boundary
  are therefore exactly the zeros of `𝔅_P`: located, not decided in general (the second
  Lyapunov coefficient decides a point, `theorem/GridTiedConverter/GFM/HopfBautinPSC.lean`).
* Witnesses on the unit line `E = 1`, `R = L = ω₀ = 1` at `δ* = 0` (`Line.PSC.unitLine V K_p`,
  `t = 0`, `𝔅_P = a₂ a₁² ℌ_P(K_p Q, 1, 1)`): the zero-load model at the critical gain `K_p = 4`
  (`𝔅_P = 64`), the model `V = 20/17`, `K_p = 34` (`κ = −3`, `𝔅_P = −69440`) and an exact
  degenerate point `V = 6/5`, `K_p = 20` (`κ = −2`, `ℌ_P(−2, 1, 1) = 0`;
  `Line.PSC.unitLine_bautin_firstLyapunov`: a critical pair exists and every critical pair has
  `ℓ₁ = 0`; decided unstable by the second Lyapunov coefficient `ℓ₂ = 51200√6/77 > 0` in
  `theorem/GridTiedConverter/GFM/HopfBautinPSC.lean`, `Line.PSC.unitLine_bautin_mem_den_unstable`).
* The fold data at every angle: the tangent `Line.PSC.Model.foldQ` and the left null vector
  `Line.PSC.Model.foldP`, `Line.PSC.Model.coeff_fold` (at `K = 0`: `Q = E² X/|Z|²`,
  `a₁ = ρ (1 − K_p D_line)`), `Line.PSC.Model.isNullPair_fold` (a normalised null pair at `K = 0`,
  `K_p D_line ≠ 1`), `Line.PSC.Model.charpoly_fold` (`s (s² + a₂ s + a₁)`) and
  `Line.PSC.Model.foldCoeff_fold`: the fold coefficient in closed form,
  `a = K_p (P(δ*) − c₀)/(2 (1 − K_p D_line))`, `c₀ = E² R/|Z|²`; at a fold `P(δ*) − c₀ = ± A ≠ 0`,
  so the fold coefficient vanishes nowhere on the fold off `K_p D_line = 1`
  (`Line.PSC.Model.foldCoeff_fold_ne_zero`); through the unnormalised left vector
  `Line.PSC.Model.foldPu` (`Line.PSC.Model.jac_mulVec_foldQ`, `Line.PSC.Model.vecMul_foldPu_jac`,
  `Line.PSC.Model.inner_foldPu_bilin`: `⟨p_u, B(q, q)⟩ = K_p (P(δ*) − c₀)` at every angle).
* The Bogdanov–Takens gain `K_p D_line = 1`: `Line.PSC.Model.btChain`,
  `Line.PSC.Model.jac_mulVec_btChain` (`J q₁ = q₀`), `Line.PSC.Model.foldPu_dot_btChain_eq`
  (`⟨p_u, q₁⟩ = K_p E² L² X (3R² − X²)/|Z|⁶`), `Line.PSC.Model.foldPu_dot_btChain`
  (`ρ ⟨p_u, q₁⟩ = a₂`), `Line.PSC.Model.eq_smul_foldQ_of_mulVec_eq_zero` (one-dimensional
  kernel), `Line.PSC.Model.btLeft`, `Line.PSC.Model.exists_isBTChain_of_bt` (the normalised chain
  for `a₂ ≠ 0`) and `Line.PSC.Model.coeffA_bt`: `a = K_p ρ (P(δ*) − c₀)/(2 a₂)`, which never
  vanishes at a fold (no codimension-three point `a = 0`).
* `Line.PSC.Model.Degenerate`: the degenerate balanced points still undecided: the fold points with
  `a₁ ≥ 0` and `a₂ = 0` (zero–Hopf, or the triple zero at `K_p D_line = 1`, `X² = 3R²`), and the
  zeros of `𝔅_P` on the Hopf boundary.

Family and connection conclusions.
No new family: connection conclusions on `Line.PSC.family`.
* `Line.PSC.mem_den_unstable_of_firstLyapunov_pos` and
  `Line.PSC.mem_den_locallyAsymptoticallyStable_of_firstLyapunov_neg`: the family laws at a Hopf
  point of the cubic (centre-manifold reduction, analytic field).
* `Line.PSC.mem_den_locallyAsymptoticallyStable_of_bautinForm_pos` (`𝔅_P > 0`: supercritical)
  and `Line.PSC.mem_den_unstable_of_bautinForm_neg` (`𝔅_P < 0`: subcritical), for every balanced
  physical model on the Hopf boundary with `a₁, a₀ > 0`, at every operating angle.
* `Line.PSC.unitLine_critGain_mem_den_locallyAsymptoticallyStable` (supercritical at the critical
  gain) and `Line.PSC.unitLine_subcritical_mem_den_unstable`; hence neither the local asymptotic
  nor the instability translation of `Line.PSC.family` is exact within physical models
  (`Line.PSC.not_exactUnder_locallyAsymptoticallyStable`, `Line.PSC.not_exactUnder_unstable`).
* **`Line.PSC.mem_den_unstable_of_fold`** (the fold is a saddle-node): a balanced physical model
  at `K = 0` with `a₁, a₂ > 0` is unstable; **`Line.PSC.mem_den_unstable_of_fold_of_ne`** (the
  fold decided): at `K = 0` with `a₁ ≠ 0` and `a₂ ≠ 0` it is unstable (a strict Routh violation,
  or the saddle-node law).
* **`Line.PSC.mem_den_unstable_of_bt`** (the Bogdanov–Takens point is a cusp): a balanced
  physical model at `K = 0` with `K_p D_line = 1` and `a₂ > 0` is unstable;
  **`Line.PSC.mem_den_unstable_of_fold_of_coeff2_ne`** (the fold decided off the zero–Hopf
  points): at `K = 0` with `a₂ ≠ 0` it is unstable.
* **`Line.PSC.mem_den_locallyAsymptoticallyStable_iff`** and
  **`Line.PSC.mem_den_lyapunovStable_iff`** (complete membership off the degenerate set, the
  counterpart of `GFL.RatePLL.mem_den_locallyAsymptoticallyStable_iff`): a physical model is
  locally asymptotically stable, equivalently Lyapunov stable, iff it is balanced and either
  meets the strict cubic Routh conditions or lies on the Hopf boundary with `𝔅_P > 0`; every
  other non-degenerate physical model is unstable or not an equilibrium.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace PSC
open Complex Matrix Polynomial
open powerlib.Dynamics (State coord)
open powerlib.NormalForm.LyapunovCoefficient

/-! ## The field in pieces and its derivatives at any state -/

section Pieces

variable (g : PSC)

/-- The affine part of the field. -/
def affinePart : State 3 →L[ℝ] State 3 :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
    !![0, 0, 0; 0, -g.R / g.L, g.X / g.L; 0, -g.X / g.L, -g.R / g.L]

/-- The constant part of the field. -/
def constPart : State 3 := WithLp.toLp 2 ![g.Kp * g.Pref, -g.V / g.L, 0]

/-- The field as an affine field plus four one-nonlinearity terms. Static evidence on the
model. -/
@[tmio M, powerlib_domain] theorem field_eq_pieces :
    g.field =
      ridge g.affinePart g.constPart (coord 0) (fun t => g.E / g.L * Real.cos t)
          (EuclideanSpace.single 1 1) +
        ridge 0 0 (coord 0) (fun t => g.E / g.L * Real.sin t) (EuclideanSpace.single 2 1) +
        prodRidge (coord 0) (coord 1) Real.cos ((-(g.Kp * g.E)) • EuclideanSpace.single 0 1) +
        prodRidge (coord 0) (coord 2) Real.sin ((-(g.Kp * g.E)) • EuclideanSpace.single 0 1) := by
  funext x
  ext i
  fin_cases i <;>
    simp [field, ridge, prodRidge, affinePart, constPart, Dynamics.toEuclideanCLM_apply,
      Fin.sum_univ_three, Network.power_eq, Network.rateD, Network.rateQ] <;>
    ring

@[tmio M, powerlib_domain] private theorem pc_cos_chain (c : ℝ) :
    (∀ t, HasDerivAt (fun t => c * Real.cos t) (-(c * Real.sin t)) t) ∧
    (∀ t, HasDerivAt (fun t => -(c * Real.sin t)) (-(c * Real.cos t)) t) ∧
    (∀ t, HasDerivAt (fun t => -(c * Real.cos t)) (c * Real.sin t) t) :=
  ⟨fun t => ((Real.hasDerivAt_cos t).const_mul c).congr_deriv (by ring),
    fun t => ((Real.hasDerivAt_sin t).const_mul c).neg,
    fun t => ((Real.hasDerivAt_cos t).const_mul c).neg.congr_deriv (by ring)⟩

@[tmio M, powerlib_domain] private theorem pc_sin_chain (c : ℝ) :
    (∀ t, HasDerivAt (fun t => c * Real.sin t) (c * Real.cos t) t) ∧
    (∀ t, HasDerivAt (fun t => c * Real.cos t) (-(c * Real.sin t)) t) ∧
    (∀ t, HasDerivAt (fun t => -(c * Real.sin t)) (-(c * Real.cos t)) t) :=
  ⟨fun t => (Real.hasDerivAt_sin t).const_mul c,
    fun t => ((Real.hasDerivAt_cos t).const_mul c).congr_deriv (by ring),
    fun t => ((Real.hasDerivAt_sin t).const_mul c).neg⟩

@[tmio M, powerlib_domain] private theorem pc_contDiff_pieces :
    ContDiff ℝ 3 (ridge g.affinePart g.constPart (coord (n := 3) 0)
        (fun t => g.E / g.L * Real.cos t) (EuclideanSpace.single 1 1)) ∧
    ContDiff ℝ 3 (ridge 0 0 (coord (n := 3) 0) (fun t => g.E / g.L * Real.sin t)
        (EuclideanSpace.single 2 1)) ∧
    ContDiff ℝ 3 (prodRidge (coord (n := 3) 0) (coord (n := 3) 1) Real.cos
        ((-(g.Kp * g.E)) • EuclideanSpace.single 0 1)) ∧
    ContDiff ℝ 3 (prodRidge (coord (n := 3) 0) (coord (n := 3) 2) Real.sin
        ((-(g.Kp * g.E)) • EuclideanSpace.single 0 1)) :=
  ⟨contDiff_ridge _ _ _ _ (by fun_prop), contDiff_ridge _ _ _ _ (by fun_prop),
    contDiff_prodRidge _ _ _ Real.contDiff_cos, contDiff_prodRidge _ _ _ Real.contDiff_sin⟩

/-- **The second derivative at any state** `x₀` (angle `δ = x₀ 0`):
`B(u, w) = (K_p P_e u₀w₀ + K_p E (sin δ (u₀w₁ + u₁w₀) − cos δ (u₀w₂ + u₂w₀)),
−(E/L) cos δ u₀w₀, −(E/L) sin δ u₀w₀)`, `P_e` the exported power at `x₀` (generic laws
`bilinC_ridge`, `bilinC_prodRidge`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem bilinC_field_eq (x₀ : State 3) (u w : Fin 3 → ℂ) :
    bilinC g.field x₀ u w =
      ![((g.Kp * g.power (x₀ 0) (x₀ 1) (x₀ 2) : ℝ) : ℂ) * (u 0 * w 0) +
          ((g.Kp * g.E * Real.sin (x₀ 0) : ℝ) : ℂ) * (u 0 * w 1 + u 1 * w 0) -
          ((g.Kp * g.E * Real.cos (x₀ 0) : ℝ) : ℂ) * (u 0 * w 2 + u 2 * w 0),
        -((g.E / g.L * Real.cos (x₀ 0) : ℝ) : ℂ) * (u 0 * w 0),
        -((g.E / g.L * Real.sin (x₀ 0) : ℝ) : ℂ) * (u 0 * w 0)] := by
  obtain ⟨c1, c2, c3, c4⟩ := pc_contDiff_pieces g
  have k2 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  rw [field_eq_pieces, bilinC_add, bilinC_add, bilinC_add,
    bilinC_ridge _ _ _ _ (by fun_prop), bilinC_ridge _ _ _ _ (by fun_prop),
    bilinC_prodRidge _ _ _ Real.contDiff_cos Real.hasDerivAt_cos
      (fun t => (Real.hasDerivAt_sin t).neg),
    bilinC_prodRidge _ _ _ Real.contDiff_sin Real.hasDerivAt_sin Real.hasDerivAt_cos,
    (iteratedDeriv_of_hasDerivAt (pc_cos_chain _).1 (pc_cos_chain _).2.1
      (pc_cos_chain _).2.2 _).2.1,
    (iteratedDeriv_of_hasDerivAt (pc_sin_chain _).1 (pc_sin_chain _).2.1
      (pc_sin_chain _).2.2 _).2.1]
  · ext i
    fin_cases i <;> simp [toC, Network.power_eq] <;> ring
  all_goals first | exact c1.of_le k2 | exact c2.of_le k2 | exact c3.of_le k2 |
    exact c4.of_le k2 | exact (c1.add c2).of_le k2 | exact ((c1.add c2).add c3).of_le k2

/-- **The third derivative at any state** `x₀` (angle `δ = x₀ 0`):
`C(u, w, z) = (K_p E (cos δ Σ₁ + sin δ Σ₂) − K_p Q_e u₀w₀z₀, (E/L) sin δ u₀w₀z₀,
−(E/L) cos δ u₀w₀z₀)`, `Σₖ = u₀w₀zₖ + u₀wₖz₀ + uₖw₀z₀`, `Q_e` the reactive power at `x₀`.
Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem trilinC_field_eq (x₀ : State 3) (u w z : Fin 3 → ℂ) :
    trilinC g.field x₀ u w z =
      ![((g.Kp * g.E * Real.cos (x₀ 0) : ℝ) : ℂ) *
            (u 0 * w 0 * z 1 + u 0 * w 1 * z 0 + u 1 * w 0 * z 0) +
          ((g.Kp * g.E * Real.sin (x₀ 0) : ℝ) : ℂ) *
            (u 0 * w 0 * z 2 + u 0 * w 2 * z 0 + u 2 * w 0 * z 0) -
          ((g.Kp * g.reactive (x₀ 0) (x₀ 1) (x₀ 2) : ℝ) : ℂ) * (u 0 * w 0 * z 0),
        ((g.E / g.L * Real.sin (x₀ 0) : ℝ) : ℂ) * (u 0 * w 0 * z 0),
        -((g.E / g.L * Real.cos (x₀ 0) : ℝ) : ℂ) * (u 0 * w 0 * z 0)] := by
  obtain ⟨c1, c2, c3, c4⟩ := pc_contDiff_pieces g
  rw [field_eq_pieces, trilinC_add, trilinC_add, trilinC_add,
    trilinC_ridge _ _ _ _ (by fun_prop), trilinC_ridge _ _ _ _ (by fun_prop),
    trilinC_prodRidge _ _ _ Real.contDiff_cos (Real.hasDerivAt_cos)
      (fun t => (Real.hasDerivAt_sin t).neg)
      (fun t => (Real.hasDerivAt_cos t).neg.congr_deriv (neg_neg _)),
    trilinC_prodRidge _ _ _ Real.contDiff_sin Real.hasDerivAt_sin Real.hasDerivAt_cos
      (fun t => (Real.hasDerivAt_sin t).neg),
    (iteratedDeriv_of_hasDerivAt (pc_cos_chain _).1 (pc_cos_chain _).2.1
      (pc_cos_chain _).2.2 _).2.2,
    (iteratedDeriv_of_hasDerivAt (pc_sin_chain _).1 (pc_sin_chain _).2.1
      (pc_sin_chain _).2.2 _).2.2]
  · ext i
    fin_cases i <;> simp [toC, Network.reactive_eq] <;> ring
  all_goals first | exact c1 | exact c2 | exact c3 | exact c4 | exact c1.add c2 |
    exact (c1.add c2).add c3

end Pieces

/-! ## The model at its operating point -/

@[tmio M, powerlib_domain] private theorem model_hess (m : Model) :
    hess m.field 0 = hess m.g.field m.point := by
  funext k i j
  show iteratedFDeriv ℝ 2 (fun z => m.g.field (z + m.point)) 0 _ _ = _
  simp only [iteratedFDeriv_comp_add_right, zero_add, hess]

@[tmio M, powerlib_domain] private theorem model_third (m : Model) :
    third m.field 0 = third m.g.field m.point := by
  funext k i j l
  show iteratedFDeriv ℝ 3 (fun z => m.g.field (z + m.point)) 0 _ _ = _
  simp only [iteratedFDeriv_comp_add_right, zero_add, third]

@[tmio M, powerlib_domain] private theorem model_point (m : Model) :
    m.point 0 = m.δ ∧ m.point 1 = (m.g.is m.δ).re ∧ m.point 2 = (m.g.is m.δ).im := by
  simp [Model.point, qss]

/-- **The second derivative of the model field at the operating point**, at every angle `δ*`
(`bilinC_field_eq` at `(δ*, i_s(δ*))`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.bilinC_field (m : Model) (u w : Fin 3 → ℂ) :
    bilinC m.field 0 u w =
      ![((m.g.Kp * m.g.qssPower m.δ : ℝ) : ℂ) * (u 0 * w 0) +
          ((m.g.Kp * m.g.E * Real.sin m.δ : ℝ) : ℂ) * (u 0 * w 1 + u 1 * w 0) -
          ((m.g.Kp * m.g.E * Real.cos m.δ : ℝ) : ℂ) * (u 0 * w 2 + u 2 * w 0),
        -((m.g.E / m.g.L * Real.cos m.δ : ℝ) : ℂ) * (u 0 * w 0),
        -((m.g.E / m.g.L * Real.sin m.δ : ℝ) : ℂ) * (u 0 * w 0)] := by
  obtain ⟨p0, p1, p2⟩ := model_point m
  have h : bilinC m.field 0 = bilinC m.g.field m.point := by
    unfold bilinC
    rw [model_hess]
  rw [h, bilinC_field_eq, p0, p1, p2]
  rfl

/-- **The third derivative of the model field at the operating point**, at every angle `δ*`
(`trilinC_field_eq`; `Q = Q(δ*)`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.trilinC_field (m : Model) (u w z : Fin 3 → ℂ) :
    trilinC m.field 0 u w z =
      ![((m.g.Kp * m.g.E * Real.cos m.δ : ℝ) : ℂ) *
            (u 0 * w 0 * z 1 + u 0 * w 1 * z 0 + u 1 * w 0 * z 0) +
          ((m.g.Kp * m.g.E * Real.sin m.δ : ℝ) : ℂ) *
            (u 0 * w 0 * z 2 + u 0 * w 2 * z 0 + u 2 * w 0 * z 0) -
          ((m.g.Kp * m.Q : ℝ) : ℂ) * (u 0 * w 0 * z 0),
        ((m.g.E / m.g.L * Real.sin m.δ : ℝ) : ℂ) * (u 0 * w 0 * z 0),
        -((m.g.E / m.g.L * Real.cos m.δ : ℝ) : ℂ) * (u 0 * w 0 * z 0)] := by
  obtain ⟨p0, p1, p2⟩ := model_point m
  have h : trilinC m.field 0 = trilinC m.g.field m.point := by
    unfold trilinC
    rw [model_third]
  rw [h, trilinC_field_eq, p0, p1, p2]
  rfl

/-- The complexified Jacobian of the model field at the operating point is that of `Model.jac`.
Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.jacobianC_field (m : Model) :
    jacobianC m.field 0 = Linear.complexify m.jac := by
  have h : fderiv ℝ m.field 0 = Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) m.jac := by
    rw [show m.field = fun z => m.g.field (z + m.point) from rfl, fderiv_comp_add_right,
      zero_add, m.fderiv_point]
  rw [jacobianC, h, cmat_toEuclideanCLM]
  rfl

/-- The model field is analytic at the operating point (`sin`, `cos` and polynomials). Static
evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.analyticAt_field (m : Model) :
    AnalyticAt ℝ m.field 0 := by
  have h : ContDiff ℝ (⊤ : WithTop ℕ∞) m.field :=
    (m.g.contDiff_field (k := ⊤)).comp (contDiff_id.add contDiff_const)
  exact h.contDiffAt.analyticAt

/-- **The Jacobian at the operating point** at every angle `δ*` (`X/L = ω₀`). Static evidence on
the model. -/
@[tmio M, powerlib_domain] theorem Model.jac_eq (m : Model) (hL : m.g.L ≠ 0) :
    m.jac = !![m.g.Kp * m.Q, -(m.g.Kp * (m.g.E * Real.cos m.δ)),
        -(m.g.Kp * (m.g.E * Real.sin m.δ));
      -(m.g.E * Real.sin m.δ) / m.g.L, -m.g.R / m.g.L, m.g.ω0;
      m.g.E * Real.cos m.δ / m.g.L, -m.g.ω0, -m.g.R / m.g.L] := by
  have hX : m.g.X / m.g.L = m.g.ω0 := by simp only [Network.X]; field_simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Model.jac, jacobian, Model.Q, Network.qssReactive, hX, neg_div]

/-- **The monic coefficients in the atoms** `b = E/L`, `σ = R/L`, `κ = K_p Q`: `a₂ = 2σ − κ`,
`a₁ = σ² + ω₀² − 2σκ`, `a₀ = K_p E b ω₀ − κ(σ² + ω₀²)`, at every operating angle. Static
evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.coeff_atoms (m : Model) (hL : m.g.L ≠ 0) :
    m.g.coeff2 m.Q = 2 * (m.g.R / m.g.L) - m.g.Kp * m.Q ∧
      m.g.coeff1 m.Q = (m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2 - 2 * (m.g.R / m.g.L) * (m.g.Kp * m.Q) ∧
      m.g.coeff0 m.Q = m.g.Kp * m.g.E * (m.g.E / m.g.L) * m.g.ω0 -
        m.g.Kp * m.Q * ((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals simp only [coeff2, coeff1, coeff0, Network.ρ, Network.σ, Network.X]
  all_goals field_simp

/-- **The boundary forces a resistive line**: a physical model on the Hopf boundary
`a₂ a₁ = a₀` has `R > 0` (the lossless Routh gap is `−K_p E² X/L² < 0`,
`Line.PSC.routhGap_of_lossless`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.R_pos_of_boundary {m : Model} (hp : Meets m .physical)
    (hH : m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q) : 0 < m.g.R := by
  obtain ⟨hN, hK⟩ := hp
  rcases hN.R.lt_or_eq with hR | hR
  · exact hR
  · exfalso
    have h := m.g.routhGap_of_lossless hR.symm m.Q
    rw [hH, sub_self] at h
    have hX := hN.X_pos
    have hE := hN.E
    have hL := hN.L
    have : 0 < m.g.Kp * (m.g.E ^ 2 * m.g.X / m.g.L ^ 2) := by positivity
    linarith

/-- **The frequency relations**: at `ω² = a₁` a physical model on the Hopf boundary satisfies
`ω² = σ² + ω₀² − 2σκ` and `K_p E b ω₀ = 2σ(ω² + κ²)` (`b = E/L`, `σ = R/L`, `κ = K_p Q`), at
every operating angle. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.freq_relations_of_boundary {m : Model} {ω : ℝ}
    (hp : Meets m .physical) (hH : m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q)
    (hω2 : ω ^ 2 = m.g.coeff1 m.Q) :
    ω ^ 2 = (m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2 - 2 * (m.g.R / m.g.L) * (m.g.Kp * m.Q) ∧
      m.g.Kp * m.g.E * (m.g.E / m.g.L) * m.g.ω0 =
        2 * (m.g.R / m.g.L) * (ω ^ 2 + (m.g.Kp * m.Q) ^ 2) := by
  obtain ⟨h2, h1, h0⟩ := m.coeff_atoms hp.1.L.ne'
  rw [h1] at hω2
  refine ⟨hω2, ?_⟩
  rw [h2, h1, h0] at hH
  linear_combination -hH - 2 * (m.g.R / m.g.L) * hω2

/-! ## The characteristic polynomial on the Hopf boundary -/

/-- **The cubic factors on its Hopf boundary**: if `a₂ a₁ = a₀`,
`det(sI − J) = (s² + a₁)(s + a₂)`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.charpoly_eq_of_boundary (m : Model)
    (hH : m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q) :
    (jacobianC m.field 0).charpoly =
      (X ^ 2 + C ((m.g.coeff1 m.Q : ℝ) : ℂ)) * (X + C ((m.g.coeff2 m.Q : ℝ) : ℂ)) := by
  refine Polynomial.funext fun s => ?_
  rw [m.jacobianC_field, ← Linear.det_characteristicMatrix_eq_eval, m.det_characteristicMatrix]
  have hk : ((m.g.coeff0 m.Q : ℝ) : ℂ) = ((m.g.coeff2 m.Q * m.g.coeff1 m.Q : ℝ) : ℂ) := by
    rw [hH]
  simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C]
  rw [hk]
  push_cast
  ring

/-- **The frequency of a critical pair**: `iω` is a root of the cubic, so its imaginary part
`ω (a₁ − ω²)` vanishes and `ω² = a₁`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.sq_freq_of_isCriticalPair (m : Model) {ω : ℝ}
    {q p : Fin 3 → ℂ} (hcp : IsCriticalPair m.field 0 ω q p) : ω ^ 2 = m.g.coeff1 m.Q := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    have h := hcp.normalized
    simp at h
  have hdet := (Linear.det_characteristicMatrix_eq_zero_iff_exists_eigenpair m.jac
    ((ω : ℂ) * I)).mpr ⟨q, hq0, by rw [← m.jacobianC_field]; exact hcp.right⟩
  rw [m.det_characteristicMatrix] at hdet
  have him := congrArg Complex.im hdet
  simp [pow_succ, Complex.mul_im, Complex.mul_re] at him
  have hω := hcp.freq_pos
  have h : ω * (m.g.coeff1 m.Q - ω ^ 2) = 0 := by linear_combination him
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h hω.ne'
  · linarith

/-- On the Hopf boundary with `a₁ > 0`, `a₂ > 0`, at a frequency with `ω² = a₁`, the
characteristic polynomial is `(s² + ω²)(s + a₂)` with the stable root `−a₂`. Static evidence on
the model. -/
@[tmio M, powerlib_domain] theorem Model.exists_charpoly_factor_of_boundary (m : Model)
    (h2 : 0 < m.g.coeff2 m.Q) (hH : m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q)
    {ω : ℝ} (hω2 : ω ^ 2 = m.g.coeff1 m.Q) :
    ∃ r : ℂ[X], (jacobianC m.field 0).charpoly = (X ^ 2 + C ((ω : ℂ) ^ 2)) * r ∧
      ∀ s : ℂ, r.eval s = 0 → s.re < 0 := by
  have hchar := m.charpoly_eq_of_boundary hH
  rw [← hω2, Complex.ofReal_pow] at hchar
  refine ⟨_, hchar, fun s hs => ?_⟩
  simp only [eval_add, eval_X, eval_C] at hs
  have hs' : s = -((m.g.coeff2 m.Q : ℝ) : ℂ) := by linear_combination hs
  rw [hs']
  simp [h2]

@[tmio M, powerlib_domain] theorem coeff2_pos_of_boundary {m : Model}
    (h1 : 0 < m.g.coeff1 m.Q) (h0 : 0 < m.g.coeff0 m.Q)
    (hH : m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q) : 0 < m.g.coeff2 m.Q := by
  by_contra h
  push Not at h
  nlinarith

/-- **`ℓ₁` is defined at every boundary point**: a balanced physical model on the Hopf boundary
(`a₁, a₀ > 0`, `a₂ a₁ = a₀`) has a critical pair at the frequency `ω = √a₁`. Static evidence on
the model. -/
@[tmio M, powerlib_domain] theorem Model.exists_isCriticalPair_of_boundary (m : Model)
    (hp : Meets m .physical) (hb : Meets m .balanced) (h1 : 0 < m.g.coeff1 m.Q)
    (h0 : 0 < m.g.coeff0 m.Q) (hH : m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q) :
    ∃ q p : Fin 3 → ℂ, IsCriticalPair m.field 0 (Real.sqrt (m.g.coeff1 m.Q)) q p := by
  set ω := Real.sqrt (m.g.coeff1 m.Q) with hω
  have hω0 : 0 < ω := Real.sqrt_pos.mpr h1
  obtain ⟨r, hchar, hr⟩ := m.exists_charpoly_factor_of_boundary
    (coeff2_pos_of_boundary h1 h0 hH) hH (Real.sq_sqrt h1.le)
  obtain ⟨q, p, hc⟩ := Dynamics.CenterManifold.exists_isCritical_of_charpoly hω0 hchar hr
  have heq : m.field 0 = 0 := by
    have h := (m.field_point_eq_zero_iff hp.2.ne' hp.1.L.ne' hp.1.absSq_pos.ne').mpr hb
    simpa [Model.field] using h
  exact ⟨q, p, heq, hω0, hc.right, hc.left, hc.normalized⟩

/-- **The sign of `ℓ₁` is a property of the model**: on the Hopf boundary (`a₁, a₀ > 0`) all
critical pairs of the model field at the operating point give first Lyapunov coefficients of the
same sign. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.sign_firstLyapunov_eq_of_boundary (m : Model)
    (h1 : 0 < m.g.coeff1 m.Q) (h0 : 0 < m.g.coeff0 m.Q)
    (hH : m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q)
    {ω : ℝ} {q p q' p' : Fin 3 → ℂ} (hcp : IsCriticalPair m.field 0 ω q p)
    (hcp' : IsCriticalPair m.field 0 ω q' p') :
    SignType.sign (firstLyapunov m.field 0 ω q' p') =
      SignType.sign (firstLyapunov m.field 0 ω q p) := by
  obtain ⟨r, hchar, hr⟩ := m.exists_charpoly_factor_of_boundary
    (coeff2_pos_of_boundary h1 h0 hH) hH (m.sq_freq_of_isCriticalPair hcp)
  exact Dynamics.CenterManifold.sign_firstLyapunov_eq_of_charpoly hchar hr hcp hcp'

/-! ## The family laws at a Hopf point -/

/-- **Subcritical Hopf points are unstable**: a model on the Hopf boundary of the cubic
(`a₁, a₀ > 0`, `a₂ a₁ = a₀`) with a critical pair `(q, p)` of its field at the operating point
and `ℓ₁ = firstLyapunov > 0` is unstable (centre-manifold reduction,
`Dynamics.CenterManifold.unstable_of_firstLyapunov_pos_of_charpoly`; the stable root `−a₂`). -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable_of_firstLyapunov_pos (m : Model)
    (h1 : 0 < m.g.coeff1 m.Q) (h0 : 0 < m.g.coeff0 m.Q)
    (hH : m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q)
    {ω : ℝ} {q p : Fin 3 → ℂ} (hcp : IsCriticalPair m.field 0 ω q p)
    (hl : 0 < firstLyapunov m.field 0 ω q p) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  unfold TMIO.Statement
  rw [(connection_proof% family_isAutonomous.mem_den_flow)]
  change Unstable m.field 0
  obtain ⟨r, hchar, hr⟩ := m.exists_charpoly_factor_of_boundary
    (coeff2_pos_of_boundary h1 h0 hH) hH (m.sq_freq_of_isCriticalPair hcp)
  exact Dynamics.CenterManifold.unstable_of_firstLyapunov_pos_of_charpoly m.contDiff_field
    m.analyticAt_field hcp hchar hr hl

/-- **Supercritical Hopf points are locally asymptotically stable**: a model on the Hopf boundary
of the cubic with a critical pair whose `ℓ₁` is negative is locally asymptotically stable
(`Dynamics.CenterManifold.localAsymptoticStable_of_firstLyapunov_neg_of_charpoly`). -/
@[tmio TM, powerlib_domain] theorem mem_den_locallyAsymptoticallyStable_of_firstLyapunov_neg
    (m : Model) (h1 : 0 < m.g.coeff1 m.Q) (h0 : 0 < m.g.coeff0 m.Q)
    (hH : m.g.coeff2 m.Q * m.g.coeff1 m.Q = m.g.coeff0 m.Q)
    {ω : ℝ} {q p : Fin 3 → ℂ} (hcp : IsCriticalPair m.field 0 ω q p)
    (hl : firstLyapunov m.field 0 ω q p < 0) :
    connection% (m ∈ family.den (.flow .locallyAsymptoticallyStable)) := by
  unfold TMIO.Statement
  rw [(connection_proof% family_isAutonomous.mem_den_flow)]
  change LocalAsymptoticStable m.field 0
  obtain ⟨r, hchar, hr⟩ := m.exists_charpoly_factor_of_boundary
    (coeff2_pos_of_boundary h1 h0 hH) hH (m.sq_freq_of_isCriticalPair hcp)
  exact Dynamics.CenterManifold.localAsymptoticStable_of_firstLyapunov_neg_of_charpoly
    m.contDiff_field m.analyticAt_field hcp hchar hr hl

end PSC
end powerlib.GFM.Line
