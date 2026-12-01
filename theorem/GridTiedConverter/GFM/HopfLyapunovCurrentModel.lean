import theorem.GridTiedConverter.GFM.HopfLineInstability

/-! # The boundary between sub- and supercritical Hopf points of the VSM on a line, every angle

Model boundary.
* The four-state VSM `Line.VSM` of `theorem/GridTiedConverter/GFM/Line/Model.lean`, unchanged:
  state `(δ, ω, i_d, i_q) : State 4`, grid dq frame at `ω₀`, export-positive power, constant `E`,
  `M ω̇ = P_ref − P_e − D ω`, `L i̇ = E e^{jδ} − V − (R + jX) i`; no power filter, voltage loop,
  inner loops, PLL, delay or PWM. Read about a selected angle (`Line.VSM.Model`), translated so
  that the operating point is the origin.
* Every operating angle: every balanced physical model (`P(δ*) = P_ref`, `E, V, L, ω₀, M, D > 0`,
  `R ≥ 0`, any `δ* ∈ ℝ`) on the Hopf boundary `a₃a₂a₁ = a₁² + a₃²a₀` with `a₁, a₀ > 0`; `a₀ > 0`
  is the stable range of the angle, `K = P'(δ*) > 0` (`Line.VSM.Model.coeff0_eq`). The slice
  `δ* = 0` (`Line.VSM.angleZero E V R L ω₀ M D`, `P_ref = P(0) = E(E − V)R/|Z|²`, line current
  `(E − V)/Z`) and its zero-current instance `V = E`
  (`theorem/GridTiedConverter/GFM/HopfLyapunovSymbolic.lean`) are instances.
* Notation: `a = E/M`, `b = E/L`, `d = D/M`, `σ = R/L`, `κ = Q/M` (`Q = Q(δ*)`), `ν = P_ref/M`,
  `ρ = σ² + ω₀²`, the angle term `t = ω₀ν − σκ = E V sin δ*/(L M)`
  (`Line.VSM.Model.angleShift`). The monic quartic has `a₃ = 2σ + d`, `a₂ = ρ + 2σd − κ`,
  `a₁ = dρ − 2σκ`, `a₀ = abω₀ − κρ` (`Line.VSM.Model.coeff_atoms`). The angle enters only
  through `κ` and `t`, that is through `P(δ*)` and `K = P'(δ*)` (`Q = E²X/|Z|² − K`,
  `Line.Network.syncCoeff_add_qssReactive`; `P'' = c₀ − P`, `P''' = −K`).
* The rotated frame: rotating the current by `−δ*` (`i' = e^{−jδ*} i`, `rotC`) carries the
  Jacobian and the second and third derivatives at the operating point to those of the angle `0`
  with `κ = Q/M` and the second-derivative coefficient `ν = P_ref/M` free (`νω₀ = σκ`, `t = 0`
  exactly at `δ* = 0`); the coordinate invariance
  `NormalForm.LyapunovCoefficient.firstLyapunov_conj` carries `ℓ₁` back.
* Level: exact identities and signs for all parameters and every angle, and Lyapunov
  instability / local asymptotic stability of the operating point (LeanForControl's `Unstable`,
  `LocalAsymptoticStable`). The bifurcating cycles, at every angle, are
  `theorem/GridTiedConverter/GFM/LineVSMHopfCycle.lean`: at the critical pair below the
  transversality coefficient along the damping is `τ = −2σ 𝔗/(M(a₁a₃³ + (a₂a₃ − 2a₁)²))`,
  `𝔗(D/M, R/L, ω₀, Q/M)` the transversality form (`Line.VSM.Model.paramTrace_crit`;
  `sign τ = −sign 𝔗`,
  `Line.VSM.Model.sign_paramTrace_crit`; `τ < 0` for `D/M ≤ 2R/L`, no fixed sign otherwise), and
  along the inverse inertia `1/M ↦ 1/M + μ` the coefficient `τ_M` has the sign of the inertia
  form `𝔍 = ω₀² − σ² − σd + κ` (`Line.VSM.Model.sign_paramTrace_inert_crit`); `𝔗` and `𝔍` never
  vanish together (`Line.VSM.transForm_eq_inertForm`), so the cycles of
  `Dynamics.HopfCycle.exists_hopfCycle` exist at every boundary point with `𝔅_δ ≠ 0`, along the
  damping if `𝔗 ≠ 0` and along the inverse inertia if `𝔗 = 0` (private evidence
  `Line.VSM.Model.exists_hopfCycle_of_bautinFormAngle_ne`). Not stated: uniqueness and orbital
  stability of the cycles, the degenerate points `𝔅_δ = 0` themselves.

Source: study note `gfm/t3-bifurcation/REPORT-coord.md` (c, the VSM without filter on a dynamic
R–L line); Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §3.5 and §5.4
(`NormalForm.LyapunovCoefficient.firstLyapunov`); Carr, *Applications of Centre Manifold Theory*
(1981), §2.4. The closed form was derived with SymPy in exact rational arithmetic in the rotated
frame (Gröbner reduction modulo the boundary relations, exact division, factorisation over `ℚ`;
untrusted discovery); every identity is proved here by `linear_combination` with its polynomial
certificate. The family laws are `theorem/GridTiedConverter/GFM/HopfLineInstability.lean`.

Results.
* The slice: `Line.VSM.angleZero`, `angleZero_point`, `angleZero_balanced`, `angleZero_Q`.
* The derivatives at any state (`δ = x₀ 0`): `bilinC_field_eq`
  (`B(u, w) = (0, (E/M)(sin δ (u₀w₂ + u₂w₀) − cos δ (u₀w₃ + u₃w₀)) + (P_e/M) u₀w₀,
  −(E/L) cos δ u₀w₀, −(E/L) sin δ u₀w₀)`) and `trilinC_field_eq`
  (`C(u, w, z) = (0, (E/M)(cos δ Σ₂ + sin δ Σ₃) − (Q_e/M) u₀w₀z₀, (E/L) sin δ u₀w₀z₀,
  −(E/L) cos δ u₀w₀z₀)`, `Σₖ = u₀w₀zₖ + u₀wₖz₀ + uₖw₀z₀`), by the generic laws `bilinC_ridge`,
  `bilinC_prodRidge`, `trilinC_ridge`, `trilinC_prodRidge`; at the operating point
  `Line.VSM.Model.bilinC_field`, `Line.VSM.Model.trilinC_field`, `Line.VSM.Model.jac_eq`.
* `Line.VSM.Model.coeff_atoms`; `Line.VSM.Model.R_pos_of_boundary` (the boundary forces `R > 0`);
  `Line.VSM.Model.freq_relations_of_boundary` (at `ω² = a₁/a₃`: `d(ρ − ω²) = 2σ(κ + ω²)`,
  `abω₀ = κρ + ω²(ρ − ω² + 2σd − κ)`).
* The critical pair at every angle: `rotC`, `rotC_zero`; `Line.VSM.Model.critQ`,
  `Line.VSM.Model.critP` (the vectors `angleZeroQ`, `angleZeroP` of the rotated frame read in the
  grid frame), `Line.VSM.Model.isCriticalPair_crit`; `Line.VSM.Model.angleShift_eq`.
* **`ℓ₁` in closed form at every angle**: `Line.VSM.Model.firstLyapunov_crit`,
  `ℓ₁ = −a² d σ (4ω²a₀𝔅_Q + t(2(d + σ)ω² − t)𝔊) / ((2σ + d)⁴ ω a₀ |r(iω)|² |r(2iω)|²)`,
  `𝔅_Q = bautinFormQ`, `𝔊 = bautinCorr` (degree 11, 75 terms), polynomials in
  `(d, σ, ω₀, κ)`, `r(z) = z² + (2σ + d) z + ρ − ω² + 2σd − κ` the stable factor
  (`angleZeroR1`, `angleZeroR2`).
* **The symbolic boundary between sub- and supercritical at every angle**:
  `Line.VSM.Model.sign_firstLyapunov_crit` (every critical pair:
  `sign ℓ₁ = −sign 𝔅_δ(D/M, R/L, ω₀, Q/M, t)`, `𝔅_δ = bautinFormAngle =
  4a₁²(a₃a₂ − a₁)𝔅_Q + t(2a₃²(d + σ)a₁ − a₃³t)𝔊`, a polynomial in the parameters).
* **The angle term decides the criticality** (section docstring): the witness `angleWitness`
  (`E = 1`, `V = 25/7`, `R = L = ω₀ = M = 1`, `D = 1/4`, `δ* = arctan(4/3)`; `angleWitness_meets`:
  physical, balanced, `Q = −2`, `t = 20/7`) and the slice point `angleZero 1 5 1 1 1 1 (1/4)`
  have the same monic quartic `(s² + 2)(s² + 9s/4 + 5/2)` on the boundary
  (`angleWitness_coeffs`) and opposite criticality (connection conclusions below).
* The slice `δ* = 0` (`t = 0`, `𝔅_δ = 4a₁²(a₃a₂ − a₁)𝔅_Q`) as an instance:
  `angleZero_isCriticalPair`, `angleZero_firstLyapunov`
  (`ℓ₁ = −4 a² d σ ω 𝔅_Q / ((2σ + d)⁴ |r(iω)|² |r(2iω)|²)`), `angleZero_sign_firstLyapunov`
  (`sign ℓ₁ = −sign 𝔅_Q(D/M, R/L, ω₀, Q/M)`).

Family and connection conclusions.
No new family: connection conclusions on `Line.VSM.family`.
* `Line.VSM.mem_den_locallyAsymptoticallyStable_of_bautinFormAngle_pos` (`𝔅_δ > 0`:
  supercritical) and `Line.VSM.mem_den_unstable_of_bautinFormAngle_neg` (`𝔅_δ < 0`:
  subcritical), for every balanced physical model on the Hopf boundary with `a₁, a₀ > 0`, at
  every operating angle.
* Their instances on the slice `δ* = 0`: `Line.VSM.angleZero_mem_den_locallyAsymptoticallyStable`
  (`𝔅_Q > 0`) and `Line.VSM.angleZero_mem_den_unstable` (`𝔅_Q < 0`).
* The same linearization, opposite criticality:
  `Line.VSM.angleWitness_mem_den_locallyAsymptoticallyStable` and
  `Line.VSM.angleWitnessTwin_mem_den_unstable`; the criticality of a Hopf point is not a function
  of the quartic, the angle term `t` decides it.
-/

noncomputable section
namespace powerlib.GFM.Line
namespace VSM
open Complex Matrix
open powerlib.Dynamics (State coord)
open powerlib.NormalForm.LyapunovCoefficient

/-! ## The slice `δ* = 0` -/

/-- **The models read at `δ* = 0`**: grid voltage `V`, `P_ref = P(0) = E(E − V)R/|Z|²`, line
`R, L`, nominal frequency `ω₀ = w`, inertia `M`, damping `D`. -/
def angleZero (E V R L w M D : ℝ) : Model :=
  ⟨⟨⟨E, V, R, L, w⟩, M, D, E * (E - V) * R / (R ^ 2 + (w * L) ^ 2)⟩, 0⟩

/-- The operating point: `δ* = 0`, `ω = 0`, current `(E − V)/Z`. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem angleZero_point (E V R L w M D : ℝ) :
    (angleZero E V R L w M D).point = WithLp.toLp 2 ![0, 0,
      (E - V) * R / (R ^ 2 + (w * L) ^ 2), -((E - V) * (w * L)) / (R ^ 2 + (w * L) ^ 2)] := by
  ext i
  fin_cases i <;>
    simp [Model.point, qss, angleZero, Network.is_re, Network.is_im, Network.absSq, Network.X] <;>
    ring

/-- `δ* = 0` is balanced. Satisfaction of the requirements. -/
@[tmio M, powerlib_domain] theorem angleZero_balanced {E V R L w M D : ℝ}
    (hZ : R ^ 2 + (w * L) ^ 2 ≠ 0) : Meets (angleZero E V R L w M D) .balanced := by
  show Network.qssPower _ 0 = _
  rw [Network.qssPower_eq _ (by simpa [angleZero, Network.absSq, Network.X] using hZ)]
  simp [angleZero, Network.absSq, Network.X]
  ring

/-- The reactive power at the operating point, `Q = E(E − V)X/|Z|²`. Static evidence on the
model. -/
@[tmio M, powerlib_domain] theorem angleZero_Q {E V R L w M D : ℝ}
    (hZ : R ^ 2 + (w * L) ^ 2 ≠ 0) :
    (angleZero E V R L w M D).Q = E * (E - V) * (w * L) / (R ^ 2 + (w * L) ^ 2) := by
  rw [Model.Q, Network.qssReactive_eq _ (by simpa [angleZero, Network.absSq, Network.X] using hZ)]
  simp [angleZero, Network.absSq, Network.X]
  ring

/-! ## The derivatives at any state -/

@[tmio M, powerlib_domain] private theorem az_cos_chain (c : ℝ) :
    (∀ t, HasDerivAt (fun t => c * Real.cos t) (-(c * Real.sin t)) t) ∧
    (∀ t, HasDerivAt (fun t => -(c * Real.sin t)) (-(c * Real.cos t)) t) ∧
    (∀ t, HasDerivAt (fun t => -(c * Real.cos t)) (c * Real.sin t) t) :=
  ⟨fun t => ((Real.hasDerivAt_cos t).const_mul c).congr_deriv (by ring),
    fun t => ((Real.hasDerivAt_sin t).const_mul c).neg,
    fun t => ((Real.hasDerivAt_cos t).const_mul c).neg.congr_deriv (by ring)⟩

@[tmio M, powerlib_domain] private theorem az_sin_chain (c : ℝ) :
    (∀ t, HasDerivAt (fun t => c * Real.sin t) (c * Real.cos t) t) ∧
    (∀ t, HasDerivAt (fun t => c * Real.cos t) (-(c * Real.sin t)) t) ∧
    (∀ t, HasDerivAt (fun t => -(c * Real.sin t)) (-(c * Real.cos t)) t) :=
  ⟨fun t => (Real.hasDerivAt_sin t).const_mul c,
    fun t => ((Real.hasDerivAt_cos t).const_mul c).congr_deriv (by ring),
    fun t => ((Real.hasDerivAt_sin t).const_mul c).neg⟩

@[tmio M, powerlib_domain] private theorem az_contDiff_pieces (g : VSM) :
    ContDiff ℝ 3 (ridge g.affinePart g.constPart (coord (n := 4) 0)
        (fun t => g.E / g.L * Real.cos t) (EuclideanSpace.single 2 1)) ∧
    ContDiff ℝ 3 (ridge 0 0 (coord (n := 4) 0) (fun t => g.E / g.L * Real.sin t)
        (EuclideanSpace.single 3 1)) ∧
    ContDiff ℝ 3 (prodRidge (coord (n := 4) 0) (coord (n := 4) 2) Real.cos
        ((-g.E / g.M) • EuclideanSpace.single 1 1)) ∧
    ContDiff ℝ 3 (prodRidge (coord (n := 4) 0) (coord (n := 4) 3) Real.sin
        ((-g.E / g.M) • EuclideanSpace.single 1 1)) :=
  ⟨contDiff_ridge _ _ _ _ (by fun_prop), contDiff_ridge _ _ _ _ (by fun_prop),
    contDiff_prodRidge _ _ _ Real.contDiff_cos, contDiff_prodRidge _ _ _ Real.contDiff_sin⟩

/-- **The second derivative at any state** `x₀` (angle `δ = x₀ 0`):
`B(u, w) = (0, (E/M)(sin δ (u₀w₂ + u₂w₀) − cos δ (u₀w₃ + u₃w₀)) + (P_e(x₀)/M) u₀w₀,
−(E/L) cos δ u₀w₀, −(E/L) sin δ u₀w₀)`, `P_e` the exported power at `x₀` (generic laws
`bilinC_ridge`, `bilinC_prodRidge`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem bilinC_field_eq (g : VSM) (x₀ : State 4) (u w : Fin 4 → ℂ) :
    bilinC g.field x₀ u w =
      ![0, ((g.E / g.M * Real.sin (x₀ 0) : ℝ) : ℂ) * (u 0 * w 2 + u 2 * w 0) -
          ((g.E / g.M * Real.cos (x₀ 0) : ℝ) : ℂ) * (u 0 * w 3 + u 3 * w 0) +
          ((g.power (x₀ 0) (x₀ 2) (x₀ 3) / g.M : ℝ) : ℂ) * (u 0 * w 0),
        -((g.E / g.L * Real.cos (x₀ 0) : ℝ) : ℂ) * (u 0 * w 0),
        -((g.E / g.L * Real.sin (x₀ 0) : ℝ) : ℂ) * (u 0 * w 0)] := by
  obtain ⟨c1, c2, c3, c4⟩ := az_contDiff_pieces g
  have k2 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  rw [field_eq_pieces, bilinC_add, bilinC_add, bilinC_add,
    bilinC_ridge _ _ _ _ (by fun_prop), bilinC_ridge _ _ _ _ (by fun_prop),
    bilinC_prodRidge _ _ _ Real.contDiff_cos Real.hasDerivAt_cos
      (fun t => (Real.hasDerivAt_sin t).neg),
    bilinC_prodRidge _ _ _ Real.contDiff_sin Real.hasDerivAt_sin Real.hasDerivAt_cos,
    (iteratedDeriv_of_hasDerivAt (az_cos_chain _).1 (az_cos_chain _).2.1
      (az_cos_chain _).2.2 _).2.1,
    (iteratedDeriv_of_hasDerivAt (az_sin_chain _).1 (az_sin_chain _).2.1
      (az_sin_chain _).2.2 _).2.1]
  · ext i
    fin_cases i <;> simp [toC, Network.power_eq] <;> ring
  all_goals first | exact c1.of_le k2 | exact c2.of_le k2 | exact c3.of_le k2 |
    exact c4.of_le k2 | exact (c1.add c2).of_le k2 | exact ((c1.add c2).add c3).of_le k2

/-- **The third derivative at any state** `x₀` (angle `δ = x₀ 0`):
`C(u, w, z) = (0, (E/M)(cos δ Σ₂ + sin δ Σ₃) − (Q_e(x₀)/M) u₀w₀z₀, (E/L) sin δ u₀w₀z₀,
−(E/L) cos δ u₀w₀z₀)`, `Σₖ = u₀w₀zₖ + u₀wₖz₀ + uₖw₀z₀`, `Q_e` the reactive power at `x₀`.
Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem trilinC_field_eq (g : VSM) (x₀ : State 4)
    (u w z : Fin 4 → ℂ) :
    trilinC g.field x₀ u w z =
      ![0, ((g.E / g.M * Real.cos (x₀ 0) : ℝ) : ℂ) *
            (u 0 * w 0 * z 2 + u 0 * w 2 * z 0 + u 2 * w 0 * z 0) +
          ((g.E / g.M * Real.sin (x₀ 0) : ℝ) : ℂ) *
            (u 0 * w 0 * z 3 + u 0 * w 3 * z 0 + u 3 * w 0 * z 0) -
          ((g.reactive (x₀ 0) (x₀ 2) (x₀ 3) / g.M : ℝ) : ℂ) * (u 0 * w 0 * z 0),
        ((g.E / g.L * Real.sin (x₀ 0) : ℝ) : ℂ) * (u 0 * w 0 * z 0),
        -((g.E / g.L * Real.cos (x₀ 0) : ℝ) : ℂ) * (u 0 * w 0 * z 0)] := by
  obtain ⟨c1, c2, c3, c4⟩ := az_contDiff_pieces g
  rw [field_eq_pieces, trilinC_add, trilinC_add, trilinC_add,
    trilinC_ridge _ _ _ _ (by fun_prop), trilinC_ridge _ _ _ _ (by fun_prop),
    trilinC_prodRidge _ _ _ Real.contDiff_cos (Real.hasDerivAt_cos)
      (fun t => (Real.hasDerivAt_sin t).neg)
      (fun t => (Real.hasDerivAt_cos t).neg.congr_deriv (neg_neg _)),
    trilinC_prodRidge _ _ _ Real.contDiff_sin Real.hasDerivAt_sin Real.hasDerivAt_cos
      (fun t => (Real.hasDerivAt_sin t).neg),
    (iteratedDeriv_of_hasDerivAt (az_cos_chain _).1 (az_cos_chain _).2.1
      (az_cos_chain _).2.2 _).2.2,
    (iteratedDeriv_of_hasDerivAt (az_sin_chain _).1 (az_sin_chain _).2.1
      (az_sin_chain _).2.2 _).2.2]
  · ext i
    fin_cases i <;> simp [toC, Network.reactive_eq] <;> ring
  all_goals first | exact c1 | exact c2 | exact c3 | exact c4 | exact c1.add c2 |
    exact (c1.add c2).add c3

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

@[tmio M, powerlib_domain] theorem model_bilinC (m : Model) :
    bilinC m.field 0 = bilinC m.g.field m.point := by
  unfold bilinC
  rw [model_hess]

@[tmio M, powerlib_domain] theorem model_trilinC (m : Model) :
    trilinC m.field 0 = trilinC m.g.field m.point := by
  unfold trilinC
  rw [model_third]

@[tmio M, powerlib_domain] theorem model_point (m : Model) :
    m.point 0 = m.δ ∧ m.point 2 = (m.g.is m.δ).re ∧ m.point 3 = (m.g.is m.δ).im := by
  simp [Model.point, qss]

/-- **The second derivative of the model field at the operating point**, at every angle `δ*`:
`B(u, w) = (0, (E/M)(sin δ* (u₀w₂ + u₂w₀) − cos δ* (u₀w₃ + u₃w₀)) + (P(δ*)/M) u₀w₀,
−(E/L) cos δ* u₀w₀, −(E/L) sin δ* u₀w₀)` (`bilinC_field_eq`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.bilinC_field (m : Model) (u w : Fin 4 → ℂ) :
    bilinC m.field 0 u w =
      ![0, ((m.g.E / m.g.M * Real.sin m.δ : ℝ) : ℂ) * (u 0 * w 2 + u 2 * w 0) -
          ((m.g.E / m.g.M * Real.cos m.δ : ℝ) : ℂ) * (u 0 * w 3 + u 3 * w 0) +
          ((m.g.qssPower m.δ / m.g.M : ℝ) : ℂ) * (u 0 * w 0),
        -((m.g.E / m.g.L * Real.cos m.δ : ℝ) : ℂ) * (u 0 * w 0),
        -((m.g.E / m.g.L * Real.sin m.δ : ℝ) : ℂ) * (u 0 * w 0)] := by
  obtain ⟨p0, p2, p3⟩ := model_point m
  rw [model_bilinC, bilinC_field_eq, p0, p2, p3]
  rfl

/-- **The third derivative of the model field at the operating point**, at every angle `δ*`:
`C(u, w, z) = (0, (E/M)(cos δ* Σ₂ + sin δ* Σ₃) − (Q/M) u₀w₀z₀, (E/L) sin δ* u₀w₀z₀,
−(E/L) cos δ* u₀w₀z₀)` (`trilinC_field_eq`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.trilinC_field (m : Model) (u w z : Fin 4 → ℂ) :
    trilinC m.field 0 u w z =
      ![0, ((m.g.E / m.g.M * Real.cos m.δ : ℝ) : ℂ) *
            (u 0 * w 0 * z 2 + u 0 * w 2 * z 0 + u 2 * w 0 * z 0) +
          ((m.g.E / m.g.M * Real.sin m.δ : ℝ) : ℂ) *
            (u 0 * w 0 * z 3 + u 0 * w 3 * z 0 + u 3 * w 0 * z 0) -
          ((m.Q / m.g.M : ℝ) : ℂ) * (u 0 * w 0 * z 0),
        ((m.g.E / m.g.L * Real.sin m.δ : ℝ) : ℂ) * (u 0 * w 0 * z 0),
        -((m.g.E / m.g.L * Real.cos m.δ : ℝ) : ℂ) * (u 0 * w 0 * z 0)] := by
  obtain ⟨p0, p2, p3⟩ := model_point m
  rw [model_trilinC, trilinC_field_eq, p0, p2, p3]
  rfl

/-- **The monic coefficients in the atoms** `a = E/M`, `b = E/L`, `d = D/M`, `σ = R/L`,
`κ = Q/M`: `a₃ = 2σ + d`, `a₂ = σ² + ω₀² + 2σd − κ`, `a₁ = d(σ² + ω₀²) − 2σκ`,
`a₀ = abω₀ − κ(σ² + ω₀²)`, at every operating angle. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.coeff_atoms (m : Model) (hL : m.g.L ≠ 0) :
    m.g.coeff3 = 2 * (m.g.R / m.g.L) + m.g.D / m.g.M ∧
      m.g.coeff2 m.Q = (m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2 + 2 * (m.g.R / m.g.L) * (m.g.D / m.g.M) -
        m.Q / m.g.M ∧
      m.g.coeff1 m.Q = m.g.D / m.g.M * ((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2) -
        2 * (m.g.R / m.g.L) * (m.Q / m.g.M) ∧
      m.g.coeff0 m.Q = m.g.E / m.g.M * (m.g.E / m.g.L) * m.g.ω0 -
        m.Q / m.g.M * ((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals simp only [coeff3, coeff2, coeff1, coeff0, Network.ρ, Network.σ, Network.X]
  all_goals field_simp
  all_goals ring

/-- **The boundary forces a resistive line**: a physical model on the Hopf boundary has `R > 0`,
at every operating angle (the lossless line has a negative third Hurwitz determinant,
`Line.VSM.hurwitzDet_of_lossless`). Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.R_pos_of_boundary {m : Model} (hp : Meets m .physical)
    (hH : m.g.coeff3 * m.g.coeff2 m.Q * m.g.coeff1 m.Q =
      m.g.coeff1 m.Q ^ 2 + m.g.coeff3 ^ 2 * m.g.coeff0 m.Q) : 0 < m.g.R := by
  obtain ⟨hN, hM, hD⟩ := hp
  rcases hN.R.lt_or_eq with hR | hR
  · exact hR
  · exfalso
    have h := m.g.hurwitzDet_of_lossless hR.symm hM.ne' hN.L.ne' m.Q
    rw [hH, sub_self] at h
    have hX := hN.X_pos
    have hE := hN.E
    have hL := hN.L
    have : 0 < m.g.D ^ 2 * m.g.E ^ 2 * m.g.X / (m.g.L ^ 2 * m.g.M ^ 3) := by positivity
    linarith

/-- **The frequency relations**: at a frequency with `ω² = a₁/a₃` a physical model on the Hopf
boundary satisfies `d(ρ − ω²) = 2σ(κ + ω²)` and `abω₀ = κρ + ω²(ρ − ω² + 2σd − κ)`
(`ρ = σ² + ω₀²`, `κ = Q/M`), at every operating angle. Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.freq_relations_of_boundary {m : Model} {ω : ℝ}
    (hp : Meets m .physical)
    (hH : m.g.coeff3 * m.g.coeff2 m.Q * m.g.coeff1 m.Q =
      m.g.coeff1 m.Q ^ 2 + m.g.coeff3 ^ 2 * m.g.coeff0 m.Q)
    (hω2 : ω ^ 2 = m.g.coeff1 m.Q / m.g.coeff3) :
    m.g.D / m.g.M * ((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2 - ω ^ 2) =
        2 * (m.g.R / m.g.L) * (m.Q / m.g.M + ω ^ 2) ∧
      m.g.E / m.g.M * (m.g.E / m.g.L) * m.g.ω0 = m.Q / m.g.M * ((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2) +
        ω ^ 2 * ((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2 - ω ^ 2 + 2 * (m.g.R / m.g.L) * (m.g.D / m.g.M) -
          m.Q / m.g.M) := by
  have hR := Model.R_pos_of_boundary hp hH
  obtain ⟨hN, hM, hD⟩ := hp
  have hL : 0 < m.g.L := hN.L
  obtain ⟨h3, h2, h1, h0⟩ := m.coeff_atoms hL.ne'
  set κ := m.Q / m.g.M with hκ
  have h3p : 0 < 2 * (m.g.R / m.g.L) + m.g.D / m.g.M := by positivity
  rw [h3, h2, h1, h0] at hH
  rw [h3, h1, eq_div_iff h3p.ne'] at hω2
  refine ⟨by linear_combination -hω2, ?_⟩
  have h3n : (2 * (m.g.R / m.g.L) + m.g.D / m.g.M) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ h3n
  linear_combination -hH + (m.g.D / m.g.M * ((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2) -
    2 * (m.g.R / m.g.L) * κ + (2 * (m.g.R / m.g.L) + m.g.D / m.g.M) * ω ^ 2 -
    (2 * (m.g.R / m.g.L) + m.g.D / m.g.M) * ((m.g.R / m.g.L) ^ 2 + m.g.ω0 ^ 2 +
      2 * (m.g.R / m.g.L) * (m.g.D / m.g.M) - κ)) * hω2

/-- **The Jacobian at the operating point** at every angle `δ*` (`X/L = ω₀`, `κ`-entry `Q/M`).
Static evidence on the model. -/
@[tmio M, powerlib_domain] theorem Model.jac_eq (m : Model) (hL : m.g.L ≠ 0) :
    m.jac = !![0, 1, 0, 0;
      m.Q / m.g.M, -m.g.D / m.g.M, -(m.g.E * Real.cos m.δ) / m.g.M,
        -(m.g.E * Real.sin m.δ) / m.g.M;
      -(m.g.E * Real.sin m.δ) / m.g.L, 0, -m.g.R / m.g.L, m.g.ω0;
      m.g.E * Real.cos m.δ / m.g.L, 0, -m.g.ω0, -m.g.R / m.g.L] := by
  have hX : m.g.X / m.g.L = m.g.ω0 := by simp only [Network.X]; field_simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Model.jac, jacobian, Model.Q, Network.qssReactive, hX, neg_div]

/-! ## The polynomials of the closed form -/

/-- **The Bautin form of the slice `δ* = 0`** in the model parameters `d = D/M`, `σ = R/L`,
`w = ω₀`, `κ = Q/M` (degree 4 in `κ`; on the slice `ℓ₁` has the sign of `−bautinFormQ`; at every
angle it is the `t`-free part of `bautinFormAngle`). -/
def bautinFormQ (d σ w κ : ℝ) : ℝ :=
  d ^ (7:ℕ) * σ ^ (2:ℕ) * w ^ (2:ℕ) + d ^ (7:ℕ) * w ^ (4:ℕ) + 5 * d ^ (6:ℕ) * σ ^ (5:ℕ) + 12 *
    d ^ (6:ℕ) * σ ^ (3:ℕ) * w ^ (2:ℕ) - d ^ (6:ℕ) * σ ^ (3:ℕ) * κ + 9 * d ^ (6:ℕ) * σ * w ^ (4:ℕ) -
    2 * d ^ (6:ℕ) * σ * w ^ (2:ℕ) * κ + 24 * d ^ (5:ℕ) * σ ^ (6:ℕ) + 40 * d ^ (5:ℕ) * σ ^ (4:ℕ) *
    w ^ (2:ℕ) - (61 / 2) * d ^ (5:ℕ) * σ ^ (4:ℕ) * κ + 36 * d ^ (5:ℕ) * σ ^ (2:ℕ) * w ^ (4:ℕ) - 22 *
    d ^ (5:ℕ) * σ ^ (2:ℕ) * w ^ (2:ℕ) * κ + (7 / 4) * d ^ (5:ℕ) * σ ^ (2:ℕ) * κ ^ (2:ℕ) + 4 *
    d ^ (5:ℕ) * w ^ (6:ℕ) + (5 / 2) * d ^ (5:ℕ) * w ^ (4:ℕ) * κ + (3 / 4) * d ^ (5:ℕ) * w ^ (2:ℕ) *
    κ ^ (2:ℕ) + 16 * d ^ (4:ℕ) * σ ^ (7:ℕ) + 24 * d ^ (4:ℕ) * σ ^ (5:ℕ) * w ^ (2:ℕ) - (275 / 2) *
    d ^ (4:ℕ) * σ ^ (5:ℕ) * κ + 76 * d ^ (4:ℕ) * σ ^ (3:ℕ) * w ^ (4:ℕ) - 61 * d ^ (4:ℕ) * σ ^ (3:ℕ)
    * w ^ (2:ℕ) * κ + (95 / 2) * d ^ (4:ℕ) * σ ^ (3:ℕ) * κ ^ (2:ℕ) + 20 * d ^ (4:ℕ) * σ * w ^ (6:ℕ)
    + (17 / 2) * d ^ (4:ℕ) * σ * w ^ (4:ℕ) * κ + 9 * d ^ (4:ℕ) * σ * w ^ (2:ℕ) * κ ^ (2:ℕ) + (1 / 4)
    * d ^ (4:ℕ) * σ * κ ^ (3:ℕ) - 36 * d ^ (3:ℕ) * σ ^ (8:ℕ) + 37 * d ^ (3:ℕ) * σ ^ (6:ℕ) *
    w ^ (2:ℕ) - (213 / 2) * d ^ (3:ℕ) * σ ^ (6:ℕ) * κ + 215 * d ^ (3:ℕ) * σ ^ (4:ℕ) * w ^ (4:ℕ) +
    (233 / 2) * d ^ (3:ℕ) * σ ^ (4:ℕ) * w ^ (2:ℕ) * κ + (909 / 4) * d ^ (3:ℕ) * σ ^ (4:ℕ) *
    κ ^ (2:ℕ) + 87 * d ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (6:ℕ) + (141 / 2) * d ^ (3:ℕ) * σ ^ (2:ℕ) *
    w ^ (4:ℕ) * κ + (77 / 2) * d ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (2:ℕ) * κ ^ (2:ℕ) - (77 / 4) * d ^ (3:ℕ)
    * σ ^ (2:ℕ) * κ ^ (3:ℕ) + 9 * d ^ (3:ℕ) * w ^ (8:ℕ) + (31 / 2) * d ^ (3:ℕ) * w ^ (6:ℕ) * κ + (21
    / 4) * d ^ (3:ℕ) * w ^ (4:ℕ) * κ ^ (2:ℕ) - (9 / 4) * d ^ (3:ℕ) * w ^ (2:ℕ) * κ ^ (3:ℕ) -
    d ^ (3:ℕ) * κ ^ (4:ℕ) - 51 * d ^ (2:ℕ) * σ ^ (9:ℕ) + 98 * d ^ (2:ℕ) * σ ^ (7:ℕ) * w ^ (2:ℕ) +
    (177 / 2) * d ^ (2:ℕ) * σ ^ (7:ℕ) * κ + 242 * d ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (4:ℕ) + (117 / 2) *
    d ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (2:ℕ) * κ + (271 / 2) * d ^ (2:ℕ) * σ ^ (5:ℕ) * κ ^ (2:ℕ) + 66 *
    d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (6:ℕ) - (313 / 2) * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (4:ℕ) * κ - 227 *
    d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (2:ℕ) * κ ^ (2:ℕ) - 144 * d ^ (2:ℕ) * σ ^ (3:ℕ) * κ ^ (3:ℕ) + 5 *
    d ^ (2:ℕ) * σ * w ^ (8:ℕ) - (61 / 2) * d ^ (2:ℕ) * σ * w ^ (6:ℕ) * κ - (129 / 2) * d ^ (2:ℕ) * σ
    * w ^ (4:ℕ) * κ ^ (2:ℕ) - 31 * d ^ (2:ℕ) * σ * w ^ (2:ℕ) * κ ^ (3:ℕ) - 2 * d ^ (2:ℕ) * σ *
    κ ^ (4:ℕ) - 20 * d * σ ^ (10:ℕ) + 64 * d * σ ^ (8:ℕ) * w ^ (2:ℕ) + 111 * d * σ ^ (8:ℕ) * κ + 96
    * d * σ ^ (6:ℕ) * w ^ (4:ℕ) - 171 * d * σ ^ (6:ℕ) * w ^ (2:ℕ) * κ - 112 * d * σ ^ (6:ℕ) *
    κ ^ (2:ℕ) + 16 * d * σ ^ (4:ℕ) * w ^ (6:ℕ) - 155 * d * σ ^ (4:ℕ) * w ^ (4:ℕ) * κ - 80 * d *
    σ ^ (4:ℕ) * w ^ (2:ℕ) * κ ^ (2:ℕ) - 44 * d * σ ^ (4:ℕ) * κ ^ (3:ℕ) + 4 * d * σ ^ (2:ℕ) *
    w ^ (8:ℕ) - d * σ ^ (2:ℕ) * w ^ (6:ℕ) * κ + 48 * d * σ ^ (2:ℕ) * w ^ (4:ℕ) * κ ^ (2:ℕ) + 88 * d
    * σ ^ (2:ℕ) * w ^ (2:ℕ) * κ ^ (3:ℕ) + 35 * d * σ ^ (2:ℕ) * κ ^ (4:ℕ) - 2 * σ ^ (11:ℕ) + 8 *
    σ ^ (9:ℕ) * w ^ (2:ℕ) + 24 * σ ^ (9:ℕ) * κ + 12 * σ ^ (7:ℕ) * w ^ (4:ℕ) - 84 * σ ^ (7:ℕ) *
    w ^ (2:ℕ) * κ - 72 * σ ^ (7:ℕ) * κ ^ (2:ℕ) - 8 * σ ^ (5:ℕ) * w ^ (6:ℕ) - 16 * σ ^ (5:ℕ) *
    w ^ (4:ℕ) * κ + 96 * σ ^ (5:ℕ) * w ^ (2:ℕ) * κ ^ (2:ℕ) + 50 * σ ^ (5:ℕ) * κ ^ (3:ℕ) - 10 *
    σ ^ (3:ℕ) * w ^ (8:ℕ) - 36 * σ ^ (3:ℕ) * w ^ (6:ℕ) * κ - 24 * σ ^ (3:ℕ) * w ^ (4:ℕ) * κ ^ (2:ℕ)
    + 2 * σ ^ (3:ℕ) * w ^ (2:ℕ) * κ ^ (3:ℕ)

/-- **The correction form of the operating angle** in `d = D/M`, `σ = R/L`, `w = ω₀`,
`κ = Q/M` (degree 11, 75 terms, degree 4 in `κ`). -/
def bautinCorr (d σ w κ : ℝ) : ℝ :=
  10 * d ^ (6:ℕ) * σ ^ (5:ℕ) + 16 * d ^ (6:ℕ) * σ ^ (3:ℕ) * w ^ (2:ℕ) + 6 * d ^ (6:ℕ) * σ *
    w ^ (4:ℕ) + 28 * d ^ (5:ℕ) * σ ^ (6:ℕ) + 32 * d ^ (5:ℕ) * σ ^ (4:ℕ) * w ^ (2:ℕ) - 31 * d ^ (5:ℕ)
    * σ ^ (4:ℕ) * κ - 4 * d ^ (5:ℕ) * σ ^ (2:ℕ) * w ^ (4:ℕ) - 38 * d ^ (5:ℕ) * σ ^ (2:ℕ) * w ^ (2:ℕ)
    * κ - 8 * d ^ (5:ℕ) * w ^ (6:ℕ) - 7 * d ^ (5:ℕ) * w ^ (4:ℕ) * κ + 80 * d ^ (4:ℕ) * σ ^ (7:ℕ) +
    168 * d ^ (4:ℕ) * σ ^ (5:ℕ) * w ^ (2:ℕ) + 6 * d ^ (4:ℕ) * σ ^ (5:ℕ) * κ + 96 * d ^ (4:ℕ) *
    σ ^ (3:ℕ) * w ^ (4:ℕ) + 4 * d ^ (4:ℕ) * σ ^ (3:ℕ) * w ^ (2:ℕ) * κ + 35 * d ^ (4:ℕ) * σ ^ (3:ℕ) *
    κ ^ (2:ℕ) + 8 * d ^ (4:ℕ) * σ * w ^ (6:ℕ) + 30 * d ^ (4:ℕ) * σ * w ^ (4:ℕ) * κ + 27 * d ^ (4:ℕ)
    * σ * w ^ (2:ℕ) * κ ^ (2:ℕ) + 212 * d ^ (3:ℕ) * σ ^ (8:ℕ) + 428 * d ^ (3:ℕ) * σ ^ (6:ℕ) *
    w ^ (2:ℕ) - 21 * d ^ (3:ℕ) * σ ^ (6:ℕ) * κ + 124 * d ^ (3:ℕ) * σ ^ (4:ℕ) * w ^ (4:ℕ) - 415 *
    d ^ (3:ℕ) * σ ^ (4:ℕ) * w ^ (2:ℕ) * κ - 141 * d ^ (3:ℕ) * σ ^ (4:ℕ) * κ ^ (2:ℕ) - 124 *
    d ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (6:ℕ) - 255 * d ^ (3:ℕ) * σ ^ (2:ℕ) * w ^ (4:ℕ) * κ - 86 * d ^ (3:ℕ)
    * σ ^ (2:ℕ) * w ^ (2:ℕ) * κ ^ (2:ℕ) - 20 * d ^ (3:ℕ) * σ ^ (2:ℕ) * κ ^ (3:ℕ) - 32 * d ^ (3:ℕ) *
    w ^ (8:ℕ) - 53 * d ^ (3:ℕ) * w ^ (6:ℕ) * κ - 25 * d ^ (3:ℕ) * w ^ (4:ℕ) * κ ^ (2:ℕ) - 4 *
    d ^ (3:ℕ) * w ^ (2:ℕ) * κ ^ (3:ℕ) + 230 * d ^ (2:ℕ) * σ ^ (9:ℕ) + 284 * d ^ (2:ℕ) * σ ^ (7:ℕ) *
    w ^ (2:ℕ) - 434 * d ^ (2:ℕ) * σ ^ (7:ℕ) * κ - 208 * d ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (4:ℕ) - 1094 *
    d ^ (2:ℕ) * σ ^ (5:ℕ) * w ^ (2:ℕ) * κ - 162 * d ^ (2:ℕ) * σ ^ (5:ℕ) * κ ^ (2:ℕ) - 284 *
    d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (6:ℕ) - 182 * d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (4:ℕ) * κ + 424 *
    d ^ (2:ℕ) * σ ^ (3:ℕ) * w ^ (2:ℕ) * κ ^ (2:ℕ) + 132 * d ^ (2:ℕ) * σ ^ (3:ℕ) * κ ^ (3:ℕ) - 22 *
    d ^ (2:ℕ) * σ * w ^ (8:ℕ) + 94 * d ^ (2:ℕ) * σ * w ^ (6:ℕ) * κ + 170 * d ^ (2:ℕ) * σ * w ^ (4:ℕ)
    * κ ^ (2:ℕ) + 60 * d ^ (2:ℕ) * σ * w ^ (2:ℕ) * κ ^ (3:ℕ) + 6 * d ^ (2:ℕ) * σ * κ ^ (4:ℕ) + 88 *
    d * σ ^ (10:ℕ) + 48 * d * σ ^ (8:ℕ) * w ^ (2:ℕ) - 448 * d * σ ^ (8:ℕ) * κ - 128 * d * σ ^ (6:ℕ)
    * w ^ (4:ℕ) - 320 * d * σ ^ (6:ℕ) * w ^ (2:ℕ) * κ + 424 * d * σ ^ (6:ℕ) * κ ^ (2:ℕ) - 48 * d *
    σ ^ (4:ℕ) * w ^ (6:ℕ) + 576 * d * σ ^ (4:ℕ) * w ^ (4:ℕ) * κ + 928 * d * σ ^ (4:ℕ) * w ^ (2:ℕ) *
    κ ^ (2:ℕ) + 84 * d * σ ^ (4:ℕ) * κ ^ (3:ℕ) + 40 * d * σ ^ (2:ℕ) * w ^ (8:ℕ) + 192 * d *
    σ ^ (2:ℕ) * w ^ (6:ℕ) * κ + 56 * d * σ ^ (2:ℕ) * w ^ (4:ℕ) * κ ^ (2:ℕ) - 124 * d * σ ^ (2:ℕ) *
    w ^ (2:ℕ) * κ ^ (3:ℕ) - 28 * d * σ ^ (2:ℕ) * κ ^ (4:ℕ) + 8 * σ ^ (11:ℕ) + 16 * σ ^ (9:ℕ) *
    w ^ (2:ℕ) - 96 * σ ^ (9:ℕ) * κ + 96 * σ ^ (7:ℕ) * w ^ (2:ℕ) * κ + 288 * σ ^ (7:ℕ) * κ ^ (2:ℕ) -
    16 * σ ^ (5:ℕ) * w ^ (6:ℕ) + 96 * σ ^ (5:ℕ) * w ^ (4:ℕ) * κ - 200 * σ ^ (5:ℕ) * κ ^ (3:ℕ) - 8 *
    σ ^ (3:ℕ) * w ^ (8:ℕ) - 96 * σ ^ (3:ℕ) * w ^ (6:ℕ) * κ - 288 * σ ^ (3:ℕ) * w ^ (4:ℕ) * κ ^ (2:ℕ)
    - 200 * σ ^ (3:ℕ) * w ^ (2:ℕ) * κ ^ (3:ℕ)

/-- **The Bautin form at every operating angle** (`d = D/M`, `σ = R/L`, `w = ω₀`, `κ = Q/M`,
`t = (ω₀ P_ref − σ Q)/M = E V sin δ*/(L M)`):
`𝔅_δ = 4 a₁² (a₃a₂ − a₁) 𝔅_Q + t (2 a₃² (d + σ) a₁ − a₃³ t) 𝔊` in the monic coefficients
`a₃ = 2σ + d`, `a₂ = σ² + w² + 2σd − κ`, `a₁ = d(σ² + w²) − 2σκ` of the angle (`ℓ₁` has the sign
of `−𝔅_δ`). -/
def bautinFormAngle (d σ w κ t : ℝ) : ℝ :=
  4 * (d * (σ ^ 2 + w ^ 2) - 2 * σ * κ) ^ 2 *
      (2 * σ * (σ ^ 2 + w ^ 2) + 4 * d * σ ^ 2 + 2 * d ^ 2 * σ - d * κ) * bautinFormQ d σ w κ +
    t * (2 * (d + 2 * σ) ^ 2 * (d + σ) * (d * (σ ^ 2 + w ^ 2) - 2 * σ * κ) - (d + 2 * σ) ^ 3 * t) *
      bautinCorr d σ w κ

/-- On the boundary `𝔅_δ = a₃³ (4ω²a₀𝔅_Q + t(2(d + σ)ω² − t)𝔊)`. -/
@[tmio M, powerlib_domain] theorem bautinFormAngle_eq {d σ w κ t ω a₀ : ℝ}
    (h1 : d * (σ ^ 2 + w ^ 2 - ω ^ 2) = 2 * σ * (κ + ω ^ 2))
    (h2 : a₀ = ω ^ 2 * (σ ^ 2 + w ^ 2 - ω ^ 2 + 2 * σ * d - κ)) :
    bautinFormAngle d σ w κ t = (2 * σ + d) ^ 3 * (4 * ω ^ 2 * a₀ * bautinFormQ d σ w κ +
      t * (2 * (d + σ) * ω ^ 2 - t) * bautinCorr d σ w κ) := by
  unfold bautinFormAngle
  rw [h2]
  linear_combination (2 * (4 * d ^ (3:ℕ) * σ ^ (3:ℕ) + 4 * d ^ (3:ℕ) * σ * w ^ (2:ℕ) + 4 * d ^ (3:ℕ)
      * σ * ω ^ (2:ℕ) + 8 * d ^ (2:ℕ) * σ ^ (4:ℕ) + 8 * d ^ (2:ℕ) * σ ^ (2:ℕ) * w ^ (2:ℕ) + 16 *
      d ^ (2:ℕ) * σ ^ (2:ℕ) * ω ^ (2:ℕ) - 10 * d ^ (2:ℕ) * σ ^ (2:ℕ) * κ - 2 * d ^ (2:ℕ) * w ^ (2:ℕ)
      * κ - 2 * d ^ (2:ℕ) * ω ^ (4:ℕ) - 2 * d ^ (2:ℕ) * ω ^ (2:ℕ) * κ + 4 * d * σ ^ (5:ℕ) + 8 * d *
      σ ^ (3:ℕ) * w ^ (2:ℕ) + 20 * d * σ ^ (3:ℕ) * ω ^ (2:ℕ) - 16 * d * σ ^ (3:ℕ) * κ + 4 * d * σ *
      w ^ (4:ℕ) + 4 * d * σ * w ^ (2:ℕ) * ω ^ (2:ℕ) - 8 * d * σ * ω ^ (4:ℕ) - 4 * d * σ * ω ^ (2:ℕ)
      * κ + 4 * d * σ * κ ^ (2:ℕ) + 8 * σ ^ (4:ℕ) * ω ^ (2:ℕ) - 8 * σ ^ (4:ℕ) * κ + 8 * σ ^ (2:ℕ) *
      w ^ (2:ℕ) * ω ^ (2:ℕ) - 8 * σ ^ (2:ℕ) * w ^ (2:ℕ) * κ - 8 * σ ^ (2:ℕ) * ω ^ (4:ℕ)) *
      bautinFormQ d σ w κ + 2 * (d + σ) * (d + 2 * σ) ^ 2 * t * bautinCorr d σ w κ) * h1

/-- `|r(iω)|²` for the stable factor `r(z) = z² + (2σ + d) z + σ² + ω₀² − ω² + 2σd − κ`. -/
def angleZeroR1 (d σ w κ ω : ℝ) : ℝ :=
  (σ ^ 2 + w ^ 2 - 2 * ω ^ 2 + 2 * σ * d - κ) ^ 2 + ω ^ 2 * (2 * σ + d) ^ 2

/-- `|r(2iω)|²` for the stable factor `r(z) = z² + (2σ + d) z + σ² + ω₀² − ω² + 2σd − κ`. -/
def angleZeroR2 (d σ w κ ω : ℝ) : ℝ :=
  (σ ^ 2 + w ^ 2 - 5 * ω ^ 2 + 2 * σ * d - κ) ^ 2 + 4 * ω ^ 2 * (2 * σ + d) ^ 2

end VSM
end powerlib.GFM.Line
