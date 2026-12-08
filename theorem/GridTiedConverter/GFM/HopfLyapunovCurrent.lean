import theorem.GridTiedConverter.GFM.HopfLyapunovCurrentConclusions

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

Layers. The content is split into the modules
`theorem.GridTiedConverter.GFM.HopfLyapunovCurrentConclusions` (imported here); the names below
live in those layers.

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
  `isCriticalPair_crit` at `t = 0`, `angleZero_firstLyapunov`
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
