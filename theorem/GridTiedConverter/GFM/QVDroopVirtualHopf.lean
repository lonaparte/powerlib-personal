import theorem.GridTiedConverter.GFM.QVDroopVirtualHopfWitness

/-! # Q–V droop with a virtual impedance: the first Lyapunov coefficient on the Hopf surface

Domain module.

Model boundary.
* The model of `theorem/GridTiedConverter/GFM/QVDroopVirtualImpedance.lean`, unchanged (state
  `(δ, Δω, Q_f)`, quasi-static line, powers measured at the terminal behind the virtual impedance
  `Z_v`, export-positive, `E = E₀ − n_q (Q_f − Q_ref)`), read about a selected point on
  `QVDroopVirtual.family`. Excluded as there.
* The Hopf surface of its Routh region: an equilibrium with `A > 0`, `C > 0`, `G = 0`, positive
  `M, D, ω_q`, `E* ≠ 0`; then `∂Q_t/∂δ ≠ 0` and `det(sI − J) = (s² + ω²)(s + A/M)` with
  `ω² = (∂P_t/∂δ + D ω_q K_t)/M > 0`.
* Level: Kuznetsov's first Lyapunov coefficient `ℓ₁` (`NormalForm.LyapunovCoefficient`) at an
  explicit critical pair, as an exact rational function of the Jacobian data and the angle
  curvatures; Lyapunov instability and local asymptotic stability (LeanForControl's `Unstable`,
  `LocalAsymptoticStable`) of the operating point from its sign. The bifurcating cycles along
  the damping are in `theorem/GridTiedConverter/GFM/QVDroopVirtualHopfCycle.lean` (the
  transversality coefficient in closed form and its sign, the cycles as private evidence);
  their uniqueness and orbital stability are not proved. The Bautin set `hopfNum = 0` (second
  Lyapunov coefficient) is located; on the path of Hopf points `QVDroopVirtual.Bautin.bpath`
  (fixed linear data and curvatures, `μ = n_q/E*` varying) its point is decided, unstable with
  `l₂ > 0`, in `theorem/GridTiedConverter/GFM/QVDroopVirtualBautin.lean`.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §3.5 and §5.4 (the
projection formula); Carr, *Applications of Centre Manifold Theory* (1981), §2.4 (both halves of
the reduction principle, `theorem/Dynamics/HopfDichotomy.lean`). The critical pair is the one of
the droop Jacobian on its Hopf surface (`QVDroop.hopfQ`, `QVDroop.hopfP`,
`theorem/GridTiedConverter/GFM/QVDroopHopf.lean`, with its eigen-relations `QVDroop.hopf_right`,
`hopf_leftY`, `hopf_dotYQ`, `hopfN0_ne`, `hopf_det`, `hopf_det2`: the Jacobian pattern is the
same, only the second and third derivatives differ); the generic laws of
`theorem/NormalForm/CoefficientLemmas.lean`. The resolvent vectors `r`, `s`, the three pairing
terms and the numerator were derived with exact computer algebra (sympy, rational-function
arithmetic over `ℚ(M, D, ω_q, ω, k, c, μ, ρ, τ)`, the Hopf relations `a = M ω² − D ω_q k`,
`b = −D (ω² + ω_q² k²)/(ω_q c)` eliminated); every identity is proved here by `field_simp` and
`ring`. The witnesses were found by an exact rational search (no floating point).

Results.
* In the Jacobian data `a = ∂P_t/∂δ`, `b = n_q ∂P_t/∂E`, `c = ∂Q_t/∂δ`, `k = K_t`, `μ = n_q/E*`,
  the angle curvatures `ρ = ∂²P_t/∂δ²`, `τ = ∂²Q_t/∂δ²` and the frequency `ω`, the Hopf surface
  is `a = M ω² − D ω_q k`, `ω_q b c = −D (ω² + ω_q² k²)` (`QVDroop.hopfA`, `QVDroop.hopfB`,
  `Model.hopf_relations`).
* **`ℓ₁ = hopfNum/QVDroop.hopfDen`** at the critical pair `QVDroop.hopfQ`, `QVDroop.hopfP`
  (`hopf_isCriticalPair_firstLyapunov` for every field with the droop Jacobian data and the
  derivative forms `bForm`, `cForm` of `theorem/GridTiedConverter/GFM/QVDroopVirtualFold.lean`;
  `Model.hopf_data` on the model), with
  `hopfDen = 4 c² ω³ (D + M ω_q k)((D + M ω_q k)² + M² ω²)((D + M ω_q k)² + 4 M² ω²) > 0` and
  `hopfNum` an explicit polynomial of 231 monomials, of degree two in `(ρ, τ)`; so
  `sign ℓ₁ = sign hopfNum` (`Model.sign_firstLyapunov_hopf`, every critical pair). For
  `Z_v = 0` (`ρ = −c`, `τ = a`, `curvatures_of_zero_virtual`) `hopfNum` is `QVDroop.hopfNum`
  (`hopfNum_neg_hopfA`).

Family and connection conclusions.
No new family: connection conclusions on `QVDroopVirtual.family`.
* `mem_den_unstable_of_hopfNum_pos` (`hopfNum > 0`: subcritical, unstable) and
  `mem_den_locallyAsymptoticallyStable_of_hopfNum_neg` (`hopfNum < 0`: supercritical, locally
  asymptotically but not exponentially stable).
* **`mem_den_locallyAsymptoticallyStable_iff_complete`**, **`mem_den_lyapunovStable_iff_complete`**:
  for `M, D, ω_q > 0`, `E* ≠ 0`, off the cusp set (`C = 0 → K_t ≠ 0 ∧ 𝔉 ≠ 0`), the double-zero
  set (`C = G = 0`) and the Bautin set (Hopf point with `hopfNum = 0`), each holds iff the point
  is an equilibrium with `A, C, G > 0`, or a Hopf point with `hopfNum < 0`.
* Witnesses at no load with a resistive–inductive virtual impedance (`R_g = X_g = R_v = 1`,
  `E* = V = 1`, `δ* = 0`): `hopfSuper` (`X_v = 1/2`, `hopfNum < 0`, locally asymptotically
  stable) and `hopfSub` (`X_v = 2`, `hopfNum > 0`, unstable); both signs occur. Hence the
  Hurwitz translations of the family are not exact (`not_exact_locallyAsymptoticallyStable`,
  `not_exact_lyapunovStable`).

Corrections and limits.
* Located, not decided: the Bautin set off the path of `QVDroopVirtualBautin`
  (`QVDroopVirtual.bautinPath_mem_den_unstable_of_bautinQuartic_eq_zero` decides the point of
  that path).
* The hypotheses on the cusp and double-zero sets of the two complete theorems are decided
  elsewhere: the cusp points `C = 𝔉 = 0` in
  `theorem/GridTiedConverter/GFM/QVDroopVirtualCusp.lean` (none in the physical range with
  `Q_tδ ≠ 0`, `QVDroopVirtual.foldQuad_ne_zero_of_physical`), the double zero `C = G = 0`
  (Bogdanov–Takens) in `theorem/GridTiedConverter/GFM/QVDroopVirtualBT.lean`;
  in the physical range with damping both are dropped in
  `theorem/GridTiedConverter/GFM/QVDroopVirtualMembership.lean`
  (`QVDroopVirtual.mem_den_locallyAsymptoticallyStable_iff_of_physical_complete`, off the folds
  with `Q_tδ = 0`, `n_q (∂P_t/∂E) ∂²Q_t/∂δ² = K_t ∂²P_t/∂δ²` and the Bautin set).
-/
