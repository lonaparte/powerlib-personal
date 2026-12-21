import theorem.ParametricResonance.PolynomialFieldJets
import theorem.ParametricResonance.TwoStateCounterexample
import theorem.ParametricResonance.ForcedOrbitThirdMultiplier

/-! # The two-state counterexample at L0: the forced orbit of a polynomial field

`TwoStateCounterexample.two_state_family` computes `Δ = 0` and
`Δ₃(b, d) = π²(5563 − 1728b + 8640d + 6480b² − 17280bd + 11520d²)/11520` for the family
`ẍ + x + x² + b x³ − d x ẋ² = 3ε cos 2t − ε ẋ` from its variational data (`cexA1c`, `cexR2`,
`cexR3`), but leaves open that these are the data of the actual nonlinear field. This file states
the field (`cexField`: `F(z, w) = (−z₁, z₀ + z₀² + b z₀³ − d z₀ z₁² − w)` in the modal coordinates
`z = (x, −ẋ)` on `ℝ^{Fin 2 ⊕ ∅}`, a `PolynomialField.polyField`; `cexField_oscillator` reads its
solutions back as solutions of the scalar equation), identifies its smooth data at `q₀ = (0, 0)`
with those matrices (`cex_smooth_data`: `∂ₓF(q₀) = complexSymm(0, 1)`, `∂_wF = −e₁`, `A₁ = cexA1c`,
`A₂ = cexR2`, `A₃ = cexR3`, and the forced responses `y₂`, `y₃` solve `ẏₖ = ∂ₓF(q₀) yₖ + hₖ`), and
concludes at L0 for every `(b, d)` (drive `w = 3ε cos 2t`, `ω = 2`, `T = π`, damping `εA₀'`,
`σ = 1/2`):
* `two_state_family_L0` — for all small `ε > 0` the forced `π`-periodic orbit exists in the ball
  `‖y‖ ≤ cε`; if `Δ₃ > 0` every Floquet multiplier of every such orbit lies inside the unit
  circle and the orbit is locally exponentially stable; if `Δ₃ < 0` it is Floquet unstable and
  unstable for the nonlinear system (`ForcedOrbitThird.smooth_orbit_boundary_third_floquet`,
  `ForcedOrbitSecond.smooth_orbit_L0`);
* `two_state_family_multiplier` — a real multiplier with `|μ_c − (−1 + (Δ₃/π) ε³)| ≤ K ε⁴`
  (`Δ₃/(2σT) = Δ₃/π`, `ThirdMultiplier.smooth_orbit_critical_multiplier_third`);
* `two_state_family_stable` (`Δ₃ > 0`) and `two_state_family_unstable` (`Δ₃ < 0`) — location and
  verdict for one radius: `−1 < μ_c` and, by Liouville's formula
  `det M = exp ∫₀^π tr J = exp(−πε + O(ε²))` (`tr ∂ₓF(z, w) = −2d z₀ z₁`), the second multiplier
  `det M/μ_c` inside the unit circle as well; respectively `μ_c < −1`;
* `two_state_counterexample_unstable` (`b = −2`, `d = −3/2`: `Δ₃ = −(3941/11520)π²`,
  `μ_c = −1 − (3941π/11520) ε³ + O(ε⁴) < −1`) and `two_state_duffing_stable` (`d = 0`, every `b`:
  `Δ₃ = π²(6480b² − 1728b + 5563)/11520 > 0`).

Scope.
* One explicit two-parameter family of normalized forced oscillators (two states, no stable
  block, zero detuning); generic mathematics, no engineering model.
* The constants `c`, `K` are existential, the statements hold for all sufficiently small
  `ε > 0`. The radius of `two_state_family_L0` and that of `two_state_family_multiplier` are not
  compared (the quoted theorems state existence in their ball, not uniqueness in a larger one);
  `two_state_family_stable` and `two_state_family_unstable` carry location and verdict for one
  radius.
* The conic `Δ₃(b, d) = 0` (e.g. `b = −5563/4752`, `d = −5563/6336`) is decided at
  every order in `theorem/ParametricResonance/TwoStateConicAllOrders.lean`
  (`TwoStateConicAllOrders.two_state_conic_all_orders`; `κ₃ = 0`,
  `TwoStateReversible.two_state_conic_kappa_four`).
* Numerically (a research note, not a theorem), integrating `cexField` directly:
  `(μ_c + 1)/ε³ = −1.07164, −1.07396, −1.07455` at `ε = 0.04, 0.02, 0.01` for `b = −2`,
  `d = −3/2` (predicted `Δ₃/π = −1.07474`); `1.51616, 1.51685, 1.51702` for `b = d = 0`
  (`1.51707`); `2.80601, 2.81126, 2.81255` for `b = 1`, `d = 0` (`2.81298`).

Source: the open item of `theorem/ParametricResonance/TwoStateCounterexample.lean` (Scope: the
analytic hypotheses of the smooth third-order theorems not discharged for this polynomial field);
`PolynomialField.smDx_polyField_mulVec`, `PolynomialField.smB2_polyField_mulVec`,
`PolynomialField.smH3_polyField`, `PolynomialField.smB3_polyField_mulVec`,
`TwoStateCounterexample.two_state_family`, `ForcedOrbitThird.smooth_orbit_boundary_third_floquet`,
`ForcedOrbitSecond.smooth_orbit_L0`, `ThirdMultiplier.smooth_orbit_critical_multiplier_third`,
`Periodic.det_monodromy` (Liouville's formula).

Results.
* `u0`, `u1`, `crd`, `cexLin`, `cexQuad`, `cexCub`, `cexField`, `cexField_apply`,
  `matX_cexField`, `cexField_oscillator` — the field and its Jacobian in coordinates.
* `lift2`, `cexZ`, `cexOrb2`, `cexOrb3`, `cex_smooth_data` — its smooth data (the decisive
  quantity `TwoStateCounterexample.cexDelta3`).
* `two_state_family_L0`, `two_state_family_multiplier`, `two_state_family_stable`,
  `two_state_family_unstable` — the family at L0.
* `two_state_counterexample_unstable`, `two_state_duffing_stable` — the two instances.

Corrections.
* `theorem/ParametricResonance/TwoStateCounterexample.lean` reads the cubic coefficient as
  `b = −β` for `ẍ + x + x² + βx³ − δxẋ² = …`; with `z = (x, −ẋ)` and
  `C(z, z, z) = (0, b z₀³ − d z₀ z₁²)` it is `b = β` (as in its own example
  `ẍ + x + x² − 2x³ + (3/2)xẋ²` for `b = −2`), by `cexField_oscillator` and numerically.

Family and connection conclusions.
None: static evidence on periodically forced ODEs (forced orbit, Floquet multipliers, local
exponential stability and instability).
-/

noncomputable section
namespace powerlib.ParametricResonance.TwoStateCounterexampleOrbit

set_option maxSynthPendingDepth 3

open Matrix Set Filter Topology Complex
open scoped Matrix.Norms.Operator
open PolynomialField
open TwoStateCounterexample
open ForcedOrbit (matX smDx smM1 smA1 smJ harm)
open ForcedOrbitSecond (smH2 smB2 orbitMixed)
open ForcedOrbitThird (smH3 smB3)
open RemainderThird (physThird)
open Transform (complexSymm)
open BlockAveraging (physLeft physRight expS)

local notation "X₂" => Fin 2 ⊕ Empty

/-! ## The field -/

/-- The unit vector `e₀` (the coordinate `z₀ = x`). -/
def u0 : X₂ → ℝ := Pi.single (Sum.inl 0) 1

/-- The unit vector `e₁` (the coordinate `z₁ = −ẋ`). -/
def u1 : X₂ → ℝ := Pi.single (Sum.inl 1) 1

/-- The coordinate functional `z ↦ zᵢ`. -/
def crd (i : X₂) : (X₂ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

/-- The linear part `A z = (−z₁, z₀)` (`complexSymm 0 1`). -/
def cexLin : (X₂ → ℝ) →L[ℝ] X₂ → ℝ :=
  (crd (Sum.inl 1)).smulRight (-u0) + (crd (Sum.inl 0)).smulRight u1

/-- The quadratic part `Q(u, v) = (0, u₀ v₀)`. -/
def cexQuad : (X₂ → ℝ) →L[ℝ] (X₂ → ℝ) →L[ℝ] X₂ → ℝ :=
  (crd (Sum.inl 0)).smulRight ((crd (Sum.inl 0)).smulRight u1)

/-- The cubic part `C(u, v, w) = (0, b u₀ v₀ w₀ − d u₀ v₁ w₁)`. -/
def cexCub (b d : ℝ) : (X₂ → ℝ) →L[ℝ] (X₂ → ℝ) →L[ℝ] (X₂ → ℝ) →L[ℝ] X₂ → ℝ :=
  (crd (Sum.inl 0)).smulRight ((crd (Sum.inl 0)).smulRight ((crd (Sum.inl 0)).smulRight (b • u1))) -
    (crd (Sum.inl 0)).smulRight ((crd (Sum.inl 1)).smulRight ((crd (Sum.inl 1)).smulRight (d • u1)))

/-- The field `F(z, w) = (−z₁, z₀ + z₀² + b z₀³ − d z₀ z₁² − w)` of
`ẍ + x + x² + b x³ − d x ẋ² = w` in the modal coordinates `z = (x, −ẋ)`. -/
def cexField (b d : ℝ) : (X₂ → ℝ) × ℝ → X₂ → ℝ :=
  polyField cexLin cexQuad (cexCub b d) (-u1)

/-- The field in coordinates. -/
@[tmio T, powerlib_foundation] theorem cexField_apply (b d : ℝ) (q : (X₂ → ℝ) × ℝ) :
    cexField b d q (Sum.inl 0) = -q.1 (Sum.inl 1) ∧
      cexField b d q (Sum.inl 1) = q.1 (Sum.inl 0) + q.1 (Sum.inl 0) ^ 2 +
        b * q.1 (Sum.inl 0) ^ 3 - d * q.1 (Sum.inl 0) * q.1 (Sum.inl 1) ^ 2 - q.2 := by
  simp [cexField, polyField, cexLin, cexQuad, cexCub, crd, u0, u1]
  ring

/-- The Jacobian of the field in coordinates: `∂ₓF(z, w) = (0, −1; 1 + 2z₀ + 3b z₀² − d z₁²,
−2d z₀ z₁)`. -/
@[tmio T, powerlib_foundation] theorem matX_cexField (b d : ℝ) (q : (X₂ → ℝ) × ℝ) :
    matX (cexField b d) q = fromBlocks !![0, -1; 1 + 2 * q.1 (Sum.inl 0) +
      3 * b * q.1 (Sum.inl 0) ^ 2 - d * q.1 (Sum.inl 1) ^ 2,
      -(2 * d * q.1 (Sum.inl 0) * q.1 (Sum.inl 1))] 0 0 0 := by
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  rw [cexField, matX_polyField_mulVec]
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [cexLin, cexQuad, cexCub, crd, u0, u1, fromBlocks, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring
  · exact i.elim

/-- **The field is the forced oscillator.** If `y` solves `ẏ = F(y, 3ε cos 2t) + ε A₀' y`
(`A₀' z = (0, −z₁)`), then `x = y₀` and `v = −y₁` satisfy `ẋ = v`,
`v̇ = −x − x² − b x³ + d x v² + 3ε cos 2t − ε v`: `ẍ + x + x² + b x³ − d x ẋ² = 3ε cos 2t − ε ẋ`. -/
@[tmio T, powerlib_foundation] theorem cexField_oscillator (b d ε : ℝ) {y : ℝ → X₂ → ℝ}
    (hy : ∀ t, HasDerivAt y (cexField b d (y t, ε * (3 * Real.cos (2 * t))) +
      ε • (cexA0' *ᵥ y t)) t) (t : ℝ) :
    HasDerivAt (fun t => y t (Sum.inl 0)) (-y t (Sum.inl 1)) t ∧
      HasDerivAt (fun t => -y t (Sum.inl 1)) (-y t (Sum.inl 0) - y t (Sum.inl 0) ^ 2 -
        b * y t (Sum.inl 0) ^ 3 + d * y t (Sum.inl 0) * (-y t (Sum.inl 1)) ^ 2 +
        3 * ε * Real.cos (2 * t) - ε * (-y t (Sum.inl 1))) t := by
  obtain ⟨e0, e1⟩ := cexField_apply b d (y t, ε * (3 * Real.cos (2 * t)))
  have h0 := hasDerivAt_pi.1 (hy t) (Sum.inl 0)
  have h1 := (hasDerivAt_pi.1 (hy t) (Sum.inl 1)).neg
  refine ⟨?_, ?_⟩
  · convert h0 using 1
    simp [e0, cexA0', Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      fromBlocks]
  · convert h1 using 1
    simp [e1, cexA0', Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      fromBlocks]
    ring


/-! ## The data of the smooth forced-orbit theorems -/

/-- A vector of `ℝ²` on `ℝ^{Fin 2 ⊕ ∅}`. -/
def lift2 (v : Fin 2 → ℝ) : X₂ → ℝ := Sum.elim v (fun e => e.elim)

/-- The first-order forced response `z` (`y₁ = Re{z e^{2jt}} = (−cos 2t, −2 sin 2t)`). -/
def cexZ : X₂ → ℂ := Sum.elim ![-1, 2 * I] (fun e => e.elim)

/-- The second-order forced response on `ℝ^{Fin 2 ⊕ ∅}`. -/
def cexOrb2 (t : ℝ) : X₂ → ℝ := lift2 (cexY2 t)

/-- The third-order forced response on `ℝ^{Fin 2 ⊕ ∅}`. -/
def cexOrb3 (b d t : ℝ) : X₂ → ℝ := lift2 (cexY3 b d t)

@[tmio T, powerlib_foundation] private theorem hasDerivAt_lift2 {f : ℝ → Fin 2 → ℝ}
    {f' : Fin 2 → ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => lift2 (f t)) (lift2 f') t := by
  refine hasDerivAt_pi.2 fun i => ?_
  rcases i with i | i
  · exact hasDerivAt_pi.1 h i
  · exact i.elim

@[tmio T, powerlib_foundation] private theorem harm_cexZ (t : ℝ) :
    harm cexZ 2 t = lift2 (cexY1 t) := by
  funext i
  rcases i with i | i
  · fin_cases i
    · simp [harm, cexZ, lift2, cexY1, Real.cos_two_mul]; ring
    · simp [harm, cexZ, lift2, cexY1, Real.sin_two_mul]; ring
  · exact i.elim

@[tmio T, powerlib_foundation] private theorem cex_matX (b d : ℝ) :
    matX (cexField b d) (0, 0) = fromBlocks (complexSymm 0 1) 0 0 0 := by
  rw [cexField, matX_polyField_zero]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix'_apply, cexLin, crd, u0, u1,
      Transform.complexSymm]
  all_goals first | exact i.elim | exact j.elim

@[tmio T, powerlib_foundation] private theorem cex_F0 (b d : ℝ) : cexField b d (0, 0) = 0 := by
  rw [cexField, polyField_zero, zero_smul]

@[tmio T, powerlib_foundation] private theorem cex_hz (b d : ℝ) :
    (((2 : ℝ) : ℂ) * I) • cexZ - (matX (cexField b d) (0, 0)).map (algebraMap ℝ ℂ) *ᵥ cexZ =
      ((3 : ℝ) : ℂ) • fun i => ((fderiv ℝ (cexField b d) (0, 0) (0, 1) i : ℝ) : ℂ) := by
  rw [cex_matX, cexField, fderivW_polyField]
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [cexZ, u1, Transform.complexSymm, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type,
      Fin.sum_univ_two, fromBlocks]
    all_goals (ring_nf; simp [Complex.ext_iff]; try norm_num)
  · exact i.elim


@[tmio T, powerlib_foundation] private theorem cex_A1 (b d : ℝ) :
    smA1 (cexField b d) (0, 0) 3 cexZ = cexA1c := by
  ext i j
  rw [cexField, smA1_polyField_apply]
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;> simp [cexA1c, cexQuad, crd, u1, cexZ, fromBlocks,
      Complex.ext_iff]
    all_goals norm_num
  all_goals first | exact i.elim | exact j.elim

@[tmio T, powerlib_foundation] private theorem cex_R2 (b d : ℝ) :
    (fun t => smDx (cexField b d) (0, 0) (cexOrb2 t) + smB2 (cexField b d) (0, 0) 3 2 cexZ t) =
      cexR2 b d := by
  funext t
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  rw [Matrix.add_mulVec, cexField, smDx_polyField_mulVec, smB2_polyField_mulVec, harm_cexZ]
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [cexR2, cexA2, cexQuad, cexCub, crd, u1, cexOrb2, lift2, fromBlocks,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    all_goals ring
  · exact i.elim

@[tmio T, powerlib_foundation] private theorem cex_R3 (b d : ℝ) :
    (fun t => smDx (cexField b d) (0, 0) (cexOrb3 b d t) +
      smB3 (cexField b d) (0, 0) 3 2 cexZ cexOrb2 t) = cexR3 b d := by
  funext t
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  rw [Matrix.add_mulVec, cexField, smDx_polyField_mulVec, smB3_polyField_mulVec, harm_cexZ]
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [cexR3, cexA3, cexQuad, cexCub, crd, u1, cexOrb2, cexOrb3, lift2,
      fromBlocks, symC, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    all_goals ring
  · exact i.elim

@[tmio T, powerlib_foundation] private theorem cex_h2 (b d t : ℝ) :
    HasDerivAt cexOrb2 (matX (cexField b d) (0, 0) *ᵥ cexOrb2 t +
      smH2 (cexField b d) (0, 0) 3 2 cexA0' cexZ t) t := by
  have h : HasDerivAt cexOrb2 _ t := hasDerivAt_lift2 ((cex_responses b d).2.1 t)
  convert h using 1
  rw [cex_matX, cexField, smH2_polyField, harm_cexZ]
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [cexQuad, crd, u1, cexOrb2, lift2, fromBlocks, cexA0',
      Transform.complexSymm,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    all_goals ring
  · exact i.elim

@[tmio T, powerlib_foundation] private theorem cex_h3 (b d t : ℝ) :
    HasDerivAt (cexOrb3 b d) (matX (cexField b d) (0, 0) *ᵥ cexOrb3 b d t +
      smH3 (cexField b d) (0, 0) 3 2 cexA0' cexZ cexOrb2 t) t := by
  have h : HasDerivAt (cexOrb3 b d) _ t := hasDerivAt_lift2 ((cex_responses b d).2.2 t)
  convert h using 1
  rw [cex_matX, cexField, smH3_polyField, harm_cexZ]
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [cexQuad, cexCub, crd, u1, cexOrb2, cexOrb3, lift2, fromBlocks, cexA0',
      Transform.complexSymm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    all_goals ring
  · exact i.elim


@[tmio T, powerlib_foundation] private theorem cexOrb2_periodic (t : ℝ) :
    cexOrb2 (t + 2 * Real.pi / 2) = cexOrb2 t := by
  rw [show 2 * Real.pi / 2 = Real.pi by ring]
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [cexOrb2, lift2, cexY2, Real.cos_add_pi, Real.sin_add_pi]
    all_goals ring
  · exact i.elim

@[tmio T, powerlib_foundation] private theorem cexOrb3_periodic (b d t : ℝ) :
    cexOrb3 b d (t + 2 * Real.pi / 2) = cexOrb3 b d t := by
  rw [show 2 * Real.pi / 2 = Real.pi by ring]
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [cexOrb3, lift2, cexY3, Real.cos_add_pi, Real.sin_add_pi]
    all_goals ring
  · exact i.elim

@[tmio T, powerlib_foundation] private theorem cex_hsr :
    spectralRadius ℂ ((expS (0 : Matrix Empty Empty ℝ) (2 * Real.pi / 2)).map
      (algebraMap ℝ ℂ)) < 1 := by
  rw [Subsingleton.elim ((expS (0 : Matrix Empty Empty ℝ) (2 * Real.pi / 2)).map
    (algebraMap ℝ ℂ)) 0, spectrum.spectralRadius_zero]
  exact zero_lt_one

@[tmio T, powerlib_foundation] private theorem cex_hA0 (b d : ℝ) :
    (1 : Matrix X₂ X₂ ℝ) * matX (cexField b d) (0, 0) * 1 =
      fromBlocks (complexSymm 0 (2 / 2)) 0 0 (0 : Matrix Empty Empty ℝ) := by
  rw [Matrix.one_mul, Matrix.mul_one, cex_matX]
  norm_num

@[tmio T, powerlib_foundation] private theorem cex_hs :
    (physLeft (1 : Matrix X₂ X₂ ℝ) ⬝ᵥ (cexA0'.map (algebraMap ℝ ℂ) *ᵥ
      physRight (1 : Matrix X₂ X₂ ℝ))).re < 0 := by
  rw [(two_state_family 0 0).1]
  norm_num

@[tmio T, powerlib_foundation] private theorem cex_hbd (b d : ℝ) :
    ‖physLeft (1 : Matrix X₂ X₂ ℝ) ⬝ᵥ (cexA0'.map (algebraMap ℝ ℂ) *ᵥ
      physRight (1 : Matrix X₂ X₂ ℝ))‖ ^ 2 =
    ‖physLeft (1 : Matrix X₂ X₂ ℝ) ⬝ᵥ (smA1 (cexField b d) (0, 0) 3 cexZ *ᵥ
      star (physRight (1 : Matrix X₂ X₂ ℝ))) / 2‖ ^ 2 := by
  rw [cex_A1, (two_state_family b d).1, (two_state_family b d).2.1]
  simp

/-- **The smooth data of the field** are the data of `TwoStateCounterexample`: at `q₀ = (0, 0)`
the field vanishes, `∂ₓF(q₀) = complexSymm(0, 1)`, `∂_wF = −e₁` (drive `V̂ = 3`, `ω = 2`), the
first-order response is `Re{z e^{2jt}} = y₁`, the pump is `A₁ = cexA1c`, `cexOrb2`, `cexOrb3` are
periodic solutions of `ẏ₂ = ∂ₓF(q₀) y₂ + h₂`, `ẏ₃ = ∂ₓF(q₀) y₃ + h₃` (`h₂ = smH2`, `h₃ = smH3`),
and `D_x(∂ₓF)(q₀)[y₂] + B₂ = cexR2`, `D_x(∂ₓF)(q₀)[y₃] + B₃ = cexR3`
(`PolynomialField.smDx_polyField_mulVec` … `PolynomialField.smB3_polyField_mulVec`). -/
@[tmio T, powerlib_foundation] theorem cex_smooth_data (b d : ℝ) :
    cexField b d (0, 0) = 0 ∧ matX (cexField b d) (0, 0) = fromBlocks (complexSymm 0 1) 0 0 0 ∧
    fderiv ℝ (cexField b d) (0, 0) (0, 1) = -u1 ∧ (∀ t, harm cexZ 2 t = lift2 (cexY1 t)) ∧
    smA1 (cexField b d) (0, 0) 3 cexZ = cexA1c ∧
    (∀ t, cexOrb2 (t + 2 * Real.pi / 2) = cexOrb2 t) ∧
    (∀ t, HasDerivAt cexOrb2 (matX (cexField b d) (0, 0) *ᵥ cexOrb2 t +
      smH2 (cexField b d) (0, 0) 3 2 cexA0' cexZ t) t) ∧
    (∀ t, cexOrb3 b d (t + 2 * Real.pi / 2) = cexOrb3 b d t) ∧
    (∀ t, HasDerivAt (cexOrb3 b d) (matX (cexField b d) (0, 0) *ᵥ cexOrb3 b d t +
      smH3 (cexField b d) (0, 0) 3 2 cexA0' cexZ cexOrb2 t) t) ∧
    (fun t => smDx (cexField b d) (0, 0) (cexOrb2 t) + smB2 (cexField b d) (0, 0) 3 2 cexZ t) =
      cexR2 b d ∧
    (fun t => smDx (cexField b d) (0, 0) (cexOrb3 b d t) +
      smB3 (cexField b d) (0, 0) 3 2 cexZ cexOrb2 t) = cexR3 b d :=
  ⟨cex_F0 b d, cex_matX b d, by rw [cexField, fderivW_polyField], harm_cexZ, cex_A1 b d,
    cexOrb2_periodic, cex_h2 b d, cexOrb3_periodic b d, cex_h3 b d, cex_R2 b d, cex_R3 b d⟩

@[tmio T, powerlib_foundation] private theorem cex_Delta (b d : ℝ) :
    orbitMixed (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0'
      (smA1 (cexField b d) (0, 0) 3 cexZ)
      (fun t => smDx (cexField b d) (0, 0) (cexOrb2 t) + smB2 (cexField b d) (0, 0) 3 2 cexZ t) =
      0 ∧
    physThird (1 : Matrix X₂ X₂ ℝ) 1 (0 : Matrix Empty Empty ℝ) 2 cexA0'
      (smA1 (cexField b d) (0, 0) 3 cexZ)
      (fun t => smDx (cexField b d) (0, 0) (cexOrb2 t) + smB2 (cexField b d) (0, 0) 3 2 cexZ t)
      (fun t => smDx (cexField b d) (0, 0) (cexOrb3 b d t) +
        smB3 (cexField b d) (0, 0) 3 2 cexZ cexOrb2 t) = cexDelta3 b d := by
  rw [cex_A1, cex_R2, cex_R3]
  exact ⟨(two_state_family b d).2.2.1, (two_state_family b d).2.2.2⟩

/-- The L1/L0 data in the raw form of `ForcedOrbitThird.smooth_orbit_boundary_third_floquet`. -/
@[tmio T, powerlib_foundation] private theorem cex_raw (b d : ℝ) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + 2 * Real.pi / 2) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧ ∀ t, HasDerivAt y (cexField b d (((0, 0) : (X₂ → ℝ) × ℝ).1 + y t,
          ((0, 0) : (X₂ → ℝ) × ℝ).2 + ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) ∧
      (0 < cexDelta3 b d →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X₂ → ℝ, (∀ t, y (t + 2 * Real.pi / 2) = y t) →
          (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (cexField b d (((0, 0) : (X₂ → ℝ) × ℝ).1 +
            y t, ((0, 0) : (X₂ → ℝ) × ℝ).2 + ε * (3 * Real.cos (2 * t))) +
              ε • (cexA0' *ᵥ y t)) t) →
          ∀ (μ : ℂ) (v : X₂ → ℂ), v ≠ 0 →
            (Periodic.monodromy (fun t => smJ (cexField b d) (0, 0) 3 2 cexA0' ε t (y t))
              (2 * Real.pi / 2) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (cexDelta3 b d < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X₂ → ℝ, (∀ t, y (t + 2 * Real.pi / 2) = y t) →
          (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (cexField b d (((0, 0) : (X₂ → ℝ) × ℝ).1 +
            y t, ((0, 0) : (X₂ → ℝ) × ℝ).2 + ε * (3 * Real.cos (2 * t))) +
              ε • (cexA0' *ᵥ y t)) t) →
          Periodic.FloquetUnstable (fun t => smJ (cexField b d) (0, 0) 3 2 cexA0' ε t (y t))
            (2 * Real.pi / 2)) := by
  have hF : ContDiffAt ℝ 5 (cexField b d) (0, 0) :=
    (contDiff_polyField _ _ _ _).contDiffAt.of_le le_top
  obtain ⟨hΔ, hΔ₃⟩ := cex_Delta b d
  have h := ForcedOrbitThird.smooth_orbit_boundary_third_floquet (Y := Empty) hF (cex_F0 b d)
    (Vh := 3) (by norm_num : (0 : ℝ) < 2) (P := 1) (Q := 1) (Matrix.one_mul 1) (Matrix.one_mul 1)
    (0 : Matrix Empty Empty ℝ) (cex_hA0 b d) cex_hsr (z := cexZ) (cex_hz b d) cexA0'
    (y₂ := cexOrb2) cexOrb2_periodic (cex_h2 b d) (y₃ := cexOrb3 b d) (cexOrb3_periodic b d)
    (cex_h3 b d) cex_hs (cex_hbd b d) hΔ
  rw [hΔ₃] at h
  exact h


/-! ## The forced orbit at L0 -/

/-- **The family at L0.** For every `(b, d)` and all small `ε > 0` the forced `π`-periodic orbit
`y` of `ż = F(z, 3ε cos 2t) + εA₀' z` exists with `‖y‖ ≤ cε`. If `Δ₃(b, d) > 0`, every Floquet
multiplier of the variational equation `ξ̇ = (∂ₓF(y(t), 3ε cos 2t) + εA₀') ξ` of every such orbit
lies inside the unit circle and the orbit is locally exponentially stable for the nonlinear
system; if `Δ₃(b, d) < 0`, the orbit is Floquet unstable and unstable from every initial time
(`ForcedOrbitThird.smooth_orbit_boundary_third_floquet` with `cex_smooth_data`,
`ForcedOrbitSecond.smooth_orbit_L0`). -/
@[tmio T, powerlib_foundation] theorem two_state_family_L0 (b d : ℝ) :
    ∃ c, 0 ≤ c ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (cexField b d (y t, ε * (3 * Real.cos (2 * t))) +
          ε • (cexA0' *ᵥ y t)) t) ∧
      (0 < cexDelta3 b d →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) →
          (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (cexField b d (y t,
            ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) →
          (∀ (μ : ℂ) (v : X₂ → ℂ), v ≠ 0 →
            (Periodic.monodromy (fun t => matX (cexField b d) (y t, ε * (3 * Real.cos (2 * t))) +
              ε • cexA0') Real.pi 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
          ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → X₂ → ℝ),
            IsIntegralCurveOn x (fun t v => cexField b d (v, ε * (3 * Real.cos (2 * t))) +
              ε • (cexA0' *ᵥ v)) (Ici s) →
            ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
              ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖) ∧
      (cexDelta3 b d < 0 →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) →
          (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (cexField b d (y t,
            ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) →
          Periodic.FloquetUnstable (fun t => matX (cexField b d) (y t,
            ε * (3 * Real.cos (2 * t))) + ε • cexA0') Real.pi ∧
          ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → X₂ → ℝ) (t : ℝ), s ≤ t ∧
            IsIntegralCurveOn x (fun t v => cexField b d (v, ε * (3 * Real.cos (2 * t))) +
              ε • (cexA0' *ᵥ v)) (Icc s t) ∧ ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖) := by
  obtain ⟨c, hc, hex, hst, hun⟩ := cex_raw b d
  have hL0 := ForcedOrbitSecond.smooth_orbit_L0
    ((contDiff_polyField cexLin cexQuad (cexCub b d) (-u1)).contDiffAt.of_le le_top)
    (cex_F0 b d) 3 (ω := 2) (by norm_num) cexA0' c
  have hπ : (2 : ℝ) * Real.pi / 2 = Real.pi := by ring
  simp only [ForcedOrbit.smJ, ForcedOrbit.smJV, smul_eq_mul, zero_add, hπ] at hex hst hun hL0
  refine ⟨c, hc, hex, fun h => ?_, fun h => ?_⟩
  · filter_upwards [hst h, hL0] with ε h1 h2 y hp hb ho
    exact ⟨h1 y hp hb ho, (h2 y hp hb ho).1 (h1 y hp hb ho)⟩
  · filter_upwards [hun h, hL0] with ε h1 h2 y hp hb ho
    exact ⟨h1 y hp hb ho, (h2 y hp hb ho).2 (h1 y hp hb ho)⟩


/-- **The critical multiplier of the family.** For every `(b, d)` and all small `ε > 0` the
forced orbit exists with `‖y‖ ≤ cε`, and the monodromy of the variational equation of every such
orbit has a real eigenvalue `μ_c` with `|μ_c − (−1 + (Δ₃(b, d)/π) ε³)| ≤ K ε⁴`
(`ThirdMultiplier.smooth_orbit_critical_multiplier_third`, `2σT = π`). -/
@[tmio T, powerlib_foundation] theorem two_state_family_multiplier (b d : ℝ) :
    ∃ c K, 0 ≤ c ∧ 0 ≤ K ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (cexField b d (y t, ε * (3 * Real.cos (2 * t))) +
          ε • (cexA0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (cexField b d (y t,
          ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) →
        ∃ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ ((Periodic.monodromy (fun t => matX (cexField b d)
            (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0') Real.pi 0).map (algebraMap ℝ ℂ)) ∧
          |μ - (-1 + cexDelta3 b d / Real.pi * ε ^ 3)| ≤ K * ε ^ 4 := by
  have hF : ContDiffAt ℝ 5 (cexField b d) (0, 0) :=
    (contDiff_polyField _ _ _ _).contDiffAt.of_le le_top
  obtain ⟨hΔ, hΔ₃⟩ := cex_Delta b d
  have h := ThirdMultiplier.smooth_orbit_critical_multiplier_third (Y := Empty) hF (cex_F0 b d)
    (Vh := 3) (by norm_num : (0 : ℝ) < 2) (P := 1) (Q := 1) (Matrix.one_mul 1) (Matrix.one_mul 1)
    (0 : Matrix Empty Empty ℝ) (cex_hA0 b d) cex_hsr (z := cexZ) (cex_hz b d) cexA0'
    (y₂ := cexOrb2) cexOrb2_periodic (cex_h2 b d) (y₃ := cexOrb3 b d) (cexOrb3_periodic b d)
    (cex_h3 b d) cex_hs (cex_hbd b d) hΔ
  rw [hΔ₃, (two_state_family b d).1] at h
  have hπ : (2 : ℝ) * Real.pi / 2 = Real.pi := by ring
  have hden : 2 * -((-1 / 2 : ℂ)).re * Real.pi = Real.pi := by norm_num
  simp only [ForcedOrbit.smJ, ForcedOrbit.smJV, smul_eq_mul, zero_add, hπ, hden] at h
  obtain ⟨c, hc, hex, K, hK, hmu⟩ := h
  exact ⟨c, K, hc, hK, hex, hmu⟩


/-! ## Two states: the second multiplier from Liouville's formula -/

@[tmio T, powerlib_foundation] private theorem det_two {R : Type*} [CommRing R]
    (N : Matrix X₂ X₂ R) :
    N.det = N (Sum.inl 0) (Sum.inl 0) * N (Sum.inl 1) (Sum.inl 1) -
      N (Sum.inl 0) (Sum.inl 1) * N (Sum.inl 1) (Sum.inl 0) := by
  rw [← Matrix.det_reindex_self (Equiv.sumEmpty (Fin 2) Empty) N, Matrix.det_fin_two]
  rfl

@[tmio T, powerlib_foundation] private theorem trace_two {R : Type*} [CommRing R]
    (N : Matrix X₂ X₂ R) :
    N.trace = N (Sum.inl 0) (Sum.inl 0) + N (Sum.inl 1) (Sum.inl 1) := by
  simp [Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- A real `2 × 2` matrix with a real eigenvalue `μ`: every eigenvalue is `μ` or `tr − μ`, and
`μ (tr − μ) = det`. -/
@[tmio T, powerlib_foundation] private theorem eig_two {M : Matrix X₂ X₂ ℝ} {μ : ℝ}
    (hμ : (μ : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))) {ν : ℂ} {v : X₂ → ℂ} (hv : v ≠ 0)
    (hν : M.map (algebraMap ℝ ℂ) *ᵥ v = ν • v) :
    (ν = μ ∨ ν = ((M.trace - μ : ℝ) : ℂ)) ∧ μ * (M.trace - μ) = M.det := by
  have hP : ∀ l : ℂ, (l • (1 : Matrix X₂ X₂ ℂ) - M.map (algebraMap ℝ ℂ)).det =
      l ^ 2 - (M.trace : ℂ) * l + (M.det : ℂ) := by
    intro l
    rw [det_two, trace_two, det_two]
    simp
    ring
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, hP] at hμ
  have h0 : (ν • (1 : Matrix X₂ X₂ ℂ) - M.map (algebraMap ℝ ℂ)) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hν, sub_self]
  have hν' := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, h0⟩
  rw [hP] at hν'
  refine ⟨?_, ?_⟩
  · have hf : (ν - μ) * (ν - ((M.trace - μ : ℝ) : ℂ)) = 0 := by
      push_cast
      linear_combination hν' - hμ
    rcases mul_eq_zero.1 hf with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (sub_eq_zero.1 h)
  · have hc : ((μ * (M.trace - μ) : ℝ) : ℂ) = (M.det : ℂ) := by
      push_cast
      linear_combination -hμ
    exact_mod_cast hc

/-- The trace of the Jacobian: `tr ∂ₓF(z, w) = −2d z₀ z₁`. -/
@[tmio T, powerlib_foundation] private theorem cex_trace (b d : ℝ) (q : (X₂ → ℝ) × ℝ) :
    (matX (cexField b d) q).trace = -2 * d * q.1 (Sum.inl 0) * q.1 (Sum.inl 1) := by
  rw [trace_two]
  have h : ∀ i : X₂, matX (cexField b d) q i i =
      (matX (cexField b d) q *ᵥ Pi.single i 1) i := fun i => by
    rw [Matrix.mulVec_single_one]; rfl
  rw [h, h, cexField, matX_polyField_mulVec, matX_polyField_mulVec]
  simp [cexLin, cexQuad, cexCub, crd, u0, u1]
  ring

@[tmio T, powerlib_foundation] private theorem exp_le_half {x : ℝ} (h1 : -(1 / 2) ≤ x)
    (h2 : x ≤ 0) : Real.exp x ≤ 1 + x / 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_le]; constructor <;> linarith)
  have h3 := (abs_le.1 h).2
  nlinarith

@[tmio T, powerlib_foundation] private theorem ev_lt {g : ℝ → ℝ} (hg : Continuous g)
    (h0 : g 0 = 0) {r : ℝ} (hr : 0 < r) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε < r := by
  have h := hg.tendsto 0
  rw [h0] at h
  exact (h.eventually (gt_mem_nhds hr)).filter_mono nhdsWithin_le_nhds

/-- **Stability with the critical multiplier above `−1`** for `Δ₃(b, d) > 0`. For all small
`ε > 0` the forced orbit exists with `‖y‖ ≤ cε`, and every such orbit has a real multiplier
`−1 < μ_c` with `|μ_c − (−1 + (Δ₃/π) ε³)| ≤ K ε⁴`, every multiplier inside the unit circle (the
other one is `det M/μ_c`, and `det M = exp ∫₀^π tr J ≤ 1 − πε/4` by Liouville's formula with
`tr J = −2d y₀ y₁ − ε`), and is locally exponentially stable for the nonlinear system. -/
@[tmio T, powerlib_foundation] theorem two_state_family_stable {b d : ℝ}
    (h : 0 < cexDelta3 b d) :
    ∃ c K, 0 ≤ c ∧ 0 ≤ K ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (cexField b d (y t, ε * (3 * Real.cos (2 * t))) +
          ε • (cexA0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (cexField b d (y t,
          ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) →
        (∃ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ ((Periodic.monodromy (fun t => matX (cexField b d)
            (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0') Real.pi 0).map (algebraMap ℝ ℂ)) ∧
          -1 < μ ∧ |μ - (-1 + cexDelta3 b d / Real.pi * ε ^ 3)| ≤ K * ε ^ 4) ∧
        (∀ (ν : ℂ) (v : X₂ → ℂ), v ≠ 0 →
          (Periodic.monodromy (fun t => matX (cexField b d) (y t, ε * (3 * Real.cos (2 * t))) +
            ε • cexA0') Real.pi 0).map (algebraMap ℝ ℂ) *ᵥ v = ν • v → ‖ν‖ < 1) ∧
        ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → X₂ → ℝ),
          IsIntegralCurveOn x (fun t v => cexField b d (v, ε * (3 * Real.cos (2 * t))) +
            ε • (cexA0' *ᵥ v)) (Ici s) →
          ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
            ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖ := by
  obtain ⟨c, K, hc, hK, hex, hmu⟩ := two_state_family_multiplier b d
  have hFc := contDiff_polyField cexLin cexQuad (cexCub b d) (-u1)
  have hL0 := ForcedOrbitSecond.smooth_orbit_L0 (F := cexField b d)
    (hFc.contDiffAt.of_le le_top) (cex_F0 b d) 3 (ω := 2) (by norm_num) cexA0' c
  have hπ : (2 : ℝ) * Real.pi / 2 = Real.pi := by ring
  simp only [ForcedOrbit.smJ, ForcedOrbit.smJV, smul_eq_mul, zero_add, hπ] at hL0
  set a := cexDelta3 b d / Real.pi with ha
  have ha0 : 0 < a := div_pos h Real.pi_pos
  have hpi := Real.pi_pos
  have hJc : Continuous (matX (cexField b d)) := by
    have h1 : Continuous (ForcedOrbit.jacX (cexField b d)) := by
      unfold ForcedOrbit.jacX
      exact (hFc.continuous_fderiv (by simp)).clm_comp continuous_const
    exact ForcedOrbit.continuous_toMatrix.comp h1
  refine ⟨c, K, hc, hK, hex, ?_⟩
  filter_upwards [hmu, hL0, self_mem_nhdsWithin,
    ev_lt (g := fun ε => ε * (K + 1)) (by fun_prop) (by simp) ha0,
    ev_lt (g := fun ε => ε) (by fun_prop) rfl one_pos,
    ev_lt (g := fun ε => (a + K + 1) * ε ^ 2) (by fun_prop) (by simp)
      (by positivity : (0 : ℝ) < Real.pi / 4),
    ev_lt (g := fun ε => 2 * |d| * c ^ 2 * ε) (by fun_prop) (by simp)
      (by norm_num : (0 : ℝ) < 1 / 2),
    ev_lt (g := fun ε => Real.pi * ε) (by fun_prop) (by simp) (by norm_num : (0 : ℝ) < 1 / 4)]
    with ε h1 h2 hε e1 e2 e3 e4 e5 y hp hb ho
  have hε0 : 0 < ε := hε
  have e1' : ε * (K + 1) < a := e1
  have e3' : (a + K + 1) * ε ^ 2 < Real.pi / 4 := e3
  have e4' : 2 * |d| * c ^ 2 * ε < 1 / 2 := e4
  have e5' : Real.pi * ε < 1 / 4 := e5
  obtain ⟨μ, hμs, hμ⟩ := h1 y hp hb ho
  obtain ⟨hlo, hup⟩ := abs_le.1 hμ
  have hK4 : K * ε ^ 4 < a * ε ^ 3 := by
    have h5 : K * ε ≤ (K + 1) * ε := by nlinarith
    have h6 : 0 < ε ^ 3 := by positivity
    calc K * ε ^ 4 = ε ^ 3 * (K * ε) := by ring
      _ ≤ ε ^ 3 * ((K + 1) * ε) := mul_le_mul_of_nonneg_left h5 h6.le
      _ < ε ^ 3 * a := mul_lt_mul_of_pos_left (by linarith) h6
      _ = a * ε ^ 3 := by ring
  have hμlo : -1 < μ := by nlinarith
  have hε1 : ε < 1 := e2
  have hcube : (a + K) * ε ^ 3 < Real.pi * ε / 4 := by
    have h7 : (a + K) * ε ^ 2 < Real.pi / 4 := by
      have : (a + K) * ε ^ 2 ≤ (a + K + 1) * ε ^ 2 := by nlinarith [sq_nonneg ε]
      linarith
    nlinarith
  have hK4' : K * ε ^ 4 ≤ K * ε ^ 3 := by
    have : ε ^ 4 ≤ ε ^ 3 := by nlinarith [pow_pos hε0 3]
    exact mul_le_mul_of_nonneg_left this hK
  have hμup : μ ≤ -1 + (a + K) * ε ^ 3 := by nlinarith
  have hμneg : μ < 0 := by nlinarith
  have hμabs : |μ| = -μ := abs_of_neg hμneg
  -- the variational matrix and Liouville's formula
  set J : ℝ → Matrix X₂ X₂ ℝ := fun t => matX (cexField b d) (y t, ε * (3 * Real.cos (2 * t))) +
    ε • cexA0' with hJd
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (ho t).continuousAt
  have hJcont : Continuous J := by
    rw [hJd]
    exact (hJc.comp (hyc.prodMk (by fun_prop))).add continuous_const
  have hJp : Function.Periodic J Real.pi := by
    intro t
    have e : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
    simp only [hJd, hp t, e, Real.cos_add_two_pi]
  have htrA : cexA0'.trace = -1 := by rw [trace_two]; simp [cexA0']
  have htr : ∀ t, (J t).trace = -2 * d * y t (Sum.inl 0) * y t (Sum.inl 1) - ε := by
    intro t
    rw [hJd]
    simp only [Matrix.trace_add, Matrix.trace_smul, cex_trace, htrA, smul_eq_mul]
    ring
  have hdet := Periodic.det_monodromy hJcont hJp 0
  have hpt : ∀ r, |(J r).trace + ε| ≤ 2 * |d| * c ^ 2 * ε ^ 2 := by
    intro r
    rw [htr r]
    have hy0 : |y r (Sum.inl 0)| ≤ c * ε := (norm_le_pi_norm (y r) _).trans (hb r)
    have hy1 : |y r (Sum.inl 1)| ≤ c * ε := (norm_le_pi_norm (y r) _).trans (hb r)
    have hprod : |y r (Sum.inl 0)| * |y r (Sum.inl 1)| ≤ (c * ε) * (c * ε) :=
      mul_le_mul hy0 hy1 (abs_nonneg _) (by positivity)
    have e6 : -2 * d * y r (Sum.inl 0) * y r (Sum.inl 1) - ε + ε =
        (-2 * d) * (y r (Sum.inl 0) * y r (Sum.inl 1)) := by ring
    rw [e6, abs_mul, abs_mul, abs_mul, abs_neg, abs_two]
    have := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 2 * |d|)
    nlinarith
  have hcI : Continuous fun r => (J r).trace := hJcont.matrix_trace
  have hint_le : ∫ r in (0 : ℝ)..Real.pi, (J r).trace ≤
      Real.pi * (2 * |d| * c ^ 2 * ε ^ 2 - ε) := by
    have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hpi.le
      (hcI.intervalIntegrable 0 Real.pi)
      (intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ => (2 * |d| * c ^ 2 * ε ^ 2 - ε : ℝ)) MeasureTheory.volume 0 Real.pi)
      (fun r _ => by linarith only [(abs_le.1 (hpt r)).2])
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    exact hm
  have hint_ge : Real.pi * (-(2 * |d| * c ^ 2 * ε ^ 2) - ε) ≤
      ∫ r in (0 : ℝ)..Real.pi, (J r).trace := by
    have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hpi.le
      (intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ => (-(2 * |d| * c ^ 2 * ε ^ 2) - ε : ℝ)) MeasureTheory.volume 0 Real.pi)
      (hcI.intervalIntegrable 0 Real.pi)
      (fun r _ => by linarith only [(abs_le.1 (hpt r)).1])
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    exact hm
  generalize hxd : ∫ r in (0 : ℝ)..Real.pi, (J r).trace = x at hdet hint_le hint_ge
  have hsmallc : 2 * |d| * c ^ 2 * ε ^ 2 ≤ ε / 2 := by
    have h9 : 2 * |d| * c ^ 2 * ε ^ 2 = (2 * |d| * c ^ 2 * ε) * ε := by ring
    rw [h9]; nlinarith
  have hx2 : x ≤ -(Real.pi * ε / 2) := by
    have h10 : Real.pi * (2 * |d| * c ^ 2 * ε ^ 2 - ε) ≤ Real.pi * (ε / 2 - ε) :=
      mul_le_mul_of_nonneg_left (by linarith) hpi.le
    linarith
  have hx1 : -(1 / 2) ≤ x := by
    have h10 : Real.pi * (-(ε / 2) - ε) ≤ Real.pi * (-(2 * |d| * c ^ 2 * ε ^ 2) - ε) :=
      mul_le_mul_of_nonneg_left (by linarith) hpi.le
    nlinarith
  have hdetle : (Periodic.monodromy J Real.pi 0).det < -μ := by
    rw [hdet]
    calc Real.exp x ≤ 1 + x / 2 := exp_le_half hx1 (by linarith only [hx2, mul_pos hpi hε0])
      _ ≤ 1 - Real.pi * ε / 4 := by linarith only [hx2]
      _ < 1 - (a + K) * ε ^ 3 := by linarith only [hcube]
      _ ≤ -μ := by linarith only [hμup]
  have hdetpos : 0 < (Periodic.monodromy J Real.pi 0).det := by rw [hdet]; exact Real.exp_pos _
  have hall : ∀ (ν : ℂ) (v : X₂ → ℂ), v ≠ 0 →
      (Periodic.monodromy J Real.pi 0).map (algebraMap ℝ ℂ) *ᵥ v = ν • v → ‖ν‖ < 1 := by
    intro ν v hv hνv
    obtain ⟨hor, hprod⟩ := eig_two hμs hv hνv
    rcases hor with rfl | rfl
    · rw [Complex.norm_real, Real.norm_eq_abs, hμabs]; linarith
    · rw [Complex.norm_real, Real.norm_eq_abs]
      set τ := (Periodic.monodromy J Real.pi 0).trace - μ
      set D := (Periodic.monodromy J Real.pi 0).det
      have hτneg : τ < 0 := by
        by_contra hcon
        have : μ * τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hμneg.le (not_lt.1 hcon)
        linarith
      rw [abs_of_neg hτneg]
      by_contra hcon
      have h14 : 1 * (-μ) ≤ (-τ) * (-μ) :=
        mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by linarith)
      have h15 : (-τ) * (-μ) = D := by rw [← hprod]; ring
      linarith
  exact ⟨⟨μ, hμs, hμlo, hμ⟩, hall, (h2 y hp hb ho).1 hall⟩

/-- **Instability with the multiplier below `−1`** for `Δ₃(b, d) < 0`. For all small `ε > 0`
the forced orbit exists with `‖y‖ ≤ cε`, and every such orbit has a real multiplier `μ_c < −1`
with `|μ_c − (−1 + (Δ₃/π) ε³)| ≤ K ε⁴` and is unstable for the nonlinear system from every
initial time (`ForcedOrbitSecond.smooth_orbit_L0`). -/
@[tmio T, powerlib_foundation] theorem two_state_family_unstable {b d : ℝ}
    (h : cexDelta3 b d < 0) :
    ∃ c K, 0 ≤ c ∧ 0 ≤ K ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (cexField b d (y t, ε * (3 * Real.cos (2 * t))) +
          ε • (cexA0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (cexField b d (y t,
          ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) →
        (∃ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ ((Periodic.monodromy (fun t => matX (cexField b d)
            (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0') Real.pi 0).map (algebraMap ℝ ℂ)) ∧
          μ < -1 ∧ |μ - (-1 + cexDelta3 b d / Real.pi * ε ^ 3)| ≤ K * ε ^ 4) ∧
        ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → X₂ → ℝ) (t : ℝ), s ≤ t ∧
          IsIntegralCurveOn x (fun t v => cexField b d (v, ε * (3 * Real.cos (2 * t))) +
            ε • (cexA0' *ᵥ v)) (Icc s t) ∧ ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖ := by
  obtain ⟨c, K, hc, hK, hex, hmu⟩ := two_state_family_multiplier b d
  have hL0 := ForcedOrbitSecond.smooth_orbit_L0
    ((contDiff_polyField cexLin cexQuad (cexCub b d) (-u1)).contDiffAt.of_le le_top)
    (cex_F0 b d) 3 (ω := 2) (by norm_num) cexA0' c
  have hπ : (2 : ℝ) * Real.pi / 2 = Real.pi := by ring
  simp only [ForcedOrbit.smJ, ForcedOrbit.smJV, smul_eq_mul, zero_add, hπ] at hL0
  set a := -(cexDelta3 b d / Real.pi) with ha
  have ha0 : 0 < a := by
    rw [ha, neg_pos]; exact div_neg_of_neg_of_pos h Real.pi_pos
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * (K + 1) < a := by
    have hc : Continuous fun ε : ℝ => ε * (K + 1) := by fun_prop
    have h0 := hc.tendsto 0
    rw [zero_mul] at h0
    exact (h0.eventually (gt_mem_nhds ha0)).filter_mono nhdsWithin_le_nhds
  refine ⟨c, K, hc, hK, hex, ?_⟩
  filter_upwards [hmu, hL0, hsmall, self_mem_nhdsWithin] with ε h1 h2 h3 hε y hp hb ho
  have hε0 : 0 < ε := hε
  obtain ⟨μ, hμs, hμ⟩ := h1 y hp hb ho
  have hlt : μ < -1 := by
    have hup := (abs_le.1 hμ).2
    have hK4 : K * ε ^ 4 < a * ε ^ 3 := by
      have h5 : K * ε ≤ (K + 1) * ε := by nlinarith
      have h6 : 0 < ε ^ 3 := by positivity
      calc K * ε ^ 4 = ε ^ 3 * (K * ε) := by ring
        _ ≤ ε ^ 3 * ((K + 1) * ε) := mul_le_mul_of_nonneg_left h5 h6.le
        _ < ε ^ 3 * a := mul_lt_mul_of_pos_left (by linarith) h6
        _ = a * ε ^ 3 := by ring
    have e : cexDelta3 b d / Real.pi = -a := by rw [ha, neg_neg]
    rw [e] at hup
    nlinarith
  have hfu : Periodic.FloquetUnstable (fun t => matX (cexField b d)
      (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0') Real.pi :=
    ⟨(μ : ℂ), hμs, by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith⟩
  exact ⟨⟨μ, hμs, hlt, hμ⟩, (h2 y hp hb ho).2 hfu⟩

/-- **The counterexample is unstable at L0.** For `ẍ + x + x² − 2x³ + (3/2) x ẋ² =
3ε cos 2t − ε ẋ` (`b = −2`, `d = −3/2`): `Δ₃ = −(3941/11520) π²`, and for all small `ε > 0`
the forced orbit exists and every forced orbit with `‖y‖ ≤ cε` has the multiplier
`μ_c = −1 − (3941π/11520) ε³ + O(ε⁴) < −1` and is unstable for the nonlinear system. -/
@[tmio T, powerlib_foundation] theorem two_state_counterexample_unstable :
    cexDelta3 (-2) (-3 / 2) = -(3941 / 11520) * Real.pi ^ 2 ∧
    ∃ c K, 0 ≤ c ∧ 0 ≤ K ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧ ∀ t, HasDerivAt y (cexField (-2) (-3 / 2)
          (y t, ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (cexField (-2) (-3 / 2) (y t,
          ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) →
        (∃ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ ((Periodic.monodromy (fun t => matX (cexField (-2) (-3 / 2))
            (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0') Real.pi 0).map (algebraMap ℝ ℂ)) ∧
          μ < -1 ∧ |μ - (-1 - 3941 * Real.pi / 11520 * ε ^ 3)| ≤ K * ε ^ 4) ∧
        ∀ s, ∃ η, 0 < η ∧ ∀ δ, 0 < δ → ∃ (x : ℝ → X₂ → ℝ) (t : ℝ), s ≤ t ∧
          IsIntegralCurveOn x (fun t v => cexField (-2) (-3 / 2) (v, ε * (3 * Real.cos (2 * t))) +
            ε • (cexA0' *ᵥ v)) (Icc s t) ∧ ‖x s - y s‖ < δ ∧ η ≤ ‖x t - y t‖ := by
  have hval : cexDelta3 (-2) (-3 / 2) = -(3941 / 11520) * Real.pi ^ 2 := by
    unfold cexDelta3; ring
  have hq : cexDelta3 (-2) (-3 / 2) / Real.pi * 1 = -(3941 * Real.pi / 11520) := by
    rw [hval]; field_simp
  refine ⟨hval, ?_⟩
  have hneg : cexDelta3 (-2) (-3 / 2) < 0 := by rw [hval]; nlinarith [Real.pi_pos]
  obtain ⟨c, K, hc, hK, hex, hun⟩ := two_state_family_unstable hneg
  refine ⟨c, K, hc, hK, hex, ?_⟩
  filter_upwards [hun] with ε h1 y hp hb ho
  obtain ⟨⟨μ, hμs, hlt, hμ⟩, hnl⟩ := h1 y hp hb ho
  refine ⟨⟨μ, hμs, hlt, ?_⟩, hnl⟩
  have e : -1 + cexDelta3 (-2) (-3 / 2) / Real.pi * ε ^ 3 =
      -1 - 3941 * Real.pi / 11520 * ε ^ 3 := by
    rw [show cexDelta3 (-2) (-3 / 2) / Real.pi = cexDelta3 (-2) (-3 / 2) / Real.pi * 1 by ring, hq]
    ring
  rwa [e] at hμ

/-- **The Duffing control is stable at L0.** Without the `x ẋ²` term (`d = 0`, every cubic
stiffness `b`): `Δ₃ > 0`, and for all small `ε > 0` the forced orbit exists and every forced orbit
with `‖y‖ ≤ cε` has its critical multiplier at `−1 + (Δ₃/π) ε³ + O(ε⁴) > −1`, every multiplier
inside the unit circle, and is locally exponentially stable for the nonlinear system. -/
@[tmio T, powerlib_foundation] theorem two_state_duffing_stable (b : ℝ) :
    cexDelta3 b 0 = Real.pi ^ 2 * (6480 * b ^ 2 - 1728 * b + 5563) / 11520 ∧ 0 < cexDelta3 b 0 ∧
    ∃ c K, 0 ≤ c ∧ 0 ≤ K ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) ∧
        (∀ t, ‖y t‖ ≤ c * ε) ∧
        ∀ t, HasDerivAt y (cexField b 0 (y t, ε * (3 * Real.cos (2 * t))) +
          ε • (cexA0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X₂ → ℝ, (∀ t, y (t + Real.pi) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) → (∀ t, HasDerivAt y (cexField b 0 (y t,
          ε * (3 * Real.cos (2 * t))) + ε • (cexA0' *ᵥ y t)) t) →
        (∃ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ ((Periodic.monodromy (fun t => matX (cexField b 0)
            (y t, ε * (3 * Real.cos (2 * t))) + ε • cexA0') Real.pi 0).map (algebraMap ℝ ℂ)) ∧
          -1 < μ ∧ |μ - (-1 + cexDelta3 b 0 / Real.pi * ε ^ 3)| ≤ K * ε ^ 4) ∧
        (∀ (ν : ℂ) (v : X₂ → ℂ), v ≠ 0 →
          (Periodic.monodromy (fun t => matX (cexField b 0) (y t, ε * (3 * Real.cos (2 * t))) +
            ε • cexA0') Real.pi 0).map (algebraMap ℝ ℂ) *ᵥ v = ν • v → ‖ν‖ < 1) ∧
        ∃ δ K β : ℝ, 0 < δ ∧ 0 < β ∧ ∀ (s : ℝ) (x : ℝ → X₂ → ℝ),
          IsIntegralCurveOn x (fun t v => cexField b 0 (v, ε * (3 * Real.cos (2 * t))) +
            ε • (cexA0' *ᵥ v)) (Ici s) →
          ‖x s - y s‖ ≤ δ → ∀ t, s ≤ t →
            ‖x t - y t‖ ≤ K * Real.exp (-(β * (t - s))) * ‖x s - y s‖ := by
  have hval : cexDelta3 b 0 = Real.pi ^ 2 * (6480 * b ^ 2 - 1728 * b + 5563) / 11520 := by
    unfold cexDelta3; ring
  have hpos : 0 < cexDelta3 b 0 := by
    have hp : 0 < 6480 * b ^ 2 - 1728 * b + 5563 := by nlinarith [sq_nonneg (b - 2 / 15)]
    rw [hval]
    positivity
  exact ⟨hval, hpos, two_state_family_stable hpos⟩

end powerlib.ParametricResonance.TwoStateCounterexampleOrbit
