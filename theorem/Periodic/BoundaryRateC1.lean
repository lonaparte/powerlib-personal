import theorem.Periodic.AndronovWittBoundaryRateLocal

/-! # `C¹` fields at the boundary rate: simple multipliers, every rate below `a`, not `a`

`theorem/Periodic/AndronovWittBoundaryRate.lean` decides the boundary rate of a periodic orbit for
fields with a Lipschitz derivative: the rate `λ = −log ρ/T` is attained exactly when the
multipliers of modulus `ρ` are semisimple. Its Scope left fields of class `C¹` open. For them the
sufficiency is **false**, as for maps (`theorem/Map/ExactRateCounterexample.lean`): this module
gives a `C¹` field whose cycle has simple multipliers (so the multiplier condition holds at
`λ = a`) and which attracts at every rate `λ < a` but not at `a`.

* **The scalar field** (`slowRate`, `slowField`): `ż = g(z) = −a z (1 − φ(z))`,
  `φ(z) = 2/log(1 + 1/z²)` (`φ(0) = 0`), of the order `1/log(1/|z|)` near `0`. It is of class `C¹`
  with `g'(0) = −a` (`hasDerivAt_slowField`, `contDiff_slowField`;
  `g'(z) = −a + aφ + aφ²/(1 + z²)`),
  and `g(z) + a z = a z φ(z)` is only `o(z)`. Along every solution with `z(0) > 0`,
  `e^{at} z(t) ≥ z(0) (1 + a φ(z(0)) t)` (`le_exp_mul_slowField`): with `w = e^{at} z`,
  `ẇ = a φ(z) w`, `w²` does not decrease, so `z(t) ≥ z(0) e^{−at}`, `φ(z(t)) ≥ 1/(c + at)`,
  `c = 1/φ(z(0))`, and `w/(c + at)` does not decrease. From above (`exp_mul_slowField_le`, for
  `φ(z(0)) < 1`): `z` does not increase, `u = log(1/z)` solves `u̇ = a (1 − φ(z)) ≥ κ`,
  `κ = a (1 − φ(z(0)))`, and `φ(z) ≤ 1/u`, so `φ(z(t)) ≤ 1/(u₀ + κ t)`, `u₀ = log(1/z(0))`, and
  `e^{at} z(t) ≤ z(0) (1 + κ t/u₀)^{1/(1 − φ(z(0)))}`.
* **The field and the cycle** (`c1Field`, `c1Cycle`): on `ℝ³`,
  `ż = (z₀ − z₁ − z₀ s, z₀ + z₁ − z₁ s, g(z₂))`, `s = z₀² + z₁²` — the planar cycle of
  `theorem/Periodic/BoundaryRateCycles.lean` times `g` — with the `2π`-periodic orbit
  `γ(t) = (cos t, sin t, 0)`. Along `γ` the Jacobian is `c1Jac`, the fundamental matrix
  `Y(t) = R(t) diag(e^{−2t}, 1) ⊕ e^{−at}` (`hasDerivAt_c1Fund`), so the monodromy is
  `diag(e^{−4π}, 1, e^{−2πa})` (`monodromy_c1Field`): for `0 < a < 2` three simple multipliers;
  for `0 < a ≤ 2` the multiplier condition of `AndronovWittBoundaryRate.andronov_witt_boundaryRate`
  holds at `λ = a` (`multipliers_c1Field`).
* **Every rate below `a`** (`rate_c1Field`), from
  `AndronovWittBoundaryRateLocal.andronov_witt_rate_local` (the field is `C¹`, not globally
  Lipschitz): the solutions near `γ` exist on `[0, ∞)` and have a Lipschitz asymptotic phase at
  every rate `λ < a`.
* **Not the rate `a`** (`exists_slow_solution`): the solution from `(1, 0, ε)` stays in the ball
  `‖x‖ ≤ 2` and its third coordinate satisfies `e^{at} x₂(t) ≥ ε (1 + a φ(ε) t)`; since
  `dist(x(t), γ(ℝ)) ≥ x₂(t)`, no bound `C e^{−at} ‖x(0) − γ(0)‖` holds.
* **The theorems** `c1Field_boundaryRate` and, for the field cut off outside the ball of radius `3`
  (`c1FieldLip`: of class `C¹` and globally Lipschitz, equal to `c1Field a` where the solutions
  above live), `c1FieldLip_boundaryRate`: every hypothesis of
  `AndronovWittBoundaryRate.andronov_witt_boundaryRate` except the Lipschitz derivative holds,
  the multiplier condition at `λ = a` holds, and the rate `a` fails.

Scope.
* `ℝ³ = Fin 3 → ℝ` with the sup norm, solutions on `[0, ∞)` (Mathlib `IsIntegralCurveOn`), orbital
  distance `Metric.infDist` to the range of `γ`; `0 < a ≤ 2` (the radial rate of the planar cycle
  is `2`). The lower bound on `x₂` is quantitative (linear growth of `e^{at} x₂(t)`). From above
  (`exp_mul_slowField_le`, for `φ(z(0)) < 1`) the growth is at most the power
  `(1 + κ t/u₀)^{1/(1 − φ(z(0)))}`, `u₀ = log(1/z(0))`, `κ = a (1 − φ(z(0)))`: nearly linear for
  small `z(0)`. The exact order `t` (`φ(z(t)) ~ 1/(at)`, `e^{at} z(t) ≍ t`) is not proved.
* With a Lipschitz derivative (fields of class `C²`) the boundary rate is attained at semisimple
  multipliers: `theorem/Periodic/AndronovWittBoundaryRate.lean` and, without a global Lipschitz
  bound, for `f` of class `C¹` with a locally Lipschitz derivative,
  `AndronovWittBoundaryRateLocal.andronov_witt_boundaryRate_local`. The derivative of `c1Field`
  is not locally Lipschitz at the plane `z₂ = 0` (`g'(z) + a = a φ + a φ²/(1 + z²)` is of the
  order `1/log(1/|z|)`).
* Generic mathematics; no model family.

Source: the open item of `theorem/Periodic/AndronovWittBoundaryRate.lean` (Scope: "For a field
that is only `C¹` the remainder of `F` is only `o(‖ξ − p‖)`, for which the map statement fails in
general …; sufficiency at the boundary is then not treated"); the scalar example
`ż = −a z (1 − 1/log(1/|z|))` (`u = log(1/|z|)` solves `u̇ = a (u − 1)/u`, so `e^{at} |z(t)| → ∞`);
Andronov, Vitt and Khaikin, *Theory of Oscillators* (the planar cycle in polar form); Hartman,
*Ordinary Differential Equations*, Ch. IX (linearization of `C¹` systems at exact rates).

Results.
* `slowRate`, `slowField`, `slowFieldDeriv`, `slowRate_zero`, `slowRate_nonneg`, `slowRate_pos`,
  `hasDerivAt_slowRate`, `tendsto_slowRate_zero`, `continuous_slowRate`, `hasDerivAt_slowField`,
  `contDiff_slowField`, `log_le_of_le_abs`, `le_exp_mul_slowField`, `exp_mul_slowField_le` — the
  scalar field.
* `c1Field`, `c1Cycle`, `hasDerivAt_c1Cycle`, `c1Cycle_periodic`, `c1Field_c1Cycle_zero_ne`,
  `contDiff_c1Field`, `c1Jac`, `hasFDerivAt_c1Field`, `variationalMatrix_c1Field`, `c1Fund`,
  `hasDerivAt_c1Fund`, `monodromy_c1Field`, `multipliers_c1Field` — the cycle and its multipliers.
* `norm_c1Cycle_le`, `rate_c1Field`, `norm_sub_c1Cycle_zero`, `exists_slow_solution`.
* **The theorems** `c1Field_boundaryRate`, `c1FieldLip`, `c1FieldLip_boundaryRate`.

Corrections.
The wave-10 residual "`C¹` fields at the boundary are open" is settled negatively: for fields of
class `C¹` (even globally Lipschitz, with simple multipliers) the boundary rate is in general not
attained; the Lipschitz derivative of `theorem/Periodic/AndronovWittBoundaryRate.lean` cannot be
dropped.

Family and connection conclusions.
None: static evidence on explicit autonomous ODEs.
-/

noncomputable section
namespace powerlib.Periodic.BoundaryRateC1

open Set Matrix Function Filter Topology
open scoped Matrix.Norms.Operator
open PoincareSection

/-! ## The scalar field `ż = −a z (1 − φ(z))` -/

/-- The slow correction `φ(z) = 2/log(1 + 1/z²)` (`φ(0) = 0` by Lean's conventions):
`φ(z) = 1/(log(1/|z|) + log(1 + z²)/2)`, of the order `1/log(1/|z|)` near `0`. -/
def slowRate (z : ℝ) : ℝ := 2 / Real.log (1 + (z ^ 2)⁻¹)

/-- The scalar field `g(z) = −a z (1 − φ(z))`: a linear decay `−a z` slowed by the factor
`1 − φ(z) → 1`. -/
def slowField (a z : ℝ) : ℝ := -a * z * (1 - slowRate z)

/-- The derivative `g'(z) = −a + a φ(z) + a φ(z)²/(1 + z²)` (`g'(0) = −a`). -/
def slowFieldDeriv (a z : ℝ) : ℝ := -a + a * slowRate z + a * slowRate z ^ 2 / (1 + z ^ 2)

@[tmio T, powerlib_foundation] theorem slowRate_zero : slowRate 0 = 0 := by
  simp [slowRate]

@[tmio T, powerlib_foundation] theorem slowRate_nonneg (z : ℝ) : 0 ≤ slowRate z := by
  refine div_nonneg zero_le_two (Real.log_nonneg ?_)
  have : 0 ≤ (z ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg z)
  linarith

@[tmio T, powerlib_foundation] theorem slowRate_pos {z : ℝ} (hz : z ≠ 0) : 0 < slowRate z := by
  refine div_pos zero_lt_two (Real.log_pos ?_)
  have : 0 < (z ^ 2)⁻¹ := inv_pos.2 (pow_pos (abs_pos.2 hz) 2 |>.trans_eq (sq_abs z))
  linarith

/-- The derivative of `φ` off `0`: `φ'(z) = φ(z)²/(z (1 + z²))`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_slowRate {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt slowRate (slowRate z ^ 2 / (z * (1 + z ^ 2))) z := by
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hu0 : 0 < 1 + (z ^ 2)⁻¹ := by
    have : 0 < (z ^ 2)⁻¹ := inv_pos.2 (lt_of_le_of_ne (sq_nonneg z) (Ne.symm hz2))
    linarith
  have hΛ : 0 < Real.log (1 + (z ^ 2)⁻¹) := Real.log_pos (by
    have : 0 < (z ^ 2)⁻¹ := inv_pos.2 (lt_of_le_of_ne (sq_nonneg z) (Ne.symm hz2))
    linarith)
  have h1 : HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹) (-(2 * z) / (z ^ 2) ^ 2) z :=
    ((hasDerivAt_pow 2 z).inv hz2).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun y : ℝ => Real.log (1 + (y ^ 2)⁻¹))
      ((-(2 * z) / (z ^ 2) ^ 2) / (1 + (z ^ 2)⁻¹)) z :=
    ((hasDerivAt_const z (1 : ℝ)).add h1 |>.congr_deriv (by ring)).log hu0.ne'
  have h3 := (hasDerivAt_const z (2 : ℝ)).div h2 hΛ.ne'
  refine h3.congr_deriv ?_
  rw [slowRate]
  field_simp
  ring

/-- `φ(z) → 0` as `z → 0`. -/
@[tmio T, powerlib_foundation] theorem tendsto_slowRate_zero :
    Tendsto slowRate (𝓝 0) (𝓝 0) := by
  have hsq : Tendsto (fun z : ℝ => z ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact lt_of_le_of_ne (sq_nonneg z) (Ne.symm (pow_ne_zero 2 hz))
  have hlog : Tendsto (fun z : ℝ => Real.log (1 + (z ^ 2)⁻¹)) (𝓝[≠] 0) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1
      (tendsto_inv_nhdsGT_zero.comp hsq))
  have h1 : Tendsto slowRate (𝓝[≠] 0) (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  have h2 : Tendsto slowRate (pure 0) (𝓝 0) := by
    rw [tendsto_pure_left, slowRate_zero]
    intro s hs
    exact mem_of_mem_nhds hs
  have := h1.sup h2
  rwa [nhdsNE_sup_pure] at this

@[tmio T, powerlib_foundation] theorem continuous_slowRate : Continuous slowRate := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · simpa [ContinuousAt, slowRate_zero] using tendsto_slowRate_zero
  · exact (hasDerivAt_slowRate hz).continuousAt

/-- **The derivative of the scalar field.** `g` has the derivative `g'(z)` at every `z`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_slowField (a z : ℝ) :
    HasDerivAt (slowField a) (slowFieldDeriv a z) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [hasDerivAt_iff_isLittleO]
    have he : (fun y : ℝ => slowField a y - slowField a 0 - (y - 0) • slowFieldDeriv a 0) =
        fun y => (a * slowRate y) * y := by
      funext y; simp [slowField, slowFieldDeriv, slowRate_zero]; ring
    rw [he]
    have h0 : (fun y : ℝ => a * slowRate y) =o[𝓝 0] fun _ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa using tendsto_slowRate_zero.const_mul a
    simpa using h0.mul_isBigO (Asymptotics.isBigO_refl (fun y : ℝ => y) (𝓝 0))
  · have h := ((hasDerivAt_id' z).const_mul (-a)).mul
      ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_slowRate hz))
    have hfun : slowField a = fun y => -a * y * (1 - slowRate y) := rfl
    rw [hfun]
    refine h.congr_deriv ?_
    rw [slowFieldDeriv]
    simp only [Pi.sub_apply]
    have h1 : (1 + z ^ 2) ≠ 0 := by positivity
    field_simp
    ring

@[tmio T, powerlib_foundation] theorem contDiff_slowField (a : ℝ) :
    ContDiff ℝ 1 (slowField a) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z => (hasDerivAt_slowField a z).differentiableAt, ?_⟩
  have h : deriv (slowField a) = slowFieldDeriv a :=
    funext fun z => (hasDerivAt_slowField a z).deriv
  rw [h]
  unfold slowFieldDeriv
  have hc := continuous_slowRate
  exact (continuous_const.add (continuous_const.mul hc)).add
    ((continuous_const.mul (hc.pow 2)).div (continuous_const.add (continuous_pow 2))
      fun z => by positivity)

/-- `φ` is nonincreasing in `|z|`: `log(1 + 1/z²) ≤ 2 a t + log(1 + 1/z₀²)` when
`|z| ≥ |z₀| e^{−at}`. -/
@[tmio T, powerlib_foundation] theorem log_le_of_le_abs {z z₀ a t : ℝ} (hz₀ : z₀ ≠ 0)
    (hat : 0 ≤ a * t) (hle : |z₀| * Real.exp (-(a * t)) ≤ |z|) :
    Real.log (1 + (z ^ 2)⁻¹) ≤ 2 * (a * t) + Real.log (1 + (z₀ ^ 2)⁻¹) := by
  have hz₀2 : 0 < z₀ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hz₀))
  have hE := Real.exp_pos (-(a * t))
  have hzpos : 0 < |z| := lt_of_lt_of_le (mul_pos (abs_pos.2 hz₀) hE) hle
  have hz2 : z₀ ^ 2 * Real.exp (-(a * t)) ^ 2 ≤ z ^ 2 := by
    rw [← sq_abs z, ← sq_abs z₀, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hle 2
  have hz2pos : 0 < z ^ 2 := (pow_pos hzpos 2).trans_eq (sq_abs z)
  have hE2 : Real.exp (-(a * t)) ^ 2 * Real.exp (2 * (a * t)) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have key : z₀ ^ 2 ≤ Real.exp (2 * (a * t)) * z ^ 2 := by
    calc z₀ ^ 2 = (z₀ ^ 2 * Real.exp (-(a * t)) ^ 2) * Real.exp (2 * (a * t)) := by
          rw [mul_assoc, hE2, mul_one]
      _ ≤ z ^ 2 * Real.exp (2 * (a * t)) :=
          mul_le_mul_of_nonneg_right hz2 (Real.exp_pos _).le
      _ = Real.exp (2 * (a * t)) * z ^ 2 := mul_comm _ _
  have hinv : (z ^ 2)⁻¹ ≤ Real.exp (2 * (a * t)) * (z₀ ^ 2)⁻¹ := by
    rw [show (z ^ 2)⁻¹ = 1 / z ^ 2 by ring,
      show Real.exp (2 * (a * t)) * (z₀ ^ 2)⁻¹ = Real.exp (2 * (a * t)) / z₀ ^ 2 by ring,
      div_le_div_iff₀ hz2pos hz₀2]
    linarith
  have h1 : 1 + (z ^ 2)⁻¹ ≤ Real.exp (2 * (a * t)) * (1 + (z₀ ^ 2)⁻¹) := by
    have he1 : 1 ≤ Real.exp (2 * (a * t)) := Real.one_le_exp (by linarith)
    nlinarith
  have hpos : 0 < 1 + (z ^ 2)⁻¹ := by have := inv_nonneg.2 (sq_nonneg z); linarith
  calc Real.log (1 + (z ^ 2)⁻¹) ≤ Real.log (Real.exp (2 * (a * t)) * (1 + (z₀ ^ 2)⁻¹)) :=
        Real.log_le_log hpos h1
    _ = 2 * (a * t) + Real.log (1 + (z₀ ^ 2)⁻¹) := by
        rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]

/-- A function with a nonnegative right derivative on `[0, ∞)` does not decrease there. -/
@[tmio T, powerlib_foundation] private theorem le_of_deriv_nonneg {φ φ' : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt φ (φ' t) (Ici 0) t) (hpos : ∀ t, 0 ≤ t → 0 ≤ φ' t)
    {t : ℝ} (ht : 0 ≤ t) : φ 0 ≤ φ t := by
  have hint : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := φ') (convex_Ici (0 : ℝ))
    (fun s hs => (hd s hs).continuousWithinAt) (fun s hs => ?_) (fun s hs => ?_)
    (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  · rw [hint] at hs ⊢
    exact (hd s (le_of_lt hs)).mono Ioi_subset_Ici_self
  · rw [hint] at hs
    exact hpos s hs.le

/-- **The slow decay.** Along every solution of `ż = g(z) = −a z (1 − φ(z))` on `[0, ∞)` with
`z(0) > 0` (`a > 0`), `e^{at} z(t) ≥ z(0) (1 + a φ(z(0)) t)`. With `w = e^{at} z`,
`ẇ = a φ(z) w`: `w²` does not decrease, so `w > 0` and `z(t) ≥ z(0) e^{−at}`, hence
`φ(z(t)) ≥ 1/(c + at)`, `c = 1/φ(z(0))`, and `w/(c + at)` does not decrease. -/
@[tmio T, powerlib_foundation] theorem le_exp_mul_slowField {a : ℝ} (ha : 0 < a) {z : ℝ → ℝ}
    (hz : ∀ t, 0 ≤ t → HasDerivWithinAt z (slowField a (z t)) (Ici 0) t) (h0 : 0 < z 0) {t : ℝ}
    (ht : 0 ≤ t) : z 0 * (1 + a * slowRate (z 0) * t) ≤ Real.exp (a * t) * z t := by
  set w : ℝ → ℝ := fun s => Real.exp (a * s) * z s with hw
  have hE : ∀ s, HasDerivAt (fun s => Real.exp (a * s)) (a * Real.exp (a * s)) s := fun s =>
    ((hasDerivAt_id' s).const_mul a).exp.congr_deriv (by ring)
  have hwd : ∀ s, 0 ≤ s → HasDerivWithinAt w (a * slowRate (z s) * w s) (Ici 0) s :=
    fun s hs => by
      have h := (hE s).hasDerivWithinAt.mul (hz s hs)
      refine h.congr_deriv ?_
      simp only [hw, slowField]; ring
  have hw0 : w 0 = z 0 := by simp [hw]
  -- `w²` does not decrease, so `w` stays positive
  have hw2 : ∀ s, 0 ≤ s → z 0 ^ 2 ≤ w s ^ 2 := fun s hs => by
    rw [← hw0]
    refine le_of_deriv_nonneg (φ := fun s => w s ^ 2)
      (φ' := fun s => 2 * a * slowRate (z s) * w s ^ 2) (fun r hr => ?_) (fun r hr => ?_) hs
    · exact ((hwd r hr).pow 2).congr_deriv (by push_cast; ring)
    · have := slowRate_nonneg (z r)
      positivity
  have hwpos : ∀ s, 0 ≤ s → 0 < w s := fun s hs => by
    by_contra hcon
    push Not at hcon
    have hc : ContinuousOn w (Icc 0 s) := fun r hr =>
      ((hwd r hr.1).continuousWithinAt).mono Icc_subset_Ici_self
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs hc ⟨hcon, by rw [hw0]; exact h0.le⟩
    have := hw2 r hr.1
    rw [hr0] at this
    nlinarith
  have hwge : ∀ s, 0 ≤ s → z 0 ≤ w s := fun s hs =>
    (pow_le_pow_iff_left₀ h0.le (hwpos s hs).le two_ne_zero).1 (hw2 s hs)
  -- the lower bound on `φ(z(s))`
  set Λ₀ := Real.log (1 + (z 0 ^ 2)⁻¹) with hΛ₀
  have hΛ₀0 : 0 < Λ₀ := Real.log_pos (by
    have : 0 < (z 0 ^ 2)⁻¹ := inv_pos.2 (pow_pos h0 2)
    linarith)
  set c := Λ₀ / 2 with hc
  have hc0 : 0 < c := by positivity
  have hφ : ∀ s, 0 ≤ s → 1 ≤ slowRate (z s) * (c + a * s) := fun s hs => by
    have hzs : z 0 * Real.exp (-(a * s)) ≤ z s := by
      have h1 := hwge s hs
      have h2 : Real.exp (-(a * s)) * Real.exp (a * s) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc z 0 * Real.exp (-(a * s)) ≤ w s * Real.exp (-(a * s)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = z s := by simp only [hw]; rw [mul_comm, ← mul_assoc, h2, one_mul]
    have hzs0 : 0 < z s := lt_of_lt_of_le (mul_pos h0 (Real.exp_pos _)) hzs
    have hlog := log_le_of_le_abs (z := z s) h0.ne' (mul_nonneg ha.le hs)
      (by rwa [abs_of_pos h0, abs_of_pos hzs0])
    have hΛs : 0 < Real.log (1 + (z s ^ 2)⁻¹) := Real.log_pos (by
      have : 0 < (z s ^ 2)⁻¹ := inv_pos.2 (pow_pos hzs0 2)
      linarith)
    rw [slowRate, div_mul_eq_mul_div, le_div_iff₀ hΛs]
    rw [← hΛ₀] at hlog
    linarith
  -- `w/(c + as)` does not decrease
  have hq : w 0 / (c + a * 0) ≤ w t / (c + a * t) := by
    refine le_of_deriv_nonneg (φ := fun s => w s / (c + a * s))
      (φ' := fun s => (a * slowRate (z s) * w s * (c + a * s) - w s * a) / (c + a * s) ^ 2)
      (fun r hr => ?_) (fun r hr => ?_) ht
    · have hden : HasDerivWithinAt (fun s => c + a * s) a (Ici 0) r := by
        simpa using ((hasDerivAt_id r).const_mul a).const_add c |>.hasDerivWithinAt
      exact (hwd r hr).div hden (by positivity)
    · have h1 := hφ r hr
      have h2 := hwpos r hr
      have h3 : 0 ≤ a * slowRate (z r) * w r * (c + a * r) - w r * a := by
        have : a * slowRate (z r) * w r * (c + a * r) - w r * a =
            a * w r * (slowRate (z r) * (c + a * r) - 1) := by ring
        rw [this]
        exact mul_nonneg (mul_nonneg ha.le h2.le) (by linarith)
      positivity
  rw [mul_zero, add_zero, hw0, div_le_div_iff₀ hc0 (by positivity)] at hq
  have hrate : slowRate (z 0) * c = 1 := by
    rw [slowRate, hc, ← hΛ₀]; field_simp
  have : z 0 * (1 + a * slowRate (z 0) * t) * c = z 0 * (c + a * t) := by
    linear_combination (z 0 * a * t) * hrate
  have h4 : z 0 * (1 + a * slowRate (z 0) * t) * c ≤ w t * c := by rw [this]; linarith
  exact le_of_mul_le_mul_right h4 hc0

/-- `φ` does not decrease on `(0, ∞)`. -/
@[tmio T, powerlib_foundation] private theorem slowRate_le_of_le {y y' : ℝ} (hy : 0 < y)
    (hle : y ≤ y') : slowRate y ≤ slowRate y' := by
  have hy' : 0 < y' := hy.trans_le hle
  have h1 : (y' ^ 2)⁻¹ ≤ (y ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hy.le hle 2)
  have hp : 0 < (y' ^ 2)⁻¹ := inv_pos.2 (pow_pos hy' 2)
  have hpos : 0 < Real.log (1 + (y' ^ 2)⁻¹) := Real.log_pos (by linarith)
  have hlog : Real.log (1 + (y' ^ 2)⁻¹) ≤ Real.log (1 + (y ^ 2)⁻¹) :=
    Real.log_le_log (by linarith) (by linarith)
  exact div_le_div_of_nonneg_left zero_le_two hpos hlog

/-- `φ(y) ≤ 1/log(1/y)` for `0 < y < 1`. -/
@[tmio T, powerlib_foundation] private theorem slowRate_le_inv_log {y : ℝ} (hy : 0 < y)
    (hy1 : y < 1) : slowRate y ≤ (-Real.log y)⁻¹ := by
  have hl : 0 < -Real.log y := neg_pos.2 (Real.log_neg hy hy1)
  have hp : 0 < (y ^ 2)⁻¹ := inv_pos.2 (pow_pos hy 2)
  have hL : 0 < Real.log (1 + (y ^ 2)⁻¹) := Real.log_pos (by linarith)
  have h2 : 2 * -Real.log y ≤ Real.log (1 + (y ^ 2)⁻¹) := by
    have e : Real.log ((y ^ 2)⁻¹) = 2 * -Real.log y := by
      rw [Real.log_inv, Real.log_pow]; push_cast; ring
    rw [← e]
    exact Real.log_le_log hp (by linarith)
  rw [slowRate, show (-Real.log y)⁻¹ = 1 / -Real.log y from inv_eq_one_div _,
    div_le_div_iff₀ hL hl]
  linarith

/-- **The slow growth from above.** Along every solution of `ż = −a z (1 − φ(z))` on `[0, ∞)`
with `z(0) > 0` and `φ(z(0)) < 1` (so `z(0) < 1`), put `u₀ = log(1/z(0))` and
`κ = a (1 − φ(z(0)))`. Then `φ(z(t)) ≤ 1/(u₀ + κ t)` and
`e^{at} z(t) ≤ z(0) (1 + κ t/u₀)^{1/(1 − φ(z(0)))}`. Proof: `z` does not increase (`g < 0` on
`(0, z(0)]`), so `φ(z(t)) ≤ φ(z(0))`; `u = log(1/z)` solves `u̇ = a (1 − φ(z)) ≥ κ`, and
`φ(z) ≤ 1/u`; `w = e^{at} z` solves `(log w)˙ = a φ(z) ≤ a/(u₀ + κ t)`. With
`le_exp_mul_slowField` the growth of `e^{at} z(t)` lies between `1 + a φ(z(0)) t` and
`(1 + κ t/u₀)^{1/(1 − φ(z(0)))}` (times `z(0)`): at least linear, at most a power close to `1`
for small `z(0)`. -/
@[tmio T, powerlib_foundation] theorem exp_mul_slowField_le {a : ℝ} (ha : 0 < a) {z : ℝ → ℝ}
    (hz : ∀ t, 0 ≤ t → HasDerivWithinAt z (slowField a (z t)) (Ici 0) t) (h0 : 0 < z 0)
    (h1 : slowRate (z 0) < 1) {t : ℝ} (ht : 0 ≤ t) :
    slowRate (z t) ≤ (-Real.log (z 0) + a * (1 - slowRate (z 0)) * t)⁻¹ ∧
    Real.exp (a * t) * z t ≤
      z 0 * (1 + a * (1 - slowRate (z 0)) * t / -Real.log (z 0)) ^ (1 - slowRate (z 0))⁻¹ := by
  set φ₀ := slowRate (z 0) with hφ₀
  set κ := a * (1 - φ₀) with hκ
  have hκ0 : 0 < κ := mul_pos ha (by linarith)
  -- `z(0) < 1`
  have hz01 : z 0 < 1 := by
    by_contra h
    push Not at h
    have hp : (z 0 ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h)
    have hp0 : 0 < (z 0 ^ 2)⁻¹ := inv_pos.2 (pow_pos h0 2)
    have hL : 0 < Real.log (1 + (z 0 ^ 2)⁻¹) := Real.log_pos (by linarith)
    have hL2 : Real.log (1 + (z 0 ^ 2)⁻¹) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + (z 0 ^ 2)⁻¹)
      linarith
    have : 1 ≤ φ₀ := by
      rw [hφ₀, slowRate, le_div_iff₀ hL]; linarith
    linarith
  set u₀ := -Real.log (z 0) with hu₀
  have hu₀0 : 0 < u₀ := neg_pos.2 (Real.log_neg h0 hz01)
  -- `z` stays positive and does not increase
  have hpos : ∀ s, 0 ≤ s → 0 < z s := fun s hs => by
    have h := le_exp_mul_slowField ha hz h0 hs
    have hl : 0 < z 0 * (1 + a * slowRate (z 0) * s) := by
      have := slowRate_nonneg (z 0); positivity
    by_contra hc
    push Not at hc
    have : Real.exp (a * s) * z s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hc
    linarith
  have hle : ∀ s, 0 ≤ s → z s ≤ z 0 := fun s hs => by
    refine image_le_of_deriv_right_lt_deriv_boundary (f' := fun x => slowField a (z x))
      (B := fun _ => z 0) (B' := fun _ => 0) (a := 0) (b := s)
      (fun x hx => (hz x hx.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun x hx => (hz x hx.1).mono (Ici_subset_Ici.2 hx.1)) le_rfl
      (fun x => hasDerivAt_const x _) (fun x _ hx => ?_) ⟨hs, le_rfl⟩
    rw [slowField, hx]
    have : 0 < 1 - φ₀ := by linarith
    have := mul_pos (mul_pos ha h0) this
    linarith
  have hφle : ∀ s, 0 ≤ s → slowRate (z s) ≤ φ₀ := fun s hs =>
    slowRate_le_of_le (hpos s hs) (hle s hs)
  -- `u = log(1/z)` grows at least like `u₀ + κ t`
  have hlogd : ∀ s, 0 ≤ s →
      HasDerivWithinAt (fun s => Real.log (z s)) (-(a * (1 - slowRate (z s)))) (Ici 0) s :=
    fun s hs => ((hz s hs).log (hpos s hs).ne').congr_deriv (by
      rw [slowField]; field_simp [(hpos s hs).ne'])
  have hu : ∀ s, 0 ≤ s → u₀ + κ * s ≤ -Real.log (z s) := fun s hs => by
    have h := le_of_deriv_nonneg (φ := fun s => -Real.log (z s) - κ * s)
      (φ' := fun s => a * (φ₀ - slowRate (z s)))
      (fun r hr => ((hlogd r hr).neg.sub ((hasDerivAt_id r).const_mul κ).hasDerivWithinAt
        ).congr_deriv (by rw [hκ]; simp; ring))
      (fun r hr => mul_nonneg ha.le (by linarith [hφle r hr])) hs
    simp only [mul_zero, sub_zero] at h
    linarith
  have hφu : ∀ s, 0 ≤ s → slowRate (z s) ≤ (u₀ + κ * s)⁻¹ := fun s hs => by
    have hzs1 : z s < 1 := (hle s hs).trans_lt hz01
    refine (slowRate_le_inv_log (hpos s hs) hzs1).trans ?_
    exact inv_anti₀ (by positivity) (hu s hs)
  refine ⟨by have := hφu t ht; rwa [mul_comm κ t, ← mul_comm, hκ] at this, ?_⟩
  -- `log w` grows at most like `log z(0) + log(1 + κ t/u₀)/(1 − φ₀)`
  have hB : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => Real.log (1 + κ / u₀ * s))
      ((κ / u₀) / (1 + κ / u₀ * s)) (Ici 0) s := fun s hs => by
    have hpos' : 0 < 1 + κ / u₀ * s := by positivity
    exact ((((hasDerivAt_id s).const_mul (κ / u₀)).const_add 1).log hpos'.ne').hasDerivWithinAt
      |>.congr_deriv (by simp)
  have hχ := le_of_deriv_nonneg
    (φ := fun s => Real.log (z 0) + (1 - φ₀)⁻¹ * Real.log (1 + κ / u₀ * s) -
      (a * s + Real.log (z s)))
    (φ' := fun s => a * ((u₀ + κ * s)⁻¹ - slowRate (z s)))
    (fun r hr => (((hasDerivWithinAt_const r _ (Real.log (z 0))).add
      ((hB r hr).const_mul (1 - φ₀)⁻¹)).sub
      ((((hasDerivAt_id r).const_mul a).hasDerivWithinAt).add (hlogd r hr))).congr_deriv (by
        have hd : 0 < u₀ + κ * r := by positivity
        have h1φ : (1 - φ₀) ≠ 0 := by linarith
        rw [hκ] at hd ⊢
        field_simp
        ring))
    (fun r hr => mul_nonneg ha.le (by linarith [hφu r hr])) ht
  simp only [mul_zero, add_zero, Real.log_one, sub_self, zero_add] at hχ
  have hpos' : 0 < 1 + κ / u₀ * t := by positivity
  have e1 : Real.exp (a * t) * z t = Real.exp (a * t + Real.log (z t)) := by
    rw [Real.exp_add, Real.exp_log (hpos t ht)]
  have e2 : z 0 * (1 + a * (1 - φ₀) * t / u₀) ^ (1 - φ₀)⁻¹ =
      Real.exp (Real.log (z 0) + (1 - φ₀)⁻¹ * Real.log (1 + κ / u₀ * t)) := by
    rw [Real.exp_add, Real.exp_log h0, Real.rpow_def_of_pos (by rw [← hκ]; positivity)]
    congr 2
    rw [mul_comm, hκ]
    ring_nf
  rw [e1, e2]
  exact Real.exp_le_exp.2 (by linarith)

/-! ## The field and the cycle -/

/-- The field on `ℝ³`: `ż = (z₀ − z₁ − z₀ s, z₀ + z₁ − z₁ s, g(z₂))`, `s = z₀² + z₁²` — the planar
cycle of `theorem/Periodic/BoundaryRateCycles.lean` (`ṙ = r (1 − r²)`, `θ̇ = 1`) times the slow
scalar field `g(z) = −a z (1 − φ(z))`. -/
def c1Field (a : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![z 0 - z 1 - z 0 * (z 0 ^ 2 + z 1 ^ 2), z 0 + z 1 - z 1 * (z 0 ^ 2 + z 1 ^ 2),
    slowField a (z 2)]

/-- The periodic orbit `γ(t) = (cos t, sin t, 0)`. -/
def c1Cycle (t : ℝ) : Fin 3 → ℝ := ![Real.cos t, Real.sin t, 0]

@[tmio T, powerlib_foundation] theorem hasDerivAt_c1Cycle (a t : ℝ) :
    HasDerivAt c1Cycle (c1Field a (c1Cycle t)) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  have h1 := Real.cos_sq_add_sin_sq t
  fin_cases i
  · simp only [c1Cycle, c1Field]
    simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine (Real.hasDerivAt_cos t).congr_deriv ?_
    linear_combination (Real.cos t) * h1
  · simp only [c1Cycle, c1Field]
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    refine (Real.hasDerivAt_sin t).congr_deriv ?_
    linear_combination (Real.sin t) * h1
  · simp only [c1Cycle, c1Field]
    simp [slowField, slowRate_zero]
    exact hasDerivAt_const t 0

@[tmio T, powerlib_foundation] theorem c1Cycle_periodic : Periodic c1Cycle (2 * Real.pi) := by
  intro t
  funext i
  fin_cases i <;> simp [c1Cycle]

@[tmio T, powerlib_foundation] theorem c1Field_c1Cycle_zero_ne (a : ℝ) :
    c1Field a (c1Cycle 0) ≠ 0 := by
  intro h
  have := congrFun h 1
  simp [c1Field, c1Cycle] at this

@[tmio T, powerlib_foundation] theorem contDiff_c1Field (a : ℝ) : ContDiff ℝ 1 (c1Field a) := by
  have h0 : ContDiff ℝ 1 fun z : Fin 3 → ℝ => z 0 := contDiff_apply ℝ ℝ 0
  have h1 : ContDiff ℝ 1 fun z : Fin 3 → ℝ => z 1 := contDiff_apply ℝ ℝ 1
  have h2 : ContDiff ℝ 1 fun z : Fin 3 → ℝ => z 2 := contDiff_apply ℝ ℝ 2
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (h0.sub h1).sub (h0.mul ((h0.pow 2).add (h1.pow 2)))
  · exact (h0.add h1).sub (h1.mul ((h0.pow 2).add (h1.pow 2)))
  · exact (contDiff_slowField a).comp h2

/-- The Jacobian of the field along the cycle. -/
def c1Jac (a t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-2 * Real.cos t ^ 2, -1 - 2 * Real.cos t * Real.sin t, 0;
    1 - 2 * Real.cos t * Real.sin t, -2 * Real.sin t ^ 2, 0; 0, 0, -a]

@[tmio T, powerlib_foundation] theorem hasFDerivAt_c1Field (a t : ℝ) :
    HasFDerivAt (c1Field a) (Matrix.toLin' (c1Jac a t)).toContinuousLinearMap (c1Cycle t) := by
  have p0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) (c1Cycle t)
  have p1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) (c1Cycle t)
  have p2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) (c1Cycle t)
  have h1 := Real.cos_sq_add_sin_sq t
  refine hasFDerivAt_pi'.2 fun i => ?_
  fin_cases i
  · have h := (p0.sub p1).sub (p0.mul ((p0.pow 2).add (p1.pow 2)))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [c1Jac, c1Cycle, dotProduct, Fin.sum_univ_three]
    ring
  · have h := (p0.add p1).sub (p1.mul ((p0.pow 2).add (p1.pow 2)))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [c1Jac, c1Cycle, dotProduct, Fin.sum_univ_three]
    ring
  · have h := (hasDerivAt_slowField a (c1Cycle t 2)).hasFDerivAt.comp (c1Cycle t) p2
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [c1Jac, c1Cycle, dotProduct, Fin.sum_univ_three, slowFieldDeriv, slowRate_zero]
    ring

@[tmio T, powerlib_foundation] theorem variationalMatrix_c1Field (a t : ℝ) :
    variationalMatrix (c1Field a) c1Cycle t = c1Jac a t := by
  rw [variationalMatrix, (hasFDerivAt_c1Field a t).fderiv]
  exact LinearMap.toMatrix'_toLin' _

/-- The fundamental matrix `Y(t) = R(t) diag(e^{−2t}, 1) ⊕ e^{−at}` along the cycle. -/
def c1Fund (a t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.exp (-(2 * t)) * Real.cos t, -Real.sin t, 0;
    Real.exp (-(2 * t)) * Real.sin t, Real.cos t, 0; 0, 0, Real.exp (-(a * t))]

@[tmio T, powerlib_foundation] theorem hasDerivAt_c1Fund (a t : ℝ) :
    HasDerivAt (c1Fund a) (c1Jac a t * c1Fund a t) t := by
  have hE : ∀ c : ℝ, HasDerivAt (fun s => Real.exp (-(c * s))) (-c * Real.exp (-(c * t))) t :=
    fun c => (((hasDerivAt_id' t).const_mul c).neg.exp).congr_deriv (by simp; ring)
  have h1 := Real.cos_sq_add_sin_sq t
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  fin_cases i <;> fin_cases j
  · simp [c1Fund, c1Jac, Matrix.mul_apply, Fin.sum_univ_three]
    refine ((hE 2).mul (Real.hasDerivAt_cos t)).congr_deriv ?_
    linear_combination (2 * Real.exp (-(2 * t)) * Real.cos t) * h1
  · simp [c1Fund, c1Jac, Matrix.mul_apply, Fin.sum_univ_three]
    refine (Real.hasDerivAt_sin t).neg.congr_deriv ?_
    ring
  · simp [c1Fund, c1Jac, Matrix.mul_apply, Fin.sum_univ_three]
    exact hasDerivAt_const t 0
  · simp [c1Fund, c1Jac, Matrix.mul_apply, Fin.sum_univ_three]
    refine ((hE 2).mul (Real.hasDerivAt_sin t)).congr_deriv ?_
    linear_combination (2 * Real.exp (-(2 * t)) * Real.sin t) * h1
  · simp [c1Fund, c1Jac, Matrix.mul_apply, Fin.sum_univ_three]
    refine (Real.hasDerivAt_cos t).congr_deriv ?_
    ring
  · simp [c1Fund, c1Jac, Matrix.mul_apply, Fin.sum_univ_three]
    exact hasDerivAt_const t 0
  · simp [c1Fund, c1Jac, Matrix.mul_apply, Fin.sum_univ_three]
    exact hasDerivAt_const t 0
  · simp [c1Fund, c1Jac, Matrix.mul_apply, Fin.sum_univ_three]
    exact hasDerivAt_const t 0
  · simp [c1Fund, c1Jac, Matrix.mul_apply, Fin.sum_univ_three]
    exact (hE a).congr_deriv (by ring)

/-- **The monodromy along the cycle.** `M = Y(2π) = diag(e^{−4π}, 1, e^{−2πa})`: the multipliers
are `1` (the velocity), `e^{−4π}` (radial) and `e^{−2πa}` (the slow coordinate). -/
@[tmio T, powerlib_foundation] theorem monodromy_c1Field (a : ℝ) :
    monodromy (variationalMatrix (c1Field a) c1Cycle) (2 * Real.pi) 0 =
      diagonal ![Real.exp (-(2 * (2 * Real.pi))), 1, Real.exp (-(a * (2 * Real.pi)))] := by
  have hA : variationalMatrix (c1Field a) c1Cycle = c1Jac a :=
    funext fun t => variationalMatrix_c1Field a t
  have hAc : Continuous (c1Jac a) := by
    rw [← hA]
    exact variationalMatrix_continuous (contDiff_c1Field a)
      (continuous_iff_continuousAt.2 fun t => (hasDerivAt_c1Cycle a t).continuousAt)
  have hAp : Periodic (c1Jac a) (2 * Real.pi) := by
    rw [← hA]; exact variationalMatrix_periodic c1Cycle_periodic
  obtain ⟨M, hM⟩ := exists_bound_of_periodic hAc hAp (by positivity)
  have hY : IsIntegralCurveOn (c1Fund a) (matField (c1Jac a)) (Ici 0) :=
    fun t _ => (hasDerivAt_c1Fund a t).hasDerivWithinAt
  have h := transition_unique hAc hM hY (2 * Real.pi) (by positivity)
  have h0 : c1Fund a 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [c1Fund]
  rw [h0, mul_one] at h
  rw [hA, monodromy, zero_add, ← h]
  ext i j; fin_cases i <;> fin_cases j <;> simp [c1Fund]

/-! ## The multipliers -/

/-- The complexified diagonal matrix has the spectrum of its entries. -/
@[tmio T, powerlib_foundation] private theorem spectrum_diagonal_map (d : Fin 3 → ℝ) :
    spectrum ℂ ((diagonal d).map (algebraMap ℝ ℂ)) = range fun i => (d i : ℂ) := by
  rw [diagonal_map (map_zero _), spectrum_diagonal]
  rfl

/-- Every eigenvalue of a diagonal matrix is semisimple. -/
@[tmio T, powerlib_foundation] private theorem semisimple_diagonal (d : Fin 3 → ℝ) (μ : ℂ)
    (v : Fin 3 → ℂ) (h : ((diagonal d).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0) :
    ((diagonal d).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0 := by
  rw [diagonal_map (map_zero _), smul_one_eq_diagonal, diagonal_sub] at h ⊢
  rw [diagonal_pow] at h
  funext i
  have hi := congrFun h i
  rw [mulVec_diagonal] at hi ⊢
  simp only [Pi.pow_apply, Pi.zero_apply] at hi ⊢
  rcases mul_eq_zero.1 hi with h1 | h1
  · rw [pow_eq_zero_iff two_ne_zero] at h1; rw [h1, zero_mul]
  · rw [h1, mul_zero]

/-- `1` is a simple root of the characteristic polynomial of `diag(e₁, 1, e₂)`, `e₁, e₂ ≠ 1`. -/
@[tmio T, powerlib_foundation] private theorem rootMultiplicity_one_diagonal {e₁ e₂ : ℝ}
    (h1 : e₁ ≠ 1) (h2 : e₂ ≠ 1) : (diagonal ![e₁, 1, e₂]).charpoly.rootMultiplicity 1 = 1 := by
  classical
  rw [charpoly_diagonal, Fin.prod_univ_three]
  have hne : ∀ y : ℝ, (Polynomial.X - Polynomial.C y) ≠ 0 := fun y => Polynomial.X_sub_C_ne_zero y
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (hne _) (hne _))]
  simp only [Polynomial.rootMultiplicity_X_sub_C]
  simp [h1.symm, h2.symm]

/-- **The multipliers of the cycle.** For `0 < a ≤ 2` the trivial multiplier `1` is simple, the
others (`e^{−4π}`, `e^{−2πa}`) have modulus `≤ e^{−2πa}`, and those of modulus `e^{−2πa}` are
semisimple: the multiplier condition of `AndronovWittBoundaryRate.andronov_witt_boundaryRate` at
the rate `λ = a` (`T = 2π`). For every `λ < a` the nontrivial multipliers have modulus
`< e^{−2πλ}`. -/
@[tmio T, powerlib_foundation] theorem multipliers_c1Field {a : ℝ} (ha0 : 0 < a) (ha2 : a ≤ 2) :
    (monodromy (variationalMatrix (c1Field a) c1Cycle) (2 * Real.pi) 0).charpoly.rootMultiplicity
      1 = 1 ∧
    (∀ μ ∈ spectrum ℂ ((monodromy (variationalMatrix (c1Field a) c1Cycle) (2 * Real.pi) 0).map
      (algebraMap ℝ ℂ)), μ ≠ 1 → ‖μ‖ ≤ Real.exp (-(a * (2 * Real.pi)))) ∧
    (∀ μ ∈ spectrum ℂ ((monodromy (variationalMatrix (c1Field a) c1Cycle) (2 * Real.pi) 0).map
      (algebraMap ℝ ℂ)), ‖μ‖ = Real.exp (-(a * (2 * Real.pi))) → ∀ v : Fin 3 → ℂ,
        ((monodromy (variationalMatrix (c1Field a) c1Cycle) (2 * Real.pi) 0).map
          (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
        ((monodromy (variationalMatrix (c1Field a) c1Cycle) (2 * Real.pi) 0).map
          (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0) ∧
    ∀ lam < a, ∀ μ ∈ spectrum ℂ ((monodromy (variationalMatrix (c1Field a) c1Cycle)
      (2 * Real.pi) 0).map (algebraMap ℝ ℂ)), μ ≠ 1 → ‖μ‖ < Real.exp (-(lam * (2 * Real.pi))) := by
  rw [monodromy_c1Field]
  have hπ := Real.pi_pos
  have he1 : Real.exp (-(2 * (2 * Real.pi))) ≠ 1 := by
    rw [Ne, Real.exp_eq_one_iff]; nlinarith
  have he2 : Real.exp (-(a * (2 * Real.pi))) ≠ 1 := by
    rw [Ne, Real.exp_eq_one_iff]; nlinarith
  rw [spectrum_diagonal_map]
  refine ⟨rootMultiplicity_one_diagonal he1 he2, ?_, fun μ _ _ v hv => semisimple_diagonal _ μ v hv,
    ?_⟩
  · rintro _ ⟨i, rfl⟩ hμ1
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by nlinarith)
    · exact absurd (by simp) hμ1
    · simp only [Fin.reduceFinMk, Matrix.cons_val, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact le_rfl
  · rintro lam hlam _ ⟨i, rfl⟩ hμ1
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_exp.2 (by nlinarith)
    · exact absurd (by simp) hμ1
    · simp only [Fin.reduceFinMk, Matrix.cons_val, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_exp.2 (by nlinarith)

/-! ## Every rate below `a`, and the slow solutions -/

@[tmio T, powerlib_foundation] theorem norm_c1Cycle_le (t : ℝ) : ‖c1Cycle t‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  fin_cases i <;> simp [c1Cycle, Real.abs_cos_le_one, Real.abs_sin_le_one]

/-- **Every rate below `a`.** For `0 < a ≤ 2` the points near the cycle start solutions on
`[0, ∞)`, and for every `0 < λ < a` the solutions near the cycle have a Lipschitz asymptotic
phase at the rate `λ`, uniformly along the orbit
(`AndronovWittBoundaryRateLocal.andronov_witt_rate_local`). -/
@[tmio T, powerlib_foundation] theorem rate_c1Field {a : ℝ} (ha0 : 0 < a) (ha2 : a ≤ 2) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ ξ : Fin 3 → ℝ, Metric.infDist ξ (range c1Cycle) < δ →
      ∃ x : ℝ → Fin 3 → ℝ, x 0 = ξ ∧ IsIntegralCurveOn x (fun _ => c1Field a) (Ici 0)) ∧
    ∀ lam, 0 < lam → lam < a → ∃ δ C L : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ L ∧ ∀ σ : ℝ,
      ∃ Θ : (Fin 3 → ℝ) → ℝ, Θ (c1Cycle σ) = 0 ∧
      (∀ ξ ξ', ‖ξ - c1Cycle σ‖ < δ → ‖ξ' - c1Cycle σ‖ < δ → |Θ ξ - Θ ξ'| ≤ L * ‖ξ - ξ'‖) ∧
      ∀ x : ℝ → Fin 3 → ℝ, IsIntegralCurveOn x (fun _ => c1Field a) (Ici 0) →
        ‖x 0 - c1Cycle σ‖ < δ → ∀ t, 0 ≤ t →
          ‖x t - c1Cycle (t + σ + Θ (x 0))‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - c1Cycle σ‖ := by
  obtain ⟨h1, -, -, hlt⟩ := multipliers_c1Field ha0 ha2
  refine ⟨(AndronovWittBoundaryRateLocal.andronov_witt_rate_local (contDiff_c1Field a)
    (hasDerivAt_c1Cycle a) (by positivity) c1Cycle_periodic (c1Field_c1Cycle_zero_ne a)
    (half_pos ha0) h1 (hlt (a / 2) (half_lt_self ha0))).1, fun lam hlam hla => ?_⟩
  exact (AndronovWittBoundaryRateLocal.andronov_witt_rate_local (contDiff_c1Field a)
    (hasDerivAt_c1Cycle a) (by positivity) c1Cycle_periodic (c1Field_c1Cycle_zero_ne a) hlam h1
    (hlt lam hla)).2.1

/-- The point `(1, 0, ε)` is at the distance `|ε|` from `γ(0) = (1, 0, 0)`. -/
@[tmio T, powerlib_foundation] theorem norm_sub_c1Cycle_zero (ε : ℝ) :
    ‖(![1, 0, ε] : Fin 3 → ℝ) - c1Cycle 0‖ = |ε| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg ε)).2 fun i => ?_) ?_
  · fin_cases i <;> simp [c1Cycle]
  · have := norm_le_pi_norm ((![1, 0, ε] : Fin 3 → ℝ) - c1Cycle 0) 2
    simpa [c1Cycle] using this

/-- **The slow solutions.** For `0 < a ≤ 2` there is `ε₀ > 0` such that for every `0 < ε < ε₀`
the point `(1, 0, ε)` starts a solution of `c1Field a` on `[0, ∞)` that stays in the ball
`‖x‖ ≤ 2` and has `e^{at} x₂(t) ≥ ε (1 + a φ(ε) t)` (`le_exp_mul_slowField`). -/
@[tmio T, powerlib_foundation] theorem exists_slow_solution {a : ℝ} (ha0 : 0 < a)
    (ha2 : a ≤ 2) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → ∃ x : ℝ → Fin 3 → ℝ,
      x 0 = ![1, 0, ε] ∧ IsIntegralCurveOn x (fun _ => c1Field a) (Ici 0) ∧
      (∀ t, 0 ≤ t → ‖x t‖ ≤ 2) ∧
      ∀ t, 0 ≤ t → ε * (1 + a * slowRate ε * t) ≤ Real.exp (a * t) * x t 2 := by
  obtain ⟨⟨δ₁, hδ₁, hex⟩, hrate⟩ := rate_c1Field ha0 ha2
  obtain ⟨δ₂, C, L, hδ₂, hC, -, hph⟩ := hrate (a / 2) (half_pos ha0) (half_lt_self ha0)
  obtain ⟨Θ, -, -, hΘ⟩ := hph 0
  have hm : 0 < min δ₁ (min δ₂ (1 / (C + 1))) := lt_min hδ₁ (lt_min hδ₂ (by positivity))
  refine ⟨min δ₁ (min δ₂ (1 / (C + 1))), hm, fun ε hε hεδ => ?_⟩
  have hε1 : ε < δ₁ := hεδ.trans_le (min_le_left _ _)
  have hε2 : ε < δ₂ := hεδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε3 : ε < 1 / (C + 1) := hεδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hξn := norm_sub_c1Cycle_zero ε
  rw [abs_of_pos hε] at hξn
  have hξd : Metric.infDist (![1, 0, ε] : Fin 3 → ℝ) (range c1Cycle) < δ₁ := by
    calc Metric.infDist (![1, 0, ε] : Fin 3 → ℝ) (range c1Cycle) ≤
          dist (![1, 0, ε] : Fin 3 → ℝ) (c1Cycle 0) :=
          Metric.infDist_le_dist_of_mem (mem_range_self _)
      _ = ε := by rw [dist_eq_norm, hξn]
      _ < δ₁ := hε1
  obtain ⟨x, hx0, hx⟩ := hex _ hξd
  refine ⟨x, hx0, hx, fun t ht => ?_, fun t ht => ?_⟩
  · have hb := hΘ x hx (by rw [hx0, hξn]; exact hε2) t ht
    rw [show ‖x 0 - c1Cycle 0‖ = ε by rw [hx0, hξn]] at hb
    have he : Real.exp (-(a / 2 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hCε : C * ε < 1 := by
      calc C * ε ≤ C * (1 / (C + 1)) := mul_le_mul_of_nonneg_left hε3.le hC
        _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
    have h2 : C * Real.exp (-(a / 2 * t)) * ε ≤ 1 := by
      calc C * Real.exp (-(a / 2 * t)) * ε ≤ C * 1 * ε := by gcongr
        _ ≤ 1 := by linarith
    calc ‖x t‖ = ‖c1Cycle (t + 0 + Θ (x 0)) + (x t - c1Cycle (t + 0 + Θ (x 0)))‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖c1Cycle (t + 0 + Θ (x 0))‖ + ‖x t - c1Cycle (t + 0 + Θ (x 0))‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_c1Cycle_le _) (hb.trans h2)
      _ = 2 := by norm_num
  · have hz : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => x s 2) (slowField a (x s 2)) (Ici 0) s :=
      fun s hs => by
        have := hasDerivWithinAt_pi.1 (hx s hs) 2
        simpa [c1Field] using this
    have h0 : 0 < x 0 2 := by rw [hx0]; simpa using hε
    have h := le_exp_mul_slowField ha0 hz h0 ht
    rw [hx0] at h
    simpa using h

/-- No bound at the rate `a` holds for a field with the slow solutions of `exists_slow_solution`. -/
@[tmio T, powerlib_foundation] private theorem not_decay_of_slow {G : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {a : ℝ} (ha0 : 0 < a) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hslow : ∀ ε, 0 < ε → ε < ε₀ → ∃ x : ℝ → Fin 3 → ℝ, x 0 = ![1, 0, ε] ∧
      IsIntegralCurveOn x (fun _ => G) (Ici 0) ∧
      ∀ t, 0 ≤ t → ε * (1 + a * slowRate ε * t) ≤ Real.exp (a * t) * x t 2) :
    ¬ ∃ δ C : ℝ, 0 < δ ∧ ∀ x : ℝ → Fin 3 → ℝ, IsIntegralCurveOn x (fun _ => G) (Ici 0) →
      ‖x 0 - c1Cycle 0‖ < δ → ∀ t, 0 ≤ t → Metric.infDist (x t) (range c1Cycle) ≤
        C * Real.exp (-(a * t)) * ‖x 0 - c1Cycle 0‖ := by
  rintro ⟨δ, C, hδ, h⟩
  set ε := min δ ε₀ / 2 with hεdef
  have hm : 0 < min δ ε₀ := lt_min hδ hε₀
  have hε0 : 0 < ε := by positivity
  have hεδ : ε < δ := by linarith [min_le_left δ ε₀]
  have hεε : ε < ε₀ := by linarith [min_le_right δ ε₀]
  obtain ⟨x, hx0, hx, hlow⟩ := hslow ε hε0 hεε
  have hn : ‖x 0 - c1Cycle 0‖ = ε := by rw [hx0, norm_sub_c1Cycle_zero, abs_of_pos hε0]
  have hφ : 0 < slowRate ε := slowRate_pos hε0.ne'
  set t₀ := (|C| + 1) / (a * slowRate ε) with ht₀
  have ht₀0 : 0 ≤ t₀ := by positivity
  have h1 := h x hx (by rw [hn]; exact hεδ) t₀ ht₀0
  rw [hn] at h1
  have h2 : x t₀ 2 ≤ Metric.infDist (x t₀) (range c1Cycle) := by
    refine (Metric.le_infDist (range_nonempty _)).2 ?_
    rintro _ ⟨σ, rfl⟩
    refine le_trans ?_ (dist_le_pi_dist (x t₀) (c1Cycle σ) 2)
    rw [Real.dist_eq]
    simpa [c1Cycle] using le_abs_self (x t₀ 2)
  have h3 := hlow t₀ ht₀0
  have hE : Real.exp (a * t₀) * Real.exp (-(a * t₀)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : Real.exp (a * t₀) * x t₀ 2 ≤ C * ε := by
    calc Real.exp (a * t₀) * x t₀ 2 ≤ Real.exp (a * t₀) * (C * Real.exp (-(a * t₀)) * ε) :=
          mul_le_mul_of_nonneg_left (h2.trans h1) (Real.exp_pos _).le
      _ = C * ε * (Real.exp (a * t₀) * Real.exp (-(a * t₀))) := by ring
      _ = C * ε := by rw [hE, mul_one]
  have h5 : a * slowRate ε * t₀ = |C| + 1 := by
    rw [ht₀]; field_simp
  rw [h5] at h3
  nlinarith [le_abs_self C]

/-! ## The theorems -/

/-- **`C¹` is not enough at the boundary rate.** For `0 < a ≤ 2` the cycle `γ(t) = (cos t, sin t,
0)` of the field `c1Field a` (of class `C¹`, its scalar coordinate `ż = −a z (1 − φ(z))`) has the
monodromy `diag(e^{−4π}, 1, e^{−2πa})` — three simple multipliers for `a < 2` — and satisfies the
multiplier condition of `AndronovWittBoundaryRate.andronov_witt_boundaryRate` at the rate `λ = a`
(`multipliers_c1Field`). The points near it start solutions on `[0, ∞)`, which are attracted
with a Lipschitz asymptotic phase at every rate `λ < a`, uniformly along the orbit; but not at
the rate `a`: no bound `dist(x(t), γ(ℝ)) ≤ C e^{−at} ‖x(0) − γ(0)‖` holds on any ball about
`γ(0)`, since `e^{at} x₂(t) ≥ ε (1 + a φ(ε) t)` along the solution from `(1, 0, ε)`. -/
@[tmio T, powerlib_foundation] theorem c1Field_boundaryRate {a : ℝ} (ha0 : 0 < a)
    (ha2 : a ≤ 2) :
    ContDiff ℝ 1 (c1Field a) ∧
    monodromy (variationalMatrix (c1Field a) c1Cycle) (2 * Real.pi) 0 =
      diagonal ![Real.exp (-(2 * (2 * Real.pi))), 1, Real.exp (-(a * (2 * Real.pi)))] ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ ξ : Fin 3 → ℝ, Metric.infDist ξ (range c1Cycle) < δ →
      ∃ x : ℝ → Fin 3 → ℝ, x 0 = ξ ∧ IsIntegralCurveOn x (fun _ => c1Field a) (Ici 0)) ∧
    (∀ lam, 0 < lam → lam < a → ∃ δ C L : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ L ∧ ∀ σ : ℝ,
      ∃ Θ : (Fin 3 → ℝ) → ℝ, Θ (c1Cycle σ) = 0 ∧
      (∀ ξ ξ', ‖ξ - c1Cycle σ‖ < δ → ‖ξ' - c1Cycle σ‖ < δ → |Θ ξ - Θ ξ'| ≤ L * ‖ξ - ξ'‖) ∧
      ∀ x : ℝ → Fin 3 → ℝ, IsIntegralCurveOn x (fun _ => c1Field a) (Ici 0) →
        ‖x 0 - c1Cycle σ‖ < δ → ∀ t, 0 ≤ t →
          ‖x t - c1Cycle (t + σ + Θ (x 0))‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - c1Cycle σ‖) ∧
    ¬ ∃ δ C : ℝ, 0 < δ ∧ ∀ x : ℝ → Fin 3 → ℝ,
      IsIntegralCurveOn x (fun _ => c1Field a) (Ici 0) → ‖x 0 - c1Cycle 0‖ < δ → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range c1Cycle) ≤ C * Real.exp (-(a * t)) * ‖x 0 - c1Cycle 0‖ := by
  obtain ⟨hex, hrate⟩ := rate_c1Field ha0 ha2
  obtain ⟨ε₀, hε₀, hslow⟩ := exists_slow_solution ha0 ha2
  refine ⟨contDiff_c1Field a, monodromy_c1Field a, hex, hrate, not_decay_of_slow ha0 hε₀
    fun ε hε hεε => ?_⟩
  obtain ⟨x, hx0, hx, -, hlow⟩ := hslow ε hε hεε
  exact ⟨x, hx0, hx, hlow⟩

/-- The field `c1Field a` cut off outside the ball of radius `3` (`LocalField.localField`): of
class `C¹` and globally Lipschitz, equal to `c1Field a` within distance `2` of the cycle. -/
def c1FieldLip (a : ℝ) : (Fin 3 → ℝ) → Fin 3 → ℝ := LocalField.localField (fun _ => c1Field a) 3 0

/-- **The boundary rate fails for a `C¹`, globally Lipschitz field with simple multipliers.** For
`0 < a ≤ 2` the field `c1FieldLip a` is of class `C¹` and globally Lipschitz, has the cycle `γ`
with the monodromy `diag(e^{−4π}, 1, e^{−2πa})`, satisfies the multiplier condition of
`AndronovWittBoundaryRate.andronov_witt_boundaryRate` at the rate `a`, and attracts with a
Lipschitz asymptotic phase at every rate `λ < a` (`AndronovWittRate.asymptoticPhase_rate`), but
not at the rate `a`, not even in orbital distance. So the hypothesis "`Df` Lipschitz" of
`AndronovWittBoundaryRate.andronov_witt_boundaryRate` cannot be weakened to `f` of class `C¹`. -/
@[tmio T, powerlib_foundation] theorem c1FieldLip_boundaryRate {a : ℝ} (ha0 : 0 < a)
    (ha2 : a ≤ 2) :
    ContDiff ℝ 1 (c1FieldLip a) ∧ (∃ K : NNReal, LipschitzWith K (c1FieldLip a)) ∧
    (∀ t, HasDerivAt c1Cycle (c1FieldLip a (c1Cycle t)) t) ∧
    monodromy (variationalMatrix (c1FieldLip a) c1Cycle) (2 * Real.pi) 0 =
      diagonal ![Real.exp (-(2 * (2 * Real.pi))), 1, Real.exp (-(a * (2 * Real.pi)))] ∧
    (Polynomial.rootMultiplicity 1
      (monodromy (variationalMatrix (c1FieldLip a) c1Cycle) (2 * Real.pi) 0).charpoly = 1 ∧
    (∀ μ ∈ spectrum ℂ ((monodromy (variationalMatrix (c1FieldLip a) c1Cycle) (2 * Real.pi) 0).map
      (algebraMap ℝ ℂ)), μ ≠ 1 → ‖μ‖ ≤ Real.exp (-(a * (2 * Real.pi)))) ∧
    ∀ μ ∈ spectrum ℂ ((monodromy (variationalMatrix (c1FieldLip a) c1Cycle) (2 * Real.pi) 0).map
      (algebraMap ℝ ℂ)), ‖μ‖ = Real.exp (-(a * (2 * Real.pi))) → ∀ v : Fin 3 → ℂ,
        ((monodromy (variationalMatrix (c1FieldLip a) c1Cycle) (2 * Real.pi) 0).map
          (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
        ((monodromy (variationalMatrix (c1FieldLip a) c1Cycle) (2 * Real.pi) 0).map
          (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0) ∧
    (∀ lam, 0 < lam → lam < a → ∃ δ C L : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ L ∧ ∀ σ : ℝ,
      ∃ Θ : (Fin 3 → ℝ) → ℝ, Θ (c1Cycle σ) = 0 ∧
      (∀ ξ ξ', ‖ξ - c1Cycle σ‖ < δ → ‖ξ' - c1Cycle σ‖ < δ → |Θ ξ - Θ ξ'| ≤ L * ‖ξ - ξ'‖) ∧
      ∀ x : ℝ → Fin 3 → ℝ, IsIntegralCurveOn x (fun _ => c1FieldLip a) (Ici 0) →
        ‖x 0 - c1Cycle σ‖ < δ → ∀ t, 0 ≤ t →
          ‖x t - c1Cycle (t + σ + Θ (x 0))‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - c1Cycle σ‖) ∧
    ¬ ∃ δ C : ℝ, 0 < δ ∧ ∀ x : ℝ → Fin 3 → ℝ,
      IsIntegralCurveOn x (fun _ => c1FieldLip a) (Ici 0) → ‖x 0 - c1Cycle 0‖ < δ → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range c1Cycle) ≤ C * Real.exp (-(a * t)) * ‖x 0 - c1Cycle 0‖ := by
  have hf := contDiff_c1Field a
  have hGd : ∀ (t : ℝ) x, DifferentiableAt ℝ ((fun _ : ℝ => c1Field a) t) x :=
    fun _ x => (hf.differentiable one_ne_zero) x
  have hD : Continuous fun q : ℝ × (Fin 3 → ℝ) => fderiv ℝ ((fun _ : ℝ => c1Field a) q.1) q.2 :=
    (hf.continuous_fderiv one_ne_zero).comp continuous_snd
  obtain ⟨K, hK⟩ := LocalField.exists_lipschitzWith_localField hGd hD one_pos
    (G := fun _ => c1Field a) (fun _ => rfl) 3
  have hfl : ContDiff ℝ 1 (c1FieldLip a) :=
    LocalField.contDiff_localField (G := fun _ => c1Field a) hf
  have hflK : LipschitzWith K (c1FieldLip a) := hK 0
  have hγ3 : ∀ t, ‖c1Cycle t‖ < 3 := fun t => (norm_c1Cycle_le t).trans_lt (by norm_num)
  have hxs : ∀ t, HasDerivAt c1Cycle (c1FieldLip a (c1Cycle t)) t := fun t => by
    rw [c1FieldLip, LocalField.localField_eq (hγ3 t).le]; exact hasDerivAt_c1Cycle a t
  have hvar : variationalMatrix (c1FieldLip a) c1Cycle = variationalMatrix (c1Field a) c1Cycle := by
    funext t
    simp only [variationalMatrix]
    rw [c1FieldLip, LocalField.fderiv_localField_eq (G := fun _ => c1Field a) (hγ3 t)]
  have hne : c1FieldLip a (c1Cycle 0) ≠ 0 := by
    rw [c1FieldLip, LocalField.localField_eq (hγ3 0).le]; exact c1Field_c1Cycle_zero_ne a
  obtain ⟨h1, hle, hss, hlt⟩ := multipliers_c1Field ha0 ha2
  obtain ⟨ε₀, hε₀, hslow⟩ := exists_slow_solution ha0 ha2
  rw [hvar]
  refine ⟨hfl, ⟨K, hflK⟩, hxs, monodromy_c1Field a, ⟨h1, hle, hss⟩, fun lam hlam hla => ?_,
    not_decay_of_slow ha0 hε₀ fun ε hε hεε => ?_⟩
  · have hρ := AndronovWittRate.spectrum_sectionMatrix_lt (contDiff_c1Field a)
      (hasDerivAt_c1Cycle a) (by positivity) c1Cycle_periodic (c1Field_c1Cycle_zero_ne a)
      (Real.exp_pos _) h1 (hlt lam hla)
    have hρ' : ∀ μ ∈ spectrum ℂ ((sectionMatrix (monodromy (variationalMatrix (c1FieldLip a)
        c1Cycle) (2 * Real.pi) 0) (c1FieldLip a (c1Cycle 0))).map (algebraMap ℝ ℂ)),
        ‖μ‖ < Real.exp (-(lam * (2 * Real.pi))) := by
      rw [hvar, c1FieldLip, LocalField.localField_eq (hγ3 0).le]; exact hρ
    exact AndronovWittRate.asymptoticPhase_rate hfl hflK hxs (by positivity) c1Cycle_periodic hne
      hlam hρ'
  · obtain ⟨x, hx0, hx, hR, hlow⟩ := hslow ε hε hεε
    refine ⟨x, hx0, fun t ht => ?_, hlow⟩
    have h : HasDerivWithinAt x (c1Field a (x t)) (Ici 0) t := hx t ht
    show HasDerivWithinAt x (c1FieldLip a (x t)) (Ici 0) t
    rwa [c1FieldLip, LocalField.localField_eq ((hR t ht).trans (by norm_num))]

end powerlib.Periodic.BoundaryRateC1
