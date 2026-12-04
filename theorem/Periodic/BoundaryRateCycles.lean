import theorem.Periodic.AndronovWittBoundaryRate

/-! # The boundary rate on explicit cycles: lost at a Jordan block, kept at a semisimple pair

`theorem/Periodic/AndronovWittBoundaryRate.lean` decides the boundary rate `λ = −log ρ/T` of an
Andronov–Witt orbit: attained exactly when the multipliers of modulus `ρ` are semisimple. Both
cases occur, on the polynomial fields of `ℝ⁴`
`ż = (z₀ − z₁ − z₀ s, z₀ + z₁ − z₁ s, −a z₂ + c z₃, −a z₃)`, `s = z₀² + z₁²` (`cycleField a c`):
an attracting planar cycle (in polar coordinates `ṙ = r (1 − r²)`, `θ̇ = 1`) times a linear
block `[[−a, c], [0, −a]]`. The orbit `γ(t) = (cos t, sin t, 0, 0)` (`cycle`) has period `2π`;
its nontrivial multipliers are `e^{−4π}` (radial) and `e^{−2πa}` (double), a Jordan block for
`c ≠ 0` and semisimple for `c = 0`, so for `0 < a ≤ 2` the boundary rate is `a`.

* **Every rate below `a`, and `a` itself for `c = 0`** (`rate_cycleField`): every solution with
  `‖x(0) − γ(0)‖ < 1/12` has a phase `θ` with `‖x(t) − γ(t + θ)‖ ≤ C e^{−λt} ‖x(0) − γ(0)‖` for
  every `λ < a`, and for `λ = a` when `c = 0`. The proof is explicit, for all solutions: the
  linear coordinates are `z₃(t) = e^{−at} z₃(0)`, `z₂(t) = e^{−at} (z₂(0) + c t z₃(0))`
  (`linear_coords`); along the planar coordinates `s` solves the logistic equation
  `ṡ = 2s(1 − s)`, and `y = s (1 + κ e^{−2t}) − 1`, `κ = (1 − s(0))/s(0)`, solves `ẏ = −2s y`,
  `y(0) = 0`, so `y² ` is nonincreasing and `y = 0`: `|s(t) − 1| ≤ 12 ‖x(0) − γ(0)‖ e^{−2t}`. In
  the rotating frame `w = R(−t) (z₀, z₁)` one has `ẇ = (1 − s) w`; the cross product `ω` of `w(t)`
  with `w(0)` solves `ω̇ = (1 − s) ω`, `ω(0) = 0`, so `ω² e^{−2t}` is nonincreasing and `ω = 0`,
  and the dot product `d` has `d² = s(t) s(0) > 0`, `d(0) > 0`, so `d > 0`: the planar part is
  `√s(t) (cos(t + θ), sin(t + θ))`, `θ = arg(z₀(0) + i z₁(0))` (`planar_coords`). The factor
  `(1 + |c| t) e^{−at} ≤ (1 + |c|/(a − λ)) e^{−λt}` gives the rate `λ < a`.
* **Not the rate `a` at a Jordan block** (`not_rate_cycleField`): for `c ≠ 0` the explicit
  solutions `(cos t, sin t, ε c t e^{−at}, ε e^{−at})` start at distance `ε` from `γ(0)` and have
  `dist(x(t), γ(ℝ)) ≥ ε |c| t e^{−at}`, so no bound `C e^{−at} ε` holds, for any `δ`, `C`, even in
  orbital distance.
* **The theorems** `jordan_boundaryRate` (`c ≠ 0`: every rate `λ < a` with asymptotic phase, not
  the rate `a`) and `semisimple_boundaryRate` (`c = 0`: the rate `a` with asymptotic phase).

Scope.
* The fields are polynomial, not globally Lipschitz, so the general theorems of
  `theorem/Periodic/AndronovWittBoundaryRate.lean` (which assume a global Lipschitz bound) are not
  applied: the rates are proved directly, for every solution on `[0, ∞)` (Mathlib
  `IsIntegralCurveOn`) with `‖x(0) − γ(0)‖ < 1/12`, in the sup norm of `ℝ⁴ = Fin 4 → ℝ`. The
  multipliers stated above are computed in `theorem/Periodic/BoundaryRateCyclesMultipliers.lean`
  (`BoundaryRateCyclesMultipliers.monodromy_cycleField`,
  `BoundaryRateCyclesMultipliers.semisimple_cycleMonodromy_iff`), from the linearization along `γ`,
  `R(t) diag(e^{−2t}, 1)` on the plane and `e^{t [[−a, c], [0, −a]]}`; the theorems here are about
  the rates. Every point starts an explicit solution on `[0, ∞)`
  (`BoundaryRateCyclesMultipliers.exists_solution_cycleField`).
* `0 < a ≤ 2` (the radial rate of the planar cycle is `2`); the phase `θ` is not bounded here.
* Generic mathematics; no model family.

Source: Andronov, Vitt and Khaikin, *Theory of Oscillators* (limit cycles of planar fields in
polar form); Hirsch, Smale and Devaney, *Differential Equations, Dynamical Systems, and an
Introduction to Chaos*, Ch. 8 and 10 (planar systems in polar coordinates, the logistic equation);
the Jordan block `e^{tJ} = e^{−at} [[1, ct], [0, 1]]`; the open item of
`theorem/Periodic/AndronovWittRate.lean` (Scope: the rate `−log ρ/T` "expected … to fail at a
Jordan block").

Results.
* The field and the orbit: `cycleField`, `cycle`, `hasDerivAt_cycle`, `cycle_periodic`,
  `cycleField_cycle_zero_ne`.
* `linear_coords`, `planar_coords` — every solution near `γ(0)`.
* `rate_cycleField` — the rates `λ < a`, and `λ = a` for `c = 0`, with asymptotic phase.
* `not_rate_cycleField` — not the rate `a` for `c ≠ 0`.
* **The theorems** `jordan_boundaryRate`, `semisimple_boundaryRate`.

Corrections.
None: examples for `theorem/Periodic/AndronovWittBoundaryRate.lean`.

Family and connection conclusions.
None: static evidence on explicit autonomous ODEs.
-/

noncomputable section
namespace powerlib.Periodic.BoundaryRateCycles

open Set Function Filter Topology

/-- The field `ż = (z₀ − z₁ − z₀ s, z₀ + z₁ − z₁ s, −a z₂ + c z₃, −a z₃)`, `s = z₀² + z₁²`: a
planar cycle times the linear block `[[−a, c], [0, −a]]`. -/
def cycleField (a c : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 0 - z 1 - z 0 * (z 0 ^ 2 + z 1 ^ 2), z 0 + z 1 - z 1 * (z 0 ^ 2 + z 1 ^ 2),
    -a * z 2 + c * z 3, -a * z 3]

/-- The periodic orbit `γ(t) = (cos t, sin t, 0, 0)`. -/
def cycle (t : ℝ) : Fin 4 → ℝ := ![Real.cos t, Real.sin t, 0, 0]

@[tmio T, powerlib_foundation] theorem hasDerivAt_cycle (a c t : ℝ) :
    HasDerivAt cycle (cycleField a c (cycle t)) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  have h1 := Real.cos_sq_add_sin_sq t
  fin_cases i
  · simp only [cycle, cycleField]
    simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine (Real.hasDerivAt_cos t).congr_deriv ?_
    linear_combination (Real.cos t) * h1
  · simp only [cycle, cycleField]
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    refine (Real.hasDerivAt_sin t).congr_deriv ?_
    linear_combination (Real.sin t) * h1
  · simp only [cycle, cycleField]
    simp
    exact hasDerivAt_const t 0
  · simp only [cycle, cycleField]
    simp
    exact hasDerivAt_const t 0

@[tmio T, powerlib_foundation] theorem cycle_periodic : Periodic cycle (2 * Real.pi) := by
  intro t
  funext i
  fin_cases i <;> simp [cycle]

@[tmio T, powerlib_foundation] theorem cycleField_cycle_zero_ne (a c : ℝ) :
    cycleField a c (cycle 0) ≠ 0 := by
  intro h
  have := congrFun h 1
  simp [cycleField, cycle] at this

/-! ## Two calculus facts on `[0, ∞)` -/

/-- A function with derivative `0` on `[0, ∞)` is constant there. -/
@[tmio T, powerlib_foundation] private theorem eq_of_hasDerivWithinAt_zero {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ t → HasDerivWithinAt g 0 (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) : g t = g 0 :=
  constant_of_has_deriv_right_zero
    (fun r hr => (hg r hr.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun r hr => (hg r hr.1).mono (Ici_subset_Ici.2 hr.1)) t ⟨ht, le_rfl⟩

/-- A function with nonpositive derivative on `[0, ∞)` is at most its value at `0`. -/
@[tmio T, powerlib_foundation] private theorem le_of_hasDerivWithinAt_nonpos {g g' : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ t → HasDerivWithinAt g (g' t) (Ici 0) t) (hg' : ∀ t, 0 ≤ t → g' t ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) : g t ≤ g 0 := by
  have hint : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
  have hanti : AntitoneOn g (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun r hr => (hg r hr).continuousWithinAt)
    (fun r hr => by
      rw [hint] at hr ⊢
      exact (hg r (le_of_lt hr)).mono Ioi_subset_Ici_self)
    (fun r hr => by rw [hint] at hr; exact hg' r (le_of_lt hr))
  exact hanti (mem_Ici.2 le_rfl) ht ht

/-! ## The solutions near the cycle -/

/-- The coordinates of a solution have the derivatives of the field. -/
@[tmio T, powerlib_foundation] private theorem coord_deriv {a c : ℝ} {x : ℝ → Fin 4 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => cycleField a c) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => x r 0)
        (x t 0 - x t 1 - x t 0 * (x t 0 ^ 2 + x t 1 ^ 2)) (Ici 0) t ∧
      HasDerivWithinAt (fun r => x r 1)
        (x t 0 + x t 1 - x t 1 * (x t 0 ^ 2 + x t 1 ^ 2)) (Ici 0) t ∧
      HasDerivWithinAt (fun r => x r 2) (-a * x t 2 + c * x t 3) (Ici 0) t ∧
      HasDerivWithinAt (fun r => x r 3) (-a * x t 3) (Ici 0) t := by
  have h := hasDerivWithinAt_pi.1 (hx t ht)
  exact ⟨by simpa [cycleField] using h 0, by simpa [cycleField] using h 1,
    by simpa [cycleField] using h 2, by simpa [cycleField] using h 3⟩

/-- **The linear coordinates.** Along every solution on `[0, ∞)`,
`z₃(t) = e^{−at} z₃(0)` and `z₂(t) = e^{−at} (z₂(0) + c t z₃(0))`. -/
@[tmio T, powerlib_foundation] theorem linear_coords {a c : ℝ} {x : ℝ → Fin 4 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => cycleField a c) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    x t 3 = Real.exp (-(a * t)) * x 0 3 ∧
      x t 2 = Real.exp (-(a * t)) * (x 0 2 + c * t * x 0 3) := by
  have hE : ∀ r : ℝ, HasDerivAt (fun r => Real.exp (a * r)) (Real.exp (a * r) * a) r := fun r => by
    simpa using ((hasDerivAt_id r).const_mul a).exp
  have hinv : ∀ r : ℝ, Real.exp (-(a * r)) * Real.exp (a * r) = 1 := fun r => by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  -- the last coordinate
  have h3 : ∀ r, 0 ≤ r → Real.exp (a * r) * x r 3 = x 0 3 := fun r hr => by
    have h := eq_of_hasDerivWithinAt_zero (g := fun r => Real.exp (a * r) * x r 3)
      (fun s hs => by
        have := ((hE s).hasDerivWithinAt (s := Ici 0)).mul (coord_deriv hx hs).2.2.2
        convert this using 1; ring) hr
    simpa using h
  -- the third coordinate
  have h2 : ∀ r, 0 ≤ r → Real.exp (a * r) * x r 2 - c * r * x 0 3 = x 0 2 := fun r hr => by
    have h := eq_of_hasDerivWithinAt_zero
      (g := fun r => Real.exp (a * r) * x r 2 - c * r * x 0 3)
      (fun s hs => by
        have h1 := ((hE s).hasDerivWithinAt (s := Ici 0)).mul (coord_deriv hx hs).2.2.1
        have h2 := ((hasDerivWithinAt_id s (Ici 0)).const_mul (c * x 0 3))
        have h3' := h3 s hs
        convert h1.sub h2 using 1
        · funext r; simp only [Pi.mul_apply, Pi.sub_apply, id]; ring
        · linear_combination (-c) * h3') hr
    simpa using h
  constructor
  · have := h3 t ht
    calc x t 3 = Real.exp (-(a * t)) * (Real.exp (a * t) * x t 3) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = Real.exp (-(a * t)) * x 0 3 := by rw [this]
  · have := h2 t ht
    calc x t 2 = Real.exp (-(a * t)) * (Real.exp (a * t) * x t 2) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = Real.exp (-(a * t)) * (x 0 2 + c * t * x 0 3) := by rw [← this]; ring

/-- The coordinates near `γ(0) = (1, 0, 0, 0)`. -/
@[tmio T, powerlib_foundation] private theorem coord_bounds (z : Fin 4 → ℝ) :
    |z 0 - 1| ≤ ‖z - cycle 0‖ ∧ |z 1| ≤ ‖z - cycle 0‖ ∧ |z 2| ≤ ‖z - cycle 0‖ ∧
      |z 3| ≤ ‖z - cycle 0‖ := by
  have h : ∀ i, |(z - cycle 0) i| ≤ ‖z - cycle 0‖ := fun i => by
    have := norm_le_pi_norm (z - cycle 0) i; rwa [Real.norm_eq_abs] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [cycle] using h 0
  · simpa [cycle] using h 1
  · simpa [cycle] using h 2
  · simpa [cycle] using h 3

/-- **The planar coordinates.** Every solution on `[0, ∞)` with `‖x(0) − γ(0)‖ ≤ 1/12` has a
phase `θ` with `|z₀(t) − cos(t + θ)|, |z₁(t) − sin(t + θ)| ≤ 12 ‖x(0) − γ(0)‖ e^{−2t}`. -/
@[tmio T, powerlib_foundation] theorem planar_coords {a c : ℝ} {x : ℝ → Fin 4 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => cycleField a c) (Ici 0))
    (hx0 : ‖x 0 - cycle 0‖ ≤ 1 / 12) :
    ∃ θ : ℝ, ∀ t, 0 ≤ t →
      |x t 0 - Real.cos (t + θ)| ≤ 12 * ‖x 0 - cycle 0‖ * Real.exp (-(2 * t)) ∧
      |x t 1 - Real.sin (t + θ)| ≤ 12 * ‖x 0 - cycle 0‖ * Real.exp (-(2 * t)) := by
  set η := ‖x 0 - cycle 0‖ with hη
  have hη0 : 0 ≤ η := norm_nonneg _
  obtain ⟨hb0, hb1, -, -⟩ := coord_bounds (x 0)
  set u₀ := x 0 0 with hu₀
  set u₁ := x 0 1 with hu₁
  set s : ℝ → ℝ := fun r => x r 0 ^ 2 + x r 1 ^ 2 with hs
  set s₀ := u₀ ^ 2 + u₁ ^ 2 with hs₀
  have hss₀ : s 0 = s₀ := rfl
  -- the initial point
  have hs₀1 : |s₀ - 1| ≤ 3 * η := by
    have e : s₀ - 1 = (u₀ - 1) * (u₀ + 1) + u₁ ^ 2 := by rw [hs₀]; ring
    have h1 : |u₀ + 1| ≤ 2 + η := by
      calc |u₀ + 1| = |(u₀ - 1) + 2| := by ring_nf
        _ ≤ |u₀ - 1| + |(2 : ℝ)| := abs_add_le _ _
        _ ≤ η + 2 := by rw [abs_two]; linarith
        _ = 2 + η := by ring
    have h2 : u₁ ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb1 2
    rw [e]
    calc |(u₀ - 1) * (u₀ + 1) + u₁ ^ 2| ≤ |u₀ - 1| * |u₀ + 1| + u₁ ^ 2 := by
          rw [← abs_mul]
          exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg u₁)])
      _ ≤ η * (2 + η) + η ^ 2 :=
          add_le_add (mul_le_mul hb0 h1 (abs_nonneg _) hη0) h2
      _ ≤ 3 * η := by nlinarith
  have hs₀lo : 1 / 2 ≤ s₀ := by
    have := (abs_le.1 hs₀1).1; linarith
  have hs₀0 : 0 < s₀ := by linarith
  set κ := (1 - s₀) / s₀ with hκ
  have hκb : |κ| ≤ 6 * η := by
    rw [hκ, abs_div, abs_of_pos hs₀0, div_le_iff₀ hs₀0, abs_sub_comm]
    nlinarith
  have hκh : |κ| ≤ 1 / 2 := by linarith
  -- the derivatives of the planar coordinates and of `s`
  have hd := fun t (ht : 0 ≤ t) => coord_deriv hx ht
  have hsd : ∀ t, 0 ≤ t → HasDerivWithinAt s (2 * s t * (1 - s t)) (Ici 0) t := fun t ht => by
    obtain ⟨h0, h1, -, -⟩ := hd t ht
    have := (h0.pow 2).add (h1.pow 2)
    convert this using 1
    simp only [hs]; push_cast; ring
  -- the logistic law: `s (1 + κ e^{−2t}) = 1`
  have hE2 : ∀ r : ℝ, HasDerivAt (fun r => Real.exp (-(2 * r))) (-(2 * Real.exp (-(2 * r)))) r :=
    fun r => by
      have h1 : HasDerivAt (fun r : ℝ => -(2 * r)) (-(2 * 1)) r :=
        ((hasDerivAt_id' r).const_mul 2).neg
      convert h1.exp using 1; ring
  set y : ℝ → ℝ := fun r => s r * (1 + κ * Real.exp (-(2 * r))) - 1 with hy
  have hyd : ∀ t, 0 ≤ t → HasDerivWithinAt y (-(2 * s t * y t)) (Ici 0) t := fun t ht => by
    have := ((hsd t ht).fun_mul ((((hE2 t).hasDerivWithinAt (s := Ici 0)).const_mul κ).const_add
      1)).sub_const 1
    convert this using 1
    simp only [hy]; ring
  have hy0 : y 0 = 0 := by
    simp only [hy, hss₀, mul_zero, neg_zero, Real.exp_zero, mul_one, hκ]
    field_simp; ring
  have hyz : ∀ t, 0 ≤ t → y t = 0 := fun t ht => by
    have h := le_of_hasDerivWithinAt_nonpos (g := fun r => y r ^ 2)
      (g' := fun r => ((2 : ℕ) : ℝ) * y r ^ (2 - 1) * (-(2 * s r * y r)))
      (fun r hr => (hyd r hr).fun_pow 2) (fun r hr => by
        have : 0 ≤ s r := add_nonneg (sq_nonneg _) (sq_nonneg _)
        norm_num
        nlinarith [sq_nonneg (y r)]) ht
    simp only [hy0] at h
    have h2 : y t ^ 2 = 0 := le_antisymm (by simpa using h) (sq_nonneg _)
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have hden : ∀ t, 0 ≤ t → 1 / 2 ≤ 1 + κ * Real.exp (-(2 * t)) := fun t ht => by
    have he1 : Real.exp (-(2 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have he0 : 0 < Real.exp (-(2 * t)) := Real.exp_pos _
    have h1 : -(1 / 2) ≤ κ := by have := (abs_le.1 hκh).1; linarith
    nlinarith
  have hsnn : ∀ t, 0 ≤ s t := fun t => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsfor : ∀ t, 0 ≤ t → s t * (1 + κ * Real.exp (-(2 * t))) = 1 := fun t ht => by
    have := hyz t ht; simp only [hy] at this; linarith
  have hs_le : ∀ t, 0 ≤ t → s t ≤ 2 := fun t ht => by
    have h1 := hsfor t ht; have h2 := hden t ht; have := hsnn t
    nlinarith
  have hs_pos : ∀ t, 0 ≤ t → 0 < s t := fun t ht => by
    rcases (hsnn t).lt_or_eq with h | h
    · exact h
    · exfalso; have h1 := hsfor t ht; rw [← h, zero_mul] at h1; exact zero_ne_one h1
  have hs1 : ∀ t, 0 ≤ t → |s t - 1| ≤ 12 * η * Real.exp (-(2 * t)) := fun t ht => by
    have e : s t - 1 = -(κ * Real.exp (-(2 * t)) * s t) := by linarith [hsfor t ht]
    rw [e, abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (hs_pos t ht)]
    calc |κ| * Real.exp (-(2 * t)) * s t ≤ (6 * η) * Real.exp (-(2 * t)) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hκb (Real.exp_pos _).le) (hs_le t ht)
            (hsnn t) (by positivity)
      _ = 12 * η * Real.exp (-(2 * t)) := by ring
  -- the rotating frame
  set w₁ : ℝ → ℝ := fun r => Real.cos r * x r 0 + Real.sin r * x r 1 with hw₁
  set w₂ : ℝ → ℝ := fun r => -Real.sin r * x r 0 + Real.cos r * x r 1 with hw₂
  have hw₁d : ∀ t, 0 ≤ t → HasDerivWithinAt w₁ ((1 - s t) * w₁ t) (Ici 0) t := fun t ht => by
    obtain ⟨h0, h1, -, -⟩ := hd t ht
    have := (((Real.hasDerivAt_cos t).hasDerivWithinAt (s := Ici 0)).fun_mul h0).add
      (((Real.hasDerivAt_sin t).hasDerivWithinAt (s := Ici 0)).fun_mul h1)
    convert this using 1
    simp only [hw₁, hs]; ring
  have hw₂d : ∀ t, 0 ≤ t → HasDerivWithinAt w₂ ((1 - s t) * w₂ t) (Ici 0) t := fun t ht => by
    obtain ⟨h0, h1, -, -⟩ := hd t ht
    have := ((((Real.hasDerivAt_sin t).neg).hasDerivWithinAt (s := Ici 0)).fun_mul h0).add
      (((Real.hasDerivAt_cos t).hasDerivWithinAt (s := Ici 0)).fun_mul h1)
    convert this using 1
    simp only [hw₂, hs, Pi.neg_apply]; ring
  -- the cross product with the initial point vanishes
  set cr : ℝ → ℝ := fun r => w₁ r * u₁ - w₂ r * u₀ with hcr
  have hcrd : ∀ t, 0 ≤ t → HasDerivWithinAt cr ((1 - s t) * cr t) (Ici 0) t := fun t ht => by
    have := ((hw₁d t ht).mul_const u₁).sub ((hw₂d t ht).mul_const u₀)
    convert this using 1
    simp only [hcr]; ring
  have hcr0 : cr 0 = 0 := by simp [hcr, hw₁, hw₂, hu₀, hu₁]; ring
  have hcrz : ∀ t, 0 ≤ t → cr t = 0 := fun t ht => by
    have h := le_of_hasDerivWithinAt_nonpos (g := fun r => cr r ^ 2 * Real.exp (-(2 * r)))
      (g' := fun r => ((2 : ℕ) : ℝ) * cr r ^ (2 - 1) * ((1 - s r) * cr r) *
        Real.exp (-(2 * r)) + cr r ^ 2 * (-(2 * Real.exp (-(2 * r)))))
      (fun r hr => ((hcrd r hr).fun_pow 2).fun_mul ((hE2 r).hasDerivWithinAt))
      (fun r hr => by
        have : 0 ≤ s r := hsnn r
        have : 0 < Real.exp (-(2 * r)) := Real.exp_pos _
        norm_num
        nlinarith [sq_nonneg (cr r), mul_nonneg (mul_nonneg this.le (sq_nonneg (cr r)))
          (hsnn r)]) ht
    simp only [hcr0] at h
    have h2 : cr t ^ 2 * Real.exp (-(2 * t)) = 0 :=
      le_antisymm (by simpa using h) (by positivity)
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact pow_eq_zero_iff two_ne_zero |>.1 h3
    · exact absurd h3 (Real.exp_pos _).ne'
  -- the dot product with the initial point stays positive
  set dt : ℝ → ℝ := fun r => w₁ r * u₀ + w₂ r * u₁ with hdt
  have hww : ∀ r, w₁ r ^ 2 + w₂ r ^ 2 = s r := fun r => by
    simp only [hw₁, hw₂, hs]
    linear_combination (x r 0 ^ 2 + x r 1 ^ 2) * Real.cos_sq_add_sin_sq r
  have hlag : ∀ r, dt r ^ 2 + cr r ^ 2 = s r * s₀ := fun r => by
    rw [← hww r, hs₀]; simp only [hdt, hcr]; ring
  have hdtc : ContinuousOn dt (Ici 0) := fun r hr =>
    (((hw₁d r hr).continuousWithinAt.mul continuousWithinAt_const).add
      ((hw₂d r hr).continuousWithinAt.mul continuousWithinAt_const))
  have hdt0 : dt 0 = s₀ := by simp [hdt, hw₁, hw₂, hs₀, hu₀, hu₁]; ring
  have hdtpos : ∀ t, 0 ≤ t → 0 < dt t := fun t ht => by
    by_contra hneg
    push Not at hneg
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' ht (hdtc.mono Icc_subset_Ici_self)
      ⟨hneg, by rw [hdt0]; exact hs₀0.le⟩
    have h1 := hlag r
    rw [hr0, hcrz r hr.1] at h1
    have := mul_pos (hs_pos r hr.1) hs₀0
    nlinarith
  -- the phase
  set zc : ℂ := ⟨u₀, u₁⟩ with hzc
  set R := Real.sqrt s₀ with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 hs₀0
  have hRR : R * R = s₀ := Real.mul_self_sqrt hs₀0.le
  have hzn : ‖zc‖ = R := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hzc0 : zc ≠ 0 := by rw [← norm_ne_zero_iff, hzn]; exact hR0.ne'
  set θ := Complex.arg zc with hθ
  have hcθ : R * Real.cos θ = u₀ := by
    rw [hθ, Complex.cos_arg hzc0, hzn]; field_simp; rfl
  have hsθ : R * Real.sin θ = u₁ := by
    rw [hθ, Complex.sin_arg, hzn]; field_simp; rfl
  refine ⟨θ, fun t ht => ?_⟩
  set q := Real.sqrt (s t) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q * q = s t := Real.mul_self_sqrt (hsnn t)
  have hdtq : dt t = q * R := by
    have h1 := hlag t
    rw [hcrz t ht] at h1
    have h2 : dt t ^ 2 = (q * R) ^ 2 := by
      rw [mul_pow, sq q, sq R, hqq, hRR]; linarith
    exact (pow_left_inj₀ (hdtpos t ht).le (mul_nonneg hq0 hR0.le) two_ne_zero).1 h2
  have hRw₁ : R * w₁ t = q * u₀ := by
    have h1 : s₀ * w₁ t = dt t * u₀ + cr t * u₁ := by
      simp only [hdt, hcr, hs₀]; ring
    rw [hcrz t ht, hdtq, ← hRR] at h1
    have : R * (R * w₁ t - q * u₀) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hR0.ne'
    · linarith
  have hRw₂ : R * w₂ t = q * u₁ := by
    have h1 : s₀ * w₂ t = dt t * u₁ - cr t * u₀ := by
      simp only [hdt, hcr, hs₀]; ring
    rw [hcrz t ht, hdtq, ← hRR] at h1
    have : R * (R * w₂ t - q * u₁) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hR0.ne'
    · linarith
  have hx0q : x t 0 = q * Real.cos (t + θ) := by
    have h1 : x t 0 = Real.cos t * w₁ t - Real.sin t * w₂ t := by
      simp only [hw₁, hw₂]
      linear_combination (-(x t 0)) * Real.cos_sq_add_sin_sq t
    have h2 : R * x t 0 = R * (q * Real.cos (t + θ)) := by
      rw [h1, Real.cos_add]
      linear_combination Real.cos t * hRw₁ - Real.sin t * hRw₂ - q * Real.cos t * hcθ +
        q * Real.sin t * hsθ
    exact mul_left_cancel₀ hR0.ne' h2
  have hx1q : x t 1 = q * Real.sin (t + θ) := by
    have h1 : x t 1 = Real.sin t * w₁ t + Real.cos t * w₂ t := by
      simp only [hw₁, hw₂]
      linear_combination (-(x t 1)) * Real.cos_sq_add_sin_sq t
    have h2 : R * x t 1 = R * (q * Real.sin (t + θ)) := by
      rw [h1, Real.sin_add]
      linear_combination Real.sin t * hRw₁ + Real.cos t * hRw₂ - q * Real.sin t * hcθ -
        q * Real.cos t * hsθ
    exact mul_left_cancel₀ hR0.ne' h2
  have hq1 : |q - 1| ≤ |s t - 1| := by
    have e : s t - 1 = (q - 1) * (q + 1) := by rw [← hqq]; ring
    rw [e, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ q + 1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  constructor
  · rw [hx0q, show q * Real.cos (t + θ) - Real.cos (t + θ) = (q - 1) * Real.cos (t + θ) by ring,
      abs_mul]
    calc |q - 1| * |Real.cos (t + θ)| ≤ |q - 1| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ ≤ 12 * η * Real.exp (-(2 * t)) := by rw [mul_one]; exact hq1.trans (hs1 t ht)
  · rw [hx1q, show q * Real.sin (t + θ) - Real.sin (t + θ) = (q - 1) * Real.sin (t + θ) by ring,
      abs_mul]
    calc |q - 1| * |Real.sin (t + θ)| ≤ |q - 1| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ ≤ 12 * η * Real.exp (-(2 * t)) := by rw [mul_one]; exact hq1.trans (hs1 t ht)

/-! ## The rates -/

/-- **Every rate below `a`, and `a` itself without coupling.** Let `a ≤ 2` and either `c = 0` and
`λ ≤ a`, or `λ < a`. Every solution `x` of `cycleField a c` on `[0, ∞)` with
`‖x(0) − γ(0)‖ < 1/12` has a phase `θ` with `‖x(t) − γ(t + θ)‖ ≤ C e^{−λt} ‖x(0) − γ(0)‖` for all
`t ≥ 0`, `C = 12 + C₁`, `C₁ = 1` for `c = 0` and `C₁ = 1 + |c|/(a − λ)` for `λ < a`. -/
@[tmio T, powerlib_foundation] theorem rate_cycleField {a c lam : ℝ} (ha2 : a ≤ 2)
    (hcase : (c = 0 ∧ lam ≤ a) ∨ lam < a) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : ℝ → Fin 4 → ℝ,
      IsIntegralCurveOn x (fun _ => cycleField a c) (Ici 0) → ‖x 0 - cycle 0‖ < δ →
        ∃ θ : ℝ, ∀ t, 0 ≤ t →
          ‖x t - cycle (t + θ)‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - cycle 0‖ := by
  have hlam : lam ≤ a := by
    rcases hcase with ⟨-, h⟩ | h
    · exact h
    · exact h.le
  -- the factor of the linear block
  obtain ⟨C₁, hC₁, hlin⟩ : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ t, 0 ≤ t →
      (1 + |c| * t) * Real.exp (-(a * t)) ≤ C₁ * Real.exp (-(lam * t)) := by
    rcases hcase with ⟨rfl, hle⟩ | hlt
    · refine ⟨1, le_rfl, fun t ht => ?_⟩
      rw [abs_zero, zero_mul, add_zero, one_mul, one_mul]
      exact Real.exp_le_exp.2 (by nlinarith)
    · set b := a - lam with hb
      have hb0 : 0 < b := by rw [hb]; linarith
      refine ⟨1 + |c| / b, by have : 0 ≤ |c| / b := by positivity
                              linarith, fun t ht => ?_⟩
      set E := Real.exp (-(b * t)) with hE
      have hE0 : 0 < E := Real.exp_pos _
      have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have hsplit : Real.exp (-(a * t)) = Real.exp (-(lam * t)) * E := by
        rw [hE, ← Real.exp_add]; congr 1; rw [hb]; ring
      have htE : t * E ≤ 1 / b := by
        have h1 := Real.add_one_le_exp (b * t)
        have h2 : Real.exp (b * t) * E = 1 := by
          rw [hE, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [le_div_iff₀ hb0]
        nlinarith
      rw [hsplit]
      have h3 : |c| * (t * E) ≤ |c| * (1 / b) := mul_le_mul_of_nonneg_left htE (abs_nonneg c)
      have h4 : (1 + |c| * t) * E ≤ 1 + |c| / b := by
        have : |c| * (1 / b) = |c| / b := by ring
        nlinarith
      have h5 := Real.exp_pos (-(lam * t))
      calc (1 + |c| * t) * (Real.exp (-(lam * t)) * E) =
            Real.exp (-(lam * t)) * ((1 + |c| * t) * E) := by ring
        _ ≤ Real.exp (-(lam * t)) * (1 + |c| / b) := mul_le_mul_of_nonneg_left h4 h5.le
        _ = (1 + |c| / b) * Real.exp (-(lam * t)) := by ring
  refine ⟨1 / 12, 12 + C₁, by norm_num, by linarith, fun x hx hx0 => ?_⟩
  set η := ‖x 0 - cycle 0‖ with hη
  have hη0 : 0 ≤ η := norm_nonneg _
  obtain ⟨θ, hθ⟩ := planar_coords hx hx0.le
  obtain ⟨-, -, hb2, hb3⟩ := coord_bounds (x 0)
  refine ⟨θ, fun t ht => ?_⟩
  obtain ⟨hl3, hl2⟩ := linear_coords hx ht
  have hEl : 0 < Real.exp (-(lam * t)) := Real.exp_pos _
  have h2l : Real.exp (-(2 * t)) ≤ Real.exp (-(lam * t)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hal : Real.exp (-(a * t)) ≤ Real.exp (-(lam * t)) := Real.exp_le_exp.2 (by nlinarith)
  have hpl : 12 * η * Real.exp (-(2 * t)) ≤ (12 + C₁) * Real.exp (-(lam * t)) * η := by
    have : 12 * η * Real.exp (-(2 * t)) ≤ 12 * η * Real.exp (-(lam * t)) :=
      mul_le_mul_of_nonneg_left h2l (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hEl.le hη0) (by linarith : (0 : ℝ) ≤ C₁)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · simpa [cycle] using (hθ t ht).1.trans hpl
  · simpa [cycle] using (hθ t ht).2.trans hpl
  · have e : (x t - cycle (t + θ)) 2 = x t 2 := by simp [cycle]
    simp only [Fin.reduceFinMk, e]
    rw [hl2, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |x 0 2 + c * t * x 0 3| ≤ (1 + |c| * t) * η := by
      calc |x 0 2 + c * t * x 0 3| ≤ |x 0 2| + |c| * t * |x 0 3| := by
            refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg ht]
        _ ≤ η + |c| * t * η := add_le_add hb2
            (mul_le_mul_of_nonneg_left hb3 (mul_nonneg (abs_nonneg c) ht))
        _ = (1 + |c| * t) * η := by ring
    calc Real.exp (-(a * t)) * |x 0 2 + c * t * x 0 3|
        ≤ Real.exp (-(a * t)) * ((1 + |c| * t) * η) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (1 + |c| * t) * Real.exp (-(a * t)) * η := by ring
      _ ≤ C₁ * Real.exp (-(lam * t)) * η := mul_le_mul_of_nonneg_right (hlin t ht) hη0
      _ ≤ (12 + C₁) * Real.exp (-(lam * t)) * η := by nlinarith [mul_nonneg hEl.le hη0]
  · have e : (x t - cycle (t + θ)) 3 = x t 3 := by simp [cycle]
    simp only [Fin.reduceFinMk, e]
    rw [hl3, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(a * t)) * |x 0 3| ≤ Real.exp (-(lam * t)) * η :=
          mul_le_mul hal hb3 (abs_nonneg _) hEl.le
      _ ≤ (12 + C₁) * Real.exp (-(lam * t)) * η := by nlinarith [mul_nonneg hEl.le hη0]

/-- **Not the rate `a` at a Jordan block.** For `c ≠ 0` there are no `δ > 0`, `C` with
`dist(x(t), γ(ℝ)) ≤ C e^{−at} ‖x(0) − γ(0)‖` for every solution from the ball
`‖x(0) − γ(0)‖ < δ`: the solutions `(cos t, sin t, ε c t e^{−at}, ε e^{−at})` start at distance
`ε` from `γ(0)` and have `dist(x(t), γ(ℝ)) ≥ ε |c| t e^{−at}`. -/
@[tmio T, powerlib_foundation] theorem not_rate_cycleField {a c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ δ C : ℝ, 0 < δ ∧ ∀ x : ℝ → Fin 4 → ℝ,
      IsIntegralCurveOn x (fun _ => cycleField a c) (Ici 0) → ‖x 0 - cycle 0‖ < δ →
        ∀ t, 0 ≤ t → Metric.infDist (x t) (range cycle) ≤
          C * Real.exp (-(a * t)) * ‖x 0 - cycle 0‖ := by
  rintro ⟨δ, C, hδ, h⟩
  set ε := δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  set xε : ℝ → Fin 4 → ℝ := fun t =>
    ![Real.cos t, Real.sin t, ε * c * t * Real.exp (-(a * t)), ε * Real.exp (-(a * t))] with hxε
  have hEa : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (-(a * t))) (-(a * Real.exp (-(a * t)))) t :=
    fun t => by
      have h1 : HasDerivAt (fun r : ℝ => -(a * r)) (-(a * 1)) t :=
        ((hasDerivAt_id' t).const_mul a).neg
      convert h1.exp using 1; ring
  have hsol : ∀ t, HasDerivAt xε (cycleField a c (xε t)) t := fun t => by
    refine hasDerivAt_pi.2 fun i => ?_
    have h1 := Real.cos_sq_add_sin_sq t
    fin_cases i
    · show HasDerivAt (fun t => Real.cos t) (Real.cos t - Real.sin t -
        Real.cos t * (Real.cos t ^ 2 + Real.sin t ^ 2)) t
      refine (Real.hasDerivAt_cos t).congr_deriv ?_
      linear_combination (Real.cos t) * h1
    · show HasDerivAt (fun t => Real.sin t) (Real.cos t + Real.sin t -
        Real.sin t * (Real.cos t ^ 2 + Real.sin t ^ 2)) t
      refine (Real.hasDerivAt_sin t).congr_deriv ?_
      linear_combination (Real.sin t) * h1
    · show HasDerivAt (fun t => ε * c * t * Real.exp (-(a * t)))
        (-a * (ε * c * t * Real.exp (-(a * t))) + c * (ε * Real.exp (-(a * t)))) t
      have := ((hasDerivAt_id' t).const_mul (ε * c)).fun_mul (hEa t)
      convert this using 1; ring
    · show HasDerivAt (fun t => ε * Real.exp (-(a * t))) (-a * (ε * Real.exp (-(a * t)))) t
      have := (hEa t).const_mul ε
      convert this using 1; ring
  have hx : IsIntegralCurveOn xε (fun _ => cycleField a c) (Ici 0) :=
    fun t _ => (hsol t).hasDerivWithinAt
  have hnorm : ‖xε 0 - cycle 0‖ = ε := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hε0.le).2 fun i => ?_) ?_
    · fin_cases i <;> simp [hxε, cycle, abs_of_pos hε0, hε0.le]
    · have := norm_le_pi_norm (xε 0 - cycle 0) 3
      simpa [hxε, cycle, abs_of_pos hε0] using this
  have hlow : ∀ t, 0 ≤ t → ε * |c| * t * Real.exp (-(a * t)) ≤
      Metric.infDist (xε t) (range cycle) := fun t ht => by
    refine (Metric.le_infDist (range_nonempty cycle)).2 ?_
    rintro _ ⟨σ, rfl⟩
    refine le_trans ?_ (dist_le_pi_dist (xε t) (cycle σ) 2)
    rw [Real.dist_eq]
    simp only [hxε, cycle]
    simp only [Matrix.cons_val, sub_zero]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε0, abs_of_nonneg ht,
      abs_of_pos (Real.exp_pos _)]
  set t₀ := (|C| + 1) / |c| with ht₀
  have hc0 : 0 < |c| := abs_pos.2 hc
  have ht₀0 : 0 ≤ t₀ := by positivity
  have h1 := (hlow t₀ ht₀0).trans (h xε hx (by rw [hnorm]; linarith) t₀ ht₀0)
  rw [hnorm] at h1
  have hct : |c| * t₀ = |C| + 1 := by rw [ht₀]; field_simp
  have hE := Real.exp_pos (-(a * t₀))
  have h2 : (|C| + 1) * (ε * Real.exp (-(a * t₀))) ≤ C * (ε * Real.exp (-(a * t₀))) := by
    rw [← hct]; linarith
  have h3 := le_of_mul_le_mul_right h2 (mul_pos hε0 hE)
  linarith [le_abs_self C]

/-! ## The theorems -/

/-- **The boundary rate is lost at a Jordan block.** For `a ≤ 2` and `c ≠ 0` (the multipliers
`e^{−2πa}` form a Jordan block) the cycle `γ` of `cycleField a c` attracts with asymptotic phase
at every rate `λ < a`, and not at the rate `a`, not even in orbital distance. -/
@[tmio T, powerlib_foundation] theorem jordan_boundaryRate {a c : ℝ} (ha2 : a ≤ 2) (hc : c ≠ 0) :
    (∀ lam < a, ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : ℝ → Fin 4 → ℝ,
      IsIntegralCurveOn x (fun _ => cycleField a c) (Ici 0) → ‖x 0 - cycle 0‖ < δ →
        ∃ θ : ℝ, ∀ t, 0 ≤ t →
          ‖x t - cycle (t + θ)‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - cycle 0‖) ∧
    ¬ ∃ δ C : ℝ, 0 < δ ∧ ∀ x : ℝ → Fin 4 → ℝ,
      IsIntegralCurveOn x (fun _ => cycleField a c) (Ici 0) → ‖x 0 - cycle 0‖ < δ →
        ∀ t, 0 ≤ t → Metric.infDist (x t) (range cycle) ≤
          C * Real.exp (-(a * t)) * ‖x 0 - cycle 0‖ :=
  ⟨fun _ hlam => rate_cycleField ha2 (Or.inr hlam), not_rate_cycleField hc⟩

/-- **The boundary rate is kept at a semisimple pair.** For `a ≤ 2` and `c = 0` (the multipliers
`e^{−2πa}` are semisimple) the cycle `γ` of `cycleField a 0` attracts with asymptotic phase at the
rate `a` itself. -/
@[tmio T, powerlib_foundation] theorem semisimple_boundaryRate {a : ℝ} (ha2 : a ≤ 2) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : ℝ → Fin 4 → ℝ,
      IsIntegralCurveOn x (fun _ => cycleField a 0) (Ici 0) → ‖x 0 - cycle 0‖ < δ →
        ∃ θ : ℝ, ∀ t, 0 ≤ t →
          ‖x t - cycle (t + θ)‖ ≤ C * Real.exp (-(a * t)) * ‖x 0 - cycle 0‖ :=
  rate_cycleField ha2 (Or.inl ⟨rfl, le_rfl⟩)

end powerlib.Periodic.BoundaryRateCycles
