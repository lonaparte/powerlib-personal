import theorem.ParametricResonance.PeriodicAveraging
import theorem.ParametricResonance.ResonantNormalForm
import theorem.ParametricResonance.SwingHarmonics

/-! # The 2:1 criterion as the first-order averaging limit of a two-state Floquet problem

For a two-state variational equation `ẋ = (A₀ + ε Re{A₁ e^{jω t}}) x` whose state matrix has the
synchronizing pair `λ = −σ + jΩ` with `σ = ε s` and `ω/2 − Ω = ε d` (damping and detuning of
order `ε`), the complete periodic system — including every non-resonant term — is Floquet stable
for all small `ε > 0` when the first-order slow flow is exponentially stable, and Floquet unstable
when the slow flow has an exponent with positive real part. This closes, for two states, the
averaging step between the source's 2:1 criterion and the Floquet multipliers.

Scope.
* Two states in the real modal form of the pair: `A₀ = !![−σ, −Ω; Ω, −σ]`, the complex-symmetric
  matrix `Transform.complexSymm (−σ) Ω` of `−σ + jΩ` (every real `2 × 2` matrix with eigenvalues
  `−σ ± jΩ` is similar to it by a constant real matrix, which changes neither the Floquet
  multipliers nor the pump coefficient, `Element.pump_similar`), with eigentriple `r = (1, −j)`,
  `u = (1, j)/2` (`complexSymm_right`, `complexSymm_left`, `left_dotProduct_right`).
* An arbitrary complex modulation matrix `A₁`, real modulation `Re{A₁ e^{jωt}}` (`modReal`, on any
  finite state space; its entries are `NormalForm.pumpRe`), pump frequency `ω > 0`, period
  `T = 2π/ω`; `g = u A₁ r̄` (`Element.pump`, `pump_left_right`), the source's `g_m`.
* The scaling `σ = ε s`, `ω/2 − Ω = ε d` (`full`) is the distinguished limit in which the
  first-order theory is asymptotically exact; statements hold for all sufficiently small `ε > 0`.

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07, "五类构网型变流器参数振荡的
统一元素级比较：A₀、A₁ 与 Γ") §2.1–§2.2 (`J_p = A₀ + ε Re{A₁ e^{jω_p t}}`, `g_m = l_mᴴ A₁ r_m*`,
"一阶平均给出 …，εA_m > 1 时 Floquet 指数进入右半平面"), [8, 9] of that report.

Results.
* `rot_conj` — `R(−φ/2) M R(φ/2)` splits into a commuting part and a reflection part rotated by
  `φ` (`R = Transform.rot`, `J = Transform.J`).
* `stdForm_eq` — in the frame rotating at `ω/2` the system is `ẏ = ε F(t) y` with
  `F(t) = M_slow + cos(ωt) M₁ + sin(ωt) M₂ + cos(2ωt) M₃ + sin(2ωt) M₄`, where
  `M_slow = slowFlowMatrix s d (g/2)`; `integral_stdForm` — `∫₀ᵀ F = T M_slow`.
* `complexSymm_eq_slowFlow`, `full_mul_rot` — `A₀ = (ω/2) J + ε M_slow(s, d, 0)` and
  `A_ε(t) R(ωt/2) = R(ωt/2)((ω/2) J + ε F(t))`.
* `transition_full`, `monodromy_full` — `Φ_x(t, 0) = R(ωt/2) Φ_y(t, 0)`, so `Φ_x(T) = −Φ_y(T)`
  (the frame change `Periodic.transition_frame`).
* `integral_cos_int_mul`, `integral_sin_int_mul` — `∫₀ᵀ cos mωt` is `T` for `m = 0` and `0`
  otherwise, `∫₀ᵀ sin mωt = 0`, for integer `m`; `integral_cos_mul_period`,
  `integral_sin_mul_period` — the natural frequencies `k ≠ 0`.
* `averaging_stable` — `s > 0` and `|g/2|² < s² + d²` give Schur-stable monodromy (all Floquet
  multipliers inside the unit circle) for all small `ε > 0`.
* `averaging_unstable` — `s < 0` or `s² + d² < |g/2|²` give Floquet instability for all small
  `ε > 0`. In the unscaled variables these are the source's `ε|g_m| ≶ 2√(σ_m² + Δ_m²)`.
-/

noncomputable section
namespace powerlib.ParametricResonance.TwoToOne

open Matrix Complex Set Filter Topology ComplexConjugate
open scoped Matrix.Norms.Operator
open Transform (rot J complexSymm)

/-! ## The two-state modal model -/

/-- The real modulation `Re{A₁ e^{jωt}}` on any state space: entries `Re{a_{ij} e^{jωt}}`. -/
def modReal {X : Type*} (A : Matrix X X ℂ) (ω t : ℝ) : Matrix X X ℝ :=
  fun i j => NormalForm.pumpRe (A i j) ω t

/-- The full variational state matrix with `σ = ε s`, `Ω = ω/2 − ε d`: the real modal form
`complexSymm (−σ) Ω` of the pair `−σ ± jΩ` plus the modulation. -/
def full (s d ω : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (ε t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  complexSymm (-(ε * s)) (ω / 2 - ε * d) + ε • modReal A ω t

/-- Right eigenvector `(1, −j)` of `λ = −σ + jΩ`. -/
def right : Fin 2 → ℂ := ![1, -I]

/-- Left eigenvector `(1, j)/2`. -/
def left : Fin 2 → ℂ := ![1 / 2, I / 2]

@[tmio T, powerlib_foundation] theorem complexSymm_right (a b : ℝ) :
    Linear.complexify (complexSymm a b) *ᵥ right = ((a : ℂ) + b * I) • right := by
  funext i; fin_cases i
  · simp [Linear.complexify, complexSymm, right, mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Linear.complexify, complexSymm, right, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (b : ℂ) * I_sq

@[tmio T, powerlib_foundation] theorem complexSymm_left (a b : ℝ) :
    vecMul left (Linear.complexify (complexSymm a b)) = ((a : ℂ) + b * I) • left := by
  funext i; fin_cases i
  · simp [Linear.complexify, complexSymm, left, vecMul, dotProduct, Fin.sum_univ_two]
    ring
  · simp [Linear.complexify, complexSymm, left, vecMul, dotProduct, Fin.sum_univ_two]
    ring_nf; simp [I_sq]; ring

@[tmio T, powerlib_foundation] theorem left_dotProduct_right : left ⬝ᵥ right = 1 := by
  simp [left, right, dotProduct, Fin.sum_univ_two]
  ring_nf; simp [I_sq]; ring

/-- `g = u A₁ r̄ = (a₀₀ − a₁₁ + j(a₀₁ + a₁₀))/2`. -/
@[tmio T, powerlib_foundation] theorem pump_left_right (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Element.pump A left right = (A 0 0 - A 1 1 + I * (A 0 1 + A 1 0)) / 2 := by
  simp [Element.pump, left, right, mulVec, dotProduct, Fin.sum_univ_two]
  ring_nf; simp [I_sq]; ring

/-! ## The rotating frame -/

/-- The reflection `E₁ = diag(1, −1)`. -/
def refl1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The reflection `E₂`. -/
def refl2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- `R(−φ/2) M R(φ/2) = p I + q J + (c_r cos φ + c_i sin φ) E₁ + (c_i cos φ − c_r sin φ) E₂`. -/
@[tmio T, powerlib_foundation] theorem rot_conj (M : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) :
    rot (-(φ / 2)) * M * rot (φ / 2) =
      ((M 0 0 + M 1 1) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ((M 1 0 - M 0 1) / 2) • J +
        ((M 0 0 - M 1 1) / 2 * Real.cos φ + (M 0 1 + M 1 0) / 2 * Real.sin φ) • refl1 +
        ((M 0 1 + M 1 0) / 2 * Real.cos φ - (M 0 0 - M 1 1) / 2 * Real.sin φ) • refl2 := by
  set θ := φ / 2 with hθ
  have hφ : φ = 2 * θ := by rw [hθ]; ring
  have hsc := Real.sin_sq_add_cos_sq θ
  rw [hφ, Real.cos_two_mul, Real.sin_two_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, J, refl1, refl2, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
  · linear_combination (M 1 1) * hsc
  · linear_combination (-(M 1 0)) * hsc
  · linear_combination (-(M 0 1)) * hsc
  · linear_combination (M 0 0) * hsc

/-- The standard-form matrix `F(t) = M_slow(s, d, 0) + R(−ωt/2) Re{A₁ e^{jωt}} R(ωt/2)`. -/
def stdForm (s d ω : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  slowFlowMatrix s d 0 + rot (-(ω * t / 2)) * modReal A ω t * rot (ω * t / 2)

/-- `complexSymm (−εs) (ω/2 − εd) = (ω/2) J + ε M_slow(s, d, 0)`. -/
@[tmio T, powerlib_foundation] theorem complexSymm_eq_slowFlow (s d ω ε : ℝ) :
    complexSymm (-(ε * s)) (ω / 2 - ε * d) = (ω / 2) • J + ε • slowFlowMatrix s d 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [complexSymm, J, slowFlowMatrix] <;> ring

/-- `A_ε(t) R(ωt/2) = R(ωt/2)((ω/2) J + ε F(t))`. -/
@[tmio T, powerlib_foundation] theorem full_mul_rot (s d ω : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ε t : ℝ) :
    full s d ω A ε t * rot (ω * t / 2) =
      rot (ω * t / 2) * ((ω / 2) • J + ε • stdForm s d ω A t) := by
  have hr : rot (ω * t / 2) * rot (-(ω * t / 2)) = 1 := by
    rw [← Transform.rot_add, add_neg_cancel, Transform.rot_zero]
  have hm : modReal A ω t * rot (ω * t / 2) =
      rot (ω * t / 2) * (rot (-(ω * t / 2)) * modReal A ω t * rot (ω * t / 2)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hr, Matrix.one_mul]
  calc full s d ω A ε t * rot (ω * t / 2)
      = complexSymm (-(ε * s)) (ω / 2 - ε * d) * rot (ω * t / 2) +
          ε • (modReal A ω t * rot (ω * t / 2)) := by
        rw [full, Matrix.add_mul, Matrix.smul_mul]
    _ = rot (ω * t / 2) * ((ω / 2) • J + ε • slowFlowMatrix s d 0) +
        ε • (rot (ω * t / 2) * (rot (-(ω * t / 2)) * modReal A ω t * rot (ω * t / 2))) := by
        rw [Transform.rot_eq_complexSymm, Transform.complexSymm_mul_comm,
          ← Transform.rot_eq_complexSymm, complexSymm_eq_slowFlow, hm]
    _ = _ := by
        rw [stdForm]
        simp only [Matrix.mul_add, Matrix.mul_smul, smul_add]
        abel

@[tmio T, powerlib_foundation] theorem continuous_modReal {X : Type*} (A : Matrix X X ℂ)
    (ω : ℝ) : Continuous (modReal A ω) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [modReal, NormalForm.pumpRe]
  fun_prop

@[tmio T, powerlib_foundation] theorem continuous_stdForm (s d ω : ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : Continuous (stdForm s d ω A) := by
  have h1 : Continuous fun t => rot (-(ω * t / 2)) := Transform.continuous_rot.comp (by fun_prop)
  have h2 : Continuous fun t => rot (ω * t / 2) := Transform.continuous_rot.comp (by fun_prop)
  exact continuous_const.add ((h1.mul (continuous_modReal A ω)).mul h2)

@[tmio T, powerlib_foundation] theorem continuous_full (s d ω : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ε : ℝ) : Continuous (full s d ω A ε) :=
  continuous_const.add ((continuous_modReal A ω).const_smul ε)

@[tmio T, powerlib_foundation] theorem periodic_modReal {X : Type*} (A : Matrix X X ℂ) {ω : ℝ}
    (hω : ω ≠ 0) : Function.Periodic (modReal A ω) (2 * Real.pi / ω) := by
  intro t
  have h : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by field_simp
  funext i j
  simp only [modReal, NormalForm.pumpRe, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `R(θ + π) = −R(θ)` (`Transform.rot_add`, `Transform.rot_pi`). -/
@[tmio T, powerlib_foundation] theorem rot_add_pi (θ : ℝ) : rot (θ + Real.pi) = -rot θ := by
  rw [Transform.rot_add, Transform.rot_pi, mul_neg_one]

/-- `R(−(θ + π)) = −R(−θ)` (`rot_add_pi` at `−(θ + π)`). -/
@[tmio T, powerlib_foundation] theorem rot_neg_add_pi (θ : ℝ) : rot (-(θ + Real.pi)) =
    -rot (-θ) := by
  have h := rot_add_pi (-(θ + Real.pi))
  rw [show -(θ + Real.pi) + Real.pi = -θ by ring] at h
  rw [h, neg_neg]

@[tmio T, powerlib_foundation] theorem periodic_stdForm (s d : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : Function.Periodic (stdForm s d ω A) (2 * Real.pi / ω) := by
  intro t
  have h1 : ω * (t + 2 * Real.pi / ω) / 2 = ω * t / 2 + Real.pi := by field_simp
  rw [stdForm, stdForm, h1, rot_neg_add_pi, rot_add_pi, periodic_modReal A hω t]
  simp

@[tmio T, powerlib_foundation] theorem periodic_full (s d : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) :
    Function.Periodic (full s d ω A ε) (2 * Real.pi / ω) := by
  intro t
  simp only [full, periodic_modReal A hω t]

/-- `Φ_x(t, 0) = R(ωt/2) Φ_y(t, 0)` for the standard-form system `ẏ = εF(t)y`. -/
@[tmio T, powerlib_foundation] theorem transition_full (s d : ℝ) {ω : ℝ}
    (A : Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Periodic.transition (full s d ω A ε) t 0 =
      rot (ω * t / 2) * Periodic.transition (fun t => ε • stdForm s d ω A t) t 0 :=
  Periodic.transition_frame (continuous_full s d ω A ε)
    ((continuous_stdForm s d ω A).const_smul ε) ht
    (fun r _ => NormalForm.hasDerivAt_rot ω r) (fun r _ => by
      rw [full_mul_rot, Matrix.mul_add, Matrix.mul_smul]; rfl)
    (by simp)

/-- The monodromy matrices: `Φ_x(T) = −Φ_y(T)`, `T = 2π/ω`. -/
@[tmio T, powerlib_foundation] theorem monodromy_full (s d : ℝ) {ω : ℝ} (hω : 0 < ω)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ) :
    Periodic.monodromy (full s d ω A ε) (2 * Real.pi / ω) 0 =
      -Periodic.monodromy (fun t => ε • stdForm s d ω A t) (2 * Real.pi / ω) 0 := by
  rw [Periodic.monodromy, Periodic.monodromy, zero_add, transition_full s d A ε (by positivity)]
  have h : ω * (2 * Real.pi / ω) / 2 = Real.pi := by field_simp
  rw [h, Transform.rot_pi, neg_one_mul]

/-! ## The average of the standard form -/

/-- The trigonometric decomposition of the standard form. -/
@[tmio T, powerlib_foundation] theorem stdForm_eq (s d ω : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (t : ℝ) :
    stdForm s d ω A t = slowFlowMatrix s d (Element.pump A left right / 2) +
      Real.cos (ω * t) • ((((A 0 0).re + (A 1 1).re) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (((A 1 0).re - (A 0 1).re) / 2) • J) +
      Real.sin (ω * t) • ((-(((A 0 0).im + (A 1 1).im) / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (((A 1 0).im - (A 0 1).im) / 2) • J) +
      Real.cos (2 * (ω * t)) •
        ((((A 0 0).re - (A 1 1).re + (A 0 1).im + (A 1 0).im) / 4) • refl1 +
          (((A 0 1).re + (A 1 0).re - (A 0 0).im + (A 1 1).im) / 4) • refl2) +
      Real.sin (2 * (ω * t)) •
        ((((A 0 1).re + (A 1 0).re - (A 0 0).im + (A 1 1).im) / 4) • refl1 -
          (((A 0 1).im + (A 1 0).im + (A 0 0).re - (A 1 1).re) / 4) • refl2) := by
  set φ := ω * t with hφ
  have hc := Real.cos_sq φ
  have hs : Real.sin φ ^ 2 = 1 / 2 - Real.cos (2 * φ) / 2 := by
    have := Real.sin_sq_add_cos_sq φ; linarith
  have hsc := Real.sin_two_mul φ
  rw [stdForm, show ω * t / 2 = φ / 2 by rw [hφ], rot_conj, pump_left_right]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [modReal, NormalForm.pumpRe, slowFlowMatrix, J, refl1, refl2, ← hφ]
  · linear_combination ((A 0 0).re - (A 1 1).re) / 2 * hc -
      ((A 0 1).im + (A 1 0).im) / 2 * hs -
      (((A 0 1).re + (A 1 0).re) / 2 - ((A 0 0).im - (A 1 1).im) / 2) / 2 * hsc
  · linear_combination ((A 0 1).re + (A 1 0).re) / 2 * hc +
      ((A 0 0).im - (A 1 1).im) / 2 * hs +
      (((A 0 1).im + (A 1 0).im) / 2 + ((A 0 0).re - (A 1 1).re) / 2) / 2 * hsc
  · linear_combination ((A 0 1).re + (A 1 0).re) / 2 * hc +
      ((A 0 0).im - (A 1 1).im) / 2 * hs +
      (((A 0 1).im + (A 1 0).im) / 2 + ((A 0 0).re - (A 1 1).re) / 2) / 2 * hsc
  · linear_combination -((A 0 0).re - (A 1 1).re) / 2 * hc +
      ((A 0 1).im + (A 1 0).im) / 2 * hs +
      (((A 0 1).re + (A 1 0).re) / 2 - ((A 0 0).im - (A 1 1).im) / 2) / 2 * hsc

/-- `∫₀ᵀ cos(mωt) dt` is `T` for `m = 0` and `0` for every other integer `m` (`T = 2π/ω`). -/
@[tmio T, powerlib_foundation] theorem integral_cos_int_mul {ω : ℝ} (hω : 0 < ω) (m : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.cos (m * (ω * t)) =
      if m = 0 then 2 * Real.pi / ω else 0 := by
  split_ifs with hm
  · simp [hm]
  · have hmω : (m : ℝ) * ω ≠ 0 := mul_ne_zero (by exact_mod_cast hm) hω.ne'
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi / ω),
        HasDerivAt (fun t => Real.sin (m * (ω * t)) / (m * ω)) (Real.cos (m * (ω * x))) x := by
      intro x _
      have h1 : HasDerivAt (fun t => (m : ℝ) * (ω * t)) (m * ω) x := by
        simpa using ((hasDerivAt_id x).const_mul ω).const_mul (m : ℝ)
      have h2 := h1.sin.div_const ((m : ℝ) * ω)
      convert h2 using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (by apply Continuous.intervalIntegrable; fun_prop)]
    have : (m : ℝ) * (ω * (2 * Real.pi / ω)) = ((2 * m : ℤ) : ℝ) * Real.pi := by
      push_cast; field_simp
    rw [this, Real.sin_int_mul_pi]
    simp

/-- `∫₀ᵀ sin(mωt) dt = 0` for every integer `m` (`T = 2π/ω`). -/
@[tmio T, powerlib_foundation] theorem integral_sin_int_mul {ω : ℝ} (hω : 0 < ω) (m : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.sin (m * (ω * t)) = 0 := by
  by_cases hm : m = 0
  · simp [hm]
  · have hmω : (m : ℝ) * ω ≠ 0 := mul_ne_zero (by exact_mod_cast hm) hω.ne'
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi / ω),
        HasDerivAt (fun t => -Real.cos (m * (ω * t)) / (m * ω)) (Real.sin (m * (ω * x))) x := by
      intro x _
      have h1 : HasDerivAt (fun t => (m : ℝ) * (ω * t)) (m * ω) x := by
        simpa using ((hasDerivAt_id x).const_mul ω).const_mul (m : ℝ)
      have h2 := h1.cos.neg.div_const ((m : ℝ) * ω)
      convert h2 using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (by apply Continuous.intervalIntegrable; fun_prop)]
    have : (m : ℝ) * (ω * (2 * Real.pi / ω)) = (m : ℝ) * (2 * Real.pi) := by
      field_simp
    rw [this, Real.cos_int_mul_two_pi]
    simp

/-- `∫₀ᵀ cos(kωt) dt = 0` for a natural `k ≠ 0` (`integral_cos_int_mul`). -/
@[tmio T, powerlib_foundation] theorem integral_cos_mul_period {ω : ℝ} (hω : 0 < ω) (k : ℕ)
    (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.cos (k * (ω * t)) = 0 := by
  simpa [hk] using integral_cos_int_mul hω (k : ℤ)

/-- `∫₀ᵀ sin(kωt) dt = 0` for a natural `k` (`integral_sin_int_mul`). -/
@[tmio T, powerlib_foundation] theorem integral_sin_mul_period {ω : ℝ} (hω : 0 < ω) (k : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.sin (k * (ω * t)) = 0 := by
  simpa using integral_sin_int_mul hω (k : ℤ)

/-- `∫₀ᵀ F = T · slowFlowMatrix s d (g/2)`. -/
@[tmio T, powerlib_foundation] theorem integral_stdForm (s d : ℝ) {ω : ℝ} (hω : 0 < ω)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), stdForm s d ω A t =
      (2 * Real.pi / ω) • slowFlowMatrix s d (Element.pump A left right / 2) := by
  have hc1 := integral_cos_mul_period hω 1 one_ne_zero
  have hs1 := integral_sin_mul_period hω 1
  have hc2 := integral_cos_mul_period hω 2 two_ne_zero
  have hs2 := integral_sin_mul_period hω 2
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hc1 hs1 hc2 hs2
  set T := 2 * Real.pi / ω
  set M0 := slowFlowMatrix s d (Element.pump A left right / 2)
  set M1 : Matrix (Fin 2) (Fin 2) ℝ := (((A 0 0).re + (A 1 1).re) / 2) • 1 +
    (((A 1 0).re - (A 0 1).re) / 2) • J
  set M2 : Matrix (Fin 2) (Fin 2) ℝ := (-(((A 0 0).im + (A 1 1).im) / 2)) • 1 -
    (((A 1 0).im - (A 0 1).im) / 2) • J
  set M3 : Matrix (Fin 2) (Fin 2) ℝ :=
    (((A 0 0).re - (A 1 1).re + (A 0 1).im + (A 1 0).im) / 4) • refl1 +
      (((A 0 1).re + (A 1 0).re - (A 0 0).im + (A 1 1).im) / 4) • refl2
  set M4 : Matrix (Fin 2) (Fin 2) ℝ :=
    (((A 0 1).re + (A 1 0).re - (A 0 0).im + (A 1 1).im) / 4) • refl1 -
      (((A 0 1).im + (A 1 0).im + (A 0 0).re - (A 1 1).re) / 4) • refl2
  have hfun : (fun t => stdForm s d ω A t) = fun t => M0 + Real.cos (ω * t) • M1 +
      Real.sin (ω * t) • M2 + Real.cos (2 * (ω * t)) • M3 + Real.sin (2 * (ω * t)) • M4 :=
    funext fun t => stdForm_eq s d ω A t
  rw [hfun, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, hc1, hs1, hc2, hs2]
  simp

/-! ## The averaging theorem -/

@[tmio T, powerlib_foundation] theorem exists_bound_stdForm (s d : ℝ) {ω : ℝ} (hω : 0 < ω)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : ∃ M, 0 ≤ M ∧ ∀ t, ‖stdForm s d ω A t‖ ≤ M := by
  obtain ⟨M, hM⟩ := Periodic.exists_bound_of_periodic (continuous_stdForm s d ω A)
    (periodic_stdForm s d hω.ne' A) (by positivity)
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

/-- First-order averaging, stability: `s > 0` and `|g/2|² < s² + d²` (slow flow exponentially
stable) give Schur-stable monodromy of the complete system for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem averaging_stable {s d ω : ℝ} (hω : 0 < ω)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hs : 0 < s)
    (hg : ‖Element.pump A left right / 2‖ ^ 2 < s ^ 2 + d ^ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      LTI.SchurStable (Periodic.monodromy (full s d ω A ε) (2 * Real.pi / ω) 0) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_stdForm s d hω A
  have h := Averaging.averaging_schurStable (continuous_stdForm s d ω A) hM hM0 (by positivity)
    (integral_stdForm s d hω A) (by rw [trace_slowFlowMatrix]; linarith)
    (by rw [det_slowFlowMatrix]; linarith)
  filter_upwards [h] with ε hε
  rw [monodromy_full s d hω A ε, LTI.schurStable_neg_iff]
  exact hε

/-- First-order averaging, instability: `s < 0` or `s² + d² < |g/2|²` (a slow-flow exponent with
positive real part) give Floquet instability of the complete system for all small `ε > 0`. -/
@[tmio T, powerlib_foundation] theorem averaging_unstable {s d ω : ℝ} (hω : 0 < ω)
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h : s < 0 ∨ s ^ 2 + d ^ 2 < ‖Element.pump A left right / 2‖ ^ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Periodic.FloquetUnstable (full s d ω A ε) (2 * Real.pi / ω) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_stdForm s d hω A
  have hcond : 0 < (slowFlowMatrix s d (Element.pump A left right / 2)).trace ∨
      (slowFlowMatrix s d (Element.pump A left right / 2)).det < 0 := by
    rw [trace_slowFlowMatrix, det_slowFlowMatrix]
    rcases h with h | h
    · left; linarith
    · right; linarith
  have h' := Averaging.averaging_floquetUnstable (continuous_stdForm s d ω A) hM hM0
    (by positivity) (integral_stdForm s d hω A) hcond
  filter_upwards [h'] with ε hε
  obtain ⟨ρ, hρ, hρ1⟩ := hε
  refine ⟨-ρ, ?_, by rwa [norm_neg]⟩
  rw [monodromy_full s d hω A ε, Matrix.map_neg _ (map_neg _), ← spectrum.neg_eq]
  exact Set.neg_mem_neg.2 hρ

end powerlib.ParametricResonance.TwoToOne
