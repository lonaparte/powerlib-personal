import theorem.Periodic.ForcedRegime
import theorem.Periodic.LTI
import theorem.LTI.HarmonicTransfer

/-! # The harmonic transfer function of a linear time-periodic system

A linear time-periodic (LTP) system `ẋ = A(t) x + B u(t)` converts frequencies: an input phasor at
`ω` produces a steady response at every `ω + kΩ`, `Ω = 2π/T`. The steady response is the
exponentially modulated periodic (EMP) solution `x(t) = e^{iωt} p(t)` with `p` `T`-periodic. It is
characterised through the monodromy matrix `M = Φ(T, 0)`: a solution with `x(t + T) = z x(t)` is
exactly one whose initial state solves `(zI − M) x(0) = ∫₀ᵀ Φ(T, s) f(s) ds`; for `z = e^{iωT}`
not a Floquet multiplier it exists, is unique, and
`p(0) = (e^{iωT} I − M)⁻¹ ∫₀ᵀ Φ(T, s) B e^{iωs} ds ū`.
The Fourier coefficients of `p` over one period define the harmonic transfer function `H_k(ω)`
(input phasor at `ω` ↦ state phasor at `ω + kΩ`); for a constant state matrix only `H_0(ω) =
(iωI − A)⁻¹ B` survives.

Scope.
* `ẋ = A(t) x + f(t)` on `ℂ^X` with a real continuous `T`-periodic state matrix `A` (finite `X`,
  sup norm, operator `L∞` norm on matrices) and a continuous complex input `f`; the real system of
  `theorem/Periodic/Transition.lean` (transition `Φ(t, s)`, monodromy `M = Φ(T, 0)`) acts on
  complex vectors through `Linear.complexify`. Floquet multipliers are the roots of
  `det(zI − M) = 0` (`Linear.characteristicMatrix`).
* Global solutions are curves with `∀ t, HasDerivAt x (A t x t + f t) t`, written out in the
  statements; no growth or stability assumption is made (`ρ(M)` is arbitrary): the EMP response is
  the steady state only when the free system is asymptotically stable
  (`Periodic.ForcedRegime.forced_regime`), otherwise it is the particular solution that the
  harmonic-balance and probing methods identify.
* EMP inputs `e^{iωt} b(t)` with `b` continuous and `T`-periodic; the harmonic transfer function
  is defined for constant phasor inputs `e^{iωt} B ū` (`B : Matrix X U ℝ`) and the state as output
  (an output `y = C x` has `C H_k(ω)`). Fourier coefficients are Mathlib's `fourierCoeffOn` over
  `[0, T]` (`p(t) = Σ_k c_k e^{ikΩt}`), componentwise for vectors.
* Generic linear-systems mathematics; no model family.

Source: N. M. Wereley, *Analysis and control of linear periodically time varying systems*, PhD
thesis, MIT (1991) (EMP signals, harmonic transfer function); E. Möllerstedt, *Dynamic analysis of
harmonics in electrical systems*, PhD thesis, Lund (2000) (harmonic transfer functions of power
converters and networks); Yakubovich–Starzhinskii, *Linear Differential Equations with Periodic
Coefficients* (monodromy, multipliers, periodic forced solutions); IEEE PES TR-110 "Forced
Oscillations in Power Systems" (2023) §3.1 and §3.5 (forced response harmonic by harmonic);
ENTSO-E/WindEurope Technical Group on Forced Oscillations Report (2026) (parametric excitation of
converter-dominated systems, frequency coupling and probing tests).

Results.
* `cresponse`, `cforced_eq_cresponse`, `cforced_eq_of_eq`, `reVec_cresponse`, `imVec_cresponse` —
  complex variation of constants for the real periodic system, obtained from the real one
  (`Periodic.ForcedRegime.forced_eq_of_eq`) through real and imaginary parts.
* `twisted_iff`, `exists_twisted_iff` — for `f(t + T) = z f(t)`: a global solution has
  `x(t + T) = z x(t)` iff `(zI − M) x(0) = ∫₀ᵀ Φ(T, s) f(s) ds`; such a solution exists iff the
  forcing vector lies in the range of `zI − M`.
* `twisted_existsUnique`, `eq_twistedResponse` — if `det(zI − M) ≠ 0`, exactly one such solution,
  `twistedResponse`, with `x(0) = (zI − M)⁻¹ ∫₀ᵀ Φ(T, s) f(s) ds` (uniqueness needs no
  periodicity: `characteristicMatrix_mulVec_of_twisted`, from `x(T) = z x(0)` alone);
  `cperiodForcing_ofReal` — for a real input the forcing vector is the real
  `Periodic.periodForcing` of `theorem/Periodic/ForcedRegime.lean`.
* `twisted_not_unique`, `not_exists_twisted`, `free_twisted_unique_iff` — at a multiplier no
  twisted solution is unique (free mode `Φ(t, 0) v`), and none exists when a left eigenvector `w`
  (`wᵀ M = z wᵀ`) has `wᵀ ∫₀ᵀ Φ(T, s) f(s) ds ≠ 0` (resonance).
* `fourierCoeffOn_map_clm`, `fourierCoeffOn_apply`, `fourierCoeffOn_deriv`,
  `fourierCoeffOn_const`, `fourierCoeffOn_sum`, `fourierCoeffOn_add`, `fourierCoeffOn_mulVec`,
  `norm_fourierCoeffOn_le` — vector Fourier coefficients over one period: continuous linear maps
  and evaluation commute with them, derivative rule, constants, linearity, sup bound.
* `emp_existsUnique`, `empProfile_periodic` — the EMP steady state: for `det(e^{iωT} I − M) ≠ 0`,
  exactly one global solution `x = e^{iωt} p`, `p` `T`-periodic, with the closed form of `p(0)`.
* `emp_unique_iff` — every input `e^{iωt} B ū` has exactly one EMP response iff
  `det(e^{iωT} I − M) ≠ 0`.
* `harmonicTransfer`, `fourierCoeffOn_empProfile` — `H_k(ω)` maps the input phasor `ū` to the
  `k`-th coefficient of the profile, i.e. to the response phasor at `ω + kΩ`.
* `empResponse_const`, `harmonicTransfer_const` — for constant `A₀`: `x(t) = e^{iωt} (iωI − A₀)⁻¹ b`
  and `H_k(ω) = 0` for `k ≠ 0`, `H_0(ω) = (iωI − A₀)⁻¹ B` (`LTI.HarmonicTransfer.coeffVec_eq`).

Corrections.
* "The EMP solution exists iff `e^{iωT}` is not an eigenvalue of `M`" is false as an equivalence
  for a given input: at a multiplier an EMP response exists exactly when the forcing vector lies in
  `range(e^{iωT} I − M)` (`exists_twisted_iff`; e.g. `ū = 0`, or a forcing vector annihilated by
  the left eigenvector), but it is then never unique (`twisted_not_unique`). The correct
  equivalence is with unique existence for every input phasor (`emp_unique_iff`), and existence
  fails at a multiplier whenever the resonance condition of `not_exists_twisted` holds.
-/

noncomputable section
namespace powerlib.Periodic.HarmonicTransfer

open Set Matrix Function Complex
open scoped Matrix.Norms.Operator

variable {X : Type*} [Fintype X]

/-! ## Complex solutions of a real periodic system -/

/-- The complex forced response `Φ(t, t₀) x₀ + ∫_{t₀}^{t} Φ(t, τ) f(τ) dτ` of the real system
`ẋ = A(t) x` driven by a complex input `f` (variation of constants with the complexified
transition matrix). -/
def cresponse [DecidableEq X] (A : ℝ → Matrix X X ℝ) (f : ℝ → X → ℂ) (t₀ : ℝ) (x₀ : X → ℂ)
    (t : ℝ) : X → ℂ :=
  Linear.complexify (transition A t t₀) *ᵥ x₀ +
    ∫ τ in t₀..t, Linear.complexify (transition A t τ) *ᵥ f τ

/-- The real part of a complex vector, componentwise. -/
def reVec (v : X → ℂ) : X → ℝ := fun i => (v i).re

/-- The imaginary part of a complex vector, componentwise. -/
def imVec (v : X → ℂ) : X → ℝ := fun i => (v i).im

@[tmio T, powerlib_foundation] theorem reVec_complexify_mulVec (N : Matrix X X ℝ) (v : X → ℂ) :
    reVec (Linear.complexify N *ᵥ v) = N *ᵥ reVec v :=
  Linear.complexify_mulVec_re N v

@[tmio T, powerlib_foundation] theorem imVec_complexify_mulVec (N : Matrix X X ℝ) (v : X → ℂ) :
    imVec (Linear.complexify N *ᵥ v) = N *ᵥ imVec v :=
  Linear.complexify_mulVec_im N v

omit [Fintype X] in
/-- A complex vector is recovered from its real and imaginary parts. -/
@[tmio T, powerlib_foundation] theorem eq_re_add_im (v : X → ℂ) :
    v = fun i => (reVec v i : ℂ) + (imVec v i : ℂ) * I := by
  funext i
  simp [reVec, imVec, Complex.re_add_im]

variable {A : ℝ → Matrix X X ℝ} {T : ℝ}

/-- The real and imaginary parts of a complex solution solve the real equations driven by the
real and imaginary parts of the input. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_reVec {f : ℝ → X → ℂ} {x : ℝ → X → ℂ} {t : ℝ}
    (hx : HasDerivAt x (Linear.complexify (A t) *ᵥ x t + f t) t) :
    HasDerivAt (fun t => reVec (x t)) (A t *ᵥ reVec (x t) + reVec (f t)) t := by
  rw [hasDerivAt_pi] at hx ⊢
  intro i
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hx i)
  have e := congrFun (reVec_complexify_mulVec (A t) (x t)) i
  refine h.congr_deriv ?_
  show ((Linear.complexify (A t) *ᵥ x t) i + f t i).re = (A t *ᵥ reVec (x t)) i + (f t i).re
  rw [Complex.add_re, ← e]
  rfl

@[tmio T, powerlib_foundation] theorem hasDerivAt_imVec {f : ℝ → X → ℂ} {x : ℝ → X → ℂ} {t : ℝ}
    (hx : HasDerivAt x (Linear.complexify (A t) *ᵥ x t + f t) t) :
    HasDerivAt (fun t => imVec (x t)) (A t *ᵥ imVec (x t) + imVec (f t)) t := by
  rw [hasDerivAt_pi] at hx ⊢
  intro i
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hx i)
  have e := congrFun (imVec_complexify_mulVec (A t) (x t)) i
  refine h.congr_deriv ?_
  show ((Linear.complexify (A t) *ᵥ x t) i + f t i).im = (A t *ᵥ imVec (x t)) i + (f t i).im
  rw [Complex.add_im, ← e]
  rfl

variable [DecidableEq X]

/-- Two complex solutions of `ẋ = A(t) x + f(t)` (real continuous `A`, complex continuous `f`)
that agree at one instant agree everywhere. -/
@[tmio T, powerlib_foundation] theorem cforced_eq_of_eq (hA : Continuous A) {f : ℝ → X → ℂ}
    (hf : Continuous f) {x y : ℝ → X → ℂ}
    (hx : ∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + f t) t)
    (hy : ∀ t, HasDerivAt y (Linear.complexify (A t) *ᵥ y t + f t) t) {t₀ : ℝ}
    (h0 : x t₀ = y t₀) : x = y := by
  have hfr : Continuous fun t => reVec (f t) :=
    continuous_pi fun i => Complex.continuous_re.comp ((continuous_apply i).comp hf)
  have hfi : Continuous fun t => imVec (f t) :=
    continuous_pi fun i => Complex.continuous_im.comp ((continuous_apply i).comp hf)
  have hre := forced_eq_of_eq hA hfr (fun t => hasDerivAt_reVec (hx t))
    (fun t => hasDerivAt_reVec (hy t)) (t₀ := t₀) (by rw [h0])
  have him := forced_eq_of_eq hA hfi (fun t => hasDerivAt_imVec (hx t))
    (fun t => hasDerivAt_imVec (hy t)) (t₀ := t₀) (by rw [h0])
  funext t
  rw [eq_re_add_im (x t), eq_re_add_im (y t), congrFun hre t, congrFun him t]

/-- `reVec` as a continuous `ℝ`-linear map. -/
def reVecCLM : (X → ℂ) →L[ℝ] (X → ℝ) :=
  ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)

/-- `imVec` as a continuous `ℝ`-linear map. -/
def imVecCLM : (X → ℂ) →L[ℝ] (X → ℝ) :=
  ContinuousLinearMap.pi fun i => Complex.imCLM.comp (ContinuousLinearMap.proj i)

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem reVecCLM_apply (v : X → ℂ) :
    reVecCLM v = reVec v := rfl

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem imVecCLM_apply (v : X → ℂ) :
    imVecCLM v = imVec v := rfl

/-- The integrand `τ ↦ Φ(t, τ) f(τ)` of the complex variation-of-constants formula is interval
integrable for continuous `A`, `f`. -/
@[tmio T, powerlib_foundation] theorem intervalIntegrable_ctransition (hA : Continuous A)
    {f : ℝ → X → ℂ} (hf : Continuous f) (t₀ t : ℝ) :
    IntervalIntegrable (fun τ => Linear.complexify (transition A t τ) *ᵥ f τ)
      MeasureTheory.volume t₀ t := by
  have h1 := (continuous_transition_right hA t).continuousOn (s := uIcc t₀ t)
  refine ContinuousOn.intervalIntegrable ?_
  rw [continuousOn_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct, Linear.complexify, Matrix.map_apply]
  refine continuousOn_finsetSum _ fun j _ => ContinuousOn.mul ?_
    ((continuous_apply j).comp hf).continuousOn
  exact (continuous_algebraMap ℝ ℂ).comp_continuousOn
    ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn h1))

/-- The real part of the complex response is the real forced response of the real part. -/
@[tmio T, powerlib_foundation] theorem reVec_cresponse (hA : Continuous A) {f : ℝ → X → ℂ}
    (hf : Continuous f) (t₀ : ℝ) (x₀ : X → ℂ) (t : ℝ) :
    reVec (cresponse A f t₀ x₀ t) = LinearSystems.forcedResponse A (fun _ => 1)
      (fun τ => reVec (f τ)) t₀ (reVec x₀) t := by
  rw [cresponse, ← reVecCLM_apply, map_add, reVecCLM_apply, reVec_complexify_mulVec,
    ← (reVecCLM (X := X)).intervalIntegral_comp_comm (intervalIntegrable_ctransition hA hf t₀ t)]
  simp only [reVecCLM_apply, reVec_complexify_mulVec, LinearSystems.forcedResponse,
    Matrix.one_mulVec]

@[tmio T, powerlib_foundation] theorem imVec_cresponse (hA : Continuous A) {f : ℝ → X → ℂ}
    (hf : Continuous f) (t₀ : ℝ) (x₀ : X → ℂ) (t : ℝ) :
    imVec (cresponse A f t₀ x₀ t) = LinearSystems.forcedResponse A (fun _ => 1)
      (fun τ => imVec (f τ)) t₀ (imVec x₀) t := by
  rw [cresponse, ← imVecCLM_apply, map_add, imVecCLM_apply, imVec_complexify_mulVec,
    ← (imVecCLM (X := X)).intervalIntegral_comp_comm (intervalIntegrable_ctransition hA hf t₀ t)]
  simp only [imVecCLM_apply, imVec_complexify_mulVec, LinearSystems.forcedResponse,
    Matrix.one_mulVec]

/-- The complex response is a global solution of `ẋ = A(t) x + f(t)`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_cresponse (hA : Continuous A)
    {f : ℝ → X → ℂ} (hf : Continuous f) (t₀ : ℝ) (x₀ : X → ℂ) (t : ℝ) :
    HasDerivAt (cresponse A f t₀ x₀)
      (Linear.complexify (A t) *ᵥ cresponse A f t₀ x₀ t + f t) t := by
  have hfr : Continuous fun t => reVec (f t) :=
    continuous_pi fun i => Complex.continuous_re.comp ((continuous_apply i).comp hf)
  have hfi : Continuous fun t => imVec (f t) :=
    continuous_pi fun i => Complex.continuous_im.comp ((continuous_apply i).comp hf)
  have hr := hasDerivAt_forcedResponse hA hfr t₀ (reVec x₀) t
  have hi := hasDerivAt_forcedResponse hA hfi t₀ (imVec x₀) t
  have heq : cresponse A f t₀ x₀ = fun s i =>
      (LinearSystems.forcedResponse A (fun _ => 1) (fun τ => reVec (f τ)) t₀ (reVec x₀) s i : ℂ) +
      (LinearSystems.forcedResponse A (fun _ => 1) (fun τ => imVec (f τ)) t₀ (imVec x₀) s i : ℂ) *
        I := by
    funext s i
    rw [← reVec_cresponse hA hf, ← imVec_cresponse hA hf]
    exact congrFun (eq_re_add_im _) i
  have e1 : reVec (Linear.complexify (A t) *ᵥ cresponse A f t₀ x₀ t + f t) =
      A t *ᵥ LinearSystems.forcedResponse A (fun _ => 1) (fun τ => reVec (f τ)) t₀ (reVec x₀) t +
        reVec (f t) := by
    rw [← reVecCLM_apply, map_add, reVecCLM_apply, reVecCLM_apply, reVec_complexify_mulVec,
      reVec_cresponse hA hf]
  have e2 : imVec (Linear.complexify (A t) *ᵥ cresponse A f t₀ x₀ t + f t) =
      A t *ᵥ LinearSystems.forcedResponse A (fun _ => 1) (fun τ => imVec (f τ)) t₀ (imVec x₀) t +
        imVec (f t) := by
    rw [← imVecCLM_apply, map_add, imVecCLM_apply, imVecCLM_apply, imVec_complexify_mulVec,
      imVec_cresponse hA hf]
  rw [hasDerivAt_pi]
  intro i
  have hri := (hasDerivAt_pi.mp hr i).ofReal_comp
  have hii := ((hasDerivAt_pi.mp hi i).ofReal_comp).mul_const I
  have hfun : (fun s => cresponse A f t₀ x₀ s i) = fun s =>
      (LinearSystems.forcedResponse A (fun _ => 1) (fun τ => reVec (f τ)) t₀ (reVec x₀) s i : ℂ) +
      (LinearSystems.forcedResponse A (fun _ => 1) (fun τ => imVec (f τ)) t₀ (imVec x₀) s i : ℂ) *
        I := funext fun s => congrFun (congrFun heq s) i
  rw [hfun]
  refine (hri.add hii).congr_deriv ?_
  rw [eq_re_add_im (Linear.complexify (A t) *ᵥ cresponse A f t₀ x₀ t + f t), e1, e2]

@[tmio T, powerlib_foundation] theorem cresponse_self (A : ℝ → Matrix X X ℝ) (f : ℝ → X → ℂ)
    (t₀ : ℝ) (x₀ : X → ℂ) : cresponse A f t₀ x₀ t₀ = x₀ := by
  simp [cresponse, LinearSystems.stateTransitionMatrix_self, Linear.complexify]

/-- **Variation of constants with a complex input.** Every global complex solution of
`ẋ = A(t) x + f(t)` is `x(t) = Φ(t, t₀) x(t₀) + ∫_{t₀}^{t} Φ(t, τ) f(τ) dτ`. -/
@[tmio T, powerlib_foundation] theorem cforced_eq_cresponse (hA : Continuous A)
    {f : ℝ → X → ℂ} (hf : Continuous f) {x : ℝ → X → ℂ}
    (hx : ∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + f t) t) (t₀ : ℝ) :
    x = cresponse A f t₀ (x t₀) :=
  cforced_eq_of_eq hA hf hx (hasDerivAt_cresponse hA hf t₀ (x t₀)) (t₀ := t₀)
    (cresponse_self A f t₀ (x t₀)).symm

/-! ## Twisted-periodic (Floquet-type) responses -/

/-- The one-period forcing vector `g = ∫₀ᵀ Φ(T, s) f(s) ds` of a complex input. -/
def cperiodForcing (A : ℝ → Matrix X X ℝ) (f : ℝ → X → ℂ) (T : ℝ) : X → ℂ :=
  ∫ s in (0 : ℝ)..T, Linear.complexify (transition A T s) *ᵥ f s

/-- The response through `x(0) = (zI − M)⁻¹ g`, `M = Φ(T, 0)`, `g = ∫₀ᵀ Φ(T, s) f(s) ds`. -/
def twistedResponse (A : ℝ → Matrix X X ℝ) (f : ℝ → X → ℂ) (T : ℝ) (z : ℂ) : ℝ → X → ℂ :=
  cresponse A f 0
    ((Linear.characteristicMatrix (monodromy A T 0) z)⁻¹ *ᵥ cperiodForcing A f T)

@[tmio T, powerlib_foundation] private theorem cresponse_period (A : ℝ → Matrix X X ℝ)
    (f : ℝ → X → ℂ) (T : ℝ) (x₀ : X → ℂ) :
    cresponse A f 0 x₀ T = Linear.complexify (monodromy A T 0) *ᵥ x₀ + cperiodForcing A f T := by
  rw [cresponse, cperiodForcing, monodromy, zero_add]

/-- **The initial state of a twisted solution.** A global solution of `ẋ = A(t) x + f(t)` with
`x(T) = z x(0)` has `(zI − M) x(0) = ∫₀ᵀ Φ(T, s) f(s) ds`, `M = Φ(T, 0)` (no periodicity of `A`
or `f` is used). -/
@[tmio T, powerlib_foundation] theorem characteristicMatrix_mulVec_of_twisted (hA : Continuous A)
    {f : ℝ → X → ℂ} (hf : Continuous f) {z : ℂ} {x : ℝ → X → ℂ}
    (hx : ∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + f t) t) (hxz : x T = z • x 0) :
    Linear.characteristicMatrix (monodromy A T 0) z *ᵥ x 0 = cperiodForcing A f T := by
  have hxT : x T = Linear.complexify (monodromy A T 0) *ᵥ x 0 + cperiodForcing A f T := by
    rw [← cresponse_period]
    exact congrFun (cforced_eq_cresponse hA hf hx 0) T
  rw [hxT] at hxz
  rw [Linear.characteristicMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← hxz]
  abel

/-- The complex forcing vector of a real input is the complexified real one:
`∫₀ᵀ Φ(T, s) f̂(s) ds = (Periodic.periodForcing A f T)^`, `f̂ = ofReal ∘ f` (the bridge to the
real Floquet–Green response of `theorem/Periodic/ForcedRegime.lean`). -/
@[tmio T, powerlib_foundation] theorem cperiodForcing_ofReal (hA : Continuous A) {f : ℝ → X → ℝ}
    (hf : Continuous f) (T : ℝ) :
    cperiodForcing A (fun t => Complex.ofReal ∘ f t) T = Complex.ofReal ∘ periodForcing A f T := by
  have hint : IntervalIntegrable (fun s => transition A T s *ᵥ f s) MeasureTheory.volume 0 T :=
    ((continuous_transition_right hA T).matrix_mulVec hf).intervalIntegrable 0 T
  set L : (X → ℝ) →L[ℝ] (X → ℂ) :=
    ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i) with hL
  have hLa : ∀ v, L v = Complex.ofReal ∘ v := fun v => rfl
  rw [cperiodForcing, periodForcing, ← hLa, ← L.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ => ?_
  funext i
  simp only [hLa, Function.comp_apply, Matrix.mulVec, dotProduct, Linear.complexify,
    Matrix.map_apply, Complex.coe_algebraMap, Complex.ofReal_sum, Complex.ofReal_mul]

/-- **The twisted-periodic condition.** Let the input satisfy `f(t + T) = z f(t)`. A global
solution of `ẋ = A(t) x + f(t)` satisfies `x(t + T) = z x(t)` for every `t` iff its initial
state solves `(zI − M) x(0) = ∫₀ᵀ Φ(T, s) f(s) ds`, `M = Φ(T, 0)`. -/
@[tmio T, powerlib_foundation] theorem twisted_iff (hA : Continuous A) (hP : Periodic A T)
    {f : ℝ → X → ℂ} (hf : Continuous f) {z : ℂ} (hfz : ∀ t, f (t + T) = z • f t)
    {x : ℝ → X → ℂ} (hx : ∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + f t) t) :
    (∀ t, x (t + T) = z • x t) ↔
      Linear.characteristicMatrix (monodromy A T 0) z *ᵥ x 0 = cperiodForcing A f T := by
  have hxT : x T = Linear.complexify (monodromy A T 0) *ᵥ x 0 + cperiodForcing A f T := by
    rw [← cresponse_period]
    exact congrFun (cforced_eq_cresponse hA hf hx 0) T
  constructor
  · intro h
    exact characteristicMatrix_mulVec_of_twisted hA hf hx (by simpa using h 0)
  · intro h
    have hzf : Continuous fun t => z • f t := hf.const_smul z
    have hy : ∀ t, HasDerivAt (fun t => x (t + T))
        (Linear.complexify (A t) *ᵥ x (t + T) + z • f t) t := by
      intro t
      have h1 := (hx (t + T)).comp_add_const t T
      rw [hP t, hfz t] at h1
      exact h1
    have hw : ∀ t, HasDerivAt (fun t => z • x t)
        (Linear.complexify (A t) *ᵥ (z • x t) + z • f t) t := by
      intro t
      refine ((hx t).const_smul z).congr_deriv ?_
      rw [smul_add, Matrix.mulVec_smul]
    have h0 : x (0 + T) = z • x 0 := by
      rw [zero_add, hxT]
      rw [Linear.characteristicMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        at h
      rw [← h]
      abel
    have := cforced_eq_of_eq hA hzf hy hw (t₀ := 0) h0
    exact fun t => congrFun this t

/-- A twisted-periodic solution exists iff the forcing vector lies in the range of `zI − M`. -/
@[tmio T, powerlib_foundation] theorem exists_twisted_iff (hA : Continuous A) (hP : Periodic A T)
    {f : ℝ → X → ℂ} (hf : Continuous f) {z : ℂ} (hfz : ∀ t, f (t + T) = z • f t) :
    (∃ x : ℝ → X → ℂ, (∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + f t) t) ∧
        ∀ t, x (t + T) = z • x t) ↔
      ∃ x₀ : X → ℂ, Linear.characteristicMatrix (monodromy A T 0) z *ᵥ x₀ =
        cperiodForcing A f T := by
  constructor
  · rintro ⟨x, hx, htw⟩
    exact ⟨x 0, (twisted_iff hA hP hf hfz hx).mp htw⟩
  · rintro ⟨x₀, h⟩
    refine ⟨cresponse A f 0 x₀, hasDerivAt_cresponse hA hf 0 x₀, ?_⟩
    rw [twisted_iff hA hP hf hfz (hasDerivAt_cresponse hA hf 0 x₀), cresponse_self]
    exact h

@[tmio T, powerlib_foundation] theorem twistedResponse_zero (A : ℝ → Matrix X X ℝ)
    (f : ℝ → X → ℂ) (T : ℝ) (z : ℂ) :
    twistedResponse A f T z 0 =
      (Linear.characteristicMatrix (monodromy A T 0) z)⁻¹ *ᵥ cperiodForcing A f T :=
  cresponse_self _ _ _ _

@[tmio T, powerlib_foundation] theorem hasDerivAt_twistedResponse (hA : Continuous A)
    {f : ℝ → X → ℂ} (hf : Continuous f) (T : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (twistedResponse A f T z)
      (Linear.complexify (A t) *ᵥ twistedResponse A f T z t + f t) t :=
  hasDerivAt_cresponse hA hf 0 _ t

/-- If `z` is not a Floquet multiplier, `twistedResponse` satisfies `x(t + T) = z x(t)`. -/
@[tmio T, powerlib_foundation] theorem twistedResponse_add_period (hA : Continuous A)
    (hP : Periodic A T) {f : ℝ → X → ℂ} (hf : Continuous f) {z : ℂ}
    (hfz : ∀ t, f (t + T) = z • f t)
    (hdet : (Linear.characteristicMatrix (monodromy A T 0) z).det ≠ 0) (t : ℝ) :
    twistedResponse A f T z (t + T) = z • twistedResponse A f T z t := by
  refine (twisted_iff hA hP hf hfz (hasDerivAt_twistedResponse hA hf T z)).mpr ?_ t
  rw [twistedResponse_zero, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-- If `z` is not a Floquet multiplier, every twisted-periodic global solution is
`twistedResponse` (no periodicity of `A` or `f` is used). -/
@[tmio T, powerlib_foundation] theorem eq_twistedResponse (hA : Continuous A)
    {f : ℝ → X → ℂ} (hf : Continuous f) {z : ℂ}
    (hdet : (Linear.characteristicMatrix (monodromy A T 0) z).det ≠ 0) {x : ℝ → X → ℂ}
    (hx : ∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + f t) t)
    (htw : ∀ t, x (t + T) = z • x t) : x = twistedResponse A f T z := by
  have h := characteristicMatrix_mulVec_of_twisted hA hf hx (by simpa using htw 0)
  refine cforced_eq_of_eq hA hf hx (hasDerivAt_twistedResponse hA hf T z) (t₀ := 0) ?_
  rw [twistedResponse_zero, ← h, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-- **Existence and uniqueness of the twisted-periodic response.** If the input satisfies
`f(t + T) = z f(t)` and `z` is not a Floquet multiplier (`det(zI − M) ≠ 0`), there is exactly one
global solution with `x(t + T) = z x(t)` for all `t`, and
`x(0) = (zI − M)⁻¹ ∫₀ᵀ Φ(T, s) f(s) ds`. -/
@[tmio T, powerlib_foundation] theorem twisted_existsUnique (hA : Continuous A)
    (hP : Periodic A T) {f : ℝ → X → ℂ} (hf : Continuous f) {z : ℂ}
    (hfz : ∀ t, f (t + T) = z • f t)
    (hdet : (Linear.characteristicMatrix (monodromy A T 0) z).det ≠ 0) :
    ∃! x : ℝ → X → ℂ, ((∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + f t) t) ∧
        ∀ t, x (t + T) = z • x t) ∧
      x 0 = (Linear.characteristicMatrix (monodromy A T 0) z)⁻¹ *ᵥ cperiodForcing A f T :=
  ⟨twistedResponse A f T z, ⟨⟨hasDerivAt_twistedResponse hA hf T z,
      twistedResponse_add_period hA hP hf hfz hdet⟩, twistedResponse_zero A f T z⟩,
    fun _ hy => eq_twistedResponse hA hf hdet hy.1.1 hy.1.2⟩

@[tmio T, powerlib_foundation] private theorem cperiodForcing_zero (A : ℝ → Matrix X X ℝ)
    (T : ℝ) : cperiodForcing A (fun _ => 0) T = 0 := by
  simp [cperiodForcing]

/-- The free twisted mode: for `(zI − M) v = 0`, `t ↦ Φ(t, 0) v` satisfies `x(t + T) = z x(t)`. -/
@[tmio T, powerlib_foundation] theorem free_twisted (hA : Continuous A) (hP : Periodic A T)
    {z : ℂ} {v : X → ℂ} (hv : Linear.characteristicMatrix (monodromy A T 0) z *ᵥ v = 0) (t : ℝ) :
    cresponse A (fun _ => 0) 0 v (t + T) = z • cresponse A (fun _ => 0) 0 v t := by
  have hz : ∀ t : ℝ, (fun _ : ℝ => (0 : X → ℂ)) (t + T) = z • (fun _ : ℝ => (0 : X → ℂ)) t :=
    fun _ => by simp
  refine (twisted_iff hA hP continuous_const hz
    (hasDerivAt_cresponse hA continuous_const 0 v)).mpr ?_ t
  rw [cresponse_self, hv, cperiodForcing_zero]

/-- **Non-uniqueness at a multiplier.** If `z` is a Floquet multiplier, every twisted-periodic
solution has a distinct twin (add the free mode `Φ(t, 0) v`, `(zI − M) v = 0`, `v ≠ 0`). -/
@[tmio T, powerlib_foundation] theorem twisted_not_unique (hA : Continuous A) (hP : Periodic A T)
    {f : ℝ → X → ℂ} {z : ℂ}
    (hdet : (Linear.characteristicMatrix (monodromy A T 0) z).det = 0) {x : ℝ → X → ℂ}
    (hx : ∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + f t) t)
    (htw : ∀ t, x (t + T) = z • x t) :
    ∃ y : ℝ → X → ℂ, (∀ t, HasDerivAt y (Linear.complexify (A t) *ᵥ y t + f t) t) ∧
      (∀ t, y (t + T) = z • y t) ∧ y ≠ x := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨fun t => x t + cresponse A (fun _ => 0) 0 v t, fun t => ?_, fun t => ?_,
    fun h => hv0 ?_⟩
  · refine ((hx t).add (hasDerivAt_cresponse hA continuous_const 0 v t)).congr_deriv ?_
    rw [Matrix.mulVec_add, add_zero]
    abel
  · show x (t + T) + cresponse A (fun _ => 0) 0 v (t + T) =
      z • (x t + cresponse A (fun _ => 0) 0 v t)
    rw [htw t, free_twisted hA hP hv t, smul_add]
  · have h0 := congrFun h 0
    simp only [cresponse_self] at h0
    simpa using h0

/-- **Resonance.** If a left null vector `w` of `zI − M` (`wᵀ M = z wᵀ`) pairs nontrivially with
the forcing vector, `wᵀ ∫₀ᵀ Φ(T, s) f(s) ds ≠ 0`, no twisted-periodic solution exists. -/
@[tmio T, powerlib_foundation] theorem not_exists_twisted (hA : Continuous A) (hP : Periodic A T)
    {f : ℝ → X → ℂ} (hf : Continuous f) {z : ℂ} (hfz : ∀ t, f (t + T) = z • f t) {w : X → ℂ}
    (hw : w ᵥ* Linear.characteristicMatrix (monodromy A T 0) z = 0)
    (hwg : w ⬝ᵥ cperiodForcing A f T ≠ 0) :
    ¬ ∃ x : ℝ → X → ℂ, (∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + f t) t) ∧
        ∀ t, x (t + T) = z • x t := by
  rw [exists_twisted_iff hA hP hf hfz]
  rintro ⟨x₀, h⟩
  apply hwg
  rw [← h, Matrix.dotProduct_mulVec, hw, zero_dotProduct]

/-- Uniqueness of the free twisted-periodic solution `x = 0` holds iff `z` is not a Floquet
multiplier. -/
@[tmio T, powerlib_foundation] theorem free_twisted_unique_iff (hA : Continuous A)
    (hP : Periodic A T) {z : ℂ} :
    (∀ x : ℝ → X → ℂ, (∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t) t) →
        (∀ t, x (t + T) = z • x t) → x = fun _ => 0) ↔
      (Linear.characteristicMatrix (monodromy A T 0) z).det ≠ 0 := by
  have hz : ∀ t : ℝ, (fun _ : ℝ => (0 : X → ℂ)) (t + T) = z • (fun _ : ℝ => (0 : X → ℂ)) t :=
    fun _ => by simp
  have hd0 : ∀ t, HasDerivAt (fun _ : ℝ => (0 : X → ℂ))
      (Linear.complexify (A t) *ᵥ (fun _ : ℝ => (0 : X → ℂ)) t + (fun _ : ℝ => (0 : X → ℂ)) t) t :=
    fun t => by simpa using hasDerivAt_const t (0 : X → ℂ)
  constructor
  · intro h hdet
    obtain ⟨y, hy, htw, hne⟩ := twisted_not_unique hA hP hdet hd0 hz
    exact hne (h y (fun t => by simpa using hy t) htw)
  · intro hdet x hx htw
    have hx' : ∀ t, HasDerivAt x
        (Linear.complexify (A t) *ᵥ x t + (fun _ : ℝ => (0 : X → ℂ)) t) t :=
      fun t => by simpa using hx t
    rw [eq_twistedResponse hA continuous_const hdet hx' htw,
      ← eq_twistedResponse hA continuous_const hdet hd0 hz]

/-! ## Fourier coefficients of vector signals over one period -/

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem continuous_fourier_coe (T : ℝ) (k : ℤ) :
    Continuous fun x : ℝ => fourier k (x : AddCircle T) :=
  (fourier k).continuous.comp (AddCircle.continuous_mk' T)

omit [Fintype X] [DecidableEq X] in
/-- **Continuous linear maps commute with the Fourier coefficient over `[0, T]`:**
`c_k(t ↦ L p(t)) = L c_k(p)` for a continuous signal `p`. -/
@[tmio T, powerlib_foundation] theorem fourierCoeffOn_map_clm (hT : 0 < T) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (L : E →L[ℂ] F) {p : ℝ → E} (hp : Continuous p)
    (k : ℤ) : fourierCoeffOn hT (fun t => L (p t)) k = L (fourierCoeffOn hT p k) := by
  have hint : IntervalIntegrable (fun x : ℝ => fourier (-k) (x : AddCircle (T - 0)) • p x)
      MeasureTheory.volume 0 T :=
    ((continuous_fourier_coe _ _).smul hp).intervalIntegrable 0 T
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, L.map_smul_of_tower,
    ← L.intervalIntegral_comp_comm hint]
  congr 2
  funext x
  rw [L.map_smul]

omit [DecidableEq X] in
/-- Evaluation commutes with the Fourier coefficient over `[0, T]` of a continuous vector
signal. -/
@[tmio T, powerlib_foundation] theorem fourierCoeffOn_apply (hT : 0 < T) {p : ℝ → X → ℂ}
    (hp : Continuous p) (k : ℤ) (i : X) :
    fourierCoeffOn hT p k i = fourierCoeffOn hT (fun t => p t i) k :=
  (fourierCoeffOn_map_clm hT (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : X => ℂ) i) hp
    k).symm

omit [DecidableEq X] in
/-- **Periodic integration by parts.** For a `C¹` signal with `p(T) = p(0)`:
`c_k(ṗ) = (2πik/T) c_k(p)` over `[0, T]`. -/
@[tmio T, powerlib_foundation] theorem fourierCoeffOn_deriv (hT : 0 < T) {p p' : ℝ → X → ℂ}
    (hp : ∀ t, HasDerivAt p (p' t) t) (hp' : Continuous p') (hper : p T = p 0) (k : ℤ) :
    fourierCoeffOn hT p' k = (2 * Real.pi * k / T * I : ℂ) • fourierCoeffOn hT p k := by
  have hpc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  funext i
  rw [fourierCoeffOn_apply hT hp' k i, Pi.smul_apply, fourierCoeffOn_apply hT hpc k i,
    smul_eq_mul, LTI.HarmonicTransfer.fourierCoeffOn_deriv_eq hT
      (fun t => hasDerivAt_pi.mp (hp t) i) ((continuous_apply i).comp hp') (congrFun hper i) k,
    SpecialFunctions.PeriodicWaves.kernelExp]
  ring

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem fourierCoeffOn_zero_fun (hT : 0 < T) (k : ℤ) :
    fourierCoeffOn hT (fun _ : ℝ => (0 : X → ℂ)) k = 0 := by
  rw [fourierCoeffOn_eq_integral]
  simp

omit [DecidableEq X] in
/-- The Fourier coefficients of a constant: `c_0 = v`, `c_k = 0` for `k ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem fourierCoeffOn_const (hT : 0 < T) (v : X → ℂ) (k : ℤ) :
    fourierCoeffOn hT (fun _ => v) k = if k = 0 then v else 0 := by
  split_ifs with hk
  · subst hk
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, intervalIntegral.integral_const, sub_zero]
    rw [smul_smul, one_div, inv_mul_cancel₀ hT.ne', one_smul]
  · have h := fourierCoeffOn_deriv hT (p := fun _ => v) (p' := fun _ => 0)
      (fun t => hasDerivAt_const t v) continuous_const rfl k
    rw [fourierCoeffOn_zero_fun] at h
    have hne : (2 * Real.pi * k / T * I : ℂ) ≠ 0 := by
      have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      simp [hT0, hpi, hk', Complex.I_ne_zero]
    exact (smul_eq_zero.mp h.symm).resolve_left hne

omit [DecidableEq X] in
/-- Linearity of the Fourier coefficients on continuous signals. -/
@[tmio T, powerlib_foundation] theorem fourierCoeffOn_sum (hT : 0 < T) {ι : Type*}
    (s : Finset ι) (a : ι → ℂ) {p : ι → ℝ → X → ℂ} (hp : ∀ j, Continuous (p j)) (k : ℤ) :
    fourierCoeffOn hT (fun t => ∑ j ∈ s, a j • p j t) k =
      ∑ j ∈ s, a j • fourierCoeffOn hT (p j) k := by
  simp only [fourierCoeffOn_eq_integral]
  have hint : ∀ j ∈ s, IntervalIntegrable
      (fun x : ℝ => a j • (fourier (-k) (x : AddCircle (T - 0)) • p j x)) MeasureTheory.volume
        0 T := fun j _ =>
    (((continuous_fourier_coe _ _).smul (hp j)).const_smul (a j)).intervalIntegrable 0 T
  simp_rw [Finset.smul_sum, smul_comm (fourier (-k) _) (a _)]
  rw [intervalIntegral.integral_finsetSum hint, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_smul, smul_comm]

omit [DecidableEq X] in
/-- Additivity of the Fourier coefficients on continuous signals. -/
@[tmio T, powerlib_foundation] theorem fourierCoeffOn_add (hT : 0 < T) {p q : ℝ → X → ℂ}
    (hp : Continuous p) (hq : Continuous q) (k : ℤ) :
    fourierCoeffOn hT (fun t => p t + q t) k = fourierCoeffOn hT p k + fourierCoeffOn hT q k := by
  have hf : Continuous fun x : ℝ => (fourier (-k) (x : AddCircle (T - 0)) : ℂ) :=
    (fourier (-k)).continuous.comp (AddCircle.continuous_mk' _)
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral,
    ← smul_add]
  congr 1
  simp only [smul_add]
  exact intervalIntegral.integral_add ((hf.smul hp).intervalIntegrable 0 T)
    ((hf.smul hq).intervalIntegrable 0 T)

omit [DecidableEq X] in
/-- A complex matrix commutes with the Fourier coefficients of a continuous signal. -/
@[tmio T, powerlib_foundation] theorem fourierCoeffOn_mulVec (hT : 0 < T) {Y : Type*}
    [Fintype Y] (N : Matrix Y X ℂ) {p : ℝ → X → ℂ} (hp : Continuous p) (k : ℤ) :
    fourierCoeffOn hT (fun t => N *ᵥ p t) k = N *ᵥ fourierCoeffOn hT p k :=
  fourierCoeffOn_map_clm hT (LinearMap.toContinuousLinearMap (Matrix.mulVecLin N)) hp k

omit [DecidableEq X] in
/-- `‖c_k(p)‖ ≤ C` when `‖p(t)‖ ≤ C` on `[0, T]`. -/
@[tmio T, powerlib_foundation] theorem norm_fourierCoeffOn_le (hT : 0 < T) {p : ℝ → X → ℂ}
    {C : ℝ} (hC : ∀ t ∈ Icc 0 T, ‖p t‖ ≤ C) (k : ℤ) : ‖fourierCoeffOn hT p k‖ ≤ C := by
  rw [fourierCoeffOn_eq_integral, norm_smul]
  have hb : ∀ x ∈ uIoc 0 T, ‖fourier (-k) (x : AddCircle (T - 0)) • p x‖ ≤ C := by
    intro x hx
    rw [uIoc_of_le hT.le] at hx
    have h1 : ‖fourier (-k) (x : AddCircle (T - 0))‖ = 1 := Circle.norm_coe _
    rw [norm_smul, h1, one_mul]
    exact hC x ⟨hx.1.le, hx.2⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  calc _ ≤ ‖(1 / (T - 0) : ℝ)‖ * (C * |T - 0|) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = C := by
      rw [sub_zero, abs_of_pos hT, Real.norm_of_nonneg (by positivity)]
      field_simp

/-! ## Exponentially modulated periodic (EMP) responses -/

/-- The exponentially modulated input `e^{iωt} b(t)`. -/
def empInput (ω : ℝ) (b : ℝ → X → ℂ) (t : ℝ) : X → ℂ := cexp (↑(ω * t) * I) • b t

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem empInput_add_period {b : ℝ → X → ℂ} (hb : Periodic b T)
    (ω t : ℝ) : empInput ω b (t + T) = cexp (↑(ω * T) * I) • empInput ω b t := by
  simp only [empInput, hb t, smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem continuous_empInput {b : ℝ → X → ℂ} (hb : Continuous b)
    (ω : ℝ) : Continuous (empInput ω b) := by
  unfold empInput
  exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul continuous_id)).mul continuous_const)).smul hb

omit [Fintype X] [DecidableEq X] in
/-- `x(t + T) = e^{iωT} x(t)` for all `t` iff `x(t) = e^{iωt} p(t)` with `p` `T`-periodic. -/
@[tmio T, powerlib_foundation] theorem twisted_iff_periodic (ω : ℝ) (x : ℝ → X → ℂ) :
    (∀ t, x (t + T) = cexp (↑(ω * T) * I) • x t) ↔
      Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T := by
  constructor
  · intro h t
    simp only [h t, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · intro h t
    have h1 := congrArg (fun v => cexp (↑(ω * (t + T)) * I) • v) (h t)
    simp only [smul_smul, ← Complex.exp_add] at h1
    rw [show ↑(ω * (t + T)) * I + -(↑(ω * (t + T)) * I) = (0 : ℂ) by ring, Complex.exp_zero,
      one_smul] at h1
    rw [h1]
    congr 2
    push_cast
    ring

/-- The EMP steady state: the twisted-periodic response to `e^{iωt} b(t)` with `z = e^{iωT}`. -/
def empResponse (A : ℝ → Matrix X X ℝ) (T ω : ℝ) (b : ℝ → X → ℂ) : ℝ → X → ℂ :=
  twistedResponse A (empInput ω b) T (cexp (↑(ω * T) * I))

/-- Its periodic profile `p(t) = e^{−iωt} x(t)`. -/
def empProfile (A : ℝ → Matrix X X ℝ) (T ω : ℝ) (b : ℝ → X → ℂ) (t : ℝ) : X → ℂ :=
  cexp (-(↑(ω * t) * I)) • empResponse A T ω b t

@[tmio T, powerlib_foundation] theorem hasDerivAt_empResponse (hA : Continuous A)
    {b : ℝ → X → ℂ} (hb : Continuous b) (T ω t : ℝ) :
    HasDerivAt (empResponse A T ω b)
      (Linear.complexify (A t) *ᵥ empResponse A T ω b t + cexp (↑(ω * t) * I) • b t) t :=
  hasDerivAt_twistedResponse hA (continuous_empInput hb ω) T _ t

@[tmio T, powerlib_foundation] theorem continuous_empProfile (hA : Continuous A)
    {b : ℝ → X → ℂ} (hb : Continuous b) (T ω : ℝ) : Continuous (empProfile A T ω b) := by
  unfold empProfile
  exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul continuous_id)).mul continuous_const).neg).smul
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_empResponse hA hb T ω t).continuousAt)

@[tmio T, powerlib_foundation] theorem empResponse_add_period (hA : Continuous A)
    (hP : Periodic A T) {b : ℝ → X → ℂ} (hb : Continuous b) (hbP : Periodic b T) {ω : ℝ}
    (hdet : (Linear.characteristicMatrix (monodromy A T 0) (cexp (↑(ω * T) * I))).det ≠ 0)
    (t : ℝ) : empResponse A T ω b (t + T) = cexp (↑(ω * T) * I) • empResponse A T ω b t :=
  twistedResponse_add_period hA hP (continuous_empInput hb ω) (empInput_add_period hbP ω) hdet t

/-- **The EMP steady state.** Let `A` be continuous and `T`-periodic, `b` continuous and
`T`-periodic, and let `e^{iωT}` not be a Floquet multiplier. Then `ẋ = A(t) x + e^{iωt} b(t)` has
exactly one global solution of the form `x(t) = e^{iωt} p(t)` with `p` `T`-periodic, namely
`empResponse`, and `x(0) = p(0) = (e^{iωT} I − M)⁻¹ ∫₀ᵀ Φ(T, s) e^{iωs} b(s) ds`. -/
@[tmio T, powerlib_foundation] theorem emp_existsUnique (hA : Continuous A) (hP : Periodic A T)
    {b : ℝ → X → ℂ} (hb : Continuous b) (hbP : Periodic b T) {ω : ℝ}
    (hdet : (Linear.characteristicMatrix (monodromy A T 0) (cexp (↑(ω * T) * I))).det ≠ 0) :
    ∃! x : ℝ → X → ℂ, ((∀ t, HasDerivAt x
        (Linear.complexify (A t) *ᵥ x t + cexp (↑(ω * t) * I) • b t) t) ∧
        Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T) ∧
      x 0 = (Linear.characteristicMatrix (monodromy A T 0) (cexp (↑(ω * T) * I)))⁻¹ *ᵥ
        ∫ s in (0 : ℝ)..T, Linear.complexify (transition A T s) *ᵥ (cexp (↑(ω * s) * I) • b s) := by
  have hf := continuous_empInput hb ω
  have hfz := empInput_add_period hbP ω
  refine ⟨empResponse A T ω b, ⟨⟨hasDerivAt_empResponse hA hb T ω,
      (twisted_iff_periodic ω _).mp (twistedResponse_add_period hA hP hf hfz hdet)⟩,
      twistedResponse_zero _ _ _ _⟩, fun y hy => ?_⟩
  exact eq_twistedResponse hA hf hdet hy.1.1 ((twisted_iff_periodic ω y).mpr hy.1.2)

@[tmio T, powerlib_foundation] theorem empProfile_periodic (hA : Continuous A) (hP : Periodic A T)
    {b : ℝ → X → ℂ} (hb : Continuous b) (hbP : Periodic b T) {ω : ℝ}
    (hdet : (Linear.characteristicMatrix (monodromy A T 0) (cexp (↑(ω * T) * I))).det ≠ 0) :
    Periodic (empProfile A T ω b) T :=
  (twisted_iff_periodic ω _).mp (twistedResponse_add_period hA hP (continuous_empInput hb ω)
    (empInput_add_period hbP ω) hdet)

/-- **Uniqueness for every input iff `e^{iωT}` is not a multiplier.** For an input matrix `B`,
every input `e^{iωt} B ū` has exactly one EMP response iff `det(e^{iωT} I − M) ≠ 0`. (At a
multiplier a response may still exist — e.g. for `ū = 0` — but it is never unique.) -/
@[tmio T, powerlib_foundation] theorem emp_unique_iff (hA : Continuous A) (hP : Periodic A T)
    {U : Type*} [Fintype U] (B : Matrix X U ℝ) (ω : ℝ) :
    (∀ u : U → ℂ, ∃! x : ℝ → X → ℂ, (∀ t, HasDerivAt x
        (Linear.complexify (A t) *ᵥ x t + cexp (↑(ω * t) * I) • (Linear.complexify B *ᵥ u)) t) ∧
        Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T) ↔
      (Linear.characteristicMatrix (monodromy A T 0) (cexp (↑(ω * T) * I))).det ≠ 0 := by
  constructor
  · intro h
    rw [← free_twisted_unique_iff hA hP]
    intro x hx htw
    obtain ⟨y, _, hy⟩ := h 0
    have hz : ∀ v : ℝ → X → ℂ, (∀ t, HasDerivAt v (Linear.complexify (A t) *ᵥ v t) t) →
        (∀ t, v (t + T) = cexp (↑(ω * T) * I) • v t) → v = y := by
      intro v hv hvt
      refine hy v ⟨fun t => by simpa using hv t, (twisted_iff_periodic ω v).mp hvt⟩
    rw [hz x hx htw, ← hz (fun _ => 0) (fun t => by simpa using hasDerivAt_const t (0 : X → ℂ))
      (fun t => by simp)]
  · intro hdet u
    obtain ⟨x, hx, hu⟩ := emp_existsUnique hA hP (b := fun _ => Linear.complexify B *ᵥ u)
      continuous_const (fun _ => rfl) hdet
    exact ⟨x, hx.1, fun y hy => hu y ⟨hy, (eq_twistedResponse hA
      (continuous_empInput continuous_const ω) hdet hy.1
      ((twisted_iff_periodic ω y).mpr hy.2)).symm ▸ twistedResponse_zero _ _ _ _⟩⟩

/-! ## The harmonic transfer function -/

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The harmonic transfer function `H_k(ω)`: column `j` is the `k`-th Fourier coefficient over
`[0, T]` of the EMP profile for the input `e^{iωt} B e_j`; it maps the input phasor at `ω` to the
output phasor at `ω + kΩ`, `Ω = 2π/T`. -/
def harmonicTransfer (hT : 0 < T) (A : ℝ → Matrix X X ℝ) (B : Matrix X U ℝ) (ω : ℝ) (k : ℤ) :
    Matrix X U ℂ :=
  Matrix.of fun i j =>
    fourierCoeffOn hT (empProfile A T ω (fun _ => Linear.complexify B *ᵥ Pi.single j 1)) k i

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem mulVec_eq_sum_single (N : Matrix X U ℂ)
    (u : U → ℂ) : N *ᵥ u = ∑ j, u j • (N *ᵥ Pi.single j 1) := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- The EMP response is linear in the input phasor: `x_{Bu} = Σ_j u_j x_{B e_j}`. -/
@[tmio T, powerlib_foundation] theorem empResponse_mulVec (hA : Continuous A) (hP : Periodic A T)
    (B : Matrix X U ℝ) {ω : ℝ}
    (hdet : (Linear.characteristicMatrix (monodromy A T 0) (cexp (↑(ω * T) * I))).det ≠ 0)
    (u : U → ℂ) :
    empResponse A T ω (fun _ => Linear.complexify B *ᵥ u) =
      fun t => ∑ j, u j • empResponse A T ω (fun _ => Linear.complexify B *ᵥ Pi.single j 1) t := by
  refine (eq_twistedResponse hA (continuous_empInput continuous_const ω) hdet (fun t => ?_)
    (fun t => ?_)).symm
  · have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hasDerivAt_empResponse hA (b := fun _ => Linear.complexify B *ᵥ Pi.single j 1)
        continuous_const T ω t).const_smul (u j)
    refine h.congr_deriv ?_
    simp only [empInput, smul_add, Finset.sum_add_distrib, Matrix.mulVec_sum, Matrix.mulVec_smul]
    congr 1
    rw [mulVec_eq_sum_single (Linear.complexify B) u, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [empResponse_add_period hA hP continuous_const (fun _ => rfl) hdet t, smul_comm]

/-- **`H_k(ω)` maps the input phasor to the output phasor at `ω + kΩ`.** For every input phasor
`u`, the `k`-th Fourier coefficient over `[0, T]` of the profile of the EMP response to
`e^{iωt} B u` is `H_k(ω) u`; with `x(t) = e^{iωt} p(t)` this is the coefficient of
`e^{i(ω + kΩ)t}`. -/
@[tmio T, powerlib_foundation] theorem fourierCoeffOn_empProfile (hT : 0 < T) (hA : Continuous A)
    (hP : Periodic A T) (B : Matrix X U ℝ) {ω : ℝ}
    (hdet : (Linear.characteristicMatrix (monodromy A T 0) (cexp (↑(ω * T) * I))).det ≠ 0)
    (u : U → ℂ) (k : ℤ) :
    fourierCoeffOn hT (empProfile A T ω (fun _ => Linear.complexify B *ᵥ u)) k =
      harmonicTransfer hT A B ω k *ᵥ u := by
  have hp : empProfile A T ω (fun _ => Linear.complexify B *ᵥ u) = fun t =>
      ∑ j, u j • empProfile A T ω (fun _ => Linear.complexify B *ᵥ Pi.single j 1) t := by
    funext t
    simp only [empProfile, empResponse_mulVec hA hP B hdet u, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm]
  rw [hp, fourierCoeffOn_sum hT _ _ (fun j => continuous_empProfile hA continuous_const T ω) k]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, harmonicTransfer, Matrix.mulVec,
    dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-! ## The time-invariant case -/

omit [DecidableEq U] in
/-- **The LTI case.** For a constant state matrix `A₀` with `e^{iωT}` not a multiplier of
`e^{TA₀}`, `iω` is not an eigenvalue of `A₀` and the EMP response to `e^{iωt} b` is
`e^{iωt} (iωI − A₀)⁻¹ b`: the profile is constant. -/
@[tmio T, powerlib_foundation] theorem empResponse_const (hT : 0 < T) (A₀ : Matrix X X ℝ)
    {ω : ℝ} (hdet : (Linear.characteristicMatrix (monodromy (fun _ => A₀) T 0)
      (cexp (↑(ω * T) * I))).det ≠ 0) (b : X → ℂ) :
    (Linear.characteristicMatrix A₀ (↑ω * I)).det ≠ 0 ∧
      empResponse (fun _ => A₀) T ω (fun _ => b) =
        fun t => cexp (↑(ω * t) * I) • ((Linear.characteristicMatrix A₀ (↑ω * I))⁻¹ *ᵥ b) := by
  have hdet0 : (Linear.characteristicMatrix A₀ (↑ω * I)).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ :=
      (Linear.det_characteristicMatrix_eq_zero_iff_exists_eigenpair A₀ _).mp h0
    have hM := monodromy_const_mulVec_eigen A₀ hT.le 0 hv
    apply hdet
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, ?_⟩
    rw [Linear.characteristicMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [show Linear.complexify (monodromy (fun _ => A₀) T 0) *ᵥ v =
      cexp (↑ω * I * ↑T) • v from hM]
    rw [show (↑ω * I * ↑T : ℂ) = ↑(ω * T) * I by push_cast; ring, sub_self]
  refine ⟨hdet0, ?_⟩
  set v₀ := (Linear.characteristicMatrix A₀ (↑ω * I))⁻¹ *ᵥ b with hv₀
  have hcv : Linear.characteristicMatrix A₀ (↑ω * I) *ᵥ v₀ = b := by
    rw [hv₀, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet0),
      Matrix.one_mulVec]
  have hAv : Linear.complexify A₀ *ᵥ v₀ = (↑ω * I) • v₀ - b := by
    rw [← hcv, Linear.characteristicMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    abel
  refine (eq_twistedResponse continuous_const (continuous_empInput continuous_const ω) hdet
    (fun t => ?_) (fun t => ?_)).symm
  · have he : HasDerivAt (fun t : ℝ => cexp (↑(ω * t) * I)) (cexp (↑(ω * t) * I) * (↑ω * I)) t := by
      have h1 : HasDerivAt (fun t : ℝ => (↑(ω * t) : ℂ) * I) (↑ω * I) t := by
        have := ((hasDerivAt_id t).const_mul ω).ofReal_comp.mul_const I
        simpa using this
      exact h1.cexp
    refine (he.smul_const v₀).congr_deriv ?_
    rw [Matrix.mulVec_smul, hAv, empInput, smul_sub, sub_add_cancel, smul_smul]
  · simp only [smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- **The harmonic transfer function of an LTI system.** For constant `A₀` (with `e^{iωT}` not a
multiplier of `e^{TA₀}`) only `H_0(ω) = (iωI − A₀)⁻¹ B` is nonzero: the transfer matrix of
`LTI.HarmonicTransfer.coeffVec_eq`, and an LTI system converts no frequency. -/
@[tmio T, powerlib_foundation] theorem harmonicTransfer_const (hT : 0 < T) (A₀ : Matrix X X ℝ)
    (B : Matrix X U ℝ) {ω : ℝ} (hdet : (Linear.characteristicMatrix (monodromy (fun _ => A₀) T 0)
      (cexp (↑(ω * T) * I))).det ≠ 0) (k : ℤ) :
    harmonicTransfer hT (fun _ => A₀) B ω k =
      if k = 0 then (Linear.characteristicMatrix A₀ (↑ω * I))⁻¹ * Linear.complexify B else 0 := by
  ext i j
  have hprof : empProfile (fun _ => A₀) T ω (fun _ => Linear.complexify B *ᵥ Pi.single j 1) =
      fun _ => (Linear.characteristicMatrix A₀ (↑ω * I))⁻¹ *ᵥ
        (Linear.complexify B *ᵥ Pi.single j 1) := by
    funext t
    rw [empProfile, (empResponse_const hT A₀ hdet _).2, smul_smul, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, one_smul]
  simp only [harmonicTransfer, Matrix.of_apply, hprof, fourierCoeffOn_const]
  split_ifs
  · rw [Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  · rfl

end powerlib.Periodic.HarmonicTransfer
