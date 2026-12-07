import theorem.Criteria.Routh3
import theorem.Dynamics.ConverseLinearization
import theorem.PowerSystem.Synchronous.Swing
import theorem.GridTiedConverter.GFM.DroopVSM
import theorem.Dynamics.Lyapunov
import theorem.Dynamics.Instability
import theorem.Spectral.Family
import theorem.Family.Reading
import theorem.SpecialFunctions.Elementary
import theorem.SpecialFunctions.Sinusoid

/-! # Grid-forming VSM with a first-order power filter on an infinite bus (three states)

Model boundary.
* State `z = (δ, ω, P_f) : Dynamics.State 3`, in this order: power angle of the internal
  EMF relative to the infinite bus (rad), angular-frequency deviation (rad/s), filtered
  (measured) active power (pu).
* Continuous time, autonomous (the grid-angle perturbation `u` is set to `0` in the
  stability statements):
  `δ̇ = ω`, `M ω̇ = P₀ − P_f − D ω`, `Ṗ_f = ω_c (K₀ sin δ − P_f)`,
  with `K₀ = E V_g / X_g` (constant internal EMF, lossless grid reactance), virtual inertia
  `M`, damping `D`, filter bandwidth `ω_c`, active-power set-point `P₀`.  Active power is
  export-positive (GFM family exception, T-gfm-control §1.0).
* Excluded: voltage / reactive-power loop (constant `E`), inner current and voltage loops,
  current limiting, PLL, delays, PWM, network dynamics.  `M, D, ω_c` are independent (the
  droop+LPF limit `M → 0` is the separate two-state model `DroopLPF` below).
* Level: equilibrium set and local exponential stability / instability of an equilibrium, from
  the Jacobian computed by `fderiv` and the three-state Routh–Hurwitz criterion.

Scaffold of the reading of `DroopLPF` through the swing family:
`theorem/GridTiedConverter/GFM/DroopSwing.agda`. Scaffold content of the family `VSMLPF.family`,
read by the lossy-line and grid-frame readings: `theorem/GridTiedConverter/GFM/VSMLPF.agda`.

Source: work-sync `projects/vsc-parametric-oscillation/references/gfl-gfm-contrast/
gfl-gfm-parametric-contrast.md` §15–§16; `…/gfm-driven-gfl-parametric-resonance/notes/concepts/
gfm-periodic-source.md` ("三态局部候选"); `notes/theory-draft.md` §1.3, §2.4;
`references/gfl-gfm-contrast/archive/notes/concepts/contrast-conclusions.md` (推论一, 推论二).

Results.
* Equilibrium set and existence (`field_eq_zero_iff`, `exists_equilibrium_iff`,
  `field_equilibrium`, `Model.field_point_eq_zero_iff`): an equilibrium exists iff `|P₀| ≤ K₀`;
  the selected point `(δ*, 0, P₀)` is one iff `K₀ sin δ* = P₀`; the loading equilibrium is
  `(atLoading g).point = (δ₀, 0, P₀)`, `δ₀ = arcsin(P₀/K₀)`.
* With `K = K₀ cos δ₀`: `ω_c > K/D − D/M` ⇒ locally exponentially stable, `ω_c < K/D − D/M` ⇒
  unstable, and stable ⇔ `K < D ω_c + D²/M` — light loading (large `K`) is
  the dangerous side.  On the boundary itself the equilibrium is asymptotically, not
  exponentially, stable (a supercritical Hopf point;
  `theorem/GridTiedConverter/GFM/VSMLPFHopf.lean`). At a fold (`K = 0`, `K₀ ≠ 0`) it is unstable
  (`theorem/GridTiedConverter/GFM/VSMLPFFold.lean`).
* The characteristic polynomial (`charpoly_jacobian`, and `characteristic_polynomial` for
  `M det(sI − J)`), and the `u → δ` transfer function at any angle (`angleTransfer`, unit DC gain
  `angleTransfer_zero`; at the loading angle `Texact`).
* Static results on this model in other modules: no Bogdanov–Takens point with damping
  (`VSMLPF.two_le_rootMultiplicity_zero_iff`, `VSMLPF.rootMultiplicity_zero_le_one`), in
  `theorem/GridTiedConverter/GFM/Bifurcation.lean`; the fold `|P₀| = K₀` with the eigenvalues
  `0, −D/M, −ω_c` (`VSMLPF.fold_characteristic_polynomial`, `VSMLPF.fold_jacobian`), in
  `theorem/GridTiedConverter/GFM/Equilibria.lean`; the Hurwitz region `0 < K₀ cos δ < D ω_c + D²/M`
  of the Jacobian at any angle and the frozen-coefficient thresholds of the grid-amplitude,
  `P_ref` and grid-angle channels (`VSMLPF.isHurwitz_jacobian_iff`,
  `VSMLPF.frozen_hurwitz_forall_iff`, `VSMLPF.frozen_pref_hurwitz_forall_iff`,
  `VSMLPF.frozen_angle_hurwitz_forall_iff`), in
  `theorem/GridTiedConverter/GFM/VSMLPFAlgebra.lean`;
  Barbashin's function `VSMLPF.barbashin` with `Ḃ = −(D² + D M ω_c − K₀ M cos δ) ω²`
  (`VSMLPF.barbashin_lie`), its well potential and well geometry, in
  `theorem/GridTiedConverter/GFM/VSMConvergence.lean`, where under `|K₀| < D ω_c + D²/M` bounded
  forward solutions are shown to converge to an equilibrium and the well sublevel sets to lie in
  the region of attraction of the loading equilibrium (private trajectory-level evidence).

Family and connection conclusions.
* `VSMLPF.family`: a complete system (`VSMLPF.Model`) is a parameter set with a selected angle
  `δ*`, read as the field translated so that the operating point `(δ*, 0, P₀)` is the origin
  (`Flow.Property.holds_shift_iff`).  Static requirements: balance `K₀ sin δ* = P₀`, positive
  `M, D, ω_c`, positive synchronizing coefficient `K = K₀ cos δ*`, the fast-filter Routh
  condition `K < D ω_c + D²/M`, and a destabilizing sign (`D ω_c + D²/M < K`, or `K < 0`).  The
  local sentences translate into the first four, instability into balance, positivity and a
  destabilizing sign, passivity into nothing (exact), the remaining sentences into the whole,
  inconsistent, language.  `VSMLPF.chain_le_semantics` proves soundness.  Within positive
  `M, D, ω_c` the local exponential translation is exact
  (`VSMLPF.exactUnder_locallyExponentiallyStable`): by the converse linearization theorem
  (`Dynamics.locallyExponentiallyStable_iff_isHurwitz_jacobian`) local exponential stability of
  the operating point holds exactly when it is an equilibrium with a Hurwitz Jacobian, i.e.
  balanced with `0 < K < D ω_c + D²/M`; without positive `M, D, ω_c` it is not exact
  (`VSMLPF.not_exact_locallyExponentiallyStable`: the model `VSMLPF.negativeInertia` with
  `M = D = K₀ = −1`, `ω_c = 1` is locally exponentially stable).  The instability translation
  is not exact (`VSMLPF.not_exact_unstable`): instability is the failure of Lyapunov stability,
  so an unbalanced model (`VSMLPF.offEquilibrium`) is unstable
  (`VSMLPF.offEquilibrium_mem_den_unstable`, `Dynamics.unstable_of_ne_zero`). The local
  asymptotic and Lyapunov translations are not exact
  (`VSMLPF.not_exact_locallyAsymptoticallyStable`, `VSMLPF.not_exact_lyapunovStable`, the
  negative-inertia model, via `Spectral.not_exact_of_den_subset`); the Lyapunov translation is not
  exact even within positive `M, D, ω_c` (`VSMLPF.not_exactUnder_lyapunovStable`: the flat curve
  `VSMLPF.flatCurve`, `K₀ = P₀ = 0`, is Lyapunov stable, `VSMLPF.flatCurve_mem_den_lyapunovStable`).
  Its exact denotation within positive `M, D, ω_c` is
  `VSMLPF.mem_den_lyapunovStable_iff_of_physical`
  (`theorem/GridTiedConverter/GFM/VSMLPFFold.lean`): a balanced angle with
  `0 < K ≤ D ω_c + D²/M`, or a vanishing power curve `K₀ = 0`; a fold (`K = 0`, `K₀ ≠ 0`) is
  unstable (`VSMLPF.mem_den_unstable_of_fold`), so the flat curve is the only gap.
  The local asymptotic translation is not exact even within positive `M, D, ω_c`
  (`VSMLPF.not_exactUnder_locallyAsymptoticallyStable`, in
  `theorem/GridTiedConverter/GFM/VSMLPFHopf.lean`): on the Hopf boundary `K = D ω_c + D²/M` the
  Jacobian has a purely imaginary pair, and an explicit quartic Lyapunov function
  (`Dynamics.Degenerate.localAsymptoticStable_of_hopf_weakFocus`) shows that every physical boundary
  model is a weak stable focus (`VSMLPF.mem_den_locallyAsymptoticallyStable_of_hopf`; witness
  `VSMLPF.hopfBoundary`). Its exact denotation within positive `M, D, ω_c` is
  `VSMLPF.mem_den_locallyAsymptoticallyStable_iff_of_physical`: a balanced angle with
  `0 < K ≤ D ω_c + D²/M`.
* Connection conclusions at the loading angle (`VSMLPF.atLoading`): `locallyExponentiallyStable`,
  `unstable`, and the exact boundary `locallyExponentiallyStable_iff` (a member-equivalence:
  local exponential stability iff `K < D ω_c + D²/M`; the boundary is not exponentially stable),
  `unstable_atAntiLoading` (the second equilibrium `π − δ₀` is a saddle) and, in
  `theorem/GridTiedConverter/GFM/VSMLPFHopf.lean`, `locallyAsymptoticallyStable_iff` (local
  asymptotic stability iff `K ≤ D ω_c + D²/M`, boundary included).
* The lossy line `P(δ) = c₀ + A sin(δ − α)` is read as this family (`VSMLPFLossy.family`,
  `VSMLPFLossy.den_eq_preimage`, `theorem/GridTiedConverter/GFM/VSMLPFLossy.lean`): the laws
  above hold on a lossy line with `P₀ = P_ref − c₀` and `K = A cos(δ* − α)`.
* `DroopLPF.family` (two states, the `M → 0` limit) with the same pattern (within positive
  `D, ω_c` the local exponential translation is exact,
  `DroopLPF.exactUnder_locallyExponentiallyStable`, and not exact without that range,
  `DroopLPF.not_exact_locallyExponentiallyStable` with `DroopLPF.negativeDamping`; the
  instability translation is not exact, `DroopLPF.not_exact_unstable` with the unbalanced
  `DroopLPF.offEquilibrium`); within positive `D, ω_c` the local asymptotic translation is exact too
  (`DroopLPF.exactUnder_locallyAsymptoticallyStable`: the loop is the swing equation
  `(D/ω_c) δ̈ + D δ̇ = P₀ − K₀ sin δ` with the dissipated energy `DroopLPF.energy`, the
  conservative energy in the swing coordinates, `DroopLPF.energy_eq_conservative`; a vanishing
  power curve has a continuum of equilibria and a fold leaves the energy below its value on one
  side, `DroopLPF.energy_fold`), and the Lyapunov denotation is
  `DroopLPF.mem_den_lyapunovStable_iff_of_physical` (balanced with `K₀ cos δ* > 0` or `K₀ = 0`; a
  fold is unstable, `Dynamics.unstable_of_lie_nonpos_of_lie_pos`), so the Lyapunov translation is
  not exact within that range (`DroopLPF.not_exactUnder_lyapunovStable`, `DroopLPF.flatCurve`);
  without it neither translation is exact (`DroopLPF.not_exact_locallyAsymptoticallyStable`,
  `DroopLPF.not_exact_lyapunovStable`, the negative-damping model);
  `DroopLPF.locallyExponentiallyStable` (no Hopf boundary) and `DroopLPF.unstable_atAntiLoading` are
  connection conclusions.
  The loop is the swing machine `SwingParams.sinusoid (D/ω_c) D P₀ K₀` in the coordinates
  `ω = (P₀ − P_f)/D`
  (`DroopLPF.swingField_eq_transport`: the loop is the droop + LPF closed loop of
  `theorem/GridTiedConverter/GFM/DroopVSM.lean` on an infinite bus, `DroopLPF.field_eq_droopField`,
  and the swing field its VSM image), so for `D, ω_c ≠ 0` every sentence is read through the swing
  family (`DroopLPF.mem_den_iff_swing`), and the laws above are the swing family's, carried over
  within `D, ω_c > 0` by the hub transfer of `theorem/Family/Reading.lean`.
* Static evidence on the model: the equilibrium theorems `field_eq_zero_iff`,
  `exists_equilibrium_iff`, `field_equilibrium`, `Model.field_point_eq_zero_iff` (with
  `Model.contDiff_field`).  The transfer functions, the boundary frequency,
  the first-order modulation `A₁`, the periodic time averages and the second-order reduction
  algebra are foundation.

Corrections.
* `projects/vsc-parametric-oscillation/…/gfl-gfm-parametric-contrast.md` §15:
  `A₁^GFM = ω_c P₀ e_{P_f} e_δᵀ` is nonzero only when `P₀ ≠ 0` (`A1_ne_zero_iff`); at zero
  load the grid-angle perturbation does not modulate the Jacobian to first order.
-/

noncomputable section
namespace powerlib.GFM
open Set Matrix
open powerlib.Dynamics (State mk3 mk3_zero state3_ext toEuclideanCLM_apply3)

/-- Parameters of the three-state VSM + power-filter model. -/
structure VSMLPF where
  M : ℝ
  D : ℝ
  ωc : ℝ
  P0 : ℝ
  K0 : ℝ

namespace VSMLPF

variable (g : VSMLPF)

/-- The closed-loop vector field (grid angle `u = 0`). -/
def field (x : State 3) : State 3 :=
  mk3 (x 1) ((g.P0 - x 2 - g.D * x 1) / g.M) (g.ωc * (g.K0 * Real.sin (x 0) - x 2))

/-- Loading angle `δ₀ = arcsin(P₀ / K₀)`. -/
def δ0 : ℝ := Real.arcsin (g.P0 / g.K0)

/-- Synchronizing coefficient `K = K₀ cos δ₀`. -/
def K : ℝ := g.K0 * Real.cos g.δ0

/-- Jacobian at angle `δ`. -/
def jacobian (δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 0, -g.D / g.M, -1 / g.M; g.ωc * (g.K0 * Real.cos δ), 0, -g.ωc]

@[tmio M, simp, powerlib_domain] theorem field_apply_zero (x : State 3) : g.field x 0 = x 1 := by
  simp [field]

@[tmio M, simp, powerlib_domain] theorem field_apply_one (x : State 3) :
    g.field x 1 = (g.P0 - x 2 - g.D * x 1) / g.M := by simp [field]

@[tmio M, simp, powerlib_domain] theorem field_apply_two (x : State 3) :
    g.field x 2 = g.ωc * (g.K0 * Real.sin (x 0) - x 2) := by simp [field]

@[tmio M, powerlib_domain] theorem contDiff_field {k : WithTop ℕ∞} : ContDiff ℝ k g.field := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using Dynamics.contDiff_coord (k := k) 1
  · simp only [Fin.mk_one, Fin.isValue, field_apply_one]; fun_prop
  · simp only [Fin.reduceFinMk, Fin.isValue, field_apply_two]; fun_prop

@[tmio M, powerlib_domain] theorem hasFDerivAt_field (x : State 3) :
    HasFDerivAt g.field (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (g.jacobian (x 0))) x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  have h0 := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (0 : Fin 3) : State 3 →L[ℝ] ℝ).hasFDerivAt (x := x)
  have h1 := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (1 : Fin 3) : State 3 →L[ℝ] ℝ).hasFDerivAt (x := x)
  have h2 := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (2 : Fin 3) : State 3 →L[ℝ] ℝ).hasFDerivAt (x := x)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, field_apply_zero]
    convert h1 using 1
    · rfl
    apply ContinuousLinearMap.ext; intro v
    simp [jacobian, toEuclideanCLM_apply3]
  · simp only [Fin.mk_one, Fin.isValue, field_apply_one]
    have h := (((hasFDerivAt_const g.P0 x).sub h2).sub (h1.const_mul g.D)).const_mul g.M⁻¹
    convert h using 1
    · funext y; simp [div_eq_inv_mul]
    · apply ContinuousLinearMap.ext; intro v
      simp [jacobian, toEuclideanCLM_apply3]
      ring
  · simp only [Fin.reduceFinMk, Fin.isValue, field_apply_two]
    have hs := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x h0
    have h := ((hs.const_mul g.K0).sub h2).const_mul g.ωc
    convert h using 1
    · funext y; simp
    apply ContinuousLinearMap.ext; intro v
    simp [jacobian, toEuclideanCLM_apply3]
    ring

@[tmio M, powerlib_domain] theorem fderiv_field (x : State 3) :
    fderiv ℝ g.field x = Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (g.jacobian (x 0)) :=
  (g.hasFDerivAt_field x).fderiv

@[tmio M, simp, powerlib_domain] theorem trace_jacobian (δ : ℝ) :
    (g.jacobian δ).trace = -g.D / g.M - g.ωc := by
  simp [jacobian, Matrix.trace_fin_three]; ring

@[tmio M, simp, powerlib_domain] theorem det_jacobian (δ : ℝ) :
    (g.jacobian δ).det = -(g.ωc * (g.K0 * Real.cos δ)) / g.M := by
  simp [jacobian, Matrix.det_fin_three]; ring

@[tmio M, simp, powerlib_domain] theorem principalMinorSum_jacobian (δ : ℝ) :
    Criteria.principalMinorSum (g.jacobian δ) = g.D * g.ωc / g.M := by
  simp [Criteria.principalMinorSum, jacobian]; ring

open Polynomial in
/-- `χ(s) = s³ + (D/M + ω_c) s² + (D ω_c/M) s + ω_c K₀ cos δ / M`, from the 3×3 law
`Criteria.det_characteristicMatrix_fin_three`.
Static evidence on the model, not a connection conclusion. -/
@[tmio M, powerlib_domain] theorem charpoly_jacobian (δ : ℝ) :
    (g.jacobian δ).charpoly = X ^ 3 + C (g.D / g.M + g.ωc) * X ^ 2 + C (g.D * g.ωc / g.M) * X +
      C (g.ωc * (g.K0 * Real.cos δ) / g.M) := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  apply Polynomial.funext
  intro s
  rw [← Matrix.charpoly_map, ← Linear.det_characteristicMatrix_eq_eval,
    Criteria.det_characteristicMatrix_fin_three, trace_jacobian, principalMinorSum_jacobian,
    det_jacobian]
  simp
  ring

/-- `M · det(sI − J) = M s³ + (D + M ω_c) s² + D ω_c s + ω_c K₀ cos δ`: `charpoly_jacobian`
evaluated at `s` and cleared of `M`. -/
@[tmio M, powerlib_domain] theorem characteristic_polynomial (hM : g.M ≠ 0) (δ : ℝ) (s : ℂ) :
    (g.M : ℂ) * (Linear.characteristicMatrix (g.jacobian δ) s).det =
      (g.M : ℂ) * s ^ 3 + ((g.D + g.M * g.ωc : ℝ) : ℂ) * s ^ 2 + ((g.D * g.ωc : ℝ) : ℂ) * s +
        ((g.ωc * (g.K0 * Real.cos δ) : ℝ) : ℂ) := by
  have hM' : (g.M : ℂ) ≠ 0 := by exact_mod_cast hM
  rw [Linear.det_characteristicMatrix_eq_eval, Linear.complexify, Matrix.charpoly_map,
    g.charpoly_jacobian δ]
  simp
  field_simp

/-! ## Equilibria -/

/-- Equilibria: `ω = 0`, `P_f = P₀` and `K₀ sin δ = P₀`.
Static evidence on the model, not a connection conclusion. -/
@[tmio M, powerlib_domain] theorem field_eq_zero_iff (hM : g.M ≠ 0) (hω : g.ωc ≠ 0) (x : State 3) :
    g.field x = 0 ↔ x 1 = 0 ∧ x 2 = g.P0 ∧ g.K0 * Real.sin (x 0) = g.P0 := by
  constructor
  · intro h
    have e1 := congrArg (fun y : State 3 => y 0) h
    have e2 := congrArg (fun y : State 3 => y 1) h
    have e3 := congrArg (fun y : State 3 => y 2) h
    simp only [field_apply_zero, field_apply_one, field_apply_two, PiLp.zero_apply] at e1 e2 e3
    rw [e1, mul_zero, sub_zero, div_eq_zero_iff, or_iff_left hM, sub_eq_zero] at e2
    rw [mul_eq_zero, or_iff_right hω, sub_eq_zero] at e3
    exact ⟨e1, e2.symm, e3.trans e2.symm⟩
  · rintro ⟨h1, h2, h3⟩
    apply state3_ext <;> simp [h1, h2, h3]

/-- Equilibria exist iff `|P₀| ≤ K₀ = E V_g / X_g`: the zeros of the sinusoid `P₀ − K₀ sin δ`
(`SpecialFunctions.exists_sinusoid_zero_iff`).
Static evidence on the model, not a connection conclusion. -/
@[tmio M, powerlib_domain] theorem exists_equilibrium_iff (hM : g.M ≠ 0) (hω : g.ωc ≠ 0)
    (hK0 : 0 < g.K0) : (∃ x, g.field x = 0) ↔ |g.P0| ≤ g.K0 := by
  rw [← SpecialFunctions.exists_sinusoid_zero_iff (φ := 0) hK0]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨-, -, h3⟩ := (g.field_eq_zero_iff hM hω x).mp hx
    exact ⟨x 0, by rw [add_zero, h3, sub_self]⟩
  · rintro ⟨δ, hδ⟩
    refine ⟨mk3 δ 0 g.P0, (g.field_eq_zero_iff hM hω _).mpr ⟨by simp, by simp, ?_⟩⟩
    rw [add_zero] at hδ
    rw [mk3_zero]
    linarith

/-- A VSM + power-filter model read about a selected angle `δ*`: the operating point is
`(δ*, 0, P₀)`. -/
structure Model where
  /-- The parameters. -/
  g : VSMLPF
  /-- The selected angle `δ*`. -/
  δ : ℝ

/-- The selected point `(δ*, 0, P₀)`. -/
def Model.point (m : Model) : State 3 := mk3 m.δ 0 m.g.P0

/-- The closed-loop field translated so that the selected point is the origin. -/
def Model.field (m : Model) (z : State 3) : State 3 := m.g.field (z + m.point)

/-- The synchronizing coefficient `K = K₀ cos δ*` at the selected angle. -/
def Model.K (m : Model) : ℝ := m.g.K0 * Real.cos m.δ

/-- The selected point `(δ*, 0, P₀)` is an equilibrium iff the angle is balanced,
`K₀ sin δ* = P₀` (`field_eq_zero_iff`). Static evidence on the model, not a connection
conclusion. -/
@[tmio M, powerlib_domain] theorem Model.field_point_eq_zero_iff (m : Model) (hM : m.g.M ≠ 0)
    (hω : m.g.ωc ≠ 0) : m.g.field m.point = 0 ↔ m.g.K0 * Real.sin m.δ = m.g.P0 := by
  rw [m.g.field_eq_zero_iff hM hω]
  simp [Model.point]

/-- The translated field is smooth. Static evidence on the model, not a connection conclusion. -/
@[tmio M, powerlib_domain] theorem Model.contDiff_field (m : Model) : ContDiff ℝ 1 m.field :=
  m.g.contDiff_field.comp (contDiff_id.add contDiff_const)

/-- Static requirements on VSM + power-filter models. -/
inductive Requirement
  /-- Power balance at the selected angle: `K₀ sin δ* = P₀`. -/
  | balanced
  /-- Positive inertia, damping and filter bandwidth. -/
  | physical
  /-- Positive synchronizing coefficient `K > 0`. -/
  | synchronizing
  /-- The fast-filter Routh condition `K < D ω_c + D²/M` (`ω_c > K/D − D/M`). -/
  | fastFilter
  /-- A destabilizing sign: `D ω_c + D²/M < K` (slow filter) or `K < 0` (saddle). -/
  | destabilizing

/-- Satisfaction of a requirement by a model. -/
def Meets (m : Model) : Requirement → Prop
  | .balanced => m.g.K0 * Real.sin m.δ = m.g.P0
  | .physical => 0 < m.g.M ∧ 0 < m.g.D ∧ 0 < m.g.ωc
  | .synchronizing => 0 < m.K
  | .fastFilter => m.K < m.g.D * m.g.ωc + m.g.D ^ 2 / m.g.M
  | .destabilizing => m.g.D * m.g.ωc + m.g.D ^ 2 / m.g.M < m.K ∨ m.K < 0

/-- The translation of the sentences: the local ones into balance, positivity, synchronization and
the fast-filter condition; instability into balance, positivity and a destabilizing sign;
passivity into nothing; the global sentences, decay rates, sampled contraction and conservation
into the whole language, which no model meets (unavailable translation coverage). -/
def translate : Sentence → Set Requirement
  | .flow .lyapunovStable | .flow .locallyAsymptoticallyStable
  | .flow .locallyExponentiallyStable => {.balanced, .physical, .synchronizing, .fastFilter}
  | .flow .unstable => {.balanced, .physical, .destabilizing}
  | .flow _ => Set.univ
  | .passive => ∅
  | .envelope _ => Set.univ

/-- The VSM + power-filter family. -/
def family : Family Model Requirement 3 0 :=
  ⟨fun m => Port.System.autonomous m.field, Meets, translate⟩

@[tmio M, powerlib_domain] theorem family_isAutonomous : family.IsAutonomous Model.field :=
  fun _ => rfl

/-- The loading angle balances the power: `K₀ sin δ₀ = P₀` (`|P₀| ≤ K₀`).
Satisfaction of the power-balance requirement. -/
@[tmio M, powerlib_domain] theorem sin_δ0 (hK0 : 0 < g.K0) (h : |g.P0| ≤ g.K0) :
    connection% ((⟨g, g.δ0⟩ : Model) ∈ TMIO.realize Meets {.balanced}) := by
  simp only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq, VSMLPF.Meets, VSMLPF.Model.K]
  exact SpecialFunctions.mul_sin_arcsin_div h hK0

/-- Strictly inside the loadability limit the synchronizing coefficient is positive
(`cos δ₀ = √(1 − (P₀/K₀)²) > 0`, `SpecialFunctions.cos_arcsin_div_pos`). -/
@[tmio M, powerlib_domain] theorem K_pos (hK0 : 0 < g.K0) (h : |g.P0| < g.K0) :
    connection% ((⟨g, g.δ0⟩ : Model) ∈ TMIO.realize Meets {.synchronizing}) := by
  simp only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq, VSMLPF.Meets, VSMLPF.Model.K]
  change 0 < g.K
  exact mul_pos hK0 (SpecialFunctions.cos_arcsin_div_pos h hK0)

/-! ## Physical parameters -/

/-- Physical parameter positivity. -/
structure Pos : Prop where
  M : 0 < g.M
  D : 0 < g.D
  ωc : 0 < g.ωc
  K0 : 0 < g.K0

variable {g}

/-! ## Linearized transfer function and boundary frequency (foundation) -/

variable (g)

/-- At the Routh boundary `ω_c = K/D − D/M` the characteristic polynomial has the purely
imaginary root `j ω_H`, `ω_H² = K/M − D²/M²`. -/
@[tmio M, powerlib_domain] theorem det_characteristicMatrix_boundary (hM : g.M ≠ 0) (hD : g.D ≠ 0)
    (hωc : g.ωc = g.K / g.D - g.D / g.M) {ωH : ℝ}
    (hH : ωH ^ 2 = g.K / g.M - g.D ^ 2 / g.M ^ 2) :
    (Linear.characteristicMatrix (g.jacobian g.δ0) ((ωH : ℂ) * Complex.I)).det = 0 := by
  have hc := g.characteristic_polynomial hM g.δ0 ((ωH : ℂ) * Complex.I)
  have hK' : g.K0 * Real.cos g.δ0 = g.K := rfl
  rw [hK'] at hc
  have hM' : (g.M : ℂ) ≠ 0 := by exact_mod_cast hM
  have hre : g.ωc * g.K - (g.D + g.M * g.ωc) * ωH ^ 2 = 0 := by
    rw [hH, hωc]; field_simp; ring
  have him : g.D * g.ωc - g.M * ωH ^ 2 = 0 := by
    rw [hH, hωc]; field_simp; ring
  rw [Criteria.cubic_eval_mul_I, hre, him] at hc
  simpa [hM'] using hc

/-- The `u → δ` transfer function of the three-state model linearized at the angle `δ`,
`H₃(s) = ω_c K/((s + ω_c)(M s² + D s) + ω_c K)`, `K = K₀ cos δ` (derived from the model in
`GFM.Tracking.transfer_filterAnglePlant`). -/
def angleTransfer (δ : ℝ) (s : ℂ) : ℂ :=
  (g.ωc : ℂ) * ((g.K0 * Real.cos δ : ℝ) : ℂ) /
    ((s + (g.ωc : ℂ)) * ((g.M : ℂ) * s ^ 2 + (g.D : ℂ) * s) +
      (g.ωc : ℂ) * ((g.K0 * Real.cos δ : ℝ) : ℂ))

/-- Unit DC gain `H₃(0) = 1` (`ω_c K₀ cos δ ≠ 0`). -/
@[tmio M, powerlib_domain] theorem angleTransfer_zero {δ : ℝ} (h : g.ωc * (g.K0 * Real.cos δ) ≠ 0) :
    g.angleTransfer δ 0 = 1 := by
  have h' : (g.ωc : ℂ) * ((g.K0 * Real.cos δ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
  rw [angleTransfer, show ((0 : ℂ) + (g.ωc : ℂ)) * ((g.M : ℂ) * 0 ^ 2 + (g.D : ℂ) * 0) +
      (g.ωc : ℂ) * ((g.K0 * Real.cos δ : ℝ) : ℂ) = (g.ωc : ℂ) * ((g.K0 * Real.cos δ : ℝ) : ℂ) by
    ring]
  exact div_self h'

/-- Exact `u → δ` transfer function of the three-state model at the loading angle,
`T(s) = H₃(s)` at `δ₀`: `T(s) = ω_c K / ((s + ω_c)(M s² + D s) + ω_c K)`, `K = K₀ cos δ₀`. -/
def Texact (s : ℂ) : ℂ := g.angleTransfer g.δ0 s

/-- Second-order swing reduction `T_red(s) = K / (M s² + D s + K)`. -/
def Tred (s : ℂ) : ℂ := (g.K : ℂ) / ((g.M : ℂ) * s ^ 2 + (g.D : ℂ) * s + (g.K : ℂ))

/-- `T_exact(2jω₀) = 1 / (−3 − 8 ζ r_c + j(4ζ − 8 r_c))` with `ω₀ = √(K/M)`,
`ζ = D / (2√(MK))`, `r_c = ω₀/ω_c`. -/
@[tmio M, powerlib_domain] theorem Texact_two_j_omega0 (hM : 0 < g.M) (hK : 0 < g.K)
    (hω : 0 < g.ωc) :
    g.Texact (2 * Complex.I * (Real.sqrt (g.K / g.M) : ℂ)) =
      1 / (((-3 - 8 * (g.D / (2 * Real.sqrt (g.M * g.K))) *
          (Real.sqrt (g.K / g.M) / g.ωc) : ℝ) : ℂ) +
        ((4 * (g.D / (2 * Real.sqrt (g.M * g.K))) - 8 * (Real.sqrt (g.K / g.M) / g.ωc) : ℝ) : ℂ) *
          Complex.I) := by
  have hsM0 : 0 < Real.sqrt g.M := Real.sqrt_pos.mpr hM
  have hsK0 : 0 < Real.sqrt g.K := Real.sqrt_pos.mpr hK
  have hsM2 : Real.sqrt g.M ^ 2 = g.M := Real.sq_sqrt hM.le
  have hsK2 : Real.sqrt g.K ^ 2 = g.K := Real.sq_sqrt hK.le
  have hω0 : Real.sqrt (g.K / g.M) = Real.sqrt g.K / Real.sqrt g.M := Real.sqrt_div' _ hM.le
  have hMK : Real.sqrt (g.M * g.K) = Real.sqrt g.M * Real.sqrt g.K := Real.sqrt_mul hM.le _
  rw [hω0, hMK]
  set a := Real.sqrt g.M
  set b := Real.sqrt g.K
  have hden : (2 * Complex.I * ((b / a : ℝ) : ℂ) + (g.ωc : ℂ)) *
      ((g.M : ℂ) * (2 * Complex.I * ((b / a : ℝ) : ℂ)) ^ 2 +
        (g.D : ℂ) * (2 * Complex.I * ((b / a : ℝ) : ℂ))) + (g.ωc : ℂ) * (g.K : ℂ) =
      ((g.ωc : ℂ) * (g.K : ℂ)) *
        (((-3 - 8 * (g.D / (2 * (a * b))) * (b / a / g.ωc) : ℝ) : ℂ) +
          ((4 * (g.D / (2 * (a * b))) - 8 * (b / a / g.ωc) : ℝ) : ℂ) * Complex.I) := by
    rw [← hsM2, ← hsK2]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, pow_two, Complex.re_ofNat,
        Complex.im_ofNat] <;>
      field_simp <;> ring
  have hne : (g.ωc : ℂ) * (g.K : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hω.ne') (by exact_mod_cast hK.ne')
  rw [Texact, angleTransfer, show g.K0 * Real.cos g.δ0 = g.K from rfl, hden,
    div_mul_cancel_left₀ hne, one_div]

/-- `T_red(2jω₀) = 1 / (−3 + 4 j ζ)`, `ζ = D / (2√(MK))`. -/
@[tmio M, powerlib_domain] theorem Tred_two_j_omega0 (hM : 0 < g.M) (hK : 0 < g.K) :
    g.Tred (2 * Complex.I * (Real.sqrt (g.K / g.M) : ℂ)) =
      1 / (-3 + 4 * Complex.I * ((g.D / (2 * Real.sqrt (g.M * g.K)) : ℝ) : ℂ)) := by
  have hsM0 : 0 < Real.sqrt g.M := Real.sqrt_pos.mpr hM
  have hsK0 : 0 < Real.sqrt g.K := Real.sqrt_pos.mpr hK
  have hsM2 : Real.sqrt g.M ^ 2 = g.M := Real.sq_sqrt hM.le
  have hsK2 : Real.sqrt g.K ^ 2 = g.K := Real.sq_sqrt hK.le
  have hω0 : Real.sqrt (g.K / g.M) = Real.sqrt g.K / Real.sqrt g.M := Real.sqrt_div' _ hM.le
  have hMK : Real.sqrt (g.M * g.K) = Real.sqrt g.M * Real.sqrt g.K := Real.sqrt_mul hM.le _
  rw [hω0, hMK]
  set a := Real.sqrt g.M
  set b := Real.sqrt g.K
  have hden : (g.M : ℂ) * (2 * Complex.I * ((b / a : ℝ) : ℂ)) ^ 2 +
      (g.D : ℂ) * (2 * Complex.I * ((b / a : ℝ) : ℂ)) + (g.K : ℂ) =
      (g.K : ℂ) * (-3 + 4 * Complex.I * ((g.D / (2 * (a * b)) : ℝ) : ℂ)) := by
    rw [← hsM2, ← hsK2]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, pow_two, Complex.re_ofNat, Complex.im_ofNat,
        Complex.neg_re, Complex.neg_im] <;>
      field_simp <;> ring
  have hne : (g.K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [Tred, hden, div_mul_cancel_left₀ hne, one_div]

/-! ## First-order modulation of the Jacobian by the grid angle -/

/-- The field with grid-angle perturbation `u`: `Ṗ_f = ω_c (K₀ sin(δ − u) − P_f)`. -/
def fieldU (u : ℝ) (x : State 3) : State 3 := g.field (x - mk3 u 0 0)

@[tmio M, powerlib_domain] theorem fieldU_apply_two (u : ℝ) (x : State 3) :
    g.fieldU u x 2 = g.ωc * (g.K0 * Real.sin (x 0 - u) - x 2) := by
  simp [fieldU]

/-- The Jacobian of the perturbed field is `J(δ − u)`. -/
@[tmio M, powerlib_domain] theorem fderiv_fieldU (u : ℝ) (x : State 3) :
    fderiv ℝ (g.fieldU u) x =
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (g.jacobian (x 0 - u)) := by
  have h := (g.hasFDerivAt_field (x - mk3 u 0 0)).comp x
    ((hasFDerivAt_id x).sub_const (mk3 u 0 0))
  have : fieldU g u = g.field ∘ fun y => id y - mk3 u 0 0 := rfl
  rw [this, h.fderiv]
  simp

/-- `A₁ = ∂J/∂u |_{u=0} = ω_c P₀ e_{P_f} e_δᵀ` (entrywise), at the loading equilibrium. -/
def A1 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; g.ωc * g.P0, 0, 0]

/-- Correction: `A₁ ≠ 0` iff `P₀ ≠ 0` (for `ω_c ≠ 0`). -/
@[tmio M, powerlib_domain] theorem A1_ne_zero_iff (hω : g.ωc ≠ 0) : g.A1 ≠ 0 ↔ g.P0 ≠ 0 := by
  constructor
  · intro hA hP
    apply hA
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A1, hP]
  · intro hP hA
    have := congrFun (congrFun hA 2) 0
    simp [A1] at this
    rcases this with h1 | h1
    · exact hω h1
    · exact hP h1

/-! ## Time averages along periodic solutions of the forced model -/

/-- The componentwise integration argument of `periodic_time_averages`. -/
@[tmio TM, powerlib_domain] private theorem periodic_time_averages_coord (hM : g.M ≠ 0)
    (hω : g.ωc ≠ 0)
    {u δ ω Pf : ℝ → ℝ} (hu : Continuous u) {T : ℝ}
    (hδ : ∀ t, HasDerivAt δ (ω t) t)
    (hωd : ∀ t, HasDerivAt ω ((g.P0 - Pf t - g.D * ω t) / g.M) t)
    (hPf : ∀ t, HasDerivAt Pf (g.ωc * (g.K0 * Real.sin (δ t - u t) - Pf t)) t)
    (hpδ : δ T = δ 0) (hpω : ω T = ω 0) (hpP : Pf T = Pf 0) :
    ∫ t in (0 : ℝ)..T, Pf t = g.P0 * T ∧
      ∫ t in (0 : ℝ)..T, g.K0 * Real.sin (δ t - u t) = g.P0 * T := by
  have cδ : Continuous δ := continuous_iff_continuousAt.mpr fun t => (hδ t).continuousAt
  have cω : Continuous ω := continuous_iff_continuousAt.mpr fun t => (hωd t).continuousAt
  have cP : Continuous Pf := continuous_iff_continuousAt.mpr fun t => (hPf t).continuousAt
  have i1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hδ t)
    (cω.intervalIntegrable 0 T)
  have i2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hωd t)
    ((by fun_prop : Continuous fun t => (g.P0 - Pf t - g.D * ω t) / g.M).intervalIntegrable 0 T)
  have i3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hPf t)
    ((by fun_prop : Continuous fun t =>
      g.ωc * (g.K0 * Real.sin (δ t - u t) - Pf t)).intervalIntegrable 0 T)
  rw [hpδ, sub_self] at i1
  rw [hpω, sub_self] at i2
  rw [hpP, sub_self] at i3
  have iP : IntervalIntegrable Pf MeasureTheory.volume 0 T := cP.intervalIntegrable 0 T
  have iw : IntervalIntegrable (fun t => g.D * ω t) MeasureTheory.volume 0 T :=
    (cω.intervalIntegrable 0 T).const_mul g.D
  have iS : IntervalIntegrable (fun t => g.K0 * Real.sin (δ t - u t)) MeasureTheory.volume 0 T :=
    (by fun_prop : Continuous fun t => g.K0 * Real.sin (δ t - u t)).intervalIntegrable 0 T
  have hA : ∫ t in (0 : ℝ)..T, (g.P0 - Pf t - g.D * ω t) = 0 := by
    rw [intervalIntegral.integral_div, div_eq_zero_iff, or_iff_left hM] at i2
    exact i2
  have hB : ∫ t in (0 : ℝ)..T, (g.P0 - Pf t - g.D * ω t) =
      g.P0 * T - (∫ t in (0 : ℝ)..T, Pf t) - g.D * ∫ t in (0 : ℝ)..T, ω t := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub iP) iw,
      intervalIntegral.integral_sub intervalIntegrable_const iP, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul]
    simp only [smul_eq_mul, sub_zero]
    ring
  have hC : (∫ t in (0 : ℝ)..T, g.K0 * Real.sin (δ t - u t)) - ∫ t in (0 : ℝ)..T, Pf t = 0 := by
    rw [intervalIntegral.integral_const_mul, mul_eq_zero, or_iff_right hω,
      intervalIntegral.integral_sub iS iP] at i3
    exact i3
  rw [i1] at hB
  constructor
  · linarith
  · linarith

/-- Along a `T`-periodic solution of the forced three-state model `fieldU` with a continuous
grid-angle signal `u`, the averaged filtered power and the averaged electrical power both equal
`P₀`: `∫₀ᵀ P_f = P₀ T` and `∫₀ᵀ K₀ sin(δ − u) = P₀ T`. -/
@[tmio TM, powerlib_domain] theorem periodic_time_averages (hM : g.M ≠ 0) (hω : g.ωc ≠ 0)
    {u : ℝ → ℝ} (hu : Continuous u) {x : ℝ → State 3} {T : ℝ}
    (hx : ∀ t, HasDerivAt x (g.fieldU (u t) (x t)) t) (hp : x T = x 0) :
    ∫ t in (0 : ℝ)..T, x t 2 = g.P0 * T ∧
      ∫ t in (0 : ℝ)..T, g.K0 * Real.sin (x t 0 - u t) = g.P0 * T := by
  have hc : ∀ (i : Fin 3) (t : ℝ), HasDerivAt (fun τ => x τ i) (g.fieldU (u t) (x t) i) t :=
    fun i t => (EuclideanSpace.proj i : State 3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hx t)
  refine g.periodic_time_averages_coord hM hω hu (fun t => by simpa [fieldU] using hc 0 t)
    (fun t => by simpa [fieldU] using hc 1 t) (fun t => by simpa [fieldU_apply_two] using hc 2 t)
    (by rw [hp]) (by rw [hp]) (by rw [hp])

end VSMLPF

/-! ## The VSM + power-filter family -/

namespace VSMLPF

/-! ### Implementation evidence (private) -/

@[tmio TM, powerlib_domain] private theorem mem_den_flow_iff {m : Model} {P : Flow.Property} :
    m ∈ family.den (.flow P) ↔ P.holds m.g.field m.point :=
  Spectral.mem_den_flow_iff_shift (f := fun m : Model => m.g.field) (pt := Model.point)
    family_isAutonomous

@[tmio M, powerlib_domain] private theorem fderiv_point (m : Model) :
    fderiv ℝ m.g.field m.point =
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (m.g.jacobian m.δ) := by
  rw [m.g.fderiv_field]
  simp [Model.point]

/-- Positive `M, D, ω_c`, a balanced angle, a positive synchronizing coefficient and the
fast-filter Routh condition place a model in local exponential stability (strict 3×3
Routh–Hurwitz conditions of the Jacobian at the selected point). -/
@[tmio TM, powerlib_domain] theorem mem_den_locallyExponentiallyStable (m : Model)
    (hM : 0 < m.g.M) (hD : 0 < m.g.D) (hω : 0 < m.g.ωc) (hb : m.g.K0 * Real.sin m.δ = m.g.P0)
    (hK : 0 < m.K) (hf : m.K < m.g.D * m.g.ωc + m.g.D ^ 2 / m.g.M) :
    connection% (m ∈ family.den (.flow .locallyExponentiallyStable)) := by
  unfold TMIO.Statement
  rw [(connection_proof% mem_den_flow_iff)]
  change LocallyExponentiallyStable m.g.field m.point
  refine Criteria.locallyExponentiallyStable_of_jacobian_fin_three (m.g.jacobian m.δ)
    m.g.contDiff_field ((m.field_point_eq_zero_iff hM.ne' hω.ne').mpr hb) (fderiv_point m) ?_ ?_ ?_
  · rw [trace_jacobian, neg_div]
    have : 0 < m.g.D / m.g.M := div_pos hD hM
    linarith
  · rw [det_jacobian, neg_div]
    exact neg_neg_of_pos (div_pos (mul_pos hω hK) hM)
  · rw [trace_jacobian, det_jacobian, principalMinorSum_jacobian]
    have key := mul_lt_mul_of_pos_left hf (div_pos hω hM)
    have e1 : (-m.g.D / m.g.M - m.g.ωc) * (m.g.D * m.g.ωc / m.g.M) =
        -(m.g.ωc / m.g.M * (m.g.D * m.g.ωc + m.g.D ^ 2 / m.g.M)) := by ring
    have e2 : -(m.g.ωc * (m.g.K0 * Real.cos m.δ)) / m.g.M = -(m.g.ωc / m.g.M * m.K) := by
      unfold Model.K; ring
    rw [e1, e2]
    linarith

@[tmio TM, powerlib_domain] private theorem unstable_of {m : Model} (hp : Meets m .physical) (hb : Meets m .balanced)
    (hs : Meets m .destabilizing) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  unfold TMIO.Statement
  rw [(connection_proof% mem_den_flow_iff)]
  change Unstable m.g.field m.point
  obtain ⟨hM, hD, hwc⟩ := hp
  have heq := (m.field_point_eq_zero_iff hM.ne' hwc.ne').mpr hb
  rcases hs with hs | hK
  · have hgap : (-(m.g.jacobian m.δ).trace) * Criteria.principalMinorSum (m.g.jacobian m.δ) <
        -(m.g.jacobian m.δ).det := by
      rw [trace_jacobian, det_jacobian, principalMinorSum_jacobian]
      have key := mul_lt_mul_of_pos_left hs (div_pos hwc hM)
      have e1 : -(-m.g.D / m.g.M - m.g.ωc) * (m.g.D * m.g.ωc / m.g.M) =
          m.g.ωc / m.g.M * (m.g.D * m.g.ωc + m.g.D ^ 2 / m.g.M) := by ring
      have e2 : -(-(m.g.ωc * (m.g.K0 * Real.cos m.δ)) / m.g.M) = m.g.ωc / m.g.M * m.K := by
        unfold Model.K; ring
      rw [e1, e2]
      linarith
    obtain ⟨s, hs, hre⟩ := Criteria.exists_cubic_root_re_pos_of_gap hgap
    refine Dynamics.unstable_of_characteristic_root_re_pos (m.g.jacobian m.δ) m.g.contDiff_field heq
      (fderiv_point m) (s := s) ?_ hre
    rw [Criteria.det_characteristicMatrix_fin_three']
    exact hs
  · refine Criteria.unstable_of_jacobian_det _ m.g.contDiff_field heq (fderiv_point m) ?_
    rw [show ((-1 : ℝ) ^ 3) = -1 by norm_num, neg_one_mul, neg_lt_zero, det_jacobian]
    exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hwc hK)) hM

/-! ### Soundness of the translation -/

/-- The whole requirement language is inconsistent: a positive synchronizing coefficient below
the fast-filter bound has no destabilizing sign. -/
@[tmio M, powerlib_domain] theorem realize_univ :
    connection% (TMIO.realize Meets Set.univ = ∅) := by
  unfold powerlib.TMIO.Statement
  refine Spectral.realize_univ_eq_empty_of_forall fun m h => ?_
  have h1 : 0 < m.K := h .synchronizing
  have h2 : m.K < m.g.D * m.g.ωc + m.g.D ^ 2 / m.g.M := h .fastFilter
  rcases (h .destabilizing : Meets m .destabilizing) with h3 | h3 <;> linarith

/-- Every translation of the VSM + power-filter family is sound: the three-state Routh–Hurwitz
conditions of the Jacobian at the selected point prove the local sentences, a destabilizing sign
proves instability (a characteristic root or a real eigenvalue in the open right half plane),
and passivity holds without requirement. -/
@[tmio TM, powerlib_domain] theorem chain_le_semantics :
    connection% (∀ P, family.chain P ≤ family.semantics P) := by
  unfold powerlib.TMIO.Statement
  refine Spectral.chain_le_semantics_of_localTable_same
    (Rs := {.balanced, .physical, .synchronizing, .fastFilter})
    (Ru := {.balanced, .physical, .destabilizing}) (fun s => ?_) realize_univ (fun m hm => ?_)
    (fun m hm => ?_) family_isAutonomous.den_passive
  · rcases s with P | _ | _
    · cases P <;> rfl
    · rfl
    · rfl
  · rw [(connection_proof% TMIO.mem_realize)] at hm
    obtain ⟨hM, hD, hω⟩ : Meets m .physical := hm .physical (by simp)
    exact mem_den_locallyExponentiallyStable m hM hD hω (hm .balanced (by simp))
      (hm .synchronizing (by simp)) (hm .fastFilter (by simp))
  · rw [(connection_proof% TMIO.mem_realize)] at hm
    exact mem_den_flow_iff.mpr ((mem_den_flow_iff.mp (unstable_of (hm .physical (by simp)) (hm .balanced (by simp))
      (hm .destabilizing (by simp)))))

/-- Within positive inertia, damping and filter bandwidth, local exponential stability is
translated exactly: a model with `M, D, ω_c > 0` is locally exponentially stable at
`(δ*, 0, P₀)` exactly when the angle is balanced with `0 < K < D ω_c + D²/M`. Converse
linearization: local exponential stability of the `C¹` field forces an equilibrium whose Jacobian
satisfies the strict 3×3 Routh–Hurwitz conditions. -/
@[tmio TM, powerlib_domain] theorem exactUnder_locallyExponentiallyStable :
    connection% (family.ExactUnder {.physical} (.flow .locallyExponentiallyStable)) := by
  unfold powerlib.TMIO.Statement
  refine Spectral.exactUnder_les_of_jacobian (fun m P => mem_den_flow_iff) {.physical}
    (fun m => m.g.jacobian m.δ) (fun m _ hm => ?_) (fun m _ => m.g.contDiff_field)
    (fun m _ => fderiv_point m) fun m hI heq hH => ?_
  · rw [(connection_proof% TMIO.mem_realize)] at hm
    obtain ⟨hM, hD, hω⟩ : Meets m .physical := hm .physical (by simp [family, translate])
    exact mem_den_locallyExponentiallyStable m hM hD hω
      (hm .balanced (by simp [family, translate])) (hm .synchronizing (by simp [family, translate]))
      (hm .fastFilter (by simp [family, translate]))
  have hp : Meets m .physical := (TMIO.mem_realize _ _ _).mp hI .physical rfl
  obtain ⟨hM, hD, hω⟩ := hp
  rw [m.field_point_eq_zero_iff hM.ne' hω.ne'] at heq
  -- the cubic Routh criterion on `M s³ + (D + M ω_c) s² + D ω_c s + ω_c K`
  rw [Criteria.isHurwitz_iff_of_coeffs_cubic _ hM (a2 := m.g.D + m.g.M * m.g.ωc)
    (a1 := m.g.D * m.g.ωc) (a0 := m.g.ωc * m.K) (by rw [trace_jacobian]; field_simp; ring)
    (principalMinorSum_jacobian _ _) (by rw [det_jacobian]; rfl)] at hH
  obtain ⟨-, h0, hg⟩ := hH
  have hK : 0 < m.K := pos_of_mul_pos_right h0 hω.le
  have hf : m.K < m.g.D * m.g.ωc + m.g.D ^ 2 / m.g.M := by
    refine lt_of_mul_lt_mul_left ?_ (mul_pos hM hω).le
    rw [show m.g.M * m.g.ωc * (m.g.D * m.g.ωc + m.g.D ^ 2 / m.g.M) =
      (m.g.D + m.g.M * m.g.ωc) * (m.g.D * m.g.ωc) by field_simp; ring]
    linarith
  rw [(connection_proof% TMIO.mem_realize)]
  rintro q (rfl | rfl | rfl | rfl)
  · exact heq
  · exact ⟨hM, hD, hω⟩
  · exact hK
  · exact hf

/-! ### Members -/

/-- A slow filter, `D ω_c + D²/M < K`, places a balanced model with positive `M, D, ω_c` in
instability (a characteristic root crosses into the open right half plane). -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable (m : Model) (hM : 0 < m.g.M) (hD : 0 < m.g.D)
    (hω : 0 < m.g.ωc) (hb : m.g.K0 * Real.sin m.δ = m.g.P0)
    (hs : m.g.D * m.g.ωc + m.g.D ^ 2 / m.g.M < m.K) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  exact mem_den_flow_iff.mpr ((mem_den_flow_iff.mp (unstable_of ⟨hM, hD, hω⟩ hb (Or.inl hs))))

/-- A negative synchronizing coefficient places a balanced model with positive `M, D, ω_c` in
instability (a positive real eigenvalue). -/
@[tmio TM, powerlib_domain] theorem mem_den_unstable_of_K_neg (m : Model) (hM : 0 < m.g.M)
    (hD : 0 < m.g.D) (hω : 0 < m.g.ωc) (hb : m.g.K0 * Real.sin m.δ = m.g.P0) (hK : m.K < 0) :
    connection% (m ∈ family.den (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  exact mem_den_flow_iff.mpr ((mem_den_flow_iff.mp (unstable_of ⟨hM, hD, hω⟩ hb (Or.inr hK))))

variable {g : VSMLPF}

/-- The model read about its loading angle `δ₀ = arcsin(P₀/K₀)`. -/
def atLoading (g : VSMLPF) : Model := ⟨g, g.δ0⟩

/-- The model read about the second equilibrium angle `π − δ₀`. -/
def atAntiLoading (g : VSMLPF) : Model := ⟨g, Real.pi - g.δ0⟩

@[tmio M, simp, powerlib_domain] theorem atLoading_K (g : VSMLPF) : (atLoading g).K = g.K := rfl

/-- The loading point `(δ₀, 0, P₀)` is an equilibrium when `|P₀| ≤ K₀`.
Static evidence on the model, not a connection conclusion. -/
@[tmio M, powerlib_domain] theorem field_equilibrium (hM : g.M ≠ 0) (hω : g.ωc ≠ 0) (hK0 : 0 < g.K0)
    (h : |g.P0| ≤ g.K0) : g.field (atLoading g).point = 0 :=
  ((atLoading g).field_point_eq_zero_iff hM hω).mpr
    (by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq, Meets,
      Model.K, K, atLoading] using g.sin_δ0 hK0 h)

@[tmio M, powerlib_domain] private theorem fast_iff (hp : g.Pos) :
    connection% (atLoading g ∈ TMIO.realize Meets {.fastFilter} ↔ g.K / g.D - g.D / g.M < g.ωc) := by
  simp only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq, VSMLPF.Meets, VSMLPF.Model.K, VSMLPF.atLoading, VSMLPF.K]
  apply Iff.symm
  change g.K / g.D - g.D / g.M < g.ωc ↔ g.K < g.D * g.ωc + g.D ^ 2 / g.M
  have hM := hp.M; have hD := hp.D
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hD]
  constructor <;> intro h' <;> nlinarith [div_mul_cancel₀ (g.D ^ 2) hM.ne',
    show g.D / g.M * g.D = g.D ^ 2 / g.M by ring]

/-- At the principal loading angle, the destabilizing requirement is exactly the slow-filter
threshold: `cos (arcsin _) ≥ 0` excludes the negative-synchronization branch. -/
@[tmio M, powerlib_domain] private theorem slow_iff (hp : g.Pos) :
    connection% (atLoading g ∈ TMIO.realize Meets {.destabilizing} ↔
      g.ωc < g.K / g.D - g.D / g.M) := by
  have hK : 0 ≤ g.K := by
    simpa only [K, δ0] using mul_nonneg hp.K0.le (Real.cos_arcsin_nonneg (g.P0 / g.K0))
  simp only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq,
    Meets, atLoading, Model.K]
  change (g.D * g.ωc + g.D ^ 2 / g.M < g.K ∨ g.K < 0) ↔
    g.ωc < g.K / g.D - g.D / g.M
  rw [or_iff_left (not_lt.mpr hK)]
  apply Iff.symm
  have hM := hp.M; have hD := hp.D
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hD]
  constructor <;> intro h' <;> nlinarith [div_mul_cancel₀ (g.D ^ 2) hM.ne',
    show g.D / g.M * g.D = g.D ^ 2 / g.M by ring]

/-- `ω_c > K/D − D/M` ⇒ the loading equilibrium is locally exponentially stable. -/
@[tmio TM, powerlib_domain] theorem locallyExponentiallyStable (hp : g.Pos) (h : |g.P0| < g.K0)
    (hω : g.K / g.D - g.D / g.M < g.ωc) :
    connection% (atLoading g ∈ family.den (.flow .locallyExponentiallyStable)) :=
  mem_den_locallyExponentiallyStable _ hp.M hp.D hp.ωc ((by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq, VSMLPF.Meets, VSMLPF.Model.K, VSMLPF.K, VSMLPF.atLoading] using (g.sin_δ0 hp.K0 h.le))) ((by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq, VSMLPF.Meets, VSMLPF.Model.K, VSMLPF.K, VSMLPF.atLoading] using (g.K_pos hp.K0 h)))
    (((show g.K / g.D - g.D / g.M < g.ωc ↔ g.K < g.D * g.ωc + g.D ^ 2 / g.M from by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq, VSMLPF.Meets, VSMLPF.Model.K, VSMLPF.atLoading, VSMLPF.K] using (fast_iff hp).symm)).mp hω)

/-- `ω_c < K/D − D/M` ⇒ the loading equilibrium is unstable (a characteristic root crosses
into the open right half-plane). -/
@[tmio TM, powerlib_domain] theorem unstable (hp : g.Pos) (h : |g.P0| < g.K0)
    (hω : g.ωc < g.K / g.D - g.D / g.M) :
    connection% (atLoading g ∈ family.den (.flow .unstable)) := by
  refine unstable_of ⟨hp.M, hp.D, hp.ωc⟩ ?_ ?_
  · simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq,
      Meets, Model.K, K, atLoading] using g.sin_δ0 hp.K0 h.le
  · simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq]
      using (slow_iff hp).mpr hω

/-- Exact stability boundary: the loading equilibrium is locally exponentially stable iff
`K < D ω_c + D²/M`; on the boundary `K = D ω_c + D²/M` itself it is not (the Jacobian has a purely
imaginary pair).  Since `K = K₀ cos δ₀` decreases with load, light load is the dangerous side.
The forward direction is the exactness `exactUnder_locallyExponentiallyStable`. -/
@[tmio TM, powerlib_domain] theorem locallyExponentiallyStable_iff (hp : g.Pos)
    (h : |g.P0| < g.K0) :
    connection% (atLoading g ∈ family.den (.flow .locallyExponentiallyStable) ↔
      atLoading g ∈ {m : Model | m.K < m.g.D * m.g.ωc + m.g.D ^ 2 / m.g.M}) := by
  have hex := exactUnder_locallyExponentiallyStable
  unfold powerlib.TMIO.Statement at hex ⊢
  constructor
  · intro hs
    have hm := (Spectral.exactUnder_iff_forall.mp hex (atLoading g)
      ((TMIO.mem_realize _ _ _).mpr fun q hq => by
        rw [Set.mem_singleton_iff.mp hq]; exact ⟨hp.M, hp.D, hp.ωc⟩)).mpr hs
    exact (TMIO.mem_realize _ _ _).mp hm .fastFilter (by simp [family, translate])
  · intro hK
    exact locallyExponentiallyStable hp h (((show g.K / g.D - g.D / g.M < g.ωc ↔ g.K < g.D * g.ωc + g.D ^ 2 / g.M from by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq, VSMLPF.Meets, VSMLPF.Model.K, VSMLPF.atLoading, VSMLPF.K] using (fast_iff hp).symm)).mpr hK)

/-- The second equilibrium `(π − δ₀, 0, P₀)` is unstable (a positive real eigenvalue) for every
positive `M, D, ω_c` and `|P₀| < K₀`. -/
@[tmio TM, powerlib_domain] theorem unstable_atAntiLoading (hp : g.Pos) (h : |g.P0| < g.K0) :
    connection% (atAntiLoading g ∈ family.den (.flow .unstable)) := by
  exact mem_den_unstable_of_K_neg _ hp.M hp.D hp.ωc
    (SpecialFunctions.mul_sin_pi_sub_arcsin_div h.le hp.K0)
    (mul_neg_of_pos_of_neg hp.K0 (SpecialFunctions.cos_pi_sub_arcsin_div_neg h hp.K0))

/-! ### Instability away from equilibrium -/

/-- An unbalanced model: `M = ω_c = P₀ = 1`, `D = K₀ = 0`, `δ* = 0`. -/
def offEquilibrium : Model := ⟨⟨1, 0, 1, 1, 0⟩, 0⟩

/-- A point that is not an equilibrium is unstable: the solution through it leaves it. -/
@[tmio TM, powerlib_domain] theorem offEquilibrium_mem_den_unstable :
    connection% (offEquilibrium ∈ family.den (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  refine Spectral.mem_den_unstable_of_ne_zero (fun m P => mem_den_flow_iff)
    offEquilibrium.g.contDiff_field fun h => ?_
  rw [offEquilibrium.field_point_eq_zero_iff (by norm_num [offEquilibrium])
    (by norm_num [offEquilibrium])] at h
  simp [offEquilibrium] at h

/-- The instability translation is sound but not exact: every non-equilibrium point is unstable,
while the translation asks for a balanced angle. -/
@[tmio TM, powerlib_domain] theorem not_exact_unstable :
    connection% (¬ family.Exact (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  exact Spectral.not_exact_of_witness offEquilibrium_mem_den_unstable (q := .balanced)
    (by simp [family, translate]) (by simp [family, Meets, offEquilibrium])

/-! ### Boundary witness: negative inertia and damping -/

/-- A model with negative inertia, damping and synchronizing coefficient: `M = D = K₀ = −1`,
`ω_c = 1`, `P₀ = 0`, at `δ* = 0`. -/
def negativeInertia : Model := ⟨⟨-1, -1, 1, 0, -1⟩, 0⟩

/-- The negative-inertia model is locally exponentially stable: its Jacobian has `tr = −2`,
`det = −1` and `tr · Σ₂ = −2 < det` (strict 3×3 Routh–Hurwitz). -/
@[tmio TM, powerlib_domain] theorem negativeInertia_mem_den_locallyExponentiallyStable :
    connection% (negativeInertia ∈ family.den (.flow .locallyExponentiallyStable)) := by
  unfold powerlib.TMIO.Statement
  refine mem_den_flow_iff.mpr (Criteria.locallyExponentiallyStable_of_jacobian_fin_three _
    negativeInertia.g.contDiff_field ((negativeInertia.field_point_eq_zero_iff
      (by norm_num [negativeInertia]) (by norm_num [negativeInertia])).mpr
      (by simp [negativeInertia])) (fderiv_point negativeInertia) ?_ ?_ ?_)
  · rw [trace_jacobian]
    norm_num [negativeInertia]
  · rw [det_jacobian]
    norm_num [negativeInertia]
  · rw [trace_jacobian, det_jacobian, principalMinorSum_jacobian]
    norm_num [negativeInertia]

/-- Without positive inertia, damping and bandwidth the local exponential translation is sound
but not exact: the negative-inertia model is locally exponentially stable. -/
@[tmio TM, powerlib_domain] theorem not_exact_locallyExponentiallyStable :
    connection% (¬ family.Exact (.flow .locallyExponentiallyStable)) := by
  unfold powerlib.TMIO.Statement
  exact Spectral.not_exact_of_witness negativeInertia_mem_den_locallyExponentiallyStable
    (q := .physical) (by simp [family, translate])
    (by norm_num [family, Meets, negativeInertia])

/-! ### The local asymptotic and Lyapunov translations -/

/-- Without positive inertia, damping and bandwidth the local asymptotic translation is sound but
not exact (the negative-inertia model). -/
@[tmio TM, powerlib_domain] theorem not_exact_locallyAsymptoticallyStable :
    connection% (¬ family.Exact (.flow .locallyAsymptoticallyStable)) := by
  unfold powerlib.TMIO.Statement
  exact Spectral.not_exact_of_les_witness negativeInertia_mem_den_locallyExponentiallyStable
    (Or.inr rfl) (q := .physical) (by simp [family, translate])
    (by norm_num [family, Meets, negativeInertia])

/-- Without positive inertia, damping and bandwidth the Lyapunov translation is sound but not
exact (the negative-inertia model). -/
@[tmio TM, powerlib_domain] theorem not_exact_lyapunovStable :
    connection% (¬ family.Exact (.flow .lyapunovStable)) := by
  unfold powerlib.TMIO.Statement
  exact Spectral.not_exact_of_les_witness negativeInertia_mem_den_locallyExponentiallyStable
    (Or.inl rfl) (q := .physical) (by simp [family, translate])
    (by norm_num [family, Meets, negativeInertia])

/-- A flat power curve: `M = D = ω_c = 1`, `P₀ = K₀ = 0`, `δ* = 0`. Every angle is balanced; the
field is `δ̇ = ω`, `ω̇ = −P_f − ω`, `Ṗ_f = −P_f`. -/
def flatCurve : Model := ⟨⟨1, 1, 1, 0, 0⟩, 0⟩

/-- The flat-curve VSM is Lyapunov stable: `(δ + ω − P_f)² + ω² + P_f²` does not increase
(`δ + ω − P_f` is conserved), although its synchronizing coefficient is zero. -/
@[tmio TM, powerlib_domain] theorem flatCurve_mem_den_lyapunovStable :
    connection% (flatCurve ∈ family.den (.flow .lyapunovStable)) := by
  unfold powerlib.TMIO.Statement
  rw [(connection_proof% family_isAutonomous.mem_den_flow)]
  refine Dynamics.lyapunovStable_of_inner_nonpos (by norm_num)
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) !![1, 1, -1; 0, 1, 0; 0, 0, 1])
    (fun z w hzw => ?_) fun z => ?_
  · have h0 := congrArg (fun y : State 3 => y 0) hzw
    have h1 := congrArg (fun y : State 3 => y 1) hzw
    have h2 := congrArg (fun y : State 3 => y 2) hzw
    simp only [toEuclideanCLM_apply3] at h0 h1 h2
    simp at h0 h1 h2
    exact state3_ext (by linarith) h1 h2
  · have hf0 : flatCurve.field z 0 = z 1 := by
      simp [Model.field, flatCurve, Model.point, VSMLPF.field]
    have hf1 : flatCurve.field z 1 = -z 2 - z 1 := by
      simp [Model.field, flatCurve, Model.point, VSMLPF.field]
    have hf2 : flatCurve.field z 2 = -z 2 := by
      simp [Model.field, flatCurve, Model.point, VSMLPF.field]
    simp only [PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, toEuclideanCLM_apply3,
      hf0, hf1, hf2, RCLike.inner_apply, conj_trivial]
    simp
    nlinarith [sq_nonneg (z 1 + z 2), sq_nonneg (z 1), sq_nonneg (z 2)]

/-- Within positive inertia, damping and bandwidth the Lyapunov translation is not exact: the
flat-curve VSM is physical and Lyapunov stable with a zero synchronizing coefficient. The exact
denotation in this range is `mem_den_lyapunovStable_iff_of_physical`
(`theorem/GridTiedConverter/GFM/VSMLPFFold.lean`). -/
@[tmio TM, powerlib_domain] theorem not_exactUnder_lyapunovStable :
    connection% (¬ family.ExactUnder {.physical} (.flow .lyapunovStable)) := by
  unfold powerlib.TMIO.Statement
  refine Spectral.not_exactUnder_of_witness ?_ flatCurve_mem_den_lyapunovStable
    (q := .synchronizing) (by simp [family, translate])
    (by simp [family, Meets, flatCurve, Model.K])
  rw [(connection_proof% TMIO.mem_realize)]
  intro q hq
  rw [Set.mem_singleton_iff] at hq
  subst hq
  show 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ)
  norm_num

end VSMLPF


/-! ## Second-order swing reduction: the oscillation blind zone `B = 1 − √(1 − ζ₀⁴)` -/

/-- Second-order (quasi-static filter, `ω_c → ∞`) GFM swing model at load `P ∈ [0, K₀)`:
`M δ̈ + D δ̇ = P − K₀ sin δ`, the pure sine swing model `Synchronous.SwingParams.sinusoid`. -/
abbrev swingReduced (M D P K0 : ℝ) : Synchronous.SwingParams :=
  Synchronous.SwingParams.sinusoid M D P K0

/-- Exact algebra on the second-order swing model: with `ζ₀ = D / (2√(M K₀))` the
linearization at the loading angle `δ_s = arcsin(P/K₀)` has only real eigenvalues (no
oscillatory precursor) iff `P/K₀ ≥ √(1 − ζ₀⁴)`; so the fraction of the load range `[0, K₀)`
without an oscillatory mode is `B = 1 − √(1 − ζ₀⁴)` (for `ζ₀ ≤ 1`). -/
@[tmio M, powerlib_domain] theorem swingReduced_eigenvalues_real_iff {M D P K0 : ℝ} (hM : 0 < M)
    (hK0 : 0 < K0) (hP : 0 ≤ P) (hPK : P < K0) :
    (∀ (μ : ℂ) (w : Fin 2 → ℂ), w ≠ 0 →
        ((swingReduced M D P K0).jacobian (swingReduced M D P K0).deltaS).map
          (algebraMap ℝ ℂ) *ᵥ w = μ • w → μ.im = 0) ↔
      Real.sqrt (1 - (D / (2 * Real.sqrt (M * K0))) ^ 4) ≤ P / K0 := by
  rw [Synchronous.SwingParams.eigenvalues_real_iff _ hM]
  set x := P / K0 with hx
  have hx0 : 0 ≤ x := div_nonneg hP hK0.le
  have hx1 : x < 1 := (div_lt_one hK0).mpr hPK
  rw [Synchronous.SwingParams.syncCoeff_deltaS]
  simp only [Synchronous.SwingParams.sinusoid_k₂, Synchronous.SwingParams.sinusoid_loadRatio,
    ← hx]
  change 4 * M * (K0 * Real.sqrt (1 - x ^ 2)) ≤ D ^ 2 ↔ _
  have hz : (D / (2 * Real.sqrt (M * K0))) ^ 4 = (D ^ 2 / (4 * M * K0)) ^ 2 := by
    have hs2 := Real.sq_sqrt (show 0 ≤ M * K0 by positivity)
    rw [div_pow, show (2 * Real.sqrt (M * K0)) ^ 4 = 16 * (Real.sqrt (M * K0) ^ 2) ^ 2 by ring,
      hs2, div_pow]
    ring
  rw [hz]
  set z := D ^ 2 / (4 * M * K0) with hzdef
  have hz0 : 0 ≤ z := by positivity
  have hiff1 : 4 * M * (K0 * Real.sqrt (1 - x ^ 2)) ≤ D ^ 2 ↔ Real.sqrt (1 - x ^ 2) ≤ z := by
    rw [hzdef, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  rw [hiff1]
  have hsx : 0 ≤ 1 - x ^ 2 := by nlinarith
  constructor
  · intro h
    have h2 : 1 - x ^ 2 ≤ z ^ 2 := by
      have := Real.sq_sqrt hsx; nlinarith [Real.sqrt_nonneg (1 - x ^ 2)]
    calc Real.sqrt (1 - z ^ 2) ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = x := Real.sqrt_sq hx0
  · intro h
    rcases le_or_gt (1 - z ^ 2) 0 with hle | hlt
    · have hz1 : 1 ≤ z := by nlinarith
      calc Real.sqrt (1 - x ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
        _ = 1 := Real.sqrt_one
        _ ≤ z := hz1
    · have hs := Real.sq_sqrt hlt.le
      have h2 : 1 - z ^ 2 ≤ x ^ 2 := by nlinarith [Real.sqrt_nonneg (1 - z ^ 2)]
      calc Real.sqrt (1 - x ^ 2) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = z := Real.sqrt_sq hz0

/-- The damping ratio of the second-order swing reduction at the angle `δ`
(`Criteria.dampingRatio` of its Jacobian, `ζ(δ) = D / (2√(M K₀ cos δ))`,
`Synchronous.SwingParams.dampingRatio_jacobian`) equals one exactly when `cos δ = ζ₀²`,
`ζ₀ = D / (2√(M K₀))` (`cos δ > 0`). -/
@[tmio M, powerlib_domain] theorem dampingRatio_eq_one_iff {M D P K0 δ : ℝ} (hM : 0 < M)
    (hK0 : 0 < K0) (hD : 0 ≤ D) (hc : 0 < Real.cos δ) :
    Criteria.dampingRatio ((swingReduced M D P K0).jacobian δ) = 1 ↔
      Real.cos δ = (D / (2 * Real.sqrt (M * K0))) ^ 2 := by
  rw [Synchronous.SwingParams.dampingRatio_jacobian _ hM (by simpa using mul_pos hK0 hc)]
  simp only [Synchronous.SwingParams.sinusoid_M, Synchronous.SwingParams.sinusoid_D,
    Synchronous.SwingParams.sinusoid_syncCoeff, ← mul_assoc]
  have hs1 : 0 < Real.sqrt (M * K0 * Real.cos δ) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt (M * K0) := Real.sqrt_pos.mpr (by positivity)
  rw [div_eq_one_iff_eq (by positivity), div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · intro h
    have := congrArg (· ^ 2) h
    simp only [mul_pow, Real.sq_sqrt (show 0 ≤ M * K0 * Real.cos δ by positivity)] at this
    field_simp
    nlinarith
  · intro h
    have hsq : D ^ 2 = (2 * Real.sqrt (M * K0 * Real.cos δ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (show 0 ≤ M * K0 * Real.cos δ by positivity), h]
      field_simp
    exact (pow_left_inj₀ hD (by positivity) two_ne_zero).mp hsq

/-! ## Droop + LPF (two states): no oscillatory instability -/

/-- Droop with a first-order power filter: state `(δ, P_f)`,
`δ̇ = (P₀ − P_f)/D` (`D = 1/m_p`), `Ṗ_f = ω_c (K₀ sin δ − P_f)` (the `M → 0` limit). -/
structure DroopLPF where
  D : ℝ
  ωc : ℝ
  P0 : ℝ
  K0 : ℝ

namespace DroopLPF

variable (q : DroopLPF)

def field (x : State 2) : State 2 :=
  PhasePlane.mk ((q.P0 - x 1) / q.D) (q.ωc * (q.K0 * Real.sin (x 0) - x 1))

def jacobian (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1 / q.D; q.ωc * (q.K0 * Real.cos δ), -q.ωc]

@[tmio M, powerlib_domain] theorem contDiff_field {k : WithTop ℕ∞} : ContDiff ℝ k q.field := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [field] <;> fun_prop

/-- The loop as a `DroopVSM` closed loop on an infinite bus in the synchronous frame: droop gain
`K_R = D`, filter time constant `τ_p = 1/ω_c`, `P_ref = P₀`, `ω_s = 0`, power map `K₀ sin`. -/
def droopVSM : DroopVSM := ⟨q.D, q.ωc⁻¹, q.P0, 0, fun δ => q.K0 * Real.sin δ⟩

/-- The droop + LPF field is the droop field `DroopVSM.droopField` of `droopVSM`.
Static evidence on the model, not a connection conclusion. -/
@[tmio M, powerlib_domain] theorem field_eq_droopField : q.field = q.droopVSM.droopField := by
  funext x
  refine PhasePlane.ext_iff'.2 ⟨?_, ?_⟩
  · simp only [field, droopVSM, DroopVSM.droopField, PhasePlane.mk_apply_zero]
    ring
  · simp only [field, droopVSM, DroopVSM.droopField, PhasePlane.mk_apply_one, div_inv_eq_mul]
    ring

/-- The Jacobian of droop + LPF: the `DroopVSM` Jacobian (`DroopVSM.hasFDerivAt_droopField`) of
`droopVSM`. -/
@[tmio M, powerlib_domain] theorem hasFDerivAt_field (x : State 2) :
    HasFDerivAt q.field (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (q.jacobian (x 0))) x := by
  have hJ : q.droopVSM.droopJacobian (q.K0 * Real.cos (x 0)) = q.jacobian (x 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [DroopVSM.droopJacobian, droopVSM, jacobian]
    ring
  rw [q.field_eq_droopField, ← hJ]
  exact q.droopVSM.hasFDerivAt_droopField ((Real.hasDerivAt_sin (x 0)).const_mul q.K0)


/-- Equilibria of droop + LPF: `P_f = P₀` and `K₀ sin δ = P₀`.
Static evidence on the model, not a connection conclusion. -/
@[tmio M, powerlib_domain] theorem field_eq_zero_iff (hD : q.D ≠ 0) (hω : q.ωc ≠ 0) (x : State 2) :
    q.field x = 0 ↔ x 1 = q.P0 ∧ q.K0 * Real.sin (x 0) = q.P0 := by
  constructor
  · intro h
    have e0 := congrArg (fun y : State 2 => y 0) h
    have e1 := congrArg (fun y : State 2 => y 1) h
    simp only [field, PhasePlane.mk_apply_zero, PhasePlane.mk_apply_one, PiLp.zero_apply] at e0 e1
    rw [div_eq_zero_iff, or_iff_left hD, sub_eq_zero] at e0
    rw [mul_eq_zero, or_iff_right hω, sub_eq_zero] at e1
    exact ⟨e0.symm, e1.trans e0.symm⟩
  · rintro ⟨h1, h2⟩
    refine PhasePlane.ext_iff'.2 ⟨?_, ?_⟩ <;> simp [field, h1, h2]

/-- A droop + LPF model read about a selected angle `δ*`: the operating point is `(δ*, P₀)`. -/
structure Model where
  /-- The parameters. -/
  q : DroopLPF
  /-- The selected angle `δ*`. -/
  δ : ℝ

/-- The selected point `(δ*, P₀)`. -/
def Model.point (m : Model) : State 2 := PhasePlane.mk m.δ m.q.P0

/-- The closed-loop field translated so that the selected point is the origin. -/
def Model.field (m : Model) (z : State 2) : State 2 := m.q.field (z + m.point)

/-- Static requirements on droop + LPF models. -/
inductive Requirement
  /-- Power balance at the selected angle: `K₀ sin δ* = P₀`. -/
  | balanced
  /-- Positive droop damping `D = 1/m_p` and filter bandwidth `ω_c`. -/
  | physical
  /-- Positive synchronizing coefficient `K₀ cos δ* > 0`. -/
  | synchronizing
  /-- Negative synchronizing coefficient `K₀ cos δ* < 0` (saddle). -/
  | antiSynchronizing

/-- Satisfaction of a requirement by a model. -/
def Meets (m : Model) : Requirement → Prop
  | .balanced => m.q.K0 * Real.sin m.δ = m.q.P0
  | .physical => 0 < m.q.D ∧ 0 < m.q.ωc
  | .synchronizing => 0 < m.q.K0 * Real.cos m.δ
  | .antiSynchronizing => m.q.K0 * Real.cos m.δ < 0

/-- The translation of the sentences: the local ones into balance, positivity and
synchronization; instability into balance, positivity and a negative synchronizing coefficient;
passivity into nothing; the remaining sentences into the whole, inconsistent, language. -/
def translate : Sentence → Set Requirement
  | .flow .lyapunovStable | .flow .locallyAsymptoticallyStable
  | .flow .locallyExponentiallyStable => {.balanced, .physical, .synchronizing}
  | .flow .unstable => {.balanced, .physical, .antiSynchronizing}
  | .flow _ => Set.univ
  | .passive => ∅
  | .envelope _ => Set.univ

/-- The droop + LPF family. -/
def family : Family Model Requirement 2 0 :=
  ⟨fun m => Port.System.autonomous m.field, Meets, translate⟩

@[tmio M, powerlib_domain] theorem family_isAutonomous : family.IsAutonomous Model.field :=
  fun _ => rfl

/-! ### The swing reading -/

/-- The swing parameters of the loop: inertia `M = D/ω_c`, damping `D`, mechanical power `P₀` and
the power curve `K₀ sin δ` (`k₁ = k₃ = 0`). -/
def swingParams : Synchronous.SwingParams := .sinusoid (q.D / q.ωc) q.D q.P0 q.K0

/-- A droop + LPF model read as the swing model of its parameters at the same angle. -/
def Model.toSwing (m : Model) : Synchronous.Swing.Model := ⟨m.q.swingParams, m.δ⟩

/-- **Large-signal equivalence** (`D, ω_c ≠ 0`). In the coordinates `(δ, ω) = (δ, (P₀ − P_f)/D)`
(`DroopVSM.affineCoord_apply`) the droop + LPF field is the swing field of `swingParams`, i.e. the
conservative field `PhasePlane.Conservative.field (D/ω_c) D (K₀ sin − P₀)`
(`Synchronous.SwingParams.field_eq_conservative`): the loop is the swing equation
`(D/ω_c) δ̈ + D δ̇ = P₀ − K₀ sin δ`. This is the infinite-bus case of the droop–VSM equivalence
(`field_eq_droopField`, `DroopVSM.vsmField_eq_transport`, `DroopVSM.vsmField_infiniteBus`).
Static evidence on the model, not a connection conclusion. -/
@[tmio M, powerlib_domain] theorem swingField_eq_transport (hD : q.D ≠ 0) (hω : q.ωc ≠ 0) :
    q.swingParams.field =
      Dynamics.transportField (q.droopVSM.coord hD) q.droopVSM.offset q.field := by
  rw [q.field_eq_droopField, ← q.droopVSM.vsmField_eq_transport hD (inv_ne_zero hω),
    q.droopVSM.vsmField_infiniteBus q.K0 rfl rfl]
  rw [swingParams, div_eq_inv_mul]
  rfl

/-- The coordinate change maps the operating point to the swing model's. -/
@[tmio M, powerlib_domain] private theorem affineCoord_point (m : Model) (hD : m.q.D ≠ 0) :
    Dynamics.affineCoord (m.q.droopVSM.coord hD) m.q.droopVSM.offset m.point =
      m.toSwing.point := by
  rw [DroopVSM.affineCoord_apply m.q.droopVSM hD]
  refine PhasePlane.ext_iff'.2 ⟨?_, ?_⟩ <;>
    simp [Model.point, Model.toSwing, Synchronous.Swing.Model.point, droopVSM]

/-- With nonzero droop gain and bandwidth a droop + LPF model satisfies exactly the sentences of
its swing reading (`swingField_eq_transport` and `Spectral.mem_den_flow_iff_of_hub_transport`). A
comparison of the two semantics connections at the two members. -/
@[tmio TM, powerlib_domain] theorem mem_den_iff_swing (m : Model) (hD : m.q.D ≠ 0) (hω : m.q.ωc ≠ 0)
    (s : Sentence) :
    connection% (m ∈ family.den s ↔ m.toSwing ∈ Synchronous.Swing.family.den s) := by
  unfold powerlib.TMIO.Statement
  refine Spectral.mem_den_iff_of_flow (g := Model.toSwing) family_isAutonomous
    Synchronous.Swing.family_isAutonomous (fun P => ?_) s
  exact Spectral.mem_den_flow_iff_of_hub_transport (f := fun m : Model => m.q.field)
    (pt := Model.point) (φ := fun y : Synchronous.Swing.Model => y.p.field)
    (ψ := Synchronous.Swing.Model.point) (g := Model.toSwing)
    (fun _ _ => Spectral.mem_den_flow_iff_shift (f := fun m : Model => m.q.field)
      (pt := Model.point) family_isAutonomous)
    (fun _ _ => Spectral.mem_den_flow_iff_shift (f := fun y : Synchronous.Swing.Model => y.p.field)
      (pt := Synchronous.Swing.Model.point) Synchronous.Swing.family_isAutonomous)
    _ _ (m.q.swingField_eq_transport hD hω) (affineCoord_point m hD).symm P

@[tmio TM, powerlib_domain] private theorem den_iff_swing {m : Model} (hp : Meets m .physical) (s : Sentence) :
    connection% (m ∈ family.den s ↔ m.toSwing ∈ Synchronous.Swing.family.den s) := by
  change m ∈ family.den s ↔ m.toSwing ∈ Synchronous.Swing.family.den s
  have h := mem_den_iff_swing m hp.1.ne' hp.2.ne' s
  unfold powerlib.TMIO.Statement at h
  exact h

/-- The balance requirement of the swing reading in the loop's terms. -/
@[tmio M, powerlib_domain] private theorem swing_meets_balanced_iff (m : Model) :
    connection% (m.toSwing ∈ TMIO.realize Synchronous.Swing.Meets {.balanced} ↔
      m.q.K0 * Real.sin m.δ = m.q.P0) := by
  simp only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq]
  simp [Synchronous.Swing.Meets, Model.toSwing, swingParams]

/-- The inertia requirement of the swing reading in the loop's terms. -/
@[tmio M, powerlib_domain] private theorem swing_meets_inertia_iff (m : Model) :
    connection% (m.toSwing ∈ TMIO.realize Synchronous.Swing.Meets {.inertia} ↔
      0 < m.q.D / m.q.ωc) := by
  simp only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq]
  simp [Synchronous.Swing.Meets, Model.toSwing, swingParams]

/-- The damping requirement of the swing reading in the loop's terms. -/
@[tmio M, powerlib_domain] private theorem swing_meets_damped_iff (m : Model) :
    connection% (m.toSwing ∈ TMIO.realize Synchronous.Swing.Meets {.damped} ↔ 0 < m.q.D) := by
  simp only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq]
  simp [Synchronous.Swing.Meets, Model.toSwing, swingParams]

/-- The synchronizing requirement of the swing reading in the loop's terms. -/
@[tmio M, powerlib_domain] private theorem swing_meets_synchronizing_iff (m : Model) :
    connection% (m.toSwing ∈ TMIO.realize Synchronous.Swing.Meets {.synchronizing} ↔
      0 < m.q.K0 * Real.cos m.δ) := by
  simp only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq]
  simp [Synchronous.Swing.Meets, Model.toSwing, swingParams]

/-- The destabilizing requirement of the swing reading in the loop's terms. -/
@[tmio M, powerlib_domain] private theorem swing_meets_destabilizing_iff (m : Model) :
    connection% (m.toSwing ∈ TMIO.realize Synchronous.Swing.Meets {.destabilizing} ↔
      m.q.K0 * Real.cos m.δ < 0 ∨ m.q.D < 0) := by
  simp only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq]
  simp [Synchronous.Swing.Meets, Model.toSwing, swingParams]

@[tmio M, powerlib_domain] private theorem physical_of {m : Model} {A : Set Requirement} (hA : .physical ∈ A)
    (hm : m ∈ TMIO.realize Meets A) :
    connection% (m ∈ TMIO.realize Meets {.physical}) :=
  TMIO.realize_antitone Meets (Set.singleton_subset_iff.mpr hA) hm

/-- Positive droop gain and bandwidth give the swing reading positive inertia. -/
@[tmio M, powerlib_domain] private theorem toSwing_mem_inertia {m : Model} (hm : m ∈ TMIO.realize Meets {.physical}) :
    connection% (m.toSwing ∈ TMIO.realize Synchronous.Swing.Meets {.inertia}) := by
  change m.toSwing ∈ TMIO.realize Synchronous.Swing.Meets {.inertia}
  have hp : Meets m .physical := by
    simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using physical_of (Set.mem_singleton _) hm
  rw [(connection_proof% TMIO.mem_realize)]
  intro r hr
  rw [Set.mem_singleton_iff] at hr
  subst hr
  exact (show Synchronous.Swing.Meets m.toSwing .inertia ↔ 0 < m.q.D / m.q.ωc from
    by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using
      swing_meets_inertia_iff m).mpr (div_pos hp.1 hp.2)

/-- Within positive droop gain and bandwidth the local requirements are those of the swing
reading. -/
@[tmio M, powerlib_domain] private theorem realize_local_iff {m : Model} (hp : Meets m .physical) :
    connection% (m ∈ TMIO.realize Meets {.balanced, .physical, .synchronizing} ↔
      m.toSwing ∈ TMIO.realize Synchronous.Swing.Meets
        {.balanced, .inertia, .damped, .synchronizing}) := by
  change m ∈ TMIO.realize Meets {.balanced, .physical, .synchronizing} ↔
        m.toSwing ∈ TMIO.realize Synchronous.Swing.Meets
          {.balanced, .inertia, .damped, .synchronizing}
  have hb : Synchronous.Swing.Meets m.toSwing .balanced ↔ m.q.K0 * Real.sin m.δ = m.q.P0 :=
    by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using
      swing_meets_balanced_iff m
  have hI : Synchronous.Swing.Meets m.toSwing .inertia ↔ 0 < m.q.D / m.q.ωc :=
    by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using
      swing_meets_inertia_iff m
  have hd : Synchronous.Swing.Meets m.toSwing .damped ↔ 0 < m.q.D :=
    by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using
      swing_meets_damped_iff m
  have hs : Synchronous.Swing.Meets m.toSwing .synchronizing ↔ 0 < m.q.K0 * Real.cos m.δ :=
    by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using
      swing_meets_synchronizing_iff m
  simp only [TMIO.mem_realize, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, hb, hI, hd, hs]
  exact ⟨fun h => ⟨h.1, div_pos hp.1 hp.2, hp.1, h.2.2⟩, fun h => ⟨h.1, hp, h.2.2.2⟩⟩

/-- Within positive droop gain and bandwidth the instability requirements give the swing
reading's. -/
@[tmio M, powerlib_domain] private theorem realize_unstable_toSwing {m : Model}
    (hm : m ∈ TMIO.realize Meets {.balanced, .physical, .antiSynchronizing}) :
    connection% (m.toSwing ∈ TMIO.realize Synchronous.Swing.Meets {.balanced, .inertia, .destabilizing}) := by
  change m.toSwing ∈ TMIO.realize Synchronous.Swing.Meets {.balanced, .inertia, .destabilizing}
  have hb : Synchronous.Swing.Meets m.toSwing .balanced ↔ m.q.K0 * Real.sin m.δ = m.q.P0 :=
    by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using
      swing_meets_balanced_iff m
  have hI : Synchronous.Swing.Meets m.toSwing .inertia ↔ 0 < m.q.D / m.q.ωc :=
    by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using
      swing_meets_inertia_iff m
  have hs : Synchronous.Swing.Meets m.toSwing .destabilizing ↔
      m.q.K0 * Real.cos m.δ < 0 ∨ m.q.D < 0 :=
    by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using
      swing_meets_destabilizing_iff m
  simp only [TMIO.mem_realize, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, hb, hI, hs] at hm ⊢
  obtain ⟨h1, hp, h3⟩ := hm
  exact ⟨h1, div_pos hp.1 hp.2, Or.inl h3⟩

/-- The whole requirement language is inconsistent: the synchronizing coefficient cannot be
both positive and negative. -/
@[tmio M, powerlib_domain] theorem realize_univ :
    connection% (TMIO.realize Meets Set.univ = ∅) := by
  unfold powerlib.TMIO.Statement
  refine Spectral.realize_univ_eq_empty_of Requirement.synchronizing
    Requirement.antiSynchronizing fun m h1 h2 => ?_
  have h1 : 0 < m.q.K0 * Real.cos m.δ := h1
  have h2 : m.q.K0 * Real.cos m.δ < 0 := h2
  linarith

/-- Every translation of the droop + LPF family is sound: within `D, ω_c > 0` its requirements
are those of its swing reading (`mem_den_iff_swing`, `Synchronous.Swing.chain_le_semantics`). -/
@[tmio TM, powerlib_domain] theorem chain_le_semantics :
    connection% (∀ P, family.chain P ≤ family.semantics P) := by
  unfold powerlib.TMIO.Statement
  have hsw := Synchronous.Swing.chain_le_semantics
  unfold powerlib.TMIO.Statement at hsw
  have hsound := Family.chain_le_semantics_iff.mp hsw
  have hS : TMIO.realize family.meets {.balanced, .physical, .synchronizing} ⊆
      family.den (.flow .locallyExponentiallyStable) :=
    Spectral.realize_subset_den_of_hub (F := family) (G := Synchronous.Swing.family) Model.toSwing
      (fun _ hm => (realize_local_iff (by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using physical_of (by simp) hm)).mp hm)
      (fun _ hm => (den_iff_swing (by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using physical_of (by simp) hm) _).mpr)
      (hsound (.flow .locallyExponentiallyStable))
  have hU : TMIO.realize family.meets {.balanced, .physical, .antiSynchronizing} ⊆
      family.den (.flow .unstable) :=
    Spectral.realize_subset_den_of_hub (F := family) (G := Synchronous.Swing.family) Model.toSwing
      (fun _ hm => realize_unstable_toSwing hm)
      (fun _ hm => (den_iff_swing (by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using physical_of (by simp) hm) _).mpr) (hsound (.flow .unstable))
  refine Spectral.chain_le_semantics_of_localTable_same (fun s => ?_) realize_univ hS hU
    family_isAutonomous.den_passive
  rcases s with P | _ | _
  · cases P <;> rfl
  · rfl
  · rfl

/-- Within positive droop damping and filter bandwidth, local exponential stability is translated
exactly: a model with `D, ω_c > 0` is locally exponentially stable at `(δ*, P₀)` exactly when the
angle is balanced and synchronizing (`K₀ cos δ* > 0`). Converse linearization: local exponential
stability of the `C¹` field forces an equilibrium with a Hurwitz Jacobian
(`tr = −ω_c`, `det = ω_c K₀ cos δ* / D`). Proved on the swing reading
(`Synchronous.Swing.exactUnder_locallyExponentiallyStable`, `Spectral.exactUnder_of_hub`). -/
@[tmio TM, powerlib_domain] theorem exactUnder_locallyExponentiallyStable :
    connection% (family.ExactUnder {.physical} (.flow .locallyExponentiallyStable)) := by
  unfold powerlib.TMIO.Statement
  have hsw := Synchronous.Swing.exactUnder_locallyExponentiallyStable
  unfold powerlib.TMIO.Statement at hsw
  exact Spectral.exactUnder_of_hub (F := family) (G := Synchronous.Swing.family) Model.toSwing
    (fun _ hm => toSwing_mem_inertia hm)
    (fun _ hm => den_iff_swing (by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using physical_of (Set.mem_singleton _) hm) _)
    (fun _ hm => realize_local_iff (by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using physical_of (Set.mem_singleton _) hm)) hsw

/-- The model read about its loading angle `arcsin(P₀/K₀)`. -/
def atLoading : Model := ⟨q, Real.arcsin (q.P0 / q.K0)⟩

/-- The model read about the second equilibrium angle `π − arcsin(P₀/K₀)`. -/
def atAntiLoading : Model := ⟨q, Real.pi - Real.arcsin (q.P0 / q.K0)⟩

/-- For every `D, ω_c, K₀ > 0` and `|P₀| < K₀` the loading equilibrium of droop + LPF is
locally exponentially stable (`tr J = −ω_c < 0`, `det J = ω_c K / D > 0`): no Hopf boundary. -/
@[tmio TM, powerlib_domain] theorem locallyExponentiallyStable (hD : 0 < q.D) (hω : 0 < q.ωc)
    (hK0 : 0 < q.K0) (h : |q.P0| < q.K0) :
    connection% (q.atLoading ∈ family.den (.flow .locallyExponentiallyStable)) := by
  unfold powerlib.TMIO.Statement
  have hm := Synchronous.Swing.mem_den_locallyExponentiallyStable q.atLoading.toSwing
    (div_pos hD hω) hD
    ((show Synchronous.Swing.Meets q.atLoading.toSwing .balanced ↔
        q.atLoading.q.K0 * Real.sin q.atLoading.δ = q.atLoading.q.P0 from
      by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using
        swing_meets_balanced_iff q.atLoading).mpr
      (SpecialFunctions.mul_sin_arcsin_div h.le hK0))
    ((show Synchronous.Swing.Meets q.atLoading.toSwing .synchronizing ↔
        0 < q.atLoading.q.K0 * Real.cos q.atLoading.δ from
      by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using
        swing_meets_synchronizing_iff q.atLoading).mpr
      (mul_pos hK0 (SpecialFunctions.cos_arcsin_div_pos h hK0)))
  unfold powerlib.TMIO.Statement at hm
  exact (den_iff_swing ⟨hD, hω⟩ _).mpr hm

/-- The second equilibrium `(π − arcsin(P₀/K₀), P₀)` of droop + LPF is a saddle, hence unstable
(`D, ω_c, K₀ > 0`, `|P₀| < K₀`). -/
@[tmio TM, powerlib_domain] theorem unstable_atAntiLoading (hD : 0 < q.D) (hω : 0 < q.ωc)
    (hK0 : 0 < q.K0) (h : |q.P0| < q.K0) :
    connection% (q.atAntiLoading ∈ family.den (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  have hm := Synchronous.Swing.mem_den_unstable q.atAntiLoading.toSwing (div_pos hD hω)
    ((show Synchronous.Swing.Meets q.atAntiLoading.toSwing .balanced ↔
        q.atAntiLoading.q.K0 * Real.sin q.atAntiLoading.δ = q.atAntiLoading.q.P0 from
      by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using
        swing_meets_balanced_iff q.atAntiLoading).mpr
      (SpecialFunctions.mul_sin_pi_sub_arcsin_div h.le hK0))
    (by simpa [Model.toSwing, swingParams, atAntiLoading]
      using mul_neg_of_pos_of_neg hK0 (SpecialFunctions.cos_pi_sub_arcsin_div_neg h hK0))
  unfold powerlib.TMIO.Statement at hm
  exact (den_iff_swing ⟨hD, hω⟩ _).mpr hm

/-! ### Instability away from equilibrium -/

/-- An unbalanced model: `D = ω_c = P₀ = 1`, `K₀ = 0`, `δ* = 0`. -/
def offEquilibrium : Model := ⟨⟨1, 1, 1, 0⟩, 0⟩

/-- A point that is not an equilibrium is unstable: the solution through it leaves it. Its swing
reading (`M = D/ω_c = 1`) is unbalanced, `K₀ sin 0 = 0 ≠ 1 = P₀`
(`Synchronous.Swing.mem_den_unstable_of_not_balanced`, `mem_den_iff_swing`). -/
@[tmio TM, powerlib_domain] theorem offEquilibrium_mem_den_unstable :
    connection% (offEquilibrium ∈ family.den (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  have hs := Synchronous.Swing.mem_den_unstable_of_not_balanced offEquilibrium.toSwing
    (by norm_num [offEquilibrium, Model.toSwing, swingParams])
    (by norm_num [offEquilibrium, Model.toSwing, swingParams])
  unfold powerlib.TMIO.Statement at hs
  exact (den_iff_swing (by norm_num [Meets, offEquilibrium]) _).mpr hs

/-- The instability translation is sound but not exact: every non-equilibrium point is unstable,
while the translation asks for a balanced angle. -/
@[tmio TM, powerlib_domain] theorem not_exact_unstable :
    connection% (¬ family.Exact (.flow .unstable)) := by
  unfold powerlib.TMIO.Statement
  have hmem := offEquilibrium_mem_den_unstable
  unfold powerlib.TMIO.Statement at hmem
  exact Spectral.not_exact_of_witness hmem (q := Requirement.balanced)
    (by simp [family, translate]) (by simp [family, Meets, offEquilibrium])

/-! ### Boundary witness: negative damping -/

/-- A droop model with negative damping and synchronizing coefficient: `D = K₀ = −1`,
`ω_c = 1`, `P₀ = 0`, at `δ* = 0`. -/
def negativeDamping : Model := ⟨⟨-1, 1, 0, -1⟩, 0⟩

/-- The negative-damping model is locally exponentially stable: its Jacobian has `tr = −1` and
`det = ω_c K₀ cos δ* / D = 1` (its swing reading is `Synchronous.Swing.negativeInertia`). -/
@[tmio TM, powerlib_domain] theorem negativeDamping_mem_den_locallyExponentiallyStable :
    connection% (negativeDamping ∈ family.den (.flow .locallyExponentiallyStable)) := by
  unfold powerlib.TMIO.Statement
  have hm := Synchronous.Swing.negativeInertia_mem_den_locallyExponentiallyStable
  have hr := mem_den_iff_swing negativeDamping (by norm_num [negativeDamping])
    (by norm_num [negativeDamping]) (.flow .locallyExponentiallyStable)
  unfold powerlib.TMIO.Statement at hm hr
  have he : negativeDamping.toSwing = Synchronous.Swing.negativeInertia := by
    norm_num [negativeDamping, Model.toSwing, swingParams, Synchronous.SwingParams.sinusoid,
      Synchronous.Swing.negativeInertia]
  rw [hr, he]
  exact hm

/-- Without positive damping and bandwidth the local exponential translation is sound but not
exact: the negative-damping model is locally exponentially stable. -/
@[tmio TM, powerlib_domain] theorem not_exact_locallyExponentiallyStable :
    connection% (¬ family.Exact (.flow .locallyExponentiallyStable)) := by
  unfold powerlib.TMIO.Statement
  have hmem := negativeDamping_mem_den_locallyExponentiallyStable
  unfold powerlib.TMIO.Statement at hmem
  exact Spectral.not_exact_of_witness hmem (q := Requirement.physical)
    (by simp [family, translate]) (by norm_num [family, Meets, negativeDamping])

/-! ### The local asymptotic and Lyapunov translations -/

/-- The droop + LPF energy relative to `δ₀`: `(P₀ − P_f)² / (2 D ω_c) + U(δ)` with
`U(δ) = ∫_{δ₀}^{δ} (K₀ sin − P₀) = K₀ (cos δ₀ − cos δ) − P₀ (δ − δ₀)`: the energy of the swing
equation `(D/ω_c) δ̈ + D δ̇ = P₀ − K₀ sin δ` (`energy_eq_conservative`). -/
def energy (δ₀ : ℝ) (x : State 2) : ℝ :=
  (q.P0 - x 1) ^ 2 / (2 * q.D * q.ωc) +
    (q.K0 * (Real.cos δ₀ - Real.cos (x 0)) - q.P0 * (x 0 - δ₀))

/-- The energy is the conservative energy `PhasePlane.Conservative.energy` with mass `D/ω_c` and
the swing potential `U = swingParams.potential δ₀` (`U' = K₀ sin − P₀`,
`Synchronous.SwingParams.hasDerivAt_potential`) in the coordinates `(δ, (P₀ − P_f)/D)` of
`swingField_eq_transport` (`D ≠ 0`). Solutions of the loop are mapped to solutions of the
conservative field (`Dynamics.isIntegralCurveOn_transport`,
`Synchronous.SwingParams.field_eq_conservative`), so along them the energy balance
`Ė = −D ω² = −(P₀ − P_f)²/D` and its decay for `D ≥ 0` are
`PhasePlane.Conservative.energy_hasDerivWithinAt` and `PhasePlane.Conservative.energy_antitone`.
Static evidence on the model, not a connection conclusion. -/
@[tmio M, powerlib_domain] theorem energy_eq_conservative (hD : q.D ≠ 0) (δ₀ : ℝ) :
    q.energy δ₀ = PhasePlane.Conservative.energy (q.D / q.ωc) (q.swingParams.potential δ₀) ∘
      Dynamics.affineCoord (q.droopVSM.coord hD) q.droopVSM.offset := by
  funext x
  rw [Function.comp_apply, DroopVSM.affineCoord_apply q.droopVSM hD]
  simp only [energy, PhasePlane.Conservative.energy, PhasePlane.Conservative.separableEnergy,
    PhasePlane.mk_apply_zero, PhasePlane.mk_apply_one, Synchronous.SwingParams.potential,
    swingParams, Synchronous.SwingParams.sinusoid, droopVSM, sub_zero]
  rcases eq_or_ne q.ωc 0 with hω | hω
  · simp only [hω, mul_zero, div_zero, zero_mul, zero_div, zero_add]
    ring
  · field_simp
    ring

/-- At a balanced fold angle (`cos δ* = 0`) the energy at `(δ* + s, P₀)` is `−P₀ (s − sin s)`.
Static evidence on the model, not a connection conclusion. -/
@[tmio M, powerlib_domain] theorem energy_fold {δ₀ : ℝ} (hb : q.K0 * Real.sin δ₀ = q.P0)
    (hcos : Real.cos δ₀ = 0) (s : ℝ) :
    q.energy δ₀ (PhasePlane.mk (δ₀ + s) q.P0) = -q.P0 * (s - Real.sin s) := by
  simp only [energy, PhasePlane.mk_apply_zero, PhasePlane.mk_apply_one, sub_self]
  rw [Real.cos_add, hcos, ← hb]
  simp
  ring

/-- Within positive droop damping and bandwidth the local asymptotic translation is exact: a
model with `D, ω_c > 0` is locally asymptotically stable at `(δ*, P₀)` exactly when the angle is
balanced and synchronizing (`K₀ cos δ* > 0`). The linearization does not decide `K₀ cos δ* = 0`,
the model's structure does: a vanishing power curve has a continuum of equilibria, and at a fold
the energy `(P₀ − P_f)²/(2 D ω_c) + U(δ)`, dissipated at the rate `(P₀ − P_f)²/D`, is
`−P₀ (s − sin s)` at `(δ* + s, P₀)` (`energy_fold`), below its value at the operating point on
one side. Proved once on the swing reading
(`Synchronous.Swing.exactUnder_locallyAsymptoticallyStable`, `Spectral.exactUnder_of_hub`). -/
@[tmio TM, powerlib_domain] theorem exactUnder_locallyAsymptoticallyStable :
    connection% (family.ExactUnder {.physical} (.flow .locallyAsymptoticallyStable)) := by
  unfold powerlib.TMIO.Statement
  have hsw := Synchronous.Swing.exactUnder_locallyAsymptoticallyStable
  unfold powerlib.TMIO.Statement at hsw
  exact Spectral.exactUnder_of_hub (F := family) (G := Synchronous.Swing.family) Model.toSwing
    (fun _ hm => toSwing_mem_inertia hm)
    (fun _ hm => den_iff_swing (by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using physical_of (Set.mem_singleton _) hm) _)
    (fun _ hm => realize_local_iff (by simpa only [TMIO.Statement, TMIO.mem_realize, Set.mem_singleton_iff, forall_eq] using physical_of (Set.mem_singleton _) hm)) hsw

/-- Within positive droop damping and bandwidth, Lyapunov stability of `(δ*, P₀)` holds exactly
at a balanced angle that is synchronizing (`K₀ cos δ* > 0`) or has a vanishing power curve
(`K₀ = 0`, where `δ − P_f/(D ω_c)` is conserved and `P_f` decays). A negative synchronizing
coefficient is a saddle, and a fold is unstable: below the level of the operating point the
dissipated energy keeps the solution, and there `P₀ ((P₀ − P_f)/ω_c + D δ)` grows at the rate
`P₀² (1 − cos(δ − δ*))`. Proved once on the swing reading
(`Synchronous.Swing.mem_den_lyapunovStable_iff_of_inertia`). -/
@[tmio TM, powerlib_domain] theorem mem_den_lyapunovStable_iff_of_physical (m : Model) (hD : 0 < m.q.D)
    (hω : 0 < m.q.ωc) :
    connection% (m ∈ family.den (.flow .lyapunovStable) ↔
      m ∈ {m : Model | m.q.K0 * Real.sin m.δ = m.q.P0 ∧
        (0 < m.q.K0 * Real.cos m.δ ∨ m.q.K0 = 0)}) := by
  unfold powerlib.TMIO.Statement
  have hiff := Synchronous.Swing.mem_den_lyapunovStable_iff_of_inertia m.toSwing (div_pos hD hω)
  unfold powerlib.TMIO.Statement at hiff
  rw [(connection_proof% den_iff_swing ⟨hD, hω⟩), hiff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  simp only [Model.toSwing, swingParams, Synchronous.SwingParams.sinusoid_Pe,
    Synchronous.SwingParams.sinusoid_syncCoeff, Synchronous.SwingParams.sinusoid_Pm,
    Synchronous.SwingParams.sinusoid_D, Synchronous.SwingParams.sinusoid_k₂]
  constructor
  · rintro ⟨hb, (⟨-, hK⟩ | ⟨hK0, -⟩)⟩
    exacts [⟨hb, Or.inl hK⟩, ⟨hb, Or.inr hK0⟩]
  · rintro ⟨hb, (hK | hK0)⟩
    exacts [⟨hb, Or.inl ⟨hD.le, hK⟩⟩, ⟨hb, Or.inr ⟨hK0, hD⟩⟩]

/-- Without positive damping and bandwidth the local asymptotic translation is sound but not
exact (the negative-damping model). -/
@[tmio TM, powerlib_domain] theorem not_exact_locallyAsymptoticallyStable :
    connection% (¬ family.Exact (.flow .locallyAsymptoticallyStable)) := by
  unfold powerlib.TMIO.Statement
  have hmem := negativeDamping_mem_den_locallyExponentiallyStable
  unfold powerlib.TMIO.Statement at hmem
  exact Spectral.not_exact_of_les_witness hmem (Or.inr rfl) (q := Requirement.physical)
    (by simp [family, translate]) (by norm_num [family, Meets, negativeDamping])

/-- Without positive damping and bandwidth the Lyapunov translation is sound but not exact (the
negative-damping model). -/
@[tmio TM, powerlib_domain] theorem not_exact_lyapunovStable :
    connection% (¬ family.Exact (.flow .lyapunovStable)) := by
  unfold powerlib.TMIO.Statement
  have hmem := negativeDamping_mem_den_locallyExponentiallyStable
  unfold powerlib.TMIO.Statement at hmem
  exact Spectral.not_exact_of_les_witness hmem (Or.inl rfl) (q := Requirement.physical)
    (by simp [family, translate]) (by norm_num [family, Meets, negativeDamping])

/-- A vanishing power curve: `D = ω_c = 1`, `P₀ = K₀ = 0`, `δ* = 0`. -/
def flatCurve : Model := ⟨⟨1, 1, 0, 0⟩, 0⟩

/-- Within positive damping and bandwidth the Lyapunov translation is not exact: the flat-curve
droop loop is Lyapunov stable with a zero synchronizing coefficient. -/
@[tmio TM, powerlib_domain] theorem not_exactUnder_lyapunovStable :
    connection% (¬ family.ExactUnder {.physical} (.flow .lyapunovStable)) := by
  have hmem := mem_den_lyapunovStable_iff_of_physical flatCurve one_pos one_pos
  unfold powerlib.TMIO.Statement at hmem ⊢
  refine Spectral.not_exactUnder_of_witness (x := flatCurve) (q := Requirement.synchronizing)
    ((TMIO.mem_realize _ _ _).mpr fun r hr => ?_) (hmem.mpr ⟨by simp [flatCurve], Or.inr rfl⟩)
    (by simp [family, translate]) (by simp [family, Meets, flatCurve])
  rw [Set.mem_singleton_iff] at hr
  subst hr
  exact ⟨one_pos, one_pos⟩

end DroopLPF

end powerlib.GFM
