import theorem.GridTiedConverter.GFM.FullModel.TimeScale

/-! # The 13-state grid-forming converter: the Jacobian in closed form and the explicit `ε*`

Model boundary.
The 13-state model of `theorem/GridTiedConverter/GFM/FullModel/Basic.lean` (state order
`(i, v_c, i_g, ξ, ζ, δ, Δω, Q_f)` in dq components, system frame for the plant, controller frame
for the integrators, currents out of the converter positive, export-positive per-unit power),
with Q–V droop `E = E₀ − n_q (Q_f − Q_ref)`. Continuous time, autonomous, no input; free real
parameters. Level: the Jacobian matrix of the field at an arbitrary state, and the explicit bound
`ε*` of the time-scale transfer of `theorem/GridTiedConverter/GFM/FullModel/TimeScale.lean`
written with it; no new behavioural statement.

Source: GFM counterpart study, full-order model note (t5, the fast and slow rows); the blocks of
the Jacobian on a quasi-steady graph, Kokotović–Khalil–O'Reilly, *Singular Perturbation Methods
in Control* (1986), §2.1 and Ch. 2 (the explicit `ε* = 1/(2c + 1)` of the composite Lyapunov
function).

Results.
* `Params.convRow_eq_ej`, `Params.currentIntRow_eq_ej`, `Params.voltageIntRow_eq_ej`: the fast
  rows are affine in `e^{jδ}` (filter row) and `e^{−jδ}` (integrator rows);
  `Params.hasDerivAt_fast_delta`: the angle derivative of the fast rows is `Params.deltaRows`;
  `Params.hasDerivAt_slow`: the slow rows along any direction (`Params.slowJac`);
  `Params.fastRows_shift_eq`: the fast rows do not depend on `Δω`, nor on `Q_f` without droop;
  `Params.phasors_qssState`: the phasors of the quasi-steady state.
* `Params.sum_fastBlock_mul`: `fastBlock δ` acting on a realified complex vector is `fastMatrix δ`
  acting on it; `Params.det_smul_one_sub_fastBlock_nonneg`: `det (r • 1 − fastBlock δ) ≥ 0` (a
  squared modulus: `r • 1 − fastBlock δ` is the real form of `r • 1 − fastMatrix δ`,
  `SingularPerturbation.realify_scalar_ofReal_sub`, `SingularPerturbation.det_realify`).
* `Params.qfRows`, `Params.hasDerivAt_fast_qf`: the `Q_f` derivatives of the five complex fast
  rows, through the droop EMF only (`−n_q K_pc K_pv e^{jδ}/L_f`, `0`, `0`, `−n_q K_pv`, `−n_q`).
* `Params.jacobianClosed`: the closed-form `13 × 13` matrix — fast–fast block `fastBlock δ`,
  fast rows against `(δ, Δω, Q_f)` the real and imaginary parts of `deltaRows`, `0`, `qfRows`,
  slow rows `slowJac` — and `Params.jacobian_eq_jacobianClosed`: it is the Jacobian of the field
  at every state (`LinearAlgebra.hasDerivAt_line_apply` and uniqueness of derivatives).
* `Params.epsStar_eq_closed`: the explicit `ε*` of the time-scale transfer
  (`Params.epsStar`, `FullModel.mem_den_LES_of_lt_epsStar`) is Kokotović's bound
  `SingularPerturbation.graphEpsStar` for the closed-form Jacobian at the quasi-steady state
  `qssState δ* 0 Q*` (itself closed form, `Params.phasors_qssState`), the Lyapunov matrices `P₀`
  of `reducedJacobian δ* Q*` and `P₂` of `fastBlock δ*`.
-/

noncomputable section
namespace powerlib.GFM.FullModel
open Complex ComplexConjugate Matrix
open powerlib.Dynamics (State)

/-! ### Directional derivatives of the 13-state field -/

@[tmio T, powerlib_foundation] private theorem hasDerivAt_ej_add (δ : ℝ) :
    HasDerivAt (fun t : ℝ => ej (δ + t)) (I * ej δ) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_add δ).ofReal_comp).mul_const I
  have h2 := h.cexp
  simp only [ej, id] at h2 ⊢
  convert h2 using 1
  simp; ring

@[tmio T, powerlib_foundation] private theorem hasDerivAt_ej_neg_add (δ : ℝ) :
    HasDerivAt (fun t : ℝ => ej (-(δ + t))) (-(I * ej (-δ))) 0 := by
  have h := ((((hasDerivAt_id (0 : ℝ)).const_add δ).neg).ofReal_comp).mul_const I
  have h2 := h.cexp
  simp only [ej, id] at h2 ⊢
  convert h2 using 1
  simp [Pi.neg_apply]; ring

@[tmio T, powerlib_foundation] private theorem add_smul_single_apply (x : State 13) (t : ℝ)
    (j i : Fin 13) :
    (x + t • EuclideanSpace.single j (1 : ℝ)) i = x i + t * (if i = j then 1 else 0) := by
  simp [PiLp.single_apply]

namespace Params

variable (p : Params)

/-- The filter row is affine in `e^{jδ}`:
`L_f i̇ = e^{jδ}(K_pc K_pv E + K_pc K_iv ζ + K_ic ξ) + K_pc (a_g i_g + a_v v_c) − (K_pc + R_f) i`,
`a_g = k_ff − K_pv Z_v`, `a_v = −K_pv + k_dv jω₀C_f`. -/
@[tmio M, powerlib_domain] theorem convRow_eq_ej (y : State 13) :
    p.convRow y = (ej (y 10) * (p.Kpc * (p.Kpv * (p.emf (y 12) : ℂ) + p.Kiv * voltageInt y) +
      p.Kic * currentInt y) + p.Kpc * ((p.kff - p.Kpv * p.Zv) * lineCurrent y +
        (-p.Kpv + p.kdv * (p.Bf * I)) * capVoltage y) - (p.Kpc + p.Rf) * convCurrent y) / p.Lf := by
  have hne : ej (y 10) ≠ 0 := Complex.exp_ne_zero _
  have he' : ej (-y 10) = (ej (y 10))⁻¹ := by simp [ej, Complex.exp_neg]
  simp only [convRow, uBridge, uCtrl, iRef, vRef, Zf_eq, he']
  field_simp
  ring

/-- The current-integrator row is affine in `e^{−jδ}`. -/
@[tmio M, powerlib_domain] theorem currentIntRow_eq_ej (y : State 13) :
    p.currentIntRow y = p.Kpv * (p.emf (y 12) : ℂ) + p.Kiv * voltageInt y +
      ej (-y 10) * ((p.kff - p.Kpv * p.Zv) * lineCurrent y +
        (-p.Kpv + p.kdv * (p.Bf * I)) * capVoltage y - convCurrent y) := by
  simp only [currentIntRow, iRef, vRef]
  ring

/-- The voltage-integrator row is affine in `e^{−jδ}`. -/
@[tmio M, powerlib_domain] theorem voltageIntRow_eq_ej (y : State 13) :
    p.voltageIntRow y =
      (p.emf (y 12) : ℂ) - ej (-y 10) * (p.Zv * lineCurrent y + capVoltage y) := by
  simp only [voltageIntRow, vRef]
  ring

/-- The angle derivatives of the five complex fast rows. -/
def deltaRows (x : State 13) : Fin 5 → ℂ :=
  ![I * ej (x 10) * (p.Kpc * (p.Kpv * (p.emf (x 12) : ℂ) + p.Kiv * voltageInt x) +
      p.Kic * currentInt x) / p.Lf, 0, 0,
    -(I * ej (-x 10)) * ((p.kff - p.Kpv * p.Zv) * lineCurrent x +
      (-p.Kpv + p.kdv * (p.Bf * I)) * capVoltage x - convCurrent x),
    I * ej (-x 10) * (p.Zv * lineCurrent x + capVoltage x)]

@[tmio M, powerlib_domain] private theorem phasors_shift (x : State 13) (t : ℝ) {j : Fin 13}
    (hj : 10 ≤ j.val) :
    convCurrent (x + t • EuclideanSpace.single j 1) = convCurrent x ∧
      capVoltage (x + t • EuclideanSpace.single j 1) = capVoltage x ∧
      lineCurrent (x + t • EuclideanSpace.single j 1) = lineCurrent x ∧
      currentInt (x + t • EuclideanSpace.single j 1) = currentInt x ∧
      voltageInt (x + t • EuclideanSpace.single j 1) = voltageInt x := by
  have h : ∀ i : Fin 13, i.val < 10 → (x + t • EuclideanSpace.single j (1 : ℝ)) i = x i := by
    intro i hi
    rw [add_smul_single_apply, ite_eq_right_iff.mpr (fun h => by rw [h] at hi; omega), mul_zero,
      add_zero]
  simp only [convCurrent, capVoltage, lineCurrent, currentInt, voltageInt, phasor]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [h _ (by decide), h _ (by decide)]

/-- The angle derivative of the fast rows of the 13-state field. -/
@[tmio M, powerlib_domain] theorem hasDerivAt_fast_delta (x : State 13) (a : Fin 5) :
    HasDerivAt (fun t : ℝ => p.fastRows (x + t • EuclideanSpace.single 10 1) a)
      (p.deltaRows x a) 0 := by
  have hi := fun t => (phasors_shift x t (j := 10) (by decide)).1
  have hv := fun t => (phasors_shift x t (j := 10) (by decide)).2.1
  have hg := fun t => (phasors_shift x t (j := 10) (by decide)).2.2.1
  have hξ := fun t => (phasors_shift x t (j := 10) (by decide)).2.2.2.1
  have hζ := fun t => (phasors_shift x t (j := 10) (by decide)).2.2.2.2
  have h10 : ∀ t : ℝ, (x + t • EuclideanSpace.single (10 : Fin 13) (1 : ℝ)) 10 = x 10 + t := by
    intro t; rw [add_smul_single_apply]; simp
  have h12 : ∀ t : ℝ, (x + t • EuclideanSpace.single (10 : Fin 13) (1 : ℝ)) 12 = x 12 := by
    intro t; rw [add_smul_single_apply]; simp
  fin_cases a
  · simp only [fastRows, Fin.zero_eta, Matrix.cons_val_zero, convRow_eq_ej, hi, hv, hg, hξ, hζ,
      h10, h12, deltaRows]
    have h := (((hasDerivAt_ej_add (x 10)).mul_const (p.Kpc * (p.Kpv * (p.emf (x 12) : ℂ) +
      p.Kiv * voltageInt x) + p.Kic * currentInt x)).add_const (p.Kpc * ((p.kff - p.Kpv * p.Zv) *
        lineCurrent x + (-p.Kpv + p.kdv * (p.Bf * I)) * capVoltage x) -
          (p.Kpc + p.Rf) * convCurrent x)).div_const (p.Lf : ℂ)
    convert h using 1
    · funext t; ring
  · simp only [fastRows, deltaRows]
    have : ∀ t : ℝ, p.capRow (x + t • EuclideanSpace.single 10 1) = p.capRow x := fun t => by
      simp only [capRow, (hi t), (hv t), (hg t)]
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, this]
    exact hasDerivAt_const _ _
  · simp only [fastRows, deltaRows]
    have : ∀ t : ℝ, p.lineRow (x + t • EuclideanSpace.single 10 1) = p.lineRow x := fun t => by
      simp only [lineRow, (hv t), (hg t)]
    simp only [Fin.reduceFinMk, Matrix.cons_val, this]
    exact hasDerivAt_const _ _
  · simp only [fastRows, Fin.reduceFinMk, Matrix.cons_val, currentIntRow_eq_ej, hi, hv, hg, hζ,
      h10, h12, deltaRows]
    have h := ((hasDerivAt_ej_neg_add (x 10)).mul_const ((p.kff - p.Kpv * p.Zv) * lineCurrent x +
      (-p.Kpv + p.kdv * (p.Bf * I)) * capVoltage x - convCurrent x)).const_add
        (p.Kpv * (p.emf (x 12) : ℂ) + p.Kiv * voltageInt x)
    convert h using 1
  · simp only [fastRows, Fin.reduceFinMk, Matrix.cons_val, voltageIntRow_eq_ej, hv, hg, h10, h12,
      deltaRows]
    have h := ((hasDerivAt_ej_neg_add (x 10)).mul_const (p.Zv * lineCurrent x +
      capVoltage x)).const_sub (p.emf (x 12) : ℂ)
    convert h using 1
    ring

/-- The fast rows of the 13-state field do not depend on `Δω`, nor on `Q_f` without droop. -/
@[tmio M, powerlib_domain] theorem fastRows_shift_eq (x : State 13) (t : ℝ) {j : Fin 13}
    (hj : j = 11 ∨ (j = 12 ∧ p.nq = 0)) :
    p.fastRows (x + t • EuclideanSpace.single j 1) = p.fastRows x := by
  have hj' : 10 ≤ j.val := by rcases hj with rfl | ⟨rfl, -⟩ <;> decide
  obtain ⟨hi, hv, hg, hξ, hζ⟩ := phasors_shift x t hj'
  have h10 : (x + t • EuclideanSpace.single j (1 : ℝ)) 10 = x 10 := by
    rw [add_smul_single_apply]; rcases hj with rfl | ⟨rfl, -⟩ <;> simp
  have h12 : p.emf ((x + t • EuclideanSpace.single j (1 : ℝ)) 12) = p.emf (x 12) := by
    rw [add_smul_single_apply]
    rcases hj with rfl | ⟨rfl, hnq⟩
    · simp
    · simp [emf, hnq]
  funext a
  fin_cases a <;> simp only [fastRows, convRow, uBridge, uCtrl, iRef, vRef, capRow, lineRow,
    currentIntRow, voltageIntRow, hi, hv, hg, hξ, hζ, h10, h12]

/-- The Jacobian rows of the slow coordinates `(δ, Δω, Q_f)` at `x` (`k = 0, 1, 2`), against
every coordinate `j`: `δ̇ = Δω`, `Δω̇ = (P_ref − P_e − D Δω)/M`, `Q̇_f = ω_q (Q_e − Q_f)` with
`P_e = v_d i_d + v_q i_q`, `Q_e = v_q i_d − v_d i_q`. -/
def slowJac (x : State 13) : Matrix (Fin 3) (Fin 13) ℝ := fun k j =>
  let s : Fin 13 → ℝ := fun i => if i = j then 1 else 0
  ![s 11, -(s 2 * x 4 + x 2 * s 4 + s 3 * x 5 + x 3 * s 5 + p.D * s 11) / p.M,
    p.ωq * (s 3 * x 4 + x 3 * s 4 - s 2 * x 5 - x 2 * s 5 - s 12)] k

@[tmio M, powerlib_domain] private theorem Pe_apply (x : State 13) :
    Pe x = x 2 * x 4 + x 3 * x 5 := by
  simp [Pe, Transform.pq]

@[tmio M, powerlib_domain] private theorem Qe_apply (x : State 13) :
    Qe x = x 3 * x 4 - x 2 * x 5 := by
  simp [Qe, Transform.pq]

@[tmio T, powerlib_foundation] private theorem hasDerivAt_lin_mul (a b c d : ℝ) :
    HasDerivAt (fun t : ℝ => (a + t * b) * (c + t * d)) (a * d + b * c) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).fun_mul
    (((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c)
  simp only [id, one_mul, zero_mul, add_zero] at h
  convert h using 1
  ring

/-- The slow rows of the 13-state field along any coordinate direction. -/
@[tmio M, powerlib_domain] theorem hasDerivAt_slow (x : State 13) (k : Fin 3) (j : Fin 13) :
    HasDerivAt (fun t : ℝ => p.field (x + t • EuclideanSpace.single j 1) (split.symm (.inr k)))
      (p.slowJac x k j) 0 := by
  have hc : ∀ i : Fin 13, HasDerivAt (fun t : ℝ => (x + t • EuclideanSpace.single j (1 : ℝ)) i)
      (if i = j then 1 else 0) 0 := by
    intro i
    simp only [add_smul_single_apply]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0)).const_add (x i)
  fin_cases k
  · simp only [split_symm_inr, slowJac, Fin.zero_eta, Matrix.cons_val_zero]
    exact hc 11
  · simp only [split_symm_inr, slowJac, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    change HasDerivAt (fun t : ℝ => (p.Pref - Pe (x + t • EuclideanSpace.single j (1 : ℝ)) -
      p.D * (x + t • EuclideanSpace.single j (1 : ℝ) : State 13) 11) / p.M) _ 0
    simp only [Pe_apply, add_smul_single_apply]
    have h := ((((hasDerivAt_const (0 : ℝ) p.Pref).sub
      ((hasDerivAt_lin_mul (x 2) (if (2 : Fin 13) = j then 1 else 0) (x 4)
        (if (4 : Fin 13) = j then 1 else 0)).add
      (hasDerivAt_lin_mul (x 3) (if (3 : Fin 13) = j then 1 else 0) (x 5)
        (if (5 : Fin 13) = j then 1 else 0)))).sub
      ((((hasDerivAt_id (0 : ℝ)).mul_const (if (11 : Fin 13) = j then (1 : ℝ) else 0)).const_add
        (x 11)).const_mul p.D)).div_const p.M)
    convert h using 1
    · funext t; simp only [Pi.add_apply, Pi.sub_apply, id]
    · ring
  · simp only [split_symm_inr, slowJac, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    change HasDerivAt (fun t : ℝ => p.ωq * (Qe (x + t • EuclideanSpace.single j (1 : ℝ)) -
      (x + t • EuclideanSpace.single j (1 : ℝ) : State 13) 12)) _ 0
    simp only [Qe_apply, add_smul_single_apply]
    have h := (((hasDerivAt_lin_mul (x 3) (if (3 : Fin 13) = j then 1 else 0) (x 4)
        (if (4 : Fin 13) = j then 1 else 0)).sub
      (hasDerivAt_lin_mul (x 2) (if (2 : Fin 13) = j then 1 else 0) (x 5)
        (if (5 : Fin 13) = j then 1 else 0))).sub
      (((hasDerivAt_id (0 : ℝ)).mul_const (if (12 : Fin 13) = j then (1 : ℝ) else 0)).const_add
        (x 12))).const_mul p.ωq
    convert h using 1
    · funext t; simp only [Pi.sub_apply, id]
    · ring

end Params

/-! ### Realification of the fast block -/

namespace Params

variable (p : Params)

/-- The real fast block acting on a realified complex vector is the realification of the complex
fast matrix acting on it. -/
@[tmio M, powerlib_domain] theorem sum_fastBlock_mul (δ : ℝ) (a : Fin 5) (c' : Fin 2)
    (w : Fin 5 → ℂ) :
    ∑ j : Fin 5 × Fin 2, p.fastBlock δ (a, c') j * component j.2 (w j.1) =
      component c' (∑ b, p.fastMatrix δ a b * w b) := by
  rw [Fintype.sum_prod_type]
  simp only [fastBlock_apply, Fin.sum_univ_two]
  have hc : ∀ b, component c' (p.fastMatrix δ a b * axisUnit 0) * component 0 (w b) +
      component c' (p.fastMatrix δ a b * axisUnit 1) * component 1 (w b) =
        component c' (p.fastMatrix δ a b * w b) := by
    intro b
    fin_cases c' <;> simp [component, axisUnit, Complex.mul_re, Complex.mul_im] <;> ring
  simp only [hc]
  fin_cases c'
  · simp [component, Complex.re_sum]
  · simp [component, Complex.im_sum]

/-- The determinant of `r • 1 − fastBlock δ` is a squared modulus, hence nonnegative:
`r − fastBlock δ` is the real form of `r − fastMatrix δ`
(`SingularPerturbation.realify_scalar_ofReal_sub`, `SingularPerturbation.det_realify`). -/
@[tmio M, powerlib_domain] theorem det_smul_one_sub_fastBlock_nonneg (r δ : ℝ) :
    0 ≤ (r • (1 : Matrix (Fin 5 × Fin 2) (Fin 5 × Fin 2) ℝ) - p.fastBlock δ).det := by
  rw [Matrix.smul_one_eq_diagonal, ← Matrix.scalar_apply, fastBlock,
    ← SingularPerturbation.realify_scalar_ofReal_sub, SingularPerturbation.det_realify]
  exact Complex.normSq_nonneg _

@[tmio M, powerlib_domain] theorem phasors_qssState (δ ω Qf : ℝ) :
    convCurrent (p.qssState δ ω Qf) = p.iQ δ (p.emf Qf) ∧
      capVoltage (p.qssState δ ω Qf) = p.vcQ δ (p.emf Qf) ∧
      lineCurrent (p.qssState δ ω Qf) = p.igQ δ (p.emf Qf) ∧
      currentInt (p.qssState δ ω Qf) = p.xiQ δ (p.emf Qf) ∧
      voltageInt (p.qssState δ ω Qf) = p.zeQ δ (p.emf Qf) := by
  simp [convCurrent, capVoltage, lineCurrent, currentInt, voltageInt, phasor, qssState,
    Complex.re_add_im]

end Params

namespace Params

variable (p : Params)

/-- The `Q_f` derivatives of the five complex fast rows (through the droop EMF only). -/
def qfRows (x : State 13) : Fin 5 → ℂ :=
  ![-(p.nq * p.Kpc * p.Kpv) * ej (x 10) / p.Lf, 0, 0, -(p.nq * p.Kpv), -p.nq]

/-- The `Q_f` derivative of the fast rows of the 13-state field. -/
@[tmio M, powerlib_domain] theorem hasDerivAt_fast_qf (x : State 13) (a : Fin 5) :
    HasDerivAt (fun t : ℝ => p.fastRows (x + t • EuclideanSpace.single 12 1) a)
      (p.qfRows x a) 0 := by
  have hph : ∀ t : ℝ, convCurrent (x + t • EuclideanSpace.single 12 1) = convCurrent x ∧
      capVoltage (x + t • EuclideanSpace.single 12 1) = capVoltage x ∧
      lineCurrent (x + t • EuclideanSpace.single 12 1) = lineCurrent x ∧
      currentInt (x + t • EuclideanSpace.single 12 1) = currentInt x ∧
      voltageInt (x + t • EuclideanSpace.single 12 1) = voltageInt x := by
    intro t
    simp only [convCurrent, capVoltage, lineCurrent, currentInt, voltageInt, phasor,
      PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]
    norm_num
  have h10 : ∀ t : ℝ, (x + t • EuclideanSpace.single (12 : Fin 13) (1 : ℝ)) 10 = x 10 := by
    intro t; simp
  have hE : ∀ t : ℝ, (p.emf ((x + t • EuclideanSpace.single (12 : Fin 13) (1 : ℝ)) 12) : ℂ) =
      p.emf (x 12) + t * (-p.nq : ℂ) := by
    intro t; simp [emf]; ring
  have hlin : ∀ c d : ℂ, HasDerivAt (fun t : ℝ => c + t * d) d 0 := fun c d => by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const d).const_add c
  fin_cases a
  · simp only [fastRows, Fin.zero_eta, Matrix.cons_val_zero, convRow_eq_ej, (hph _).1,
      (hph _).2.1, (hph _).2.2.1, (hph _).2.2.2.1, (hph _).2.2.2.2, h10, hE, qfRows]
    convert hlin (p.convRow x) (-(p.nq * p.Kpc * p.Kpv) * ej (x 10) / p.Lf) using 1
    funext t
    rw [convRow_eq_ej]
    ring
  · simp only [fastRows, qfRows]
    have : ∀ t : ℝ, p.capRow (x + t • EuclideanSpace.single 12 1) = p.capRow x := fun t => by
      simp only [capRow, (hph t).1, (hph t).2.1, (hph t).2.2.1]
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, this]
    exact hasDerivAt_const _ _
  · simp only [fastRows, qfRows]
    have : ∀ t : ℝ, p.lineRow (x + t • EuclideanSpace.single 12 1) = p.lineRow x := fun t => by
      simp only [lineRow, (hph t).2.1, (hph t).2.2.1]
    simp only [Fin.reduceFinMk, Matrix.cons_val, this]
    exact hasDerivAt_const _ _
  · simp only [fastRows, Fin.reduceFinMk, Matrix.cons_val, currentIntRow_eq_ej, (hph _).1,
      (hph _).2.1, (hph _).2.2.1, (hph _).2.2.2.2, h10, hE, qfRows]
    convert hlin (p.currentIntRow x) (-(p.nq * p.Kpv)) using 1
    funext t
    rw [currentIntRow_eq_ej]
    ring
  · simp only [fastRows, Fin.reduceFinMk, Matrix.cons_val, voltageIntRow_eq_ej, (hph _).2.1,
      (hph _).2.2.1, h10, hE, qfRows]
    convert hlin (p.voltageIntRow x) (-p.nq) using 1
    funext t
    rw [voltageIntRow_eq_ej]
    ring

/-- The Jacobian of the 13-state field in closed form, by blocks of `split`: the fast block
`fastBlock δ`, the fast rows against `(δ, Δω, Q_f)` (`deltaRows`, `0`, `qfRows`, real and
imaginary parts), and the slow rows `slowJac`. -/
def jacobianClosed (x : State 13) : Matrix (Fin 13) (Fin 13) ℝ := fun i j =>
  match split i, split j with
  | .inl a, .inl b => p.fastBlock (x 10) a b
  | .inl a, .inr l => component a.2 (![p.deltaRows x a.1, 0, p.qfRows x a.1] l)
  | .inr k, _ => p.slowJac x k j

/-- **The Jacobian in closed form**: at every state, the Jacobian matrix of the 13-state field is
`jacobianClosed`. -/
@[tmio M, powerlib_domain] theorem jacobian_eq_jacobianClosed (x : State 13) :
    p.jacobian x = p.jacobianClosed x := by
  ext i j
  have hJ := LinearAlgebra.hasDerivAt_line_apply (p.hasFDerivAt_jacobian x) i j
  refine hJ.unique ?_
  obtain ⟨i', rfl⟩ := split.symm.surjective i
  obtain ⟨j', rfl⟩ := split.symm.surjective j
  rcases i' with ⟨a, c'⟩ | k
  · rcases j' with b | l
    · simp only [jacobianClosed, Equiv.apply_symm_apply]
      simpa using p.hasDerivAt_fast x (a, c') b
    · simp only [jacobianClosed, Equiv.apply_symm_apply]
      simp only [p.field_split_inl]
      refine hasDerivAt_component ?_ c'
      fin_cases l
      · simpa [split_symm_inr] using p.hasDerivAt_fast_delta x a
      · have h : ∀ t : ℝ, p.fastRows (x + t • EuclideanSpace.single 11 1) a = p.fastRows x a :=
          fun t => congrFun (p.fastRows_shift_eq x t (j := 11) (Or.inl rfl)) a
        have hs : split.symm (.inr (1 : Fin 3)) = (11 : Fin 13) := by rw [split_symm_inr]; rfl
        show HasDerivAt (fun t => p.fastRows (x + t • EuclideanSpace.single
          (split.symm (Sum.inr 1)) 1) a) (![p.deltaRows x a, 0, p.qfRows x a] 1) 0
        rw [hs]
        simp only [h, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact hasDerivAt_const _ _
      · simpa [split_symm_inr] using p.hasDerivAt_fast_qf x a
  · simp only [jacobianClosed, Equiv.apply_symm_apply]
    exact p.hasDerivAt_slow x k _

/-- **The explicit `ε*` in closed form.** The bound `Params.epsStar δ* Q* P₀ P₂` of the
time-scale transfer is `SingularPerturbation.graphEpsStar` for the closed-form Jacobian
`jacobianClosed` at the quasi-steady state `qssState δ* 0 Q*`. -/
@[tmio M, powerlib_domain] theorem epsStar_eq_closed (δ Qf : ℝ) (P0 : Matrix (Fin 3) (Fin 3) ℝ)
    (P2 : Matrix (Fin 5 × Fin 2) (Fin 5 × Fin 2) ℝ) :
    p.epsStar δ Qf P0 P2 =
      SingularPerturbation.graphEpsStar split (p.jacobianClosed (p.qssState δ 0 Qf)) P0 P2 := by
  rw [epsStar, jacobian_eq_jacobianClosed]

end Params

end powerlib.GFM.FullModel
