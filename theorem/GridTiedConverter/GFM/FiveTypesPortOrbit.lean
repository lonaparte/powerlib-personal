import theorem.GridTiedConverter.GFM.FiveTypesSecondOrder
import theorem.GridTiedConverter.GFM.DVOCPump
import theorem.GridTiedConverter.GFL.Parametric.AngleModulation
import theorem.ParametricResonance.LineOrbit

/-! # The second-order orbit terms of the reduced dVOC and GFL loops

The five-types pump `θ_g` is additive, so the orbit adds exactly `Re (L N̄₂ R)_mm` to the tip
coefficient of a simple mode (`FiveTypesSecondOrder`). The dVOC and GFL loops are not Lur'e
fields: the dVOC port power `P(ψ)` is divided by the DC-link voltage `v₁`, and the GFL current
reference `i_d` (the DC-link PI output) multiplies `cos ψ` and `sin ψ` and is divided by `v₂`.
This module computes `N̄₂` for them with `LineOrbit` (derivatives along lines) and evaluates
`(L N̄₂ R)_mm` with explicit left/right eigenvectors (`LineOrbit.modal_quotient`).

* dVOC (`DVOC.Params.portField` on `(δ, v₁, x_dc)`, `E = 1`; `rows_eq_portField`), with
  `p_k = P^{(k)}(ψ₀)`: `det A₀ = −ηk_{i1}p₁/C₁` (`det_matX_portField`); `N̄₂` has three
  nonzero entries in the moments of `z_δ − ŵ` and `z_v` (`n2Mean_portField`);
  `χ̃(s) = C₁s³ + (C₁ηp₁ − p₀)s² + ηp₁(k_{p1} − p₀)s + ηk_{i1}p₁`, `l ⬝ r = −p₁λχ̃'(λ)`
  (`modal_portField`); with the forced response's `v`-row, `Γ = 1/(p₀² + C₁²ω²)`:
  `(L N̄₂ R)_mm = ¼|z_δ − ŵ|²λ((p₃ − p₂²/p₁)λ(p₀ − C₁λ)
  − 2p₁Γ(λ + ηp₁)(p₀p₂(p₀ − C₁λ) + C₁p₁²λ))/(−p₁χ̃'(λ))` (`n2_portField`). The sign of the real
  part is not fixed: with `P = K sin`, `(p₀, p₁) = (1/2, 2)`, `C₁ = 1/2`, `ω = 2` and the
  mode `λ = −1/10 + j` of a Hurwitz `χ̃`, it is `117437/238400 > 0` at
  `(η, k_{p1}, k_{i1}) = (1, 317/400, 101/500)` (`port_example_pos`) and `−86839/663200 < 0`
  at `(2, 557/800, 707/2000)` (`port_example_neg`), per unit `|z_δ − ŵ|²`.
* GFL (`gflField` on `(θ_pll, x_pll, v₂, x_dc)` at a stiff source behind `jX`;
  `rows_eq_gflField`), with `C = U cos ψ₀`, `S = U sin ψ₀`, `i₀ = i_d(q₀)`,
  `M₀ = S i₀ + i_q C`, `N₀ = C i₀ − i_q S`: `A₀` (`matX_gflField_eq`),
  `det A₀ = k_i k_iv(C² − XM₀)/C₂` (`det_matX_gflField`); `N̄₂ = gflN2` in the moments of
  `ζ_ψ = z_δ − ŵ`, `ζ_v = z_v`, `ζ_i = k_pv z_v + k_iv z_dc` (`n2Mean_gflField`);
  `χ̃ = gflChi = C₂ det(sI − A₀)`, `gflL λ ⬝ gflR λ = M₀λ²χ̃'(λ)` (`modal_gflField`) and
  `(L N̄₂ R)_mm = gflL λ ⬝ (gflN2 gflR λ)/(M₀λ²χ̃'(λ))` (`n2_gflField`). The sign of the real
  part is not fixed: with `(k_p, k_i, k_pv, k_iv, C₂) = (2, 10, 5, 5, 1)`, the mode
  `λ = −1 + 2j` of a Hurwitz `χ̃`, `ω = 4` and `|ζ_ψ| = 1` it is `2885/1352 > 0` at
  `(X, C, S, M₀, N₀) = (1/2, 1, 1/2, 1/2, 1)` (`gfl_example_pos`) and `−47058/107365 < 0` at
  `(1/4, 1/2, 1/4, 1/4, 1/2)` (`gfl_example_neg`).

Model boundary.
* Reduced loops only: stiff grid, `E = 1` frozen (dVOC; the reactive row dropped), the GFM
  frozen (GFL, a stiff source `U e^{jθ_g}` behind `jX`); the port power `P(ψ)` with three
  derivatives everywhere; an equilibrium with unit DC-link voltage; a simple mode in modal
  coordinates of `A₀`; the moments of the drive taken from the reduced loop's forced response
  (`hz`, and the `κ` relations of the GFL examples).
* The reduced loops are not the coupled modes: the value of `(L N̄₂ R)_mm` for the coupled
  five-types fields, the drive amplitude `ζ`, `s₂(m)`, `C` and `ε_F/ε₁` need the coupled modal
  vectors and are not claimed (`FiveTypesConclusions`, `Model boundary.`). The examples fix
  signs of the reduced closed forms, not of the script models.

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05) §1.3 (the LTP
`A₀ + ε Re{A₁e^{jωt}}` without the orbit's `A₂` term), §2 conclusion 4, §5 step 2; models
`DVOC.Params.rows` and `PCCPort.Params.rows`.

Results.
* dVOC: `DVOC.Params.portField`, `DVOC.Params.rows_eq_portField`,
  `DVOC.Params.contDiffAt_portField`, `DVOC.Params.hasDerivAt_portField`,
  `DVOC.Params.matX_portField` (the Jacobian is `DVOCCore.jacobian`),
  `DVOC.Params.jets_portField`, `DVOC.Params.fderiv2_portField`, `DVOC.Params.smDx_portField`,
  `DVOC.Params.d2J_portField`, `DVOC.Params.det_matX_portField`,
  `DVOC.Params.n2Mean_portField`, `DVOC.Params.modal_portField`, `DVOC.Params.n2_portField`,
  `DVOC.Params.port_example_pos`, `DVOC.Params.port_example_neg`.
* GFL: `gflField`, `rows_eq_gflField`, `contDiffAt_gflField`, `hasDerivAt_gflField`, `gflJ`,
  `matX_gflField`, `gflD1`, `gflD2`, `jets_gflField`, `fderiv2_gflField`, `smDx_gflField`,
  `d2J_gflField`, `matX_gflField_eq`, `det_matX_gflField`, `gflN2`, `n2Mean_gflField`,
  `gflChi`, `gflDChi`, `gflR`, `gflL`, `modal_gflField`, `n2_gflField`, `gfl_example_pos`,
  `gfl_example_neg`.
* `afield_eq_gflField`, `jac_eq_gflJ` — the GFL model under grid-angle variation
  (`GFL.Parametric.AngleModulation.Params.afield`, its Jacobian `jac`) is `gflField` (`gflJ`) at
  `i_q = 0`, `I_src = v_{d0} i_{d0}`, `i_ff = i_{d0}`, `C₂ = 2C/3`, `U = V₀`, `X = X_g`.

Corrections.
* Five-types §1.3, conclusion 4, §5 step 2: the printed `ε_F/ε₁` omits the orbit term
  `Re (L N̄₂ R)_mm`; for the reduced dVOC and GFL loops it is nonzero and has either sign
  (`port_example_pos`/`port_example_neg`, `gfl_example_pos`/`gfl_example_neg`), so it can
  neither be dropped nor given a fixed sign.

Family and connection conclusions.
* `DVOC.Params.rows_eq_portField` and `rows_eq_gflField` tie the reduced loops to the library
  rows `DVOC.Params.rows` and `PCCPort.Params.rows`; the general machinery is
  `LineOrbit` (`jet_line`, `matX_line`, `smDx_line`, `d2J_line`, `x2Mean_eq`,
  `modal_quotient`).
-/

noncomputable section

namespace powerlib.GFM.FiveTypes
open Matrix Complex Filter Topology ComplexConjugate
open powerlib.GFL.DCLink (PCCPort.Params PCCPort.pllErr)
open powerlib.ParametricResonance.LurOrbit (modal_eig)
open powerlib.ParametricResonance.LineOrbit (jet_line jet_lin jet_congr matX_line smDx_line
  d2J_line fderiv2F_line x2Mean_eq modal_quotient)
open powerlib.ParametricResonance.ForcedOrbit (matX n2Mean x2Mean h2Mean smDx d2J pairRe pairIm
  ofv)

namespace DVOC.Params

variable (p : Params)

/-- The reduced dVOC loop on `(δ, v₁, x_dc)` with `E = 1` frozen and the port power
`P(δ − θ_g)` at `E = 1`: `δ̇ = η(P* − P(ψ))`, `C₁v̇₁ = I_in − P(ψ)/v₁`, `ẋ_dc = v₁ − 1`. -/
def portField (P : ℝ → ℝ) : (Fin 3 → ℝ) × (Fin 1 → ℝ) → Fin 3 → ℝ := fun q =>
  ![p.η * (p.P0 + p.kp1 * (q.1 1 - 1) + p.ki1 * q.1 2 - P (q.1 0 - q.2 0)),
    (p.Iin - P (q.1 0 - q.2 0) / q.1 1) / p.C1, q.1 1 - 1]

/-- **The dVOC rows restricted to the reduced loop** are `portField` when `E = 1` and the port
power is `Re S₁ = P(δ − θ_g)`. -/
@[tmio M, powerlib_domain]
theorem rows_eq_portField (P : ℝ → ℝ) (xm : Fin 4 → ℝ) (i1 : ℂ) (θ : ℝ) (hE : xm 1 = 1)
    (hP : (termPower 0 (emf xm) i1).re = P (xm 0 - θ)) (k : Fin 3) :
    p.rows xm i1 (![0, 2, 3] k) = p.portField P (![xm 0, xm 2, xm 3], ![θ]) k := by
  fin_cases k <;> simp [rows, portField, Pset, hE, hP]

/-- `portField` is `C³` where `v₁ ≠ 0`. -/
@[tmio M, powerlib_domain]
theorem contDiffAt_portField {P : ℝ → ℝ} (hPc : ContDiff ℝ 3 P)
    {q : (Fin 3 → ℝ) × (Fin 1 → ℝ)} (hv : q.1 1 ≠ 0) : ContDiffAt ℝ 3 (p.portField P) q := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · show ContDiffAt ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 1 → ℝ) =>
      p.η * (p.P0 + p.kp1 * (q.1 1 - 1) + p.ki1 * q.1 2 - P (q.1 0 - q.2 0))) q
    fun_prop
  · show ContDiffAt ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 1 → ℝ) =>
      (p.Iin - P (q.1 0 - q.2 0) / q.1 1) / p.C1) q
    fun_prop (disch := exact hv)
  · show ContDiffAt ℝ 3 (fun q : (Fin 3 → ℝ) × (Fin 1 → ℝ) => q.1 1 - 1) q
    fun_prop

/-- The derivative of the reduced dVOC field along a line. -/
@[tmio M, powerlib_domain]
theorem hasDerivAt_portField {P P₁ : ℝ → ℝ} (hP : ∀ x, HasDerivAt P (P₁ x) x)
    (q u : (Fin 3 → ℝ) × (Fin 1 → ℝ)) (hv : q.1 1 ≠ 0) :
    HasDerivAt (fun t : ℝ => p.portField P (q + t • u))
      ![p.η * (p.kp1 * u.1 1 + p.ki1 * u.1 2 - P₁ (q.1 0 - q.2 0) * (u.1 0 - u.2 0)),
        -((P₁ (q.1 0 - q.2 0) * (u.1 0 - u.2 0) * q.1 1 - P (q.1 0 - q.2 0) * u.1 1) /
          q.1 1 ^ 2) / p.C1, u.1 1] 0 := by
  have hl : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => a + t * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hψ : HasDerivAt (fun t : ℝ => P (q.1 0 + t * u.1 0 - (q.2 0 + t * u.2 0)))
      (P₁ (q.1 0 - q.2 0) * (u.1 0 - u.2 0)) 0 :=
    (hP _).comp_of_eq 0 ((hl _ _).sub (hl _ _)) (by simp)
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun t : ℝ => p.η * (p.P0 + p.kp1 * (q.1 1 + t * u.1 1 - 1) +
      p.ki1 * (q.1 2 + t * u.1 2) - P (q.1 0 + t * u.1 0 - (q.2 0 + t * u.2 0)))) _ 0
    refine (((((hl _ _).sub_const 1).const_mul p.kp1).const_add p.P0).add
      ((hl _ _).const_mul p.ki1) |>.sub hψ |>.const_mul p.η).congr_deriv ?_
    simp
  · show HasDerivAt (fun t : ℝ => (p.Iin - P (q.1 0 + t * u.1 0 - (q.2 0 + t * u.2 0)) /
      (q.1 1 + t * u.1 1)) / p.C1) _ 0
    refine (((hψ.div (hl _ _) (by simpa using hv)).const_sub p.Iin).div_const p.C1).congr_deriv ?_
    simp
  · show HasDerivAt (fun t : ℝ => q.1 1 + t * u.1 1 - 1) _ 0
    exact ((hl _ _).sub_const 1).congr_deriv (by simp)

/-- `∂ₓF(q)` wherever `v₁ ≠ 0`: the dVOC core Jacobian `DVOCCore.jacobian` at `P(ψ)`, `P'(ψ)`,
`v₁`, `ψ = δ − θ_g`. -/
@[tmio M, powerlib_domain]
theorem matX_portField {P P₁ : ℝ → ℝ} (hPc : ContDiff ℝ 3 P) (hP : ∀ x, HasDerivAt P (P₁ x) x)
    {q : (Fin 3 → ℝ) × (Fin 1 → ℝ)} (hv : q.1 1 ≠ 0) :
    matX (p.portField P) q = (⟨p.η, p.C1, p.P0, p.kp1, p.ki1, P⟩ : DVOCCore).jacobian
      (P (q.1 0 - q.2 0)) (P₁ (q.1 0 - q.2 0)) (q.1 1) := by
  ext i j
  rw [matX_line ((p.contDiffAt_portField hPc hv).differentiableAt (by norm_num))
    ((hasDerivAt_pi.1 (p.hasDerivAt_portField hP q _ hv)) i)]
  fin_cases i <;> fin_cases j <;> simp [DVOCCore.jacobian] <;> field_simp

/-- **Jets of `∂ₓF` along a line through an equilibrium** (`v₁ = 1`, `ψ₀ = δ − θ_g`): with
`α = u_δ − u_θ`, `β = u_v`, the entries of `s ↦ ∂ₓF(q₀ + s u)` have the first derivatives
`D₁(u)` at `0` and second derivatives `D₂(u)`. -/
@[tmio M, powerlib_domain]
theorem jets_portField {P P₁ P₂ P₃ : ℝ → ℝ} (hPc : ContDiff ℝ 3 P)
    (hP : ∀ x, HasDerivAt P (P₁ x) x) (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x)
    (hP₂ : ∀ x, HasDerivAt P₂ (P₃ x) x) {q0 : (Fin 3 → ℝ) × (Fin 1 → ℝ)} (hv : q0.1 1 = 1)
    {ψ0 : ℝ} (hψ : q0.1 0 - q0.2 0 = ψ0) (u : (Fin 3 → ℝ) × (Fin 1 → ℝ)) (i j : Fin 3) :
    ∃ g : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun t : ℝ => matX (p.portField P) (q0 + t • u) i j) (g s) s) ∧
      g 0 = !![-(p.η * (P₂ ψ0 * (u.1 0 - u.2 0))), 0, 0;
        -((P₂ ψ0 * (u.1 0 - u.2 0) - P₁ ψ0 * u.1 1) / p.C1),
        (P₁ ψ0 * (u.1 0 - u.2 0) - 2 * P ψ0 * u.1 1) / p.C1, 0; 0, 0, 0] i j ∧
      HasDerivAt g (!![-(p.η * (P₃ ψ0 * (u.1 0 - u.2 0) ^ 2)), 0, 0;
        -((P₃ ψ0 * (u.1 0 - u.2 0) ^ 2 - 2 * P₂ ψ0 * (u.1 0 - u.2 0) * u.1 1 +
          2 * P₁ ψ0 * u.1 1 ^ 2) / p.C1),
        (P₂ ψ0 * (u.1 0 - u.2 0) ^ 2 - 4 * P₁ ψ0 * (u.1 0 - u.2 0) * u.1 1 +
          6 * P ψ0 * u.1 1 ^ 2) / p.C1, 0; 0, 0, 0] i j) 0 := by
  have hψt : ∀ t : ℝ, (q0 + t • u).1 0 - (q0 + t • u).2 0 = ψ0 + t * (u.1 0 - u.2 0) := by
    intro t; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; rw [← hψ]; ring
  have hvt : ∀ t : ℝ, (q0 + t • u).1 1 = 1 + t * u.1 1 := by intro t; simp [hv]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      matX (p.portField P) (q0 + t • u) =
        (⟨p.η, p.C1, p.P0, p.kp1, p.ki1, P⟩ : DVOCCore).jacobian
          (P ((q0 + t • u).1 0 - (q0 + t • u).2 0)) (P₁ ((q0 + t • u).1 0 - (q0 + t • u).2 0))
          ((q0 + t • u).1 1) := by
    have : ContinuousAt (fun t : ℝ => 1 + t * u.1 1) 0 := by fun_prop
    filter_upwards [this.eventually_ne (by simp : (1 : ℝ) + 0 * u.1 1 ≠ 0)] with t ht
    exact p.matX_portField hPc hP (by rw [hvt]; exact ht)
  have mk : ∀ {f : ℝ → ℝ} {a1 a2 d1 d2 : ℝ}, (∃ g : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt f (g s) s) ∧ g 0 = a1 ∧ HasDerivAt g a2 0) → a1 = d1 → a2 = d2 →
      ∃ g : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (g s) s) ∧ g 0 = d1 ∧
        HasDerivAt g d2 0 := by
    rintro f a1 a2 d1 d2 ⟨g, h1, h2, h3⟩ rfl rfl; exact ⟨g, h1, h2, h3⟩
  set α := u.1 0 - u.2 0
  set β := u.1 1
  have J0 := jet_line hP hP₁ ψ0 α 1 0 β 0
  have J1 := jet_line hP₁ hP₂ ψ0 α 1 0 β 0
  have J2 := jet_line hP₁ hP₂ ψ0 α 1 0 β 1
  have J3 := jet_line hP hP₁ ψ0 α 1 0 β 2
  fin_cases i <;> fin_cases j
  · refine mk (jet_congr (jet_lin J1 J1 (-p.η) 0 0 0) ?_) (by simp) (by simp)
    filter_upwards [hev] with t ht; rw [ht]; simp only [DVOCCore.jacobian, hψt, hvt]; simp
  · refine mk (jet_congr (jet_lin J0 J0 0 0 (p.η * p.kp1) 0) ?_) (by simp) (by simp)
    filter_upwards [hev] with t ht; rw [ht]; simp [DVOCCore.jacobian]
  · refine mk (jet_congr (jet_lin J0 J0 0 0 (p.η * p.ki1) 0) ?_) (by simp) (by simp)
    filter_upwards [hev] with t ht; rw [ht]; simp [DVOCCore.jacobian]
  · refine mk (jet_congr (jet_lin J2 J0 (-1 / p.C1) 0 0 0) ?_) (by simp; ring) (by simp; ring)
    filter_upwards [hev] with t ht
    rw [ht]; simp only [DVOCCore.jacobian, hψt, hvt, div_eq_mul_inv, mul_inv, ← inv_pow]; simp; ring
  · refine mk (jet_congr (jet_lin J3 J0 (1 / p.C1) 0 0 0) ?_) (by simp; ring) (by simp; ring)
    filter_upwards [hev] with t ht
    rw [ht]; simp only [DVOCCore.jacobian, hψt, hvt, div_eq_mul_inv, mul_inv, ← inv_pow]; simp; ring
  · refine mk (jet_congr (jet_lin J0 J0 0 0 0 0) ?_) (by simp) (by simp)
    filter_upwards [hev] with t ht; rw [ht]; simp [DVOCCore.jacobian]
  · refine mk (jet_congr (jet_lin J0 J0 0 0 0 0) ?_) (by simp) (by simp)
    filter_upwards [hev] with t ht; rw [ht]; simp [DVOCCore.jacobian]
  · refine mk (jet_congr (jet_lin J0 J0 0 0 1 0) ?_) (by simp) (by simp)
    filter_upwards [hev] with t ht; rw [ht]; simp [DVOCCore.jacobian]
  · refine mk (jet_congr (jet_lin J0 J0 0 0 0 0) ?_) (by simp) (by simp)
    filter_upwards [hev] with t ht; rw [ht]; simp [DVOCCore.jacobian]

/-- **`D²F(q₀)[u, u]` for the reduced dVOC field** at an equilibrium (`v₁ = 1`):
`(−ηP''α², −(P''α² − 2P'αβ + 2Pβ²)/C₁, 0)`, `α = u_δ − u_θ`, `β = u_v`. -/
@[tmio M, powerlib_domain]
theorem fderiv2_portField {P P₁ P₂ : ℝ → ℝ} (hPc : ContDiff ℝ 3 P)
    (hP : ∀ x, HasDerivAt P (P₁ x) x) (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x)
    {q0 : (Fin 3 → ℝ) × (Fin 1 → ℝ)} (hv : q0.1 1 = 1) {ψ0 : ℝ}
    (hψ : q0.1 0 - q0.2 0 = ψ0) (u : (Fin 3 → ℝ) × (Fin 1 → ℝ)) :
    fderiv ℝ (fderiv ℝ (p.portField P)) q0 u u =
      ![-(p.η * (P₂ ψ0 * (u.1 0 - u.2 0) ^ 2)),
        -((P₂ ψ0 * (u.1 0 - u.2 0) ^ 2 - 2 * P₁ ψ0 * (u.1 0 - u.2 0) * u.1 1 +
          2 * P ψ0 * u.1 1 ^ 2) / p.C1), 0] := by
  have hψt : ∀ t : ℝ, (q0 + t • u).1 0 - (q0 + t • u).2 0 = ψ0 + t * (u.1 0 - u.2 0) := by
    intro t; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; rw [← hψ]; ring
  have hvt : ∀ t : ℝ, (q0 + t • u).1 1 = 1 + t * u.1 1 := by intro t; simp [hv]
  have J0 := jet_line hP hP₁ ψ0 (u.1 0 - u.2 0) 1 0 (u.1 1) 0
  have J1 := jet_line hP hP₁ ψ0 (u.1 0 - u.2 0) 1 0 (u.1 1) 1
  apply fderiv2F_line ((p.contDiffAt_portField hPc (by rw [hv]; norm_num)).of_le (by norm_num))
  intro i
  fin_cases i
  · obtain ⟨g, h1, -, h3⟩ := jet_congr (jet_lin J0 J0 (-p.η) 0
      (p.η * (p.P0 + p.ki1 * q0.1 2)) (p.η * (p.kp1 * u.1 1 + p.ki1 * u.1 2)))
      (f' := fun t : ℝ => p.portField P (q0 + t • u) 0) (Eventually.of_forall fun t => by
        simp only [portField, hψt, hvt]; simp; ring)
    exact ⟨g, h1, by convert h3 using 1; simp⟩
  · obtain ⟨g, h1, -, h3⟩ := jet_congr (jet_lin J1 J0 (-1 / p.C1) 0 (p.Iin / p.C1) 0)
      (f' := fun t : ℝ => p.portField P (q0 + t • u) 1) (Eventually.of_forall fun t => by
        simp only [portField, hψt, hvt]; simp; ring)
    exact ⟨g, h1, by convert h3 using 1; simp; ring⟩
  · obtain ⟨g, h1, -, h3⟩ := jet_congr (jet_lin J0 J0 0 0 0 (u.1 1))
      (f' := fun t : ℝ => p.portField P (q0 + t • u) 2) (Eventually.of_forall fun t => by
        simp only [portField, hvt]; simp)
    exact ⟨g, h1, by convert h3 using 1; simp⟩

/-- **`D(∂ₓF)(q₀)[(y, 0)]` for the reduced dVOC field.** -/
@[tmio M, powerlib_domain]
theorem smDx_portField {P P₁ P₂ P₃ : ℝ → ℝ} (hPc : ContDiff ℝ 3 P)
    (hP : ∀ x, HasDerivAt P (P₁ x) x) (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x)
    (hP₂ : ∀ x, HasDerivAt P₂ (P₃ x) x) {q0 : (Fin 3 → ℝ) × (Fin 1 → ℝ)} (hv : q0.1 1 = 1)
    {ψ0 : ℝ} (hψ : q0.1 0 - q0.2 0 = ψ0) (y : Fin 3 → ℝ) :
    smDx (p.portField P) q0 y = !![-(p.η * (P₂ ψ0 * y 0)), 0, 0;
      -((P₂ ψ0 * y 0 - P₁ ψ0 * y 1) / p.C1), (P₁ ψ0 * y 0 - 2 * P ψ0 * y 1) / p.C1, 0;
      0, 0, 0] := by
  apply smDx_line ((p.contDiffAt_portField hPc (by rw [hv]; norm_num)).of_le (by norm_num))
  intro i j
  obtain ⟨g, h1, h2, -⟩ := p.jets_portField hPc hP hP₁ hP₂ hv hψ (y, 0) i j
  have h := h1.self_of_nhds
  rw [h2] at h
  convert h using 1
  fin_cases i <;> fin_cases j <;> simp

/-- **`D²(∂ₓF)(q₀)[u, u]` for the reduced dVOC field.** -/
@[tmio M, powerlib_domain]
theorem d2J_portField {P P₁ P₂ P₃ : ℝ → ℝ} (hPc : ContDiff ℝ 3 P)
    (hP : ∀ x, HasDerivAt P (P₁ x) x) (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x)
    (hP₂ : ∀ x, HasDerivAt P₂ (P₃ x) x) {q0 : (Fin 3 → ℝ) × (Fin 1 → ℝ)} (hv : q0.1 1 = 1)
    {ψ0 : ℝ} (hψ : q0.1 0 - q0.2 0 = ψ0) (u : (Fin 3 → ℝ) × (Fin 1 → ℝ)) :
    d2J (p.portField P) q0 u u = !![-(p.η * (P₃ ψ0 * (u.1 0 - u.2 0) ^ 2)), 0, 0;
        -((P₃ ψ0 * (u.1 0 - u.2 0) ^ 2 - 2 * P₂ ψ0 * (u.1 0 - u.2 0) * u.1 1 +
          2 * P₁ ψ0 * u.1 1 ^ 2) / p.C1),
        (P₂ ψ0 * (u.1 0 - u.2 0) ^ 2 - 4 * P₁ ψ0 * (u.1 0 - u.2 0) * u.1 1 +
          6 * P ψ0 * u.1 1 ^ 2) / p.C1, 0; 0, 0, 0] := by
  apply d2J_line (p.contDiffAt_portField hPc (by rw [hv]; norm_num)) u
  intro i j
  obtain ⟨g, h1, -, h3⟩ := p.jets_portField hPc hP hP₁ hP₂ hv hψ u i j
  exact ⟨g, h1, h3⟩

/-- `det A₀ = −η k_{i1} P'(ψ₀)/C₁` at an equilibrium (`v₁ = 1`). -/
@[tmio M, powerlib_domain]
theorem det_matX_portField {P P₁ : ℝ → ℝ} (hPc : ContDiff ℝ 3 P)
    (hP : ∀ x, HasDerivAt P (P₁ x) x) {q0 : (Fin 3 → ℝ) × (Fin 1 → ℝ)} (hv : q0.1 1 = 1) :
    (matX (p.portField P) q0).det = -(p.η * p.ki1 * P₁ (q0.1 0 - q0.2 0)) / p.C1 := by
  rw [p.matX_portField hPc hP (by rw [hv]; norm_num), det_fin_three]
  simp [DVOCCore.jacobian, hv]
  ring

/-- **The mean orbit coefficient `N̄₂` of the reduced dVOC loop.** At an equilibrium (`v₁ = 1`,
`ψ₀ = δ − θ_g`, `p_k = P^{(k)}(ψ₀)`, `p₁ ≠ 0`) with the drive moments `S_ψ = |z_δ − ŵ|²`,
`S_{ψv} = Re((z_δ − ŵ) z̄_v)`, `S_v = |z_v|²` and `ξ = −(p₂S_ψ − 2p₁S_{ψv} + 2p₀S_v)/(4p₁)`
(`x̄₂ = (ξ, 0, (p₂S_ψ/4 + p₁ξ)/k_{i1})`), `N̄₂` has the three nonzero entries
`(δ, δ) = −η(p₂ξ + p₃S_ψ/4)`, `(v, δ) = −(p₂ξ + (p₃S_ψ − 2p₂S_{ψv} + 2p₁S_v)/4)/C₁` and
`(v, v) = (p₁ξ + (p₂S_ψ − 4p₁S_{ψv} + 6p₀S_v)/4)/C₁`. -/
@[tmio M, powerlib_domain]
theorem n2Mean_portField {P P₁ P₂ P₃ : ℝ → ℝ} (hPc : ContDiff ℝ 3 P)
    (hP : ∀ x, HasDerivAt P (P₁ x) x) (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x)
    (hP₂ : ∀ x, HasDerivAt P₂ (P₃ x) x) {q0 : (Fin 3 → ℝ) × (Fin 1 → ℝ)} (hv : q0.1 1 = 1)
    {ψ0 : ℝ} (hψ : q0.1 0 - q0.2 0 = ψ0) (hp : P₁ ψ0 ≠ 0) (hη : p.η ≠ 0) (hki : p.ki1 ≠ 0)
    (hC : p.C1 ≠ 0) (z : Fin 3 → ℂ) (w : Fin 1 → ℂ) {S₀ S₁ S₂ ξ : ℝ}
    (hS₀ : S₀ = ‖z 0 - w 0‖ ^ 2) (hS₁ : S₁ = ((z 0 - w 0) * conj (z 1)).re)
    (hS₂ : S₂ = ‖z 1‖ ^ 2) (hξ : ξ = -(P₂ ψ0 * S₀ - 2 * P₁ ψ0 * S₁ + 2 * P ψ0 * S₂) / (4 * P₁ ψ0)) :
    n2Mean (p.portField P) q0 z w = !![-(p.η * (P₂ ψ0 * ξ + P₃ ψ0 * S₀ / 4)), 0, 0;
      -((P₂ ψ0 * ξ + (P₃ ψ0 * S₀ - 2 * P₂ ψ0 * S₁ + 2 * P₁ ψ0 * S₂) / 4) / p.C1),
      (P₁ ψ0 * ξ + (P₂ ψ0 * S₀ - 4 * P₁ ψ0 * S₁ + 6 * P ψ0 * S₂) / 4) / p.C1, 0;
      0, 0, 0] := by
  have e₀ : S₀ = ((z 0).re - (w 0).re) ^ 2 + ((z 0).im - (w 0).im) ^ 2 := by
    rw [hS₀, Complex.sq_norm, normSq_apply]; simp; ring
  have e₁ : S₁ = ((z 0).re - (w 0).re) * (z 1).re + ((z 0).im - (w 0).im) * (z 1).im := by
    rw [hS₁]; simp
  have e₂ : S₂ = (z 1).re ^ 2 + (z 1).im ^ 2 := by
    rw [hS₂, Complex.sq_norm, normSq_apply]; ring
  have hdet : IsUnit (matX (p.portField P) q0).det := by
    rw [p.det_matX_portField hPc hP hv, hψ]
    exact isUnit_iff_ne_zero.2 (div_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hη hki) hp))
      hC)
  have hx : x2Mean (p.portField P) q0 z w = ![ξ, 0, (P₂ ψ0 * S₀ / 4 + P₁ ψ0 * ξ) / p.ki1] := by
    apply x2Mean_eq hdet
    rw [p.matX_portField hPc hP (by rw [hv]; norm_num), h2Mean,
      p.fderiv2_portField hPc hP hP₁ hv hψ, p.fderiv2_portField hPc hP hP₁ hv hψ]
    funext i
    fin_cases i <;>
      simp [DVOCCore.jacobian, mulVec, dotProduct, Fin.sum_univ_three, hv, hψ, pairRe, pairIm]
    · field_simp
      rw [e₀]
      ring
    · rw [hξ, e₀, e₁, e₂]
      field_simp
      ring
  rw [n2Mean, hx, p.smDx_portField hPc hP hP₁ hP₂ hv hψ, p.d2J_portField hPc hP hP₁ hP₂ hv hψ,
    p.d2J_portField hPc hP hP₁ hP₂ hv hψ, e₀, e₁, e₂]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairRe, pairIm] <;> ring

/-- **The modal entry of the reduced dVOC loop by eigenvectors.** At an equilibrium (`v₁ = 1`,
`p_k = P^{(k)}(ψ₀)`, `p₁ ≠ 0`, `C₁ ≠ 0`) and for a simple mode `λ = λ_m` in modal coordinates:
`χ̃(λ) = C₁λ³ + (C₁ηp₁ − p₀)λ² + ηp₁(k_{p1} − p₀)λ + ηk_{i1}p₁ = 0`
(`χ̃(s) = C₁ det(sI − A₀)`), `l = (p₁λ, −C₁λ(λ + ηp₁), ηk_{i1}p₁)` and
`r = (λ(p₀ − C₁λ), p₁λ, p₁)` are left and right eigenvectors with `l ⬝ r = −p₁λχ̃'(λ) ≠ 0`, and
`(L M R)_mm · (−p₁λχ̃'(λ)) = l ⬝ (M r)` for every real `M`. -/
@[tmio M, powerlib_domain]
theorem modal_portField {P P₁ : ℝ → ℝ} (hPc : ContDiff ℝ 3 P)
    (hP : ∀ x, HasDerivAt P (P₁ x) x) {q0 : (Fin 3 → ℝ) × (Fin 1 → ℝ)} (hv : q0.1 1 = 1)
    {ψ0 : ℝ} (hψ : q0.1 0 - q0.2 0 = ψ0) (hp : P₁ ψ0 ≠ 0) (hη : p.η ≠ 0) (hki : p.ki1 ≠ 0)
    (hC : p.C1 ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι (Fin 3) ℂ}
    {R : Matrix (Fin 3) ι ℂ} {lam : ι → ℂ} (hLR : L * R = 1) (hRL : R * L = 1)
    (hΛ : L * (matX (p.portField P) q0).map (algebraMap ℝ ℂ) * R = diagonal lam) {m : ι}
    (hs : ∀ k, k ≠ m → lam k ≠ lam m) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    p.C1 * lam m ^ 3 + (p.C1 * p.η * P₁ ψ0 - P ψ0) * lam m ^ 2 +
        p.η * P₁ ψ0 * (p.kp1 - P ψ0) * lam m + p.η * p.ki1 * P₁ ψ0 = 0 ∧
      -(P₁ ψ0 * lam m * (3 * p.C1 * lam m ^ 2 + 2 * (p.C1 * p.η * P₁ ψ0 - P ψ0) * lam m +
        p.η * P₁ ψ0 * (p.kp1 - P ψ0))) ≠ 0 ∧
      (L * M.map (algebraMap ℝ ℂ) * R) m m *
          -(P₁ ψ0 * lam m * (3 * p.C1 * lam m ^ 2 + 2 * (p.C1 * p.η * P₁ ψ0 - P ψ0) * lam m +
            p.η * P₁ ψ0 * (p.kp1 - P ψ0))) =
        ![P₁ ψ0 * lam m, -(p.C1 * lam m * (lam m + p.η * P₁ ψ0)), p.η * p.ki1 * P₁ ψ0] ⬝ᵥ
          (M.map (algebraMap ℝ ℂ) *ᵥ ![lam m * (P ψ0 - p.C1 * lam m), P₁ ψ0 * lam m, P₁ ψ0]) := by
  set μ := lam m with hμ
  set p₀ : ℂ := (P ψ0 : ℂ)
  set p₁ : ℂ := (P₁ ψ0 : ℂ)
  have hp' : p₁ ≠ 0 := ofReal_ne_zero.2 hp
  have hC' : (p.C1 : ℂ) ≠ 0 := ofReal_ne_zero.2 hC
  have hA : (matX (p.portField P) q0).map (algebraMap ℝ ℂ) =
      !![-(p.η * p₁), p.η * p.kp1, p.η * p.ki1; -(p₁ / p.C1), p₀ / p.C1, 0; 0, 1, 0] := by
    rw [p.matX_portField hPc hP (by rw [hv]; norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [DVOCCore.jacobian, hv, hψ, p₀, p₁]
  have hmul : ∀ a : Fin 3 → ℂ, (matX (p.portField P) q0).map (algebraMap ℝ ℂ) *ᵥ a =
      ![-(p.η * p₁) * a 0 + p.η * p.kp1 * a 1 + p.η * p.ki1 * a 2,
        -(p₁ / p.C1) * a 0 + p₀ / p.C1 * a 1, a 1] := by
    intro a; rw [hA]; funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  have hvmul : ∀ a : Fin 3 → ℂ, a ᵥ* (matX (p.portField P) q0).map (algebraMap ℝ ℂ) =
      ![-(p.η * p₁) * a 0 - p₁ / p.C1 * a 1, p.η * p.kp1 * a 0 + p₀ / p.C1 * a 1 + a 2,
        p.η * p.ki1 * a 0] := by
    intro a; rw [hA]; funext i; fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_three]
      <;> ring
  obtain ⟨hr', -, hlr'⟩ := modal_eig hLR hRL hΛ m
  -- the characteristic equation from the right eigenvector `R_m`
  have hchar : p.C1 * μ ^ 3 + (p.C1 * p.η * p₁ - p₀) * μ ^ 2 + p.η * p₁ * (p.kp1 - p₀) * μ +
      p.η * p.ki1 * p₁ = 0 := by
    rw [hmul] at hr'
    have E0 := congrFun hr' 0
    have E1 := congrFun hr' 1
    have E2 := congrFun hr' 2
    simp at E0 E1 E2
    have key : (p.C1 * μ ^ 3 + (p.C1 * p.η * p₁ - p₀) * μ ^ 2 + p.η * p₁ * (p.kp1 - p₀) * μ +
        p.η * p.ki1 * p₁) * R 2 m = 0 := by
      field_simp at E1
      linear_combination p₁ * E0 - (μ + p.η * p₁) * E1 +
        ((μ + p.η * p₁) * (p₀ - p.C1 * μ) - p.η * p₁ * p.kp1) * E2
    rcases mul_eq_zero.1 key with h | h
    · exact h
    · exfalso
      have h1 : R 1 m = 0 := by rw [E2, h, mul_zero]
      have h0 : R 0 m = 0 := by
        field_simp at E1
        rw [h1] at E1
        have : p₁ * R 0 m = 0 := by linear_combination -E1
        exact (mul_eq_zero.1 this).resolve_left hp'
      have := hlr'
      simp [dotProduct, Fin.sum_univ_three, h0, h1, h] at this
  have hr : (matX (p.portField P) q0).map (algebraMap ℝ ℂ) *ᵥ
      ![μ * (p₀ - p.C1 * μ), p₁ * μ, p₁] = μ • ![μ * (p₀ - p.C1 * μ), p₁ * μ, p₁] := by
    rw [hmul]; funext i; fin_cases i <;> simp
    · linear_combination hchar
    · field_simp; ring
    · ring
  have hl : ![p₁ * μ, -(p.C1 * μ * (μ + p.η * p₁)), p.η * p.ki1 * p₁] ᵥ*
      (matX (p.portField P) q0).map (algebraMap ℝ ℂ) =
      μ • ![p₁ * μ, -(p.C1 * μ * (μ + p.η * p₁)), p.η * p.ki1 * p₁] := by
    rw [hvmul]; funext i; fin_cases i <;> simp
    · field_simp; ring
    · field_simp; linear_combination hchar
    · ring
  obtain ⟨hq, hne⟩ := modal_quotient hLR hRL hΛ hs hr hl (M.map (algebraMap ℝ ℂ))
  have hlr : ![p₁ * μ, -(p.C1 * μ * (μ + p.η * p₁)), p.η * p.ki1 * p₁] ⬝ᵥ
      ![μ * (p₀ - p.C1 * μ), p₁ * μ, p₁] = -(p₁ * μ * (3 * p.C1 * μ ^ 2 +
        2 * (p.C1 * p.η * p₁ - p₀) * μ + p.η * p₁ * (p.kp1 - p₀))) := by
    simp [dotProduct, Fin.sum_univ_three]
    linear_combination p₁ * hchar
  have hl0 : ![p₁ * μ, -(p.C1 * μ * (μ + p.η * p₁)), p.η * p.ki1 * p₁] ≠ 0 := fun h => by
    have := congrFun h 2
    simp [hp', hη, hki] at this
  have hr0 : ![μ * (p₀ - p.C1 * μ), p₁ * μ, p₁] ≠ 0 := fun h => by
    have := congrFun h 2
    simp [hp'] at this
  refine ⟨hchar, ?_, ?_⟩
  · rw [← hlr]; exact hne hl0 hr0
  · rw [← hlr]; exact hq

/-- **The orbit term of the reduced dVOC loop in closed form.** At an equilibrium (`v₁ = 1`,
`p_k = P^{(k)}(ψ₀)`, `p₁ ≠ 0`), for a simple mode `λ = λ_m` and the forced response at `ω ≠ 0`
(its `v`-row `(jωC₁ − p₀) z_v = −p₁(z_δ − ŵ)`):
`(L N̄₂ R)_mm = ¼|z_δ − ŵ|² λ (Kλ(p₀ − C₁λ) − 2p₁Γ(λ + ηp₁)(p₀p₂(p₀ − C₁λ) + C₁p₁²λ))/(−p₁χ̃'(λ))`
with `K = p₃ − p₂²/p₁` (the Lur'e factor) and `Γ = 1/(p₀² + C₁²ω²)`; the second term is the
contribution of the DC-link voltage `v₁` in the divisor of the port power. -/
@[tmio M, powerlib_domain]
theorem n2_portField {P P₁ P₂ P₃ : ℝ → ℝ} (hPc : ContDiff ℝ 3 P)
    (hP : ∀ x, HasDerivAt P (P₁ x) x) (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x)
    (hP₂ : ∀ x, HasDerivAt P₂ (P₃ x) x) {q0 : (Fin 3 → ℝ) × (Fin 1 → ℝ)} (hv : q0.1 1 = 1)
    {ψ0 : ℝ} (hψ : q0.1 0 - q0.2 0 = ψ0) (hp : P₁ ψ0 ≠ 0) (hη : p.η ≠ 0) (hki : p.ki1 ≠ 0)
    (hC : p.C1 ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι (Fin 3) ℂ}
    {R : Matrix (Fin 3) ι ℂ} {lam : ι → ℂ} (hLR : L * R = 1) (hRL : R * L = 1)
    (hΛ : L * (matX (p.portField P) q0).map (algebraMap ℝ ℂ) * R = diagonal lam) {m : ι}
    (hs : ∀ k, k ≠ m → lam k ≠ lam m) (z : Fin 3 → ℂ) (w : Fin 1 → ℂ) {ω : ℝ} (hω : ω ≠ 0)
    (hz : ((ω * p.C1 : ℝ) * I - P ψ0) * z 1 = -(P₁ ψ0 * (z 0 - w 0))) :
    (L * (n2Mean (p.portField P) q0 z w).map (algebraMap ℝ ℂ) * R) m m =
      ‖z 0 - w 0‖ ^ 2 / 4 * lam m * ((P₃ ψ0 - P₂ ψ0 ^ 2 / P₁ ψ0) * lam m *
          (P ψ0 - p.C1 * lam m) - 2 * P₁ ψ0 / (P ψ0 ^ 2 + p.C1 ^ 2 * ω ^ 2) *
          (lam m + p.η * P₁ ψ0) * (P ψ0 * P₂ ψ0 * (P ψ0 - p.C1 * lam m) +
            p.C1 * P₁ ψ0 ^ 2 * lam m)) /
        -(P₁ ψ0 * (3 * p.C1 * lam m ^ 2 + 2 * (p.C1 * p.η * P₁ ψ0 - P ψ0) * lam m +
          p.η * P₁ ψ0 * (p.kp1 - P ψ0))) := by
  obtain ⟨-, hne, hq⟩ := p.modal_portField hPc hP hv hψ hp hη hki hC hLR hRL hΛ hs
    (n2Mean (p.portField P) q0 z w)
  set μ := lam m
  have hD : P ψ0 ^ 2 + p.C1 ^ 2 * ω ^ 2 ≠ 0 := by
    have : 0 < p.C1 ^ 2 * ω ^ 2 := by positivity
    positivity
  have hzr := congrArg Complex.re hz
  have hzi := congrArg Complex.im hz
  simp at hzr hzi
  have e₂ : ‖z 1‖ ^ 2 = (z 1).re ^ 2 + (z 1).im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; ring
  have e₀ : ‖z 0 - w 0‖ ^ 2 = ((z 0).re - (w 0).re) ^ 2 + ((z 0).im - (w 0).im) ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; simp; ring
  have h₂' : ‖z 1‖ ^ 2 * (P ψ0 ^ 2 + p.C1 ^ 2 * ω ^ 2) = P₁ ψ0 ^ 2 * ‖z 0 - w 0‖ ^ 2 := by
    rw [e₀, e₂]
    linear_combination (-(P ψ0 * (z 1).re + ω * p.C1 * (z 1).im +
      P₁ ψ0 * ((z 0).re - (w 0).re))) * hzr + (ω * p.C1 * (z 1).re - P ψ0 * (z 1).im -
      P₁ ψ0 * ((z 0).im - (w 0).im)) * hzi
  have h₂ : ‖z 1‖ ^ 2 = P₁ ψ0 ^ 2 * ‖z 0 - w 0‖ ^ 2 / (P ψ0 ^ 2 + p.C1 ^ 2 * ω ^ 2) := by
    rw [eq_div_iff hD, h₂']
  have h₁ : ((z 0 - w 0) * conj (z 1)).re =
      P ψ0 * P₁ ψ0 * ‖z 0 - w 0‖ ^ 2 / (P ψ0 ^ 2 + p.C1 ^ 2 * ω ^ 2) := by
    have h' : P₁ ψ0 * ((z 0 - w 0) * conj (z 1)).re = P ψ0 * ‖z 1‖ ^ 2 := by
      rw [e₂]; simp
      linear_combination (z 1).re * hzr + (z 1).im * hzi
    rw [eq_div_iff hD]
    apply mul_left_cancel₀ hp
    linear_combination (P ψ0 ^ 2 + p.C1 ^ 2 * ω ^ 2) * h' + P ψ0 * h₂'
  set X := (L * (n2Mean (p.portField P) q0 z w).map (algebraMap ℝ ℂ) * R) m m with hXdef
  rw [p.n2Mean_portField hPc hP hP₁ hP₂ hv hψ hp hη hki hC z w rfl rfl rfl rfl, h₁, h₂] at hq
  have hden : -(P₁ ψ0 * (3 * p.C1 * μ ^ 2 + 2 * (p.C1 * p.η * P₁ ψ0 - P ψ0) * μ +
      p.η * P₁ ψ0 * (p.kp1 - P ψ0)) : ℂ) ≠ 0 := by
    intro h; apply hne; linear_combination μ * h
  have hp' : (P₁ ψ0 : ℂ) ≠ 0 := ofReal_ne_zero.2 hp
  have hC' : (p.C1 : ℂ) ≠ 0 := ofReal_ne_zero.2 hC
  have hD' : ((P ψ0 ^ 2 + p.C1 ^ 2 * ω ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hD
  push_cast at hD'
  rw [eq_div_of_mul_eq hne hq, div_eq_div_iff hne hden]
  simp [dotProduct, mulVec, Fin.sum_univ_three]
  field_simp
  ring

/-- **A destabilizing dVOC example.** `P = K sin` with `p₀ = K sin ψ₀ = 1/2`, `p₁ = K cos ψ₀ = 2`
(so `p₂ = −1/2`, `p₃ = −2`), `C₁ = 1/2`, `η = 1`, `k_{p1} = 317/400`, `k_{i1} = 101/500`, `ω = 2`:
`χ̃(s) = C₁(s − λ)(s − λ̄)(s + 4/5)` with `λ = −1/10 + j` (the reduced loop is Hurwitz) and the
closed form of `n2_portField` at `|z_δ − ŵ| = 1` has the real part `117437/238400 > 0`. -/
@[tmio M, powerlib_domain]
theorem port_example_pos (h1 : p.η = 1) (h2 : p.kp1 = 317 / 400) (h3 : p.ki1 = 101 / 500)
    (h4 : p.C1 = 1 / 2) :
    (∀ s : ℂ, p.C1 * s ^ 3 + (p.C1 * p.η * 2 - 1 / 2) * s ^ 2 + p.η * 2 * (p.kp1 - 1 / 2) * s +
        p.η * p.ki1 * 2 = p.C1 * (s - (-1 / 10 + I)) * (s - (-1 / 10 - I)) * (s + 4 / 5)) ∧
    (1 / 4 * (-1 / 10 + I) * ((-2 - (-1 / 2) ^ 2 / 2) * (-1 / 10 + I) *
        (1 / 2 - p.C1 * (-1 / 10 + I)) - 2 * 2 / ((1 / 2) ^ 2 + p.C1 ^ 2 * 2 ^ 2) *
        ((-1 / 10 + I) + p.η * 2) * (1 / 2 * (-1 / 2) * (1 / 2 - p.C1 * (-1 / 10 + I)) +
          p.C1 * 2 ^ 2 * (-1 / 10 + I))) /
      -(2 * (3 * p.C1 * (-1 / 10 + I) ^ 2 + 2 * (p.C1 * p.η * 2 - 1 / 2) * (-1 / 10 + I) +
        p.η * 2 * (p.kp1 - 1 / 2)))).re = 117437 / 238400 := by
  simp only [h1, h2, h3, h4]
  refine ⟨fun s => ?_, ?_⟩
  · push_cast
    linear_combination (1 / 2 * (s + 4 / 5)) * I_sq
  · rw [div_re]
    simp [pow_two, normSq_apply]
    norm_num

/-- **A stabilizing dVOC example.** The same port power, `C₁`, `λ = −1/10 + j` and `ω` with `η =
2`, `k_{p1} = 557/800`, `k_{i1} = 707/2000`: `χ̃(s) = C₁(s − λ)(s − λ̄)(s + 14/5)` and the real
part of the closed form at `|z_δ − ŵ| = 1` is `−86839/663200 < 0`. -/
@[tmio M, powerlib_domain]
theorem port_example_neg (h1 : p.η = 2) (h2 : p.kp1 = 557 / 800) (h3 : p.ki1 = 707 / 2000)
    (h4 : p.C1 = 1 / 2) :
    (∀ s : ℂ, p.C1 * s ^ 3 + (p.C1 * p.η * 2 - 1 / 2) * s ^ 2 + p.η * 2 * (p.kp1 - 1 / 2) * s +
        p.η * p.ki1 * 2 = p.C1 * (s - (-1 / 10 + I)) * (s - (-1 / 10 - I)) * (s + 14 / 5)) ∧
    (1 / 4 * (-1 / 10 + I) * ((-2 - (-1 / 2) ^ 2 / 2) * (-1 / 10 + I) *
        (1 / 2 - p.C1 * (-1 / 10 + I)) - 2 * 2 / ((1 / 2) ^ 2 + p.C1 ^ 2 * 2 ^ 2) *
        ((-1 / 10 + I) + p.η * 2) * (1 / 2 * (-1 / 2) * (1 / 2 - p.C1 * (-1 / 10 + I)) +
          p.C1 * 2 ^ 2 * (-1 / 10 + I))) /
      -(2 * (3 * p.C1 * (-1 / 10 + I) ^ 2 + 2 * (p.C1 * p.η * 2 - 1 / 2) * (-1 / 10 + I) +
        p.η * 2 * (p.kp1 - 1 / 2)))).re = -86839 / 663200 := by
  simp only [h1, h2, h3, h4]
  refine ⟨fun s => ?_, ?_⟩
  · push_cast
    linear_combination (1 / 2 * (s + 14 / 5)) * I_sq
  · rw [div_re]
    simp [pow_two, normSq_apply]
    norm_num

end DVOC.Params

/-- The reduced GFL PLL–DC loop on `(θ_pll, x_pll, v₂, x_dc)` at a stiff source `U e^{jθ_g}`
behind `jX`: the PLL error `X i_d − U sin ψ`, `ψ = θ_pll − θ_g`, with `i_d = idRef` the DC-link
PI output, and the DC link `C₂v̇₂ = I_src − U(i_d cos ψ − i_q sin ψ)/v₂`. -/
def gflField (g : PCCPort.Params) (U X : ℝ) : (Fin 4 → ℝ) × (Fin 1 → ℝ) → Fin 4 → ℝ := fun q =>
  ![g.kp * (X * g.idRef q.1 - U * Real.sin (q.1 0 - q.2 0)) + g.ki * q.1 1,
    X * g.idRef q.1 - U * Real.sin (q.1 0 - q.2 0),
    (g.Isrc - U * (Real.cos (q.1 0 - q.2 0) * g.idRef q.1 - g.iq * Real.sin (q.1 0 - q.2 0)) /
      q.1 2) / g.C2, q.1 2 - 1]

/-- **The GFL rows at the PCC voltage `U e^{jθ_g} + jX i`** (a stiff source behind `jX`) are
`gflField`. -/
@[tmio M, powerlib_domain]
theorem rows_eq_gflField (g : PCCPort.Params) (U X : ℝ) (xl : Fin 4 → ℝ) (θ : ℝ) :
    g.rows xl (U * cexp (θ * I) + X * I * g.cur xl) = gflField g U X (xl, ![θ]) := by
  have he : ∀ x : ℝ, cexp (-(x * I)) = cexp ((-x : ℝ) * I) := fun x => by push_cast; ring_nf
  have hθ := Real.sin_sq_add_cos_sq (xl 0)
  funext i
  fin_cases i <;>
    simp [PCCPort.Params.rows, PCCPort.pllErr, PCCPort.Params.cur, gflField, he,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_re, mul_im, Real.sin_sub,
      Real.cos_sub]
  · left; linear_combination (X * g.idRef xl) * hθ
  · linear_combination (X * g.idRef xl) * hθ
  · ring

/-- `gflField` is `C³` where `v₂ ≠ 0`. -/
@[tmio M, powerlib_domain]
theorem contDiffAt_gflField (g : PCCPort.Params) (U X : ℝ) {q : (Fin 4 → ℝ) × (Fin 1 → ℝ)}
    (hv : q.1 2 ≠ 0) : ContDiffAt ℝ 3 (gflField g U X) q := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · show ContDiffAt ℝ 3 (fun q : (Fin 4 → ℝ) × (Fin 1 → ℝ) =>
      g.kp * (X * (g.iff + g.kpv * (q.1 2 - 1) + g.kiv * q.1 3) -
        U * Real.sin (q.1 0 - q.2 0)) + g.ki * q.1 1) q
    fun_prop
  · show ContDiffAt ℝ 3 (fun q : (Fin 4 → ℝ) × (Fin 1 → ℝ) =>
      X * (g.iff + g.kpv * (q.1 2 - 1) + g.kiv * q.1 3) - U * Real.sin (q.1 0 - q.2 0)) q
    fun_prop
  · show ContDiffAt ℝ 3 (fun q : (Fin 4 → ℝ) × (Fin 1 → ℝ) =>
      (g.Isrc - U * (Real.cos (q.1 0 - q.2 0) * (g.iff + g.kpv * (q.1 2 - 1) + g.kiv * q.1 3) -
        g.iq * Real.sin (q.1 0 - q.2 0)) / q.1 2) / g.C2) q
    fun_prop (disch := exact hv)
  · show ContDiffAt ℝ 3 (fun q : (Fin 4 → ℝ) × (Fin 1 → ℝ) => q.1 2 - 1) q
    fun_prop

/-- The derivative of the reduced GFL field along a line. -/
@[tmio M, powerlib_domain]
theorem hasDerivAt_gflField (g : PCCPort.Params) (U X : ℝ) (q u : (Fin 4 → ℝ) × (Fin 1 → ℝ))
    (hv : q.1 2 ≠ 0) :
    HasDerivAt (fun t : ℝ => gflField g U X (q + t • u))
      ![g.kp * (X * (g.kpv * u.1 2 + g.kiv * u.1 3) -
          U * Real.cos (q.1 0 - q.2 0) * (u.1 0 - u.2 0)) + g.ki * u.1 1,
        X * (g.kpv * u.1 2 + g.kiv * u.1 3) - U * Real.cos (q.1 0 - q.2 0) * (u.1 0 - u.2 0),
        -((U * (-(Real.sin (q.1 0 - q.2 0) * (u.1 0 - u.2 0)) * g.idRef q.1 +
          Real.cos (q.1 0 - q.2 0) * (g.kpv * u.1 2 + g.kiv * u.1 3) -
          g.iq * (Real.cos (q.1 0 - q.2 0) * (u.1 0 - u.2 0))) * q.1 2 -
          U * (Real.cos (q.1 0 - q.2 0) * g.idRef q.1 - g.iq * Real.sin (q.1 0 - q.2 0)) *
            u.1 2) / q.1 2 ^ 2) / g.C2, u.1 2] 0 := by
  have hl : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => a + t * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hψ : HasDerivAt (fun t : ℝ => q.1 0 + t * u.1 0 - (q.2 0 + t * u.2 0))
      (u.1 0 - u.2 0) 0 := (hl _ _).sub (hl _ _)
  have hsin := (Real.hasDerivAt_sin (q.1 0 - q.2 0)).comp_of_eq (0 : ℝ) hψ (by simp)
  have hcos := (Real.hasDerivAt_cos (q.1 0 - q.2 0)).comp_of_eq (0 : ℝ) hψ (by simp)
  have hid : HasDerivAt (fun t : ℝ => g.iff + g.kpv * (q.1 2 + t * u.1 2 - 1) +
      g.kiv * (q.1 3 + t * u.1 3)) (g.kpv * u.1 2 + g.kiv * u.1 3) 0 :=
    ((((hl _ _).sub_const 1).const_mul g.kpv).const_add g.iff).add ((hl _ _).const_mul g.kiv)
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · show HasDerivAt (fun t : ℝ => g.kp * (X * (g.iff + g.kpv * (q.1 2 + t * u.1 2 - 1) +
      g.kiv * (q.1 3 + t * u.1 3)) - U * Real.sin (q.1 0 + t * u.1 0 - (q.2 0 + t * u.2 0))) +
      g.ki * (q.1 1 + t * u.1 1)) _ 0
    refine (((hid.const_mul X).sub (hsin.const_mul U)).const_mul g.kp |>.add
      ((hl _ _).const_mul g.ki)).congr_deriv ?_
    simp; left; ring
  · show HasDerivAt (fun t : ℝ => X * (g.iff + g.kpv * (q.1 2 + t * u.1 2 - 1) +
      g.kiv * (q.1 3 + t * u.1 3)) - U * Real.sin (q.1 0 + t * u.1 0 - (q.2 0 + t * u.2 0))) _ 0
    refine ((hid.const_mul X).sub (hsin.const_mul U)).congr_deriv ?_
    simp; ring
  · show HasDerivAt (fun t : ℝ => (g.Isrc - U * (Real.cos (q.1 0 + t * u.1 0 -
      (q.2 0 + t * u.2 0)) * (g.iff + g.kpv * (q.1 2 + t * u.1 2 - 1) +
      g.kiv * (q.1 3 + t * u.1 3)) - g.iq * Real.sin (q.1 0 + t * u.1 0 - (q.2 0 + t * u.2 0))) /
      (q.1 2 + t * u.1 2)) / g.C2) _ 0
    refine (((((hcos.mul hid).sub (hsin.const_mul g.iq)).const_mul U).div (hl _ _)
      (by simpa using hv)).const_sub g.Isrc |>.div_const g.C2).congr_deriv ?_
    simp [PCCPort.Params.idRef]
  · show HasDerivAt (fun t : ℝ => q.1 2 + t * u.1 2 - 1) _ 0
    exact ((hl _ _).sub_const 1).congr_deriv (by simp)

/-- The Jacobian `∂ₓF` of the reduced GFL field at `q` (`v₂ ≠ 0`), `ψ = δ_l − θ_g`. -/
def gflJ (g : PCCPort.Params) (U X : ℝ) (q : (Fin 4 → ℝ) × (Fin 1 → ℝ)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(g.kp * U * Real.cos (q.1 0 - q.2 0)), g.ki, g.kp * X * g.kpv, g.kp * X * g.kiv;
    -(U * Real.cos (q.1 0 - q.2 0)), 0, X * g.kpv, X * g.kiv;
    U * (Real.sin (q.1 0 - q.2 0) * g.idRef q.1 + g.iq * Real.cos (q.1 0 - q.2 0)) /
      (g.C2 * q.1 2), 0,
    (U * (Real.cos (q.1 0 - q.2 0) * g.idRef q.1 - g.iq * Real.sin (q.1 0 - q.2 0)) -
      U * g.kpv * Real.cos (q.1 0 - q.2 0) * q.1 2) / (g.C2 * q.1 2 ^ 2),
    -(U * g.kiv * Real.cos (q.1 0 - q.2 0) / (g.C2 * q.1 2));
    0, 0, 1, 0]

/-- `∂ₓF(q) = gflJ q` wherever `v₂ ≠ 0`. -/
@[tmio M, powerlib_domain]
theorem matX_gflField (g : PCCPort.Params) (U X : ℝ) {q : (Fin 4 → ℝ) × (Fin 1 → ℝ)}
    (hv : q.1 2 ≠ 0) : matX (gflField g U X) q = gflJ g U X q := by
  ext i j
  rw [matX_line ((contDiffAt_gflField g U X hv).differentiableAt (by norm_num))
    ((hasDerivAt_pi.1 (hasDerivAt_gflField g U X q _ hv)) i)]
  fin_cases i <;> fin_cases j <;> simp [gflJ] <;> field_simp <;> ring

/-- **The GFL model under grid-angle variation is the reduced GFL loop**
(`GFL.Parametric.AngleModulation.Params.afield`) with `i_q = 0`, the constant source current
`I_src = v_{d0} i_{d0}`, `i_ff = i_{d0}`, `C₂ = 2C/3`, `U = V₀` and `X = X_g`. -/
@[tmio M, powerlib_domain]
theorem afield_eq_gflField (a : GFL.Parametric.AngleModulation.Params) (q : (Fin 4 → ℝ) × ℝ) :
    a.afield q = gflField ⟨a.kp, a.ki, a.kpv, a.kiv, 2 * a.C / 3, a.vd0 * a.id0, a.id0, 0⟩ a.V0
      a.Xg (q.1, ![q.2]) := by
  funext i
  fin_cases i <;>
    simp only [GFL.Parametric.AngleModulation.Params.afield,
      GFL.Parametric.AngleModulation.Params.idv, gflField, PCCPort.Params.idRef, Fin.zero_eta,
      Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- Its Jacobian: `jac` of `GFL.Parametric.AngleModulation` at the source-frame state is `gflJ`
(`afield_eq_gflField`) wherever `v_dc ≠ 0`. -/
@[tmio M, powerlib_domain]
theorem jac_eq_gflJ (a : GFL.Parametric.AngleModulation.Params) {q : (Fin 4 → ℝ) × ℝ}
    (hv : q.1 2 ≠ 0) :
    a.jac (q.1 - q.2 • Pi.single 0 1) =
      gflJ ⟨a.kp, a.ki, a.kpv, a.kiv, 2 * a.C / 3, a.vd0 * a.id0, a.id0, 0⟩ a.V0 a.Xg
        (q.1, ![q.2]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GFL.Parametric.AngleModulation.Params.jac, GFL.Parametric.AngleModulation.Params.idv,
      gflJ, PCCPort.Params.idRef]
  all_goals field_simp
  all_goals ring

/-- The first derivatives `D₁` of the entries of `∂ₓF` of the reduced GFL field along a line
through an equilibrium, in `C = U cos ψ₀`, `S = U sin ψ₀`, `i₀ = i_d(q₀)` and the line's
`α = u_δ − u_θ`, `β = u_v`, `μ = k_pv u_v + k_iv u_dc`. -/
def gflD1 (g : PCCPort.Params) (C S i0 α β μ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![g.kp * (S * α), 0, 0, 0; S * α, 0, 0, 0;
    (C * α * i0 + S * μ - β * (S * i0) + g.iq * (-(S * α) - β * C)) / g.C2, 0,
    (-(S * α * (i0 - g.kpv)) + C * (μ - g.kpv * β) - 2 * β * (C * (i0 - g.kpv)) -
      g.iq * (C * α - 2 * β * S)) / g.C2, -(g.kiv * (-(S * α) - β * C)) / g.C2;
    0, 0, 0, 0]

/-- The second derivatives `D₂` of the entries of `∂ₓF` of the reduced GFL field along a line
through an equilibrium. -/
def gflD2 (g : PCCPort.Params) (C S i0 α β μ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![g.kp * (C * α ^ 2), 0, 0, 0; C * α ^ 2, 0, 0, 0;
    (-(S * α ^ 2 * i0) + 2 * (C * α * μ) - 2 * β * (C * α * i0 + S * μ) + 2 * β ^ 2 * (S * i0) +
      g.iq * (-(C * α ^ 2) + 2 * (S * α * β) + 2 * β ^ 2 * C)) / g.C2, 0,
    (-(C * α ^ 2 * (i0 - g.kpv)) - 2 * (S * α * (μ - g.kpv * β)) -
      4 * β * (-(S * α * (i0 - g.kpv)) + C * (μ - g.kpv * β)) + 6 * β ^ 2 * (C * (i0 - g.kpv)) -
      g.iq * (-(S * α ^ 2) - 4 * β * (C * α) + 6 * β ^ 2 * S)) / g.C2,
    -(g.kiv * (-(C * α ^ 2) + 2 * (S * α * β) + 2 * β ^ 2 * C)) / g.C2;
    0, 0, 0, 0]

/-- **Jets of `∂ₓF` of the reduced GFL field along a line through an equilibrium** (`v₂ = 1`):
the entries of `s ↦ ∂ₓF(q₀ + s u)` have the first derivatives `gflD1` and the second derivatives
`gflD2` at `0`. -/
@[tmio M, powerlib_domain]
theorem jets_gflField (g : PCCPort.Params) (U X : ℝ) {q0 : (Fin 4 → ℝ) × (Fin 1 → ℝ)}
    (hv : q0.1 2 = 1) {ψ0 C S i0 : ℝ} (hψ : q0.1 0 - q0.2 0 = ψ0)
    (hC : U * Real.cos ψ0 = C) (hS : U * Real.sin ψ0 = S) (hi : g.idRef q0.1 = i0)
    (u : (Fin 4 → ℝ) × (Fin 1 → ℝ)) (i j : Fin 4) :
    ∃ G : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun t : ℝ => matX (gflField g U X) (q0 + t • u) i j) (G s) s) ∧
      G 0 = gflD1 g C S i0 (u.1 0 - u.2 0) (u.1 2) (g.kpv * u.1 2 + g.kiv * u.1 3) i j ∧
      HasDerivAt G (gflD2 g C S i0 (u.1 0 - u.2 0) (u.1 2) (g.kpv * u.1 2 + g.kiv * u.1 3) i j)
        0 := by
  subst hC hS hi
  have hψt : ∀ t : ℝ, (q0 + t • u).1 0 - (q0 + t • u).2 0 = ψ0 + t * (u.1 0 - u.2 0) := by
    intro t; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; rw [← hψ]; ring
  have hvt : ∀ t : ℝ, (q0 + t • u).1 2 = 1 + t * u.1 2 := by intro t; simp [hv]
  have hidt : ∀ t : ℝ, g.idRef (q0 + t • u).1 =
      g.idRef q0.1 + t * (g.kpv * u.1 2 + g.kiv * u.1 3) := by
    intro t; simp [PCCPort.Params.idRef]; ring
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      matX (gflField g U X) (q0 + t • u) = gflJ g U X (q0 + t • u) := by
    have : ContinuousAt (fun t : ℝ => 1 + t * u.1 2) 0 := by fun_prop
    filter_upwards [this.eventually_ne (by simp : (1 : ℝ) + 0 * u.1 2 ≠ 0)] with t ht
    exact matX_gflField g U X (by rw [hvt]; exact ht)
  have mk : ∀ {f : ℝ → ℝ} {a1 a2 d1 d2 : ℝ}, (∃ G : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt f (G s) s) ∧ G 0 = a1 ∧ HasDerivAt G a2 0) → a1 = d1 → a2 = d2 →
      ∃ G : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (G s) s) ∧ G 0 = d1 ∧
        HasDerivAt G d2 0 := by
    rintro f a1 a2 d1 d2 ⟨G, h1, h2, h3⟩ rfl rfl; exact ⟨G, h1, h2, h3⟩
  have hc : ∀ x, HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos
  have hc' : ∀ x, HasDerivAt (fun x => -Real.sin x) (-Real.cos x) x :=
    fun x => (Real.hasDerivAt_sin x).neg
  have hs : ∀ x, HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin
  set α := u.1 0 - u.2 0
  set β := u.1 2
  set μ := g.kpv * u.1 2 + g.kiv * u.1 3
  set i0 := g.idRef q0.1
  have K0 := jet_line hc hc' ψ0 α 1 0 β 0
  have K1 := jet_line hc hc' ψ0 α 1 0 β 1
  have K2 := jet_line hc hc' ψ0 α (i0 - g.kpv) (μ - g.kpv * β) β 2
  have K3 := jet_line hc hc' ψ0 α i0 μ β 1
  have S1 := jet_line hs hc ψ0 α i0 μ β 1
  have S2 := jet_line hs hc ψ0 α 1 0 β 2
  fin_cases i <;> fin_cases j
  · refine mk (jet_congr (jet_lin K0 K0 (-(g.kp * U)) 0 0 0) ?_) (by simp [gflD1]; ring)
      (by simp [gflD2]; ring)
    filter_upwards [hev] with t ht; rw [ht]; simp only [gflJ, hψt]; simp
  · refine mk (jet_congr (jet_lin K0 K0 0 0 g.ki 0) ?_) (by simp [gflD1]) (by simp [gflD2])
    filter_upwards [hev] with t ht; rw [ht]; simp [gflJ]
  · refine mk (jet_congr (jet_lin K0 K0 0 0 (g.kp * X * g.kpv) 0) ?_) (by simp [gflD1])
      (by simp [gflD2])
    filter_upwards [hev] with t ht; rw [ht]; simp [gflJ]
  · refine mk (jet_congr (jet_lin K0 K0 0 0 (g.kp * X * g.kiv) 0) ?_) (by simp [gflD1])
      (by simp [gflD2])
    filter_upwards [hev] with t ht; rw [ht]; simp [gflJ]
  · refine mk (jet_congr (jet_lin K0 K0 (-U) 0 0 0) ?_) (by simp [gflD1]; ring)
      (by simp [gflD2]; ring)
    filter_upwards [hev] with t ht; rw [ht]; simp only [gflJ, hψt]; simp
  · refine mk (jet_congr (jet_lin K0 K0 0 0 0 0) ?_) (by simp [gflD1]) (by simp [gflD2])
    filter_upwards [hev] with t ht; rw [ht]; simp [gflJ]
  · refine mk (jet_congr (jet_lin K0 K0 0 0 (X * g.kpv) 0) ?_) (by simp [gflD1])
      (by simp [gflD2])
    filter_upwards [hev] with t ht; rw [ht]; simp [gflJ]
  · refine mk (jet_congr (jet_lin K0 K0 0 0 (X * g.kiv) 0) ?_) (by simp [gflD1])
      (by simp [gflD2])
    filter_upwards [hev] with t ht; rw [ht]; simp [gflJ]
  · refine mk (jet_congr (jet_lin S1 K1 (U / g.C2) (U * g.iq / g.C2) 0 0) ?_)
      (by simp [gflD1]; ring) (by simp [gflD2]; ring)
    filter_upwards [hev] with t ht; rw [ht]
    simp only [gflJ, hψt, hvt, hidt, div_eq_mul_inv, mul_inv]; simp; ring
  · refine mk (jet_congr (jet_lin K0 K0 0 0 0 0) ?_) (by simp [gflD1]) (by simp [gflD2])
    filter_upwards [hev] with t ht; rw [ht]; simp [gflJ]
  · refine mk (jet_congr (jet_lin K2 S2 (U / g.C2) (-(U * g.iq / g.C2)) 0 0) ?_)
      (by simp [gflD1]; ring) (by simp [gflD2]; ring)
    filter_upwards [hev] with t ht; rw [ht]
    simp only [gflJ, hψt, hvt, hidt, div_eq_mul_inv, mul_inv, ← inv_pow]; simp; ring
  · refine mk (jet_congr (jet_lin K1 K1 (-(U * g.kiv / g.C2)) 0 0 0) ?_)
      (by simp [gflD1]; ring) (by simp [gflD2]; ring)
    filter_upwards [hev] with t ht; rw [ht]
    simp only [gflJ, hψt, hvt, div_eq_mul_inv, mul_inv]; simp; ring
  · refine mk (jet_congr (jet_lin K0 K0 0 0 0 0) ?_) (by simp [gflD1]) (by simp [gflD2])
    filter_upwards [hev] with t ht; rw [ht]; simp [gflJ]
  · refine mk (jet_congr (jet_lin K0 K0 0 0 0 0) ?_) (by simp [gflD1]) (by simp [gflD2])
    filter_upwards [hev] with t ht; rw [ht]; simp [gflJ]
  · refine mk (jet_congr (jet_lin K0 K0 0 0 1 0) ?_) (by simp [gflD1]) (by simp [gflD2])
    filter_upwards [hev] with t ht; rw [ht]; simp [gflJ]
  · refine mk (jet_congr (jet_lin K0 K0 0 0 0 0) ?_) (by simp [gflD1]) (by simp [gflD2])
    filter_upwards [hev] with t ht; rw [ht]; simp [gflJ]

/-- **`D²F(q₀)[u, u]` for the reduced GFL field** at an equilibrium (`v₂ = 1`). -/
@[tmio M, powerlib_domain]
theorem fderiv2_gflField (g : PCCPort.Params) (U X : ℝ) {q0 : (Fin 4 → ℝ) × (Fin 1 → ℝ)}
    (hv : q0.1 2 = 1) {ψ0 C S i0 : ℝ} (hψ : q0.1 0 - q0.2 0 = ψ0)
    (hC : U * Real.cos ψ0 = C) (hS : U * Real.sin ψ0 = S) (hi : g.idRef q0.1 = i0)
    (u : (Fin 4 → ℝ) × (Fin 1 → ℝ)) :
    fderiv ℝ (fderiv ℝ (gflField g U X)) q0 u u =
      ![g.kp * (S * (u.1 0 - u.2 0) ^ 2), S * (u.1 0 - u.2 0) ^ 2,
        (C * i0 * (u.1 0 - u.2 0) ^ 2 + 2 * S * (u.1 0 - u.2 0) * (g.kpv * u.1 2 + g.kiv * u.1 3) -
          2 * S * i0 * (u.1 0 - u.2 0) * u.1 2 +
          2 * C * u.1 2 * (g.kpv * u.1 2 + g.kiv * u.1 3) - 2 * C * i0 * u.1 2 ^ 2 +
          g.iq * (-(S * (u.1 0 - u.2 0) ^ 2) - 2 * C * (u.1 0 - u.2 0) * u.1 2 +
            2 * S * u.1 2 ^ 2)) / g.C2, 0] := by
  subst hC hS hi
  have hψt : ∀ t : ℝ, (q0 + t • u).1 0 - (q0 + t • u).2 0 = ψ0 + t * (u.1 0 - u.2 0) := by
    intro t; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; rw [← hψ]; ring
  have hvt : ∀ t : ℝ, (q0 + t • u).1 2 = 1 + t * u.1 2 := by intro t; simp [hv]
  have hidt : ∀ t : ℝ, g.idRef (q0 + t • u).1 =
      g.idRef q0.1 + t * (g.kpv * u.1 2 + g.kiv * u.1 3) := by
    intro t; simp [PCCPort.Params.idRef]; ring
  have hc : ∀ x, HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos
  have hc' : ∀ x, HasDerivAt (fun x => -Real.sin x) (-Real.cos x) x :=
    fun x => (Real.hasDerivAt_sin x).neg
  have hs : ∀ x, HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin
  set α := u.1 0 - u.2 0
  set β := u.1 2
  set μ := g.kpv * u.1 2 + g.kiv * u.1 3
  set i0 := g.idRef q0.1
  have S0 := jet_line hs hc ψ0 α 1 0 β 0
  have S1 := jet_line hs hc ψ0 α 1 0 β 1
  have K1 := jet_line hc hc' ψ0 α i0 μ β 1
  apply fderiv2F_line ((contDiffAt_gflField g U X (by rw [hv]; norm_num)).of_le (by norm_num))
  intro i
  fin_cases i
  · obtain ⟨G, h1, -, h3⟩ := jet_congr (jet_lin S0 S0 (-(g.kp * U)) 0
      (g.kp * X * i0 + g.ki * q0.1 1) (g.kp * X * μ + g.ki * u.1 1))
      (f' := fun t : ℝ => gflField g U X (q0 + t • u) 0) (Eventually.of_forall fun t => by
        simp only [gflField, hψt, hidt]; simp; ring)
    exact ⟨G, h1, by convert h3 using 1; simp; ring⟩
  · obtain ⟨G, h1, -, h3⟩ := jet_congr (jet_lin S0 S0 (-U) 0 (X * i0) (X * μ))
      (f' := fun t : ℝ => gflField g U X (q0 + t • u) 1) (Eventually.of_forall fun t => by
        simp only [gflField, hψt, hidt]; simp; ring)
    exact ⟨G, h1, by convert h3 using 1; simp; ring⟩
  · obtain ⟨G, h1, -, h3⟩ := jet_congr (jet_lin K1 S1 (-(U / g.C2)) (U * g.iq / g.C2)
      (g.Isrc / g.C2) 0)
      (f' := fun t : ℝ => gflField g U X (q0 + t • u) 2) (Eventually.of_forall fun t => by
        simp only [gflField, hψt, hvt, hidt]; simp; ring)
    exact ⟨G, h1, by convert h3 using 1; simp; ring⟩
  · obtain ⟨G, h1, -, h3⟩ := jet_congr (jet_lin S0 S0 0 0 0 β)
      (f' := fun t : ℝ => gflField g U X (q0 + t • u) 3) (Eventually.of_forall fun t => by
        simp only [gflField, hvt]; simp)
    exact ⟨G, h1, by convert h3 using 1; simp⟩

/-- **`D(∂ₓF)(q₀)[(y, 0)]` for the reduced GFL field.** -/
@[tmio M, powerlib_domain]
theorem smDx_gflField (g : PCCPort.Params) (U X : ℝ) {q0 : (Fin 4 → ℝ) × (Fin 1 → ℝ)}
    (hv : q0.1 2 = 1) {ψ0 C S i0 : ℝ} (hψ : q0.1 0 - q0.2 0 = ψ0)
    (hC : U * Real.cos ψ0 = C) (hS : U * Real.sin ψ0 = S) (hi : g.idRef q0.1 = i0)
    (y : Fin 4 → ℝ) :
    smDx (gflField g U X) q0 y = gflD1 g C S i0 (y 0) (y 2) (g.kpv * y 2 + g.kiv * y 3) := by
  apply smDx_line ((contDiffAt_gflField g U X (by rw [hv]; norm_num)).of_le (by norm_num))
  intro i j
  obtain ⟨G, h1, h2, -⟩ := jets_gflField g U X hv hψ hC hS hi (y, 0) i j
  have h := h1.self_of_nhds
  rw [h2] at h
  simpa using h

/-- **`D²(∂ₓF)(q₀)[u, u]` for the reduced GFL field.** -/
@[tmio M, powerlib_domain]
theorem d2J_gflField (g : PCCPort.Params) (U X : ℝ) {q0 : (Fin 4 → ℝ) × (Fin 1 → ℝ)}
    (hv : q0.1 2 = 1) {ψ0 C S i0 : ℝ} (hψ : q0.1 0 - q0.2 0 = ψ0)
    (hC : U * Real.cos ψ0 = C) (hS : U * Real.sin ψ0 = S) (hi : g.idRef q0.1 = i0)
    (u : (Fin 4 → ℝ) × (Fin 1 → ℝ)) :
    d2J (gflField g U X) q0 u u =
      gflD2 g C S i0 (u.1 0 - u.2 0) (u.1 2) (g.kpv * u.1 2 + g.kiv * u.1 3) := by
  apply d2J_line (contDiffAt_gflField g U X (by rw [hv]; norm_num)) u
  intro i j
  obtain ⟨G, h1, -, h3⟩ := jets_gflField g U X hv hψ hC hS hi u i j
  exact ⟨G, h1, h3⟩

/-- **`A₀` of the reduced GFL loop at an equilibrium** (`v₂ = 1`), in `C = U cos ψ₀`,
`S = U sin ψ₀`, `i₀ = i_d(q₀)`: `M₀ = S i₀ + i_q C`, `N₀ = C i₀ − i_q S`. -/
@[tmio M, powerlib_domain]
theorem matX_gflField_eq (g : PCCPort.Params) (U X : ℝ) {q0 : (Fin 4 → ℝ) × (Fin 1 → ℝ)}
    (hv : q0.1 2 = 1) {ψ0 C S i0 : ℝ} (hψ : q0.1 0 - q0.2 0 = ψ0)
    (hC : U * Real.cos ψ0 = C) (hS : U * Real.sin ψ0 = S) (hi : g.idRef q0.1 = i0) :
    matX (gflField g U X) q0 = !![-(g.kp * C), g.ki, g.kp * X * g.kpv, g.kp * X * g.kiv;
      -C, 0, X * g.kpv, X * g.kiv;
      (S * i0 + g.iq * C) / g.C2, 0, (C * i0 - g.iq * S - g.kpv * C) / g.C2, -(g.kiv * C / g.C2);
      0, 0, 1, 0] := by
  rw [matX_gflField g U X (by rw [hv]; norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gflJ, hv, hψ, hi, ← hC, ← hS] <;> ring

/-- `det A₀ = k_i k_iv (C² − X M₀)/C₂` at an equilibrium (`v₂ = 1`), `M₀ = S i₀ + i_q C`. -/
@[tmio M, powerlib_domain]
theorem det_matX_gflField (g : PCCPort.Params) (U X : ℝ) {q0 : (Fin 4 → ℝ) × (Fin 1 → ℝ)}
    (hv : q0.1 2 = 1) {ψ0 C S i0 : ℝ} (hψ : q0.1 0 - q0.2 0 = ψ0)
    (hC : U * Real.cos ψ0 = C) (hS : U * Real.sin ψ0 = S) (hi : g.idRef q0.1 = i0) :
    (matX (gflField g U X) q0).det = g.ki * g.kiv * (C ^ 2 - X * (S * i0 + g.iq * C)) / g.C2 := by
  have h2 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := rfl
  have h3 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := rfl
  rw [matX_gflField g U X (by rw [hv]; norm_num), det_succ_column_zero]
  simp [Fin.sum_univ_succ, det_fin_three, h2, h3, gflJ, hv, hψ, hi, ← hC, ← hS]
  field_simp
  ring

/-- The mean orbit coefficient `N̄₂` of the reduced GFL loop in the drive moments
`S_ψ = |ζ_ψ|²`, `S_v = |ζ_v|²`, `R_ψv = Re ζ_ψ ζ̄_v`, `R_ψi = Re ζ_ψ ζ̄_i`, `R_vi = Re ζ_v ζ̄_i`
(`ζ_i = k_pv ζ_v + k_iv ζ_dc`), with `M₀ = S i₀ + i_q C`, `N₀ = C i₀ − i_q S`. -/
def gflN2 (g : PCCPort.Params) (X C S M0 N0 Spp Svv Rpv Rpi Rvi : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let hp := S * Spp / 4
  let hv := (N0 * Spp - 2 * N0 * Svv - 2 * M0 * Rpv + 2 * S * Rpi + 2 * C * Rvi) / (4 * g.C2)
  let xd := (hp * C + X * g.C2 * hv) / (C ^ 2 - X * M0)
  let xi := (C * g.C2 * hv + M0 * hp) / (C ^ 2 - X * M0)
  !![g.kp * (S * xd + C * Spp / 4), 0, 0, 0; S * xd + C * Spp / 4, 0, 0, 0;
    (N0 * xd + S * xi) / g.C2 +
      (-(M0 * Spp) + 2 * M0 * Svv - 2 * N0 * Rpv + 2 * C * Rpi - 2 * S * Rvi) / (4 * g.C2), 0,
    ((g.kpv * S - M0) * xd + C * xi) / g.C2 + (-((N0 - g.kpv * C) * Spp) +
      (6 * N0 - 2 * g.kpv * C) * Svv + (4 * M0 - 2 * g.kpv * S) * Rpv - 2 * S * Rpi -
      4 * C * Rvi) / (4 * g.C2),
    g.kiv * S * xd / g.C2 - g.kiv * (-(C * Spp) + 2 * S * Rpv + 2 * C * Svv) / (4 * g.C2);
    0, 0, 0, 0]

/-- **The mean orbit coefficient `N̄₂` of the reduced GFL loop** at an equilibrium (`v₂ = 1`,
`C = U cos ψ₀`, `S = U sin ψ₀`, `i₀ = i_d(q₀)`, `k_i, k_iv, C₂ ≠ 0`, `C² ≠ X M₀`): `N̄₂ = gflN2`
in the moments of `ζ_ψ = z_δ − ŵ`, `ζ_v = z_v`, `ζ_i = k_pv z_v + k_iv z_dc`
(`x̄₂ = (ξ_δ, 0, 0, ξ_i/k_iv)`). -/
@[tmio M, powerlib_domain]
theorem n2Mean_gflField (g : PCCPort.Params) (U X : ℝ) {q0 : (Fin 4 → ℝ) × (Fin 1 → ℝ)}
    (hv : q0.1 2 = 1) {ψ0 C S i0 : ℝ} (hψ : q0.1 0 - q0.2 0 = ψ0)
    (hC : U * Real.cos ψ0 = C) (hS : U * Real.sin ψ0 = S) (hi : g.idRef q0.1 = i0)
    (hki : g.ki ≠ 0) (hkiv : g.kiv ≠ 0) (hC2 : g.C2 ≠ 0)
    (hD : C ^ 2 - X * (S * i0 + g.iq * C) ≠ 0) (z : Fin 4 → ℂ) (w : Fin 1 → ℂ) :
    n2Mean (gflField g U X) q0 z w = gflN2 g X C S (S * i0 + g.iq * C) (C * i0 - g.iq * S)
      (‖z 0 - w 0‖ ^ 2) (‖z 2‖ ^ 2) ((z 0 - w 0) * conj (z 2)).re
      ((z 0 - w 0) * conj (g.kpv * z 2 + g.kiv * z 3)).re
      (z 2 * conj (g.kpv * z 2 + g.kiv * z 3)).re := by
  have e₀ : ‖z 0 - w 0‖ ^ 2 = ((z 0).re - (w 0).re) ^ 2 + ((z 0).im - (w 0).im) ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; simp; ring
  have e₂ : ‖z 2‖ ^ 2 = (z 2).re ^ 2 + (z 2).im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; ring
  have e₃ : ((z 0 - w 0) * conj (z 2)).re =
      ((z 0).re - (w 0).re) * (z 2).re + ((z 0).im - (w 0).im) * (z 2).im := by simp
  have e₄ : ((z 0 - w 0) * conj (g.kpv * z 2 + g.kiv * z 3)).re =
      ((z 0).re - (w 0).re) * (g.kpv * (z 2).re + g.kiv * (z 3).re) +
        ((z 0).im - (w 0).im) * (g.kpv * (z 2).im + g.kiv * (z 3).im) := by simp; ring
  have e₅ : (z 2 * conj (g.kpv * z 2 + g.kiv * z 3)).re =
      (z 2).re * (g.kpv * (z 2).re + g.kiv * (z 3).re) +
        (z 2).im * (g.kpv * (z 2).im + g.kiv * (z 3).im) := by simp; ring
  rw [e₀, e₂, e₃, e₄, e₅]
  obtain ⟨Δ, hΔ⟩ : ∃ d : ℝ, d = C ^ 2 - X * (S * i0 + g.iq * C) := ⟨_, rfl⟩
  have hΔ0 : Δ ≠ 0 := hΔ ▸ hD
  obtain ⟨xd, hxd⟩ : ∃ x : ℝ, x = (S * (((z 0).re - (w 0).re) ^ 2 + ((z 0).im - (w 0).im) ^ 2) /
      4 * C + X * g.C2 * (((C * i0 - g.iq * S) *
        (((z 0).re - (w 0).re) ^ 2 + ((z 0).im - (w 0).im) ^ 2) -
      2 * (C * i0 - g.iq * S) * ((z 2).re ^ 2 + (z 2).im ^ 2) -
      2 * (S * i0 + g.iq * C) * (((z 0).re - (w 0).re) * (z 2).re +
        ((z 0).im - (w 0).im) * (z 2).im) +
      2 * S * (((z 0).re - (w 0).re) * (g.kpv * (z 2).re + g.kiv * (z 3).re) +
        ((z 0).im - (w 0).im) * (g.kpv * (z 2).im + g.kiv * (z 3).im)) +
      2 * C * ((z 2).re * (g.kpv * (z 2).re + g.kiv * (z 3).re) +
        (z 2).im * (g.kpv * (z 2).im + g.kiv * (z 3).im))) / (4 * g.C2))) / Δ := ⟨_, rfl⟩
  obtain ⟨xi, hxi⟩ : ∃ x : ℝ, x = (C * g.C2 * (((C * i0 - g.iq * S) *
        (((z 0).re - (w 0).re) ^ 2 + ((z 0).im - (w 0).im) ^ 2) -
      2 * (C * i0 - g.iq * S) * ((z 2).re ^ 2 + (z 2).im ^ 2) -
      2 * (S * i0 + g.iq * C) * (((z 0).re - (w 0).re) * (z 2).re +
        ((z 0).im - (w 0).im) * (z 2).im) +
      2 * S * (((z 0).re - (w 0).re) * (g.kpv * (z 2).re + g.kiv * (z 3).re) +
        ((z 0).im - (w 0).im) * (g.kpv * (z 2).im + g.kiv * (z 3).im)) +
      2 * C * ((z 2).re * (g.kpv * (z 2).re + g.kiv * (z 3).re) +
        (z 2).im * (g.kpv * (z 2).im + g.kiv * (z 3).im))) / (4 * g.C2)) +
      (S * i0 + g.iq * C) * (S * (((z 0).re - (w 0).re) ^ 2 + ((z 0).im - (w 0).im) ^ 2) / 4)) /
      Δ := ⟨_, rfl⟩
  have hdet : IsUnit (matX (gflField g U X) q0).det := by
    rw [det_matX_gflField g U X hv hψ hC hS hi]
    exact isUnit_iff_ne_zero.2 (div_ne_zero (mul_ne_zero (mul_ne_zero hki hkiv) hD) hC2)
  have hx : x2Mean (gflField g U X) q0 z w = ![xd, 0, 0, xi / g.kiv] := by
    apply x2Mean_eq hdet
    rw [matX_gflField_eq g U X hv hψ hC hS hi, h2Mean,
      fderiv2_gflField g U X hv hψ hC hS hi, fderiv2_gflField g U X hv hψ hC hS hi]
    funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four, pairRe, pairIm]
    all_goals
      rw [hxd, hxi]
      field_simp
      rw [hΔ]
      ring
  rw [n2Mean, hx, smDx_gflField g U X hv hψ hC hS hi, d2J_gflField g U X hv hψ hC hS hi,
    d2J_gflField g U X hv hψ hC hS hi]
  simp only [gflN2]
  rw [← hΔ, ← hxd, ← hxi]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gflD1, gflD2, pairRe, pairIm]
  · ring
  · ring
  · field_simp; ring
  · field_simp; ring
  · ring

/-- `χ̃(s) = C₂ det(sI − A₀)` of the reduced GFL loop (`M₀ = S i₀ + i_q C`, `N₀ = C i₀ − i_q S`). -/
def gflChi (g : PCCPort.Params) (X C M0 N0 : ℝ) (s : ℂ) : ℂ :=
  g.C2 * s ^ 4 + (C * g.C2 * g.kp + C * g.kpv - N0) * s ^ 3 +
    (C ^ 2 * g.kp * g.kpv + C * g.C2 * g.ki - C * N0 * g.kp + C * g.kiv -
      M0 * X * g.kp * g.kpv) * s ^ 2 +
    (C ^ 2 * g.ki * g.kpv + C ^ 2 * g.kiv * g.kp - C * N0 * g.ki - M0 * X * g.ki * g.kpv -
      M0 * X * g.kiv * g.kp) * s + g.ki * g.kiv * (C ^ 2 - M0 * X)

/-- `χ̃'(s)`. -/
def gflDChi (g : PCCPort.Params) (X C M0 N0 : ℝ) (s : ℂ) : ℂ :=
  4 * g.C2 * s ^ 3 + 3 * (C * g.C2 * g.kp + C * g.kpv - N0) * s ^ 2 +
    2 * (C ^ 2 * g.kp * g.kpv + C * g.C2 * g.ki - C * N0 * g.kp + C * g.kiv -
      M0 * X * g.kp * g.kpv) * s +
    (C ^ 2 * g.ki * g.kpv + C ^ 2 * g.kiv * g.kp - C * N0 * g.ki - M0 * X * g.ki * g.kpv -
      M0 * X * g.kiv * g.kp)

/-- A right eigenvector of `A₀` at a root `s` of `χ̃`. -/
def gflR (g : PCCPort.Params) (X C M0 N0 : ℝ) (s : ℂ) : Fin 4 → ℂ :=
  ![s * (g.C2 * s ^ 2 - (N0 - g.kpv * C) * s + g.kiv * C),
    -(C * (g.C2 * s ^ 2 - (N0 - g.kpv * C) * s + g.kiv * C)) + X * M0 * (g.kpv * s + g.kiv),
    s ^ 2 * M0, s * M0]

/-- A left eigenvector of `A₀` at a root `s` of `χ̃`. -/
def gflL (g : PCCPort.Params) (X C M0 : ℝ) (s : ℂ) : Fin 4 → ℂ :=
  ![s ^ 2 * M0, s * g.ki * M0, g.C2 * s * (s * (s + g.kp * C) + C * g.ki),
    X * g.kiv * M0 * (g.kp * s + g.ki) - g.kiv * C * (s * (s + g.kp * C) + C * g.ki)]

/-- **The modal entry of the reduced GFL loop by eigenvectors.** At an equilibrium (`v₂ = 1`,
`C = U cos ψ₀`, `S = U sin ψ₀`, `i₀ = i_d(q₀)`, `M₀ = S i₀ + i_q C ≠ 0`, `N₀ = C i₀ − i_q S`,
`C₂, k_i, k_iv ≠ 0`, `C² ≠ X M₀`) and a simple mode `λ = λ_m` in modal coordinates:
`χ̃(λ) = 0`, `gflL λ ⬝ gflR λ = M₀λ²χ̃'(λ) ≠ 0` and `(L M R)_mm · M₀λ²χ̃'(λ) =
gflL λ ⬝ (M gflR λ)` for every real `M`. -/
@[tmio M, powerlib_domain]
theorem modal_gflField (g : PCCPort.Params) (U X : ℝ) {q0 : (Fin 4 → ℝ) × (Fin 1 → ℝ)}
    (hv : q0.1 2 = 1) {ψ0 C S i0 : ℝ} (hψ : q0.1 0 - q0.2 0 = ψ0)
    (hC : U * Real.cos ψ0 = C) (hS : U * Real.sin ψ0 = S) (hi : g.idRef q0.1 = i0)
    (hC2 : g.C2 ≠ 0) (hki : g.ki ≠ 0) (hkiv : g.kiv ≠ 0)
    (hD : C ^ 2 - X * (S * i0 + g.iq * C) ≠ 0) (hM : S * i0 + g.iq * C ≠ 0) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {L : Matrix ι (Fin 4) ℂ} {R : Matrix (Fin 4) ι ℂ}
    {lam : ι → ℂ} (hLR : L * R = 1) (hRL : R * L = 1)
    (hΛ : L * (matX (gflField g U X) q0).map (algebraMap ℝ ℂ) * R = diagonal lam) {m : ι}
    (hs : ∀ k, k ≠ m → lam k ≠ lam m) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    gflChi g X C (S * i0 + g.iq * C) (C * i0 - g.iq * S) (lam m) = 0 ∧
      (S * i0 + g.iq * C) * lam m ^ 2 *
        gflDChi g X C (S * i0 + g.iq * C) (C * i0 - g.iq * S) (lam m) ≠ 0 ∧
      (L * M.map (algebraMap ℝ ℂ) * R) m m * ((S * i0 + g.iq * C) * lam m ^ 2 *
          gflDChi g X C (S * i0 + g.iq * C) (C * i0 - g.iq * S) (lam m)) =
        gflL g X C (S * i0 + g.iq * C) (lam m) ⬝ᵥ
          (M.map (algebraMap ℝ ℂ) *ᵥ
            gflR g X C (S * i0 + g.iq * C) (C * i0 - g.iq * S) (lam m)) := by
  set μ := lam m with hμ
  set M0 := S * i0 + g.iq * C
  set N0 := C * i0 - g.iq * S
  have hC2' : (g.C2 : ℂ) ≠ 0 := ofReal_ne_zero.2 hC2
  have hM' : (M0 : ℂ) ≠ 0 := ofReal_ne_zero.2 hM
  have hA : (matX (gflField g U X) q0).map (algebraMap ℝ ℂ) =
      (!![-(g.kp * C), g.ki, g.kp * X * g.kpv, g.kp * X * g.kiv; -C, 0, X * g.kpv, X * g.kiv;
        M0 / g.C2, 0, (N0 - g.kpv * C) / g.C2, -(g.kiv * C / g.C2); 0, 0, 1, 0] :
        Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [matX_gflField_eq g U X hv hψ hC hS hi]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M0, N0]
  obtain ⟨hr', -, hlr'⟩ := modal_eig hLR hRL hΛ m
  have hR0 : (fun k => R k m) ≠ 0 := fun h => by simp [h] at hlr'
  have hchar : gflChi g X C M0 N0 μ = 0 := by
    have hdet : (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (matX (gflField g U X) q0).map (algebraMap ℝ ℂ)).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨_, hR0, ?_⟩
      rw [sub_mulVec, hr', smul_mulVec, one_mulVec, sub_self]
    have hB : μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (matX (gflField g U X) q0).map (algebraMap ℝ ℂ) =
        !![μ + g.kp * C, -g.ki, -(g.kp * X * g.kpv), -(g.kp * X * g.kiv);
          C, μ, -(X * g.kpv), -(X * g.kiv);
          -(M0 / g.C2), 0, μ - (N0 - g.kpv * C) / g.C2, g.kiv * C / g.C2; 0, 0, -1, μ] := by
      rw [hA]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have h2 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := rfl
    have h3 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := rfl
    rw [hB, det_succ_column_zero] at hdet
    simp [Fin.sum_univ_succ, det_fin_three, h2, h3] at hdet
    rw [gflChi]
    field_simp at hdet
    linear_combination hdet
  have hμ0 : μ ≠ 0 := by
    rintro h
    rw [h, gflChi] at hchar
    simp at hchar
    rcases hchar with (h1 | h1) | h1
    · exact hki h1
    · exact hkiv h1
    · apply hD
      have h1' : ((C ^ 2 - M0 * X : ℝ) : ℂ) = 0 := by push_cast; exact h1
      have := ofReal_eq_zero.1 h1'
      linear_combination this
  have hr : (matX (gflField g U X) q0).map (algebraMap ℝ ℂ) *ᵥ gflR g X C M0 N0 μ =
      μ • gflR g X C M0 N0 μ := by
    rw [hA, gflChi] at *
    funext i
    fin_cases i <;> simp [gflR, mulVec, dotProduct, Fin.sum_univ_four]
    · linear_combination (-1 : ℂ) * hchar
    · ring
    · field_simp; ring
    · ring
  have hl : gflL g X C M0 μ ᵥ* (matX (gflField g U X) q0).map (algebraMap ℝ ℂ) =
      μ • gflL g X C M0 μ := by
    rw [hA]
    funext i
    fin_cases i <;> simp [gflL, vecMul, dotProduct, Fin.sum_univ_four]
    · field_simp; ring
    · ring
    · rw [gflChi] at hchar
      field_simp
      linear_combination (-1 : ℂ) * hchar
    · field_simp; ring
  obtain ⟨hq, hne⟩ := modal_quotient hLR hRL hΛ hs hr hl (M.map (algebraMap ℝ ℂ))
  have hlr : gflL g X C M0 μ ⬝ᵥ gflR g X C M0 N0 μ = M0 * μ ^ 2 * gflDChi g X C M0 N0 μ := by
    rw [gflChi] at hchar
    simp [gflL, gflR, gflDChi, dotProduct, Fin.sum_univ_four]
    linear_combination (-2 * M0 * μ) * hchar
  have hl0 : gflL g X C M0 μ ≠ 0 := fun h => by
    have := congrFun h 0
    simp [gflL, hμ0, hM'] at this
  have hr0 : gflR g X C M0 N0 μ ≠ 0 := fun h => by
    have := congrFun h 3
    simp [gflR, hμ0, hM'] at this
  have eM : ((S : ℂ) * i0 + g.iq * C) = (M0 : ℂ) := by simp [M0]
  refine ⟨hchar, ?_, ?_⟩
  · rw [eM, ← hlr]; exact hne hl0 hr0
  · rw [eM, ← hlr]; exact hq

/-- **The orbit term of the reduced GFL loop in closed form.** Under the hypotheses of
`modal_gflField`: `(L N̄₂ R)_mm = gflL λ ⬝ (gflN2 gflR λ)/(M₀λ²χ̃'(λ))`, with `gflN2` in the drive
moments of `ζ_ψ = z_δ − ŵ`, `ζ_v = z_v`, `ζ_i = k_pv z_v + k_iv z_dc`. -/
@[tmio M, powerlib_domain]
theorem n2_gflField (g : PCCPort.Params) (U X : ℝ) {q0 : (Fin 4 → ℝ) × (Fin 1 → ℝ)}
    (hv : q0.1 2 = 1) {ψ0 C S i0 : ℝ} (hψ : q0.1 0 - q0.2 0 = ψ0)
    (hC : U * Real.cos ψ0 = C) (hS : U * Real.sin ψ0 = S) (hi : g.idRef q0.1 = i0)
    (hC2 : g.C2 ≠ 0) (hki : g.ki ≠ 0) (hkiv : g.kiv ≠ 0)
    (hD : C ^ 2 - X * (S * i0 + g.iq * C) ≠ 0) (hM : S * i0 + g.iq * C ≠ 0) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {L : Matrix ι (Fin 4) ℂ} {R : Matrix (Fin 4) ι ℂ}
    {lam : ι → ℂ} (hLR : L * R = 1) (hRL : R * L = 1)
    (hΛ : L * (matX (gflField g U X) q0).map (algebraMap ℝ ℂ) * R = diagonal lam) {m : ι}
    (hs : ∀ k, k ≠ m → lam k ≠ lam m) (z : Fin 4 → ℂ) (w : Fin 1 → ℂ) :
    (L * (n2Mean (gflField g U X) q0 z w).map (algebraMap ℝ ℂ) * R) m m =
      gflL g X C (S * i0 + g.iq * C) (lam m) ⬝ᵥ
          ((gflN2 g X C S (S * i0 + g.iq * C) (C * i0 - g.iq * S) (‖z 0 - w 0‖ ^ 2) (‖z 2‖ ^ 2)
            ((z 0 - w 0) * conj (z 2)).re ((z 0 - w 0) * conj (g.kpv * z 2 + g.kiv * z 3)).re
            (z 2 * conj (g.kpv * z 2 + g.kiv * z 3)).re).map (algebraMap ℝ ℂ) *ᵥ
            gflR g X C (S * i0 + g.iq * C) (C * i0 - g.iq * S) (lam m)) /
        ((S * i0 + g.iq * C) * lam m ^ 2 *
          gflDChi g X C (S * i0 + g.iq * C) (C * i0 - g.iq * S) (lam m)) := by
  obtain ⟨-, hne, hq⟩ := modal_gflField g U X hv hψ hC hS hi hC2 hki hkiv hD hM hLR hRL hΛ hs
    (n2Mean (gflField g U X) q0 z w)
  rw [eq_div_iff hne, hq, n2Mean_gflField g U X hv hψ hC hS hi hki hkiv hC2 hD z w]

/-- **A destabilizing GFL example.** `k_p = 2`, `k_i = 10`, `k_pv = k_iv = 5`, `C₂ = 1`, `X = 1/2`,
`C = 1`, `S = 1/2`, `M₀ = 1/2`, `N₀ = 1` (e.g. `i_q = 0`, `i₀ = 1`, so `S = X i₀`): `χ̃(s) =
(s² + 2s + 5)(s² + 4s + 15/2)` (Hurwitz, `λ = −1 + 2j` a root); at `ω = 4` the `v₂`, `x_dc` rows of
the forced response give `ζ_v = κζ_ψ`, `ζ_dc = κζ_ψ/(4j)` with `κ = (32 − 22j)/377`, hence
`(S_ψ, S_v, R_ψv, R_ψi, R_vi) = (1, 4/377, 32/377, 265/754, 20/377)|ζ_ψ|²`, and the real part
of the closed form of `n2_gflField` at `|ζ_ψ| = 1` is `2885/1352 > 0`. -/
@[tmio M, powerlib_domain]
theorem gfl_example_pos (g : PCCPort.Params) (h1 : g.kp = 2) (h2 : g.ki = 10) (h3 : g.kpv = 5)
    (h4 : g.kiv = 5) (h5 : g.C2 = 1) :
    (∀ s : ℂ, gflChi g (1 / 2) 1 (1 / 2) 1 s = (s ^ 2 + 2 * s + 5) * (s ^ 2 + 4 * s + 15 / 2)) ∧
    (4 * I - (1 - g.kpv * 1) / g.C2 + g.kiv * 1 / (g.C2 * (4 * I))) * (32 / 377 - 22 / 377 * I) =
      1 / 2 / g.C2 ∧
    ‖(32 / 377 - 22 / 377 * I : ℂ)‖ ^ 2 = 4 / 377 ∧
    (conj (32 / 377 - 22 / 377 * I : ℂ)).re = 32 / 377 ∧
    (conj ((g.kpv + g.kiv / (4 * I)) * (32 / 377 - 22 / 377 * I))).re = 265 / 754 ∧
    ((32 / 377 - 22 / 377 * I) * conj ((g.kpv + g.kiv / (4 * I)) * (32 / 377 - 22 / 377 * I))).re =
      20 / 377 ∧
    (gflL g (1 / 2) 1 (1 / 2) (-1 + 2 * I) ⬝ᵥ
        ((gflN2 g (1 / 2) 1 (1 / 2) (1 / 2) 1 1 (4 / 377) (32 / 377) (265 / 754) (20 / 377)).map
          (algebraMap ℝ ℂ) *ᵥ gflR g (1 / 2) 1 (1 / 2) 1 (-1 + 2 * I)) /
      ((1 / 2 : ℝ) * (-1 + 2 * I) ^ 2 * gflDChi g (1 / 2) 1 (1 / 2) 1 (-1 + 2 * I))).re =
      2885 / 1352 := by
  refine ⟨fun s => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [gflChi, h1, h2, h3, h4, h5]; push_cast; ring
  · simp only [h3, h4, h5]
    apply Complex.ext <;> simp [div_re, div_im, normSq_apply] <;> norm_num
  · rw [Complex.sq_norm, normSq_apply]; simp; norm_num
  · simp [map_div₀, div_re, div_im]; norm_num
  · simp only [h3, h4]
    simp [div_re, div_im, normSq_apply]; norm_num
  · simp only [h3, h4]
    simp [div_re, div_im, normSq_apply]; norm_num
  · simp [gflL, gflR, gflN2, gflDChi, mulVec, dotProduct, Fin.sum_univ_four, h1, h2, h3, h4, h5]
    rw [div_re]
    simp [normSq_apply, pow_succ]
    norm_num

/-- **A stabilizing GFL example.** `k_p = 2`, `k_i = 10`, `k_pv = k_iv = 5`, `C₂ = 1`, `X = 1/4`,
`C = 1/2`, `S = 1/4`, `M₀ = 1/4`, `N₀ = 1/2` (e.g. `i_q = 0`, `i₀ = 1`): `χ̃(s) =
(s² + 2s + 5)(s² + s + 15/8)` (Hurwitz, `λ = −1 + 2j` a root); at `ω = 4` the `v₂`, `x_dc` rows of
the forced response give `ζ_v = κζ_ψ`, `ζ_dc = κζ_ψ/(4j)` with `κ = (32 − 54j)/985`, hence
`(S_ψ, S_v, R_ψv, R_ψi, R_vi) = (1, 4/985, 32/985, 37/394, 4/197)|ζ_ψ|²`, and the real part
of the closed form of `n2_gflField` at `|ζ_ψ| = 1` is `−47058/107365 < 0`. -/
@[tmio M, powerlib_domain]
theorem gfl_example_neg (g : PCCPort.Params) (h1 : g.kp = 2) (h2 : g.ki = 10) (h3 : g.kpv = 5)
    (h4 : g.kiv = 5) (h5 : g.C2 = 1) :
    (∀ s : ℂ, gflChi g (1 / 4) (1 / 2) (1 / 4) (1 / 2) s =
      (s ^ 2 + 2 * s + 5) * (s ^ 2 + s + 15 / 8)) ∧
    (4 * I - (1 / 2 - g.kpv * (1 / 2)) / g.C2 + g.kiv * (1 / 2) / (g.C2 * (4 * I))) *
        (32 / 985 - 54 / 985 * I) =
      1 / 4 / g.C2 ∧
    ‖(32 / 985 - 54 / 985 * I : ℂ)‖ ^ 2 = 4 / 985 ∧
    (conj (32 / 985 - 54 / 985 * I : ℂ)).re = 32 / 985 ∧
    (conj ((g.kpv + g.kiv / (4 * I)) * (32 / 985 - 54 / 985 * I))).re = 37 / 394 ∧
    ((32 / 985 - 54 / 985 * I) * conj ((g.kpv + g.kiv / (4 * I)) * (32 / 985 - 54 / 985 * I))).re =
      4 / 197 ∧
    (gflL g (1 / 4) (1 / 2) (1 / 4) (-1 + 2 * I) ⬝ᵥ
        ((gflN2 g (1 / 4) (1 / 2) (1 / 4) (1 / 4) (1 / 2) 1 (4 / 985) (32 / 985) (37 / 394)
          (4 / 197)).map
          (algebraMap ℝ ℂ) *ᵥ gflR g (1 / 4) (1 / 2) (1 / 4) (1 / 2) (-1 + 2 * I)) /
      ((1 / 4 : ℝ) * (-1 + 2 * I) ^ 2 *
        gflDChi g (1 / 4) (1 / 2) (1 / 4) (1 / 2) (-1 + 2 * I))).re =
      -47058 / 107365 := by
  refine ⟨fun s => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [gflChi, h1, h2, h3, h4, h5]; push_cast; ring
  · simp only [h3, h4, h5]
    apply Complex.ext <;> simp [div_re, div_im, normSq_apply] <;> norm_num
  · rw [Complex.sq_norm, normSq_apply]; simp; norm_num
  · simp [map_div₀, div_re, div_im]; norm_num
  · simp only [h3, h4]
    simp [div_re, div_im, normSq_apply]; norm_num
  · simp only [h3, h4]
    simp [div_re, div_im, normSq_apply]; norm_num
  · simp [gflL, gflR, gflN2, gflDChi, mulVec, dotProduct, Fin.sum_univ_four, h1, h2, h3, h4, h5]
    rw [div_re]
    simp [normSq_apply, pow_succ]
    norm_num

end powerlib.GFM.FiveTypes
