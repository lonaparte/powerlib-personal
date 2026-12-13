import theorem.GridTiedConverter.GFM.FiveTypes
import theorem.ParametricResonance.LurOrbit
import theorem.Criteria.Routh3
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The second-order orbit terms of the five-types synchronization loops

The five-types pump is the grid angle `θ_g`, an additive input: `A₀' = 0` for every model, so
the detuning shift `δ(m)` of `SecondOrderOrbit.orbit_simple` vanishes and the orbit's
second-order coefficient differs from the `A₁`-only (LTP) one by exactly `(L N̄₂ R)_mm`
(`SecondOrderAveraging.orbit_simple_additive`, `orbit_tipCoeff_additive`; the coupled fields
`X.Params.field c` are `C⁴` by `contDiffAt_field`). This module computes `N̄₂` in closed form for
the synchronization loops of the VSG, the matching GFM, droop and PSC, reduced to Lur'e fields
(`LurOrbit`) with one nonlinearity `P(ψ)`, `ψ = δ − θ_g`; the dVOC and GFL loops, which are not
Lur'e fields, are in `FiveTypesPortOrbit`.

* VSG (`VSG.Params.syncField` on `(δ_v, Δω, p_f)`, `rows_eq_syncField`):
  `χ(s) = 2Hs³ + (2Hω_c + D_p)s² + ω_c D_p s + ω_b ω_c p₁`, `ρ = −ω_b ω_c/χ'(λ)` and
  `Re(1/ρ) = 4H(Im λ)²/(ω_b ω_c) > 0` (`sync_residue`), `κ₀ = 1/p₁`,
  `(L N̄₂ R)_mm = ¼|ζ|²(P''' − P''²/p₁) ρ` with `Re ρ > 0` (`sync_n2`). For `P = K sin`,
  `p₁ = K cos ψ₀ > 0`: `Re (L N̄₂ R)_mm = −|ζ|²K² Re ρ/(4p₁) < 0` for every admissible
  parameter set (stabilizing), and its tip ratio is
  `χ_N = −4Hσ(Im λ)²/(ω_b ω_c K cos ψ₀ sin² ψ₀)` (`sync_n2_sin`).
* Matching (`Matching.Params.syncField` on `(θ₁, v_f, v₁, i_s)`, `rows_eq_syncField`):
  `χ = D + p₁N`, `D(s) = s(s + ω_f)Q(s)`, `Q(s) = C₁τs² + (C₁ + Gτ)s + G + k_dc`,
  `N(s) = ω_b ω_f(τs + 1)`, `1/ρ = −χ'(λ)/N(λ)` (`sync_residue`) and
  `(L N̄₂ R)_mm = ¼|ζ|²(P''' − P''²/p₁) ρ` with `Re ρ > 0 ↔ Re(−χ'(λ)/N(λ)) > 0` (`sync_n2`).
  The sign is not fixed: `Re(−χ'/N) = 1/30500 > 0` at `(ω_b, ω_f, C₁, G, τ, k_dc, p₁) =
  (100, 1, 1/2, 0, 1/20, 305/32, 19/160)` and `= −127/1625 < 0` at
  `(50, 1/2, 1/2, 1/20, 1/2, 13/5, 11/100)`, both with the mode `λ = −1/2 + j`
  (`sync_example_pos`, `sync_example_neg`); for `P = K sin` the orbit term is negative
  (stabilizing) iff `Re(χ'(λ) N̄(λ)) < 0`.
* Droop and PSC (`filterField k ω_f P* P` on `(θ, p_f)`, `θ̇ = k(P* − p_f)`,
  `ṗ_f = ω_f(P(ψ) − p_f)`; droop `k = m_p`, `ω_f = ω_c`, PSC `k = k_psc`;
  `Droop.Params.rows_eq_filterField`, `PSC.Params.rows_eq_filterField`): `χ(s) = s² + ω_f s +
  kω_f p₁`, `ρ = −kω_f/(2λ + ω_f)` and `Re ρ = 0` since a non-real root has `Re λ = −ω_f/2`
  (`filter_residue`), so `(L N̄₂ R)_mm = ¼|ζ|²(P''' − P''²/p₁) ρ` is purely imaginary:
  `Re (L N̄₂ R)_mm = 0` for every `P`, `ζ` and parameter set (`filter_n2`). The orbit leaves the
  tip coefficient of the reduced droop/PSC loops unchanged; it only detunes the mode.
* At the script parameters the reduced VSG loop is not the coupled model: with the calibrated
  `D_p = 15.404…` its characteristic polynomial has a root with positive real part
  (`sync_script_unstable`), while the coupled model's mode has `σ = 0.0189`.

Model boundary.
* The synchronization loops only: stiff grid, the GFL frozen, `q_f` and `E` frozen (VSG), `q_f`
  frozen and the voltage in `e₁` and in the divisor `v₁` of the port power frozen (matching),
  `q_f` frozen (droop), `x_v` and `ℓ` frozen (PSC); the port power `P(ψ)` with three
  derivatives everywhere; modal coordinates of `A₀` with the mode `λ_m` non-real (and
  `Q(λ_m) ≠ 0` for the matching, `p₁ ≠ 0` for droop/PSC).
* Not claimed, and only Floquet or eigenvector computations of the coupled models give them:
  `s₂(m)` (the `A₁` part, the printed `χ`), the value of `(L N̄₂ R)_mm` and of the drive
  amplitude `ζ` for the coupled fields (they need the coupled modal vectors and the response
  `z`), `C` and `ε_F/ε₁` (see `FiveTypesConclusions`, `Model boundary.`). The reduced dVOC and
  GFL loops are in `FiveTypesPortOrbit`. Hurwitz stability of the full matching examples is
  not proved (only the mode `λ = −1/2 + j`).

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05) §1.3 (the LTP
`A₀ + ε Re{A₁e^{jωt}}` "不含非线性轨迹带来的 A₂ 项"), §2 conclusion 4, §5 step 2; scripts
`models.py`, `cal.json`, `metrics_matching_droop_vsg.json` (VSG `σ = 0.0189`, `D_p`).

Results.
* VSG: `VSG.Params.ell_sync`, `VSG.Params.rows_eq_syncField`, `VSG.Params.sync_residue`,
  `VSG.Params.det_matX_sync`, `VSG.Params.sync_n2`, `VSG.Params.sync_n2_sin`,
  `VSG.Params.sync_script_unstable`.
* Matching: `Matching.Params.ell_sync`, `Matching.Params.rows_eq_syncField`,
  `Matching.Params.sync_residue`, `Matching.Params.det_matX_sync`, `Matching.Params.sync_n2`,
  `Matching.Params.sync_example_pos`, `Matching.Params.sync_example_neg`.
* Droop and PSC: `filterA`, `filterField`, `filterField_apply`, `filter_residue`, `filter_n2`,
  `Droop.Params.rows_eq_filterField`, `PSC.Params.rows_eq_filterField`.

Corrections.
* Five-types §1.3, conclusion 4, §5 step 2: the printed `ε_F/ε₁` is the Floquet ratio of the
  LTP, not of the orbit's variational equation; the orbit adds `Re (L N̄₂ R)_mm` to the tip
  coefficient (`δ(m) = 0`), which for the VSG synchronization loop is negative for all
  parameters, for the matching loop has either sign (`sync_example_pos`,
  `sync_example_neg`), and for the droop and PSC power-filter loops is zero for all parameters
  (`filter_n2`): there the orbit shifts only the frequency of the mode.

Family and connection conclusions.
* `rows_eq_syncField` and `rows_eq_filterField` tie the loops to the library rows
  `VSG.Params.rows`, `Matching.Params.rows`, `Droop.Params.rows` and `PSC.Params.rows`; the
  coupled fields `X.Params.field c` enter `orbit_simple_additive` through `contDiffAt_field`.
-/

noncomputable section

namespace powerlib.GFM.FiveTypes
open Matrix Complex
open powerlib.ParametricResonance.LurOrbit (lurField ell ellC ell_apply residue_lur modal_lur
  kappa_lur matX_lur tipRatio_lur)
open powerlib.ParametricResonance.ForcedOrbit (matX n2Mean ofv)

namespace VSG.Params

variable (p : Params)

/-- The synchronization loop of the VSG on `(δ_v, Δω, p_f)` with `q_f`, `E` frozen and the
grid stiff: `δ̇ = ω_b Δω`, `Δω̇ = (P* − p_f − D_p Δω)/(2H)`, `ṗ_f = ω_c(P(δ_v − θ_g) − p_f)`. -/
def syncA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, p.ωb, 0; 0, -p.Dp / (2 * p.H), -1 / (2 * p.H); 0, 0, -p.ωc]

/-- The input vector of the port power. -/
def syncB : Fin 3 → ℝ := ![0, 0, p.ωc]

/-- The constant term. -/
def syncF0 : Fin 3 → ℝ := ![0, p.Ps / (2 * p.H), 0]

/-- The VSG synchronization loop as a Lur'e field in `ψ = δ_v − θ_g`. -/
def syncField (P : ℝ → ℝ) : (Fin 3 → ℝ) × (Fin 1 → ℝ) → Fin 3 → ℝ :=
  lurField p.syncA p.syncF0 p.syncB (Pi.single 0 1) ![1] P

@[tmio M, powerlib_domain]
theorem ell_sync (q : (Fin 3 → ℝ) × (Fin 1 → ℝ)) :
    ell (Pi.single 0 1) ![1] q = q.1 0 - q.2 0 := by
  simp [ell_apply, dotProduct, Pi.single_apply]

/-- **The VSG rows restricted to the synchronization loop** are `syncField` when the port
power is `P(δ_v − θ_g)`. -/
@[tmio M, powerlib_domain]
theorem rows_eq_syncField (P : ℝ → ℝ) (xm : Fin 5 → ℝ) (i1 : ℂ) (θ : ℝ)
    (hP : (termPower (p.xf * I) (emf xm) i1).re = P (xm 0 - θ)) (k : Fin 3) :
    p.rows xm i1 (Fin.castLE (by decide) k) =
      p.syncField P (fun j => xm (Fin.castLE (by decide) j), ![θ]) k := by
  fin_cases k <;>
    simp [rows, syncField, lurField, syncA, syncB, syncF0, ell_sync, hP, dotProduct,
      Fin.sum_univ_three] <;> ring


/-- **The residue of the VSG synchronization mode.** For a mode `λ = λ_m = x + jy`, `y ≠ 0`, of
`A₀ = matX syncField` in modal coordinates and `p₁ = P'(ψ₀)`: the characteristic equation
`χ(λ) = 2Hλ³ + (2Hω_c + D_p)λ² + ω_c D_p λ + ω_b ω_c p₁ = 0`, the modal product
`ρ = (L_m ⬝ b)(c ⬝ R_m)` is `−ω_b ω_c/χ'(λ)`, and `Re(1/ρ) = 4Hy²/(ω_b ω_c)`
(`Im χ(λ) = 0` gives `Re χ'(λ) = −4Hy²`). -/
@[tmio M, powerlib_domain]
theorem sync_residue (hH : p.H ≠ 0) (hωb : p.ωb ≠ 0) (hωc : p.ωc ≠ 0) {P P₁ : ℝ → ℝ}
    (hP : ∀ x, HasDerivAt P (P₁ x) x) (q0 : (Fin 3 → ℝ) × (Fin 1 → ℝ)) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {L : Matrix ι (Fin 3) ℂ} {R : Matrix (Fin 3) ι ℂ}
    {lam : ι → ℂ} (hLR : L * R = 1) (hRL : R * L = 1)
    (hΛ : L * (matX (p.syncField P) q0).map (algebraMap ℝ ℂ) * R = diagonal lam) (m : ι)
    (hy : (lam m).im ≠ 0) :
    2 * p.H * lam m ^ 3 + (2 * p.H * p.ωc + p.Dp) * lam m ^ 2 + p.ωc * p.Dp * lam m +
        p.ωb * p.ωc * P₁ (ell (Pi.single 0 1) ![1] q0) = 0 ∧
      ((fun k => L m k) ⬝ᵥ ofv p.syncB * (ofv (Pi.single 0 1) ⬝ᵥ fun k => R k m))⁻¹ =
        -(6 * p.H * lam m ^ 2 + 2 * (2 * p.H * p.ωc + p.Dp) * lam m + p.ωc * p.Dp) /
          (p.ωb * p.ωc) ∧
      (((fun k => L m k) ⬝ᵥ ofv p.syncB * (ofv (Pi.single 0 1) ⬝ᵥ fun k => R k m))⁻¹).re =
        4 * p.H * (lam m).im ^ 2 / (p.ωb * p.ωc) := by
  set μ := lam m with hμ
  set ρ := (fun k => L m k) ⬝ᵥ ofv p.syncB * (ofv (Pi.single 0 1) ⬝ᵥ fun k => R k m) with hρdef
  set p₁ := P₁ (ell (Pi.single 0 1) ![1] q0)
  have hH' : (p.H : ℂ) ≠ 0 := by exact_mod_cast hH
  have hωb' : (p.ωb : ℂ) ≠ 0 := by exact_mod_cast hωb
  have hωc' : (p.ωc : ℂ) ≠ 0 := by exact_mod_cast hωc
  have hreal : ∀ a : ℝ, μ ≠ a := fun a h => hy (by rw [h, ofReal_im])
  have h0 : μ ≠ 0 := by simpa using hreal 0
  obtain ⟨D1, hD1⟩ : ∃ D1 : ℂ, D1 = 2 * p.H * μ + p.Dp := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D2 : ℂ, D2 = μ + p.ωc := ⟨_, rfl⟩
  have h1 : D1 ≠ 0 := by
    intro h
    exact hreal (-p.Dp / (2 * p.H)) (by push_cast; field_simp; linear_combination hD1.symm.trans h)
  have h2 : D2 ≠ 0 := by
    intro h; exact hreal (-p.ωc) (by push_cast; linear_combination hD2.symm.trans h)
  obtain ⟨u2, hu2⟩ : ∃ x : ℂ, x = p.ωc / D2 := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ x : ℂ, x = -u2 / D1 := ⟨_, rfl⟩
  obtain ⟨u0, hu0⟩ : ∃ x : ℂ, x = p.ωb * u1 / μ := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ x : ℂ, x = u2 / D2 := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ x : ℂ, x = (2 * p.H * u1 - v2) / D1 := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ x : ℂ, x = (u0 + p.ωb * v1) / μ := ⟨_, rfl⟩
  have hA : ∀ v : Fin 3 → ℂ, (p.syncA).map (algebraMap ℝ ℂ) *ᵥ v =
      ![p.ωb * v 1, -p.Dp / (2 * p.H) * v 1 - 1 / (2 * p.H) * v 2, -p.ωc * v 2] := by
    intro v; funext i; fin_cases i <;> simp [syncA, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hu : μ • ![u0, u1, u2] - (p.syncA).map (algebraMap ℝ ℂ) *ᵥ ![u0, u1, u2] =
      ofv p.syncB := by
    rw [hA]; funext i; fin_cases i <;> simp [syncB, ofv]
    · rw [hu0]; field_simp; ring
    · rw [hu1]; field_simp; rw [hD1]; ring
    · rw [hu2]; field_simp; rw [hD2]
  have hu₂ : μ • ![v0, v1, v2] - (p.syncA).map (algebraMap ℝ ℂ) *ᵥ ![v0, v1, v2] =
      ![u0, u1, u2] := by
    rw [hA]; funext i; fin_cases i <;> simp
    · rw [hv0]; field_simp; ring
    · rw [hv1]; field_simp; rw [hD1]; ring
    · rw [hv2]; field_simp; rw [hD2]
  have hinj : ∀ v, μ • v - (p.syncA).map (algebraMap ℝ ℂ) *ᵥ v = 0 → v = 0 := by
    intro v hv
    rw [hA] at hv
    have e0 := congrFun hv 0
    have e1 := congrFun hv 1
    have e2 := congrFun hv 2
    simp at e0 e1 e2
    have hv2 : v 2 = 0 := by
      have : D2 * v 2 = 0 := by rw [hD2]; linear_combination e2
      exact (mul_eq_zero.1 this).resolve_left h2
    have hv1 : v 1 = 0 := by
      rw [hv2] at e1
      have : D1 * v 1 = 0 := by
        rw [hD1]; field_simp at e1; linear_combination e1
      exact (mul_eq_zero.1 this).resolve_left h1
    have hv0 : v 0 = 0 := by
      rw [hv1] at e0; simpa [h0] using e0
    funext i; fin_cases i <;> simp [hv0, hv1, hv2]
  obtain ⟨hc1, hc2⟩ := residue_lur (A := p.syncA) (f0 := p.syncF0) (b := p.syncB)
    (c := Pi.single 0 1) (d := ![1]) hP q0 hLR hRL hΛ m hu hu₂ hinj
  have hcu : ofv (Pi.single 0 1) ⬝ᵥ ![u0, u1, u2] = u0 := by
    simp [ofv, dotProduct, Fin.sum_univ_three, Pi.single_apply]
  have hcv : ofv (Pi.single 0 1) ⬝ᵥ ![v0, v1, v2] = v0 := by
    simp [ofv, dotProduct, Fin.sum_univ_three, Pi.single_apply]
  rw [hcu] at hc1
  rw [hcv] at hc2
  change (p₁ : ℂ) * u0 = 1 at hc1
  change (p₁ : ℂ) ^ 2 * ρ * v0 = 1 at hc2
  -- `q(μ) u₀ = −ω_b ω_c` and `q(μ)² v₀ = −ω_b ω_c q'(μ)`
  have hqu : μ * D1 * D2 * u0 = -(p.ωb * p.ωc) := by
    rw [hu0, hu1, hu2]; field_simp
  have hqv : (μ * D1 * D2) ^ 2 * v0 =
      -(p.ωb * p.ωc) * (6 * p.H * μ ^ 2 + 2 * (2 * p.H * p.ωc + p.Dp) * μ + p.ωc * p.Dp) := by
    rw [hv0, hv1, hv2, hu0, hu1, hu2]; field_simp; rw [hD1, hD2]; ring
  have hchar : 2 * p.H * μ ^ 3 + (2 * p.H * p.ωc + p.Dp) * μ ^ 2 + p.ωc * p.Dp * μ +
      p.ωb * p.ωc * (p₁ : ℂ) = 0 := by
    have hq : μ * D1 * D2 = 2 * p.H * μ ^ 3 + (2 * p.H * p.ωc + p.Dp) * μ ^ 2 +
        p.ωc * p.Dp * μ := by rw [hD1, hD2]; ring
    linear_combination (-(μ * D1 * D2)) * hc1 + (p₁ : ℂ) * hqu - hq
  have hρ0 : ρ ≠ 0 := by rintro h; rw [h] at hc2; simp at hc2
  have hρ : ρ⁻¹ = -(6 * p.H * μ ^ 2 + 2 * (2 * p.H * p.ωc + p.Dp) * μ + p.ωc * p.Dp) /
      (p.ωb * p.ωc) := by
    have hp : μ * D1 * D2 + p.ωb * p.ωc * p₁ = 0 := by
      linear_combination (-(μ * D1 * D2)) * hc1 + (p₁ : ℂ) * hqu
    have hinv : ρ⁻¹ = (p₁ : ℂ) ^ 2 * v0 :=
      (eq_inv_of_mul_eq_one_left (by linear_combination hc2 : (p₁ : ℂ) ^ 2 * v0 * ρ = 1)).symm
    rw [hinv, eq_div_iff (mul_ne_zero hωb' hωc')]
    have hk : (p.ωb * p.ωc : ℂ) * ((p₁ : ℂ) ^ 2 * v0 * (p.ωb * p.ωc) +
        (6 * p.H * μ ^ 2 + 2 * (2 * p.H * p.ωc + p.Dp) * μ + p.ωc * p.Dp)) = 0 := by
      linear_combination hqv + v0 * ((p₁ : ℂ) * (p.ωb * p.ωc) - μ * D1 * D2) * hp
    linear_combination (mul_eq_zero.1 hk).resolve_left (mul_ne_zero hωb' hωc')
  refine ⟨hchar, hρ, ?_⟩
  rw [hρ]
  clear_value μ
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, μ = ⟨x, y⟩ := ⟨μ.re, μ.im, rfl⟩
  have hy : y ≠ 0 := hy
  have hIm : y * (6 * p.H * x ^ 2 - 2 * p.H * y ^ 2 + 2 * (2 * p.H * p.ωc + p.Dp) * x +
      p.ωc * p.Dp) = 0 := by
    have := congrArg Complex.im hchar
    simp [pow_succ] at this
    linear_combination this
  have hIm' : 6 * p.H * x ^ 2 + 2 * (2 * p.H * p.ωc + p.Dp) * x + p.ωc * p.Dp =
      2 * p.H * y ^ 2 := by
    have := (mul_eq_zero.1 hIm).resolve_left hy
    linear_combination this
  rw [div_re]
  simp [pow_two, Complex.normSq_apply]
  field_simp
  linear_combination (-1) * hIm'

/-- `det A₀ = −ω_b ω_c P'(ψ₀)/(2H)`. -/
@[tmio M, powerlib_domain]
theorem det_matX_sync (hH : p.H ≠ 0) {P P₁ : ℝ → ℝ} (hP : ∀ x, HasDerivAt P (P₁ x) x)
    (q0 : (Fin 3 → ℝ) × (Fin 1 → ℝ)) :
    (matX (p.syncField P) q0).det =
      -(p.ωb * p.ωc * P₁ (ell (Pi.single 0 1) ![1] q0)) / (2 * p.H) := by
  rw [syncField, matX_lur hP, det_fin_three]
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply]
  simp [syncA, syncB]
  field_simp

/-- **The orbit term of the VSG synchronization mode in closed form.** For the Lur'e loop
`syncField`, a mode `λ_m = x + jy` (`y ≠ 0`) in modal coordinates, `p₁ = P'(ψ₀) ≠ 0` and
`ζ = c ⬝ z − ŵ`: `(L N̄₂ R)_mm = ¼|ζ|²(P'''(ψ₀) − P''(ψ₀)²/p₁) ρ` (`κ₀ = 1/p₁`, the angle enters
only through `ψ`), and `Re ρ > 0` for `H, ω_b, ω_c > 0` (`sync_residue`): the sign of the orbit
term is the sign of `P''' − P''²/p₁` for all parameters. -/
@[tmio M, powerlib_domain]
theorem sync_n2 (hH : 0 < p.H) (hωb : 0 < p.ωb) (hωc : 0 < p.ωc) {P P₁ P₂ P₃ : ℝ → ℝ}
    (hPc : ContDiff ℝ 3 P) (hP : ∀ x, HasDerivAt P (P₁ x) x)
    (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x) (hP₂ : ∀ x, HasDerivAt P₂ (P₃ x) x)
    (q0 : (Fin 3 → ℝ) × (Fin 1 → ℝ)) (hp : P₁ (ell (Pi.single 0 1) ![1] q0) ≠ 0)
    (z : Fin 3 → ℂ) (w : Fin 1 → ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι (Fin 3) ℂ} {R : Matrix (Fin 3) ι ℂ} {lam : ι → ℂ} (hLR : L * R = 1)
    (hRL : R * L = 1)
    (hΛ : L * (matX (p.syncField P) q0).map (algebraMap ℝ ℂ) * R = diagonal lam) (m : ι)
    (hy : (lam m).im ≠ 0) :
    (L * (n2Mean (p.syncField P) q0 z w).map (algebraMap ℝ ℂ) * R) m m =
        ((‖ellC (Pi.single 0 1) ![1] z w‖ ^ 2 / 4 * (P₃ (ell (Pi.single 0 1) ![1] q0) -
          P₂ (ell (Pi.single 0 1) ![1] q0) ^ 2 / P₁ (ell (Pi.single 0 1) ![1] q0)) : ℝ) : ℂ) *
          ((fun k => L m k) ⬝ᵥ ofv p.syncB * (ofv (Pi.single 0 1) ⬝ᵥ fun k => R k m)) ∧
      0 < ((fun k => L m k) ⬝ᵥ ofv p.syncB * (ofv (Pi.single 0 1) ⬝ᵥ fun k => R k m)).re := by
  have hdet : IsUnit (matX (p.syncField P) q0).det := by
    rw [det_matX_sync p hH.ne' hP]
    exact isUnit_iff_ne_zero.2 (div_ne_zero (neg_ne_zero.2 (mul_ne_zero
      (mul_ne_zero hωb.ne' hωc.ne') hp)) (by positivity))
  have hκ := kappa_lur (A := p.syncA) (f0 := p.syncF0) (b := p.syncB) (c := Pi.single 0 1)
    (d := ![1]) hP q0 (by funext i; fin_cases i <;> simp [syncA, mulVec, dotProduct,
      Fin.sum_univ_three]) (by simp [dotProduct, Fin.sum_univ_three]) hp hdet
  refine ⟨?_, ?_⟩
  · show (L * (n2Mean (lurField p.syncA p.syncF0 p.syncB (Pi.single 0 1) ![1] P) q0 z
      w).map (algebraMap ℝ ℂ) * R) m m = _
    rw [(modal_lur hPc hP hP₁ hP₂ q0 z w L R m m).2, hκ, mul_one_div]
  · obtain ⟨-, -, hre⟩ := p.sync_residue hH.ne' hωb.ne' hωc.ne' hP q0 hLR hRL hΛ m hy
    set ρ := (fun k => L m k) ⬝ᵥ ofv p.syncB * (ofv (Pi.single 0 1) ⬝ᵥ fun k => R k m)
    have hpos : 0 < (ρ⁻¹).re := by
      rw [hre]
      have : (lam m).im ^ 2 > 0 := by positivity
      positivity
    rw [inv_re] at hpos
    have hns : 0 ≤ normSq ρ := normSq_nonneg ρ
    by_contra h
    have : ρ.re / normSq ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hns
    linarith

/-- **The VSG orbit term for a sinusoidal port power `P = K sin ψ`.** With `p₁ = K cos ψ₀ > 0`:
`P''' − P''²/p₁ = −K²/p₁`, so `Re (L N̄₂ R)_mm = −|ζ|²K² Re ρ/(4p₁) ≤ 0`, `< 0` for `ζ ≠ 0`: the
orbit term of the VSG synchronization mode is stabilizing for all `H, ω_b, ω_c > 0`, `D_p`, `K`
and `ψ₀` with `K cos ψ₀ > 0`. Its contribution to the tip ratio (`ε₁ = 2σ/G`,
`G = |P''| |ζ| |ρ|`) is `χ_N = −4Hσy²/(ω_b ω_c K cos ψ₀ sin² ψ₀)` (`tipRatio_lur`). -/
@[tmio M, powerlib_domain]
theorem sync_n2_sin (hH : 0 < p.H) (hωb : 0 < p.ωb) (hωc : 0 < p.ωc) (K : ℝ)
    (q0 : (Fin 3 → ℝ) × (Fin 1 → ℝ)) (hp : 0 < K * Real.cos (ell (Pi.single 0 1) ![1] q0))
    (z : Fin 3 → ℂ) (w : Fin 1 → ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι (Fin 3) ℂ} {R : Matrix (Fin 3) ι ℂ} {lam : ι → ℂ} (hLR : L * R = 1)
    (hRL : R * L = 1)
    (hΛ : L * (matX (p.syncField fun x => K * Real.sin x) q0).map (algebraMap ℝ ℂ) * R =
      diagonal lam) (m : ι) (hy : (lam m).im ≠ 0) :
    ((L * (n2Mean (p.syncField fun x => K * Real.sin x) q0 z w).map (algebraMap ℝ ℂ) * R)
        m m).re = -(‖ellC (Pi.single 0 1) ![1] z w‖ ^ 2 * K ^ 2 /
          (4 * (K * Real.cos (ell (Pi.single 0 1) ![1] q0)))) *
        ((fun k => L m k) ⬝ᵥ ofv p.syncB * (ofv (Pi.single 0 1) ⬝ᵥ fun k => R k m)).re ∧
      (ellC (Pi.single 0 1) ![1] z w ≠ 0 →
        ((L * (n2Mean (p.syncField fun x => K * Real.sin x) q0 z w).map (algebraMap ℝ ℂ) * R)
          m m).re < 0) ∧
      ∀ σ : ℝ, σ ≠ 0 → Real.sin (ell (Pi.single 0 1) ![1] q0) ≠ 0 →
        ellC (Pi.single 0 1) ![1] z w ≠ 0 →
        (2 * σ / (|-(K * Real.sin (ell (Pi.single 0 1) ![1] q0))| *
          ‖ellC (Pi.single 0 1) ![1] z w‖ *
          ‖(fun k => L m k) ⬝ᵥ ofv p.syncB * (ofv (Pi.single 0 1) ⬝ᵥ fun k => R k m)‖)) ^ 2 *
          ((L * (n2Mean (p.syncField fun x => K * Real.sin x) q0 z w).map (algebraMap ℝ ℂ) *
            R) m m).re / σ =
        -(4 * p.H * σ * (lam m).im ^ 2) / (p.ωb * p.ωc *
          (K * Real.cos (ell (Pi.single 0 1) ![1] q0)) *
          Real.sin (ell (Pi.single 0 1) ![1] q0) ^ 2) := by
  have hd0 : ∀ x, HasDerivAt (fun x => K * Real.sin x) (K * Real.cos x) x :=
    fun x => (Real.hasDerivAt_sin x).const_mul K
  have hd1 : ∀ x, HasDerivAt (fun x => K * Real.cos x) (-(K * Real.sin x)) x :=
    fun x => ((Real.hasDerivAt_cos x).const_mul K).congr_deriv (by ring)
  have hd2 : ∀ x, HasDerivAt (fun x => -(K * Real.sin x)) (-(K * Real.cos x)) x :=
    fun x => ((Real.hasDerivAt_sin x).const_mul K).neg
  obtain ⟨hN, hρ⟩ := p.sync_n2 hH hωb hωc (contDiff_const.mul Real.contDiff_sin) hd0 hd1 hd2
    q0 hp.ne' z w hLR hRL hΛ m hy
  set ψ := ell (Pi.single 0 1) ![1] q0
  set ρ := (fun k => L m k) ⬝ᵥ ofv p.syncB * (ofv (Pi.single 0 1) ⬝ᵥ fun k => R k m)
  set ζ := ellC (Pi.single 0 1) ![1] z w
  have hK : K ≠ 0 := by rintro rfl; simp at hp
  have hc : Real.cos ψ ≠ 0 := by rintro h; rw [h] at hp; simp at hp
  have hcoef0 : -(K * Real.cos ψ) - (-(K * Real.sin ψ)) ^ 2 / (K * Real.cos ψ) =
      -(K ^ 2 / (K * Real.cos ψ)) := by
    have h1 : K ^ 2 = K ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by
      rw [Real.sin_sq_add_cos_sq, mul_one]
    conv_rhs => rw [h1]
    field_simp
    ring
  have hcoef : ‖ζ‖ ^ 2 / 4 * (-(K * Real.cos ψ) - (-(K * Real.sin ψ)) ^ 2 / (K * Real.cos ψ)) =
      -(‖ζ‖ ^ 2 * K ^ 2 / (4 * (K * Real.cos ψ))) := by
    rw [hcoef0]; ring
  have hre : ((L * (n2Mean (p.syncField fun x => K * Real.sin x) q0 z w).map
      (algebraMap ℝ ℂ) * R) m m).re = -(‖ζ‖ ^ 2 * K ^ 2 / (4 * (K * Real.cos ψ))) * ρ.re := by
    rw [hN, re_ofReal_mul, hcoef]
  refine ⟨hre, fun hζ => ?_, fun σ hσ hs hζ => ?_⟩
  · rw [hre]
    have : 0 < ‖ζ‖ ^ 2 * K ^ 2 / (4 * (K * Real.cos ψ)) := by
      have : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
      positivity
    nlinarith
  · have hρ0 : ρ ≠ 0 := by rintro h; rw [h] at hρ; simp at hρ
    rw [hN, tipRatio_lur hσ (neg_ne_zero.2 (mul_ne_zero hK hs)) hζ hρ0,
      (p.sync_residue hH.ne' hωb.ne' hωc.ne' hd0 q0 hLR hRL hΛ m hy).2.2, hcoef0]
    field_simp

/-- **The reduced VSG loop at the script's parameters is unstable.** With `H = 5`,
`ω_b = 2π·50`, `ω_c = 2π·5`, the calibrated `D_p = 15.404323920261906` (`cal.json`) and the
stiff-grid operating point `E = V = 1`, `X = 0.558`, `P* = 0.5` (`p₁ = K cos ψ₀ =
√(K² − P*²)`, `K = 1/0.558`), the Routh gap `(2Hω_c + D_p) D_p < 2H ω_b p₁` holds, so `χ` has a
root with positive real part (`Criteria.exists_cubic_root_re_pos_of_gap`): the coupled model's
mode (`σ = 0.0189`) is not the mode of the reduced loop, and the closed form of `sync_n2_sin`
cannot be evaluated at the script parameters with the reduced loop. -/
@[tmio M, powerlib_domain]
theorem sync_script_unstable (hH : p.H = 5) (hωb : p.ωb = 2 * Real.pi * 50)
    (hωc : p.ωc = 2 * Real.pi * 5) (hD : p.Dp = 15404323920261906 / 10 ^ 15) :
    ∃ s : ℂ, 2 * p.H * s ^ 3 + (2 * p.H * p.ωc + p.Dp) * s ^ 2 + p.ωc * p.Dp * s +
      p.ωb * p.ωc * Real.sqrt ((1 / (558 / 1000)) ^ 2 - (1 / 2) ^ 2) = 0 ∧ 0 < s.re := by
  set p₁ := Real.sqrt ((1 / (558 / 1000)) ^ 2 - (1 / 2) ^ 2)
  have hp₁ : 172 / 100 ≤ p₁ := Real.le_sqrt_of_sq_le (by norm_num)
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  have hgap : (2 * p.H * p.ωc + p.Dp) / (2 * p.H) * (p.ωc * p.Dp / (2 * p.H)) <
      p.ωb * p.ωc * p₁ / (2 * p.H) := by
    rw [hH, hωb, hωc, hD]
    rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hp₁ (by positivity : (0 : ℝ) ≤ Real.pi ^ 2)]
  obtain ⟨s, hs, hre⟩ := Criteria.exists_cubic_root_re_pos_of_gap hgap
  refine ⟨s, ?_, hre⟩
  have hH0 : (p.H : ℂ) ≠ 0 := by rw [hH]; norm_num
  push_cast at hs
  field_simp at hs
  linear_combination hs

end VSG.Params

namespace Matching.Params

variable (p : Params)

/-- The synchronization loop of the matching GFM on `(θ₁, v_f, v₁, i_s)` with `q_f` frozen, the
grid stiff and the port power `Re{e₁ī₁}/v₁ = P(θ₁ − θ_g)` (the voltage in `e₁` and the divisor
frozen): `θ̇₁ = ω_b(v_f − 1)`, `v̇_f = ω_f(v₁ − v_f)`, `v̇₁ = (i_s − G v₁ − P)/C₁`,
`i̇_s = (I* − k_dc(v₁ − 1) − i_s)/τ`. -/
def syncA : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, p.ωb, 0, 0; 0, -p.ωf, p.ωf, 0; 0, 0, -p.G / p.C1, 1 / p.C1;
    0, 0, -p.kdc / p.τ, -1 / p.τ]

/-- The input vector of the port power. -/
def syncB : Fin 4 → ℝ := ![0, 0, -1 / p.C1, 0]

/-- The constant term. -/
def syncF0 : Fin 4 → ℝ := ![-p.ωb, 0, 0, (p.Istar + p.kdc) / p.τ]

/-- The matching synchronization loop as a Lur'e field in `ψ = θ₁ − θ_g`. -/
def syncField (P : ℝ → ℝ) : (Fin 4 → ℝ) × (Fin 1 → ℝ) → Fin 4 → ℝ :=
  lurField p.syncA p.syncF0 p.syncB (Pi.single 0 1) ![1] P

@[tmio M, powerlib_domain]
theorem ell_sync (q : (Fin 4 → ℝ) × (Fin 1 → ℝ)) :
    ell (Pi.single 0 1) ![1] q = q.1 0 - q.2 0 := by
  simp [ell_apply, dotProduct, Pi.single_apply]

/-- **The matching rows restricted to the synchronization loop** are `syncField` when the port
power term is `P(θ₁ − θ_g)`. -/
@[tmio M, powerlib_domain]
theorem rows_eq_syncField (P : ℝ → ℝ) (xm : Fin 5 → ℝ) (i1 : ℂ) (θ : ℝ)
    (hP : (termPower 0 (p.emf xm) i1).re / xm 2 = P (xm 0 - θ)) (k : Fin 4) :
    p.rows xm i1 (Fin.castLE (by decide) k) =
      p.syncField P (fun j => xm (Fin.castLE (by decide) j), ![θ]) k := by
  fin_cases k <;>
    simp [rows, syncField, lurField, syncA, syncB, syncF0, ell_sync, hP, dotProduct,
      Fin.sum_univ_four] <;> ring

/-- **The residue of the matching synchronization mode.** For a mode `λ = λ_m`, `Im λ ≠ 0`, of
`A₀ = matX syncField` in modal coordinates with `Q(λ) = C₁τλ² + (C₁ + Gτ)λ + G + k_dc ≠ 0`
(`λ` not a mode of the open DC loop) and `p₁ = P'(ψ₀)`: with `D(s) = s(s + ω_f)Q(s)` and
`N(s) = ω_b ω_f(τs + 1)`, the characteristic equation `χ(λ) = D(λ) + p₁N(λ) = 0` holds and
`1/ρ = −χ'(λ)/N(λ)`, `ρ = (L_m ⬝ b)(c ⬝ R_m)`. -/
@[tmio M, powerlib_domain]
theorem sync_residue (hC : p.C1 ≠ 0) (hτ : p.τ ≠ 0) (hωb : p.ωb ≠ 0) (hωf : p.ωf ≠ 0)
    {P P₁ : ℝ → ℝ} (hP : ∀ x, HasDerivAt P (P₁ x) x) (q0 : (Fin 4 → ℝ) × (Fin 1 → ℝ))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι (Fin 4) ℂ} {R : Matrix (Fin 4) ι ℂ}
    {lam : ι → ℂ} (hLR : L * R = 1) (hRL : R * L = 1)
    (hΛ : L * (matX (p.syncField P) q0).map (algebraMap ℝ ℂ) * R = diagonal lam) (m : ι)
    (hy : (lam m).im ≠ 0)
    (hQ : p.C1 * p.τ * lam m ^ 2 + (p.C1 + p.G * p.τ) * lam m + p.G + p.kdc ≠ 0) :
    lam m * (lam m + p.ωf) *
        (p.C1 * p.τ * lam m ^ 2 + (p.C1 + p.G * p.τ) * lam m + p.G + p.kdc) +
      P₁ (ell (Pi.single 0 1) ![1] q0) * (p.ωb * p.ωf * (p.τ * lam m + 1)) = 0 ∧
    ((fun k => L m k) ⬝ᵥ ofv p.syncB * (ofv (Pi.single 0 1) ⬝ᵥ fun k => R k m))⁻¹ =
      -(((lam m + p.ωf) + lam m) *
            (p.C1 * p.τ * lam m ^ 2 + (p.C1 + p.G * p.τ) * lam m + p.G + p.kdc) +
          lam m * (lam m + p.ωf) * (2 * p.C1 * p.τ * lam m + (p.C1 + p.G * p.τ)) +
          P₁ (ell (Pi.single 0 1) ![1] q0) * (p.ωb * p.ωf * p.τ)) /
        (p.ωb * p.ωf * (p.τ * lam m + 1)) := by
  set μ := lam m with hμ
  set ρ := (fun k => L m k) ⬝ᵥ ofv p.syncB * (ofv (Pi.single 0 1) ⬝ᵥ fun k => R k m) with hρdef
  set p₁ := P₁ (ell (Pi.single 0 1) ![1] q0)
  have hC' : (p.C1 : ℂ) ≠ 0 := by exact_mod_cast hC
  have hτ' : (p.τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  have hωb' : (p.ωb : ℂ) ≠ 0 := by exact_mod_cast hωb
  have hωf' : (p.ωf : ℂ) ≠ 0 := by exact_mod_cast hωf
  have hreal : ∀ a : ℝ, μ ≠ a := fun a h => hy (by rw [h, ofReal_im])
  have h0 : μ ≠ 0 := by simpa using hreal 0
  obtain ⟨D1, hD1⟩ : ∃ D1 : ℂ, D1 = μ + p.ωf := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℂ, T = p.τ * μ + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q : ℂ, Q = p.C1 * p.τ * μ ^ 2 + (p.C1 + p.G * p.τ) * μ + p.G + p.kdc :=
    ⟨_, rfl⟩
  have h1 : D1 ≠ 0 := by
    intro h; exact hreal (-p.ωf) (by push_cast; linear_combination hD1.symm.trans h)
  have hT0 : T ≠ 0 := by
    intro h
    exact hreal (-1 / p.τ) (by push_cast; field_simp; linear_combination hT.symm.trans h)
  have hQ0 : Q ≠ 0 := hQd ▸ hQ
  have hQT : (p.C1 * μ + p.G) * T + p.kdc = Q := by rw [hT, hQd]; ring
  obtain ⟨u2, hu2⟩ : ∃ x : ℂ, x = -T / Q := ⟨_, rfl⟩
  obtain ⟨u3, hu3⟩ : ∃ x : ℂ, x = p.kdc / Q := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ x : ℂ, x = p.ωf * u2 / D1 := ⟨_, rfl⟩
  obtain ⟨u0, hu0⟩ : ∃ x : ℂ, x = p.ωb * u1 / μ := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ x : ℂ, x = (p.τ * u3 + p.C1 * T * u2) / Q := ⟨_, rfl⟩
  obtain ⟨v3, hv3⟩ : ∃ x : ℂ, x = (p.C1 * μ + p.G) * v2 - p.C1 * u2 := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ x : ℂ, x = (u1 + p.ωf * v2) / D1 := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ x : ℂ, x = (u0 + p.ωb * v1) / μ := ⟨_, rfl⟩
  have hA : ∀ v : Fin 4 → ℂ, (p.syncA).map (algebraMap ℝ ℂ) *ᵥ v =
      ![p.ωb * v 1, -p.ωf * v 1 + p.ωf * v 2, -p.G / p.C1 * v 2 + 1 / p.C1 * v 3,
        -p.kdc / p.τ * v 2 - 1 / p.τ * v 3] := by
    intro v; funext i; fin_cases i <;> simp [syncA, mulVec, dotProduct, Fin.sum_univ_four]
    all_goals ring
  have hu : μ • ![u0, u1, u2, u3] - (p.syncA).map (algebraMap ℝ ℂ) *ᵥ ![u0, u1, u2, u3] =
      ofv p.syncB := by
    rw [hA]; funext i; fin_cases i <;> simp [syncB, ofv]
    · rw [hu0]; field_simp; ring
    · rw [hu1]; field_simp; rw [hD1]; ring
    · rw [hu2, hu3]; field_simp; linear_combination (-1 : ℂ) * hQT
    · rw [hu2, hu3]; field_simp; linear_combination (-(p.kdc : ℂ)) * hT
  have hu₂ : μ • ![v0, v1, v2, v3] - (p.syncA).map (algebraMap ℝ ℂ) *ᵥ ![v0, v1, v2, v3] =
      ![u0, u1, u2, u3] := by
    rw [hA]; funext i; fin_cases i <;> simp
    · rw [hv0]; field_simp; ring
    · rw [hv1]; field_simp; rw [hD1]; ring
    · rw [hv3]; field_simp; ring
    · have hv2' : Q * v2 = p.τ * u3 + p.C1 * T * u2 := by rw [hv2]; field_simp
      have key : T * v3 + p.kdc * v2 = p.τ * u3 := by
        rw [hv3]; linear_combination v2 * hQT + hv2'
      field_simp
      linear_combination key - v3 * hT
  have hinj : ∀ v, μ • v - (p.syncA).map (algebraMap ℝ ℂ) *ᵥ v = 0 → v = 0 := by
    intro v hv
    rw [hA] at hv
    have e0 := congrFun hv 0
    have e1 := congrFun hv 1
    have e2 := congrFun hv 2
    have e3 := congrFun hv 3
    simp at e0 e1 e2 e3
    have h3 : v 3 = (p.C1 * μ + p.G) * v 2 := by field_simp at e2; linear_combination -e2
    have hv2 : v 2 = 0 := by
      have : Q * v 2 = 0 := by
        rw [h3] at e3; field_simp at e3
        linear_combination e3 - v 2 * hQT + (p.C1 * μ + p.G) * v 2 * hT
      exact (mul_eq_zero.1 this).resolve_left hQ0
    have hv3 : v 3 = 0 := by rw [h3, hv2, mul_zero]
    have hv1 : v 1 = 0 := by
      have : D1 * v 1 = 0 := by rw [hv2] at e1; rw [hD1]; linear_combination e1
      exact (mul_eq_zero.1 this).resolve_left h1
    have hv0 : v 0 = 0 := by
      rw [hv1] at e0; simpa [h0] using e0
    funext i; fin_cases i <;> simp [hv0, hv1, hv2, hv3]
  obtain ⟨hc1, hc2⟩ := residue_lur (A := p.syncA) (f0 := p.syncF0) (b := p.syncB)
    (c := Pi.single 0 1) (d := ![1]) hP q0 hLR hRL hΛ m hu hu₂ hinj
  have hcu : ofv (Pi.single 0 1) ⬝ᵥ ![u0, u1, u2, u3] = u0 := by
    simp [ofv, dotProduct, Fin.sum_univ_four, Pi.single_apply]
  have hcv : ofv (Pi.single 0 1) ⬝ᵥ ![v0, v1, v2, v3] = v0 := by
    simp [ofv, dotProduct, Fin.sum_univ_four, Pi.single_apply]
  rw [hcu] at hc1
  rw [hcv] at hc2
  change (p₁ : ℂ) * u0 = 1 at hc1
  change (p₁ : ℂ) ^ 2 * ρ * v0 = 1 at hc2
  have hqu : μ * D1 * Q * u0 = -(p.ωb * p.ωf * T) := by
    rw [hu0, hu1, hu2]; field_simp
  have hp : μ * D1 * Q + p₁ * (p.ωb * p.ωf * T) = 0 := by
    linear_combination (-(μ * D1 * Q)) * hc1 + (p₁ : ℂ) * hqu
  have hqv : (μ * D1 * Q) ^ 2 * v0 = p.ωb * p.ωf * p.τ * (μ * D1 * Q) -
      p.ωb * p.ωf * T * (D1 * Q + μ * Q + μ * D1 * (2 * p.C1 * p.τ * μ + (p.C1 + p.G * p.τ))) := by
    rw [hv0, hv1, hv2, hu0, hu1, hu2, hu3]
    field_simp
    rw [hD1, hT, hQd]
    ring
  have hρ0 : ρ ≠ 0 := by rintro h; rw [h] at hc2; simp at hc2
  have hinv : ρ⁻¹ = (p₁ : ℂ) ^ 2 * v0 :=
    (eq_inv_of_mul_eq_one_left (by linear_combination hc2 : (p₁ : ℂ) ^ 2 * v0 * ρ = 1)).symm
  rw [← hD1, ← hT, ← hQd]
  refine ⟨by linear_combination hp, ?_⟩
  have hN : (p.ωb * p.ωf * T : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero hωb' hωf') hT0
  rw [hinv, eq_div_iff hN]
  have hk : (p.ωb * p.ωf * T : ℂ) * ((p₁ : ℂ) ^ 2 * v0 * (p.ωb * p.ωf * T) +
      ((D1 + μ) * Q + μ * D1 * (2 * p.C1 * p.τ * μ + (p.C1 + p.G * p.τ)) +
        p₁ * (p.ωb * p.ωf * p.τ))) = 0 := by
    linear_combination hqv + (v0 * (p₁ * (p.ωb * p.ωf * T) - μ * D1 * Q) +
      p.ωb * p.ωf * p.τ) * hp
  linear_combination (mul_eq_zero.1 hk).resolve_left hN

/-- `det A₀ = P'(ψ₀) ω_b ω_f/(C₁τ)`. -/
@[tmio M, powerlib_domain]
theorem det_matX_sync {P P₁ : ℝ → ℝ} (hP : ∀ x, HasDerivAt P (P₁ x) x)
    (q0 : (Fin 4 → ℝ) × (Fin 1 → ℝ)) :
    (matX (p.syncField P) q0).det =
      P₁ (ell (Pi.single 0 1) ![1] q0) * p.ωb * p.ωf / (p.C1 * p.τ) := by
  have hM : matX (p.syncField P) q0 = !![0, p.ωb, 0, 0; 0, -p.ωf, p.ωf, 0;
      -(P₁ (ell (Pi.single 0 1) ![1] q0) / p.C1), 0, -p.G / p.C1, 1 / p.C1;
      0, 0, -p.kdc / p.τ, -1 / p.τ] := by
    rw [syncField, matX_lur hP]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> simp [syncA, syncB]
    ring
  have h22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := rfl
  rw [hM, det_succ_column_zero]
  simp [Fin.sum_univ_succ, det_fin_three, h22]
  ring

/-- **The orbit term of the matching synchronization mode in closed form.** For the Lur'e loop
`syncField`, a mode `λ_m` (`Im λ_m ≠ 0`, `Q(λ_m) ≠ 0`) in modal coordinates, `p₁ = P'(ψ₀) ≠ 0`
and `ζ = c ⬝ z − ŵ`: `(L N̄₂ R)_mm = ¼|ζ|²(P'''(ψ₀) − P''(ψ₀)²/p₁) ρ` with
`1/ρ = −χ'(λ_m)/N(λ_m)` (`sync_residue`), and `Re ρ > 0 ↔ Re(−χ'(λ_m)/N(λ_m)) > 0`. Unlike the
VSG the sign of `Re(1/ρ)` is not fixed by the parameters' signs (`sync_example_pos`,
`sync_example_neg`). -/
@[tmio M, powerlib_domain]
theorem sync_n2 (hC : p.C1 ≠ 0) (hτ : p.τ ≠ 0) (hωb : p.ωb ≠ 0) (hωf : p.ωf ≠ 0)
    {P P₁ P₂ P₃ : ℝ → ℝ} (hPc : ContDiff ℝ 3 P) (hP : ∀ x, HasDerivAt P (P₁ x) x)
    (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x) (hP₂ : ∀ x, HasDerivAt P₂ (P₃ x) x)
    (q0 : (Fin 4 → ℝ) × (Fin 1 → ℝ)) (hp : P₁ (ell (Pi.single 0 1) ![1] q0) ≠ 0)
    (z : Fin 4 → ℂ) (w : Fin 1 → ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι (Fin 4) ℂ} {R : Matrix (Fin 4) ι ℂ} {lam : ι → ℂ} (hLR : L * R = 1)
    (hRL : R * L = 1)
    (hΛ : L * (matX (p.syncField P) q0).map (algebraMap ℝ ℂ) * R = diagonal lam) (m : ι)
    (hy : (lam m).im ≠ 0)
    (hQ : p.C1 * p.τ * lam m ^ 2 + (p.C1 + p.G * p.τ) * lam m + p.G + p.kdc ≠ 0) :
    (L * (n2Mean (p.syncField P) q0 z w).map (algebraMap ℝ ℂ) * R) m m =
        ((‖ellC (Pi.single 0 1) ![1] z w‖ ^ 2 / 4 * (P₃ (ell (Pi.single 0 1) ![1] q0) -
          P₂ (ell (Pi.single 0 1) ![1] q0) ^ 2 / P₁ (ell (Pi.single 0 1) ![1] q0)) : ℝ) : ℂ) *
          ((fun k => L m k) ⬝ᵥ ofv p.syncB * (ofv (Pi.single 0 1) ⬝ᵥ fun k => R k m)) ∧
      (0 < ((fun k => L m k) ⬝ᵥ ofv p.syncB * (ofv (Pi.single 0 1) ⬝ᵥ fun k => R k m)).re ↔
        0 < (-(((lam m + p.ωf) + lam m) *
            (p.C1 * p.τ * lam m ^ 2 + (p.C1 + p.G * p.τ) * lam m + p.G + p.kdc) +
          lam m * (lam m + p.ωf) * (2 * p.C1 * p.τ * lam m + (p.C1 + p.G * p.τ)) +
          P₁ (ell (Pi.single 0 1) ![1] q0) * (p.ωb * p.ωf * p.τ)) /
        (p.ωb * p.ωf * (p.τ * lam m + 1))).re) := by
  have hdet : IsUnit (matX (p.syncField P) q0).det := by
    rw [det_matX_sync p hP]
    exact isUnit_iff_ne_zero.2 (div_ne_zero (mul_ne_zero (mul_ne_zero hp hωb) hωf)
      (mul_ne_zero hC hτ))
  have hκ := kappa_lur (A := p.syncA) (f0 := p.syncF0) (b := p.syncB) (c := Pi.single 0 1)
    (d := ![1]) hP q0 (by funext i; fin_cases i <;> simp [syncA, mulVec, dotProduct,
      Fin.sum_univ_four]) (by simp [dotProduct, Fin.sum_univ_four]) hp hdet
  obtain ⟨-, hρ⟩ := p.sync_residue hC hτ hωb hωf hP q0 hLR hRL hΛ m hy hQ
  refine ⟨?_, ?_⟩
  · show (L * (n2Mean (lurField p.syncA p.syncF0 p.syncB (Pi.single 0 1) ![1] P) q0 z
      w).map (algebraMap ℝ ℂ) * R) m m = _
    rw [(modal_lur hPc hP hP₁ hP₂ q0 z w L R m m).2, hκ, mul_one_div]
  · rw [← hρ]
    set ρ := (fun k => L m k) ⬝ᵥ ofv p.syncB * (ofv (Pi.single 0 1) ⬝ᵥ fun k => R k m)
    rw [inv_re]
    by_cases hρ0 : ρ = 0
    · simp [hρ0]
    · exact (div_pos_iff_of_pos_right (normSq_pos.2 hρ0)).symm

/-- **A stabilizing matching example.** `ω_b = 100`, `ω_f = 1`, `C₁ = 1/2`, `G = 0`, `τ = 1/20`,
`k_dc = 305/32`, `p₁ = 19/160`: `λ = −1/2 + j` is a root of `χ`, `Q(λ) ≠ 0` and
`Re(−χ'(λ)/N(λ)) = 1/30500 > 0`, so `Re ρ > 0` (`sync_n2`) and the orbit term has the sign of
`P''' − P''²/p₁` (negative for `P = K sin`, `p₁ = K cos ψ₀ > 0`). -/
@[tmio M, powerlib_domain]
theorem sync_example_pos (h1 : p.ωb = 100) (h2 : p.ωf = 1) (h3 : p.C1 = 1 / 2) (h4 : p.G = 0)
    (h5 : p.τ = 1 / 20) (h6 : p.kdc = 305 / 32) :
    (-1 / 2 + I) * ((-1 / 2 + I) + p.ωf) * (p.C1 * p.τ * (-1 / 2 + I) ^ 2 +
        (p.C1 + p.G * p.τ) * (-1 / 2 + I) + p.G + p.kdc) +
      ((19 / 160 : ℝ) : ℂ) * (p.ωb * p.ωf * (p.τ * (-1 / 2 + I) + 1)) = 0 ∧
    p.C1 * p.τ * (-1 / 2 + I) ^ 2 + (p.C1 + p.G * p.τ) * (-1 / 2 + I) + p.G + p.kdc ≠ 0 ∧
    (-((((-1 / 2 + I) + p.ωf) + (-1 / 2 + I)) *
          (p.C1 * p.τ * (-1 / 2 + I) ^ 2 + (p.C1 + p.G * p.τ) * (-1 / 2 + I) + p.G + p.kdc) +
        (-1 / 2 + I) * ((-1 / 2 + I) + p.ωf) *
          (2 * p.C1 * p.τ * (-1 / 2 + I) + (p.C1 + p.G * p.τ)) +
        ((19 / 160 : ℝ) : ℂ) * (p.ωb * p.ωf * p.τ)) /
      (p.ωb * p.ωf * (p.τ * (-1 / 2 + I) + 1))).re = 1 / 30500 := by
  simp only [h1, h2, h3, h4, h5, h6]
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [pow_two] <;> norm_num
  · intro h
    have := congrArg Complex.im h
    simp [pow_two] at this
    norm_num at this
  · rw [div_re]
    simp [pow_two, normSq_apply]
    norm_num

/-- **A destabilizing matching example.** `ω_b = 50`, `ω_f = 1/2`, `C₁ = 1/2`, `G = 1/20`,
`τ = 1/2`, `k_dc = 13/5`, `p₁ = 11/100`: `λ = −1/2 + j` is a root of `χ`, `Q(λ) ≠ 0` and
`Re(−χ'(λ)/N(λ)) = −127/1625 < 0`, so `Re ρ < 0` and the orbit term has the sign opposite to
`P''' − P''²/p₁` (positive for `P = K sin`, `p₁ = K cos ψ₀ > 0`). -/
@[tmio M, powerlib_domain]
theorem sync_example_neg (h1 : p.ωb = 50) (h2 : p.ωf = 1 / 2) (h3 : p.C1 = 1 / 2)
    (h4 : p.G = 1 / 20) (h5 : p.τ = 1 / 2) (h6 : p.kdc = 13 / 5) :
    (-1 / 2 + I) * ((-1 / 2 + I) + p.ωf) * (p.C1 * p.τ * (-1 / 2 + I) ^ 2 +
        (p.C1 + p.G * p.τ) * (-1 / 2 + I) + p.G + p.kdc) +
      ((11 / 100 : ℝ) : ℂ) * (p.ωb * p.ωf * (p.τ * (-1 / 2 + I) + 1)) = 0 ∧
    p.C1 * p.τ * (-1 / 2 + I) ^ 2 + (p.C1 + p.G * p.τ) * (-1 / 2 + I) + p.G + p.kdc ≠ 0 ∧
    (-((((-1 / 2 + I) + p.ωf) + (-1 / 2 + I)) *
          (p.C1 * p.τ * (-1 / 2 + I) ^ 2 + (p.C1 + p.G * p.τ) * (-1 / 2 + I) + p.G + p.kdc) +
        (-1 / 2 + I) * ((-1 / 2 + I) + p.ωf) *
          (2 * p.C1 * p.τ * (-1 / 2 + I) + (p.C1 + p.G * p.τ)) +
        ((11 / 100 : ℝ) : ℂ) * (p.ωb * p.ωf * p.τ)) /
      (p.ωb * p.ωf * (p.τ * (-1 / 2 + I) + 1))).re = -127 / 1625 := by
  simp only [h1, h2, h3, h4, h5, h6]
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [pow_two] <;> norm_num
  · intro h
    have := congrArg Complex.im h
    simp [pow_two] at this
    norm_num at this
  · rw [div_re]
    simp [pow_two, normSq_apply]
    norm_num

end Matching.Params

/-! ### The power-filter synchronization loop of droop and PSC -/

/-- The linear part of the power-filter loop on `(θ, p_f)`: `θ̇ = k(P* − p_f)`,
`ṗ_f = ω_f(P(θ − θ_g) − p_f)`. -/
def filterA (k ωf : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, -k; 0, -ωf]

/-- The power-filter synchronization loop (droop: `k = m_p`, `ω_f = ω_c`; PSC: `k = k_psc`) as
a Lur'e field in `ψ = θ − θ_g`, with the grid angle as input; the equations are those of
`PSCCore.field` (`k`, `ω_f`, `P* = Pref`). -/
def filterField (k ωf Ps : ℝ) (P : ℝ → ℝ) : (Fin 2 → ℝ) × (Fin 1 → ℝ) → Fin 2 → ℝ :=
  lurField (filterA k ωf) ![k * Ps, 0] ![0, ωf] (Pi.single 0 1) ![1] P

/-- `filterField k ω_f P* P (x, w) = (k(P* − p_f), ω_f(P(θ − θ_g) − p_f))`. -/
@[tmio M, powerlib_domain]
theorem filterField_apply (k ωf Ps : ℝ) (P : ℝ → ℝ) (q : (Fin 2 → ℝ) × (Fin 1 → ℝ)) :
    filterField k ωf Ps P q = ![k * (Ps - q.1 1), ωf * (P (q.1 0 - q.2 0) - q.1 1)] := by
  have he : ell (Pi.single 0 1) ![1] q = q.1 0 - q.2 0 := by
    simp [ell_apply, dotProduct, Pi.single_apply]
  funext i
  fin_cases i <;> simp [filterField, lurField, filterA, he, dotProduct] <;> ring

/-- **The residue of the power-filter mode is purely imaginary.** For a mode `λ = λ_m`,
`Im λ ≠ 0`, of `A₀ = matX filterField` in modal coordinates and `p₁ = P'(ψ₀)`: the
characteristic equation `χ(λ) = λ² + ω_f λ + k ω_f p₁ = 0` holds, `1/ρ = −χ'(λ)/(k ω_f) =
−(2λ + ω_f)/(k ω_f)`, `ρ = (L_m ⬝ b)(c ⬝ R_m)`, and `Re ρ = 0` (`Im λ ≠ 0` forces
`Re λ = −ω_f/2`). -/
@[tmio M, powerlib_domain]
theorem filter_residue {k ωf Ps : ℝ} (hk : k ≠ 0) (hωf : ωf ≠ 0) {P P₁ : ℝ → ℝ}
    (hP : ∀ x, HasDerivAt P (P₁ x) x) (q0 : (Fin 2 → ℝ) × (Fin 1 → ℝ)) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {L : Matrix ι (Fin 2) ℂ} {R : Matrix (Fin 2) ι ℂ}
    {lam : ι → ℂ} (hLR : L * R = 1) (hRL : R * L = 1)
    (hΛ : L * (matX (filterField k ωf Ps P) q0).map (algebraMap ℝ ℂ) * R = diagonal lam)
    (m : ι) (hy : (lam m).im ≠ 0) :
    lam m ^ 2 + ωf * lam m + k * ωf * P₁ (ell (Pi.single 0 1) ![1] q0) = 0 ∧
      ((fun j => L m j) ⬝ᵥ ofv ![0, ωf] * (ofv (Pi.single 0 1) ⬝ᵥ fun j => R j m))⁻¹ =
        -(2 * lam m + ωf) / (k * ωf) ∧
      ((fun j => L m j) ⬝ᵥ ofv ![0, ωf] * (ofv (Pi.single 0 1) ⬝ᵥ fun j => R j m)).re = 0 := by
  set μ := lam m with hμ
  set ρ := (fun j => L m j) ⬝ᵥ ofv ![0, ωf] * (ofv (Pi.single 0 1) ⬝ᵥ fun j => R j m)
    with hρdef
  set p₁ := P₁ (ell (Pi.single 0 1) ![1] q0)
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hωf' : (ωf : ℂ) ≠ 0 := by exact_mod_cast hωf
  have hreal : ∀ a : ℝ, μ ≠ a := fun a h => hy (by rw [h, ofReal_im])
  have h0 : μ ≠ 0 := by simpa using hreal 0
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = μ + ωf := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := by
    intro h; exact hreal (-ωf) (by push_cast; linear_combination hD.symm.trans h)
  obtain ⟨u1, hu1⟩ : ∃ x : ℂ, x = ωf / D := ⟨_, rfl⟩
  obtain ⟨u0, hu0⟩ : ∃ x : ℂ, x = -(k * u1) / μ := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ x : ℂ, x = u1 / D := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ x : ℂ, x = (u0 - k * v1) / μ := ⟨_, rfl⟩
  have hA : ∀ v : Fin 2 → ℂ, (filterA k ωf).map (algebraMap ℝ ℂ) *ᵥ v =
      ![-k * v 1, -ωf * v 1] := by
    intro v; funext i; fin_cases i <;> simp [filterA, mulVec, dotProduct]
  have hu : μ • ![u0, u1] - (filterA k ωf).map (algebraMap ℝ ℂ) *ᵥ ![u0, u1] =
      ofv ![0, ωf] := by
    rw [hA]; funext i; fin_cases i <;> simp [ofv]
    · rw [hu0]; field_simp; ring
    · rw [hu1]; field_simp; rw [hD]
  have hu₂ : μ • ![v0, v1] - (filterA k ωf).map (algebraMap ℝ ℂ) *ᵥ ![v0, v1] =
      ![u0, u1] := by
    rw [hA]; funext i; fin_cases i <;> simp
    · rw [hv0]; field_simp; ring
    · rw [hv1]; field_simp; rw [hD]
  have hinj : ∀ v, μ • v - (filterA k ωf).map (algebraMap ℝ ℂ) *ᵥ v = 0 → v = 0 := by
    intro v hv
    rw [hA] at hv
    have e0 := congrFun hv 0
    have e1 := congrFun hv 1
    simp at e0 e1
    have hv1 : v 1 = 0 := by
      have : D * v 1 = 0 := by rw [hD]; linear_combination e1
      exact (mul_eq_zero.1 this).resolve_left hD0
    have hv0 : v 0 = 0 := by
      rw [hv1] at e0; simpa [h0] using e0
    funext i; fin_cases i <;> simp [hv0, hv1]
  obtain ⟨hc1, hc2⟩ := residue_lur (A := filterA k ωf) (f0 := ![k * Ps, 0]) (b := ![0, ωf])
    (c := Pi.single 0 1) (d := ![1]) hP q0 hLR hRL hΛ m hu hu₂ hinj
  have hcu : ofv (Pi.single 0 1) ⬝ᵥ ![u0, u1] = u0 := by
    simp [ofv, dotProduct, Pi.single_apply]
  have hcv : ofv (Pi.single 0 1) ⬝ᵥ ![v0, v1] = v0 := by
    simp [ofv, dotProduct, Pi.single_apply]
  rw [hcu] at hc1
  rw [hcv] at hc2
  change (p₁ : ℂ) * u0 = 1 at hc1
  change (p₁ : ℂ) ^ 2 * ρ * v0 = 1 at hc2
  have hqu : μ * D * u0 = -(k * ωf) := by
    rw [hu0, hu1]; field_simp
  have hqv : (μ * D) ^ 2 * v0 = -(k * ωf) * (2 * μ + ωf) := by
    rw [hv0, hv1, hu0, hu1]; field_simp; rw [hD]; ring
  have hchar : μ ^ 2 + ωf * μ + k * ωf * (p₁ : ℂ) = 0 := by
    have hq : μ * D = μ ^ 2 + ωf * μ := by rw [hD]; ring
    linear_combination (-(μ * D)) * hc1 + (p₁ : ℂ) * hqu - hq
  have hρ : ρ⁻¹ = -(2 * μ + ωf) / (k * ωf) := by
    have hp : μ * D + k * ωf * p₁ = 0 := by
      linear_combination (-(μ * D)) * hc1 + (p₁ : ℂ) * hqu
    have hinv : ρ⁻¹ = (p₁ : ℂ) ^ 2 * v0 :=
      (eq_inv_of_mul_eq_one_left (by linear_combination hc2 : (p₁ : ℂ) ^ 2 * v0 * ρ = 1)).symm
    rw [hinv, eq_div_iff (mul_ne_zero hk' hωf')]
    have hkk : (k * ωf : ℂ) * ((p₁ : ℂ) ^ 2 * v0 * (k * ωf) + (2 * μ + ωf)) = 0 := by
      linear_combination hqv + v0 * ((p₁ : ℂ) * (k * ωf) - μ * D) * hp
    linear_combination (mul_eq_zero.1 hkk).resolve_left (mul_ne_zero hk' hωf')
  refine ⟨hchar, hρ, ?_⟩
  have hre : (ρ⁻¹).re = 0 := by
    rw [hρ]
    clear_value μ
    obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, μ = ⟨x, y⟩ := ⟨μ.re, μ.im, rfl⟩
    have hy : y ≠ 0 := hy
    have hIm : y * (2 * x + ωf) = 0 := by
      have := congrArg Complex.im hchar
      simp [pow_two] at this
      linear_combination this
    have hx : 2 * x + ωf = 0 := (mul_eq_zero.1 hIm).resolve_left hy
    rw [div_re]
    simp [Complex.normSq_apply]
    left
    linear_combination (-1) * hx
  rw [inv_re] at hre
  by_cases hρ0 : ρ = 0
  · simp [hρ0]
  · exact (div_eq_zero_iff.1 hre).resolve_right (normSq_pos.2 hρ0).ne'

/-- **The orbit term of the power-filter mode vanishes in real part.** For `filterField`
(droop, PSC synchronization loop), a mode `λ_m` (`Im λ_m ≠ 0`) in modal coordinates,
`p₁ = P'(ψ₀) ≠ 0` and `ζ = c ⬝ z − ŵ`: `(L N̄₂ R)_mm = ¼|ζ|²(P'''(ψ₀) − P''(ψ₀)²/p₁) ρ` with
`ρ = −k ω_f/(2λ_m + ω_f)` purely imaginary (`filter_residue`), so
`Re (L N̄₂ R)_mm = 0` for every `P`, `ζ` and parameter set. -/
@[tmio M, powerlib_domain]
theorem filter_n2 {k ωf Ps : ℝ} (hk : k ≠ 0) (hωf : ωf ≠ 0) {P P₁ P₂ P₃ : ℝ → ℝ}
    (hPc : ContDiff ℝ 3 P) (hP : ∀ x, HasDerivAt P (P₁ x) x)
    (hP₁ : ∀ x, HasDerivAt P₁ (P₂ x) x) (hP₂ : ∀ x, HasDerivAt P₂ (P₃ x) x)
    (q0 : (Fin 2 → ℝ) × (Fin 1 → ℝ)) (hp : P₁ (ell (Pi.single 0 1) ![1] q0) ≠ 0)
    (z : Fin 2 → ℂ) (w : Fin 1 → ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι (Fin 2) ℂ} {R : Matrix (Fin 2) ι ℂ} {lam : ι → ℂ} (hLR : L * R = 1)
    (hRL : R * L = 1)
    (hΛ : L * (matX (filterField k ωf Ps P) q0).map (algebraMap ℝ ℂ) * R = diagonal lam)
    (m : ι) (hy : (lam m).im ≠ 0) :
    (L * (n2Mean (filterField k ωf Ps P) q0 z w).map (algebraMap ℝ ℂ) * R) m m =
        ((‖ellC (Pi.single 0 1) ![1] z w‖ ^ 2 / 4 * (P₃ (ell (Pi.single 0 1) ![1] q0) -
          P₂ (ell (Pi.single 0 1) ![1] q0) ^ 2 / P₁ (ell (Pi.single 0 1) ![1] q0)) : ℝ) : ℂ) *
          (-(k * ωf) / (2 * lam m + ωf)) ∧
      ((L * (n2Mean (filterField k ωf Ps P) q0 z w).map (algebraMap ℝ ℂ) * R) m m).re = 0 := by
  have hdet : IsUnit (matX (filterField k ωf Ps P) q0).det := by
    rw [filterField, matX_lur hP, det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply]
    simp [filterA]
    exact ⟨hk, hp, hωf⟩
  have hκ := kappa_lur (A := filterA k ωf) (f0 := ![k * Ps, 0]) (b := ![0, ωf])
    (c := Pi.single 0 1) (d := ![1]) hP q0 (by funext i; fin_cases i <;> simp [filterA,
      mulVec, dotProduct]) (by simp [dotProduct]) hp hdet
  obtain ⟨-, hρ, hre⟩ := filter_residue hk hωf hP q0 hLR hRL hΛ m hy
  have hm : (L * (n2Mean (filterField k ωf Ps P) q0 z w).map (algebraMap ℝ ℂ) * R) m m =
      ((‖ellC (Pi.single 0 1) ![1] z w‖ ^ 2 / 4 * (P₃ (ell (Pi.single 0 1) ![1] q0) -
        P₂ (ell (Pi.single 0 1) ![1] q0) ^ 2 / P₁ (ell (Pi.single 0 1) ![1] q0)) : ℝ) : ℂ) *
        ((fun j => L m j) ⬝ᵥ ofv ![0, ωf] * (ofv (Pi.single 0 1) ⬝ᵥ fun j => R j m)) := by
    show (L * (n2Mean (lurField (filterA k ωf) ![k * Ps, 0] ![0, ωf] (Pi.single 0 1) ![1] P)
      q0 z w).map (algebraMap ℝ ℂ) * R) m m = _
    rw [(modal_lur hPc hP hP₁ hP₂ q0 z w L R m m).2, hκ, mul_one_div]
  refine ⟨?_, ?_⟩
  · rw [hm, ← inv_inv ((fun j => L m j) ⬝ᵥ ofv ![0, ωf] * _), hρ, inv_div, neg_div,
      div_neg]
  · rw [hm, re_ofReal_mul, hre, mul_zero]

namespace Droop.Params

variable (p : Params)

/-- **The droop rows restricted to the synchronization loop** `(δ_g, p_f)` are
`filterField m_p ω_c P*` when the port power is `Re S₁ = P(δ_g − θ_g)` (`q_f` frozen). -/
@[tmio M, powerlib_domain]
theorem rows_eq_filterField (P : ℝ → ℝ) (xm : Fin 3 → ℝ) (i1 : ℂ) (θ : ℝ)
    (hP : (termPower (p.xf * I) (p.emf xm) i1).re = P (xm 0 - θ)) (k : Fin 2) :
    p.rows xm i1 (Fin.castLE (by decide) k) =
      filterField p.mp p.ωc p.Ps P (fun j => xm (Fin.castLE (by decide) j), ![θ]) k := by
  rw [filterField_apply]
  fin_cases k <;> simp [rows, hP]

end Droop.Params

namespace PSC.Params

variable (p : Params)

/-- **The PSC rows restricted to the synchronization loop** `(θ₁, p_f)` are
`filterField k_psc ω_f P*` when the port power is `Re S₁ = P(θ₁ − θ_g)` (`x_v`, `ℓ` frozen). -/
@[tmio M, powerlib_domain]
theorem rows_eq_filterField (P : ℝ → ℝ) (xm : Fin 5 → ℝ) (i1 : ℂ) (θ : ℝ)
    (hP : (termPower ((p.ra : ℂ) + p.xf * I) (p.emf xm) i1).re = P (xm 0 - θ)) (k : Fin 2) :
    p.rows xm i1 (Fin.castLE (by decide) k) =
      filterField p.kpsc p.ωf p.Ps P (fun j => xm (Fin.castLE (by decide) j), ![θ]) k := by
  rw [filterField_apply]
  fin_cases k <;> simp [rows, hP]

end PSC.Params

end powerlib.GFM.FiveTypes
