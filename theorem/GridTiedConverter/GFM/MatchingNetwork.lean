import theorem.GridTiedConverter.GFM.DroopNetwork

/-! # Matching control with a dynamic series link: the exact pump and the full-order ratio (20)

The six-state matching core of the source's check 3 (`verification/check_matching.py`): states
`(θ, v_f, v, i_s, i_d, i_q)`, the EMF `m_a v e^{jθ}` proportional to the DC voltage, the series
link with its electromagnetic dynamics in the frame of the nominal grid frequency, the DC current
`i_dc = m_a Re(e^{jθ} ī)`, grid angle `θ_g` as input. The pump coefficient is derived exactly in
kernel form (as `PSCFull`, `DroopNetwork`): Park rotations of the network rows and of the DC row,
plus the bilinearity `E = m_a v`. For a lossless link at a Hopf mode the network kernel cancels
against the `E = m_a v` term through the frequency kinematics `z_v = ρ_v(jω) z_θ`, up to a term of
order `1/ω_f`, and the exact ratio is the matching report's (20).

Model boundary.
* `θ̇ = ω_b(v_f − 1)`, `v̇_f = ω_f(v − v_f)`, `C v̇ = i_s − G v − i_dc`,
  `τ i̇_s = I* − k_dc(v − 1) − i_s`, `(X/ω_b) i̇ = m_a v e^{jθ} − V e^{jθ_g} − Z i`, `Z = R + jX`
  (`field`, `SeriesLink.net`; the DC current `i_dc = m_a Re(e^{jθ} ī)` is the port quantity
  `SeriesLink.pw`, `SeriesLink.pw_real`: `Model` extends the shared link submodel `SeriesLink`
  with amplitude `A = m_a`); constant `m_a`, `V`, `X` (the grid-frequency dependence of the
  reactance considered in the single matching report is not in this model).
* Coordinates `(θ, v_f, v, i_s, i, ī)` with complexified model functions; equilibrium
  `v₀ = v_f0 = 1`, `θ₀ = δ₀`, `θ_g = 0`. `Coeffs.J` of `Model.coeffs` is the derivative of
  `Model.field` at the equilibrium (`Model.field_line`). The entries of `Coeffs.A1` are those of
  the directional derivatives of the Jacobian entries along the forced response
  (`SeriesLink.line_pwδ`, `line_pwi`, `line_pwm`, `line_netδ`, `line_netv`); this part is
  entrywise, not one theorem about `Model.field`.

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07, "五类构网型变流器参数振荡的
统一元素级比较：A₀、A₁ 与 Γ") §3 (matching core), Table 4 and Table 5 (matching: the Park element
`(v, δ)` and its `K_rot/K = O(δ₀²)`), §5.4 (property (ii): (22) with `S = c_κ` against the
matching report's (20), "差别为 `O((c_κ − 1)μ_p² tan δ₀)`"), §5.5 (matching: "三个 `O(μ_p)` 效应
由运动学关系 `z_v/v = jμ_p z_θc` 精确相消"), §8 ("matching 的全阶形式"), and
`verification/check_matching.py`.

Results (generic core, `Coeffs`).
* `right_eig`, `left_eig`, `left_right` (`u_v = C/D'(λ)`), `forced_eq` (`z_θ = −K_d(s)/D(s)`,
  `D(s) = M(s) ρ_v(s) + K_θ(s)`, `M(s) = Cs + G + k_dc/(τs + 1) + K_v(s)`).
* `pump_kernel` — `g = (1/D'(λ)) [−P_θθ z_θ − z_θ(K_v(s₁) + K_v(s₂) − K_v(λ))
  + z_v(H_j(s₁) − H_j(λ)) + z_θ ρ_v(s₂)(H_j(s₂) − H_j(λ)) + H_d(s₁)]`, `z_v = ρ_v(s₁) z_θ`.
* `pump_kernel_mul` — the same cleared of `D'(λ)`, regrouped as `−P_θθ z_θ + H_d(s₁)` plus the
  kernel.

Results (the model, `Model`).
* `field_line` — `Coeffs.J` of `coeffs δ₀` is the Jacobian of `field` at the equilibrium.

Results (the model, `Model`, lossless link).
* The transfers `K_v`, `H_j` are the amplitude transfers of the link (`SeriesLink.tin`,
  `SeriesLink.tqu`; lossless: `K_v(s) = (m_a²/X) ω_b s/(s² + ω_b²)`,
  `H_j(s) = (m_a²/X) ω_b²/(s² + ω_b²)`, `SeriesLink.amp_lossless`), `K_d`, `H_d` its grid-angle
  transfers (the direct term with the sideband reactances `X(1 ± μ)`,
  `SeriesLink.volt_lossless`); `P_θθ = −i_dc0` and the Park element
  `P_θ = −(m_a² − m_a V cos δ₀)/X` (`SeriesLink.pw_lossless`).
* `Kθ_zero` (`K_θ(0) = P_θ + H_j(0) = m_a V cos δ₀/X`: the network path carries `m_a²/X`, the Park
  element the rest), `ρv_imag` (`z_v = jμ(1 + jω/ω_f) z_θ`).
* `kernel_hopf` — at `λ = jΩ`, `ω = 2Ω` the network kernel is
  `−z_θ · 12 (m_a²/X) ω_b Ω⁴/(ω_f (ω_b² − Ω²)(ω_b² − 4Ω²))`: the rotation and `E = m_a v` terms
  cancel except for the measurement filter.
* `pump_hopf` — exactly
  `D'(λ) g = −K [tan δ₀ S + (μ² tan δ₀ − jμ)/(1 − μ²)] − z_θ · 12 (m_a²/X) ω_b Ω⁴/(ω_f …)`,
  `S = 1 − z_θ`, `K = m_a V cos δ₀/X` (in the form without `tan`).
* `report20_sub_report22` — `(20) − (22) = tan δ₀ μ² (1 − S)/(1 − μ²)`
  (`DroopNetwork.Model.exact_sub_report22` with `Q = 0`).

Corrections.
* The full-order form of the sideband ratio is the matching report's (20),
  `tan δ₀ S + (μ² tan δ₀ − jμ)/(1 − μ²)`, exact at a Hopf mode for an ideal measurement filter
  (`pump_hopf`), not the unified report's (22); the same structure holds for droop
  (`DroopNetwork.Model.pump_lossless`). The numerically smaller deviation of (22) reported in §8
  comes from `S ≈ c_κ`, `σ ≠ 0` and the `1/ω_f` term, not from the form of (22).
* The exact cancellation of §5.5 is `kernel_hopf`: with `z_v = jμ z_θ` (ideal filter) the network
  kernel vanishes at the Hopf mode; for a finite filter it is `O(Ω⁴/ω_f)`.

Family and connection conclusions.
None: static evidence on the matching core with a dynamic link (linearization, modulation,
eigentriple, pump coefficient).
-/

noncomputable section
namespace powerlib.GFM
namespace MatchingNetwork
open Complex ComplexConjugate Matrix

/-! ## Generic linear algebra of the matching core with a dynamic network -/

/-- Equilibrium data in the coordinates `(θ, v_f, v, i_s, i, ī)` (`v₀ = 1`). -/
structure Coeffs where
  ωb : ℂ
  ωf : ℂ
  C : ℂ
  G : ℂ
  τ : ℂ
  kdc : ℂ
  av : ℂ
  abv : ℂ
  e : ℂ
  eb : ℂ
  bi : ℂ
  bm : ℂ
  Pθ : ℂ
  Pi : ℂ
  Pm : ℂ
  Pθθ : ℂ

namespace Coeffs

variable (q : Coeffs)

/-- `ρ_v(s) = s(s + ω_f)/(ω_b ω_f)`: the DC voltage per converter angle (frequency kinematics). -/
def ρv (s : ℂ) : ℂ := s * (s + q.ωf) / (q.ωb * q.ωf)
/-- Network transfers of the EMF `m_a v e^{jθ}`: `Δi = h(s)(jΔθ + Δv)`, `Δī = h̃(s)(−jΔθ + Δv)`. -/
def h (s : ℂ) : ℂ := q.av / (s + q.e)
def ht (s : ℂ) : ℂ := q.abv / (s + q.eb)
def d (s : ℂ) : ℂ := q.bi / (s + q.e)
def dt (s : ℂ) : ℂ := q.bm / (s + q.eb)
/-- In-phase and quadrature DC-current transfers. -/
def Kv (s : ℂ) : ℂ := q.Pi * q.h s + q.Pm * q.ht s
def Hj (s : ℂ) : ℂ := I * (q.Pi * q.h s - q.Pm * q.ht s)
def Kd (s : ℂ) : ℂ := q.Pi * q.d s + q.Pm * q.dt s
def Hd (s : ℂ) : ℂ := I * (q.Pi * q.d s - q.Pm * q.dt s)
/-- `K_θ(s) = P_θ + H_j(s)`: DC current per converter angle. -/
def Kθ (s : ℂ) : ℂ := q.Pθ + q.Hj s
/-- `M(s) = C s + G + k_dc/(τ s + 1) + K_v(s)`. -/
def M (s : ℂ) : ℂ := q.C * s + q.G + q.kdc / (q.τ * s + 1) + q.Kv s
/-- Characteristic function `D(s) = M(s) ρ_v(s) + K_θ(s)`. -/
def D (s : ℂ) : ℂ := q.M s * q.ρv s + q.Kθ s
/-- `D'(s)`. -/
def Dd (s : ℂ) : ℂ :=
  (2 * s + q.ωf) * q.M s / (q.ωb * q.ωf) + q.C * q.ρv s -
    q.τ * q.kdc * q.ρv s / (q.τ * s + 1) ^ 2 - q.Pi * q.h s * (I + q.ρv s) / (s + q.e) -
      q.Pm * q.ht s * (-I + q.ρv s) / (s + q.eb)

def J : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0, q.ωb, 0, 0, 0, 0;
    0, -q.ωf, q.ωf, 0, 0, 0;
    -q.Pθ / q.C, 0, -q.G / q.C, 1 / q.C, -q.Pi / q.C, -q.Pm / q.C;
    0, 0, -q.kdc / q.τ, -1 / q.τ, 0, 0;
    I * q.av, 0, q.av, 0, -q.e, 0;
    -I * q.abv, 0, q.abv, 0, 0, -q.eb]

def B : Fin 6 → ℂ := ![0, 0, 0, 0, q.bi, q.bm]

/-- `A₁ = DJ[z]`: the Park element and the two current entries of the DC row, and the Park
rotations and the `v`-bilinearity (`E = m_a v`) of the network rows. -/
def A1 (z : Fin 6 → ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0;
    -(q.Pθθ * z 0 - I * q.Pi * z 4 + I * q.Pm * z 5) / q.C, 0, 0, 0, I * q.Pi * z 0 / q.C,
      -(I * q.Pm * z 0) / q.C;
    0, 0, 0, 0, 0, 0;
    -q.av * z 0 + I * q.av * z 2, 0, I * q.av * z 0, 0, 0, 0;
    -q.abv * z 0 - I * q.abv * z 2, 0, -I * q.abv * z 0, 0, 0, 0]

def right (s : ℂ) : Fin 6 → ℂ :=
  ![1, s / q.ωb, q.ρv s, -q.kdc * q.ρv s / (q.τ * s + 1), q.h s * (I + q.ρv s),
    q.ht s * (-I + q.ρv s)]

def left (s : ℂ) : Fin 6 → ℂ :=
  let w := 1 / q.Dd s
  ![w * (s + q.ωf) * q.M s / (q.ωb * q.ωf), w * q.M s / q.ωf, q.C * w,
    w * q.τ / (q.τ * s + 1), -(w * q.Pi) / (s + q.e), -(w * q.Pm) / (s + q.eb)]

/-- Forced response to the grid angle `θ̂_g = 1`: `z_θ = −K_d(s)/D(s)`. -/
def forcedθ (s : ℂ) : ℂ := -q.Kd s / q.D s

def forced (s : ℂ) : Fin 6 → ℂ :=
  ![q.forcedθ s, s * q.forcedθ s / q.ωb, q.ρv s * q.forcedθ s,
    -q.kdc * q.ρv s * q.forcedθ s / (q.τ * s + 1),
    q.h s * (I * q.forcedθ s + q.ρv s * q.forcedθ s) + q.d s,
    q.ht s * (-I * q.forcedθ s + q.ρv s * q.forcedθ s) + q.dt s]

variable {q}

@[tmio T, powerlib_foundation] theorem right_eig {lam : ℂ} (hωb : q.ωb ≠ 0) (hωf : q.ωf ≠ 0)
    (hC : q.C ≠ 0) (hτ : q.τ ≠ 0)
    (h1 : lam + q.e ≠ 0) (h2 : lam + q.eb ≠ 0) (h3 : q.τ * lam + 1 ≠ 0) (hD : q.D lam = 0) :
    q.J *ᵥ q.right lam = lam • q.right lam := by
  have hD' : (q.C * lam + q.G + q.kdc / (q.τ * lam + 1) + (q.Pi * q.h lam + q.Pm * q.ht lam)) *
      q.ρv lam + (q.Pθ + I * (q.Pi * q.h lam - q.Pm * q.ht lam)) = 0 := hD
  have e1 : q.h lam * (lam + q.e) = q.av := by simp only [h]; field_simp
  have e2 : q.ht lam * (lam + q.eb) = q.abv := by simp only [ht]; field_simp
  have eρ : q.ρv lam * (q.ωb * q.ωf) = lam * (lam + q.ωf) := by simp only [ρv]; field_simp
  funext i
  fin_cases i <;> simp [J, right, mulVec, dotProduct, Fin.sum_univ_six]
  · field_simp
  · field_simp; linear_combination eρ
  · have h3' : 1 + q.τ * lam ≠ 0 := by rwa [add_comm]
    linear_combination (norm := (field_simp; ring)) (-1 / q.C) * hD'
  · field_simp; ring
  · linear_combination (-(I + q.ρv lam)) * e1
  · linear_combination (-(-I + q.ρv lam)) * e2

@[tmio T, powerlib_foundation] theorem left_eig {lam : ℂ} (hωb : q.ωb ≠ 0) (hωf : q.ωf ≠ 0)
    (hC : q.C ≠ 0) (hτ : q.τ ≠ 0)
    (h1 : lam + q.e ≠ 0) (h2 : lam + q.eb ≠ 0) (h3 : q.τ * lam + 1 ≠ 0) (hD : q.D lam = 0) :
    vecMul (q.left lam) q.J = lam • q.left lam := by
  have hD' : (q.C * lam + q.G + q.kdc / (q.τ * lam + 1) + (q.Pi * (q.av / (lam + q.e)) +
      q.Pm * (q.abv / (lam + q.eb)))) * (lam * (lam + q.ωf) / (q.ωb * q.ωf)) +
      (q.Pθ + I * (q.Pi * (q.av / (lam + q.e)) - q.Pm * (q.abv / (lam + q.eb)))) = 0 := hD
  simp only [left, M, Kv, h, ht]
  generalize 1 / q.Dd lam = w
  funext i
  fin_cases i <;> simp [J, vecMul, dotProduct, Fin.sum_univ_six]
  · field_simp at hD' ⊢
    linear_combination (-w) * hD'
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

@[tmio T, powerlib_foundation] theorem left_right {lam : ℂ} (hωb : q.ωb ≠ 0) (hωf : q.ωf ≠ 0)
    (h1 : lam + q.e ≠ 0) (h2 : lam + q.eb ≠ 0) (hDd : q.Dd lam ≠ 0) :
    q.left lam ⬝ᵥ q.right lam = 1 := by
  have hsum : q.left lam ⬝ᵥ q.right lam = 1 / q.Dd lam *
      ((lam + q.ωf) * q.M lam / (q.ωb * q.ωf) + q.M lam / q.ωf * (lam / q.ωb) +
        q.C * q.ρv lam + q.τ / (q.τ * lam + 1) * (-q.kdc * q.ρv lam / (q.τ * lam + 1)) +
        -q.Pi / (lam + q.e) * (q.h lam * (I + q.ρv lam)) +
        -q.Pm / (lam + q.eb) * (q.ht lam * (-I + q.ρv lam))) := by
    simp [left, right, dotProduct, Fin.sum_univ_six]
    ring
  have hT : (lam + q.ωf) * q.M lam / (q.ωb * q.ωf) + q.M lam / q.ωf * (lam / q.ωb) +
      q.C * q.ρv lam + q.τ / (q.τ * lam + 1) * (-q.kdc * q.ρv lam / (q.τ * lam + 1)) +
      -q.Pi / (lam + q.e) * (q.h lam * (I + q.ρv lam)) +
      -q.Pm / (lam + q.eb) * (q.ht lam * (-I + q.ρv lam)) = q.Dd lam := by
    simp only [Dd]
    generalize q.M lam = MM
    generalize q.h lam = c1
    generalize q.ht lam = c2
    generalize q.ρv lam = r
    field_simp
    ring
  rw [hsum, hT, one_div_mul_cancel hDd]

@[tmio T, powerlib_foundation] theorem forced_eq {s : ℂ} (hωb : q.ωb ≠ 0) (hωf : q.ωf ≠ 0)
    (hC : q.C ≠ 0) (hτ : q.τ ≠ 0)
    (hD : q.D s ≠ 0) (h1 : s + q.e ≠ 0) (h2 : s + q.eb ≠ 0) (h3 : q.τ * s + 1 ≠ 0) :
    (s • (1 : Matrix (Fin 6) (Fin 6) ℂ) - q.J) *ᵥ q.forced s = q.B := by
  have hDdef : q.D s = q.M s * q.ρv s + q.Kθ s := rfl
  have hM : q.M s = q.C * s + q.G + q.kdc / (q.τ * s + 1) + q.Kv s := rfl
  have hKθ : q.Kθ s = q.Pθ + I * (q.Pi * q.h s - q.Pm * q.ht s) := rfl
  have hKv : q.Kv s = q.Pi * q.h s + q.Pm * q.ht s := rfl
  have hKd : q.Kd s = q.Pi * q.d s + q.Pm * q.dt s := rfl
  have e1 : q.h s * (s + q.e) = q.av := by simp only [h]; field_simp
  have e2 : q.ht s * (s + q.eb) = q.abv := by simp only [ht]; field_simp
  have e3 : q.d s * (s + q.e) = q.bi := by simp only [d]; field_simp
  have e4 : q.dt s * (s + q.eb) = q.bm := by simp only [dt]; field_simp
  have eρ : q.ρv s * (q.ωb * q.ωf) = s * (s + q.ωf) := by simp only [ρv]; field_simp
  funext i
  fin_cases i
  · simp [J, forced, B, mulVec, dotProduct, Fin.sum_univ_six, Matrix.one_apply]
    field_simp; ring
  · simp [J, forced, B, mulVec, dotProduct, Fin.sum_univ_six, Matrix.one_apply]
    field_simp; linear_combination (-(q.forcedθ s)) * eρ
  · simp [J, forced, B, mulVec, dotProduct, Fin.sum_univ_six, Matrix.one_apply, forcedθ]
    generalize q.D s = DD at hD hDdef ⊢
    rw [hKd] at *
    field_simp
    rw [hDdef, hM, hKθ, hKv]
    field_simp
    ring
  · simp [J, forced, B, mulVec, dotProduct, Fin.sum_univ_six, Matrix.one_apply]
    field_simp; ring
  · simp [J, forced, B, mulVec, dotProduct, Fin.sum_univ_six, Matrix.one_apply]
    linear_combination (I * q.forcedθ s + q.ρv s * q.forcedθ s) * e1 + e3
  · simp [J, forced, B, mulVec, dotProduct, Fin.sum_univ_six, Matrix.one_apply]
    linear_combination (-I * q.forcedθ s + q.ρv s * q.forcedθ s) * e2 + e4

/-- Kernel form of the pump coefficient:
`g = (1/D'(λ)) [−P_θθ z_θ − z_θ (K_v(s₁) + K_v(s₂) − K_v(λ)) + z_v (H_j(s₁) − H_j(λ))
+ z_θ ρ_v(s₂) (H_j(s₂) − H_j(λ)) + H_d(s₁)]`, `z_v = ρ_v(s₁) z_θ`. -/
@[tmio T, powerlib_foundation] theorem pump_kernel (s1 s2 lam : ℂ) (hC : q.C ≠ 0) :
    ParametricResonance.Element.pumpBar (q.A1 (q.forced s1)) (q.left lam) (q.right s2) =
      1 / q.Dd lam * (-q.Pθθ * q.forcedθ s1 -
        q.forcedθ s1 * (q.Kv s1 + q.Kv s2 - q.Kv lam) +
        q.ρv s1 * q.forcedθ s1 * (q.Hj s1 - q.Hj lam) +
        q.forcedθ s1 * q.ρv s2 * (q.Hj s2 - q.Hj lam) + q.Hd s1) := by
  simp only [ParametricResonance.Element.pumpBar, A1, forced, left, right, Kv, Hj, Hd, h, ht, d,
    dt, mulVec, dotProduct, Fin.sum_univ_six]
  simp
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- The kernel form cleared of `D'(λ)`, regrouped as `−P_θθ z_θ + H_d(s₁)` plus the kernel
`−z_θ (K_v(s₁) + K_v(s₂) − K_v(λ)) + z_v (H_j(s₁) − H_j(λ)) + z_θ ρ_v(s₂) (H_j(s₂) − H_j(λ))`. -/
@[tmio T, powerlib_foundation] theorem pump_kernel_mul (s1 s2 lam : ℂ) (hC : q.C ≠ 0)
    (hD : q.Dd lam ≠ 0) :
    q.Dd lam * ParametricResonance.Element.pumpBar (q.A1 (q.forced s1)) (q.left lam) (q.right s2) =
      -q.Pθθ * q.forcedθ s1 + q.Hd s1 + (-q.forcedθ s1 * (q.Kv s1 + q.Kv s2 - q.Kv lam) +
        q.ρv s1 * q.forcedθ s1 * (q.Hj s1 - q.Hj lam) +
        q.forcedθ s1 * q.ρv s2 * (q.Hj s2 - q.Hj lam)) := by
  rw [pump_kernel _ _ _ hC, ← mul_assoc, mul_one_div_cancel hD, one_mul]
  ring

end Coeffs
/-! ## The model of the source -/

/-- Parameters of the matching control with a DC source and a dynamic series link (the source's
check 3): the link (`SeriesLink`, amplitude `A = m_a`, the modulation index; the EMF is
`m_a v e^{jθ}`) and the DC side. -/
structure Model extends SeriesLink where
  ωf : ℝ
  C : ℝ
  G : ℝ
  τ : ℝ
  kdc : ℝ

namespace Model

variable (p : Model)

/-- The field in the coordinates `(θ, v_f, v, i_s, i, ī)`; the DC current drawn by the converter
is `i_dc = m_a Re(e^{jθ} ī)` (`SeriesLink.pw`). -/
def field (θg : ℂ) (Ist : ℝ) (x : Fin 6 → ℂ) : Fin 6 → ℂ :=
  ![p.ωb * (x 1 - 1), p.ωf * (x 2 - x 1), (x 3 - p.G * x 2 - p.pw (x 0) (x 4) (x 5)) / p.C,
    (Ist - p.kdc * (x 2 - 1) - x 3) / p.τ, p.net θg (x 0) (x 2) (x 4), p.nett θg (x 0) (x 2) (x 5)]

/-! ### Equilibrium and coefficients -/

/-- The coefficients of the linearized model at the angle `δ₀`, `v₀ = 1`, `θ_g = 0`. -/
def coeffs (δ0 : ℂ) : Coeffs where
  ωb := p.ωb
  ωf := p.ωf
  C := p.C
  G := p.G
  τ := p.τ
  kdc := p.kdc
  av := p.an * p.φ δ0
  abv := p.an * p.φt δ0
  e := p.an * p.Z
  eb := p.an * p.Zc
  bi := -(p.an * (p.V * I))
  bm := p.an * (p.V * I)
  Pθ := p.pwδ δ0 (p.i0 δ0) (p.m0 δ0)
  Pi := p.pwi δ0
  Pm := p.pwm δ0
  Pθθ := p.pwδδ δ0 (p.i0 δ0) (p.m0 δ0)

/-- **The Jacobian is the derivative of the field.** At a state with the angle `δ₀`, the DC
voltage `v = 1` and the equilibrium currents `i₀(δ₀)`, `ī₀(δ₀)` (grid angle `0`, any `v_f`, `i_s`),
the derivative of `field` along every complex direction `w` is `J w` for `J = (coeffs δ₀).J`
(the link derivatives `SeriesLink.hasDerivAt_φ`, `SeriesLink.hasDerivAt_φt`). Static evidence on
the model. -/
@[tmio M, powerlib_domain] theorem field_line (Ist : ℝ) (δ0 y1 y3 : ℂ) (w : Fin 6 → ℂ) :
    HasDerivAt (fun t : ℂ => p.field 0 Ist (![δ0, y1, 1, y3, p.i0 δ0, p.m0 δ0] + t • w))
      ((p.coeffs δ0).J *ᵥ w) 0 := by
  have hl : ∀ a z : ℂ, HasDerivAt (fun t : ℂ => a + t * z) z 0 := fun a z => by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const z).const_add a
  have hφ : HasDerivAt (fun t : ℂ => p.φ (δ0 + t * w 0)) (I * p.φ δ0 * w 0) 0 := by
    have h := (p.hasDerivAt_φ (δ0 + 0 * w 0)).comp (0 : ℂ) (hl δ0 (w 0))
    simp only [zero_mul, add_zero] at h
    exact h
  have hφt : HasDerivAt (fun t : ℂ => p.φt (δ0 + t * w 0)) (-I * p.φt δ0 * w 0) 0 := by
    have h := (p.hasDerivAt_φt (δ0 + 0 * w 0)).comp (0 : ℂ) (hl δ0 (w 0))
    simp only [zero_mul, add_zero] at h
    exact h
  have hx : ∀ t : ℂ, ![δ0, y1, 1, y3, p.i0 δ0, p.m0 δ0] + t • w =
      ![δ0 + t * w 0, y1 + t * w 1, 1 + t * w 2, y3 + t * w 3, p.i0 δ0 + t * w 4,
        p.m0 δ0 + t * w 5] := by
    intro t; funext i; fin_cases i <;> simp
  simp only [hx]
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · have h := ((hl y1 (w 1)).sub_const 1).const_mul (p.ωb : ℂ)
    convert h using 1
    · funext t; simp [field]
    · simp [Coeffs.J, coeffs, mulVec, dotProduct, Fin.sum_univ_six]
  · have h := ((hl 1 (w 2)).sub (hl y1 (w 1))).const_mul (p.ωf : ℂ)
    convert h using 1
    · funext t; simp [field]
    · simp [Coeffs.J, coeffs, mulVec, dotProduct, Fin.sum_univ_six]; ring
  · have h := ((((hl y3 (w 3)).sub ((hl 1 (w 2)).const_mul (p.G : ℂ))).sub
      ((((hφ.mul (hl (p.m0 δ0) (w 5))).add (hφt.mul (hl (p.i0 δ0) (w 4)))).div_const 2))).div_const
      (p.C : ℂ))
    convert h using 1
    · funext t; simp [field, SeriesLink.pw]
    · simp [Coeffs.J, coeffs, mulVec, dotProduct, Fin.sum_univ_six, SeriesLink.pwδ,
        SeriesLink.pwi, SeriesLink.pwm]
      ring
  · have h := ((((hl 1 (w 2)).sub_const 1).const_mul (p.kdc : ℂ)).const_sub (Ist : ℂ) |>.sub
      (hl y3 (w 3))).div_const (p.τ : ℂ)
    convert h using 1
    · funext t; simp [field]
    · simp [Coeffs.J, coeffs, mulVec, dotProduct, Fin.sum_univ_six]; ring
  · have h := (((hφ.mul (hl 1 (w 2))).sub_const (p.V * exp (0 * I))).sub
      ((hl (p.i0 δ0) (w 4)).const_mul p.Z)).const_mul (p.an : ℂ)
    convert h using 1
    · funext t; simp [field, SeriesLink.net]
    · simp [Coeffs.J, coeffs, mulVec, dotProduct, Fin.sum_univ_six]; ring
  · have h := (((hφt.mul (hl 1 (w 2))).sub_const (p.V * exp (-(0 * I)))).sub
      ((hl (p.m0 δ0) (w 5)).const_mul p.Zc)).const_mul (p.an : ℂ)
    convert h using 1
    · funext t; simp [field, SeriesLink.nett]
    · simp [Coeffs.J, coeffs, mulVec, dotProduct, Fin.sum_univ_six]; ring

/-! ### Lossless link: closed forms -/

/-- The quasi-static synchronizing coefficient is the sum of the Park element and the network
path: `K_θ(0) = P_θ + H_j(0) = m_a V cos δ₀/X`, with `P_θ = −(m_a² − m_a V cos δ₀)/X`
(`SeriesLink.pw_lossless`) and `H_j(0) = m_a²/X` (`SeriesLink.amp_lossless`); the Park element is
the `(m_a − V cos δ₀)/m_a`-small part `K_rot = (m_a² − m_a V cos δ₀)/X` (`O(δ₀²)` for `m_a = V`). -/
@[tmio M, powerlib_domain] theorem Kθ_zero (δ0 : ℝ) (hR : p.R = 0) (hX : p.X ≠ 0)
    (hωb : p.ωb ≠ 0) :
    (p.coeffs δ0).Kθ 0 = ((p.A * p.V * Real.cos δ0 / p.X : ℝ) : ℂ) := by
  have hωc : (p.ωb : ℂ) ≠ 0 := by exact_mod_cast hωb
  have hXc : (p.X : ℂ) ≠ 0 := by exact_mod_cast hX
  have h1 : (0 : ℂ) + p.ωb * I ≠ 0 := by simp [hωc]
  have h2 : (0 : ℂ) - p.ωb * I ≠ 0 := by simp [hωc]
  rw [Coeffs.Kθ, show (p.coeffs δ0).Pθ = p.pwδ δ0 (p.i0 δ0) (p.m0 δ0) from rfl,
    (p.pw_lossless δ0 hR hX).2,
    show (p.coeffs δ0).Hj 0 = p.tqu (p.an * p.φ δ0) (p.an * p.φt δ0) δ0 0 from rfl,
    (p.amp_lossless δ0 0 hR hX h1 h2).2]
  push_cast
  field_simp
  ring

/-- Frequency kinematics of matching: the forced DC voltage is `z_v = ρ_v(jω) z_θ` with
`ρ_v(jω) = jμ(1 + jω/ω_f)`, `μ = ω/ω_b`: `z_v = jμ z_θ` for an ideal measurement filter. -/
@[tmio M, powerlib_domain] theorem ρv_imag (δ0 : ℂ) (ω : ℝ) (hωb : p.ωb ≠ 0) (hωf : p.ωf ≠ 0) :
    (p.coeffs δ0).ρv ((ω : ℂ) * I) = I * (ω / p.ωb) * (1 + I * ω / p.ωf) := by
  have hωb' : (p.ωb : ℂ) ≠ 0 := by exact_mod_cast hωb
  have hωf' : (p.ωf : ℂ) ≠ 0 := by exact_mod_cast hωf
  simp only [Coeffs.ρv, coeffs]
  field_simp
  ring

/-- The network kernel at a Hopf mode `λ = jΩ` driven at `ω = 2Ω` (lossless link): the
rotation terms and the `E = m_a v` terms cancel up to the measurement filter,
`−z_θ(K_v(s₁) + K_v(s₂) − K_v(λ)) + z_v(H_j(s₁) − H_j(λ)) + z_θ ρ_v(s₂)(H_j(s₂) − H_j(λ))
= −z_θ · 12 (m_a²/X) ω_b Ω⁴/(ω_f (ω_b² − Ω²)(ω_b² − 4Ω²))`; `K_v`, `H_j` are the amplitude
transfers of the link (`SeriesLink.amp_lossless_imag`). -/
@[tmio M, powerlib_domain] theorem kernel_hopf (δ0 : ℂ) (hR : p.R = 0) (hX : p.X ≠ 0)
    (hωf : p.ωf ≠ 0) {Ω : ℝ} (hΩ : 0 < Ω) (hΩb : 2 * Ω < p.ωb) (zθ : ℂ) :
    let q := p.coeffs δ0; let s1 := ((2 * Ω : ℝ) : ℂ) * I; let lam := (Ω : ℂ) * I;
    -zθ * (q.Kv s1 + q.Kv (conj lam) - q.Kv lam) + q.ρv s1 * zθ * (q.Hj s1 - q.Hj lam) +
        zθ * q.ρv (conj lam) * (q.Hj (conj lam) - q.Hj lam) =
      -zθ * (12 * ((p.A : ℂ) ^ 2 / p.X) * p.ωb * (Ω : ℂ) ^ 4 /
        (p.ωf * (((p.ωb : ℂ) ^ 2 - (Ω : ℂ) ^ 2) * ((p.ωb : ℂ) ^ 2 - 4 * (Ω : ℂ) ^ 2)))) := by
  intro q s1 lam
  have hωb : 0 < p.ωb := by linarith
  have hc : conj lam = ((-Ω : ℝ) : ℂ) * I := by simp [lam, map_mul, conj_ofReal, conj_I]
  have d1 : p.ωb ^ 2 - Ω ^ 2 ≠ 0 := by nlinarith
  have d2 : p.ωb ^ 2 - 4 * Ω ^ 2 ≠ 0 := by nlinarith
  have hKv : ∀ s, q.Kv s = p.tin (p.an * p.φ δ0) (p.an * p.φt δ0) δ0 s := fun _ => rfl
  have hHj : ∀ s, q.Hj s = p.tqu (p.an * p.φ δ0) (p.an * p.φt δ0) δ0 s := fun _ => rfl
  obtain ⟨k1, j1⟩ := p.amp_lossless_imag δ0 (2 * Ω) hR hX (by intro h; apply d2; rw [← h]; ring)
  obtain ⟨k2, j2⟩ := p.amp_lossless_imag δ0 (-Ω) hR hX (by intro h; apply d1; rw [← h]; ring)
  obtain ⟨k3, j3⟩ := p.amp_lossless_imag δ0 Ω hR hX (by intro h; apply d1; rw [h]; ring)
  rw [hc, hKv, hKv, hKv, hHj, hHj, hHj, k1, k2, k3, j1, j2, j3]
  simp only [Coeffs.ρv, q, coeffs, s1]
  have hXc : (p.X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hωc : (p.ωb : ℂ) ≠ 0 := by exact_mod_cast hωb.ne'
  have hωfc : (p.ωf : ℂ) ≠ 0 := by exact_mod_cast hωf
  have d1' : (p.ωb : ℂ) ^ 2 - (Ω : ℂ) ^ 2 ≠ 0 := by exact_mod_cast d1
  have d2' : (p.ωb : ℂ) ^ 2 - 4 * (Ω : ℂ) ^ 2 ≠ 0 := by exact_mod_cast d2
  have d2'' : (p.ωb : ℂ) ^ 2 - (Ω : ℂ) ^ 2 * 4 ≠ 0 := by rwa [mul_comm]
  push_cast
  rw [show (2 * (Ω : ℂ)) ^ 2 = 4 * (Ω : ℂ) ^ 2 by ring, neg_sq]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- The exact pump of the matching core at a Hopf mode (lossless link, `ω = 2Ω`):
`D'(λ) g = −(m_a V/X) [sin δ₀ (1 − z_θ) + (ω² sin δ₀ − jω ω_b cos δ₀)/(ω_b² − ω²)]
− z_θ · 12 (m_a²/X) ω_b Ω⁴/(ω_f (ω_b² − Ω²)(ω_b² − 4Ω²))`: divided by
`−K = −m_a V cos δ₀/X`, the bracket is the matching report's (20),
`ρ = tan δ₀ S + (μ² tan δ₀ − jμ)/(1 − μ²)`, `S = 1 − z_θ`, up to a term of order `1/ω_f`. The
direct term is the grid-angle transfer of the link (`SeriesLink.angle_transfer`,
`SeriesLink.volt_lossless`) and `P_θθ = −m_a V sin δ₀/X` (`SeriesLink.pw_lossless`). -/
@[tmio M, powerlib_domain] theorem pump_hopf (δ0 : ℝ) (hR : p.R = 0) (hX : p.X ≠ 0)
    (hωf : p.ωf ≠ 0) (hC : p.C ≠ 0) {Ω : ℝ} (hΩ : 0 < Ω) (hΩb : 2 * Ω < p.ωb)
    (hDd : (p.coeffs δ0).Dd ((Ω : ℂ) * I) ≠ 0) :
    let q := p.coeffs δ0; let ω : ℝ := 2 * Ω; let zθ := q.forcedθ ((ω : ℂ) * I);
    q.Dd ((Ω : ℂ) * I) * ParametricResonance.Element.pumpBar (q.A1 (q.forced ((ω : ℂ) * I)))
        (q.left ((Ω : ℂ) * I)) (q.right (conj ((Ω : ℂ) * I))) =
      -((p.A * p.V / p.X : ℝ) : ℂ) * ((Real.sin δ0 : ℂ) * (1 - zθ) +
          ((ω : ℂ) ^ 2 * Real.sin δ0 - I * ω * p.ωb * Real.cos δ0) /
              ((p.ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2)) -
        zθ * (12 * ((p.A : ℂ) ^ 2 / p.X) * p.ωb * (Ω : ℂ) ^ 4 /
          (p.ωf * (((p.ωb : ℂ) ^ 2 - (Ω : ℂ) ^ 2) * ((p.ωb : ℂ) ^ 2 - 4 * (Ω : ℂ) ^ 2)))) := by
  intro q ω zθ
  have hωb : 0 < p.ωb := by linarith
  have hμ : ω ^ 2 ≠ p.ωb ^ 2 := by simp only [ω]; nlinarith
  have hCc : (p.C : ℂ) ≠ 0 := by exact_mod_cast hC
  have hk := p.kernel_hopf (δ0 : ℂ) hR hX hωf hΩ hΩb zθ
  have hd : -q.Hd ((ω : ℂ) * I) = ((p.A * p.V / p.X : ℝ) : ℂ) *
      (p.ωb * (p.ωb * (Real.sin δ0 : ℂ) - I * ω * Real.cos δ0) /
        ((p.ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2)) := by
    rw [show q.Hd ((ω : ℂ) * I) =
        p.tqu (-(p.an * (p.V * I))) (p.an * (p.V * I)) δ0 ((ω : ℂ) * I) from rfl,
      (p.angle_transfer _ _).2, neg_neg, (p.volt_lossless δ0 ω hR hX hμ).1]
    push_cast
    ring
  have hp : q.Pθθ = ((-(p.A * p.V * Real.sin δ0 / p.X)) : ℝ) := (p.pw_lossless δ0 hR hX).1
  rw [Coeffs.pump_kernel_mul _ _ _ hCc hDd, hk, hp, show q.Hd ((ω : ℂ) * I) =
      -(-q.Hd ((ω : ℂ) * I)) by ring, hd]
  have hD : (p.ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2 ≠ 0 := by
    have : p.ωb ^ 2 - ω ^ 2 ≠ 0 := fun h => hμ (by linarith)
    exact_mod_cast this
  push_cast
  field_simp
  ring

/-- (20) against (22), in the common normalization of `pump_hopf` (`K = m_a V cos δ₀/X` times
the ratio): `(20) − (22) = sin δ₀ z_θ ω²/(ω_b² − ω²)`, i.e. `tan δ₀ μ² (1 − S)/(1 − μ²)`; nonzero
at load whenever the forced angle `z_θ` is. The bracket of (20) is the exact bracket of
`DroopNetwork.Model.exact_sub_report22` with `Q = 0` and `EV/X` factored out. -/
@[tmio T, powerlib_foundation] theorem report20_sub_report22 (sd cd ω ωb : ℝ) (z : ℂ)
    (hD : (ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2 ≠ 0) :
    ((sd : ℂ) * (1 - z) + ((ω : ℂ) ^ 2 * sd - I * ω * ωb * cd) / ((ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2)) -
        ωb * (ωb * (sd : ℂ) * (1 - z) - I * ω * cd) / ((ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2) =
      sd * z * (ω : ℂ) ^ 2 / ((ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2) := by
  have h := DroopNetwork.Model.exact_sub_report22 1 1 1 ωb ω sd cd z 0 hD
  have e : (sd : ℂ) * (1 - z) + ((ω : ℂ) ^ 2 * sd - I * ω * ωb * cd) /
      ((ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2) =
      ωb * (ωb * (sd : ℂ) - I * ω * cd) / ((ωb : ℂ) ^ 2 - (ω : ℂ) ^ 2) - z * sd := by
    field_simp
    ring
  rw [e]
  push_cast at h
  linear_combination h

end Model

end MatchingNetwork
end powerlib.GFM
