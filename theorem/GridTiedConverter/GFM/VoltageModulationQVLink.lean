import theorem.GridTiedConverter.GFM.VoltageModulationQVOrbit

/-! # Dynamic Q–V loop: EMF behind a reactance, and the closed form at no load

The instance `P = EV sin δ/X`, `Q = (E² − EV cos δ)/X` of `VoltageModulationQVOrbit`, at any
operating point, and in closed form at no load. At no load the EMF decouples from the angle in
the linearization (`P_E = Q_δ = 0`) and the voltage pump is the three-state pump with a complex
factor: `g_V = (jΩ/2)(V̂/V₀) κ_dyn/(1 + jβ)`, `κ_dyn = 1 + k_q V₀/(X(b + 2jΩτ))`. Hence
`|κ_dyn|² = 1 + (κ_st² − 1)/(1 + θ²)`, `θ = 2Ωτ/b`: the Q–V lag passes the quasi-static
enhancement `κ_st² − 1` of the voltage pump (`VoltageModulation.Core.qv_noload_kappa`) through a
first-order low-pass at the pump frequency `2Ω`, and `1 ≤ |κ_dyn|² ≤ κ_st²` when `κ_st² ≥ 1`.

Model boundary.
* The field of `VoltageModulationQVOrbit` with the lossless link (`linkP`, `linkQ`); operating
  point `(δ₀, 0, P, E₀)`, grid voltage `V₀ + εV̂ cos 2Ωt`, state perturbation `εA₀'`.
* General load: the Hopf root of the characteristic function and the spectral condition on the
  stable part are hypotheses (`orbit_link_stable`). The no-load end-to-end statements with every
  hypothesis explicit are `VoltageModulationQVHopf.orbit_link_noload_*`.

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07, "五类构网型变流器参数振荡的
统一元素级比较：A₀、A₁ 与 Γ") §3 (VSG core); the dynamic Q–V loop and the voltage excitation are new.

Results.
* `kdyn`, `gV_decoupled`, `norm_gV_decoupled` — a decoupled EMF (`P_E = Q_δ = 0`, `P_V = 0`):
  `|g_V|² = (Ω/2)²(V̂/V₀)²|κ_dyn|²/(1 + β²)`.
* `dδ_eq_of`, `dE_eq_of`, `dV_eq_of` — partials from line derivatives (Mathlib's
  `DifferentiableAt.lineDeriv_eq_fderiv`).
* `linkP`, `linkQ`, `contDiff_linkP`, `contDiff_linkQ`, and the sixteen partial derivatives
  `dδ_linkP` … `dV_dE_linkQ`; `linkCore` (the `portCore` of the link).
* `orbit_link_stable` — the link at any operating point.
* `linkCore_noload`, `kdyn_link`, `normSq_kdyn_link`, `kdyn_link_static`,
  `normSq_kdyn_link_bounds` — the no-load closed forms; at `τ = 0`, `κ_dyn` is the static
  `κ₁ = 1 + k_q V₀/(X + k_q(2E₀ − V₀))`.

Corrections.
None: an extension (the quasi-static Q–V result of `VoltageModulationQV` is the `τ = 0` limit).

Family and connection conclusions.
None: static evidence on the voltage-modulated dynamic Q–V core with a lossless link (forced
orbit, Floquet multipliers).
-/

noncomputable section
namespace powerlib.GFM
namespace VoltageModulation
namespace DynQV
open Complex Matrix Filter Topology
open powerlib.ParametricResonance

variable (c : DynQV)

/-! ### Decoupled EMF: `P_E = Q_δ = 0` (characteristic function: `charF_decoupled`) -/

/-- The voltage-pump factor of the decoupled core:
`κ_dyn = V₀ (P_δV − P_δE k_q Q_V/(2jΩτ + b))/P_δ`. -/
def kdyn (V0 Ω : ℝ) : ℂ := V0 * (c.PδV - c.PδE * c.kq * c.QV / c.lag (2 * Ω * I)) / c.Pδ

/-- At no load (`P_E = Q_δ = P_V = 0`) and the Hopf point of the core (`a ω_c = Ω²`,
`d₀ = d₂Ω²`): `g_V = (jΩ/2)(V̂/V₀) κ_dyn/(1 + jβ)`, `β = Ω/d₂`. The Q–V loop enters only through
the EMF response `z_E = −k_q Q_V V̂/(2jΩτ + b)` at the pump frequency. -/
@[tmio M, powerlib_domain] theorem gV_decoupled (hPE : c.PE = 0) (hQδ : c.Qδ = 0)
    (hPV : c.PV = 0) {Ω V0 : ℝ} (hΩ : Ω ≠ 0) (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0)
    (hPδ : c.Pδ ≠ 0) (hV0 : V0 ≠ 0) (hd2 : c.core3.d2 ≠ 0)
    (hH1 : c.core3.a * c.core3.ωc = (Ω : ℂ) ^ 2)
    (hH2 : c.core3.d0 = (c.core3.a + c.core3.ωc) * (Ω : ℂ) ^ 2) (Vh : ℝ) :
    c.gV Ω Vh = Ω * I / 2 * (Vh / V0) * c.kdyn V0 Ω / (1 + ((Ω / c.core3.d2 : ℝ) : ℂ) * I) := by
  have hΩc : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ
  have hω : (c.ω0 : ℂ) ≠ 0 := by exact_mod_cast hω0
  have hHc : (c.H : ℂ) ≠ 0 := by exact_mod_cast hH
  have hPc : (c.Pδ : ℂ) ≠ 0 := by exact_mod_cast hPδ
  have hVc : (V0 : ℂ) ≠ 0 := by exact_mod_cast hV0
  have hdc : (c.core3.d2 : ℂ) ≠ 0 := by exact_mod_cast hd2
  have hD := c.core3.charD_hopf Ω hH1
  rw [Core.a_add_ωc] at hD
  have hn : (c.core3.d2 : ℂ) + Ω * I ≠ 0 := SpecialFunctions.add_mul_I_ne_zero hΩ
  have hn' : 1 + ((Ω / c.core3.d2 : ℝ) : ℂ) * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hd0 : (c.ω0 * c.ωc * c.Pδ / (2 * c.H) : ℂ) = c.core3.d2 * (Ω : ℂ) ^ 2 := by
    have := hH2; rw [Core.a_add_ωc] at this; simpa [Core.d0, core3] using this
  rw [gV_eq]
  have hl3 : c.left (Ω * I) 3 = 0 := by simp [left, hPE]
  have hr3 : c.right (Ω * I) 3 = 0 := by simp [right, hQδ]
  have hz0 : c.forced (2 * Ω * I) Vh 0 = 0 := by simp [forced, forcedδ, PVeff, hPV, hPE]
  have hz3 : c.forced (2 * Ω * I) Vh 3 = -(c.kq * c.QV * Vh) / c.lag (2 * Ω * I) := by
    simp [forced, hQδ]; ring
  have hl2 : c.left (Ω * I) 2 = -(c.ω0 : ℂ) / (2 * c.H * (2 * (Ω * I) * (c.core3.d2 + Ω * I))) := by
    simp only [left]; rw [c.charFd_decoupled (by rw [hPE, mul_zero]), hD]; simp
  rw [hl3, hr3, hz0, hz3, hl2]
  simp only [kdyn, star_zero, mul_zero, add_zero, zero_mul, sub_zero]
  push_cast
  have hd0' : (c.ω0 * c.ωc * c.Pδ : ℂ) = 2 * c.H * c.core3.d2 * (Ω : ℂ) ^ 2 := by
    field_simp at hd0; linear_combination hd0
  field_simp
  linear_combination (-((Vh : ℂ) * (c.PδV - c.PδE * c.kq * c.QV / c.lag (2 * Ω * I))) * hd0') +
    (-(2 * c.H * (Ω : ℂ) ^ 2 * c.core3.d2 * Vh *
      (c.PδV - c.PδE * c.kq * c.QV / c.lag (2 * Ω * I)))) * I_sq

/-! ### Directional derivatives from line derivatives -/

@[tmio T, powerlib_foundation] theorem dδ_eq_of {G g : (ℝ × ℝ) × ℝ → ℝ}
    (hG : Differentiable ℝ G)
    (h : ∀ p : (ℝ × ℝ) × ℝ, HasDerivAt (fun s : ℝ => G ((p.1.1 + s, p.1.2), p.2)) (g p) 0) :
    dδ G = g := funext fun p => (hG p).lineDeriv_eq_fderiv.symm.trans <|
  HasLineDerivAt.lineDeriv (v := ((1, 0), 0)) <|
    (h p).congr_of_eventuallyEq (.of_forall fun s => congrArg G (by ext <;> simp))

@[tmio T, powerlib_foundation] theorem dE_eq_of {G g : (ℝ × ℝ) × ℝ → ℝ}
    (hG : Differentiable ℝ G)
    (h : ∀ p : (ℝ × ℝ) × ℝ, HasDerivAt (fun s : ℝ => G ((p.1.1, p.1.2 + s), p.2)) (g p) 0) :
    dE G = g := funext fun p => (hG p).lineDeriv_eq_fderiv.symm.trans <|
  HasLineDerivAt.lineDeriv (v := ((0, 1), 0)) <|
    (h p).congr_of_eventuallyEq (.of_forall fun s => congrArg G (by ext <;> simp))

@[tmio T, powerlib_foundation] theorem dV_eq_of {G g : (ℝ × ℝ) × ℝ → ℝ}
    (hG : Differentiable ℝ G)
    (h : ∀ p : (ℝ × ℝ) × ℝ, HasDerivAt (fun s : ℝ => G ((p.1.1, p.1.2), p.2 + s)) (g p) 0) :
    dV G = g := funext fun p => (hG p).lineDeriv_eq_fderiv.symm.trans <|
  HasLineDerivAt.lineDeriv (v := ((0, 0), 1)) <|
    (h p).congr_of_eventuallyEq (.of_forall fun s => congrArg G (by ext <;> simp))

/-! ### EMF behind a reactance -/

/-- Active power of the EMF `E∠δ` behind a reactance `X` against the grid `V∠0`. -/
def linkP (X : ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ := p.1.2 * p.2 * Real.sin p.1.1 / X

/-- Reactive power at the EMF, `Q = (E² − E V cos δ)/X`. -/
def linkQ (X : ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ := (p.1.2 ^ 2 - p.1.2 * p.2 * Real.cos p.1.1) / X

@[tmio M, powerlib_domain] theorem contDiff_linkP (X : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (linkP X) := by
  unfold linkP; fun_prop

@[tmio M, powerlib_domain] theorem contDiff_linkQ (X : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (linkQ X) := by
  unfold linkQ; fun_prop

@[tmio M, powerlib_domain] theorem dδ_linkP (X : ℝ) :
    dδ (linkP X) = fun p => p.1.2 * p.2 * Real.cos p.1.1 / X :=
  dδ_eq_of ((contDiff_linkP X (n := 1)).differentiable (by norm_num)) fun p => by
    have h := (((hasDerivAt_id' (0 : ℝ)).const_add p.1.1).sin.const_mul (p.1.2 * p.2)).div_const X
    convert h using 1 <;> simp [linkP]

@[tmio M, powerlib_domain] theorem dE_linkP (X : ℝ) :
    dE (linkP X) = fun p => p.2 * Real.sin p.1.1 / X :=
  dE_eq_of ((contDiff_linkP X (n := 1)).differentiable (by norm_num)) fun p => by
    have h := ((((hasDerivAt_id' (0 : ℝ)).const_add p.1.2).mul_const
        (p.2 * Real.sin p.1.1))).div_const X
    convert h using 1
    · funext s; simp [linkP]; ring
    · simp

@[tmio M, powerlib_domain] theorem dV_linkP (X : ℝ) :
    dV (linkP X) = fun p => p.1.2 * Real.sin p.1.1 / X :=
  dV_eq_of ((contDiff_linkP X (n := 1)).differentiable (by norm_num)) fun p => by
    have h := ((((hasDerivAt_id' (0 : ℝ)).const_add p.2).const_mul p.1.2).mul_const
      (Real.sin p.1.1)).div_const X
    convert h using 1 <;> simp [linkP]

@[tmio M, powerlib_domain] theorem dδ_linkQ (X : ℝ) :
    dδ (linkQ X) = fun p => p.1.2 * p.2 * Real.sin p.1.1 / X :=
  dδ_eq_of ((contDiff_linkQ X (n := 1)).differentiable (by norm_num)) fun p => by
    have h := ((hasDerivAt_const (0 : ℝ) (p.1.2 ^ 2)).sub
      ((((hasDerivAt_id' (0 : ℝ)).const_add p.1.1).cos).const_mul (p.1.2 * p.2))).div_const X
    convert h using 1 <;> simp [linkQ]

@[tmio M, powerlib_domain] theorem dE_linkQ (X : ℝ) :
    dE (linkQ X) = fun p => (2 * p.1.2 - p.2 * Real.cos p.1.1) / X :=
  dE_eq_of ((contDiff_linkQ X (n := 1)).differentiable (by norm_num)) fun p => by
    have h := ((((hasDerivAt_id' (0 : ℝ)).const_add p.1.2).pow 2).sub
      (((hasDerivAt_id' (0 : ℝ)).const_add p.1.2).mul_const (p.2 * Real.cos p.1.1))).div_const X
    convert h using 1
    · funext s; simp [linkQ]; ring
    · simp

@[tmio M, powerlib_domain] theorem dV_linkQ (X : ℝ) :
    dV (linkQ X) = fun p => -(p.1.2 * Real.cos p.1.1) / X :=
  dV_eq_of ((contDiff_linkQ X (n := 1)).differentiable (by norm_num)) fun p => by
    have h := ((hasDerivAt_const (0 : ℝ) (p.1.2 ^ 2)).sub
      ((((hasDerivAt_id' (0 : ℝ)).const_add p.2).const_mul p.1.2).mul_const
        (Real.cos p.1.1))).div_const X
    convert h using 1 <;> simp [linkQ]

/-! Second partials. -/

@[tmio M, powerlib_domain] theorem dδ_dδ_linkP (X : ℝ) :
    dδ (dδ (linkP X)) = fun p => -(p.1.2 * p.2 * Real.sin p.1.1) / X := by
  rw [dδ_linkP]
  refine dδ_eq_of (by fun_prop) fun p => ?_
  have h := (((hasDerivAt_id' (0 : ℝ)).const_add p.1.1).cos.const_mul (p.1.2 * p.2)).div_const X
  convert h using 1; simp

@[tmio M, powerlib_domain] theorem dE_dδ_linkP (X : ℝ) :
    dE (dδ (linkP X)) = fun p => p.2 * Real.cos p.1.1 / X := by
  rw [dδ_linkP]
  refine dE_eq_of (by fun_prop) fun p => ?_
  have h := (((hasDerivAt_id' (0 : ℝ)).const_add p.1.2).mul_const
    (p.2 * Real.cos p.1.1)).div_const X
  convert h using 1
  · funext s; ring
  · simp

@[tmio M, powerlib_domain] theorem dE_dE_linkP (X : ℝ) : dE (dE (linkP X)) = fun _ => 0 := by
  rw [dE_linkP]
  exact dE_eq_of (by fun_prop) fun p => hasDerivAt_const (0 : ℝ) (p.2 * Real.sin p.1.1 / X)

@[tmio M, powerlib_domain] theorem dV_dδ_linkP (X : ℝ) :
    dV (dδ (linkP X)) = fun p => p.1.2 * Real.cos p.1.1 / X := by
  rw [dδ_linkP]
  refine dV_eq_of (by fun_prop) fun p => ?_
  have h := ((((hasDerivAt_id' (0 : ℝ)).const_add p.2).const_mul p.1.2).mul_const
    (Real.cos p.1.1)).div_const X
  convert h using 1; simp

@[tmio M, powerlib_domain] theorem dV_dE_linkP (X : ℝ) :
    dV (dE (linkP X)) = fun p => Real.sin p.1.1 / X := by
  rw [dE_linkP]
  refine dV_eq_of (by fun_prop) fun p => ?_
  have h := (((hasDerivAt_id' (0 : ℝ)).const_add p.2).mul_const (Real.sin p.1.1)).div_const X
  convert h using 1; simp

@[tmio M, powerlib_domain] theorem dδ_dδ_linkQ (X : ℝ) :
    dδ (dδ (linkQ X)) = fun p => p.1.2 * p.2 * Real.cos p.1.1 / X := by
  rw [dδ_linkQ]
  refine dδ_eq_of (by fun_prop) fun p => ?_
  have h := (((hasDerivAt_id' (0 : ℝ)).const_add p.1.1).sin.const_mul (p.1.2 * p.2)).div_const X
  convert h using 1; simp

@[tmio M, powerlib_domain] theorem dE_dδ_linkQ (X : ℝ) :
    dE (dδ (linkQ X)) = fun p => p.2 * Real.sin p.1.1 / X := by
  rw [dδ_linkQ]
  refine dE_eq_of (by fun_prop) fun p => ?_
  have h := (((hasDerivAt_id' (0 : ℝ)).const_add p.1.2).mul_const
    (p.2 * Real.sin p.1.1)).div_const X
  convert h using 1
  · funext s; ring
  · simp

@[tmio M, powerlib_domain] theorem dE_dE_linkQ (X : ℝ) : dE (dE (linkQ X)) = fun _ => 2 / X := by
  rw [dE_linkQ]
  refine dE_eq_of (by fun_prop) fun p => ?_
  have h := ((((hasDerivAt_id' (0 : ℝ)).const_add p.1.2).const_mul 2).sub_const
    (p.2 * Real.cos p.1.1)).div_const X
  convert h using 1; simp

@[tmio M, powerlib_domain] theorem dV_dδ_linkQ (X : ℝ) :
    dV (dδ (linkQ X)) = fun p => p.1.2 * Real.sin p.1.1 / X := by
  rw [dδ_linkQ]
  refine dV_eq_of (by fun_prop) fun p => ?_
  have h := ((((hasDerivAt_id' (0 : ℝ)).const_add p.2).const_mul p.1.2).mul_const
    (Real.sin p.1.1)).div_const X
  convert h using 1; simp

@[tmio M, powerlib_domain] theorem dV_dE_linkQ (X : ℝ) :
    dV (dE (linkQ X)) = fun p => -Real.cos p.1.1 / X := by
  rw [dE_linkQ]
  refine dV_eq_of (by fun_prop) fun p => ?_
  have h := ((hasDerivAt_const (0 : ℝ) (2 * p.1.2)).sub
    (((hasDerivAt_id' (0 : ℝ)).const_add p.2).mul_const (Real.cos p.1.1))).div_const X
  convert h using 1; simp


/-! ### The link at an operating point -/

/-- The dynamic Q–V core of the EMF behind a reactance at `(δ₀, E₀, V₀)`: the partial derivatives
of `linkP`, `linkQ` there (closed forms `dδ_linkP` … `dV_dE_linkQ`). -/
def linkCore (ω0 H D ωc τ kq X δ0 E0 V0 : ℝ) : DynQV :=
  portCore ω0 H D ωc τ kq (linkP X) (linkQ X) ((δ0, E0), V0)

/-- The EMF behind a reactance with a dynamic Q–V loop at any operating point `(δ₀, E₀, V₀)`,
grid-voltage modulation, end-to-end, stability: `orbit_qv_stable` with the port maps
`P = EV sin δ/X`, `Q = (E² − EV cos δ)/X`, whose sixteen partial derivatives are those of
`linkCore`. -/
@[tmio M, powerlib_domain] theorem orbit_link_stable {ω0 H D ωc τ kq X δ0 E0 V0 Ω : ℝ}
    (hΩ : 0 < Ω) (hω0 : ω0 ≠ 0) (hH : H ≠ 0) (hτ : τ ≠ 0)
    (hF : (linkCore ω0 H D ωc τ kq X δ0 E0 V0).charF (Ω * I) = 0)
    (hFd : (linkCore ω0 H D ωc τ kq X δ0 E0 V0).charFd (Ω * I) ≠ 0)
    (hF2 : (linkCore ω0 H D ωc τ kq X δ0 E0 V0).charF (2 * Ω * I) ≠ 0)
    (hsr : spectralRadius ℂ ((ParametricResonance.BlockAveraging.expS
      (linkCore ω0 H D ωc τ kq X δ0 E0 V0).A0r (2 * Real.pi / (2 * Ω)) *
      (1 - ParametricResonance.BlockAveraging.critP
        ((linkCore ω0 H D ωc τ kq X δ0 E0 V0).right (Ω * I)) *
        ParametricResonance.BlockAveraging.critQ
          ((linkCore ω0 H D ωc τ kq X δ0 E0 V0).left (Ω * I)))).map (algebraMap ℝ ℂ)) < 1)
    (Vh : ℝ) (A0' : Matrix (Fin 4) (Fin 4) ℝ)
    (hs : ((linkCore ω0 H D ωc τ kq X δ0 E0 V0).left (Ω * I) ⬝ᵥ
      (A0'.map (algebraMap ℝ ℂ) *ᵥ (linkCore ω0 H D ωc τ kq X δ0 E0 V0).right (Ω * I))).re < 0)
    (hg : ‖(linkCore ω0 H D ωc τ kq X δ0 E0 V0).gV Ω Vh / 2‖ ^ 2 <
      ‖(linkCore ω0 H D ωc τ kq X δ0 E0 V0).left (Ω * I) ⬝ᵥ
        (A0'.map (algebraMap ℝ ℂ) *ᵥ (linkCore ω0 H D ωc τ kq X δ0 E0 V0).right (Ω * I))‖ ^ 2) :
    ∃ k, 0 ≤ k ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → Fin 4 → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ k * ε) ∧
        ∀ t, HasDerivAt y ((linkCore ω0 H D ωc τ kq X δ0 E0 V0).qfield (linkP X) (linkQ X)
          (linkP X ((δ0, E0), V0)) E0 (linkQ X ((δ0, E0), V0)) (qxeq (linkP X) δ0 E0 V0 + y t,
            V0 + ε * (Vh * Real.cos (2 * Ω * t))) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → Fin 4 → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ k * ε) →
        (∀ t, HasDerivAt y ((linkCore ω0 H D ωc τ kq X δ0 E0 V0).qfield (linkP X) (linkQ X)
          (linkP X ((δ0, E0), V0)) E0 (linkQ X ((δ0, E0), V0)) (qxeq (linkP X) δ0 E0 V0 + y t,
            V0 + ε * (Vh * Real.cos (2 * Ω * t))) + ε • (A0' *ᵥ y t)) t) →
        ∀ (μ : ℂ) (v : Fin 4 → ℂ), v ≠ 0 →
          (Periodic.monodromy (fun t => ParametricResonance.ForcedOrbit.smJ
            ((linkCore ω0 H D ωc τ kq X δ0 E0 V0).qfield (linkP X) (linkQ X)
              (linkP X ((δ0, E0), V0)) E0 (linkQ X ((δ0, E0), V0)))
            (qxeq (linkP X) δ0 E0 V0, V0) Vh (2 * Ω) A0' ε t (y t))
            (2 * Real.pi / (2 * Ω)) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 :=
  (linkCore ω0 H D ωc τ kq X δ0 E0 V0).orbit_qv_stable (contDiff_linkP X) (contDiff_linkQ X)
    hΩ hω0 hH hτ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hF hFd hF2 hsr
    Vh A0' hs hg

/-! ### No load: closed form -/

/-- At no load (`δ₀ = 0`) the EMF is decoupled from the angle (`P_E = Q_δ = 0`) and the port power
does not depend on the grid voltage (`P_V = 0`). -/
@[tmio M, powerlib_domain] theorem linkCore_noload (ω0 H D ωc τ kq X E0 V0 : ℝ) :
    (linkCore ω0 H D ωc τ kq X 0 E0 V0).PE = 0 ∧ (linkCore ω0 H D ωc τ kq X 0 E0 V0).Qδ = 0 ∧
      (linkCore ω0 H D ωc τ kq X 0 E0 V0).PV = 0 := by
  simp [linkCore, portCore, dE_linkP, dδ_linkQ, dV_linkP]

/-- The voltage-pump factor of the link at no load:
`κ_dyn = 1 + k_q V₀/(X(b + 2jΩτ))`, `b = 1 + k_q(2E₀ − V₀)/X`. -/
@[tmio M, powerlib_domain] theorem kdyn_link {ω0 H D ωc τ kq X E0 V0 : ℝ} (Ω : ℝ) (hX : X ≠ 0)
    (hE0 : E0 ≠ 0) (hV0 : V0 ≠ 0) :
    (linkCore ω0 H D ωc τ kq X 0 E0 V0).kdyn V0 Ω =
      1 + kq * V0 / (X * (linkCore ω0 H D ωc τ kq X 0 E0 V0).lag (2 * Ω * I)) := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hEc : (E0 : ℂ) ≠ 0 := by exact_mod_cast hE0
  have hVc : (V0 : ℂ) ≠ 0 := by exact_mod_cast hV0
  simp only [kdyn]
  generalize (linkCore ω0 H D ωc τ kq X 0 E0 V0).lag (2 * Ω * I) = L
  simp only [linkCore, portCore, dV_dδ_linkP, dE_dδ_linkP, dV_linkQ]
  simp [dδ_linkP]
  rcases eq_or_ne L 0 with h | h
  · simp [h]; field_simp
  · field_simp; ring

/-- `|κ_dyn|² = 1 + (κ_st² − 1)/(1 + θ²)`, `κ_st = 1 + k_q V₀/(X b)` (the quasi-static
`κ₁` of `qv_noload_kappa`), `θ = 2Ωτ/b`: the Q–V lag passes the static enhancement `κ_st² − 1`
of the voltage pump through a first-order low-pass at the pump frequency `2Ω`. -/
@[tmio M, powerlib_domain] theorem normSq_kdyn_link {ω0 H D ωc τ kq X E0 V0 : ℝ} (Ω : ℝ)
    (hX : X ≠ 0) (hE0 : E0 ≠ 0) (hV0 : V0 ≠ 0) (hb : (linkCore ω0 H D ωc τ kq X 0 E0 V0).b ≠ 0) :
    ‖(linkCore ω0 H D ωc τ kq X 0 E0 V0).kdyn V0 Ω‖ ^ 2 =
      1 + ((1 + kq * V0 / (X * (linkCore ω0 H D ωc τ kq X 0 E0 V0).b)) ^ 2 - 1) /
        (1 + (2 * Ω * τ / (linkCore ω0 H D ωc τ kq X 0 E0 V0).b) ^ 2) := by
  rw [kdyn_link Ω hX hE0 hV0]
  set b := (linkCore ω0 H D ωc τ kq X 0 E0 V0).b with hbd
  have hl : (linkCore ω0 H D ωc τ kq X 0 E0 V0).lag (2 * Ω * I) = (b : ℂ) +
      (2 * Ω * τ : ℝ) * I := by
    simp only [lag]; rw [← hbd]; push_cast
    show (τ : ℂ) * (2 * Ω * I) + b = b + 2 * Ω * τ * I
    ring
  rw [hl, Complex.sq_norm, Complex.normSq_apply]
  have hden : (0 : ℝ) < b ^ 2 + (2 * Ω * τ) ^ 2 := by positivity
  have hre : (1 + (kq * V0 : ℂ) / (X * ((b : ℂ) + (2 * Ω * τ : ℝ) * I))).re =
      1 + kq * V0 * b / (X * (b ^ 2 + (2 * Ω * τ) ^ 2)) := by
    rw [show (kq * V0 : ℂ) / (X * ((b : ℂ) + (2 * Ω * τ : ℝ) * I)) =
      ((kq * V0 / X : ℝ) : ℂ) / ((b : ℂ) + (2 * Ω * τ : ℝ) * I) by push_cast; field_simp]
    rw [Complex.add_re, Complex.one_re, Complex.div_re]
    simp [Complex.normSq_apply]
    field_simp
  have him : (1 + (kq * V0 : ℂ) / (X * ((b : ℂ) + (2 * Ω * τ : ℝ) * I))).im =
      -(kq * V0 * (2 * Ω * τ)) / (X * (b ^ 2 + (2 * Ω * τ) ^ 2)) := by
    rw [show (kq * V0 : ℂ) / (X * ((b : ℂ) + (2 * Ω * τ : ℝ) * I)) =
      ((kq * V0 / X : ℝ) : ℂ) / ((b : ℂ) + (2 * Ω * τ : ℝ) * I) by push_cast; field_simp]
    rw [Complex.add_im, Complex.one_im, Complex.div_im]
    simp [Complex.normSq_apply]
    field_simp
  rw [hre, him]
  field_simp
  ring

/-- `|g_V|² = (Ω/2)²(V̂/V₀)²|κ_dyn|²/(1 + β²)` for the decoupled core at its Hopf point. -/
@[tmio M, powerlib_domain] theorem norm_gV_decoupled (hPE : c.PE = 0) (hQδ : c.Qδ = 0)
    (hPV : c.PV = 0) {Ω V0 : ℝ} (hΩ : Ω ≠ 0) (hω0 : c.ω0 ≠ 0) (hH : c.H ≠ 0)
    (hPδ : c.Pδ ≠ 0) (hV0 : V0 ≠ 0) (hd2 : c.core3.d2 ≠ 0)
    (hH1 : c.core3.a * c.core3.ωc = (Ω : ℂ) ^ 2)
    (hH2 : c.core3.d0 = (c.core3.a + c.core3.ωc) * (Ω : ℂ) ^ 2) (Vh : ℝ) :
    ‖c.gV Ω Vh‖ ^ 2 =
      (Ω / 2) ^ 2 * (Vh / V0) ^ 2 * ‖c.kdyn V0 Ω‖ ^ 2 / (1 + (Ω / c.core3.d2) ^ 2) := by
  rw [c.gV_decoupled hPE hQδ hPV hΩ hω0 hH hPδ hV0 hd2 hH1 hH2]
  have h1 : ‖1 + ((Ω / c.core3.d2 : ℝ) : ℂ) * I‖ ^ 2 = 1 + (Ω / c.core3.d2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h2 : ‖(Ω : ℂ) * I / 2‖ = |Ω| / 2 := by simp
  have h3 : ‖(Vh : ℂ) / V0‖ = |Vh / V0| := by
    rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
  rw [norm_div, norm_mul, norm_mul, h2, h3, div_pow, mul_pow, mul_pow, h1, div_pow, sq_abs,
    sq_abs]
  ring

/-- The quasi-static limit `τ = 0`: `κ_dyn` is the static `κ₁ = 1 + k_q V₀/(X + k_q(2E₀ − V₀))` of
the Q–V droop (`VoltageModulation.Core.qv_noload_kappa`). -/
@[tmio M, powerlib_domain] theorem kdyn_link_static {ω0 H D ωc kq X E0 V0 : ℝ} (Ω : ℝ)
    (hX : X ≠ 0) (hE0 : E0 ≠ 0) (hV0 : V0 ≠ 0) :
    (linkCore ω0 H D ωc 0 kq X 0 E0 V0).kdyn V0 Ω = 1 + kq * V0 / (X + kq * (2 * E0 - V0)) := by
  rw [kdyn_link Ω hX hE0 hV0]
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  simp only [lag, b, linkCore, portCore, dE_linkQ]
  push_cast
  simp only [zero_mul, zero_add, Complex.cos_zero, mul_one]
  congr 1
  field_simp

/-- The dynamic Q–V loop pumps between the constant EMF and the quasi-static droop: with
`κ_st² ≥ 1` (e.g. `k_q ≥ 0`), `1 ≤ |κ_dyn|² ≤ κ_st²`, the upper bound attained at `τ = 0`, the
lower one approached as `τ → ∞`. -/
@[tmio M, powerlib_domain] theorem normSq_kdyn_link_bounds {ω0 H D ωc τ kq X E0 V0 : ℝ} (Ω : ℝ)
    (hX : X ≠ 0) (hE0 : E0 ≠ 0) (hV0 : V0 ≠ 0) (hb : (linkCore ω0 H D ωc τ kq X 0 E0 V0).b ≠ 0)
    (hk : 1 ≤ (1 + kq * V0 / (X * (linkCore ω0 H D ωc τ kq X 0 E0 V0).b)) ^ 2) :
    1 ≤ ‖(linkCore ω0 H D ωc τ kq X 0 E0 V0).kdyn V0 Ω‖ ^ 2 ∧
        ‖(linkCore ω0 H D ωc τ kq X 0 E0 V0).kdyn V0 Ω‖ ^ 2 ≤
            (1 + kq * V0 / (X * (linkCore ω0 H D ωc τ kq X 0 E0 V0).b)) ^ 2 := by
  rw [normSq_kdyn_link Ω hX hE0 hV0 hb]
  set κ := (1 + kq * V0 / (X * (linkCore ω0 H D ωc τ kq X 0 E0 V0).b)) ^ 2
  set θ := (2 * Ω * τ / (linkCore ω0 H D ωc τ kq X 0 E0 V0).b) ^ 2
  have hθ : 0 ≤ θ := sq_nonneg _
  have h1 : 0 < 1 + θ := by linarith
  have h2 : 0 ≤ (κ - 1) / (1 + θ) := div_nonneg (by linarith) h1.le
  refine ⟨by linarith, ?_⟩
  have h3 : (κ - 1) / (1 + θ) ≤ κ - 1 := div_le_self (by linarith) (by linarith)
  linarith

end DynQV
end VoltageModulation
end powerlib.GFM
