import theorem.GridTiedConverter.GFL.Parametric.AngleModulation

/-! # GFL converter under a 2:1 grid-angle variation: explicit Hopf conditions and modal data

`GFL.Parametric.AngleModulation` gives the forced response, `A₁(ω_p)` and the modal contributions of
the grid-following converter. Here the selected DVC mode is placed at a Hopf point of `A₀`,
`λ = ±jΩ`, with the decay and detuning of the source entering at order `ε` through `εA₀'`. This is
the distinguished limit in which the source's first-order averaging (pp. 26–27) is exact. The
spectral data below give the modal coordinates of the end-to-end theorems
(`GFL.Parametric.PortModulation`; the angle drive `θ_g = θ_{g0} + ε cos 2Ωt` is the grid source
`(v̂, θ̂) = (0, 1)`, whose field is `afield`, `AngleModulation.Params.gfield_src_angle` in
`GridModulation`):
* `|g_m/2| < |λ₁|` (`λ₁ = l A₀' r`) gives stability;
* `|λ₁| < |g_m/2|` gives parametric instability.

All eigen-data are explicit:
* the right eigenvector `r(s) = (1, s/(k_p s + k_i), sA₃₁/L_dc(s), A₃₁/L_dc(s))`;
* the left eigenvector `l(s)`, normalized by `s L_dc(s)/D'(s)`;
* every eigenvalue is a root of `D_GFL` (`Criteria.det_characteristicMatrix_eq_zero_of_eigenpair`);
* under the Hopf conditions, `D_GFL(s) = (s² + Ω²)(s² + a₃ s + a₂ − Ω²)`
  (`Criteria.quartic_hopf_re_neg`, `ForcedOrbit.quartic_hopf_facts`).

Model boundary.
* The field `afield` of `GFL.Parametric.AngleModulation` at the operating point
  (`V₀ sin δ₀ = X_g i_{d0}`), in the absolute PLL angle.
* Explicit conditions:
  * the Hopf conditions `a₁ = a₃Ω²` and `a₀ = (a₂ − Ω²)Ω²`;
  * `a₃ > 0` and `a₂ > Ω²`;
  * `L_dc(jΩ) ≠ 0` (automatic with coupling, `Ldc_ne_of_Dg`), `k_{i,PLL} ≠ 0` and `C ≠ 0`.

Source: slides "Hidden Instability of Grid-Following Converters Under Small Grid Angle
Variations" (KTH, 2026-11-27), pp. 19–27, 30.

Results.
* `gright`, `glv`, `Dgd`, `gleft`, `hasDerivAt_Dg`, `gright_res`, `gright_eig`, `glv_res`,
  `gleft_eig`, `glv_gright`, `gleft_gright` — the eigenvectors and `l r = 1`.
* `geig_span`, `geig_stable`, `Ldc_ne_of_Dg` — the spectrum at the Hopf point: `jΩ` is
  geometrically simple and the other modes are stable (`geig_re_neg` in
  `AngleModulationResolvent` without `V₀ sin δ₀ = X_g i_{d0}`).
* `hopf_modal` — the modal coordinates of `±jΩ` with a contracting stable block
  (`ForcedOrbit.stable_modal_of_hurwitz`) and `D_GFL(2jΩ) ≠ 0`: the modal premise of the
  end-to-end theorems.

Corrections.
None.

Family and connection conclusions.
None: static evidence on the GFL model under grid-angle variation.
-/

noncomputable section
namespace powerlib.GFL.Parametric.AngleModulation
open Complex Matrix Filter Topology
open powerlib.ParametricResonance

namespace Params
variable (p : Params)

/-! ### Eigenvectors of `A₀` -/

/-- The right eigenvector `r(s) = (1, s/(k_p s + k_i), sA₃₁/L_dc(s), A₃₁/L_dc(s))`. -/
def gright (s : ℂ) : Fin 4 → ℂ :=
  ![1, s / (p.kp * s + p.ki), s * p.A31 / p.Ldc s, p.A31 / p.Ldc s]

/-- The unnormalized left eigenvector `(1, k_i/s, u₃, u₄)`. -/
def glv (s : ℂ) : Fin 4 → ℂ :=
  ![1, p.ki / s, p.Xg * (p.kp * s + p.ki) / s * (p.kpv * s + p.kiv) / p.Ldc s,
    (p.kiv * (p.Xg * (p.kp * s + p.ki) / s) - 3 * p.vd0 * p.kiv / (2 * p.C) *
      (p.Xg * (p.kp * s + p.ki) / s * (p.kpv * s + p.kiv) / p.Ldc s)) / s]

/-- The derivative `D'_GFL(s)`. -/
def Dgd (s : ℂ) : ℂ := 4 * s ^ 3 + 3 * p.da3 * s ^ 2 + 2 * p.da2 * s + p.da1

/-- The left eigenvector normalized by `l r = 1`: `(s L_dc(s)/D'(s)) (1, k_i/s, u₃, u₄)`. -/
def gleft (s : ℂ) : Fin 4 → ℂ := (s * p.Ldc s / p.Dgd s) • p.glv s

@[tmio M, powerlib_domain] theorem hasDerivAt_Dg (s : ℂ) : HasDerivAt p.Dg (p.Dgd s) s := by
  have e : p.Dg = fun s => s ^ 4 + (p.da3 : ℂ) * s ^ 3 + p.da2 * s ^ 2 + p.da1 * s + p.da0 :=
    funext p.Dg_eq
  rw [e]
  have h := (((((hasDerivAt_pow 4 s).add ((hasDerivAt_pow 3 s).const_mul (p.da3 : ℂ))).add
    ((hasDerivAt_pow 2 s).const_mul (p.da2 : ℂ))).add ((hasDerivAt_id' s).const_mul
      (p.da1 : ℂ))).add_const (p.da0 : ℂ))
  convert h using 1
  simp [Dgd]
  ring

/-- Off the characteristic polynomial, `A₀ r − s r = −D(s)/((k_p s + k_i)L_dc(s)) (k_p, 1, 0, 0)`.
-/
@[tmio M, powerlib_domain] theorem gright_res {s : ℂ} (hC : p.C ≠ 0)
    (hk : (p.kp : ℂ) * s + p.ki ≠ 0) (hL : p.Ldc s ≠ 0) :
    p.A0.map (algebraMap ℝ ℂ) *ᵥ p.gright s =
      s • p.gright s + (-(p.Dg s) / ((p.kp * s + p.ki) * p.Ldc s)) • ![(p.kp : ℂ), 1, 0, 0] := by
  have hCc : (p.C : ℂ) ≠ 0 := by exact_mod_cast hC
  have hk' : s * p.kp + p.ki ≠ 0 := by rw [mul_comm]; exact hk
  funext i
  fin_cases i <;> simp [A0, gright, mulVec, dotProduct, Fin.sum_univ_four] <;> field_simp <;>
    simp only [Dg, Ldc, Gam, A31] <;> push_cast <;> field_simp <;> ring

@[tmio M, powerlib_domain] theorem gright_eig {s : ℂ} (hC : p.C ≠ 0)
    (hk : (p.kp : ℂ) * s + p.ki ≠ 0) (hL : p.Ldc s ≠ 0) (hD : p.Dg s = 0) :
    p.A0.map (algebraMap ℝ ℂ) *ᵥ p.gright s = s • p.gright s := by
  rw [p.gright_res hC hk hL, hD, neg_zero, zero_div, zero_smul, add_zero]

@[tmio M, powerlib_domain] theorem glv_res {s : ℂ} (hC : p.C ≠ 0) (hs : s ≠ 0)
    (hL : p.Ldc s ≠ 0) :
    p.glv s ᵥ* p.A0.map (algebraMap ℝ ℂ) =
      s • p.glv s + (-(p.Dg s) / (s * p.Ldc s)) • ![(1 : ℂ), 0, 0, 0] := by
  have hCc : (p.C : ℂ) ≠ 0 := by exact_mod_cast hC
  funext j
  fin_cases j <;> simp [A0, glv, vecMul, dotProduct, Fin.sum_univ_four] <;> field_simp <;>
    simp only [Dg, Ldc, Gam, A31] <;> push_cast <;> field_simp <;> ring

@[tmio M, powerlib_domain] theorem gleft_eig {s : ℂ} (hC : p.C ≠ 0) (hs : s ≠ 0)
    (hL : p.Ldc s ≠ 0) (hD : p.Dg s = 0) :
    p.gleft s ᵥ* p.A0.map (algebraMap ℝ ℂ) = s • p.gleft s := by
  rw [gleft, Matrix.smul_vecMul, p.glv_res hC hs hL, hD, neg_zero, zero_div, zero_smul, add_zero,
    smul_comm]

@[tmio M, powerlib_domain] theorem glv_gright {s : ℂ} (hC : p.C ≠ 0) (hs : s ≠ 0)
    (hk : (p.kp : ℂ) * s + p.ki ≠ 0) (hL : p.Ldc s ≠ 0) (hD : p.Dg s = 0) :
    p.glv s ⬝ᵥ p.gright s = p.Dgd s / (s * p.Ldc s) := by
  have hCc : (p.C : ℂ) ≠ 0 := by exact_mod_cast hC
  have hk' : s * p.kp + p.ki ≠ 0 := by rw [mul_comm]; exact hk
  simp [glv, gright, dotProduct, Fin.sum_univ_four]
  linear_combination (norm := skip) (-(p.kp * p.Ldc s + (p.kp * s + p.ki) *
    (2 * s + 3 * p.vd0 / (2 * p.C) * (p.kpv - p.id0))) / ((p.kp * s + p.ki) * p.Ldc s) /
      (s * p.Ldc s)) * hD
  field_simp
  simp only [Dg, Dgd, Ldc, Gam, A31, da3, da2, da1]
  push_cast
  field_simp
  ring

@[tmio M, powerlib_domain] theorem gleft_gright {s : ℂ} (hC : p.C ≠ 0) (hs : s ≠ 0)
    (hk : (p.kp : ℂ) * s + p.ki ≠ 0) (hL : p.Ldc s ≠ 0) (hD : p.Dg s = 0) (hd : p.Dgd s ≠ 0) :
    p.gleft s ⬝ᵥ p.gright s = 1 := by
  rw [gleft, smul_dotProduct, p.glv_gright hC hs hk hL hD, smul_eq_mul]
  field_simp

/-! ### Spectrum -/

/-- Where `k_p s + k_i ≠ 0`, `L_dc(s) ≠ 0`, the eigenspace of `s` is spanned by `r(s)`. -/
@[tmio M, powerlib_domain] theorem geig_span {s : ℂ} (hC : p.C ≠ 0)
    (hk : (p.kp : ℂ) * s + p.ki ≠ 0) (hL : p.Ldc s ≠ 0) {v : Fin 4 → ℂ}
    (he : p.A0.map (algebraMap ℝ ℂ) *ᵥ v = s • v) : v = v 0 • p.gright s := by
  have hCc : (p.C : ℂ) ≠ 0 := by exact_mod_cast hC
  have hk' : s * p.kp + p.ki ≠ 0 := by rw [mul_comm]; exact hk
  have e : ∀ i, (p.A0.map (algebraMap ℝ ℂ) *ᵥ v) i = s * v i := fun i => by rw [he]; rfl
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp [A0, mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e2 e3
  have h3 : v 3 = v 0 * (p.A31 / p.Ldc s) := by
    linear_combination (norm := skip) (-1 / p.Ldc s) * e2 -
      ((s + 3 * p.vd0 * (p.kpv - p.id0) / (2 * p.C)) / p.Ldc s) * e3
    field_simp
    simp only [Ldc, A31]
    push_cast
    field_simp
    ring
  have h1 : v 1 = v 0 * (s / (p.kp * s + p.ki)) := by
    field_simp
    linear_combination e0 - p.kp * e1
  funext i
  fin_cases i
  · simp [gright]
  · simp [gright, h1]
  · simp [gright]
    rw [e3, h3]
    ring
  · simp [gright, h3]

/-- Under the Hopf conditions and `a₃ > 0`, `a₂ > Ω²`, every eigenvalue of `A₀` other than `±jΩ`
has negative real part: it is a root of `D_GFL` (`Criteria.quartic_hopf_re_neg`). -/
@[tmio M, powerlib_domain] theorem geig_stable (hsd : p.V0 * Real.sin p.δ0 = p.Xg * p.id0)
    {Ω : ℝ} (hA : p.da1 = p.da3 * Ω ^ 2) (hB : p.da0 = (p.da2 - Ω ^ 2) * Ω ^ 2) (h3 : 0 < p.da3)
    (hq : 0 < p.da2 - Ω ^ 2) (μ : ℂ) (v : Fin 4 → ℂ) (hv : v ≠ 0)
    (he : p.A0.map (algebraMap ℝ ℂ) *ᵥ v = μ • v) (h1 : μ ≠ Ω * I) (h2 : μ ≠ -(Ω * I)) :
    μ.re < 0 := by
  have hP : p.Dg μ = 0 := by
    rw [← p.det_characteristicMatrix_A0 hsd]
    exact Criteria.det_characteristicMatrix_eq_zero_of_eigenpair _ hv he
  rw [p.Dg_eq] at hP
  exact Criteria.quartic_hopf_re_neg hA hB h3 hq hP h1 h2

/-- `L_dc(jΩ) ≠ 0` follows from `D(jΩ) = 0` when the PLL–DVC coupling is present. -/
@[tmio M, powerlib_domain] theorem Ldc_ne_of_Dg {Ω : ℝ} (hG : p.Gam ≠ 0)
    (hki : p.ki ≠ 0) (hkiv : p.kiv ≠ 0) (hD : p.Dg (Ω * I) = 0) : p.Ldc (Ω * I) ≠ 0 := by
  intro hL
  simp only [Dg, hL, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hD
  rcases hD with (hD | hD) | hD
  · exact hG (by exact_mod_cast hD)
  · have := congrArg Complex.re hD
    simp at this
    exact hki this
  · have := congrArg Complex.re hD
    simp at this
    exact hkiv this


/-- The modal data of `A₀` at a Hopf point, from explicit conditions: `r(jΩ)`, `l(jΩ)` are the
eigenvectors of `jΩ` with `l r = 1`, the eigenspace is spanned by `r(jΩ)` and every other
eigenvalue has negative real part, so `ForcedOrbit.stable_modal_of_hurwitz` gives modal
coordinates with a contracting stable block over the pump period; and `D_GFL(2jΩ) ≠ 0`
(`ForcedOrbit.quartic_hopf_facts`). -/
@[tmio M, powerlib_domain] theorem hopf_modal (hsd : p.V0 * Real.sin p.δ0 = p.Xg * p.id0)
    {Ω : ℝ} (hΩ : 0 < Ω) (hC : p.C ≠ 0) (hki : p.ki ≠ 0) (hL : p.Ldc (Ω * I) ≠ 0)
    (hA : p.da1 = p.da3 * Ω ^ 2) (hB : p.da0 = (p.da2 - Ω ^ 2) * Ω ^ 2) (h3 : 0 < p.da3)
    (hq : 0 < p.da2 - Ω ^ 2) :
    (∃ (P : Matrix (Fin 4) (Fin 2 ⊕ Fin 2) ℝ) (Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 4) ℝ)
      (As : Matrix (Fin 2) (Fin 2) ℝ), P * Q = 1 ∧ Q * P = 1 ∧
      Q * p.A0 * P = fromBlocks (Transform.complexSymm 0 Ω) 0 0 As ∧
      BlockAveraging.physLeft Q = p.gleft (Ω * I) ∧
      BlockAveraging.physRight P = p.gright (Ω * I) ∧
      spectralRadius ℂ ((BlockAveraging.expS As (2 * Real.pi / (2 * Ω))).map
        (algebraMap ℝ ℂ)) < 1) ∧
      p.Dg (((2 * Ω : ℝ) : ℂ) * I) ≠ 0 := by
  have hs : (Ω : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hΩ.ne') I_ne_zero
  have hk : (p.kp : ℂ) * (Ω * I) + p.ki ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact hki this
  obtain ⟨hD, hd, hD2⟩ :=
    ForcedOrbit.quartic_hopf_facts p.Dg_eq (fun _ => rfl) hΩ.ne' h3.ne' hA hB
  have hur := p.gleft_gright hC hs hk hL hD hd
  refine ⟨ForcedOrbit.stable_modal_of_hurwitz (n := 4) (m := 2) rfl hΩ.ne'
    (p.gright_eig hC hk hL hD) (p.gleft_eig hC hs hL hD) hur (fun v hv => ?_)
    (fun μ v hv he h1 h2 => p.geig_stable hsd hA hB h3 hq μ v hv he h1 h2) (by positivity),
    by push_cast; exact hD2⟩
  obtain ⟨a, ha⟩ : ∃ a : ℂ, v = a • p.gright (Ω * I) := ⟨_, p.geig_span hC hk hL hv⟩
  subst ha
  rw [dotProduct_smul, hur, smul_eq_mul, mul_one]

end Params
end powerlib.GFL.Parametric.AngleModulation
