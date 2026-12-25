import theorem.Map.StrongResonanceFastCurveHigher

/-! # Strong resonance `1:4`: the blow-up chart of a map tangent to the identity

The general-remainder regularity of the fast curve
(`theorem/Map/StrongResonanceFastCurveGeneral.lean`,
`theorem/Map/StrongResonanceFastCurveGeneralC2.lean`) works in polar-type coordinates
`x = r ζ (1 + iu)` around a fast direction `ζ`. This module gives the chart.

* **`blowup_chart_form`**: if `G : ℝ² → ℝ²` is `Cⁿ⁺³` with `‖G x − x‖ ≤ C ‖x‖³` near `0`, then
  `G (r ζ (1 + iu)) = r ζ (1 + iu) + r³ γ (r, u)` (complex coordinate) with `γ` of class `Cⁿ`:
  three Hadamard divisions (`StrongResonanceFastCurveHigher.contDiff_div_fst`) of
  `(r, u) ↦ G (r ζ (1 + iu)) − r ζ (1 + iu)`, the order of vanishing in `r` being carried by
  `contDiff_div_fst_of_bound`.

Scope.
* Any direction `ζ` and any `G` of class `Cⁿ⁺³` (`n : ℕ∞`) tangent to the identity to third order.
* Generic; nothing here describes a physical system (foundation).

Source: wave-17 brief K2 (higher regularity of the fast curve, the chart);
Baldomá, Fontich and Martín, *Invariant manifolds of parabolic fixed points* I,
J. Differential Equations 268 (2020) (blow-up coordinates at a parabolic point).

Results.
* `div_step`, `zero_of_bound` — one division step with the order of vanishing (private).
* **`blowup_chart_form`** — the blow-up chart of `G`.

Corrections.
None: new.

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Asymptotics

namespace powerlib.Map.StrongResonanceFastCurveChart

open Filter Topology MeasureTheory StrongResonanceFastCurveHigher

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- One division step with the vanishing order: `f` `Cⁿ⁺¹`, `f (0, ·) = 0`, `‖f (r, u)‖ ≤
C(u) |r|ʲ⁺¹` near `0` give `f = r • g`, `g` `Cⁿ`, `‖g (r, u)‖ ≤ C(u) |r|ʲ` near `0`. -/
@[tmio T, powerlib_foundation] private theorem div_step {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ × ℝ → E} {n : ℕ∞} (j : ℕ)
    (hf : ContDiff ℝ (n + 1) f) (h0 : ∀ u, f (0, u) = 0)
    (hb : ∀ u, ∃ C, ∀ᶠ r in 𝓝 (0:ℝ), ‖f (r, u)‖ ≤ C * |r| ^ (j + 1)) :
    ∃ g : ℝ × ℝ → E, ContDiff ℝ n g ∧ (∀ p : ℝ × ℝ, f p = p.1 • g p) ∧
      ∀ u, ∃ C, ∀ᶠ r in 𝓝 (0:ℝ), ‖g (r, u)‖ ≤ C * |r| ^ j := by
  obtain ⟨g, hg, hfg⟩ := contDiff_div_fst hf h0
  refine ⟨g, hg, hfg, fun u => ?_⟩
  obtain ⟨C, hC⟩ := hb u
  exact ⟨C, contDiff_div_fst_of_bound hg.continuous hfg j u C hC⟩

/-- A function with `‖g (r, u)‖ ≤ C |r|ʲ⁺¹` near `r = 0` vanishes on `r = 0`. -/
@[tmio T, powerlib_foundation] private theorem zero_of_bound {E : Type} [NormedAddCommGroup E]
    {g : ℝ × ℝ → E} {j : ℕ} {u C : ℝ}
    (h : ∀ᶠ r in 𝓝 (0:ℝ), ‖g (r, u)‖ ≤ C * |r| ^ (j + 1)) : g (0, u) = 0 := by
  simpa using h.self_of_nhds

/-- **The blow-up chart of a map tangent to the identity to third order.** If `G : ℝ² → ℝ²` is
`Cⁿ⁺³` with `‖G x − x‖ ≤ C ‖x‖³` near `0`, then for every direction `ζ`
`G (r ζ (1 + iu)) = r ζ (1 + iu) + r³ γ (r, u)` (complex coordinate) with `γ` of class `Cⁿ`:
three Hadamard divisions of `(r, u) ↦ G (r ζ (1 + iu)) − r ζ (1 + iu)`. -/
@[tmio T, powerlib_foundation] theorem blowup_chart_form {G : ℝ² → ℝ²} {n : ℕ∞} (ζ : ℂ)
    (hG : ContDiff ℝ (n + 3) G)
    (hbd : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : ℝ², ‖x‖ < ρ → ‖G x - x‖ ≤ C * ‖x‖ ^ 3) :
    ∃ γ : ℝ × ℝ → ℂ, ContDiff ℝ n γ ∧ ∀ r u : ℝ,
      Map.cplx (G (Map.ofCplx ((r : ℂ) * ζ * (1 + (u : ℂ) * Complex.I)))) =
        (r : ℂ) * ζ * (1 + (u : ℂ) * Complex.I) + (r : ℂ) ^ 3 * γ (r, u) := by
  obtain ⟨C, ρ, hρ, hC⟩ := hbd
  -- the point map and the difference
  set P : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * ζ * (1 + (p.2 : ℂ) * Complex.I) with hP
  have hPc : ContDiff ℝ ⊤ P := by
    have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (p.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    exact (h1.mul contDiff_const).mul (contDiff_const.add (h2.mul contDiff_const))
  have hcplx : ContDiff ℝ ⊤ Map.cplx := by
    have : (Map.cplx : ℝ² → ℂ) = fun x => Complex.orthonormalBasisOneI.repr.symm x := by
      funext x; unfold Map.cplx; simp
    rw [this]
    exact Complex.orthonormalBasisOneI.repr.symm.contDiff
  have hofc : ContDiff ℝ ⊤ (Map.ofCplx : ℂ → ℝ²) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff
  set f : ℝ × ℝ → ℂ := fun p => Map.cplx (G (Map.ofCplx (P p))) - P p with hf
  have hfc : ContDiff ℝ (n + 3) f :=
    (hcplx.of_le le_top |>.comp (hG.comp (hofc.of_le le_top |>.comp (hPc.of_le le_top)))).sub
      (hPc.of_le le_top)
  have hcof : ∀ z : ℂ, Map.cplx (Map.ofCplx z) = z := Map.cplx_ofCplx
  have hG0 : G 0 = 0 := by
    have := hC 0 (by simpa using hρ)
    simpa using this
  have hofc0 : Map.ofCplx 0 = 0 := by simp [Map.ofCplx]
  have hf0 : ∀ u, f (0, u) = 0 := fun u => by
    simp [hf, hP, hofc0, hG0, Map.cplx]
  -- the cubic bound in `r`, for each `u`
  have hbound : ∀ u : ℝ, ∃ K, ∀ᶠ r in 𝓝 (0:ℝ), ‖f (r, u)‖ ≤ K * |r| ^ (2 + 1) := by
    intro u
    set w : ℂ := ζ * (1 + (u : ℂ) * Complex.I)
    refine ⟨C * ‖w‖ ^ 3, ?_⟩
    have hlim : Tendsto (fun r : ℝ => |r| * ‖w‖) (𝓝 0) (𝓝 (|(0:ℝ)| * ‖w‖)) :=
      (continuous_abs.mul continuous_const).tendsto 0
    simp only [abs_zero, zero_mul] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hρ)] with r hr
    have hPn : ‖Map.ofCplx (P (r, u))‖ = |r| * ‖w‖ := by
      rw [Map.norm_ofCplx]; simp [hP, w, mul_assoc, Complex.norm_real]
    have hx := hC (Map.ofCplx (P (r, u))) (by rw [hPn]; exact hr)
    have heq : f (r, u) = Map.cplx (G (Map.ofCplx (P (r, u))) - Map.ofCplx (P (r, u))) := by
      simp only [hf]
      rw [show Map.cplx (G (Map.ofCplx (P (r, u))) - Map.ofCplx (P (r, u))) =
        Map.cplx (G (Map.ofCplx (P (r, u)))) - Map.cplx (Map.ofCplx (P (r, u))) from ?_, hcof]
      simp [Map.cplx]; ring
    rw [heq, Map.norm_cplx]
    calc ‖G (Map.ofCplx (P (r, u))) - Map.ofCplx (P (r, u))‖
        ≤ C * ‖Map.ofCplx (P (r, u))‖ ^ 3 := hx
      _ = C * ‖w‖ ^ 3 * |r| ^ (2 + 1) := by rw [hPn]; ring
  -- three divisions
  have e3 : (n + 3 : WithTop ℕ∞) = ((n + 2 : ℕ∞) : WithTop ℕ∞) + 1 := by
    rw [WithTop.coe_add, add_assoc]; rfl
  obtain ⟨g₁, hg₁, hfg₁, hb₁⟩ := div_step 2 (e3 ▸ hfc) hf0 hbound
  have hg₁0 : ∀ u, g₁ (0, u) = 0 := fun u => by
    obtain ⟨K, hK⟩ := hb₁ u; exact zero_of_bound (j := 1) hK
  have e2 : ((n + 2 : ℕ∞) : WithTop ℕ∞) = ((n + 1 : ℕ∞) : WithTop ℕ∞) + 1 := by
    rw [WithTop.coe_add, WithTop.coe_add, add_assoc]; rfl
  obtain ⟨g₂, hg₂, hfg₂, hb₂⟩ := div_step 1 (e2 ▸ hg₁) hg₁0 hb₁
  have hg₂0 : ∀ u, g₂ (0, u) = 0 := fun u => by
    obtain ⟨K, hK⟩ := hb₂ u; exact zero_of_bound (j := 0) hK
  have e1 : ((n + 1 : ℕ∞) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by
    rw [WithTop.coe_add]; rfl
  obtain ⟨g₃, hg₃, hfg₃⟩ := contDiff_div_fst (e1 ▸ hg₂) hg₂0
  refine ⟨g₃, hg₃, fun r u => ?_⟩
  have h1 := hfg₁ (r, u)
  have h2 := hfg₂ (r, u)
  have h3 := hfg₃ (r, u)
  simp only [Complex.real_smul] at h1 h2 h3
  have : f (r, u) = (r : ℂ) ^ 3 * g₃ (r, u) := by rw [h1, h2, h3]; ring
  simp only [hf] at this
  rw [show P (r, u) = (r : ℂ) * ζ * (1 + (u : ℂ) * Complex.I) from rfl] at this
  linear_combination this

end powerlib.Map.StrongResonanceFastCurveChart
