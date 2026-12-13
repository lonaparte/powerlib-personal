import theorem.ParametricResonance.LurOrbit
import theorem.ParametricResonance.PolynomialFieldJets

/-! # The second-order orbit coefficient along lines and in eigenvector form

`LurOrbit` evaluates the mean second-order coefficient `N̄₂` of the variational equation along a
forced orbit for a Lur'e field, one nonlinearity of one linear form. This module removes the
structural assumption: for any field `F` that is `C³` at `q₀`, every derivative that enters
`N̄₂ = D(∂ₓF)(q₀)[(x̄₂, 0)] + ¼ Re D²(∂ₓF)(q₀)[(z, ŵ), (z̄, ŵ̄)]` and
`h̄₂ = ¼ Re D²F(q₀)[(z, ŵ), (z̄, ŵ̄)]` is a derivative along a line through `q₀`:

* `D²F(q₀)[u, u]` is the second derivative of `s ↦ F(q₀ + s u)` at `0` (`fderiv2_line`,
  `fderiv2F_line`), so `h̄₂` is a sum of two one-variable second derivatives along
  `u = Re(z, ŵ)` and `u = Im(z, ŵ)`;
* the entries of `∂ₓF(q)` are one-variable derivatives along the coordinate lines
  (`matX_line`), `D(∂ₓF)(q₀)[(y, 0)]` is the first derivative of `s ↦ ∂ₓF(q₀ + s(y, 0))`
  (`smDx_line`) and `D²(∂ₓF)(q₀)[u, u]` the second derivative of `s ↦ ∂ₓF(q₀ + s u)`
  (`d2J_line`), entry by entry;
* `∂_wF(q₀)ŵ` for a scalar input is the derivative along the input line (`fderivWC_line`), and
  `x̄₂ = −A₀⁻¹h̄₂` is any `ξ` with `A₀ξ = −h̄₂` (`x2Mean_eq`).

When `F = A x + f₀ + Σ_k g_k` with each `g_k` a smooth function of finitely many linear forms of
`(x, w)` times a fixed vector, every such line function is a linear combination of products
`Q(a + sα)(c + sμ)(1 + sβ)⁻ⁿ` (a nonlinearity on an affine form, an affine form, a power of the
reciprocal of a divisor such as a DC-link voltage), whose value, first and second derivatives
at `0` are given in closed form by `jet_line`, combined by `jet_lin` and transported to equal
functions by `jet_congr`. This is the generalization of the Lur'e closed form of `LurOrbit`
(`Q = P`, `μ = β = 0`) used for the five-types dVOC and GFL loops
(`GFM.FiveTypesPortOrbit`).

The orbit term in modal coordinates is a Rayleigh quotient: for a simple mode `λ_m` of `A` with
modal coordinates `L A R = diag λ`, any right eigenvector `r` and left eigenvector `l` at `λ_m`
give `(L M R)_mm (l ⬝ r) = l ⬝ (M r)` with `l ⬝ r ≠ 0` (`modal_quotient`), so
`(L N̄₂ R)_mm = l N̄₂ r / (l ⬝ r)` with eigenvectors written in closed form from the
characteristic equation.

Model boundary.
* `F : ℝ^X × ℝ^U → ℝ^X` (finite `X`, `U`), `C²` at `q₀` for `D²F` and `D(∂ₓF)`, `C³` at `q₀` for
  `D²(∂ₓF)`; line hypotheses are local (eventually near `s = 0`), so fields with `1/v` terms
  are covered near `v ≠ 0`. `fderivWC_line` is for a scalar input (`U = Fin 1`).
* Modal quotient: complex modal coordinates `L R = 1`, `R L = 1`, `L A R = diag λ`, the mode
  `m` simple (`λ_k ≠ λ_m` for `k ≠ m`), `l`, `r` nonzero.
* Not claimed: `s₂(m)` (the `A₁` part, `SecondOrderShift.s2`), numerical values.

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05) §1.3 (the LTP
`A₀ + ε Re{A₁e^{jωt}}`, "LTP 不含非线性轨迹带来的 A₂ 项"), §2 conclusion 4, §5 step 2; the orbit
coefficient `N̄₂` of `SecondOrderOrbit.n2Mean`.

Results.
* Jets of one-variable functions: `jet_line`, `jet_lin`, `jet_congr`.
* Derivatives along lines: `hasDerivAt_line`, `fderiv_line` (the real-valued case of
  `PolynomialField.fderiv_line`), `fderiv2_line`, `matX_line`, `smDx_line`, `d2J_line`,
  `fderiv2F_line`, `fderivWC_line`, `x2Mean_eq`.
* Entries of `∂ₓF`: `matX_apply_eq`, `entryCLM`, `matX_entry`, `differentiableAt_jacX`.
* Eigenvector form: `modal_quotient`.

Corrections.
None: an extension of `LurOrbit` (same objects, no structural assumption on `F`).

Family and connection conclusions.
None: generic statements about derivatives along lines and modal coordinates; the five-types
models are instantiated in `GFM.FiveTypesPortOrbit`.
-/

noncomputable section
namespace powerlib.ParametricResonance.LineOrbit
open Matrix Complex Filter Topology
open ForcedOrbit (matX jacX smDx d2J h2Mean x2Mean n2Mean fderivWC ofv)

/-! ### Jets of one-variable functions -/

/-- **The jet of `Q(a + sα)(c + sμ)(1 + sβ)⁻ⁿ`.** For `Q` with derivatives `Q₁`, `Q₂`
everywhere, the line function `s ↦ Q(a + sα)(c + sμ)(1 + sβ)⁻ⁿ` has a derivative `g(s)` near `0`
with `g(0) = Q₁(a)αc + Q(a)μ − nβQ(a)c` and
`g'(0) = Q₂(a)α²c + 2Q₁(a)αμ − 2nβ(Q₁(a)αc + Q(a)μ) + n(n + 1)β²Q(a)c`. -/
@[tmio T, powerlib_foundation]
theorem jet_line {Q Q₁ Q₂ : ℝ → ℝ} (hQ : ∀ x, HasDerivAt Q (Q₁ x) x)
    (hQ₁ : ∀ x, HasDerivAt Q₁ (Q₂ x) x) (a α c μ β : ℝ) (n : ℕ) :
    ∃ g : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => Q (a + s * α) * (c + s * μ) * ((1 + s * β)⁻¹) ^ n) (g s) s) ∧
      g 0 = Q₁ a * α * c + Q a * μ - n * β * (Q a * c) ∧
      HasDerivAt g (Q₂ a * α ^ 2 * c + 2 * (Q₁ a * α * μ) -
        2 * n * β * (Q₁ a * α * c + Q a * μ) + n * (n + 1) * β ^ 2 * (Q a * c)) 0 := by
  have hl : ∀ (b γ s : ℝ), HasDerivAt (fun s => b + s * γ) γ s := fun b γ s => by
    simpa using ((hasDerivAt_id s).mul_const γ).const_add b
  have hw : ∀ s, 1 + s * β ≠ 0 →
      HasDerivAt (fun s => (1 + s * β)⁻¹) (-(β * ((1 + s * β)⁻¹) ^ 2)) s := fun s hs => by
    convert (hl 1 β s).inv hs using 1
    field_simp
  have hwn : ∀ (k : ℕ) (s : ℝ), 1 + s * β ≠ 0 → HasDerivAt (fun s => ((1 + s * β)⁻¹) ^ k)
      (-(k * β * ((1 + s * β)⁻¹) ^ (k + 1))) s := fun k s hs => by
    convert (hw s hs).pow k using 1
    cases k with
    | zero => simp
    | succ k => simp only [Nat.cast_succ, Nat.add_sub_cancel]; ring
  have hc : ∀ᶠ s in 𝓝 (0 : ℝ), 1 + s * β ≠ 0 := by
    have : ContinuousAt (fun s : ℝ => 1 + s * β) 0 := by fun_prop
    exact this.eventually_ne (by simp)
  refine ⟨fun s => (Q₁ (a + s * α) * α * (c + s * μ) + Q (a + s * α) * μ) *
      ((1 + s * β)⁻¹) ^ n - n * β * (Q (a + s * α) * (c + s * μ)) * ((1 + s * β)⁻¹) ^ (n + 1),
    ?_, by simp, ?_⟩
  · filter_upwards [hc] with s hs
    refine ((((hQ _).comp s (hl a α s)).mul (hl c μ s)).mul (hwn n s hs)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply]
    ring
  · have h0 : (1 : ℝ) + 0 * β ≠ 0 := by simp
    have hA := ((((hQ₁ _).comp 0 (hl a α 0)).mul_const α).mul (hl c μ 0)).add
      (((hQ _).comp 0 (hl a α 0)).mul_const μ)
    have hB := ((hQ _).comp 0 (hl a α 0)).mul (hl c μ 0)
    refine ((hA.mul (hwn n 0 h0)).sub ((hB.const_mul (n * β)).mul
      (hwn (n + 1) 0 h0))).congr_deriv ?_
    simp only [zero_mul, add_zero, inv_one, one_pow, mul_one, Function.comp_apply, Pi.mul_apply,
      Pi.add_apply]
    push_cast
    ring

/-- **Jets of linear combinations.** If `f`, `h` have derivatives `g_f`, `g_h` near `0` with
the values `f₁`, `h₁` at `0` and derivatives `f₂`, `h₂` there, then `k f + l h + (c + s e)` has
the derivative `k g_f + l g_h + e` near `0`, with value `k f₁ + l h₁ + e` and derivative
`k f₂ + l h₂` at `0`. -/
@[tmio T, powerlib_foundation]
theorem jet_lin {f h : ℝ → ℝ} {f₁ f₂ h₁ h₂ : ℝ}
    (hf : ∃ g : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (g s) s) ∧ g 0 = f₁ ∧
      HasDerivAt g f₂ 0)
    (hh : ∃ g : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt h (g s) s) ∧ g 0 = h₁ ∧
      HasDerivAt g h₂ 0) (k l c e : ℝ) :
    ∃ g : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => k * f s + l * h s + (c + s * e)) (g s) s) ∧
      g 0 = k * f₁ + l * h₁ + e ∧ HasDerivAt g (k * f₂ + l * h₂) 0 := by
  obtain ⟨gf, hgf, hgf0, hgf₂⟩ := hf
  obtain ⟨gh, hgh, hgh0, hgh₂⟩ := hh
  refine ⟨fun s => k * gf s + l * gh s + e, ?_, by simp [hgf0, hgh0], ?_⟩
  · filter_upwards [hgf, hgh] with s h1 h2
    have he : HasDerivAt (fun s => c + s * e) e s := by
      simpa using ((hasDerivAt_id s).mul_const e).const_add c
    exact ((h1.const_mul k).add (h2.const_mul l)).add he
  · simpa using ((hgf₂.const_mul k).add (hgh₂.const_mul l)).add_const e

/-- **Jets are local:** a function equal to `f` near `0` has the jets of `f`. -/
@[tmio T, powerlib_foundation]
theorem jet_congr {f f' : ℝ → ℝ} {f₁ f₂ : ℝ}
    (hf : ∃ g : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (g s) s) ∧ g 0 = f₁ ∧
      HasDerivAt g f₂ 0) (he : ∀ᶠ s in 𝓝 (0 : ℝ), f' s = f s) :
    ∃ g : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f' (g s) s) ∧ g 0 = f₁ ∧
      HasDerivAt g f₂ 0 := by
  obtain ⟨g, hg, hg0, hg₂⟩ := hf
  refine ⟨g, ?_, hg0, hg₂⟩
  filter_upwards [hg, eventually_eventually_nhds.2 he] with s h1 h2
  exact h1.congr_of_eventuallyEq h2

/-! ### Derivatives along lines -/

section Line

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The derivative of `J` along the line `s ↦ q₀ + s u`. -/
@[tmio T, powerlib_foundation]
theorem hasDerivAt_line {J : E → G} {q0 : E} (hJ : DifferentiableAt ℝ J q0) (u : E) :
    HasDerivAt (fun s : ℝ => J (q0 + s • u)) (fderiv ℝ J q0 u) 0 := by
  have hl : HasDerivAt (fun s : ℝ => q0 + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add q0
  exact hJ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

/-- **A first derivative along a line**, read through a functional `Φ` (the real-valued case of
`PolynomialField.fderiv_line`). -/
@[tmio T, powerlib_foundation]
theorem fderiv_line {J : E → G} {q0 : E} (hJ : DifferentiableAt ℝ J q0) (Φ : G →L[ℝ] ℝ)
    {u : E} {g₁ : ℝ} (hg : HasDerivAt (fun t : ℝ => Φ (J (q0 + t • u))) g₁ 0) :
    Φ (fderiv ℝ J q0 u) = g₁ :=
  PolynomialField.fderiv_line hJ Φ u hg

/-- **A second derivative along a line.** For `J` `C²` at `q₀`, a functional `Φ` and the
line function `φ(t) = Φ(J(q₀ + t u))` with the derivative `g` near `0` and `g'(0) = g₂`:
`Φ(D²J(q₀)[u, u]) = g₂`. -/
@[tmio T, powerlib_foundation]
theorem fderiv2_line {J : E → G} {q0 : E} (hJ : ContDiffAt ℝ 2 J q0) (Φ : G →L[ℝ] ℝ) {u : E}
    {g : ℝ → ℝ} {g₂ : ℝ}
    (hg : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun t : ℝ => Φ (J (q0 + t • u))) (g s) s)
    (hg₂ : HasDerivAt g g₂ 0) : Φ (fderiv ℝ (fderiv ℝ J) q0 u u) = g₂ := by
  have hev : ∀ᶠ q in 𝓝 q0, DifferentiableAt ℝ J q :=
    (hJ.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num)
  have hl : Tendsto (fun s : ℝ => q0 + s • u) (𝓝 0) (𝓝 q0) := by
    have : Continuous (fun s : ℝ => q0 + s • u) := by fun_prop
    simpa using this.tendsto 0
  have hev' : g =ᶠ[𝓝 (0 : ℝ)] fun s => Φ (fderiv ℝ J (q0 + s • u) u) := by
    filter_upwards [hl.eventually hev, hg] with s hs hgs
    have hl' : HasDerivAt (fun t : ℝ => q0 + t • u) u s := by
      simpa using ((hasDerivAt_id s).smul_const u).const_add q0
    have h1 := (Φ.hasFDerivAt.comp _ hs.hasFDerivAt).comp_hasDerivAt s hl'
    exact hgs.unique h1
  have hd : DifferentiableAt ℝ (fderiv ℝ J) q0 :=
    (hJ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun s : ℝ => Φ (fderiv ℝ J (q0 + s • u) u))
      (Φ (fderiv ℝ (fderiv ℝ J) q0 u u)) 0 := by
    have h0 : HasDerivAt (fun s : ℝ => fderiv ℝ J (q0 + s • u) u)
        (fderiv ℝ (fderiv ℝ J) q0 u u) 0 := by
      convert (hasDerivAt_line hd u).clm_apply (hasDerivAt_const (0 : ℝ) u) using 1
      simp
    exact Φ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0
  exact (h2.congr_of_eventuallyEq hev').unique hg₂

end Line

section Field

variable {X U : Type*} [Fintype X] [DecidableEq X] [Fintype U]
  {F : (X → ℝ) × (U → ℝ) → X → ℝ}

/-- `matX F q i j = (∂ₓF(q) e_j)_i`. -/
@[tmio T, powerlib_foundation]
theorem matX_apply_eq (q : (X → ℝ) × (U → ℝ)) (i j : X) :
    matX F q i j = fderiv ℝ F q ((Pi.single j 1, 0) : (X → ℝ) × (U → ℝ)) i := by
  simp [matX, LinearMap.toMatrix'_apply, jacX]

/-- **An entry of `∂ₓF(q)` along a coordinate line.** -/
@[tmio T, powerlib_foundation]
theorem matX_line {q : (X → ℝ) × (U → ℝ)} (hF : DifferentiableAt ℝ F q) {i j : X} {d : ℝ}
    (h : HasDerivAt (fun t : ℝ => F (q + t • ((Pi.single j 1, 0) : (X → ℝ) × (U → ℝ))) i) d 0) :
    matX F q i j = d := by
  rw [matX_apply_eq]
  exact fderiv_line hF (ContinuousLinearMap.proj i) h

/-- The functional `M ↦ (M e_j)_i` on linear maps of `ℝ^X`. -/
def entryCLM (i j : X) : ((X → ℝ) →L[ℝ] (X → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ (X → ℝ) (Pi.single j 1))

/-- `matX F q i j = entryCLM i j (jacX F q)`. -/
@[tmio T, powerlib_foundation]
theorem matX_entry (q : (X → ℝ) × (U → ℝ)) (i j : X) :
    matX F q i j = entryCLM i j (jacX F q) := by
  simp [matX, LinearMap.toMatrix'_apply, entryCLM]

omit [DecidableEq X] in
/-- `∂ₓF` is differentiable at `q₀` when `F` is `C²` there. -/
@[tmio T, powerlib_foundation]
theorem differentiableAt_jacX {q0 : (X → ℝ) × (U → ℝ)} (hF : ContDiffAt ℝ 2 F q0) :
    DifferentiableAt ℝ (jacX F) q0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) q0 :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact hd.clm_comp (differentiableAt_const _)

/-- **`D(∂ₓF)(q₀)[(y, 0)]` along a line**: entry by entry, the derivative at `0` of
`s ↦ ∂ₓF(q₀ + s(y, 0))`. -/
@[tmio T, powerlib_foundation]
theorem smDx_line {q0 : (X → ℝ) × (U → ℝ)} (hF : ContDiffAt ℝ 2 F q0) (y : X → ℝ)
    {D : Matrix X X ℝ}
    (hD : ∀ i j, HasDerivAt (fun t : ℝ => matX F (q0 + t • ((y, 0) : (X → ℝ) × (U → ℝ))) i j)
      (D i j) 0) :
    smDx F q0 y = D := by
  ext i j
  have h := hD i j
  simp only [matX_entry] at h
  have e := fderiv_line (differentiableAt_jacX hF) (entryCLM i j) h
  rw [← e]
  show LinearMap.toMatrix' ((fderiv ℝ (jacX F) q0 (y, 0) : (X → ℝ) →L[ℝ] (X → ℝ)) :
    (X → ℝ) →ₗ[ℝ] (X → ℝ)) i j = _
  simp [LinearMap.toMatrix'_apply, entryCLM]

/-- **`D²(∂ₓF)(q₀)[u, u]` along a line**: entry by entry, the second derivative at `0` of
`s ↦ ∂ₓF(q₀ + s u)`, for `F` `C³` at `q₀`. -/
@[tmio T, powerlib_foundation]
theorem d2J_line {q0 : (X → ℝ) × (U → ℝ)} (hF : ContDiffAt ℝ 3 F q0) (u : (X → ℝ) × (U → ℝ))
    {D : Matrix X X ℝ}
    (hD : ∀ i j, ∃ g : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun t : ℝ => matX F (q0 + t • u) i j) (g s) s) ∧ HasDerivAt g (D i j) 0) :
    d2J F q0 u u = D := by
  have hJ : ContDiffAt ℝ 2 (jacX F) q0 :=
    (hF.fderiv_right (m := 2) (by norm_num)).clm_comp contDiffAt_const
  ext i j
  obtain ⟨g, hg, hg₂⟩ := hD i j
  simp only [matX_entry] at hg
  have e := fderiv2_line hJ (entryCLM i j) hg hg₂
  rw [← e]
  show LinearMap.toMatrix' ((fderiv ℝ (fderiv ℝ (jacX F)) q0 u u : (X → ℝ) →L[ℝ] (X → ℝ)) :
    (X → ℝ) →ₗ[ℝ] (X → ℝ)) i j = _
  simp [LinearMap.toMatrix'_apply, entryCLM]

omit [DecidableEq X] in
/-- **`D²F(q₀)[u, u]` along a line**: component by component, the second derivative at `0` of
`s ↦ F(q₀ + s u)`. -/
@[tmio T, powerlib_foundation]
theorem fderiv2F_line {q0 : (X → ℝ) × (U → ℝ)} (hF : ContDiffAt ℝ 2 F q0)
    (u : (X → ℝ) × (U → ℝ)) {h : X → ℝ}
    (hD : ∀ i, ∃ g : ℝ → ℝ, (∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun t : ℝ => F (q0 + t • u) i) (g s) s) ∧ HasDerivAt g (h i) 0) :
    fderiv ℝ (fderiv ℝ F) q0 u u = h := by
  funext i
  obtain ⟨g, hg, hg₂⟩ := hD i
  exact fderiv2_line hF (ContinuousLinearMap.proj i) hg hg₂

/-- **`x̄₂ = −A₀⁻¹ h̄₂`** is the solution `ξ` of `A₀ ξ = −h̄₂`. -/
@[tmio T, powerlib_foundation]
theorem x2Mean_eq {q0 : (X → ℝ) × (U → ℝ)} {z : X → ℂ} {w : U → ℂ} {ξ : X → ℝ}
    (hM : IsUnit (matX F q0).det) (h : matX F q0 *ᵥ ξ = -h2Mean F q0 z w) :
    x2Mean F q0 z w = ξ := by
  have e : h2Mean F q0 z w = -(matX F q0 *ᵥ ξ) := by rw [h, neg_neg]
  rw [x2Mean, e, mulVec_neg, neg_neg, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]

end Field

section Input

variable {X : Type*} [Fintype X] [DecidableEq X] {F : (X → ℝ) × (Fin 1 → ℝ) → X → ℝ}

omit [DecidableEq X] in
/-- **The drive vector of a scalar input along the input line:** if `s ↦ F(q₀ + s(0, 1))` has the
derivative `b` at `0`, then `∂_wF(q₀) ŵ = ŵ b`. -/
@[tmio T, powerlib_foundation]
theorem fderivWC_line {q0 : (X → ℝ) × (Fin 1 → ℝ)} (hF : DifferentiableAt ℝ F q0) {b : X → ℝ}
    (hb : HasDerivAt (fun t : ℝ => F (q0 + t • ((0, Pi.single 0 1) : (X → ℝ) × (Fin 1 → ℝ)))) b 0)
    (w : Fin 1 → ℂ) : fderivWC F q0 w = w 0 • ofv b := by
  have e : fderiv ℝ F q0 ((0, Pi.single 0 1) : (X → ℝ) × (Fin 1 → ℝ)) = b :=
    (hasDerivAt_line hF _).unique hb
  have hw : ∀ a : Fin 1 → ℝ, ((0 : X → ℝ), a) = a 0 • ((0, Pi.single 0 1) :
      (X → ℝ) × (Fin 1 → ℝ)) := fun a => by
    ext k
    · simp
    · fin_cases k; simp
  funext i
  simp only [fderivWC, ForcedOrbit.linCV, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]
  rw [hw (fun j => (w j).re), hw (fun j => (w j).im), map_smul, map_smul, e]
  apply Complex.ext <;> simp [ofv]

end Input

/-! ### The orbit term as a Rayleigh quotient -/

/-- **The modal entry of a simple mode from any pair of eigenvectors.** With modal coordinates
`L R = 1`, `R L = 1`, `L A R = diag λ` and `λ_k ≠ λ_m` for `k ≠ m`, any right eigenvector `r` and
left eigenvector `l` of `A` at `λ_m` satisfy `(L M R)_mm (l ⬝ r) = l ⬝ (M r)` for every `M`, and
`l ⬝ r ≠ 0` when `l, r ≠ 0`. -/
@[tmio T, powerlib_foundation]
theorem modal_quotient {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    {L : Matrix ι X ℂ} {R : Matrix X ι ℂ} {A : Matrix X X ℂ} {lam : ι → ℂ} (hLR : L * R = 1)
    (hRL : R * L = 1)
    (hΛ : L * A * R = diagonal lam) {m : ι} (hs : ∀ k, k ≠ m → lam k ≠ lam m) {l r : X → ℂ}
    (hr : A *ᵥ r = lam m • r) (hl : l ᵥ* A = lam m • l) (M : Matrix X X ℂ) :
    (L * M * R) m m * (l ⬝ᵥ r) = l ⬝ᵥ (M *ᵥ r) ∧ (l ≠ 0 → r ≠ 0 → l ⬝ᵥ r ≠ 0) := by
  -- `L r` and `l R` are supported on `m`
  have hc : ∀ k, k ≠ m → (L *ᵥ r) k = 0 := by
    intro k hk
    have h1 : (L * A * R) *ᵥ (L *ᵥ r) = lam m • (L *ᵥ r) := by
      rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hRL, Matrix.mul_one,
        ← mulVec_mulVec, hr, mulVec_smul]
    rw [hΛ] at h1
    have h2 := congrFun h1 k
    rw [mulVec_diagonal] at h2
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : (lam k - lam m) * (L *ᵥ r) k = 0 := by linear_combination h2
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (hs k hk))
  have hd : ∀ k, k ≠ m → (l ᵥ* R) k = 0 := by
    intro k hk
    have h1 : (l ᵥ* R) ᵥ* (L * A * R) = lam m • (l ᵥ* R) := by
      rw [vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRL, Matrix.one_mul,
        ← vecMul_vecMul, hl, smul_vecMul]
    rw [hΛ] at h1
    have h2 := congrFun h1 k
    rw [vecMul_diagonal] at h2
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : (lam k - lam m) * (l ᵥ* R) k = 0 := by linear_combination h2
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (hs k hk))
  have hrR : r = (L *ᵥ r) m • fun k => R k m := by
    have e : r = R *ᵥ (L *ᵥ r) := by rw [mulVec_mulVec, hRL, one_mulVec]
    conv_lhs => rw [e]
    have hc' := hc
    generalize L *ᵥ r = v at hc' ⊢
    funext k
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single m (fun b _ hb => by rw [hc' b hb, mul_zero]) (by simp)]
    ring
  have hlL : l = (l ᵥ* R) m • fun k => L m k := by
    have e : l = (l ᵥ* R) ᵥ* L := by rw [vecMul_vecMul, hRL, vecMul_one]
    conv_lhs => rw [e]
    have hd' := hd
    generalize l ᵥ* R = v at hd' ⊢
    funext k
    simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single m (fun b _ hb => by rw [hd' b hb, zero_mul]) (by simp)]
  have hLRm : (fun k => L m k) ⬝ᵥ (fun k => R k m) = 1 := by
    have h := congrFun (congrFun hLR m) m
    simpa [Matrix.mul_apply, dotProduct] using h
  obtain ⟨a, ha⟩ : ∃ a, a = (l ᵥ* R) m := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (L *ᵥ r) m := ⟨_, rfl⟩
  rw [← ha] at hlL
  rw [← hb] at hrR
  have hlr : l ⬝ᵥ r = a * b := by
    rw [hlL, hrR, smul_dotProduct, dotProduct_smul, hLRm]
    simp
  refine ⟨?_, fun hl0 hr0 => ?_⟩
  · have hM : (fun k => L m k) ⬝ᵥ (M *ᵥ fun k => R k m) = (L * M * R) m m := by
      simp [Matrix.mul_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [hlr, hlL, hrR, mulVec_smul, smul_dotProduct, dotProduct_smul, hM]
    simp only [smul_eq_mul]
    ring
  · rw [hlr]
    refine mul_ne_zero (fun h0 => hl0 ?_) (fun h0 => hr0 ?_)
    · rw [hlL, h0, zero_smul]
    · rw [hrR, h0, zero_smul]

end powerlib.ParametricResonance.LineOrbit
