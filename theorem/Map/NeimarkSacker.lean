import theorem.Periodic.CriticalMultiplier
import theorem.Map.AlgebraicRate

/-! # A pair of critical multipliers `e^{±iθ}`: the first Lyapunov coefficient decides

At a fixed point of a planar map whose multipliers are a complex pair `μ, μ̄` on the unit circle
(`|μ| = 1`, the Neimark–Sacker case), the linearization is a rotation and decides nothing. In the
complex coordinate `z = x₀ + i x₁` (`cplx`) let
`F(z) = μ z + g₂₀ z² + g₁₁ z z̄ + g₀₂ z̄² + g₃₀ z³ + g₂₁ z² z̄ + g₁₂ z z̄² + g₀₃ z̄³ + O(|z|⁴)`
(`nsJet`). If there is no strong resonance, `μᵏ ≠ 1` for `k = 1, 2, 3, 4`, a near-identity change
`w = z − ψ₂(z) − ψ₃(z)` removes every quadratic and every nonresonant cubic term, leaving the
normal form `w ↦ μ w + c₁ w² w̄ + O(|w|⁴)` with

  `c₁ = g₂₁ + (μ̄ − 2) g₂₀ g₁₁/(μ − 1) + μ |g₁₁|²/(μ − 1) + 2 μ̄ |g₀₂|²/(μ − μ̄²)` (`nsCoeff`),

and `|w|²` changes per step by `2 ℓ₁ |w|⁴ + O(|w|⁵)`, `ℓ₁ = Re(μ̄ c₁)` (the first Lyapunov
coefficient). So `ℓ₁ < 0` gives local asymptotic stability (a squared Lyapunov function with slow
decrease, `localAsymptoticStable_of_lyapunov_pow` at `p = 2`) and `ℓ₁ > 0` instability
(`neimarkSacker_planar`). In Kuznetsov's normalization `F(z) = μ z + Σ g'_{jk} zʲ z̄ᵏ/(j! k!)`
(`g'₂₀ = 2g₂₀`, `g'₁₁ = g₁₁`, `g'₀₂ = 2g₀₂`, `g'₂₁ = 2g₂₁`) this `c₁` is his
`g'₂₀ g'₁₁ (μ̄ − 3 + 2μ)/(2(μ² − μ)(μ̄ − 1)) + |g'₁₁|²/(1 − μ̄) + |g'₀₂|²/(2(μ² − μ̄)) + g'₂₁/2`.

* The resonances: `k = 1, 2` are the multipliers `±1` (the fold and the flip, a real double
  multiplier); `k = 3` keeps the term `z̄²`, `k = 4` keeps `z̄³`, which compete with `c₁` (the
  strong resonances `1:3`, `1:4`); all four are excluded here, as the homological equations of
  `z², z z̄, z̄², z³, z z̄², z̄³` need `μᵃ μ̄ᵇ ≠ μ` (`exists_nf`). The strong resonances are
  decided in `theorem/Map/StrongResonance.lean` (`Map.resonance13_unstable`,
  `Map.resonance13_cubic`, `Map.resonance14`, `Map.resonance14_unstable_of_pos`).
* **The multipliers decide nothing**: the maps `z ↦ μ z (1 + c |z|²)` all have the derivative
  `z ↦ μ z` (`rotCLM`), and are asymptotically stable for `c = −1`, unstable for `c = 1`, stable
  but not attracting for `c = 0` (`ns_multipliers_do_not_decide`; realized by cycles of fields
  on `ℝ⁴` in `theorem/Periodic/NeimarkSackerCycles.lean`).
* **`c₁ = 0` decides nothing**: `z ↦ μ z (1 ∓ |z|⁴)` have the same third-order jet `μ z`
  (`c₁ = 0`) and opposite verdicts (`ns_coeff_zero_undecided`); the next orders decide
  (`theorem/Map/NeimarkSackerHigher.lean`), only a flat radial jet leaves it open
  (`NeimarkSackerHigher.flat_ns_undecided`).

Scope.
* Maps `F : ℝ² → ℝ²`, `ℝ² = EuclideanSpace ℝ (Fin 2)`, read in the complex coordinate `cplx`
  (an isometry, `norm_cplx`), with the expansion as an explicit hypothesis
  `‖cplx (F x) − nsJet μ g (cplx x)‖ ≤ K ‖x‖⁴` on `‖x‖ ≤ ρ`; the map semantics of
  `theorem/Map/Defs.lean`. Only the verdicts are proved here: the algebraic rate
  `k |z_k|² → 1/(2|ℓ₁|)` and the failure of exponential stability for `ℓ₁ < 0` are
  `theorem/Map/NeimarkSackerRate.lean` and `NeimarkSackerFirstCoeff.ns_rate_nsCoeff` (the first
  coefficient of every normal form is `nsCoeff μ g`, `theorem/Map/NeimarkSackerFirstCoeff.lean`).
  No invariant circle (the Neimark–Sacker bifurcation under a parameter is not treated).
* The reduction of a fixed point of a map on `ℝⁿ` (a Poincaré map) with a critical pair and a
  stable complement to this planar map is `theorem/Periodic/NeimarkSackerReduction.lean`.
* Generic; nothing here describes a physical system (foundation).

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §4.6–4.7 (the
Neimark–Sacker normal form `w ↦ μ w + c₁ w² w̄ + O(|w|⁴)`, the closed form of `c₁` in the Taylor
coefficients, the nondegeneracy condition `Re(e^{−iθ} c₁) ≠ 0`, the strong resonances
`e^{ikθ} = 1`, `k = 1, …, 4`); Iooss, *Bifurcation of Maps and Applications* (1979); the open
item of `theorem/Periodic/AndronovWittCritical.lean` (Scope: "a pair of complex critical
multipliers [is] not treated").

Results.
* Complex coordinate: `cplx`, `norm_cplx`, `cplx_add`, `cplx_sub`, `ofCplx`, `cplx_ofCplx`,
  `norm_ofCplx`.
* Small complex functions: `isBigO_conj` (`ā = O(g)`), `isBigO_mul_sub_mul`,
  `isBigO_mul_mul_sub_mul_mul` (products of factors `O(g)` differing by `O(g')`),
  `isBigO_monomial_conj` (`C uᵃ ūᵇ = O(g^{a+b})`).
* The normal form: `nsJet` (the Taylor polynomial), `nsCoeff` (`c₁`); the near-identity change
  `nfChange = id − nfQuad − nfCubic` and the polarization `nfPol` of `nfQuad`, with
  `isBigO_nfChange_sub_self` (`Φ(u) − u = O(g²)`) and `isBigO_nfChange_sub` (`Φ` is Lipschitz
  near `0`); `nf_identity`, `nf_residual` (the residual of the normal form
  `w ↦ μ w + c₁ w² w̄ + d w̄³` is `O(|u|⁴)` under the homological equations, `d` the resonant `ū³`
  coefficient) (all also used by `theorem/Map/StrongResonance.lean`).
* `localAsymptoticStable_of_lyapunov_pow`: a Lyapunov function `V ≍ ‖y‖²` with
  `V(F y) ≤ V(y) − c V(y)^p` (`p ≥ 1`) gives local asymptotic stability.
* `isBigO_pow_of_isBigO_one`, `isBigO_nsJet_sub` (`J(u) − μ u = O(g²)`), `exists_re_mul_pow_pos`
  (points with `Re(β Uᵏ) > 0` arbitrarily close to `0`), `le_sub_of_sq_le_sub_pow` (the
  square-root step `b² ≤ a² − κ a^{k+2} ⇒ b ≤ a − (κ/2) a^{k+1}`): the tools of the cubic normal
  form.
* `resonant_planar`: a planar map in the cubic normal form `w ↦ μ w + c w² w̄ + d w̄³ + O(|w|⁴)`
  (`d = 0`, or `μ⁴ = 1`): `|d| < |c|` with `Re(μ̄ c) < 0` ⇒ locally asymptotically stable,
  with the two-sided algebraic rate `‖Fᵏ y‖² ≍ ‖y‖²/(1 + k‖y‖²)` (the square root `V` of the
  quartic form obeys `V − D V² ≤ V ∘ F ≤ V − c V²`, compared with `t ↦ t − c t²` by
  `AlgebraicRate.norm_rate_of_lyapunov_pow`),
  `|d| < |c|` with `Re(μ̄ c) > 0` ⇒ unstable, `|c| < |d|` ⇒ unstable (also used at the strong
  resonance `1:4` by `theorem/Map/StrongResonance.lean`).
* **`neimarkSacker_planar`**: `Re(μ̄ c₁) < 0` ⇒ locally asymptotically stable; `> 0` ⇒ unstable
  (`resonant_planar` at `d = 0`).
* Counterexamples: `rotCLM`, `rotCLM_apply`, `nsExample`, `nsZeroExample`, `norm_nsExample`,
  `hasFDerivAt_nsExample`, **`ns_multipliers_do_not_decide`**, **`ns_coeff_zero_undecided`**.

Corrections.
None: an extension (the complex pair of critical multipliers, which
`theorem/Periodic/AndronovWittCritical.lean` left open).

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

namespace powerlib.Map

open Filter Topology Asymptotics ComplexConjugate

/-! ## Products of small complex functions -/

section Small

variable {Z : Type*} {l : Filter Z}

/-- The complex conjugate of a small function is as small. -/
@[tmio T, powerlib_foundation] theorem isBigO_conj {a : Z → ℂ} {g : Z → ℝ}
    (h : a =O[l] g) : (fun z => conj (a z)) =O[l] g :=
  (IsBigO.of_bound 1 (Eventually.of_forall fun z => by rw [Complex.norm_conj, one_mul])).trans h

/-- `a₁a₂a₃ − b₁b₂b₃ = O(g' g²)` when the factors are `O(g)` and differ by `O(g')`. -/
@[tmio T, powerlib_foundation] theorem isBigO_mul_mul_sub_mul_mul
    {a₁ a₂ a₃ b₁ b₂ b₃ : Z → ℂ} {g g' : Z → ℝ}
    (ha₂ : a₂ =O[l] g) (ha₃ : a₃ =O[l] g) (hb₁ : b₁ =O[l] g) (hb₂ : b₂ =O[l] g)
    (h₁ : (fun z => a₁ z - b₁ z) =O[l] g') (h₂ : (fun z => a₂ z - b₂ z) =O[l] g')
    (h₃ : (fun z => a₃ z - b₃ z) =O[l] g') :
    (fun z => a₁ z * a₂ z * a₃ z - b₁ z * b₂ z * b₃ z) =O[l] fun z => g' z * g z * g z := by
  have e1 := (h₁.mul ha₂).mul ha₃
  have e2 : (fun z => b₁ z * (a₂ z - b₂ z) * a₃ z) =O[l] fun z => g' z * g z * g z :=
    ((hb₁.mul h₂).mul ha₃).congr_right fun z => by ring
  have e3 : (fun z => b₁ z * b₂ z * (a₃ z - b₃ z)) =O[l] fun z => g' z * g z * g z :=
    ((hb₁.mul hb₂).mul h₃).congr_right fun z => by ring
  refine ((e1.add e2).add e3).congr_left fun z => ?_
  ring

/-- `a₁a₂ − b₁b₂ = O(g' g)` when the factors are `O(g)` and differ by `O(g')`. -/
@[tmio T, powerlib_foundation] theorem isBigO_mul_sub_mul {a₁ a₂ b₁ b₂ : Z → ℂ}
    {g g' : Z → ℝ} (ha₂ : a₂ =O[l] g) (hb₁ : b₁ =O[l] g)
    (h₁ : (fun z => a₁ z - b₁ z) =O[l] g') (h₂ : (fun z => a₂ z - b₂ z) =O[l] g') :
    (fun z => a₁ z * a₂ z - b₁ z * b₂ z) =O[l] fun z => g' z * g z := by
  have e1 := h₁.mul ha₂
  have e2 : (fun z => b₁ z * (a₂ z - b₂ z)) =O[l] fun z => g' z * g z :=
    (hb₁.mul h₂).congr_right fun z => by ring
  refine (e1.add e2).congr_left fun z => ?_
  ring

end Small

/-! ## The normal form of a planar map at a pair `μ, μ̄` of multipliers -/

section Normal

/-- The quadratic and cubic Taylor polynomial of a planar map in the complex coordinate:
`μ z + g₂₀ z² + g₁₁ z z̄ + g₀₂ z̄² + g₃₀ z³ + g₂₁ z² z̄ + g₁₂ z z̄² + g₀₃ z̄³`. -/
def nsJet (μ : ℂ) (g : ℕ → ℕ → ℂ) (z : ℂ) : ℂ :=
  μ * z + g 2 0 * z ^ 2 + g 1 1 * z * conj z + g 0 2 * conj z ^ 2 + g 3 0 * z ^ 3 +
    g 2 1 * z ^ 2 * conj z + g 1 2 * z * conj z ^ 2 + g 0 3 * conj z ^ 3

/-- **The coefficient `c₁` of the Neimark–Sacker normal form** `w ↦ μ w + c₁ w² w̄ + O(|w|⁴)`
of the planar map with the Taylor polynomial `nsJet μ g`:
`c₁ = g₂₁ + (μ̄ − 2) g₂₀ g₁₁/(μ − 1) + μ |g₁₁|²/(μ − 1) + 2 μ̄ |g₀₂|²/(μ − μ̄²)`. -/
def nsCoeff (μ : ℂ) (g : ℕ → ℕ → ℂ) : ℂ :=
  g 2 1 + (conj μ - 2) * g 2 0 * g 1 1 / (μ - 1) + μ * (g 1 1 * conj (g 1 1)) / (μ - 1) +
    2 * conj μ * (g 0 2 * conj (g 0 2)) / (μ - conj μ ^ 2)

/-- The quadratic part `ψ₂` of the near-identity change of coordinates. -/
def nfQuad (h : ℕ → ℕ → ℂ) (u : ℂ) : ℂ :=
  h 2 0 * u ^ 2 + h 1 1 * u * conj u + h 0 2 * conj u ^ 2

/-- The cubic part `ψ₃` of the near-identity change of coordinates (no resonant `u² ū`). -/
def nfCubic (h : ℕ → ℕ → ℂ) (u : ℂ) : ℂ :=
  h 3 0 * u ^ 3 + h 1 2 * u * conj u ^ 2 + h 0 3 * conj u ^ 3

/-- The near-identity change of coordinates `Φ(u) = u − ψ₂(u) − ψ₃(u)`. -/
def nfChange (h : ℕ → ℕ → ℂ) (u : ℂ) : ℂ := u - nfQuad h u - nfCubic h u

/-- The polarization of `ψ₂`: `ψ₂(a + d) = ψ₂(a) + nfPol a d + ψ₂(d)`. -/
def nfPol (h : ℕ → ℕ → ℂ) (a d : ℂ) : ℂ :=
  2 * h 2 0 * a * d + h 1 1 * (a * conj d + conj a * d) + 2 * h 0 2 * conj a * conj d

/-- The coefficients of the near-identity change solving the homological equations. -/
private def nfCoeffs (μ : ℂ) (g : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ
  | 2, 0 => g 2 0 / (μ ^ 2 - μ)
  | 1, 1 => g 1 1 / (μ * conj μ - μ)
  | 0, 2 => g 0 2 / (conj μ ^ 2 - μ)
  | 3, 0 => (g 3 0 - 2 * μ * (g 2 0 / (μ ^ 2 - μ)) * g 2 0 -
      μ * (g 1 1 / (μ * conj μ - μ)) * conj (g 0 2)) / (μ ^ 3 - μ)
  | 1, 2 => (g 1 2 - 2 * μ * (g 2 0 / (μ ^ 2 - μ)) * g 0 2 -
      μ * (g 1 1 / (μ * conj μ - μ)) * conj (g 2 0) -
      conj μ * (g 1 1 / (μ * conj μ - μ)) * g 1 1 -
      2 * conj μ * (g 0 2 / (conj μ ^ 2 - μ)) * conj (g 1 1)) / (μ * conj μ ^ 2 - μ)
  | 0, 3 => (g 0 3 - conj μ * (g 1 1 / (μ * conj μ - μ)) * g 0 2 -
      2 * conj μ * (g 0 2 / (conj μ ^ 2 - μ)) * conj (g 2 0)) / (conj μ ^ 3 - μ)
  | _, _ => 0

/-- **The homological equations are solvable off the strong resonances.** For `|μ| = 1` and
`μᵏ ≠ 1` (`k = 1, …, 4`) there are coefficients `h` of a change `Φ = id − ψ₂ − ψ₃` solving the
homological equations of the monomials `u², u ū, ū², u³, u ū², ū³`, and the resonant coefficient
of `u² ū` is `nsCoeff μ g`. -/
@[tmio T, powerlib_foundation] private theorem exists_nf (μ : ℂ) (g : ℕ → ℕ → ℂ)
    (hμ : μ * conj μ = 1) (h2 : μ ^ 2 ≠ 1) (h3 : μ ^ 3 ≠ 1) (h4 : μ ^ 4 ≠ 1) :
    ∃ h : ℕ → ℕ → ℂ, h 2 0 * (μ ^ 2 - μ) = g 2 0 ∧ h 1 1 * (μ * conj μ - μ) = g 1 1 ∧
      h 0 2 * (conj μ ^ 2 - μ) = g 0 2 ∧
      h 3 0 * (μ ^ 3 - μ) = g 3 0 - 2 * μ * h 2 0 * g 2 0 - μ * h 1 1 * conj (g 0 2) ∧
      h 1 2 * (μ * conj μ ^ 2 - μ) = g 1 2 - 2 * μ * h 2 0 * g 0 2 - μ * h 1 1 * conj (g 2 0) -
        conj μ * h 1 1 * g 1 1 - 2 * conj μ * h 0 2 * conj (g 1 1) ∧
      h 0 3 * (conj μ ^ 3 - μ) = g 0 3 - conj μ * h 1 1 * g 0 2 -
        2 * conj μ * h 0 2 * conj (g 2 0) ∧
      g 2 1 - 2 * μ * h 2 0 * g 1 1 - μ * h 1 1 * conj (g 1 1) - conj μ * h 1 1 * g 2 0 -
        2 * conj μ * h 0 2 * conj (g 0 2) = nsCoeff μ g := by
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hμ1 : μ - 1 ≠ 0 := fun h => h2 (by rw [sub_eq_zero.mp h, one_pow])
  have hμb0 : conj μ ≠ 0 := by rintro h; rw [h, mul_zero] at hμ; exact zero_ne_one hμ
  have d20 : μ ^ 2 - μ ≠ 0 := by
    rw [show μ ^ 2 - μ = μ * (μ - 1) by ring]; exact mul_ne_zero hμ0 hμ1
  have d11 : μ * conj μ - μ ≠ 0 := by
    rw [hμ, show (1 : ℂ) - μ = -(μ - 1) by ring]; exact neg_ne_zero.mpr hμ1
  have d02 : conj μ ^ 2 - μ ≠ 0 := by
    intro h
    have : μ ^ 2 * (conj μ ^ 2 - μ) = 1 - μ ^ 3 := by
      linear_combination (μ * conj μ + 1) * hμ
    rw [h, mul_zero] at this
    exact h3 (by linear_combination this)
  have d30 : μ ^ 3 - μ ≠ 0 := by
    rw [show μ ^ 3 - μ = μ * (μ ^ 2 - 1) by ring]
    exact mul_ne_zero hμ0 (sub_ne_zero.mpr h2)
  have d12 : μ * conj μ ^ 2 - μ ≠ 0 := by
    intro h
    have : μ ^ 2 * (μ * conj μ ^ 2 - μ) = μ * (1 - μ ^ 2) := by
      linear_combination (μ ^ 2 * conj μ + μ) * hμ
    rw [h, mul_zero] at this
    rcases mul_eq_zero.mp this.symm with h' | h'
    · exact hμ0 h'
    · exact h2 (by linear_combination -h')
  have d03 : conj μ ^ 3 - μ ≠ 0 := by
    intro h
    have : μ ^ 3 * (conj μ ^ 3 - μ) = 1 - μ ^ 4 := by
      linear_combination (μ ^ 2 * conj μ ^ 2 + μ * conj μ + 1) * hμ
    rw [h, mul_zero] at this
    exact h4 (by linear_combination this)
  have dd : μ - conj μ ^ 2 ≠ 0 := fun h => d02 (by linear_combination -h)
  have hb1 : conj μ - 1 ≠ 0 := fun h => d11 (by
    rw [show μ * conj μ - μ = μ * (conj μ - 1) by ring, h, mul_zero])
  have hb2 : conj μ ^ 2 - 1 ≠ 0 := fun h => d12 (by
    rw [show μ * conj μ ^ 2 - μ = μ * (conj μ ^ 2 - 1) by ring, h, mul_zero])
  refine ⟨nfCoeffs μ g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [nfCoeffs]; field_simp
  · simp only [nfCoeffs]; field_simp
  · simp only [nfCoeffs]; field_simp
  · simp only [nfCoeffs]; field_simp
  · simp only [nfCoeffs]; field_simp
  · simp only [nfCoeffs]; field_simp
  · simp only [nsCoeff, nfCoeffs]
    have e11 : μ * conj μ - μ = -(μ - 1) := by rw [hμ]; ring
    rw [e11]
    field_simp
    linear_combination (0 : ℂ) * hμ

/-- **The key identity.** If `h` solves the homological equations, the equation of `ū³` with a
residual `d` (`h₀₃ (μ̄³ − μ) = R₀₃ − d`; `d = 0` off the strong resonance `1:4`), then
`Φ(J(u)) − (μ Φ(u) + c₁ Φ(u)² conj Φ(u) + d conj Φ(u)³)`, `J = nsJet μ g`, consists of terms of
order at least four only: `−nfPol(μ u, g₃(u)) − ψ₂(δ) − (ψ₃(μ u + δ) − ψ₃(μ u)) −
c₁ (Φ² Φ̄ − u² ū) − d (Φ̄³ − ū³)` with `δ = J(u) − μ u`. -/
@[tmio T, powerlib_foundation] theorem nf_identity {μ c d : ℂ} {g h : ℕ → ℕ → ℂ}
    (E20 : h 2 0 * (μ ^ 2 - μ) = g 2 0) (E11 : h 1 1 * (μ * conj μ - μ) = g 1 1)
    (E02 : h 0 2 * (conj μ ^ 2 - μ) = g 0 2)
    (E30 : h 3 0 * (μ ^ 3 - μ) = g 3 0 - 2 * μ * h 2 0 * g 2 0 - μ * h 1 1 * conj (g 0 2))
    (E12 : h 1 2 * (μ * conj μ ^ 2 - μ) = g 1 2 - 2 * μ * h 2 0 * g 0 2 -
      μ * h 1 1 * conj (g 2 0) - conj μ * h 1 1 * g 1 1 - 2 * conj μ * h 0 2 * conj (g 1 1))
    (E03 : h 0 3 * (conj μ ^ 3 - μ) = g 0 3 - conj μ * h 1 1 * g 0 2 -
      2 * conj μ * h 0 2 * conj (g 2 0) - d)
    (Ec : g 2 1 - 2 * μ * h 2 0 * g 1 1 - μ * h 1 1 * conj (g 1 1) - conj μ * h 1 1 * g 2 0 -
      2 * conj μ * h 0 2 * conj (g 0 2) = c) (u : ℂ) :
    nfChange h (nsJet μ g u) - (μ * nfChange h u + c * nfChange h u ^ 2 * conj (nfChange h u) +
        d * conj (nfChange h u) ^ 3) =
      -nfPol h (μ * u) (g 3 0 * u ^ 3 + g 2 1 * u ^ 2 * conj u + g 1 2 * u * conj u ^ 2 +
          g 0 3 * conj u ^ 3) -
        nfQuad h (nsJet μ g u - μ * u) -
        (nfCubic h (nsJet μ g u) - nfCubic h (μ * u)) -
        c * (nfChange h u ^ 2 * conj (nfChange h u) - u ^ 2 * conj u) -
        d * (conj (nfChange h u) ^ 3 - conj u ^ 3) := by
  simp only [nfChange, nfQuad, nfCubic, nfPol, nsJet, map_add, map_sub, map_mul, map_pow,
    Complex.conj_conj]
  linear_combination (-u ^ 2) * E20 + (-(u * conj u)) * E11 + (-conj u ^ 2) * E02 +
    (-u ^ 3) * E30 + (-(u * conj u ^ 2)) * E12 + (-conj u ^ 3) * E03 + (u ^ 2 * conj u) * Ec

/-- **The residual of the normal form is of order four.** Under the equations of `nf_identity`,
`Φ(J(u)) − (μ Φ(u) + c₁ Φ(u)² conj Φ(u) + d conj Φ(u)³) = O(|u|⁴)` near `0`. -/
@[tmio T, powerlib_foundation] theorem nf_residual {μ c d : ℂ} {g h : ℕ → ℕ → ℂ}
    (E20 : h 2 0 * (μ ^ 2 - μ) = g 2 0) (E11 : h 1 1 * (μ * conj μ - μ) = g 1 1)
    (E02 : h 0 2 * (conj μ ^ 2 - μ) = g 0 2)
    (E30 : h 3 0 * (μ ^ 3 - μ) = g 3 0 - 2 * μ * h 2 0 * g 2 0 - μ * h 1 1 * conj (g 0 2))
    (E12 : h 1 2 * (μ * conj μ ^ 2 - μ) = g 1 2 - 2 * μ * h 2 0 * g 0 2 -
      μ * h 1 1 * conj (g 2 0) - conj μ * h 1 1 * g 1 1 - 2 * conj μ * h 0 2 * conj (g 1 1))
    (E03 : h 0 3 * (conj μ ^ 3 - μ) = g 0 3 - conj μ * h 1 1 * g 0 2 -
      2 * conj μ * h 0 2 * conj (g 2 0) - d)
    (Ec : g 2 1 - 2 * μ * h 2 0 * g 1 1 - μ * h 1 1 * conj (g 1 1) - conj μ * h 1 1 * g 2 0 -
      2 * conj μ * h 0 2 * conj (g 0 2) = c) :
    (fun u : ℂ => nfChange h (nsJet μ g u) - (μ * nfChange h u +
      c * nfChange h u ^ 2 * conj (nfChange h u) + d * conj (nfChange h u) ^ 3)) =O[𝓝 0]
      fun u => ‖u‖ ^ 4 := by
  set N : ℂ → ℝ := fun u => ‖u‖ with hN
  have hN0 : Tendsto N (𝓝 0) (𝓝 0) := by simpa [hN] using (continuous_norm (E := ℂ)).tendsto 0
  have hu : (fun u : ℂ => u) =O[𝓝 0] N := (isBigO_refl (fun u : ℂ => u) _).norm_right
  have hū : (fun u : ℂ => conj u) =O[𝓝 0] N := isBigO_conj hu
  have hpow : ∀ i j : ℕ, i ≤ j → (fun u => N u ^ j) =O[𝓝 0] fun u => N u ^ i :=
    fun i j hij => Dynamics.isBigO_pow_of_tendsto hN0 hij
  -- monomials
  have hmono : ∀ (a b : ℕ) (C : ℂ), (fun u : ℂ => C * u ^ a * conj u ^ b) =O[𝓝 0]
      fun u => N u ^ (a + b) := fun a b C =>
    (((hu.pow a).const_mul_left C).mul (hū.pow b)).congr_right fun u => by ring
  have hg₂ : (fun u : ℂ => g 2 0 * u ^ 2 + g 1 1 * u * conj u + g 0 2 * conj u ^ 2) =O[𝓝 0]
      fun u => N u ^ 2 := by
    have h1 := hmono 2 0 (g 2 0)
    have h2 := hmono 1 1 (g 1 1)
    have h3 := hmono 0 2 (g 0 2)
    refine ((h1.add h2).add h3).congr_left fun u => ?_
    ring
  have hg₃ : (fun u : ℂ => g 3 0 * u ^ 3 + g 2 1 * u ^ 2 * conj u + g 1 2 * u * conj u ^ 2 +
      g 0 3 * conj u ^ 3) =O[𝓝 0] fun u => N u ^ 3 := by
    have h1 := hmono 3 0 (g 3 0)
    have h2 := hmono 2 1 (g 2 1)
    have h3 := hmono 1 2 (g 1 2)
    have h4 := hmono 0 3 (g 0 3)
    refine (((h1.add h2).add h3).add h4).congr_left fun u => ?_
    ring
  have hδ : (fun u : ℂ => nsJet μ g u - μ * u) =O[𝓝 0] fun u => N u ^ 2 :=
    (hg₂.add (hg₃.trans (hpow 2 3 (by norm_num)))).congr_left fun u => by
      simp only [nsJet]; ring
  have hJ : (fun u : ℂ => nsJet μ g u) =O[𝓝 0] N :=
    ((hu.const_mul_left μ).add (hδ.trans ((hpow 1 2 (by norm_num)).congr_right
      fun u => pow_one _))).congr_left fun u => by ring
  have hμu : (fun u : ℂ => μ * u) =O[𝓝 0] N := hu.const_mul_left μ
  -- the change of coordinates is the identity to first order
  have hψ : (fun u : ℂ => nfQuad h u + nfCubic h u) =O[𝓝 0] fun u => N u ^ 2 := by
    have h1 := hmono 2 0 (h 2 0)
    have h2 := hmono 1 1 (h 1 1)
    have h3 := hmono 0 2 (h 0 2)
    have h4 := (hmono 3 0 (h 3 0)).trans (hpow 2 3 (by norm_num))
    have h5 := (hmono 1 2 (h 1 2)).trans (hpow 2 3 (by norm_num))
    have h6 := (hmono 0 3 (h 0 3)).trans (hpow 2 3 (by norm_num))
    refine (((((h1.add h2).add h3).add h4).add h5).add h6).congr_left fun u => ?_
    simp only [nfQuad, nfCubic]; ring
  have hΦu : (fun u : ℂ => nfChange h u - u) =O[𝓝 0] fun u => N u ^ 2 :=
    hψ.neg_left.congr_left fun u => by simp only [nfChange]; ring
  have hΦ : (fun u : ℂ => nfChange h u) =O[𝓝 0] N :=
    (hu.add (hΦu.trans ((hpow 1 2 (by norm_num)).congr_right fun u => pow_one _))).congr_left
      fun u => by ring
  -- the four terms
  have t1 : (fun u : ℂ => nfPol h (μ * u) (g 3 0 * u ^ 3 + g 2 1 * u ^ 2 * conj u +
      g 1 2 * u * conj u ^ 2 + g 0 3 * conj u ^ 3)) =O[𝓝 0] fun u => N u ^ 4 := by
    have a1 := ((hμu.mul hg₃).const_mul_left (2 * h 2 0))
    have a2 := ((hμu.mul (isBigO_conj hg₃)).add ((isBigO_conj hμu).mul hg₃)).const_mul_left
      (h 1 1)
    have a3 := (((isBigO_conj hμu).mul (isBigO_conj hg₃)).const_mul_left (2 * h 0 2))
    refine (((a1.add a2).add a3).congr_left fun u => ?_).congr_right fun u => ?_
    · simp only [nfPol]; ring
    · ring
  have t2 : (fun u : ℂ => nfQuad h (nsJet μ g u - μ * u)) =O[𝓝 0] fun u => N u ^ 4 := by
    have a1 := (hδ.mul hδ).const_mul_left (h 2 0)
    have a2 := (hδ.mul (isBigO_conj hδ)).const_mul_left (h 1 1)
    have a3 := ((isBigO_conj hδ).mul (isBigO_conj hδ)).const_mul_left (h 0 2)
    refine (((a1.add a2).add a3).congr_left fun u => ?_).congr_right fun u => ?_
    · simp only [nfQuad]; ring
    · ring
  have t3 : (fun u : ℂ => nfCubic h (nsJet μ g u) - nfCubic h (μ * u)) =O[𝓝 0]
      fun u => N u ^ 4 := by
    have hJb := isBigO_conj hJ
    have hμb := isBigO_conj hμu
    have hδb : (fun u : ℂ => conj (nsJet μ g u) - conj (μ * u)) =O[𝓝 0] fun u => N u ^ 2 :=
      (isBigO_conj hδ).congr_left fun u => by rw [map_sub]
    have a1 := (isBigO_mul_mul_sub_mul_mul hJ hJ hμu hμu hδ hδ hδ).const_mul_left (h 3 0)
    have a2 := (isBigO_mul_mul_sub_mul_mul hJb hJb hμu hμb hδ hδb hδb).const_mul_left (h 1 2)
    have a3 := (isBigO_mul_mul_sub_mul_mul hJb hJb hμb hμb hδb hδb hδb).const_mul_left (h 0 3)
    refine (((a1.add a2).add a3).congr_left fun u => ?_).congr_right fun u => ?_
    · simp only [nfCubic]; ring
    · ring
  have hΦub : (fun u : ℂ => conj (nfChange h u) - conj u) =O[𝓝 0] fun u => N u ^ 2 :=
    (isBigO_conj hΦu).congr_left fun u => by rw [map_sub]
  have t4 : (fun u : ℂ => nfChange h u ^ 2 * conj (nfChange h u) - u ^ 2 * conj u) =O[𝓝 0]
      fun u => N u ^ 4 := by
    refine ((isBigO_mul_mul_sub_mul_mul hΦ (isBigO_conj hΦ) hu hu hΦu hΦu hΦub).congr_left
      fun u => ?_).congr_right fun u => ?_
    · ring
    · ring
  have t5 : (fun u : ℂ => conj (nfChange h u) ^ 3 - conj u ^ 3) =O[𝓝 0] fun u => N u ^ 4 := by
    refine ((isBigO_mul_mul_sub_mul_mul (isBigO_conj hΦ) (isBigO_conj hΦ) (isBigO_conj hu)
      (isBigO_conj hu) hΦub hΦub hΦub).congr_left fun u => ?_).congr_right fun u => ?_
    · ring
    · ring
  refine (((((t1.neg_left.sub t2).sub t3).sub (t4.const_mul_left c)).sub
    (t5.const_mul_left d)).congr_left fun u => ?_)
  rw [nf_identity E20 E11 E02 E30 E12 E03 Ec u]

end Normal

/-! ## A Lyapunov function with slow decrease -/

section Lyapunov

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- **Slow decrease of a Lyapunov function at any power gives local asymptotic stability.** Let
`a ‖y‖² ≤ V(y) ≤ b ‖y‖²`, `‖F y‖ ≤ L ‖y‖` and `V(F y) ≤ V(y) − c V(y)^p` (`a, c > 0`, `p ≥ 1`) for
`‖y‖ < r`. Then `0` is locally asymptotically stable for `F`: the orbit stays where `V` is small,
and the decreasing values `V(Fᵏ y)` tend to a limit `ℓ` with `ℓ ≤ ℓ − c ℓ^p`, so `ℓ = 0`. The case
`p = 2` (a squared Lyapunov function, `neimarkSacker_planar` and the strong resonances of
`theorem/Map/StrongResonance.lean`) and the higher powers of
`theorem/Map/NeimarkSackerHigher.lean` read the same law. -/
@[tmio T, powerlib_foundation] theorem localAsymptoticStable_of_lyapunov_pow {F : ℝⁿ → ℝⁿ}
    {V : ℝⁿ → ℝ} {r a b c L : ℝ} {p : ℕ} (hp : p ≠ 0) (hr : 0 < r) (ha : 0 < a) (hc : 0 < c)
    (hlow : ∀ y, ‖y‖ < r → a * ‖y‖ ^ 2 ≤ V y) (hup : ∀ y, ‖y‖ < r → V y ≤ b * ‖y‖ ^ 2)
    (hstep : ∀ y, ‖y‖ < r → ‖F y‖ ≤ L * ‖y‖)
    (hdec : ∀ y, ‖y‖ < r → V (F y) ≤ V y - c * V y ^ p) : LocalAsymptoticStable F 0 := by
  -- orbits starting where `‖y‖ < δ(m)` stay in `‖·‖ < m`, for every `m ≤ r / (|L| + 1)`
  have hinv : ∀ m : ℝ, 0 < m → m ≤ r / (|L| + 1) → ∀ y : ℝⁿ,
      ‖y‖ < m * Real.sqrt (a / (a + |b|)) → ∀ k : ℕ,
        ‖F^[k] y‖ < m ∧ V (F^[k] y) ≤ V y := by
    intro m hm hmr y hy k
    have hab : 0 < a + |b| := by positivity
    have hs1 : Real.sqrt (a / (a + |b|)) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact (div_le_one hab).mpr (by linarith [abs_nonneg b])
    have hmr' : m ≤ r := hmr.trans (div_le_self hr.le (by linarith [abs_nonneg L]))
    have hy0 : ‖y‖ < m := hy.trans_le (by nlinarith [Real.sqrt_nonneg (a / (a + |b|))])
    have hVy : V y < a * m ^ 2 := by
      have h1 := hup y (hy0.trans_le hmr')
      have h2 : b * ‖y‖ ^ 2 ≤ |b| * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self b) (by positivity)
      have hsq : ‖y‖ ^ 2 < m ^ 2 * (a / (a + |b|)) := by
        have := pow_lt_pow_left₀ hy (norm_nonneg y) (two_ne_zero)
        rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
      have h3 : |b| * ‖y‖ ^ 2 ≤ |b| * (m ^ 2 * (a / (a + |b|))) :=
        mul_le_mul_of_nonneg_left hsq.le (abs_nonneg b)
      have h4 : |b| * (m ^ 2 * (a / (a + |b|))) < a * m ^ 2 := by
        rw [show |b| * (m ^ 2 * (a / (a + |b|))) = a * m ^ 2 * (|b| / (a + |b|)) by
          field_simp]
        have : |b| / (a + |b|) < 1 := (div_lt_one hab).mpr (by linarith)
        have hpos : 0 < a * m ^ 2 := by positivity
        nlinarith
      linarith
    induction k with
    | zero => exact ⟨hy0, le_rfl⟩
    | succ k ih =>
      obtain ⟨hk, hVk⟩ := ih
      rw [Function.iterate_succ_apply']
      have hkr : ‖F^[k] y‖ < r := hk.trans_le hmr'
      have hV1 : V (F (F^[k] y)) ≤ V (F^[k] y) := by
        have := hdec _ hkr
        have : 0 ≤ c * V (F^[k] y) ^ p := mul_nonneg hc.le (pow_nonneg
          ((by positivity : (0 : ℝ) ≤ a * ‖F^[k] y‖ ^ 2).trans (hlow _ hkr)) p)
        linarith
      have hFk : ‖F (F^[k] y)‖ < r := by
        have h1 := hstep _ hkr
        have h2 : L * ‖F^[k] y‖ ≤ |L| * m :=
          (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hk.le (abs_nonneg L))
        have h3 : |L| * m < r := by
          rw [le_div_iff₀ (by positivity)] at hmr; nlinarith [abs_nonneg L]
        linarith
      refine ⟨?_, hV1.trans hVk⟩
      have h1 := hlow _ hFk
      have h2 : a * ‖F (F^[k] y)‖ ^ 2 < a * m ^ 2 := by linarith
      have h3 : ‖F (F^[k] y)‖ ^ 2 < m ^ 2 := lt_of_mul_lt_mul_left h2 ha.le
      exact lt_of_pow_lt_pow_left₀ 2 hm.le h3
  set m₀ := r / (|L| + 1) with hm₀
  have hm₀0 : 0 < m₀ := by positivity
  have hsq0 : 0 < Real.sqrt (a / (a + |b|)) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨fun ε hε => ⟨min ε m₀ * Real.sqrt (a / (a + |b|)), by positivity, fun y hy k => ?_⟩,
    m₀ * Real.sqrt (a / (a + |b|)), by positivity, fun y hy => ?_⟩
  · rw [sub_zero] at hy ⊢
    exact ((hinv (min ε m₀) (lt_min hε hm₀0) (min_le_right _ _) y hy k).1).trans_le
      (min_le_left _ _)
  · rw [sub_zero] at hy
    have hb := hinv m₀ hm₀0 le_rfl y hy
    have hkr : ∀ k, ‖F^[k] y‖ < r := fun k =>
      (hb k).1.trans_le (div_le_self hr.le (by linarith [abs_nonneg L]))
    set d : ℕ → ℝ := fun k => V (F^[k] y) with hd
    have hd0 : ∀ k, 0 ≤ d k := fun k => (by positivity : 0 ≤ a * ‖F^[k] y‖ ^ 2).trans
      (hlow _ (hkr k))
    have hdec' : ∀ k, d (k + 1) ≤ d k - c * d k ^ p := fun k => by
      simp only [hd, Function.iterate_succ_apply']
      exact hdec _ (hkr k)
    have hanti : Antitone d := antitone_nat_of_succ_le fun k => by
      have := hdec' k; have : 0 ≤ c * d k ^ p := mul_nonneg hc.le (pow_nonneg (hd0 k) p)
      linarith
    have hbdd : BddBelow (Set.range d) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hd0 k⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    set ℓ := ⨅ k, d k with hℓ
    have hℓ0 : 0 ≤ ℓ := le_ciInf hd0
    have hlim1 : Tendsto (fun k => d (k + 1)) atTop (𝓝 ℓ) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have hlim2 : Tendsto (fun k => d k - c * d k ^ p) atTop (𝓝 (ℓ - c * ℓ ^ p)) :=
      hlim.sub ((hlim.pow p).const_mul c)
    have hle : ℓ ≤ ℓ - c * ℓ ^ p := le_of_tendsto_of_tendsto' hlim1 hlim2 hdec'
    have hℓz : ℓ = 0 := by
      have h1 : c * ℓ ^ p ≤ 0 := by linarith
      have h2 : 0 ≤ ℓ ^ p := pow_nonneg hℓ0 p
      have : ℓ ^ p = 0 := le_antisymm (by
        by_contra h; nlinarith [mul_pos hc (lt_of_not_ge h)]) h2
      exact pow_eq_zero_iff hp |>.mp this
    rw [hℓz] at hlim
    -- `a ‖Fᵏ y‖² ≤ d k → 0`
    have hsq : Tendsto (fun k => ‖F^[k] y‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => by positivity) (fun k => ?_)
        (by simpa using hlim.div_const a)
      rw [le_div_iff₀ ha, mul_comm]
      exact hlow _ (hkr k)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have := hsq.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this

end Lyapunov

/-! ## The planar map -/

section Planar

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The complex coordinate of the plane, `x ↦ x₀ + i x₁`. -/
def cplx (x : ℝ²) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

@[tmio T, powerlib_foundation] theorem norm_cplx (x : ℝ²) : ‖cplx x‖ = ‖x‖ := by
  rw [cplx, Complex.norm_add_mul_I, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

@[tmio T, powerlib_foundation] theorem cplx_add (x y : ℝ²) : cplx (x + y) = cplx x + cplx y :=
  map_add Complex.orthonormalBasisOneI.repr.symm x y

@[tmio T, powerlib_foundation] theorem cplx_sub (x y : ℝ²) : cplx (x - y) = cplx x - cplx y :=
  map_sub Complex.orthonormalBasisOneI.repr.symm x y

/-- The point of the plane with complex coordinate `z`. -/
def ofCplx (z : ℂ) : ℝ² := Complex.orthonormalBasisOneI.repr z

@[tmio T, powerlib_foundation] theorem cplx_ofCplx (z : ℂ) : cplx (ofCplx z) = z :=
  Complex.orthonormalBasisOneI.repr.symm_apply_apply z

@[tmio T, powerlib_foundation] theorem norm_ofCplx (z : ℂ) : ‖ofCplx z‖ = ‖z‖ :=
  Complex.orthonormalBasisOneI.repr.norm_map z

variable {Z : Type*} {l : Filter Z}

/-- A monomial `C uᵃ ūᵇ` of a function `u = O(g)` is `O(g^{a+b})`. -/
@[tmio T, powerlib_foundation] theorem isBigO_monomial_conj {u : Z → ℂ} {g : Z → ℝ}
    (hu : u =O[l] g) (a b : ℕ) (C : ℂ) :
    (fun z => C * u z ^ a * conj (u z) ^ b) =O[l] fun z => g z ^ (a + b) :=
  (((hu.pow a).const_mul_left C).mul ((isBigO_conj hu).pow b)).congr_right fun z => by ring

/-- The change of coordinates of a function `u = O(g)`, `g = O(1)`: `Φ(u) − u = O(g²)`. -/
@[tmio T, powerlib_foundation] theorem isBigO_nfChange_sub_self (h : ℕ → ℕ → ℂ)
    {u : Z → ℂ} {g : Z → ℝ} (hu : u =O[l] g) (hg : g =O[l] fun _ => (1 : ℝ)) :
    (fun z => nfChange h (u z) - u z) =O[l] fun z => g z ^ 2 := by
  have h3 : (fun z => g z ^ 3) =O[l] fun z => g z ^ 2 :=
    ((isBigO_refl (fun z => g z ^ 2) l).mul hg).congr' (Eventually.of_forall fun z => by ring)
      (Eventually.of_forall fun z => by ring)
  have e := (((((isBigO_monomial_conj hu 2 0 (h 2 0)).add
    (isBigO_monomial_conj hu 1 1 (h 1 1))).add (isBigO_monomial_conj hu 0 2 (h 0 2))).add
    ((isBigO_monomial_conj hu 3 0 (h 3 0)).trans h3)).add
    ((isBigO_monomial_conj hu 1 2 (h 1 2)).trans h3)).add
    ((isBigO_monomial_conj hu 0 3 (h 0 3)).trans h3)
  refine e.neg_left.congr_left fun z => ?_
  simp only [nfChange, nfQuad, nfCubic]; ring

/-- The change of coordinates is Lipschitz near `0`: `Φ(a) − Φ(b) = O(g')` when
`a, b = O(g)`, `g = O(1)` and `a − b = O(g')`. -/
@[tmio T, powerlib_foundation] theorem isBigO_nfChange_sub (h : ℕ → ℕ → ℂ)
    {a b : Z → ℂ} {g g' : Z → ℝ} (ha : a =O[l] g) (hb : b =O[l] g)
    (hg : g =O[l] fun _ => (1 : ℝ)) (hab : (fun z => a z - b z) =O[l] g') :
    (fun z => nfChange h (a z) - nfChange h (b z)) =O[l] g' := by
  have hab' : (fun z => conj (a z) - conj (b z)) =O[l] g' :=
    (isBigO_conj hab).congr_left fun z => by rw [map_sub]
  have hg1 : (fun z => g' z * g z) =O[l] g' :=
    ((isBigO_refl g' l).mul hg).congr_right fun z => by ring
  have hg2 : (fun z => g' z * g z * g z) =O[l] g' :=
    (((isBigO_refl g' l).mul hg).mul hg).congr_right fun z => by ring
  have ha' := isBigO_conj ha
  have hb' := isBigO_conj hb
  have q1 := ((isBigO_mul_sub_mul ha hb hab hab).trans hg1).const_mul_left (h 2 0)
  have q2 := ((isBigO_mul_sub_mul ha' hb hab hab').trans hg1).const_mul_left (h 1 1)
  have q3 := ((isBigO_mul_sub_mul ha' hb' hab' hab').trans hg1).const_mul_left (h 0 2)
  have c1 := ((isBigO_mul_mul_sub_mul_mul ha ha hb hb hab hab hab).trans hg2).const_mul_left
    (h 3 0)
  have c2 := ((isBigO_mul_mul_sub_mul_mul ha' ha' hb hb' hab hab' hab').trans hg2).const_mul_left
    (h 1 2)
  have c3 := ((isBigO_mul_mul_sub_mul_mul ha' ha' hb' hb' hab' hab' hab').trans
    hg2).const_mul_left (h 0 3)
  refine (((((((hab.sub q1).sub q2).sub q3).sub c1).sub c2).sub c3).congr_left fun z => ?_)
  simp only [nfChange, nfQuad, nfCubic]; ring

/-- `g^j = O(g)` for `j ≥ 1` when `g = O(1)`. -/
@[tmio T, powerlib_foundation] theorem isBigO_pow_of_isBigO_one {g : Z → ℝ}
    (hg : g =O[l] fun _ => (1 : ℝ)) {i j : ℕ} (hij : i ≤ j) :
    (fun z => g z ^ j) =O[l] fun z => g z ^ i := by
  have := (isBigO_refl (fun z => g z ^ i) l).mul (hg.pow (j - i))
  refine this.congr' (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · show g z ^ i * g z ^ (j - i) = g z ^ j
    rw [← pow_add, Nat.add_sub_cancel' hij]
  · show g z ^ i * 1 ^ (j - i) = g z ^ i
    simp

/-- The Taylor polynomial of a function `u = O(g)`, `g = O(1)`, minus its linear part:
`J(u) − μ u = O(g²)`. -/
@[tmio T, powerlib_foundation] theorem isBigO_nsJet_sub (μ : ℂ) (g' : ℕ → ℕ → ℂ)
    {u : Z → ℂ} {g : Z → ℝ} (hu : u =O[l] g) (hg : g =O[l] fun _ => (1 : ℝ)) :
    (fun z => nsJet μ g' (u z) - μ * u z) =O[l] fun z => g z ^ 2 := by
  have h3 : ∀ a b, a + b = 3 → (fun z => g' a b * u z ^ a * conj (u z) ^ b) =O[l]
      fun z => g z ^ 2 := fun a b hab =>
    ((isBigO_monomial_conj hu a b (g' a b)).trans
      (by rw [hab]; exact isBigO_pow_of_isBigO_one hg (by norm_num)))
  have e := ((((((isBigO_monomial_conj hu 2 0 (g' 2 0)).add
    (isBigO_monomial_conj hu 1 1 (g' 1 1))).add (isBigO_monomial_conj hu 0 2 (g' 0 2))).add
    (h3 3 0 rfl)).add (h3 2 1 rfl)).add (h3 1 2 rfl)).add (h3 0 3 rfl)
  refine e.congr_left fun z => ?_
  simp only [nsJet]; ring


/-- **Points where `Re(β Uᵏ) > 0` near `0`.** If `U(x) = cplx x + O(‖x‖²)` near `0`, `β ≠ 0` and
`k ≠ 0`, there are points arbitrarily close to `0` with `Re(β U(x)ᵏ) > 0`: along the ray
`x = t ζ`, `ζᵏ = β̄/|β|`, `β Uᵏ = tᵏ (|β| + o(1))`. -/
@[tmio T, powerlib_foundation] theorem exists_re_mul_pow_pos {U : ℝ² → ℂ} {K₀ : ℝ}
    (hU : ∀ᶠ x in 𝓝 (0 : ℝ²), ‖U x - cplx x‖ ≤ K₀ * ‖x‖ ^ 2) {β : ℂ} (hβ : β ≠ 0) {k : ℕ}
    (hk : k ≠ 0) : ∀ δ > 0, ∃ y : ℝ², ‖y - 0‖ < δ ∧ 0 < (β * U y ^ k).re := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (conj β / (‖β‖ : ℂ)) (Nat.pos_of_ne_zero hk)
  have hβn : (0 : ℝ) < ‖β‖ := norm_pos_iff.mpr hβ
  have hζn : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ k = 1 := by
      rw [← norm_pow, hζ, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hβn, div_self hβn.ne']
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk).mp h1
  have hβζ : β * ζ ^ k = (‖β‖ : ℂ) := by
    rw [hζ, mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : (‖β‖ : ℂ) ≠ 0 := by exact_mod_cast hβn.ne'
    field_simp
    push_cast; ring
  set y : ℝ → ℝ² := fun t => ofCplx ((t : ℂ) * ζ) with hy
  have hyn : ∀ t : ℝ, ‖y t‖ = |t| := fun t => by
    rw [hy, norm_ofCplx, norm_mul, hζn, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hy0 : Tendsto y (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous y := by
      have : Continuous fun t : ℝ => ((t : ℂ) * ζ) := by fun_prop
      exact Complex.orthonormalBasisOneI.repr.continuous.comp this
    have h0 : y 0 = 0 := by simp [hy, ofCplx]
    simpa [h0] using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  -- `U(y t)/t → ζ`
  have hlim : Tendsto (fun t : ℝ => U (y t) / (t : ℂ)) (𝓝[>] 0) (𝓝 ζ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (g := fun t => |K₀| * t) ?_
    · filter_upwards [hy0.eventually hU, self_mem_nhdsWithin] with t ht ht0
      have ht0' : (0 : ℝ) < t := ht0
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0'.ne'
      have e : U (y t) / (t : ℂ) - ζ = (U (y t) - cplx (y t)) / (t : ℂ) := by
        rw [hy, cplx_ofCplx]; field_simp
      rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0', div_le_iff₀ ht0']
      rw [hyn, abs_of_pos ht0'] at ht
      calc ‖U (y t) - cplx (y t)‖ ≤ K₀ * t ^ 2 := ht
        _ ≤ |K₀| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ = |K₀| * t * t := by ring
    · have hc : Continuous fun t : ℝ => |K₀| * t := by fun_prop
      have : Tendsto (fun t : ℝ => |K₀| * t) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto 0
      exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hlim2 : Tendsto (fun t : ℝ => (β * (U (y t) / (t : ℂ)) ^ k).re) (𝓝[>] 0)
      (𝓝 ‖β‖) := by
    have hc : Continuous fun z : ℂ => (β * z ^ k).re := by fun_prop
    have := (hc.tendsto ζ).comp hlim
    rwa [Function.comp_def, hβζ, Complex.ofReal_re] at this
  intro δ hδ
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ := nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < δ := h1.and h2
  obtain ⟨t, ⟨htpos, htδ⟩, ht⟩ := (hsmall.and (hlim2.eventually (lt_mem_nhds hβn))).exists
  refine ⟨y t, by rw [sub_zero, hyn, abs_of_pos htpos]; exact htδ, ?_⟩
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
  have e : β * U (y t) ^ k = ((t ^ k : ℝ) : ℂ) * (β * (U (y t) / (t : ℂ)) ^ k) := by
    rw [div_pow]; push_cast; field_simp
  rw [e, Complex.re_ofReal_mul]
  exact mul_pos (by positivity) (by linarith)


/-- **The principal part of the quartic Lyapunov function.** With `ρ = w w̄`,
`X = (μc̄ + μ̄c) ρ² + μ d̄ w⁴ + μ̄ d w̄⁴` and `γ = conj(μ̄d)/(μ̄c)`:
`Re(2ρX − γ · 4μ³(c ρ w⁴ + d ρ³)) = 4|w|⁶ Re(μ̄c)(1 − |d|²/|c|²)` when `d = 0` or `μ⁴ = 1`. -/
@[tmio T, powerlib_foundation] private theorem sr_quartic_principal (μ c d w : ℂ)
    (hμc : μ * conj μ = 1) (hc : c ≠ 0)
    (hd : d = 0 ∨ μ ^ 4 = 1) :
    (2 * (w * conj w) * ((μ * conj c + conj μ * c) * (w * conj w) ^ 2 + μ * conj d * w ^ 4 +
        conj μ * d * conj w ^ 4) -
      conj (conj μ * d) / (conj μ * c) *
        (4 * μ ^ 3 * (c * (w * conj w) * w ^ 4 + d * (w * conj w) ^ 3))).re =
    4 * ‖w‖ ^ 6 * (conj μ * c).re * (1 - ‖d‖ ^ 2 / ‖c‖ ^ 2) := by
  have hρ : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hμ0 : conj μ ≠ 0 := by
    intro h; rw [h, mul_zero] at hμc; exact zero_ne_one hμc
  have hq : conj μ * c ≠ 0 := mul_ne_zero hμ0 hc
  have hcn : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr hc
  have hre1 : (μ * conj c + conj μ * c).re = 2 * (conj μ * c).re := by
    have : μ * conj c = conj (conj μ * c) := by simp [map_mul]
    rw [this, Complex.add_re, Complex.conj_re]; ring
  have hnq : Complex.normSq (conj μ * c) = ‖c‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj]
    have : ‖μ‖ = 1 := by
      have h1 : Complex.normSq μ = 1 := by
        have := congrArg Complex.re hμc
        rwa [Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at this
      rw [Complex.normSq_eq_norm_sq] at h1
      nlinarith [norm_nonneg μ]
    rw [this, one_mul]
  rcases hd with hd | h4
  · subst hd
    simp only [map_zero, mul_zero, zero_div, zero_mul, add_zero, sub_zero, norm_zero]
    rw [hρ]
    have e : (2 * ((‖w‖ ^ 2 : ℝ) : ℂ) * ((μ * conj c + conj μ * c) * ((‖w‖ ^ 2 : ℝ) : ℂ) ^ 2)) =
        ((2 * ‖w‖ ^ 6 : ℝ) : ℂ) * (μ * conj c + conj μ * c) := by push_cast; ring
    rw [e, Complex.re_ofReal_mul, hre1]
    ring
  · have hμ3 : μ ^ 3 = conj μ := by
      calc μ ^ 3 = μ ^ 3 * (μ * conj μ) := by rw [hμc, mul_one]
        _ = μ ^ 4 * conj μ := by ring
        _ = conj μ := by rw [h4, one_mul]
    set γ := conj (conj μ * d) / (conj μ * c) with hγ
    have h1 : γ * (conj μ * c) = μ * conj d := by
      rw [hγ, div_mul_cancel₀ _ hq]; simp [map_mul]
    have h2 : γ * (conj μ * d) = ((‖d‖ ^ 2 : ℝ) : ℂ) / (conj μ * c) := by
      rw [hγ, div_mul_eq_mul_div, mul_comm (conj (conj μ * d)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj]
      congr 2
      have : ‖μ‖ = 1 := by
        have h1 : Complex.normSq μ = 1 := by
          have := congrArg Complex.re hμc
          rwa [Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at this
        rw [Complex.normSq_eq_norm_sq] at h1
        nlinarith [norm_nonneg μ]
      rw [this, one_mul]
    set r := ‖w‖ ^ 2 with hr
    have key : 2 * (w * conj w) * ((μ * conj c + conj μ * c) * (w * conj w) ^ 2 +
        μ * conj d * w ^ 4 + conj μ * d * conj w ^ 4) - γ *
          (4 * μ ^ 3 * (c * (w * conj w) * w ^ 4 + d * (w * conj w) ^ 3)) =
        ((2 * r ^ 3 : ℝ) : ℂ) * (μ * conj c + conj μ * c) +
          ((2 * r : ℝ) : ℂ) * (conj μ * d * conj w ^ 4 - μ * conj d * w ^ 4) -
          ((4 * r ^ 3 : ℝ) : ℂ) * (γ * (conj μ * d)) := by
      rw [hρ, hμ3, ← h1]; push_cast; ring
    rw [key, h2]
    have hre2 : (conj μ * d * conj w ^ 4 - μ * conj d * w ^ 4).re = 0 := by
      have : μ * conj d * w ^ 4 = conj (conj μ * d * conj w ^ 4) := by simp [map_mul, map_pow]
      rw [this, Complex.sub_re, Complex.conj_re, sub_self]
    have hre3 : (((‖d‖ ^ 2 : ℝ) : ℂ) / (conj μ * c)).re =
        ‖d‖ ^ 2 * (conj μ * c).re / ‖c‖ ^ 2 := by
      rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, hnq]; ring
    rw [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, hre1, hre2, hre3, hr]
    field_simp
    ring

/-- **The principal part of the Chetaev function `Re(conj(μ̄d) w⁴)`.** For `μ⁴ = 1`:
`Re(conj(μ̄d) · 4μ³(c ρ w⁴ + d ρ³)) ≥ 4 |w|⁶ |d| (|d| − |c|)`. -/
@[tmio T, powerlib_foundation] private theorem sr_quartic_chetaev (μ c d w : ℂ)
    (hμc : μ * conj μ = 1) (h4 : μ ^ 4 = 1) :
    4 * ‖w‖ ^ 6 * ‖d‖ * (‖d‖ - ‖c‖) ≤
      (conj (conj μ * d) * (4 * μ ^ 3 * (c * (w * conj w) * w ^ 4 + d * (w * conj w) ^ 3))).re := by
  have hρ : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hμ3 : μ ^ 3 = conj μ := by
    calc μ ^ 3 = μ ^ 3 * (μ * conj μ) := by rw [hμc, mul_one]
      _ = μ ^ 4 * conj μ := by ring
      _ = conj μ := by rw [h4, one_mul]
  have hμn : ‖μ‖ = 1 := by
    have h1 : Complex.normSq μ = 1 := by
      have := congrArg Complex.re hμc
      rwa [Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at this
    rw [Complex.normSq_eq_norm_sq] at h1
    nlinarith [norm_nonneg μ]
  have e : conj (conj μ * d) * (4 * μ ^ 3 * (c * (w * conj w) * w ^ 4 + d * (w * conj w) ^ 3)) =
      ((4 * ‖w‖ ^ 2 : ℝ) : ℂ) * (conj (conj μ * d) * (conj μ * c) * w ^ 4) +
        ((4 * (‖w‖ ^ 2) ^ 3 : ℝ) : ℂ) * (conj (conj μ * d) * (conj μ * d)) := by
    rw [hρ, hμ3]; push_cast; ring
  have h2 : conj (conj μ * d) * (conj μ * d) = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj, hμn,
      one_mul]
  rw [e, h2, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hb : -(‖d‖ * ‖c‖ * ‖w‖ ^ 4) ≤ (conj (conj μ * d) * (conj μ * c) * w ^ 4).re := by
    have := Complex.abs_re_le_norm (conj (conj μ * d) * (conj μ * c) * w ^ 4)
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul, norm_mul, Complex.norm_conj, hμn,
      norm_pow] at this
    have := (abs_le.mp this).1
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 4 * ‖w‖ ^ 2)]

/-- **The quartic increment of `|w|⁴`.** With `ρ = w w̄` and
`X = (μc̄ + μ̄c) ρ² + μ d̄ w⁴ + μ̄ d w̄⁴`: `Re(2ρX) = 4|w|⁶ Re(μ̄c) + 4|w|² Re(conj(μ̄d) w⁴)`. -/
@[tmio T, powerlib_foundation] private theorem sr_quartic_rhoX (μ c d w : ℂ) :
    (2 * (w * conj w) * ((μ * conj c + conj μ * c) * (w * conj w) ^ 2 + μ * conj d * w ^ 4 +
      conj μ * d * conj w ^ 4)).re =
      4 * ‖w‖ ^ 6 * (conj μ * c).re + 4 * ‖w‖ ^ 2 * (conj (conj μ * d) * w ^ 4).re := by
  have hρ : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre1 : (μ * conj c + conj μ * c).re = 2 * (conj μ * c).re := by
    have : μ * conj c = conj (conj μ * c) := by simp [map_mul]
    rw [this, Complex.add_re, Complex.conj_re]; ring
  have hre2 : (μ * conj d * w ^ 4 + conj μ * d * conj w ^ 4).re =
      2 * (conj (conj μ * d) * w ^ 4).re := by
    have h1 : μ * conj d * w ^ 4 = conj (conj μ * d) * w ^ 4 := by simp [map_mul]
    have h2 : conj μ * d * conj w ^ 4 = conj (conj (conj μ * d) * w ^ 4) := by
      simp [map_mul, map_pow]
    rw [h1, h2, Complex.add_re, Complex.conj_re]; ring
  have e : 2 * (w * conj w) * ((μ * conj c + conj μ * c) * (w * conj w) ^ 2 +
      μ * conj d * w ^ 4 + conj μ * d * conj w ^ 4) =
      ((2 * (‖w‖ ^ 2) ^ 3 : ℝ) : ℂ) * (μ * conj c + conj μ * c) +
        ((2 * ‖w‖ ^ 2 : ℝ) : ℂ) * (μ * conj d * w ^ 4 + conj μ * d * conj w ^ 4) := by
    rw [hρ]; push_cast; ring
  rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hre1, hre2]
  ring

/-- **A square-root step.** For `a, b ≥ 0` and any `k`: `b² ≤ a² − κ a^{k+2}` gives
`b ≤ a − (κ/2) a^{k+1}` (`(a − (κ/2) a^{k+1})² = a² − κ a^{k+2} + (κ a^{k+1})²/4`; the
hypothesis forces `κ aᵏ ≤ 1`, so the right side is nonnegative). -/
@[tmio T, powerlib_foundation] theorem le_sub_of_sq_le_sub_pow {a b κ : ℝ} (k : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ^ 2 ≤ a ^ 2 - κ * a ^ (k + 2)) :
    b ≤ a - κ / 2 * a ^ (k + 1) := by
  rcases ha.eq_or_lt with h0 | hpos
  · subst h0
    have h' : b ^ 2 ≤ 0 := by simpa using h
    have hb0 : b = 0 := by nlinarith
    rw [hb0, zero_pow (Nat.succ_ne_zero k)]
    simp
  · have h2 : 0 < a ^ 2 := by positivity
    have h1 : κ * a ^ k ≤ 1 := by
      have h3 : (κ * a ^ k) * a ^ 2 ≤ 1 * a ^ 2 := by
        have e : κ * a ^ (k + 2) = (κ * a ^ k) * a ^ 2 := by ring
        nlinarith [sq_nonneg b]
      exact le_of_mul_le_mul_right h3 h2
    have h0 : 0 ≤ a - κ / 2 * a ^ (k + 1) := by
      have e : κ / 2 * a ^ (k + 1) = (κ * a ^ k) * a / 2 := by ring
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [e]
      linarith
    refine (pow_le_pow_iff_left₀ hb h0 two_ne_zero).mp ?_
    have e : (a - κ / 2 * a ^ (k + 1)) ^ 2 =
        a ^ 2 - κ * a ^ (k + 2) + (κ * a ^ (k + 1)) ^ 2 / 4 := by ring
    rw [e]
    have := sq_nonneg (κ * a ^ (k + 1))
    linarith

set_option maxHeartbeats 4000000 in
/-- **The verdicts of the resonant cubic normal form.** Let `U(x) = cplx x + O(‖x‖²)` be a
coordinate in which the planar map `F` reads `U(F x) = μ U + c U² Ū + d Ū³ + O(‖x‖⁴)`
(`|μ| = 1`, `d = 0` or `μ⁴ = 1`). Then `|d| < |c|` and `Re(μ̄c) < 0` give local asymptotic
stability with the two-sided rate `‖Fᵏ y‖² (1 + A k ‖y‖²) ≤ B ‖y‖²`,
`‖y‖² ≤ B ‖Fᵏ y‖² (1 + B k ‖y‖²)`, `|d| < |c|` and `Re(μ̄c) > 0` instability, and `|c| < |d|`
instability. -/
@[tmio T, powerlib_foundation] private theorem cubic_core {F : ℝ² → ℝ²} {U : ℝ² → ℂ}
    {μ c d : ℂ} (hμc : μ * conj μ = 1) (hd : d = 0 ∨ μ ^ 4 = 1)
    (hUx : (fun x => U x - cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2)
    (hD : (fun x => U (F x) - (μ * U x + c * U x ^ 2 * conj (U x) + d * conj (U x) ^ 3))
      =O[𝓝 0] fun x => ‖x‖ ^ 4)
    (hFx : (fun x => cplx (F x)) =O[𝓝 0] fun x => ‖x‖) :
    (‖d‖ < ‖c‖ → (conj μ * c).re < 0 → LocalAsymptoticStable F 0 ∧
        ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ y : ℝ², ‖y‖ < δ → ∀ k : ℕ,
          ‖F^[k] y‖ ^ 2 * (1 + A * k * ‖y‖ ^ 2) ≤ B * ‖y‖ ^ 2 ∧
          ‖y‖ ^ 2 ≤ B * ‖F^[k] y‖ ^ 2 * (1 + B * k * ‖y‖ ^ 2)) ∧
      (‖d‖ < ‖c‖ → 0 < (conj μ * c).re → Unstable F 0) ∧
      (‖c‖ < ‖d‖ → Unstable F 0) ∧
      (0 < (conj μ * c).re → ‖c‖ ≤ ‖d‖ → Unstable F 0) := by
  set N : ℝ² → ℝ := fun x => ‖x‖ with hN
  have hN0 : Tendsto N (𝓝 0) (𝓝 0) := by simpa [hN] using (continuous_norm (E := ℝ²)).tendsto 0
  have hN1 : N =O[𝓝 0] fun _ => (1 : ℝ) := hN0.isBigO_one ℝ
  have hcx : (fun x : ℝ² => cplx x) =O[𝓝 0] N :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by simp [hN, norm_cplx])
  have hpow : ∀ i j : ℕ, i ≤ j → (fun x => N x ^ j) =O[𝓝 0] fun x => N x ^ i :=
    fun i j hij => isBigO_pow_of_isBigO_one hN1 hij
  have hp1 : ∀ j : ℕ, 1 ≤ j → (fun x => N x ^ j) =O[𝓝 0] N := fun j hj =>
    (hpow 1 j hj).congr_right fun x => pow_one _
  have hUO : U =O[𝓝 0] N :=
    ((hUx.trans (hp1 2 (by norm_num))).add hcx).congr_left fun x => sub_add_cancel _ _
  have hUxo : (fun x => U x - cplx x) =o[𝓝 0] N :=
    hUx.trans_isLittleO ((Dynamics.isLittleO_pow_of_tendsto hN0
      (by norm_num : 1 < 2)).congr_right fun x => pow_one _)
  have hcomp : ∀ᶠ x in 𝓝 (0 : ℝ²), N x / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * N x := by
    filter_upwards [hUxo.def (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    simp only [hN, Real.norm_eq_abs, abs_norm] at hx ⊢
    have h1 := norm_sub_norm_le (U x) (cplx x)
    have h2 := norm_sub_norm_le (cplx x) (U x)
    rw [norm_cplx] at h1 h2
    rw [norm_sub_rev] at h2
    constructor <;> linarith [norm_nonneg x]
  -- the normal form and its powers
  set e : ℝ² → ℂ := fun x => c * U x ^ 2 * conj (U x) + d * conj (U x) ^ 3 with he
  have heO : e =O[𝓝 0] fun x => N x ^ 3 :=
    (isBigO_monomial_conj hUO 2 1 c).add (isBigO_monomial_conj hUO 0 3 d) |>.congr_left fun x => by
      simp only [he]; ring
  set sf : ℝ² → ℂ := fun x => μ * U x + e x with hsf
  have hsO : sf =O[𝓝 0] N := (hUO.const_mul_left μ).add (heO.trans (hp1 3 (by norm_num)))
  have hD' : (fun x => U (F x) - sf x) =O[𝓝 0] fun x => N x ^ 4 :=
    hD.congr_left fun x => by simp only [hsf, he]; ring
  have hUF : (fun x => U (F x)) =O[𝓝 0] N :=
    ((hD'.trans (hp1 4 (by norm_num))).add hsO).congr_left fun x => sub_add_cancel _ _
  have hD'b : (fun x => conj (U (F x)) - conj (sf x)) =O[𝓝 0] fun x => N x ^ 4 :=
    (isBigO_conj hD').congr_left fun x => by rw [map_sub]
  set ρ : ℝ² → ℂ := fun x => U x * conj (U x) with hρ
  set ρ' : ℝ² → ℂ := fun x => U (F x) * conj (U (F x)) with hρ'
  set X : ℝ² → ℂ := fun x => (μ * conj c + conj μ * c) * ρ x ^ 2 + μ * conj d * U x ^ 4 +
    conj μ * d * conj (U x) ^ 4 with hX
  have hρO : ρ =O[𝓝 0] fun x => N x ^ 2 :=
    (isBigO_monomial_conj hUO 1 1 1).congr_left fun x => by simp only [hρ]; ring
  have hXO : X =O[𝓝 0] fun x => N x ^ 4 := by
    have a1 := (hρO.pow 2).const_mul_left (μ * conj c + conj μ * c)
    refine ((a1.congr_right fun x => by ring).add (isBigO_monomial_conj hUO 4 0 (μ * conj d))).add
      (isBigO_monomial_conj hUO 0 4 (conj μ * d)) |>.congr_left fun x => ?_
    simp only [hX]; ring
  -- `|w'|² = |w|² + X + O(‖x‖⁵)`
  have E2 : (fun x => ρ' x - sf x * conj (sf x)) =O[𝓝 0] fun x => N x ^ 5 :=
    (isBigO_mul_sub_mul (isBigO_conj hUF) hsO hD' hD'b).congr_right fun x => by ring
  have E3 : (fun x => sf x * conj (sf x) - (ρ x + X x)) =O[𝓝 0] fun x => N x ^ 6 := by
    have := (heO.mul (isBigO_conj heO)).congr_right (fun x => by ring :
      ∀ x, N x ^ 3 * N x ^ 3 = N x ^ 6)
    refine this.congr_left fun x => ?_
    simp only [hsf, he, hρ, hX, map_add, map_mul, map_pow, Complex.conj_conj]
    linear_combination (-(U x * conj (U x))) * hμc
  have Eρ : (fun x => ρ' x - (ρ x + X x)) =O[𝓝 0] fun x => N x ^ 5 :=
    (E2.add (E3.trans (hpow 5 6 (by norm_num)))).congr_left fun x => by ring
  have hρ'O : ρ' =O[𝓝 0] fun x => N x ^ 2 :=
    ((Eρ.trans (hpow 2 5 (by norm_num))).add (hρO.add (hXO.trans (hpow 2 4 (by norm_num)))))
      |>.congr_left fun x => by ring
  have hρXO : (fun x => ρ x + X x) =O[𝓝 0] fun x => N x ^ 2 :=
    hρO.add (hXO.trans (hpow 2 4 (by norm_num)))
  have E4 : (fun x => ρ' x ^ 2 - (ρ x ^ 2 + 2 * ρ x * X x)) =O[𝓝 0] fun x => N x ^ 7 := by
    have a1 := (isBigO_mul_sub_mul hρ'O hρXO Eρ Eρ).congr_right (fun x => by ring :
      ∀ x, N x ^ 5 * N x ^ 2 = N x ^ 7)
    have a2 := ((hXO.mul hXO).trans ((hpow 7 8 (by norm_num)).congr_left fun x => by ring))
    refine (a1.add a2).congr_left fun x => ?_
    ring
  -- `w'⁴ = w⁴ + 4μ³(c ρ w⁴ + d ρ³) + O(‖x‖⁷)` when `μ⁴ = 1`
  have E5 : μ ^ 4 = 1 → (fun x => U (F x) ^ 4 - (U x ^ 4 + 4 * μ ^ 3 *
      (c * ρ x * U x ^ 4 + d * ρ x ^ 3))) =O[𝓝 0] fun x => N x ^ 7 := by
    intro h4
    have hsq : (fun x => U (F x) * U (F x) - sf x * sf x) =O[𝓝 0] fun x => N x ^ 4 * N x :=
      isBigO_mul_sub_mul hUF hsO hD' hD'
    have hUF2 : (fun x => U (F x) * U (F x)) =O[𝓝 0] fun x => N x ^ 2 :=
      (hUF.mul hUF).congr_right fun x => by ring
    have hs2 : (fun x => sf x * sf x) =O[𝓝 0] fun x => N x ^ 2 :=
      (hsO.mul hsO).congr_right fun x => by ring
    have hsq' : (fun x => U (F x) * U (F x) - sf x * sf x) =O[𝓝 0] fun x => N x ^ 5 :=
      hsq.congr_right fun x => by ring
    have a1 := (isBigO_mul_sub_mul hUF2 hs2 hsq' hsq').congr_right (fun x => by ring :
      ∀ x, N x ^ 5 * N x ^ 2 = N x ^ 7)
    have hμwO : (fun x => μ * U x) =O[𝓝 0] N := hUO.const_mul_left μ
    have b1 := (((hμwO.pow 2).mul (heO.pow 2)).const_mul_left 6).trans
      ((hpow 7 8 (by norm_num)).congr_left fun x => by ring)
    have b2 := ((hμwO.mul (heO.pow 3)).const_mul_left 4).trans
      ((hpow 7 10 (by norm_num)).congr_left fun x => by ring)
    have b3 := (heO.pow 4).trans ((hpow 7 12 (by norm_num)).congr_left fun x => by ring)
    refine (((a1.add b1).add b2).add b3).congr_left fun x => ?_
    simp only [hsf, he, hρ]
    linear_combination (-(U x ^ 4)) * h4
  -- the real parts
  have hρre : ∀ x, ρ x = ((‖U x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    simp only [hρ]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hρ're : ∀ x, ρ' x = ((‖U (F x)‖ ^ 2 : ℝ) : ℂ) := fun x => by
    simp only [hρ']; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hreO : ∀ {f : ℝ² → ℂ} {k : ℕ}, f =O[𝓝 0] (fun x => N x ^ k) →
      (fun x => (f x).re) =O[𝓝 0] fun x => N x ^ k := fun hf =>
    (IsBigO.of_bound 1 (Eventually.of_forall fun x => by
      rw [one_mul, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)).trans hf
  have hμn : ‖μ‖ = 1 := by
    have h1 : Complex.normSq μ = 1 := by
      have := congrArg Complex.re hμc
      rwa [Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at this
    rw [Complex.normSq_eq_norm_sq] at h1
    nlinarith [norm_nonneg μ]
  have hFn : ∃ C₃ : ℝ, ∀ᶠ x in 𝓝 (0 : ℝ²), ‖F x‖ ≤ C₃ * ‖x‖ := by
    obtain ⟨C₃, hC₃⟩ := hFx.bound
    exact ⟨C₃, hC₃.mono fun x hx => by simpa [hN, norm_cplx] using hx⟩
  obtain ⟨C₃, hC₃⟩ := hFn
  have h67 : (fun x => N x ^ 7) =o[𝓝 0] fun x => N x ^ 6 :=
    Dynamics.isLittleO_pow_of_tendsto hN0 (by norm_num : 6 < 7)
  -- the quartic Lyapunov function
  set γ := conj (conj μ * d) / (conj μ * c) with hγ
  set V₄ : ℝ² → ℝ := fun x => ‖U x‖ ^ 4 - (γ * U x ^ 4).re with hV₄
  set ℓ := (conj μ * c).re with hℓ
  set κ := 4 * ℓ * (1 - ‖d‖ ^ 2 / ‖c‖ ^ 2) with hκ
  have hγterm : (fun x => (γ * (U (F x) ^ 4 - (U x ^ 4 + 4 * μ ^ 3 *
      (c * ρ x * U x ^ 4 + d * ρ x ^ 3)))).re) =O[𝓝 0] fun x => N x ^ 7 := by
    rcases hd with hd0 | h4
    · have : γ = 0 := by rw [hγ, hd0, mul_zero, map_zero, zero_div]
      simp only [this, zero_mul, Complex.zero_re]
      exact isBigO_zero _ _
    · exact hreO ((E5 h4).const_mul_left γ)
  have hΔ : ‖d‖ < ‖c‖ → (fun x => V₄ (F x) - V₄ x - κ * ‖U x‖ ^ 6) =O[𝓝 0]
      fun x => N x ^ 7 := by
    intro hdc
    have hc0 : c ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg d) hdc)
    refine ((hreO E4).sub hγterm).congr_left fun x => ?_
    have hp := sr_quartic_principal μ c d (U x) hμc hc0 hd
    have h1 : (ρ' x ^ 2).re = ‖U (F x)‖ ^ 4 := by
      rw [hρ're x, ← Complex.ofReal_pow, Complex.ofReal_re]; ring
    have h2 : (ρ x ^ 2).re = ‖U x‖ ^ 4 := by
      rw [hρre x, ← Complex.ofReal_pow, Complex.ofReal_re]; ring
    have h3 : (2 * ρ x * X x - γ * (4 * μ ^ 3 * (c * ρ x * U x ^ 4 + d * ρ x ^ 3))).re =
        κ * ‖U x‖ ^ 6 := by
      simp only [hρ, hX]; rw [hp, hκ]; ring
    simp only [hV₄, Complex.sub_re, Complex.add_re, mul_sub, mul_add] at h3 ⊢
    linarith [h1, h2, h3]
  have hVlow : ∀ x, (1 - ‖γ‖) * ‖U x‖ ^ 4 ≤ V₄ x := fun x => by
    have := Complex.abs_re_le_norm (γ * U x ^ 4)
    rw [norm_mul, norm_pow] at this
    simp only [hV₄]
    nlinarith [(abs_le.mp this).2]
  have hVup : ∀ x, V₄ x ≤ (1 + ‖γ‖) * ‖U x‖ ^ 4 := fun x => by
    have := Complex.abs_re_le_norm (γ * U x ^ 4)
    rw [norm_mul, norm_pow] at this
    simp only [hV₄]
    nlinarith [(abs_le.mp this).1]
  have hγn : 0 < ‖c‖ → ‖γ‖ = ‖d‖ / ‖c‖ := fun _ => by
    rw [hγ, norm_div, Complex.norm_conj, norm_mul, norm_mul, Complex.norm_conj, hμn, one_mul,
      one_mul]
  refine ⟨fun hdc hl => ?_, fun hdc hl => ?_, fun hcd => ?_, fun hl hcd => ?_⟩
  · -- stable: `√V₄` decreases like `−c (√V₄)²`
    have hcpos : 0 < ‖c‖ := lt_of_le_of_lt (norm_nonneg d) hdc
    have hγ1 : ‖γ‖ < 1 := by rw [hγn hcpos, div_lt_one hcpos]; exact hdc
    have hq : 0 < 1 - ‖d‖ ^ 2 / ‖c‖ ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]
      exact pow_lt_pow_left₀ hdc (norm_nonneg _) two_ne_zero
    have hκ0 : κ < 0 := by rw [hκ]; nlinarith
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ²), (N x / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * N x) ∧
        ‖V₄ (F x) - V₄ x - κ * ‖U x‖ ^ 6‖ ≤ (-κ / 128) * ‖N x ^ 6‖ ∧ ‖F x‖ ≤ C₃ * ‖x‖ :=
      hcomp.and ((((hΔ hdc).trans_isLittleO h67).def (by linarith)).and hC₃)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set σ := Real.sqrt (16 * (1 + ‖γ‖)) with hσ
    have hσ0 : 0 < σ := Real.sqrt_pos.mpr (by positivity)
    set κ' := (-κ / 128) / σ ^ 3 with hκ'
    have hκ'0 : 0 < κ' := div_pos (by linarith) (pow_pos hσ0 3)
    have hV0 : ∀ z, 0 ≤ V₄ z := fun z => le_trans (by
      have : 0 ≤ 1 - ‖γ‖ := by linarith
      positivity) (hVlow z)
    have hpt : ∀ y : ℝ², ‖y‖ < r → (‖y‖ / 2 ≤ ‖U y‖ ∧ ‖U y‖ ≤ 2 * ‖y‖) ∧
        V₄ (F y) ≤ V₄ y - (-κ / 128) * ‖y‖ ^ 6 ∧ ‖F y‖ ≤ C₃ * ‖y‖ ∧
        V₄ y - 65 * (-κ) * ‖y‖ ^ 6 ≤ V₄ (F y) := by
      intro y hy
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hball (show dist y 0 < r by rwa [dist_zero_right])
      simp only [hN, Real.norm_eq_abs, abs_pow, abs_norm] at h1 h2 h3
      refine ⟨⟨h1, h2⟩, ?_, h4, ?_⟩
      · have hU6 : ‖y‖ ^ 6 / 64 ≤ ‖U y‖ ^ 6 := by
          have := pow_le_pow_left₀ (by positivity) h1 6
          calc ‖y‖ ^ 6 / 64 = (‖y‖ / 2) ^ 6 := by ring
            _ ≤ ‖U y‖ ^ 6 := this
        have := (abs_le.mp h3).2
        nlinarith [mul_le_mul_of_nonneg_left hU6 (by linarith : (0 : ℝ) ≤ -κ)]
      · have hU6 : ‖U y‖ ^ 6 ≤ 64 * ‖y‖ ^ 6 := by
          have := pow_le_pow_left₀ (norm_nonneg _) h2 6
          calc ‖U y‖ ^ 6 ≤ (2 * ‖y‖) ^ 6 := this
            _ = 64 * ‖y‖ ^ 6 := by ring
        have := (abs_le.mp h3).1
        nlinarith [mul_le_mul_of_nonneg_left hU6 (by linarith : (0 : ℝ) ≤ -κ),
          pow_nonneg (norm_nonneg y) 6]
    have hlowV : ∀ y : ℝ², ‖y‖ < r →
        Real.sqrt ((1 - ‖γ‖) / 16) * ‖y‖ ^ 2 ≤ Real.sqrt (V₄ y) := by
      intro y hy
      obtain ⟨⟨h1, -⟩, -, -⟩ := hpt y hy
      rw [Real.le_sqrt (by positivity) (hV0 y), mul_pow, Real.sq_sqrt (by linarith)]
      have hU4 : ‖y‖ ^ 4 / 16 ≤ ‖U y‖ ^ 4 := by
        have := pow_le_pow_left₀ (by positivity) h1 4
        calc ‖y‖ ^ 4 / 16 = (‖y‖ / 2) ^ 4 := by ring
          _ ≤ ‖U y‖ ^ 4 := this
      have := hVlow y
      nlinarith [mul_le_mul_of_nonneg_left hU4 (by linarith : (0 : ℝ) ≤ 1 - ‖γ‖)]
    have hupV : ∀ y : ℝ², ‖y‖ < r → Real.sqrt (V₄ y) ≤ σ * ‖y‖ ^ 2 := by
      intro y hy
      obtain ⟨⟨-, h2⟩, -, -⟩ := hpt y hy
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, hσ, Real.sq_sqrt (by positivity)]
      have hU4 : ‖U y‖ ^ 4 ≤ 16 * ‖y‖ ^ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h2 4
        calc ‖U y‖ ^ 4 ≤ (2 * ‖y‖) ^ 4 := this
          _ = 16 * ‖y‖ ^ 4 := by ring
      have := hVup y
      nlinarith [mul_le_mul_of_nonneg_left hU4 (by positivity : (0 : ℝ) ≤ 1 + ‖γ‖),
        (by positivity : (0 : ℝ) ≤ ‖y‖ ^ 2)]
    have hdecV : ∀ y : ℝ², ‖y‖ < r →
        Real.sqrt (V₄ (F y)) ≤ Real.sqrt (V₄ y) - κ' / 2 * Real.sqrt (V₄ y) ^ 2 := by
      intro y hy
      obtain ⟨⟨-, h2⟩, h3, -⟩ := hpt y hy
      set a := Real.sqrt (V₄ y) with ha
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have ha2 : a ^ 2 = V₄ y := Real.sq_sqrt (hV0 y)
      have hb2 : Real.sqrt (V₄ (F y)) ^ 2 = V₄ (F y) := Real.sq_sqrt (hV0 (F y))
      have haσ : a ≤ σ * ‖y‖ ^ 2 := by
        rw [ha, Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [mul_pow, hσ, Real.sq_sqrt (by positivity)]
        have hU4 : ‖U y‖ ^ 4 ≤ 16 * ‖y‖ ^ 4 := by
          have := pow_le_pow_left₀ (norm_nonneg _) h2 4
          calc ‖U y‖ ^ 4 ≤ (2 * ‖y‖) ^ 4 := this
            _ = 16 * ‖y‖ ^ 4 := by ring
        have := hVup y
        nlinarith [mul_le_mul_of_nonneg_left hU4 (by positivity : (0 : ℝ) ≤ 1 + ‖γ‖),
          (by positivity : (0 : ℝ) ≤ ‖y‖ ^ 2)]
      have ha3 : κ' * a ^ 3 ≤ (-κ / 128) * ‖y‖ ^ 6 := by
        have h1 : a ^ 3 ≤ σ ^ 3 * ‖y‖ ^ 6 := by
          have := pow_le_pow_left₀ ha0 haσ 3
          calc a ^ 3 ≤ (σ * ‖y‖ ^ 2) ^ 3 := this
            _ = σ ^ 3 * ‖y‖ ^ 6 := by ring
        rw [hκ']
        calc (-κ / 128) / σ ^ 3 * a ^ 3 ≤ (-κ / 128) / σ ^ 3 * (σ ^ 3 * ‖y‖ ^ 6) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (-κ / 128) * ‖y‖ ^ 6 := by field_simp
      have hstep : Real.sqrt (V₄ (F y)) ^ 2 ≤ a ^ 2 - κ' * a ^ 3 := by
        rw [hb2, ha2]; linarith
      exact le_sub_of_sq_le_sub_pow 1 ha0 (Real.sqrt_nonneg _) hstep
    have ha₀0 : 0 < Real.sqrt ((1 - ‖γ‖) / 16) := Real.sqrt_pos.mpr (by linarith)
    have hLAS : LocalAsymptoticStable F 0 := localAsymptoticStable_of_lyapunov_pow
      (V := fun x => Real.sqrt (V₄ x)) (r := r) (a := Real.sqrt ((1 - ‖γ‖) / 16)) (b := σ)
      (c := κ' / 2) (L := C₃) (p := 2) two_ne_zero hr ha₀0 (by positivity) hlowV hupV
      (fun y hy => (hpt y hy).2.2.1) hdecV
    -- the lower step of `√V₄`: `√V₄(F z) ≥ √V₄(z) − D V₄(z)`
    set a₀ := Real.sqrt ((1 - ‖γ‖) / 16) with ha₀
    set D := 65 * (-κ) / a₀ ^ 3 with hD
    have hD0 : 0 ≤ D := div_nonneg (by linarith) (by positivity)
    have hincV : ∀ z : ℝ², ‖z‖ < r →
        Real.sqrt (V₄ z) - D * Real.sqrt (V₄ z) ^ 2 ≤ Real.sqrt (V₄ (F z)) := by
      intro z hz
      obtain ⟨-, -, -, h5⟩ := hpt z hz
      have hv0 : 0 ≤ Real.sqrt (V₄ z) := Real.sqrt_nonneg _
      have hv2 : Real.sqrt (V₄ z) ^ 2 = V₄ z := Real.sq_sqrt (hV0 z)
      have hz6 : 65 * (-κ) * ‖z‖ ^ 6 ≤ D * Real.sqrt (V₄ z) ^ 3 := by
        have h3 : (a₀ * ‖z‖ ^ 2) ^ 3 ≤ Real.sqrt (V₄ z) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (hlowV z hz) 3
        rw [hD, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have e : (a₀ * ‖z‖ ^ 2) ^ 3 = a₀ ^ 3 * ‖z‖ ^ 6 := by ring
        rw [e] at h3
        nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 65 * (-κ))]
      have hF2 : Real.sqrt (V₄ z) ^ 2 - D * Real.sqrt (V₄ z) ^ 3 ≤ V₄ (F z) := by
        rw [hv2]; linarith
      rcases le_or_gt (Real.sqrt (V₄ z) - D * Real.sqrt (V₄ z) ^ 2) 0 with hneg | hpos
      · exact hneg.trans (Real.sqrt_nonneg _)
      · rw [Real.le_sqrt hpos.le (hV0 (F z))]
        have hDv : D * Real.sqrt (V₄ z) ≤ 1 := by
          by_contra hcon
          push Not at hcon
          nlinarith [mul_le_mul_of_nonneg_left hcon.le hv0]
        have h6 : 0 ≤ D * Real.sqrt (V₄ z) ^ 3 * (1 - D * Real.sqrt (V₄ z)) :=
          mul_nonneg (by positivity) (by linarith)
        nlinarith [h6]
    obtain ⟨δ, hδ, hrate⟩ := AlgebraicRate.norm_rate_of_lyapunov_pow (m := 1) hr hLAS.1 ha₀0
      (by positivity : (0 : ℝ) ≤ κ' / 2) hlowV hupV (fun y hy => by simpa using hdecV y hy)
    refine ⟨hLAS, min (min δ 1) (1 / (2 * (D * σ + 1))), by positivity, κ' / 2 * a₀,
      by positivity, σ / a₀ + 2 * D * σ + 1, by positivity, fun y hy k => ?_⟩
    have hyδ : ‖y‖ < δ := lt_of_lt_of_le hy ((min_le_left _ _).trans (min_le_left _ _))
    have hy1 : ‖y‖ ≤ 1 := hy.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hyD : ‖y‖ ≤ 1 / (2 * (D * σ + 1)) := hy.le.trans (min_le_right _ _)
    obtain ⟨hU, hL⟩ := hrate y hyδ k
    have hsm : ((1 : ℕ) : ℝ) * D * (σ * ‖y‖ ^ 2) ^ 1 ≤ 1 / 2 := by
      have h1 : ‖y‖ ^ 2 ≤ ‖y‖ := by nlinarith [norm_nonneg y]
      have h2 : D * σ * ‖y‖ ≤ 1 / 2 := by
        rw [le_div_iff₀ (by positivity)] at hyD
        nlinarith [norm_nonneg y, mul_nonneg hD0 hσ0.le]
      have h3 : D * σ * ‖y‖ ^ 2 ≤ D * σ * ‖y‖ :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hD0 hσ0.le)
      simp only [Nat.cast_one, one_mul, pow_one]
      linarith [show D * (σ * ‖y‖ ^ 2) = D * σ * ‖y‖ ^ 2 by ring]
    have hL' := hL D hD0 le_rfl (fun z hz => by simpa using hincV z hz) hsm
    simp only [pow_one, Nat.cast_one, one_mul, mul_one] at hU hL'
    have hx0 : 0 ≤ ‖F^[k] y‖ ^ 2 := by positivity
    have hy0 : 0 ≤ ‖y‖ ^ 2 := by positivity
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hB1 : σ / a₀ ≤ σ / a₀ + 2 * D * σ + 1 := by nlinarith [mul_nonneg hD0 hσ0.le]
    have hσa : 0 ≤ σ / a₀ := by positivity
    constructor
    · have h1 : ‖F^[k] y‖ ^ 2 * (1 + κ' / 2 * a₀ * k * ‖y‖ ^ 2) ≤ σ / a₀ * ‖y‖ ^ 2 := by
        rw [show σ / a₀ * ‖y‖ ^ 2 = σ * ‖y‖ ^ 2 / a₀ by ring, le_div_iff₀ ha₀0]
        nlinarith [hU]
      nlinarith [mul_le_mul_of_nonneg_right hB1 hy0]
    · have h1 : ‖y‖ ^ 2 ≤ σ / a₀ * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2)) := by
        rw [show σ / a₀ * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2)) =
          σ * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2)) / a₀ by ring,
          le_div_iff₀ ha₀0]
        nlinarith [hL']
      have h2 : 1 + 2 * D * σ * k * ‖y‖ ^ 2 ≤ 1 + (σ / a₀ + 2 * D * σ + 1) * k * ‖y‖ ^ 2 := by
        have : 2 * D * σ ≤ σ / a₀ + 2 * D * σ + 1 := by linarith
        nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hk0 hy0)]
      have h3 : σ / a₀ * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2)) ≤
          (σ / a₀ + 2 * D * σ + 1) * ‖F^[k] y‖ ^ 2 *
            (1 + (σ / a₀ + 2 * D * σ + 1) * k * ‖y‖ ^ 2) := by
        have hp : 0 ≤ ‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2) := by positivity
        calc σ / a₀ * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2))
            ≤ (σ / a₀ + 2 * D * σ + 1) * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * σ * k * ‖y‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right hB1 hp
          _ ≤ (σ / a₀ + 2 * D * σ + 1) * (‖F^[k] y‖ ^ 2 *
              (1 + (σ / a₀ + 2 * D * σ + 1) * k * ‖y‖ ^ 2)) := by gcongr
          _ = _ := by ring
      linarith
  · -- unstable: `V₄` grows like `+c V₄²`
    have hcpos : 0 < ‖c‖ := lt_of_le_of_lt (norm_nonneg d) hdc
    have hγ1 : ‖γ‖ < 1 := by rw [hγn hcpos, div_lt_one hcpos]; exact hdc
    have hq : 0 < 1 - ‖d‖ ^ 2 / ‖c‖ ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]
      exact pow_lt_pow_left₀ hdc (norm_nonneg _) two_ne_zero
    have hκ0 : 0 < κ := by rw [hκ]; positivity
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ²), (N x / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * N x) ∧
        ‖V₄ (F x) - V₄ x - κ * ‖U x‖ ^ 6‖ ≤ (κ / 128) * ‖N x ^ 6‖ :=
      hcomp.and (((hΔ hdc).trans_isLittleO h67).def (by linarith))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set r' := min r 1 with hr'
    have hr'0 : 0 < r' := lt_min hr one_pos
    have hpt : ∀ y : ℝ², ‖y - 0‖ < r' → (‖y‖ / 2 ≤ ‖U y‖ ∧ ‖U y‖ ≤ 2 * ‖y‖) ∧
        V₄ y + (κ / 128) * ‖y‖ ^ 6 ≤ V₄ (F y) ∧ ‖y‖ ≤ 1 := by
      intro y hy
      rw [sub_zero] at hy
      obtain ⟨⟨h1, h2⟩, h3⟩ := hball (show dist y 0 < r by
        rw [dist_zero_right]; exact hy.trans_le (min_le_left _ _))
      simp only [hN, Real.norm_eq_abs, abs_pow, abs_norm] at h1 h2 h3
      refine ⟨⟨h1, h2⟩, ?_, (hy.trans_le (min_le_right _ _)).le⟩
      have hU6 : ‖y‖ ^ 6 / 64 ≤ ‖U y‖ ^ 6 := by
        have := pow_le_pow_left₀ (by positivity) h1 6
        calc ‖y‖ ^ 6 / 64 = (‖y‖ / 2) ^ 6 := by ring
          _ ≤ ‖U y‖ ^ 6 := this
      have := (abs_le.mp h3).1
      nlinarith [mul_le_mul_of_nonneg_left hU6 hκ0.le]
    have hVb : ∀ y : ℝ², ‖y - 0‖ < r' → |V₄ y| ≤ 16 * (1 + ‖γ‖) * ‖y‖ ^ 4 := by
      intro y hy
      obtain ⟨⟨-, h2⟩, -, -⟩ := hpt y hy
      have hU4 : ‖U y‖ ^ 4 ≤ 16 * ‖y‖ ^ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h2 4
        calc ‖U y‖ ^ 4 ≤ (2 * ‖y‖) ^ 4 := this
          _ = 16 * ‖y‖ ^ 4 := by ring
      have h1 := hVup y
      have h2' := hVlow y
      have : 0 ≤ 1 - ‖γ‖ := by linarith
      rw [abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hU4 (by positivity :
        (0 : ℝ) ≤ 1 + ‖γ‖), (by positivity : (0 : ℝ) ≤ (1 - ‖γ‖) * ‖U y‖ ^ 4)]
    refine unstable_of_add_pow_le (V := V₄) (B := 16 * (1 + ‖γ‖))
      (c := κ / (128 * (256 * (1 + ‖γ‖) ^ 2))) (m := 2) hr'0 (by positivity)
      (fun y hy => ?_) (fun y hy _ => ?_) (fun δ hδ => ?_)
    · obtain ⟨-, -, h3⟩ := hpt y hy
      have := hVb y hy
      have : ‖y‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) h3
      calc V₄ y ≤ |V₄ y| := le_abs_self _
        _ ≤ 16 * (1 + ‖γ‖) * ‖y‖ ^ 4 := hVb y hy
        _ ≤ 16 * (1 + ‖γ‖) * 1 := by gcongr
        _ = 16 * (1 + ‖γ‖) := mul_one _
    · obtain ⟨-, h2, h3⟩ := hpt y hy
      have hV2 : V₄ y ^ 2 ≤ 256 * (1 + ‖γ‖) ^ 2 * ‖y‖ ^ 6 := by
        have := hVb y hy
        have h8 : ‖y‖ ^ 8 ≤ ‖y‖ ^ 6 := pow_le_pow_of_le_one (norm_nonneg _) h3 (by norm_num)
        calc V₄ y ^ 2 = |V₄ y| ^ 2 := (sq_abs _).symm
          _ ≤ (16 * (1 + ‖γ‖) * ‖y‖ ^ 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
          _ = 256 * (1 + ‖γ‖) ^ 2 * ‖y‖ ^ 8 := by ring
          _ ≤ 256 * (1 + ‖γ‖) ^ 2 * ‖y‖ ^ 6 := by gcongr
      have hK : κ / (128 * (256 * (1 + ‖γ‖) ^ 2)) * V₄ y ^ 2 ≤ (κ / 128) * ‖y‖ ^ 6 := by
        calc κ / (128 * (256 * (1 + ‖γ‖) ^ 2)) * V₄ y ^ 2 ≤
            κ / (128 * (256 * (1 + ‖γ‖) ^ 2)) * (256 * (1 + ‖γ‖) ^ 2 * ‖y‖ ^ 6) :=
              mul_le_mul_of_nonneg_left hV2 (by positivity)
          _ = (κ / 128) * ‖y‖ ^ 6 := by field_simp
      linarith
    · set t := min δ r' / 2 with ht
      have ht0 : 0 < t := by positivity
      have hnt : ‖EuclideanSpace.single (0 : Fin 2) t‖ = t := by simp [abs_of_pos ht0]
      refine ⟨EuclideanSpace.single 0 t, ?_, ?_⟩
      · rw [sub_zero, hnt]
        linarith [min_le_left δ r', half_lt_self (lt_min hδ hr'0)]
      · have hy : ‖EuclideanSpace.single (0 : Fin 2) t - 0‖ < r' := by
          rw [sub_zero, hnt]
          linarith [min_le_right δ r', half_lt_self (lt_min hδ hr'0)]
        obtain ⟨⟨h1, -⟩, -, -⟩ := hpt _ hy
        rw [hnt] at h1
        have hU : 0 < ‖U (EuclideanSpace.single 0 t)‖ := by linarith
        have := hVlow (EuclideanSpace.single 0 t)
        have : 0 < 1 - ‖γ‖ := by linarith
        have : 0 < (1 - ‖γ‖) * ‖U (EuclideanSpace.single 0 t)‖ ^ 4 := by positivity
        linarith
  · -- `|c| < |d|`: the Chetaev function `Re(conj(μ̄d) w⁴)`
    have hd0 : d ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) hcd)
    have h4 : μ ^ 4 = 1 := hd.resolve_left hd0
    set β := conj (conj μ * d) with hβ
    have hβn : ‖β‖ = ‖d‖ := by
      rw [hβ, Complex.norm_conj, norm_mul, Complex.norm_conj, hμn, one_mul]
    have hβ0 : β ≠ 0 := by rw [hβ, map_ne_zero]; exact mul_ne_zero (by
      intro h; rw [h, mul_zero] at hμc; exact zero_ne_one hμc) hd0
    set V : ℝ² → ℝ := fun x => (β * U x ^ 4).re with hV
    set κ₃ := 4 * ‖d‖ * (‖d‖ - ‖c‖) with hκ₃
    have hκ₃0 : 0 < κ₃ := by
      have : 0 < ‖d‖ := norm_pos_iff.mpr hd0
      rw [hκ₃]; have : 0 < ‖d‖ - ‖c‖ := by linarith
      positivity
    have hΔ3 : (fun x => V (F x) - V x - (β * (4 * μ ^ 3 * (c * ρ x * U x ^ 4 +
        d * ρ x ^ 3))).re) =O[𝓝 0] fun x => N x ^ 7 := by
      refine (hreO ((E5 h4).const_mul_left β)).congr_left fun x => ?_
      simp only [hV, ← Complex.sub_re, ← mul_sub]
      congr 2
      ring
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ²), (N x / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * N x) ∧
        ‖V (F x) - V x - (β * (4 * μ ^ 3 * (c * ρ x * U x ^ 4 + d * ρ x ^ 3))).re‖ ≤
          (κ₃ / 128) * ‖N x ^ 6‖ :=
      hcomp.and ((hΔ3.trans_isLittleO h67).def (by positivity))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set r' := min r 1 with hr'
    have hr'0 : 0 < r' := lt_min hr one_pos
    have hpt : ∀ y : ℝ², ‖y - 0‖ < r' → (‖y‖ / 2 ≤ ‖U y‖ ∧ ‖U y‖ ≤ 2 * ‖y‖) ∧
        V y + (κ₃ / 128) * ‖y‖ ^ 6 ≤ V (F y) ∧ ‖y‖ ≤ 1 := by
      intro y hy
      rw [sub_zero] at hy
      obtain ⟨⟨h1, h2⟩, h3⟩ := hball (show dist y 0 < r by
        rw [dist_zero_right]; exact hy.trans_le (min_le_left _ _))
      simp only [hN, Real.norm_eq_abs, abs_pow, abs_norm] at h1 h2 h3
      refine ⟨⟨h1, h2⟩, ?_, (hy.trans_le (min_le_right _ _)).le⟩
      have hU6 : ‖y‖ ^ 6 / 64 ≤ ‖U y‖ ^ 6 := by
        have := pow_le_pow_left₀ (by positivity) h1 6
        calc ‖y‖ ^ 6 / 64 = (‖y‖ / 2) ^ 6 := by ring
          _ ≤ ‖U y‖ ^ 6 := this
      have hch := sr_quartic_chetaev μ c d (U y) hμc h4
      have hρy : ρ y = U y * conj (U y) := rfl
      have hκe : 4 * ‖U y‖ ^ 6 * ‖d‖ * (‖d‖ - ‖c‖) = κ₃ * ‖U y‖ ^ 6 := by rw [hκ₃]; ring
      rw [← hρy, ← hβ, hκe] at hch
      have := (abs_le.mp h3).1
      nlinarith [mul_le_mul_of_nonneg_left hU6 hκ₃0.le]
    have hVb : ∀ y : ℝ², ‖y - 0‖ < r' → |V y| ≤ 16 * ‖d‖ * ‖y‖ ^ 4 := by
      intro y hy
      obtain ⟨⟨-, h2⟩, -, -⟩ := hpt y hy
      have hU4 : ‖U y‖ ^ 4 ≤ 16 * ‖y‖ ^ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h2 4
        calc ‖U y‖ ^ 4 ≤ (2 * ‖y‖) ^ 4 := this
          _ = 16 * ‖y‖ ^ 4 := by ring
      calc |V y| ≤ ‖β * U y ^ 4‖ := Complex.abs_re_le_norm _
        _ = ‖d‖ * ‖U y‖ ^ 4 := by rw [norm_mul, norm_pow, hβn]
        _ ≤ ‖d‖ * (16 * ‖y‖ ^ 4) := by gcongr
        _ = 16 * ‖d‖ * ‖y‖ ^ 4 := by ring
    have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    refine unstable_of_add_pow_le (V := V) (B := 16 * ‖d‖)
      (c := κ₃ / (128 * (256 * ‖d‖ ^ 2))) (m := 2) hr'0 (by positivity)
      (fun y hy => ?_) (fun y hy _ => ?_) ?_
    · obtain ⟨-, -, h3⟩ := hpt y hy
      have : ‖y‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) h3
      calc V y ≤ |V y| := le_abs_self _
        _ ≤ 16 * ‖d‖ * ‖y‖ ^ 4 := hVb y hy
        _ ≤ 16 * ‖d‖ * 1 := by gcongr
        _ = 16 * ‖d‖ := mul_one _
    · obtain ⟨-, h2, h3⟩ := hpt y hy
      have hV2 : V y ^ 2 ≤ 256 * ‖d‖ ^ 2 * ‖y‖ ^ 6 := by
        have := hVb y hy
        have h8 : ‖y‖ ^ 8 ≤ ‖y‖ ^ 6 := pow_le_pow_of_le_one (norm_nonneg _) h3 (by norm_num)
        calc V y ^ 2 = |V y| ^ 2 := (sq_abs _).symm
          _ ≤ (16 * ‖d‖ * ‖y‖ ^ 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
          _ = 256 * ‖d‖ ^ 2 * ‖y‖ ^ 8 := by ring
          _ ≤ 256 * ‖d‖ ^ 2 * ‖y‖ ^ 6 := by gcongr
      have hK : κ₃ / (128 * (256 * ‖d‖ ^ 2)) * V y ^ 2 ≤ (κ₃ / 128) * ‖y‖ ^ 6 := by
        calc κ₃ / (128 * (256 * ‖d‖ ^ 2)) * V y ^ 2 ≤
            κ₃ / (128 * (256 * ‖d‖ ^ 2)) * (256 * ‖d‖ ^ 2 * ‖y‖ ^ 6) :=
              mul_le_mul_of_nonneg_left hV2 (by positivity)
          _ = (κ₃ / 128) * ‖y‖ ^ 6 := by field_simp
      linarith
    · obtain ⟨K₀, hK₀⟩ := hUx.bound
      refine exists_re_mul_pow_pos (U := U) (K₀ := K₀) ?_ hβ0 (by norm_num)
      filter_upwards [hK₀] with x hx
      simpa [hN] using hx
  · -- `0 < ℓ₁`, `|c| ≤ |d|`: the Chetaev function `Re(conj(μ̄d) w⁴) + (ℓ₁/2) |w|⁴`
    have hd0 : d ≠ 0 := by
      intro h
      rw [h, norm_zero] at hcd
      have hc0 : c = 0 := norm_le_zero_iff.mp hcd
      have : ℓ = 0 := by rw [hℓ, hc0, mul_zero, Complex.zero_re]
      linarith
    have h4 : μ ^ 4 = 1 := hd.resolve_left hd0
    set β := conj (conj μ * d) with hβ
    have hβn : ‖β‖ = ‖d‖ := by
      rw [hβ, Complex.norm_conj, norm_mul, Complex.norm_conj, hμn, one_mul]
    have hβ0 : β ≠ 0 := by rw [hβ, map_ne_zero]; exact mul_ne_zero (by
      intro h; rw [h, mul_zero] at hμc; exact zero_ne_one hμc) hd0
    set κ₂ := ℓ / 2 with hκ₂
    have hκ₂0 : 0 < κ₂ := by rw [hκ₂]; linarith
    set V : ℝ² → ℝ := fun x => (β * U x ^ 4).re + κ₂ * ‖U x‖ ^ 4 with hV
    have hΔ4 : (fun x => V (F x) - V x - ((β * (4 * μ ^ 3 * (c * ρ x * U x ^ 4 +
        d * ρ x ^ 3))).re + κ₂ * (2 * ρ x * X x).re)) =O[𝓝 0] fun x => N x ^ 7 := by
      refine ((hreO ((E5 h4).const_mul_left β)).add
        ((hreO E4).const_mul_left κ₂)).congr_left fun x => ?_
      have h1 : (ρ' x ^ 2).re = ‖U (F x)‖ ^ 4 := by
        rw [hρ're x, ← Complex.ofReal_pow, Complex.ofReal_re]; ring
      have h2 : (ρ x ^ 2).re = ‖U x‖ ^ 4 := by
        rw [hρre x, ← Complex.ofReal_pow, Complex.ofReal_re]; ring
      simp only [hV, Complex.sub_re, Complex.add_re, mul_sub, mul_add, h1, h2]
      ring
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ²), (N x / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * N x) ∧
        ‖V (F x) - V x - ((β * (4 * μ ^ 3 * (c * ρ x * U x ^ 4 + d * ρ x ^ 3))).re +
          κ₂ * (2 * ρ x * X x).re)‖ ≤ (ℓ ^ 2 / 128) * ‖N x ^ 6‖ :=
      hcomp.and ((hΔ4.trans_isLittleO h67).def (by positivity))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set r' := min r 1 with hr'
    have hr'0 : 0 < r' := lt_min hr one_pos
    have hpt : ∀ y : ℝ², ‖y - 0‖ < r' → 0 < V y → (‖y‖ / 2 ≤ ‖U y‖ ∧ ‖U y‖ ≤ 2 * ‖y‖) ∧
        V y + (ℓ ^ 2 / 128) * ‖y‖ ^ 6 ≤ V (F y) ∧ ‖y‖ ≤ 1 := by
      intro y hy hVy
      rw [sub_zero] at hy
      obtain ⟨⟨h1, h2⟩, h3⟩ := hball (show dist y 0 < r by
        rw [dist_zero_right]; exact hy.trans_le (min_le_left _ _))
      simp only [hN, Real.norm_eq_abs, abs_pow, abs_norm] at h1 h2 h3
      refine ⟨⟨h1, h2⟩, ?_, (hy.trans_le (min_le_right _ _)).le⟩
      have hU6 : ‖y‖ ^ 6 / 64 ≤ ‖U y‖ ^ 6 := by
        have := pow_le_pow_left₀ (by positivity) h1 6
        calc ‖y‖ ^ 6 / 64 = (‖y‖ / 2) ^ 6 := by ring
          _ ≤ ‖U y‖ ^ 6 := this
      have hch := sr_quartic_chetaev μ c d (U y) hμc h4
      have hρX := sr_quartic_rhoX μ c d (U y)
      have hρy : ρ y = U y * conj (U y) := rfl
      have hXy : X y = (μ * conj c + conj μ * c) * (U y * conj (U y)) ^ 2 +
          μ * conj d * U y ^ 4 + conj μ * d * conj (U y) ^ 4 := rfl
      rw [← hρy, ← hβ] at hch
      rw [← hρy, ← hXy, ← hβ, ← hℓ] at hρX
      have hVy' : -(κ₂ * ‖U y‖ ^ 4) < (β * U y ^ 4).re := by
        simp only [hV] at hVy; linarith
      have hd1 : 0 ≤ ‖d‖ - ‖c‖ := by linarith
      have hw2 : 0 ≤ ‖U y‖ ^ 2 := by positivity
      have key : ℓ ^ 2 * ‖U y‖ ^ 6 ≤ (β * (4 * μ ^ 3 * (c * ρ y * U y ^ 4 +
          d * ρ y ^ 3))).re + κ₂ * (2 * ρ y * X y).re := by
        have e1 : 0 ≤ 4 * ‖U y‖ ^ 6 * ‖d‖ * (‖d‖ - ‖c‖) := by positivity
        have e2 : κ₂ * (4 * ‖U y‖ ^ 2) * (-(κ₂ * ‖U y‖ ^ 4)) ≤
            κ₂ * (4 * ‖U y‖ ^ 2) * (β * U y ^ 4).re :=
          mul_le_mul_of_nonneg_left hVy'.le (by positivity)
        have e3 : ℓ ^ 2 * ‖U y‖ ^ 6 = 4 * κ₂ * ℓ * ‖U y‖ ^ 6 -
            κ₂ * (4 * ‖U y‖ ^ 2) * (κ₂ * ‖U y‖ ^ 4) := by rw [hκ₂]; ring
        rw [hρX]
        nlinarith [hch, e1, e2, e3]
      have := (abs_le.mp h3).1
      have hl2 : 0 ≤ ℓ ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hU6 hl2]
    have hVb : ∀ y : ℝ², ‖y - 0‖ < r' → |V y| ≤ 16 * (‖d‖ + κ₂) * ‖y‖ ^ 4 := by
      intro y hy
      rw [sub_zero] at hy
      obtain ⟨⟨-, h2⟩, -⟩ := hball (show dist y 0 < r by
        rw [dist_zero_right]; exact hy.trans_le (min_le_left _ _))
      simp only [hN] at h2
      have hU4 : ‖U y‖ ^ 4 ≤ 16 * ‖y‖ ^ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h2 4
        calc ‖U y‖ ^ 4 ≤ (2 * ‖y‖) ^ 4 := this
          _ = 16 * ‖y‖ ^ 4 := by ring
      have hre : |(β * U y ^ 4).re| ≤ ‖d‖ * ‖U y‖ ^ 4 := by
        calc |(β * U y ^ 4).re| ≤ ‖β * U y ^ 4‖ := Complex.abs_re_le_norm _
          _ = ‖d‖ * ‖U y‖ ^ 4 := by rw [norm_mul, norm_pow, hβn]
      calc |V y| ≤ |(β * U y ^ 4).re| + |κ₂ * ‖U y‖ ^ 4| := abs_add_le _ _
        _ ≤ ‖d‖ * ‖U y‖ ^ 4 + κ₂ * ‖U y‖ ^ 4 := by
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ κ₂ * ‖U y‖ ^ 4)]; linarith
        _ = (‖d‖ + κ₂) * ‖U y‖ ^ 4 := by ring
        _ ≤ (‖d‖ + κ₂) * (16 * ‖y‖ ^ 4) := by gcongr
        _ = 16 * (‖d‖ + κ₂) * ‖y‖ ^ 4 := by ring
    refine unstable_of_add_pow_le (V := V) (B := 16 * (‖d‖ + κ₂))
      (c := (ℓ ^ 2 / 128) / (256 * (‖d‖ + κ₂) ^ 2)) (m := 2) hr'0
      (div_pos (by positivity) (by positivity)) (fun y hy => ?_) (fun y hy hVy => ?_) ?_
    · have hy' := hy
      rw [sub_zero] at hy'
      have h3 : ‖y‖ ≤ 1 := (hy'.trans_le (min_le_right _ _)).le
      have : ‖y‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) h3
      calc V y ≤ |V y| := le_abs_self _
        _ ≤ 16 * (‖d‖ + κ₂) * ‖y‖ ^ 4 := hVb y hy
        _ ≤ 16 * (‖d‖ + κ₂) * 1 := by gcongr
        _ = 16 * (‖d‖ + κ₂) := mul_one _
    · obtain ⟨-, h2, h3⟩ := hpt y hy hVy
      have hV2 : V y ^ 2 ≤ 256 * (‖d‖ + κ₂) ^ 2 * ‖y‖ ^ 6 := by
        have := hVb y hy
        have h8 : ‖y‖ ^ 8 ≤ ‖y‖ ^ 6 := pow_le_pow_of_le_one (norm_nonneg _) h3 (by norm_num)
        calc V y ^ 2 = |V y| ^ 2 := (sq_abs _).symm
          _ ≤ (16 * (‖d‖ + κ₂) * ‖y‖ ^ 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
          _ = 256 * (‖d‖ + κ₂) ^ 2 * ‖y‖ ^ 8 := by ring
          _ ≤ 256 * (‖d‖ + κ₂) ^ 2 * ‖y‖ ^ 6 := by gcongr
      have hK : (ℓ ^ 2 / 128) / (256 * (‖d‖ + κ₂) ^ 2) * V y ^ 2 ≤ (ℓ ^ 2 / 128) * ‖y‖ ^ 6 := by
        calc (ℓ ^ 2 / 128) / (256 * (‖d‖ + κ₂) ^ 2) * V y ^ 2 ≤
            (ℓ ^ 2 / 128) / (256 * (‖d‖ + κ₂) ^ 2) * (256 * (‖d‖ + κ₂) ^ 2 * ‖y‖ ^ 6) :=
              mul_le_mul_of_nonneg_left hV2 (div_nonneg (by positivity) (by positivity))
          _ = (ℓ ^ 2 / 128) * ‖y‖ ^ 6 := by field_simp
      linarith
    · obtain ⟨K₀, hK₀⟩ := hUx.bound
      intro δ hδ
      obtain ⟨y, hy, hpos⟩ := exists_re_mul_pow_pos (U := U) (K₀ := K₀) (by
        filter_upwards [hK₀] with x hx
        simpa [hN] using hx) hβ0 (k := 4) (by norm_num) δ hδ
      refine ⟨y, hy, ?_⟩
      simp only [hV]
      have : 0 ≤ κ₂ * ‖U y‖ ^ 4 := by positivity
      linarith

set_option maxHeartbeats 2000000 in
/-- **A planar map in the resonant normal form decides by `c` and `d`.** Under the expansion
`‖cplx (F x) − nsJet μ g (cplx x)‖ ≤ K ‖x‖⁴` and the equations of `Map.nf_identity` (with `d = 0` or
`μ⁴ = 1`), the verdicts of `cubic_core` hold for `F`, with the two-sided algebraic rate
`‖Fᵏ y‖² ≍ ‖y‖²/(1 + k‖y‖²)` in the stable case. -/
@[tmio T, powerlib_foundation] theorem resonant_planar {F : ℝ² → ℝ²} {μ c d : ℂ}
    (hμ : ‖μ‖ = 1) {g h : ℕ → ℕ → ℂ} {K ρ : ℝ} (hρ : 0 < ρ)
    (hF : ∀ x : ℝ², ‖x‖ ≤ ρ → ‖cplx (F x) - nsJet μ g (cplx x)‖ ≤ K * ‖x‖ ^ 4)
    (hd : d = 0 ∨ μ ^ 4 = 1)
    (E20 : h 2 0 * (μ ^ 2 - μ) = g 2 0) (E11 : h 1 1 * (μ * conj μ - μ) = g 1 1)
    (E02 : h 0 2 * (conj μ ^ 2 - μ) = g 0 2)
    (E30 : h 3 0 * (μ ^ 3 - μ) = g 3 0 - 2 * μ * h 2 0 * g 2 0 - μ * h 1 1 * conj (g 0 2))
    (E12 : h 1 2 * (μ * conj μ ^ 2 - μ) = g 1 2 - 2 * μ * h 2 0 * g 0 2 -
      μ * h 1 1 * conj (g 2 0) - conj μ * h 1 1 * g 1 1 - 2 * conj μ * h 0 2 * conj (g 1 1))
    (E03 : h 0 3 * (conj μ ^ 3 - μ) = g 0 3 - conj μ * h 1 1 * g 0 2 -
      2 * conj μ * h 0 2 * conj (g 2 0) - d)
    (Ec : g 2 1 - 2 * μ * h 2 0 * g 1 1 - μ * h 1 1 * conj (g 1 1) - conj μ * h 1 1 * g 2 0 -
      2 * conj μ * h 0 2 * conj (g 0 2) = c) :
    (‖d‖ < ‖c‖ → (conj μ * c).re < 0 → LocalAsymptoticStable F 0 ∧
        ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ y : ℝ², ‖y‖ < δ → ∀ k : ℕ,
          ‖F^[k] y‖ ^ 2 * (1 + A * k * ‖y‖ ^ 2) ≤ B * ‖y‖ ^ 2 ∧
          ‖y‖ ^ 2 ≤ B * ‖F^[k] y‖ ^ 2 * (1 + B * k * ‖y‖ ^ 2)) ∧
      (‖d‖ < ‖c‖ → 0 < (conj μ * c).re → Unstable F 0) ∧
      (‖c‖ < ‖d‖ → Unstable F 0) ∧
      (0 < (conj μ * c).re → ‖c‖ ≤ ‖d‖ → Unstable F 0) := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have key := nf_residual E20 E11 E02 E30 E12 E03 Ec
  set N : ℝ² → ℝ := fun x => ‖x‖ with hN
  have hN0 : Tendsto N (𝓝 0) (𝓝 0) := by simpa [hN] using (continuous_norm (E := ℝ²)).tendsto 0
  have hN1 : N =O[𝓝 0] fun _ => (1 : ℝ) := hN0.isBigO_one ℝ
  have hcx : (fun x : ℝ² => cplx x) =O[𝓝 0] N :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by simp [hN, norm_cplx])
  have hcx0 : Tendsto cplx (𝓝 0) (𝓝 0) := hcx.trans_tendsto hN0
  have hp1 : ∀ j : ℕ, 1 ≤ j → (fun x => N x ^ j) =O[𝓝 0] N := fun j hj =>
    (isBigO_pow_of_isBigO_one hN1 hj).congr_right fun x => pow_one _
  have hab : (fun x : ℝ² => cplx (F x) - nsJet μ g (cplx x)) =O[𝓝 0] fun x => N x ^ 4 := by
    refine IsBigO.of_bound K ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ²) hρ] with x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    simpa [hN] using hF x hx
  have hJ : (fun x : ℝ² => nsJet μ g (cplx x)) =O[𝓝 0] N :=
    (((isBigO_nsJet_sub μ g hcx hN1).trans (hp1 2 (by norm_num))).add
      (hcx.const_mul_left μ)).congr_left
      fun x => sub_add_cancel _ _
  have hFx : (fun x : ℝ² => cplx (F x)) =O[𝓝 0] N :=
    ((hab.trans (hp1 4 (by norm_num))).add hJ).congr_left fun x => sub_add_cancel _ _
  set U : ℝ² → ℂ := fun x => nfChange h (cplx x) with hU
  have hD : (fun x => U (F x) - (μ * U x + c * U x ^ 2 * conj (U x) + d * conj (U x) ^ 3))
      =O[𝓝 0] fun x => N x ^ 4 := by
    have h1 := isBigO_nfChange_sub h hFx hJ hN1 hab
    have h2 : (fun x => nfChange h (nsJet μ g (cplx x)) - (μ * nfChange h (cplx x) +
        c * nfChange h (cplx x) ^ 2 * conj (nfChange h (cplx x)) +
        d * conj (nfChange h (cplx x)) ^ 3)) =O[𝓝 0] fun x => N x ^ 4 :=
      (key.comp_tendsto hcx0).congr_right fun x => by simp [hN, norm_cplx]
    refine (h1.add h2).congr_left fun x => ?_
    simp only [hU]; ring
  have hUx : (fun x => U x - cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2 := isBigO_nfChange_sub_self h hcx hN1
  exact cubic_core hμc hd hUx hD hFx

/-- **The Neimark–Sacker normal form decides a planar map.** Let `F : ℝ² → ℝ²` have, in the
complex coordinate `z = x₀ + i x₁` (`cplx`), the expansion
`F(z) = μ z + g₂₀ z² + g₁₁ z z̄ + g₀₂ z̄² + g₃₀ z³ + g₂₁ z² z̄ + g₁₂ z z̄² + g₀₃ z̄³ + O(|z|⁴)`
(`‖cplx (F x) − nsJet μ g (cplx x)‖ ≤ K ‖x‖⁴` on `‖x‖ ≤ ρ`) with `|μ| = 1` and no strong
resonance, `μᵏ ≠ 1` for `k = 1, …, 4`. With the first Lyapunov coefficient
`ℓ₁ = Re(μ̄ c₁)`, `c₁ = nsCoeff μ g`: `ℓ₁ < 0` ⇒ `0` is locally asymptotically stable;
`ℓ₁ > 0` ⇒ unstable. The near-identity change `w = z − ψ₂(z) − ψ₃(z)` removes the nonresonant
quadratic and cubic terms (`exists_nf`), and the verdict is `resonant_planar` at `d = 0`
(`|w|²` decreases (increases) by `|2ℓ₁| |w|⁴ + O(|w|⁵)` per step). -/
@[tmio T, powerlib_foundation] theorem neimarkSacker_planar {F : ℝ² → ℝ²} {μ : ℂ}
    (hμ : ‖μ‖ = 1) (hres : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → μ ^ k ≠ 1) {g : ℕ → ℕ → ℂ} {K ρ : ℝ}
    (hρ : 0 < ρ) (hF : ∀ x : ℝ², ‖x‖ ≤ ρ → ‖cplx (F x) - nsJet μ g (cplx x)‖ ≤ K * ‖x‖ ^ 4) :
    ((conj μ * nsCoeff μ g).re < 0 → LocalAsymptoticStable F 0) ∧
      (0 < (conj μ * nsCoeff μ g).re → Unstable F 0) := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  obtain ⟨h, E20, E11, E02, E30, E12, E03, Ec⟩ := exists_nf μ g hμc (hres 2 (by norm_num)
    (by norm_num)) (hres 3 (by norm_num) (by norm_num)) (hres 4 (by norm_num) (by norm_num))
  have H := resonant_planar (d := 0) hμ hρ hF (Or.inl rfl) E20 E11 E02 E30 E12
    (by rw [sub_zero]; exact E03) Ec
  have hc : (conj μ * nsCoeff μ g).re ≠ 0 → ‖(0 : ℂ)‖ < ‖nsCoeff μ g‖ := fun hl => by
    rw [norm_zero, norm_pos_iff]
    rintro h0
    rw [h0, mul_zero, Complex.zero_re] at hl
    exact hl rfl
  exact ⟨fun hl => (H.1 (hc hl.ne) hl).1, fun hl => H.2.1 (hc hl.ne') hl⟩

end Planar

/-! ## The multipliers decide nothing, and `c₁ = 0` decides nothing -/

section Examples

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The rotation `z ↦ μ z` of the plane, as a continuous linear map; for `|μ| = 1` its
eigenvalues (the multipliers of a fixed point with this derivative) are `μ` and `μ̄`. -/
def rotCLM (μ : ℂ) : ℝ² →L[ℝ] ℝ² :=
  (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv : ℂ →L[ℝ] ℝ²).comp
    ((μ • ContinuousLinearMap.id ℝ ℂ).comp
      (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv : ℝ² →L[ℝ] ℂ))

@[tmio T, powerlib_foundation] theorem rotCLM_apply (μ : ℂ) (x : ℝ²) :
    rotCLM μ x = ofCplx (μ * cplx x) := rfl

/-- The radial perturbations of the rotation, `z ↦ μ z φ(|z|)`. -/
def nsExample (μ : ℂ) (φ : ℝ → ℝ) (x : ℝ²) : ℝ² := ofCplx (μ * cplx x * (φ ‖x‖ : ℂ))

/-- The maps `z ↦ μ z (1 + j|z|² + σ|z|⁴)`: `c₁ = jμ`, `Re(μ̄ c₁) = 0`, `d = 0`. At `σ = ∓1` the
first coefficient decides nothing (`ns_lyapunov_zero_undecided`,
`theorem/Map/StrongResonance.lean`); at `σ = −1/4` the second coefficient `Re(μ̄ c₂) < 0` does not
give stability (`NeimarkSackerHigher.ns_second_coeff_correction`). -/
def nsZeroExample (μ : ℂ) (σ : ℝ) (x : ℝ²) : ℝ² :=
  ofCplx (μ * cplx x * (1 + Complex.I * ((‖x‖ ^ 2 : ℝ) : ℂ) + (σ : ℂ) * ((‖x‖ ^ 4 : ℝ) : ℂ)))

@[tmio T, powerlib_foundation] theorem norm_nsExample {μ : ℂ} (hμ : ‖μ‖ = 1) (φ : ℝ → ℝ)
    (x : ℝ²) : ‖nsExample μ φ x‖ = ‖x‖ * |φ ‖x‖| := by
  rw [nsExample, norm_ofCplx, norm_mul, norm_mul, hμ, norm_cplx, Complex.norm_real,
    Real.norm_eq_abs, one_mul]

/-- Every radial perturbation `φ(s) = 1 + O(s²)` has the derivative `rotCLM μ` at `0`. -/
@[tmio T, powerlib_foundation] theorem hasFDerivAt_nsExample {μ : ℂ} (hμ : ‖μ‖ = 1)
    {φ : ℝ → ℝ} {C : ℝ} (hφ : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |φ s - 1| ≤ C * s ^ 2) :
    HasFDerivAt (nsExample μ φ) (rotCLM μ) 0 := by
  have h0 : nsExample μ φ 0 = 0 := by
    simp [nsExample, cplx, ofCplx]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun x : ℝ² => nsExample μ φ (0 + x) - nsExample μ φ 0 - rotCLM μ x) =O[𝓝 0]
      fun x => ‖x‖ ^ 3 := by
    refine IsBigO.of_bound C ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ²) one_pos] with x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [zero_add, h0, sub_zero, rotCLM_apply, nsExample,
      show ofCplx (μ * cplx x * ↑(φ ‖x‖)) - ofCplx (μ * cplx x) =
        ofCplx (μ * cplx x * ↑(φ ‖x‖) - μ * cplx x) from
        (map_sub Complex.orthonormalBasisOneI.repr _ _).symm, norm_ofCplx,
      ← mul_sub_one, norm_mul, norm_mul, hμ, norm_cplx, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖x‖ ^ 3)]
    have h1 : ‖((φ ‖x‖ : ℝ) : ℂ) - 1‖ = |φ ‖x‖ - 1| := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [h1]
    calc ‖x‖ * |φ ‖x‖ - 1| ≤ ‖x‖ * (C * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hφ _ (norm_nonneg x) hx) (norm_nonneg x)
      _ = C * ‖x‖ ^ 3 := by ring
  exact hO.trans_isLittleO (isLittleO_norm_pow_id (by norm_num))

/-- **The multipliers decide nothing.** The maps `F_c(z) = μ z (1 + c |z|²)`, `|μ| = 1`, all
have the derivative `rotCLM μ` at the fixed point `0` (the multipliers `μ, μ̄`), and: `c = −1`
gives local asymptotic stability, `c = 1` instability, `c = 0` (the rotation) Lyapunov stability
without attraction. Their first Lyapunov coefficient is `Re(μ̄ c₁) = c`. -/
@[tmio T, powerlib_foundation] theorem ns_multipliers_do_not_decide {μ : ℂ} (hμ : ‖μ‖ = 1) :
    (∀ c : ℝ, HasFDerivAt (nsExample μ fun s => 1 + c * s ^ 2) (rotCLM μ) 0) ∧
      LocalAsymptoticStable (nsExample μ fun s => 1 + -1 * s ^ 2) 0 ∧
      Unstable (nsExample μ fun s => 1 + 1 * s ^ 2) 0 ∧
      LyapunovStable (nsExample μ fun s => 1 + 0 * s ^ 2) 0 ∧
      ¬ LocalAsymptoticStable (nsExample μ fun s => 1 + 0 * s ^ 2) 0 := by
  refine ⟨fun c => hasFDerivAt_nsExample hμ (C := |c|) fun s _ _ => by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ 2)],
    ?_, ?_, ?_, ?_⟩
  · refine localAsymptoticStable_of_norm_le_sub_pow (r := 1) (c := 1) (m := 3) one_pos one_pos
      (by norm_num) fun y hy => ?_
    rw [sub_zero] at hy ⊢
    rw [sub_zero, norm_nsExample hμ]
    have h1 : 0 ≤ 1 + -1 * ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    rw [abs_of_nonneg h1]
    ring_nf
    exact le_rfl
  · refine unstable_of_norm_add_pow_le (by norm_num) (r := 1) (c := 1) (m := 3) one_pos one_pos
      fun y _ => ?_
    rw [sub_zero, sub_zero, norm_nsExample hμ, abs_of_nonneg (by positivity)]
    ring_nf
    exact le_rfl
  · intro ε hε
    refine ⟨ε, hε, fun y hy k => ?_⟩
    have hk : ∀ k : ℕ, ‖(nsExample μ fun s => 1 + 0 * s ^ 2)^[k] y‖ = ‖y‖ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', norm_nsExample hμ, ih]
        simp
    rw [sub_zero] at hy ⊢
    rw [hk]; exact hy
  · rintro ⟨-, c₀, hc₀, hatt⟩
    set y : ℝ² := EuclideanSpace.single 0 (c₀ / 2) with hy
    have hny : ‖y‖ = c₀ / 2 := by simp [hy, hc₀.le]
    have hk : ∀ k : ℕ, ‖(nsExample μ fun s => 1 + 0 * s ^ 2)^[k] y‖ = ‖y‖ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', norm_nsExample hμ, ih]
        simp
    have hlim := (hatt y (by rw [sub_zero, hny]; linarith)).norm
    simp only [hk, norm_zero] at hlim
    have := tendsto_nhds_unique hlim tendsto_const_nhds
    rw [hny] at this
    linarith

/-- **`c₁ = 0` decides nothing.** The maps `F_∓(z) = μ z (1 ∓ |z|⁴)`, `|μ| = 1`, have the same
Taylor polynomial `μ z` to third order (`nsJet μ 0`, so `c₁ = nsCoeff μ 0 = 0`), with remainder
`|z|⁵ ≤ |z|⁴` on `|z| ≤ 1`, and `F₋` is locally asymptotically stable while `F₊` is unstable:
the hypothesis `ℓ₁ ≠ 0` of `neimarkSacker_planar` cannot be dropped. -/
@[tmio T, powerlib_foundation] theorem ns_coeff_zero_undecided {μ : ℂ} (hμ : ‖μ‖ = 1) :
    nsCoeff μ (fun _ _ => 0) = 0 ∧
      (∀ x : ℝ², ‖x‖ ≤ 1 → ‖cplx (nsExample μ (fun s => 1 - s ^ 4) x) -
        nsJet μ (fun _ _ => 0) (cplx x)‖ ≤ 1 * ‖x‖ ^ 4) ∧
      (∀ x : ℝ², ‖x‖ ≤ 1 → ‖cplx (nsExample μ (fun s => 1 + s ^ 4) x) -
        nsJet μ (fun _ _ => 0) (cplx x)‖ ≤ 1 * ‖x‖ ^ 4) ∧
      LocalAsymptoticStable (nsExample μ fun s => 1 - s ^ 4) 0 ∧
      Unstable (nsExample μ fun s => 1 + s ^ 4) 0 := by
  have hjet : ∀ (σ : ℝ) (x : ℝ²), |σ| = 1 → ‖x‖ ≤ 1 →
      ‖cplx (nsExample μ (fun s => 1 + σ * s ^ 4) x) - nsJet μ (fun _ _ => 0) (cplx x)‖ ≤
        1 * ‖x‖ ^ 4 := fun σ x hσ hx => by
    rw [nsExample, cplx_ofCplx]
    simp only [nsJet, zero_mul, add_zero]
    have e : μ * cplx x * ((1 + σ * ‖x‖ ^ 4 : ℝ) : ℂ) - μ * cplx x =
        μ * cplx x * ((σ * ‖x‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
    rw [e, norm_mul, norm_mul, hμ, norm_cplx, Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖x‖ ^ 4)]
    have : ‖x‖ ^ 5 ≤ ‖x‖ ^ 4 := pow_le_pow_of_le_one (norm_nonneg x) hx (by norm_num)
    nlinarith [norm_nonneg x]
  refine ⟨by simp [nsCoeff], fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · have := hjet (-1) x (by norm_num) hx
    simpa [sub_eq_add_neg] using this
  · simpa using hjet 1 x (by norm_num) hx
  · refine localAsymptoticStable_of_norm_le_sub_pow (r := 1) (c := 1) (m := 5) one_pos one_pos
      (by norm_num) fun y hy => ?_
    rw [sub_zero] at hy ⊢
    rw [sub_zero, norm_nsExample hμ]
    have h1 : 0 ≤ 1 - ‖y‖ ^ 4 := by
      have : ‖y‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg y) hy.le
      linarith
    rw [abs_of_nonneg h1]
    ring_nf
    exact le_rfl
  · refine unstable_of_norm_add_pow_le (by norm_num) (r := 1) (c := 1) (m := 5) one_pos one_pos
      fun y _ => ?_
    rw [sub_zero, sub_zero, norm_nsExample hμ, abs_of_nonneg (by positivity)]
    ring_nf
    exact le_rfl

end Examples

end powerlib.Map
