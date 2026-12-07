import theorem.Periodic.CriticalMultiplier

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
  coefficient, `0` here) (all also used by `theorem/Map/StrongResonance.lean`).
* `localAsymptoticStable_of_lyapunov_pow`: a Lyapunov function `V ≍ ‖y‖²` with
  `V(F y) ≤ V(y) − c V(y)^p` (`p ≥ 1`) gives local asymptotic stability.
* **`neimarkSacker_planar`**: `Re(μ̄ c₁) < 0` ⇒ locally asymptotically stable; `> 0` ⇒ unstable.
* Counterexamples: `rotCLM`, `rotCLM_apply`, `nsExample`, `norm_nsExample`,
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

/-- `|μ w + c w² w̄|² = |w|² (1 + 2 Re(μ̄ c) |w|² + |c|² |w|⁴)` for `|μ| = 1`. -/
@[tmio T, powerlib_foundation] private theorem norm_sq_nf {μ : ℂ} (hμ : μ * conj μ = 1)
    (c w : ℂ) : ‖μ * w + c * w ^ 2 * conj w‖ ^ 2 =
      ‖w‖ ^ 2 * (1 + 2 * (conj μ * c).re * ‖w‖ ^ 2 + ‖c‖ ^ 2 * (‖w‖ ^ 2) ^ 2) := by
  have hs : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e : μ * w + c * w ^ 2 * conj w = w * (μ + c * ((‖w‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← hs]; ring
  have hμ1 : ‖μ‖ ^ 2 = 1 := by
    have h0 : (Complex.normSq μ : ℂ) = 1 := by rw [← Complex.mul_conj]; exact hμ
    have h1 : Complex.normSq μ = 1 := by exact_mod_cast h0
    rw [Complex.sq_norm]; exact h1
  have hre : (μ * conj (c * ((‖w‖ ^ 2 : ℝ) : ℂ))).re = (conj μ * c).re * ‖w‖ ^ 2 := by
    rw [map_mul, Complex.conj_ofReal, ← mul_assoc, Complex.re_mul_ofReal]
    congr 1
    rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
  have hX : ‖μ + c * ((‖w‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 =
      1 + 2 * (conj μ * c).re * ‖w‖ ^ 2 + ‖c‖ ^ 2 * (‖w‖ ^ 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal,
      ← Complex.sq_norm, ← Complex.sq_norm, hμ1, hre]
    ring
  rw [e, norm_mul, mul_pow, hX]

variable {Z : Type*} {l : Filter Z}

/-- A monomial `C uᵃ ūᵇ` of a function `u = O(g)` is `O(g^{a+b})`. -/
@[tmio T, powerlib_foundation] theorem isBigO_monomial_conj {u : Z → ℂ} {g : Z → ℝ}
    (hu : u =O[l] g) (a b : ℕ) (C : ℂ) :
    (fun z => C * u z ^ a * conj (u z) ^ b) =O[l] fun z => g z ^ (a + b) :=
  (((hu.pow a).const_mul_left C).mul ((isBigO_conj hu).pow b)).congr_right fun z => by ring

/-- The Taylor polynomial of a function `u = O(g)` with `g = O(1)` is `O(g)`. -/
@[tmio T, powerlib_foundation] private theorem isBigO_nsJet (μ : ℂ) (g' : ℕ → ℕ → ℂ)
    {u : Z → ℂ} {g : Z → ℝ} (hu : u =O[l] g) (hg : g =O[l] fun _ => (1 : ℝ)) :
    (fun z => nsJet μ g' (u z)) =O[l] g := by
  have hp : ∀ j, 1 ≤ j → (fun z => g z ^ j) =O[l] g := fun j hj => by
    have := (hg.pow (j - 1)).mul (isBigO_refl g l)
    refine (this.congr_left fun z => ?_).congr_right fun z => ?_
    · rw [← pow_succ, Nat.sub_add_cancel hj]
    · simp
  have e := (((((((hu.const_mul_left μ).add
    ((isBigO_monomial_conj hu 2 0 (g' 2 0)).trans (hp 2 (by norm_num)))).add
    ((isBigO_monomial_conj hu 1 1 (g' 1 1)).trans (hp 2 (by norm_num)))).add
    ((isBigO_monomial_conj hu 0 2 (g' 0 2)).trans (hp 2 (by norm_num)))).add
    ((isBigO_monomial_conj hu 3 0 (g' 3 0)).trans (hp 3 (by norm_num)))).add
    ((isBigO_monomial_conj hu 2 1 (g' 2 1)).trans (hp 3 (by norm_num)))).add
    ((isBigO_monomial_conj hu 1 2 (g' 1 2)).trans (hp 3 (by norm_num)))).add
    ((isBigO_monomial_conj hu 0 3 (g' 0 3)).trans (hp 3 (by norm_num)))
  refine e.congr_left fun z => ?_
  simp only [nsJet]; ring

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

/-- **The Neimark–Sacker normal form decides a planar map.** Let `F : ℝ² → ℝ²` have, in the
complex coordinate `z = x₀ + i x₁` (`cplx`), the expansion
`F(z) = μ z + g₂₀ z² + g₁₁ z z̄ + g₀₂ z̄² + g₃₀ z³ + g₂₁ z² z̄ + g₁₂ z z̄² + g₀₃ z̄³ + O(|z|⁴)`
(`‖cplx (F x) − nsJet μ g (cplx x)‖ ≤ K ‖x‖⁴` on `‖x‖ ≤ ρ`) with `|μ| = 1` and no strong
resonance, `μᵏ ≠ 1` for `k = 1, …, 4`. With the first Lyapunov coefficient
`ℓ₁ = Re(μ̄ c₁)`, `c₁ = nsCoeff μ g`: `ℓ₁ < 0` ⇒ `0` is locally asymptotically stable;
`ℓ₁ > 0` ⇒ unstable. The near-identity change `w = z − ψ₂(z) − ψ₃(z)` removes the nonresonant
quadratic and cubic terms (`exists_nf`), and `|w|²` decreases (increases) by
`|2ℓ₁| |w|⁴ + O(|w|⁵)` per step. -/
@[tmio T, powerlib_foundation] theorem neimarkSacker_planar {F : ℝ² → ℝ²} {μ : ℂ}
    (hμ : ‖μ‖ = 1) (hres : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → μ ^ k ≠ 1) {g : ℕ → ℕ → ℂ} {K ρ : ℝ}
    (hρ : 0 < ρ) (hF : ∀ x : ℝ², ‖x‖ ≤ ρ → ‖cplx (F x) - nsJet μ g (cplx x)‖ ≤ K * ‖x‖ ^ 4) :
    ((conj μ * nsCoeff μ g).re < 0 → LocalAsymptoticStable F 0) ∧
      (0 < (conj μ * nsCoeff μ g).re → Unstable F 0) := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  obtain ⟨h, E20, E11, E02, E30, E12, E03, Ec⟩ := exists_nf μ g hμc (hres 2 (by norm_num)
    (by norm_num)) (hres 3 (by norm_num) (by norm_num)) (hres 4 (by norm_num) (by norm_num))
  set c := nsCoeff μ g with hcdef
  set l₁ := (conj μ * c).re with hl₁
  have key := nf_residual (d := 0) E20 E11 E02 E30 E12 (by rw [sub_zero]; exact E03) Ec
  simp only [zero_mul, add_zero] at key
  -- the coordinate and the norm
  set N : ℝ² → ℝ := fun x => ‖x‖ with hN
  have hN0 : Tendsto N (𝓝 0) (𝓝 0) := by simpa [hN] using (continuous_norm (E := ℝ²)).tendsto 0
  have hN1 : N =O[𝓝 0] fun _ => (1 : ℝ) := hN0.isBigO_one ℝ
  have hcx : (fun x : ℝ² => cplx x) =O[𝓝 0] N :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by simp [hN, norm_cplx])
  have hcx0 : Tendsto cplx (𝓝 0) (𝓝 0) := hcx.trans_tendsto hN0
  -- the map in the coordinate
  have hab : (fun x : ℝ² => cplx (F x) - nsJet μ g (cplx x)) =O[𝓝 0] fun x => N x ^ 4 := by
    refine IsBigO.of_bound K ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ²) hρ] with x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    simpa [hN] using hF x hx
  have hb := isBigO_nsJet μ g hcx hN1
  have h4 : (fun x => N x ^ 4) =O[𝓝 0] N :=
    (Dynamics.isBigO_pow_of_tendsto hN0 (by norm_num : 1 ≤ 4)).congr_right fun x => pow_one _
  have ha : (fun x : ℝ² => cplx (F x)) =O[𝓝 0] N :=
    ((hab.trans h4).add hb).congr_left fun x => sub_add_cancel _ _
  -- the coordinate `w = Φ(z)` and its step
  set U : ℝ² → ℂ := fun x => nfChange h (cplx x) with hU
  have hD : (fun x => U (F x) - (μ * U x + c * U x ^ 2 * conj (U x))) =O[𝓝 0]
      fun x => N x ^ 4 := by
    have h1 := isBigO_nfChange_sub h ha hb hN1 hab
    have h2 : (fun x => nfChange h (nsJet μ g (cplx x)) - (μ * nfChange h (cplx x) +
        c * nfChange h (cplx x) ^ 2 * conj (nfChange h (cplx x)))) =O[𝓝 0]
        fun x => N x ^ 4 := (key.comp_tendsto hcx0).congr_right fun x => by
      simp [hN, norm_cplx]
    refine (h1.add h2).congr_left fun x => ?_
    simp only [hU]; ring
  have hUx : (fun x => U x - cplx x) =O[𝓝 0] fun x => N x ^ 2 :=
    isBigO_nfChange_sub_self h hcx hN1
  have hUO : U =O[𝓝 0] N := (hcx.add (hUx.trans ((Dynamics.isBigO_pow_of_tendsto hN0
    (by norm_num : 1 ≤ 2)).congr_right fun x => pow_one _))).congr_left fun x => by ring
  have hGO : (fun x => μ * U x + c * U x ^ 2 * conj (U x)) =O[𝓝 0] N := by
    have e1 := hUO.const_mul_left μ
    have e2 := (((hUO.pow 2).const_mul_left c).mul (isBigO_conj hUO)).trans
      ((Dynamics.isBigO_pow_of_tendsto hN0 (by norm_num : 1 ≤ 3)).congr' (Eventually.of_forall
        fun x => by ring) (Eventually.of_forall fun x => pow_one _))
    exact (e1.add e2).congr_left fun x => rfl
  have hUF : (fun x => U (F x)) =O[𝓝 0] N :=
    ((hD.trans h4).add hGO).congr_left fun x => sub_add_cancel _ _
  -- the squared coordinate `V = |w|²` and its one-step law
  have hR : (fun x => ‖U (F x)‖ ^ 2 - (‖U x‖ ^ 2 + 2 * l₁ * (‖U x‖ ^ 2) ^ 2)) =O[𝓝 0]
      fun x => N x ^ 5 := by
    have hsq : (fun x => ‖U (F x)‖ ^ 2 - ‖μ * U x + c * U x ^ 2 * conj (U x)‖ ^ 2) =O[𝓝 0]
        fun x => N x ^ 4 * N x := by
      refine IsBigO.trans ?_ (hD.norm_left.mul (hUF.norm_left.add hGO.norm_left))
      refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
      rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      set p := U (F x)
      set q := μ * U x + c * U x ^ 2 * conj (U x)
      have e : ‖p‖ ^ 2 - ‖q‖ ^ 2 = (‖p‖ - ‖q‖) * (‖p‖ + ‖q‖) := by ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖p‖ + ‖q‖)]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le p q) (by positivity)
    have hc3 : (fun x => ‖c‖ ^ 2 * (‖U x‖ ^ 2) ^ 3) =O[𝓝 0] fun x => N x ^ 5 :=
      (((hUO.norm_left.pow 6).const_mul_left (‖c‖ ^ 2)).trans
        (Dynamics.isBigO_pow_of_tendsto hN0 (by norm_num : 5 ≤ 6))).congr_left
        fun x => by ring
    have hsq' : (fun x => ‖U (F x)‖ ^ 2 - ‖μ * U x + c * U x ^ 2 * conj (U x)‖ ^ 2) =O[𝓝 0]
        fun x => N x ^ 5 := hsq.congr_right fun x => by ring
    refine (hsq'.add hc3).congr_left fun x => ?_
    rw [norm_sq_nf hμc c (U x)]
    ring
  -- little-o bounds near `0`
  have hRo : (fun x => ‖U (F x)‖ ^ 2 - (‖U x‖ ^ 2 + 2 * l₁ * (‖U x‖ ^ 2) ^ 2)) =o[𝓝 0]
      fun x => N x ^ 4 :=
    hR.trans_isLittleO ((Dynamics.isLittleO_pow_of_tendsto hN0 (by norm_num : 4 < 5)))
  have hUxo : (fun x => U x - cplx x) =o[𝓝 0] N :=
    hUx.trans_isLittleO ((Dynamics.isLittleO_pow_of_tendsto hN0
      (by norm_num : 1 < 2)).congr_right fun x => pow_one _)
  obtain ⟨C₃, hC₃⟩ := ha.bound
  -- the comparability `‖x‖/2 ≤ |w| ≤ 2 ‖x‖`
  have hcomp : ∀ᶠ x in 𝓝 (0 : ℝ²), N x / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * N x := by
    filter_upwards [hUxo.def (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    simp only [hN, Real.norm_eq_abs, abs_norm] at hx ⊢
    have h1 := norm_sub_norm_le (U x) (cplx x)
    have h2 := norm_sub_norm_le (cplx x) (U x)
    rw [norm_cplx] at h1 h2
    rw [norm_sub_rev] at h2
    constructor <;> linarith [norm_nonneg x]
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · -- stable side: `V(F x) ≤ V − |ℓ₁| V²`
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ²), (N x / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * N x) ∧
        ‖‖U (F x)‖ ^ 2 - (‖U x‖ ^ 2 + 2 * l₁ * (‖U x‖ ^ 2) ^ 2)‖ ≤ (-l₁ / 16) * ‖N x ^ 4‖ ∧
        ‖cplx (F x)‖ ≤ C₃ * ‖N x‖ :=
      hcomp.and ((hRo.def (by linarith)).and hC₃)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine localAsymptoticStable_of_lyapunov_pow (V := fun x => ‖U x‖ ^ 2) (a := 1 / 4)
      (b := 4) (c := -l₁) (L := C₃) (p := 2) two_ne_zero hr (by norm_num) (by linarith)
      (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
    all_goals obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hball (by rwa [dist_zero_right])
    all_goals simp only [hN, Real.norm_eq_abs, abs_norm, abs_pow] at h1 h2 h3 h4
    · nlinarith [norm_nonneg y, norm_nonneg (U y)]
    · nlinarith [norm_nonneg y, norm_nonneg (U y)]
    · rw [← norm_cplx]; exact h4
    · have hV : ‖y‖ ^ 4 ≤ 16 * (‖U y‖ ^ 2) ^ 2 := by
        have : ‖y‖ ≤ 2 * ‖U y‖ := by linarith
        have := pow_le_pow_left₀ (norm_nonneg y) this 4
        nlinarith
      have h3' := (abs_le.mp h3).2
      nlinarith
  · -- unstable side: `V(F x) ≥ V + ℓ₁ V²`
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ²), (N x / 2 ≤ ‖U x‖ ∧ ‖U x‖ ≤ 2 * N x) ∧
        ‖‖U (F x)‖ ^ 2 - (‖U x‖ ^ 2 + 2 * l₁ * (‖U x‖ ^ 2) ^ 2)‖ ≤ (l₁ / 16) * ‖N x ^ 4‖ :=
      hcomp.and (hRo.def (by linarith))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine unstable_of_add_pow_le (V := fun x => ‖U x‖ ^ 2) (B := 4 * r ^ 2) (c := l₁) (m := 2)
      hr hl (fun y hy => ?_) (fun y hy hV => ?_) fun δ hδ => ?_
    · rw [sub_zero] at hy
      obtain ⟨⟨h1, h2⟩, -⟩ := hball (by rwa [dist_zero_right])
      simp only [hN] at h1 h2
      have : ‖U y‖ ^ 2 ≤ (2 * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [norm_nonneg y]
    · rw [sub_zero] at hy
      obtain ⟨⟨h1, h2⟩, h3⟩ := hball (by rwa [dist_zero_right])
      simp only [hN, Real.norm_eq_abs, abs_norm, abs_pow] at h1 h2 h3
      have hV' : ‖y‖ ^ 4 ≤ 16 * (‖U y‖ ^ 2) ^ 2 := by
        have : ‖y‖ ≤ 2 * ‖U y‖ := by linarith
        have := pow_le_pow_left₀ (norm_nonneg y) this 4
        nlinarith
      have h3' := (abs_le.mp h3).1
      nlinarith
    · set t := min δ r / 2 with ht
      have ht0 : 0 < t := by positivity
      have hnt : ‖EuclideanSpace.single (0 : Fin 2) t‖ = t := by simp [abs_of_pos ht0]
      refine ⟨EuclideanSpace.single 0 t, ?_, ?_⟩
      · rw [sub_zero, hnt]
        linarith [min_le_left δ r, half_lt_self (lt_min hδ hr)]
      · have hy : ‖EuclideanSpace.single (0 : Fin 2) t‖ < r := by
          rw [hnt]
          linarith [min_le_right δ r, half_lt_self (lt_min hδ hr)]
        obtain ⟨⟨h1, -⟩, -⟩ := hball (by rwa [dist_zero_right])
        simp only [hN] at h1
        rw [hnt] at h1
        have : 0 < ‖U (EuclideanSpace.single 0 t)‖ := by linarith
        positivity

end Planar

/-! ## The multipliers decide nothing, and `c₁ = 0` decides nothing -/

section Examples

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The point of the plane with complex coordinate `z`. -/
def ofCplx (z : ℂ) : ℝ² := Complex.orthonormalBasisOneI.repr z

@[tmio T, powerlib_foundation] theorem cplx_ofCplx (z : ℂ) : cplx (ofCplx z) = z :=
  Complex.orthonormalBasisOneI.repr.symm_apply_apply z

@[tmio T, powerlib_foundation] theorem norm_ofCplx (z : ℂ) : ‖ofCplx z‖ = ‖z‖ :=
  Complex.orthonormalBasisOneI.repr.norm_map z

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
