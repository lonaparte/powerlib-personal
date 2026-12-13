import theorem.ParametricResonance.IdenticalNetwork

/-! # Closed-form numbers of the network document: ring `N = 8` and the triangle

The source's Appendix B checks a ring of eight identical oscillators and the triangle network of
Figure `fig:tri` numerically. The numbers that follow from closed forms are proved here at the
printed precision: the seven ring cluster slopes, the triangle's frequencies `Ω₁`, `Ω₂`, its
coefficients `K⁺`, `K⁻` and its first-order tongue slopes.

Model boundary.
* Ring: `IdenticalNetwork.ringSlope` (`a_lm = √(k_l k_m) δ(lθ)δ(mθ)/(2N)`, `θ = 2π/N`), which
  `IdenticalNetwork.ring_cluster_tongue` and `ringSlope_cases` identify with the cluster slope of
  paper (39)–(40) for one modulated edge; at `N = 8` the cosines are exact.
* Triangle: nodes `Fin 3` (source nodes `1, 2, 3`), Laplacian `triangleL` of the weights
  `w₁₂ = 1.0`, `w₂₃ = 1.6`, `w₁₃ = 0.7`; modulated edge `(1, 2)`, `P = e e ᵀ` with
  `e = (1, −1, 0)`; the paper's undamped oscillator `φ̈ + Lφ = 0` with modes
  `NetworkOscillator.modeVec Ω v` and coefficients `Combination.sumK`, `diffK` (`K⁺ = g_lm ḡ_ml`).
  `v`, `w` are any real unit eigenvectors of `λ₁ = 3.3 − √0.63`, `λ₂ = 3.3 + √0.63`
  (`Ω_k = √λ_k`); the results do not depend on their sign.
* Interval statements are `a < x < b` with `a`, `b` half a unit of the last printed digit away
  from the printed value, or exact values.
* Numerical evidence of the source, not proved (Floquet integration or random matrices):
  the Floquet half-widths per unit `ε` at `ε = 0.02` (`0.3735 / 0.3755`, `0.2752 / 0.2743`,
  `0.2019 / 0.2004`, one of each pair, see Corrections); the Floquet growth rate `5·10⁻¹⁷` at
  the difference frequency (`ε = 0.2`); with two edges modulated with phase difference
  `1.1 rad`: `arg K⁺ = 0°`, `arg K⁻ = 180°` (error `10⁻¹³`); with damping `d = 0.04` at node 1:
  the tip values `0.0676`, `0.0177`, `0.0012`, `Δ* = −0.0002`, `η = 0.9999`, `0.0021`,
  `arg K⁺ = −1.39°`; the random 6-dimensional Hamiltonian checks (`arg K⁺ = −132.4°, −6.9°,
  −41.5°` for non-symmetric `P`); the indefinite-`H` sign pattern; the general cluster matrix
  `√max κ = 0.13005`; the random Kronecker check (`≤ 4·10⁻¹⁶`). The structural statements behind
  them are proved elsewhere: `Krein.sumK_kreinLeft`, `KreinGroups`, `KreinGroupsDamped`
  (`paper_cluster_tongue`), `ModeCluster`, `IdenticalNetwork.pump_kronecker`,
  `NetworkOscillator.diff_no_tongue`.

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05) Appendix B
(table `tab:checks`, rows "三角形网络", "推论 cor:thm1 斜率与 Floquet", "差频假阳性",
"环形 `N = 8` 单边调制") and the caption of Figure `fig:tri` (`Ω₁ = 1.583`, `Ω₂ = 2.023`).
It restates Chikmagalur & Bamieh, arXiv:2406.11117v1, Theorem 1 ((14), (30), (33), (82)) and
§IV ((39)–(40)).

Results.
* Ring `N = 8`: `ringDelta_eight` (`δ(π/4) = (2 − √2)^{1/4}`, `δ(π/2) = 2^{1/4}`,
  `δ(3π/4) = (2 + √2)^{1/4}`, `δ(π) = √2`), `ringSlope_eight_rest` (closed forms of
  `a_12, a_13, a_23, a_24, a_34`), `ringSlope_eight_bounds` (`0.13005, 0.14865, 0.20206, 0.23097,
  a_24 = a_13 = 0.14865, 0.16992, a_44 = 0.125`).
* Triangle: definition `triangleL`; `triangle_spectrum` (eigenvalues `0`, `3.3 ∓ √0.63`),
  `triangle_edge_sq` (`(v₁ − v₂)² = (6.9 − 2λ)/(6.6 − 2λ)` for a unit eigenvector), `triangle_freq`
  (`Ω₁ = 1.583`, `Ω₂ = 2.023`), `triangle_sumK` (`K⁺ = 0.14101, 0.07526, 0.04017` for the pairs
  `(1,1)`, `(1,2)`, `(2,2)`, `K⁻ = −0.0753` for `(2,1)`), `triangle_slope` (first-order slopes
  `√K⁺ = 0.3755, 0.2743, 0.2004`). The triangle has exactly two oscillatory modes
  (`triangle_spectrum`: the eigenvalue `0` is the rigid mode), so its sum pairs are exactly
  `(1,1)`, `(1,2)`, `(2,2)` and its difference pair `(2,1)`: the printed triple has no other
  reading, and `triangle_sumK` states it in the printed order (`2Ω₁ < Ω₁ + Ω₂ < 2Ω₂`), with
  `K⁻ = −K⁺₁₂ = −0.0753` as printed.

Corrections.
* Table `tab:checks`, row "推论 cor:thm1 斜率与 Floquet": the closed-form slopes `√K⁺` of
  `cor:thm1` are `0.3755`, `0.2743`, `0.2004` (`triangle_slope`), the second numbers of the pairs
  `0.3735 / 0.3755`, `0.2752 / 0.2743`, `0.2019 / 0.2004`, not the first: the order "slope /
  Floquet" is swapped (the first numbers lie outside the rounding intervals of the closed form;
  they remain numerical evidence of the Floquet half-widths).

Family and connection conclusions.
* No engineering model family and no connection: closed-form numbers of two specific networks of
  the paper's oscillator (domain-classified statements about explicit matrices).
-/

noncomputable section
namespace powerlib.ParametricResonance.NetworkNumerics

open Matrix Complex ComplexConjugate
open scoped Real
open IdenticalNetwork (ringSlope ringMult ringDelta ringDelta_eq ringSlope_eight)
open NetworkOscillator (modMatrix modeVec)
open Combination (sumK diffK)
open Krein (kreinLeft)

/-! ### Interval bounds for nested square roots -/

/-- `a < √(√x)` from `a⁴ < x`, `0 ≤ a`. -/
@[tmio T, powerlib_foundation] private theorem lt_sqrt_sqrt {a x : ℝ} (ha : 0 ≤ a)
    (h : a ^ 4 < x) : a < √(√x) := by
  rw [Real.lt_sqrt ha, Real.lt_sqrt (by positivity)]
  nlinarith

/-- `√(√x) < b` from `x < b⁴`, `0 < b`. -/
@[tmio T, powerlib_foundation] private theorem sqrt_sqrt_lt {b x : ℝ} (hb : 0 < b)
    (h : x < b ^ 4) : √(√x) < b := by
  rw [Real.sqrt_lt' hb, Real.sqrt_lt' (by positivity)]
  nlinarith

/-- `1.4142135 < √2 < 1.4142136`. -/
@[tmio T, powerlib_foundation] private theorem sqrt_two_bounds :
    1.4142135 < √(2 : ℝ) ∧ √(2 : ℝ) < 1.4142136 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ### Ring `N = 8` -/

/-- The four values of `δ` on the ring `N = 8`: `δ(π/4) = (2 − √2)^{1/4}`, `δ(π/2) = 2^{1/4}`,
`δ(3π/4) = (2 + √2)^{1/4}`, `δ(π) = √2`. -/
@[tmio T, powerlib_foundation] theorem ringDelta_eight :
    ringDelta (2 * π * ((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = √(√(2 - √2)) ∧
      ringDelta (2 * π * ((2 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = √(√2) ∧
      ringDelta (2 * π * ((3 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = √(√(2 + √2)) ∧
      ringDelta (2 * π * ((4 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = √2 := by
  have h1 : 2 * π * ((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π / 4 := by push_cast; ring
  have h2 : 2 * π * ((2 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π / 2 := by push_cast; ring
  have h3 : 2 * π * ((3 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π - π / 4 := by push_cast; ring
  have h4 : 2 * π * ((4 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π := by push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, ringDelta_eq, Real.cos_pi_div_four]; ring_nf
  · rw [h2, ringDelta_eq, Real.cos_pi_div_two]; norm_num
  · rw [h3, ringDelta_eq, Real.cos_pi_sub, Real.cos_pi_div_four]; ring_nf
  · rw [h4]; exact (IdenticalNetwork.ringDelta_le π).2.mpr Real.cos_pi

/-- **Appendix B, ring `N = 8`, one modulated edge, closed forms.** With `ν = 1` for `(1,2)`,
`(1,3)`, `(2,3)` and `ν = √2` for `(2,4)`, `(3,4)` (`ringSlope_cases`):
`a_12 = (2 − √2)^{1/4} 2^{1/4}/8`, `a_13 = a_24 = 2^{1/4}/8`, `a_23 = 2^{1/4}(2 + √2)^{1/4}/8`,
`a_34 = (2 + √2)^{1/4}/8`. `a_33` and `a_44` are `ringSlope_eight`. -/
@[tmio T, powerlib_foundation] theorem ringSlope_eight_rest :
    ringSlope 8 1 2 = √(√(2 - √2)) * √(√2) / 8 ∧ ringSlope 8 1 3 = √(√2) / 8 ∧
      ringSlope 8 2 3 = √(√2) * √(√(2 + √2)) / 8 ∧ ringSlope 8 2 4 = √(√2) / 8 ∧
      ringSlope 8 3 4 = √(√(2 + √2)) / 8 := by
  obtain ⟨d1, d2, d3, d4⟩ := ringDelta_eight
  have m1 : ringMult 8 1 = 2 := by simp [ringMult]
  have m2 : ringMult 8 2 = 2 := by simp [ringMult]
  have m3 : ringMult 8 3 = 2 := by simp [ringMult]
  have m4 : ringMult 8 4 = 1 := by simp [ringMult]
  have s4 : √(((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 2 := by
    rw [show ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
  have s2 : √(((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) = √2 := by norm_num
  have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpm : √(√(2 - √2)) * √(√(2 + √2)) = √(√2) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by
      nlinarith [sqrt_two_bounds.2])]
    congr 2
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ringSlope, m1, m2, s4, d1, d2]; push_cast; ring
  · rw [ringSlope, m1, m3, s4, d1, d3]; push_cast
    rw [← hpm]; ring
  · rw [ringSlope, m2, m3, s4, d2, d3]; push_cast; ring
  · rw [ringSlope, m2, m4, s2, d2, d4]; push_cast
    field_simp
    nlinarith
  · rw [ringSlope, m3, m4, s2, d3, d4]; push_cast
    field_simp
    nlinarith

/-- `√(√a) √(√b) = √(√(ab))` for `a, b ≥ 0`. -/
@[tmio T, powerlib_foundation] private theorem sqrt_sqrt_mul {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    √(√a) * √(√b) = √(√(a * b)) := by
  rw [← Real.sqrt_mul (Real.sqrt_nonneg a), ← Real.sqrt_mul ha]

/-- **Appendix B, ring `N = 8`: the source's seven cluster slopes at its printed precision.**
`0.13005, 0.14865, 0.20206, 0.23097` for `(1,2), (1,3), (2,3), (3,3)` (`ν = 1`), `0.14865,
0.16992` for `(2,4), (3,4)` (`ν = √2`) and `0.12500` for `(4,4)` (`ν = 2`), each within half a
unit of the last printed digit (`ringSlope_eight`, `ringSlope_eight_rest`). -/
@[tmio M, powerlib_domain] theorem ringSlope_eight_bounds :
    (0.130045 < ringSlope 8 1 2 ∧ ringSlope 8 1 2 < 0.130055) ∧
      (0.148645 < ringSlope 8 1 3 ∧ ringSlope 8 1 3 < 0.148655) ∧
      (0.202055 < ringSlope 8 2 3 ∧ ringSlope 8 2 3 < 0.202065) ∧
      (0.230965 < ringSlope 8 3 3 ∧ ringSlope 8 3 3 < 0.230975) ∧
      ringSlope 8 2 4 = ringSlope 8 1 3 ∧
      (0.169915 < ringSlope 8 3 4 ∧ ringSlope 8 3 4 < 0.169925) ∧
      ringSlope 8 4 4 = 0.125 := by
  obtain ⟨r12, r13, r23, r24, r34⟩ := ringSlope_eight_rest
  obtain ⟨r44, r33⟩ := ringSlope_eight
  obtain ⟨hs1, hs2⟩ := sqrt_two_bounds
  have hs0 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have h2m : (0 : ℝ) ≤ 2 - √2 := by linarith
  rw [r12, sqrt_sqrt_mul h2m, r13, r23, sqrt_sqrt_mul (by norm_num),
    r24, r34, r33, r44]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl, ⟨?_, ?_⟩, by norm_num⟩
  · have := lt_sqrt_sqrt (a := 1.04036) (x := (2 - √2) * 2) (by norm_num) (by nlinarith)
    linarith
  · have := sqrt_sqrt_lt (b := 1.04044) (x := (2 - √2) * 2) (by norm_num) (by nlinarith)
    linarith
  · have := lt_sqrt_sqrt (a := 1.18916) (x := 2) (by norm_num) (by norm_num)
    linarith
  · have := sqrt_sqrt_lt (b := 1.18924) (x := 2) (by norm_num) (by norm_num)
    linarith
  · have := lt_sqrt_sqrt (a := 1.61644) (x := 2 * (2 + √2)) (by norm_num) (by nlinarith)
    linarith
  · have := sqrt_sqrt_lt (b := 1.61652) (x := 2 * (2 + √2)) (by norm_num) (by nlinarith)
    linarith
  · have : 1.84772 < √(2 + √2) := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
    linarith
  · have : √(2 + √2) < 1.8478 := by rw [Real.sqrt_lt' (by norm_num)]; nlinarith
    linarith
  · have := lt_sqrt_sqrt (a := 1.35932) (x := 2 + √2) (by norm_num) (by nlinarith)
    linarith
  · have := sqrt_sqrt_lt (b := 1.3594) (x := 2 + √2) (by norm_num) (by nlinarith)
    linarith

/-! ### The triangle network of Figure `fig:tri` -/

/-- The Laplacian of the triangle with edge weights `w₁₂ = 1.0`, `w₂₃ = 1.6`, `w₁₃ = 0.7`
(nodes `0, 1, 2`): `L_ii = Σ_k w_ik`, `L_ik = −w_ik`. -/
def triangleL : Matrix (Fin 3) (Fin 3) ℝ := !![1.7, -1, -0.7; -1, 2.6, -1.6; -0.7, -1.6, 2.3]

/-- The three eigen-equations `(L v)_i = λ v_i` of the triangle, entrywise. -/
@[tmio M, powerlib_domain] private theorem triangle_eqs {μ : ℝ} {v : Fin 3 → ℝ}
    (h : triangleL *ᵥ v = μ • v) :
    17 / 10 * v 0 - v 1 - 7 / 10 * v 2 = μ * v 0 ∧
      -v 0 + 13 / 5 * v 1 - 8 / 5 * v 2 = μ * v 1 ∧
      -(7 / 10 * v 0) - 8 / 5 * v 1 + 23 / 10 * v 2 = μ * v 2 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp only [triangleL, mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
    cons_val_fin_one, Nat.succ_eq_add_one, Nat.reduceAdd, head_cons, tail_cons] at e0 e1 e2
  norm_num at e0 e1 e2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **The spectrum of the triangle Laplacian.** `λ` is an eigenvalue iff `λ = 0` (the drift mode
`𝟏`) or `λ² − 6.6λ + 10.26 = 0`, i.e. `λ = 3.3 ∓ √0.63`; the eigenvector of a nonzero root is
`(0.3, 2.4 − λ, λ − 2.7)`. -/
@[tmio M, powerlib_domain] theorem triangle_spectrum (μ : ℝ) :
    (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ triangleL *ᵥ v = μ • v) ↔
      μ = 0 ∨ μ = 3.3 - √0.63 ∨ μ = 3.3 + √0.63 := by
  have hs : √(0.63 : ℝ) * √0.63 = 0.63 := Real.mul_self_sqrt (by norm_num)
  have hroot : μ = 3.3 - √0.63 ∨ μ = 3.3 + √0.63 ↔ μ ^ 2 - 6.6 * μ + 10.26 = 0 := by
    constructor
    · rintro (h | h) <;> subst h <;> nlinarith
    · intro h
      have h' : (μ - (3.3 - √0.63)) * (μ - (3.3 + √0.63)) = 0 := by nlinarith
      rcases mul_eq_zero.1 h' with h1 | h1
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  rw [hroot]
  constructor
  · rintro ⟨v, hv, hLv⟩
    obtain ⟨e0, e1, e2⟩ := triangle_eqs hLv
    by_contra hne
    obtain ⟨h0, hq⟩ := not_or.1 hne
    have hq' : μ ^ 2 - 33 / 5 * μ + 513 / 50 ≠ 0 := by norm_num at hq ⊢; exact hq
    have hc : μ * (μ ^ 2 - 33 / 5 * μ + 513 / 50) ≠ 0 := mul_ne_zero h0 hq'
    have k0 : (μ * (μ ^ 2 - 33 / 5 * μ + 513 / 50)) * v 0 = 0 := by
      linear_combination (-μ ^ 2 + 49 / 10 * μ - 171 / 50) * e0 + (μ - 171 / 50) * e1 +
        (7 / 10 * μ - 171 / 50) * e2
    have k1 : (μ * (μ ^ 2 - 33 / 5 * μ + 513 / 50)) * v 1 = 0 := by
      linear_combination (μ - 171 / 50) * e0 + (-μ ^ 2 + 4 * μ - 171 / 50) * e1 +
        (8 / 5 * μ - 171 / 50) * e2
    have k2 : (μ * (μ ^ 2 - 33 / 5 * μ + 513 / 50)) * v 2 = 0 := by
      linear_combination (7 / 10 * μ - 171 / 50) * e0 + (8 / 5 * μ - 171 / 50) * e1 +
        (-μ ^ 2 + 43 / 10 * μ - 171 / 50) * e2
    apply hv
    funext i
    fin_cases i
    · exact (mul_eq_zero.1 k0).resolve_left hc
    · exact (mul_eq_zero.1 k1).resolve_left hc
    · exact (mul_eq_zero.1 k2).resolve_left hc
  · intro h
    rcases h with h0 | hq
    · refine ⟨fun _ => 1, fun h => by simpa using congrFun h 0, ?_⟩
      funext i
      fin_cases i <;> simp [triangleL, mulVec, dotProduct, Fin.sum_univ_three, h0] <;> norm_num
    · refine ⟨![0.3, 2.4 - μ, μ - 2.7], fun h => by have := congrFun h 0; norm_num at this, ?_⟩
      funext i
      fin_cases i <;> simp [triangleL, mulVec, dotProduct, Fin.sum_univ_three]
      · ring
      · linear_combination hq
      · linear_combination -hq

/-- **The modulated edge's endpoint difference of a triangle mode.** For a unit eigenvector `v`
of the triangle Laplacian with a nonzero eigenvalue `μ = 3.3 ∓ √0.63`:
`(v₁ − v₂)² = (6.9 − 2μ)/(6.6 − 2μ)` (nodes `0, 1` here), independently of the sign of `v`. -/
@[tmio M, powerlib_domain] theorem triangle_edge_sq {μ : ℝ} (hμ : μ = 3.3 - √0.63 ∨ μ = 3.3 + √0.63)
    {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hLv : triangleL *ᵥ v = μ • v) :
    (v 0 - v 1) ^ 2 = (6.9 - 2 * μ) / (6.6 - 2 * μ) := by
  obtain ⟨e0, e1, e2⟩ := triangle_eqs hLv
  have hs : √(0.63 : ℝ) * √0.63 = 0.63 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √(0.63 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  set s := √(0.63 : ℝ) with hsdef
  clear_value s
  have hq : μ ^ 2 - 33 / 5 * μ + 513 / 50 = 0 := by
    rcases hμ with h | h <;> subst h <;> linear_combination hs
  have hd : (6.6 : ℝ) - 2 * μ ≠ 0 := by
    rcases hμ with h | h <;> subst h <;> intro h' <;> linarith
  have hvv : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hv
  rw [eq_div_iff hd]
  have key : (33 / 5 - 2 * μ) * (v 0 - v 1) ^ 2 =
      (69 / 10 - 2 * μ) * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) := by
    linear_combination (-(1610 * μ * v 0 - 230 * μ * v 1 + 2280 * μ * v 2 - 6523 * v 0 +
      3749 * v 1 - 7866 * v 2) / 798) * e0 + (-(115 * μ * v 0 + 844 * v 0 + 115 * v 1) / 399) * e1 +
      ((2280 * μ * v 0 - 5003 * v 0 + 2119 * v 1) / 798) * e2 + (-115 * v 0 ^ 2 / 57) * hq
  rw [hvv, mul_one] at key
  norm_num
  linarith

/-- `0.7937253 < √0.63 < 0.7937254` and `3.2031234 < √10.26 < 3.2031235`. -/
@[tmio T, powerlib_foundation] private theorem triangle_sqrt_bounds :
    (0.7937253 < √(0.63 : ℝ) ∧ √(0.63 : ℝ) < 0.7937254) ∧
      (3.2031234 < √(10.26 : ℝ) ∧ √(10.26 : ℝ) < 3.2031235) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **Figure `fig:tri`: the natural frequencies of the triangle on `𝟏^⊥`.** `Ω₁ = √(3.3 − √0.63)`
and `Ω₂ = √(3.3 + √0.63)` (`triangle_spectrum`) satisfy `Ω₁ = 1.583`, `Ω₂ = 2.023` at the
printed precision. -/
@[tmio M, powerlib_domain] theorem triangle_freq :
    (1.5825 < √(3.3 - √(0.63 : ℝ)) ∧ √(3.3 - √(0.63 : ℝ)) < 1.5835) ∧
      (2.0225 < √(3.3 + √(0.63 : ℝ)) ∧ √(3.3 + √(0.63 : ℝ)) < 2.0235) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := triangle_sqrt_bounds
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

/-- The modulated edge `(1, 2)` of the triangle (nodes `0, 1`): for real vectors,
`vᵀ P̄ w = (v₀ − v₁)(w₀ − w₁)` with `P = e₀₁e₀₁ᵀ`. -/
@[tmio T, powerlib_foundation] private theorem edge_dot (v w : Fin 3 → ℝ) :
    (fun i => (v i : ℂ)) ⬝ᵥ ((!![1, -1, 0; -1, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ).map
      (starRingEnd ℂ) *ᵥ fun i => (w i : ℂ)) = (((v 0 - v 1) * (w 0 - w 1) : ℝ) : ℂ) := by
  simp [dotProduct, mulVec, Fin.sum_univ_three]
  ring

/-- A real unit vector is a complex unit vector. -/
@[tmio T, powerlib_foundation] private theorem star_ofReal_dot {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    star (fun i => (v i : ℂ)) ⬝ᵥ (fun i => (v i : ℂ)) = 1 ∧
      star (fun i => (v i : ℂ)) = fun i => (v i : ℂ) := by
  have hst : star (fun i => (v i : ℂ)) = fun i => (v i : ℂ) := by
    funext i; simp
  refine ⟨?_, hst⟩
  rw [hst]
  have h : (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 : ℝ) = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hv
  simp only [dotProduct, Fin.sum_univ_three]
  exact_mod_cast h

/-- For real unit vectors, the sum coefficient of the modulated edge `(1, 2)` is
`((v₀ − v₁)(w₀ − w₁))²/(4ΩlΩm)` (`NetworkOscillator.sumK_modeVec`, `edge_dot`). -/
@[tmio T, powerlib_foundation] private theorem edge_sumK {v w : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (hw : w ⬝ᵥ w = 1) (Ωl Ωm : ℝ) :
    sumK (modMatrix !![1, -1, 0; -1, 1, 0; 0, 0, 0])
        (kreinLeft (-J (Fin 3) ℂ) (modeVec Ωl fun i => (v i : ℂ))) (modeVec Ωl fun i => (v i : ℂ))
        (kreinLeft (-J (Fin 3) ℂ) (modeVec Ωm fun i => (w i : ℂ))) (modeVec Ωm fun i => (w i : ℂ)) =
      ((((v 0 - v 1) * (w 0 - w 1)) ^ 2 / (4 * Ωl * Ωm) : ℝ) : ℂ) := by
  have hE : (!![1, -1, 0; -1, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ)ᵀ =
      !![1, -1, 0; -1, 1, 0; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [(NetworkOscillator.sumK_modeVec hE (star_ofReal_dot hv).1 (star_ofReal_dot hw).1).1,
    edge_dot, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The difference coefficient of the modulated edge `(1, 2)` for real unit vectors is `−K⁺`
(`NetworkOscillator.diffK_eq_neg_sumK`). -/
@[tmio T, powerlib_foundation] private theorem edge_diffK {v w : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (hw : w ⬝ᵥ w = 1) (Ωl Ωm : ℝ) :
    diffK (modMatrix !![1, -1, 0; -1, 1, 0; 0, 0, 0])
        (kreinLeft (-J (Fin 3) ℂ) (modeVec Ωl fun i => (v i : ℂ))) (modeVec Ωl fun i => (v i : ℂ))
        (kreinLeft (-J (Fin 3) ℂ) (modeVec Ωm fun i => (w i : ℂ))) (modeVec Ωm fun i => (w i : ℂ)) =
      ((-(((v 0 - v 1) * (w 0 - w 1)) ^ 2 / (4 * Ωl * Ωm)) : ℝ) : ℂ) := by
  have hE : (!![1, -1, 0; -1, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ)ᵀ =
      !![1, -1, 0; -1, 1, 0; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hEr : (!![1, -1, 0; -1, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ).map (starRingEnd ℂ) =
      !![1, -1, 0; -1, 1, 0; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [NetworkOscillator.diffK_eq_neg_sumK hE hEr (star_ofReal_dot hv).1 (star_ofReal_dot hw).1
    (star_ofReal_dot hv).2, edge_sumK hv hw]
  push_cast
  ring

/-- The real values behind `triangle_sumK`. -/
@[tmio M, powerlib_domain] private theorem triangle_K_real {v w : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (hw : w ⬝ᵥ w = 1) (hLv : triangleL *ᵥ v = (3.3 - √0.63) • v)
    (hLw : triangleL *ᵥ w = (3.3 + √0.63) • w) :
    (0.141005 < ((v 0 - v 1) * (v 0 - v 1)) ^ 2 / (4 * √(3.3 - √0.63) * √(3.3 - √0.63)) ∧
      ((v 0 - v 1) * (v 0 - v 1)) ^ 2 / (4 * √(3.3 - √0.63) * √(3.3 - √0.63)) < 0.141015) ∧
    (0.075255 < ((v 0 - v 1) * (w 0 - w 1)) ^ 2 / (4 * √(3.3 - √0.63) * √(3.3 + √0.63)) ∧
      ((v 0 - v 1) * (w 0 - w 1)) ^ 2 / (4 * √(3.3 - √0.63) * √(3.3 + √0.63)) < 0.075265) ∧
    (0.040165 < ((w 0 - w 1) * (w 0 - w 1)) ^ 2 / (4 * √(3.3 + √0.63) * √(3.3 + √0.63)) ∧
      ((w 0 - w 1) * (w 0 - w 1)) ^ 2 / (4 * √(3.3 + √0.63) * √(3.3 + √0.63)) < 0.040175) ∧
    (0.07525 < ((w 0 - w 1) * (v 0 - v 1)) ^ 2 / (4 * √(3.3 + √0.63) * √(3.3 - √0.63)) ∧
      ((w 0 - w 1) * (v 0 - v 1)) ^ 2 / (4 * √(3.3 + √0.63) * √(3.3 - √0.63)) < 0.07535) := by
  have hs : √(0.63 : ℝ) * √0.63 = 0.63 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨⟨hs1, hs2⟩, ⟨hr1, hr2⟩⟩ := triangle_sqrt_bounds
  have hx := triangle_edge_sq (Or.inl rfl) hv hLv
  have hy := triangle_edge_sq (Or.inr rfl) hw hLw
  have h1 : √(3.3 - √(0.63 : ℝ)) * √(3.3 - √0.63) = 3.3 - √0.63 :=
    Real.mul_self_sqrt (by linarith)
  have h2 : √(3.3 + √(0.63 : ℝ)) * √(3.3 + √0.63) = 3.3 + √0.63 :=
    Real.mul_self_sqrt (by linarith)
  have h12 : √(3.3 - √(0.63 : ℝ)) * √(3.3 + √0.63) = √10.26 := by
    rw [← Real.sqrt_mul (by linarith)]
    congr 1
    linear_combination -hs
  set s := √(0.63 : ℝ) with hsdef
  clear_value s
  have hs0 : 0 < s := by linarith
  have hx' : (v 0 - v 1) ^ 2 = (0.3 + 2 * s) / (2 * s) := by
    rw [hx]; congr 1 <;> ring
  have hy' : (w 0 - w 1) ^ 2 = (2 * s - 0.3) / (2 * s) := by
    rw [hy, div_eq_div_iff (by linarith) (by linarith)]; ring
  have hd1 : (0 : ℝ) < 3.3 - s := by linarith
  have hd2 : (0 : ℝ) < 3.3 + s := by linarith
  have e11 : ((v 0 - v 1) * (v 0 - v 1)) ^ 2 / (4 * √(3.3 - s) * √(3.3 - s)) =
      (2.61 + 1.2 * s) / (10.08 * (3.3 - s)) := by
    rw [show ((v 0 - v 1) * (v 0 - v 1)) ^ 2 = ((v 0 - v 1) ^ 2) ^ 2 by ring,
      show 4 * √(3.3 - s) * √(3.3 - s) = 4 * (√(3.3 - s) * √(3.3 - s)) by ring, h1, hx',
      div_pow, div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (4 * (3.3 - s)) * (-(24 * s / 5) - 9 / 25) * hs
  have e12 : ((v 0 - v 1) * (w 0 - w 1)) ^ 2 / (4 * √(3.3 - s) * √(3.3 + s)) =
      2.43 / (10.08 * √10.26) := by
    rw [show ((v 0 - v 1) * (w 0 - w 1)) ^ 2 = (v 0 - v 1) ^ 2 * (w 0 - w 1) ^ 2 by ring,
      show 4 * √(3.3 - s) * √(3.3 + s) = 4 * (√(3.3 - s) * √(3.3 + s)) by ring, h12, hx', hy',
      div_mul_div_comm, div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (4 * √10.26) * (9 / 25) * hs
  have e21 : ((w 0 - w 1) * (v 0 - v 1)) ^ 2 / (4 * √(3.3 + s) * √(3.3 - s)) =
      2.43 / (10.08 * √10.26) := by
    rw [← e12]; ring_nf
  have e22 : ((w 0 - w 1) * (w 0 - w 1)) ^ 2 / (4 * √(3.3 + s) * √(3.3 + s)) =
      (2.61 - 1.2 * s) / (10.08 * (3.3 + s)) := by
    rw [show ((w 0 - w 1) * (w 0 - w 1)) ^ 2 = ((w 0 - w 1) ^ 2) ^ 2 by ring,
      show 4 * √(3.3 + s) * √(3.3 + s) = 4 * (√(3.3 + s) * √(3.3 + s)) by ring, h2, hy',
      div_pow, div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (4 * (3.3 + s)) * (24 * s / 5 - 9 / 25) * hs
  have hr0 : 0 < √(10.26 : ℝ) := by linarith
  rw [e11, e12, e21, e22]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

/-- **Appendix B, triangle with edge `(1, 2)` modulated: `K⁺` and `K⁻` in closed form.** For unit
eigenvectors `v`, `w` of `λ₁ = 3.3 − √0.63`, `λ₂ = 3.3 + √0.63` (`Ω_k = √λ_k`), the coefficients
`K⁺ = g_lm ḡ_ml` of the general slow flow (`Combination.sumK` of the paper's modes
`NetworkOscillator.modeVec`) for the pairs `(1,1)`, `(1,2)`, `(2,2)` are real and equal
`0.14101, 0.07526, 0.04017` at the printed precision; the difference coefficient of `(2,1)` is
`K⁻ = −0.0753` (`NetworkOscillator.sumK_modeVec`, `diffK_eq_neg_sumK`, `triangle_edge_sq`).
Exactly: `K⁺₁₁ = (2.61 + 1.2√0.63)/(10.08 λ₁)`, `K⁺₁₂ = −K⁻₂₁ = 2.43/(10.08√10.26)`,
`K⁺₂₂ = (2.61 − 1.2√0.63)/(10.08 λ₂)`. -/
@[tmio M, powerlib_domain] theorem triangle_sumK {v w : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (hw : w ⬝ᵥ w = 1) (hLv : triangleL *ᵥ v = (3.3 - √0.63) • v)
    (hLw : triangleL *ᵥ w = (3.3 + √0.63) • w) :
    (∃ K : ℝ, sumK (modMatrix !![1, -1, 0; -1, 1, 0; 0, 0, 0])
        (kreinLeft (-J (Fin 3) ℂ) (modeVec √(3.3 - √0.63) fun i => (v i : ℂ)))
        (modeVec √(3.3 - √0.63) fun i => (v i : ℂ))
        (kreinLeft (-J (Fin 3) ℂ) (modeVec √(3.3 - √0.63) fun i => (v i : ℂ)))
        (modeVec √(3.3 - √0.63) fun i => (v i : ℂ)) = K ∧ 0.141005 < K ∧ K < 0.141015) ∧
    (∃ K : ℝ, sumK (modMatrix !![1, -1, 0; -1, 1, 0; 0, 0, 0])
        (kreinLeft (-J (Fin 3) ℂ) (modeVec √(3.3 - √0.63) fun i => (v i : ℂ)))
        (modeVec √(3.3 - √0.63) fun i => (v i : ℂ))
        (kreinLeft (-J (Fin 3) ℂ) (modeVec √(3.3 + √0.63) fun i => (w i : ℂ)))
        (modeVec √(3.3 + √0.63) fun i => (w i : ℂ)) = K ∧ 0.075255 < K ∧ K < 0.075265) ∧
    (∃ K : ℝ, sumK (modMatrix !![1, -1, 0; -1, 1, 0; 0, 0, 0])
        (kreinLeft (-J (Fin 3) ℂ) (modeVec √(3.3 + √0.63) fun i => (w i : ℂ)))
        (modeVec √(3.3 + √0.63) fun i => (w i : ℂ))
        (kreinLeft (-J (Fin 3) ℂ) (modeVec √(3.3 + √0.63) fun i => (w i : ℂ)))
        (modeVec √(3.3 + √0.63) fun i => (w i : ℂ)) = K ∧ 0.040165 < K ∧ K < 0.040175) ∧
    (∃ K : ℝ, diffK (modMatrix !![1, -1, 0; -1, 1, 0; 0, 0, 0])
        (kreinLeft (-J (Fin 3) ℂ) (modeVec √(3.3 + √0.63) fun i => (w i : ℂ)))
        (modeVec √(3.3 + √0.63) fun i => (w i : ℂ))
        (kreinLeft (-J (Fin 3) ℂ) (modeVec √(3.3 - √0.63) fun i => (v i : ℂ)))
        (modeVec √(3.3 - √0.63) fun i => (v i : ℂ)) = K ∧ -0.07535 < K ∧ K < -0.07525) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := triangle_K_real hv hw hLv hLw
  exact ⟨⟨_, edge_sumK hv hv _ _, a1, a2⟩, ⟨_, edge_sumK hv hw _ _, b1, b2⟩,
    ⟨_, edge_sumK hw hw _ _, c1, c2⟩, ⟨_, edge_diffK hw hv _ _, by linarith, by linarith⟩⟩

/-- The tongue slope of a real edge product: `|x|/(2√(ΩlΩm)) = √(x²/(4ΩlΩm))`. -/
@[tmio T, powerlib_foundation] private theorem slope_eq_sqrt (x Ωl Ωm : ℝ) :
    ‖((x : ℝ) : ℂ)‖ / (2 * √(Ωl * Ωm)) = √(x ^ 2 / (4 * Ωl * Ωm)) := by
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs,
    show 4 * Ωl * Ωm = 2 ^ 2 * (Ωl * Ωm) by ring, Real.sqrt_mul (show (0 : ℝ) ≤ 2 ^ 2 by norm_num),
    Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num),
    Complex.norm_real, Real.norm_eq_abs]

/-- **Appendix B, row `cor:thm1`: the first-order tongue slopes of the triangle.** The half-width
per unit `ε` of the tongue at `Ω_l + Ω_m` (`NetworkOscillator.sum_tongue`,
`a_lm = |vₗᵀ P̄ vₘ|/(2√(Ω_l Ω_m)) = √K⁺`) is `0.3755`, `0.2743`, `0.2004` at `2Ω₁`, `Ω₁ + Ω₂`,
`2Ω₂`. These are the second numbers of the source's row; its first numbers `0.3735`, `0.2752`,
`0.2019` are not the closed form (they are the Floquet values). -/
@[tmio M, powerlib_domain] theorem triangle_slope {v w : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (hw : w ⬝ᵥ w = 1) (hLv : triangleL *ᵥ v = (3.3 - √0.63) • v)
    (hLw : triangleL *ᵥ w = (3.3 + √0.63) • w) :
    (0.37545 < ‖(fun i => (v i : ℂ)) ⬝ᵥ ((!![1, -1, 0; -1, 1, 0; 0, 0, 0] :
        Matrix (Fin 3) (Fin 3) ℂ).map (starRingEnd ℂ) *ᵥ fun i => (v i : ℂ))‖ /
          (2 * √(√(3.3 - √0.63) * √(3.3 - √0.63))) ∧
      ‖(fun i => (v i : ℂ)) ⬝ᵥ ((!![1, -1, 0; -1, 1, 0; 0, 0, 0] :
        Matrix (Fin 3) (Fin 3) ℂ).map (starRingEnd ℂ) *ᵥ fun i => (v i : ℂ))‖ /
          (2 * √(√(3.3 - √0.63) * √(3.3 - √0.63))) < 0.37555) ∧
    (0.27425 < ‖(fun i => (v i : ℂ)) ⬝ᵥ ((!![1, -1, 0; -1, 1, 0; 0, 0, 0] :
        Matrix (Fin 3) (Fin 3) ℂ).map (starRingEnd ℂ) *ᵥ fun i => (w i : ℂ))‖ /
          (2 * √(√(3.3 - √0.63) * √(3.3 + √0.63))) ∧
      ‖(fun i => (v i : ℂ)) ⬝ᵥ ((!![1, -1, 0; -1, 1, 0; 0, 0, 0] :
        Matrix (Fin 3) (Fin 3) ℂ).map (starRingEnd ℂ) *ᵥ fun i => (w i : ℂ))‖ /
          (2 * √(√(3.3 - √0.63) * √(3.3 + √0.63))) < 0.27435) ∧
    (0.20035 < ‖(fun i => (w i : ℂ)) ⬝ᵥ ((!![1, -1, 0; -1, 1, 0; 0, 0, 0] :
        Matrix (Fin 3) (Fin 3) ℂ).map (starRingEnd ℂ) *ᵥ fun i => (w i : ℂ))‖ /
          (2 * √(√(3.3 + √0.63) * √(3.3 + √0.63))) ∧
      ‖(fun i => (w i : ℂ)) ⬝ᵥ ((!![1, -1, 0; -1, 1, 0; 0, 0, 0] :
        Matrix (Fin 3) (Fin 3) ℂ).map (starRingEnd ℂ) *ᵥ fun i => (w i : ℂ))‖ /
          (2 * √(√(3.3 + √0.63) * √(3.3 + √0.63))) < 0.20045) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, -⟩ := triangle_K_real hv hw hLv hLw
  simp only [edge_dot, slope_eq_sqrt]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    first
    | (rw [Real.lt_sqrt (by norm_num)]; linarith)
    | (rw [Real.sqrt_lt' (by norm_num)]; linarith)

end powerlib.ParametricResonance.NetworkNumerics
