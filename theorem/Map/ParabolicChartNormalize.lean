import theorem.Map.StrongResonanceFastCurveChart
import Mathlib.Analysis.Calculus.Taylor

/-! # Parabolic charts: normalization by polynomial shifts

For an invariant graph `u = φ (r)` of a map `(r, u) ↦ (r + r³ α (r, u), u + r² β (r, u))` with
`α (0, 0) < 0 < ∂ᵤβ (0, 0)` (a parabolic base, repelling fibres), the shift `u = P r + v` by a
polynomial `P` conjugates to a chart of the same form. This module chooses `P` so that the new
`β (·, 0)` vanishes to any prescribed order, and passes from the Möbius form of the fibre map to
the additive one.

* **Hadamard division in one variable and in the second variable** (`contDiff_div_id`,
  `contDiff_div_snd`), and the binomial quotient `binomQuot i s = ((1 + s)ⁱ − 1) / s`.
* **`shift_one_step`**: one shift `u = c rⁱ + v`, `c = −(rⁱ-coefficient) / (b − i α (0, 0))`,
  raises the order of vanishing of `β (·, 0)` by one; the coefficient is never resonant since
  `b − i α (0, 0) > 0`.
* **`chart_normalize`**: normalization to any order `N` (`N + 1 ≤ m` for a `Cᵐ` chart) with no loss
  of smoothness of the chart; `c₁ = −∂ᵣβ (0, 0) / (∂ᵤβ (0, 0) − α (0, 0))`.
* **`iteratedDeriv_eq_zero_of_isBigO`**, **`iteratedDeriv_eq_zero_of_factor`**: a `C^N` function
  that is `O(r^{N+1})` at `0` has a vanishing `N`-jet (Taylor–Peano, `taylor_isLittleO_univ`).
* **The additive chart of a Möbius chart** (`addChart`, `mobius_iff_add`): the fibre map
  `v (1 + r² α) = u + r² β₁` is `v = u + r² β` with `β = (β₁ − u α) / (1 + clampS (r² α))`, a
  global `Cᵐ` function (`clampS` is a smooth clamp, `= s` for `s ≥ −1/2`).

Scope.
* Charts of class `Cᵐ`, `m : ℕ`, on all of `ℝ²`; only the germ at `(0, 0)` matters for the
  invariant graph.
* Generic; nothing here describes a physical system (foundation).

Source: wave-17 brief K2 (the normalization of the chart); Baldomá, Fontich and Martín,
*Invariant manifolds of parabolic fixed points* I, J. Differential Equations 268 (2020)
(formal solutions of the invariance equation).

Results.
* `contDiff_div_id`, `contDiff_div_snd` — one-variable and second-variable division.
* `binomQuot`, `binomQuot_spec`, `binomQuot_zero`, `contDiff_binomQuot`.
* **`shift_one_step`**, **`chart_normalize`** — normalization.
* `poly_coeff_zero_of_isLittleO` (private), **`iteratedDeriv_eq_zero_of_isBigO`**,
  `iteratedDeriv_eq_zero_of_factor` — vanishing jets.
* `clampS`, `clampS_eq`, `clampS_ge`, `contDiff_clampS`, `addChart`, `contDiff_addChart`,
  `addChart_zero`, **`mobius_iff_add`** — the additive chart.

Corrections.
None: new.

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

namespace powerlib.Map.ParabolicChartNormalize

open Filter Topology StrongResonanceFastCurveHigher StrongResonanceFastCurveChart

/-! ### One-variable division -/

/-- **Hadamard division in one variable.** `k` of class `Cʲ⁺¹` with `k 0 = 0` is `r · k₁ r` with
`k₁` of class `Cʲ`. -/
@[tmio T, powerlib_foundation] theorem contDiff_div_id {k : ℝ → ℝ} {j : ℕ∞}
    (hk : ContDiff ℝ (j + 1) k) (h0 : k 0 = 0) :
    ∃ k₁ : ℝ → ℝ, ContDiff ℝ j k₁ ∧ ∀ r, k r = r * k₁ r := by
  obtain ⟨g, hg, hfg⟩ := contDiff_div_fst (f := fun p : ℝ × ℝ => k p.1) (n := j)
    (hk.comp contDiff_fst) (fun _ => h0)
  refine ⟨fun r => g (r, 0), hg.comp (contDiff_id.prodMk contDiff_const), fun r => ?_⟩
  simpa using hfg (r, 0)

/-- **Division in the second variable.** `β (r, u) − β (r, 0) = u · β♯ (r, u)` with `β♯` of class
`Cʲ` when `β` is `Cʲ⁺¹`. -/
@[tmio T, powerlib_foundation] theorem contDiff_div_snd {β : ℝ × ℝ → ℝ} {j : ℕ∞}
    (hβ : ContDiff ℝ (j + 1) β) :
    ∃ β' : ℝ × ℝ → ℝ, ContDiff ℝ j β' ∧ ∀ r u, β (r, u) - β (r, 0) = u * β' (r, u) := by
  have hf : ContDiff ℝ (j + 1) (fun p : ℝ × ℝ => β (p.2, p.1) - β (p.2, 0)) :=
    (hβ.comp (contDiff_snd.prodMk contDiff_fst)).sub
      (hβ.comp (contDiff_snd.prodMk contDiff_const))
  obtain ⟨g, hg, hfg⟩ := contDiff_div_fst hf (fun u => by simp)
  refine ⟨fun p => g (p.2, p.1), hg.comp (contDiff_snd.prodMk contDiff_fst), fun r u => ?_⟩
  simpa using hfg (u, r)

/-! ### The binomial quotient `((1 + s)ⁱ − 1) / s` -/

/-- `Eᵢ (s) = ∑_{j < i} C(i, j + 1) sʲ`, so that `(1 + s)ⁱ − 1 = s Eᵢ (s)`. -/
def binomQuot (i : ℕ) (s : ℝ) : ℝ := ∑ j ∈ Finset.range i, (i.choose (j + 1) : ℝ) * s ^ j

@[tmio T, powerlib_foundation] theorem binomQuot_spec (i : ℕ) (s : ℝ) :
    (1 + s) ^ i - 1 = s * binomQuot i s := by
  rw [add_comm, add_pow, Finset.sum_range_succ', binomQuot, Finset.mul_sum]
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun j _ => by ring

@[tmio T, powerlib_foundation] theorem binomQuot_zero (i : ℕ) : binomQuot i 0 = i := by
  cases i with
  | zero => simp [binomQuot]
  | succ i =>
    rw [binomQuot, Finset.sum_range_succ']
    simp

@[tmio T, powerlib_foundation] theorem contDiff_binomQuot (i : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (binomQuot i) := by
  unfold binomQuot
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_id.pow j)

/-! ### Shifting the chart by a polynomial -/

/-- **One normalizing shift.** In the chart `ρ = r + r³ α`, `σ = u + r² β`, suppose
`β (r, 0) = rⁱ g r` (`i ≥ 1`, `g` of class `Cʲ⁺¹`, `α`, `β` of class `Cᵐ`, `j + 2 ≤ m`) and
`b − i α(0,0) ≠ 0`, `b = ∂ᵤβ (0, 0)`. With `c = −g 0 / (b − i α(0,0))` the shift
`u = c rⁱ + v` gives a chart `α'(r, v) = α (r, c rⁱ + v)`, `β'` of class `Cᵐ` with
`β' (r, 0) = rⁱ⁺¹ g' r` (`g'` of class `Cʲ`), `β' (0, ·) = β (0, ·)`, and
`c (r + r³ α')ⁱ − c rⁱ = r² (β (r, c rⁱ + v) − β' (r, v))`. -/
@[tmio T, powerlib_foundation] theorem shift_one_step {m j i : ℕ} {α β : ℝ × ℝ → ℝ}
    {g : ℝ → ℝ} (hα : ContDiff ℝ m α) (hβ : ContDiff ℝ m β) (hjm : j + 2 ≤ m)
    (hg : ContDiff ℝ (j + 1) g) (hi : 1 ≤ i) (hβg : ∀ r, β (r, 0) = r ^ i * g r)
    (hres : deriv (fun u => β (0, u)) 0 - i * α (0, 0) ≠ 0) :
    ∃ (c : ℝ) (α' β' : ℝ × ℝ → ℝ) (g' : ℝ → ℝ), ContDiff ℝ m α' ∧ ContDiff ℝ m β' ∧
      ContDiff ℝ j g' ∧ (∀ r, β' (r, 0) = r ^ (i + 1) * g' r) ∧
      (∀ p, α' p = α (p.1, c * p.1 ^ i + p.2)) ∧ (∀ v, β' (0, v) = β (0, v)) ∧
      (∀ r v, c * (r + r ^ 3 * α' (r, v)) ^ i - c * r ^ i =
        r ^ 2 * (β (r, c * r ^ i + v) - β' (r, v))) ∧
      c = -g 0 / (deriv (fun u => β (0, u)) 0 - i * α (0, 0)) := by
  set b := deriv (fun u => β (0, u)) 0 with hbdef
  set c := -g 0 / (b - i * α (0, 0)) with hc
  have hmj1 : ((j + 1 : ℕ) : WithTop ℕ∞) + 1 ≤ m := by exact_mod_cast hjm
  obtain ⟨βs, hβs, hβsd⟩ := contDiff_div_snd (j := (j + 1 : ℕ)) (hβ.of_le hmj1)
  -- `βs (0, 0) = b`
  have hβs00 : βs (0, 0) = b := by
    have hd : HasDerivAt (fun u => u * βs (0, u)) (βs (0, 0)) 0 := by
      have hdif : DifferentiableAt ℝ (fun u => βs (0, u)) 0 :=
        ((hβs.comp (contDiff_const.prodMk contDiff_id)).differentiable
          (by exact_mod_cast Nat.succ_ne_zero j)).differentiableAt
      exact ((hasDerivAt_id' (0:ℝ)).mul hdif.hasDerivAt).congr_deriv (by simp)
    have hfun : (fun u => β (0, u)) = fun u => β (0, 0) + u * βs (0, u) := by
      funext u; linarith [hβsd 0 u]
    have : b = βs (0, 0) := by
      rw [hbdef, hfun, deriv_const_add]; exact hd.deriv
    exact this.symm
  set α' : ℝ × ℝ → ℝ := fun p => α (p.1, c * p.1 ^ i + p.2) with hα'
  set β' : ℝ × ℝ → ℝ := fun p => β (p.1, c * p.1 ^ i + p.2) -
    α' p * (c * p.1 ^ i) * binomQuot i (p.1 ^ 2 * α' p) with hβ'
  have hsh : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (p.1, c * p.1 ^ i + p.2)) :=
    contDiff_fst.prodMk ((contDiff_const.mul (contDiff_fst.pow i)).add contDiff_snd)
  have hα'c : ContDiff ℝ m α' := hα.comp (hsh.of_le le_top)
  have hβ'c : ContDiff ℝ m β' :=
    (hβ.comp (hsh.of_le le_top)).sub ((hα'c.mul (contDiff_const.mul (contDiff_fst.pow i))).mul
      ((contDiff_binomQuot i).comp ((contDiff_fst.pow 2).mul hα'c)))
  -- the bracket `k` and its division
  set k : ℝ → ℝ := fun r => g r + c * βs (r, c * r ^ i) -
    c * α (r, c * r ^ i) * binomQuot i (r ^ 2 * α (r, c * r ^ i)) with hk
  have hj1m : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ m := by exact_mod_cast (by omega : j + 1 ≤ m)
  have hkc : ContDiff ℝ ((j : ℕ∞) + 1) k := by
    have hp : ContDiff ℝ ⊤ (fun r : ℝ => (r, c * r ^ i)) :=
      contDiff_id.prodMk (contDiff_const.mul (contDiff_id.pow i))
    have h1 : ContDiff ℝ (j + 1) (fun r => βs (r, c * r ^ i)) := hβs.comp (hp.of_le le_top)
    have h2 : ContDiff ℝ (j + 1) (fun r => α (r, c * r ^ i)) :=
      (hα.of_le hj1m).comp (hp.of_le le_top)
    have h3 : ContDiff ℝ (j + 1) k := (hg.add (contDiff_const.mul h1)).sub
      ((contDiff_const.mul h2).mul ((contDiff_binomQuot i).comp ((contDiff_id.pow 2).mul h2)))
    exact_mod_cast h3
  have hk0 : k 0 = 0 := by
    have hi0 : (0:ℝ) ^ i = 0 := zero_pow (by omega)
    simp only [hk, hi0, mul_zero, zero_pow two_ne_zero, zero_mul, binomQuot_zero]
    rw [hβs00]
    have hden : b - i * α (0, 0) ≠ 0 := hres
    rw [hc]; field_simp; ring
  obtain ⟨g', hg', hkg'⟩ := contDiff_div_id hkc hk0
  refine ⟨c, α', β', g', hα'c, hβ'c, hg', fun r => ?_, fun p => rfl, fun v => ?_,
    fun r v => ?_, rfl⟩
  · -- `β' (r, 0) = rⁱ⁺¹ g' r`
    have h1 := hβsd r (c * r ^ i)
    have h2 := hkg' r
    simp only [hk] at h2
    simp only [hβ', hα', add_zero]
    rw [hβg] at h1
    have e : r ^ (i + 1) = r ^ i * r := pow_succ r i
    rw [e]
    linear_combination h1 + r ^ i * h2
  · have hi0 : (0:ℝ) ^ i = 0 := zero_pow (by omega)
    simp [hβ', hα', hi0]
  · have hsp := binomQuot_spec i (r ^ 2 * α' (r, v))
    have : r + r ^ 3 * α' (r, v) = r * (1 + r ^ 2 * α' (r, v)) := by ring
    simp only [hβ']
    rw [this, mul_pow]
    linear_combination c * r ^ i * hsp

/-- **Normalization of the chart to order `N`.** For the chart `ρ = r + r³ α`, `σ = u + r² β`
(`α`, `β` of class `Cᵐ`, `N + 1 ≤ m`, `β (0, 0) = 0`, `α (0, 0) < 0 < ∂ᵤβ (0, 0)`) there are
coefficients `c₁, …, c_N` and, for `P r = ∑ cᵢ rⁱ`, a chart `α' (r, v) = α (r, P r + v)`, `β'` of
class `Cᵐ` with `β' (0, ·) = β (0, ·)`, `β' (r, 0) = r^{N+1} g r` (`g` of class `C^{m−N−1}`) and
`P (r + r³ α') − P r = r² (β (r, P r + v) − β' (r, v))`. The coefficients solve
`cᵢ (b − i α(0,0)) = −(rⁱ-coefficient)`, never resonant since `b − i α(0,0) > 0`; in particular
`c₁ = −∂ᵣβ (0, 0) / (∂ᵤβ (0, 0) − α (0, 0))`. -/
@[tmio T, powerlib_foundation] theorem chart_normalize {m : ℕ} (N : ℕ) (hN : N + 1 ≤ m)
    {α β : ℝ × ℝ → ℝ} (hα : ContDiff ℝ m α) (hβ : ContDiff ℝ m β) (h00 : β (0, 0) = 0)
    (ha : α (0, 0) < 0) (hb : 0 < deriv (fun u => β (0, u)) 0) :
    ∃ (c : ℕ → ℝ) (α' β' : ℝ × ℝ → ℝ) (g : ℝ → ℝ), ContDiff ℝ m α' ∧ ContDiff ℝ m β' ∧
      ContDiff ℝ (m - (N + 1) : ℕ) g ∧ (∀ r, β' (r, 0) = r ^ (N + 1) * g r) ∧
      (∀ p, α' p = α (p.1, (∑ i ∈ Finset.range N, c (i + 1) * p.1 ^ (i + 1)) + p.2)) ∧
      (∀ v, β' (0, v) = β (0, v)) ∧
      (∀ r v, (∑ i ∈ Finset.range N, c (i + 1) * (r + r ^ 3 * α' (r, v)) ^ (i + 1)) -
        (∑ i ∈ Finset.range N, c (i + 1) * r ^ (i + 1)) =
        r ^ 2 * (β (r, (∑ i ∈ Finset.range N, c (i + 1) * r ^ (i + 1)) + v) - β' (r, v))) ∧
      (1 ≤ N → c 1 = -deriv (fun r => β (r, 0)) 0 /
        (deriv (fun u => β (0, u)) 0 - α (0, 0))) := by
  induction N with
  | zero =>
    have hm1 : ((m - 1 : ℕ) : WithTop ℕ∞) + 1 = m := by
      have : m - 1 + 1 = m := by omega
      exact_mod_cast this
    obtain ⟨g, hg, hrg⟩ := contDiff_div_id (k := fun r => β (r, 0)) (j := (m - 1 : ℕ))
      (hm1 ▸ (hβ.comp (contDiff_id.prodMk contDiff_const))) h00
    refine ⟨fun _ => 0, α, β, g, hα, hβ, by rw [zero_add]; exact hg, fun r => by simpa using hrg r,
      fun p => by simp, fun v => rfl, fun r v => by simp, fun h => absurd h (by norm_num)⟩
  | succ N ih =>
    obtain ⟨c, α₁, β₁, g, hα₁, hβ₁, hg, hβ₁g, hα₁e, hβ₁0, hid, hc1⟩ := ih (by omega)
    have hα₁00 : α₁ (0, 0) = α (0, 0) := by rw [hα₁e]; simp
    have hβ₁d : deriv (fun u => β₁ (0, u)) 0 = deriv (fun u => β (0, u)) 0 := by
      congr 1; funext u; exact hβ₁0 u
    have hres : deriv (fun u => β₁ (0, u)) 0 - ((N + 1 : ℕ) : ℝ) * α₁ (0, 0) ≠ 0 := by
      rw [hβ₁d, hα₁00]; have : (0:ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    have hgj : ContDiff ℝ ((m - (N + 2) : ℕ) + 1 : ℕ) g := by
      have : m - (N + 2) + 1 = m - (N + 1) := by omega
      rw [this]; exact hg
    obtain ⟨cN, α₂, β₂, g₂, hα₂, hβ₂, hg₂, hβ₂g, hα₂e, hβ₂0, hid₂, hcN⟩ :=
      shift_one_step (i := N + 1) (j := m - (N + 2)) hα₁ hβ₁ (by omega)
        (by exact_mod_cast hgj) (by omega) hβ₁g hres
    set c' : ℕ → ℝ := fun n => if n = N + 1 then cN else c n with hc'
    have hsum : ∀ x : ℝ, ∑ i ∈ Finset.range (N + 1), c' (i + 1) * x ^ (i + 1) =
        (∑ i ∈ Finset.range N, c (i + 1) * x ^ (i + 1)) + cN * x ^ (N + 1) := by
      intro x
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hne : ¬ (i + 1 = N + 1) := by have := Finset.mem_range.1 hi; omega
        simp only [hc', hne, ↓reduceIte]
      · simp [hc']
    refine ⟨c', α₂, β₂, g₂, hα₂, hβ₂, by simpa using hg₂, hβ₂g, fun p => ?_, fun v => ?_,
      fun r v => ?_, fun h => ?_⟩
    · rw [hα₂e, hα₁e, hsum, add_assoc]
    · rw [hβ₂0, hβ₁0]
    · have h1 := hid r (cN * r ^ (N + 1) + v)
      have h2 := hid₂ r v
      have hα₂r : α₂ (r, v) = α₁ (r, cN * r ^ (N + 1) + v) := by rw [hα₂e]
      rw [← hα₂r] at h1
      have e : (∑ i ∈ Finset.range N, c (i + 1) * r ^ (i + 1)) + (cN * r ^ (N + 1) + v) =
          (∑ i ∈ Finset.range N, c (i + 1) * r ^ (i + 1)) + cN * r ^ (N + 1) + v :=
        (add_assoc _ _ _).symm
      rw [e] at h1
      simp only [hsum]
      linear_combination h1 + h2
    · rcases Nat.eq_zero_or_pos N with hN0 | hNpos
      · subst hN0
        -- the first coefficient
        have hc'1 : c' 1 = cN := by simp [hc']
        rw [hc'1, hcN, hβ₁d, hα₁00]
        have hg0 : g 0 = deriv (fun r => β (r, 0)) 0 := by
          have hfun : (fun r => β (r, 0)) = fun r => r * g r := by
            funext r
            rcases eq_or_ne r 0 with hr | hr
            · subst hr; rw [h00, zero_mul]
            · have e := hid r 0
              simp only [Finset.range_zero, Finset.sum_empty, sub_self, zero_add] at e
              have hd : β (r, 0) - β₁ (r, 0) = 0 := by
                rcases mul_eq_zero.1 e.symm with h | h
                · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) hr
                · exact h
              have := hβ₁g r
              rw [zero_add, pow_one] at this
              linarith
          rw [hfun]
          have hgd : DifferentiableAt ℝ g 0 :=
            (hg.differentiable (by
              have : m - (0 + 1) ≠ 0 := by omega
              exact_mod_cast this)).differentiableAt
          have hd : HasDerivAt (fun r => r * g r) (g 0) 0 :=
            ((hasDerivAt_id' (0:ℝ)).mul hgd.hasDerivAt).congr_deriv (by simp)
          exact hd.deriv.symm
        rw [hg0]; simp
      · have := hc1 hNpos
        simp only [hc']
        have hne : (1 : ℕ) ≠ N + 1 := by omega
        simp only [hne, ↓reduceIte]; exact this

/-! ### Vanishing derivatives from a bound -/

/-- A polynomial `∑_{k ≤ N} aₖ rᵏ` that is `o(r^N)` at `0` (punctured) has all coefficients `0`. -/
@[tmio T, powerlib_foundation] private theorem poly_coeff_zero_of_isLittleO :
    ∀ (N : ℕ) (a : ℕ → ℝ),
      (fun r : ℝ => ∑ k ∈ Finset.range (N + 1), a k * r ^ k) =o[𝓝[≠] 0] (fun r => r ^ N) →
      ∀ k ≤ N, a k = 0 := by
  intro N
  induction N with
  | zero =>
    intro a h k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at h
    have ht := (Asymptotics.isLittleO_one_iff ℝ).1 h
    exact tendsto_nhds_unique tendsto_const_nhds ht
  | succ N ih =>
    intro a h k hk
    -- `a 0 = 0`: the sum tends to `a 0` and to `0`
    have hsum_t : Tendsto (fun r : ℝ => ∑ k ∈ Finset.range (N + 2), a k * r ^ k) (𝓝[≠] 0)
        (𝓝 (a 0)) := by
      have hc : Continuous (fun r : ℝ => ∑ k ∈ Finset.range (N + 2), a k * r ^ k) := by
        fun_prop
      have h0 : Tendsto (fun r : ℝ => ∑ k ∈ Finset.range (N + 2), a k * r ^ k) (𝓝[≠] (0:ℝ))
          (𝓝 (∑ k ∈ Finset.range (N + 2), a k * (0:ℝ) ^ k)) :=
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hv : ∑ k ∈ Finset.range (N + 2), a k * (0:ℝ) ^ k = a 0 := by
        rw [Finset.sum_range_succ']; simp
      rwa [hv] at h0
    have hpow_t : Tendsto (fun r : ℝ => r ^ (N + 1)) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      have := ((continuous_pow (N + 1)).tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
      simpa using this
    have ha0 : a 0 = 0 := tendsto_nhds_unique hsum_t (h.trans_tendsto hpow_t)
    -- divide by `r`
    have hq : (fun r : ℝ => ∑ k ∈ Finset.range (N + 1), a (k + 1) * r ^ k) =o[𝓝[≠] 0]
        (fun r => r ^ N) := by
      have h2 := (Asymptotics.isBigO_refl (fun r : ℝ => r⁻¹) (𝓝[≠] 0)).mul_isLittleO h
      refine (h2.congr' ?_ ?_)
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have hr0 : r ≠ 0 := hr
        rw [Finset.sum_range_succ', ha0]
        simp only [pow_zero, mul_one, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp
        ring
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have hr0 : r ≠ 0 := hr
        field_simp
        ring
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0; exact ha0
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact ih (fun k => a (k + 1)) hq k' (by omega)

/-- **Vanishing jet from a bound.** If `f` is `C^N` and `f = O(r^{N+1})` at `0`, then
`f⁽ⁱ⁾ (0) = 0` for `i ≤ N` (Taylor–Peano, `taylor_isLittleO_univ`). -/
@[tmio T, powerlib_foundation] theorem iteratedDeriv_eq_zero_of_isBigO {f : ℝ → ℝ} {N : ℕ}
    (hf : ContDiff ℝ N f) (hb : f =O[𝓝 0] fun r => r ^ (N + 1)) :
    ∀ i ≤ N, iteratedDeriv i f 0 = 0 := by
  have hT := taylor_isLittleO_univ (x₀ := 0) hf
  have hr : (fun r : ℝ => r ^ (N + 1)) =o[𝓝 0] fun r => r ^ N := by
    have h1 : (fun r : ℝ => r) =o[𝓝 0] fun _ => (1:ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 tendsto_id
    have := h1.mul_isBigO (Asymptotics.isBigO_refl (fun r : ℝ => r ^ N) (𝓝 0))
    simpa [pow_succ, mul_comm] using this
  have hf' : f =o[𝓝 0] fun r => r ^ N := hb.trans_isLittleO hr
  have hTo : (fun r => taylorWithinEval f N Set.univ 0 r) =o[𝓝 0] fun r => r ^ N := by
    have := hf'.sub (hT.congr_right (fun r => by simp))
    simpa using this
  have hpoly := poly_coeff_zero_of_isLittleO N (fun k => (k.factorial : ℝ)⁻¹ *
    iteratedDeriv k f 0) (by
      refine (hTo.mono nhdsWithin_le_nhds).congr_left fun r => ?_
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [iteratedDerivWithin_univ, smul_eq_mul, sub_zero]; ring)
  intro i hi
  have := hpoly i hi
  have hne : (i.factorial : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast i.factorial_ne_zero)
  exact (mul_eq_zero.1 this).resolve_left hne

/-- A factorization `f r = r^{N+1} g r` with `g` continuous and `f` of class `C^N` gives a
vanishing `N`-jet. -/
@[tmio T, powerlib_foundation] theorem iteratedDeriv_eq_zero_of_factor {f g : ℝ → ℝ} {N : ℕ}
    (hf : ContDiff ℝ N f) (hg : Continuous g) (hfg : ∀ r, f r = r ^ (N + 1) * g r) :
    ∀ i ≤ N, iteratedDeriv i f 0 = 0 := by
  refine iteratedDeriv_eq_zero_of_isBigO hf ?_
  have hgb : g =O[𝓝 0] fun _ => (1:ℝ) :=
    (hg.tendsto 0).isBigO_one ℝ
  have := (Asymptotics.isBigO_refl (fun r : ℝ => r ^ (N + 1)) (𝓝 0)).mul hgb
  simpa [funext hfg] using this

/-! ### From the Möbius chart to the additive chart -/

/-- A smooth clamp: `clampS s = s` for `s ≥ −1/2` and `clampS s ≥ −3/4` everywhere. -/
def clampS (s : ℝ) : ℝ := s + (-3 / 4 - s) * Real.smoothTransition (-4 * s - 2)

@[tmio T, powerlib_foundation] theorem clampS_eq {s : ℝ} (hs : -1 / 2 ≤ s) : clampS s = s := by
  rw [clampS, Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

@[tmio T, powerlib_foundation] theorem clampS_ge (s : ℝ) : -3 / 4 ≤ clampS s := by
  unfold clampS
  have h0 := Real.smoothTransition.nonneg (-4 * s - 2)
  have h1 := Real.smoothTransition.le_one (-4 * s - 2)
  by_cases hs : -1 / 2 ≤ s
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; linarith
  · by_cases hs' : s ≤ -3 / 4
    · rw [Real.smoothTransition.one_of_one_le (by linarith)]; linarith
    · nlinarith

@[tmio T, powerlib_foundation] theorem contDiff_clampS {n : ℕ∞} : ContDiff ℝ n clampS := by
  unfold clampS
  exact contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The additive chart of a Möbius chart: `β (r, u) = (β₁ − u α) / (1 + clampS (r² α))`. -/
def addChart (α β₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (β₁ p - p.2 * α p) / (1 + clampS (p.1 ^ 2 * α p))

@[tmio T, powerlib_foundation] theorem contDiff_addChart {n : ℕ∞} {α β₁ : ℝ × ℝ → ℝ}
    (hα : ContDiff ℝ n α) (hβ₁ : ContDiff ℝ n β₁) : ContDiff ℝ n (addChart α β₁) := by
  unfold addChart
  refine (hβ₁.sub (contDiff_snd.mul hα)).div
    (contDiff_const.add (contDiff_clampS.comp ((contDiff_fst.pow 2).mul hα))) fun p => ?_
  have := clampS_ge (p.1 ^ 2 * α p); linarith

@[tmio T, powerlib_foundation] theorem addChart_zero {α β₁ : ℝ × ℝ → ℝ} (u : ℝ) :
    addChart α β₁ (0, u) = β₁ (0, u) - u * α (0, u) := by
  simp [addChart, clampS_eq (show -1 / 2 ≤ (0:ℝ) by norm_num)]

/-- **Möbius invariance is additive invariance.** If `r² α (r, u) ≥ −1/2`, then
`v (1 + r² α) = u + r² β₁` iff `v = u + r² addChart α β₁ (r, u)`. -/
@[tmio T, powerlib_foundation] theorem mobius_iff_add {α β₁ : ℝ × ℝ → ℝ} {r u v : ℝ}
    (h : -1 / 2 ≤ r ^ 2 * α (r, u)) :
    v * (1 + r ^ 2 * α (r, u)) = u + r ^ 2 * β₁ (r, u) ↔
      v = u + r ^ 2 * addChart α β₁ (r, u) := by
  have hpos : 0 < 1 + r ^ 2 * α (r, u) := by linarith
  simp only [addChart, clampS_eq h]
  constructor
  · intro hv
    field_simp
    linear_combination hv
  · intro hv
    rw [hv]
    field_simp
    ring

end powerlib.Map.ParabolicChartNormalize
