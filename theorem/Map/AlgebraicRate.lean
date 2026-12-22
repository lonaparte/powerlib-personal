import theorem.Map.Defs

/-! # Algebraic rates: comparison with `t ↦ t − c t^{m+1}`

A Lyapunov function that decreases along a map like the scalar map `t ↦ t − c t^{m+1}` decays
algebraically, `V_k^{−m} ≥ V_0^{−m} + m c k`; if it also decreases no faster than
`t ↦ t − C t^{m+1}`, then `V_k^{−m} ≤ V_0^{−m} + 2 m C k`, so `V_k ≍ k^{−1/m}` from both sides.

* **One step** (`pow_mul_one_add_le_of_step`, `le_pow_mul_one_add_of_step`): for `0 ≤ b`,
  `b ≤ a − c a^{m+1}` gives `bᵐ (1 + m c aᵐ) ≤ aᵐ` (Bernoulli: `(1 − x)ᵐ (1 + m x) ≤ (1 − x²)ᵐ`);
  for `0 ≤ a`, `m C aᵐ ≤ 1/2` and `a − C a^{m+1} ≤ b` it gives `aᵐ ≤ bᵐ (1 + 2 m C aᵐ)`
  (`(1 − y)ᵐ ≥ 1 − m y`).
* **Along a sequence** (`pow_iterate_upper`, `pow_iterate_lower`):
  `v_kᵐ (1 + m c k v_0ᵐ) ≤ v_0ᵐ` and, when `v_k ≤ v_0` and `m C v_0ᵐ ≤ 1/2`,
  `v_0ᵐ ≤ v_kᵐ (1 + 2 m C k v_0ᵐ)`; in inverse form
  `v_0^{−m} + m c k ≤ v_k^{−m} ≤ v_0^{−m} + 2 m C k`.
* **Along the orbits of a map** (`rate_of_lyapunov_pow`): if `0` is Lyapunov stable for
  `F : ℝⁿ → ℝⁿ` and `V ≥ 0` satisfies `V(F y) ≤ V(y) − c V(y)^{m+1}` on a ball, the bound holds
  along every orbit starting close to `0`; with `V(y) − C V(y)^{m+1} ≤ V(F y)` the lower bound
  too. With `a ‖y‖² ≤ V(y) ≤ b ‖y‖²` (`norm_rate_of_lyapunov_pow`):
  `aᵐ ‖Fᵏ y‖^{2m} (1 + m c aᵐ k ‖y‖^{2m}) ≤ bᵐ ‖y‖^{2m}` and
  `aᵐ ‖y‖^{2m} ≤ bᵐ ‖Fᵏ y‖^{2m} (1 + 2 m C bᵐ k ‖y‖^{2m})`: `‖Fᵏ y‖ ≍ k^{−1/(2m)}`.
* **No threshold uniform in the start** (`tendsto_threshold_of_lower_rate`): at a fixed point
  `p` of a map continuous at `p`, a lower rate `A ≤ k ‖Pᵏ(p + e) − p‖^m` (`m > 0`) that holds for
  `k ≥ κ(e)` forces `κ(e) → ∞` as `e → 0`, since `N ‖Pᴺ(p + e) − p‖^m → 0`; so no `A`, `K₀`
  serve all the starts of a punctured ball. Only the constant `A` can be uniform.

Scope.
* Maps of `ℝⁿ = EuclideanSpace ℝ (Fin n)` with the semantics of `theorem/Map/Defs.lean`;
  Lyapunov stability is a hypothesis (it follows from the decrease and two-sided bounds
  `a ‖y‖² ≤ V(y) ≤ b ‖y‖²`: `Map.localAsymptoticStable_of_lyapunov_pow`). The
  constants are explicit; the exact limit `k V_kᵐ → 1/(m c)` needs `V(F y) − V(y) + c V(y)^{m+1}`
  to be `o(V^{m+1})` (`Map.NeimarkSackerRate.inv_pow_iterate`, `ns_rate`), not assumed here.
* `tendsto_threshold_of_lower_rate`: a map of any real normed space `E ≠ 0`, continuous at its
  fixed point (e.g. a Poincaré map on `Fin n → ℝ`); a continuous-time rate `A ≤ σ d(σ)^m` has the
  same obstruction through its returns, not stated separately.
* Generic; nothing here describes a physical system (foundation).

Source: the comparison of a slowly contracting map with the scalar map `t ↦ t − c t^{m+1}`
(e.g. the algebraic decay at a non-hyperbolic fixed point, Kuznetsov, *Elements of Applied
Bifurcation Theory* (3rd ed.), §9.5); Bernoulli's inequality. Used for the two-sided rate
`‖Fᵏ y‖ ≍ k^{−1/2}` in the stable case of the resonance `1:4` (`Map.resonance14`,
`theorem/Map/StrongResonance.lean`) and, on its band `|d| = |c₁|`
(`StrongResonanceBoundary.resonance14_boundary`), the two-sided band bounds
`k^{−1/2} ≲ ‖Fᵏ y‖ ≲ k^{−1/4}` on a ball (`m = 1` and `m = 2`; the lower exponent is sharp,
`StrongResonanceBoundary.r14Example_fast_ray`) and `‖Fᵏ y‖ ≳ k^{−1/4}` off a sector around the
fast ray (`pow_iterate_lower`).

Results.
* `pow_mul_one_add_le_of_step`, `le_pow_mul_one_add_of_step` — one step.
* **`pow_iterate_upper`**, **`pow_iterate_lower`** — along a sequence.
* **`rate_of_lyapunov_pow`**, **`norm_rate_of_lyapunov_pow`**, `norm_lower_rate_of_step` — along
  the orbits of a map.
* `tendsto_threshold_of_lower_rate` — the threshold of a lower rate is not uniform in the start.
* `lower_of_bound`, `eventually_two_mul_norm_sub_lt`, `lower_of_shadow`, `rate_of_shadow` —
  eventual rates of sequences: from a uniform bound `Z ≤ B u_k (1 + B k Z)`, and along a
  geometric shadowing `‖u_k − v_k‖ ≤ c ϑᵏ` (any seminormed group).

Corrections.
None: an extension (two-sided algebraic rates from a Lyapunov function).

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

namespace powerlib.Map.AlgebraicRate

/-! ## One step of `t ↦ t − c t^{m+1}` -/

/-- **One step, the upper bound.** For `0 ≤ b ≤ a − c a^{m+1}` (`0 ≤ a`, `0 ≤ c`):
`bᵐ (1 + m c aᵐ) ≤ aᵐ`. -/
@[tmio T, powerlib_foundation] theorem pow_mul_one_add_le_of_step {a b c : ℝ} {m : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b ≤ a - c * a ^ (m + 1)) :
    b ^ m * (1 + m * c * a ^ m) ≤ a ^ m := by
  rcases ha.eq_or_lt with h0 | hpos
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm]
    · rw [← h0] at h ⊢
      have hb0 : b = 0 := le_antisymm (by simpa using h) hb
      rw [hb0, zero_pow hm.ne', zero_mul]
  · set x := c * a ^ m with hx
    have hx0 : 0 ≤ x := by positivity
    have e : a * (1 - c * a ^ m) = a - c * a ^ (m + 1) := by ring
    have hb' : b ≤ a * (1 - x) := by rw [hx, e]; exact h
    have hx1 : 0 ≤ 1 - x := by
      by_contra hcon
      have : a * (1 - x) < 0 := mul_neg_of_pos_of_neg hpos (by linarith)
      linarith
    have h1 : b ^ m ≤ a ^ m * (1 - x) ^ m := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hb hb' m
    have h2 : 1 + m * x ≤ (1 + x) ^ m := one_add_mul_le_pow (by linarith) m
    have h3 : (1 - x) ^ m * (1 + x) ^ m ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have h4 : b ^ m * (1 + m * x) ≤ a ^ m * ((1 - x) ^ m * (1 + x) ^ m) := by
      calc b ^ m * (1 + m * x) ≤ (a ^ m * (1 - x) ^ m) * (1 + x) ^ m :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = a ^ m * ((1 - x) ^ m * (1 + x) ^ m) := by ring
    calc b ^ m * (1 + m * c * a ^ m) = b ^ m * (1 + m * x) := by rw [hx]; ring
      _ ≤ a ^ m * ((1 - x) ^ m * (1 + x) ^ m) := h4
      _ ≤ a ^ m * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = a ^ m := mul_one _

/-- **One step, the lower bound.** For `0 ≤ a`, `0 ≤ C`, `m C aᵐ ≤ 1/2` and
`a − C a^{m+1} ≤ b`: `aᵐ ≤ bᵐ (1 + 2 m C aᵐ)`. -/
@[tmio T, powerlib_foundation] theorem le_pow_mul_one_add_of_step {a b C : ℝ} {m : ℕ}
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hCa : m * C * a ^ m ≤ 1 / 2) (h : a - C * a ^ (m + 1) ≤ b) :
    a ^ m ≤ b ^ m * (1 + 2 * m * C * a ^ m) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simp [hm]
  set y := C * a ^ m with hy
  have hy0 : 0 ≤ y := by positivity
  have e0 : (m : ℝ) * (C * a ^ m) = m * C * a ^ m := by ring
  have hmy : m * y ≤ 1 / 2 := by rw [hy, e0]; exact hCa
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hy1 : y ≤ 1 / 2 := by nlinarith
  have e1 : a * (1 - C * a ^ m) = a - C * a ^ (m + 1) := by ring
  have hb' : a * (1 - y) ≤ b := by rw [hy, e1]; exact h
  have h0 : 0 ≤ a * (1 - y) := mul_nonneg ha (by linarith)
  have h1 : a ^ m * (1 - y) ^ m ≤ b ^ m := by
    rw [← mul_pow]; exact pow_le_pow_left₀ h0 hb' m
  have h2 : 1 - m * y ≤ (1 - y) ^ m := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -y by linarith) m
    rw [← sub_eq_add_neg] at this
    linarith [show (m : ℝ) * -y = -(m * y) by ring]
  have h3 : a ^ m * (1 - m * y) ≤ b ^ m := le_trans
    (mul_le_mul_of_nonneg_left h2 (by positivity)) h1
  have hapos : 0 ≤ a ^ m := by positivity
  have hfac : 0 ≤ 1 + 2 * m * y := by positivity
  calc a ^ m ≤ a ^ m * ((1 - m * y) * (1 + 2 * m * y)) := by
        have hz0 : 0 ≤ (m : ℝ) * y := by positivity
        have : 1 ≤ (1 - m * y) * (1 + 2 * m * y) := by
          nlinarith [mul_nonneg hz0 (by linarith : (0 : ℝ) ≤ 1 - 2 * (m * y))]
        nlinarith
    _ = (a ^ m * (1 - m * y)) * (1 + 2 * m * y) := by ring
    _ ≤ b ^ m * (1 + 2 * m * y) := mul_le_mul_of_nonneg_right h3 hfac
    _ = b ^ m * (1 + 2 * m * C * a ^ m) := by rw [hy]; ring

/-! ## Along a sequence -/

/-- **The algebraic upper bound along a sequence.** If `0 ≤ v_k` and
`v_{k+1} ≤ v_k − c v_k^{m+1}` (`0 ≤ c`), then `v_kᵐ (1 + m c k v_0ᵐ) ≤ v_0ᵐ` for every `k`, i.e.
`v_k^{−m} ≥ v_0^{−m} + m c k`. -/
@[tmio T, powerlib_foundation] theorem pow_iterate_upper {v : ℕ → ℝ} {c : ℝ} {m : ℕ}
    (hv : ∀ k, 0 ≤ v k) (hc : 0 ≤ c) (hstep : ∀ k, v (k + 1) ≤ v k - c * v k ^ (m + 1))
    (k : ℕ) : v k ^ m * (1 + m * c * k * v 0 ^ m) ≤ v 0 ^ m := by
  induction k with
  | zero => simp
  | succ k ih =>
    set s := v 0 ^ m with hs
    set u := v k ^ m with hu
    set w := v (k + 1) ^ m with hw
    have hs0 : 0 ≤ s := pow_nonneg (hv 0) m
    have hu0 : 0 ≤ u := pow_nonneg (hv k) m
    have hw0 : 0 ≤ w := pow_nonneg (hv (k + 1)) m
    have h1 : w * (1 + m * c * u) ≤ u := pow_mul_one_add_le_of_step (hv k) (hv (k + 1)) hc
      (hstep k)
    have hq : 0 < 1 + m * c * u := by positivity
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : w * (1 + m * c * ((k + 1 : ℕ) : ℝ) * s) * (1 + m * c * u) ≤ s * (1 + m * c * u) := by
      have h2 : w * (1 + m * c * u) * (1 + m * c * ((k + 1 : ℕ) : ℝ) * s) ≤
          u * (1 + m * c * ((k + 1 : ℕ) : ℝ) * s) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : u * (1 + m * c * ((k + 1 : ℕ) : ℝ) * s) = u * (1 + m * c * k * s) + m * c * s * u :=
        by push_cast; ring
      have h4 : m * c * s * u ≤ s * (m * c * u) := le_of_eq (by ring)
      nlinarith
    exact le_of_mul_le_mul_right e hq

/-- **The algebraic lower bound along a sequence.** If `0 ≤ v_k ≤ v_0`, `m C v_0ᵐ ≤ 1/2` (`0 ≤ C`,
`1 ≤ m`) and `v_k − C v_k^{m+1} ≤ v_{k+1}`, then `v_0ᵐ ≤ v_kᵐ (1 + 2 m C k v_0ᵐ)` for every `k`,
i.e. `v_k^{−m} ≤ v_0^{−m} + 2 m C k`. -/
@[tmio T, powerlib_foundation] theorem pow_iterate_lower {v : ℕ → ℝ} {C : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hv : ∀ k, 0 ≤ v k) (hC : 0 ≤ C) (hmono : ∀ k, v k ≤ v 0)
    (hC0 : m * C * v 0 ^ m ≤ 1 / 2) (hstep : ∀ k, v k - C * v k ^ (m + 1) ≤ v (k + 1))
    (k : ℕ) : v 0 ^ m ≤ v k ^ m * (1 + 2 * m * C * k * v 0 ^ m) := by
  rcases (hv 0).eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg (hv k) m) (by simp)
  set s := v 0 ^ m with hs
  have hs0 : 0 < s := by positivity
  have hsmall : ∀ j, m * C * v j ^ m ≤ 1 / 2 := fun j =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv j) (hmono j) m) (by positivity))
      hC0
  -- positivity and the inverse form
  have key : ∀ j, 0 < v j ∧ (v j ^ m)⁻¹ ≤ s⁻¹ + 2 * m * C * j := by
    intro j
    induction j with
    | zero => simp [hpos, hs]
    | succ j ih =>
      obtain ⟨hj, hinv⟩ := ih
      have h1 := le_pow_mul_one_add_of_step (hv j) hC (hsmall j) (hstep j)
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hCj : C * v j ^ m ≤ 1 / 2 := by
        have := hsmall j
        have : C * v j ^ m ≤ m * C * v j ^ m := by
          have : 0 ≤ C * v j ^ m := by positivity
          nlinarith
        linarith
      have hpos' : 0 < v (j + 1) := by
        have := hstep j
        have : v j * (1 / 2) ≤ v j - C * v j ^ (m + 1) := by
          have e : v j - C * v j ^ (m + 1) = v j * (1 - C * v j ^ m) := by ring
          rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) (hv j)
        linarith
      refine ⟨hpos', ?_⟩
      have hu : 0 < v j ^ m := by positivity
      have hw : 0 < v (j + 1) ^ m := by positivity
      have h2 : (v (j + 1) ^ m)⁻¹ ≤ (v j ^ m)⁻¹ + 2 * m * C := by
        rw [inv_le_iff_one_le_mul₀' hw]
        have : (v j ^ m) * ((v j ^ m)⁻¹ + 2 * m * C) = 1 + 2 * m * C * v j ^ m := by
          field_simp
        calc (1 : ℝ) ≤ (1 + 2 * m * C * v j ^ m) * (v (j + 1) ^ m) / v j ^ m := by
              rw [le_div_iff₀ hu]; linarith
          _ = v (j + 1) ^ m * ((v j ^ m)⁻¹ + 2 * m * C) := by field_simp
      push_cast
      linarith
  obtain ⟨hk, hinv⟩ := key k
  have hu : 0 < v k ^ m := by positivity
  have := mul_le_mul_of_nonneg_left hinv (le_of_lt (mul_pos hu hs0))
  have e1 : v k ^ m * s * (v k ^ m)⁻¹ = s := by field_simp
  have e2 : v k ^ m * s * (s⁻¹ + 2 * m * C * k) = v k ^ m * (1 + 2 * m * C * k * s) := by
    field_simp
  rw [e1, e2] at this
  exact this

/-! ## Along the orbits of a map -/

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- **Algebraic rates along the orbits of a map.** Let `0` be Lyapunov stable for
`F : ℝⁿ → ℝⁿ` and let `V ≥ 0` satisfy `V(F y) ≤ V(y) − c V(y)^{m+1}` (`0 ≤ c`) on the ball
`‖y‖ < r`. Then there is `δ > 0` such that every orbit starting at `‖y‖ < δ` stays in the ball,
with `V(Fᵏ y)ᵐ (1 + m c k V(y)ᵐ) ≤ V(y)ᵐ`; if moreover `V(z) − C V(z)^{m+1} ≤ V(F z)` on the ball
(`0 ≤ C`, `1 ≤ m`) and `m C V(y)ᵐ ≤ 1/2`, then `V(y)ᵐ ≤ V(Fᵏ y)ᵐ (1 + 2 m C k V(y)ᵐ)`:
`V(y)^{−m} + m c k ≤ V(Fᵏ y)^{−m} ≤ V(y)^{−m} + 2 m C k` (`pow_iterate_upper`,
`pow_iterate_lower`). -/
@[tmio T, powerlib_foundation] theorem rate_of_lyapunov_pow {F : ℝⁿ → ℝⁿ} {V : ℝⁿ → ℝ}
    {r c : ℝ} {m : ℕ} (hr : 0 < r) (hLS : LyapunovStable F 0) (hc : 0 ≤ c)
    (hV0 : ∀ y, ‖y‖ < r → 0 ≤ V y)
    (hdec : ∀ y, ‖y‖ < r → V (F y) ≤ V y - c * V y ^ (m + 1)) :
    ∃ δ > 0, ∀ y, ‖y‖ < δ → ∀ k : ℕ, ‖F^[k] y‖ < r ∧
      V (F^[k] y) ^ m * (1 + m * c * k * V y ^ m) ≤ V y ^ m ∧
      ∀ C : ℝ, 0 ≤ C → 1 ≤ m → (∀ z, ‖z‖ < r → V z - C * V z ^ (m + 1) ≤ V (F z)) →
        m * C * V y ^ m ≤ 1 / 2 → V y ^ m ≤ V (F^[k] y) ^ m * (1 + 2 * m * C * k * V y ^ m) := by
  obtain ⟨δ, hδ, hball⟩ := hLS r hr
  refine ⟨δ, hδ, fun y hy k => ?_⟩
  have hin : ∀ j, ‖F^[j] y‖ < r := fun j => by
    simpa using hball y (by simpa using hy) j
  set v : ℕ → ℝ := fun j => V (F^[j] y) with hvdef
  have hv : ∀ j, 0 ≤ v j := fun j => hV0 _ (hin j)
  have hstep : ∀ j, v (j + 1) ≤ v j - c * v j ^ (m + 1) := fun j => by
    simp only [hvdef, Function.iterate_succ_apply']
    exact hdec _ (hin j)
  have hv0 : v 0 = V y := rfl
  refine ⟨hin k, by simpa [hv0] using pow_iterate_upper hv hc hstep k, fun C hC hm hinc hC0 => ?_⟩
  have hmono : ∀ j, v j ≤ v 0 := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have := hstep j
      have : 0 ≤ c * v j ^ (m + 1) := mul_nonneg hc (pow_nonneg (hv j) _)
      linarith
  have hlow : ∀ j, v j - C * v j ^ (m + 1) ≤ v (j + 1) := fun j => by
    simp only [hvdef, Function.iterate_succ_apply']
    exact hinc _ (hin j)
  simpa [hv0] using pow_iterate_lower hm hv hC hmono (by simpa [hv0] using hC0) hlow k

/-- **Two-sided algebraic rates in the norm.** Under the hypotheses of `rate_of_lyapunov_pow` with
`a ‖y‖² ≤ V(y) ≤ b ‖y‖²` (`0 < a`) on the ball: there is `δ > 0` such that every orbit starting at
`‖y‖ < δ` satisfies `aᵐ ‖Fᵏ y‖^{2m} (1 + m c aᵐ k ‖y‖^{2m}) ≤ bᵐ ‖y‖^{2m}`, and, if
`V(z) − C V(z)^{m+1} ≤ V(F z)` on the ball and `m C (b ‖y‖²)ᵐ ≤ 1/2`,
`aᵐ ‖y‖^{2m} ≤ bᵐ ‖Fᵏ y‖^{2m} (1 + 2 m C bᵐ k ‖y‖^{2m})`: `‖Fᵏ y‖^{2m}` is comparable with
`‖y‖^{2m}/(1 + k ‖y‖^{2m})` from both sides. -/
@[tmio T, powerlib_foundation] theorem norm_rate_of_lyapunov_pow {F : ℝⁿ → ℝⁿ} {V : ℝⁿ → ℝ}
    {r a b c : ℝ} {m : ℕ} (hr : 0 < r) (hLS : LyapunovStable F 0) (ha : 0 < a) (hc : 0 ≤ c)
    (hlow : ∀ y, ‖y‖ < r → a * ‖y‖ ^ 2 ≤ V y) (hup : ∀ y, ‖y‖ < r → V y ≤ b * ‖y‖ ^ 2)
    (hdec : ∀ y, ‖y‖ < r → V (F y) ≤ V y - c * V y ^ (m + 1)) :
    ∃ δ > 0, ∀ y, ‖y‖ < δ → ∀ k : ℕ,
      a ^ m * ‖F^[k] y‖ ^ (2 * m) * (1 + m * c * a ^ m * k * ‖y‖ ^ (2 * m)) ≤
        b ^ m * ‖y‖ ^ (2 * m) ∧
      ∀ C : ℝ, 0 ≤ C → 1 ≤ m → (∀ z, ‖z‖ < r → V z - C * V z ^ (m + 1) ≤ V (F z)) →
        m * C * (b * ‖y‖ ^ 2) ^ m ≤ 1 / 2 →
        a ^ m * ‖y‖ ^ (2 * m) ≤
          b ^ m * ‖F^[k] y‖ ^ (2 * m) * (1 + 2 * m * C * b ^ m * k * ‖y‖ ^ (2 * m)) := by
  have hV0 : ∀ y, ‖y‖ < r → 0 ≤ V y := fun y hy =>
    le_trans (by positivity) (hlow y hy)
  obtain ⟨δ, hδ, hrate⟩ := rate_of_lyapunov_pow hr hLS hc hV0 hdec
  refine ⟨min δ r, lt_min hδ hr, fun y hy k => ?_⟩
  have hyδ : ‖y‖ < δ := hy.trans_le (min_le_left _ _)
  have hyr : ‖y‖ < r := hy.trans_le (min_le_right _ _)
  obtain ⟨hkr, hup', hlow'⟩ := hrate y hyδ k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpow : ∀ z : ℝⁿ, ‖z‖ ^ (2 * m) = (‖z‖ ^ 2) ^ m := fun z => by rw [pow_mul]
  set x := F^[k] y with hx
  have hxr : ‖x‖ < r := hkr
  have hV0y := hV0 y hyr
  have hV0x := hV0 x hxr
  have e1 : (a * ‖x‖ ^ 2) ^ m ≤ V x ^ m := pow_le_pow_left₀ (by positivity) (hlow x hxr) m
  have e2 : (a * ‖y‖ ^ 2) ^ m ≤ V y ^ m := pow_le_pow_left₀ (by positivity) (hlow y hyr) m
  have e3 : V y ^ m ≤ (b * ‖y‖ ^ 2) ^ m := pow_le_pow_left₀ hV0y (hup y hyr) m
  have e4 : V x ^ m ≤ (b * ‖x‖ ^ 2) ^ m := pow_le_pow_left₀ hV0x (hup x hxr) m
  refine ⟨?_, fun C hC hm hinc hsmall => ?_⟩
  · have h1 : a ^ m * ‖x‖ ^ (2 * m) * (1 + m * c * a ^ m * k * ‖y‖ ^ (2 * m)) =
        (a * ‖x‖ ^ 2) ^ m * (1 + m * c * k * (a * ‖y‖ ^ 2) ^ m) := by
      rw [hpow, hpow, mul_pow, mul_pow]; ring
    have h2 : b ^ m * ‖y‖ ^ (2 * m) = (b * ‖y‖ ^ 2) ^ m := by rw [hpow, mul_pow]
    rw [h1, h2]
    calc (a * ‖x‖ ^ 2) ^ m * (1 + m * c * k * (a * ‖y‖ ^ 2) ^ m)
        ≤ V x ^ m * (1 + m * c * k * V y ^ m) :=
          mul_le_mul e1 (by gcongr) (by positivity) (pow_nonneg hV0x m)
      _ ≤ V y ^ m := hup'
      _ ≤ (b * ‖y‖ ^ 2) ^ m := e3
  · have hs : m * C * V y ^ m ≤ 1 / 2 :=
      le_trans (mul_le_mul_of_nonneg_left e3 (by positivity)) hsmall
    have h3 := hlow' C hC hm hinc hs
    have h1 : a ^ m * ‖y‖ ^ (2 * m) = (a * ‖y‖ ^ 2) ^ m := by rw [hpow, mul_pow]
    have h2 : b ^ m * ‖x‖ ^ (2 * m) * (1 + 2 * m * C * b ^ m * k * ‖y‖ ^ (2 * m)) =
        (b * ‖x‖ ^ 2) ^ m * (1 + 2 * m * C * k * (b * ‖y‖ ^ 2) ^ m) := by
      rw [hpow, hpow, mul_pow, mul_pow]; ring
    rw [h1, h2]
    calc (a * ‖y‖ ^ 2) ^ m ≤ V y ^ m := e2
      _ ≤ V x ^ m * (1 + 2 * m * C * k * V y ^ m) := h3
      _ ≤ (b * ‖x‖ ^ 2) ^ m * (1 + 2 * m * C * k * (b * ‖y‖ ^ 2) ^ m) :=
          mul_le_mul e4 (by gcongr) (by positivity) ((pow_nonneg hV0x m).trans e4)

/-! ## No threshold uniform in the start -/

/-- **The lower rate from a lower step, `m = 1`.** Let `0` be Lyapunov stable for `F`, and on the
ball of radius `r` let `a ‖y‖² ≤ V(y) ≤ b ‖y‖²` (`a, b > 0`), `V(F y) ≤ V(y)` and
`V(z) − D V(z)² ≤ V(F z)` (`D ≥ 0`). Then for every `B ≥ b/a + 2 D b` there is `δ > 0` with
`‖y‖² ≤ B ‖Fᵏ y‖² (1 + B k ‖y‖²)` for `‖y‖ < δ` and every `k` (`norm_rate_of_lyapunov_pow`
with `m = 1`, `c = 0`, restricted to `D b ‖y‖ ≤ 1/2`). -/
@[tmio T, powerlib_foundation] theorem norm_lower_rate_of_step {F : ℝⁿ → ℝⁿ} {V : ℝⁿ → ℝ}
    {r a b D B : ℝ} (hr : 0 < r) (hLS : LyapunovStable F 0) (ha : 0 < a) (hb : 0 < b)
    (hD : 0 ≤ D) (hlow : ∀ y, ‖y‖ < r → a * ‖y‖ ^ 2 ≤ V y)
    (hup : ∀ y, ‖y‖ < r → V y ≤ b * ‖y‖ ^ 2) (hdec : ∀ y, ‖y‖ < r → V (F y) ≤ V y)
    (hinc : ∀ z, ‖z‖ < r → V z - D * V z ^ 2 ≤ V (F z)) (hB : b / a + 2 * D * b ≤ B) :
    ∃ δ > 0, ∀ y, ‖y‖ < δ → ∀ k : ℕ, ‖y‖ ^ 2 ≤ B * ‖F^[k] y‖ ^ 2 * (1 + B * k * ‖y‖ ^ 2) := by
  obtain ⟨δ, hδ, hrate⟩ := norm_rate_of_lyapunov_pow (m := 1) (c := 0) hr hLS ha le_rfl hlow hup
    (fun y hy => by simpa using hdec y hy)
  refine ⟨min (min δ 1) (1 / (2 * (D * b + 1))), by positivity, fun y hy k => ?_⟩
  have hyδ : ‖y‖ < δ := lt_of_lt_of_le hy ((min_le_left _ _).trans (min_le_left _ _))
  have hy1 : ‖y‖ ≤ 1 := hy.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hyD : ‖y‖ ≤ 1 / (2 * (D * b + 1)) := hy.le.trans (min_le_right _ _)
  have hsm : ((1 : ℕ) : ℝ) * D * (b * ‖y‖ ^ 2) ^ 1 ≤ 1 / 2 := by
    have h1 : ‖y‖ ^ 2 ≤ ‖y‖ := by nlinarith [norm_nonneg y]
    have h2 : D * b * ‖y‖ ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at hyD
      nlinarith [norm_nonneg y, mul_nonneg hD hb.le]
    have h3 : D * b * ‖y‖ ^ 2 ≤ D * b * ‖y‖ :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hD hb.le)
    simp only [Nat.cast_one, one_mul, pow_one]
    linarith [show D * (b * ‖y‖ ^ 2) = D * b * ‖y‖ ^ 2 by ring]
  have hL := (hrate y hyδ k).2 D hD le_rfl (fun z hz => by simpa using hinc z hz) hsm
  simp only [pow_one, Nat.cast_one, mul_one] at hL
  have hx0 : 0 ≤ ‖F^[k] y‖ ^ 2 := by positivity
  have hy0 : 0 ≤ ‖y‖ ^ 2 := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB1 : b / a ≤ B := by nlinarith [mul_nonneg hD hb.le]
  have hB2 : 2 * D * b ≤ B := by
    have : 0 ≤ b / a := by positivity
    linarith
  have h1 : ‖y‖ ^ 2 ≤ b / a * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * b * k * ‖y‖ ^ 2)) := by
    rw [show b / a * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * b * k * ‖y‖ ^ 2)) =
      b * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * b * k * ‖y‖ ^ 2)) / a by ring, le_div_iff₀ ha]
    nlinarith [hL]
  have hfac : 1 + 2 * D * b * k * ‖y‖ ^ 2 ≤ 1 + B * k * ‖y‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hB2 (mul_nonneg hk0 hy0)]
  calc ‖y‖ ^ 2 ≤ b / a * (‖F^[k] y‖ ^ 2 * (1 + 2 * D * b * k * ‖y‖ ^ 2)) := h1
    _ ≤ B * (‖F^[k] y‖ ^ 2 * (1 + B * k * ‖y‖ ^ 2)) :=
        mul_le_mul hB1 (mul_le_mul_of_nonneg_left hfac hx0) (by positivity)
          ((by positivity : (0 : ℝ) ≤ b / a).trans hB1)
    _ = B * ‖F^[k] y‖ ^ 2 * (1 + B * k * ‖y‖ ^ 2) := by ring

open Filter Topology in
/-- **A lower rate has no threshold uniform in the start.** Let `P : E → E` fix `p` and be
continuous at `p`, `m > 0`, `A > 0`.
* For every `N`, `N ‖Pᴺ(p + e) − p‖^m < A` for all `e` near `0` (`Pᴺ` is continuous at the fixed
  point `p`).
* Hence, if every start `p + e`, `e ∈ S`, keeps the lower rate `A ≤ k ‖Pᵏ(p + e) − p‖^m` for all
  `k ≥ κ(e)`, the threshold blows up: `κ(e) → ∞` as `e → 0` in `S` (`κ(e) ≤ N` is excluded at
  `k = N`).
* On a normed space `E ≠ 0`: for every `K₀` and `δ > 0` some `0 < ‖e‖ < δ` has
  `K₀ ‖P^{K₀}(p + e) − p‖^m < A`, so no lower rate `A ≤ k ‖Pᵏ(p + e) − p‖^m` holds for all
  `k ≥ K₀` with `A`, `K₀` uniform over a punctured ball.
The constant `A` of a lower rate may be uniform (e.g. `1/(2B²)` in
`StrongResonanceBoundary.resonance14_boundary_dichotomy`); its threshold may not. -/
@[tmio T, powerlib_foundation] theorem tendsto_threshold_of_lower_rate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {P : E → E} {p : E}
    (hP : ContinuousAt P p) (hPp : P p = p) {m : ℕ} (hm : 0 < m) {A : ℝ} (hA : 0 < A) :
    (∀ N : ℕ, ∀ᶠ e in 𝓝 (0 : E), (N : ℝ) * ‖P^[N] (p + e) - p‖ ^ m < A) ∧
    (∀ (S : Set E) (κ : E → ℕ),
      (∀ e ∈ S, ∀ k : ℕ, κ e ≤ k → A ≤ k * ‖P^[k] (p + e) - p‖ ^ m) →
      Tendsto κ (𝓝[S] 0) atTop) ∧
    (∀ K₀ : ℕ, ∀ δ > 0, ∃ e : E, 0 < ‖e‖ ∧ ‖e‖ < δ ∧
      ¬ ∀ k : ℕ, K₀ ≤ k → A ≤ k * ‖P^[k] (p + e) - p‖ ^ m) := by
  have h1 : ∀ N : ℕ, ∀ᶠ e in 𝓝 (0 : E), (N : ℝ) * ‖P^[N] (p + e) - p‖ ^ m < A := by
    intro N
    have hadd : ContinuousAt (fun e : E => p + e) 0 := continuousAt_const.add continuousAt_id
    have hit : ContinuousAt (P^[N]) (p + 0) := by rw [add_zero]; exact hP.iterate hPp N
    have hc : ContinuousAt (fun e : E => (N : ℝ) * ‖P^[N] (p + e) - p‖ ^ m) 0 :=
      continuousAt_const.mul (((hit.comp hadd).sub continuousAt_const).norm.pow m)
    have ht : Tendsto (fun e : E => (N : ℝ) * ‖P^[N] (p + e) - p‖ ^ m) (𝓝 0) (𝓝 0) := by
      simpa [Function.iterate_fixed hPp, zero_pow hm.ne'] using hc.tendsto
    exact ht.eventually (gt_mem_nhds hA)
  refine ⟨h1, fun S κ hκ => ?_, fun K₀ δ hδ => ?_⟩
  · refine tendsto_atTop.2 fun N => ?_
    filter_upwards [(h1 N).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with e he heS
    by_contra h
    exact absurd (hκ e heS N (le_of_lt (not_le.1 h))) (not_le.2 he)
  · obtain ⟨e, ⟨he, heδ⟩, he0⟩ := (((h1 K₀).and (Metric.ball_mem_nhds 0 hδ)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.exists (f := 𝓝[≠] (0 : E))
    refine ⟨e, norm_pos_iff.2 he0, by simpa using heδ, fun h => ?_⟩
    exact absurd (h K₀ le_rfl) (not_le.2 he)

/-! ## Eventual rates of sequences -/

section Sequences

open Filter Topology

/-- **An eventual lower rate from a uniform bound.** `Z ≤ B' u_k (1 + B' k Z)` for every `k`
(`Z > 0`, `B' > 0`, `u_k ≥ 0`) gives `1/(2B'²) ≤ k u_k` for all large `k`. -/
@[tmio T, powerlib_foundation] theorem lower_of_bound {u : ℕ → ℝ} {Z B' : ℝ}
    (hZ : 0 < Z) (hB' : 0 < B') (hu : ∀ k, 0 ≤ u k)
    (hlo : ∀ k : ℕ, Z ≤ B' * u k * (1 + B' * k * Z)) :
    ∀ᶠ k : ℕ in atTop, 1 / (2 * B' ^ 2) ≤ k * u k := by
  filter_upwards [eventually_ge_atTop ⌈1 / (B' * Z)⌉₊] with k hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hBZ : 0 < B' * Z := mul_pos hB' hZ
  have hk1 : 1 ≤ B' * k * Z := by
    have h1 : 1 / (B' * Z) ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    rw [div_le_iff₀ hBZ] at h1
    linarith
  have h2 := hlo k
  have h3 : Z ≤ B' * u k * (2 * (B' * k * Z)) :=
    h2.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hB'.le (hu k)))
  rw [div_le_iff₀ (by positivity)]
  have h4 : Z * 1 ≤ Z * (k * u k * (2 * B' ^ 2)) := by nlinarith
  exact le_of_mul_le_mul_left h4 hZ

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **A geometric shadowing error is eventually small.** If `‖u_k − v_k‖ ≤ c ϑᵏ` (`0 ≤ ϑ < 1`) and
`a ≤ k ‖v_k‖^m` for all large `k` (`a > 0`, `m > 0`), then eventually `k > 0` and
`2 ‖u_k − v_k‖ < ‖v_k‖` (`k (ϑ^m)ᵏ → 0`). -/
@[tmio T, powerlib_foundation] theorem eventually_two_mul_norm_sub_lt {u v : ℕ → E} {c ϑ : ℝ}
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hsh : ∀ k, ‖u k - v k‖ ≤ c * ϑ ^ k) {m : ℕ} (hm : 0 < m)
    {a : ℝ} (ha : 0 < a) (hab : ∀ᶠ k : ℕ in atTop, a ≤ k * ‖v k‖ ^ m) :
    ∀ᶠ k : ℕ in atTop, (0 : ℝ) < k ∧ 2 * ‖u k - v k‖ < ‖v k‖ := by
  have ht : Tendsto (fun k : ℕ => (2 * |c|) ^ m * ((k : ℝ) * (ϑ ^ m) ^ k)) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one (pow_nonneg hϑ0 m)
      (pow_lt_one₀ hϑ0 hϑ1 hm.ne')).const_mul ((2 * |c|) ^ m)
  filter_upwards [hab, ht.eventually (gt_mem_nhds ha)] with k hk hs
  have hk0 : (0 : ℝ) < k := by
    rcases (Nat.cast_nonneg (α := ℝ) k).eq_or_lt with h | h
    · rw [← h, zero_mul] at hk
      linarith
    · exact h
  have hsmall : 2 * (|c| * ϑ ^ k) < ‖v k‖ := by
    have hpow : (ϑ ^ k) ^ m = (ϑ ^ m) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h1 : (k : ℝ) * (2 * (|c| * ϑ ^ k)) ^ m < k * ‖v k‖ ^ m := by
      calc (k : ℝ) * (2 * (|c| * ϑ ^ k)) ^ m = (2 * |c|) ^ m * (k * (ϑ ^ m) ^ k) := by
            rw [mul_pow, mul_pow, hpow, mul_pow]; ring
        _ < a := hs
        _ ≤ k * ‖v k‖ ^ m := hk
    have h2 := lt_of_mul_lt_mul_left h1 hk0.le
    exact (pow_lt_pow_iff_left₀ (by positivity) (norm_nonneg _) hm.ne').1 h2
  have hd : ‖u k - v k‖ ≤ |c| * ϑ ^ k :=
    (hsh k).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (pow_nonneg hϑ0 k))
  exact ⟨hk0, by linarith⟩

/-- **A lower rate along a geometric shadowing.** If `‖u_k − v_k‖ ≤ c ϑᵏ` (`0 ≤ ϑ < 1`) and
`a ≤ k ‖v_k‖^m` for all large `k` (`a > 0`, `m > 0`), then `a/2^m ≤ k ‖u_k‖^m` for all large `k`
(the error is eventually at most `‖v_k‖/2`, `eventually_two_mul_norm_sub_lt`). -/
@[tmio T, powerlib_foundation] theorem lower_of_shadow {u v : ℕ → E} {c ϑ : ℝ}
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hsh : ∀ k, ‖u k - v k‖ ≤ c * ϑ ^ k) {m : ℕ} (hm : 0 < m)
    {a : ℝ} (ha : 0 < a) (hab : ∀ᶠ k : ℕ in atTop, a ≤ k * ‖v k‖ ^ m) :
    ∀ᶠ k : ℕ in atTop, a / 2 ^ m ≤ k * ‖u k‖ ^ m := by
  filter_upwards [hab, eventually_two_mul_norm_sub_lt hϑ0 hϑ1 hsh hm ha hab] with k hk hd
  have hlo : ‖v k‖ / 2 ≤ ‖u k‖ := by
    have := norm_sub_norm_le (v k) (u k)
    rw [norm_sub_rev] at this
    linarith [hd.2]
  have h1 : (‖v k‖ / 2) ^ m ≤ ‖u k‖ ^ m := pow_le_pow_left₀ (by positivity) hlo m
  rw [div_pow] at h1
  rw [div_le_iff₀ (by positivity)]
  calc a ≤ k * ‖v k‖ ^ m := hk
    _ = k * (‖v k‖ ^ m / 2 ^ m) * 2 ^ m := by field_simp
    _ ≤ k * ‖u k‖ ^ m * 2 ^ m := by gcongr

/-- **A two-sided rate along a geometric shadowing.** If `‖u_k − v_k‖ ≤ c ϑᵏ` (`0 ≤ ϑ < 1`) and
`a ≤ k ‖v_k‖^m ≤ b` for all large `k` (`a > 0`, `m > 0`), then
`a / 2^m ≤ k ‖u_k‖^m ≤ 2^m b` for all large `k` (`lower_of_shadow`, and `‖u_k‖ ≤ 2 ‖v_k‖`
eventually). -/
@[tmio T, powerlib_foundation] theorem rate_of_shadow {u v : ℕ → E} {c ϑ : ℝ}
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hsh : ∀ k, ‖u k - v k‖ ≤ c * ϑ ^ k) {m : ℕ} (hm : 0 < m)
    {a b : ℝ} (ha : 0 < a)
    (hab : ∀ᶠ k : ℕ in atTop, a ≤ k * ‖v k‖ ^ m ∧ (k : ℝ) * ‖v k‖ ^ m ≤ b) :
    ∀ᶠ k : ℕ in atTop, a / 2 ^ m ≤ k * ‖u k‖ ^ m ∧ (k : ℝ) * ‖u k‖ ^ m ≤ 2 ^ m * b := by
  have hab' : ∀ᶠ k : ℕ in atTop, a ≤ k * ‖v k‖ ^ m := hab.mono fun k hk => hk.1
  filter_upwards [hab, lower_of_shadow hϑ0 hϑ1 hsh hm ha hab',
    eventually_two_mul_norm_sub_lt hϑ0 hϑ1 hsh hm ha hab'] with k hk hl hd
  refine ⟨hl, ?_⟩
  have hhi : ‖u k‖ ≤ 2 * ‖v k‖ := by
    have : ‖u k‖ ≤ ‖u k - v k‖ + ‖v k‖ := by
      simpa using norm_add_le (u k - v k) (v k)
    linarith [hd.2, norm_nonneg (v k)]
  have h1 : ‖u k‖ ^ m ≤ (2 * ‖v k‖) ^ m := pow_le_pow_left₀ (norm_nonneg _) hhi m
  rw [mul_pow] at h1
  calc (k : ℝ) * ‖u k‖ ^ m ≤ k * (2 ^ m * ‖v k‖ ^ m) := mul_le_mul_of_nonneg_left h1 hd.1.le
    _ = 2 ^ m * (k * ‖v k‖ ^ m) := by ring
    _ ≤ 2 ^ m * b := mul_le_mul_of_nonneg_left hk.2 (by positivity)

end Sequences

end powerlib.Map.AlgebraicRate
