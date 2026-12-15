import dependencies.Mathlib
import theorem.Attributes

/-! # The Schauder system and its covariance kernel

The deterministic half of the Lévy–Ciesielski construction of Brownian motion
(`theorem/Stochastic/BrownianConstruction.lean`). The Schauder functions
`S_{n,k}(u) = 2^{−n/2} Λ(2ⁿu − k)` (`Λ` the tent of height `1/2` on `[0, 1]`, `k < 2ⁿ`) are the
primitives of the Haar functions. Instead of Parseval's identity for the Haar basis, the
covariance of the Schauder series is computed level by level through the explicit kernel
`K_N(u, v) = 2^{−N} Σ_{c<2^N} r(2^N u − c) r(2^N v − c)` (`r` the unit ramp, the primitive of the
indicator of a cell of the level-`N` dyadic partition):
`K_{N+1} − K_N = Σ_k S_{N,k}(u) S_{N,k}(v)` is the two-variable identity
`(r(2u) r(2v) + r(2u − 1) r(2v − 1))/2 − r(u) r(v) = Λ(u) Λ(v)` summed over the cells, and
`|K_N(u, v) − min(r u, r v)| ≤ 2^{−N}`.

Scope.
* Real functions of a real variable; the levels `n` and positions `k` are natural numbers, and
  only `k < 2ⁿ` enters the sums.
* The Haar functions, their orthonormality and the completeness of the Haar system in
  `L²[0, 1]` are not used: the kernel identity replaces Parseval's identity.
* Generic mathematics; no model, no measured record (Rules §2a).

Source: P. Lévy, *Processus stochastiques et mouvement brownien* (1948), and Z. Ciesielski,
"Hölder conditions for realizations of Gaussian processes", Trans. AMS 99 (1961); I. Karatzas,
S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed. (1991) §2.3 (Lévy–Ciesielski
construction, Schauder functions, `Σ S_{n,k}(s) S_{n,k}(t) = min(s, t)`), the existence of the
Wiener process assumed by the ambient-noise setting of IEEE PES TR-110 "Forced Oscillations in
Power Systems" (2023) §2.1.

Results.
* `ramp`, `tent`, `schauder`, `kernel` — the unit ramp, the tent, the Schauder functions and
  the level-`N` kernel.
* `ramp_mul_ramp_two` — the one-cell refinement identity.
* `kernel_succ`, `sum_schauder_mul` — `K_{N+1} = K_N + Σ_k S_{N,k} ⊗ S_{N,k}`, hence
  `Σ_{n<N} Σ_k S_{n,k}(u) S_{n,k}(v) = K_N(u, v) − r(u) r(v)`.
* `abs_kernel_sub_min_le`, `tendsto_sum_schauder_mul` — `|K_N − min(r u, r v)| ≤ 2^{−N}`, so the
  Schauder covariance series converges to `min(r u, r v) − r(u) r(v)` (the Brownian bridge).
* `continuous_schauder`, `sum_tent_le`, `abs_sum_mul_schauder_le` — continuity, and the level
  bound `|Σ_k a_k S_{n,k}(u)| ≤ 2^{−n/2} A/2` for `|a_k| ≤ A` (disjoint supports).
* `mul_min_div_sub` — the time change `t ↦ t/(1 + t)` with the factor `1 + t` turns the bridge
  covariance into `min(s, t)` on `[0, ∞)`.
-/

noncomputable section
namespace powerlib.Stochastic.Schauder

open Finset Filter
open scoped Topology

/-- The unit ramp `r(u) = max(0, min(u, 1))`, the clamp of `u` to `[0, 1]`. -/
def ramp (u : ℝ) : ℝ := max 0 (min u 1)

/-- The tent `Λ(u) = max(0, min(u, 1 − u))`, of height `1/2` and support `[0, 1]`. -/
def tent (u : ℝ) : ℝ := max 0 (min u (1 - u))

/-- The Schauder function `S_{n,k}(u) = 2^{−n/2} Λ(2ⁿ u − k)`, the primitive of the Haar function
of level `n` and position `k`. -/
def schauder (n k : ℕ) (u : ℝ) : ℝ := (√2)⁻¹ ^ n * tent (2 ^ n * u - k)

/-- The level-`N` kernel `K_N(u, v) = 2^{−N} Σ_{c<2^N} r(2^N u − c) r(2^N v − c)`, the inner
product of the projections of `1_{[0,u]}` and `1_{[0,v]}` on the level-`N` step functions. -/
def kernel (N : ℕ) (u v : ℝ) : ℝ :=
  (∑ c ∈ range (2 ^ N), ramp (2 ^ N * u - c) * ramp (2 ^ N * v - c)) / 2 ^ N

/-- The values of `r(u)`, `r(2u)`, `r(2u − 1)` and `Λ(u)` on the four pieces of the line. -/
@[tmio T, powerlib_foundation] private theorem ramp_tent_cases (u : ℝ) :
    (ramp u = 0 ∧ ramp (2 * u) = 0 ∧ ramp (2 * u - 1) = 0 ∧ tent u = 0) ∨
    (ramp u = u ∧ ramp (2 * u) = 2 * u ∧ ramp (2 * u - 1) = 0 ∧ tent u = u) ∨
    (ramp u = u ∧ ramp (2 * u) = 1 ∧ ramp (2 * u - 1) = 2 * u - 1 ∧ tent u = 1 - u) ∨
    (ramp u = 1 ∧ ramp (2 * u) = 1 ∧ ramp (2 * u - 1) = 1 ∧ tent u = 0) := by
  unfold ramp tent
  rcases le_or_gt u 0 with h | h
  · left
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [max_def, min_def] <;> split_ifs <;> linarith
  rcases le_or_gt u (1 / 2) with h' | h'
  · right; left
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [max_def, min_def] <;> split_ifs <;> linarith
  rcases le_or_gt u 1 with h'' | h''
  · right; right; left
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [max_def, min_def] <;> split_ifs <;> linarith
  · right; right; right
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- **One-cell refinement identity**: for all real `u`, `v`,
`(r(2u) r(2v) + r(2u − 1) r(2v − 1))/2 − r(u) r(v) = Λ(u) Λ(v)`. -/
@[tmio T, powerlib_foundation] theorem ramp_mul_ramp_two (u v : ℝ) :
    (ramp (2 * u) * ramp (2 * v) + ramp (2 * u - 1) * ramp (2 * v - 1)) / 2 -
      ramp u * ramp v = tent u * tent v := by
  rcases ramp_tent_cases u with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ |
      ⟨a1, a2, a3, a4⟩ <;>
    rcases ramp_tent_cases v with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
      ⟨b1, b2, b3, b4⟩ <;>
    · rw [a1, a2, a3, a4, b1, b2, b3, b4]; ring

/-- **Kernel recursion**: `K_{N+1}(u, v) = K_N(u, v) + Σ_{k<2^N} S_{N,k}(u) S_{N,k}(v)`. -/
@[tmio T, powerlib_foundation] theorem kernel_succ (N : ℕ) (u v : ℝ) :
    kernel (N + 1) u v =
      kernel N u v + ∑ k ∈ range (2 ^ N), schauder N k u * schauder N k v := by
  have hsplit : ∀ (f : ℕ → ℝ) (m : ℕ),
      ∑ c ∈ range (2 * m), f c = ∑ k ∈ range m, (f (2 * k) + f (2 * k + 1)) := by
    intro f m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ]
      ring
  have h2 : ((√2)⁻¹ ^ N) ^ 2 = 1 / 2 ^ N := by
    rw [← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp
  have hpos : (0 : ℝ) < 2 ^ N := by positivity
  unfold kernel
  simp only [pow_succ']
  rw [hsplit, sum_div, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hid := ramp_mul_ramp_two (2 ^ N * u - k) (2 ^ N * v - k)
  have e1 : (2 : ℝ) * 2 ^ N * u - ((2 * k : ℕ) : ℝ) = 2 * (2 ^ N * u - k) := by push_cast; ring
  have e2 : (2 : ℝ) * 2 ^ N * v - ((2 * k : ℕ) : ℝ) = 2 * (2 ^ N * v - k) := by push_cast; ring
  have e3 : (2 : ℝ) * 2 ^ N * u - ((2 * k + 1 : ℕ) : ℝ) = 2 * (2 ^ N * u - k) - 1 := by
    push_cast; ring
  have e4 : (2 : ℝ) * 2 ^ N * v - ((2 * k + 1 : ℕ) : ℝ) = 2 * (2 ^ N * v - k) - 1 := by
    push_cast; ring
  have hs : schauder N k u * schauder N k v =
      tent (2 ^ N * u - k) * tent (2 ^ N * v - k) * ((√2)⁻¹ ^ N) ^ 2 := by
    unfold schauder; ring
  rw [e1, e2, e3, e4, hs, h2]
  field_simp
  linarith

/-- **The Schauder covariance sums**:
`Σ_{n<N} Σ_{k<2ⁿ} S_{n,k}(u) S_{n,k}(v) = K_N(u, v) − r(u) r(v)`. -/
@[tmio T, powerlib_foundation] theorem sum_schauder_mul (N : ℕ) (u v : ℝ) :
    ∑ n ∈ range N, ∑ k ∈ range (2 ^ n), schauder n k u * schauder n k v =
      kernel N u v - ramp u * ramp v := by
  induction N with
  | zero => simp [kernel]
  | succ N ih => rw [sum_range_succ, ih, kernel_succ]; ring

/-- The ramp is monotone. -/
@[tmio T, powerlib_foundation] theorem ramp_mono : Monotone ramp :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

/-- The sum of the ramps of the cells: `Σ_{c<M} r(x − c) = max(0, min(x, M))`. -/
@[tmio T, powerlib_foundation] private theorem sum_ramp (x : ℝ) (M : ℕ) :
    ∑ c ∈ range M, ramp (x - c) = max 0 (min x M) := by
  induction M with
  | zero =>
    simp only [range_zero, sum_empty, Nat.cast_zero]
    simp only [max_def, min_def]; split_ifs <;> linarith
  | succ M ih =>
    rw [sum_range_succ, ih]
    unfold ramp
    push_cast
    simp only [max_def, min_def]; split_ifs <;> linarith

/-- **Kernel error**: `|K_N(u, v) − min(r u, r v)| ≤ 2^{−N}`. -/
@[tmio T, powerlib_foundation] theorem abs_kernel_sub_min_le (N : ℕ) (u v : ℝ) :
    |kernel N u v - min (ramp u) (ramp v)| ≤ 1 / 2 ^ N := by
  wlog huv : u ≤ v generalizing u v
  · have := this v u (le_of_not_ge huv)
    unfold kernel at this ⊢
    simp_rw [mul_comm (ramp (2 ^ N * v - _))] at this
    rwa [min_comm] at this
  have hpos : (0 : ℝ) < 2 ^ N := by positivity
  set a : ℝ := 2 ^ N * u
  have hr01 : ∀ x, 0 ≤ ramp x ∧ ramp x ≤ 1 := fun x => by
    unfold ramp; constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith
  -- each cell: `0 ≤ r(a−c) − r(a−c) r(b−c) ≤ r(a−c) − r(a−c−1)`
  have hcell : ∀ c : ℕ, 0 ≤ ramp (a - c) - ramp (a - c) * ramp (2 ^ N * v - c) ∧
      ramp (a - c) - ramp (a - c) * ramp (2 ^ N * v - c) ≤
        ramp (a - c) - ramp (a - (c + 1 : ℕ)) := by
    intro c
    have hb : ramp (a - c) ≤ ramp (2 ^ N * v - c) :=
      ramp_mono (by have := mul_le_mul_of_nonneg_left huv hpos.le; linarith)
    obtain ⟨h0, h1⟩ := hr01 (a - c)
    obtain ⟨h0', h1'⟩ := hr01 (2 ^ N * v - c)
    refine ⟨by nlinarith, ?_⟩
    have key : ramp (a - c) * (1 - ramp (a - c)) ≤ ramp (a - c) - ramp (a - (c + 1 : ℕ)) := by
      push_cast
      unfold ramp
      simp only [max_def, min_def]; split_ifs <;> nlinarith
    nlinarith
  have hsum := sum_ramp a (2 ^ N)
  have htel : ∑ c ∈ range (2 ^ N), (ramp (a - c) - ramp (a - (c + 1 : ℕ))) =
      ramp (a - (0 : ℕ)) - ramp (a - (2 ^ N : ℕ)) :=
    sum_range_sub' (fun c : ℕ => ramp (a - c)) (2 ^ N)
  have hlo := sum_le_sum fun c (_ : c ∈ range (2 ^ N)) => (hcell c).1
  have hhi := sum_le_sum fun c (_ : c ∈ range (2 ^ N)) => (hcell c).2
  rw [htel, sum_sub_distrib] at hhi
  rw [sum_sub_distrib] at hlo
  simp only [sum_const_zero] at hlo
  have hmin : min (ramp u) (ramp v) = ramp u := min_eq_left (ramp_mono huv)
  have hru : max 0 (min a ((2 ^ N : ℕ) : ℝ)) = 2 ^ N * ramp u := by
    unfold ramp
    push_cast
    rw [mul_max_of_nonneg _ _ hpos.le, mul_min_of_nonneg _ _ hpos.le, mul_zero, mul_one]
  rw [hsum, hru] at hhi hlo
  obtain ⟨g0, g1⟩ := hr01 (a - (0 : ℕ))
  obtain ⟨g0', g1'⟩ := hr01 (a - (2 ^ N : ℕ))
  rw [hmin, abs_le]
  unfold kernel
  constructor
  · rw [le_sub_iff_add_le, ← sub_eq_neg_add, le_div_iff₀ hpos]
    have : 2 ^ N * ramp u - 1 ≤ ∑ c ∈ range (2 ^ N), ramp (a - c) * ramp (2 ^ N * v - c) := by
      linarith
    calc (ramp u - 1 / 2 ^ N) * 2 ^ N = 2 ^ N * ramp u - 1 := by field_simp
      _ ≤ _ := this
  · rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    calc ∑ c ∈ range (2 ^ N), ramp (a - c) * ramp (2 ^ N * v - c) ≤ 2 ^ N * ramp u := by
          linarith
      _ ≤ (1 / 2 ^ N + ramp u) * 2 ^ N := by field_simp; linarith

/-- **Convergence of the Schauder covariance series**:
`Σ_{n<N} Σ_{k<2ⁿ} S_{n,k}(u) S_{n,k}(v) → min(r u, r v) − r(u) r(v)` (the covariance of the
Brownian bridge on `[0, 1]`). -/
@[tmio T, powerlib_foundation] theorem tendsto_sum_schauder_mul (u v : ℝ) :
    Tendsto (fun N => ∑ n ∈ range N, ∑ k ∈ range (2 ^ n), schauder n k u * schauder n k v)
      atTop (𝓝 (min (ramp u) (ramp v) - ramp u * ramp v)) := by
  simp_rw [sum_schauder_mul]
  refine Tendsto.sub_const ?_ _
  have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / 2 ^ N) atTop (𝓝 0) := by
    simp_rw [one_div, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun N => abs_kernel_sub_min_le N u v) h0

/-- The tent is continuous. -/
@[tmio T, powerlib_foundation] theorem continuous_tent : Continuous tent := by
  unfold tent; fun_prop

/-- The Schauder functions are continuous. -/
@[tmio T, powerlib_foundation] theorem continuous_schauder (n k : ℕ) :
    Continuous (schauder n k) := by
  unfold schauder
  exact continuous_const.mul (continuous_tent.comp (by fun_prop))

/-- The tent is nonnegative. -/
@[tmio T, powerlib_foundation] theorem tent_nonneg (u : ℝ) : 0 ≤ tent u := le_max_left _ _

/-- **Disjoint supports**: the translates of the tent sum to at most `1/2`,
`Σ_{k<M} Λ(x − k) ≤ 1/2`. -/
@[tmio T, powerlib_foundation] theorem sum_tent_le (x : ℝ) (M : ℕ) :
    ∑ k ∈ range M, tent (x - k) ≤ 1 / 2 := by
  have hcell : ∀ y : ℝ, tent y ≤ (ramp (2 * y) - ramp (2 * y - 2)) / 2 := by
    intro y
    unfold tent ramp
    simp only [max_def, min_def]; split_ifs <;> linarith
  have htel : ∑ k ∈ range M, (ramp (2 * x - 2 * k) - ramp (2 * x - 2 * (k + 1 : ℕ))) =
      ramp (2 * x - 2 * (0 : ℕ)) - ramp (2 * x - 2 * (M : ℕ)) :=
    sum_range_sub' (fun k : ℕ => ramp (2 * x - 2 * k)) M
  have hr : ∀ y, 0 ≤ ramp y ∧ ramp y ≤ 1 := fun y => by
    unfold ramp; constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith
  calc ∑ k ∈ range M, tent (x - k)
      ≤ ∑ k ∈ range M, (ramp (2 * x - 2 * k) - ramp (2 * x - 2 * (k + 1 : ℕ))) / 2 := by
        refine sum_le_sum fun k _ => ?_
        have e1 : 2 * (x - k) = 2 * x - 2 * k := by ring
        have e2 : 2 * (x - k) - 2 = 2 * x - 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        have := hcell (x - k)
        rwa [e2, e1] at this
    _ = (ramp (2 * x - 2 * (0 : ℕ)) - ramp (2 * x - 2 * (M : ℕ))) / 2 := by
        rw [← sum_div, htel]
    _ ≤ 1 / 2 := by
        have h1 := (hr (2 * x - 2 * ((0 : ℕ) : ℝ))).2
        have h2 := (hr (2 * x - 2 * ((M : ℕ) : ℝ))).1
        rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
        linarith

/-- **Level bound**: if `|a_k| ≤ A` for `k < 2ⁿ`, then
`|Σ_{k<2ⁿ} a_k S_{n,k}(u)| ≤ 2^{−n/2} A/2` for every `u`. -/
@[tmio T, powerlib_foundation] theorem abs_sum_mul_schauder_le (n : ℕ) {a : ℕ → ℝ} {A : ℝ}
    (ha : ∀ k < 2 ^ n, |a k| ≤ A) (u : ℝ) :
    |∑ k ∈ range (2 ^ n), a k * schauder n k u| ≤ (√2)⁻¹ ^ n * A / 2 := by
  have hc : 0 ≤ (√2)⁻¹ ^ n := by positivity
  have hA : 0 ≤ A := (abs_nonneg _).trans (ha 0 (by positivity))
  calc |∑ k ∈ range (2 ^ n), a k * schauder n k u|
      ≤ ∑ k ∈ range (2 ^ n), |a k * schauder n k u| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (2 ^ n), A * ((√2)⁻¹ ^ n * tent (2 ^ n * u - k)) := by
        refine sum_le_sum fun k hk => ?_
        rw [abs_mul, schauder, abs_of_nonneg (mul_nonneg hc (tent_nonneg _))]
        exact mul_le_mul_of_nonneg_right (ha k (mem_range.1 hk))
          (mul_nonneg hc (tent_nonneg _))
    _ = A * (√2)⁻¹ ^ n * ∑ k ∈ range (2 ^ n), tent (2 ^ n * u - k) := by
        rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
    _ ≤ A * (√2)⁻¹ ^ n * (1 / 2) :=
        mul_le_mul_of_nonneg_left (sum_tent_le _ _) (mul_nonneg hA hc)
    _ = (√2)⁻¹ ^ n * A / 2 := by ring

/-- **Time change of the bridge covariance**: for `s, t ≥ 0`, with `u = s/(1 + s)` and
`v = t/(1 + t)`, `(1 + s)(1 + t)(min(u, v) − u v) = min(s, t)`. -/
@[tmio T, powerlib_foundation] theorem mul_min_div_sub {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (1 + s) * (1 + t) * (min (s / (1 + s)) (t / (1 + t)) - s / (1 + s) * (t / (1 + t))) =
      min s t := by
  wlog hst : s ≤ t generalizing s t
  · rw [min_comm, min_comm s, mul_comm (s / _), mul_comm (1 + s)]
    exact this ht hs (le_of_not_ge hst)
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 < 1 + t := by linarith
  have hle : s / (1 + s) ≤ t / (1 + t) := by
    rw [div_le_div_iff₀ h1 h2]; nlinarith
  rw [min_eq_left hle, min_eq_left hst]
  field_simp
  ring

end powerlib.Stochastic.Schauder
