import theorem.Map.Defs
import Mathlib.Algebra.Order.Field.GeomSum

/-! # Algebraic rates transferred from a reduced map to the full map

`theorem/Periodic/NeimarkSackerReduction.lean` restricts a map `P : ℝⁿ → ℝⁿ` at a fixed point
`p` with a critical pair to a planar map `r` on an invariant surface `x ↦ p + V x + y(x)`
(`NeimarkSackerReduction.exists_reduced_map_of_candidate_pair_taylor`): `P` is conjugate to `r`
on the surface, and every orbit near `p` shadows an orbit of `r` on it up to a geometric error
`C ϑᵏ ‖e‖` (asymptotic phase `ψ`). The reduction principle transfers local asymptotic and
Lyapunov stability. This module transfers the **algebraic rate**.

* **Upper rate, every orbit** (`rate_of_reduced`, first part): if
  `‖rᵏ x‖^q (1 + A k ‖x‖^q) ≤ B ‖x‖^q` for `‖x‖ < δ` and `p` is Lyapunov stable for `P`, then
  `‖Pᵏ(p + e) − p‖^q (1 + A' k ‖e‖^q) ≤ B' ‖e‖^q` for `‖e‖ < δ'` (so `‖Pᵏ(p + e) − p‖ =
  O(k^{−1/q})` uniformly near `p`). The shadowed orbit starts at `ψ e`, `‖ψ e‖ ≤ C ‖e‖`, and
  `t ↦ B t/(1 + A k t)` is increasing; the shadowing error is absorbed by `k ϑᵏ ≤ 1/(1 − ϑ)`.
* **Lower rate, on the surface** (`rate_of_reduced`, second part): if
  `‖x‖^q ≤ B ‖rᵏ x‖^q (1 + B k ‖x‖^q)` for `‖x‖ < δ` satisfying a condition `Q x` (every `x`, or
  a sector of starting points), then
  `‖V x + y x‖^q ≤ B' ‖Pᵏ(p + V x + y x) − p‖^q (1 + B' k ‖V x + y x‖^q)` for `‖x‖ < δ'` with
  `Q x`: the orbit stays on the surface (`Pᵏ(p + V x + y x) = p + V rᵏ x + y(rᵏ x)`) and
  `‖x‖ ≤ (‖W‖ + 1) ‖V x + y x‖ ≤ (‖W‖ + 1)(‖V‖ + 1) ‖x‖` (`W V = I`, `W y = 0`, `y` 1-Lipschitz
  with `y 0 = 0`).
* **Upper rate, on the surface, for the orbits that keep a condition** (`rate_of_reduced`, third
  part): if `‖rᵏ x‖^q (1 + A k ‖x‖^q) ≤ B ‖x‖^q` for `‖x‖ < δ` whose `r`-orbit satisfies `Q`,
  then `‖Pᵏ(p + V x + y x) − p‖^q (1 + A' k ‖V x + y x‖^q) ≤ B' ‖V x + y x‖^q` for `‖x‖ < δ'`
  with `Q (W(Pʲ(p + V x + y x) − p))` for every `j` (on the surface `W(Pʲ(…) − p) = rʲ x`).
* **Every orbit, off the surface: geometric or the lower rate** (`dichotomy_of_reduced`): if
  `‖x‖^q ≤ B ‖rᵏ x‖^q (1 + B k ‖x‖^q)` for `‖x‖ < δ`, then every `‖e‖ < δ'` either converges
  geometrically, `‖Pᵏ(p + e) − p‖ ≤ C ϑᵏ ‖e‖` (asymptotic phase `ψ e = 0`, the strong stable
  fibre), or has `a ≤ k ‖Pᵏ(p + e) − p‖^q` for all large `k` (`ψ e ≠ 0`: the shadowed surface
  orbit keeps `k ‖rᵏ(ψ e)‖^q ≥ 1/(2B²)` and `k (ϑ^q)ᵏ → 0` makes the shadowing error at most
  half of it); with the upper rate of the first part this is the two-sided rate. The branches
  exclude each other, so each is characterized by the phase: geometric iff `ψ e = 0`; the
  constant `a` is the same for every start.

Scope.
* Maps of `ℝⁿ = EuclideanSpace ℝ (Fin n)` with the semantics of `theorem/Map/Defs.lean`; the
  conjugacy on the surface, the shadowing estimate and Lyapunov stability are hypotheses (the
  conclusions of `NeimarkSackerReduction.exists_reduced_map_of_candidate_pair_taylor`, and the
  reduction principle).
* Off the surface there is no lower bound `‖e‖^q ≤ B ‖Pᵏ(p + e) − p‖^q (1 + B k ‖e‖^q)` uniform
  in `e`: an orbit on the strong stable fibre of `p` (`ψ e = 0`) converges geometrically. The
  constant of the eventual lower rate of the other orbits is uniform,
  `a = 1/(2B²(2(‖W‖ + 1))^q)` (`dichotomy_of_reduced`); only the index from which it holds
  depends on the start (through `‖ψ e‖` and `‖e‖`).
* Generic; nothing here describes a physical system (foundation).

Source: Carr, *Applications of Centre Manifold Theory* (1981), Ch. 2 (asymptotic phase:
every orbit near the fixed point approaches an orbit on the centre manifold exponentially fast);
Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §5.4; the open item of
`theorem/Periodic/StrongResonanceReduction.lean` (only the verdicts are transferred).

Results.
* **`rate_of_reduced`** — the upper rate for every orbit near `p`, the lower rate on the
  invariant surface, and the upper rate on it for the orbits that keep a condition.
* **`dichotomy_of_reduced`** — every orbit near `p` converges geometrically or keeps the lower
  rate (through the asymptotic phase).
* **`surface_orbit_of_reduced`** — the orbits on the surface read by `W` as `r`-orbits, with
  comparable norms.

Corrections.
None: an extension (rates through the centre-manifold reduction).

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

namespace powerlib.Periodic.ReducedMapRate

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- `k ϑᵏ ≤ 1/(1 − ϑ)` for `0 ≤ ϑ < 1` (`k ϑᵏ ≤ ∑_{i<k} ϑⁱ`). -/
@[tmio T, powerlib_foundation] private theorem nat_mul_pow_le {ϑ : ℝ} (h0 : 0 ≤ ϑ)
    (h1 : ϑ < 1) (k : ℕ) : k * ϑ ^ k ≤ 1 / (1 - ϑ) := by
  have hs : ∑ i ∈ Finset.Ico 0 k, ϑ ^ i ≤ ϑ ^ 0 / (1 - ϑ) := geom_sum_Ico_le_of_lt_one h0 h1
  have hle : ∑ _i ∈ Finset.Ico 0 k, ϑ ^ k ≤ ∑ i ∈ Finset.Ico 0 k, ϑ ^ i :=
    Finset.sum_le_sum fun i hi => pow_le_pow_of_le_one h0 h1.le (Finset.mem_Ico.mp hi).2.le
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, pow_zero, Nat.sub_zero] at hs hle
  linarith

/-- `t ↦ B t/(1 + A κ t)` is increasing: `a (1 + A κ t) ≤ B t` and `0 ≤ t ≤ s` give
`a (1 + A κ s) ≤ B s`. -/
@[tmio T, powerlib_foundation] private theorem mul_one_add_le_of_le {a t s A B κ : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hts : t ≤ s) (hA : 0 ≤ A) (hκ : 0 ≤ κ) (hB : 0 ≤ B)
    (h : a * (1 + A * κ * t) ≤ B * t) : a * (1 + A * κ * s) ≤ B * s := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    have : a ≤ 0 := by nlinarith
    have ha0 : a = 0 := le_antisymm this ha
    subst ha0
    nlinarith
  · have hAκ : 0 ≤ A * κ := mul_nonneg hA hκ
    have key : a * (A * κ) * t ≤ B * t := by nlinarith [mul_nonneg ha (mul_nonneg hAκ ht)]
    have hk : a * (A * κ) ≤ B := le_of_mul_le_mul_right key hpos
    nlinarith [mul_le_mul_of_nonneg_right hk (sub_nonneg.2 hts)]

/-- **Algebraic rates from the reduced map.** Let `P : ℝⁿ → ℝⁿ` be conjugate on the surface
`x ↦ p + V x + y(x)` (`W V = I`, `W y = 0`, `y` 1-Lipschitz, `y 0 = 0`) to `r : ℝ² → ℝ²`
(`P(p + V x + y x) = p + V(r x) + y(r x)` for `‖V x + y x‖ < ρ`), let every orbit of `P` that
stays in the `ρ`-ball shadow the orbit of `r` from `ψ e` (`‖ψ e‖ ≤ C ‖e‖`) up to `C ϑᵏ ‖e‖`
(`0 ≤ ϑ < 1`), and let `p` be Lyapunov stable for `P`. For `q > 0`:
* if `‖rᵏ x‖^q (1 + A k ‖x‖^q) ≤ B ‖x‖^q` for `‖x‖ < δ`, then there are `δ', A', B' > 0` with
  `‖Pᵏ(p + e) − p‖^q (1 + A' k ‖e‖^q) ≤ B' ‖e‖^q` for `‖e‖ < δ'` and every `k`;
* for every condition `Q` on the planar coordinate: if `‖x‖^q ≤ B ‖rᵏ x‖^q (1 + B k ‖x‖^q)` for
  `‖x‖ < δ` with `Q x`, then there are `δ', B' > 0` with
  `‖V x + y x‖^q ≤ B' ‖Pᵏ(p + V x + y x) − p‖^q (1 + B' k ‖V x + y x‖^q)` for `‖x‖ < δ'` with
  `Q x` (`Q` always true: the whole surface; a sector of starting points otherwise);
* for every condition `Q` on the planar coordinate: if `‖rᵏ x‖^q (1 + A k ‖x‖^q) ≤ B ‖x‖^q` for
  `‖x‖ < δ` whose `r`-orbit satisfies `Q`, then there are `δ', A', B' > 0` with
  `‖Pᵏ(p + V x + y x) − p‖^q (1 + A' k ‖V x + y x‖^q) ≤ B' ‖V x + y x‖^q` for `‖x‖ < δ'` whose
  `P`-orbit satisfies `Q (W (Pʲ(p + V x + y x) − p))` for every `j` (the orbits that stay in a
  sector). -/
@[tmio T, powerlib_foundation] theorem rate_of_reduced {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    {r : ℝ² → ℝ²} {V : ℝ² →L[ℝ] ℝⁿ} {W : ℝⁿ →L[ℝ] ℝ²} {y : ℝ² → ℝⁿ}
    (hWV : ∀ x, W (V x) = x) (hWy : ∀ x, W (y x) = 0) (hy : LipschitzWith 1 y) (hy0 : y 0 = 0)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hconj : ∀ x, ‖V x + y x‖ < ρ → P (p + (V x + y x)) = p + (V (r x) + y (r x)))
    {ψ : ℝⁿ → ℝ²} {C ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hψ : ∀ e, ‖ψ e‖ ≤ C * ‖e‖)
    (hsh : ∀ e k, (∀ j < k, ‖P^[j] (p + e) - p‖ < ρ) →
      ‖P^[k] (p + e) - p - (V (r^[k] (ψ e)) + y (r^[k] (ψ e)))‖ ≤ C * ϑ ^ k * ‖e‖)
    (hLS : Map.LyapunovStable P p) {q : ℕ} (hq : 0 < q) :
    ((∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
        ‖r^[k] x‖ ^ q * (1 + A * k * ‖x‖ ^ q) ≤ B * ‖x‖ ^ q) →
      ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ e : ℝⁿ, ‖e‖ < δ → ∀ k : ℕ,
        ‖P^[k] (p + e) - p‖ ^ q * (1 + A * k * ‖e‖ ^ q) ≤ B * ‖e‖ ^ q) ∧
    (∀ Q : ℝ² → Prop, ((∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → Q x → ∀ k : ℕ,
        ‖x‖ ^ q ≤ B * ‖r^[k] x‖ ^ q * (1 + B * k * ‖x‖ ^ q)) →
      ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → Q x → ∀ k : ℕ,
        ‖V x + y x‖ ^ q ≤
          B * ‖P^[k] (p + (V x + y x)) - p‖ ^ q * (1 + B * k * ‖V x + y x‖ ^ q))) ∧
    ∀ Q : ℝ² → Prop, ((∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ →
        (∀ j : ℕ, Q (r^[j] x)) → ∀ k : ℕ, ‖r^[k] x‖ ^ q * (1 + A * k * ‖x‖ ^ q) ≤ B * ‖x‖ ^ q) →
      ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ →
        (∀ j : ℕ, Q (W (P^[j] (p + (V x + y x)) - p))) → ∀ k : ℕ,
          ‖P^[k] (p + (V x + y x)) - p‖ ^ q * (1 + A * k * ‖V x + y x‖ ^ q) ≤
            B * ‖V x + y x‖ ^ q) := by
  have hyn : ∀ x, ‖y x‖ ≤ ‖x‖ := fun x => by
    have := hy.dist_le_mul x 0
    simpa [hy0, dist_eq_norm] using this
  set L := ‖V‖ + 1 with hLdef
  have hL1 : 1 ≤ L := by simp only [hLdef]; linarith [norm_nonneg V]
  have hL : ∀ x, ‖V x + y x‖ ≤ L * ‖x‖ := fun x => by
    calc ‖V x + y x‖ ≤ ‖V x‖ + ‖y x‖ := norm_add_le _ _
      _ ≤ ‖V‖ * ‖x‖ + ‖x‖ := add_le_add (V.le_opNorm x) (hyn x)
      _ = L * ‖x‖ := by rw [hLdef]; ring
  set M := ‖W‖ + 1 with hMdef
  have hM1 : 1 ≤ M := by simp only [hMdef]; linarith [norm_nonneg W]
  have hM : ∀ x, ‖x‖ ≤ M * ‖V x + y x‖ := fun x => by
    have h1 : W (V x + y x) = x := by rw [map_add, hWV, hWy, add_zero]
    calc ‖x‖ = ‖W (V x + y x)‖ := by rw [h1]
      _ ≤ ‖W‖ * ‖V x + y x‖ := W.le_opNorm _
      _ ≤ M * ‖V x + y x‖ := by
          rw [hMdef]; nlinarith [norm_nonneg (V x + y x)]
  obtain ⟨δ₁, hδ₁, hLSδ⟩ := hLS ρ hρ
  have hstay : ∀ e : ℝⁿ, ‖e‖ < δ₁ → ∀ j, ‖P^[j] (p + e) - p‖ < ρ := fun e he j =>
    hLSδ (p + e) (by rwa [add_sub_cancel_left]) j
  have hsurf' : ∀ x, ‖V x + y x‖ < δ₁ → ∀ j,
      P^[j] (p + (V x + y x)) = p + (V (r^[j] x) + y (r^[j] x)) := by
    intro x hx₁ j
    induction j with
    | zero => simp
    | succ j ih =>
      have hj := hstay (V x + y x) hx₁ j
      rw [ih, add_sub_cancel_left] at hj
      rw [Function.iterate_succ_apply', ih, hconj _ hj, Function.iterate_succ_apply']
  have hWs : ∀ z, W (V z + y z) = z := fun z => by rw [map_add, hWV, hWy, add_zero]
  refine ⟨fun ⟨δ, hδ, A, hA, B, hB, hr⟩ => ?_, fun Q ⟨δ, hδ, B, hB, hr⟩ => ?_,
    fun Q ⟨δ, hδ, A, hA, B, hB, hr⟩ => ?_⟩
  · set C₁ := max C 1 with hC₁def
    have hC₁ : 1 ≤ C₁ := le_max_right _ _
    have hψ₁ : ∀ e, ‖ψ e‖ ≤ C₁ * ‖e‖ := fun e =>
      (hψ e).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg e))
    set δ' := min δ₁ (δ / C₁) with hδ'def
    have hδ' : 0 < δ' := lt_min hδ₁ (div_pos hδ (by linarith))
    set A' := A * C₁ ^ q with hA'def
    set D := 1 / (1 - ϑ) with hDdef
    have hD : 0 ≤ D := by rw [hDdef]; exact div_nonneg zero_le_one (by linarith)
    set B' := 2 ^ q * (L ^ q * B * C₁ ^ q + C₁ ^ q * (1 + A' * δ' ^ q * D)) with hB'def
    have hA' : 0 < A' := mul_pos hA (pow_pos (by linarith) q)
    have hB'pos : 0 < B' := by
      rw [hB'def]
      have : 0 < L ^ q * B * C₁ ^ q := by
        have := pow_pos (show (0 : ℝ) < L by linarith) q
        have := pow_pos (show (0 : ℝ) < C₁ by linarith) q
        positivity
      have : 0 ≤ C₁ ^ q * (1 + A' * δ' ^ q * D) := by
        have := pow_pos (show (0 : ℝ) < C₁ by linarith) q
        have := pow_pos hδ' q
        positivity
      positivity
    refine ⟨δ', hδ', A', hA', B', hB'pos, fun e he k => ?_⟩
    have heδ₁ : ‖e‖ < δ₁ := he.trans_le (min_le_left _ _)
    have heδ : ‖e‖ < δ / C₁ := he.trans_le (min_le_right _ _)
    have hψδ : ‖ψ e‖ < δ := by
      calc ‖ψ e‖ ≤ C₁ * ‖e‖ := hψ₁ e
        _ < C₁ * (δ / C₁) := mul_lt_mul_of_pos_left heδ (by linarith)
        _ = δ := by field_simp
    set u := r^[k] (ψ e) with hudef
    have hu := hr (ψ e) hψδ k
    have hu' : ‖u‖ ^ q * (1 + A * k * (C₁ * ‖e‖) ^ q) ≤ B * (C₁ * ‖e‖) ^ q :=
      mul_one_add_le_of_le (by positivity) (by positivity)
        (pow_le_pow_left₀ (norm_nonneg _) (hψ₁ e) q) hA.le (Nat.cast_nonneg k) hB.le hu
    have hsh' := hsh e k (fun j _ => hstay e heδ₁ j)
    set X := ‖P^[k] (p + e) - p‖ with hXdef
    set a := L * ‖u‖ with hadef
    set b := C₁ * ϑ ^ k * ‖e‖ with hbdef
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by
      have : 0 ≤ C₁ := by linarith
      positivity
    have hXab : X ≤ a + b := by
      calc X = ‖(P^[k] (p + e) - p - (V u + y u)) + (V u + y u)‖ := by
            rw [sub_add_cancel]
        _ ≤ ‖P^[k] (p + e) - p - (V u + y u)‖ + ‖V u + y u‖ := norm_add_le _ _
        _ ≤ C * ϑ ^ k * ‖e‖ + L * ‖u‖ := add_le_add hsh' (hL u)
        _ ≤ b + a := by
            rw [hbdef]
            have : C * ϑ ^ k * ‖e‖ ≤ C₁ * ϑ ^ k * ‖e‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (pow_nonneg hϑ0 k)) (norm_nonneg e)
            linarith
        _ = a + b := add_comm _ _
    have hXq : X ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
      have hmax : X ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
      have h1 : X ^ q ≤ (2 * max a b) ^ q := pow_le_pow_left₀ (norm_nonneg _) hmax q
      rw [mul_pow] at h1
      have hmq : max a b ^ q ≤ a ^ q + b ^ q := by
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg ha q]
        · rw [max_eq_left h]; linarith [pow_nonneg hb q]
      calc X ^ q ≤ 2 ^ q * max a b ^ q := h1
        _ ≤ 2 ^ q * (a ^ q + b ^ q) := mul_le_mul_of_nonneg_left hmq (by positivity)
    have h1 : a ^ q * (1 + A' * k * ‖e‖ ^ q) ≤ L ^ q * B * C₁ ^ q * ‖e‖ ^ q := by
      have hh : A' * k * ‖e‖ ^ q = A * k * (C₁ * ‖e‖) ^ q := by rw [hA'def, mul_pow]; ring
      rw [hh, hadef, mul_pow]
      calc L ^ q * ‖u‖ ^ q * (1 + A * k * (C₁ * ‖e‖) ^ q) =
            L ^ q * (‖u‖ ^ q * (1 + A * k * (C₁ * ‖e‖) ^ q)) := by ring
        _ ≤ L ^ q * (B * (C₁ * ‖e‖) ^ q) := mul_le_mul_of_nonneg_left hu' (by positivity)
        _ = L ^ q * B * C₁ ^ q * ‖e‖ ^ q := by rw [mul_pow]; ring
    have h2 : b ^ q * (1 + A' * k * ‖e‖ ^ q) ≤ C₁ ^ q * (1 + A' * δ' ^ q * D) * ‖e‖ ^ q := by
      have hϑk1 : ϑ ^ k ≤ 1 := pow_le_one₀ hϑ0 hϑ1.le
      have hϑk : (ϑ ^ k) ^ q ≤ ϑ ^ k := pow_le_of_le_one (pow_nonneg hϑ0 k) hϑk1 hq.ne'
      have hkϑ : (k : ℝ) * ϑ ^ k ≤ D := nat_mul_pow_le hϑ0 hϑ1 k
      have heq : ‖e‖ ^ q ≤ δ' ^ q := pow_le_pow_left₀ (norm_nonneg _) he.le q
      have hinner : (ϑ ^ k) ^ q * (1 + A' * k * ‖e‖ ^ q) ≤ 1 + A' * δ' ^ q * D := by
        calc (ϑ ^ k) ^ q * (1 + A' * k * ‖e‖ ^ q) ≤ ϑ ^ k * (1 + A' * k * ‖e‖ ^ q) :=
              mul_le_mul_of_nonneg_right hϑk (by positivity)
          _ = ϑ ^ k + A' * ‖e‖ ^ q * (k * ϑ ^ k) := by ring
          _ ≤ 1 + A' * δ' ^ q * D := by
              have : A' * ‖e‖ ^ q * (k * ϑ ^ k) ≤ A' * δ' ^ q * D :=
                mul_le_mul (mul_le_mul_of_nonneg_left heq hA'.le) hkϑ
                  (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hϑ0 k))
                  (mul_nonneg hA'.le (pow_nonneg hδ'.le q))
              linarith
      rw [hbdef, mul_pow, mul_pow]
      calc C₁ ^ q * (ϑ ^ k) ^ q * ‖e‖ ^ q * (1 + A' * k * ‖e‖ ^ q) =
            C₁ ^ q * ‖e‖ ^ q * ((ϑ ^ k) ^ q * (1 + A' * k * ‖e‖ ^ q)) := by ring
        _ ≤ C₁ ^ q * ‖e‖ ^ q * (1 + A' * δ' ^ q * D) := by
            have := pow_pos (show (0 : ℝ) < C₁ by linarith) q
            exact mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = C₁ ^ q * (1 + A' * δ' ^ q * D) * ‖e‖ ^ q := by ring
    calc X ^ q * (1 + A' * k * ‖e‖ ^ q) ≤ 2 ^ q * (a ^ q + b ^ q) * (1 + A' * k * ‖e‖ ^ q) :=
          mul_le_mul_of_nonneg_right hXq (by positivity)
      _ = 2 ^ q * (a ^ q * (1 + A' * k * ‖e‖ ^ q) + b ^ q * (1 + A' * k * ‖e‖ ^ q)) := by ring
      _ ≤ 2 ^ q * (L ^ q * B * C₁ ^ q * ‖e‖ ^ q +
            C₁ ^ q * (1 + A' * δ' ^ q * D) * ‖e‖ ^ q) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = B' * ‖e‖ ^ q := by rw [hB'def]; ring
  · set δ' := min δ (δ₁ / L) with hδ'def
    have hδ' : 0 < δ' := lt_min hδ (div_pos hδ₁ (by linarith))
    set B' := max (L ^ q * B * M ^ q) (B * M ^ q) with hB'def
    have hLq : 0 < L ^ q := pow_pos (by linarith) q
    have hMq : 0 < M ^ q := pow_pos (by linarith) q
    have hB'pos : 0 < B' := lt_max_of_lt_right (mul_pos hB hMq)
    refine ⟨δ', hδ', B', hB'pos, fun x hx hQ k => ?_⟩
    have hxδ : ‖x‖ < δ := hx.trans_le (min_le_left _ _)
    have hx₁ : ‖V x + y x‖ < δ₁ := by
      calc ‖V x + y x‖ ≤ L * ‖x‖ := hL x
        _ < L * (δ₁ / L) := mul_lt_mul_of_pos_left (hx.trans_le (min_le_right _ _))
            (by linarith)
        _ = δ₁ := by field_simp
    have hsurf := hsurf' x hx₁
    set X := ‖P^[k] (p + (V x + y x)) - p‖ with hXdef
    set Z := ‖V x + y x‖ with hZdef
    set u := r^[k] x with hudef
    have hXu : ‖u‖ ≤ M * X := by
      rw [hXdef, hsurf, add_sub_cancel_left]
      exact hM u
    have hr' := hr x hxδ hQ k
    have hxM : ‖x‖ ≤ M * Z := hM x
    have hZx : Z ^ q ≤ L ^ q * ‖x‖ ^ q := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hL x) q
    have huq : ‖u‖ ^ q ≤ M ^ q * X ^ q := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hXu q
    have hxq : ‖x‖ ^ q ≤ M ^ q * Z ^ q := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hxM q
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hfac : 1 + B * k * ‖x‖ ^ q ≤ 1 + B' * k * Z ^ q := by
      have h1 : B * ‖x‖ ^ q ≤ B * M ^ q * Z ^ q := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hxq hB.le
      have h2 : B * M ^ q ≤ B' := le_max_right _ _
      have h3 : B * M ^ q * Z ^ q ≤ B' * Z ^ q :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      nlinarith
    calc Z ^ q ≤ L ^ q * ‖x‖ ^ q := hZx
      _ ≤ L ^ q * (B * ‖u‖ ^ q * (1 + B * k * ‖x‖ ^ q)) := mul_le_mul_of_nonneg_left hr' hLq.le
      _ ≤ L ^ q * (B * (M ^ q * X ^ q) * (1 + B' * k * Z ^ q)) := by
          gcongr
      _ = (L ^ q * B * M ^ q) * X ^ q * (1 + B' * k * Z ^ q) := by ring
      _ ≤ B' * X ^ q * (1 + B' * k * Z ^ q) := by
          have : L ^ q * B * M ^ q ≤ B' := le_max_left _ _
          have : 0 ≤ X ^ q * (1 + B' * k * Z ^ q) := by positivity
          nlinarith
  · set δ' := min δ (δ₁ / L) with hδ'def
    have hδ' : 0 < δ' := lt_min hδ (div_pos hδ₁ (by linarith))
    have hLq : 0 < L ^ q := pow_pos (by linarith) q
    have hMq : 0 < M ^ q := pow_pos (by linarith) q
    refine ⟨δ', hδ', A / L ^ q, div_pos hA hLq, L ^ q * B * M ^ q, by positivity,
      fun x hx hQ k => ?_⟩
    have hxδ : ‖x‖ < δ := hx.trans_le (min_le_left _ _)
    have hx₁ : ‖V x + y x‖ < δ₁ := by
      calc ‖V x + y x‖ ≤ L * ‖x‖ := hL x
        _ < L * (δ₁ / L) := mul_lt_mul_of_pos_left (hx.trans_le (min_le_right _ _))
            (by linarith)
        _ = δ₁ := by field_simp
    have hsurf := hsurf' x hx₁
    have hQr : ∀ j, Q (r^[j] x) := fun j => by
      have := hQ j
      rwa [hsurf, add_sub_cancel_left, hWs] at this
    set Z := ‖V x + y x‖ with hZdef
    set u := r^[k] x with hudef
    have hX : ‖P^[k] (p + (V x + y x)) - p‖ ≤ L * ‖u‖ := by
      rw [hsurf, add_sub_cancel_left]; exact hL u
    have hr' := hr x hxδ hQr k
    have hXq : ‖P^[k] (p + (V x + y x)) - p‖ ^ q ≤ L ^ q * ‖u‖ ^ q := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hX q
    have hZx : Z ^ q ≤ L ^ q * ‖x‖ ^ q := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hL x) q
    have hxq : ‖x‖ ^ q ≤ M ^ q * Z ^ q := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hM x) q
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hfac : 1 + A / L ^ q * k * Z ^ q ≤ 1 + A * k * ‖x‖ ^ q := by
      have h1 : A / L ^ q * Z ^ q ≤ A * ‖x‖ ^ q := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hLq]
        have := mul_le_mul_of_nonneg_left hZx hA.le
        linarith
      have := mul_le_mul_of_nonneg_left h1 hk0
      nlinarith
    calc ‖P^[k] (p + (V x + y x)) - p‖ ^ q * (1 + A / L ^ q * k * Z ^ q)
        ≤ L ^ q * ‖u‖ ^ q * (1 + A * k * ‖x‖ ^ q) := by
          gcongr
      _ = L ^ q * (‖u‖ ^ q * (1 + A * k * ‖x‖ ^ q)) := by ring
      _ ≤ L ^ q * (B * ‖x‖ ^ q) := mul_le_mul_of_nonneg_left hr' hLq.le
      _ ≤ L ^ q * (B * (M ^ q * Z ^ q)) := by gcongr
      _ = L ^ q * B * M ^ q * Z ^ q := by ring

/-- **The orbits on the surface.** In the setting of `rate_of_reduced` (conjugacy
`P(p + V x + y x) = p + V(r x) + y(r x)` for `‖V x + y x‖ < ρ`, `W V = I`, `W y = 0`, `y`
1-Lipschitz with `y 0 = 0`, `p` Lyapunov stable for `P`) there is `δ > 0` such that for every
`‖x‖ < δ` and every `j` the `P`-orbit from `p + V x + y x` stays on the surface and is read by
`W`: `W(Pʲ(p + V x + y x) − p) = rʲ x`, with
`‖rʲ x‖ ≤ (‖W‖ + 1) ‖Pʲ(p + V x + y x) − p‖ ≤ (‖W‖ + 1)(‖V‖ + 1) ‖rʲ x‖`. Every property of the
`r`-orbits stated through `‖rᵏ x‖` and a condition on `rʲ x` is thereby a property of the
`P`-orbits on the surface. -/
@[tmio T, powerlib_foundation] theorem surface_orbit_of_reduced {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    {r : ℝ² → ℝ²} {V : ℝ² →L[ℝ] ℝⁿ} {W : ℝⁿ →L[ℝ] ℝ²} {y : ℝ² → ℝⁿ}
    (hWV : ∀ x, W (V x) = x) (hWy : ∀ x, W (y x) = 0) (hy : LipschitzWith 1 y) (hy0 : y 0 = 0)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hconj : ∀ x, ‖V x + y x‖ < ρ → P (p + (V x + y x)) = p + (V (r x) + y (r x)))
    (hLS : Map.LyapunovStable P p) :
    ∃ δ > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ j : ℕ,
      W (P^[j] (p + (V x + y x)) - p) = r^[j] x ∧
        ‖r^[j] x‖ ≤ (‖W‖ + 1) * ‖P^[j] (p + (V x + y x)) - p‖ ∧
        ‖P^[j] (p + (V x + y x)) - p‖ ≤ (‖V‖ + 1) * ‖r^[j] x‖ := by
  have hyn : ∀ x, ‖y x‖ ≤ ‖x‖ := fun x => by
    have := hy.dist_le_mul x 0
    simpa [hy0, dist_eq_norm] using this
  set L := ‖V‖ + 1 with hLdef
  have hL1 : 1 ≤ L := by simp only [hLdef]; linarith [norm_nonneg V]
  have hL : ∀ x, ‖V x + y x‖ ≤ L * ‖x‖ := fun x => by
    calc ‖V x + y x‖ ≤ ‖V x‖ + ‖y x‖ := norm_add_le _ _
      _ ≤ ‖V‖ * ‖x‖ + ‖x‖ := add_le_add (V.le_opNorm x) (hyn x)
      _ = L * ‖x‖ := by rw [hLdef]; ring
  have hWs : ∀ z, W (V z + y z) = z := fun z => by rw [map_add, hWV, hWy, add_zero]
  have hM : ∀ x, ‖x‖ ≤ (‖W‖ + 1) * ‖V x + y x‖ := fun x => by
    calc ‖x‖ = ‖W (V x + y x)‖ := by rw [hWs]
      _ ≤ ‖W‖ * ‖V x + y x‖ := W.le_opNorm _
      _ ≤ (‖W‖ + 1) * ‖V x + y x‖ := by nlinarith [norm_nonneg (V x + y x)]
  obtain ⟨δ₁, hδ₁, hLSδ⟩ := hLS ρ hρ
  refine ⟨δ₁ / L, div_pos hδ₁ (by linarith), fun x hx => ?_⟩
  have hx₁ : ‖V x + y x‖ < δ₁ := by
    calc ‖V x + y x‖ ≤ L * ‖x‖ := hL x
      _ < L * (δ₁ / L) := mul_lt_mul_of_pos_left hx (by linarith)
      _ = δ₁ := by field_simp
  have hsurf : ∀ j, P^[j] (p + (V x + y x)) = p + (V (r^[j] x) + y (r^[j] x)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hj := hLSδ (p + (V x + y x)) (by rwa [add_sub_cancel_left]) j
      rw [ih, add_sub_cancel_left] at hj
      rw [Function.iterate_succ_apply', ih, hconj _ hj, Function.iterate_succ_apply']
  intro j
  rw [hsurf, add_sub_cancel_left]
  exact ⟨hWs _, hM _, hL _⟩

/-- **Every orbit near `p` converges geometrically or keeps the lower rate (asymptotic phase).**
In the setting of `rate_of_reduced` (conjugacy on the surface `x ↦ p + V x + y(x)`, shadowing
`‖Pᵏ(p + e) − p − (V rᵏ(ψ e) + y(rᵏ(ψ e)))‖ ≤ C ϑᵏ ‖e‖`, `LyapunovStable P p`), if the reduced
map has the lower rate `‖x‖^q ≤ B ‖rᵏ x‖^q (1 + B k ‖x‖^q)` for `‖x‖ < δ`, then there is
`δ' > 0` and `a > 0` (`a = 1/(2B²(2(‖W‖ + 1))^q)`, the same for every start) such that every
`‖e‖ < δ'` either converges geometrically,
`‖Pᵏ(p + e) − p‖ ≤ C ϑᵏ ‖e‖` for every `k` (the shadowed start is `ψ e = 0`: the strong stable
fibre), or keeps the lower rate, `a ≤ k ‖Pᵏ(p + e) − p‖^q` for all large `k`
(`ψ e ≠ 0`: the surface orbit from `ψ e` has `k ‖rᵏ(ψ e)‖^q ≥ 1/(2B²)` for large `k`, and
`k (ϑ^q)ᵏ → 0` makes the shadowing error at most half of it). The asymptotic phase decides the
branch, and the branches exclude each other (`k (C ϑᵏ ‖e‖)^q → 0`): the start converges
geometrically iff `ψ e = 0`, and keeps the lower rate iff `ψ e ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem dichotomy_of_reduced {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    {r : ℝ² → ℝ²} {V : ℝ² →L[ℝ] ℝⁿ} {W : ℝⁿ →L[ℝ] ℝ²} {y : ℝ² → ℝⁿ}
    (hWV : ∀ x, W (V x) = x) (hWy : ∀ x, W (y x) = 0) (hy0 : y 0 = 0)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hconj : ∀ x, ‖V x + y x‖ < ρ → P (p + (V x + y x)) = p + (V (r x) + y (r x)))
    {ψ : ℝⁿ → ℝ²} {C ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hψ : ∀ e, ‖ψ e‖ ≤ C * ‖e‖)
    (hsh : ∀ e k, (∀ j < k, ‖P^[j] (p + e) - p‖ < ρ) →
      ‖P^[k] (p + e) - p - (V (r^[k] (ψ e)) + y (r^[k] (ψ e)))‖ ≤ C * ϑ ^ k * ‖e‖)
    (hLS : Map.LyapunovStable P p) {q : ℕ} (hq : 0 < q)
    (hlo : ∃ δ > 0, ∃ B > 0, ∀ x : ℝ², ‖x‖ < δ → ∀ k : ℕ,
      ‖x‖ ^ q ≤ B * ‖r^[k] x‖ ^ q * (1 + B * k * ‖x‖ ^ q)) :
    ∃ δ > 0, ∃ a > 0, ∀ e : ℝⁿ, ‖e‖ < δ →
      ((∀ k : ℕ, ‖P^[k] (p + e) - p‖ ≤ C * ϑ ^ k * ‖e‖) ∨
        ∀ᶠ k : ℕ in Filter.atTop, a ≤ k * ‖P^[k] (p + e) - p‖ ^ q) ∧
      (ψ e = 0 ↔ ∀ k : ℕ, ‖P^[k] (p + e) - p‖ ≤ C * ϑ ^ k * ‖e‖) ∧
      (ψ e ≠ 0 ↔ ∀ᶠ k : ℕ in Filter.atTop, a ≤ k * ‖P^[k] (p + e) - p‖ ^ q) := by
  obtain ⟨δ, hδ, B, hB, hr⟩ := hlo
  set M := ‖W‖ + 1 with hMdef
  have hM0 : 0 < M := by simp only [hMdef]; linarith [norm_nonneg W]
  have hM : ∀ x, ‖x‖ ≤ M * ‖V x + y x‖ := fun x => by
    have h1 : W (V x + y x) = x := by rw [map_add, hWV, hWy, add_zero]
    calc ‖x‖ = ‖W (V x + y x)‖ := by rw [h1]
      _ ≤ ‖W‖ * ‖V x + y x‖ := W.le_opNorm _
      _ ≤ M * ‖V x + y x‖ := by
          rw [hMdef]; nlinarith [norm_nonneg (V x + y x)]
  obtain ⟨δ₁, hδ₁, hLSδ⟩ := hLS ρ hρ
  have hstay : ∀ e : ℝⁿ, ‖e‖ < δ₁ → ∀ j, ‖P^[j] (p + e) - p‖ < ρ := fun e he j =>
    hLSδ (p + e) (by rwa [add_sub_cancel_left]) j
  -- `p` is fixed, so `r 0 = 0`
  have hPp : P p = p := by
    by_contra hne
    have hpos : 0 < ‖P p - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨δ₂, hδ₂, h₂⟩ := hLS _ hpos
    have := h₂ p (by simpa using hδ₂) 1
    simp at this
  have hr0 : r 0 = 0 := by
    have h := hconj 0 (by simpa [hy0] using hρ)
    simp only [map_zero, hy0, add_zero, hPp] at h
    have h' := congrArg W (add_eq_left.1 h.symm)
    rwa [map_add, hWV, hWy, add_zero, map_zero] at h'
  set C₁ := max C 1 with hC₁def
  have hψ₁ : ∀ e, ‖ψ e‖ ≤ C₁ * ‖e‖ := fun e =>
    (hψ e).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg e))
  set a₀ := 1 / (2 * B ^ 2) with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  set a := a₀ / (2 * M) ^ q with hadef
  have ha : 0 < a := div_pos ha₀0 (pow_pos (by positivity) q)
  refine ⟨min δ₁ (δ / C₁), lt_min hδ₁ (div_pos hδ (lt_of_lt_of_le one_pos (le_max_right _ _))),
    a, ha, fun e he => ?_⟩
  have heδ₁ : ‖e‖ < δ₁ := he.trans_le (min_le_left _ _)
  have hψδ : ‖ψ e‖ < δ := by
    have h1 : ‖e‖ < δ / C₁ := he.trans_le (min_le_right _ _)
    have hC₁ : 0 < C₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc ‖ψ e‖ ≤ C₁ * ‖e‖ := hψ₁ e
      _ < C₁ * (δ / C₁) := mul_lt_mul_of_pos_left h1 hC₁
      _ = δ := by field_simp
  have hsh' : ∀ k, ‖P^[k] (p + e) - p - (V (r^[k] (ψ e)) + y (r^[k] (ψ e)))‖ ≤
      C * ϑ ^ k * ‖e‖ := fun k => hsh e k (fun j _ => hstay e heδ₁ j)
  have hgeo0 : ψ e = 0 → ∀ k : ℕ, ‖P^[k] (p + e) - p‖ ≤ C * ϑ ^ k * ‖e‖ := fun hx0 k => by
    have h := hsh' k
    rwa [hx0, Function.iterate_fixed hr0, map_zero, hy0, add_zero, sub_zero] at h
  -- the two alternatives exclude each other: `k (C ϑᵏ ‖e‖)^q → 0`
  have hexcl : ¬ ((∀ k : ℕ, ‖P^[k] (p + e) - p‖ ≤ C * ϑ ^ k * ‖e‖) ∧
      ∀ᶠ k : ℕ in Filter.atTop, a ≤ k * ‖P^[k] (p + e) - p‖ ^ q) := by
    rintro ⟨hg, hl⟩
    have hgeo : Filter.Tendsto (fun k : ℕ => (|C| * ‖e‖) ^ q * ((k : ℝ) * (ϑ ^ q) ^ k))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_self_mul_const_pow_of_lt_one (pow_nonneg hϑ0 q)
        (pow_lt_one₀ hϑ0 hϑ1 hq.ne')).const_mul ((|C| * ‖e‖) ^ q)
    obtain ⟨k, hk1, hk2⟩ := (hl.and (hgeo.eventually (gt_mem_nhds ha))).exists
    have hn : ‖P^[k] (p + e) - p‖ ≤ |C| * ‖e‖ * ϑ ^ k :=
      (hg k).trans (by
        have := mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hϑ0 k)
        nlinarith [norm_nonneg e])
    have h3 : (k : ℝ) * ‖P^[k] (p + e) - p‖ ^ q ≤ (|C| * ‖e‖) ^ q * ((k : ℝ) * (ϑ ^ q) ^ k) := by
      calc (k : ℝ) * ‖P^[k] (p + e) - p‖ ^ q ≤ k * (|C| * ‖e‖ * ϑ ^ k) ^ q := by gcongr
        _ = (|C| * ‖e‖) ^ q * ((k : ℝ) * (ϑ ^ q) ^ k) := by
            rw [mul_pow, ← pow_mul, mul_comm k q, pow_mul]; ring
    linarith
  have hlow0 : ψ e ≠ 0 → ∀ᶠ k : ℕ in Filter.atTop,
      a ≤ k * ‖P^[k] (p + e) - p‖ ^ q := by
    intro hx0
    set x₀ := ψ e with hx₀
    set Z := ‖x₀‖ ^ q with hZ
    have hZ0 : 0 < Z := pow_pos (norm_pos_iff.2 hx0) q
    -- the shadowing error is eventually small
    have hgeo : Filter.Tendsto (fun k : ℕ => (k : ℝ) * (ϑ ^ q) ^ k) Filter.atTop (nhds 0) :=
      tendsto_self_mul_const_pow_of_lt_one (pow_nonneg hϑ0 q) (pow_lt_one₀ hϑ0 hϑ1 hq.ne')
    set G := |C * ‖e‖| ^ q + 1 with hG
    have hG0 : 0 < G := by positivity
    have hev := (hgeo.eventually (gt_mem_nhds (div_pos ha hG0)))
    filter_upwards [hev, Filter.eventually_ge_atTop (max 1 ⌈1 / (B * Z)⌉₊)] with k hk hk1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast (le_max_left _ _).trans hk1
    have hk0 : (0 : ℝ) < k := by linarith
    -- the surface orbit: `k ‖s_k‖^q ≥ a₀ / M^q`
    set u := r^[k] x₀ with hu
    set sk := V u + y u with hsk
    have hlow := hr x₀ hψδ k
    have hBk : 1 ≤ B * k * Z := by
      have h1 : 1 / (B * Z) ≤ k :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk1)
      rw [div_le_iff₀ (mul_pos hB hZ0)] at h1
      linarith
    have hku : a₀ ≤ k * ‖u‖ ^ q := by
      have h2 : Z ≤ B * ‖u‖ ^ q * (2 * (B * k * Z)) :=
        hlow.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      rw [ha₀, div_le_iff₀ (by positivity)]
      have h4 : Z * 1 ≤ Z * (k * ‖u‖ ^ q * (2 * B ^ 2)) := by nlinarith
      exact le_of_mul_le_mul_left h4 hZ0
    have hus : ‖u‖ ^ q ≤ M ^ q * ‖sk‖ ^ q := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hM u) q
    have hks : a₀ ≤ M ^ q * (k * ‖sk‖ ^ q) := by
      calc a₀ ≤ k * ‖u‖ ^ q := hku
        _ ≤ k * (M ^ q * ‖sk‖ ^ q) := mul_le_mul_of_nonneg_left hus hk0.le
        _ = M ^ q * (k * ‖sk‖ ^ q) := by ring
    -- the error `g = C ϑᵏ ‖e‖` is at most `‖s_k‖ / 2`
    set g := C * ϑ ^ k * ‖e‖ with hg
    have hg0 : 0 ≤ g := (norm_nonneg _).trans (hsh' k)
    have hkg : k * g ^ q ≤ k * (‖sk‖ / 2) ^ q := by
      have e1 : (k : ℝ) * g ^ q = (C * ‖e‖) ^ q * (k * (ϑ ^ q) ^ k) := by
        rw [hg]; ring
      have e2 : (C * ‖e‖) ^ q * (k * (ϑ ^ q) ^ k) ≤ G * (a / G) := by
        have hk' : (k : ℝ) * (ϑ ^ q) ^ k ≤ a / G := hk.le
        have : 0 ≤ (k : ℝ) * (ϑ ^ q) ^ k := by positivity
        have : (C * ‖e‖) ^ q ≤ G := by
          rw [hG, ← abs_pow]; linarith [le_abs_self ((C * ‖e‖) ^ q)]
        calc (C * ‖e‖) ^ q * (k * (ϑ ^ q) ^ k) ≤ G * (k * (ϑ ^ q) ^ k) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ ≤ G * (a / G) := mul_le_mul_of_nonneg_left hk' hG0.le
      have e3 : G * (a / G) = a := by field_simp
      have e4 : a ≤ k * (‖sk‖ / 2) ^ q := by
        have h2q : (0 : ℝ) < (2 * M) ^ q := pow_pos (by positivity) q
        rw [hadef, div_le_iff₀ h2q]
        calc a₀ ≤ M ^ q * (k * ‖sk‖ ^ q) := hks
          _ = k * (‖sk‖ / 2) ^ q * (2 * M) ^ q := by
              rw [div_pow, mul_pow]; field_simp
      linarith
    have hgs : g ≤ ‖sk‖ / 2 := by
      have := le_of_mul_le_mul_left hkg hk0
      exact (pow_le_pow_iff_left₀ hg0 (by positivity) hq.ne').1 this
    have hPk : ‖sk‖ / 2 ≤ ‖P^[k] (p + e) - p‖ := by
      have h1 := norm_sub_norm_le sk (P^[k] (p + e) - p)
      have h2 : ‖sk - (P^[k] (p + e) - p)‖ ≤ g := by
        rw [norm_sub_rev]; exact hsh' k
      linarith
    calc a = a₀ / (2 * M) ^ q := rfl
      _ ≤ M ^ q * (k * ‖sk‖ ^ q) / (2 * M) ^ q := by gcongr
      _ = k * (‖sk‖ / 2) ^ q := by rw [div_pow, mul_pow]; field_simp
      _ ≤ k * ‖P^[k] (p + e) - p‖ ^ q := by gcongr
  exact ⟨(em (ψ e = 0)).imp hgeo0 hlow0, ⟨hgeo0, fun hg => by_contra fun hx0 =>
    hexcl ⟨hg, hlow0 hx0⟩⟩, ⟨hlow0, fun hl hx0 => hexcl ⟨hgeo0 hx0, hl⟩⟩⟩

end powerlib.Periodic.ReducedMapRate
