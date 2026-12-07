import theorem.Dynamics.Coordinates
import theorem.Dynamics.Degenerate.WeakFocus

/-! # Big-O bounds of state coordinates at the origin (foundation)

Asymptotic bookkeeping for functions of a state `y : State n` near `y = 0`, measured by powers of
the Euclidean norm `‖y‖`: a coordinate is `O(‖y‖)`, a linear form in the two planar coordinates is
`O(‖y‖)`, a weighted polynomial in them is `O(‖y‖^k)`, and an `O(‖y‖^a)` bound weakens to
`O(‖y‖^b)` for `b ≤ a`. These are the remainder estimates of a planar centre-manifold chart.

Scope.
* Real-valued functions on `State n = EuclideanSpace ℝ (Fin n)` (on any normed group for the
  weakening `isBigO_norm_pow_of_le`) at the filter `𝓝 0`; nothing here describes a physical
  system, every statement is generic asymptotics (foundation results, Rules §3). The Bautin
  points read them: `theorem/GridTiedConverter/GFM/HopfBautinPoint.lean`,
  `HopfBautinW2Point.lean`, `HopfBautinW3Point.lean`, `HopfBautinPSC.lean`,
  `HopfBautinPSCAngle.lean`, `HopfBautinPSCStable.lean`, `QVDroopBautin.lean` and
  `QVDroopVirtualBautin.lean` (same directory).

Source: library infrastructure (no work-sync note); Mathlib's `Asymptotics` (`IsBigO.of_bound`,
`IsBigO.trans`, `IsBigO.const_mul_left`) and `tendsto_norm_zero`; `Dynamics.abs_apply_le_norm`
(`theorem/Dynamics/Coordinates.lean`), `Dynamics.isBigO_pow_of_tendsto`
(`theorem/Dynamics/Calculus.lean`) and `Dynamics.Degenerate.isBigO_poly3_weight`
(`theorem/Dynamics/Degenerate/WeakFocus.lean`).

Results.
* `isBigO_apply_norm`: a coordinate `y ↦ y i` is `O(‖y‖)` (along any filter).
* `isBigO_linear_two`: a linear form `c₀ y₀ + c₁ y₁` on the plane is `O(‖y‖¹)` (along any
  filter).
* `isBigO_norm_pow_of_le`: at `0`, `f = O(‖y‖^a)` and `b ≤ a` give `f = O(‖y‖^b)`.
* `Degenerate.isBigO_poly3_two`: at `0`, the polynomial `poly3 L y₀ y₁ 0` is `O(‖y‖^k)` when every
  term `(κ, i, j, m)` of `L` has weight `i + j + 2m ≥ k`.

Family and connection conclusions.
* None: foundation only.
-/

noncomputable section
namespace powerlib.Dynamics

open Filter Topology Asymptotics

variable {n : ℕ}

/-- **A coordinate is `O(‖y‖)`**: `|y i| ≤ ‖y‖` for every state, along any filter. -/
@[tmio T, powerlib_foundation] theorem isBigO_apply_norm {l : Filter (State n)} (i : Fin n) :
    (fun y : State n => y i) =O[l] fun y => ‖y‖ :=
  IsBigO.of_bound 1 (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, norm_norm, one_mul]; exact abs_apply_le_norm y i)

/-- **A planar linear form is `O(‖y‖)`**: `c₀ y₀ + c₁ y₁ = O(‖y‖¹)` along any filter. -/
@[tmio T, powerlib_foundation] theorem isBigO_linear_two {l : Filter (State 2)} (c₀ c₁ : ℝ) :
    (fun y : State 2 => c₀ * y 0 + c₁ * y 1) =O[l] fun y => ‖y‖ ^ 1 :=
  (((isBigO_apply_norm 0).const_mul_left c₀).add
    ((isBigO_apply_norm 1).const_mul_left c₁)).congr_right fun _ => (pow_one _).symm

/-- **Weakening a power of the norm at `0`**: `f = O(‖y‖^a)` and `b ≤ a` give `f = O(‖y‖^b)`
(`‖y‖ → 0`, `Dynamics.isBigO_pow_of_tendsto`). -/
@[tmio T, powerlib_foundation] theorem isBigO_norm_pow_of_le {E F : Type*}
    [NormedAddCommGroup E] [Norm F] {f : E → F} {a b : ℕ} (h : f =O[𝓝 0] fun y => ‖y‖ ^ a)
    (hb : b ≤ a) : f =O[𝓝 0] fun y => ‖y‖ ^ b :=
  h.trans (isBigO_pow_of_tendsto tendsto_norm_zero hb)

namespace Degenerate

/-- **A weighted polynomial in the planar coordinates at `0`**: `poly3 L y₀ y₁ 0 = O(‖y‖^k)` when
every term `(κ, i, j, m)` of `L` has weight `i + j + 2m ≥ k` (the coordinates are `O(‖y‖)` and the
third argument vanishes; `isBigO_poly3_weight`). -/
@[tmio T, powerlib_foundation] theorem isBigO_poly3_two (L : List (ℝ × ℕ × ℕ × ℕ)) {k : ℕ}
    (hL : ∀ t ∈ L, k ≤ t.2.1 + t.2.2.1 + 2 * t.2.2.2) :
    (fun y : State 2 => poly3 L (y 0) (y 1) 0) =O[𝓝 0] fun y => ‖y‖ ^ k :=
  isBigO_poly3_weight tendsto_norm_zero (isBigO_apply_norm 0) (isBigO_apply_norm 1)
    (isBigO_zero _ _) L hL

end Degenerate

end powerlib.Dynamics
