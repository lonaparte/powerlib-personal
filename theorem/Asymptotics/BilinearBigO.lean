import dependencies.Mathlib
import theorem.Attributes

/-! # Big-O of a bounded bilinear map along two functions (foundation)

A continuous bilinear map `B : E →L F →L G` of two functions is bounded by the product of their
bounds: from `α = O(g₁)` and `β = O(g₂)` along a filter, `B(α, β) = O(g₁ g₂)`. This is the
quadratic step of every normal-form and centre-manifold expansion of the library.

Scope.
* Real normed spaces `E`, `F`, `G`, any index type and any filter; no model family.

Source: Mathlib `IsBoundedBilinearMap.isBigO_comp` (`B(α, β) = O(‖α‖ ‖β‖)`, through
`ContinuousLinearMap.isBoundedBilinearMap`) composed with `IsBigO.mul`. Read by the centre-manifold
expansion (`Dynamics.CenterManifold.isBigO_bilin`, `theorem/Dynamics/CenterReduction.lean`) and by
the period-map reductions (`theorem/Periodic/FlipReduction.lean`,
`theorem/Map/DegenerateFlipCoefficients.lean`, `theorem/Periodic/NeimarkSackerReduction.lean`,
`theorem/Periodic/NeimarkSackerResolvent.lean`, `theorem/Periodic/StrongResonanceReduction.lean`).

Results.
* `isBigO_bilin` — `α = O(g₁)`, `β = O(g₂)` give `B(α, β) = O(g₁ g₂)`.

Corrections.
None.

Family and connection conclusions.
None: static asymptotic estimates.
-/

open Filter Asymptotics

namespace powerlib.Asymptotics

/-- A continuous bilinear map of two functions is bounded by the product of their bounds:
`α = O(g₁)`, `β = O(g₂)` give `B(α, β) = O(g₁ g₂)` (Mathlib `IsBoundedBilinearMap.isBigO_comp`). -/
@[tmio T, powerlib_foundation] theorem isBigO_bilin {Z E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {l : Filter Z} (B : E →L[ℝ] F →L[ℝ] G) {α : Z → E} {β : Z → F}
    {g₁ g₂ : Z → ℝ} (hα : α =O[l] g₁) (hβ : β =O[l] g₂) :
    (fun z => B (α z) (β z)) =O[l] fun z => g₁ z * g₂ z :=
  B.isBoundedBilinearMap.isBigO_comp.trans (hα.norm_left.mul hβ.norm_left)

end powerlib.Asymptotics
