import theorem.GridTiedConverter.GFM.Line.VSMLPFFilter

/-! # The VSM with a power filter on a dynamic line, part `FastLineIncrement`

Part `FastLineIncrement` of the proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`.

Source: proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.

Results
* `sandwich_increment` — The increment identity of
  `P(t) = α t + e (b₀ + b₁ t + b₂ t²) + e² (g₀ + g₁ t + g₂ t² + g₃ t³)`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.
-/

noncomputable section
namespace powerlib.GFM.Line
open powerlib.Dynamics (State)
open Set

/-! ## The four-state boundary as the line becomes fast

The four-state VSM on the line (`Line.VSM.family`, `theorem/GridTiedConverter/GFM/Line/VSM.lean`)
on lines of time scale `ε = 1/ω₀` with fixed `R` and reactance `X` (`L = ε X`,
`VSM.Model.atScale`): the exact Routh boundary in the damping is `D_line (1 + O(ε²))`, while the
quasi-static (swing) reduction is stable for every positive damping. -/

namespace VSM
open Filter Topology Asymptotics

namespace FastLine

/-- The increment identity of
`P(t) = α t + e (b₀ + b₁ t + b₂ t²) + e² (g₀ + g₁ t + g₂ t² + g₃ t³)`. -/
@[tmio T, powerlib_foundation] theorem sandwich_increment
    (α b0 b1 b2 g0 g1 g2 g3 e s t : ℝ) :
    (α * t + e * (b0 + b1 * t + b2 * t ^ 2) + e ^ 2 * (g0 + g1 * t + g2 * t ^ 2 + g3 * t ^ 3)) -
        (α * s + e * (b0 + b1 * s + b2 * s ^ 2) + e ^ 2 * (g0 + g1 * s + g2 * s ^ 2 + g3 * s ^ 3)) =
      (t - s) * (α + e * (b1 + b2 * (s + t)) + e ^ 2 * (g1 + g2 * (s + t) +
        g3 * (s ^ 2 + s * t + t ^ 2))) := by
  ring

end FastLine

end VSM

end powerlib.GFM.Line
