import theorem.GridTiedConverter.GFM.Line.VSMLPFFastLineQuadratic

/-! ## The four-state boundary as the line becomes fast

The four-state VSM on the line (`Line.VSM.family`, `theorem/GridTiedConverter/GFM/Line/VSM.lean`)
on lines of time scale `ε = 1/ω₀` with fixed `R` and reactance `X` (`L = ε X`,
`VSM.Model.atScale`): the exact Routh boundary in the damping is `D_line (1 + O(ε²))`, while the
quasi-static (swing) reduction is stable for every positive damping. -/
