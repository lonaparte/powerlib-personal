import theorem.WPT.Compensation

/-! # Quasi-static dynamic inductive power transfer: the track

The coil pair and the double-sided LCC network of a receiver at position `x` along a track with
coupling profile `M : ℝ → ℝ`: the stationary objects of `theorem/WPT/Link.lean` and
`theorem/WPT/Compensation.lean` with mutual inductance `M x`.

Source: proof split of `theorem/WPT/Dynamic.lean` (see its header for the model boundary and the
literature).

Results
* `trackCoils` — the coil pair with mutual inductance `M x`.
* `trackLCC` — the LCC network whose coil pair has mutual inductance `M x`.

Scope.
* Definitions only; the model boundary is stated in `theorem/WPT/Dynamic.lean`.
-/

noncomputable section

namespace powerlib.WPT.Dynamic

/-- The coil pair of `w` at track position `x`: the windings of `w` with mutual inductance
`M x`. -/
def trackCoils (w : Passive.Coupled) (M : ℝ → ℝ) (x : ℝ) : Passive.Coupled :=
  ⟨w.primary, w.secondary, M x⟩

/-- The double-sided LCC network `c` at track position `x`: only the mutual inductance of its coil
pair changes, to `M x`. -/
def trackLCC (c : LCC) (M : ℝ → ℝ) (x : ℝ) : LCC :=
  { c with coils := trackCoils c.coils M x }

end powerlib.WPT.Dynamic
