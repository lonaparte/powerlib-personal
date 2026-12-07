import theorem.WPT.Compensation

/-! # Quasi-static dynamic inductive power transfer: the track

The track layer of `theorem/WPT/Dynamic.lean` (see its header for the model boundary and the
source): a coupling profile `M : ℝ → ℝ` sets the mutual inductance `M x` of the coil pair at the
receiver position `x`; every other parameter of the link is fixed.

Model boundary. The coil pair `w : Passive.Coupled` (`theorem/Passive/Coupled.lean`) and the
double-sided LCC network `c : LCC` (`theorem/WPT/Compensation.lean`) with only their mutual
inductance replaced; no hypothesis on the profile.

Source: in-motion inductive power transfer (Covic and Boys, *IEEE J. Emerg. Sel. Topics Power
Electron.* 1 (2013) 28–41).

Results.
* `trackCoils` (the coil pair with mutual inductance `M x`), `trackLCC` (the LCC network whose coil
  pair has mutual inductance `M x`).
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
