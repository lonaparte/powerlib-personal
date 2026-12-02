import theorem.GridTiedConverter.GFM.QVDroopFold
import theorem.NormalForm.CoefficientLemmas
import theorem.Dynamics.HopfDichotomy

/-! # Grid-forming converter with Q–V droop: the first Lyapunov coefficient on the Hopf surface

Domain module.

Model boundary.
* The model of `theorem/GridTiedConverter/GFM/QVDroop.lean`, unchanged (state `(δ, Δω, Q_f)`,
  quasi-static line, export-positive powers, `E = E₀ − n_q (Q_f − Q_ref)`), read about a selected
  point on `QVDroop.family`. Excluded as there.
* The Hopf surface of the Routh region of `theorem/GridTiedConverter/GFM/QVDroopStability.lean`:
  an equilibrium with `A > 0`, `C > 0`, `G = 0`, positive `M, D, ω_q`, `Q_δ ≠ 0`, `E* ≠ 0`; then
  `det(sI − J) = (s² + ω²)(s + A/M)` with `ω² = (P_δ + D ω_q K)/M > 0`.
* Level: Kuznetsov's first Lyapunov coefficient `ℓ₁` (`NormalForm.LyapunovCoefficient`) at an
  explicit critical pair, as an exact rational function of the parameters; Lyapunov instability
  and local asymptotic stability (LeanForControl's `Unstable`, `LocalAsymptoticStable`) of the
  operating point from its sign. The bifurcating cycles are in
  `theorem/GridTiedConverter/GFM/QVDroopHopfCycle.lean` (the damping family, the transversality
  coefficient in closed form on the whole Hopf surface and its sign, and the cycles of the
  generic `Dynamics.HopfCycle.exists_hopfCycle` wherever `hopfNum ≠ 0` and `τ ≠ 0`, as private
  evidence); their uniqueness and orbital stability are not proved. The Bautin set `ℓ₁ = 0`
  (second Lyapunov coefficient) is located; on the path of Hopf points
  `QVDroop.Bautin.bpath` its point (a root of an irreducible quartic in `μ = n_q/E*`) is decided,
  unstable with `l₂ > 0`, in `theorem/GridTiedConverter/GFM/QVDroopBautin.lean`.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §3.5 and §5.4 (the
projection formula); Carr, *Applications of Centre Manifold Theory* (1981), §2.4 (both halves of
the reduction principle, `theorem/Dynamics/HopfDichotomy.lean`). The critical pair, the resolvent
vectors `r`, `s`, the three pairing terms and the numerator were derived with exact computer
algebra (rational-function arithmetic over `ℚ(M, D, ω_q, ω, k, c, μ)`, the Hopf relations
`a = M ω² − D ω_q k`, `b = −D (ω² + ω_q² k²)/(ω_q c)` eliminated); every identity is proved here by
`field_simp` and `ring`.

Results.
* In the Jacobian data `a = P_δ`, `b = n_q P_E`, `c = Q_δ`, `k = K`, `μ = n_q/E*` and the frequency
  `ω`, the Hopf surface is `a = M ω² − D ω_q k`, `ω_q b c = −D (ω² + ω_q² k²)` (`hopfA`, `hopfB`,
  `Model.hopf_relations`).
* The critical pair `hopfQ = (ω_q k + iω, iω (ω_q k + iω), ω_q c)`, `hopfP` (the left eigenvector
  `((D + iMω)(ω_q k + iω), M (ω_q k + iω), b)` normalised), with the eigen-relations of the droop
  Jacobian on the Hopf surface (`hopf_right`, `hopf_leftY`, `hopf_dotYQ`, `hopfN0_ne`, `hopf_det`,
  `hopf_det2`, for every datum; also read by
  `theorem/GridTiedConverter/GFM/QVDroopVirtualHopf.lean`).
* **`ℓ₁ = hopfNum/hopfDen`** (`hopf_isCriticalPair_firstLyapunov` for every field with the
  droop Jacobian data and these derivatives; `Model.hopf_data` on the model), with
  `hopfDen = 4 c² ω³ (D + M ω_q k)((D + M ω_q k)² + M² ω²)((D + M ω_q k)² + 4 M² ω²) > 0` and
  `hopfNum` an explicit polynomial of 269 monomials; so `sign ℓ₁ = sign hopfNum`
  (`Model.sign_firstLyapunov_hopf`, every critical pair).

Family and connection conclusions.
No new family: connection conclusions on `QVDroop.family`.
* `mem_den_unstable_of_hopfNum_pos` (`hopfNum > 0`: subcritical, unstable) and
  `mem_den_locallyAsymptoticallyStable_of_hopfNum_neg` (`hopfNum < 0`: supercritical, locally
  asymptotically but not exponentially stable).
* **`mem_den_locallyAsymptoticallyStable_iff_complete`**, **`mem_den_lyapunovStable_iff_complete`**:
  for `M, D, ω_q > 0`, `E* ≠ 0`, off the cusp set (`C = 0 → K ≠ 0 ∧ 𝔉 ≠ 0`), the double-zero set
  (`C = G = 0`) and the Bautin set (Hopf point with `hopfNum = 0`), each holds iff the point is an
  equilibrium with `A, C, G > 0`, or a Hopf point with `hopfNum < 0`.
* Witnesses at no load on a lossy line: `hopfSuper` (`hopfNum < 0`, locally asymptotically
  stable) and `hopfSub` (`hopfNum > 0`, unstable); both signs occur. Hence the Hurwitz
  translations are not exact (`not_exact_locallyAsymptoticallyStable`,
  `not_exact_lyapunovStable`).

Corrections and limits.
* Located, not decided: the Bautin set off the path of `QVDroopBautin` (the second Lyapunov
  coefficient is computed there only along that path:
  `QVDroop.bautinPath_mem_den_unstable_of_bautinQuartic_eq_zero`), the double zero `C = G = 0`
  (Bogdanov–Takens) and the cusp set (`QVDroopFold`).
* Hopf cycles (`QVDroopHopfCycle`): along the damping, `μ = D − D_H`, the transversality
  coefficient is `τ = −T/(A² + M² ω²)`, `T = P_δ + 2 D ω_q K + M ω_q² K²`, negative for `K ≥ 0`
  (in particular in the physical range with `E* > 0`), zero only where `K < 0`; for
  `hopfNum ≠ 0`, `T ≠ 0` nonconstant periodic orbits with `κμ/8 ≤ ‖critπ p z‖² ≤ 8κμ` exist on
  the side `sign μ = sign κ = sign (T · hopfNum)`. Not proved: uniqueness, orbital stability,
  cycles at the Bautin set or where `τ = 0`.
-/

noncomputable section
namespace powerlib.GFM.QVDroop
open Complex Matrix Polynomial
open powerlib.Dynamics (State mk3 mk3_zero mk3_one mk3_two state3_ext)
open powerlib.NormalForm.LyapunovCoefficient
open powerlib.Criteria (droopJacobian)

/-! ## The algebra of the Hopf surface -/

section Core

/-- `a = M ω² − D ω_q k` on the Hopf surface. -/
def hopfA (M D ω w k : ℝ) : ℝ := M * w ^ 2 - D * ω * k

/-- `b = −D (ω² + ω_q² k²)/(ω_q c)` on the Hopf surface. -/
def hopfB (D ω w k c : ℝ) : ℝ := -(D * (w ^ 2 + ω ^ 2 * k ^ 2)) / (ω * c)

/-- The critical right eigenvector `(ω_q k + iω, iω (ω_q k + iω), ω_q c)`. -/
def hopfQ (ω w k c : ℝ) : Fin 3 → ℂ :=
  ![((ω * k : ℝ) : ℂ) + (w : ℂ) * I, ((-w ^ 2 : ℝ) : ℂ) + ((w * ω * k : ℝ) : ℂ) * I,
    ((ω * c : ℝ) : ℂ)]

/-- The unnormalised conjugate left eigenvector `((D + iMω)(ω_q k + iω), M (ω_q k + iω), b)`. -/
def hopfY (M D ω w k c : ℝ) : Fin 3 → ℂ :=
  ![((D * ω * k - M * w ^ 2 : ℝ) : ℂ) + ((D * w + M * ω * k * w : ℝ) : ℂ) * I,
    ((M * ω * k : ℝ) : ℂ) + ((M * w : ℝ) : ℂ) * I, ((hopfB D ω w k c : ℝ) : ℂ)]

/-- The normalisation `n₀ = ⟨ȳ, q⟩ = 2iω (ω_q k + iω)(D + M ω_q k + iMω)`. -/
def hopfN0 (M D ω w k : ℝ) : ℂ :=
  ((-2 * w ^ 2 * (D + 2 * M * k * ω) : ℝ) : ℂ) +
    ((2 * w * (D * k * ω + M * k ^ 2 * ω ^ 2 - M * w ^ 2) : ℝ) : ℂ) * I

/-- The normalised left eigenvector `p = ȳ/n̄₀` (so `⟨p, v⟩ = y · v/n₀`). -/
def hopfP (M D ω w k c : ℝ) : Fin 3 → ℂ :=
  fun j => starRingEnd ℂ (hopfY M D ω w k c j) / starRingEnd ℂ (hopfN0 M D ω w k)

/-- `L = D + M ω_q k` (`= A`, the trace quantity, on the Hopf surface). -/
def hopfL (M D ω k : ℝ) : ℝ := D + M * k * ω

/-- `|D + M ω_q k + iMω|² = L² + M² ω²`. -/
def hopfQ1 (M D ω w k : ℝ) : ℝ := hopfL M D ω k ^ 2 + M ^ 2 * w ^ 2

/-- `|D + M ω_q k + 2iMω|² = L² + 4 M² ω²`. -/
def hopfQ4 (M D ω w k : ℝ) : ℝ := hopfL M D ω k ^ 2 + 4 * M ^ 2 * w ^ 2

/-- First component of `r = A⁻¹ B(q, q̄)`. -/
def hopfR0 (M D ω w k c μ : ℝ) : ℝ :=
  (M * D * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (4:ℕ)
    + M * D * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    + 2 * M * D * ω ^ (2:ℕ) * w ^ (4:ℕ) * k ^ (2:ℕ)
    + M * D * ω ^ (2:ℕ) * w ^ (4:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ) + M * D * w ^ (6:ℕ)
    - 2 * M * ω ^ (3:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    - D ^ (2:ℕ) * ω ^ (5:ℕ) * k ^ (5:ℕ)
    - D ^ (2:ℕ) * ω ^ (5:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - 2 * D ^ (2:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * k ^ (3:ℕ)
    - D ^ (2:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - D ^ (2:ℕ) * ω * w ^ (4:ℕ) * k - D * ω ^ (4:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    - 2 * D * ω ^ (2:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ
    - D * ω ^ (2:ℕ) * w ^ (2:ℕ) * c ^ (2:ℕ) * μ - ω ^ (3:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ)
    - ω ^ (3:ℕ) * k * c ^ (4:ℕ) * μ ^ (2:ℕ) - ω * w ^ (2:ℕ) * k * c ^ (2:ℕ)) /
    (c * w ^ (2:ℕ) * hopfL M D ω k)

/-- Third component of `r = A⁻¹ B(q, q̄)`. -/
def hopfR2 (M D ω w k c μ : ℝ) : ℝ :=
  (-M ^ (2:ℕ) * ω ^ (3:ℕ) * w ^ (4:ℕ) * k ^ (2:ℕ)
    - M ^ (2:ℕ) * ω ^ (3:ℕ) * w ^ (4:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ) - M ^ (2:ℕ) * ω * w ^ (6:ℕ)
    + 2 * M * D * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (3:ℕ)
    + 2 * M * D * ω ^ (4:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ ^ (2:ℕ)
    + 2 * M * D * ω ^ (2:ℕ) * w ^ (4:ℕ) * k - M * ω ^ (3:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ
    + M * ω ^ (3:ℕ) * w ^ (2:ℕ) * c ^ (2:ℕ) * μ - D ^ (2:ℕ) * ω ^ (5:ℕ) * k ^ (4:ℕ)
    - D ^ (2:ℕ) * ω ^ (5:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - D ^ (2:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) - D * ω ^ (4:ℕ) * k * c ^ (2:ℕ) * μ
    - D * ω ^ (2:ℕ) * w ^ (2:ℕ) * c ^ (2:ℕ) * μ - ω ^ (3:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ)
    - ω ^ (3:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ) - ω * w ^ (2:ℕ) * c ^ (2:ℕ)) /
    (w ^ (2:ℕ) * hopfL M D ω k)

/-- Real part of component 0 of `s = (2iω − A)⁻¹ B(q, q)`. -/
def hopfS0re (M D ω w k c μ : ℝ) : ℝ :=
  (M ^ (2:ℕ) * D * ω ^ (5:ℕ) * w ^ (2:ℕ) * k ^ (5:ℕ)
    + M ^ (2:ℕ) * D * ω ^ (5:ℕ) * w ^ (2:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    + 4 * M ^ (2:ℕ) * D * ω ^ (3:ℕ) * w ^ (4:ℕ) * k ^ (3:ℕ)
    + M ^ (2:ℕ) * D * ω ^ (3:ℕ) * w ^ (4:ℕ) * k * c ^ (2:ℕ) * μ ^ (2:ℕ)
    + 3 * M ^ (2:ℕ) * D * ω * w ^ (6:ℕ) * k
    - 2 * M ^ (2:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ
    - 8 * M ^ (2:ℕ) * ω ^ (2:ℕ) * w ^ (4:ℕ) * k * c ^ (2:ℕ) * μ
    - M * D ^ (2:ℕ) * ω ^ (6:ℕ) * k ^ (6:ℕ)
    - M * D ^ (2:ℕ) * ω ^ (6:ℕ) * k ^ (4:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - 3 * M * D ^ (2:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (4:ℕ)
    - 3 * M * D ^ (2:ℕ) * ω ^ (2:ℕ) * w ^ (4:ℕ) * k ^ (2:ℕ)
    + M * D ^ (2:ℕ) * ω ^ (2:ℕ) * w ^ (4:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ) - M * D ^ (2:ℕ) * w ^ (6:ℕ)
    - M * D * ω ^ (5:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ
    - 4 * M * D * ω ^ (3:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    - M * D * ω ^ (3:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ
    - 4 * M * D * ω * w ^ (4:ℕ) * c ^ (2:ℕ) * μ - M * ω ^ (4:ℕ) * k ^ (4:ℕ) * c ^ (2:ℕ)
    - M * ω ^ (4:ℕ) * k ^ (2:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ)
    - 3 * M * ω ^ (2:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ)
    - 4 * M * ω ^ (2:ℕ) * w ^ (2:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ) + 4 * M * w ^ (4:ℕ) * c ^ (2:ℕ)
    - D ^ (3:ℕ) * ω ^ (5:ℕ) * k ^ (5:ℕ)
    - D ^ (3:ℕ) * ω ^ (5:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - D ^ (3:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ ^ (2:ℕ)
    + D ^ (3:ℕ) * ω * w ^ (4:ℕ) * k - D ^ (2:ℕ) * ω ^ (4:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    - 6 * D ^ (2:ℕ) * ω ^ (2:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ
    - D ^ (2:ℕ) * ω ^ (2:ℕ) * w ^ (2:ℕ) * c ^ (2:ℕ) * μ - D * ω ^ (3:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ)
    - D * ω ^ (3:ℕ) * k * c ^ (4:ℕ) * μ ^ (2:ℕ) + 5 * D * ω * w ^ (2:ℕ) * k * c ^ (2:ℕ)) /
    (3 * c * w ^ (2:ℕ) * hopfQ4 M D ω w k)

/-- Imaginary part of component 0 of `s`. -/
def hopfS0im (M D ω w k c μ : ℝ) : ℝ :=
  (-2 * M ^ (2:ℕ) * D * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    + 2 * M ^ (2:ℕ) * D * ω ^ (2:ℕ) * w ^ (4:ℕ) * k ^ (2:ℕ)
    - 2 * M ^ (2:ℕ) * D * ω ^ (2:ℕ) * w ^ (4:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    + 2 * M ^ (2:ℕ) * D * w ^ (6:ℕ)
    - 2 * M ^ (2:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    - 8 * M ^ (2:ℕ) * ω * w ^ (4:ℕ) * c ^ (2:ℕ) * μ
    + 2 * M * D ^ (2:ℕ) * ω ^ (5:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    + 2 * M * D ^ (2:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ ^ (2:ℕ)
    + 2 * M * D * ω ^ (4:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ
    + 2 * M * D * ω ^ (4:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    + 2 * M * D * ω ^ (2:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ
    + 2 * M * D * ω ^ (2:ℕ) * w ^ (2:ℕ) * c ^ (2:ℕ) * μ
    - 2 * M * ω ^ (3:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) - 8 * M * ω * w ^ (2:ℕ) * k * c ^ (2:ℕ)
    - 2 * D ^ (3:ℕ) * ω ^ (4:ℕ) * k ^ (4:ℕ) - 2 * D ^ (3:ℕ) * ω ^ (2:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ)
    + 2 * D ^ (2:ℕ) * ω ^ (3:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    - 4 * D ^ (2:ℕ) * ω * w ^ (2:ℕ) * c ^ (2:ℕ) * μ - 4 * D * ω ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ)
    - 2 * D * ω ^ (2:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ) + 2 * D * w ^ (2:ℕ) * c ^ (2:ℕ)) /
    (3 * c * w * hopfQ4 M D ω w k)

/-- Real part of component 1 of `s = (2iω − A)⁻¹ B(q, q)`. -/
def hopfS1re (M D ω w k c μ : ℝ) : ℝ :=
  (4 * M ^ (2:ℕ) * D * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - 4 * M ^ (2:ℕ) * D * ω ^ (2:ℕ) * w ^ (4:ℕ) * k ^ (2:ℕ)
    + 4 * M ^ (2:ℕ) * D * ω ^ (2:ℕ) * w ^ (4:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - 4 * M ^ (2:ℕ) * D * w ^ (6:ℕ)
    + 4 * M ^ (2:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    + 16 * M ^ (2:ℕ) * ω * w ^ (4:ℕ) * c ^ (2:ℕ) * μ
    - 4 * M * D ^ (2:ℕ) * ω ^ (5:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - 4 * M * D ^ (2:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - 4 * M * D * ω ^ (4:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ
    - 4 * M * D * ω ^ (4:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    - 4 * M * D * ω ^ (2:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ
    - 4 * M * D * ω ^ (2:ℕ) * w ^ (2:ℕ) * c ^ (2:ℕ) * μ
    + 4 * M * ω ^ (3:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) + 16 * M * ω * w ^ (2:ℕ) * k * c ^ (2:ℕ)
    + 4 * D ^ (3:ℕ) * ω ^ (4:ℕ) * k ^ (4:ℕ) + 4 * D ^ (3:ℕ) * ω ^ (2:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ)
    - 4 * D ^ (2:ℕ) * ω ^ (3:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    + 8 * D ^ (2:ℕ) * ω * w ^ (2:ℕ) * c ^ (2:ℕ) * μ + 8 * D * ω ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ)
    + 4 * D * ω ^ (2:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ) - 4 * D * w ^ (2:ℕ) * c ^ (2:ℕ)) /
    (3 * c * hopfQ4 M D ω w k)

/-- Imaginary part of component 1 of `s`. -/
def hopfS1im (M D ω w k c μ : ℝ) : ℝ :=
  (2 * M ^ (2:ℕ) * D * ω ^ (5:ℕ) * w ^ (2:ℕ) * k ^ (5:ℕ)
    + 2 * M ^ (2:ℕ) * D * ω ^ (5:ℕ) * w ^ (2:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    + 8 * M ^ (2:ℕ) * D * ω ^ (3:ℕ) * w ^ (4:ℕ) * k ^ (3:ℕ)
    + 2 * M ^ (2:ℕ) * D * ω ^ (3:ℕ) * w ^ (4:ℕ) * k * c ^ (2:ℕ) * μ ^ (2:ℕ)
    + 6 * M ^ (2:ℕ) * D * ω * w ^ (6:ℕ) * k
    - 4 * M ^ (2:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ
    - 16 * M ^ (2:ℕ) * ω ^ (2:ℕ) * w ^ (4:ℕ) * k * c ^ (2:ℕ) * μ
    - 2 * M * D ^ (2:ℕ) * ω ^ (6:ℕ) * k ^ (6:ℕ)
    - 2 * M * D ^ (2:ℕ) * ω ^ (6:ℕ) * k ^ (4:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - 6 * M * D ^ (2:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (4:ℕ)
    - 6 * M * D ^ (2:ℕ) * ω ^ (2:ℕ) * w ^ (4:ℕ) * k ^ (2:ℕ)
    + 2 * M * D ^ (2:ℕ) * ω ^ (2:ℕ) * w ^ (4:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - 2 * M * D ^ (2:ℕ) * w ^ (6:ℕ) - 2 * M * D * ω ^ (5:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ
    - 8 * M * D * ω ^ (3:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    - 2 * M * D * ω ^ (3:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ
    - 8 * M * D * ω * w ^ (4:ℕ) * c ^ (2:ℕ) * μ - 2 * M * ω ^ (4:ℕ) * k ^ (4:ℕ) * c ^ (2:ℕ)
    - 2 * M * ω ^ (4:ℕ) * k ^ (2:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ)
    - 6 * M * ω ^ (2:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ)
    - 8 * M * ω ^ (2:ℕ) * w ^ (2:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ) + 8 * M * w ^ (4:ℕ) * c ^ (2:ℕ)
    - 2 * D ^ (3:ℕ) * ω ^ (5:ℕ) * k ^ (5:ℕ)
    - 2 * D ^ (3:ℕ) * ω ^ (5:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - 2 * D ^ (3:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ ^ (2:ℕ)
    + 2 * D ^ (3:ℕ) * ω * w ^ (4:ℕ) * k - 2 * D ^ (2:ℕ) * ω ^ (4:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    - 12 * D ^ (2:ℕ) * ω ^ (2:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ
    - 2 * D ^ (2:ℕ) * ω ^ (2:ℕ) * w ^ (2:ℕ) * c ^ (2:ℕ) * μ
    - 2 * D * ω ^ (3:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) - 2 * D * ω ^ (3:ℕ) * k * c ^ (4:ℕ) * μ ^ (2:ℕ)
    + 10 * D * ω * w ^ (2:ℕ) * k * c ^ (2:ℕ)) /
    (3 * c * w * hopfQ4 M D ω w k)

/-- Real part of component 2 of `s = (2iω − A)⁻¹ B(q, q)`. -/
def hopfS2re (M D ω w k c μ : ℝ) : ℝ :=
  (3 * M ^ (3:ℕ) * ω ^ (4:ℕ) * w ^ (4:ℕ) * k ^ (3:ℕ)
    + 3 * M ^ (3:ℕ) * ω ^ (4:ℕ) * w ^ (4:ℕ) * k * c ^ (2:ℕ) * μ ^ (2:ℕ)
    + 9 * M ^ (3:ℕ) * ω ^ (2:ℕ) * w ^ (6:ℕ) * k
    - 2 * M ^ (2:ℕ) * D * ω ^ (5:ℕ) * w ^ (2:ℕ) * k ^ (4:ℕ)
    - 2 * M ^ (2:ℕ) * D * ω ^ (5:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - 3 * M ^ (2:ℕ) * D * ω ^ (3:ℕ) * w ^ (4:ℕ) * k ^ (2:ℕ)
    - M ^ (2:ℕ) * D * ω ^ (3:ℕ) * w ^ (4:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    + M ^ (2:ℕ) * D * ω * w ^ (6:ℕ)
    - 5 * M ^ (2:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    - 3 * M ^ (2:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ
    - 16 * M ^ (2:ℕ) * ω ^ (2:ℕ) * w ^ (4:ℕ) * c ^ (2:ℕ) * μ
    - M * D ^ (2:ℕ) * ω ^ (6:ℕ) * k ^ (5:ℕ)
    - M * D ^ (2:ℕ) * ω ^ (6:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - 5 * M * D ^ (2:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (3:ℕ)
    + 2 * M * D ^ (2:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ ^ (2:ℕ)
    + 2 * M * D ^ (2:ℕ) * ω ^ (2:ℕ) * w ^ (4:ℕ) * k
    - M * D * ω ^ (5:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    - 6 * M * D * ω ^ (3:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ
    + M * D * ω ^ (3:ℕ) * w ^ (2:ℕ) * c ^ (2:ℕ) * μ - M * ω ^ (4:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ)
    - M * ω ^ (4:ℕ) * k * c ^ (4:ℕ) * μ ^ (2:ℕ) - 3 * M * ω ^ (2:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ)
    - D ^ (3:ℕ) * ω ^ (5:ℕ) * k ^ (4:ℕ)
    - D ^ (3:ℕ) * ω ^ (5:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - 3 * D ^ (3:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ)
    - D ^ (2:ℕ) * ω ^ (4:ℕ) * k * c ^ (2:ℕ) * μ
    - 5 * D ^ (2:ℕ) * ω ^ (2:ℕ) * w ^ (2:ℕ) * c ^ (2:ℕ) * μ
    - D * ω ^ (3:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) - D * ω ^ (3:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ)
    + D * ω * w ^ (2:ℕ) * c ^ (2:ℕ)) /
    (3 * w ^ (2:ℕ) * hopfQ4 M D ω w k)

/-- Imaginary part of component 2 of `s`. -/
def hopfS2im (M D ω w k c μ : ℝ) : ℝ :=
  (-6 * M ^ (3:ℕ) * ω ^ (3:ℕ) * w ^ (4:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ) + 6 * M ^ (3:ℕ) * ω * w ^ (6:ℕ)
    - 2 * M ^ (2:ℕ) * D * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (3:ℕ)
    + 2 * M ^ (2:ℕ) * D * ω ^ (4:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - 4 * M ^ (2:ℕ) * D * ω ^ (2:ℕ) * w ^ (4:ℕ) * k
    + 2 * M ^ (2:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ
    + 6 * M ^ (2:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * c ^ (2:ℕ) * μ
    + 2 * M * D ^ (2:ℕ) * ω ^ (5:ℕ) * k ^ (4:ℕ)
    + 4 * M * D ^ (2:ℕ) * ω ^ (5:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - 2 * M * D ^ (2:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * k ^ (2:ℕ)
    - 2 * M * D ^ (2:ℕ) * ω ^ (3:ℕ) * w ^ (2:ℕ) * c ^ (2:ℕ) * μ ^ (2:ℕ)
    + 2 * M * D ^ (2:ℕ) * ω * w ^ (4:ℕ) + 2 * M * D * ω ^ (4:ℕ) * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    + 4 * M * D * ω ^ (4:ℕ) * k * c ^ (2:ℕ) * μ
    + 2 * M * D * ω ^ (2:ℕ) * w ^ (2:ℕ) * c ^ (2:ℕ) * μ
    + 2 * M * ω ^ (3:ℕ) * c ^ (4:ℕ) * μ ^ (2:ℕ) - 2 * M * ω * w ^ (2:ℕ) * c ^ (2:ℕ)
    + 2 * D ^ (3:ℕ) * ω ^ (4:ℕ) * k * c ^ (2:ℕ) * μ ^ (2:ℕ)
    - 2 * D ^ (3:ℕ) * ω ^ (2:ℕ) * w ^ (2:ℕ) * k + 2 * D ^ (2:ℕ) * ω ^ (3:ℕ) * k * c ^ (2:ℕ) * μ
    + 2 * D ^ (2:ℕ) * ω ^ (3:ℕ) * c ^ (2:ℕ) * μ - 2 * D * ω ^ (2:ℕ) * k * c ^ (2:ℕ)) /
    (3 * w * hopfQ4 M D ω w k)

/-- Real part of `⟨ȳ, C(q, q, q̄)⟩`. -/
def hopfZ1re (M D ω w k c μ : ℝ) : ℝ :=
    3 * M * D * ω ^ (5:ℕ) * w ^ (2:ℕ) * k ^ (4:ℕ) * μ
    + 4 * M * D * ω ^ (3:ℕ) * w ^ (4:ℕ) * k ^ (2:ℕ) * μ + M * D * ω * w ^ (6:ℕ) * μ
    + M * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (4:ℕ) - M * w ^ (6:ℕ)
    - 3 * D ^ (2:ℕ) * ω ^ (6:ℕ) * k ^ (5:ℕ) * μ
    - 4 * D ^ (2:ℕ) * ω ^ (4:ℕ) * w ^ (2:ℕ) * k ^ (3:ℕ) * μ
    - D ^ (2:ℕ) * ω ^ (2:ℕ) * w ^ (4:ℕ) * k * μ + 2 * D * ω ^ (3:ℕ) * w ^ (2:ℕ) * k ^ (3:ℕ)
    + 2 * D * ω * w ^ (4:ℕ) * k - 3 * ω ^ (4:ℕ) * k ^ (3:ℕ) * c ^ (2:ℕ) * μ
    + ω ^ (2:ℕ) * w ^ (2:ℕ) * k * c ^ (2:ℕ) * μ

/-- Imaginary part of `⟨ȳ, C(q, q, q̄)⟩`. -/
def hopfZ1im (M D ω w k c μ : ℝ) : ℝ :=
    2 * M * D * ω ^ (4:ℕ) * w ^ (3:ℕ) * k ^ (3:ℕ) * μ + 2 * M * D * ω ^ (2:ℕ) * w ^ (5:ℕ) * k * μ
    + 2 * M * ω ^ (3:ℕ) * w ^ (3:ℕ) * k ^ (3:ℕ) + 2 * M * ω * w ^ (5:ℕ) * k
    - 2 * D ^ (2:ℕ) * ω ^ (5:ℕ) * w * k ^ (4:ℕ) * μ
    - 2 * D ^ (2:ℕ) * ω ^ (3:ℕ) * w ^ (3:ℕ) * k ^ (2:ℕ) * μ - D * ω ^ (4:ℕ) * w * k ^ (4:ℕ)
    + D * w ^ (5:ℕ) - 5 * ω ^ (3:ℕ) * w * k ^ (2:ℕ) * c ^ (2:ℕ) * μ
    - ω * w ^ (3:ℕ) * c ^ (2:ℕ) * μ


end Core
end powerlib.GFM.QVDroop
