import theorem.Periodic.NeimarkSackerCyclesReturnMap
import theorem.Periodic.NeimarkSackerRateReduction
import theorem.Periodic.ReturnRate
import theorem.Dynamics.GlobalSolution

/-! # The rate and the escape time at the cycles of `nsField`

`theorem/Periodic/NeimarkSackerCyclesReturnMap.lean` (`nsField_poincareMap`) gives the smooth
Poincaré map `Π` of the flow `nsField ω c p` (cut off outside the ball of radius `6`) at the cycle
point `p₀ = (1, 0, 0, 0)` on the section `{ξ₁ = 0}`, with its jet and the expansion
`Z₂(Π ξ) = μ (w + 2πc |w|^{2p} w) + O(|w|^{2p+3})`, `μ = e^{2πiω}`.
`theorem/Periodic/NeimarkSackerRateReduction.lean` (`ns_rate_of_jet`, `ns_escape_of_jet`) proves
the algebraic rate and the escape time at the Poincaré map of a periodic orbit under explicit
hypotheses (splitting, deflation, candidate surface, planar expansion), for every normal form of
the planar expansion supplied by the caller. This module discharges them for every `p ≥ 1`
(`ns_rate_of_jet`, `c < 0`; for the escape, `c > 0`, the invariant plane is itself an admissible
surface, and the planar escape bounds `Map.NeimarkSackerEscape.escape_bounds` apply to the
planar return map directly):

* **The Jacobian** (`nsSectionMatrix_eq`): the monodromy of the cut-off field along the cycle is
  that of `nsField` (`LocalField.fderiv_localField_eq` on the cycle, `monodromy_nsField`), and
  the section matrix is `diag(e^{−4π}, 0) ⊕ R(2πω)`; the splitting is the `z₂`-plane
  (`nsV`, `nsW`), the deflated matrix `diag(e^{−4π}, 0, 0, 0)` is Schur stable.
* **The candidate is the invariant plane** `z₁ = (1, 0)`: a solution from `p₀ + V x` is
  `(unitCycle t, z₂(t))` (`isIntegralCurveOn_join`), so `Π(p₀ + V x) = p₀ + V(W(Π(p₀ + V x)))`;
  the jet of order `N = 2p + 1` of `Π` agrees with `Π` up to `O(‖x‖^{N+1})` on the plane, so the
  candidate `φ = 0` has the defect `O(‖x‖^{N+1})` and the planar expansion is
  `μ z (1 + 2πc |z|^{2p})` up to `O(|z|^{N+1})` — no closed form of `PoincareMapJet.poincareJet`
  is needed.
* **The normal form is the expansion itself**: `μ z (1 + 2πc |z|^{2p}) = nfPoly a N` with
  `a₀ = μ`, `a_p = 2πc μ`, `aₖ = 0` otherwise (`nsCoeffs`, `ev_nsCoeffs`), so `U = z` is a normal
  form, supplied to `ns_rate_of_jet`; its radial coefficients are `ρ₁ = … = ρ_{p−1} = 0`,
  `ρ_p = 2 Re(μ̄ a_p) = 4πc` (`radialCoeff_nsCoeffs`); for `p = 1`, `ℓ₁ = ρ₁/2 = 2πc`.
* **The verdicts** (`nsField_rate`): under `μᵐ ≠ 1` (`1 ≤ m ≤ 2p + 2`), for `c < 0` the returns
  obey `k ‖W(Πᵏ ξ − p₀)‖^{2p} → 1/(4πp|c|)` on a surface through `p₀` and every return sequence
  near `p₀` either converges geometrically or has this rate; for `c > 0` the transverse
  coordinate of the returns from the invariant plane leaves every small disc, with the exit time
  `T ≈ 1/(4πpc |w₀|^{2p})`.
* **The plane and continuous time** (`nsField_rate`, last conjunct, `c < 0`): the planar return
  map `w ↦ W(Π(p₀ + V w) − p₀)` has the normal form `U = z` directly, so the returns from the
  invariant plane itself have the rate; the return time is `2π` there
  (`nsField_poincareMap`), so the returns are the flow at `2πk`, and the full deviation
  `‖Πᵏ − p₀‖ ≍ ‖W(Πᵏ − p₀)‖` goes through `ReturnRate.rate_between_returns` (`plane_flow`):
  `s ‖X(s) − x_*(s − 2πk)‖^{2p} ≍ 1` between the returns.
* **Continuous time off the plane** (`nsField_rate`, `c < 0`, general clause): near `p₀` the
  return time is `|τ − 2π| < π` and `Π` maps into the section, where `τ = 2π`
  (`nsField_poincareMap`); the returns of `p₀ + e` stay in a small ball (Lyapunov stability, from
  `ns_rate_of_jet`), so `Πᵏ⁺¹(p₀ + e) = X(τ(p₀ + e) + 2πk)` (`iterate_eq_flow`); they approach
  the surface geometrically, so the full deviation is comparable to the transverse coordinate
  once the algebraic part dominates (`rate_full_of_surface`), and `ReturnRate` gives the
  continuous-time rate (`flow_rate_of_returns`) — for every start `p₀ + e` with the rate, in
  particular for the starts `p₀ + V x + y x` on the surface; the starts of the geometric branch
  converge to the re-phased cycle exponentially in continuous time
  (`ReturnRate.geom_between_returns`), so both branches of the dichotomy hold in continuous time.
* **The cut-off radius** (`nsField_poincareMap_cutoff`, `nsField_rate`): a solution of `nsField`
  from `‖z₁‖ ≤ 2` (sup norm), `|z₂|² < 1` stays in the ball of radius `2` (the square
  `‖z₁‖ ≤ 2` is invariant, `|z₂|² < 1`), where every cut-off of radius `R ≥ 2` is the identity;
  so the Poincaré map of every such cut-off field, with any Lipschitz constant and return time
  `τ`, is `ξ ↦ x(τ ξ)` there, `x` the solution of `nsField` itself: near `p₀` (radius `r ≤ 1/2`)
  the map `Π` of `nsField_rate` is the one of every radius `R ≥ 2`, and with
  `τ(ξ) = 2π − arg Z₁(ξ)` its germ at `p₀` is that of the flow of `nsField`; the radius `6` of
  `nsField_poincareMap` is a choice that no conclusion depends on.
* **The first flight time** (`nsField_rate`, section conjunct): `τ(ξ) = 2π − arg Z₁(ξ)` near
  `p₀`, so `τ(p₀ + e) = 2π + O(‖e‖)`, `|τ(p₀ + e) − 2π| ≤ π ‖e‖`
  (`nsField_poincareMap`).
* **The exact limit in continuous time** (`nsField_transverse_flow`): every cut-off solution
  from `‖z₁‖ ≤ 6` (sup norm; for instance `|z₁|² ≤ 36`), `0 < ‖W X(0)‖ < 1` solves `nsField` on
  `[0, ∞)`, and
  `d/dt ‖W X‖^{−2p} = −2pc + 2pc ‖W X‖²`: for `c < 0`, `t ‖W X(t)‖^{2p} → 1/(2p|c|)` exactly
  (with `t = 2πk` this is the rate `k ‖w_k‖^{2p} → 1/(4πp|c|)` of the returns); for `c > 0`,
  from every start (not only on the surface), the first exit time
  `t* = inf {t ≥ 0 | ‖W X(t)‖ = ρ}` exists (`‖W X(t*)‖ = ρ`, `‖W X‖ < ρ` on `[0, t*)`) and lies in
  `[(‖W X(0)‖^{−2p} − ρ^{−2p})/(2pc), (‖W X(0)‖^{−2p} − ρ^{−2p})/(2pc(1 − ρ²))]`; for every `c`
  the unit circle `‖W X‖ = 1` is not crossed (`0 < ‖W X(t)‖ < 1`, Grönwall on `1 − ‖W X‖²`,
  `NeimarkSackerCyclesReturn.sqr_lt_one`), so for `c > 0` `‖W X‖` does not decrease and the
  solution does not re-enter the disc after `t*`.
* **The deviation on the invariant plane** (`nsField_plane_deviation`): from `z₁(0) = (1, 0)`
  (`arg Z₁(0) = 0`) the deviation `X(t) − x_*(t − 2πk) = X(t) − nsCycle(t)` is `(0, 0, z₂(t))`,
  its sup norm is the orbital distance and its Euclidean norm is `|z₂(t)|`; so (`c < 0`) the
  asymptotics of `nsField_euclid_deviation` (`ψ = 0`) are those of this deviation: the
  Euclidean norm has the exact limit `t ‖·‖^{2p} → 1/(2p|c|)`, the sup norm (`ω ≠ 0`) has none,
  with `liminf` and `limsup` of `t ‖·‖_∞^{2p}` equal to `1/(2p|c| 2^p)` and `1/(2p|c|)`.
* **The full deviation in the Euclidean norm** (`nsField_euclid_deviation`, `c < 0`): from every
  start with `z₁(0) ≠ 0`, `0 < ‖W X(0)‖ < 1`, the radial law of `z₁` is logistic,
  `|z₁(t)|^{−2} − 1 = (|z₁(0)|^{−2} − 1) e^{−2t}`, `z₁(t) = |z₁(t)| e^{i(t + ψ)}` (`ψ = arg Z₁(0)`),
  `|z₁(t) − e^{i(t + ψ)}|² ≤ (|z₁(0)|^{−2} − 1)² max(1, |z₁(0)|²)² e^{−4t}`, and
  `t ‖X(t) − nsCycle(t + ψ)‖₂^{2p} → 1/(2p|c|)` in the Euclidean norm `‖·‖₂` of `ℝ⁴`
  (`EuclideanSpace.equiv`); for the cut-off solutions on `ℝ` of `nsField_transverse_flow`
  (`‖z₁(0)‖ ≤ 6`) the same limit, and the `limsup`/`liminf` below, are conjuncts of that
  theorem. In the sup norm (`ω ≠ 0`) there is no limit, also off the
  plane: `limsup t ‖X(t) − nsCycle(t + ψ)‖^{2p} = 1/(2p|c|)`, `liminf = 1/(2p|c|)/2^p`; the
  orbital distance `infDist(X(t), range nsCycle)`, which off the plane differs from that sup norm,
  has the same `limsup` and `liminf` (it lies between `‖z₂‖_∞` and the sup norm of the
  deviation).
* **The escape in continuous time** (`nsField_rate`, `c > 0`): the plane `p₀ + V x` is an
  admissible surface (`y = 0`: invariant, `W ∘ y = 0`, `y = O(‖x‖^{2p+1})`), and on it the
  return time is `2π` (`nsField_poincareMap`); the planar return map has the normal form `U = z`
  with `ρ_p = 4πc > 0`, so its orbit leaves every small punctured disc
  (`Map.NeimarkSackerEscape.escape_bounds`), and so do the returns, which up to the exit stay on
  the plane and are the flow at `2πi`; the first exit time `t*` of `‖W X‖` from the disc of
  radius `s` (`nsField_transverse_flow`) has
  `(‖x‖^{−2p} − s^{−2p})/(2pc) ≤ t* ≤ (‖x‖^{−2p} − s^{−2p})/(2pc(1 − s²))`, with no `ε`, and the
  exit read at the returns lags it by less than `2π` for every exit index `T`, also `T = 1`:
  `t* ≤ 2πT < t* + 2π`, i.e. `T = ⌈t*/(2π)⌉` (`plane_escape`, `exit_of_returns` with `y = 0`,
  `τ₀ = 2π`: the previous return is still in the disc, and `‖W X‖` does not decrease for
  `c > 0`); read at the exit index, the bounds of `t*` are discrete escape-time bounds without
  `ε`: `‖x‖^{−2p} − s^{−2p} ≤ 4πpc T` and `4πpc (1 − s²)(T − 1) < ‖x‖^{−2p} − s^{−2p}`; they
  do not depend on a solution, being read off the solution on `ℝ` from `p₀ + V x`
  (`Dynamics.exists_global_solution`: the cut-off field is globally Lipschitz), and they imply
  the `ε` bounds of `escape_bounds`, `‖x‖^{−2p} − (4/s²)^p ≤ (1 + ε) 4πpc T` and
  `(1 − ε) 4πpc (T − 1) ≤ ‖x‖^{−2p}`, for every `ε ≥ s²` (`eps_of_exact`; `(4/s²)^p ≥ s^{−2p}`),
  so these are derived, not proved separately, and the radius `r₀` does not depend on `ε`;
  between the returns before the exit, `‖X(u) − x_*(u)‖` (`x_* = nsCycle`, `2π`-periodic, so on
  the plane the re-phased cycle `x_*(u − 2πi)` is the cycle itself) is comparable (one factor
  `G = e^{3πK}(‖V‖ + 1)(‖W‖ + 1)`) to the transverse coordinate `‖W(Πⁱ ξ − p₀)‖ < s` of the last
  return, on `[2πi, 2π(i + 1)]`, `i < T` (`flight_bounds`). For
  a start `ξ = p₀ + V x + y x` off the plane (`W ∘ y = 0`), `τ(ξ) = 2π − arg Z₁(ξ)`, the exit
  read at `t_e = τ(ξ) + 2π(T − 1)` lags `t*` by less than `max(2π, τ(ξ))`, and for `T = 1` by
  at least `τ(ξ) − (‖x‖^{−2p} − s^{−2p})/(2pc(1 − s²))` (`exit_of_returns`), so `2π` would fail
  at a `T = 1` start with `−arg Z₁(ξ)` above the upper bound of `t*`; on the plane `τ(ξ) = 2π`.

Scope.
* The discrete rate is that of the returns to the section, in the transverse coordinate
  `W = (ξ₂, ξ₃)`; the surface `y` of the general `c < 0` clause is the one built by
  `NeimarkSackerJetCandidate` (`y = O(‖x‖^{2p+1})`), which that clause needs for the starts off
  the surface; the `c > 0` clause concerns starts on a surface only, and is stated on the
  invariant plane (`y = 0`), where `τ = 2π`, so the lag of the exit read at the returns is
  decided (`< 2π` for every exit index); this is no restriction: for `c > 0` every surface
  through the small full backward orbits, the one of `ns_escape_of_jet` included, is the plane
  near `p₀`, `‖x‖ < min r ρ` (`plane_backward`); `ns_escape_of_jet` itself is instantiated for
  `nsField` in `nsField_escape_surface`, with the hypotheses `nsField_rate` builds for
  `ns_rate_of_jet` (`nsField_setup`), and its surface is shown there to be `0` near `0`. For
  `c < 0` no such selection exists: the surface of the general clause is one of many
  (`nsField_centre_graphs`, every `p ≥ 1`, the invariant graphs `y_κ`; only `p₀` ends small
  backward orbit segments of every length). The
  invariant plane is also treated for `c < 0` in the last clause. For the full deviation in the sup
  norm `ReturnRate` gives two-sided bounds only (the factors `e^{±2pK·2π}` are lost); the exact
  limits are those of the transverse coordinate, `t ‖W X(t)‖^{2p} → 1/(2p|c|)`
  (`nsField_transverse_flow`), and of the full deviation from the re-phased cycle in the
  Euclidean norm of `ℝ⁴`, with the same constant (`nsField_euclid_deviation`, every start with
  `z₁(0) ≠ 0`).
  The limit of `s ‖X(s) − x_*(s − t_k)‖^{2p}` in the sup norm of `ℝ⁴` does not exist in general:
  on the plane `X(s) − x_*(s − 2πk) = (0, 0, z₂(s))` and `z₂` turns with the speed `ω ≠ 0`, so
  `‖z₂‖_∞ = |z₂| max(|cos φ|, |sin φ|)` oscillates between `|z₂|/√2` and `|z₂|`
  (`nsField_plane_deviation` with `nsField_euclid_deviation`, for every start on the plane); off
  the plane the `z₁`-part decays
  like `e^{−2t}`, and for every start with `z₁(0) ≠ 0` the `limsup` and `liminf` of
  `t ‖X(t) − nsCycle(t + arg Z₁(0))‖^{2p}` are `1/(2p|c|)` and `1/(2p|c|)/2^p`
  (`nsField_euclid_deviation`), and so are those of the orbital distance
  `t infDist(X(t), range nsCycle)^{2p}` (it is squeezed between `t ‖z₂‖_∞^{2p}` and the sup norm
  of the deviation); in the Euclidean norm the limit exists.
  Off the plane the first flight time is `τ(p₀ + e) = 2π − arg(1 + e₀ + i e₁)`.
* The invariance of the first nonvanishing radial coefficient across normal forms
  (`Map.NeimarkSackerEscape.radialCoeff_unique`) is not used: the theorems of
  `NeimarkSackerRateReduction` take the normal form from the caller, here `U = z`.
* Generic mathematics; no model family.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §4.7, §5.4; the open item
of `theorem/Periodic/NeimarkSackerCyclesReturnMap.lean` (Scope: "the verdict and rate theorems
(`NeimarkSackerRateReduction.ns_rate_of_jet`) are not instantiated for it"); wave-14 briefs H5c,
item 1 (`p = 1`), and H5d, items 1 (`p ≥ 2`) and 2 (continuous time); H5e, items 1 (continuous
time off the plane) and 2; H5f, items 1 (the geometric branch in continuous time) and 2 (the
escape between the returns, general starts) and 3 (the exact limit, the first flight time);
H5g, items 2 (the first exit time `t*` as an infimum) and 3 (the sup-norm counterexample, the
exact limit in the Euclidean norm); H5h, item 1 (the Euclidean limit for every `z₁(0) ≠ 0`, for
cut-off solutions on `ℝ`, in the `EuclideanSpace` norm) and 2 (the first exit time of the
surface starts in continuous time, `t* ≤ t_e < t* + 3π`) and 3 (the sup-norm `liminf`/`limsup`
off the plane) and 4 (the plane clause of `nsField_rate` in continuous time moved to
`plane_flow`, so `nsField_rate` builds within the default heartbeat limit); H5i, item 1 (the
invariance of `‖W X‖ < 1`, so the monotonicity for `c > 0` needs no hypothesis) and 2 (the
`limsup`/`liminf` of the orbital distance off the plane) and 3 (the sup-norm and orbital-distance
`limsup`/`liminf` for the cut-off solutions on `ℝ`, from `|z₁(0)|² ≤ 36` instead of `≤ 5`) and 4
(`t_e < t* + 2π` for `T ≥ 2`); H5j, item 1 (the cut-off solutions from every start in the ball,
`‖z₁(0)‖ ≤ 6` in the sup norm, a phase-dependent condition on `|z₁(0)|² ≤ 72`) and 2 (the lag
`t_e < t* + max(2π, τ(ξ))` for every `T`, with its lower bound for `T = 1`) and 3 (`sqr_lt_one`
moved to `NeimarkSackerCyclesReturn`, public) and 4 (`nsField_rate` within half the default
heartbeat limit; `nsField_plane_deviation` reduced to what is specific to the plane, its
asymptotics being those of `nsField_euclid_deviation` with `ψ = 0`, which now also has the
explicit subsequences); H5k, item 1 (`T = 1` starts with a lag above `2π`: not decided on the
existential surface; on the invariant plane the exit index is `⌈t*/(2π)⌉` for every `T`); H5l,
item 1 (the `c > 0` clause stated on the invariant plane, an admissible surface, so the lag is
below `2π` for every `T` on the surface of the clause) and 2 (the discrete escape-time bounds
on the plane without `ε`, from the bounds of `t*` and `T = ⌈t*/(2π)⌉`); H5m, item 1 (those
bounds, `T > 0` and `τ = 2π` stated without a solution `X`, by the two-sided global existence
`Dynamics.exists_global_solution`) and 2 (the flight bounds on the plane against `nsCycle u`
itself, one clause for every return `i < T`) and 3 (the surface of `ns_escape_of_jet` is the
plane near `p₀` for `c > 0`: the plane points near `p₀` end orbit segments of every length in
every ball, and that surface contains such ends); wave-15 brief I3, item 1 (`ns_escape_of_jet`
instantiated for `nsField`, `nsField_escape_surface`, from the hypotheses shared with
`nsField_rate`, `nsField_setup`) and 2 (`c < 0`: the surface of the `c < 0` clause is not
unique and the small-backward-orbit property does not select it, `nsField_centre_graphs`, for
`p = 1`) and 3 (the cut-off radius: every `R ≥ 2` gives the same germ,
`nsField_poincareMap_cutoff`; the radius `min r ρ` on which a surface through the small full
backward orbits is the plane, by intermediate values instead of the inverse function theorem)
and 4 (the `ε` escape bounds on the plane derived from the exact ones for `ε ≥ s²`,
`eps_of_exact`, with a radius `r₀` independent of `ε`); wave-15 brief I2b, item 3
(`nsField_centre_graphs` for every `p ≥ 1`, with the time function `L` of
`ṡ = 2c s^{p+1} (1 − s)`, `centre_partial`, and the explicit rate radius
`min (1/2) (r/(2 + 2(pc)²))`, `plane_rate`).

Results.
* `nsV`, `nsW`, `nsSectionMatrix`, `nsDeflated`, `nsCoeffs`.
* `nsV_apply`, `cplx_nsW`, `exp_two_pi_mul_I`, `nsSectionMatrix_nsV`, `nsW_nsSectionMatrix`,
  `nsW_nsV`, `nsDeflated_mulVec`, `schurStable_nsDeflated`, `nsCoeffs_zero`, `ev_nsCoeffs`,
  `radPoly_two_terms`, `radialCoeff_nsCoeffs`, `iterate_eq_flow`, `rate_full_of_surface`,
  `flow_rate_of_returns`, `small_of_isBigO`, `flight_bounds`, `planar_polar`,
  `exit_of_returns`, `exists_angle_seq`, `limsup_liminf_of_envelope`, `plane_flow`,
  `plane_escape`, `eps_of_exact`, `plane_backward`, `nsField_setup`, `sq_norm_nsW`,
  `centre_u`, `nsCentreL_le`, `nsCentrePhi_le`, `nsCentrePhi_nonneg`, `centre_L`,
  `centre_partial`, `nsCentre_zero`, `centre_point`, `sqr_pr2_centre`, `norm_nsCentre_le`,
  `centre_step`, `nsW_section_eq`, `centre_orbit`, `backward_step`, `centre_backward`,
  `plane_rate` (private).
* `nsCentreL`, `nsCentrePhi`, `nsCentre` — the time function
  `L(s) = (∑_{j=1}^{p} s^{−j}/j + log((1 − s)/s))/c` of `|z₂|²`, `Φ = e^L` (`Φ(0) = 0`), and
  the centre graphs
  `y_κ x = ((1 + κ Φ(‖x‖²))^{−1/2} − 1, 0, 0, 0)`.
* **`nsField_poincareMap_cutoff`** — the Poincaré map of `nsField` cut off at any radius `R ≥ 2`,
  with any Lipschitz constant, is read on `nsField` itself from `‖z₁‖ ≤ 2`, `|z₂|² < 1`.
* **`nsSectionMatrix_eq`** — the Jacobian of the Poincaré map of the cut-off field.
* **`nsField_transverse_flow`** — the transverse coordinate in continuous time: the exact limit
  (`c < 0`, also for the full deviation in the Euclidean norm; `limsup`/`liminf` in the sup norm
  and of the orbital distance) and the first exit time `t*` from
  every start, with two-sided bounds; `0 < ‖W X‖ < 1` for all times and the monotonicity of
  `‖W X‖` (`c > 0`).
* **`nsField_plane_deviation`** — on the invariant plane the deviation from `nsCycle t` is
  transverse, its sup norm is the orbital distance and its Euclidean norm is `‖W X‖`; with
  `nsField_euclid_deviation` (`ψ = 0`) this gives its exact limit in the Euclidean norm and its
  non-existence in the sup norm (`liminf`/`limsup` ratio `2^{−p}`).
* **`nsField_euclid_deviation`** — from every start with `z₁(0) ≠ 0` (`c < 0`), the logistic law
  of `|z₁|²` and the exact limit `t ‖X(t) − nsCycle(t + arg Z₁(0))‖₂^{2p} → 1/(2p|c|)` in the
  Euclidean norm; in the sup norm (`ω ≠ 0`) the `limsup` `1/(2p|c|)`, the `liminf`
  `1/(2p|c|)/2^p`, and no limit, for the deviation and for the orbital distance, both values
  attained along explicit times.
* **`nsField_rate`** — the rate (`c < 0`) and the escape time (`c > 0`) of the returns; the rate
  between the returns, in continuous time, from every start near `p₀` with the rate and on the
  invariant plane (`c < 0`); exponential convergence in continuous time from every start whose
  returns converge geometrically (`c < 0`); the exact discrete escape-time bounds (no `ε`, no
  solution `X`) and the escape time in continuous time, the first exit time `t*` against the
  exit read at the returns (the exit index `⌈t*/(2π)⌉`), and the deviation from the cycle
  between the returns before the exit (`c > 0`, on the invariant plane); for `c > 0`, every
  surface through the small full backward orbits (that of `ns_escape_of_jet`) is the plane
  near `p₀`.
* **`nsField_escape_surface`** — `NeimarkSackerRateReduction.ns_escape_of_jet` instantiated for
  the Poincaré map of `nsField` (`c > 0`): its surface contains the small full backward orbits,
  is `0` near `0`, and carries the escape-time bounds of the returns.
* **`nsField_centre_graphs`** — `c < 0`, every `p ≥ 1`: the only point ending orbit segments of
  every length in a small ball about `p₀` is `p₀`, so every surface through `p₀` contains such
  ends; and the graphs `y_κ`, `κ ∈ [0, 1]`, pairwise distinct, are all centre surfaces as the
  `c < 0` clause of `nsField_rate` asks (`O(‖x‖^{2p+1})`, indeed `≤ 2 (cp)² ‖x‖^{4p}`,
  `W ∘ y_κ = 0`, invariant under the returns for `‖x‖ < min (1/2) (r/(2 + 2(pc)²))`, with the
  rate `1/(4πp|c|)` on the same explicit radius): the surface is not unique.

Corrections.
None.

Family and connection conclusions.
None: static evidence on autonomous ODEs and their return maps.
-/

noncomputable section
namespace powerlib.Periodic.NeimarkSackerCyclesRate

open Set Function Filter Topology Asymptotics ComplexConjugate MvPolynomial CriticalCycles
  NeimarkSackerCycles NeimarkSackerCyclesReturn NeimarkSackerCyclesReturnMap Transform
  FlowDerivative PoincareSection PoincareMapJet NeimarkSackerHigherReduction
  NeimarkSackerRateReduction Map.NeimarkSackerHigher Map.NeimarkSackerRate
open scoped Matrix

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The transverse plane `z₂` of `ℝ⁴`: `x ↦ (0, 0, x₀, x₁)`. -/
def nsV : ℝ² →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![0, 0, EuclideanSpace.proj 0, EuclideanSpace.proj 1]

/-- The transverse coordinate `ξ ↦ (ξ₂, ξ₃)` of `ℝ⁴`. -/
def nsW : (Fin 4 → ℝ) →L[ℝ] ℝ² :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] ℝ²).comp pr2

/-- The Jacobian `diag(e^{−4π}, 0) ⊕ R(2πω)` of the Poincaré map of `nsField ω c p` at the
cycle point `(1, 0, 0, 0)`. -/
def nsSectionMatrix (ω : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.exp (-(4 * Real.pi)), 0, 0, 0; 0, 0, 0, 0;
    0, 0, Real.cos (2 * Real.pi * ω), -Real.sin (2 * Real.pi * ω);
    0, 0, Real.sin (2 * Real.pi * ω), Real.cos (2 * Real.pi * ω)]

/-- The Jacobian with the critical pair deflated, `diag(e^{−4π}, 0, 0, 0)`. -/
def nsDeflated : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.exp (-(4 * Real.pi)), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

@[tmio T, powerlib_foundation] private theorem nsV_apply (x : ℝ²) :
    nsV x = ![0, 0, x 0, x 1] := by
  funext i; fin_cases i <;> simp [nsV]

@[tmio T, powerlib_foundation] private theorem cplx_nsW (e : Fin 4 → ℝ) :
    Map.cplx (nsW e) = toComplex (pr2 e) := by
  apply Complex.ext <;> simp [nsW, Map.cplx, toComplex]

/-- **The Jacobian of the Poincaré map of the cut-off field** at `(1, 0, 0, 0)`: the cut-off does
not change the field near the cycle, so the monodromy is `fundMat ω (2π)`, and the section matrix
along `f(p₀) = (0, 1, 0, 0)` is `nsSectionMatrix ω`. -/
@[tmio T, powerlib_foundation] theorem nsSectionMatrix_eq (ω c : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    sectionMatrix (monodromy (variationalMatrix
          (LocalField.localField (fun _ => nsField ω c p) 6 0) nsCycle) (2 * Real.pi) 0)
          (LocalField.localField (fun _ => nsField ω c p) 6 0 (nsCycle 0)) =
      nsSectionMatrix ω := by
  have hcyc : ∀ t, ‖nsCycle t‖ < 6 := fun t => by
    rw [nsCycle]
    refine (norm_join_le _ _).trans_lt ?_
    rw [norm_zero, add_zero]
    linarith [norm_unitCycle_le t]
  have hvar : variationalMatrix (LocalField.localField (fun _ => nsField ω c p) 6 0) nsCycle =
      variationalMatrix (nsField ω c p) nsCycle := funext fun t => by
    rw [variationalMatrix, variationalMatrix, LocalField.fderiv_localField_eq (hcyc t)]
  have hp0 : nsCycle 0 = ![1, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [nsCycle, NeimarkSackerCycles.join, unitCycle]
  have hf0 : LocalField.localField (fun _ => nsField ω c p) 6 0 (nsCycle 0) =
      ![0, 1, 0, 0] := by
    rw [LocalField.localField_eq (hcyc 0).le, hp0]
    funext i
    fin_cases i <;> simp [nsField, NeimarkSackerCycles.join, planarField, sqr, Transform.J,
      dotProduct, Fin.sum_univ_two]
  rw [hvar, monodromy_nsField hp, fundMat_two_pi, hf0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nsSectionMatrix, sectionMatrix, Matrix.vecMulVec, dotProduct, Fin.sum_univ_four]

@[tmio T, powerlib_foundation] private theorem exp_two_pi_mul_I (ω : ℝ) :
    Complex.exp (2 * Real.pi * ω * Complex.I) =
      ⟨Real.cos (2 * Real.pi * ω), Real.sin (2 * Real.pi * ω)⟩ := by
  apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, mul_comm, mul_left_comm]

@[tmio T, powerlib_foundation] private theorem nsSectionMatrix_nsV (ω : ℝ) (x : ℝ²) :
    nsSectionMatrix ω *ᵥ nsV x =
      nsV (Map.rotCLM (Complex.exp (2 * Real.pi * ω * Complex.I)) x) := by
  rw [exp_two_pi_mul_I]
  funext i
  fin_cases i <;>
    simp [nsSectionMatrix, nsV, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Map.rotCLM_apply,
      Map.ofCplx, Map.cplx] <;> ring

@[tmio T, powerlib_foundation] private theorem nsW_nsSectionMatrix (ω : ℝ) (e : Fin 4 → ℝ) :
    nsW (nsSectionMatrix ω *ᵥ e) =
      Map.rotCLM (Complex.exp (2 * Real.pi * ω * Complex.I)) (nsW e) := by
  rw [exp_two_pi_mul_I]
  ext i
  fin_cases i <;>
    simp [nsSectionMatrix, nsW, dotProduct, Fin.sum_univ_four, Map.rotCLM_apply, Map.ofCplx,
      Map.cplx] <;> ring

@[tmio T, powerlib_foundation] private theorem nsW_nsV (x : ℝ²) : nsW (nsV x) = x := by
  ext i; fin_cases i <;> simp [nsW, nsV]

@[tmio T, powerlib_foundation] private theorem nsDeflated_mulVec (ω : ℝ) (e : Fin 4 → ℝ) :
    nsDeflated *ᵥ e = nsSectionMatrix ω *ᵥ e -
      nsV (Map.rotCLM (Complex.exp (2 * Real.pi * ω * Complex.I)) (nsW e)) := by
  rw [exp_two_pi_mul_I]
  funext i
  fin_cases i
  all_goals
    simp [nsSectionMatrix, nsDeflated, nsV, nsW, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Map.rotCLM_apply, Map.ofCplx, Map.cplx]
  ring

@[tmio T, powerlib_foundation] private theorem schurStable_nsDeflated :
    LTI.SchurStable nsDeflated := by
  intro μ v hv hμ
  have h0 := congrFun hμ 0
  have h1 := congrFun hμ 1
  have h2 := congrFun hμ 2
  have h3 := congrFun hμ 3
  simp [nsDeflated, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp
  have hv1 := (h1.resolve_left hμ0)
  have hv2 := (h2.resolve_left hμ0)
  have hv3 := (h3.resolve_left hμ0)
  have hv0 : v 0 ≠ 0 := fun h => hv (by funext i; fin_cases i <;> simp [h, hv1, hv2, hv3])
  have hμe : μ = (Real.exp (-(4 * Real.pi)) : ℂ) := by
    rw [(h0.resolve_right hv0).symm]; push_cast; rfl
  rw [hμe, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_lt_one_iff]
  linarith [Real.pi_pos]

/-- The resonant coefficients of the return map of `nsField ω c p`: `a₀ = μ`, `a_p = 2πc μ` and
`aₖ = 0` otherwise (`μ = e^{2πiω}`); `nfPoly (nsCoeffs ω c p) K` is the planar expansion
`w ↦ μ w (1 + 2πc |w|^{2p})` (`p ≤ K`). -/
def nsCoeffs (ω c : ℝ) (p k : ℕ) : ℂ :=
  (if k = 0 then Complex.exp (2 * Real.pi * ω * Complex.I) else 0) +
    if k = p then 2 * Real.pi * c * Complex.exp (2 * Real.pi * ω * Complex.I) else 0

@[tmio T, powerlib_foundation] private theorem nsCoeffs_zero (ω c : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    nsCoeffs ω c p 0 = Complex.exp (2 * Real.pi * ω * Complex.I) := by
  simp [nsCoeffs, show (0 : ℕ) ≠ p by omega]

@[tmio T, powerlib_foundation] private theorem ev_nsCoeffs (ω c : ℝ) {p : ℕ} (hp : 1 ≤ p)
    (w : ℂ) : ev (nfPoly (nsCoeffs ω c p) (2 * p + 1)) w = Complex.exp (2 * Real.pi * ω *
      Complex.I) * (w + ((2 * Real.pi * c * ‖w‖ ^ (2 * p) : ℝ) : ℂ) * w) := by
  rw [ev_nfPoly, nfRadial]
  simp only [nsCoeffs, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_range]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), pow_zero, mul_one, pow_mul]
  push_cast
  ring

/-- `radPoly` of a sequence with two nonzero terms. -/
@[tmio T, powerlib_foundation] private theorem radPoly_two_terms {p K : ℕ} (hpK : p ≤ K)
    (u v : ℂ) : radPoly (fun k => (if k = 0 then u else 0) + if k = p then v else 0) K =
      Polynomial.C u + Polynomial.C v * Polynomial.X ^ p := by
  ext i
  rw [coeff_radPoly, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> first | rfl | simp_all

/-- **The radial coefficients of the return map of `nsField ω c p`**: `ρᵢ = 0` for `1 ≤ i < p`
and `ρ_p = 4πc`. -/
@[tmio T, powerlib_foundation] private theorem radialCoeff_nsCoeffs (ω c : ℝ) {p : ℕ}
    (hp : 1 ≤ p) {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p) :
    radialCoeff (nsCoeffs ω c p) (2 * p + 1) i = if i = p then 4 * Real.pi * c else 0 := by
  set μ := Complex.exp (2 * Real.pi * ω * Complex.I) with hμdef
  have hμ : conj μ * μ = 1 := by
    rw [Complex.conj_mul', hμdef, exp_two_pi_mul_I, Complex.norm_def, Complex.normSq_mk, ← sq,
      ← sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]
    norm_num
  have hn : nsCoeffs ω c p =
      fun k => (if k = 0 then μ else 0) + if k = p then 2 * Real.pi * c * μ else 0 :=
    funext fun k => by simp only [nsCoeffs, ← hμdef]
  have hc : (fun k => conj (nsCoeffs ω c p k)) =
      fun k => (if k = 0 then conj μ else 0) + if k = p then conj (2 * Real.pi * c * μ) else 0 :=
    funext fun k => by simp only [hn, map_add, apply_ite conj, map_zero]
  have hX : (Polynomial.X : Polynomial ℂ) ^ (2 * p) = Polynomial.X ^ p * Polynomial.X ^ p := by
    ring
  rw [radialCoeff, hc, hn, radPoly_two_terms (by omega), radPoly_two_terms (by omega)]
  have e : (Polynomial.C μ + Polynomial.C (2 * Real.pi * c * μ) * Polynomial.X ^ p) *
      (Polynomial.C (conj μ) + Polynomial.C (conj (2 * Real.pi * c * μ)) * Polynomial.X ^ p) =
      Polynomial.C (μ * conj μ) + Polynomial.C (μ * conj (2 * Real.pi * c * μ) +
        2 * Real.pi * c * μ * conj μ) * Polynomial.X ^ p +
      Polynomial.C (2 * Real.pi * c * μ * conj (2 * Real.pi * c * μ)) *
        Polynomial.X ^ (2 * p) := by
    rw [hX]; simp only [Polynomial.C_mul, Polynomial.C_add]; ring
  rw [e, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
  simp only [show i ≠ 0 by omega, show i ≠ 2 * p by omega, ite_false, zero_add, add_zero]
  split_ifs with h
  · have e2 : μ * conj (2 * Real.pi * c * μ) + 2 * Real.pi * c * μ * conj μ =
        ((4 * Real.pi * c : ℝ) : ℂ) := by
      simp only [map_mul, map_ofNat, Complex.conj_ofReal]
      push_cast
      linear_combination (4 * Real.pi * c : ℂ) * hμ
    rw [e2, Complex.ofReal_re]
  · simp

/-- The returns read on a solution: if `|τ − 2π| < π` and `Π` maps into the section `{ξ₁ = 0}`
on the `r`-ball around `p₀ = nsCycle 0`, with `τ = 2π` on the section there, and the first `n`
returns of `X(0)` stay in that ball, then `Πᵏ⁺¹(X 0) = X(τ(X 0) + 2πk)` for `k < n`. -/
@[tmio T, powerlib_foundation] private theorem iterate_eq_flow {f : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {K : NNReal} (hK : LipschitzWith K f) {τ : (Fin 4 → ℝ) → ℝ} {r : ℝ}
    (hoff : ∀ ξ, ‖ξ - nsCycle 0‖ < r → |τ ξ - 2 * Real.pi| < Real.pi ∧ poincareMap hK τ ξ 1 = 0)
    (hsec : ∀ ξ, ‖ξ - nsCycle 0‖ < r → ξ 1 = 0 → τ ξ = 2 * Real.pi)
    {X : ℝ → Fin 4 → ℝ} (hX : ∀ t, HasDerivAt X (f (X t)) t) {n : ℕ}
    (hn : ∀ k < n, ‖(poincareMap hK τ)^[k] (X 0) - nsCycle 0‖ < r) :
    ∀ k < n, (poincareMap hK τ)^[k + 1] (X 0) = X (τ (X 0) + 2 * Real.pi * k) := by
  intro k
  induction k with
  | zero =>
    intro h0
    have hτ := (abs_lt.1 (hoff (X 0) (by simpa using hn 0 h0)).1).1
    have h := poincareMap_eq hK τ (x := X) (fun t _ => (hX t).hasDerivWithinAt)
      (by linarith [Real.pi_pos])
    simpa using h
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    set η := X (τ (X 0) + 2 * Real.pi * k) with hη
    have hηr : ‖η - nsCycle 0‖ < r := by rw [← ih']; exact hn (k + 1) hk
    have hη1 : η 1 = 0 := by
      rw [← ih', Function.iterate_succ_apply']
      exact (hoff _ (hn k (by omega))).2
    have hτη := hsec η hηr hη1
    have hint : IsIntegralCurveOn (fun t => X (τ (X 0) + 2 * Real.pi * k + t)) (fun _ => f)
        (Ici 0) := fun t _ =>
      ((hX (τ (X 0) + 2 * Real.pi * k + t)).comp_const_add _ _).hasDerivWithinAt
    have h := poincareMap_eq hK τ hint (by
      simp only [add_zero]; rw [← hη, hτη]; positivity)
    simp only [add_zero] at h
    rw [Function.iterate_succ_apply', ih']
    calc poincareMap hK τ η = X (τ (X 0) + 2 * Real.pi * k + τ η) := h
      _ = X (τ (X 0) + 2 * Real.pi * ((k + 1 : ℕ) : ℝ)) := by
          rw [hτη]; congr 1; push_cast; ring

/-- The rate of the full deviation from the rate of the transverse coordinate: if
`‖D_k − (V w_k + y w_k)‖ ≤ q ϑᵏ` (`w_k = W D_k`, `ϑ < 1`), `‖y w‖ ≤ c ‖w‖` on the small `w_k`
and `k ‖w_k‖^m → L > 0`, then `a ≤ k ‖D_{k+1}‖^m ≤ b` for all large `k`, with `a > 0`. -/
@[tmio T, powerlib_foundation] private theorem rate_full_of_surface
    {V : ℝ² →L[ℝ] (Fin 4 → ℝ)} {W : (Fin 4 → ℝ) →L[ℝ] ℝ²} {y : ℝ² → Fin 4 → ℝ}
    {D : ℕ → Fin 4 → ℝ} {L cy q ϑ m₀ : ℝ} {m : ℕ} (hm : 0 < m) (hL : 0 < L) (hϑ0 : 0 ≤ ϑ)
    (hϑ1 : ϑ < 1) (hy : ∀ w, ‖w‖ < m₀ → ‖y w‖ ≤ cy * ‖w‖)
    (hsmall : ∀ k, ‖W (D k)‖ < m₀) (hS : ∀ k, ‖D k - (V (W (D k)) + y (W (D k)))‖ ≤ q * ϑ ^ k)
    (htk : Tendsto (fun k : ℕ => (k : ℝ) * ‖W (D k)‖ ^ m) atTop (𝓝 L)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ᶠ k : ℕ in atTop,
      a ≤ k * ‖D (k + 1)‖ ^ m ∧ (k : ℝ) * ‖D (k + 1)‖ ^ m ≤ b := by
  set G := ‖W‖ ^ m + 1 with hG
  have hG0 : 0 < G := by positivity
  set H := (‖V‖ + |cy| + 1) ^ m with hH
  have hH0 : 0 ≤ H := by positivity
  have hϑm0 : 0 ≤ ϑ ^ m := pow_nonneg hϑ0 _
  have hϑm1 : ϑ ^ m < 1 := pow_lt_one₀ hϑ0 hϑ1 hm.ne'
  have hgeo : Tendsto (fun k : ℕ => (k : ℝ) * (q * ϑ ^ k) ^ m) atTop (𝓝 0) := by
    have h := (tendsto_self_mul_const_pow_of_lt_one hϑm0 hϑm1).const_mul (q ^ m)
    rw [mul_zero] at h
    refine h.congr fun k => ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m k]
    ring
  have hev : ∀ᶠ k : ℕ in atTop, L / 2 / G ≤ k * ‖D k‖ ^ m ∧ (k : ℝ) * ‖D k‖ ^ m ≤ H * (2 * L) := by
    filter_upwards [htk.eventually (Ioo_mem_nhds (by linarith : L / 2 < L)
      (by linarith : L < 2 * L)), hgeo.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < L / 2)),
      eventually_ge_atTop 1] with k hk hg hk1
    obtain ⟨hka, hkb⟩ := hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hqw : q * ϑ ^ k ≤ ‖W (D k)‖ := by
      have h1 : (k : ℝ) * (q * ϑ ^ k) ^ m < k * ‖W (D k)‖ ^ m := by linarith
      have h2 : (q * ϑ ^ k) ^ m < ‖W (D k)‖ ^ m := lt_of_mul_lt_mul_left h1 hk0.le
      exact (lt_of_pow_lt_pow_left₀ m (norm_nonneg _) h2).le
    have hDup : ‖D k‖ ≤ (‖V‖ + |cy| + 1) * ‖W (D k)‖ := by
      have h3 : ‖D k‖ ≤ ‖V (W (D k))‖ + ‖y (W (D k))‖ +
          ‖D k - (V (W (D k)) + y (W (D k)))‖ := by
        calc ‖D k‖ = ‖(V (W (D k)) + y (W (D k))) + (D k - (V (W (D k)) + y (W (D k))))‖ := by
              rw [add_sub_cancel]
          _ ≤ ‖V (W (D k)) + y (W (D k))‖ + ‖D k - (V (W (D k)) + y (W (D k)))‖ :=
              norm_add_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
      have h4 := V.le_opNorm (W (D k))
      have h5 := hy _ (hsmall k)
      have h6 : cy * ‖W (D k)‖ ≤ |cy| * ‖W (D k)‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      linarith [hS k]
    have hup : ‖D k‖ ^ m ≤ H * ‖W (D k)‖ ^ m := by
      rw [hH, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hDup _
    have hlo : ‖W (D k)‖ ^ m ≤ G * ‖D k‖ ^ m := by
      calc ‖W (D k)‖ ^ m ≤ (‖W‖ * ‖D k‖) ^ m := pow_le_pow_left₀ (norm_nonneg _) (W.le_opNorm _) _
        _ = ‖W‖ ^ m * ‖D k‖ ^ m := mul_pow _ _ _
        _ ≤ G * ‖D k‖ ^ m := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hG0]
      nlinarith [mul_le_mul_of_nonneg_left hlo hk0.le]
    · nlinarith [mul_le_mul_of_nonneg_left hup hk0.le, mul_le_mul_of_nonneg_left hkb.le hH0]
  refine ⟨L / 2 / G / 2, H * (2 * L), by positivity, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hev, eventually_ge_atTop 1] with k hk hk1
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  push_cast at hk
  have hu : 0 ≤ ‖D (k + 1)‖ ^ m := by positivity
  constructor
  · nlinarith [hk.1, mul_nonneg (sub_nonneg.2 hk0) hu]
  · nlinarith [hk.2]

/-- **The returns near the cycle in continuous time.** Under the conclusions of
`nsField_poincareMap` (`|τ − 2π| < π` and `Π` into the section near `p₀`, `τ = 2π` on it), let
the returns `Πᵏ(p₀ + e)` stay in a ball where `‖y w‖ ≤ c ‖w‖` and approach the surface
`p₀ + V w + y(w)` geometrically. Then every solution `X` on `ℝ` from `p₀ + e` has
`Πᵏ⁺¹(p₀ + e) = X(τ(p₀ + e) + 2πk)`, and a rate `k ‖W(Πᵏ(p₀ + e) − p₀)‖^m → L > 0` gives
`A ≤ s ‖X(s) − x_*(s − t_k)‖^m ≤ B` and `s dist(X(s), x_*(ℝ))^m ≤ B` on `[t_k, t_{k+1}]`,
`t_k = τ(p₀ + e) + 2πk`, `x_* = nsCycle` (`ReturnRate.rate_between_returns`); geometric returns
`‖Πᵏ(p₀ + e) − p₀‖ ≤ C ϑᵏ` give `‖X(s) − x_*(s − t_k)‖, dist(X(s), x_*(ℝ)) ≤ C' e^{−λ s}` there
(`ReturnRate.geom_between_returns`). -/
@[tmio T, powerlib_foundation] private theorem flow_rate_of_returns
    {f : (Fin 4 → ℝ) → Fin 4 → ℝ} {K : NNReal} (hK : LipschitzWith K f) {τ : (Fin 4 → ℝ) → ℝ}
    {r : ℝ}
    (hoff : ∀ ξ, ‖ξ - nsCycle 0‖ < r → |τ ξ - 2 * Real.pi| < Real.pi ∧ poincareMap hK τ ξ 1 = 0)
    (hsec : ∀ ξ, ‖ξ - nsCycle 0‖ < r → ξ 1 = 0 → τ ξ = 2 * Real.pi)
    (hxs : ∀ t, HasDerivAt nsCycle (f (nsCycle t)) t) {y : ℝ² → Fin 4 → ℝ} {m₀ cy : ℝ}
    (hy : ∀ w, ‖w‖ < m₀ → ‖y w‖ ≤ cy * ‖w‖) {C ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    {e : Fin 4 → ℝ}
    (hsm : ∀ k, ‖(poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0‖ < min r (m₀ / (‖nsW‖ + 1)))
    (hS : ∀ k, ‖(poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0 -
      (nsV (nsW ((poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0)) +
        y (nsW ((poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0)))‖ ≤ C * ϑ ^ k * ‖e‖)
    {X : ℝ → Fin 4 → ℝ} (hX : ∀ t, HasDerivAt X (f (X t)) t) (hX0 : X 0 = nsCycle 0 + e)
    {m : ℕ} (hm : 0 < m) {L : ℝ} (hL : 0 < L) :
    (∀ k : ℕ, (poincareMap hK τ)^[k + 1] (nsCycle 0 + e) =
      X (τ (nsCycle 0 + e) + 2 * Real.pi * k)) ∧
    (∀ Cg ϑg : ℝ, 0 ≤ ϑg → ϑg < 1 →
      (∀ k, ‖(poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0‖ ≤ Cg * ϑg ^ k) →
      ∃ C' l : ℝ, 0 < l ∧ ∀ k : ℕ, ∀ s ∈ Icc (τ (nsCycle 0 + e) + 2 * Real.pi * k)
          (τ (nsCycle 0 + e) + 2 * Real.pi * (k + 1)),
        ‖X s - nsCycle (s - (τ (nsCycle 0 + e) + 2 * Real.pi * k))‖ ≤ C' * Real.exp (-(l * s)) ∧
        Metric.infDist (X s) (range nsCycle) ≤ C' * Real.exp (-(l * s))) ∧
    (Tendsto (fun k : ℕ => (k : ℝ) *
        ‖nsW ((poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0)‖ ^ m) atTop (𝓝 L) →
      ∃ A B : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop,
        ∀ s ∈ Icc (τ (nsCycle 0 + e) + 2 * Real.pi * k)
            (τ (nsCycle 0 + e) + 2 * Real.pi * (k + 1)),
          A ≤ s * ‖X s - nsCycle (s - (τ (nsCycle 0 + e) + 2 * Real.pi * k))‖ ^ m ∧
          s * ‖X s - nsCycle (s - (τ (nsCycle 0 + e) + 2 * Real.pi * k))‖ ^ m ≤ B ∧
          s * Metric.infDist (X s) (range nsCycle) ^ m ≤ B) := by
  have hW1 : 0 < ‖nsW‖ + 1 := by positivity
  have hXk : ∀ k : ℕ, (poincareMap hK τ)^[k + 1] (nsCycle 0 + e) =
      X (τ (nsCycle 0 + e) + 2 * Real.pi * k) := fun k => by
    have h := iterate_eq_flow hK hoff hsec hX (n := k + 1) (fun i _ => by
      rw [hX0]; exact (hsm i).trans_le (min_le_left _ _)) k (Nat.lt_succ_self k)
    rwa [hX0] at h
  refine ⟨hXk, fun Cg ϑg hg0 hg1 hg => ?_, fun htk => ?_⟩
  · obtain ⟨C', l, hl, h⟩ := ReturnRate.geom_between_returns hK hX hxs
      (t := fun k : ℕ => τ (nsCycle 0 + e) + 2 * Real.pi * k) Real.two_pi_pos
      (fun k => by push_cast; linarith) (C := Cg * ϑg) hg0 hg1 (fun k => by
        rw [← hXk k]
        exact (hg (k + 1)).trans_eq (by ring))
    exact ⟨C', l, hl, fun k s hs => h k s (by simpa [Nat.cast_succ] using hs)⟩
  have hsmall : ∀ k, ‖nsW ((poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0)‖ < m₀ := by
    intro k
    have h1 := (hsm k).trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hW1] at h1
    have h2 := nsW.le_opNorm ((poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0)
    nlinarith [norm_nonneg ((poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0)]
  have hS' : ∀ k, ‖(poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0 -
      (nsV (nsW ((poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0)) +
        y (nsW ((poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0)))‖ ≤
      |C| * ‖e‖ * ϑ ^ k := fun k => (hS k).trans (by
    calc C * ϑ ^ k * ‖e‖ = C * (ϑ ^ k * ‖e‖) := by ring
      _ ≤ |C| * (ϑ ^ k * ‖e‖) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg (pow_nonneg hϑ0 k) (norm_nonneg e))
      _ = |C| * ‖e‖ * ϑ ^ k := by ring)
  obtain ⟨a, b, ha, hrate⟩ := rate_full_of_surface (D := fun k =>
    (poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0) hm hL hϑ0 hϑ1 hy
    hsmall hS' htk
  have hrate' : ∀ᶠ k : ℕ in atTop,
      a ≤ k * ‖X (τ (nsCycle 0 + e) + 2 * Real.pi * k) - nsCycle 0‖ ^ m ∧
        (k : ℝ) * ‖X (τ (nsCycle 0 + e) + 2 * Real.pi * k) - nsCycle 0‖ ^ m ≤ b :=
    hrate.mono fun k hk => by rw [← hXk]; exact hk
  have hev' := ReturnRate.rate_between_returns hK hX hxs
    (t := fun k : ℕ => τ (nsCycle 0 + e) + 2 * Real.pi * k) Real.two_pi_pos (fun k => by
      have e : τ (nsCycle 0 + e) + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) -
          (τ (nsCycle 0 + e) + 2 * Real.pi * k) = 2 * Real.pi := by
        push_cast; ring
      exact ⟨e.ge, e.le⟩) ha hrate'
  refine ⟨_, _, by positivity, hev'.mono fun k hk s hs => hk s ?_⟩
  simpa [Nat.cast_succ] using hs

/-- A map `y = O(‖x‖^{k+1})` at `0` is bounded by `c ‖w‖` on a ball around `0`. -/
@[tmio T, powerlib_foundation] private theorem small_of_isBigO {y : ℝ² → Fin 4 → ℝ} {k : ℕ}
    (hy : y =O[𝓝 0] (fun x : ℝ² => ‖x‖ ^ (k + 1))) :
    ∃ m₀ > 0, ∃ cy : ℝ, ∀ w : ℝ², ‖w‖ < m₀ → ‖y w‖ ≤ cy * ‖w‖ := by
  obtain ⟨c, hc⟩ := hy.bound
  obtain ⟨ρy, hρy, hyb⟩ := Metric.eventually_nhds_iff.1 hc
  refine ⟨min ρy 1, lt_min hρy one_pos, |c|, fun w hw => ?_⟩
  have h := hyb (show dist w 0 < ρy by
    rw [dist_zero_right]; exact hw.trans_le (min_le_left _ _))
  rw [norm_pow, norm_norm] at h
  have h1 : ‖w‖ ^ (k + 1) ≤ ‖w‖ ^ 1 :=
    pow_le_pow_of_le_one (norm_nonneg _) (hw.trans_le (min_le_right _ _)).le (by omega)
  rw [pow_one] at h1
  exact h.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))

/-- **One flight against the re-phased cycle.** If `X(a) − p₀ = V w + y w` with `W ∘ y = 0` and
`‖y w‖ ≤ c ‖w‖`, then for `a ≤ u ≤ a + 3π` the deviation `‖X(u) − x_*(u − a)‖` from the cycle
re-phased at `a` is comparable to `‖w‖`, with the factor
`G = e^{3πK} (‖V‖ + |c| + 1) (‖W‖ + 1)` (`ReturnRate.norm_sub_le_exp_of_hasDerivAt`). -/
@[tmio T, powerlib_foundation] private theorem flight_bounds {f : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {K : NNReal} (hK : LipschitzWith K f) (hxs : ∀ t, HasDerivAt nsCycle (f (nsCycle t)) t)
    {X : ℝ → Fin 4 → ℝ} (hX : ∀ t, HasDerivAt X (f (X t)) t) {y : ℝ² → Fin 4 → ℝ}
    (hWy : ∀ x, nsW (y x) = 0) {cy : ℝ} {w : ℝ²} (hyw : ‖y w‖ ≤ cy * ‖w‖) {a u : ℝ}
    (hau : a ≤ u) (hu : u - a ≤ 3 * Real.pi) (ha : X a - nsCycle 0 = nsV w + y w) :
    ‖w‖ ≤ Real.exp (K * (3 * Real.pi)) * (‖nsV‖ + |cy| + 1) * (‖nsW‖ + 1) *
        ‖X u - nsCycle (u - a)‖ ∧
      ‖X u - nsCycle (u - a)‖ ≤
        Real.exp (K * (3 * Real.pi)) * (‖nsV‖ + |cy| + 1) * (‖nsW‖ + 1) * ‖w‖ := by
  have hxs' : ∀ v, HasDerivAt (fun v => nsCycle (v - a)) (f (nsCycle (v - a))) v := fun v => by
    have := (hxs (v - a)).scomp v ((hasDerivAt_id v).sub_const a)
    simpa [Function.comp_def] using this
  obtain ⟨h1, h2⟩ := ReturnRate.norm_sub_le_exp_of_hasDerivAt hK hau hX hxs'
  simp only [sub_self] at h1 h2
  rw [ha] at h1 h2
  have hE : Real.exp (K * (u - a)) ≤ Real.exp (K * (3 * Real.pi)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu K.2)
  have hup : ‖nsV w + y w‖ ≤ (‖nsV‖ + |cy| + 1) * ‖w‖ := by
    have h3 := nsV.le_opNorm w
    have h4 : cy * ‖w‖ ≤ |cy| * ‖w‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    nlinarith [norm_add_le (nsV w) (y w), norm_nonneg w]
  have hlo : ‖w‖ ≤ ‖nsW‖ * ‖nsV w + y w‖ := by
    have h3 := nsW.le_opNorm (nsV w + y w)
    rwa [map_add, nsW_nsV, hWy, add_zero] at h3
  set D := ‖X u - nsCycle (u - a)‖ with hD
  set E := Real.exp (K * (3 * Real.pi)) with hEdef
  have hD0 : 0 ≤ D := norm_nonneg _
  have hE0 : 0 < E := Real.exp_pos _
  have hA : 1 ≤ ‖nsV‖ + |cy| + 1 := by linarith [norm_nonneg nsV, abs_nonneg cy]
  have hW0 := norm_nonneg nsW
  constructor
  · have h4 : ‖nsV w + y w‖ ≤ E * D := h2.trans (mul_le_mul_of_nonneg_right hE hD0)
    have h5 : ‖w‖ ≤ (‖nsW‖ + 1) * (E * D) :=
      hlo.trans (mul_le_mul (by linarith) h4 (norm_nonneg _) (by linarith))
    have h6 : 0 ≤ (‖nsW‖ + 1) * (E * D) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hA h6]
  · have h4 : D ≤ E * ((‖nsV‖ + |cy| + 1) * ‖w‖) :=
      h1.trans (mul_le_mul hE hup (norm_nonneg _) hE0.le)
    have h6 : 0 ≤ E * ((‖nsV‖ + |cy| + 1) * ‖w‖) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ ‖nsW‖ + 1) h6]

/-- The polar form of a solution of `ż = ω J z + g(|z|²) z` (`g` continuous, `z(0) ≠ 0`):
`z(t) = |z(t)| (cos(ωt + φ), sin(ωt + φ))`, `φ = arg Z(0)`
(`NeimarkSackerCyclesReturn.toComplex_planar_eq`). -/
@[tmio T, powerlib_foundation] private theorem planar_polar {ω : ℝ} {g : ℝ → ℝ}
    {y : ℝ → Fin 2 → ℝ} (hg : Continuous g)
    (hy : IsIntegralCurveOn y (fun _ => planarField (fun _ => ω) g) (Ici 0))
    (h0 : 0 < sqr (y 0)) {t : ℝ} (ht : 0 ≤ t) :
    y t = ![Real.sqrt (sqr (y t)) * Real.cos (ω * t + Complex.arg (toComplex (y 0))),
      Real.sqrt (sqr (y t)) * Real.sin (ω * t + Complex.arg (toComplex (y 0)))] := by
  set φ := Complex.arg (toComplex (y 0))
  have h := toComplex_planar_eq hg hy h0 ht
  have hZ0 : toComplex (y 0) = (Real.sqrt (sqr (y 0)) : ℂ) * Complex.exp (φ * Complex.I) := by
    have h3 := Complex.norm_mul_exp_arg_mul_I (toComplex (y 0))
    rw [← sq_norm_toComplex, Real.sqrt_sq (norm_nonneg _)]
    exact h3.symm
  have hZ : toComplex (y t) =
      (Real.sqrt (sqr (y t)) : ℂ) * Complex.exp (((ω * t + φ : ℝ) : ℂ) * Complex.I) := by
    rw [h, hZ0, Real.sqrt_div' _ h0.le]
    have hq : (Real.sqrt (sqr (y 0)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 h0).ne'
    have he : Complex.exp (((ω * t + φ : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((ω : ℂ) * t * Complex.I) * Complex.exp (φ * Complex.I) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    rw [he]; push_cast; field_simp
  funext i; fin_cases i
  · have := congrArg Complex.re hZ
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
    simpa [toComplex] using this
  · have := congrArg Complex.im hZ
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at this
    simpa [toComplex] using this

/-- Times at which the angle `ωt + φ` (`ω ≠ 0`) is `α` modulo `2π`, tending to `∞`. -/
@[tmio T, powerlib_foundation] private theorem exists_angle_seq {ω : ℝ} (hω : ω ≠ 0) (φ α : ℝ) :
    ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
      ∀ n, Real.cos (ω * u n + φ) = Real.cos α ∧ Real.sin (ω * u n + φ) = Real.sin α := by
  rcases hω.lt_or_gt with hneg | hpos
  · refine ⟨fun n => (-(2 * Real.pi) / ω) * n + (α - φ) / ω,
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop
        (div_pos_of_neg_of_neg (by linarith [Real.pi_pos]) hneg)), fun n => ?_⟩
    have e : ω * ((-(2 * Real.pi) / ω) * n + (α - φ) / ω) + φ = α - n * (2 * Real.pi) := by
      field_simp; ring
    rw [e, Real.cos_sub_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi]
    exact ⟨rfl, rfl⟩
  · refine ⟨fun n => (2 * Real.pi / ω) * n + (α - φ) / ω,
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop
        (div_pos Real.two_pi_pos hpos)), fun n => ?_⟩
    have e : ω * ((2 * Real.pi / ω) * n + (α - φ) / ω) + φ = α + n * (2 * Real.pi) := by
      field_simp; ring
    rw [e, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    exact ⟨rfl, rfl⟩

/-- **`limsup` and `liminf` by envelopes and subsequences.** If `l ≤ f ≤ U` eventually,
`l → a`, `U → b`, and `f` tends to `b` along `u_n → ∞` and to `a` along `v_n → ∞`, then
`limsup f = b` and `liminf f = a`. -/
@[tmio T, powerlib_foundation] private theorem limsup_liminf_of_envelope {f l U : ℝ → ℝ} {a b : ℝ}
    (hl : Tendsto l atTop (𝓝 a)) (hU : Tendsto U atTop (𝓝 b))
    (hlf : ∀ᶠ t in atTop, l t ≤ f t) (hfU : ∀ᶠ t in atTop, f t ≤ U t)
    {u v : ℕ → ℝ} (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (hfu : Tendsto (f ∘ u) atTop (𝓝 b)) (hfv : Tendsto (f ∘ v) atTop (𝓝 a)) :
    limsup f atTop = b ∧ liminf f atTop = a := by
  have hbU : IsBoundedUnder (· ≤ ·) atTop f := hU.isBoundedUnder_le.mono_le hfU
  have hbL : IsBoundedUnder (· ≥ ·) atTop f := hl.isBoundedUnder_ge.mono_ge hlf
  constructor
  · refine le_antisymm ((limsup_le_limsup hfU hbL.isCoboundedUnder_le
      hU.isBoundedUnder_le).trans hU.limsup_eq.le) ?_
    by_contra h
    have h := not_le.1 h
    have hd : limsup f atTop < (limsup f atTop + b) / 2 := by linarith
    have hfr : ∃ᶠ t in atTop, (limsup f atTop + b) / 2 ≤ f t :=
      hu.frequently ((hfu.eventually (eventually_ge_nhds (by linarith))).frequently)
    exact absurd (le_limsup_of_frequently_le hfr hbU) (not_le.2 hd)
  · refine le_antisymm ?_ (hl.liminf_eq.ge.trans (liminf_le_liminf hlf hl.isBoundedUnder_ge
      hbU.isCoboundedUnder_ge))
    by_contra h
    have h := not_le.1 h
    have hd : (liminf f atTop + a) / 2 < liminf f atTop := by linarith
    have hfr : ∃ᶠ t in atTop, f t ≤ (liminf f atTop + a) / 2 :=
      hv.frequently ((hfv.eventually (eventually_le_nhds (by linarith))).frequently)
    exact absurd (liminf_le_of_frequently_le hfr hbL) (not_le.2 hd)

/-- `‖W ξ‖² = |z₂(ξ)|²` (`W` lands in the Euclidean plane). -/
@[tmio T, powerlib_foundation] private theorem sq_norm_nsW
    (ξ : Fin 4 → ℝ) : ‖nsW ξ‖ ^ 2 = sqr (pr2 ξ) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [nsW, sqr, sq_abs]

/-- **The logistic law of `|z₁|`**: along every solution of `nsField ω c p` with `z₁(0) ≠ 0`,
`(|z₁(t)|^{−2} − 1) e^{2t}` is constant on `[0, ∞)`. -/
@[tmio T, powerlib_foundation] private theorem centre_u {ω c : ℝ} {p : ℕ} {X : ℝ → Fin 4 → ℝ}
    (hX : IsIntegralCurveOn X (fun _ => nsField ω c p) (Ici 0)) (h1 : 0 < sqr (pr1 (X 0)))
    {T : ℝ} (hT : 0 ≤ T) :
    ((sqr (pr1 (X T)))⁻¹ - 1) * Real.exp (2 * T) = (sqr (pr1 (X 0)))⁻¹ - 1 := by
  have hy1 := (isIntegralCurveOn_pr hX).1
  set J : ℝ → ℝ := fun t => ((sqr (pr1 (X t)))⁻¹ - 1) * Real.exp (2 * t) with hJ
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt J 0 (Ici 0) t := by
    intro t ht
    have hq := hasDerivWithinAt_sqr hy1 ht.1
    have hq0 : 0 < sqr (pr1 (X t)) := sqr_pos (by fun_prop) hy1 h1 ht.1
    have he := (((hasDerivAt_id' t).const_mul 2).exp).hasDerivWithinAt (s := Ici 0)
    have h : HasDerivWithinAt J _ (Ici 0) t := ((hq.inv hq0.ne').sub_const 1).mul he
    refine h.congr_deriv ?_
    simp only [Pi.inv_apply]
    field_simp
    ring
  have h := constant_of_has_deriv_right_zero (a := 0) (b := T)
    (fun r hr => (hd r hr).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun r hr => (hd r (Ico_subset_Icc_self hr)).mono (Ici_subset_Ici.2 hr.1)) T ⟨hT, le_rfl⟩
  simpa [hJ] using h

/-- **The exact limit of the full deviation in the Euclidean norm**, `p ≥ 1`, `c < 0`, from every
start with `z₁(0) ≠ 0` and `0 < ‖W X(0)‖ < 1`, on or off the invariant plane (`z₁ = 0` is
invariant, so `z₁(0) ≠ 0` is needed). Let `ψ = arg Z₁(0)`; the re-phased cycle is
`nsCycle(t + ψ)` (`= x_*(t − t_k)` for `t_k = τ + 2πk`, `τ = 2π − ψ` the first flight time near
`p₀`, `nsField_poincareMap`). Then `z₁(t) = |z₁(t)| e^{i(t + ψ)}`, and for `t ≥ 0`
* the radial law of `z₁` is logistic: `|z₁(t)|^{−2} − 1 = (|z₁(0)|^{−2} − 1) e^{−2t}`
  (`(|z₁|^{−2} − 1) e^{2t}` is constant), so `|z₁(t)|²` lies between `|z₁(0)|²` and `1`;
* the deviation of `z₁` decays exponentially,
  `|z₁(t) − e^{i(t + ψ)}|² ≤ (|z₁(0)|^{−2} − 1)² max(1, |z₁(0)|²)² e^{−4t}`, and the deviation
  of `z₂` is `z₂(t)`;
* in the Euclidean norm `‖·‖₂` of `ℝ⁴` (`EuclideanSpace.equiv`),
  `t ‖X(t) − nsCycle(t + ψ)‖₂^{2p} → 1/(2p|c|)`: the `z₁`-part is `O(e^{−4t})`, the `z₂`-part is
  `|z₂|² ~ (2p|c| t)^{−1/p}` (`NeimarkSackerCyclesReturn.tendsto_mul_sqr_pow`);
* **in the sup norm** `‖·‖` of `ℝ⁴` there is no limit (`ω ≠ 0`): `‖W X(t)‖^{2p}/2^p ≤
  ‖X(t) − nsCycle(t + ψ)‖^{2p} ≤ ‖X(t) − nsCycle(t + ψ)‖₂^{2p}`, and `z₂` turns with the speed
  `ω` (`z₂(t) = |z₂(t)| (cos(ωt + φ), sin(ωt + φ))`, `φ = arg Z₂(0)`), so along the times of
  angle `0` and `π/4` the sup norm is `|z₂|` and `|z₂|/√2` up to the `z₁`-part:
  `limsup t ‖X(t) − nsCycle(t + ψ)‖^{2p} = 1/(2p|c|)`,
  `liminf t ‖X(t) − nsCycle(t + ψ)‖^{2p} = 1/(2p|c|)/2^p`
  (`exists_angle_seq`, `limsup_liminf_of_envelope`);
* **the orbital distance** `infDist(X(t), range nsCycle)` (sup norm) is not the sup norm of the
  deviation off the plane, but lies between `‖z₂(t)‖_∞` (`norm_pr2_le_infDist`) and
  `‖X(t) − nsCycle(t + ψ)‖`, so along the same times it is squeezed in the same way and
  `limsup t infDist(X(t), range nsCycle)^{2p} = 1/(2p|c|)`,
  `liminf t infDist(X(t), range nsCycle)^{2p} = 1/(2p|c|)/2^p`, with no limit (`ω ≠ 0`);
* both values are attained along explicit times `u_n, v_n → ∞` (`ω u_n + φ ∈ 2πℤ`,
  `ω v_n + φ ∈ π/4 + 2πℤ`): `u_n ‖X(u_n) − nsCycle(u_n + ψ)‖^{2p}` and
  `u_n infDist(X(u_n), range nsCycle)^{2p}` tend to `1/(2p|c|)`, the same along `v_n` to
  `1/(2p|c|)/2^p`. On the invariant plane (`z₁(0) = (1, 0)`, `ψ = 0`) the deviation is
  transverse and its sup norm is the orbital distance (`nsField_plane_deviation`). -/
@[tmio T, powerlib_foundation] theorem nsField_euclid_deviation (ω c : ℝ) {p : ℕ} (hp : 1 ≤ p)
    (hc : c < 0)
    {X : ℝ → Fin 4 → ℝ} (hX : IsIntegralCurveOn X (fun _ => nsField ω c p) (Ici 0))
    (h1 : 0 < sqr (pr1 (X 0))) (h0 : 0 < ‖nsW (X 0)‖) (h2 : ‖nsW (X 0)‖ < 1) :
    (∀ t, 0 ≤ t →
      (sqr (pr1 (X t)))⁻¹ - 1 = ((sqr (pr1 (X 0)))⁻¹ - 1) * Real.exp (-(2 * t)) ∧
      sqr (pr1 (X t - nsCycle (t + Complex.arg (toComplex (pr1 (X 0)))))) ≤
        ((sqr (pr1 (X 0)))⁻¹ - 1) ^ 2 * max 1 (sqr (pr1 (X 0))) ^ 2 * Real.exp (-(4 * t)) ∧
      pr2 (X t - nsCycle (t + Complex.arg (toComplex (pr1 (X 0))))) = pr2 (X t) ∧
      ‖nsW (X t)‖ ^ (2 * p) / 2 ^ p ≤
        ‖X t - nsCycle (t + Complex.arg (toComplex (pr1 (X 0))))‖ ^ (2 * p) ∧
      ‖X t - nsCycle (t + Complex.arg (toComplex (pr1 (X 0))))‖ ^ (2 * p) ≤
        ‖(EuclideanSpace.equiv (Fin 4) ℝ).symm
          (X t - nsCycle (t + Complex.arg (toComplex (pr1 (X 0)))))‖ ^ (2 * p)) ∧
    Tendsto (fun t => t * ‖(EuclideanSpace.equiv (Fin 4) ℝ).symm
        (X t - nsCycle (t + Complex.arg (toComplex (pr1 (X 0)))))‖ ^ (2 * p)) atTop
      (𝓝 (1 / (p * -(2 * c)))) ∧
    (ω ≠ 0 →
      limsup (fun t => t * ‖X t - nsCycle (t + Complex.arg (toComplex (pr1 (X 0))))‖ ^ (2 * p))
        atTop = 1 / (p * -(2 * c)) ∧
      liminf (fun t => t * ‖X t - nsCycle (t + Complex.arg (toComplex (pr1 (X 0))))‖ ^ (2 * p))
        atTop = 1 / (p * -(2 * c)) / 2 ^ p ∧
      (¬ ∃ L, Tendsto (fun t => t *
        ‖X t - nsCycle (t + Complex.arg (toComplex (pr1 (X 0))))‖ ^ (2 * p)) atTop (𝓝 L)) ∧
      limsup (fun t => t * Metric.infDist (X t) (range nsCycle) ^ (2 * p)) atTop =
        1 / (p * -(2 * c)) ∧
      liminf (fun t => t * Metric.infDist (X t) (range nsCycle) ^ (2 * p)) atTop =
        1 / (p * -(2 * c)) / 2 ^ p ∧
      (¬ ∃ L, Tendsto (fun t => t * Metric.infDist (X t) (range nsCycle) ^ (2 * p)) atTop
        (𝓝 L)) ∧
      (∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
        Tendsto (fun n => u n *
          ‖X (u n) - nsCycle (u n + Complex.arg (toComplex (pr1 (X 0))))‖ ^ (2 * p)) atTop
          (𝓝 (1 / (p * -(2 * c)))) ∧
        Tendsto (fun n => u n * Metric.infDist (X (u n)) (range nsCycle) ^ (2 * p)) atTop
          (𝓝 (1 / (p * -(2 * c))))) ∧
      ∃ v : ℕ → ℝ, Tendsto v atTop atTop ∧
        Tendsto (fun n => v n *
          ‖X (v n) - nsCycle (v n + Complex.arg (toComplex (pr1 (X 0))))‖ ^ (2 * p)) atTop
          (𝓝 (1 / (p * -(2 * c)) / 2 ^ p)) ∧
        Tendsto (fun n => v n * Metric.infDist (X (v n)) (range nsCycle) ^ (2 * p)) atTop
          (𝓝 (1 / (p * -(2 * c)) / 2 ^ p))) := by
  set ψ := Complex.arg (toComplex (pr1 (X 0))) with hψ
  set s₀ := sqr (pr1 (X 0)) with hs₀
  set L := 1 / ((p : ℝ) * -(2 * c)) with hL
  have hn : ∀ v : Fin 4 → ℝ, ‖nsW v‖ ^ 2 = sqr (pr2 v) := sq_norm_nsW
  have hE : ∀ v : Fin 4 → ℝ, ‖(EuclideanSpace.equiv (Fin 4) ℝ).symm v‖ ^ (2 * p) =
      (sqr (pr1 v) + sqr (pr2 v)) ^ p := fun v => by
    rw [pow_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [sqr, sq_abs]
    ring
  have hsup : ∀ v : Fin 4 → ℝ, ‖v‖ ^ 2 ≤ sqr (pr1 v) + sqr (pr2 v) := fun v => by
    have hmax : ‖v‖ ≤ max ‖pr1 v‖ ‖pr2 v‖ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
        fin_cases i
        · exact le_max_of_le_left (by simpa using norm_le_pi_norm (pr1 v) 0)
        · exact le_max_of_le_left (by simpa using norm_le_pi_norm (pr1 v) 1)
        · exact le_max_of_le_right (by simpa using norm_le_pi_norm (pr2 v) 0)
        · exact le_max_of_le_right (by simpa using norm_le_pi_norm (pr2 v) 1)
    have h1 := sq_norm_le_sqr (pr1 v)
    have h2 := sq_norm_le_sqr (pr2 v)
    rcases le_total ‖pr1 v‖ ‖pr2 v‖ with h | h
    · rw [max_eq_right h] at hmax
      nlinarith [norm_nonneg v, norm_nonneg (pr1 v)]
    · rw [max_eq_left h] at hmax
      nlinarith [norm_nonneg v, norm_nonneg (pr2 v)]
  have hs0 : 0 < sqr (pr2 (X 0)) := by rw [← hn]; positivity
  have hs1 : sqr (pr2 (X 0)) < 1 := by rw [← hn]; nlinarith
  obtain ⟨hy1, hy2⟩ := isIntegralCurveOn_pr hX
  have hpos1 : ∀ t, 0 ≤ t → 0 < sqr (pr1 (X t)) := fun t ht =>
    sqr_pos (by fun_prop) hy1 h1 ht
  -- the logistic law `s₁(t)⁻¹ − 1 = (s₁(0)⁻¹ − 1) e^{−2t}`
  have hlog : ∀ t, 0 ≤ t → (sqr (pr1 (X t)))⁻¹ - 1 = (s₀⁻¹ - 1) * Real.exp (-(2 * t)) := by
    intro t ht
    rw [hs₀, ← centre_u hX h1 ht, mul_assoc, ← Real.exp_add]; simp
  -- `s₁` lies between `s₁(0)` and `1`
  have hsmax : ∀ t, 0 ≤ t → sqr (pr1 (X t)) ≤ max 1 s₀ := by
    intro t ht
    have hst := hpos1 t ht
    have hq : (sqr (pr1 (X t)))⁻¹ = 1 + (s₀⁻¹ - 1) * Real.exp (-(2 * t)) := by
      linarith [hlog t ht]
    have he0 := Real.exp_pos (-(2 * t))
    have he1 : Real.exp (-(2 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rcases le_total s₀ 1 with h | h
    · have hu : 0 ≤ s₀⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ h1).2 h)
      have : 1 ≤ (sqr (pr1 (X t)))⁻¹ := by rw [hq]; nlinarith
      exact ((one_le_inv₀ hst).1 this).trans (le_max_left _ _)
    · have hu : s₀⁻¹ - 1 ≤ 0 := sub_nonpos.2 ((inv_le_one₀ h1).2 h)
      have : s₀⁻¹ ≤ (sqr (pr1 (X t)))⁻¹ := by
        rw [hq]; nlinarith [mul_le_mul_of_nonpos_left he1 hu]
      exact ((inv_le_inv₀ h1 hst).1 this).trans (le_max_right _ _)
  -- `(s₁ − 1)² ≤ (s₁(0)⁻¹ − 1)² max(1, s₁(0))² e^{−4t}`
  have hdecay : ∀ t, 0 ≤ t → (sqr (pr1 (X t)) - 1) ^ 2 ≤
      (s₀⁻¹ - 1) ^ 2 * max 1 s₀ ^ 2 * Real.exp (-(4 * t)) := by
    intro t ht
    have hst := hpos1 t ht
    have e1 : sqr (pr1 (X t)) - 1 = -(sqr (pr1 (X t)) * ((sqr (pr1 (X t)))⁻¹ - 1)) := by
      rw [mul_sub, mul_inv_cancel₀ hst.ne']; ring
    have e2 : Real.exp (-(4 * t)) = Real.exp (-(2 * t)) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [e1, hlog t ht, e2, neg_sq]
    have hm : sqr (pr1 (X t)) ^ 2 ≤ max 1 s₀ ^ 2 := pow_le_pow_left₀ hst.le (hsmax t ht) 2
    calc (sqr (pr1 (X t)) * ((s₀⁻¹ - 1) * Real.exp (-(2 * t)))) ^ 2
        = sqr (pr1 (X t)) ^ 2 * ((s₀⁻¹ - 1) ^ 2 * Real.exp (-(2 * t)) ^ 2) := by ring
      _ ≤ max 1 s₀ ^ 2 * ((s₀⁻¹ - 1) ^ 2 * Real.exp (-(2 * t)) ^ 2) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by ring
  -- `z₁(t) = √s₁(t) (cos(t + ψ), sin(t + ψ))`: the deviation of `z₁` is `(√s₁ − 1) e^{i(t + ψ)}`
  have hdevq : ∀ t, 0 ≤ t → sqr (pr1 (X t - nsCycle (t + ψ))) ≤ (sqr (pr1 (X t)) - 1) ^ 2 := by
    intro t ht
    have hpol := planar_polar (by fun_prop) hy1 h1 ht
    rw [map_sub, nsCycle, pr1_join]
    conv_lhs => rw [hpol]
    have hsq := Real.sq_sqrt (sqr_nonneg (pr1 (X t)))
    have hq := Real.sqrt_nonneg (sqr (pr1 (X t)))
    have e : ∀ q θ : ℝ, sqr (![q * Real.cos θ, q * Real.sin θ] - unitCycle θ) = (q - 1) ^ 2 :=
      fun q θ => by
        simp only [sqr, unitCycle, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (q - 1) ^ 2 * Real.cos_sq_add_sin_sq θ
    simp only [one_mul]
    rw [e]
    generalize Real.sqrt (sqr (pr1 (X t))) = q at hsq hq ⊢
    have h3 : sqr (pr1 (X t)) - 1 = (q - 1) * (q + 1) := by linear_combination -hsq
    rw [h3, mul_pow]
    nlinarith [sq_nonneg (q - 1)]
  have hdev2 : ∀ t, pr2 (X t - nsCycle (t + ψ)) = pr2 (X t) := fun t => by
    rw [map_sub, nsCycle, pr2_join, sub_zero]
  -- the `z₁`-part decays exponentially, the `z₂`-part algebraically
  have hlim := tendsto_mul_sqr_pow hp hc hy2 hs0 hs1
  have hle := sqr_le_of_nonpos hc.le hy2 hs1
  have hB : ∀ t, 0 ≤ t → sqr (pr1 (X t - nsCycle (t + ψ))) ≤ (s₀ - 1) ^ 2 := fun t ht => by
    have h := abs_sqr_sub_one_le_of_solution (fun s => by nlinarith [sq_nonneg (s - 1)]) hy1 t ht
    exact (hdevq t ht).trans (sq_le_sq.2 h)
  set C := (s₀⁻¹ - 1) ^ 2 * max 1 s₀ ^ 2 with hC
  set K := C * p * ((s₀ - 1) ^ 2 + 1) ^ (p - 1) with hK
  have hdiff : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 →
      Tendsto (fun t => t * (sqr (pr1 (X t - nsCycle (t + ψ))) + κ * sqr (pr2 (X t))) ^ p -
        t * (κ * sqr (pr2 (X t))) ^ p) atTop (𝓝 0) := by
    intro κ hκ0 hκ1
    refine squeeze_zero_norm' ?_ (by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul K)
    filter_upwards [eventually_ge_atTop 0] with t ht
    set b := sqr (pr1 (X t - nsCycle (t + ψ)))
    set a := κ * sqr (pr2 (X t))
    have hb0 : 0 ≤ b := sqr_nonneg _
    have ha0 : 0 ≤ a := mul_nonneg hκ0 (sqr_nonneg _)
    have hbt : b ≤ C * Real.exp (-t) := (hdevq t ht).trans ((hdecay t ht).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)))
    have ha1 : a ≤ 1 := (mul_le_of_le_one_left (sqr_nonneg _) hκ1).trans
      ((hle t ht).trans hs1.le)
    have hpow := abs_pow_sub_pow_le (b + a) a p
    have hM : max |b + a| |a| ^ (p - 1) ≤ ((s₀ - 1) ^ 2 + 1) ^ (p - 1) :=
      pow_le_pow_left₀ (by positivity)
        (max_le (by rw [abs_of_nonneg (by positivity)]; linarith [hB t ht])
          (by rw [abs_of_nonneg ha0]; nlinarith [sq_nonneg (s₀ - 1)])) _
    rw [add_sub_cancel_right, abs_of_nonneg hb0] at hpow
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg ht]
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    calc t * |(b + a) ^ p - a ^ p| ≤ t * (b * p * ((s₀ - 1) ^ 2 + 1) ^ (p - 1)) := by
          refine mul_le_mul_of_nonneg_left (hpow.trans ?_) ht
          exact mul_le_mul_of_nonneg_left hM (by positivity)
      _ ≤ t * (C * Real.exp (-t) * p * ((s₀ - 1) ^ 2 + 1) ^ (p - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ ht
          gcongr
      _ = K * (t * Real.exp (-t)) := by rw [hK]; ring
  have hEuc : Tendsto (fun t => t * ‖(EuclideanSpace.equiv (Fin 4) ℝ).symm
      (X t - nsCycle (t + ψ))‖ ^ (2 * p)) atTop (𝓝 L) := by
    have h := hlim.add (hdiff 1 zero_le_one le_rfl)
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    simp only [hE, hdev2, one_mul]
    ring
  -- the sup norm between `|z₂|/√2` and the Euclidean norm
  have hlowG : ∀ t d, ‖pr2 (X t)‖ ≤ d → ‖nsW (X t)‖ ^ (2 * p) / 2 ^ p ≤ d ^ (2 * p) := by
    intro t d h4
    have h3 := sqr_le (pr2 (X t))
    rw [pow_mul, pow_mul, hn, ← div_pow]
    refine pow_le_pow_left₀ (by have := sqr_nonneg (pr2 (X t)); positivity) ?_ p
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h4 2]
  have hlow : ∀ t, ‖nsW (X t)‖ ^ (2 * p) / 2 ^ p ≤ ‖X t - nsCycle (t + ψ)‖ ^ (2 * p) :=
    fun t => hlowG t _ (by rw [← hdev2 t]; exact norm_pr2_le _)
  have hup : ∀ t, ‖X t - nsCycle (t + ψ)‖ ^ (2 * p) ≤
      ‖(EuclideanSpace.equiv (Fin 4) ℝ).symm (X t - nsCycle (t + ψ))‖ ^ (2 * p) := fun t => by
    rw [hE, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (hsup _) p
  refine ⟨fun t ht => ⟨hlog t ht, (hdevq t ht).trans (hdecay t ht), hdev2 t, hlow t, hup t⟩,
    hEuc, fun hω => ?_⟩
  -- the sup norm along the times of angle `0` and `π/4` of `z₂`
  set φ := Complex.arg (toComplex (pr2 (X 0))) with hφ
  have hpr2 : ∀ t, 0 ≤ t → pr2 (X t) =
      ![Real.sqrt (sqr (pr2 (X t))) * Real.cos (ω * t + φ),
        Real.sqrt (sqr (pr2 (X t))) * Real.sin (ω * t + φ)] := fun t ht =>
    planar_polar (by fun_prop) hy2 hs0 ht
  have hnorm : ∀ a b : ℝ, ‖(![a, b] : Fin 2 → ℝ)‖ = max |a| |b| := fun a b => le_antisymm
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      fin_cases i <;> simp)
    (max_le (by simpa using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 0)
      (by simpa using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 1))
  have hsq : ∀ t, Real.sqrt (sqr (pr2 (X t))) ^ 2 = sqr (pr2 (X t)) := fun t =>
    Real.sq_sqrt (sqr_nonneg _)
  -- at a time where `‖z₂‖_∞² = κ |z₂|²`, the sup norm is squeezed
  have hsqz : ∀ κ t, 0 ≤ t → ‖pr2 (X t)‖ ^ 2 = κ * sqr (pr2 (X t)) →
      t * (κ * sqr (pr2 (X t))) ^ p ≤ t * ‖X t - nsCycle (t + ψ)‖ ^ (2 * p) ∧
      t * ‖X t - nsCycle (t + ψ)‖ ^ (2 * p) ≤
        t * (sqr (pr1 (X t - nsCycle (t + ψ))) + κ * sqr (pr2 (X t))) ^ p := by
    intro κ t ht hκ
    have h4 : ‖pr2 (X t)‖ ≤ ‖X t - nsCycle (t + ψ)‖ := by
      rw [← hdev2 t]; exact norm_pr2_le _
    have hκ0 : 0 ≤ κ * sqr (pr2 (X t)) := by rw [← hκ]; positivity
    rw [pow_mul]
    constructor
    · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ0 ?_ p) ht
      rw [← hκ]; exact pow_le_pow_left₀ (norm_nonneg _) h4 2
    · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ?_ p) ht
      set v := X t - nsCycle (t + ψ)
      have hmax : ‖v‖ ≤ max ‖pr1 v‖ ‖pr2 v‖ :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
          fin_cases i
          · exact le_max_of_le_left (by simpa using norm_le_pi_norm (pr1 v) 0)
          · exact le_max_of_le_left (by simpa using norm_le_pi_norm (pr1 v) 1)
          · exact le_max_of_le_right (by simpa using norm_le_pi_norm (pr2 v) 0)
          · exact le_max_of_le_right (by simpa using norm_le_pi_norm (pr2 v) 1)
      have h1 := sq_norm_le_sqr (pr1 v)
      have h5 : ‖pr2 v‖ ^ 2 = κ * sqr (pr2 (X t)) := by rw [hdev2 t]; exact hκ
      have h6 := sqr_nonneg (pr1 v)
      rcases le_total ‖pr1 v‖ ‖pr2 v‖ with h | h
      · rw [max_eq_right h] at hmax
        nlinarith [norm_nonneg v, norm_nonneg (pr1 v), pow_le_pow_left₀ (norm_nonneg v) hmax 2]
      · rw [max_eq_left h] at hmax
        nlinarith [norm_nonneg v, norm_nonneg (pr2 v), pow_le_pow_left₀ (norm_nonneg v) hmax 2]
  obtain ⟨u, hu, hcu⟩ := exists_angle_seq hω φ 0
  obtain ⟨v, hv, hcv⟩ := exists_angle_seq hω φ (Real.pi / 4)
  have hku : ∀ n, 0 ≤ u n → ‖pr2 (X (u n))‖ ^ 2 = 1 * sqr (pr2 (X (u n))) := by
    intro n hn
    conv_lhs => rw [hpr2 _ hn]
    rw [hnorm, (hcu n).1, (hcu n).2, Real.cos_zero, Real.sin_zero,
      mul_one, mul_zero, abs_zero, max_eq_left (abs_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _), hsq, one_mul]
  have hU : Tendsto (fun n => u n * ‖X (u n) - nsCycle (u n + ψ)‖ ^ (2 * p)) atTop (𝓝 L) := by
    have hlo := hlim.comp hu
    have hhi := (hlim.add (hdiff 1 zero_le_one le_rfl)).comp hu
    rw [add_zero] at hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    filter_upwards [hu.eventually (eventually_ge_atTop 0)] with n hn <;>
    have hk := hku n hn
    · have := (hsqz 1 (u n) hn hk).1
      simpa only [Function.comp_apply, one_mul] using this
    · have := (hsqz 1 (u n) hn hk).2
      simp only [Function.comp_apply, one_mul] at this ⊢
      linarith
  have hk : ∀ n, 0 ≤ v n → ‖pr2 (X (v n))‖ ^ 2 = 1 / 2 * sqr (pr2 (X (v n))) := by
    intro n hn
    conv_lhs => rw [hpr2 _ hn]
    rw [hnorm, (hcv n).1, (hcv n).2, Real.cos_pi_div_four,
      Real.sin_pi_div_four, max_self, abs_of_nonneg (by positivity), mul_pow, hsq,
      div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have he : ∀ t, t * sqr (pr2 (X t)) ^ p / 2 ^ p = t * (1 / 2 * sqr (pr2 (X t))) ^ p :=
    fun t => by rw [mul_pow, one_div_pow]; ring
  have hV : Tendsto (fun n => v n * ‖X (v n) - nsCycle (v n + ψ)‖ ^ (2 * p)) atTop
      (𝓝 (L / 2 ^ p)) := by
    have hlo := (hlim.comp hv).div_const (2 ^ p)
    have hhi := ((hlim.div_const (2 ^ p)).add (hdiff (1 / 2) (by norm_num) (by norm_num))).comp hv
    rw [add_zero] at hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    filter_upwards [hv.eventually (eventually_ge_atTop 0)] with n hn
    · simp only [Function.comp_apply, he]
      exact (hsqz _ (v n) hn (hk n hn)).1
    · have := (hsqz _ (v n) hn (hk n hn)).2
      simp only [Function.comp_apply, he] at this ⊢
      linarith
  have hlo : Tendsto (fun t => t * sqr (pr2 (X t)) ^ p / 2 ^ p) atTop (𝓝 (L / 2 ^ p)) :=
    hlim.div_const _
  have hlowE : ∀ᶠ t in atTop,
      t * sqr (pr2 (X t)) ^ p / 2 ^ p ≤ t * ‖X t - nsCycle (t + ψ)‖ ^ (2 * p) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := hlow t
    rw [pow_mul, hn] at this
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left this ht
  obtain ⟨hls, hli⟩ := limsup_liminf_of_envelope hlo hEuc hlowE
    ((eventually_ge_atTop 0).mono fun t ht => mul_le_mul_of_nonneg_left (hup t) ht)
    hu hv hU hV
  -- the orbital distance lies between `‖z₂‖_∞` and the sup norm of the deviation
  have hd1 : ∀ t, ‖pr2 (X t)‖ ≤ Metric.infDist (X t) (range nsCycle) := fun t =>
    norm_pr2_le_infDist _
  have hd2 : ∀ t, Metric.infDist (X t) (range nsCycle) ≤ ‖X t - nsCycle (t + ψ)‖ := fun t => by
    rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem (mem_range_self _)
  have hd1p : ∀ t, 0 ≤ t → t * (‖pr2 (X t)‖ ^ 2) ^ p ≤
      t * Metric.infDist (X t) (range nsCycle) ^ (2 * p) := fun t ht => by
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
      (pow_le_pow_left₀ (norm_nonneg _) (hd1 t) 2) p) ht
  have hd2p : ∀ t, 0 ≤ t → t * Metric.infDist (X t) (range nsCycle) ^ (2 * p) ≤
      t * ‖X t - nsCycle (t + ψ)‖ ^ (2 * p) := fun t ht =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg (hd2 t) _) ht
  have hDU : Tendsto (fun n => u n * Metric.infDist (X (u n)) (range nsCycle) ^ (2 * p)) atTop
      (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim.comp hu) hU ?_ ?_ <;>
    filter_upwards [hu.eventually (eventually_ge_atTop 0)] with n hn
    · have := hd1p _ hn
      rw [hku n hn, one_mul] at this
      exact this
    · exact hd2p _ hn
  have hDV : Tendsto (fun n => v n * Metric.infDist (X (v n)) (range nsCycle) ^ (2 * p)) atTop
      (𝓝 (L / 2 ^ p)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((hlim.comp hv).div_const (2 ^ p)) hV ?_
      ?_ <;> filter_upwards [hv.eventually (eventually_ge_atTop 0)] with n hn
    · have := hd1p _ hn
      rw [hk n hn, ← he] at this
      exact this
    · exact hd2p _ hn
  have hlowD : ∀ᶠ t in atTop,
      t * sqr (pr2 (X t)) ^ p / 2 ^ p ≤ t * Metric.infDist (X t) (range nsCycle) ^ (2 * p) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := hlowG t _ (hd1 t)
    rw [pow_mul, hn] at this
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left this ht
  obtain ⟨hlsD, hliD⟩ := limsup_liminf_of_envelope hlo hEuc hlowD
    ((eventually_ge_atTop 0).mono fun t ht => (hd2p t ht).trans
      (mul_le_mul_of_nonneg_left (hup t) ht)) hu hv hDU hDV
  have hL0 : 0 < L := one_div_pos.2 (mul_pos (by exact_mod_cast hp) (by linarith))
  have hnolim : ∀ F : ℝ → ℝ, limsup F atTop = L → liminf F atTop = L / 2 ^ p →
      ¬ ∃ M, Tendsto F atTop (𝓝 M) := by
    rintro F hls hli ⟨M, hM⟩
    have e1 := hM.limsup_eq
    have e2 := hM.liminf_eq
    rw [hls] at e1
    rw [hli] at e2
    have h2p : (1 : ℝ) < 2 ^ p := one_lt_pow₀ (by norm_num) (by omega)
    have := div_lt_self hL0 h2p
    linarith
  exact ⟨hls, hli, hnolim _ hls hli, hlsD, hliD, hnolim _ hlsD hliD, ⟨u, hu, hU, hDU⟩,
    ⟨v, hv, hV, hDV⟩⟩

/-- **The transverse coordinate in continuous time**, `p ≥ 1`. Let `X` be a solution on `ℝ` of
`nsField ω c p` cut off outside the ball of radius `6`, with `‖z₁(0)‖ ≤ 6` (sup norm) and
`0 < ‖W X(0)‖ < 1` (`W = nsW`, the Euclidean norm of `z₂`; for instance `X(0) = p₀ + e`,
`‖e‖ < 1/2`, `W e ≠ 0`, or any `|z₁(0)|² ≤ 36`; `‖z₁(0)‖ ≤ 6` says exactly that the solution
starts, hence stays, in the closed ball of radius `6` of the sup norm, where the cut-off is the
identity). It solves `nsField` on `[0, ∞)`
(`NeimarkSackerCyclesReturnMap.isIntegralCurveOn_of_cutoff`), and its transverse coordinate obeys
`d/dt ‖W X‖^{−2p} = −2pc + 2pc ‖W X‖²` (`NeimarkSackerCyclesReturn.inv_sqr_pow_bounds`):
* for every `c` the unit circle is not crossed: `0 < ‖W X(t)‖ < 1` for all `t ≥ 0`
  (`u = 1 − ‖W X‖²` has `u̇ = −2c ‖W X‖^{2p+2} u`, Grönwall,
  `NeimarkSackerCyclesReturn.sqr_lt_one`);
* while `a ≤ c ‖W X‖² ≤ b` on `[0, t]`,
  `‖W X(0)‖^{−2p} − 2pc t + 2pa t ≤ ‖W X(t)‖^{−2p} ≤ ‖W X(0)‖^{−2p} − 2pc t + 2pb t`;
* `c < 0`, **the exact limit**: `t ‖W X(t)‖^{2p} → 1/(2p|c|)`
  (`NeimarkSackerCyclesReturn.tendsto_mul_sqr_pow`), and if `z₁(0) ≠ 0`, for the full deviation
  from the re-phased cycle in the Euclidean norm `‖·‖₂` of `ℝ⁴`,
  `t ‖X(t) − nsCycle(t + arg Z₁(0))‖₂^{2p} → 1/(2p|c|)` (`nsField_euclid_deviation`), and if
  moreover `ω ≠ 0`, in the sup norm and for the orbital distance there is no limit:
  `limsup t ‖X(t) − nsCycle(t + arg Z₁(0))‖^{2p} = limsup t infDist(X(t), range nsCycle)^{2p}
  = 1/(2p|c|)` and the two `liminf` are `1/(2p|c|)/2^p`;
* `c > 0`, **the escape time from every start**: for `0 < ρ < 1`, `‖W X(t)‖ < ρ` as long as
  `2pc t < ‖W X(0)‖^{−2p} − ρ^{−2p}`, and if `‖W X‖ ≤ ρ` on `[0, t]` then
  `2pc (1 − ρ²) t ≤ ‖W X(0)‖^{−2p} − ρ^{−2p}`; if `‖W X(0)‖ < ρ`, **the first exit time**
  `t* = sInf {t ≥ 0 | ‖W X(t)‖ = ρ}` is attained (`‖W X(t*)‖ = ρ`, `‖W X‖ < ρ` on `[0, t*)`) and
  `(‖W X(0)‖^{−2p} − ρ^{−2p})/(2pc) ≤ t* ≤ (‖W X(0)‖^{−2p} − ρ^{−2p})/(2pc(1 − ρ²))`; and
  `‖W X‖` does not decrease: `‖W X(a)‖ ≤ ‖W X(b)‖` for `0 ≤ a ≤ b` (`(|z₂|² − 1)²` does not
  increase, `CriticalCycles.lyapunov_le`, and `‖W X‖ < 1`), so `‖W X‖ ≥ ρ` after `t*`. -/
@[tmio T, powerlib_foundation] theorem nsField_transverse_flow (ω c : ℝ) {p : ℕ} (hp : 1 ≤ p)
    {X : ℝ → Fin 4 → ℝ}
    (hX : ∀ t, HasDerivAt X (LocalField.localField (fun _ => nsField ω c p) 6 0 (X t)) t)
    (h1 : ‖pr1 (X 0)‖ ≤ 6) (h0 : 0 < ‖nsW (X 0)‖) (h2 : ‖nsW (X 0)‖ < 1) :
    (∀ t a b : ℝ, 0 ≤ t → (∀ σ ∈ Icc 0 t, a ≤ c * ‖nsW (X σ)‖ ^ 2 ∧ c * ‖nsW (X σ)‖ ^ 2 ≤ b) →
      (‖nsW (X 0)‖ ^ (2 * p))⁻¹ - p * (2 * c) * t + p * (2 * a) * t ≤
          (‖nsW (X t)‖ ^ (2 * p))⁻¹ ∧
        (‖nsW (X t)‖ ^ (2 * p))⁻¹ ≤
          (‖nsW (X 0)‖ ^ (2 * p))⁻¹ - p * (2 * c) * t + p * (2 * b) * t) ∧
    (∀ t, 0 ≤ t → 0 < ‖nsW (X t)‖ ∧ ‖nsW (X t)‖ < 1) ∧
    (c < 0 → Tendsto (fun t => t * ‖nsW (X t)‖ ^ (2 * p)) atTop (𝓝 (1 / (p * -(2 * c)))) ∧
      (0 < sqr (pr1 (X 0)) → Tendsto (fun t => t * ‖(EuclideanSpace.equiv (Fin 4) ℝ).symm
        (X t - nsCycle (t + Complex.arg (toComplex (pr1 (X 0)))))‖ ^ (2 * p)) atTop
        (𝓝 (1 / (p * -(2 * c)))) ∧
      (ω ≠ 0 →
        limsup (fun t => t * ‖X t - nsCycle (t + Complex.arg (toComplex (pr1 (X 0))))‖ ^ (2 * p))
          atTop = 1 / (p * -(2 * c)) ∧
        liminf (fun t => t * ‖X t - nsCycle (t + Complex.arg (toComplex (pr1 (X 0))))‖ ^ (2 * p))
          atTop = 1 / (p * -(2 * c)) / 2 ^ p ∧
        limsup (fun t => t * Metric.infDist (X t) (range nsCycle) ^ (2 * p)) atTop =
          1 / (p * -(2 * c)) ∧
        liminf (fun t => t * Metric.infDist (X t) (range nsCycle) ^ (2 * p)) atTop =
          1 / (p * -(2 * c)) / 2 ^ p))) ∧
    (0 < c → (∀ a b : ℝ, 0 ≤ a → a ≤ b → ‖nsW (X a)‖ ≤ ‖nsW (X b)‖) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      (∀ t, 0 ≤ t → p * (2 * c) * t < (‖nsW (X 0)‖ ^ (2 * p))⁻¹ - (ρ ^ (2 * p))⁻¹ →
        ‖nsW (X t)‖ < ρ) ∧
      (∀ t, 0 ≤ t → (∀ σ ∈ Icc 0 t, ‖nsW (X σ)‖ ≤ ρ) →
        p * (2 * c) * (1 - ρ ^ 2) * t ≤ (‖nsW (X 0)‖ ^ (2 * p))⁻¹ - (ρ ^ (2 * p))⁻¹) ∧
      (‖nsW (X 0)‖ < ρ → ∃ tₑ, tₑ = sInf {t | 0 ≤ t ∧ ‖nsW (X t)‖ = ρ} ∧ 0 < tₑ ∧
        ‖nsW (X tₑ)‖ = ρ ∧ (∀ t ∈ Ico 0 tₑ, ‖nsW (X t)‖ < ρ) ∧
        (‖nsW (X 0)‖ ^ (2 * p))⁻¹ - (ρ ^ (2 * p))⁻¹ ≤ p * (2 * c) * tₑ ∧
        p * (2 * c) * (1 - ρ ^ 2) * tₑ ≤ (‖nsW (X 0)‖ ^ (2 * p))⁻¹ - (ρ ^ (2 * p))⁻¹)) := by
  have hn : ∀ v : Fin 4 → ℝ, ‖nsW v‖ ^ 2 = sqr (pr2 v) := sq_norm_nsW
  have hnp : ∀ v : Fin 4 → ℝ, ‖nsW v‖ ^ (2 * p) = sqr (pr2 v) ^ p := fun v => by
    rw [pow_mul, hn]
  have hs0 : 0 < sqr (pr2 (X 0)) := by rw [← hn]; positivity
  have hs1 : sqr (pr2 (X 0)) < 1 := by rw [← hn]; nlinarith
  have hXn := (isIntegralCurveOn_of_cutoff ω c p hX hs1).2.2.2.2.2 h1
  have hy := (isIntegralCurveOn_pr hXn).2
  have hg : Continuous (fun s : ℝ => c * s ^ p * (1 - s)) := by fun_prop
  have hbd : ∀ t a b : ℝ, 0 ≤ t →
      (∀ σ ∈ Icc 0 t, a ≤ c * ‖nsW (X σ)‖ ^ 2 ∧ c * ‖nsW (X σ)‖ ^ 2 ≤ b) →
      (‖nsW (X 0)‖ ^ (2 * p))⁻¹ - p * (2 * c) * t + p * (2 * a) * t ≤
          (‖nsW (X t)‖ ^ (2 * p))⁻¹ ∧
        (‖nsW (X t)‖ ^ (2 * p))⁻¹ ≤
          (‖nsW (X 0)‖ ^ (2 * p))⁻¹ - p * (2 * c) * t + p * (2 * b) * t := by
    intro t a b ht hab
    rw [hnp, hnp]
    exact inv_sqr_pow_bounds hy hs0 ht fun σ hσ => by rw [← hn]; exact hab σ hσ
  have hpos : ∀ t, 0 ≤ t → 0 < ‖nsW (X t)‖ := fun t ht => by
    have := sqr_pos hg hy hs0 ht
    rw [← hn] at this
    exact norm_pos_iff.2 fun h => by rw [h] at this; simp at this
  have hlt1 : ∀ t, 0 ≤ t → ‖nsW (X t)‖ < 1 := fun t ht => by
    have h := sqr_lt_one hy hs1 ht
    rw [← hn] at h
    nlinarith [norm_nonneg (nsW (X t))]
  refine ⟨hbd, fun t ht => ⟨hpos t ht, hlt1 t ht⟩, fun hc => ?_,
    fun hc => ⟨fun a b ha hab => ?_, fun ρ hρ0 hρ1 => ?_⟩⟩
  · refine ⟨?_, fun hz => ⟨(nsField_euclid_deviation ω c hp hc hXn hz h0 h2).2.1, fun hω => by
      obtain ⟨e1, e2, -, e4, e5, -⟩ := (nsField_euclid_deviation ω c hp hc hXn hz h0 h2).2.2 hω
      exact ⟨e1, e2, e4, e5⟩⟩⟩
    simp_rw [hnp]
    exact tendsto_mul_sqr_pow hp hc hy hs0 hs1
  · -- `(|z₂|² − 1)²` does not increase from `a` on (`c ≥ 0`), and `|z₂| < 1`: `|z₂|` grows
    have h := lyapunov_le (isIntegralCurveOn_tail hy ha) hasFDerivAt_sqr_sub_one_sq
      (c' := (sqr (pr2 (X (0 + a))) - 1) ^ 2 + 1) (fun z _ => by
        rw [_root_.smul_apply, sqrD_planarField, smul_eq_mul]
        have h0 := sqr_nonneg z
        have := mul_nonneg (mul_nonneg (mul_nonneg hc.le (pow_nonneg h0 p)) h0)
          (sq_nonneg (1 - sqr z))
        nlinarith [this]) (by linarith) (b - a) (by linarith)
    simp only [sub_add_cancel, zero_add] at h
    have hsa : sqr (pr2 (X a)) ≤ 1 := by
      rw [← hn]; nlinarith [norm_nonneg (nsW (X a)), hlt1 a ha]
    have hsb : sqr (pr2 (X a)) ≤ sqr (pr2 (X b)) := by
      by_contra hlt
      nlinarith [not_le.1 hlt]
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, hn, hn]
    exact hsb
  set D := (‖nsW (X 0)‖ ^ (2 * p))⁻¹ - (ρ ^ (2 * p))⁻¹ with hD
  have hA : ∀ t, 0 ≤ t → p * (2 * c) * t < D → ‖nsW (X t)‖ < ρ := by
    intro t ht hlt
    have h := (hbd t 0 (c * 2) ht fun σ hσ => ⟨by positivity, by
      have h3 := sqr_le_two hy hs1 hσ.1
      rw [← hn] at h3
      exact mul_le_mul_of_nonneg_left h3 hc.le⟩).1
    have h4 : (ρ ^ (2 * p))⁻¹ < (‖nsW (X t)‖ ^ (2 * p))⁻¹ := by
      simp only [mul_zero] at h
      linarith
    rw [inv_lt_inv₀ (by positivity) (pow_pos (hpos t ht) _)] at h4
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hρ0.le (by omega)).1 h4
  have hB : ∀ t, 0 ≤ t → (∀ σ ∈ Icc 0 t, ‖nsW (X σ)‖ ≤ ρ) → p * (2 * c) * (1 - ρ ^ 2) * t ≤ D := by
    intro t ht hρ
    have h := (hbd t 0 (c * ρ ^ 2) ht fun σ hσ => ⟨by positivity,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hρ σ hσ) 2) hc.le⟩).2
    have h4 : (ρ ^ (2 * p))⁻¹ ≤ (‖nsW (X t)‖ ^ (2 * p))⁻¹ := by
      rw [inv_le_inv₀ (pow_pos hρ0 _) (pow_pos (hpos t ht) _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hρ t ⟨ht, le_rfl⟩) _
    nlinarith
  refine ⟨hA, hB, fun hlt => ?_⟩
  -- the first exit time from the disc `‖W X‖ < ρ`
  have hf : Continuous fun t => ‖nsW (X t)‖ :=
    (nsW.continuous.comp (continuous_iff_continuousAt.2 fun t => (hX t).continuousAt)).norm
  set S := {t : ℝ | 0 ≤ t ∧ ‖nsW (X t)‖ = ρ} with hS
  -- every time with `‖W X‖ ≥ ρ` is preceded by a time of `S`
  have hivt : ∀ t, 0 ≤ t → ρ ≤ ‖nsW (X t)‖ → ∃ t' ∈ S, t' ≤ t := by
    intro t ht hge
    obtain ⟨t', ht', he⟩ := intermediate_value_Icc ht hf.continuousOn ⟨hlt.le, hge⟩
    exact ⟨t', ⟨ht'.1, he⟩, ht'.2⟩
  have hp2 : 0 < p * (2 * c) * (1 - ρ ^ 2) := mul_pos (mul_pos (by exact_mod_cast hp) (by
    linarith)) (by nlinarith)
  have hne : S.Nonempty := by
    set T := D / (p * (2 * c) * (1 - ρ ^ 2)) + 1 with hT
    have hD0 : 0 < D := by
      rw [hD, sub_pos, inv_lt_inv₀ (pow_pos hρ0 _) (pow_pos h0 _)]
      exact pow_lt_pow_left₀ hlt (norm_nonneg _) (by omega)
    have hT0 : 0 ≤ T := by positivity
    by_contra hS0
    have hle : ∀ σ ∈ Icc 0 T, ‖nsW (X σ)‖ ≤ ρ := fun σ hσ => by
      by_contra hgt
      obtain ⟨t', ht', -⟩ := hivt σ hσ.1 (not_le.1 hgt).le
      exact hS0 ⟨t', ht'⟩
    have h := hB T hT0 hle
    rw [hT, mul_add, mul_div_cancel₀ _ hp2.ne'] at h
    linarith
  have hcl : IsClosed S := isClosed_Ici.inter (isClosed_eq hf continuous_const)
  have hmem : sInf S ∈ S := hcl.csInf_mem hne ⟨0, fun t ht => ht.1⟩
  have hbelow : ∀ t ∈ Ico 0 (sInf S), ‖nsW (X t)‖ < ρ := fun t ht => by
    by_contra hge
    obtain ⟨t', ht', ht't⟩ := hivt t ht.1 (not_lt.1 hge)
    exact absurd ((csInf_le ⟨0, fun t ht => ht.1⟩ ht').trans ht't) (not_le.2 ht.2)
  have hpos' : 0 < sInf S := lt_of_le_of_ne hmem.1 fun h => by
    have := hmem.2; rw [← h] at this; linarith
  refine ⟨sInf S, rfl, hpos', hmem.2, hbelow, ?_, hB _ hmem.1 fun σ hσ => ?_⟩
  · by_contra hgt
    exact absurd (hA _ hmem.1 (not_le.1 hgt)) (by rw [hmem.2]; exact lt_irrefl ρ)
  · rcases hσ.2.lt_or_eq with h | h
    · exact (hbelow σ ⟨hσ.1, h⟩).le
    · rw [h, hmem.2]

/-- **The first exit time against the returns** (`c > 0`). Let `ξ = p₀ + V x + y x`
(`W ∘ y = 0`, `‖y x‖ ≤ c_y ‖x‖`, `s (‖V‖ + |c_y| + 1) ≤ 1/2`, `0 < ‖x‖`, `s < 1`), let the
returns `Πⁱ ξ` of a cut-off solution `X` from `ξ` be `X(τ₀ + 2πi)` (`Πⁱ⁺¹ ξ`, `i < T`,
`|τ₀ − 2π| < π`), with transverse coordinate in the disc of radius `s` for `i < T` and out of the
punctured disc at `i = T`. Then `‖V x + y x‖ < s (‖V‖ + |c_y| + 1)`, the first exit time `t*` of
`‖W X‖` from the disc of radius `s` (`nsField_transverse_flow`) exists, has its two-sided bounds,
and
`t* ≤ t_e < t* + max(2π, τ₀)` for `t_e = τ₀ + 2π(T − 1)`: the exit read at the returns lags `t*`
by less than `2π` if `T ≥ 2` (the previous return `τ₀ + 2π(T − 2)` lies before `t*`) and by
less than `τ₀` if `T = 1` (`t* > 0`); for `T = 1` the lag is at least
`τ₀ − (‖x‖^{−2p} − s^{−2p})/(2pc(1 − s²))`, so it exceeds `2π` when `τ₀` exceeds `2π` by more
than the upper bound of `t*`. -/
@[tmio T, powerlib_foundation] private theorem exit_of_returns {ω c : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hc : 0 < c) {y : ℝ² → Fin 4 → ℝ} (hWy : ∀ x, nsW (y x) = 0) {x : ℝ²} {cy s τ₀ : ℝ}
    (hx0 : x ≠ 0) (hyx : ‖y x‖ ≤ cy * ‖x‖) (hsr : s * (‖nsV‖ + |cy| + 1) ≤ 1 / 2) (hs1 : s < 1)
    {F : (Fin 4 → ℝ) → Fin 4 → ℝ} {T : ℕ} (hT0 : 0 < T) (hτ : |τ₀ - 2 * Real.pi| < Real.pi)
    (hT : ∀ i < T, nsW (F^[i] (nsCycle 0 + (nsV x + y x)) - nsCycle 0) ≠ 0 ∧
      ‖nsW (F^[i] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)‖ < s)
    (hTn : ¬ (nsW (F^[T] (nsCycle 0 + (nsV x + y x)) - nsCycle 0) ≠ 0 ∧
      ‖nsW (F^[T] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)‖ < s))
    {X : ℝ → Fin 4 → ℝ}
    (hX : ∀ t, HasDerivAt X (LocalField.localField (fun _ => nsField ω c p) 6 0 (X t)) t)
    (hX0 : X 0 = nsCycle 0 + (nsV x + y x))
    (hXk : ∀ i < T, F^[i + 1] (nsCycle 0 + (nsV x + y x)) = X (τ₀ + 2 * Real.pi * i)) :
    ‖nsV x + y x‖ < s * (‖nsV‖ + |cy| + 1) ∧
    ∃ tₑ, tₑ = sInf {t | 0 ≤ t ∧ ‖nsW (X t)‖ = s} ∧ 0 < tₑ ∧ ‖nsW (X tₑ)‖ = s ∧
      (∀ t ∈ Ico 0 tₑ, ‖nsW (X t)‖ < s) ∧
      (‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹ ≤ p * (2 * c) * tₑ ∧
      p * (2 * c) * (1 - s ^ 2) * tₑ ≤ (‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹ ∧
      tₑ ≤ τ₀ + 2 * Real.pi * (T - 1) ∧
      τ₀ + 2 * Real.pi * (T - 1) < tₑ + max (2 * Real.pi) τ₀ ∧
      (2 ≤ T → τ₀ + 2 * Real.pi * (T - 1) < tₑ + 2 * Real.pi) ∧
      (T = 1 → τ₀ - ((‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹) / (p * (2 * c) * (1 - s ^ 2)) ≤
        τ₀ + 2 * Real.pi * (T - 1) - tₑ) := by
  set ξ := nsCycle 0 + (nsV x + y x) with hξ
  have hW0 : nsW (nsCycle 0) = 0 := by
    ext i; fin_cases i <;> simp [nsW, nsCycle, NeimarkSackerCycles.join]
  have hWs : ∀ η, nsW (η - nsCycle 0) = nsW η := fun η => by rw [map_sub, hW0, sub_zero]
  simp only [hWs] at hT hTn
  have hξx : nsW (X 0) = x := by rw [hX0, hξ, map_add, map_add, hW0, nsW_nsV, hWy]; simp
  have hxs : ‖x‖ < s := by
    have := (hT 0 hT0).2; rwa [Function.iterate_zero_apply, ← hX0, hξx] at this
  have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hs0 : 0 < s := hxp.trans hxs
  -- `|z₁(0)|² ≤ 5`: `‖V x + y x‖ < s (‖V‖ + |c_y| + 1) ≤ 1/2`
  have he' : ‖nsV x + y x‖ < s * (‖nsV‖ + |cy| + 1) := by
    have h3 := nsV.le_opNorm x
    have h4 : cy * ‖x‖ ≤ |cy| * ‖x‖ := mul_le_mul_of_nonneg_right (le_abs_self _) hxp.le
    have h5 : (‖nsV‖ + |cy|) * ‖x‖ ≤ (‖nsV‖ + |cy|) * s :=
      mul_le_mul_of_nonneg_left hxs.le (by positivity)
    nlinarith [norm_add_le (nsV x) (y x)]
  have he : ‖nsV x + y x‖ < 1 / 2 := he'.trans_le hsr
  have h1 : sqr (pr1 (X 0)) ≤ 5 := by
    have e0 := abs_lt.1 (((Real.norm_eq_abs _).symm.trans_le
      (norm_le_pi_norm (nsV x + y x) 0)).trans_lt he)
    have e1 := abs_lt.1 (((Real.norm_eq_abs _).symm.trans_le
      (norm_le_pi_norm (nsV x + y x) 1)).trans_lt he)
    have h0 : X 0 0 = 1 + (nsV x + y x) 0 := by
      rw [hX0, hξ]; simp [nsCycle, NeimarkSackerCycles.join, unitCycle]
    have h1' : X 0 1 = (nsV x + y x) 1 := by
      rw [hX0, hξ]; simp [nsCycle, NeimarkSackerCycles.join, unitCycle]
    simp only [sqr, pr1_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h0, h1']
    nlinarith
  have h1n : ‖pr1 (X 0)‖ ≤ 6 :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 6) two_ne_zero).1
      ((sq_norm_le_sqr _).trans (h1.trans (by norm_num)))
  obtain ⟨hmono, hρ⟩ := (nsField_transverse_flow ω c hp hX h1n
    (by rw [hξx]; exact hxp)
    (by rw [hξx]; exact hxs.trans hs1)).2.2.2 hc
  obtain ⟨tₑ, htₑ, htₑ0, htₑs, hbelow, hlo, hhi⟩ :=
    (hρ s hs0 hs1).2.2 (by rw [hξx]; exact hxs)
  rw [hξx] at hlo hhi
  have hτ0 : Real.pi < τ₀ := by linarith [(abs_lt.1 hτ).1]
  have hpi := Real.pi_pos
  have hpos : ∀ t, 0 ≤ t → 0 < ‖nsW (X t)‖ := fun t ht => lt_of_lt_of_le (by rwa [hξx])
    (hmono 0 t le_rfl ht)
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  have hk : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
  rw [hk]
  refine ⟨he', tₑ, htₑ, htₑ0, htₑs, hbelow, hlo, hhi, ?_, ?_⟩
  · -- the exit at the returns is not before `t*`
    by_contra h
    have hte : 0 ≤ τ₀ + 2 * Real.pi * k := add_nonneg (by linarith) (by positivity)
    have h2 := hbelow _ ⟨hte, not_le.1 h⟩
    have h3 := hpos _ hte
    rw [← hXk k (by omega)] at h2 h3
    exact hTn ⟨norm_pos_iff.1 h3, h2⟩
  · -- the previous return is before `t*`, as `‖W X‖` does not decrease after `t*`
    have hprev : ∀ θ, 0 ≤ θ → ‖nsW (X θ)‖ < s → θ < tₑ := fun θ hθ hθs => by
      by_contra h
      have := hmono tₑ θ htₑ0.le (not_lt.1 h)
      rw [htₑs] at this; linarith
    rcases k with _ | k
    · -- `T = 1`: `t_e = τ₀` and `0 < t* ≤ (‖x‖^{−2p} − s^{−2p})/(2pc(1 − s²))`
      have := hprev 0 le_rfl (by rw [hξx]; exact hxs)
      have hd : 0 < (p : ℝ) * (2 * c) * (1 - s ^ 2) :=
        mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < p)) (by linarith)) (by nlinarith)
      have hup : tₑ ≤ ((‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹) / (p * (2 * c) * (1 - s ^ 2)) :=
        (le_div_iff₀ hd).2 (by linarith)
      refine ⟨by push_cast; linarith [le_max_right (2 * Real.pi) τ₀], fun h2 => by omega,
        fun _ => ?_⟩
      push_cast; linarith
    · -- `T ≥ 2`: the previous return is at `t_e − 2π`, before `t*`
      have h2 := (hT (k + 1) (by omega)).2
      rw [hXk k (by omega)] at h2
      have := hprev _ (add_nonneg (by linarith) (by positivity)) h2
      exact ⟨by push_cast; linarith [le_max_left (2 * Real.pi) τ₀],
        fun _ => by push_cast; linarith, fun h => by omega⟩

/-- **The plane in continuous time.** If the returns `Πᵏ ξ = p₀ + V xₖ` stay on the plane in the
ball where the return time to the section is `2π`, and `k ‖xₖ‖^{2p} → L > 0`, then every solution
`X` on `ℝ` from `ξ` has `Πᵏ ξ = X(2πk)`, and for some `A > 0`, `B` and all large `k`,
`A ≤ s ‖X(s) − x_*(s − 2πk)‖^{2p} ≤ B` and `s dist(X(s), x_*(ℝ))^{2p} ≤ B` on
`[2πk, 2π(k + 1)]` (`ReturnRate.rate_between_returns`). -/
@[tmio T, powerlib_foundation] private theorem plane_flow {f : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {K : NNReal} (hK : LipschitzWith K f) {τ : (Fin 4 → ℝ) → ℝ} {r : ℝ}
    (hsec : ∀ ξ, ‖ξ - nsCycle 0‖ < r → ξ 1 = 0 → τ ξ = 2 * Real.pi)
    (hxs : ∀ t, HasDerivAt nsCycle (f (nsCycle t)) t) {xk : ℕ → ℝ²} {ξ : Fin 4 → ℝ}
    (horb : ∀ k, (poincareMap hK τ)^[k] ξ = nsCycle 0 + nsV (xk k))
    (hsmall : ∀ k, ‖nsV (xk k)‖ < r) {p : ℕ} {L : ℝ} (hL0 : 0 < L)
    (htk : Tendsto (fun k : ℕ => (k : ℝ) * ‖xk k‖ ^ (2 * p)) atTop (𝓝 L))
    {X : ℝ → Fin 4 → ℝ} (hX : ∀ t, HasDerivAt X (f (X t)) t) (hX0 : X 0 = ξ) :
    (∀ k : ℕ, (poincareMap hK τ)^[k] ξ = X (2 * Real.pi * k)) ∧
    ∃ A B : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop,
      ∀ s ∈ Icc (2 * Real.pi * k) (2 * Real.pi * (k + 1)),
        A ≤ s * ‖X s - nsCycle (s - 2 * Real.pi * k)‖ ^ (2 * p) ∧
        s * ‖X s - nsCycle (s - 2 * Real.pi * k)‖ ^ (2 * p) ≤ B ∧
        s * Metric.infDist (X s) (range nsCycle) ^ (2 * p) ≤ B := by
  set F := poincareMap hK τ with hFdef
  have hp0 : nsCycle 0 = ![1, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [nsCycle, NeimarkSackerCycles.join, unitCycle]
  have hVn : ∀ x : ℝ², ‖nsV x‖ ≤ ‖x‖ := fun x => by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
    have h0 := PiLp.norm_apply_le x 0
    have h1 := PiLp.norm_apply_le x 1
    fin_cases i <;> simp [nsV_apply] <;> assumption
  -- the returns are the flow at the times `2πk`
  have hXk : ∀ k : ℕ, F^[k] ξ = X (2 * Real.pi * k) := by
    intro k
    induction k with
    | zero => rw [Function.iterate_zero_apply, Nat.cast_zero, mul_zero, hX0]
    | succ k ih =>
      set η := X (2 * Real.pi * k) with hη
      have hηr : ‖η - nsCycle 0‖ < r := by
        rw [← ih, horb, add_sub_cancel_left]; exact hsmall k
      have hη1 : η 1 = 0 := by rw [← ih, horb]; simp [hp0, nsV_apply]
      have hτη := hsec η hηr hη1
      have hint : IsIntegralCurveOn (fun t => X (2 * Real.pi * k + t))
          (fun _ => f) (Ici 0) :=
        fun t _ => ((hX (2 * Real.pi * k + t)).comp_const_add _ _).hasDerivWithinAt
      have h := poincareMap_eq hK τ hint (by
        simp only [add_zero]; rw [← hη, hτη]; positivity)
      simp only [add_zero] at h
      rw [Function.iterate_succ_apply', ih]
      calc F η = X (2 * Real.pi * k + τ η) := h
        _ = X (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) := by rw [hτη]; congr 1; push_cast; ring
  refine ⟨hXk, ?_⟩
  -- the rate of the full deviation at the returns
  set G := ‖nsW‖ ^ (2 * p) + 1 with hG
  have hG0 : 0 < G := by positivity
  have hrate : ∀ᶠ k : ℕ in atTop,
      L / 2 / G ≤ k * ‖X (2 * Real.pi * k) - nsCycle 0‖ ^ (2 * p) ∧
        (k : ℝ) * ‖X (2 * Real.pi * k) - nsCycle 0‖ ^ (2 * p) ≤ 2 * L := by
    filter_upwards [htk.eventually (Ioo_mem_nhds (by linarith : L / 2 < L)
      (by linarith : L < 2 * L))] with k hk
    rw [← hXk, horb, add_sub_cancel_left]
    have hk' : L / 2 < k * ‖xk k‖ ^ (2 * p) ∧ (k : ℝ) * ‖xk k‖ ^ (2 * p) < 2 * L := by
      simpa only [Set.mem_Ioo] using hk
    set w := xk k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hup : ‖nsV w‖ ^ (2 * p) ≤ ‖w‖ ^ (2 * p) :=
      pow_le_pow_left₀ (norm_nonneg _) (hVn w) _
    have hlo : ‖w‖ ^ (2 * p) ≤ G * ‖nsV w‖ ^ (2 * p) := by
      have h1 : ‖w‖ ≤ ‖nsW‖ * ‖nsV w‖ := by
        have := nsW.le_opNorm (nsV w); rwa [nsW_nsV] at this
      calc ‖w‖ ^ (2 * p) ≤ (‖nsW‖ * ‖nsV w‖) ^ (2 * p) :=
            pow_le_pow_left₀ (norm_nonneg _) h1 _
        _ = ‖nsW‖ ^ (2 * p) * ‖nsV w‖ ^ (2 * p) := mul_pow _ _ _
        _ ≤ G * ‖nsV w‖ ^ (2 * p) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hG0]
      nlinarith [hk'.1, mul_le_mul_of_nonneg_left hlo hk0]
    · nlinarith [hk'.2, mul_le_mul_of_nonneg_left hup hk0]
  have hev' := ReturnRate.rate_between_returns hK hX hxs
    (t := fun k : ℕ => 2 * Real.pi * k) Real.two_pi_pos (fun k => by
      have e : 2 * Real.pi * ((k + 1 : ℕ) : ℝ) - 2 * Real.pi * k = 2 * Real.pi := by
        push_cast; ring
      exact ⟨e.ge, e.le⟩) (by positivity) hrate
  refine ⟨_, _, by positivity, hev'.mono fun k hk s hs => hk s ?_⟩
  simpa [Nat.cast_succ] using hs

/-- **The escape on the invariant plane** (`c > 0`). Let the return time be `2π` on the section
near `p₀`, the plane `p₀ + V x` invariant for `Π`, and the planar return map
`Π_p(w) = W(Π(p₀ + V w) − p₀)` leave the punctured disc of radius `s` from `x`
(`0 < ‖x‖ < s`, `s ≤ r`, `s (‖V‖ + 1) ≤ 1/2`). Then the returns `Πⁱ(p₀ + V x)` leave it
too; at every exit time `T` of the returns, the planar orbit has the same prefix, and up to the
exit the returns stay on the plane;
`τ(p₀ + V x) = 2π`, and every solution `X` on `ℝ` of the cut-off field from `p₀ + V x` has
`Πⁱ(p₀ + V x) = X(2πi)` up to `T`, the first exit time `t*` of `‖W X‖` from the disc
(`nsField_transverse_flow`) satisfies `t* ≤ 2πT < t* + 2π`, i.e. `T = ⌈t*/(2π)⌉`, for every
`T`, also `T = 1` (`exit_of_returns` with `y = 0`, `τ₀ = 2π`), so its two bounds give
`‖x‖^{−2p} − s^{−2p} ≤ 4πpc T` and `4πpc (1 − s²)(T − 1) < ‖x‖^{−2p} − s^{−2p}`, stated
without `X` (a solution on `ℝ` exists, `Dynamics.exists_global_solution`, the cut-off field
being globally Lipschitz), as are `T > 0` and `τ(p₀ + V x) = 2π`; and between the returns
before the exit the deviation from the cycle, `‖X(u) − x_*(u)‖` on `[2πi, 2π(i + 1)]`, `i < T`
(the re-phased cycle `x_*(u − 2πi)` is `x_*(u)`, `x_*` being `2π`-periodic), is comparable to
the transverse coordinate `‖W(Πⁱ(p₀ + V x) − p₀)‖` of the last return (`flight_bounds`,
`G = e^{3πK} (‖V‖ + 1) (‖W‖ + 1)`). -/
@[tmio T, powerlib_foundation] private theorem plane_escape {ω c : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hc : 0 < c) {K : NNReal}
    (hK : LipschitzWith K (LocalField.localField (fun _ => nsField ω c p) 6 0))
    {τ : (Fin 4 → ℝ) → ℝ} {r : ℝ}
    (hsec : ∀ ξ, ‖ξ - nsCycle 0‖ < r → ξ 1 = 0 → τ ξ = 2 * Real.pi)
    (hplane : ∀ x : ℝ², ‖nsV x‖ < r → poincareMap hK τ (nsCycle 0 + nsV x) =
      nsCycle 0 + nsV (nsW (poincareMap hK τ (nsCycle 0 + nsV x))))
    (hxc : ∀ t, HasDerivAt nsCycle
      (LocalField.localField (fun _ => nsField ω c p) 6 0 (nsCycle t)) t)
    {s : ℝ} (hsr : s ≤ r) (hs12 : s * (‖nsV‖ + 1) ≤ 1 / 2) {x : ℝ²} (hx0 : x ≠ 0)
    (hxs : ‖x‖ < s)
    (hesc : ∃ T : ℕ,
        (∀ j < T, (fun w : ℝ² => nsW (poincareMap hK τ (nsCycle 0 + nsV w) - nsCycle 0))^[j] x ≠
            0 ∧
          ‖(fun w : ℝ² => nsW (poincareMap hK τ (nsCycle 0 + nsV w) - nsCycle 0))^[j] x‖ < s) ∧
        ¬ ((fun w : ℝ² => nsW (poincareMap hK τ (nsCycle 0 + nsV w) - nsCycle 0))^[T] x ≠ 0 ∧
          ‖(fun w : ℝ² => nsW (poincareMap hK τ (nsCycle 0 + nsV w) - nsCycle 0))^[T] x‖ < s)) :
    (∃ T : ℕ,
      (∀ i < T, nsW ((poincareMap hK τ)^[i] (nsCycle 0 + nsV x) - nsCycle 0) ≠ 0 ∧
        ‖nsW ((poincareMap hK τ)^[i] (nsCycle 0 + nsV x) - nsCycle 0)‖ < s) ∧
      ¬ (nsW ((poincareMap hK τ)^[T] (nsCycle 0 + nsV x) - nsCycle 0) ≠ 0 ∧
        ‖nsW ((poincareMap hK τ)^[T] (nsCycle 0 + nsV x) - nsCycle 0)‖ < s)) ∧
    ∀ T : ℕ,
      (∀ i < T, nsW ((poincareMap hK τ)^[i] (nsCycle 0 + nsV x) - nsCycle 0) ≠ 0 ∧
        ‖nsW ((poincareMap hK τ)^[i] (nsCycle 0 + nsV x) - nsCycle 0)‖ < s) →
      ¬ (nsW ((poincareMap hK τ)^[T] (nsCycle 0 + nsV x) - nsCycle 0) ≠ 0 ∧
        ‖nsW ((poincareMap hK τ)^[T] (nsCycle 0 + nsV x) - nsCycle 0)‖ < s) →
      (∀ i ≤ T, (poincareMap hK τ)^[i] (nsCycle 0 + nsV x) =
        nsCycle 0 + nsV (nsW ((poincareMap hK τ)^[i] (nsCycle 0 + nsV x) - nsCycle 0))) ∧
      0 < T ∧ τ (nsCycle 0 + nsV x) = 2 * Real.pi ∧
      (‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹ ≤ p * (4 * Real.pi * c) * T ∧
      p * (4 * Real.pi * c) * (1 - s ^ 2) * (T - 1) < (‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹ ∧
      ∀ X : ℝ → Fin 4 → ℝ,
        (∀ t, HasDerivAt X (LocalField.localField (fun _ => nsField ω c p) 6 0 (X t)) t) →
        X 0 = nsCycle 0 + nsV x →
        (∀ i ≤ T, (poincareMap hK τ)^[i] (nsCycle 0 + nsV x) = X (2 * Real.pi * i)) ∧
        (∃ tₑ, tₑ = sInf {t | 0 ≤ t ∧ ‖nsW (X t)‖ = s} ∧ 0 < tₑ ∧ ‖nsW (X tₑ)‖ = s ∧
          (∀ t ∈ Ico 0 tₑ, ‖nsW (X t)‖ < s) ∧
          (‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹ ≤ p * (2 * c) * tₑ ∧
          p * (2 * c) * (1 - s ^ 2) * tₑ ≤ (‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹ ∧
          tₑ ≤ 2 * Real.pi * T ∧ 2 * Real.pi * T < tₑ + 2 * Real.pi ∧
          T = ⌈tₑ / (2 * Real.pi)⌉₊) ∧
        ∀ i < T, ∀ u ∈ Icc (2 * Real.pi * i) (2 * Real.pi * (i + 1)),
          ‖nsW ((poincareMap hK τ)^[i] (nsCycle 0 + nsV x) - nsCycle 0)‖ ≤
            Real.exp (K * (3 * Real.pi)) * (‖nsV‖ + 1) * (‖nsW‖ + 1) * ‖X u - nsCycle u‖ ∧
          ‖X u - nsCycle u‖ ≤
            Real.exp (K * (3 * Real.pi)) * (‖nsV‖ + 1) * (‖nsW‖ + 1) *
              ‖nsW ((poincareMap hK τ)^[i] (nsCycle 0 + nsV x) - nsCycle 0)‖ := by
  set F := poincareMap hK τ with hFdef
  set Fp : ℝ² → ℝ² := fun w => nsW (F (nsCycle 0 + nsV w) - nsCycle 0) with hFpdef
  set ξ := nsCycle 0 + nsV x with hξ
  have hp0 : nsCycle 0 = ![1, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [nsCycle, NeimarkSackerCycles.join, unitCycle]
  have hWp : nsW (nsCycle 0) = 0 := by ext i; fin_cases i <;> simp [nsW, hp0]
  have hVn : ∀ x : ℝ², ‖nsV x‖ ≤ ‖x‖ := fun x => by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
    have h0 := PiLp.norm_apply_le x 0
    have h1 := PiLp.norm_apply_le x 1
    fin_cases i <;> simp [nsV_apply] <;> assumption
  have hs0 : 0 < s := (norm_nonneg x).trans_lt hxs
  have hs1 : s < 1 := (le_mul_of_one_le_right hs0.le (le_add_of_nonneg_left
    (norm_nonneg _))).trans_lt (hs12.trans_lt (by norm_num))
  -- while the planar orbit is in the disc, the returns are on the plane
  have key : ∀ i, (∀ l < i, ‖Fp^[l] x‖ < s) → F^[i] ξ = nsCycle 0 + nsV (Fp^[i] x) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hl
      have hr : ‖nsV (Fp^[i] x)‖ < r := ((hVn _).trans_lt (hl i (by omega))).trans_le hsr
      rw [Function.iterate_succ_apply', ih fun l hl' => hl l (by omega), hplane _ hr,
        Function.iterate_succ_apply']
      show _ = nsCycle 0 + nsV (nsW (F (nsCycle 0 + nsV (Fp^[i] x)) - nsCycle 0))
      rw [map_sub nsW, hWp, sub_zero]
  have hWk : ∀ i, (∀ l < i, ‖Fp^[l] x‖ < s) → nsW (F^[i] ξ - nsCycle 0) = Fp^[i] x :=
    fun i hi => by rw [key i hi, add_sub_cancel_left, nsW_nsV]
  refine ⟨?_, fun T hT hTn => ?_⟩
  · obtain ⟨T, hT, hTn⟩ := hesc
    have hpre : ∀ i ≤ T, ∀ l < i, ‖Fp^[l] x‖ < s := fun i hi l hl => (hT l (by omega)).2
    refine ⟨T, fun i hi => ?_, ?_⟩
    · rw [hWk i (hpre i hi.le)]; exact hT i hi
    · rw [hWk T (hpre T le_rfl)]; exact hTn
  -- an exit of the returns is an exit of the planar orbit
  have hpre : ∀ i, i ≤ T → ∀ l < i, ‖Fp^[l] x‖ < s := by
    intro i
    induction i with
    | zero => intro _ l hl; exact absurd hl (Nat.not_lt_zero _)
    | succ i ih =>
      intro hi l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
      · exact ih (by omega) l hl
      · subst hl
        have := (hT l (by omega)).2
        rwa [hWk l (ih (by omega))] at this
  have hpl : ∀ i ≤ T, F^[i] ξ = nsCycle 0 + nsV (nsW (F^[i] ξ - nsCycle 0)) := fun i hi => by
    rw [hWk i (hpre i hi)]; exact key i (hpre i hi)
  have hT0 : 0 < T := by
    refine Nat.pos_of_ne_zero fun h0 => hTn ?_
    rw [h0, Function.iterate_zero_apply, hξ, add_sub_cancel_left, nsW_nsV]
    exact ⟨hx0, hxs⟩
  have hsmall : ∀ i < T, ‖F^[i] ξ - nsCycle 0‖ < r := fun i hi => by
    rw [hpl i hi.le, add_sub_cancel_left]
    exact ((hVn _).trans_lt (hT i hi).2).trans_le hsr
  have hτξ : τ ξ = 2 * Real.pi :=
    hsec ξ (by simpa using hsmall 0 hT0) (by simp [hξ, hp0, nsV_apply])
  suffices hall : ∀ X : ℝ → Fin 4 → ℝ,
      (∀ t, HasDerivAt X (LocalField.localField (fun _ => nsField ω c p) 6 0 (X t)) t) →
      X 0 = ξ →
      ((‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹ ≤ p * (4 * Real.pi * c) * T ∧
        p * (4 * Real.pi * c) * (1 - s ^ 2) * (T - 1) <
          (‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹) ∧
      (∀ i ≤ T, F^[i] ξ = X (2 * Real.pi * i)) ∧
      (∃ tₑ, tₑ = sInf {t | 0 ≤ t ∧ ‖nsW (X t)‖ = s} ∧ 0 < tₑ ∧ ‖nsW (X tₑ)‖ = s ∧
        (∀ t ∈ Ico 0 tₑ, ‖nsW (X t)‖ < s) ∧
        (‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹ ≤ p * (2 * c) * tₑ ∧
        p * (2 * c) * (1 - s ^ 2) * tₑ ≤ (‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹ ∧
        tₑ ≤ 2 * Real.pi * T ∧ 2 * Real.pi * T < tₑ + 2 * Real.pi ∧
        T = ⌈tₑ / (2 * Real.pi)⌉₊) ∧
      ∀ i < T, ∀ u ∈ Icc (2 * Real.pi * i) (2 * Real.pi * (i + 1)),
        ‖nsW (F^[i] ξ - nsCycle 0)‖ ≤
          Real.exp (K * (3 * Real.pi)) * (‖nsV‖ + 1) * (‖nsW‖ + 1) * ‖X u - nsCycle u‖ ∧
        ‖X u - nsCycle u‖ ≤
          Real.exp (K * (3 * Real.pi)) * (‖nsV‖ + 1) * (‖nsW‖ + 1) * ‖nsW (F^[i] ξ - nsCycle 0)‖ by
    -- the exact discrete bounds do not depend on the solution: one exists on `ℝ`
    obtain ⟨X₀, hX₀0, hX₀⟩ := Dynamics.exists_global_solution
      (f := fun _ => LocalField.localField (fun _ => nsField ω c p) 6 0)
      (hK.continuous.comp continuous_snd) (fun _ => hK) 0 ξ
    obtain ⟨⟨d1, d2⟩, -⟩ := hall X₀ hX₀ hX₀0
    refine ⟨hpl, hT0, hτξ, d1, d2, fun X hX hX0 => ?_⟩
    obtain ⟨-, h⟩ := hall X hX hX0
    exact h
  intro X hX hX0
  -- up to the exit the returns are the flow at `2πi`
  have hXi : ∀ i ≤ T, F^[i] ξ = X (2 * Real.pi * i) := by
    intro i
    induction i with
    | zero => intro _; rw [Function.iterate_zero_apply, Nat.cast_zero, mul_zero, hX0]
    | succ i ih =>
      intro hi
      have h2 := ih (by omega)
      set η := X (2 * Real.pi * i) with hη
      have hηr : ‖η - nsCycle 0‖ < r := by rw [← h2]; exact hsmall i (by omega)
      have hη1 : η 1 = 0 := by rw [← h2, hpl i (by omega)]; simp [hp0, nsV_apply]
      have hτη := hsec η hηr hη1
      have hint : IsIntegralCurveOn (fun t => X (2 * Real.pi * i + t))
          (fun _ => LocalField.localField (fun _ => nsField ω c p) 6 0) (Ici 0) :=
        fun t _ => ((hX (2 * Real.pi * i + t)).comp_const_add _ _).hasDerivWithinAt
      have h := poincareMap_eq hK τ hint (by
        simp only [add_zero]; rw [← hη, hτη]; positivity)
      simp only [add_zero] at h
      rw [Function.iterate_succ_apply', h2]
      calc F η = X (2 * Real.pi * i + τ η) := h
        _ = X (2 * Real.pi * ((i + 1 : ℕ) : ℝ)) := by rw [hτη]; congr 1; push_cast; ring
  -- the first exit time against the returns (`y = 0`, `τ₀ = 2π`)
  have hy : ‖(fun _ : ℝ² => (0 : Fin 4 → ℝ)) x‖ ≤ 0 * ‖x‖ := by simp
  have hsub : nsCycle 0 + (nsV x + (fun _ : ℝ² => (0 : Fin 4 → ℝ)) x) = ξ := by simp [hξ]
  obtain ⟨-, tₑ, q1, q2, q3, q4, q5, q6, q7, q8, -⟩ := exit_of_returns hp hc
    (y := fun _ => 0) (fun _ => map_zero nsW) (τ₀ := 2 * Real.pi) hx0 hy
    (by simpa using hs12) hs1 hT0 (by simp only [sub_self, abs_zero]; exact Real.pi_pos)
    (by rw [hsub]; exact hT) (by rw [hsub]; exact hTn) hX (by rw [hsub]; exact hX0)
    (fun i hi => by
      rw [hsub, hXi (i + 1) (by omega)]
      congr 1; push_cast; ring)
  rw [max_self] at q8
  have hlo : tₑ ≤ 2 * Real.pi * T := by linarith
  have hhi : 2 * Real.pi * T < tₑ + 2 * Real.pi := by linarith
  -- `T = ⌈t*/(2π)⌉`, and the bounds of `t*` read at the exit index, without `ε`
  have hceil : T = ⌈tₑ / (2 * Real.pi)⌉₊ := by
    refine ((Nat.ceil_eq_iff hT0.ne').2 ⟨?_, ?_⟩).symm
    · rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one, lt_div_iff₀ Real.two_pi_pos]
      linarith
    · rw [div_le_iff₀ Real.two_pi_pos]; linarith
  have hκ : (0 : ℝ) ≤ p * (2 * c) := by positivity
  have hκ' : (0 : ℝ) < p * (2 * c) * (1 - s ^ 2) :=
    mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < p)) (by linarith))
      (sub_pos.2 (pow_lt_one₀ hs0.le hs1 two_ne_zero))
  have hd1 : (‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹ ≤ p * (4 * Real.pi * c) * T := by
    have h := mul_le_mul_of_nonneg_left hlo hκ
    linarith
  have hd2 : p * (4 * Real.pi * c) * (1 - s ^ 2) * (T - 1) <
      (‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹ := by
    have h := mul_lt_mul_of_pos_left (show 2 * Real.pi * ((T : ℝ) - 1) < tₑ by linarith) hκ'
    linarith
  have hWy : ∀ w : ℝ², nsW ((fun _ : ℝ² => (0 : Fin 4 → ℝ)) w) = 0 := fun _ => map_zero nsW
  refine ⟨⟨hd1, hd2⟩, hXi, ⟨tₑ, q1, q2, q3, q4, q5, q6, hlo, hhi, hceil⟩,
    fun i hi u hu => ?_⟩
  -- the flight from the `i`-th return, against the cycle itself (`2π`-periodic)
  have hper : nsCycle (u - 2 * Real.pi * i) = nsCycle u := by
    rw [show u - 2 * Real.pi * i = u - i * (2 * Real.pi) by ring]
    exact (nsCycle_periodic.nat_mul i).sub_eq u
  have h := flight_bounds hK hxc hX hWy (w := nsW (F^[i] ξ - nsCycle 0)) (cy := 0)
    (by simp) hu.1 (by linarith [hu.2, Real.pi_pos]) (by
      rw [← hXi i hi.le]; conv_lhs => rw [hpl i hi.le]
      simp)
  rw [hper] at h
  simpa using h

/-- **The `ε` escape bounds from the exact ones.** If `0 < T`, `A − s^{−2p} ≤ κ T` and
`κ (1 − s²)(T − 1) < A − s^{−2p}` (`κ > 0`, `s > 0`), then for every `ε ≥ s²`
`A − (4/s²)^p ≤ (1 + ε) κ T` (as `(4/s²)^p ≥ s^{−2p}`) and `(1 − ε) κ (T − 1) ≤ A`. -/
@[tmio T, powerlib_foundation] private theorem eps_of_exact {A κ s ε : ℝ} {p T : ℕ}
    (hκ : 0 < κ) (hs : 0 < s) (hT : 0 < T) (h1 : A - (s ^ (2 * p))⁻¹ ≤ κ * T)
    (h2 : κ * (1 - s ^ 2) * (T - 1) < A - (s ^ (2 * p))⁻¹) (hε : s ^ 2 ≤ ε) :
    A - (4 / s ^ 2) ^ p ≤ (1 + ε) * κ * T ∧ (1 - ε) * κ * (T - 1) ≤ A := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hs2 : 0 < s ^ (2 * p) := pow_pos hs _
  have h4 : (s ^ (2 * p))⁻¹ ≤ (4 / s ^ 2) ^ p := by
    rw [div_pow, ← pow_mul, div_eq_mul_inv]
    exact le_mul_of_one_le_left (inv_nonneg.2 hs2.le) (one_le_pow₀ (by norm_num))
  have hε0 : 0 ≤ ε := (sq_nonneg s).trans hε
  constructor
  · nlinarith [mul_nonneg (mul_nonneg hε0 hκ.le) (by linarith : (0 : ℝ) ≤ T)]
  · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hε) hκ.le) (by linarith : (0 : ℝ) ≤ T - 1),
      inv_pos.2 hs2]

/-- **The Poincaré map does not depend on the cut-off radius.** Let `poincareMap hK τ` be the
Poincaré map (any return time `τ`) of `nsField ω c p` cut off outside the ball of radius `R ≥ 2`,
with any Lipschitz constant `K`. A solution `x` of `nsField` on `[0, ∞)` from `‖z₁(0)‖ ≤ 2` (sup
norm) and `|z₂(0)|² < 1` stays in the ball of radius `2`: the square `‖z₁‖ ≤ 2` is invariant
(`NeimarkSackerCyclesReturnMap.norm_le_of_planar_unit`, `4 · 2² (2² − 1) ≥ 1`) and `|z₂|² < 1`
(`NeimarkSackerCyclesReturn.sqr_lt_one`); there the cut-off is the identity, so
`poincareMap hK τ (x 0) = x(τ(x 0))` when `τ(x 0) ≥ 0`: the value is read on `nsField` itself, the
same for every radius `R ≥ 2` and every Lipschitz constant. -/
@[tmio T, powerlib_foundation] theorem nsField_poincareMap_cutoff (ω c : ℝ) (p : ℕ) {R : ℝ}
    (hR : 2 ≤ R) {K : NNReal}
    (hK : LipschitzWith K (LocalField.localField (fun _ => nsField ω c p) R 0))
    (τ : (Fin 4 → ℝ) → ℝ) {x : ℝ → Fin 4 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0)) (h1 : ‖pr1 (x 0)‖ ≤ 2)
    (h2 : sqr (pr2 (x 0)) < 1) (hτ : 0 ≤ τ (x 0)) : poincareMap hK τ (x 0) = x (τ (x 0)) := by
  obtain ⟨hx1, hx2⟩ := isIntegralCurveOn_pr hx
  have hb : ∀ t, 0 ≤ t → ‖x t‖ ≤ 2 := fun t ht => by
    have ha := (norm_le_of_planar_unit (a := 2) (by norm_num)).1.2 (by norm_num) _ hx1 h1 t ht
    have hs := sqr_lt_one hx2 h2 ht
    have hb2 : ‖pr2 (x t)‖ ≤ 2 := by
      have := sq_norm_le_sqr (pr2 (x t))
      nlinarith [norm_nonneg (pr2 (x t))]
    rw [← join_pr (x t)]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    fin_cases i
    · exact (norm_le_pi_norm (pr1 (x t)) 0).trans ha
    · exact (norm_le_pi_norm (pr1 (x t)) 1).trans ha
    · exact (norm_le_pi_norm (pr2 (x t)) 0).trans hb2
    · exact (norm_le_pi_norm (pr2 (x t)) 1).trans hb2
  have hxf : IsIntegralCurveOn x
      (fun _ => LocalField.localField (fun _ => nsField ω c p) R 0) (Ici 0) := fun t ht => by
    show HasDerivWithinAt x (LocalField.localField (fun _ => nsField ω c p) R 0 (x t)) (Ici 0) t
    rw [LocalField.localField_eq ((hb t ht).trans hR)]
    exact hx t ht
  exact poincareMap_eq hK τ hxf hτ

/-- **Long orbit segments on the invariant plane end at every point near `p₀`**, with the
explicit radius `min r ρ` (`c > 0`). Let `Π` be the Poincaré map of the cut-off field with
`Π(p₀) = p₀`, equal on the section in the ball of radius `r ≤ 1/2` about `p₀` to the time-`2π`
map of `nsField` (return time `2π` there), and leaving the plane `p₀ + V x` invariant for
`‖V x‖ < r`. Then every `p₀ + V x`, `‖x‖ < min r ρ`, is the end `Πᵏ(p₀ + e) = p₀ + V x` of an
orbit segment of every length `k` in the ball of radius `ρ` about `p₀`, through preimages
`‖Π_p⁻¹ w‖ ≤ ‖w‖` of the planar return map `Π_p(w) = W(Π(p₀ + V w) − p₀)` on `‖w‖ < r`: `Π_p` is
`Z ↦ μ λ Z` with `λ ≥ 1` (`NeimarkSackerCyclesReturn.toComplex_planar_eq`, and `|z₂|²` does not
decrease for `c > 0`, `|z₂|² < 1`), and continuous (the flow is,
`PoincareSection.hasStrictFDerivAt_flow_prod`), so `t ↦ ‖Π_p(t u)‖` takes the value `‖w‖` on
`[0, ‖w‖]` (intermediate values) along the ray `u = μ⁻¹ w/‖w‖`. -/
@[tmio T, powerlib_foundation] private theorem plane_backward {ω c : ℝ} {p : ℕ} (hc : 0 < c)
    {K : NNReal} (hK : LipschitzWith K (LocalField.localField (fun _ => nsField ω c p) 6 0))
    {τ : (Fin 4 → ℝ) → ℝ} {r : ℝ} (hr2 : r ≤ 1 / 2)
    (hPp : poincareMap hK τ (nsCycle 0) = nsCycle 0)
    (hsec : ∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r → ξ 1 = 0 →
      (∀ x : ℝ → Fin 4 → ℝ, x 0 = ξ → IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
        poincareMap hK τ ξ = x (2 * Real.pi)) ∧ τ ξ = 2 * Real.pi)
    (hplane : ∀ x : ℝ², ‖nsV x‖ < r → poincareMap hK τ (nsCycle 0 + nsV x) =
      nsCycle 0 + nsV (nsW (poincareMap hK τ (nsCycle 0 + nsV x)))) (ρ : ℝ) :
    ∀ x : ℝ², ‖x‖ < min r ρ → ∀ k : ℕ, ∃ e : Fin 4 → ℝ,
      (∀ j < k, ‖(poincareMap hK τ)^[j] (nsCycle 0 + e) - nsCycle 0‖ < ρ) ∧
      (poincareMap hK τ)^[k] (nsCycle 0 + e) = nsCycle 0 + nsV x := by
  set F := poincareMap hK τ with hFdef
  set μ := Complex.exp (2 * Real.pi * ω * Complex.I) with hμdef
  have hμ : ‖μ‖ = 1 := by
    rw [hμdef, exp_two_pi_mul_I, Complex.norm_def, Complex.normSq_mk, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hp0 : nsCycle 0 = ![1, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [nsCycle, NeimarkSackerCycles.join, unitCycle]
  have hWp : nsW (nsCycle 0) = 0 := by ext i; fin_cases i <;> simp [nsW, hp0]
  have hVn : ∀ x : ℝ², ‖nsV x‖ ≤ ‖x‖ := fun x => by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
    have h0 := PiLp.norm_apply_le x 0
    have h1 := PiLp.norm_apply_le x 1
    fin_cases i <;> simp [nsV_apply] <;> assumption
  have hinj : ∀ v w : ℝ², Map.cplx v = Map.cplx w → v = w := fun v w h => by
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp only [Map.cplx, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im] at h0 h1
    ext i; fin_cases i
    · simpa using h0
    · simpa using h1
  set Fp : ℝ² → ℝ² := fun x => nsW (F (nsCycle 0 + nsV x) - nsCycle 0) with hFpdef
  have hξr : ∀ v : ℝ², ‖v‖ < r → ‖nsCycle 0 + nsV v - nsCycle 0‖ < r := fun v hv => by
    rw [add_sub_cancel_left]; exact (hVn v).trans_lt hv
  have hξ1 : ∀ v : ℝ², (nsCycle 0 + nsV v) 1 = 0 := fun v => by simp [hp0, nsV_apply]
  have hpr2 : ∀ v : ℝ², toComplex (pr2 (nsCycle 0 + nsV v)) = Map.cplx v := fun v => by
    apply Complex.ext <;> simp [hp0, nsV_apply, toComplex, Map.cplx]
  have hsq : ∀ v : ℝ², sqr (pr2 (nsCycle 0 + nsV v)) = ‖v‖ ^ 2 := fun v => by
    rw [← sq_norm_toComplex, hpr2, Map.norm_cplx]
  -- the planar return map is `Z ↦ μ λ Z` with `λ ≥ 1`
  have hrad : ∀ v : ℝ², v ≠ 0 → ‖v‖ < r →
      ∃ l : ℝ, 1 ≤ l ∧ Map.cplx (Fp v) = μ * l * Map.cplx v := by
    intro v hv0 hv
    have hv1 : ‖v‖ < 1 := hv.trans_le (hr2.trans (by norm_num))
    have hs1 : sqr (pr2 (nsCycle 0 + nsV v)) < 1 := by
      rw [hsq]; nlinarith [norm_nonneg v]
    obtain ⟨X, hX0, hX, -⟩ := nsField_exists_unique ω c p hs1
    have hF := (hsec _ (hξr v hv) (hξ1 v)).1 X hX0 hX
    have hy := (isIntegralCurveOn_pr hX).2
    have hs0 : 0 < sqr (pr2 (X 0)) := by rw [hX0, hsq]; positivity
    have hX1 : sqr (pr2 (X 0)) < 1 := by rw [hX0]; exact hs1
    have hg : Continuous (fun s : ℝ => c * s ^ p * (1 - s)) := by fun_prop
    have hZ := toComplex_planar_eq hg hy hs0 Real.two_pi_pos.le
    -- the squared radius does not decrease (`c > 0`, `|z₂|² < 1`)
    have hmono : sqr (pr2 (X 0)) ≤ sqr (pr2 (X (2 * Real.pi))) := by
      have hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun r => sqr (pr2 (X r)))
          (2 * (c * sqr (pr2 (X t)) ^ p * (1 - sqr (pr2 (X t)))) * sqr (pr2 (X t))) (Ici 0) t :=
        fun t ht => hasDerivWithinAt_sqr hy ht
      have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (2 * Real.pi))
        (f := fun r => sqr (pr2 (X r))) (fun t ht => (hd t ht.1).continuousWithinAt.mono
          Icc_subset_Ici_self)
        (fun t ht => by
          rw [interior_Icc] at ht ⊢
          exact (hd t ht.1.le).mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self))
        (fun t ht => by
          rw [interior_Icc] at ht
          have h0 := sqr_nonneg (pr2 (X t))
          have h1 := sqr_lt_one hy hX1 ht.1.le
          have : 0 ≤ c * sqr (pr2 (X t)) ^ p * (1 - sqr (pr2 (X t))) :=
            mul_nonneg (mul_nonneg hc.le (pow_nonneg h0 p)) (by linarith)
          positivity)
      exact hm ⟨le_rfl, Real.two_pi_pos.le⟩ ⟨Real.two_pi_pos.le, le_rfl⟩ Real.two_pi_pos.le
    refine ⟨Real.sqrt (sqr (pr2 (X (2 * Real.pi))) / sqr (pr2 (X 0))), ?_, ?_⟩
    · rw [Real.one_le_sqrt, one_le_div hs0]; exact hmono
    · have e1 : Map.cplx (Fp v) = toComplex (pr2 (X (2 * Real.pi))) := by
        show Map.cplx (nsW (F (nsCycle 0 + nsV v) - nsCycle 0)) = _
        rw [map_sub, hWp, sub_zero, cplx_nsW, hF]
      rw [e1, hZ, hX0, hpr2, hμdef]
      congr 2
      push_cast; ring_nf
  -- `Π_p` is continuous on the disc of radius `r`
  set f := LocalField.localField (fun _ => nsField ω c p) 6 0 with hfdef
  have hf : ContDiff ℝ 1 f := LocalField.contDiff_localField (contDiff_nsField ω c p)
  have hcont : ContinuousOn Fp (Metric.ball 0 r) := by
    intro v hv
    have hv' : ‖v‖ < r := by rwa [Metric.mem_ball, dist_zero_right] at hv
    obtain ⟨x₀, hx₀0, hx₀⟩ := Dynamics.exists_global_solution (f := fun _ => f)
      (hK.continuous.comp continuous_snd) (fun _ => hK) 0 (nsCycle 0 + nsV v)
    have hfl := (hasStrictFDerivAt_flow_prod hf hK hx₀ Real.two_pi_pos).continuousAt
    rw [hx₀0] at hfl
    have hc1 : ContinuousAt (fun w : ℝ² => (nsCycle 0 + nsV w, 2 * Real.pi)) v := by fun_prop
    have hcomp := nsW.continuous.continuousAt.comp
      ((hfl.comp_of_eq hc1 rfl).sub (continuousAt_const (y := nsCycle 0)))
    refine (hcomp.congr ?_).continuousWithinAt
    filter_upwards [Metric.isOpen_ball.mem_nhds hv] with w hw
    have hw' : ‖w‖ < r := by rwa [Metric.mem_ball, dist_zero_right] at hw
    show _ = nsW (poincareMap hK τ (nsCycle 0 + nsV w) - nsCycle 0)
    rw [poincareMap, (hsec _ (hξr w hw') (hξ1 w)).2]
    rfl
  have hF0 : Fp 0 = 0 := by
    show nsW (F (nsCycle 0 + nsV 0) - nsCycle 0) = 0
    rw [map_zero, add_zero, hPp, sub_self, map_zero]
  -- every `‖w‖ < r` has a preimage `‖v‖ ≤ ‖w‖` (intermediate values on a ray)
  have hpre : ∀ w : ℝ², ‖w‖ < r → ∃ v : ℝ², ‖v‖ ≤ ‖w‖ ∧ Fp v = w := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact ⟨0, le_rfl, hF0⟩
    set b := ‖w‖ with hb
    have hb0 : 0 < b := norm_pos_iff.2 hw0
    have hμ0 : μ ≠ 0 := by rw [← norm_ne_zero_iff, hμ]; exact one_ne_zero
    set u : ℝ² := Map.ofCplx (μ⁻¹ * Map.cplx w) with hu
    have hun : ‖u‖ = b := by
      rw [hu, Map.norm_ofCplx, norm_mul, norm_inv, hμ, inv_one, one_mul, Map.norm_cplx]
    set γ : ℝ → ℝ² := fun t => (t / b) • u with hγ
    have hγn : ∀ t, 0 ≤ t → ‖γ t‖ = t := fun t ht => by
      rw [hγ, norm_smul, hun, Real.norm_of_nonneg (div_nonneg ht hb0.le), div_mul_cancel₀ _
        hb0.ne']
    have hγc : ∀ t, Map.cplx (γ t) = (t / b : ℝ) * (μ⁻¹ * Map.cplx w) := fun t => by
      rw [← Map.cplx_ofCplx (μ⁻¹ * Map.cplx w), ← hu]
      simp only [hγ, Map.cplx, PiLp.smul_apply, smul_eq_mul]
      push_cast; ring
    have hcon : ContinuousOn (fun t => ‖Fp (γ t)‖) (Icc 0 b) :=
      continuous_norm.comp_continuousOn (hcont.comp (by fun_prop : Continuous γ).continuousOn
        fun t ht => by
          rw [Metric.mem_ball, dist_zero_right, hγn t ht.1]; exact ht.2.trans_lt hw)
    have hγ0 : γ 0 = 0 := by simp [hγ]
    have hbge : b ≤ ‖Fp (γ b)‖ := by
      have hγb : γ b ≠ 0 := by rw [← norm_ne_zero_iff, hγn b hb0.le]; exact hb0.ne'
      obtain ⟨l, hl1, hl⟩ := hrad (γ b) hγb (by rw [hγn b hb0.le]; exact hw)
      have := congrArg norm hl
      rw [Map.norm_cplx, norm_mul, norm_mul, hμ, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Map.norm_cplx, hγn b hb0.le] at this
      rw [this]; nlinarith
    obtain ⟨t₀, ht₀, hft₀⟩ := intermediate_value_Icc hb0.le hcon
      ⟨by simp only [hγ0, hF0, norm_zero]; exact hb0.le, hbge⟩
    have ht0 : 0 < t₀ := by
      rcases ht₀.1.eq_or_lt with h | h
      · rw [← h] at hft₀; simp only [hγ0, hF0, norm_zero] at hft₀; exact absurd hft₀ hb0.ne
      · exact h
    have hγt : γ t₀ ≠ 0 := by rw [← norm_ne_zero_iff, hγn t₀ ht₀.1]; exact ht0.ne'
    obtain ⟨l, hl1, hl⟩ := hrad (γ t₀) hγt (by rw [hγn t₀ ht₀.1]; exact ht₀.2.trans_lt hw)
    have hlt : l * t₀ = b := by
      have := congrArg norm hl
      rw [Map.norm_cplx, norm_mul, norm_mul, hμ, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Map.norm_cplx, hγn t₀ ht₀.1] at this
      simp only at hft₀
      linarith
    refine ⟨γ t₀, by rw [hγn t₀ ht₀.1]; exact ht₀.2, hinj _ _ ?_⟩
    rw [hl, hγc]
    have hlt' : (l : ℂ) * (t₀ : ℂ) = (b : ℂ) := by exact_mod_cast hlt
    have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
    push_cast
    field_simp
    linear_combination (Map.cplx w) * hlt'
  choose! g hg using hpre
  intro x hx k
  have hxr : ‖x‖ < r := hx.trans_le (min_le_left _ _)
  -- the backward orbit `g^[j] x` on the plane
  have hb : ∀ j, ‖g^[j] x‖ ≤ ‖x‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (hg _ (ih.trans_lt hxr)).1.trans ih
  have hbF : ∀ j, Fp (g^[j + 1] x) = g^[j] x := fun j => by
    rw [Function.iterate_succ_apply']; exact (hg _ ((hb j).trans_lt hxr)).2
  have hsm : ∀ j, ‖nsV (g^[j] x)‖ < r := fun j => (hVn _).trans_lt ((hb j).trans_lt hxr)
  have horb : ∀ j ≤ k, F^[j] (nsCycle 0 + nsV (g^[k] x)) = nsCycle 0 + nsV (g^[k - j] x) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega), hplane _ (hsm _)]
      have e : k - (j + 1) + 1 = k - j := by omega
      have h := hbF (k - (j + 1))
      rw [e] at h
      rw [← h]
      show _ = nsCycle 0 + nsV (nsW (F (nsCycle 0 + nsV (g^[k - j] x)) - nsCycle 0))
      rw [map_sub nsW, hWp, sub_zero]
  refine ⟨nsV (g^[k] x), fun j hj => ?_, ?_⟩
  · rw [horb j hj.le, add_sub_cancel_left]
    exact (hVn _).trans_lt ((hb _).trans_lt (hx.trans_le (min_le_right _ _)))
  · rw [horb k le_rfl, Nat.sub_self, Function.iterate_zero_apply]

/-- **The data of the Poincaré map of `nsField ω c p`** (`p ≥ 1`), shared by `nsField_rate`
and `nsField_escape_surface`: `nsField_poincareMap` (order `N = 2p + 1`) with the Jacobian
`nsSectionMatrix ω`, on a radius `r ≤ 1/2`; the invariant plane `p₀ + V x`; the candidate
`φ = 0`, with the defect `O(‖x‖^N)` of the jet and its planar expansion
`μ z (1 + 2πc |z|^{2p}) + O(|z|^{N+1})` (`nsCoeffs`), which is also that of the planar return
map `w ↦ W(Π(p₀ + V w) − p₀)`; for `c > 0`, the plane points near `p₀` end orbit segments of
every length in every ball about `p₀` (`plane_backward`). -/
@[tmio T, powerlib_foundation] private theorem nsField_setup (ω c : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ K : NNReal,
    ∃ hK : LipschitzWith K (LocalField.localField (fun _ => nsField ω c p) 6 0),
    ∃ τ : (Fin 4 → ℝ) → ℝ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
      poincareMap hK τ (nsCycle 0) = nsCycle 0 ∧
      HasStrictFDerivAt (poincareMap hK τ)
        (Matrix.toLin' (nsSectionMatrix ω)).toContinuousLinearMap (nsCycle 0) ∧
      (∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r →
        |τ ξ - 2 * Real.pi| < Real.pi ∧ poincareMap hK τ ξ 1 = 0) ∧
      (∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r →
        τ ξ = 2 * Real.pi - Complex.arg (toComplex (pr1 ξ)) ∧
          |τ ξ - 2 * Real.pi| ≤ Real.pi * ‖ξ - nsCycle 0‖) ∧
      (∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r → ξ 1 = 0 →
        (∀ x : ℝ → Fin 4 → ℝ, x 0 = ξ → IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
          poincareMap hK τ ξ = x (2 * Real.pi)) ∧
        ‖toComplex (pr2 (poincareMap hK τ ξ)) - Complex.exp (2 * Real.pi * ω * Complex.I) *
            (toComplex (pr2 ξ) + (2 * Real.pi * c * ‖toComplex (pr2 ξ)‖ ^ (2 * p) : ℝ) *
              toComplex (pr2 ξ))‖ ≤ C * ‖toComplex (pr2 ξ)‖ ^ (2 * p + 3) ∧
        τ ξ = 2 * Real.pi) ∧
      (∀ x : ℝ², ‖nsV x‖ < r → poincareMap hK τ (nsCycle 0 + nsV x) =
        nsCycle 0 + nsV (nsW (poincareMap hK τ (nsCycle 0 + nsV x)))) ∧
      (∃ C' ρ : ℝ, 0 < ρ ∧ ∀ e : Fin 4 → ℝ, ‖e‖ ≤ ρ →
        ‖poincareMap hK τ (nsCycle 0 + e) - nsCycle 0 - nsSectionMatrix ω *ᵥ e -
          ∑ j ∈ Finset.Icc 2 (2 * p + 1),
            poincareJet (LocalField.localField (fun _ => nsField ω c p) 6 0) nsCycle
              (2 * Real.pi) j (fun _ => e)‖ ≤ C' * ‖e‖ ^ (2 * p + 1 + 1)) ∧
      (fun x : ℝ² => jetPoly (nsSectionMatrix ω)
          (poincareJet (LocalField.localField (fun _ => nsField ω c p) 6 0) nsCycle
            (2 * Real.pi)) (2 * p + 1) (nsV x + (fun _ => 0) x) -
        nsV (nsW (jetPoly (nsSectionMatrix ω)
          (poincareJet (LocalField.localField (fun _ => nsField ω c p) 6 0) nsCycle
            (2 * Real.pi)) (2 * p + 1) (nsV x + (fun _ => 0) x))) -
        (fun _ => (0 : Fin 4 → ℝ)) (nsW (jetPoly (nsSectionMatrix ω)
          (poincareJet (LocalField.localField (fun _ => nsField ω c p) 6 0) nsCycle
            (2 * Real.pi)) (2 * p + 1) (nsV x + (fun _ => 0) x)))) =O[𝓝 0]
        (fun x => ‖x‖ ^ (2 * p + 1)) ∧
      (fun x : ℝ² => Map.cplx (nsW (jetPoly (nsSectionMatrix ω)
          (poincareJet (LocalField.localField (fun _ => nsField ω c p) 6 0) nsCycle
            (2 * Real.pi)) (2 * p + 1) (nsV x + (fun _ => 0) x))) -
        ev (nfPoly (nsCoeffs ω c p) (2 * p + 1)) (Map.cplx x)) =O[𝓝 0]
        (fun x => ‖x‖ ^ (2 * p + 1 + 1)) ∧
      (fun x : ℝ² => Map.cplx (nsW (poincareMap hK τ (nsCycle 0 + nsV x) - nsCycle 0)) -
        ev (nfPoly (nsCoeffs ω c p) (2 * p + 1)) (Map.cplx x)) =O[𝓝 0]
        (fun x => ‖x‖ ^ (2 * p + 1 + 1)) ∧
      (0 < c → ∀ ρ' : ℝ, ∀ x : ℝ², ‖x‖ < min r ρ' → ∀ k : ℕ, ∃ e : Fin 4 → ℝ,
        (∀ j < k, ‖(poincareMap hK τ)^[j] (nsCycle 0 + e) - nsCycle 0‖ < ρ') ∧
        (poincareMap hK τ)^[k] (nsCycle 0 + e) = nsCycle 0 + nsV x) := by
  set μ := Complex.exp (2 * Real.pi * ω * Complex.I) with hμdef
  set N := 2 * p + 1 with hNdef
  obtain ⟨C, hC, hPm⟩ := nsField_poincareMap c hp (N := N) (by omega)
  obtain ⟨K, hK, τ, r, hr, hPp, hPD, ⟨C', ρ, hρ, hb⟩, hoff, harg, hsec⟩ := hPm ω
  rw [nsSectionMatrix_eq ω c hp] at hPD hb
  set F := poincareMap hK τ with hFdef
  have hp0 : nsCycle 0 = ![1, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [nsCycle, NeimarkSackerCycles.join, unitCycle]
  have hμ : ‖μ‖ = 1 := by
    rw [hμdef, exp_two_pi_mul_I, Complex.norm_def, Complex.normSq_mk, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hVn : ∀ x : ℝ², ‖nsV x‖ ≤ ‖x‖ := fun x => by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
    have h0 := PiLp.norm_apply_le x 0
    have h1 := PiLp.norm_apply_le x 1
    fin_cases i <;> simp [nsV_apply] <;> assumption
  set r₁ := min r (1 / 2) with hr₁
  have hr₁0 : 0 < r₁ := lt_min hr (by norm_num)
  -- the plane `z₁ = (1, 0)` is invariant
  have hplane : ∀ x : ℝ², ‖nsV x‖ < r₁ →
      F (nsCycle 0 + nsV x) = nsCycle 0 + nsV (nsW (F (nsCycle 0 + nsV x))) := by
    intro x hx
    set ξ := nsCycle 0 + nsV x with hξ
    have hξr : ‖ξ - nsCycle 0‖ < r := by
      rw [hξ, add_sub_cancel_left]; exact hx.trans_le (min_le_left _ _)
    have hξ1 : ξ 1 = 0 := by simp [hξ, hp0, nsV_apply]
    have hpr : pr2 ξ = pr2 (nsV x) := by
      funext i; fin_cases i <;> simp [hξ, hp0, nsV_apply]
    have hξ2 : sqr (pr2 ξ) < 1 := by
      have h1 := sqr_le (pr2 ξ)
      have h2 : ‖pr2 ξ‖ ≤ ‖nsV x‖ := by rw [hpr]; exact norm_pr2_le _
      have h3 : ‖nsV x‖ < 1 / 2 := hx.trans_le (min_le_right _ _)
      have h4 : ‖pr2 ξ‖ ^ 2 < (1 / 2) ^ 2 :=
        pow_lt_pow_left₀ (h2.trans_lt h3) (norm_nonneg _) two_ne_zero
      linarith
    obtain ⟨x', hx'0, hx', -⟩ := nsField_exists_unique ω c p hξ2
    have hu : IsIntegralCurveOn unitCycle
        (fun _ => planarField (fun _ => 1) (fun s => 1 - s)) (Ici 0) :=
      fun t _ => (hasDerivAt_unitCycle rfl (by norm_num) t).hasDerivWithinAt
    have hj := isIntegralCurveOn_join (c := c) (p := p) hu (isIntegralCurveOn_pr hx').2
    have hj0 : (fun t => join (unitCycle t) (pr2 (x' t))) 0 = ξ := by
      show join (unitCycle 0) (pr2 (x' 0)) = ξ
      rw [hx'0]
      funext i; fin_cases i <;> simp [hξ, hp0, nsV_apply, NeimarkSackerCycles.join, unitCycle]
    have hF := (hsec ξ hξr hξ1).1 _ hj0 hj
    rw [hF]
    funext i; fin_cases i <;> simp [hp0, nsV_apply, nsW, NeimarkSackerCycles.join, unitCycle]
  set Pj := poincareJet (LocalField.localField (fun _ => nsField ω c p) 6 0) nsCycle
    (2 * Real.pi) with hPj
  have hjet : ∀ e : Fin 4 → ℝ, ‖e‖ ≤ ρ →
      ‖jetPoly (nsSectionMatrix ω) Pj N e - (F (nsCycle 0 + e) - nsCycle 0)‖ ≤
        |C'| * ‖e‖ ^ (N + 1) := fun e he => by
    rw [jetPoly, norm_sub_rev]
    calc _ = ‖F (nsCycle 0 + e) - nsCycle 0 - nsSectionMatrix ω *ᵥ e -
          ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)‖ := by congr 1; abel
      _ ≤ C' * ‖e‖ ^ (N + 1) := hb e he
      _ ≤ |C'| * ‖e‖ ^ (N + 1) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hev : ∀ᶠ x : ℝ² in 𝓝 0, ‖x‖ < min r₁ ρ ∧ ‖x‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ²) (lt_min hr₁0 hρ),
      Metric.ball_mem_nhds (0 : ℝ²) one_pos] with x hx h1x
    rw [Metric.mem_ball, dist_zero_right] at hx h1x
    exact ⟨hx, h1x⟩
  -- on the plane, the jet is the return map up to `E = O(‖x‖^{N+1})`
  have hsplit : ∀ x : ℝ², ‖x‖ < min r₁ ρ →
      jetPoly (nsSectionMatrix ω) Pj N (nsV x) =
        (jetPoly (nsSectionMatrix ω) Pj N (nsV x) - (F (nsCycle 0 + nsV x) - nsCycle 0)) +
          nsV (nsW (F (nsCycle 0 + nsV x))) ∧
      ‖jetPoly (nsSectionMatrix ω) Pj N (nsV x) - (F (nsCycle 0 + nsV x) - nsCycle 0)‖ ≤
        |C'| * ‖x‖ ^ (N + 1) := fun x hx => by
    have hx1 : ‖nsV x‖ < r₁ := (hVn x).trans_lt (hx.trans_le (min_le_left _ _))
    have hx2 : ‖nsV x‖ ≤ ρ := ((hVn x).trans_lt (hx.trans_le (min_le_right _ _))).le
    refine ⟨?_, (hjet _ hx2).trans ?_⟩
    · have h := hplane x hx1
      rw [← add_sub_cancel_left (nsCycle 0) (nsV (nsW (F (nsCycle 0 + nsV x)))), ← h]
      abel
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hVn x) _)
        (abs_nonneg _)
  have hD : (fun x : ℝ² => jetPoly (nsSectionMatrix ω) Pj N (nsV x + (fun _ => 0) x) -
      nsV (nsW (jetPoly (nsSectionMatrix ω) Pj N (nsV x + (fun _ => 0) x))) -
      (fun _ => (0 : Fin 4 → ℝ)) (nsW (jetPoly (nsSectionMatrix ω) Pj N
        (nsV x + (fun _ => 0) x)))) =O[𝓝 0] fun x => ‖x‖ ^ N := by
    refine IsBigO.of_bound (|C'| * (1 + ‖nsV‖ * ‖nsW‖)) ?_
    filter_upwards [hev] with x hx
    simp only [add_zero, sub_zero]
    obtain ⟨h1, h2⟩ := hsplit x hx.1
    set E := jetPoly (nsSectionMatrix ω) Pj N (nsV x) - (F (nsCycle 0 + nsV x) - nsCycle 0)
    have hid : jetPoly (nsSectionMatrix ω) Pj N (nsV x) -
        nsV (nsW (jetPoly (nsSectionMatrix ω) Pj N (nsV x))) = E - nsV (nsW E) := by
      rw [h1, map_add, map_add, nsW_nsV]; abel
    rw [hid, norm_pow, norm_norm]
    have hVW : ‖nsV (nsW E)‖ ≤ ‖nsV‖ * ‖nsW‖ * ‖E‖ :=
      (nsV.le_opNorm _).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (nsW.le_opNorm _) (norm_nonneg _))
    have hx4 : ‖x‖ ^ (N + 1) ≤ ‖x‖ ^ N :=
      pow_le_pow_of_le_one (norm_nonneg _) hx.2.le (by omega)
    have hVW0 : 0 ≤ ‖nsV‖ * ‖nsW‖ := by positivity
    calc ‖E - nsV (nsW E)‖ ≤ ‖E‖ + ‖nsV‖ * ‖nsW‖ * ‖E‖ := (norm_sub_le _ _).trans (by linarith)
      _ = (1 + ‖nsV‖ * ‖nsW‖) * ‖E‖ := by ring
      _ ≤ (1 + ‖nsV‖ * ‖nsW‖) * (|C'| * ‖x‖ ^ (N + 1)) := by gcongr
      _ ≤ (1 + ‖nsV‖ * ‖nsW‖) * (|C'| * ‖x‖ ^ N) := by gcongr
      _ = |C'| * (1 + ‖nsV‖ * ‖nsW‖) * ‖x‖ ^ N := by ring
  set a := nsCoeffs ω c p with hadef
  have hs : (fun x : ℝ² => Map.cplx (nsW (jetPoly (nsSectionMatrix ω) Pj N
      (nsV x + (fun _ => 0) x))) - ev (nfPoly a N) (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1) := by
    refine IsBigO.of_bound (‖nsW‖ * |C'| + C) ?_
    filter_upwards [hev] with x hx
    simp only [add_zero]
    obtain ⟨h1, h2⟩ := hsplit x hx.1
    set E := jetPoly (nsSectionMatrix ω) Pj N (nsV x) - (F (nsCycle 0 + nsV x) - nsCycle 0)
    set ξ := nsCycle 0 + nsV x with hξ
    have hxr : ‖x‖ < r₁ := hx.1.trans_le (min_le_left _ _)
    have hξr : ‖ξ - nsCycle 0‖ < r := by
      rw [hξ, add_sub_cancel_left]
      exact ((hVn x).trans_lt hxr).trans_le (min_le_left _ _)
    have hξ1 : ξ 1 = 0 := by simp [hξ, hp0, nsV_apply]
    have hw : toComplex (pr2 ξ) = Map.cplx x := by
      apply Complex.ext <;> simp [hξ, hp0, nsV_apply, toComplex, Map.cplx]
    have hret := (hsec ξ hξr hξ1).2.1
    rw [hw] at hret
    set w := Map.cplx x with hwdef
    have hwn : ‖w‖ = ‖x‖ := Map.norm_cplx x
    have hsum : Map.cplx (nsW (jetPoly (nsSectionMatrix ω) Pj N (nsV x))) -
        ev (nfPoly a N) w = Map.cplx (nsW E) + (toComplex (pr2 (F ξ)) -
          μ * (w + ((2 * Real.pi * c * ‖w‖ ^ (2 * p) : ℝ) : ℂ) * w)) := by
      rw [h1, map_add, nsW_nsV, Map.cplx_add, cplx_nsW (F ξ), hadef, ev_nsCoeffs ω c hp]
      ring
    rw [hsum, norm_pow, norm_norm]
    have hE : ‖Map.cplx (nsW E)‖ ≤ ‖nsW‖ * (|C'| * ‖x‖ ^ (N + 1)) := by
      rw [Map.norm_cplx]
      exact (nsW.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    have hx5 : ‖x‖ ^ (2 * p + 3) ≤ ‖x‖ ^ (N + 1) :=
      pow_le_pow_of_le_one (norm_nonneg _) hx.2.le (by omega)
    rw [hwn] at hret
    calc _ ≤ ‖Map.cplx (nsW E)‖ + ‖toComplex (pr2 (F ξ)) -
          μ * (w + ((2 * Real.pi * c * ‖w‖ ^ (2 * p) : ℝ) : ℂ) * w)‖ := norm_add_le _ _
      _ ≤ ‖nsW‖ * (|C'| * ‖x‖ ^ (N + 1)) + C * ‖x‖ ^ (2 * p + 3) := by
          rw [hwn]; exact add_le_add hE hret
      _ ≤ ‖nsW‖ * (|C'| * ‖x‖ ^ (N + 1)) + C * ‖x‖ ^ (N + 1) := by gcongr
      _ = (‖nsW‖ * |C'| + C) * ‖x‖ ^ (N + 1) := by ring
  set Fp : ℝ² → ℝ² := fun x => nsW (F (nsCycle 0 + nsV x) - nsCycle 0) with hFpdef
  have hWp : nsW (nsCycle 0) = 0 := by ext i; fin_cases i <;> simp [nsW, hp0]
  have hFp : (fun x : ℝ² => Map.cplx (Fp x) - ev (nfPoly a N) (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hev] with x hx
    set ξ := nsCycle 0 + nsV x with hξ
    have hξr : ‖ξ - nsCycle 0‖ < r := by
      rw [hξ, add_sub_cancel_left]
      exact ((hVn x).trans_lt (hx.1.trans_le (min_le_left _ _))).trans_le (min_le_left _ _)
    have hξ1 : ξ 1 = 0 := by simp [hξ, hp0, nsV_apply]
    have hw : toComplex (pr2 ξ) = Map.cplx x := by
      apply Complex.ext <;> simp [hξ, hp0, nsV_apply, toComplex, Map.cplx]
    have hret := (hsec ξ hξr hξ1).2.1
    rw [hw, Map.norm_cplx] at hret
    have hx5 : ‖x‖ ^ (2 * p + 3) ≤ ‖x‖ ^ (N + 1) :=
      pow_le_pow_of_le_one (norm_nonneg _) hx.2.le (by omega)
    have e : Map.cplx (Fp x) - ev (nfPoly a N) (Map.cplx x) = toComplex (pr2 (F ξ)) -
        μ * (Map.cplx x + ((2 * Real.pi * c * ‖x‖ ^ (2 * p) : ℝ) : ℂ) * Map.cplx x) := by
      show Map.cplx (nsW (F ξ - nsCycle 0)) - ev (nfPoly a N) (Map.cplx x) = _
      rw [map_sub, hWp, sub_zero, cplx_nsW, hadef, ev_nsCoeffs ω c hp, Map.norm_cplx]
    rw [e, norm_pow, norm_norm]
    exact hret.trans (mul_le_mul_of_nonneg_left hx5 hC)
  refine ⟨C, hC, K, hK, τ, r₁, hr₁0, min_le_right _ _, hPp, hPD,
    fun ξ hξ => hoff ξ (hξ.trans_le (min_le_left _ _)),
    fun ξ hξ => harg ξ (hξ.trans_le (min_le_left _ _)),
    fun ξ hξ hξ1 => hsec ξ (hξ.trans_le (min_le_left _ _)) hξ1, hplane, ⟨C', ρ, hρ, hb⟩,
    hD, hs, hFp, fun hc ρ' => plane_backward hc hK (min_le_right _ _) hPp
      (fun ξ hξ hξ1 => ⟨(hsec ξ (hξ.trans_le (min_le_left _ _)) hξ1).1,
        (hsec ξ (hξ.trans_le (min_le_left _ _)) hξ1).2.2⟩) hplane ρ'⟩

/-- **The rate and the escape time at the cycles of `nsField ω c p`**, `p ≥ 1`. Let
`μ = e^{2πiω}` with `μᵐ ≠ 1` for `1 ≤ m ≤ 2p + 2`. The cut-off field has a Poincaré map `Π`
(`nsField_poincareMap`) with `Π(p₀) = p₀`, `p₀ = (1, 0, 0, 0)`, Jacobian `nsSectionMatrix ω`,
equal near `p₀` on the section `{ξ₁ = 0}` to the time-`2π` map of `nsField` (near `p₀` off the
section, `|τ − 2π| < π`, `Π` maps into the section and `τ(ξ) = 2π − arg Z₁(ξ)`, so
`|τ(ξ) − 2π| ≤ π ‖ξ − p₀‖`), and leaving the plane `p₀ + V x`
invariant; near `p₀`, `Π ξ = x(τ ξ)` for every solution `x` of `nsField` on `[0, ∞)` from `ξ`,
and the Poincaré map of the field cut off at any radius `R ≥ 2` (any Lipschitz constant) with the
same `τ` agrees with `Π` there (`nsField_poincareMap_cutoff`): the germ of `Π` at `p₀`, and so
every conclusion below, does not depend on the cut-off radius `6`. Its planar expansion
`μ w (1 + 2πc |w|^{2p})` is already in normal form (`U = z`, `nsCoeffs`), with
`ρ₁ = … = ρ_{p−1} = 0` and `ρ_p = 4πc` (`ℓ₁ = 2πc` for `p = 1`):
* `c < 0`: there are a surface `y = O(‖x‖^{2p+1})` (`W ∘ y = 0`; not unique,
  `nsField_centre_graphs`) and `δ > 0` such that the
  returns of `p₀ + V x + y x` (`0 < ‖x‖ < δ`) stay on it with
  `k ‖W(Πᵏ − p₀)‖^{2p} → 1/(4πp|c|)`, and every `‖e‖ < δ` has geometric convergence of
  `Πᵏ(p₀ + e)` or the same rate; moreover the returns of `p₀ + e` stay in the ball of radius `r`,
  every solution `X` on `ℝ` of the cut-off field from `p₀ + e` has
  `Πᵏ⁺¹(p₀ + e) = X(τ(p₀ + e) + 2πk)`, and if the returns have the rate then, for some `A > 0`,
  `B` and all large `k`, on `[t_k, t_{k+1}]` (`t_k = τ(p₀ + e) + 2πk`):
  `A ≤ s ‖X(s) − x_*(s − t_k)‖^{2p} ≤ B`, `s dist(X(s), x_*(ℝ))^{2p} ≤ B` — in particular for the
  starts `e = V x + y x` on the surface (`ns_rate_of_jet`: Lyapunov stability and the geometric
  attraction to the surface; `flow_rate_of_returns`); if instead the returns converge
  geometrically, `‖Πᵏ(p₀ + e) − p₀‖ ≤ C ϑᵏ`, then `‖X(s) − x_*(s − t_k)‖ ≤ C' e^{−λ s}` and
  `dist(X(s), x_*(ℝ)) ≤ C' e^{−λ s}` on `[t_k, t_{k+1}]`, `λ > 0`
  (`ReturnRate.geom_between_returns`);
* `c > 0`, **the plane is the surface near `p₀`**: for every `ρ > 0` there is `δ > 0` such
  that every `p₀ + V x`, `‖x‖ < min r ρ`, ends orbit segments `Πᵏ(p₀ + e) = p₀ + V x` of every
  length `k` in the ball of radius `ρ` about `p₀` (on the plane, through preimages
  `‖Π_p⁻¹ w‖ ≤ ‖w‖` of the planar return map on `‖w‖ < r`, which is `Z ↦ μ λ Z`, `λ ≥ 1`, and
  continuous: intermediate values on a ray, `plane_backward`); so every surface `y` that
  contains such ends, as that of `NeimarkSackerRateReduction.ns_escape_of_jet` does
  (`nsField_escape_surface`), is the plane there: `y x = 0` for `‖x‖ < min r ρ`, with the radius
  `r` of the statement;
* `c > 0`, **the escape on the invariant plane** `p₀ + V x`, an admissible surface (`y = 0`,
  on which `τ = 2π`): there is `r₀` such that for `0 < s ≤ r₀`, `0 < ‖x‖ < s`, the
  transverse coordinate of the returns of `ξ = p₀ + V x` leaves the punctured disc of radius `s`
  (`Map.NeimarkSackerEscape.escape_bounds` for the planar return map), and at every exit time
  `T` the returns up to `T` are on the plane, `T > 0`, `τ(ξ) = 2π`, and the **exact discrete
  escape-time bounds** hold, without `ε`,
  `‖x‖^{−2p} − s^{−2p} ≤ 4πpc T`, `4πpc (1 − s²)(T − 1) < ‖x‖^{−2p} − s^{−2p}` (read off the
  solution on `ℝ` from `ξ`, which exists, `Dynamics.exists_global_solution`); they give, for
  every `ε ≥ s²`, the `ε` bounds `‖x‖^{−2p} − (4/s²)^p ≤ (1 + ε) 4πpc T`,
  `(1 − ε) 4πpc (T − 1) ≤ ‖x‖^{−2p}` (`eps_of_exact`); in continuous
  time, every solution `X` on `ℝ` of the cut-off field from `ξ` has
  `Πⁱ ξ = X(2πi)` for `i ≤ T`; **the first exit time** `t* = inf {t ≥ 0 | ‖W X(t)‖ = s}` from
  the disc of radius `s` is attained, `‖W X‖ < s` on `[0, t*)`,
  `(‖x‖^{−2p} − s^{−2p})/(2pc) ≤ t* ≤ (‖x‖^{−2p} − s^{−2p})/(2pc(1 − s²))`
  (`nsField_transverse_flow`), and `t* ≤ 2πT < t* + 2π`: the exit read at the returns lags `t*`
  by less than `2π` for every `T`, also `T = 1`, so `T = ⌈t*/(2π)⌉` (`plane_escape`; the exact
  discrete bounds are the bounds of `t*` read at `T`); before the exit the solution
  stays near the cycle: with one `G > 0`, `‖w_i‖ ≤ G ‖X(u) − x_*(u)‖ ≤ G² ‖w_i‖` on
  `[2πi, 2π(i + 1)]`, `i < T`, `w_i = W(Πⁱ ξ − p₀)` (`w₀ = x`, `‖w_i‖ < s`; the re-phased
  cycle `x_*(u − 2πi)` is `x_*(u)` by `2π`-periodicity) (`flight_bounds`);
* `c < 0`, **on the invariant plane and in continuous time**: there is `δ > 0` such that for
  `0 < ‖x‖ < δ` the returns of `p₀ + V x` stay on the plane with the same rate, and every
  solution `X` on `ℝ` of the cut-off field from `p₀ + V x` has `Πᵏ(p₀ + V x) = X(2πk)` and, for
  some `A > 0`, `B` and all large `k`, every `s ∈ [2πk, 2π(k + 1)]`:
  `A ≤ s ‖X(s) − x_*(s − 2πk)‖^{2p} ≤ B` and `s dist(X(s), x_*(ℝ))^{2p} ≤ B` (`x_* = nsCycle`;
  `ReturnRate.rate_between_returns`, the planar return map being Lyapunov stable by
  `Map.NeimarkSackerHigher.neimarkSacker_of_normalForm`). -/
@[tmio T, powerlib_foundation] theorem nsField_rate (ω c : ℝ) {p : ℕ} (hp : 1 ≤ p)
    (hres : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * p + 2 →
      Complex.exp (2 * Real.pi * ω * Complex.I) ^ m ≠ 1) :
    ∃ K : NNReal, ∃ hK : LipschitzWith K (LocalField.localField (fun _ => nsField ω c p) 6 0),
    ∃ τ : (Fin 4 → ℝ) → ℝ, ∃ r : ℝ, 0 < r ∧
      poincareMap hK τ (nsCycle 0) = nsCycle 0 ∧
      HasStrictFDerivAt (poincareMap hK τ)
        (Matrix.toLin' (nsSectionMatrix ω)).toContinuousLinearMap (nsCycle 0) ∧
      (∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r →
        |τ ξ - 2 * Real.pi| < Real.pi ∧ poincareMap hK τ ξ 1 = 0) ∧
      (∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r →
        τ ξ = 2 * Real.pi - Complex.arg (toComplex (pr1 ξ)) ∧
          |τ ξ - 2 * Real.pi| ≤ Real.pi * ‖ξ - nsCycle 0‖) ∧
      (∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r → ξ 1 = 0 →
        ∀ x : ℝ → Fin 4 → ℝ, x 0 = ξ → IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
          poincareMap hK τ ξ = x (2 * Real.pi)) ∧
      (∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r →
        ∀ x : ℝ → Fin 4 → ℝ, x 0 = ξ → IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
          poincareMap hK τ ξ = x (τ ξ)) ∧
      (∀ R : ℝ, 2 ≤ R → ∀ K' : NNReal,
        ∀ hK' : LipschitzWith K' (LocalField.localField (fun _ => nsField ω c p) R 0),
        ∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r → poincareMap hK' τ ξ = poincareMap hK τ ξ) ∧
      (∀ x : ℝ², ‖x‖ < r → poincareMap hK τ (nsCycle 0 + nsV x) =
        nsCycle 0 + nsV (nsW (poincareMap hK τ (nsCycle 0 + nsV x)))) ∧
      (c < 0 → ∃ y : ℝ² → (Fin 4 → ℝ), y =O[𝓝 0] (fun x => ‖x‖ ^ (2 * p + 1)) ∧
        (∀ x, nsW (y x) = 0) ∧ ∃ δ > 0,
          (∀ x : ℝ², x ≠ 0 → ‖x‖ < δ →
            (∀ k, (poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + y x)) - nsCycle 0 =
              nsV (nsW ((poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)) +
              y (nsW ((poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + y x)) - nsCycle 0))) ∧
            Tendsto (fun k : ℕ => (k : ℝ) *
              ‖nsW ((poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)‖ ^ (2 * p))
              atTop (𝓝 (1 / (p * -(4 * Real.pi * c))))) ∧
          (∀ e : Fin 4 → ℝ, ‖e‖ < δ →
            (∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧
              ∀ k, ‖(poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0‖ ≤ C * ϑ ^ k) ∨
            Tendsto (fun k : ℕ => (k : ℝ) *
              ‖nsW ((poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0)‖ ^ (2 * p)) atTop
              (𝓝 (1 / (p * -(4 * Real.pi * c))))) ∧
          ∀ e : Fin 4 → ℝ, ‖e‖ < δ → ∀ X : ℝ → Fin 4 → ℝ,
            (∀ t, HasDerivAt X (LocalField.localField (fun _ => nsField ω c p) 6 0 (X t)) t) →
            X 0 = nsCycle 0 + e →
            (∀ k : ℕ, ‖(poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0‖ < r) ∧
            (∀ k : ℕ, (poincareMap hK τ)^[k + 1] (nsCycle 0 + e) =
              X (τ (nsCycle 0 + e) + 2 * Real.pi * k)) ∧
            (∀ Cg ϑg : ℝ, 0 ≤ ϑg → ϑg < 1 →
              (∀ k, ‖(poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0‖ ≤ Cg * ϑg ^ k) →
              ∃ C' l : ℝ, 0 < l ∧ ∀ k : ℕ, ∀ s ∈ Icc (τ (nsCycle 0 + e) + 2 * Real.pi * k)
                  (τ (nsCycle 0 + e) + 2 * Real.pi * (k + 1)),
                ‖X s - nsCycle (s - (τ (nsCycle 0 + e) + 2 * Real.pi * k))‖ ≤
                  C' * Real.exp (-(l * s)) ∧
                Metric.infDist (X s) (range nsCycle) ≤ C' * Real.exp (-(l * s))) ∧
            (Tendsto (fun k : ℕ => (k : ℝ) *
              ‖nsW ((poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0)‖ ^ (2 * p)) atTop
              (𝓝 (1 / (p * -(4 * Real.pi * c)))) →
            ∃ A B : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop,
              ∀ s ∈ Icc (τ (nsCycle 0 + e) + 2 * Real.pi * k)
                  (τ (nsCycle 0 + e) + 2 * Real.pi * (k + 1)),
                A ≤ s * ‖X s - nsCycle (s - (τ (nsCycle 0 + e) + 2 * Real.pi * k))‖ ^ (2 * p) ∧
                s * ‖X s - nsCycle (s - (τ (nsCycle 0 + e) + 2 * Real.pi * k))‖ ^ (2 * p) ≤ B ∧
                s * Metric.infDist (X s) (range nsCycle) ^ (2 * p) ≤ B)) ∧
      (0 < c →
        (∀ ρ : ℝ, ∀ x : ℝ², ‖x‖ < min r ρ → ∀ k : ℕ, ∃ e : Fin 4 → ℝ,
          (∀ j < k, ‖(poincareMap hK τ)^[j] (nsCycle 0 + e) - nsCycle 0‖ < ρ) ∧
          (poincareMap hK τ)^[k] (nsCycle 0 + e) = nsCycle 0 + nsV x) ∧
        (∀ (y : ℝ² → Fin 4 → ℝ) (ρ : ℝ),
          (∀ q : Fin 4 → ℝ, (∀ k : ℕ, ∃ e : Fin 4 → ℝ,
              (∀ j < k, ‖(poincareMap hK τ)^[j] (nsCycle 0 + e) - nsCycle 0‖ < ρ) ∧
              (poincareMap hK τ)^[k] (nsCycle 0 + e) = q) →
            q - nsCycle 0 = nsV (nsW (q - nsCycle 0)) + y (nsW (q - nsCycle 0))) →
          ∀ x : ℝ², ‖x‖ < min r ρ → y x = 0) ∧
        ∃ G : ℝ, 0 < G ∧ ∃ r₀ > 0, ∀ s, 0 < s → s ≤ r₀ → ∀ x : ℝ², x ≠ 0 → ‖x‖ < s →
          (∃ T : ℕ,
            (∀ i < T, nsW ((poincareMap hK τ)^[i] (nsCycle 0 + nsV x) - nsCycle 0) ≠ 0 ∧
              ‖nsW ((poincareMap hK τ)^[i] (nsCycle 0 + nsV x) - nsCycle 0)‖ < s) ∧
            ¬ (nsW ((poincareMap hK τ)^[T] (nsCycle 0 + nsV x) - nsCycle 0) ≠ 0 ∧
              ‖nsW ((poincareMap hK τ)^[T] (nsCycle 0 + nsV x) - nsCycle 0)‖ < s)) ∧
          ∀ T : ℕ,
            (∀ i < T, nsW ((poincareMap hK τ)^[i] (nsCycle 0 + nsV x) - nsCycle 0) ≠ 0 ∧
              ‖nsW ((poincareMap hK τ)^[i] (nsCycle 0 + nsV x) - nsCycle 0)‖ < s) →
            ¬ (nsW ((poincareMap hK τ)^[T] (nsCycle 0 + nsV x) - nsCycle 0) ≠ 0 ∧
              ‖nsW ((poincareMap hK τ)^[T] (nsCycle 0 + nsV x) - nsCycle 0)‖ < s) →
            (∀ i ≤ T, (poincareMap hK τ)^[i] (nsCycle 0 + nsV x) =
              nsCycle 0 + nsV (nsW ((poincareMap hK τ)^[i] (nsCycle 0 + nsV x) - nsCycle 0))) ∧
            0 < T ∧ τ (nsCycle 0 + nsV x) = 2 * Real.pi ∧
            (‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹ ≤ p * (4 * Real.pi * c) * T ∧
            p * (4 * Real.pi * c) * (1 - s ^ 2) * (T - 1) < (‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹ ∧
            (∀ ε : ℝ, s ^ 2 ≤ ε →
              (‖x‖ ^ (2 * p))⁻¹ - (4 / s ^ 2) ^ p ≤ (1 + ε) * (p * (4 * Real.pi * c)) * T ∧
              (1 - ε) * (p * (4 * Real.pi * c)) * (T - 1) ≤ (‖x‖ ^ (2 * p))⁻¹) ∧
            ∀ X : ℝ → Fin 4 → ℝ,
              (∀ t, HasDerivAt X (LocalField.localField (fun _ => nsField ω c p) 6 0 (X t)) t) →
              X 0 = nsCycle 0 + nsV x →
              (∀ i ≤ T, (poincareMap hK τ)^[i] (nsCycle 0 + nsV x) = X (2 * Real.pi * i)) ∧
              (∃ tₑ, tₑ = sInf {t | 0 ≤ t ∧ ‖nsW (X t)‖ = s} ∧ 0 < tₑ ∧ ‖nsW (X tₑ)‖ = s ∧
                (∀ t ∈ Ico 0 tₑ, ‖nsW (X t)‖ < s) ∧
                (‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹ ≤ p * (2 * c) * tₑ ∧
                p * (2 * c) * (1 - s ^ 2) * tₑ ≤ (‖x‖ ^ (2 * p))⁻¹ - (s ^ (2 * p))⁻¹ ∧
                tₑ ≤ 2 * Real.pi * T ∧ 2 * Real.pi * T < tₑ + 2 * Real.pi ∧
                T = ⌈tₑ / (2 * Real.pi)⌉₊) ∧
              ∀ i < T, ∀ u ∈ Icc (2 * Real.pi * i) (2 * Real.pi * (i + 1)),
                ‖nsW ((poincareMap hK τ)^[i] (nsCycle 0 + nsV x) - nsCycle 0)‖ ≤
                  G * ‖X u - nsCycle u‖ ∧
                ‖X u - nsCycle u‖ ≤
                  G * ‖nsW ((poincareMap hK τ)^[i] (nsCycle 0 + nsV x) - nsCycle 0)‖) ∧
      (c < 0 → ∃ δ > 0, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ →
        (∀ k, (poincareMap hK τ)^[k] (nsCycle 0 + nsV x) =
          nsCycle 0 + nsV (nsW ((poincareMap hK τ)^[k] (nsCycle 0 + nsV x) - nsCycle 0))) ∧
        Tendsto (fun k : ℕ => (k : ℝ) *
          ‖nsW ((poincareMap hK τ)^[k] (nsCycle 0 + nsV x) - nsCycle 0)‖ ^ (2 * p))
          atTop (𝓝 (1 / (p * -(4 * Real.pi * c)))) ∧
        ∀ X : ℝ → Fin 4 → ℝ,
          (∀ t, HasDerivAt X (LocalField.localField (fun _ => nsField ω c p) 6 0 (X t)) t) →
          X 0 = nsCycle 0 + nsV x →
          (∀ k : ℕ, (poincareMap hK τ)^[k] (nsCycle 0 + nsV x) = X (2 * Real.pi * k)) ∧
          ∃ A B : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop,
            ∀ s ∈ Icc (2 * Real.pi * k) (2 * Real.pi * (k + 1)),
              A ≤ s * ‖X s - nsCycle (s - 2 * Real.pi * k)‖ ^ (2 * p) ∧
              s * ‖X s - nsCycle (s - 2 * Real.pi * k)‖ ^ (2 * p) ≤ B ∧
              s * Metric.infDist (X s) (range nsCycle) ^ (2 * p) ≤ B) := by
  obtain ⟨C, hC, K, hK, τ, r₁, hr₁0, hr₁2, hPp, hPD, hoff, harg, hsec, hplane, ⟨C', ρ, hρ, hb⟩,
    hD, hs, hFp, hback⟩ := nsField_setup ω c hp
  set μ := Complex.exp (2 * Real.pi * ω * Complex.I) with hμdef
  set N := 2 * p + 1 with hNdef
  set F := poincareMap hK τ with hFdef
  have hp0 : nsCycle 0 = ![1, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [nsCycle, NeimarkSackerCycles.join, unitCycle]
  have hμ : ‖μ‖ = 1 := by
    rw [hμdef, exp_two_pi_mul_I, Complex.norm_def, Complex.normSq_mk, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Real.sqrt_one]
  set a := nsCoeffs ω c p with hadef
  have ha0 : a 0 = μ := nsCoeffs_zero ω c hp
  have hPf : OrdGE 2 (nfPoly a N - MvPolynomial.C μ * MvPolynomial.X 0) := by
    rw [← ha0]; exact ordGE_nfPoly_sub a N
  -- the expansion is its own normal form (`U = z`)
  have hU : OrdGE 2 (MvPolynomial.X 0 - MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) := by
    simpa using ordGE_zero_poly 2
  have hconjP : (fun z => ev (MvPolynomial.X 0) (ev (nfPoly a N) z) -
      ev (nfPoly a N) (ev (MvPolynomial.X 0) z)) =O[𝓝 0] (fun z : ℂ => ‖z‖ ^ (N + 1)) :=
    (isBigO_zero _ _).congr_left fun z => by simp
  have hρ0 : ∀ i, 1 ≤ i → i < p → radialCoeff a N i = 0 := fun i hi hip => by
    rw [hadef, radialCoeff_nsCoeffs ω c hp hi hip.le, ite_eq_right hip.ne]
  have hρp : radialCoeff a N p = 4 * Real.pi * c := by
    rw [hadef, radialCoeff_nsCoeffs ω c hp hp le_rfl, ite_eq_left rfl]
  have h4π : (0 : ℝ) < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hφ : HasStrictFDerivAt (fun _ : ℝ² => (0 : Fin 4 → ℝ)) (0 : ℝ² →L[ℝ] (Fin 4 → ℝ)) 0 :=
    hasStrictFDerivAt_const _ _
  have hcyc : ∀ t, ‖nsCycle t‖ ≤ 6 := fun t => by
    rw [nsCycle]
    refine (norm_join_le _ _).trans ?_
    rw [norm_zero, add_zero]
    linarith [norm_unitCycle_le t]
  have hxs : ∀ t, HasDerivAt nsCycle
      (LocalField.localField (fun _ => nsField ω c p) 6 0 (nsCycle t)) t := fun t => by
    rw [LocalField.localField_eq (hcyc t)]; exact hasDerivAt_nsCycle ω c p t
  set Fp : ℝ² → ℝ² := fun x => nsW (F (nsCycle 0 + nsV x) - nsCycle 0) with hFpdef
  have hWp : nsW (nsCycle 0) = 0 := by ext i; fin_cases i <;> simp [nsW, hp0]
  have hFp' : (fun x : ℝ² => Map.cplx (Fp x) - ev (nfPoly a N) (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1) := hFp
  obtain ⟨hstep, hconj⟩ := conj_of_expansion hPf hFp' hU hconjP
  have hVn : ∀ x : ℝ², ‖nsV x‖ ≤ ‖x‖ := fun x => by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
    have h0 := PiLp.norm_apply_le x 0
    have h1 := PiLp.norm_apply_le x 1
    fin_cases i <;> simp [nsV_apply] <;> assumption
  -- the Poincaré map is read on `nsField` itself, for every cut-off radius `R ≥ 2`
  have hgerm : ∀ (R : ℝ), 2 ≤ R → ∀ (K' : NNReal)
      (hK' : LipschitzWith K' (LocalField.localField (fun _ => nsField ω c p) R 0))
      (ξ : Fin 4 → ℝ), ‖ξ - nsCycle 0‖ < r₁ → ∀ x : ℝ → Fin 4 → ℝ, x 0 = ξ →
      IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) → poincareMap hK' τ ξ = x (τ ξ) := by
    intro R hR K' hK' ξ hξ x hx0 hx
    have hξ2 : ‖ξ - nsCycle 0‖ < 1 / 2 := hξ.trans_le hr₁2
    have hn0 : ‖nsCycle 0‖ ≤ 1 := by
      rw [hp0]; refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      fin_cases i <;> simp
    have h1 : ‖pr1 ξ‖ ≤ 2 := (norm_pr1_le ξ).trans (by
      have := norm_le_norm_add_norm_sub' ξ (nsCycle 0)
      linarith)
    have h2 : sqr (pr2 ξ) < 1 := by
      have hp2 : pr2 ξ = pr2 (ξ - nsCycle 0) := by
        have h0 : pr2 (nsCycle 0) = 0 := by ext i; fin_cases i <;> simp [hp0, pr2]
        rw [map_sub, h0, sub_zero]
      have h3 : ‖pr2 ξ‖ < 1 / 2 := by rw [hp2]; exact (norm_pr2_le _).trans_lt hξ2
      have := sqr_le (pr2 ξ)
      nlinarith [norm_nonneg (pr2 ξ)]
    subst hx0
    exact nsField_poincareMap_cutoff ω c p hR hK' τ hx h1 h2
      (by linarith [abs_lt.1 (hoff _ hξ).1, Real.pi_pos])
  refine ⟨K, hK, τ, r₁, hr₁0, hPp, hPD, hoff, harg, fun ξ hξ hξ1 => (hsec ξ hξ hξ1).1,
    hgerm 6 (by norm_num) K hK,
    fun R hR K' hK' ξ hξ => by
      have hs1 : sqr (pr2 ξ) < 1 := by
        have hξ2 : ‖ξ - nsCycle 0‖ < 1 / 2 := hξ.trans_le hr₁2
        have hp2 : pr2 ξ = pr2 (ξ - nsCycle 0) := by
          have h0 : pr2 (nsCycle 0) = 0 := by ext i; fin_cases i <;> simp [hp0, pr2]
          rw [map_sub, h0, sub_zero]
        have h3 : ‖pr2 ξ‖ < 1 / 2 := by rw [hp2]; exact (norm_pr2_le _).trans_lt hξ2
        have := sqr_le (pr2 ξ)
        nlinarith [norm_nonneg (pr2 ξ)]
      obtain ⟨x, hx0, hx, -⟩ := nsField_exists_unique ω c p hs1
      rw [hgerm R hR K' hK' ξ hξ x hx0 hx, hgerm 6 (by norm_num) K hK ξ hξ x hx0 hx],
    fun x hx => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · exact hplane x ((hVn x).trans_lt hx)
  rotate_left
  · -- `c > 0`: the plane points near `p₀` end long orbit segments (`nsField_setup`)
    have hback := hback hc
    refine ⟨hback, fun y ρ' hS => ?_, ?_⟩
    · -- a surface through the small full backward orbits is the plane near `p₀`
      intro x hx
      have h := hS _ (hback ρ' x hx)
      rw [add_sub_cancel_left, nsW_nsV] at h
      simpa using h
    -- the escape on the invariant plane, an admissible surface (`y = 0`), from the
    -- planar escape bounds (`Map.NeimarkSackerEscape.escape_bounds`)
    refine ⟨Real.exp (K * (3 * Real.pi)) * (‖nsV‖ + 1) * (‖nsW‖ + 1), by positivity, ?_⟩
    obtain ⟨r₀, hr₀, hesc⟩ := Map.NeimarkSackerEscape.escape_bounds hμ hU ha0 hstep hconj hp
      (by omega) hρ0
      (by rw [hρp]; exact mul_pos h4π hc) (ε := 1 / 2) (by norm_num) (by norm_num)
    have hd : 0 < 2 * (‖nsV‖ + 1) := by positivity
    refine ⟨min r₀ (min r₁ (1 / (2 * (‖nsV‖ + 1)))),
      lt_min hr₀ (lt_min hr₁0 (one_div_pos.2 hd)), fun s hs0 hsr x hx0 hxS => ?_⟩
    have hs12 : s * (‖nsV‖ + 1) ≤ 1 / 2 := by
      have h := hsr.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ hd] at h; linarith
    -- the exit exists (`escape_bounds`, at `ε = 1/2`); the bounds are those of `t*`, and the
    -- `ε` bounds follow from them for `ε ≥ s²` (`eps_of_exact`)
    obtain ⟨hex, hall⟩ := plane_escape hp hc hK (r := r₁)
      (fun ξ hξ hξ1 => (hsec ξ hξ hξ1).2.2) hplane hxs
      (hsr.trans ((min_le_right _ _).trans (min_le_left _ _))) hs12 hx0 hxS
      (hesc s hs0 (hsr.trans (min_le_left _ _)) x hx0 hxS).1
    refine ⟨hex, fun T hT hTn => ?_⟩
    obtain ⟨hpl, hT0, hτ, d1, d2, hX⟩ := hall T hT hTn
    exact ⟨hpl, hT0, hτ, d1, d2, fun ε hε => eps_of_exact (mul_pos (by exact_mod_cast hp)
      (mul_pos h4π hc)) hs0 hT0 d1 d2 hε, hX⟩
  · -- the plane itself: the planar return map `Fp` and the flow between returns
    have hneg : radialCoeff a N p < 0 := by rw [hρp]; exact mul_neg_of_pos_of_neg h4π hc
    have hLAS := (neimarkSacker_of_normalForm hμ hU ha0 hstep hconj hp (by omega) hρ0).1 hneg
    obtain ⟨δa, hδa, hst⟩ := hLAS.1 r₁ hr₁0
    obtain ⟨δ₂, hδ₂, ht⟩ := ns_rate_tendsto hμ hU ha0 hstep hconj hp (by omega) hρ0 hneg
    refine ⟨min δa δ₂, lt_min hδa hδ₂, fun x hx0 hx => ?_⟩
    set ξ := nsCycle 0 + nsV x with hξ
    have hxa : ‖x - 0‖ < δa := by rw [sub_zero]; exact hx.trans_le (min_le_left _ _)
    have hsmall : ∀ k, ‖nsV (Fp^[k] x)‖ < r₁ := fun k =>
      (hVn _).trans_lt (by simpa using hst x hxa k)
    -- the returns stay on the plane
    have horb : ∀ k, F^[k] ξ = nsCycle 0 + nsV (Fp^[k] x) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hplane _ (hsmall k),
          Function.iterate_succ_apply']
        show _ = nsCycle 0 + nsV (nsW (F (nsCycle 0 + nsV (Fp^[k] x)) - nsCycle 0))
        rw [map_sub nsW, hWp, sub_zero]
    have hWk : ∀ k, nsW (F^[k] ξ - nsCycle 0) = Fp^[k] x := fun k => by
      rw [horb, add_sub_cancel_left, nsW_nsV]
    have hL : (1 / ((p : ℝ) * -radialCoeff a N p)) = 1 / (p * -(4 * Real.pi * c)) := by
      rw [hρp]
    have htk := (ht x hx0 (hx.trans_le (min_le_right _ _))).2
    rw [hL] at htk
    refine ⟨fun k => by rw [hWk]; exact horb k, htk.congr fun k => by rw [hWk], fun X hX hX0 =>
      plane_flow hK (r := r₁) (fun ξ hξ hξ1 => (hsec ξ hξ hξ1).2.2) hxs horb hsmall
        (one_div_pos.mpr (mul_pos (by exact_mod_cast hp) (neg_pos.2
          (mul_neg_of_pos_of_neg h4π hc)))) htk hX hX0⟩
  obtain ⟨y, hy, hWy, -, hv⟩ := ns_rate_of_jet hPp hPD hμ (N := N) (by omega) hres
    (nsSectionMatrix_nsV ω) (nsW_nsSectionMatrix ω) nsW_nsV (nsDeflated_mulVec ω)
    schurStable_nsDeflated hρ hb hφ rfl (fun _ => map_zero nsW) hD hPf hs
  obtain ⟨δ, hδ, hsurf, hLS, ⟨Cs, ϑ, hϑ0, hϑ1, hS⟩, hdich⟩ := hv (MvPolynomial.X 0) a N hU ha0
    hconjP p hp le_rfl hρ0 (by rw [hρp]; exact mul_neg_of_pos_of_neg h4π hc)
  rw [hρp] at hsurf hdich
  have hy' : y =O[𝓝 0] (fun x : ℝ² => ‖x‖ ^ (2 * p + 1)) := hy.congr_left fun x => sub_zero _
  obtain ⟨m₀, hm₀, cy, hyw⟩ := small_of_isBigO hy'
  -- the returns stay in a small ball (Lyapunov stability of `Π`)
  have hε₀0 : 0 < min r₁ (m₀ / (‖nsW‖ + 1)) := lt_min hr₁0 (div_pos hm₀ (by positivity))
  obtain ⟨η, hη, hLSη⟩ := hLS _ hε₀0
  refine ⟨y, hy', hWy, min δ η, lt_min hδ hη,
    fun x hx0 hx => hsurf x hx0 (hx.trans_le (min_le_left _ _)),
    fun e he => hdich e (he.trans_le (min_le_left _ _)), fun e he X hX hX0 => ?_⟩
  have hsm := hLSη e (he.trans_le (min_le_right _ _))
  have hL0 : 0 < 1 / ((p : ℝ) * -(4 * Real.pi * c)) := one_div_pos.mpr
    (mul_pos (by exact_mod_cast hp) (neg_pos.2 (mul_neg_of_pos_of_neg h4π hc)))
  obtain ⟨hXk, hgeo, hrate⟩ := flow_rate_of_returns hK (r := r₁)
    hoff (fun ξ hξ hξ1 => (hsec ξ hξ hξ1).2.2) hxs hyw hϑ0 hϑ1 hsm
    (hS e (he.trans_le (min_le_left _ _))) hX hX0 (by omega : 0 < 2 * p) hL0
  exact ⟨fun k => (hsm k).trans_le (min_le_left _ _), hXk, hgeo, hrate⟩

/-- **`ns_escape_of_jet` for `nsField ω c p`**, `p ≥ 1`, `c > 0`, `μ = e^{2πiω}`,
`μᵐ ≠ 1` (`1 ≤ m ≤ 2p + 2`). The Poincaré map `Π` of the cut-off field (`nsField_poincareMap`:
`Π(p₀) = p₀`, Jacobian `nsSectionMatrix ω`, `τ(ξ) = 2π − arg Z₁(ξ)` near `p₀`, and on the
section near `p₀` the time-`2π` map of `nsField`) satisfies the hypotheses of
`NeimarkSackerRateReduction.ns_escape_of_jet` with the splitting `nsV`, `nsW`, the candidate
`φ = 0` and the planar expansion `μ z (1 + 2πc |z|^{2p})` (`nsField_setup`, as for
`ns_rate_of_jet` in `nsField_rate`); so it has a surface `y = O(‖x‖^{2p+1})`, `W ∘ y = 0`, that
contains the small full backward orbits (every `q` ending orbit segments of every length in the
ball of radius `ρ` about `p₀`), and on which the returns from `p₀ + V x + y x` leave every small
punctured disc with `‖x‖^{−2p} − (4/s²)^p ≤ (1 + ε) 4πpc T`, `(1 − ε) 4πpc (T − 1) ≤ ‖x‖^{−2p}`
at every exit time `T` (the normal form `U = z`, `ρ_p = 4πc`). This surface is the invariant
plane near `p₀`: `y x = 0` for `‖x‖ < min r ρ` (the plane points there end such orbit segments,
`plane_backward`), so its escape is that of the plane in `nsField_rate`. -/
@[tmio T, powerlib_foundation] theorem nsField_escape_surface (ω c : ℝ) {p : ℕ} (hp : 1 ≤ p)
    (hres : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * p + 2 →
      Complex.exp (2 * Real.pi * ω * Complex.I) ^ m ≠ 1) (hc : 0 < c) :
    ∃ K : NNReal, ∃ hK : LipschitzWith K (LocalField.localField (fun _ => nsField ω c p) 6 0),
    ∃ τ : (Fin 4 → ℝ) → ℝ, ∃ r : ℝ, 0 < r ∧
      poincareMap hK τ (nsCycle 0) = nsCycle 0 ∧
      HasStrictFDerivAt (poincareMap hK τ)
        (Matrix.toLin' (nsSectionMatrix ω)).toContinuousLinearMap (nsCycle 0) ∧
      (∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r →
        τ ξ = 2 * Real.pi - Complex.arg (toComplex (pr1 ξ))) ∧
      (∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r → ξ 1 = 0 →
        ∀ x : ℝ → Fin 4 → ℝ, x 0 = ξ → IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
          poincareMap hK τ ξ = x (2 * Real.pi)) ∧
      ∃ y : ℝ² → (Fin 4 → ℝ), y =O[𝓝 0] (fun x => ‖x‖ ^ (2 * p + 1)) ∧
        (∀ x, nsW (y x) = 0) ∧ ∃ ρ > 0,
        (∀ q : Fin 4 → ℝ, (∀ k : ℕ, ∃ e : Fin 4 → ℝ,
            (∀ j < k, ‖(poincareMap hK τ)^[j] (nsCycle 0 + e) - nsCycle 0‖ < ρ) ∧
            (poincareMap hK τ)^[k] (nsCycle 0 + e) = q) →
          q - nsCycle 0 = nsV (nsW (q - nsCycle 0)) + y (nsW (q - nsCycle 0))) ∧
        (∀ x : ℝ², ‖x‖ < min r ρ → y x = 0) ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ r₀ > 0, ∀ s, 0 < s → s ≤ r₀ → ∀ x : ℝ², x ≠ 0 → ‖x‖ < s →
          (∃ T : ℕ,
            (∀ i < T, nsW ((poincareMap hK τ)^[i] (nsCycle 0 + (nsV x + y x)) - nsCycle 0) ≠ 0 ∧
              ‖nsW ((poincareMap hK τ)^[i] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)‖ < s) ∧
            ¬ (nsW ((poincareMap hK τ)^[T] (nsCycle 0 + (nsV x + y x)) - nsCycle 0) ≠ 0 ∧
              ‖nsW ((poincareMap hK τ)^[T] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)‖ < s)) ∧
          ∀ T : ℕ,
            (∀ i < T, nsW ((poincareMap hK τ)^[i] (nsCycle 0 + (nsV x + y x)) - nsCycle 0) ≠ 0 ∧
              ‖nsW ((poincareMap hK τ)^[i] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)‖ < s) →
            ¬ (nsW ((poincareMap hK τ)^[T] (nsCycle 0 + (nsV x + y x)) - nsCycle 0) ≠ 0 ∧
              ‖nsW ((poincareMap hK τ)^[T] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)‖ < s) →
            (∀ i ≤ T, (poincareMap hK τ)^[i] (nsCycle 0 + (nsV x + y x)) - nsCycle 0 =
              nsV (nsW ((poincareMap hK τ)^[i] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)) +
              y (nsW ((poincareMap hK τ)^[i] (nsCycle 0 + (nsV x + y x)) - nsCycle 0))) ∧
            (‖x‖ ^ (2 * p))⁻¹ - (4 / s ^ 2) ^ p ≤ (1 + ε) * (p * (4 * Real.pi * c)) * T ∧
            (1 - ε) * (p * (4 * Real.pi * c)) * (T - 1) ≤ (‖x‖ ^ (2 * p))⁻¹ := by
  obtain ⟨C, -, K, hK, τ, r, hr, -, hPp, hPD, -, harg, hsec, -, ⟨C', ρ, hρ, hb⟩,
    hD, hs, -, hback⟩ := nsField_setup ω c hp
  set μ := Complex.exp (2 * Real.pi * ω * Complex.I) with hμdef
  have hμ : ‖μ‖ = 1 := by
    rw [hμdef, exp_two_pi_mul_I, Complex.norm_def, Complex.normSq_mk, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Real.sqrt_one]
  set a := nsCoeffs ω c p with hadef
  have ha0 : a 0 = μ := nsCoeffs_zero ω c hp
  have hPf : OrdGE 2 (nfPoly a (2 * p + 1) - MvPolynomial.C μ * MvPolynomial.X 0) := by
    rw [← ha0]; exact ordGE_nfPoly_sub a _
  have hU : OrdGE 2 (MvPolynomial.X 0 - MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) := by
    simpa using ordGE_zero_poly 2
  have hconjP : (fun z => ev (MvPolynomial.X 0) (ev (nfPoly a (2 * p + 1)) z) -
      ev (nfPoly a (2 * p + 1)) (ev (MvPolynomial.X 0) z)) =O[𝓝 0]
      (fun z : ℂ => ‖z‖ ^ (2 * p + 1 + 1)) :=
    (isBigO_zero _ _).congr_left fun z => by simp
  have hρ0 : ∀ i, 1 ≤ i → i < p → radialCoeff a (2 * p + 1) i = 0 := fun i hi hip => by
    rw [hadef, radialCoeff_nsCoeffs ω c hp hi hip.le, ite_eq_right hip.ne]
  have hρp : radialCoeff a (2 * p + 1) p = 4 * Real.pi * c := by
    rw [hadef, radialCoeff_nsCoeffs ω c hp hp le_rfl, ite_eq_left rfl]
  have hφ : HasStrictFDerivAt (fun _ : ℝ² => (0 : Fin 4 → ℝ)) (0 : ℝ² →L[ℝ] (Fin 4 → ℝ)) 0 :=
    hasStrictFDerivAt_const _ _
  obtain ⟨y, hy, hWy, ⟨ρy, hρy, hsurf⟩, -, hv⟩ := ns_escape_of_jet hPp hPD hμ
    (N := 2 * p + 1) (by omega) hres (nsSectionMatrix_nsV ω) (nsW_nsSectionMatrix ω) nsW_nsV
    (nsDeflated_mulVec ω) schurStable_nsDeflated hρ hb hφ rfl (fun _ => map_zero nsW) hD hPf hs
  refine ⟨K, hK, τ, r, hr, hPp, hPD, fun ξ hξ => (harg ξ hξ).1,
    fun ξ hξ hξ1 => (hsec ξ hξ hξ1).1, y, hy.congr_left fun x => sub_zero _, hWy, ρy, hρy,
    hsurf, fun x hx => ?_, fun ε hε hε1 => ?_⟩
  · -- the plane points near `p₀` are on the surface
    have h := hsurf _ (hback hc ρy x hx)
    rw [add_sub_cancel_left, nsW_nsV] at h
    simpa using h
  obtain ⟨r₀, hr₀, hesc⟩ := hv (MvPolynomial.X 0) a (2 * p + 1) hU ha0 hconjP p hp le_rfl hρ0
    (by rw [hρp]; exact mul_pos (mul_pos (by norm_num) Real.pi_pos) hc) ε hε hε1
  refine ⟨r₀, hr₀, fun s hs hsr x hx0 hxs => ?_⟩
  have hsq : nfSq (MvPolynomial.X 0) x ^ p = ‖x‖ ^ (2 * p) := by
    rw [nfSq, ev_X0, Map.norm_cplx, pow_mul]
  have h := hesc s hs hsr x hx0 hxs
  rw [hsq, hρp] at h
  exact h

/-- **The deviation on the invariant plane**. Let `X` be a solution on `[0, ∞)` of
`nsField ω c p` from the invariant plane (`z₁(0) = (1, 0)`). Then `arg Z₁(0) = 0`,
`|z₁(0)|² = 1`, `z₁(t) = (cos t, sin t)`, so the returns are at `t_k = 2πk`,
`x_*(t − t_k) = nsCycle t`, and for `t ≥ 0`:
* the deviation is transverse, `X(t) − nsCycle(t) = (0, 0, z₂(t))`;
* its sup norm is the orbital distance `infDist(X(t), range nsCycle)`;
* its Euclidean norm `‖·‖₂` (`EuclideanSpace.equiv`) is `‖W X(t)‖ = |z₂(t)|`.
So, for `c < 0`, `0 < ‖W X(0)‖ < 1`, the asymptotics of `nsField_euclid_deviation` with `ψ = 0`
are those of the deviation from `nsCycle t` itself: `t ‖X(t) − nsCycle(t)‖₂^{2p} → 1/(2p|c|)`,
and for `ω ≠ 0` the sup norm (= the orbital distance) has `limsup t ‖X(t) − nsCycle(t)‖^{2p} =
1/(2p|c|)`, `liminf = 1/(2p|c|)/2^p`, no limit, both values attained along explicit times. -/
@[tmio T, powerlib_foundation] theorem nsField_plane_deviation (ω c : ℝ) (p : ℕ)
    {X : ℝ → Fin 4 → ℝ} (hX : IsIntegralCurveOn X (fun _ => nsField ω c p) (Ici 0))
    (h1 : pr1 (X 0) = unitCycle 0) :
    Complex.arg (toComplex (pr1 (X 0))) = 0 ∧ sqr (pr1 (X 0)) = 1 ∧
    ∀ t, 0 ≤ t → pr1 (X t) = unitCycle t ∧ X t - nsCycle t = join 0 (pr2 (X t)) ∧
      ‖X t - nsCycle t‖ = Metric.infDist (X t) (range nsCycle) ∧
      ‖(EuclideanSpace.equiv (Fin 4) ℝ).symm (X t - nsCycle t)‖ = ‖nsW (X t)‖ := by
  have hy1 := (isIntegralCurveOn_pr hX).1
  -- `z₁` stays on the cycle: `z₁(t) = (cos t, sin t)`
  have hpr1 : ∀ t, 0 ≤ t → pr1 (X t) = unitCycle t := by
    intro t ht
    have hsq : sqr (pr1 (X t)) = 1 := by
      have h := abs_sqr_sub_one_le_of_solution (fun s => by nlinarith [sq_nonneg (s - 1)]) hy1 t ht
      simp only [h1, sqr_unitCycle, sub_self, abs_zero] at h
      linarith [abs_nonpos_iff.1 h]
    have h := toComplex_planar_eq (by fun_prop) hy1 (by simp [h1, sqr_unitCycle]) ht
    simp only [hsq, h1, sqr_unitCycle, div_one, Real.sqrt_one, Complex.ofReal_one, mul_one,
      Complex.ofReal_one, one_mul] at h
    have h' : toComplex (pr1 (X t)) = Complex.exp (t * Complex.I) := by
      rw [h]; simp only [unitCycle, toComplex]; norm_num
      exact Complex.ext (by simp) (by simp)
    funext i; fin_cases i
    · have := congrArg Complex.re h'
      simpa [toComplex, unitCycle, Complex.exp_ofReal_mul_I_re] using this
    · have := congrArg Complex.im h'
      simpa [toComplex, unitCycle, Complex.exp_ofReal_mul_I_im] using this
  -- the deviation is the transverse coordinate
  have hdev : ∀ t, 0 ≤ t → X t - nsCycle t = join 0 (pr2 (X t)) := fun t ht => by
    conv_lhs => rw [← join_pr (X t), hpr1 t ht, nsCycle]
    funext i; fin_cases i <;> simp [NeimarkSackerCycles.join]
  have hjn : ∀ b : Fin 2 → ℝ, ‖join 0 b‖ = ‖b‖ := fun b => le_antisymm
    ((norm_join_le 0 b).trans (by simp)) (by simpa [pr2_join] using norm_pr2_le (join 0 b))
  have hinf : ∀ t, 0 ≤ t → ‖X t - nsCycle t‖ = Metric.infDist (X t) (range nsCycle) :=
    fun t ht => by
      rw [hdev t ht, hjn]
      refine le_antisymm (norm_pr2_le_infDist _) ((infDist_le _).trans ?_)
      rw [hpr1 t ht, Metric.infDist_zero_of_mem (mem_range_self t), zero_add]
  have heuc : ∀ t, 0 ≤ t →
      ‖(EuclideanSpace.equiv (Fin 4) ℝ).symm (X t - nsCycle t)‖ = ‖nsW (X t)‖ := fun t ht => by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, hdev t ht,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [NeimarkSackerCycles.join, nsW, sq_abs]
  have hz : toComplex (unitCycle 0) = 1 :=
    Complex.ext (by simp [toComplex, unitCycle]) (by simp [toComplex, unitCycle])
  exact ⟨by rw [h1, hz, Complex.arg_one], by rw [h1, sqr_unitCycle],
    fun t ht => ⟨hpr1 t ht, hdev t ht, hinf t ht, heuc t ht⟩⟩

/-! ## `c < 0`: the centre surface is not unique

For every `p ≥ 1` the field is explicitly integrable off `z₁ = 0`: `u = |z₁|^{−2} − 1` and
`Φ(|z₂|²) = e^{L(|z₂|²)}` both decay like `e^{−2t}`, so every level set `u = κ Φ(|z₂|²)` is
invariant. Over the plane they are the graphs `y_κ` (`nsCentre`), all `O(‖x‖^{4p})`; for
`c < 0` each carries the returns with the rate of the plane, and they are pairwise distinct. -/

/-- The time function of the transverse law `ṡ = 2c s^{p+1} (1 − s)`:
`L(s) = (∑_{j=1}^{p} s^{−j}/j + log(1 − s) − log s)/c`, with `dL/dt = −2` along it
(`dL/ds = −1/(c s^{p+1} (1 − s))`). -/
def nsCentreL (c : ℝ) (p : ℕ) (s : ℝ) : ℝ :=
  ((∑ j ∈ Finset.range p, (s ^ (j + 1))⁻¹ / ((j : ℝ) + 1)) + Real.log (1 - s) - Real.log s) / c

/-- `Φ(s) = e^{L(s)}` for `s ≠ 0`, `Φ(0) = 0`; along the transverse law `Φ(s(t)) = Φ(s(0)) e^{−2t}`,
like `|z₁|^{−2} − 1`, and for `c < 0` it is flat at `0`
(`Φ(s) ≤ 2 (cp)² s^{2p}`, `nsCentrePhi_le`). -/
def nsCentrePhi (c : ℝ) (p : ℕ) (s : ℝ) : ℝ := if s = 0 then 0 else Real.exp (nsCentreL c p s)

/-- **The centre graphs** of `nsField ω c p`, `c < 0`, `κ ∈ [0, 1]`: over `p₀ + V x` the point
with `z₁ = ((1 + κ Φ(‖x‖²))^{−1/2}, 0)`, i.e. `y_κ x = ((1 + κ Φ(‖x‖²))^{−1/2} − 1, 0, 0, 0)`; the
level sets `|z₁|^{−2} − 1 = κ Φ(|z₂|²)` are invariant, and `κ = 0` is the plane. -/
def nsCentre (c : ℝ) (p : ℕ) (κ : ℝ) (x : ℝ²) : Fin 4 → ℝ :=
  ![(Real.sqrt (1 + κ * nsCentrePhi c p (‖x‖ ^ 2)))⁻¹ - 1, 0, 0, 0]

/-- For `c < 0`, `p ≥ 1` and `0 < s ≤ 1/2`, `L(s) ≤ 1/(c p s^p) < 0` (the term `j = p` and
`log(1 − s) ≥ log s`). -/
@[tmio T, powerlib_foundation] private theorem nsCentreL_le
    {c s : ℝ} {p : ℕ} (hc : c < 0) (hp : 1 ≤ p) (hs0 : 0 < s) (hs : s ≤ 1 / 2) :
    nsCentreL c p s ≤ -(-(c * p * s ^ p))⁻¹ := by
  have hlog : Real.log s ≤ Real.log (1 - s) := Real.log_le_log hs0 (by linarith)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hsum : (s ^ p)⁻¹ / p ≤ ∑ j ∈ Finset.range p, (s ^ (j + 1))⁻¹ / ((j : ℝ) + 1) := by
    have h : (s ^ (p - 1 + 1))⁻¹ / (((p - 1 : ℕ) : ℝ) + 1) ≤
        ∑ j ∈ Finset.range p, (s ^ (j + 1))⁻¹ / ((j : ℝ) + 1) :=
      Finset.single_le_sum (f := fun j : ℕ => (s ^ (j + 1))⁻¹ / ((j : ℝ) + 1))
        (fun j _ => by positivity) (Finset.mem_range.2 (Nat.sub_lt hp one_pos))
    have e' : ((p - 1 : ℕ) : ℝ) + 1 = p := by rw [Nat.cast_sub hp]; push_cast; ring
    rwa [e', Nat.sub_add_cancel hp] at h
  unfold nsCentreL
  rw [div_le_iff_of_neg hc]
  have : -(-(c * p * s ^ p))⁻¹ * c = (s ^ p)⁻¹ / p := by
    field_simp [hc.ne, hp0.ne', hs0.ne']
  rw [this]; linarith

/-- For `c < 0`, `p ≥ 1` and `0 ≤ s ≤ 1/2`, `0 ≤ Φ(s) ≤ e^{1/(cps^p)} ≤ 2 (cp)² s^{2p}`. -/
@[tmio T, powerlib_foundation] private theorem nsCentrePhi_le
    {c s : ℝ} {p : ℕ} (hc : c < 0) (hp : 1 ≤ p) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    0 ≤ nsCentrePhi c p s ∧ nsCentrePhi c p s ≤ 2 * (c * p) ^ 2 * s ^ (2 * p) := by
  unfold nsCentrePhi
  split_ifs with h
  · exact ⟨le_rfl, by positivity⟩
  · have hs0' : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h)
    refine ⟨(Real.exp_pos _).le, ?_⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
    have hcs : 0 < -(c * p * s ^ p) := by
      have : 0 < (p : ℝ) * s ^ p := by positivity
      nlinarith
    have hx0 : 0 < (-(c * p * s ^ p))⁻¹ := inv_pos.2 hcs
    calc Real.exp (nsCentreL c p s) ≤ Real.exp (-(-(c * p * s ^ p))⁻¹) :=
          Real.exp_le_exp.2 (nsCentreL_le hc hp hs0' hs)
      _ = (Real.exp (-(c * p * s ^ p))⁻¹)⁻¹ := Real.exp_neg _
      _ ≤ (((-(c * p * s ^ p))⁻¹) ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity)
          (by nlinarith [Real.quadratic_le_exp_of_nonneg hx0.le])
      _ = 2 * (c * p) ^ 2 * s ^ (2 * p) := by
          rw [pow_mul', inv_div, inv_pow, div_inv_eq_mul]; ring

/-- `Φ ≥ 0`. -/
@[tmio T, powerlib_foundation] private theorem nsCentrePhi_nonneg
    (c : ℝ) (p : ℕ) (s : ℝ) : 0 ≤ nsCentrePhi c p s := by
  unfold nsCentrePhi; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]

/-- `∑_{j<p} s^{−(j+2)} + s^{−1} + (1 − s)^{−1} = (s^{p+1} (1 − s))^{−1}`: the partial fractions
of `dL/ds`. -/
@[tmio T, powerlib_foundation] private theorem centre_partial
    {s : ℝ} (hs0 : s ≠ 0) (hs1 : 1 - s ≠ 0) (p : ℕ) :
    ∑ j ∈ Finset.range p, (s ^ (j + 2))⁻¹ + s⁻¹ + (1 - s)⁻¹ = (s ^ (p + 1) * (1 - s))⁻¹ := by
  induction p with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add]; field_simp; ring
  | succ p ih =>
    rw [Finset.sum_range_succ]
    calc _ = (∑ j ∈ Finset.range p, (s ^ (j + 2))⁻¹ + s⁻¹ + (1 - s)⁻¹) + (s ^ (p + 2))⁻¹ := by
          ring
      _ = _ := by rw [ih]; field_simp; ring

/-- **The time function of `|z₂|²`**: along every solution of `nsField ω c p` with
`0 < |z₂(0)|² < 1`, `L(|z₂(t)|²) + 2t` is constant on `[0, ∞)`. -/
@[tmio T, powerlib_foundation] private theorem centre_L {ω c : ℝ} {p : ℕ} (hc : c ≠ 0)
    {X : ℝ → Fin 4 → ℝ}
    (hX : IsIntegralCurveOn X (fun _ => nsField ω c p) (Ici 0))
    (h2 : 0 < sqr (pr2 (X 0))) (h3 : sqr (pr2 (X 0)) < 1) {T : ℝ} (hT : 0 ≤ T) :
    nsCentreL c p (sqr (pr2 (X T))) + 2 * T = nsCentreL c p (sqr (pr2 (X 0))) := by
  have hy2 := (isIntegralCurveOn_pr hX).2
  set J : ℝ → ℝ := fun t => nsCentreL c p (sqr (pr2 (X t))) + 2 * t with hJ
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt J 0 (Ici 0) t := by
    intro t ht
    set σ := sqr (pr2 (X t)) with hσ
    have hs : HasDerivWithinAt (fun r => sqr (pr2 (X r))) (2 * (c * σ ^ p * (1 - σ)) * σ)
        (Ici 0) t := hasDerivWithinAt_sqr hy2 ht.1
    have hs0 : 0 < σ := sqr_pos (by fun_prop) hy2 h2 ht.1
    have hs1 : σ < 1 := sqr_lt_one hy2 h3 ht.1
    have hsum : HasDerivWithinAt
        (fun r => ∑ j ∈ Finset.range p, (sqr (pr2 (X r)) ^ (j + 1))⁻¹ / ((j : ℝ) + 1))
        (-(2 * (c * σ ^ p * (1 - σ)) * σ * ∑ j ∈ Finset.range p, (σ ^ (j + 2))⁻¹)) (Ici 0) t := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine HasDerivWithinAt.fun_sum
        (A := fun (j : ℕ) (r : ℝ) => (sqr (pr2 (X r)) ^ (j + 1))⁻¹ / ((j : ℝ) + 1))
        fun j _ => ?_
      have h := ((hs.pow (j + 1)).inv (pow_ne_zero _ hs0.ne')).div_const ((j : ℝ) + 1)
      refine h.congr_deriv ?_
      have hj : (j : ℝ) + 1 ≠ 0 := by positivity
      simp only [Pi.pow_apply, ← hσ, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
    have hL := ((hsum.add ((hs.const_sub 1).log (by linarith))).sub (hs.log hs0.ne')).div_const c
    have h : HasDerivWithinAt J _ (Ici 0) t :=
      hL.add (((hasDerivAt_id' t).const_mul 2).hasDerivWithinAt (s := Ici 0))
    refine h.congr_deriv ?_
    rw [← hσ]
    have hs1' : 1 - σ ≠ 0 := by linarith
    have hg := centre_partial hs0.ne' hs1' p
    rw [show ∑ j ∈ Finset.range p, (σ ^ (j + 2))⁻¹ = (σ ^ (p + 1) * (1 - σ))⁻¹ - σ⁻¹ - (1 - σ)⁻¹
      by linarith]
    field_simp
    ring
  have h := constant_of_has_deriv_right_zero (a := 0) (b := T)
    (fun r hr => (hd r hr).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun r hr => (hd r (Ico_subset_Icc_self hr)).mono (Ici_subset_Ici.2 hr.1)) T ⟨hT, le_rfl⟩
  simpa [hJ] using h

/-- The graph `κ = 0` is the plane. -/
@[tmio T, powerlib_foundation] private theorem nsCentre_zero (c : ℝ) (p : ℕ) :
    nsCentre c p 0 = 0 := by
  funext x i; fin_cases i <;> simp [nsCentre]

/-- The point `p₀ + V w + y_κ w` in coordinates. -/
@[tmio T, powerlib_foundation] private theorem centre_point
    (c : ℝ) (p : ℕ) (κ : ℝ) (w : ℝ²) : nsCycle 0 + (nsV w + nsCentre c p κ w) =
    ![(Real.sqrt (1 + κ * nsCentrePhi c p (‖w‖ ^ 2)))⁻¹, 0, w 0, w 1] := by
  funext i; fin_cases i <;> simp [nsCycle, NeimarkSackerCycles.join, unitCycle, nsV_apply, nsCentre]

/-- `|z₂|² = ‖w‖²` at `p₀ + V w + y_κ w`. -/
@[tmio T, powerlib_foundation] private theorem sqr_pr2_centre (c : ℝ) (p : ℕ) (κ : ℝ)
    (w : ℝ²) :
    sqr (pr2 (nsCycle 0 + (nsV w + nsCentre c p κ w))) = ‖w‖ ^ 2 := by
  rw [centre_point, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sqr, sq_abs]

/-- For `c < 0`, `p ≥ 1`, `κ ∈ [0, 1]` and `‖x‖² ≤ 1/2`,
`‖y_κ x‖ ≤ κ Φ(‖x‖²) ≤ 2 (cp)² ‖x‖^{4p}`. -/
@[tmio T, powerlib_foundation] private theorem norm_nsCentre_le
    {c κ : ℝ} {p : ℕ} (hc : c < 0) (hp : 1 ≤ p) (hκ : κ ∈ Icc (0 : ℝ) 1) {x : ℝ²}
    (hx : ‖x‖ ^ 2 ≤ 1 / 2) : ‖nsCentre c p κ x‖ ≤ 2 * (c * p) ^ 2 * ‖x‖ ^ (4 * p) := by
  obtain ⟨hΦ0, hΦ⟩ := nsCentrePhi_le hc hp (sq_nonneg ‖x‖) hx
  set Φ := nsCentrePhi c p (‖x‖ ^ 2)
  have hu0 : 0 ≤ κ * Φ := mul_nonneg hκ.1 hΦ0
  have hu : κ * Φ ≤ 2 * (c * p) ^ 2 * ‖x‖ ^ (4 * p) := by
    have e : (‖x‖ ^ 2) ^ (2 * p) = ‖x‖ ^ (4 * p) := by rw [← pow_mul]; ring_nf
    calc κ * Φ ≤ 1 * Φ := mul_le_mul_of_nonneg_right hκ.2 hΦ0
      _ ≤ 2 * (c * p) ^ 2 * ‖x‖ ^ (4 * p) := by rw [one_mul, ← e]; exact hΦ
  set v := Real.sqrt (1 + κ * Φ)
  have hv1 : 1 ≤ v := Real.one_le_sqrt.2 (by linarith)
  have hv2 : v ^ 2 = 1 + κ * Φ := Real.sq_sqrt (by linarith)
  have hvi : v * v⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hvi1 : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1
  have hvi2 : 2 - v ≤ v⁻¹ := by nlinarith [sq_nonneg (v - 1)]
  have h0 : |v⁻¹ - 1| ≤ κ * Φ := by
    rw [abs_le]; constructor <;> nlinarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  fin_cases i
  · simpa [nsCentre, Real.norm_eq_abs] using h0.trans hu
  all_goals simp [nsCentre]; positivity

/-- **One return on a centre graph** (`c < 0`, `κ ≥ 0`): if `Π` is the time-`2π` map of
`nsField ω c p` on the section near `p₀`, then `Π` maps `p₀ + V w + y_κ w` (`‖w‖ < 1`, in the
ball) to `p₀ + V w' + y_κ w'` with `w' = W Π(…)`, `‖w'‖ ≤ ‖w‖` (`z₁` turns by `2π`, and
`(|z₁|^{−2} − 1) e^{−L(|z₂|²)}` is a first integral: `centre_u`, `centre_L`). -/
@[tmio T, powerlib_foundation] private theorem centre_step
    {ω c : ℝ} {p : ℕ} (hc : c < 0) {P : (Fin 4 → ℝ) → Fin 4 → ℝ} {r : ℝ}
    (hsec : ∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r → ξ 1 = 0 →
      ∀ x : ℝ → Fin 4 → ℝ, x 0 = ξ → IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
        P ξ = x (2 * Real.pi))
    {κ : ℝ} (hκ : 0 ≤ κ) {w : ℝ²} (hw : ‖w‖ < 1) (hr : ‖nsV w + nsCentre c p κ w‖ < r) :
    P (nsCycle 0 + (nsV w + nsCentre c p κ w)) =
      nsCycle 0 + (nsV (nsW (P (nsCycle 0 + (nsV w + nsCentre c p κ w)))) +
        nsCentre c p κ (nsW (P (nsCycle 0 + (nsV w + nsCentre c p κ w))))) ∧
    ‖nsW (P (nsCycle 0 + (nsV w + nsCentre c p κ w)))‖ ≤ ‖w‖ := by
  set Φ0 := nsCentrePhi c p (‖w‖ ^ 2) with hΦ0
  have hΦ0n : 0 ≤ Φ0 := nsCentrePhi_nonneg _ _ _
  set a := (Real.sqrt (1 + κ * Φ0))⁻¹ with ha
  have hu : 0 < 1 + κ * Φ0 := by positivity
  have ha0 : 0 < a := inv_pos.2 (Real.sqrt_pos.2 hu)
  have ha2 : a ^ 2 = (1 + κ * Φ0)⁻¹ := by rw [ha, inv_pow, Real.sq_sqrt hu.le]
  set ξ := nsCycle 0 + (nsV w + nsCentre c p κ w) with hξdef
  have hξ : ξ = ![a, 0, w 0, w 1] := centre_point c p κ w
  have hp1 : pr1 ξ = ![a, 0] := by rw [hξ]; funext i; fin_cases i <;> simp
  have hp2 : sqr (pr2 ξ) = ‖w‖ ^ 2 := sqr_pr2_centre c p κ w
  have hs1 : sqr (pr2 ξ) < 1 := by rw [hp2]; nlinarith [norm_nonneg w]
  obtain ⟨X, hX0, hX, -⟩ := nsField_exists_unique ω c p hs1
  have hP : P ξ = X (2 * Real.pi) :=
    hsec ξ (by simpa [hξdef] using hr) (by rw [hξ]; simp) X hX0 hX
  obtain ⟨hy1, hy2⟩ := isIntegralCurveOn_pr hX
  have hq0 : sqr (pr1 (X 0)) = a ^ 2 := by rw [hX0, hp1]; simp [sqr]
  have hq0p : 0 < sqr (pr1 (X 0)) := by rw [hq0]; positivity
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  have hZ := toComplex_planar_eq (by fun_prop) hy1 hq0p h2pi
  have he : Complex.exp (((1 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast; rw [one_mul]; exact Complex.exp_two_pi_mul_I
  set q₁ := sqr (pr1 (X (2 * Real.pi))) with hq₁
  have hq1p : 0 < q₁ := sqr_pos (by fun_prop) hy1 hq0p h2pi
  have hsqrt : Real.sqrt (q₁ / sqr (pr1 (X 0))) * a = Real.sqrt q₁ := by
    rw [hq0, Real.sqrt_div' _ (by positivity), Real.sqrt_sq ha0.le, div_mul_cancel₀ _ ha0.ne']
  have hpa : toComplex (pr1 (X 0)) = (a : ℂ) := by
    rw [hX0, hp1]; apply Complex.ext <;> simp [toComplex]
  rw [he, one_mul, hpa, ← Complex.ofReal_mul, hsqrt] at hZ
  have hX20 : pr1 (X (2 * Real.pi)) 0 = Real.sqrt q₁ := by
    simpa [toComplex] using congrArg Complex.re hZ
  have hX21 : pr1 (X (2 * Real.pi)) 1 = 0 := by
    simpa [toComplex] using congrArg Complex.im hZ
  set s₁ := sqr (pr2 (X (2 * Real.pi))) with hs₁
  have hs₁le : s₁ ≤ ‖w‖ ^ 2 := by
    have := sqr_le_of_nonpos hc.le hy2 (by rwa [hX0]) _ h2pi
    simpa [hX0, hp2] using this
  have hw' : ‖nsW (X (2 * Real.pi))‖ ^ 2 = s₁ := sq_norm_nsW _
  have hq1 : q₁⁻¹ = 1 + κ * nsCentrePhi c p s₁ := by
    by_cases hw0 : w = 0
    · have hΦ00 : Φ0 = 0 := by simp [hΦ0, hw0, nsCentrePhi]
      have ha1 : a ^ 2 = 1 := by rw [ha2, hΦ00]; simp
      have hq1 : q₁ = 1 := by
        have h := abs_sqr_sub_one_le_of_solution (fun s => by nlinarith [sq_nonneg (s - 1)])
          hy1 _ h2pi
        rw [hq0, ha1, sub_self, abs_zero] at h
        linarith [abs_nonpos_iff.1 h]
      have hs0 : s₁ = 0 := le_antisymm (by simpa [hw0] using hs₁le) (sqr_nonneg _)
      simp [hq1, hs0, nsCentrePhi]
    · have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      have h2' : 0 < sqr (pr2 (X 0)) := by rw [hX0, hp2]; positivity
      have hu1 := centre_u hX hq0p h2pi
      have hL1 := centre_L hc.ne hX h2' (by rwa [hX0]) h2pi
      have hs₁p : 0 < s₁ := sqr_pos (by fun_prop) hy2 h2' h2pi
      rw [hq0, ha2, inv_inv, add_sub_cancel_left] at hu1
      rw [hX0, hp2] at hL1
      have hΦ0e : Φ0 = Real.exp (nsCentreL c p (‖w‖ ^ 2)) := by
        simp [hΦ0, nsCentrePhi, hw0]
      rw [hΦ0e, ← hL1, Real.exp_add] at hu1
      have hE := Real.exp_pos (2 * (2 * Real.pi))
      have : q₁⁻¹ - 1 = κ * Real.exp (nsCentreL c p s₁) := by
        apply mul_right_cancel₀ hE.ne'; rw [hu1]; ring
      simp only [nsCentrePhi, hs₁p.ne', ↓reduceIte]; linarith
  have hq1s : Real.sqrt q₁ = (Real.sqrt (1 + κ * nsCentrePhi c p s₁))⁻¹ := by
    rw [← Real.sqrt_inv, ← hq1, inv_inv]
  refine ⟨?_, ?_⟩
  · rw [hP, centre_point, hw']
    conv_lhs => rw [← join_pr (X (2 * Real.pi))]
    funext i; fin_cases i
    · simp [NeimarkSackerCycles.join, hX20, hq1s]
    · simp [NeimarkSackerCycles.join, hX21]
    · simp [NeimarkSackerCycles.join, nsW]
    · simp [NeimarkSackerCycles.join, nsW]
  · rw [hP]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (hw' ▸ hs₁le)

/-- **Decoupling**: on the section near `p₀`, the transverse coordinate `W Π ξ` of the time-`2π`
map of `nsField` depends only on `z₂(ξ)` (`z₁` and `z₂` evolve separately). -/
@[tmio T, powerlib_foundation] private theorem nsW_section_eq
    {ω c : ℝ} {p : ℕ} {P : (Fin 4 → ℝ) → Fin 4 → ℝ} {r : ℝ}
    (hsec : ∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r → ξ 1 = 0 →
      ∀ x : ℝ → Fin 4 → ℝ, x 0 = ξ → IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
        P ξ = x (2 * Real.pi))
    {ξ ξ' : Fin 4 → ℝ} (h : ‖ξ - nsCycle 0‖ < r) (h' : ‖ξ' - nsCycle 0‖ < r) (h1 : ξ 1 = 0)
    (h1' : ξ' 1 = 0) (h2 : pr2 ξ = pr2 ξ') (h3 : sqr (pr2 ξ) < 1) :
    nsW (P ξ) = nsW (P ξ') := by
  obtain ⟨X, hX0, hX, -⟩ := nsField_exists_unique ω c p h3
  obtain ⟨X', hX0', hX', hu⟩ := nsField_exists_unique ω c p (h2 ▸ h3 : sqr (pr2 ξ') < 1)
  have hY := isIntegralCurveOn_join (c := c) (p := p) (isIntegralCurveOn_pr hX').1
    (isIntegralCurveOn_pr hX).2
  have hY0 : join (pr1 (X' 0)) (pr2 (X 0)) = ξ' := by rw [hX0, hX0', h2, join_pr]
  have hE := hu _ hY0 hY (show (0 : ℝ) ≤ 2 * Real.pi from Real.two_pi_pos.le)
  rw [hsec ξ h h1 X hX0 hX, hsec ξ' h' h1' X' hX0' hX', ← hE]
  simp only [nsW, ContinuousLinearMap.comp_apply, pr2_join]

/-- **The returns on a centre graph** (`c < 0`, `p ≥ 1`, `κ ∈ [0, 1]`): for
`‖x‖ < min (1/2) (r/(2 + 2(pc)²))` all returns of `p₀ + V x + y_κ x` stay on the graph, with the
transverse coordinates `w` of the returns of `p₀ + V x` on the plane, `‖V w‖ < r`. -/
@[tmio T, powerlib_foundation] private theorem centre_orbit
    {ω c : ℝ} {p : ℕ} (hc : c < 0) (hp : 1 ≤ p) {P : (Fin 4 → ℝ) → Fin 4 → ℝ} {r : ℝ}
    (hsec : ∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r → ξ 1 = 0 →
      ∀ x : ℝ → Fin 4 → ℝ, x 0 = ξ → IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
        P ξ = x (2 * Real.pi))
    {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) {x : ℝ²}
    (hx : ‖x‖ < min (1 / 2) (r / (2 + 2 * (p * c) ^ 2))) (k : ℕ) :
    ∃ w : ℝ², ‖w‖ ≤ ‖x‖ ∧
      P^[k] (nsCycle 0 + (nsV x + nsCentre c p κ x)) = nsCycle 0 + (nsV w + nsCentre c p κ w) ∧
      P^[k] (nsCycle 0 + nsV x) = nsCycle 0 + nsV w ∧ ‖nsV w‖ < r := by
  have hx2 : ‖x‖ < 1 / 2 := hx.trans_le (min_le_left _ _)
  have hball : ∀ κ' ∈ Icc (0 : ℝ) 1, ∀ w : ℝ², ‖w‖ ≤ ‖x‖ → ‖nsV w + nsCentre c p κ' w‖ < r := by
    intro κ' hκ' w hw
    have hw2 : ‖w‖ < 1 / 2 := hw.trans_lt hx2
    have hwr : ‖w‖ < r / (2 + 2 * (p * c) ^ 2) :=
      hw.trans_lt (hx.trans_le (min_le_right _ _))
    have hV : ‖nsV w‖ ≤ ‖w‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => ?_
      fin_cases i <;> simp [nsV_apply]
      · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
      · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 1
    have hy := norm_nsCentre_le hc hp hκ' (x := w) (by nlinarith [norm_nonneg w])
    have h4 : ‖w‖ ^ (4 * p) ≤ ‖w‖ :=
      pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)
    have h2c : 0 < 2 + 2 * (p * c) ^ 2 := by positivity
    rw [lt_div_iff₀ h2c] at hwr
    have hcp : 0 ≤ 2 * (c * p) ^ 2 := by positivity
    calc ‖nsV w + nsCentre c p κ' w‖ ≤ ‖nsV w‖ + ‖nsCentre c p κ' w‖ := norm_add_le _ _
      _ ≤ ‖w‖ + 2 * (c * p) ^ 2 * ‖w‖ := by nlinarith
      _ < r := by nlinarith [norm_nonneg w]
  have hV0 : ∀ w : ℝ², ‖w‖ ≤ ‖x‖ → ‖nsV w‖ < r := fun w hw => by
    simpa [nsCentre_zero] using hball 0 ⟨le_rfl, zero_le_one⟩ w hw
  suffices h : ∃ w : ℝ², ‖w‖ ≤ ‖x‖ ∧
      P^[k] (nsCycle 0 + (nsV x + nsCentre c p κ x)) = nsCycle 0 + (nsV w + nsCentre c p κ w) ∧
      P^[k] (nsCycle 0 + nsV x) = nsCycle 0 + nsV w by
    obtain ⟨w, hw, h1, h2⟩ := h
    exact ⟨w, hw, h1, h2, hV0 w hw⟩
  induction k with
  | zero => exact ⟨x, le_rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw, h1, h2⟩ := ih
    have hw1 : ‖w‖ < 1 := by linarith
    have hb := hball κ hκ w hw
    have hb0 := hball 0 ⟨le_rfl, zero_le_one⟩ w hw
    obtain ⟨hs, hn⟩ := centre_step hc hsec hκ.1 hw1 hb
    obtain ⟨hs0, -⟩ := centre_step hc hsec le_rfl hw1 hb0
    simp only [nsCentre_zero, Pi.zero_apply, add_zero] at hs0 hb0
    have hW : nsW (P (nsCycle 0 + (nsV w + nsCentre c p κ w))) = nsW (P (nsCycle 0 + nsV w)) := by
      refine nsW_section_eq hsec (by simpa using hb) (by simpa using hb0)
        (by rw [centre_point]; simp)
        (by simp [nsCycle, NeimarkSackerCycles.join, nsV_apply, unitCycle])
        (by rw [centre_point]; funext i; fin_cases i <;> simp [nsCycle, NeimarkSackerCycles.join,
          nsV_apply]) ?_
      rw [sqr_pr2_centre]; nlinarith [norm_nonneg w]
    refine ⟨nsW (P (nsCycle 0 + (nsV w + nsCentre c p κ w))), hn.trans hw, ?_, ?_⟩
    · rw [iterate_succ_apply', h1]; exact hs
    · rw [iterate_succ_apply', h2, hW]; exact hs0

/-- **One return near `p₀`, `c < 0`** (`p ≥ 1`): for `‖ξ − p₀‖ < min r (1/2)`,
`|z₁|^{−2} − 1` shrinks by `e^{−2τ} ≤ e^{−2π}` and `L(|z₂|²)` drops by `2τ ≥ 2π` (or `z₂` stays
`0`); with the bounds `0 < |z₁(ξ)|²`, `||z₁(ξ)|^{−2} − 1| ≤ 3`, `|z₂(ξ)|² ≤ 1/2`. -/
@[tmio T, powerlib_foundation] private theorem backward_step
    {ω c : ℝ} {p : ℕ} (hc : c < 0) {P : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {τ : (Fin 4 → ℝ) → ℝ} {r : ℝ}
    (hoff : ∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r →
      |τ ξ - 2 * Real.pi| < Real.pi ∧ P ξ 1 = 0)
    (hsol : ∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r →
      ∀ x : ℝ → Fin 4 → ℝ, x 0 = ξ → IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
        P ξ = x (τ ξ))
    {ξ : Fin 4 → ℝ} (hξr : ‖ξ - nsCycle 0‖ < r) (hξ : ‖ξ - nsCycle 0‖ < 1 / 2) :
    0 < sqr (pr1 ξ) ∧ |(sqr (pr1 ξ))⁻¹ - 1| ≤ 3 ∧ sqr (pr2 ξ) ≤ 1 / 2 ∧
    0 < sqr (pr1 (P ξ)) ∧
    |(sqr (pr1 (P ξ)))⁻¹ - 1| ≤ Real.exp (-(2 * Real.pi)) * |(sqr (pr1 ξ))⁻¹ - 1| ∧
    (sqr (pr2 ξ) = 0 → sqr (pr2 (P ξ)) = 0) ∧
    (0 < sqr (pr2 ξ) → 0 < sqr (pr2 (P ξ)) ∧
      nsCentreL c p (sqr (pr2 (P ξ))) ≤ nsCentreL c p (sqr (pr2 ξ)) - 2 * Real.pi) := by
  have hp0 : nsCycle 0 = ![1, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [nsCycle, NeimarkSackerCycles.join, unitCycle]
  have hb : ∀ i, |ξ i - nsCycle 0 i| < 1 / 2 := fun i => by
    have := norm_le_pi_norm (ξ - nsCycle 0) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    exact this.trans_lt hξ
  have h0 := abs_lt.1 (hb 0)
  have h1 := abs_lt.1 (hb 1)
  have h2 := abs_lt.1 (hb 2)
  have h3 := abs_lt.1 (hb 3)
  simp only [hp0] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  have hQ : sqr (pr1 ξ) = ξ 0 ^ 2 + ξ 1 ^ 2 := by simp [sqr]
  have hS : sqr (pr2 ξ) = ξ 2 ^ 2 + ξ 3 ^ 2 := by simp [sqr]
  have hQ0 : 1 / 4 < sqr (pr1 ξ) := by rw [hQ]; nlinarith
  have hQ0' : 0 < sqr (pr1 ξ) := by linarith
  have hS2 : sqr (pr2 ξ) ≤ 1 / 2 := by rw [hS]; nlinarith
  have hU3 : |(sqr (pr1 ξ))⁻¹ - 1| ≤ 3 := by
    have hQi := mul_inv_cancel₀ hQ0'.ne'
    have hQp := inv_pos.2 hQ0'
    rw [abs_le]; constructor <;> nlinarith
  have hs1 : sqr (pr2 ξ) < 1 := by linarith
  obtain ⟨X, hX0, hX, -⟩ := nsField_exists_unique ω c p hs1
  have hP : P ξ = X (τ ξ) := hsol ξ hξr X hX0 hX
  have hτ := abs_lt.1 (hoff ξ hξr).1
  have hτ0 : 0 ≤ τ ξ := by linarith [Real.pi_pos]
  obtain ⟨hy1, hy2⟩ := isIntegralCurveOn_pr hX
  have hq0 : 0 < sqr (pr1 (X 0)) := by rwa [hX0]
  have hu := centre_u hX hq0 hτ0
  rw [hX0, ← hP] at hu
  refine ⟨hQ0', hU3, hS2, ?_, ?_, ?_, ?_⟩
  · rw [hP]; exact sqr_pos (by fun_prop) hy1 hq0 hτ0
  · have hE : Real.exp (-(2 * Real.pi)) * Real.exp (2 * Real.pi) = 1 := by
      rw [← Real.exp_add]; simp
    have hle : Real.exp (2 * Real.pi) ≤ Real.exp (2 * τ ξ) := Real.exp_le_exp.2 (by linarith)
    have habs : |(sqr (pr1 (P ξ)))⁻¹ - 1| * Real.exp (2 * τ ξ) = |(sqr (pr1 ξ))⁻¹ - 1| := by
      rw [← hu, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hpos := Real.exp_pos (-(2 * Real.pi))
    have hA := abs_nonneg ((sqr (pr1 (P ξ)))⁻¹ - 1)
    calc |(sqr (pr1 (P ξ)))⁻¹ - 1|
        = Real.exp (-(2 * Real.pi)) * (|(sqr (pr1 (P ξ)))⁻¹ - 1| * Real.exp (2 * Real.pi)) := by
          rw [mul_comm, mul_assoc, mul_comm (Real.exp _), hE, mul_one]
      _ ≤ Real.exp (-(2 * Real.pi)) * |(sqr (pr1 ξ))⁻¹ - 1| := by
          rw [← habs]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hA) hpos.le
  · intro h0
    rw [hP]
    refine le_antisymm ?_ (sqr_nonneg _)
    have := sqr_le_of_nonpos hc.le hy2 (by rwa [hX0]) _ hτ0
    rwa [hX0, h0] at this
  · intro h0
    have h0' : 0 < sqr (pr2 (X 0)) := by rwa [hX0]
    have hL := centre_L hc.ne hX h0' (by rwa [hX0]) hτ0
    rw [hX0, ← hP] at hL
    exact ⟨hP ▸ sqr_pos (by fun_prop) hy2 h0' hτ0, by linarith⟩

/-- **Backward orbits for `c < 0`** (`p ≥ 1`): if `Π` maps the ball of radius `ρ ≤ min r (1/2)`
into the unit ball about `p₀`, the only point that ends orbit segments of every length in that
ball is `p₀`: along a segment of length `k`, `||z₁|^{−2} − 1| ≤ 3 e^{−2πk}` and
`L(|z₂|²) ≤ −2πk` (or `z₂ = 0`) at the end. -/
@[tmio T, powerlib_foundation] private theorem centre_backward
    {ω c : ℝ} {p : ℕ} (hc : c < 0) (hp : 1 ≤ p) {P : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {τ : (Fin 4 → ℝ) → ℝ} {r ρ : ℝ} (hρr : ρ ≤ r) (hρ2 : ρ ≤ 1 / 2)
    (hoff : ∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r →
      |τ ξ - 2 * Real.pi| < Real.pi ∧ P ξ 1 = 0)
    (hsol : ∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r →
      ∀ x : ℝ → Fin 4 → ℝ, x 0 = ξ → IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
        P ξ = x (τ ξ))
    (hcont : ∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < ρ → ‖P ξ - nsCycle 0‖ < 1)
    {q : Fin 4 → ℝ}
    (hq : ∀ k : ℕ, ∃ e : Fin 4 → ℝ, (∀ j < k, ‖P^[j] (nsCycle 0 + e) - nsCycle 0‖ < ρ) ∧
      P^[k] (nsCycle 0 + e) = q) : q = nsCycle 0 := by
  have hstep := fun ξ (h : ‖ξ - nsCycle 0‖ < ρ) =>
    backward_step hc hoff hsol (h.trans_le hρr) (h.trans_le hρ2)
  have hchain : ∀ k : ℕ, 0 < k → 0 < sqr (pr1 q) ∧
      |(sqr (pr1 q))⁻¹ - 1| ≤ 3 * Real.exp (-(2 * Real.pi)) ^ k ∧
      (sqr (pr2 q) = 0 ∨ (0 < sqr (pr2 q) ∧ nsCentreL c p (sqr (pr2 q)) ≤ -(2 * Real.pi * k))) := by
    intro k hk
    obtain ⟨e, he, hek⟩ := hq k
    have key : ∀ j ≤ k, 0 < sqr (pr1 (P^[j] (nsCycle 0 + e))) ∧
        |(sqr (pr1 (P^[j] (nsCycle 0 + e))))⁻¹ - 1| ≤ 3 * Real.exp (-(2 * Real.pi)) ^ j ∧
        (sqr (pr2 (P^[j] (nsCycle 0 + e))) = 0 ∨ (0 < sqr (pr2 (P^[j] (nsCycle 0 + e))) ∧
          nsCentreL c p (sqr (pr2 (P^[j] (nsCycle 0 + e)))) ≤ -(2 * Real.pi * j))) := by
      intro j hj
      induction j with
      | zero =>
        obtain ⟨h1, h2, h3, -⟩ := hstep _ (he 0 hk)
        refine ⟨h1, by simpa using h2, ?_⟩
        rcases (sqr_nonneg (pr2 (P^[0] (nsCycle 0 + e)))).eq_or_lt with h | h
        · exact Or.inl h.symm
        · refine Or.inr ⟨h, ?_⟩
          have hL := nsCentreL_le hc hp h h3
          have : 0 < (-(c * p * sqr (pr2 (P^[0] (nsCycle 0 + e))) ^ p))⁻¹ := by
            have : 0 < (p : ℝ) * sqr (pr2 (P^[0] (nsCycle 0 + e))) ^ p := by
              have : (0 : ℝ) < p := by exact_mod_cast hp
              positivity
            exact inv_pos.2 (by nlinarith)
          simp only [CharP.cast_eq_zero, mul_zero, neg_zero]; linarith
      | succ j ih =>
        obtain ⟨-, hU, hS⟩ := ih (by omega)
        obtain ⟨-, -, -, h1, h2, h3, h4⟩ := hstep _ (he j (by omega))
        rw [iterate_succ_apply']
        refine ⟨h1, ?_, ?_⟩
        · calc _ ≤ _ := h2
            _ ≤ Real.exp (-(2 * Real.pi)) * (3 * Real.exp (-(2 * Real.pi)) ^ j) :=
              mul_le_mul_of_nonneg_left hU (Real.exp_pos _).le
            _ = _ := by ring
        · rcases hS with hS | ⟨hS0, hSL⟩
          · exact Or.inl (h3 hS)
          · obtain ⟨h5, h6⟩ := h4 hS0
            refine Or.inr ⟨h5, ?_⟩
            push_cast; linarith
    rw [← hek]; exact key k le_rfl
  obtain ⟨e₁, he₁, he₁q⟩ := hq 1
  have hξ₁ := he₁ 0 one_pos
  simp only [iterate_zero, id] at hξ₁
  simp only [iterate_one] at he₁q
  have hq1 : q 1 = 0 := by rw [← he₁q]; exact (hoff _ (hξ₁.trans_le hρr)).2
  have hqn : ‖q - nsCycle 0‖ < 1 := by rw [← he₁q]; exact hcont _ hξ₁
  have hpos := (hchain 1 one_pos).1
  have hU : (sqr (pr1 q))⁻¹ - 1 = 0 := by
    by_contra hne
    have ha := abs_pos.2 hne
    obtain ⟨k, hk⟩ := exists_nat_gt (3 / |(sqr (pr1 q))⁻¹ - 1|)
    have hk0 : 0 < k := by
      have : (0 : ℝ) < k := (by positivity : (0 : ℝ) < 3 / _).trans hk
      exact_mod_cast this
    have h := (hchain k hk0).2.1
    have hE : Real.exp (-(2 * Real.pi)) ^ k * (2 * Real.pi * k + 1) ≤ 1 := by
      rw [← Real.exp_nat_mul]
      calc _ ≤ Real.exp (k * -(2 * Real.pi)) * Real.exp (2 * Real.pi * k) :=
            mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; ring_nf; simp
    rw [div_lt_iff₀ ha] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    have h2 : |(sqr (pr1 q))⁻¹ - 1| * (2 * Real.pi * k + 1) ≤
        3 * Real.exp (-(2 * Real.pi)) ^ k * (2 * Real.pi * k + 1) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    nlinarith [Real.two_le_pi]
  have hS : sqr (pr2 q) = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := exists_nat_gt (-nsCentreL c p (sqr (pr2 q)))
    rcases (hchain (k + 1) k.succ_pos).2.2 with h | ⟨-, h⟩
    · exact hne h
    · push_cast at h; nlinarith [Real.two_le_pi]
  have hb0 := norm_le_pi_norm (q - nsCycle 0) 0
  rw [Pi.sub_apply, Real.norm_eq_abs] at hb0
  have hp0 : nsCycle 0 = ![1, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [nsCycle, NeimarkSackerCycles.join, unitCycle]
  rw [hp0] at hb0 ⊢
  have hb0' := abs_lt.1 (hb0.trans_lt (by rwa [hp0] at hqn))
  simp only [Matrix.cons_val_zero] at hb0'
  have hQ1 : sqr (pr1 q) = 1 := by
    have := inv_eq_one.1 (sub_eq_zero.1 hU); exact this
  simp only [sqr, pr1_apply, pr2_apply] at hQ1 hS
  norm_num [hq1] at hQ1 hS
  have h2 : q 2 = 0 := by nlinarith [sq_nonneg (q 2), sq_nonneg (q 3)]
  have h3 : q 3 = 0 := by nlinarith [sq_nonneg (q 2), sq_nonneg (q 3)]
  have h0 : q 0 = 1 := hQ1.resolve_right (by linarith [hb0'.1])
  funext i; fin_cases i <;> simp [h0, hq1, h2, h3]

/-- **The rate on the plane, from every start in a ball** (`c < 0`, `p ≥ 1`): if `Π` is the
time-`2π` map of `nsField` near `p₀` on the section and the returns of `p₀ + V x`
(`0 < ‖x‖ < 1`) stay on the plane in that ball, they are the flow at `2πk`, and
`k ‖W(Πᵏ(p₀ + V x) − p₀)‖^{2p} → 1/(4πp|c|)` (`tendsto_mul_sqr_pow` at `t = 2πk`). -/
@[tmio T, powerlib_foundation] private theorem plane_rate
    {ω c : ℝ} {p : ℕ} (hp : 1 ≤ p) (hc : c < 0) {P : (Fin 4 → ℝ) → Fin 4 → ℝ} {r : ℝ}
    (hsec : ∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r → ξ 1 = 0 →
      ∀ x : ℝ → Fin 4 → ℝ, x 0 = ξ → IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
        P ξ = x (2 * Real.pi))
    {x : ℝ²} (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1)
    (horb : ∀ k : ℕ, ∃ w : ℝ², P^[k] (nsCycle 0 + nsV x) = nsCycle 0 + nsV w ∧ ‖nsV w‖ < r) :
    Tendsto (fun k : ℕ => (k : ℝ) * ‖nsW (P^[k] (nsCycle 0 + nsV x) - nsCycle 0)‖ ^ (2 * p))
      atTop (𝓝 (1 / (p * -(4 * Real.pi * c)))) := by
  have hW0 : nsW (nsCycle 0) = 0 := by
    ext i; fin_cases i <;> simp [nsW, nsCycle, NeimarkSackerCycles.join]
  have hs : sqr (pr2 (nsCycle 0 + nsV x)) = ‖x‖ ^ 2 := by
    rw [← sq_norm_nsW, map_add, hW0, zero_add, nsW_nsV]
  have hs1 : sqr (pr2 (nsCycle 0 + nsV x)) < 1 := by rw [hs]; nlinarith [norm_nonneg x]
  obtain ⟨X, hX0, hX, -⟩ := nsField_exists_unique ω c p hs1
  have hflow : ∀ k : ℕ, P^[k] (nsCycle 0 + nsV x) = X (2 * Real.pi * k) := by
    intro k
    induction k with
    | zero => simp [hX0]
    | succ k ih =>
      obtain ⟨w, hw, hwr⟩ := horb k
      have hk : (0 : ℝ) ≤ 2 * Real.pi * k := by positivity
      rw [iterate_succ_apply', ih]
      rw [ih] at hw
      have h := hsec (X (2 * Real.pi * k)) (by rw [hw, add_sub_cancel_left]; exact hwr)
        (by rw [hw]; simp [nsCycle, NeimarkSackerCycles.join, nsV_apply, unitCycle])
        (fun t => X (t + 2 * Real.pi * k)) (by simp) (isIntegralCurveOn_tail hX hk)
      rw [h]; congr 1; push_cast; ring
  have hy := (isIntegralCurveOn_pr hX).2
  have h0 : 0 < sqr (pr2 (X 0)) := by rw [hX0, hs]; exact pow_pos (norm_pos_iff.2 hx0) 2
  have hT := tendsto_mul_sqr_pow hp hc hy h0 (by rwa [hX0])
  have hg : Tendsto (fun k : ℕ => 2 * Real.pi * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop Real.two_pi_pos
  have hlim := (hT.comp hg).div_const (2 * Real.pi)
  have e : 1 / (p * -(2 * c)) / (2 * Real.pi) = 1 / (p * -(4 * Real.pi * c)) := by
    rw [div_div]; congr 1; ring
  rw [e] at hlim
  refine hlim.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [hflow k, map_sub, hW0, sub_zero, pow_mul, sq_norm_nsW]
  field_simp

/-- **`c < 0`: the small-backward-orbit property does not pin the centre surface down**, for
every `p ≥ 1` (brief I3 item 2, extended to `p ≥ 2` in brief I2b; `ω` symbolic, `μᵐ ≠ 1` for
`1 ≤ m ≤ 2p + 2`). For the Poincaré map `Π` of `nsField_rate` (same `K`, `τ`, `r`):
* **backward orbits**: there is `ρ > 0` such that the only point `q` ending orbit segments
  `Πᵏ(p₀ + e) = q` of every length `k` in the ball of radius `ρ` about `p₀` is `p₀` itself
  (`centre_backward`); so every surface `y` with `y 0 = 0` contains all such ends — the premise
  of the `c > 0` uniqueness clause of `nsField_rate` holds for every surface through `p₀` and
  singles none out;
* **a one-parameter family of centre surfaces**: the graphs `y_κ = nsCentre c p κ`,
  `κ ∈ [0, 1]` (`κ = 0` the plane), are pairwise distinct at every `x ≠ 0`, and each satisfies
  what the `c < 0` clause of `nsField_rate` asks of its surface: `y_κ 0 = 0`,
  `y_κ = O(‖x‖^{2p+1})` (indeed `‖y_κ x‖ ≤ 2 (cp)² ‖x‖^{4p}`, so tangent to the plane),
  `W ∘ y_κ = 0`; and on the **explicit radius** `‖x‖ < δ = min (1/2) (r/(2 + 2(pc)²))` the returns
  of `p₀ + V x + y_κ x` stay on the graph, with the transverse coordinates of the returns of
  `p₀ + V x` (`centre_orbit`), and for `x ≠ 0` they have the rate
  `k ‖W(Πᵏ − p₀)‖^{2p} → 1/(4πp|c|)` (the returns of `p₀ + V x` are the flow at `2πk`,
  `plane_rate`).

So, unlike for `c > 0` (where the property forces `y = 0` near `0`, `nsField_rate`), for `c < 0`
the surface of the `c < 0` clause is not unique, and the backward-orbit property cannot select
it. The level sets `(|z₁|^{−2} − 1) = κ e^{L(|z₂|²)}` are invariant because both sides decay like
`e^{−2t}` (`centre_u`, and `centre_L` with `L(s) = (∑_{j ≤ p} s^{−j}/j + log((1 − s)/s))/c`). -/
@[tmio T, powerlib_foundation] theorem nsField_centre_graphs (ω c : ℝ) {p : ℕ} (hp : 1 ≤ p)
    (hc : c < 0)
    (hres : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * p + 2 →
      Complex.exp (2 * Real.pi * ω * Complex.I) ^ m ≠ 1) :
    ∃ K : NNReal, ∃ hK : LipschitzWith K (LocalField.localField (fun _ => nsField ω c p) 6 0),
    ∃ τ : (Fin 4 → ℝ) → ℝ, ∃ r : ℝ, 0 < r ∧
      poincareMap hK τ (nsCycle 0) = nsCycle 0 ∧
      HasStrictFDerivAt (poincareMap hK τ)
        (Matrix.toLin' (nsSectionMatrix ω)).toContinuousLinearMap (nsCycle 0) ∧
      (∃ ρ > 0, ∀ q : Fin 4 → ℝ, (∀ k : ℕ, ∃ e : Fin 4 → ℝ,
          (∀ j < k, ‖(poincareMap hK τ)^[j] (nsCycle 0 + e) - nsCycle 0‖ < ρ) ∧
          (poincareMap hK τ)^[k] (nsCycle 0 + e) = q) →
        q = nsCycle 0 ∧ ∀ y : ℝ² → (Fin 4 → ℝ), y 0 = 0 →
          q - nsCycle 0 = nsV (nsW (q - nsCycle 0)) + y (nsW (q - nsCycle 0))) ∧
      (∀ κ ∈ Icc (0 : ℝ) 1, ∀ κ' ∈ Icc (0 : ℝ) 1, κ ≠ κ' → ∀ x : ℝ², x ≠ 0 →
        nsCentre c p κ x ≠ nsCentre c p κ' x) ∧
      ∀ κ ∈ Icc (0 : ℝ) 1, nsCentre c p κ 0 = 0 ∧
        nsCentre c p κ =O[𝓝 0] (fun x => ‖x‖ ^ (2 * p + 1)) ∧
        (∀ x : ℝ², ‖x‖ ^ 2 ≤ 1 / 2 → ‖nsCentre c p κ x‖ ≤ 2 * (c * p) ^ 2 * ‖x‖ ^ (4 * p)) ∧
        (∀ x, nsW (nsCentre c p κ x) = 0) ∧
        ∀ x : ℝ², ‖x‖ < min (1 / 2) (r / (2 + 2 * (p * c) ^ 2)) →
          (∀ k : ℕ,
            (poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + nsCentre c p κ x)) - nsCycle 0 =
              nsV (nsW ((poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + nsCentre c p κ x)) -
                nsCycle 0)) +
              nsCentre c p κ (nsW ((poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + nsCentre c p κ x)) -
                nsCycle 0)) ∧
            nsW ((poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + nsCentre c p κ x)) - nsCycle 0) =
              nsW ((poincareMap hK τ)^[k] (nsCycle 0 + nsV x) - nsCycle 0)) ∧
          (x ≠ 0 → Tendsto (fun k : ℕ => (k : ℝ) *
            ‖nsW ((poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + nsCentre c p κ x)) -
              nsCycle 0)‖ ^ (2 * p))
            atTop (𝓝 (1 / (p * -(4 * Real.pi * c))))) := by
  obtain ⟨K, hK, τ, r, hr, hPp, hPD, hoff, -, hsec, hsol, -, -, -, -, -⟩ :=
    nsField_rate ω c hp hres
  have hWy : ∀ κ x, nsW (nsCentre c p κ x) = 0 := fun κ x => by
    ext i; fin_cases i <;> simp [nsW, nsCentre]
  -- the returns on the graph, with the transverse coordinates of the plane
  have hinv : ∀ κ ∈ Icc (0 : ℝ) 1, ∀ x : ℝ², ‖x‖ < min (1 / 2) (r / (2 + 2 * (p * c) ^ 2)) →
      ∀ k : ℕ,
      (poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + nsCentre c p κ x)) - nsCycle 0 =
        nsV (nsW ((poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + nsCentre c p κ x)) -
          nsCycle 0)) +
        nsCentre c p κ (nsW ((poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + nsCentre c p κ x)) -
          nsCycle 0)) ∧
      nsW ((poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + nsCentre c p κ x)) - nsCycle 0) =
        nsW ((poincareMap hK τ)^[k] (nsCycle 0 + nsV x) - nsCycle 0) := by
    intro κ hκ x hx k
    obtain ⟨w, -, h1, h2, -⟩ := centre_orbit hc hp hsec hκ hx k
    rw [h1, h2, add_sub_cancel_left, add_sub_cancel_left, map_add, nsW_nsV, hWy, add_zero]
    exact ⟨rfl, rfl⟩
  refine ⟨K, hK, τ, r, hr, hPp, hPD, ?_, ?_, fun κ hκ =>
    ⟨?_, ?_, fun x hx => norm_nsCentre_le hc hp hκ hx, hWy κ, fun x hx => ⟨hinv κ hκ x hx, ?_⟩⟩⟩
  · -- only `p₀` ends arbitrarily long backward orbit segments near `p₀`
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 hPD.continuousAt 1 one_pos
    refine ⟨min (min r (1 / 2)) δ, lt_min (lt_min hr (by norm_num)) hδ, fun q hq => ?_⟩
    have hq0 : q = nsCycle 0 := centre_backward hc hp
      ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
      hoff hsol (fun ξ hξ => by
        have := hcont (x := ξ) (by rw [dist_eq_norm]; exact hξ.trans_le (min_le_right _ _))
        rwa [hPp, dist_eq_norm] at this) hq
    refine ⟨hq0, fun y hy => ?_⟩
    rw [hq0, sub_self, map_zero, map_zero, hy, add_zero]
  · -- the graphs are pairwise distinct off `0`
    intro κ hκ κ' hκ' hne x hx h
    have hΦ : 0 < nsCentrePhi c p (‖x‖ ^ 2) := by
      simp only [nsCentrePhi, pow_eq_zero_iff two_ne_zero, norm_eq_zero, hx, ↓reduceIte]
      exact Real.exp_pos _
    have h0 := congrFun h 0
    simp only [nsCentre, Matrix.cons_val_zero, sub_left_inj, inv_inj] at h0
    rw [Real.sqrt_inj (by nlinarith [hκ.1]) (by nlinarith [hκ'.1])] at h0
    exact hne (mul_right_cancel₀ hΦ.ne' (by linarith))
  · funext i; fin_cases i <;> simp [nsCentre, nsCentrePhi]
  · -- `y = O(‖x‖^{2p+1})`
    refine Asymptotics.IsBigO.of_bound (2 * (c * p) ^ 2) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ²) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hb := norm_nsCentre_le hc hp hκ (x := x) (by nlinarith [norm_nonneg x])
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : ‖x‖ ^ (4 * p) ≤ ‖x‖ ^ (2 * p + 1) :=
      pow_le_pow_of_le_one (norm_nonneg _) (by linarith) (by omega)
    have hcp : 0 ≤ 2 * (c * p) ^ 2 := by positivity
    nlinarith
  · -- the rate, read off the plane, on the explicit radius
    intro hx0
    have he : ∀ k : ℕ,
        nsW ((poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + nsCentre c p κ x)) - nsCycle 0) =
        nsW ((poincareMap hK τ)^[k] (nsCycle 0 + nsV x) - nsCycle 0) :=
      fun k => (hinv κ hκ x hx k).2
    simp only [he]
    refine plane_rate hp hc hsec hx0 (by linarith [hx.trans_le (min_le_left _ _)]) fun k => ?_
    obtain ⟨w, -, -, h2, h3⟩ := centre_orbit hc hp hsec hκ hx k
    exact ⟨w, h2, h3⟩

end powerlib.Periodic.NeimarkSackerCyclesRate
