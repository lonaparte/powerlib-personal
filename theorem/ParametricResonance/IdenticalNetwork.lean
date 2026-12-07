import theorem.ParametricResonance.ModeCluster
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Networks of identical devices: Kronecker decomposition, ring and torus (paper §IV)

For `N` identical devices coupled by a network matrix, modes and coupling coefficients factor
into a network part and a device part (Proposition `prop:kron`). For the paper's ring with one
modulated edge this gives the cluster slopes (39)–(40) in closed form, the multiplicity factor
`ν`, and the location and frequency of the widest tongue; with `M` modulated edges, the bounds of
§IV-A (corrected for odd `N`). For the torus it gives the network-factor bounds behind (48), the
`2^d` flip clusters, the exact condition under which they span an eigenspace, and the cluster
tongue with the factor `2^d`. A two-node example shows that heterogeneous devices do not factor.

Model boundary.
* Kronecker decomposition: node type `ι`, device state type `κ` (finite), state index `ι × κ`
  (node-major) with Mathlib's `Matrix.kronecker`; `A₀ = I ⊗ A_d + M_net ⊗ B_d`, `A₁ = E ⊗ B₁`
  for arbitrary complex `A_d`, `B_d`, `B₁`, `M_net`, `E`. Hypotheses: `M_net f = μ f` and
  `fᴴ M_net = μ fᴴ` (the second follows from the first for Hermitian `M_net` and real `μ`, the
  source's symmetric or normal case), `(A_d + μ B_d) w = λ w`, `u (A_d + μ B_d) = λ u` with the
  row `u = u_kᴴ`; `l_kᴴ r_k = (fᴴ f)(u w)`, so `‖f‖ = 1`, `u w = 1` normalize. Coefficients are
  `Element.pump` (`g_lm = l_lᴴ A₁ r̄_m`).
* Paper device: `A_d = [[0, 1], [0, 0]]`, `B_d = B₁ = [[0, 0], [−1, 0]] = Element.mathieuA₁ 1 1`;
  `A_d + Ω² B_d = Element.mathieuA₀ 0 Ω`, whose modes are `Element.mathieuRight 0 Ω = (1, jΩ)`
  and `Element.mathieuLeft 0 Ω = (1/2, −j/(2Ω))` (`Element.mathieu_right`, `mathieu_left`,
  `mathieu_normalized` with `σ = 0`).
* Ring: nodes `Fin N` (`N ≥ 1`), edge `q` from node `q` to node `q + 1` (`ringIncidence`, the
  library's `Network.signedIncidence`); ring Laplacian `L = B Bᵀ` (for `N = 2` the double edge);
  modulated edges `P = B diag(w) Bᵀ` (`NetworkOscillator.edge_bilinear`), single edge `(0, 1)`
  for `w = Pi.single 0 1`; modes `ringMode N m` (`f_{m,q} = e^{jmθq}/√N`, `θ = 2π/N`); cluster
  bases `ringCluster N l` with rows `f_l`, `f_{N−l}` (one row `f_l` when `2l = N`). The cluster
  statements use the paper's state `(φ, φ̇)` of `NetworkOscillator` and the undamped cluster slow
  flow of `ModeCluster` along `Δ = s ε`; `Ω_l = √(2 − 2cos lθ)`.
* That the eigenspace of `2 − 2cos lθ` is exactly `span{f_l, f_{N−l}}` is not stated as a
  subspace equality: proved are the eigen-relations, the orthonormality of `f_0, …, f_{N−1}` and
  which of them share an eigenvalue. The torus statement `torus_eigenspace` covers the ring as
  the torus with `d = 1` (nodes `Fin 1 → Fin N`), not on the node type `Fin N` itself.
* Source numbers (Appendix B, table `tab:checks`): ring `N = 8`, one edge, cluster slopes
  `0.13005, 0.14865, 0.20206, 0.23097` for `(1,2), (1,3), (2,3), (3,3)` (`ν = 1`),
  `0.14865, 0.16992` for `(2,4), (3,4)` (`ν = √2`), `0.12500` for `(4,4)` (`ν = 2`): proved from
  the closed form for every `N`, `l`, `m` (`ring_cluster_tongue`, `ringSlope_cases`), with the
  exact values `a_44 = 1/8`, `a_33 = √(2 + √2)/8 = 0.23097…` (`ringSlope_eight`) and the other
  five at the printed precision (`NetworkNumerics.ringSlope_eight_bounds`). Numerical evidence
  only: the Kronecker check with random 3-dimensional devices, `N = 6`, relative error
  `≤ 4·10⁻¹⁶`; `prop:kron` itself is proved.
* Several modulated edges (§IV-A): edge weights `w` (`ringEdgeSlope`, `ring_edges_tongue`); `M`
  edges with unit weights are the indicator of a set `S`, `|S| = M`, of edges, in any placement.
  The widest tongue frequency is the paper device's critical frequency `ω_p = 2Ω_L`.
* Torus (§IV-B, §IV-C): nodes `∀ i : Fin d, Fin N_i` (`N_i ≥ 1`); edge `(i, q)` from `q` to
  `q + e_i` (`torusIncidence`, `Network.signedIncidence`); modes `torusMode N m = ⊗_i f_{m_i}`;
  the Laplacian `B Bᵀ` acts as the Kronecker sum of the ring Laplacians (`torus_mulVec`). Stated
  are the device-independent network factor `|f_lᴴ E f̄_m|`, the cluster-matrix norm for the
  flip bases `torusCluster`, the eigenspace of `μ_m` and the cluster tongue of one edge.
  * Eigenspace (`torus_eigenspace`, for `0 < m_i < N_i`, `2m_i ≠ N_i`): the eigenspace of `μ_m`
    is the span of the `2^d` flips iff every `m'` (`m'_i < N_i`) with
    `Σ_i cos(2πm'_i/N_i) = Σ_i cos(2πm_i/N_i)` is a flip of `m`. The condition is stated for
    given sizes, not decided in closed form: it fails for equal sizes and permuted `m`
    (`torus_perm_eig`), and it can fail through accidental equalities of cosine sums.
  * Cluster tongue (`torus_cluster_tongue`, `0 < l_i, m_i < N_i`, `d ≥ 1`): the undamped cluster
    slow flow of `ModeCluster` along `Δ = s ε` for the flip clusters of `l`, `m` and one modulated
    edge. It is the tongue of the eigenvalue pair `μ_l`, `μ_m` when `torus_eigenspace`'s
    condition holds for `l` and for `m`. If that condition fails, the eigenvalue's cluster is
    larger than the flips, and the norm of its cluster matrix is not computed.
  * Families of flips (`torus_flips_norm`, `torus_flips_eigenspace`, `torus_flips_tongue`): any
    index types `ι`, `κ` with flip patterns `s_l : ι → {0,1}^d`, `s_m : κ → {0,1}^d`; the factor
    `2^d` becomes `√|ι| √|κ|`. With `2l_i = N_i` the flips repeat (on the ring, the single
    clusters `2l = N` with `k_l = 1`); the `2^{d−h}` distinct flips, their eigenspace, cluster
    norm and tongue are `TorusCluster` (`torus_half_flips`, `torus_half_eigenspace`,
    `torus_half_cluster_norm`, `torus_half_cluster_tongue`).
* Heterogeneous devices: one explicit counterexample (`heteroA₀`: two nodes, two-state devices,
  `M_net = B_d = [[0, 1], [1, 0]]`). The general coefficients `g_lm` of `Combination`,
  `CombinationTongue`, `CombinationAveraging` and `CombinationDetuned` take any `A₀`, `A₁` and
  apply unchanged.

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05) §8
Proposition `prop:kron` ((G14) `eq:kron`), the ring paragraph with paper (39)–(40), the two
lists "只依赖网络因子" / "还依赖设备因子" and the sentence on heterogeneous devices ("异构设备……
没有这种分解"), Appendix B (table `tab:checks`), table `tab:concl` row "舌宽随调制边数增大、随网络
规模减小，与连通度关系不大". It restates Chikmagalur & Bamieh, arXiv:2406.11117v1, §IV
(identical oscillators on a ring, eqs. (39)–(40); §IV-A several modulated edges; §IV-B torus,
eq. (48); §IV-C connectivity and multiplicity).

Results.
* Proposition `prop:kron`: `kron_eig` (`r_k = f ⊗ w` and `l_kᴴ = fᴴ ⊗ u` are right and left
  eigenvectors of `A₀` for `λ`, `l_kᴴ r_k = (fᴴ f)(u w)`); `pump_kronecker` ((G14):
  `g_lm = (f_lᴴ E f̄_m)(u_l B₁ w̄_m)`, network factor times device factor).
* Paper device: `paper_device` (`A_d + Ω² B_d = A₀` of the paper's oscillator; device factor
  `u_l B₁ w̄_m = j/(2Ω_l)`; product of the device factors in `K⁺` is `1/(4Ω_lΩ_m)`, as in
  `lem:paper`).
* Ring: definitions `ringIncidence`, `ringMode`, `ringDelta` (`δ(t) = |1 − e^{jt}|
  (2 − 2cos t)^{−1/4}`), `ringMult` (`k_l = 1` if `2l = N`, else `2`), `ringCluster`, `ringSlope`
  (`a_lm = √(k_l k_m) δ(lθ) δ(mθ)/(2N)`). `ring_mulVec` (`(P x)_q = w_q (x_q − x_{q+1}) −
  w_{q−1} (x_{q−1} − x_q)`); `ringMode_succ` (`f_m(q + 1) = e^{jmθ} f_m(q)`, cyclically);
  `ring_eig` (`L f_m = (2 − 2cos mθ) f_m`); `ringMode_orthonormal`; `ringMode_sub`
  (`f_{N−m} = f̄_m`); `ring_cos_eq_iff` (for `l, m < N`: equal eigenvalues iff `l = m` or
  `l + m = N`, so double except `m = 0`, `2m = N`); `norm_one_sub_root_pow`
  (`|1 − e^{jmθ}| = √(2 − 2cos mθ) = Ω_m`).
* Network factor: `ring_network_factor` (single edge:
  `|f_lᴴ E f̄_m| = |1 − e^{jlθ}| |1 − e^{jmθ}|/N`, explicitly `1/N`); `ring_network_factor_le`
  (edges with weights `w`: at most `(Σ_e |w_e|) |1 − e^{jlθ}| |1 − e^{jmθ}|/N`; the factor of
  several edges is the sum of the edge contributions, `NetworkOscillator.edge_bilinear`).
* Paper (39)–(40): `ringCluster_spec` (orthonormal rows, eigenvectors of `L` for
  `2 − 2cos lθ`); `ring_cluster_tongue` (one modulated edge: the cluster flow is unstable iff
  `|s| < ringSlope N l m`); `ringSlope_cases` (`a_lm = δ(lθ)δ(mθ)/(νN)` with `ν = 1, √2, 2`
  when both, one, none of the clusters are double); `ringDelta_eq` (`δ(t) = (2 − 2cos t)^{1/4}`);
  `ringDelta_le` (`δ ≤ √2`, equality iff `cos t = −1`, i.e. `t = π`).
* Widest tongue: `ring_widest` (`N ≥ 3`: `a_lm ≤ a_LL` for `l, m < N`, `L = ⌊(N − 1)/2⌋`);
  `ring_widest_even` (even `N ≥ 4`: `a_{N/2,N/2} < a_{N/2−1,N/2−1}`); `ringSlope_eight`. Its
  frequency `ω_p = 2Ω_L`: `ring_widest_freq_even` (`4cos(π/N)`), `ring_widest_freq_odd`
  (`4cos(π/(2N))`), `ring_widest_freq_le` (`4cos(π/N) ≤ 2Ω_L < 4`), `ring_widest_freq_tendsto`
  (`2Ω_L → 4`).
* Weighted edges (§IV-A): `ringEdgeSlope` (`‖V_lᴴ P V̄_m‖₂/(2√(Ω_lΩ_m))`), `ring_edges_tongue`
  (the cluster flow is unstable iff `|s| < ringEdgeSlope N w l m`), `cluster_edges_eq` (the
  cluster matrix is the sum of rank-one edge terms), `norm_edge_term` (each edge term has the
  single-edge slope), `ringEdgeSlope_single` (one edge: `ringSlope`, wherever the edge is).
* `M` edges: `ringSlope_le` (`a_lm ≤ 2/N`), `ringEdgeSlope_le` (`≤ (Σ|w_e|) a_lm`),
  `ringEdgeSlope_even` (even `N`: slope `|Σ w_e|/N` at the alternating cluster `N/2`),
  `norm_apply_le_l2`, `ringEdgeSlope_odd_ge` (odd `N`: slope `≥ |Σ w_e| cos(π/(2N))/N` at `L`),
  `ringEdgeSlope_full_odd` (odd `N`, all edges: every slope `≤ cos(π/(2N)) < 1`, attained at `L`),
  `ring_edges_counterexample` (`N = 3`), `ring_edges_slope` (`M = |S|` unit edges, any placement:
  every slope `≤ 2M/N`; `= M/N` at `N/2` for even `N`; `≥ (M/N)cos(π/(2N))` at `L` for odd `N`).
* Torus: definitions `torusShift`, `torusUnshift`, `torusIncidence`, `torusMode`, `torusFlip`
  (`m_i ↦ N_i − m_i` on a set of directions), `torusCluster`. `torusMode_shift`, `torus_mulVec`
  (Kronecker sum of ring Laplacians), `torus_eig` (`μ_m = Σ_i (2 − 2cos(2πm_i/N_i))`),
  `torusMode_orthonormal`; `torus_flip` (the `2^d` flips of a generic mode are orthonormal
  eigenvectors for `μ_m`), `torus_perm_eig` (equal sizes: permuted modes share `μ_m`);
  `torus_network_factor` (`|1 − ζ^{l_{i₀}}| |1 − ζ^{m_{i₀}}|/∏N_i` for one edge in direction
  `i₀`), `torus_network_factor_bounds` (at most `4/∏N_i`; if `N_{i₀} ≥ 2`, at least `2/∏N_i`
  for `l_{i₀} = m_{i₀} = ⌊N_{i₀}/2⌋`), `torus_flips_norm` (the cluster matrix of one edge for
  any families `ι`, `κ` of flips has norm `√|ι| √|κ|` times the single-mode network factor) and
  its instance `torus_cluster_norm` (the `2^d` flips: factor `2^d`); `torusMode_expand` (the
  `∏N_i` modes are an orthonormal basis), `torus_flips_eigenspace` (for `0 < m_i < N_i` and a
  complete family of distinct flips: they span the eigenspace of `μ_m` iff every mode with the
  same cosine sum is a flip) and its instance `torus_eigenspace` (`2m_i ≠ N_i`, the `2^d`
  flips), `torus_flips_tongue` (one modulated edge, any families of flips: unstable iff
  `|s| < √|ι| √|κ|` times the single-mode slope) and its instance `torus_cluster_tongue`
  (factor `2^d`).
* Heterogeneous devices: `heteroA₀`, `hetero_counterexample`.
* Generalized for this file: `cos_sub_eq` (`cos((N − l)θ) = cos lθ` for any `l ≤ N`, public
  for `TorusCluster`); `ring_widest` no longer assumes `0 < l, m`.

Corrections.
* "最宽舌出现在 `l = m = ⌊N/2⌋`、`ω = 4`" holds for odd `N` (`⌊N/2⌋ = ⌊(N − 1)/2⌋`), but not for
  even `N ≥ 4`: there `l = m = N/2` is a single cluster (`ν = 2`, `a = 1/N`), and the double
  cluster `l = m = N/2 − 1` is strictly wider (`ring_widest_even`), with `ω_p = 2Ω_{N/2−1} < 4`;
  the source's own `N = 8` values show it (`a_33 = 0.23097 > a_44 = 0.125`, `ringSlope_eight`).
  The widest tongue is at `l = m = ⌊(N − 1)/2⌋` for every `N ≥ 3` (`ring_widest`). "`δ` is
  maximal at `t = π` with value `√2`" is correct (`ringDelta_le`); the slope also carries `ν`.
* The widest tongue is not at `ω = 4` for any finite `N`: its frequency is `2Ω_L = 4cos(π/N)`
  (even `N`) or `4cos(π/(2N))` (odd `N`), strictly below `4` (`ring_widest_freq_le`); `ω = 4` is
  its limit as `N → ∞` (`ring_widest_freq_tendsto`).
* §IV-A, "`M` 条边时最宽舌斜率在 `M/N` 与 `2M/N` 之间": the upper bound `2M/N` holds for every
  placement and every `N ≥ 3`; the lower bound holds for even `N` (the alternating cluster `N/2`
  gives every edge the same contribution, slope exactly `M/N`, `ringEdgeSlope_even`), but fails
  for odd `N`. Counterexample: `N = 3`, all three edges modulated: widest slope
  `√3/2 < 1 = M/N` (`ring_edges_counterexample`); for every odd `N` the full ring has widest
  slope `cos(π/(2N)) < 1 = M/N` (`ringEdgeSlope_full_odd`). Corrected statement: for odd `N` the
  widest slope lies between `(M/N)cos(π/(2N))` and `2M/N` (`ring_edges_slope`), and the lower
  constant is attained.
* (48) as given in the source is only a scaling ("环面的下界与总节点数 `N^d` 成反比"). The precise
  inequalities behind it: for one modulated edge the network factor is at most `4/(N_1⋯N_d)` for
  all modes and, if `N_{i₀} ≥ 2`, at least `2/(N_1⋯N_d)` for the modes with
  `l_{i₀} = m_{i₀} = ⌊N_{i₀}/2⌋` (`torus_network_factor_bounds`).
* "`d` 维格子重数 `2^d`" is a lower bound: the `2^d` flips of a generic mode share the eigenvalue
  (`torus_flip`), but for equal sizes the permutations of `m` do too (`torus_perm_eig`), so the
  multiplicity can exceed `2^d`. Precise condition for multiplicity exactly `2^d`: every mode
  with the same cosine sum `Σ_i cos(2πm'_i/N_i)` is a flip (`torus_eigenspace`). Effect on the
  cluster norm: `2^d` times the single-mode network factor for the flip cluster
  (`torus_cluster_norm`), and the flip cluster tongue is `2^d` times the single-mode slope
  (`torus_cluster_tongue`); on the ring (`d = 1`) this is the factor `√(k_l k_m)` of
  `ringSlope_cases`. For modes with `2m_i = N_i` in `h` directions the flips number `2^{d−h}`
  and the factor is `√(2^{d−h_l}) √(2^{d−h_m})` (`TorusCluster.torus_half_flips`,
  `TorusCluster.torus_half_cluster_tongue`).
* "连通度本身影响很小" has this precise content and no more: the largest single-edge network
  factor lies in `[2/n, 4/n]`, `n` the node count, for every torus whatever its dimension `d`
  (edge direction of size `≥ 2`; `torus_network_factor_bounds`; the ring is `d = 1`,
  `ring_network_factor`), while multiplicity contributes the factor `2^d`
  (`torus_cluster_norm`). It is a statement about the network
  factor: the slope also carries the device factor `1/(2√(Ω_lΩ_m))`, with `Ω² = μ_m` ranging up
  to `4d` (`torus_eig`).
* "异构设备没有这种分解": `hetero_counterexample` (every eigenvector of the eigenvalue `1` is a
  multiple of `(1, 0, 0, 1)`, and no nonzero `f ⊗ w` is one).
* Precision: the device factor is `j/(2Ω_l)` (`paper_device`), so `g_lm` depends on the order of
  `l`, `m` and only the product `1/(4Ω_lΩ_m)` is symmetric; "舌宽与节点数成反比" is the explicit
  `1/N` in the network factor and in `ringSlope` at fixed angles `lθ`, `mθ`.

Family and connection conclusions.
* No engineering model family and no connection: identical linear devices on a finite network
  and the paper's ring oscillator network (foundation). Heterogeneous devices (GFM with GFL) are
  outside the factorization (`hetero_counterexample`) and use the general coefficients of
  `Combination.lean`.
-/

noncomputable section
namespace powerlib.ParametricResonance.IdenticalNetwork

open Matrix Complex ComplexConjugate
open scoped Real Kronecker
open NetworkOscillator (modMatrix modeVec)
open Krein (kreinLeft)
open Element (pump mathieuA₀ mathieuA₁ mathieuLeft mathieuRight)

/-! ## Proposition `prop:kron` -/

section Kronecker

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `(A ⊗ B)(f ⊗ w) = (A f) ⊗ (B w)`. -/
@[tmio T, powerlib_foundation] private theorem kronecker_mulVec_tmul (A : Matrix ι ι ℂ)
    (B : Matrix κ κ ℂ) (f : ι → ℂ) (w : κ → ℂ) :
    (A ⊗ₖ B) *ᵥ (fun p : ι × κ => f p.1 * w p.2) = fun p => (A *ᵥ f) p.1 * (B *ᵥ w) p.2 := by
  funext p
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- `(f ⊗ u)(A ⊗ B) = (f A) ⊗ (u B)` for rows. -/
@[tmio T, powerlib_foundation] private theorem vecMul_kronecker_tmul (A : Matrix ι ι ℂ)
    (B : Matrix κ κ ℂ) (f : ι → ℂ) (u : κ → ℂ) :
    (fun p : ι × κ => f p.1 * u p.2) ᵥ* (A ⊗ₖ B) = fun p => (f ᵥ* A) p.1 * (u ᵥ* B) p.2 := by
  funext p
  simp only [vecMul, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- `(x ⊗ y) · (x' ⊗ y') = (x · x')(y · y')`. -/
@[tmio T, powerlib_foundation] private theorem dotProduct_tmul (x x' : ι → ℂ) (y y' : κ → ℂ) :
    (fun p : ι × κ => x p.1 * y p.2) ⬝ᵥ (fun p => x' p.1 * y' p.2) = (x ⬝ᵥ x') * (y ⬝ᵥ y') := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

variable [DecidableEq ι]

/-- Proposition `prop:kron`: for `A₀ = I ⊗ A_d + M_net ⊗ B_d`, `M_net f = μ f`, `fᴴ M_net = μ fᴴ`,
`(A_d + μ B_d) w = λ w` and `u (A_d + μ B_d) = λ u`, the vector `r = f ⊗ w` and the row
`l = fᴴ ⊗ u` are right and left eigenvectors of `A₀` for `λ`, with `l r = (fᴴ f)(u w)`. -/
@[tmio T, powerlib_foundation] theorem kron_eig {Ad Bd : Matrix κ κ ℂ} {Mnet : Matrix ι ι ℂ}
    {μ lam : ℂ} {f : ι → ℂ} {w u : κ → ℂ} (hf : Mnet *ᵥ f = μ • f)
    (hfl : star f ᵥ* Mnet = μ • star f)
    (hw : (Ad + μ • Bd) *ᵥ w = lam • w) (hu : u ᵥ* (Ad + μ • Bd) = lam • u) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ Ad + Mnet ⊗ₖ Bd) *ᵥ (fun p => f p.1 * w p.2) =
        lam • (fun p => f p.1 * w p.2) ∧
      (fun p => star f p.1 * u p.2) ᵥ* ((1 : Matrix ι ι ℂ) ⊗ₖ Ad + Mnet ⊗ₖ Bd) =
        lam • (fun p => star f p.1 * u p.2) ∧
      (fun p => star f p.1 * u p.2) ⬝ᵥ (fun p : ι × κ => f p.1 * w p.2) =
        (star f ⬝ᵥ f) * (u ⬝ᵥ w) := by
  refine ⟨?_, ?_, dotProduct_tmul _ _ _ _⟩
  · rw [add_mulVec, kronecker_mulVec_tmul, kronecker_mulVec_tmul, one_mulVec, hf]
    funext p
    have := congrFun hw p.2
    simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination f p.1 * this
  · rw [vecMul_add, vecMul_kronecker_tmul, vecMul_kronecker_tmul, vecMul_one, hfl]
    funext p
    have := congrFun hu p.2
    simp only [vecMul_add, vecMul_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination star f p.1 * this

omit [DecidableEq ι] in
/-- Proposition `prop:kron`, (G14): for `A₁ = E ⊗ B₁`, `l_l = f_lᴴ ⊗ u_l` and `r_m = f_m ⊗ w_m`,
`g_lm = l_l A₁ r̄_m = (f_lᴴ E f̄_m)(u_l B₁ w̄_m)`: network factor times device factor. -/
@[tmio T, powerlib_foundation] theorem pump_kronecker (E : Matrix ι ι ℂ) (B₁ : Matrix κ κ ℂ)
    (fl fm : ι → ℂ) (ul wm : κ → ℂ) :
    pump (E ⊗ₖ B₁) (fun p => star fl p.1 * ul p.2) (fun p => fm p.1 * wm p.2) =
      pump E (star fl) fm * pump B₁ ul wm := by
  have hs : star (fun p : ι × κ => fm p.1 * wm p.2) = fun p => star fm p.1 * star wm p.2 := by
    funext p
    simp
  rw [pump, hs, kronecker_mulVec_tmul, dotProduct_tmul, pump, pump]

end Kronecker

/-! ## The paper's device -/

/-- The paper's device `A_d = [[0, 1], [0, 0]]`, `B_d = B₁ = [[0, 0], [−1, 0]]`:
`A_d + Ω² B_d` is the undamped oscillator `Element.mathieuA₀ 0 Ω`, the device factor is
`u_l B₁ w̄_m = j/(2Ω_l)` for the modes `w = (1, jΩ)`, `u = (1/2, −j/(2Ω))`, and the device factors
of `K⁺_lm = g_lm conj(g_ml)` multiply to `1/(4Ω_lΩ_m)` (Lemma `lem:paper`). -/
@[tmio T, powerlib_foundation] theorem paper_device {Ωl Ωm : ℝ} (hΩl : Ωl ≠ 0) (hΩm : Ωm ≠ 0) :
    Linear.complexify !![0, 1; 0, 0] + ((Ωl ^ 2 : ℝ) : ℂ) • mathieuA₁ 1 1 =
        Linear.complexify (mathieuA₀ 0 Ωl) ∧
      pump (mathieuA₁ 1 1) (mathieuLeft 0 Ωl) (mathieuRight 0 Ωm) = I / (2 * Ωl) ∧
      pump (mathieuA₁ 1 1) (mathieuLeft 0 Ωl) (mathieuRight 0 Ωm) *
          conj (pump (mathieuA₁ 1 1) (mathieuLeft 0 Ωm) (mathieuRight 0 Ωl)) =
        ((1 / (4 * Ωl * Ωm) : ℝ) : ℂ) := by
  have hp : ∀ a b : ℝ, a ≠ 0 →
      pump (mathieuA₁ 1 1) (mathieuLeft 0 a) (mathieuRight 0 b) = I / (2 * a) := by
    intro a b ha
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    simp [pump, mathieuA₁, mathieuLeft, mathieuRight, mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
  refine ⟨?_, hp _ _ hΩl, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mathieuA₀, mathieuA₁, Linear.complexify]
  · rw [hp _ _ hΩl, hp _ _ hΩm]
    have h1 : (Ωl : ℂ) ≠ 0 := by exact_mod_cast hΩl
    have h2 : (Ωm : ℂ) ≠ 0 := by exact_mod_cast hΩm
    simp only [map_div₀, Complex.conj_I, map_mul, Complex.conj_ofReal, map_ofNat]
    push_cast
    field_simp
    linear_combination (-4 : ℂ) * I_sq

/-! ## The ring (paper (39)–(40)) -/

section Ring

variable (N : ℕ) [NeZero N]

/-- The ring's signed incidence matrix: edge `q` goes from node `q` to node `q + 1` (mod `N`). -/
def ringIncidence : Matrix (Fin N) (Fin N) ℝ :=
  Network.signedIncidence (fun e => e) (fun e => e + 1)

/-- The ring mode `f_{m,q} = e^{jmθq}/√N`, `θ = 2π/N`, written with `ζ = e^{2πj/N}`. -/
def ringMode (m : ℕ) (q : Fin N) : ℂ :=
  exp (2 * π * I / N) ^ (m * (q : ℕ)) / ((√N : ℝ) : ℂ)

variable {N}

omit [NeZero N] in
/-- `ζ^m = e^{j 2πm/N}`. -/
@[tmio T, powerlib_foundation] private theorem root_pow (m : ℕ) :
    exp (2 * π * I / N) ^ m = exp (((2 * π * m / N : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `ζ^N = 1`. -/
@[tmio T, powerlib_foundation] private theorem root_pow_N : exp (2 * π * I / N) ^ N = 1 :=
  (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one

omit [NeZero N] in
/-- An `N`-th root of unity sees exponents mod `N`. -/
@[tmio T, powerlib_foundation] private theorem pow_mod_eq {ρ : ℂ} (h : ρ ^ N = 1) (k : ℕ) :
    ρ ^ (k % N) = ρ ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k N, pow_add, pow_mul, h, one_pow, one_mul]

omit [NeZero N] in
/-- `|ζ^m| = 1`. -/
@[tmio T, powerlib_foundation] private theorem norm_root_pow (m : ℕ) :
    ‖exp (2 * π * I / N) ^ m‖ = 1 := by
  rw [root_pow, Complex.norm_exp_ofReal_mul_I]

omit [NeZero N] in
/-- `conj(ζ^m) ζ^m = 1`. -/
@[tmio T, powerlib_foundation] private theorem conj_mul_root_pow (m : ℕ) :
    conj (exp (2 * π * I / N) ^ m) * exp (2 * π * I / N) ^ m = 1 := by
  rw [Complex.conj_mul', norm_root_pow]
  simp

/-- Cyclic shift: `f_m(q + 1) = e^{jmθ} f_m(q)`, also across `q = N − 1`. -/
@[tmio T, powerlib_foundation] theorem ringMode_succ (m : ℕ) (q : Fin N) :
    ringMode N m (q + 1) = exp (2 * π * I / N) ^ m * ringMode N m q := by
  have hρ : (exp (2 * π * I / N) ^ m) ^ N = 1 := by
    rw [← pow_mul, mul_comm m N, pow_mul, root_pow_N, one_pow]
  simp only [ringMode, Fin.val_add, Fin.val_one', pow_mul, pow_mod_eq hρ, pow_add]
  ring

/-- `f_m(q − 1) = e^{−jmθ} f_m(q)`. -/
@[tmio T, powerlib_foundation] private theorem ringMode_pred (m : ℕ) (q : Fin N) :
    ringMode N m (q - 1) = conj (exp (2 * π * I / N) ^ m) * ringMode N m q := by
  have h := ringMode_succ m (q - 1)
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, conj_mul_root_pow, one_mul]

variable (N) in
/-- The edge Laplacian of the ring, `P = B diag(w) Bᵀ`, acts as
`(P x)_q = w_q (x_q − x_{q+1}) − w_{q−1} (x_{q−1} − x_q)` (`NetworkOscillator.edge_bilinear`). -/
@[tmio T, powerlib_foundation] theorem ring_mulVec (w : Fin N → ℝ) (x : Fin N → ℂ) (q : Fin N) :
    (Linear.complexify (ringIncidence N * diagonal w * (ringIncidence N)ᵀ) *ᵥ x) q =
      w q * (x q - x (q + 1)) - w (q - 1) * (x (q - 1) - x q) := by
  have h := NetworkOscillator.edge_bilinear (fun e : Fin N => e) (fun e => e + 1) w
    (Pi.single q 1) x
  rw [single_dotProduct, one_mul] at h
  rw [ringIncidence, h]
  set s : Fin N → ℂ := Pi.single q 1 with hs
  have hsplit : ∀ e : Fin N, (w e : ℂ) * (s e - s (e + 1)) * (x e - x (e + 1)) =
      (w e : ℂ) * s e * (x e - x (e + 1)) - (w e : ℂ) * s (e + 1) * (x e - x (e + 1)) :=
    fun e => by ring
  rw [Finset.sum_congr rfl fun e _ => hsplit e, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single q (fun b _ hb => by simp [hs, hb]) (by simp)]
    simp [hs]
  · rw [Finset.sum_eq_single (q - 1) (fun b _ hb => ?_) (by simp)]
    · simp [hs]
    · have : b + 1 ≠ q := fun h => hb (by rw [← h, add_sub_cancel_right])
      simp [hs, this]


omit [NeZero N] in
/-- `ζ^m + conj(ζ^m) = 2 cos mθ`. -/
@[tmio T, powerlib_foundation] private theorem add_conj_root_pow (m : ℕ) :
    exp (2 * π * I / N) ^ m + conj (exp (2 * π * I / N) ^ m) =
      ((2 * Real.cos (2 * π * m / N) : ℝ) : ℂ) := by
  rw [Complex.add_conj, root_pow, Complex.exp_ofReal_mul_I_re]

/-- The circulant ring Laplacian `L = B Bᵀ` has the eigenvectors `f_m` with eigenvalues
`2 − 2cos mθ`. -/
@[tmio T, powerlib_foundation] theorem ring_eig (m : ℕ) :
    Linear.complexify (ringIncidence N * (ringIncidence N)ᵀ) *ᵥ ringMode N m =
      ((2 - 2 * Real.cos (2 * π * m / N) : ℝ) : ℂ) • ringMode N m := by
  funext q
  have h1 := ring_mulVec N (fun _ => 1) (ringMode N m) q
  rw [show diagonal (fun _ : Fin N => (1 : ℝ)) = 1 from diagonal_one, Matrix.mul_one] at h1
  rw [h1, ringMode_succ, ringMode_pred, Pi.smul_apply, smul_eq_mul]
  have h2 := add_conj_root_pow (N := N) m
  push_cast at h2 ⊢
  linear_combination (-ringMode N m q) * h2

omit [NeZero N] in
/-- A root of unity `x ≠ 1` of order dividing `N` sums to zero over a period. -/
@[tmio T, powerlib_foundation] private theorem sum_pow_root (x : ℂ) (hx : x ^ N = 1) (h1 : x ≠ 1) :
    ∑ q : Fin N, x ^ (q : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun q => x ^ q), geom_sum_eq h1, hx, sub_self, zero_div]

/-- `f_0, …, f_{N−1}` are orthonormal: `f_lᴴ f_m = δ_lm` for `l, m < N`. -/
@[tmio T, powerlib_foundation] theorem ringMode_orthonormal {l m : ℕ} (hl : l < N) (hm : m < N) :
    star (ringMode N l) ⬝ᵥ ringMode N m = if l = m then 1 else 0 := by
  have hN : ((√N : ℝ) : ℂ) * ((√N : ℝ) : ℂ) = N := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    push_cast
    rfl
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set ζ := exp (2 * π * I / N)
  have hterm : ∀ q : Fin N, star (ringMode N l) q * ringMode N m q =
      (conj (ζ ^ l) * ζ ^ m) ^ (q : ℕ) / N := by
    intro q
    simp only [ringMode, Pi.star_apply, Complex.star_def, map_div₀, map_pow, Complex.conj_ofReal]
    rw [div_mul_div_comm, hN, mul_pow, ← pow_mul, ← pow_mul, ← map_pow]
  simp only [dotProduct, hterm, ← Finset.sum_div]
  split_ifs with hlm
  · subst hlm
    rw [conj_mul_root_pow]
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    exact div_self hN0
  · have hx : (conj (ζ ^ l) * ζ ^ m) ^ N = 1 := by
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm l N, mul_comm m N, pow_mul, pow_mul,
        root_pow_N, one_pow, one_pow, map_one, one_mul]
    have h1 : conj (ζ ^ l) * ζ ^ m ≠ 1 := by
      intro h
      apply hlm
      refine (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_inj hl hm ?_
      have := congrArg (ζ ^ l * ·) h
      simp only [mul_one] at this
      rw [← this, ← mul_assoc, mul_comm (ζ ^ l), conj_mul_root_pow, one_mul]
    rw [sum_pow_root _ hx h1, zero_div]

/-- `f_{N−m} = f̄_m`: the modes `m` and `N − m` are conjugate (and share `Ω_m = Ω_{N−m}`). -/
@[tmio T, powerlib_foundation] theorem ringMode_sub {m : ℕ} (hm : m ≤ N) :
    ringMode N (N - m) = star (ringMode N m) := by
  funext q
  have h : exp (2 * π * I / N) ^ (N - m) = conj (exp (2 * π * I / N) ^ m) := by
    have h1 : exp (2 * π * I / N) ^ (N - m) * exp (2 * π * I / N) ^ m = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hm, root_pow_N]
    have h2 := conj_mul_root_pow (N := N) m
    have hne : exp (2 * π * I / N) ^ m ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    exact mul_right_cancel₀ hne (h1.trans h2.symm)
  simp only [ringMode, Pi.star_apply, Complex.star_def, map_div₀, map_pow, Complex.conj_ofReal]
  rw [pow_mul, h, pow_mul, map_pow]

omit [NeZero N] in
/-- Multiplicity: for `l, m < N`, `2 − 2cos lθ = 2 − 2cos mθ` iff `l = m` or `l + m = N`; every
eigenvalue is double except those of `m = 0` and `2m = N`. -/
@[tmio T, powerlib_foundation] theorem ring_cos_eq_iff {l m : ℕ} (hl : l < N) (hm : m < N) :
    Real.cos (2 * π * l / N) = Real.cos (2 * π * m / N) ↔ l = m ∨ l + m = N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le l).trans_lt hl
  constructor
  · intro h
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp h
    · have e : (m : ℝ) = k * N + l := by
        field_simp at hk
        nlinarith [Real.pi_pos]
      have e' : (m : ℤ) = k * N + l := by exact_mod_cast e
      left
      have : k = 0 := by
        rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
        · nlinarith
        · exact hk0
        · nlinarith
      subst this
      omega
    · have e : (m : ℝ) = k * N - l := by
        field_simp at hk
        nlinarith [Real.pi_pos]
      have e' : (m : ℤ) = k * N - l := by exact_mod_cast e
      have : k = 0 ∨ k = 1 := by
        rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
        · nlinarith
        · exact Or.inl hk0
        · rcases lt_or_ge k 2 with hk2 | hk2
          · right; omega
          · nlinarith
      rcases this with rfl | rfl
      · left; omega
      · right; omega
  · rintro (rfl | h)
    · rfl
    · have : (2 * π * m / N : ℝ) = 2 * π - 2 * π * l / N := by
        have : (m : ℝ) = N - l := by
          rw [← h]; push_cast; ring
        rw [this]
        field_simp
      rw [this, Real.cos_two_pi_sub]

omit [NeZero N] in
/-- `|1 − e^{jt}| = √(2 − 2cos t)`. -/
@[tmio T, powerlib_foundation] private theorem norm_one_sub_exp (t : ℝ) :
    ‖1 - exp (t * I)‖ = √(2 - 2 * Real.cos t) := by
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  congr 1
  simp only [sub_re, one_re, sub_im, one_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The difference of `f̄_m` across an edge: `f̄_m(e) − f̄_m(e + 1) = (1 − e^{−jmθ}) f̄_m(e)`. -/
@[tmio T, powerlib_foundation] private theorem star_ringMode_sub (m : ℕ) (e : Fin N) :
    star (ringMode N m) e - star (ringMode N m) (e + 1) =
      (1 - conj (exp (2 * π * I / N) ^ m)) * star (ringMode N m) e := by
  simp only [Pi.star_apply, Complex.star_def, ringMode_succ, map_mul]
  ring

omit [NeZero N] in
/-- `|f_m(e)| = 1/√N`. -/
@[tmio T, powerlib_foundation] private theorem norm_star_ringMode (m : ℕ) (e : Fin N) :
    ‖star (ringMode N m) e‖ = 1 / √N := by
  have h : ‖exp (2 * π * I / N)‖ = 1 := by simpa using norm_root_pow (N := N) 1
  simp only [Pi.star_apply, Complex.star_def, RCLike.norm_conj, ringMode, norm_div, norm_pow, h,
    one_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

omit [NeZero N] in
/-- The paper's device frequency: `|1 − e^{jmθ}| = √(2 − 2cos mθ) = Ω_m`. -/
@[tmio T, powerlib_foundation] theorem norm_one_sub_root_pow (m : ℕ) :
    ‖1 - exp (2 * π * I / N) ^ m‖ = √(2 - 2 * Real.cos (2 * π * m / N)) := by
  rw [root_pow, norm_one_sub_exp]

/-- Network factor of one modulated edge `(e₀, e₀ + 1)` (for `e₀ = 0` the edge `(0, 1)`):
`|f_lᴴ E f̄_m| = |1 − e^{jlθ}| |1 − e^{jmθ}|/N`. -/
@[tmio T, powerlib_foundation] theorem ring_network_factor (l m : ℕ) (e₀ : Fin N) :
    ‖star (ringMode N l) ⬝ᵥ (Linear.complexify (ringIncidence N *
        diagonal (Pi.single e₀ 1) * (ringIncidence N)ᵀ) *ᵥ star (ringMode N m))‖ =
      ‖1 - exp (2 * π * I / N) ^ l‖ * ‖1 - exp (2 * π * I / N) ^ m‖ / N := by
  rw [ringIncidence, NetworkOscillator.edge_bilinear, Finset.sum_eq_single e₀
    (fun b _ hb => by simp [hb]) (by simp)]
  simp only [Pi.single_eq_same, Complex.ofReal_one, one_mul]
  have hc : ∀ z : ℂ, ‖1 - conj z‖ = ‖1 - z‖ := fun z => by
    rw [← Complex.norm_conj, map_sub, map_one, Complex.conj_conj]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [star_ringMode_sub, star_ringMode_sub, norm_mul, norm_mul, norm_mul, norm_star_ringMode,
    norm_star_ringMode, hc, hc]
  field_simp
  rw [Real.sq_sqrt hN.le]
  ring

/-- Network factor of several modulated edges with weights `w`: the sum of the edge contributions
(`NetworkOscillator.edge_bilinear`), each of modulus `|w_e| |1 − e^{jlθ}| |1 − e^{jmθ}|/N`. -/
@[tmio T, powerlib_foundation] theorem ring_network_factor_le (l m : ℕ) (w : Fin N → ℝ) :
    ‖star (ringMode N l) ⬝ᵥ (Linear.complexify (ringIncidence N * diagonal w *
        (ringIncidence N)ᵀ) *ᵥ star (ringMode N m))‖ ≤
      (∑ e, |w e|) * (‖1 - exp (2 * π * I / N) ^ l‖ * ‖1 - exp (2 * π * I / N) ^ m‖ / N) := by
  have hc : ∀ z : ℂ, ‖1 - conj z‖ = ‖1 - z‖ := fun z => by
    rw [← Complex.norm_conj, map_sub, map_one, Complex.conj_conj]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [ringIncidence, NetworkOscillator.edge_bilinear, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => le_of_eq ?_)
  rw [star_ringMode_sub, star_ringMode_sub]
  simp only [norm_mul, norm_star_ringMode, hc, Complex.norm_real, Real.norm_eq_abs]
  field_simp
  rw [Real.sq_sqrt hN.le]
  ring

/-- Paper (40): `δ(t) = |1 − e^{jt}| (2 − 2cos t)^{−1/4}` (network part times `Ω^{−1/2}`). -/
def ringDelta (t : ℝ) : ℝ := ‖1 - exp (t * I)‖ * (2 - 2 * Real.cos t) ^ (-(1 / 4 : ℝ))

omit [NeZero N] in
/-- `δ(t) = (2 − 2cos t)^{1/4}`. -/
@[tmio T, powerlib_foundation] theorem ringDelta_eq (t : ℝ) :
    ringDelta t = √(√(2 - 2 * Real.cos t)) := by
  have hx : 0 ≤ 2 - 2 * Real.cos t := by nlinarith [Real.cos_le_one t]
  rw [ringDelta, norm_one_sub_exp]
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    simp
  · rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx, ← Real.rpow_add h]
    norm_num

omit [NeZero N] in
/-- `δ` is maximal at `t = π` with value `√2`: `δ(t) ≤ √2`, with equality iff `cos t = −1`. -/
@[tmio T, powerlib_foundation] theorem ringDelta_le (t : ℝ) :
    ringDelta t ≤ √2 ∧ (ringDelta t = √2 ↔ Real.cos t = -1) := by
  have hx : 0 ≤ 2 - 2 * Real.cos t := by nlinarith [Real.cos_le_one t]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [ringDelta_eq]
  refine ⟨Real.sqrt_le_sqrt ?_, ?_⟩
  · calc √(2 - 2 * Real.cos t) ≤ √4 := Real.sqrt_le_sqrt (by nlinarith [Real.neg_one_le_cos t])
      _ = 2 := h4
  · rw [Real.sqrt_inj (Real.sqrt_nonneg _) (by norm_num),
      Real.sqrt_eq_iff_mul_self_eq hx (by norm_num)]
    constructor <;> intro h <;> linarith

variable (N) in
/-- Size `k_l` of the ring cluster of `l` (`0 < l < N`): `1` if `2l = N`, else `2`. -/
def ringMult (l : ℕ) : ℕ := if 2 * l = N then 1 else 2

variable (N) in
/-- Orthonormal basis of the ring cluster of `l`: rows `f_l` and `f_{N−l}` (only `f_l` when
`2l = N`). -/
def ringCluster (l : ℕ) : Matrix (Fin (ringMult N l)) (Fin N) ℂ :=
  of fun i => ringMode N (if (i : ℕ) = 0 then l else N - l)

variable (N) in
/-- Cluster slope of the ring with one modulated edge, `√(k_l k_m) δ(lθ) δ(mθ)/(2N)`. -/
def ringSlope (l m : ℕ) : ℝ :=
  √(ringMult N l * ringMult N m) * ringDelta (2 * π * l / N) * ringDelta (2 * π * m / N) / (2 * N)

omit [NeZero N] in
/-- `cos((N − l)θ) = cos lθ` for `l ≤ N`. -/
@[tmio T, powerlib_foundation] theorem cos_sub_eq {l : ℕ} (hlN : l ≤ N) :
    Real.cos (2 * π * ((N - l : ℕ) : ℝ) / N) = Real.cos (2 * π * l / N) := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    obtain rfl : l = 0 := by omega
    simp
  · have hN0 : (N : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hlN, mul_sub, sub_div, mul_div_assoc (2 * π) (N : ℝ), div_self hN0, mul_one,
      Real.cos_two_pi_sub]

/-- The ring cluster bases are orthonormal eigenvectors of `L` for `2 − 2cos lθ`. -/
@[tmio T, powerlib_foundation] theorem ringCluster_spec {l : ℕ} (hl : 0 < l) (hlN : l < N) :
    (∀ i j, star (ringCluster N l i) ⬝ᵥ ringCluster N l j = if i = j then 1 else 0) ∧
      ∀ i, Linear.complexify (ringIncidence N * (ringIncidence N)ᵀ) *ᵥ ringCluster N l i =
        ((2 - 2 * Real.cos (2 * π * l / N) : ℝ) : ℂ) • ringCluster N l i := by
  have hidx : ∀ i : Fin (ringMult N l), (if (i : ℕ) = 0 then l else N - l) < N := by
    intro i; split_ifs <;> omega
  have hinj : ∀ i j : Fin (ringMult N l),
      (if (i : ℕ) = 0 then l else N - l) = (if (j : ℕ) = 0 then l else N - l) ↔ i = j := by
    intro i j
    have hi := i.2
    have hj := j.2
    unfold ringMult at hi hj
    rw [Fin.ext_iff]
    split_ifs at hi hj ⊢ <;> omega
  have hrow : ∀ i, ringCluster N l i = ringMode N (if (i : ℕ) = 0 then l else N - l) :=
    fun _ => rfl
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [hrow, hrow, ringMode_orthonormal (hidx i) (hidx j)]
    exact if_congr (hinj i j) rfl rfl
  · rw [hrow, ring_eig]
    split_ifs
    · rfl
    · rw [cos_sub_eq hlN.le]

/-- Each cluster row changes across every edge `(e, e + 1)` by `|Δf|² = (2 − 2cos lθ)/N`. -/
@[tmio T, powerlib_foundation] private theorem norm_cluster_diff {l : ℕ} (hlN : l ≤ N)
    (i : Fin (ringMult N l)) (e : Fin N) :
    ‖star (ringCluster N l i) e - star (ringCluster N l i) (e + 1)‖ ^ 2 =
      (2 - 2 * Real.cos (2 * π * l / N)) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hc : ∀ z : ℂ, ‖1 - conj z‖ = ‖1 - z‖ := fun z => by
    rw [← Complex.norm_conj, map_sub, map_one, Complex.conj_conj]
  have hx : 0 ≤ 2 - 2 * Real.cos (2 * π * l / N) := by
    nlinarith [Real.cos_le_one (2 * π * l / N)]
  have hrow : ringCluster N l i = ringMode N (if (i : ℕ) = 0 then l else N - l) := rfl
  rw [hrow, star_ringMode_sub, norm_mul, norm_star_ringMode, hc, norm_one_sub_root_pow]
  have hcos : Real.cos (2 * π * ((if (i : ℕ) = 0 then l else N - l : ℕ) : ℝ) / N) =
      Real.cos (2 * π * l / N) := by
    split_ifs
    · rfl
    · exact cos_sub_eq hlN
  rw [hcos, mul_pow, Real.sq_sqrt hx, div_pow, Real.sq_sqrt hN.le]
  ring

omit [NeZero N] in
/-- `Ω_k² = 2 − 2cos kθ > 0` for `0 < k < N`. -/
@[tmio T, powerlib_foundation] private theorem ring_x_pos {k : ℕ} (hk : 0 < k) (hkN : k < N) :
    0 < 2 - 2 * Real.cos (2 * π * k / N) := by
  have h1 : Real.cos (2 * π * k / N) ≠ 1 := by
    intro h
    have := (ring_cos_eq_iff (N := N) (l := k) (m := 0) hkN (by omega)).mp (by simpa using h)
    omega
  have h3 : Real.cos (2 * π * k / N) < 1 := lt_of_le_of_ne (Real.cos_le_one _) h1
  linarith

variable (N) in
open scoped Matrix.Norms.L2Operator in
/-- Cluster slope of the ring with modulated edges of weights `w` (`P = B diag(w) Bᵀ`):
`‖V_lᴴ P V̄_m‖₂/(2√(Ω_lΩ_m))`, `V` the cluster bases `ringCluster`, `Ω_k = √(2 − 2cos kθ)`
(`ring_edges_tongue`). -/
def ringEdgeSlope (w : Fin N → ℝ) (l m : ℕ) : ℝ :=
  ‖(ringCluster N l).map conj *
      Linear.complexify (ringIncidence N * diagonal w * (ringIncidence N)ᵀ) * (ringCluster N m)ᴴ‖ /
    (2 * √(√(2 - 2 * Real.cos (2 * π * l / N)) * √(2 - 2 * Real.cos (2 * π * m / N))))

/-- §IV-A, paper (39)–(40) for any modulated edges: for the ring with the paper's device and edge
weights `w`, the undamped cluster slow flow of the clusters `l`, `m` (`0 < l, m < N`) is unstable
along `Δ = s ε` iff `|s| < ringEdgeSlope N w l m` (`ModeCluster.cluster_tongue_paper`). -/
@[tmio T, powerlib_foundation] theorem ring_edges_tongue (w : Fin N → ℝ) {l m : ℕ} (hl : 0 < l)
    (hlN : l < N) (hm : 0 < m) (hmN : m < N) {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    (∃ μ : ℂ, (∃ v, v ≠ 0 ∧ ModeCluster.clusterMatrix 0 0 (s * ε) ε
        (of fun i j => pump (modMatrix (Linear.complexify (ringIncidence N *
            diagonal w * (ringIncidence N)ᵀ)))
          (kreinLeft (-J (Fin N) ℂ) (modeVec (√(2 - 2 * Real.cos (2 * π * l / N)))
            (ringCluster N l i)))
          (modeVec (√(2 - 2 * Real.cos (2 * π * m / N))) (ringCluster N m j)))
        (of fun j i => conj (pump (modMatrix (Linear.complexify (ringIncidence N *
            diagonal w * (ringIncidence N)ᵀ)))
          (kreinLeft (-J (Fin N) ℂ) (modeVec (√(2 - 2 * Real.cos (2 * π * m / N)))
            (ringCluster N m j)))
          (modeVec (√(2 - 2 * Real.cos (2 * π * l / N))) (ringCluster N l i)))) *ᵥ v = μ • v) ∧
        0 < μ.re) ↔ |s| < ringEdgeSlope N w l m := by
  have hE : (Linear.complexify (ringIncidence N * diagonal w * (ringIncidence N)ᵀ))ᵀ =
      Linear.complexify (ringIncidence N * diagonal w * (ringIncidence N)ᵀ) := by
    simp only [Linear.complexify, ← transpose_map, transpose_mul, transpose_transpose,
      diagonal_transpose, Matrix.mul_assoc]
  have : Nonempty (Fin (ringMult N l)) := ⟨⟨0, by unfold ringMult; split_ifs <;> norm_num⟩⟩
  have : Nonempty (Fin (ringMult N m)) := ⟨⟨0, by unfold ringMult; split_ifs <;> norm_num⟩⟩
  have hVl : ∀ i, star (ringCluster N l i) ⬝ᵥ ringCluster N l i = 1 := fun i => by
    simp [(ringCluster_spec hl hlN).1]
  have hVm : ∀ j, star (ringCluster N m j) ⬝ᵥ ringCluster N m j = 1 := fun j => by
    simp [(ringCluster_spec hm hmN).1]
  rw [ModeCluster.cluster_tongue_paper hE (Real.sqrt_pos.mpr (ring_x_pos hl hlN))
    (Real.sqrt_pos.mpr (ring_x_pos hm hmN)) hVl hVm hε s]
  rfl

/-- The cluster matrix of weighted edges is the sum of the edge contributions:
`V_lᴴ P V̄_m = Σ_e w_e (Δ_e f̄_l)(Δ_e f̄_m)ᵀ` (`NetworkOscillator.edge_bilinear`). -/
@[tmio T, powerlib_foundation] theorem cluster_edges_eq (w : Fin N → ℝ) (l m : ℕ) :
    (ringCluster N l).map conj *
        Linear.complexify (ringIncidence N * diagonal w * (ringIncidence N)ᵀ) *
        (ringCluster N m)ᴴ =
      ∑ e, (w e : ℂ) • vecMulVec
        (fun i => star (ringCluster N l i) e - star (ringCluster N l i) (e + 1))
        (fun j => star (ringCluster N m j) e - star (ringCluster N m j) (e + 1)) := by
  ext i j
  rw [ModeCluster.cluster_entry, ringIncidence, NetworkOscillator.edge_bilinear,
    Matrix.sum_apply]
  simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_assoc]

omit [NeZero N] in
/-- `√(k_l x_l/N) √(k_m x_m/N)/(2√(√x_l √x_m)) = √(k_l k_m) x_l^{1/4} x_m^{1/4}/(2N)`. -/
@[tmio T, powerlib_foundation] private theorem edge_ratio {kl km : ℕ} {xl xm : ℝ} (hxl : 0 < xl)
    (hxm : 0 < xm) (hN : (0 : ℝ) < N) :
    √(kl * (xl / N)) * √(km * (xm / N)) / (2 * √(√xl * √xm)) =
      √(kl * km) * √(√xl) * √(√xm) / (2 * N) := by
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div hxl.le, Real.sqrt_div hxm.le,
    Real.sqrt_mul (Real.sqrt_nonneg _)]
  have hA2 : √xl = √(√xl) ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have hB2 : √xm = √(√xm) ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have hN2 : (N : ℝ) = √(N : ℝ) ^ 2 := (Real.sq_sqrt hN.le).symm
  have hA : 0 < √(√xl) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hxl)
  have hB : 0 < √(√xm) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hxm)
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN
  set A := √(√xl)
  set B := √(√xm)
  set sN := √(N : ℝ)
  rw [hA2, hB2, hN2]
  field_simp

open scoped Matrix.Norms.L2Operator in
/-- The contribution of one edge `(e, e + 1)` has the norm of the paper's single-edge slope:
`‖(Δ_e f̄_l)(Δ_e f̄_m)ᵀ‖₂/(2√(Ω_lΩ_m)) = a_lm = ringSlope N l m` (rank one,
`ModeCluster.norm_vecMulVec`). -/
@[tmio T, powerlib_foundation] theorem norm_edge_term {l m : ℕ} (hl : 0 < l) (hlN : l < N)
    (hm : 0 < m) (hmN : m < N) (e : Fin N) :
    ‖vecMulVec (fun i => star (ringCluster N l i) e - star (ringCluster N l i) (e + 1))
        (fun j => star (ringCluster N m j) e - star (ringCluster N m j) (e + 1))‖ /
      (2 * √(√(2 - 2 * Real.cos (2 * π * l / N)) * √(2 - 2 * Real.cos (2 * π * m / N)))) =
      ringSlope N l m := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have : Nonempty (Fin (ringMult N l)) := ⟨⟨0, by unfold ringMult; split_ifs <;> norm_num⟩⟩
  rw [ModeCluster.norm_vecMulVec]
  simp only [norm_cluster_diff hlN.le, norm_cluster_diff hmN.le, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [edge_ratio (ring_x_pos hl hlN) (ring_x_pos hm hmN) hN, ringSlope, ringDelta_eq,
    ringDelta_eq, mul_assoc (√_)]

/-- One modulated edge `(e₀, e₀ + 1)`: `ringEdgeSlope` is the paper's `a_lm = ringSlope N l m`,
wherever the edge is. -/
@[tmio T, powerlib_foundation] theorem ringEdgeSlope_single {l m : ℕ} (hl : 0 < l) (hlN : l < N)
    (hm : 0 < m) (hmN : m < N) (e₀ : Fin N) :
    ringEdgeSlope N (Pi.single e₀ 1) l m = ringSlope N l m := by
  rw [ringEdgeSlope, cluster_edges_eq, Finset.sum_eq_single e₀ (fun b _ hb => by simp [hb])
    (by simp), Pi.single_eq_same, Complex.ofReal_one, one_smul, norm_edge_term hl hlN hm hmN]

/-- Paper (39)–(40): for the ring with the paper's device and one modulated edge `(0, 1)`, the
undamped cluster slow flow of the clusters `l`, `m` (`0 < l, m < N`, frequencies
`Ω = √(2 − 2cos lθ)`) is unstable along `Δ = s ε` iff `|s| < a_lm = ringSlope N l m`
(`ring_edges_tongue`, `ringEdgeSlope_single`; the cluster matrix is rank one). -/
@[tmio T, powerlib_foundation] theorem ring_cluster_tongue {l m : ℕ} (hl : 0 < l) (hlN : l < N)
    (hm : 0 < m) (hmN : m < N) {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    (∃ μ : ℂ, (∃ v, v ≠ 0 ∧ ModeCluster.clusterMatrix 0 0 (s * ε) ε
        (of fun i j => pump (modMatrix (Linear.complexify (ringIncidence N *
            diagonal (Pi.single 0 1) * (ringIncidence N)ᵀ)))
          (kreinLeft (-J (Fin N) ℂ) (modeVec (√(2 - 2 * Real.cos (2 * π * l / N)))
            (ringCluster N l i)))
          (modeVec (√(2 - 2 * Real.cos (2 * π * m / N))) (ringCluster N m j)))
        (of fun j i => conj (pump (modMatrix (Linear.complexify (ringIncidence N *
            diagonal (Pi.single 0 1) * (ringIncidence N)ᵀ)))
          (kreinLeft (-J (Fin N) ℂ) (modeVec (√(2 - 2 * Real.cos (2 * π * m / N)))
            (ringCluster N m j)))
          (modeVec (√(2 - 2 * Real.cos (2 * π * l / N))) (ringCluster N l i)))) *ᵥ v = μ • v) ∧
        0 < μ.re) ↔ |s| < ringSlope N l m := by
  rw [ring_edges_tongue _ hl hlN hm hmN hε s, ringEdgeSlope_single hl hlN hm hmN]

/-- Paper (39): `a_lm = δ(mθ) δ(lθ)/(νN)` with `ν = 1` (both clusters double), `ν = √2` (one
single), `ν = 2` (both single). -/
@[tmio T, powerlib_foundation] theorem ringSlope_cases (l m : ℕ) :
    (2 * l ≠ N → 2 * m ≠ N → ringSlope N l m =
        ringDelta (2 * π * l / N) * ringDelta (2 * π * m / N) / N) ∧
      (2 * l = N → 2 * m ≠ N → ringSlope N l m =
        ringDelta (2 * π * l / N) * ringDelta (2 * π * m / N) / (√2 * N)) ∧
      (2 * l ≠ N → 2 * m = N → ringSlope N l m =
        ringDelta (2 * π * l / N) * ringDelta (2 * π * m / N) / (√2 * N)) ∧
      (2 * l = N → 2 * m = N → ringSlope N l m =
        ringDelta (2 * π * l / N) * ringDelta (2 * π * m / N) / (2 * N)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2p : 0 < √(2 : ℝ) := by positivity
  have h4 : √((2 : ℝ) * 2) = 2 := by rw [Real.sqrt_mul_self (by norm_num)]
  refine ⟨fun hl hm => ?_, fun hl hm => ?_, fun hl hm => ?_, fun hl hm => ?_⟩ <;>
    simp only [ringSlope, ringMult, hl, hm, ite_true, ite_false] <;> push_cast
  · rw [h4]; field_simp
  · rw [one_mul]; field_simp; linear_combination (ringDelta (2 * π * l / N) *
      ringDelta (2 * π * m / N)) * h2
  · rw [mul_one]; field_simp; linear_combination (ringDelta (2 * π * l / N) *
      ringDelta (2 * π * m / N)) * h2
  · rw [one_mul, Real.sqrt_one, one_mul]

omit [NeZero N] in
/-- `a_lm = D_l D_m/N` with `D_l = √(k_l/2) δ(lθ)`. -/
@[tmio T, powerlib_foundation] private theorem ringSlope_eq_mul (l m : ℕ) :
    ringSlope N l m = (√(ringMult N l / 2) * ringDelta (2 * π * l / N)) *
      (√(ringMult N m / 2) * ringDelta (2 * π * m / N)) / N := by
  have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2p : 0 < √(2 : ℝ) := by positivity
  rw [ringSlope, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
  rcases eq_or_ne (N : ℝ) 0 with hN | hN
  · rw [hN]; simp
  · field_simp
    linear_combination (√(ringMult N l : ℝ) * ringDelta (2 * π * l / N) *
      √(ringMult N m : ℝ) * ringDelta (2 * π * m / N)) * h2

omit [NeZero N] in
/-- `cos t ≤ 0` gives `δ(t) ≥ 1`. -/
@[tmio T, powerlib_foundation] private theorem one_le_ringDelta {t : ℝ} (h : Real.cos t ≤ 0) :
    1 ≤ ringDelta t := by
  rw [ringDelta_eq, Real.one_le_sqrt, Real.one_le_sqrt]
  linarith

omit [NeZero N] in
/-- `δ` decreases with `cos t`. -/
@[tmio T, powerlib_foundation] private theorem ringDelta_mono {t u : ℝ}
    (h : Real.cos u ≤ Real.cos t) :
    ringDelta t ≤ ringDelta u := by
  rw [ringDelta_eq, ringDelta_eq]
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by linarith))

omit [NeZero N] in
/-- `D_l ≤ D_L` for `L = ⌊(N − 1)/2⌋`. -/
@[tmio T, powerlib_foundation] private theorem ringD_le (hN : 3 ≤ N) {l : ℕ} (hlN : l < N) :
    √(ringMult N l / 2) * ringDelta (2 * π * l / N) ≤
      ringDelta (2 * π * ((N - 1) / 2 : ℕ) / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLπ : 2 * π * ((N - 1) / 2 : ℕ) / N ≤ π := by
    rw [div_le_iff₀ hN0]
    have : (((N - 1) / 2 : ℕ) : ℝ) * 2 ≤ N := by exact_mod_cast (by omega)
    nlinarith [Real.pi_pos]
  by_cases h : 2 * l = N
  · have hm : ringMult N l = 1 := by simp [ringMult, h]
    have hπ : 2 * π * l / N = π := by
      rw [div_eq_iff hN0.ne']
      rw [← h]; push_cast; ring
    rw [hm, hπ, (ringDelta_le π).2.mpr Real.cos_pi]
    have : √((1 : ℕ) / 2 : ℝ) * √2 = 1 := by
      rw [← Real.sqrt_mul (by positivity)]; norm_num
    rw [this]
    apply one_le_ringDelta
    apply Real.cos_nonpos_of_pi_div_two_le_of_le _ (by linarith [Real.pi_pos])
    rw [le_div_iff₀ hN0]
    have : (N : ℝ) ≤ (((N - 1) / 2 : ℕ) : ℝ) * 4 := by exact_mod_cast (by omega)
    nlinarith [Real.pi_pos]
  · have hm : ringMult N l = 2 := by simp [ringMult, h]
    rw [hm, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.sqrt_one, one_mul]
    apply ringDelta_mono
    set l' := if 2 * l < N then l else N - l
    have hcos : Real.cos (2 * π * l / N) = Real.cos (2 * π * l' / N) := by
      simp only [l']
      split_ifs
      · rfl
      · exact (cos_sub_eq hlN.le).symm
    rw [hcos]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hLπ
    rw [div_le_div_iff_of_pos_right hN0]
    have : (l' : ℝ) ≤ ((N - 1) / 2 : ℕ) := by
      exact_mod_cast (by simp only [l']; split_ifs <;> omega)
    nlinarith [Real.pi_pos]

omit [NeZero N] in
/-- The widest ring tongue (one edge): for `N ≥ 3` and `l, m < N`, `a_lm ≤ a_LL` with
`L = ⌊(N − 1)/2⌋`. -/
@[tmio T, powerlib_foundation] theorem ring_widest (hN : 3 ≤ N) {l m : ℕ} (hlN : l < N)
    (hmN : m < N) : ringSlope N l m ≤ ringSlope N ((N - 1) / 2) ((N - 1) / 2) := by
  have hL : ringMult N ((N - 1) / 2) = 2 := by unfold ringMult; split_ifs <;> omega
  rw [ringSlope_eq_mul, ringSlope_eq_mul, hL, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
    Real.sqrt_one, one_mul]
  have h0 : ∀ k : ℕ, 0 ≤ √(ringMult N k / 2 : ℝ) * ringDelta (2 * π * k / N) := fun k => by
    rw [ringDelta_eq]; positivity
  exact div_le_div_of_nonneg_right (mul_le_mul (ringD_le hN hlN) (ringD_le hN hmN)
    (h0 m) ((h0 l).trans (ringD_le hN hlN))) (Nat.cast_nonneg N)

/-- Correction of "最宽舌在 `l = m = ⌊N/2⌋`": for even `N ≥ 4` the single cluster `N/2` is strictly
narrower than the double cluster `N/2 − 1`. -/
@[tmio T, powerlib_foundation] theorem ring_widest_even (hN : 4 ≤ N) (he : Even N) :
    ringSlope N (N / 2) (N / 2) < ringSlope N (N / 2 - 1) (N / 2 - 1) := by
  obtain ⟨r, rfl⟩ := he
  have hN0 : (0 : ℝ) < ((r + r : ℕ) : ℝ) := by exact_mod_cast (show 0 < r + r by omega)
  have h1 : ringMult (r + r) ((r + r) / 2) = 1 := by unfold ringMult; split_ifs <;> omega
  have h2 : ringMult (r + r) ((r + r) / 2 - 1) = 2 := by
    unfold ringMult; split_ifs <;> omega
  have hπ : 2 * π * (((r + r) / 2 : ℕ) : ℝ) / ((r + r : ℕ) : ℝ) = π := by
    rw [div_eq_iff hN0.ne', show (r + r) / 2 = r by omega]; push_cast; ring
  rw [ringSlope_eq_mul, ringSlope_eq_mul, h1, h2, hπ, (ringDelta_le π).2.mpr Real.cos_pi,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.sqrt_one, one_mul]
  have h12 : √((1 : ℕ) / 2 : ℝ) * √2 = 1 := by
    rw [← Real.sqrt_mul (by positivity)]; norm_num
  rw [h12, mul_one]
  apply div_lt_div_of_pos_right _ hN0
  have hcos : Real.cos (2 * π * (((r + r) / 2 - 1 : ℕ) : ℝ) / ((r + r : ℕ) : ℝ)) ≤ 0 := by
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · rw [le_div_iff₀ hN0]
      have : ((r + r : ℕ) : ℝ) ≤ (((r + r) / 2 - 1 : ℕ) : ℝ) * 4 := by exact_mod_cast (by omega)
      nlinarith [Real.pi_pos]
    · rw [div_le_iff₀ hN0]
      have : (((r + r) / 2 - 1 : ℕ) : ℝ) * 2 ≤ ((r + r : ℕ) : ℝ) := by
        exact_mod_cast (by omega)
      nlinarith [Real.pi_pos]
  have hgt : 1 < ringDelta (2 * π * (((r + r) / 2 - 1 : ℕ) : ℝ) / ((r + r : ℕ) : ℝ)) := by
    rw [ringDelta_eq, Real.lt_sqrt (by norm_num), one_pow, Real.lt_sqrt (by norm_num), one_pow]
    linarith
  nlinarith

/-- Appendix B, ring `N = 8`: `a_44 = 1/8 = 0.125` (`ν = 2`) and `a_33 = √(2 + √2)/8 = 0.23097…`
(`ν = 1`), so `a_33 > a_44`. -/
@[tmio T, powerlib_foundation] theorem ringSlope_eight :
    ringSlope 8 4 4 = 1 / 8 ∧ ringSlope 8 3 3 = √(2 + √2) / 8 := by
  have h44 : ringMult 8 4 = 1 := by simp [ringMult]
  have h33 : ringMult 8 3 = 2 := by simp [ringMult]
  have hπ : 2 * π * ((4 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π := by push_cast; ring
  have h3 : 2 * π * ((3 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π - π / 4 := by push_cast; ring
  have hc3 : Real.cos (π - π / 4) = -(√2 / 2) := by rw [Real.cos_pi_sub, Real.cos_pi_div_four]
  refine ⟨?_, ?_⟩
  · rw [ringSlope, h44, hπ, (ringDelta_le π).2.mpr Real.cos_pi, mul_assoc,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  · rw [ringSlope, h33, h3, ringDelta_eq, hc3, mul_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
    have : √((2 : ℕ) * (2 : ℕ) : ℝ) = 2 := by
      rw [show ((2 : ℕ) * (2 : ℕ) : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
    rw [this]
    ring_nf

omit [NeZero N] in
/-- `2 − 2cos(π − x) = (2cos(x/2))²`. -/
@[tmio T, powerlib_foundation] private theorem two_sub_two_cos_pi_sub (x : ℝ) :
    2 - 2 * Real.cos (π - x) = (2 * Real.cos (x / 2)) ^ 2 := by
  have h := Real.cos_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  rw [Real.cos_pi_sub, mul_pow, h]
  ring

omit [NeZero N] in
/-- **The frequency of the widest ring tongue, even `N`.** For even `N ≥ 4` the widest tongue
(`L = ⌊(N − 1)/2⌋ = N/2 − 1`, `ring_widest`) is at `ω_p = 2Ω_L = 4cos(π/N)`. -/
@[tmio T, powerlib_foundation] theorem ring_widest_freq_even (hN : 4 ≤ N) (he : Even N) :
    2 * √(2 - 2 * Real.cos (2 * π * ((N - 1) / 2 : ℕ) / N)) = 4 * Real.cos (π / N) := by
  obtain ⟨r, rfl⟩ := he
  have hr : (r + r - 1) / 2 = r - 1 := by omega
  have hr1 : 1 ≤ r := by omega
  have hN0 : (0 : ℝ) < ((r + r : ℕ) : ℝ) := by exact_mod_cast (show 0 < r + r by omega)
  have hang : 2 * π * (((r + r - 1) / 2 : ℕ) : ℝ) / ((r + r : ℕ) : ℝ) =
      π - 2 * π / ((r + r : ℕ) : ℝ) := by
    rw [hr, Nat.cast_sub hr1]
    field_simp
    push_cast
    ring
  have hc : 0 ≤ Real.cos (π / ((r + r : ℕ) : ℝ)) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · have : 0 ≤ π / ((r + r : ℕ) : ℝ) := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ hN0 (by norm_num)]
      have : (2 : ℝ) ≤ ((r + r : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r + r by omega)
      nlinarith [Real.pi_pos]
  rw [hang, two_sub_two_cos_pi_sub, Real.sqrt_sq (by
    rw [show 2 * π / ((r + r : ℕ) : ℝ) / 2 = π / ((r + r : ℕ) : ℝ) by ring]; linarith)]
  rw [show 2 * π / ((r + r : ℕ) : ℝ) / 2 = π / ((r + r : ℕ) : ℝ) by ring]
  ring

omit [NeZero N] in
/-- **The frequency of the widest ring tongue, odd `N`.** For odd `N ≥ 3` the widest tongue
(`L = (N − 1)/2`, `ring_widest`) is at `ω_p = 2Ω_L = 4cos(π/(2N))`. -/
@[tmio T, powerlib_foundation] theorem ring_widest_freq_odd (hN : 3 ≤ N) (ho : Odd N) :
    2 * √(2 - 2 * Real.cos (2 * π * ((N - 1) / 2 : ℕ) / N)) = 4 * Real.cos (π / (2 * N)) := by
  obtain ⟨r, rfl⟩ := ho
  have hr : (2 * r + 1 - 1) / 2 = r := by omega
  have hN0 : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := by positivity
  have hang : 2 * π * (((2 * r + 1 - 1) / 2 : ℕ) : ℝ) / ((2 * r + 1 : ℕ) : ℝ) =
      π - π / ((2 * r + 1 : ℕ) : ℝ) := by
    rw [hr]
    field_simp
    push_cast
    ring
  have hc : 0 ≤ Real.cos (π / (2 * ((2 * r + 1 : ℕ) : ℝ))) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · have : 0 ≤ π / (2 * ((2 * r + 1 : ℕ) : ℝ)) := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * r + 1 by omega)
      nlinarith [Real.pi_pos]
  have e : π / ((2 * r + 1 : ℕ) : ℝ) / 2 = π / (2 * ((2 * r + 1 : ℕ) : ℝ)) := by ring
  rw [hang, two_sub_two_cos_pi_sub, e, Real.sqrt_sq (by linarith)]
  ring

omit [NeZero N] in
/-- **The widest ring tongue tends to `ω = 4`.** For `N ≥ 3`, `4cos(π/N) ≤ 2Ω_L < 4`
(`L = ⌊(N − 1)/2⌋`, `ring_widest_freq_even`, `ring_widest_freq_odd`). -/
@[tmio T, powerlib_foundation] theorem ring_widest_freq_le (hN : 3 ≤ N) :
    4 * Real.cos (π / N) ≤ 2 * √(2 - 2 * Real.cos (2 * π * ((N - 1) / 2 : ℕ) / N)) ∧
      2 * √(2 - 2 * Real.cos (2 * π * ((N - 1) / 2 : ℕ) / N)) < 4 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hπN : π / N ≤ π := div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ N by omega))
  rcases Nat.even_or_odd N with he | ho
  · rw [ring_widest_freq_even (by obtain ⟨r, rfl⟩ := he; omega) he]
    refine ⟨le_rfl, ?_⟩
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπN (by positivity : 0 < π / N)
    rw [Real.cos_zero] at this
    linarith
  · rw [ring_widest_freq_odd hN ho]
    have h2 : π / (2 * N) ≤ π / N := div_le_div_of_nonneg_left Real.pi_pos.le hN0 (by linarith)
    refine ⟨by linarith [Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hπN h2], ?_⟩
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (h2.trans hπN)
      (by positivity : 0 < π / (2 * N))
    rw [Real.cos_zero] at this
    linarith

/-- **The widest ring tongue sits at `ω → 4`** as `N → ∞` (`ring_widest_freq_le`, squeezed
between `4cos(π/N)` and `4`). -/
@[tmio T, powerlib_foundation] theorem ring_widest_freq_tendsto :
    Filter.Tendsto (fun N : ℕ => 2 * √(2 - 2 * Real.cos (2 * π * ((N - 1) / 2 : ℕ) / N)))
      Filter.atTop (nhds 4) := by
  have hc : Filter.Tendsto (fun N : ℕ => 4 * Real.cos (π / N)) Filter.atTop (nhds 4) := by
    have h := ((Real.continuous_cos.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat π)).const_mul 4
    simpa [Real.cos_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    exact (ring_widest_freq_le hN).1
  · filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    exact (ring_widest_freq_le hN).2.le

/-! ### Several modulated edges (§IV-A) -/

omit [NeZero N] in
/-- Every single-edge slope is below `2/N`: `a_lm = D_l D_m/N` with `D = √(k/2) δ ≤ √2`. -/
@[tmio T, powerlib_foundation] theorem ringSlope_le (l m : ℕ) : ringSlope N l m ≤ 2 / N := by
  have hD : ∀ k : ℕ, 0 ≤ √(ringMult N k / 2 : ℝ) * ringDelta (2 * π * k / N) ∧
      √(ringMult N k / 2 : ℝ) * ringDelta (2 * π * k / N) ≤ √2 := by
    intro k
    have hk : √(ringMult N k / 2 : ℝ) ≤ 1 := by
      rw [Real.sqrt_le_one]
      have : (ringMult N k : ℝ) ≤ 2 := by
        unfold ringMult; split_ifs <;> norm_num
      linarith
    have hδ := (ringDelta_le (2 * π * k / N)).1
    have hδ0 : 0 ≤ ringDelta (2 * π * k / N) := by rw [ringDelta_eq]; positivity
    exact ⟨by positivity, by nlinarith [Real.sqrt_nonneg (ringMult N k / 2 : ℝ)]⟩
  rw [ringSlope_eq_mul]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc _ ≤ √2 * √2 := mul_le_mul (hD l).2 (hD m).2 (hD m).1 (Real.sqrt_nonneg _)
    _ = 2 := h2

open scoped Matrix.Norms.L2Operator in
/-- **Upper bound for several edges.** The cluster slope of weighted edges is at most the sum of
the single-edge slopes: `ringEdgeSlope N w l m ≤ (Σ_e |w_e|) a_lm` (triangle inequality,
`cluster_edges_eq`, `norm_edge_term`). -/
@[tmio T, powerlib_foundation] theorem ringEdgeSlope_le (w : Fin N → ℝ) {l m : ℕ} (hl : 0 < l)
    (hlN : l < N) (hm : 0 < m) (hmN : m < N) :
    ringEdgeSlope N w l m ≤ (∑ e, |w e|) * ringSlope N l m := by
  have hden : 0 < 2 * √(√(2 - 2 * Real.cos (2 * π * l / N)) *
      √(2 - 2 * Real.cos (2 * π * m / N))) := by
    have := ring_x_pos hl hlN
    have := ring_x_pos hm hmN
    positivity
  rw [ringEdgeSlope, cluster_edges_eq, div_le_iff₀ hden]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => le_of_eq ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, ← norm_edge_term hl hlN hm hmN e,
    mul_assoc, div_mul_cancel₀ _ hden.ne']

/-- `ζ^{N/2} = −1` for even `N`. -/
@[tmio T, powerlib_foundation] private theorem root_pow_half (he : Even N) :
    exp (2 * π * I / N) ^ (N / 2) = -1 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [root_pow]
  have : (2 * π * ((N / 2 : ℕ) : ℝ) / N : ℝ) = π := by
    obtain ⟨r, hr⟩ := he
    rw [hr, show (r + r) / 2 = r by omega]
    rw [hr] at hN
    field_simp
    push_cast
    ring
  rw [this, Complex.exp_pi_mul_I]

open scoped Matrix.Norms.L2Operator in
/-- **Even `N`: the alternating cluster.** For even `N` the single cluster `l = m = N/2`
(`f_{N/2,q} = (−1)^q/√N`) gives every edge the same contribution `4/N`, so its slope is
`|Σ_e w_e|/N` whatever the placement of the edges (`M/N` for `M` unit edges). -/
@[tmio T, powerlib_foundation] theorem ringEdgeSlope_even (he : Even N) (w : Fin N → ℝ) :
    ringEdgeSlope N w (N / 2) (N / 2) = |∑ e, w e| / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hsN : ((√N : ℝ) : ℂ) ^ 2 = N := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hN.le]; push_cast; rfl
  have hk : ringMult N (N / 2) = 1 := by
    obtain ⟨r, hr⟩ := he; unfold ringMult; split_ifs <;> omega
  have hsub : N - N / 2 = N / 2 := by obtain ⟨r, hr⟩ := he; omega
  have hrow : ∀ i : Fin (ringMult N (N / 2)), ringCluster N (N / 2) i = ringMode N (N / 2) := by
    intro i
    change ringMode N (if (i : ℕ) = 0 then N / 2 else N - N / 2) = _
    split_ifs <;> simp [hsub]
  have hρ := root_pow_half he
  have hΔ : ∀ e : Fin N, (star (ringMode N (N / 2)) e - star (ringMode N (N / 2)) (e + 1)) ^ 2 =
      4 / N := by
    intro e
    rw [star_ringMode_sub, hρ]
    simp only [Pi.star_apply, Complex.star_def, ringMode, map_div₀, map_pow, Complex.conj_ofReal,
      pow_mul, hρ, map_neg, map_one]
    have h1 : ((-1 : ℂ) ^ (e : ℕ)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [mul_pow, div_pow, h1, hsN]
    norm_num
    ring
  set c : ℂ := ∑ e, (w e : ℂ) * (4 / N) with hc
  have hQ : (ringCluster N (N / 2)).map conj *
      Linear.complexify (ringIncidence N * diagonal w * (ringIncidence N)ᵀ) *
      (ringCluster N (N / 2))ᴴ = vecMulVec (fun _ => (1 : ℂ)) (fun _ => c) := by
    rw [cluster_edges_eq]
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, hrow, smul_eq_mul, one_mul,
      ← sq, hΔ, hc]
  have : Nonempty (Fin (ringMult N (N / 2))) := ⟨⟨0, by rw [hk]; norm_num⟩⟩
  have hx : 2 - 2 * Real.cos (2 * π * ((N / 2 : ℕ) : ℝ) / N) = 4 := by
    have : (2 * π * ((N / 2 : ℕ) : ℝ) / N : ℝ) = π := by
      obtain ⟨r, hr⟩ := he
      have hN' : ((r + r : ℕ) : ℝ) ≠ 0 := by rw [← hr]; exact hN.ne'
      rw [hr, show (r + r) / 2 = r by omega]
      field_simp
      push_cast
      ring
    rw [this, Real.cos_pi]; norm_num
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcn : ‖c‖ = 4 * |∑ e, w e| / N := by
    rw [hc, ← Finset.sum_mul, norm_mul, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_eq_abs, norm_div, Complex.norm_ofNat, Complex.norm_natCast]
    ring
  rw [ringEdgeSlope, hQ, ModeCluster.norm_vecMulVec, hx]
  simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hk,
    nsmul_eq_mul, Nat.cast_one, one_mul, Real.sqrt_one, h4, hcn]
  rw [Real.sqrt_sq (by positivity), show (2 : ℝ) * 2 = 4 by norm_num, h4]
  field_simp
  ring

open scoped Matrix.Norms.L2Operator in
/-- The L2 operator norm bounds every entry: `|A_ij| ≤ ‖A‖₂`. -/
@[tmio T, powerlib_foundation] theorem norm_apply_le_l2 {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq b] (A : Matrix a b ℂ) (i : a) (j : b) : ‖A i j‖ ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single j 1)
  rw [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ i).trans h)
  simp

open scoped Matrix.Norms.L2Operator in
/-- **Odd `N`: a placement-independent lower bound.** For odd `N ≥ 3` the cluster
`L = (N − 1)/2` (`f_L`, `f_{N−L} = f̄_L`) has the entry `Σ_e w_e |Δ_e f_L|² = (Σ_e w_e) Ω_L²/N`,
so `ringEdgeSlope N w L L ≥ |Σ_e w_e| Ω_L/(2N) = |Σ_e w_e| cos(π/(2N))/N` (`norm_apply_le_l2`,
`ring_widest_freq_odd`). -/
@[tmio T, powerlib_foundation] theorem ringEdgeSlope_odd_ge (hN : 3 ≤ N) (ho : Odd N)
    (w : Fin N → ℝ) :
    |∑ e, w e| * Real.cos (π / (2 * N)) / N ≤ ringEdgeSlope N w ((N - 1) / 2) ((N - 1) / 2) := by
  set L := (N - 1) / 2 with hLdef
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < L := by omega
  have hLN : L < N := by omega
  have hk : ringMult N L = 2 := by
    obtain ⟨r, hr⟩ := ho; unfold ringMult; split_ifs <;> omega
  set i0 : Fin (ringMult N L) := ⟨0, by rw [hk]; norm_num⟩
  set i1 : Fin (ringMult N L) := ⟨1, by rw [hk]; norm_num⟩
  have hr0 : ringCluster N L i0 = ringMode N L := by
    change ringMode N (if (0 : ℕ) = 0 then L else N - L) = _
    simp
  have hr1 : ringCluster N L i1 = star (ringMode N L) := by
    change ringMode N (if (1 : ℕ) = 0 then L else N - L) = _
    simp only [one_ne_zero, ↓reduceIte]
    exact ringMode_sub hLN.le
  set x := 2 - 2 * Real.cos (2 * π * L / N) with hx
  have hxpos : 0 < x := ring_x_pos hL hLN
  have hterm : ∀ e : Fin N, (star (ringCluster N L i0) e - star (ringCluster N L i0) (e + 1)) *
      (star (ringCluster N L i1) e - star (ringCluster N L i1) (e + 1)) = ((x / N : ℝ) : ℂ) := by
    intro e
    have h := norm_cluster_diff hLN.le i0 e
    rw [hr0, ← hx] at h
    rw [hr0, hr1, star_star]
    have hz : ringMode N L e - ringMode N L (e + 1) =
        conj (star (ringMode N L) e - star (ringMode N L) (e + 1)) := by simp
    rw [hz, Complex.mul_conj', ← h]
    push_cast
    rfl
  have hentry : ((ringCluster N L).map conj *
      Linear.complexify (ringIncidence N * diagonal w * (ringIncidence N)ᵀ) *
      (ringCluster N L)ᴴ) i0 i1 = ((∑ e, w e) * (x / N) : ℝ) := by
    rw [cluster_edges_eq, Matrix.sum_apply]
    simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hterm]
    push_cast
    rw [Finset.sum_mul]
  have hle := norm_apply_le_l2 ((ringCluster N L).map conj *
      Linear.complexify (ringIncidence N * diagonal w * (ringIncidence N)ᵀ) *
      (ringCluster N L)ᴴ) i0 i1
  rw [hentry, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < x / N)]
    at hle
  have hsx : √x = 2 * Real.cos (π / (2 * N)) := by
    have := ring_widest_freq_odd hN ho
    rw [← hLdef, ← hx] at this
    linarith
  have hden : 2 * √(√x * √x) = 2 * √x := by
    rw [Real.sqrt_mul_self (Real.sqrt_nonneg _)]
  rw [ringEdgeSlope, ← hx, hden, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hle
  have hxx : x = √x * √x := (Real.mul_self_sqrt hxpos.le).symm
  rw [hsx] at hxx ⊢
  rw [hxx]
  field_simp

omit [NeZero N] in
/-- Orthonormal rows: `V Vᴴ = I` and `V̄ V̄ᴴ = I`. -/
@[tmio T, powerlib_foundation] private theorem mul_conjTranspose_eq_one {k : ℕ}
    {V : Matrix (Fin k) (Fin N) ℂ}
    (hV : ∀ i j, star (V i) ⬝ᵥ V j = if i = j then 1 else 0) :
    V * Vᴴ = 1 ∧ V.map conj * (V.map conj)ᴴ = 1 := by
  constructor
  · ext i j
    have h := hV j i
    simp only [dotProduct, Pi.star_apply] at h
    simp only [mul_apply, conjTranspose_apply, one_apply]
    rw [show (if i = j then (1 : ℂ) else 0) = if j = i then 1 else 0 by simp [eq_comm], ← h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · ext i j
    have h := hV i j
    simpa [dotProduct, mul_apply, conjTranspose_apply, one_apply] using h

omit [NeZero N] in
open scoped Matrix.Norms.L2Operator in
/-- A matrix with `V Vᴴ = I` (orthonormal rows) has spectral norm at most `1`. -/
@[tmio T, powerlib_foundation] private theorem norm_le_one_of_mul {k : ℕ}
    {V : Matrix (Fin k) (Fin N) ℂ} (h1 : V * Vᴴ = 1) : ‖V‖ ≤ 1 := by
  have h2 := l2_opNorm_conjTranspose_mul_self Vᴴ
  rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, h1] at h2
  have h3 : ‖(1 : Matrix (Fin k) (Fin k) ℂ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun _ => by simp
  nlinarith [norm_nonneg V]

open scoped Matrix.Norms.L2Operator in
/-- **Odd `N`, all edges modulated.** For odd `N ≥ 3` and `P = L` (all `N` edges, unit weights)
every cluster slope is at most `cos(π/(2N))`, and the cluster `L = (N − 1)/2` attains it:
`V̄_l L V_mᴴ = Ω_m² V̄_l V_mᴴ = Ω_l² V̄_l V_mᴴ`, so `‖V̄_l L V_mᴴ‖₂ ≤ Ω_lΩ_m` and the slope is at
most `√(Ω_lΩ_m)/2 ≤ Ω_L/2 = cos(π/(2N)) < 1 = M/N` (`ringEdgeSlope_odd_ge`). -/
@[tmio T, powerlib_foundation] theorem ringEdgeSlope_full_odd (hN : 3 ≤ N) (ho : Odd N) :
    (∀ l m, 0 < l → l < N → 0 < m → m < N →
      ringEdgeSlope N (fun _ => 1) l m ≤ Real.cos (π / (2 * N))) ∧
    ringEdgeSlope N (fun _ => 1) ((N - 1) / 2) ((N - 1) / 2) = Real.cos (π / (2 * N)) ∧
    Real.cos (π / (2 * N)) < 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set E := Linear.complexify (ringIncidence N * diagonal (fun _ : Fin N => (1 : ℝ)) *
    (ringIncidence N)ᵀ) with hEdef
  have hEL : E = Linear.complexify (ringIncidence N * (ringIncidence N)ᵀ) := by
    rw [hEdef, diagonal_one, Matrix.mul_one]
  have hE : Eᵀ = E := by
    simp only [E, Linear.complexify, ← transpose_map, transpose_mul, transpose_transpose,
      diagonal_transpose, Matrix.mul_assoc]
  have hstar : ∀ v : Fin N → ℂ, E *ᵥ star v = star (E *ᵥ v) := fun v => by
    rw [hEL]; exact Modal.complexify_mulVec_star _ v
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hSL : Real.cos (π / (2 * N)) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (div_le_self Real.pi_pos.le (by linarith)) (by positivity : 0 < π / (2 * N))
    rwa [Real.cos_zero] at this
  have hδL : ringDelta (2 * π * ((N - 1) / 2 : ℕ) / N) ^ 2 = 2 * Real.cos (π / (2 * N)) := by
    rw [ringDelta_eq, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have := ring_widest_freq_odd hN ho
    linarith
  have hbound : ∀ l m, 0 < l → l < N → 0 < m → m < N →
      ringEdgeSlope N (fun _ => 1) l m ≤ Real.cos (π / (2 * N)) := by
    intro l m hl hlN hm hmN
    set Vl := ringCluster N l
    set Vm := ringCluster N m
    set xl := 2 - 2 * Real.cos (2 * π * l / N) with hxl
    set xm := 2 - 2 * Real.cos (2 * π * m / N) with hxm
    have hxl0 := ring_x_pos hl hlN
    have hxm0 := ring_x_pos hm hmN
    have hsl := ringCluster_spec hl hlN
    have hsm := ringCluster_spec hm hmN
    have hsym : ∀ a b, E a b = E b a := fun a b => by rw [← transpose_apply E b a, hE]
    have hEV : E * Vmᴴ = (xm : ℂ) • Vmᴴ := by
      ext p j
      have h := congrFun (hstar (Vm j)) p
      rw [hEL, hsm.2 j, star_smul, ← hEL] at h
      calc (E * Vmᴴ) p j = (E *ᵥ star (Vm j)) p := by
            simp only [mul_apply, mulVec, dotProduct, conjTranspose_apply, Pi.star_apply]
        _ = _ := by
            rw [h]
            simp only [Pi.smul_apply, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul,
              Complex.star_def, Complex.conj_ofReal, Pi.star_apply]
            rfl
    have hVE : Vl.map conj * E = (xl : ℂ) • Vl.map conj := by
      ext i q
      have h := congrFun (hstar (Vl i)) q
      rw [hEL, hsl.2 i, star_smul, ← hEL] at h
      calc (Vl.map conj * E) i q = (E *ᵥ star (Vl i)) q := by
            simp only [mul_apply, map_apply, mulVec, dotProduct, Pi.star_apply, Complex.star_def]
            exact Finset.sum_congr rfl fun p _ => by rw [mul_comm, hsym]
        _ = _ := by
            rw [h]
            simp only [Pi.smul_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
              Complex.star_def, Complex.conj_ofReal, Pi.star_apply]
            rfl
    have hVl1 : ‖Vl.map conj‖ ≤ 1 := norm_le_one_of_mul (mul_conjTranspose_eq_one hsl.1).2
    have hVm1 : ‖Vmᴴ‖ ≤ 1 := by
      rw [l2_opNorm_conjTranspose]
      exact norm_le_one_of_mul (mul_conjTranspose_eq_one hsm.1).1
    have hW : ‖Vl.map conj * Vmᴴ‖ ≤ 1 :=
      (l2_opNorm_mul _ _).trans (by nlinarith [norm_nonneg (Vl.map conj), norm_nonneg Vmᴴ])
    have hQm : ‖Vl.map conj * E * Vmᴴ‖ ≤ xm := by
      rw [Matrix.mul_assoc, hEV, Matrix.mul_smul, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hxm0]
      nlinarith
    have hQl : ‖Vl.map conj * E * Vmᴴ‖ ≤ xl := by
      rw [hVE, Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hxl0]
      nlinarith
    have hQ : ‖Vl.map conj * E * Vmᴴ‖ ≤ √xl * √xm := by
      rw [← Real.sqrt_mul hxl0.le]
      apply Real.le_sqrt_of_sq_le
      nlinarith [norm_nonneg (Vl.map conj * E * Vmᴴ)]
    have hden : 0 < 2 * √(√xl * √xm) := by positivity
    have hk : ∀ k, 0 < k → k < N → ringMult N k = 2 := fun k _ _ => by
      obtain ⟨r, hr⟩ := ho; unfold ringMult; split_ifs <;> omega
    have hD : ∀ k, 0 < k → k < N → √(√(2 - 2 * Real.cos (2 * π * k / N))) ≤
        ringDelta (2 * π * ((N - 1) / 2 : ℕ) / N) := by
      intro k hk0 hkN
      have h := ringD_le hN hkN
      rw [hk k hk0 hkN, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.sqrt_one, one_mul,
        ringDelta_eq (2 * π * (k : ℝ) / N)] at h
      exact h
    show ‖Vl.map conj * E * Vmᴴ‖ / (2 * √(√xl * √xm)) ≤ _
    rw [div_le_iff₀ hden]
    have hsq : √xl * √xm = √(√xl * √xm) * √(√xl * √xm) :=
      (Real.mul_self_sqrt (by positivity)).symm
    have hprod : √(√xl * √xm) = √(√xl) * √(√xm) := Real.sqrt_mul (Real.sqrt_nonneg _) _
    have h1 := hD l hl hlN
    have h2 := hD m hm hmN
    have hpos1 : 0 ≤ √(√xl) := Real.sqrt_nonneg _
    have hpos2 : 0 ≤ √(√xm) := Real.sqrt_nonneg _
    calc ‖Vl.map conj * E * Vmᴴ‖ ≤ √(√xl * √xm) * √(√xl * √xm) := hsq ▸ hQ
      _ ≤ (ringDelta (2 * π * ((N - 1) / 2 : ℕ) / N) ^ 2 / 2) * (2 * √(√xl * √xm)) := by
        rw [hprod]
        nlinarith [mul_le_mul h1 h2 hpos2 ((hpos1).trans h1), mul_nonneg hpos1 hpos2]
      _ = Real.cos (π / (2 * N)) * (2 * √(√xl * √xm)) := by rw [hδL]; ring
  refine ⟨hbound, le_antisymm (hbound _ _ (by omega) (by omega) (by omega) (by omega)) ?_, hSL⟩
  have h := ringEdgeSlope_odd_ge hN ho (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rwa [abs_of_pos hN0, mul_div_cancel_left₀ _ hN0.ne'] at h

/-- **Counterexample to "between `M/N` and `2M/N`" for odd `N`.** The triangle `N = 3` with all
`M = 3` edges modulated: every cluster slope is at most `√3/2`, attained by the cluster `1`, and
`√3/2 < 1 = M/N` (`ringEdgeSlope_full_odd`, `cos(π/6) = √3/2`). -/
@[tmio T, powerlib_foundation] theorem ring_edges_counterexample :
    (∀ l m, 0 < l → l < 3 → 0 < m → m < 3 → ringEdgeSlope 3 (fun _ => 1) l m ≤ √3 / 2) ∧
      ringEdgeSlope 3 (fun _ => 1) 1 1 = √3 / 2 ∧ √3 / 2 < (3 : ℝ) / 3 := by
  have h6 : π / (2 * ((3 : ℕ) : ℝ)) = π / 6 := by push_cast; ring
  obtain ⟨h1, h2, h3⟩ := ringEdgeSlope_full_odd (N := 3) le_rfl ⟨1, rfl⟩
  rw [h6, Real.cos_pi_div_six] at h1 h2 h3
  exact ⟨h1, h2, by rw [div_self (by norm_num)]; exact h3⟩

/-- **`M` modulated edges (§IV-A), corrected.** For `N ≥ 3` and any set `S` of `M` modulated edges
with unit weights: every cluster slope is at most `2M/N`; for even `N` the alternating cluster
`N/2` has slope exactly `M/N`; for odd `N` the cluster `(N − 1)/2` has slope at least
`(M/N) cos(π/(2N))`, a bound attained for `M = N` (`ringEdgeSlope_full_odd`), where it is below
`M/N` (`ring_edges_counterexample`). -/
@[tmio T, powerlib_foundation] theorem ring_edges_slope (hN : 3 ≤ N) (S : Finset (Fin N)) :
    (∀ l m, 0 < l → l < N → 0 < m → m < N →
      ringEdgeSlope N (fun e => if e ∈ S then 1 else 0) l m ≤ 2 * S.card / N) ∧
    (Even N → ringEdgeSlope N (fun e => if e ∈ S then 1 else 0) (N / 2) (N / 2) = S.card / N) ∧
    (Odd N → S.card * Real.cos (π / (2 * N)) / N ≤
      ringEdgeSlope N (fun e => if e ∈ S then 1 else 0) ((N - 1) / 2) ((N - 1) / 2)) := by
  have hsum : ∑ e : Fin N, (if e ∈ S then (1 : ℝ) else 0) = S.card := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have habs : ∑ e : Fin N, |(if e ∈ S then (1 : ℝ) else 0)| = S.card := by
    rw [← hsum]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  refine ⟨fun l m hl hlN hm hmN => ?_, fun he => ?_, fun ho => ?_⟩
  · refine (ringEdgeSlope_le _ hl hlN hm hmN).trans ?_
    rw [habs]
    calc (S.card : ℝ) * ringSlope N l m ≤ S.card * (2 / N) :=
          mul_le_mul_of_nonneg_left (ringSlope_le l m) (Nat.cast_nonneg _)
      _ = 2 * S.card / N := by ring
  · rw [ringEdgeSlope_even he, hsum, abs_of_nonneg (Nat.cast_nonneg _)]
  · have h := ringEdgeSlope_odd_ge hN ho (fun e => if e ∈ S then 1 else 0)
    rwa [hsum, abs_of_nonneg (Nat.cast_nonneg _)] at h

end Ring

/-! ## The torus (paper §IV-B, §IV-C) -/

section Torus

variable {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)]

/-- Node shift along direction `i` of the torus `ℤ_{N₁} × ⋯ × ℤ_{N_d}`: `q ↦ q + e_i`. -/
def torusShift (i : Fin d) (q : ∀ j, Fin (N j)) : ∀ j, Fin (N j) :=
  Function.update q i (q i + 1)

/-- The inverse shift `q ↦ q − e_i`. -/
def torusUnshift (i : Fin d) (q : ∀ j, Fin (N j)) : ∀ j, Fin (N j) :=
  Function.update q i (q i - 1)

/-- The torus incidence matrix: edge `(i, q)` goes from node `q` to node `q + e_i`. -/
def torusIncidence : Matrix (∀ j, Fin (N j)) (Fin d × ∀ j, Fin (N j)) ℝ :=
  Network.signedIncidence (fun e => e.2) (fun e => torusShift N e.1 e.2)

/-- The torus mode `f_m(q) = ∏_i f_{m_i}(q_i)`, the tensor product of the ring modes. -/
def torusMode (m : Fin d → ℕ) (q : ∀ j, Fin (N j)) : ℂ :=
  ∏ i, ringMode (N i) (m i) (q i)

/-- The sign flips of a torus mode: `m_i ↦ N_i − m_i` where `s_i` holds. -/
def torusFlip (m : Fin d → ℕ) (s : Fin d → Bool) : Fin d → ℕ :=
  fun i => if s i then N i - m i else m i

/-- The basis of the `2^d` flips of `m`: rows `f_{flip_s m}`, `s ∈ {0, 1}^d`. -/
def torusCluster (m : Fin d → ℕ) : Matrix (Fin d → Bool) (∀ j, Fin (N j)) ℂ :=
  of fun s => torusMode N (torusFlip N m s)

variable {N}

omit [∀ i, NeZero (N i)] in
/-- Rows of `torusCluster`. -/
@[tmio T, powerlib_foundation] private theorem torusCluster_apply (m : Fin d → ℕ)
    (s : Fin d → Bool) : torusCluster N m s = torusMode N (torusFlip N m s) := rfl

/-- `(q − e_i) + e_i = q`. -/
@[tmio T, powerlib_foundation] private theorem torusShift_unshift (i : Fin d)
    (q : ∀ j, Fin (N j)) : torusShift N i (torusUnshift N i q) = q := by
  simp [torusShift, torusUnshift]

/-- `(q + e_i) − e_i = q`. -/
@[tmio T, powerlib_foundation] private theorem torusUnshift_shift (i : Fin d)
    (q : ∀ j, Fin (N j)) : torusUnshift N i (torusShift N i q) = q := by
  simp [torusShift, torusUnshift]

/-- Shift along direction `i`: `f_m(q + e_i) = e^{j 2π m_i/N_i} f_m(q)` (`ringMode_succ`). -/
@[tmio T, powerlib_foundation] theorem torusMode_shift (m : Fin d → ℕ) (i : Fin d)
    (q : ∀ j, Fin (N j)) :
    torusMode N m (torusShift N i q) = exp (2 * π * I / N i) ^ m i * torusMode N m q := by
  unfold torusMode torusShift
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, ringMode_succ,
    mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The torus edge Laplacian `P = B diag(w) Bᵀ` is a sum over the directions of ring edge
Laplacians (the Kronecker sum `Σ_i I ⊗ ⋯ ⊗ L_i ⊗ ⋯ ⊗ I` for unit weights):
`(P x)_q = Σ_i [w_{i,q} (x_q − x_{q+e_i}) − w_{i,q−e_i} (x_{q−e_i} − x_q)]`. -/
@[tmio T, powerlib_foundation] theorem torus_mulVec (w : Fin d × (∀ j, Fin (N j)) → ℝ)
    (x : (∀ j, Fin (N j)) → ℂ) (q : ∀ j, Fin (N j)) :
    (Linear.complexify (torusIncidence N * diagonal w * (torusIncidence N)ᵀ) *ᵥ x) q =
      ∑ i, (w (i, q) * (x q - x (torusShift N i q)) -
        w (i, torusUnshift N i q) * (x (torusUnshift N i q) - x q)) := by
  have h := NetworkOscillator.edge_bilinear (fun e : Fin d × (∀ j, Fin (N j)) => e.2)
    (fun e => torusShift N e.1 e.2) w (Pi.single q 1) x
  rw [single_dotProduct, one_mul] at h
  rw [torusIncidence, h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  set s : (∀ j, Fin (N j)) → ℂ := Pi.single q 1 with hs
  have hsplit : ∀ p, (w (i, p) : ℂ) * (s p - s (torusShift N i p)) *
      (x p - x (torusShift N i p)) = (w (i, p) : ℂ) * s p * (x p - x (torusShift N i p)) -
        (w (i, p) : ℂ) * s (torusShift N i p) * (x p - x (torusShift N i p)) :=
    fun p => by ring
  rw [Finset.sum_congr rfl fun p _ => hsplit p, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single q (fun b _ hb => by simp [hs, hb]) (by simp)]
    simp [hs]
  · rw [Finset.sum_eq_single (torusUnshift N i q) (fun b _ hb => ?_) (by simp)]
    · simp [hs, torusShift_unshift]
    · have : torusShift N i b ≠ q := fun h => hb (by rw [← h, torusUnshift_shift])
      simp [hs, this]

/-- The torus Laplacian `L = B Bᵀ` has the eigenvectors `f_m` with the eigenvalues
`μ_m = Σ_i (2 − 2cos(2π m_i/N_i))`, sums of ring eigenvalues. -/
@[tmio T, powerlib_foundation] theorem torus_eig (m : Fin d → ℕ) :
    Linear.complexify (torusIncidence N * (torusIncidence N)ᵀ) *ᵥ torusMode N m =
      ((∑ i, (2 - 2 * Real.cos (2 * π * m i / N i)) : ℝ) : ℂ) • torusMode N m := by
  funext q
  have h1 := torus_mulVec (fun _ => 1) (torusMode N m) q
  rw [show diagonal (fun _ : Fin d × (∀ j, Fin (N j)) => (1 : ℝ)) = 1 from diagonal_one,
    Matrix.mul_one] at h1
  rw [h1, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu := torusMode_shift m i (torusUnshift N i q)
  rw [torusShift_unshift] at hu
  have hp : torusMode N m (torusUnshift N i q) =
      conj (exp (2 * π * I / N i) ^ m i) * torusMode N m q := by
    rw [hu, ← mul_assoc, conj_mul_root_pow, one_mul]
  rw [torusMode_shift, hp]
  have h2 := add_conj_root_pow (N := N i) (m i)
  push_cast at h2 ⊢
  linear_combination (-torusMode N m q) * h2

/-- The torus modes `f_m`, `m_i < N_i`, are orthonormal (products of `ringMode_orthonormal`). -/
@[tmio T, powerlib_foundation] theorem torusMode_orthonormal {l m : Fin d → ℕ}
    (hl : ∀ i, l i < N i) (hm : ∀ i, m i < N i) :
    star (torusMode N l) ⬝ᵥ torusMode N m = if l = m then 1 else 0 := by
  have h : star (torusMode N l) ⬝ᵥ torusMode N m =
      ∏ i, star (ringMode (N i) (l i)) ⬝ᵥ ringMode (N i) (m i) := by
    simp only [dotProduct, Fintype.prod_sum, Pi.star_apply, torusMode, star_prod,
      ← Finset.prod_mul_distrib]
  rw [h, Finset.prod_congr rfl fun i _ => ringMode_orthonormal (hl i) (hm i), Fintype.prod_boole]
  by_cases h' : l = m
  · simp [h']
  · have h'' : ¬∀ i, l i = m i := fun h => h' (funext h)
    simp [h', h'']

/-- The `2^d` flips of a generic mode (`0 < m_i < N_i`, `2m_i ≠ N_i`) are orthonormal
eigenvectors of the torus Laplacian with the same eigenvalue `μ_m`: the eigenvalue has
multiplicity at least `2^d` (§IV-C). -/
@[tmio T, powerlib_foundation] theorem torus_flip {m : Fin d → ℕ}
    (hm : ∀ i, 0 < m i ∧ m i < N i ∧ 2 * m i ≠ N i) :
    (∀ s t, star (torusCluster N m s) ⬝ᵥ torusCluster N m t = if s = t then 1 else 0) ∧
      (∀ s, Linear.complexify (torusIncidence N * (torusIncidence N)ᵀ) *ᵥ torusCluster N m s =
        ((∑ i, (2 - 2 * Real.cos (2 * π * m i / N i)) : ℝ) : ℂ) • torusCluster N m s) ∧
      Fintype.card (Fin d → Bool) = 2 ^ d := by
  have hlt : ∀ s i, torusFlip N m s i < N i := fun s i => by
    have := hm i
    show (if s i then N i - m i else m i) < N i
    cases s i <;> simp <;> omega
  have hinj : ∀ s t, torusFlip N m s = torusFlip N m t ↔ s = t := by
    refine fun s t => ⟨fun h => funext fun i => ?_, fun h => h ▸ rfl⟩
    have h1 : (if s i then N i - m i else m i) = (if t i then N i - m i else m i) :=
      congrFun h i
    have := hm i
    cases hs : s i <;> cases ht : t i <;> simp [hs, ht] at h1 ⊢ <;> omega
  refine ⟨fun s t => ?_, fun s => ?_, by simp⟩
  · rw [torusCluster_apply, torusCluster_apply, torusMode_orthonormal (hlt s) (hlt t)]
    exact if_congr (hinj s t) rfl rfl
  · rw [torusCluster_apply, torus_eig]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    show 2 - 2 * Real.cos (2 * π * ((if s i then N i - m i else m i : ℕ) : ℝ) / N i) = _
    cases s i
    · rfl
    · show 2 - 2 * Real.cos (2 * π * ((N i - m i : ℕ) : ℝ) / N i) = _
      rw [cos_sub_eq (hm i).2.1.le]

/-- Equal sizes along a permutation `σ` (`N_{σ i} = N_i`) permute modes within an eigenspace:
`f_{m ∘ σ}` has the eigenvalue `μ_m`. For `N_1 = ⋯ = N_d` and generic `m` this gives
multiplicities beyond `2^d`. -/
@[tmio T, powerlib_foundation] theorem torus_perm_eig (σ : Equiv.Perm (Fin d))
    (hσ : ∀ i, N (σ i) = N i) (m : Fin d → ℕ) :
    Linear.complexify (torusIncidence N * (torusIncidence N)ᵀ) *ᵥ torusMode N (m ∘ σ) =
      ((∑ i, (2 - 2 * Real.cos (2 * π * m i / N i)) : ℝ) : ℂ) • torusMode N (m ∘ σ) := by
  rw [torus_eig]
  congr 2
  rw [← Equiv.sum_comp σ (fun i => 2 - 2 * Real.cos (2 * π * m i / N i))]
  exact Finset.sum_congr rfl fun i _ => by rw [Function.comp_apply, hσ]

/-- The difference of `f̄_m` across the edge `(i, q)`: `(1 − e^{−j 2π m_i/N_i}) f̄_m(q)`. -/
@[tmio T, powerlib_foundation] private theorem star_torusMode_sub (m : Fin d → ℕ) (i : Fin d)
    (q : ∀ j, Fin (N j)) :
    star (torusMode N m) q - star (torusMode N m) (torusShift N i q) =
      (1 - conj (exp (2 * π * I / N i) ^ m i)) * star (torusMode N m) q := by
  simp only [Pi.star_apply, Complex.star_def, torusMode_shift, map_mul]
  ring

omit [∀ i, NeZero (N i)] in
/-- `|f_m(q)| = ∏_i 1/√N_i`. -/
@[tmio T, powerlib_foundation] private theorem norm_star_torusMode (m : Fin d → ℕ)
    (q : ∀ j, Fin (N j)) : ‖star (torusMode N m) q‖ = ∏ i, 1 / √(N i : ℝ) := by
  rw [Pi.star_apply, norm_star, torusMode, norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := norm_star_ringMode (N := N i) (m i) (q i)
  rwa [Pi.star_apply, norm_star] at h

omit [∀ i, NeZero (N i)] in
/-- `(∏_i 1/√N_i)² = 1/∏_i N_i`. -/
@[tmio T, powerlib_foundation] private theorem prod_inv_sqrt_mul_self :
    (∏ i, 1 / √(N i : ℝ)) * ∏ i, 1 / √(N i : ℝ) = 1 / ∏ i, (N i : ℝ) := by
  rw [← Finset.prod_mul_distrib]
  simp_rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [Finset.prod_div_distrib, Finset.prod_const_one]

/-- Network factor of one modulated torus edge `e₀ = (i₀, q₀)`:
`|f_lᴴ E f̄_m| = |1 − e^{j 2π l_{i₀}/N_{i₀}}| |1 − e^{j 2π m_{i₀}/N_{i₀}}|/(N_1 ⋯ N_d)`. -/
@[tmio T, powerlib_foundation] theorem torus_network_factor (l m : Fin d → ℕ)
    (e₀ : Fin d × ∀ j, Fin (N j)) :
    ‖star (torusMode N l) ⬝ᵥ (Linear.complexify (torusIncidence N *
        diagonal (Pi.single e₀ (1 : ℝ)) * (torusIncidence N)ᵀ) *ᵥ star (torusMode N m))‖ =
      ‖1 - exp (2 * π * I / N e₀.1) ^ l e₀.1‖ * ‖1 - exp (2 * π * I / N e₀.1) ^ m e₀.1‖ /
        ∏ i, (N i : ℝ) := by
  have hc : ∀ z : ℂ, ‖1 - conj z‖ = ‖1 - z‖ := fun z => by
    rw [← Complex.norm_conj, map_sub, map_one, Complex.conj_conj]
  rw [torusIncidence, NetworkOscillator.edge_bilinear, Finset.sum_eq_single e₀
    (fun b _ hb => by simp [hb]) (by simp)]
  simp only [Pi.single_eq_same, Complex.ofReal_one, one_mul]
  rw [star_torusMode_sub, star_torusMode_sub, norm_mul, norm_mul, norm_mul, norm_star_torusMode,
    norm_star_torusMode, hc, hc, mul_mul_mul_comm, prod_inv_sqrt_mul_self, mul_one_div]

/-- Paper (48), the precise inequalities: the network factor of one modulated torus edge is at
most `4/(N_1 ⋯ N_d)` for all modes, and at least `2/(N_1 ⋯ N_d)` for the modes with
`l_{i₀} = m_{i₀} = ⌊N_{i₀}/2⌋` (`N_{i₀} ≥ 2`); for `N_i = N` both are `∝ 1/N^d`. -/
@[tmio T, powerlib_foundation] theorem torus_network_factor_bounds
    (e₀ : Fin d × ∀ j, Fin (N j)) :
    (∀ l m : Fin d → ℕ, ‖star (torusMode N l) ⬝ᵥ (Linear.complexify (torusIncidence N *
        diagonal (Pi.single e₀ (1 : ℝ)) * (torusIncidence N)ᵀ) *ᵥ star (torusMode N m))‖ ≤
        4 / ∏ i, (N i : ℝ)) ∧
      (2 ≤ N e₀.1 → ∀ l m : Fin d → ℕ, l e₀.1 = N e₀.1 / 2 → m e₀.1 = N e₀.1 / 2 →
        2 / ∏ i, (N i : ℝ) ≤ ‖star (torusMode N l) ⬝ᵥ (Linear.complexify (torusIncidence N *
          diagonal (Pi.single e₀ (1 : ℝ)) * (torusIncidence N)ᵀ) *ᵥ star (torusMode N m))‖) := by
  have hP : 0 < ∏ i, (N i : ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N i))
  refine ⟨fun l m => ?_, fun h2 l m hl hm => ?_⟩
  · have h2 : ∀ k : ℕ, ‖1 - exp (2 * π * I / N e₀.1) ^ k‖ ≤ 2 := fun k => by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_root_pow]
      norm_num
    rw [torus_network_factor]
    exact div_le_div_of_nonneg_right ((mul_le_mul (h2 _) (h2 _) (norm_nonneg _)
      zero_le_two).trans (by norm_num)) hP.le
  · rw [torus_network_factor, hl, hm, norm_one_sub_root_pow,
      Real.mul_self_sqrt (by nlinarith [Real.cos_le_one (2 * π * ((N e₀.1 / 2 : ℕ) : ℝ) /
        (N e₀.1 : ℝ))])]
    apply div_le_div_of_nonneg_right _ hP.le
    have hK : (0 : ℝ) < N e₀.1 := by exact_mod_cast (show 0 < N e₀.1 by omega)
    have hcos : Real.cos (2 * π * ((N e₀.1 / 2 : ℕ) : ℝ) / (N e₀.1 : ℝ)) ≤ 0 := by
      apply Real.cos_nonpos_of_pi_div_two_le_of_le
      · rw [le_div_iff₀ hK]
        have : (N e₀.1 : ℝ) ≤ ((N e₀.1 / 2 : ℕ) : ℝ) * 4 := by exact_mod_cast (by omega)
        nlinarith [Real.pi_pos]
      · rw [div_le_iff₀ hK]
        have : ((N e₀.1 / 2 : ℕ) : ℝ) * 2 ≤ N e₀.1 := by exact_mod_cast (by omega)
        nlinarith [Real.pi_pos]
    linarith

open scoped Matrix.Norms.L2Operator in
/-- The cluster matrix of one modulated torus edge `e₀ = (i₀, q₀)` for any families of flips of
`l`, `m` (`l_i, m_i ≤ N_i`), rows `f_{flip_{s_l(a)} l}` (`a ∈ ι`) and `f_{flip_{s_m(b)} m}`
(`b ∈ κ`): it is rank one with
`‖V_lᴴ E V̄_m‖₂ = √|ι| √|κ| |1 − e^{j 2π l_{i₀}/N_{i₀}}| |1 − e^{j 2π m_{i₀}/N_{i₀}}|/(N_1 ⋯ N_d)`,
since every flip has the same single-mode network factor (`torus_network_factor`). -/
@[tmio T, powerlib_foundation] theorem torus_flips_norm {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] {l m : Fin d → ℕ} (hl : ∀ i, l i ≤ N i)
    (hm : ∀ i, m i ≤ N i)
    (sl : ι → Fin d → Bool) (sm : κ → Fin d → Bool) (e₀ : Fin d × ∀ j, Fin (N j)) :
    ‖((torusCluster N l).submatrix sl id).map conj * Linear.complexify (torusIncidence N *
        diagonal (Pi.single e₀ (1 : ℝ)) * (torusIncidence N)ᵀ) *
          ((torusCluster N m).submatrix sm id)ᴴ‖ =
      √(Fintype.card ι : ℝ) * √(Fintype.card κ : ℝ) * (‖1 - exp (2 * π * I / N e₀.1) ^ l e₀.1‖ *
        ‖1 - exp (2 * π * I / N e₀.1) ^ m e₀.1‖ / ∏ i, (N i : ℝ)) := by
  have hc : ∀ z : ℂ, ‖1 - conj z‖ = ‖1 - z‖ := fun z => by
    rw [← Complex.norm_conj, map_sub, map_one, Complex.conj_conj]
  set q₀ := e₀.2
  set i₀ := e₀.1
  have hmat : ((torusCluster N l).submatrix sl id).map conj * Linear.complexify
      (torusIncidence N * diagonal (Pi.single e₀ (1 : ℝ)) * (torusIncidence N)ᵀ) *
        ((torusCluster N m).submatrix sm id)ᴴ = vecMulVec
      (fun a => star (torusCluster N l (sl a)) q₀ -
        star (torusCluster N l (sl a)) (torusShift N i₀ q₀))
      (fun b => star (torusCluster N m (sm b)) q₀ -
        star (torusCluster N m (sm b)) (torusShift N i₀ q₀)) := by
    ext a b
    rw [ModeCluster.cluster_entry, torusIncidence, NetworkOscillator.edge_bilinear,
      Finset.sum_eq_single e₀ (fun b _ hb => by simp [hb]) (by simp)]
    simp [vecMulVec_apply, q₀, i₀]
  have hrow : ∀ k : Fin d → ℕ, (∀ i, k i ≤ N i) → ∀ s,
      ‖star (torusCluster N k s) q₀ - star (torusCluster N k s) (torusShift N i₀ q₀)‖ =
        ‖1 - exp (2 * π * I / N i₀) ^ k i₀‖ * ∏ i, 1 / √(N i : ℝ) := by
    intro k hk s
    rw [torusCluster_apply, star_torusMode_sub, norm_mul, norm_star_torusMode, hc]
    congr 1
    show ‖1 - exp (2 * π * I / N i₀) ^ (if s i₀ then N i₀ - k i₀ else k i₀)‖ = _
    cases s i₀
    · rfl
    · show ‖1 - exp (2 * π * I / N i₀) ^ (N i₀ - k i₀)‖ = _
      rw [norm_one_sub_root_pow, norm_one_sub_root_pow, cos_sub_eq (hk i₀)]
  rw [hmat, ModeCluster.norm_vecMulVec]
  simp only [hrow l hl, hrow m hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  set c := ∏ i, 1 / √(N i : ℝ)
  have hcc : c * c = 1 / ∏ i, (N i : ℝ) := prod_inv_sqrt_mul_self
  calc √(Fintype.card ι : ℝ) * (‖1 - exp (2 * π * I / N i₀) ^ l i₀‖ * c) *
        (√(Fintype.card κ : ℝ) * (‖1 - exp (2 * π * I / N i₀) ^ m i₀‖ * c))
      = √(Fintype.card ι : ℝ) * √(Fintype.card κ : ℝ) *
          (‖1 - exp (2 * π * I / N i₀) ^ l i₀‖ * ‖1 - exp (2 * π * I / N i₀) ^ m i₀‖) *
          (c * c) := by ring
    _ = _ := by rw [hcc]; ring

open scoped Matrix.Norms.L2Operator in
/-- Multiplicity widens the torus tongue: for one modulated edge `e₀ = (i₀, q₀)` the cluster
matrix of the flip bases `torusCluster` of `l`, `m` (`l_i, m_i ≤ N_i`) is rank one with
`‖V_lᴴ E V̄_m‖₂ = 2^d |1 − e^{j 2π l_{i₀}/N_{i₀}}| |1 − e^{j 2π m_{i₀}/N_{i₀}}|/(N_1 ⋯ N_d)`,
`2^d` times the single-mode network factor (`torus_network_factor`, `torus_flips_norm`). -/
@[tmio T, powerlib_foundation] theorem torus_cluster_norm {l m : Fin d → ℕ}
    (hl : ∀ i, l i ≤ N i) (hm : ∀ i, m i ≤ N i) (e₀ : Fin d × ∀ j, Fin (N j)) :
    ‖(torusCluster N l).map conj * Linear.complexify (torusIncidence N *
        diagonal (Pi.single e₀ (1 : ℝ)) * (torusIncidence N)ᵀ) * (torusCluster N m)ᴴ‖ =
      2 ^ d * (‖1 - exp (2 * π * I / N e₀.1) ^ l e₀.1‖ *
        ‖1 - exp (2 * π * I / N e₀.1) ^ m e₀.1‖ / ∏ i, (N i : ℝ)) := by
  have h := torus_flips_norm hl hm id id e₀
  rw [submatrix_id_id, submatrix_id_id] at h
  have hcard : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  rw [h, hcard, Real.mul_self_sqrt (by positivity)]
  push_cast
  ring

/-- **Completeness of the torus modes.** The `N_1 ⋯ N_d` modes `f_m`, `m_i < N_i`, are an
orthonormal basis: every `x` is `Σ_m (f_mᴴ x) f_m` (`torusMode_orthonormal`; a square matrix with
orthonormal columns is unitary). -/
@[tmio T, powerlib_foundation] theorem torusMode_expand (x : (∀ j, Fin (N j)) → ℂ) :
    x = ∑ m : (∀ j, Fin (N j)), (star (torusMode N fun i => (m i : ℕ)) ⬝ᵥ x) •
      torusMode N fun i => (m i : ℕ) := by
  set F : Matrix (∀ j, Fin (N j)) (∀ j, Fin (N j)) ℂ :=
    of fun q m => torusMode N (fun i => (m i : ℕ)) q with hF
  have hFF : Fᴴ * F = 1 := by
    ext m m'
    have h := torusMode_orthonormal (N := N) (l := fun i => (m i : ℕ)) (m := fun i => (m' i : ℕ))
      (fun i => (m i).2) (fun i => (m' i).2)
    have hiff : (fun i => (m i : ℕ)) = (fun i => (m' i : ℕ)) ↔ m = m' :=
      ⟨fun h => funext fun i => Fin.ext (congrFun h i), fun h => h ▸ rfl⟩
    rw [if_congr hiff rfl rfl] at h
    rw [Matrix.one_apply, ← h]
    simp [hF, Matrix.mul_apply, dotProduct, conjTranspose_apply]
  have hFF' : F * Fᴴ = 1 := mul_eq_one_comm.1 hFF
  calc x = F *ᵥ (Fᴴ *ᵥ x) := by rw [mulVec_mulVec, hFF', one_mulVec]
    _ = _ := by
      funext q
      simp only [mulVec, dotProduct, hF, of_apply, conjTranspose_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.star_apply]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- `f_mᴴ (L x) = μ_m f_mᴴ x`: the torus Laplacian is real symmetric (`torus_eig`). -/
@[tmio T, powerlib_foundation] private theorem star_torusMode_dotProduct_eig (m : Fin d → ℕ)
    (x : (∀ j, Fin (N j)) → ℂ) :
    star (torusMode N m) ⬝ᵥ (Linear.complexify (torusIncidence N * (torusIncidence N)ᵀ) *ᵥ x) =
      ((∑ i, (2 - 2 * Real.cos (2 * π * m i / N i)) : ℝ) : ℂ) * (star (torusMode N m) ⬝ᵥ x) := by
  set L := Linear.complexify (torusIncidence N * (torusIncidence N)ᵀ) with hL
  have hLh : Lᴴ = L := by
    ext i j
    simp [hL, Linear.complexify, conjTranspose_apply, Matrix.mul_apply, mul_comm]
  rw [dotProduct_mulVec, ← hLh, ← star_mulVec, torus_eig, star_smul, smul_dotProduct,
    smul_eq_mul, Complex.star_def, Complex.conj_ofReal]

omit [∀ i, NeZero (N i)] in
/-- `μ_l = μ_m` iff the cosine sums agree. -/
@[tmio T, powerlib_foundation] private theorem torus_eig_eq_iff (l m : Fin d → ℕ) :
    ∑ i, (2 - 2 * Real.cos (2 * π * l i / N i)) = ∑ i, (2 - 2 * Real.cos (2 * π * m i / N i)) ↔
      ∑ i, Real.cos (2 * π * l i / N i) = ∑ i, Real.cos (2 * π * m i / N i) := by
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  constructor <;> intro h <;> linarith

/-- **The eigenspace of a torus mode, for any complete family of distinct flips.** For
`0 < m_i < N_i` and a family `s : κ → {0,1}^d` whose flips `flip_{s(k)} m` are pairwise distinct
and include every flip of `m`, the eigenspace of the torus Laplacian for `μ_m` is the span of the
rows `f_{flip_{s(k)} m}` (every eigenvector equals its orthogonal projection
`Σ_k (f_kᴴ x) f_k` onto them) iff every `m'` with `m'_i < N_i` and
`Σ_i cos(2πm'_i/N_i) = Σ_i cos(2πm_i/N_i)` is a flip of `m` (`torusMode_expand`,
`torusMode_orthonormal`, `torus_eig`). -/
@[tmio T, powerlib_foundation] theorem torus_flips_eigenspace {κ : Type*} [Fintype κ]
    {m : Fin d → ℕ} (hm : ∀ i, 0 < m i ∧ m i < N i) (sm : κ → Fin d → Bool)
    (hinj : Function.Injective fun k => torusFlip N m (sm k))
    (hcov : ∀ s, ∃ k, torusFlip N m s = torusFlip N m (sm k)) :
    (∀ x, Linear.complexify (torusIncidence N * (torusIncidence N)ᵀ) *ᵥ x =
        ((∑ i, (2 - 2 * Real.cos (2 * π * m i / N i)) : ℝ) : ℂ) • x →
        x = ∑ k, (star (torusCluster N m (sm k)) ⬝ᵥ x) • torusCluster N m (sm k)) ↔
      ∀ m' : Fin d → ℕ, (∀ i, m' i < N i) →
        ∑ i, Real.cos (2 * π * m' i / N i) = ∑ i, Real.cos (2 * π * m i / N i) →
        ∃ s, m' = torusFlip N m s := by
  have hlt : ∀ s i, torusFlip N m s i < N i := fun s i => by
    have := hm i
    show (if s i then N i - m i else m i) < N i
    cases s i <;> simp <;> omega
  refine ⟨fun hspan m' hm' hcos => ?_, fun hcond x hx => ?_⟩
  · by_contra hno
    push Not at hno
    have hx := hspan (torusMode N m') (by
      rw [torus_eig]
      congr 2
      exact (torus_eig_eq_iff m' m).2 hcos)
    have h0 : ∀ k, star (torusCluster N m (sm k)) ⬝ᵥ torusMode N m' = 0 := fun k => by
      show star (torusMode N (torusFlip N m (sm k))) ⬝ᵥ torusMode N m' = 0
      rw [torusMode_orthonormal (hlt (sm k)) hm', ite_eq_right (Ne.symm (hno (sm k)))]
    simp only [h0, zero_smul, Finset.sum_const_zero] at hx
    have h1 := torusMode_orthonormal hm' hm'
    rw [ite_eq_left rfl, hx] at h1
    simp at h1
  · set φ : κ → (∀ j, Fin (N j)) := fun k i => ⟨torusFlip N m (sm k) i, hlt (sm k) i⟩ with hφ
    have hφm : ∀ k, (fun i => ((φ k i : Fin (N i)) : ℕ)) = torusFlip N m (sm k) := fun k => rfl
    have hφinj : Function.Injective φ := by
      intro k k' h
      refine hinj ?_
      show torusFlip N m (sm k) = torusFlip N m (sm k')
      rw [← hφm, ← hφm, h]
    have hcoef : ∀ m'' : (∀ j, Fin (N j)), m'' ∉ Finset.univ.image φ →
        (star (torusMode N fun i => (m'' i : ℕ)) ⬝ᵥ x) • torusMode N (fun i => (m'' i : ℕ)) =
          0 := by
      intro m'' hm''
      have hne : ∑ i, (2 - 2 * Real.cos (2 * π * ((m'' i : ℕ) : ℝ) / N i)) ≠
          ∑ i, (2 - 2 * Real.cos (2 * π * m i / N i)) := by
        intro h
        obtain ⟨s, hs⟩ := hcond (fun i => (m'' i : ℕ)) (fun i => (m'' i).2)
          ((torus_eig_eq_iff _ m).1 h)
        obtain ⟨k, hk⟩ := hcov s
        apply hm''
        refine Finset.mem_image.2 ⟨k, Finset.mem_univ _, funext fun i => Fin.ext ?_⟩
        rw [hk, ← hφm k] at hs
        exact (congrFun hs i).symm
      have h1 := star_torusMode_dotProduct_eig (fun i => (m'' i : ℕ)) x
      rw [hx, dotProduct_smul, smul_eq_mul] at h1
      have h2 : star (torusMode N fun i => (m'' i : ℕ)) ⬝ᵥ x = 0 := by
        have h3 : (((∑ i, (2 - 2 * Real.cos (2 * π * m i / N i)) : ℝ) : ℂ) -
            ((∑ i, (2 - 2 * Real.cos (2 * π * ((m'' i : ℕ) : ℝ) / N i)) : ℝ) : ℂ)) *
            (star (torusMode N fun i => (m'' i : ℕ)) ⬝ᵥ x) = 0 := by
          rw [sub_mul, h1, sub_self]
        exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (by exact_mod_cast hne.symm))
      rw [h2, zero_smul]
    conv_lhs => rw [torusMode_expand x]
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun m'' _ hm'' => hcoef m'' hm''),
      Finset.sum_image (fun k _ k' _ h => hφinj h)]
    exact Finset.sum_congr rfl fun k _ => by rw [hφm]; rfl

/-- **The eigenspace of a generic torus mode.** For `0 < m_i < N_i`, `2m_i ≠ N_i`, the eigenspace
of the torus Laplacian for `μ_m` is the span of the `2^d` flips `torusCluster N m` (every
eigenvector equals its orthogonal projection `Σ_s (f_sᴴ x) f_s` onto them) iff the sizes give no
further coincidence: every `m'` with `m'_i < N_i` and `Σ_i cos(2πm'_i/N_i) = Σ_i cos(2πm_i/N_i)`
is a flip of `m`. Otherwise a mode `f_{m'}` outside the flips lies in the eigenspace and is
orthogonal to the flips (`torus_flips_eigenspace`). -/
@[tmio T, powerlib_foundation] theorem torus_eigenspace {m : Fin d → ℕ}
    (hm : ∀ i, 0 < m i ∧ m i < N i ∧ 2 * m i ≠ N i) :
    (∀ x, Linear.complexify (torusIncidence N * (torusIncidence N)ᵀ) *ᵥ x =
        ((∑ i, (2 - 2 * Real.cos (2 * π * m i / N i)) : ℝ) : ℂ) • x →
        x = ∑ s, (star (torusCluster N m s) ⬝ᵥ x) • torusCluster N m s) ↔
      ∀ m' : Fin d → ℕ, (∀ i, m' i < N i) →
        ∑ i, Real.cos (2 * π * m' i / N i) = ∑ i, Real.cos (2 * π * m i / N i) →
        ∃ s, m' = torusFlip N m s := by
  refine torus_flips_eigenspace (fun i => ⟨(hm i).1, (hm i).2.1⟩) id (fun s t h => ?_)
    fun s => ⟨s, rfl⟩
  refine funext fun i => ?_
  have h2 : (if s i then N i - m i else m i) = (if t i then N i - m i else m i) := congrFun h i
  have := hm i
  cases hs : s i <;> cases ht : t i <;> simp [hs, ht] at h2 ⊢ <;> omega

/-- **The torus cluster tongue for any families of flips.** For one modulated torus edge
`e₀ = (i₀, q₀)`, `0 < l_i, m_i < N_i`, `d ≥ 1`, and families `s_l : ι → {0,1}^d`,
`s_m : κ → {0,1}^d` of flips (rows `f_{flip_{s_l(a)} l}`, `f_{flip_{s_m(b)} m}`), with the paper's
device (`Ω_l² = μ_l = Σ_i (2 − 2cos(2πl_i/N_i))`), the undamped cluster slow flow is unstable
along `Δ = s ε` iff `|s| < √|ι| √|κ| |1 − e^{j2πl_{i₀}/N_{i₀}}| |1 − e^{j2πm_{i₀}/N_{i₀}}|/
((N_1 ⋯ N_d) 2√(Ω_lΩ_m))` (`ModeCluster.cluster_tongue_paper`, `torus_flips_norm`). -/
@[tmio T, powerlib_foundation] theorem torus_flips_tongue (hd : 0 < d) {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] {l m : Fin d → ℕ}
    (hl : ∀ i, 0 < l i ∧ l i < N i) (hm : ∀ i, 0 < m i ∧ m i < N i)
    (sl : ι → Fin d → Bool) (sm : κ → Fin d → Bool)
    (e₀ : Fin d × ∀ j, Fin (N j)) {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    (∃ μ : ℂ, (∃ v, v ≠ 0 ∧ ModeCluster.clusterMatrix 0 0 (s * ε) ε
        (of fun i j => pump (modMatrix (Linear.complexify (torusIncidence N *
            diagonal (Pi.single e₀ (1 : ℝ)) * (torusIncidence N)ᵀ)))
          (kreinLeft (-J (∀ j, Fin (N j)) ℂ)
            (modeVec (√(∑ k, (2 - 2 * Real.cos (2 * π * l k / N k))))
              (torusCluster N l (sl i))))
          (modeVec (√(∑ k, (2 - 2 * Real.cos (2 * π * m k / N k))))
            (torusCluster N m (sm j))))
        (of fun j i => conj (pump (modMatrix (Linear.complexify (torusIncidence N *
            diagonal (Pi.single e₀ (1 : ℝ)) * (torusIncidence N)ᵀ)))
          (kreinLeft (-J (∀ j, Fin (N j)) ℂ)
            (modeVec (√(∑ k, (2 - 2 * Real.cos (2 * π * m k / N k))))
              (torusCluster N m (sm j))))
          (modeVec (√(∑ k, (2 - 2 * Real.cos (2 * π * l k / N k))))
            (torusCluster N l (sl i))))) *ᵥ v = μ • v) ∧ 0 < μ.re) ↔
      |s| < √(Fintype.card ι : ℝ) * √(Fintype.card κ : ℝ) *
        (‖1 - exp (2 * π * I / N e₀.1) ^ l e₀.1‖ *
          ‖1 - exp (2 * π * I / N e₀.1) ^ m e₀.1‖ / ∏ i, (N i : ℝ)) /
        (2 * √(√(∑ k, (2 - 2 * Real.cos (2 * π * l k / N k))) *
          √(∑ k, (2 - 2 * Real.cos (2 * π * m k / N k))))) := by
  have hE : (Linear.complexify (torusIncidence N * diagonal (Pi.single e₀ (1 : ℝ)) *
      (torusIncidence N)ᵀ))ᵀ = Linear.complexify (torusIncidence N *
        diagonal (Pi.single e₀ (1 : ℝ)) * (torusIncidence N)ᵀ) := by
    simp only [Linear.complexify, ← transpose_map, transpose_mul, transpose_transpose,
      diagonal_transpose, Matrix.mul_assoc]
  have hpos : ∀ k : Fin d → ℕ, (∀ i, 0 < k i ∧ k i < N i) →
      0 < √(∑ i, (2 - 2 * Real.cos (2 * π * k i / N i))) := fun k hk =>
    Real.sqrt_pos.2 (Finset.sum_pos (fun i _ => ring_x_pos (hk i).1 (hk i).2)
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩)
  have hunit : ∀ k : Fin d → ℕ, (∀ i, 0 < k i ∧ k i < N i) →
      ∀ t, star (torusCluster N k t) ⬝ᵥ torusCluster N k t = 1 := by
    intro k hk t
    have hlt : ∀ i, torusFlip N k t i < N i := fun i => by
      have := hk i
      show (if t i then N i - k i else k i) < N i
      cases t i <;> simp <;> omega
    show star (torusMode N (torusFlip N k t)) ⬝ᵥ torusMode N (torusFlip N k t) = 1
    rw [torusMode_orthonormal hlt hlt, ite_eq_left rfl]
  have h := ModeCluster.cluster_tongue_paper (Vl := (torusCluster N l).submatrix sl id)
    (Vm := (torusCluster N m).submatrix sm id) hE (hpos l hl) (hpos m hm)
    (fun a => hunit l hl (sl a)) (fun b => hunit m hm (sm b)) hε s
  rw [torus_flips_norm (fun i => (hl i).2.le) (fun i => (hm i).2.le)] at h
  exact h

/-- **The torus cluster tongue (§IV-B, §IV-C).** For one modulated torus edge `e₀ = (i₀, q₀)` and
the flip clusters `torusCluster` of `l`, `m` (`0 < l_i, m_i < N_i`, `d ≥ 1`), with the paper's
device (`Ω_l² = μ_l = Σ_i (2 − 2cos(2πl_i/N_i))`), the undamped cluster slow flow is unstable
along `Δ = s ε` iff
`|s| < 2^d |1 − e^{j2πl_{i₀}/N_{i₀}}| |1 − e^{j2πm_{i₀}/N_{i₀}}|/((N_1 ⋯ N_d) 2√(Ω_lΩ_m))`:
`2^d` times the slope of a single torus mode (`torus_flips_tongue`). When the flips span the
eigenspaces of `μ_l`, `μ_m` (`torus_eigenspace`), this is the cluster tongue of the two
eigenvalues. -/
@[tmio T, powerlib_foundation] theorem torus_cluster_tongue (hd : 0 < d) {l m : Fin d → ℕ}
    (hl : ∀ i, 0 < l i ∧ l i < N i) (hm : ∀ i, 0 < m i ∧ m i < N i)
    (e₀ : Fin d × ∀ j, Fin (N j)) {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    (∃ μ : ℂ, (∃ v, v ≠ 0 ∧ ModeCluster.clusterMatrix 0 0 (s * ε) ε
        (of fun i j => pump (modMatrix (Linear.complexify (torusIncidence N *
            diagonal (Pi.single e₀ (1 : ℝ)) * (torusIncidence N)ᵀ)))
          (kreinLeft (-J (∀ j, Fin (N j)) ℂ)
            (modeVec (√(∑ k, (2 - 2 * Real.cos (2 * π * l k / N k)))) (torusCluster N l i)))
          (modeVec (√(∑ k, (2 - 2 * Real.cos (2 * π * m k / N k)))) (torusCluster N m j)))
        (of fun j i => conj (pump (modMatrix (Linear.complexify (torusIncidence N *
            diagonal (Pi.single e₀ (1 : ℝ)) * (torusIncidence N)ᵀ)))
          (kreinLeft (-J (∀ j, Fin (N j)) ℂ)
            (modeVec (√(∑ k, (2 - 2 * Real.cos (2 * π * m k / N k)))) (torusCluster N m j)))
          (modeVec (√(∑ k, (2 - 2 * Real.cos (2 * π * l k / N k)))) (torusCluster N l i)))) *ᵥ
          v = μ • v) ∧ 0 < μ.re) ↔
      |s| < 2 ^ d * (‖1 - exp (2 * π * I / N e₀.1) ^ l e₀.1‖ *
        ‖1 - exp (2 * π * I / N e₀.1) ^ m e₀.1‖ / ∏ i, (N i : ℝ)) /
        (2 * √(√(∑ k, (2 - 2 * Real.cos (2 * π * l k / N k))) *
          √(∑ k, (2 - 2 * Real.cos (2 * π * m k / N k))))) := by
  have h := torus_flips_tongue hd hl hm id id e₀ hε s
  have hcard : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  rw [hcard, Real.mul_self_sqrt (by positivity)] at h
  push_cast at h
  exact h

end Torus

/-! ## Heterogeneous devices -/

/-- Two different devices `A_{d,1} = diag(0, 3)`, `A_{d,2} = diag(4, 0)` coupled by
`M_net = B_d = [[0, 1], [1, 0]]`: `A₀ = e_1 e_1ᵀ ⊗ A_{d,1} + e_2 e_2ᵀ ⊗ A_{d,2} + M_net ⊗ B_d`
(state index `node × device state`, as in `kron_eig`). -/
def heteroA₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  diagonal (Pi.single 0 1) ⊗ₖ !![0, 0; 0, 3] + diagonal (Pi.single 1 1) ⊗ₖ !![4, 0; 0, 0] +
    !![0, 1; 1, 0] ⊗ₖ !![0, 1; 1, 0]

/-- Heterogeneous devices have no Kronecker factorization: the eigenvalue `1` of `heteroA₀` has
the eigenvector `r = (1, 0, 0, 1)` (`r_{k,s} = δ_{ks}`), every eigenvector for `1` is a multiple of
`r`, and no nonzero product `f ⊗ w` is one. So `prop:kron` (`r = f ⊗ w`, `g_lm` = network factor
times device factor) fails; the general `g_lm` of `Combination` applies unchanged. -/
@[tmio T, powerlib_foundation] theorem hetero_counterexample :
    heteroA₀ *ᵥ (fun p => if p.1 = p.2 then 1 else 0) = (fun p => if p.1 = p.2 then 1 else 0) ∧
      (∀ x, heteroA₀ *ᵥ x = x → ∃ c : ℂ, x = c • fun p => if p.1 = p.2 then 1 else 0) ∧
      ∀ f w : Fin 2 → ℂ, heteroA₀ *ᵥ (fun p => f p.1 * w p.2) = (fun p => f p.1 * w p.2) →
        (fun p : Fin 2 × Fin 2 => f p.1 * w p.2) = 0 := by
  have hrow : ∀ x : Fin 2 × Fin 2 → ℂ, heteroA₀ *ᵥ x = x →
      x (1, 1) = x (0, 0) ∧ x (0, 1) = 0 ∧ x (1, 0) = 0 := by
    intro x h
    have h00 := congrFun h (0, 0)
    have h01 := congrFun h (0, 1)
    have h10 := congrFun h (1, 0)
    simp [heteroA₀, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at h00 h01 h10
    refine ⟨by linear_combination h00, ?_, ?_⟩
    · linear_combination (3 / 5 : ℂ) * h01 - (1 / 5 : ℂ) * h10
    · linear_combination (2 / 5 : ℂ) * h10 - (1 / 5 : ℂ) * h01
  have hall : ∀ x : Fin 2 × Fin 2 → ℂ, heteroA₀ *ᵥ x = x →
      x = x (0, 0) • fun p => if p.1 = p.2 then 1 else 0 := by
    intro x h
    obtain ⟨h11, h01, h10⟩ := hrow x h
    funext p
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;> simp [h11, h01, h10]
  refine ⟨?_, fun x h => ⟨x (0, 0), hall x h⟩, fun f w h => ?_⟩
  · funext p
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;>
      simp [heteroA₀, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  · obtain ⟨h11, h01, h10⟩ := hrow _ h
    simp only at h11 h01 h10
    have hc : (f 0 * w 0) ^ 2 = 0 := by
      linear_combination (-(f 0 * w 0)) * h11 + (f 1 * w 0) * h01
    have h0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hc
    funext p
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;> simp [h0, h01, h10, h11]

end powerlib.ParametricResonance.IdenticalNetwork
