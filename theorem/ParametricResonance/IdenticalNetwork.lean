import theorem.ParametricResonance.ModeCluster
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Networks of identical devices: Kronecker decomposition and the ring (paper §IV)

For `N` identical devices coupled by a network matrix, modes and coupling coefficients factor
into a network part and a device part (Proposition `prop:kron`). For the paper's ring with one
modulated edge this gives the cluster slopes (39)–(40) in closed form, the multiplicity factor
`ν`, and the location of the widest tongue.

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
  which of them share an eigenvalue.
* Numerical evidence of the source (Appendix B, table `tab:checks`): ring `N = 8`, one edge,
  cluster slopes `0.13005, 0.14865, 0.20206, 0.23097` for `(1,2), (1,3), (2,3), (3,3)` (`ν = 1`),
  `0.14865, 0.16992` for `(2,4), (3,4)` (`ν = √2`), `0.12500` for `(4,4)` (`ν = 2`); Kronecker
  check with random 3-dimensional devices, `N = 6`, relative error `≤ 4·10⁻¹⁶`. Proved instead:
  the closed form for every `N`, `l`, `m` (`ring_cluster_tongue`, `ringSlope_cases`), the exact
  values `a_44 = 1/8`, `a_33 = √(2 + √2)/8 = 0.23097…` (`ringSlope_eight`), and `prop:kron` itself.
* Not formalized: the torus bound (paper §IV-B (48)); the source gives only its scaling (inverse
  in the number of nodes `N^d`), not the bound, and the `d`-dimensional clusters (multiplicity up
  to `2^d`, §IV-C) need the eigenspaces of the Kronecker sum `L ⊗ I + I ⊗ L`, which are not
  constructed here; the `M`-edge statement "widest slope between `M/N` and `2M/N`" (§IV-A) and
  "connectivity matters little" (§IV-C), which depend on the edge placement and the device factor
  (only the network-factor bound `ring_network_factor_le` is proved); heterogeneous devices (no
  factorization, the general `g_lm` applies).

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05) §8
Proposition `prop:kron` ((G14) `eq:kron`), the ring paragraph with paper (39)–(40) and the two
lists "只依赖网络因子" / "还依赖设备因子", Appendix B (table `tab:checks`), table `tab:concl` row
"舌宽随调制边数增大、随网络规模减小". It restates Chikmagalur & Bamieh, arXiv:2406.11117v1, §IV
(identical oscillators on a ring, eqs. (39)–(40); §IV-A several modulated edges; §IV-B torus,
eq. (48); §IV-C connectivity).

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
* Widest tongue: `ring_widest` (`N ≥ 3`: `a_lm ≤ a_LL` for `0 < l, m < N`, `L = ⌊(N − 1)/2⌋`);
  `ring_widest_even` (even `N ≥ 4`: `a_{N/2,N/2} < a_{N/2−1,N/2−1}`); `ringSlope_eight`.

Corrections.
* "最宽舌出现在 `l = m = ⌊N/2⌋`、`ω = 4`" holds for odd `N` (`⌊N/2⌋ = ⌊(N − 1)/2⌋`), but not for
  even `N ≥ 4`: there `l = m = N/2` is a single cluster (`ν = 2`, `a = 1/N`), and the double
  cluster `l = m = N/2 − 1` is strictly wider (`ring_widest_even`), with `ω_p = 2Ω_{N/2−1} < 4`;
  the source's own `N = 8` values show it (`a_33 = 0.23097 > a_44 = 0.125`, `ringSlope_eight`).
  The widest tongue is at `l = m = ⌊(N − 1)/2⌋` for every `N ≥ 3` (`ring_widest`). "`δ` is
  maximal at `t = π` with value `√2`" is correct (`ringDelta_le`); the slope also carries `ν`.
* Precision: the device factor is `j/(2Ω_l)` (`paper_device`), so `g_lm` depends on the order of
  `l`, `m` and only the product `1/(4Ω_lΩ_m)` is symmetric; "舌宽与节点数成反比" is the explicit
  `1/N` in the network factor and in `ringSlope` at fixed angles `lθ`, `mθ`.

Family and connection conclusions.
* No engineering model family and no connection: identical linear devices on a finite network
  and the paper's ring oscillator network (foundation). Heterogeneous devices (GFM with GFL) are
  outside the factorization and use the general coefficients of `Combination.lean`.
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
/-- `cos((N − l)θ) = cos lθ`. -/
@[tmio T, powerlib_foundation] private theorem cos_sub_eq {l : ℕ} (hl : 0 < l) (hlN : l < N) :
    Real.cos (2 * π * ((N - l : ℕ) : ℝ) / N) = Real.cos (2 * π * l / N) :=
  (ring_cos_eq_iff (by omega) hlN).mpr (Or.inr (by omega))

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
    · rw [cos_sub_eq hl hlN]

/-- Each cluster row changes across the edge `(0, 1)` by `|Δf|² = (2 − 2cos lθ)/N`. -/
@[tmio T, powerlib_foundation] private theorem norm_cluster_diff {l : ℕ} (hl : 0 < l) (hlN : l < N)
    (i : Fin (ringMult N l)) :
    ‖star (ringCluster N l i) 0 - star (ringCluster N l i) (0 + 1)‖ ^ 2 =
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
    · exact cos_sub_eq hl hlN
  rw [hcos, mul_pow, Real.sq_sqrt hx, div_pow, Real.sq_sqrt hN.le]
  ring

/-- Paper (39)–(40): for the ring with the paper's device and one modulated edge `(0, 1)`, the
undamped cluster slow flow of the clusters `l`, `m` (`0 < l, m < N`, frequencies
`Ω = √(2 − 2cos lθ)`) is unstable along `Δ = s ε` iff `|s| < a_lm = ringSlope N l m`. The cluster
matrix `Q` is rank one (`ModeCluster.norm_vecMulVec`). -/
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
  set E := Linear.complexify (ringIncidence N * diagonal (Pi.single (0 : Fin N) 1) *
    (ringIncidence N)ᵀ) with hEdef
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hE : Eᵀ = E := by
    simp only [E, Linear.complexify, ← transpose_map, transpose_mul, transpose_transpose,
      diagonal_transpose, Matrix.mul_assoc]
  have hpos : ∀ k : ℕ, 0 < k → k < N → 0 < 2 - 2 * Real.cos (2 * π * k / N) := by
    intro k hk hkN
    have h1 : Real.cos (2 * π * k / N) ≠ 1 := by
      intro h
      have := (ring_cos_eq_iff (N := N) (l := k) (m := 0) hkN (by omega)).mp (by simpa using h)
      omega
    have h2 := Real.cos_le_one (2 * π * k / N)
    have h3 : Real.cos (2 * π * k / N) < 1 := lt_of_le_of_ne h2 h1
    linarith
  have : Nonempty (Fin (ringMult N l)) := ⟨⟨0, by unfold ringMult; split_ifs <;> norm_num⟩⟩
  have : Nonempty (Fin (ringMult N m)) := ⟨⟨0, by unfold ringMult; split_ifs <;> norm_num⟩⟩
  have hVl : ∀ i, star (ringCluster N l i) ⬝ᵥ ringCluster N l i = 1 := fun i => by
    simp [(ringCluster_spec hl hlN).1]
  have hVm : ∀ j, star (ringCluster N m j) ⬝ᵥ ringCluster N m j = 1 := fun j => by
    simp [(ringCluster_spec hm hmN).1]
  rw [ModeCluster.cluster_tongue_paper hE (Real.sqrt_pos.mpr (hpos l hl hlN))
    (Real.sqrt_pos.mpr (hpos m hm hmN)) hVl hVm hε s]
  have hQ : (ringCluster N l).map conj * E * (ringCluster N m)ᴴ =
      vecMulVec (fun i => star (ringCluster N l i) 0 - star (ringCluster N l i) (0 + 1))
        (fun j => star (ringCluster N m j) 0 - star (ringCluster N m j) (0 + 1)) := by
    ext i j
    rw [ModeCluster.cluster_entry, hEdef, ringIncidence, NetworkOscillator.edge_bilinear,
      Finset.sum_eq_single (0 : Fin N) (fun b _ hb => by simp [hb]) (by simp), vecMulVec_apply]
    simp
  rw [hQ, ModeCluster.norm_vecMulVec]
  simp only [norm_cluster_diff hl hlN, norm_cluster_diff hm hmN, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ringSlope, ringDelta_eq, ringDelta_eq]
  have hxl := hpos l hl hlN
  have hxm := hpos m hm hmN
  set xl := 2 - 2 * Real.cos (2 * π * l / N)
  set xm := 2 - 2 * Real.cos (2 * π * m / N)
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
@[tmio T, powerlib_foundation] private theorem ringD_le (hN : 3 ≤ N) {l : ℕ} (hl : 0 < l)
    (hlN : l < N) :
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
      · exact (cos_sub_eq hl hlN).symm
    rw [hcos]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hLπ
    rw [div_le_div_iff_of_pos_right hN0]
    have : (l' : ℝ) ≤ ((N - 1) / 2 : ℕ) := by
      exact_mod_cast (by simp only [l']; split_ifs <;> omega)
    nlinarith [Real.pi_pos]

omit [NeZero N] in
/-- The widest ring tongue (one edge): for `N ≥ 3` and `0 < l, m < N`, `a_lm ≤ a_LL` with
`L = ⌊(N − 1)/2⌋`. -/
@[tmio T, powerlib_foundation] theorem ring_widest (hN : 3 ≤ N) {l m : ℕ} (hl : 0 < l) (hlN : l < N)
    (hm : 0 < m) (hmN : m < N) : ringSlope N l m ≤ ringSlope N ((N - 1) / 2) ((N - 1) / 2) := by
  have hL : ringMult N ((N - 1) / 2) = 2 := by unfold ringMult; split_ifs <;> omega
  rw [ringSlope_eq_mul, ringSlope_eq_mul, hL, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
    Real.sqrt_one, one_mul]
  have h0 : ∀ k : ℕ, 0 ≤ √(ringMult N k / 2 : ℝ) * ringDelta (2 * π * k / N) := fun k => by
    rw [ringDelta_eq]; positivity
  exact div_le_div_of_nonneg_right (mul_le_mul (ringD_le hN hl hlN) (ringD_le hN hm hmN)
    (h0 m) ((h0 l).trans (ringD_le hN hl hlN))) (Nat.cast_nonneg N)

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

end Ring

end powerlib.ParametricResonance.IdenticalNetwork
